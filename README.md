# Ham

[![CI](https://github.com/edgurgel/ham/actions/workflows/ci.yml/badge.svg)](https://github.com/edgurgel/ham/actions/workflows/ci.yml)
[![Module Version](https://img.shields.io/hexpm/v/ham.svg)](https://hex.pm/packages/ham)
[![Hex Docs](https://img.shields.io/badge/hex-docs-lightgreen.svg)](https://hexdocs.pm/ham)
[![Total Download](https://img.shields.io/hexpm/dt/ham.svg)](https://hex.pm/packages/ham)
[![License](https://img.shields.io/hexpm/l/ham.svg)](https://github.com/edgurgel/ham/blob/main/LICENSE)
[![Last Updated](https://img.shields.io/github/last-commit/edgurgel/ham.svg)](https://github.com/edgurgel/ham/commits/main)

Ham is a library to validate function arguments and return values against their typespecs.
It was originally extracted out from [Hammox](https://github.com/msz/hammox/) but
without the Mox integration. Hammox - Mox = Ham!
Thanks [@msz](https://github.com/msz) for creating Hammox!

The main reason why I wanted to extract it out is so that it can be used as part of Mimic or other testing libraries.

## Installation

Add `:ham`:

```elixir
def deps do
  [
    {:ham, "~> 0.4", only: :test}
  ]
end
```

## Using Ham

One can simply let Ham apply a module function using `Ham.apply/2` (function or macro) and it will validate argument and return value:

```elixir
iex> Ham.apply(URI, :decode, ["https%3A%2F%2Felixir-lang.org"])
"https://elixir-lang.org"
iex> Ham.apply(URI, :char_reserved?, ["a"])
** (Ham.TypeMatchError) 1st argument value "a" does not match 1st parameter's type byte().
  Value "a" does not match type 0..255.
```

```elixir
iex> Ham.apply(URI.decode("https%3A%2F%2Felixir-lang.org"))
"https://elixir-lang.org"
iex> Ham.apply(URI.char_reserved?("a"))
** (Ham.TypeMatchError) 1st argument value "a" does not match 1st parameter's type byte().
  Value "a" does not match type 0..255.
```

The macro also accepts imported functions and pipes, where only the last call is validated:

```elixir
iex> "ham%20" |> String.trim() |> URI.decode() |> Ham.apply()
"ham "
```

The function is only called if the arguments are valid.

Another way is to pass the args and return value without Ham executing anything:

```elixir
iex> Ham.validate(URI, :char_reserved?, ["a"], true)
{:error,
 %Ham.TypeMatchError{
   reasons: [
     {:arg_type_mismatch, 0, "a", {:type, {324, 24}, :byte, []}},
     {:type_mismatch, "a", {:type, 0, :range, [{:integer, 0, 0}, {:integer, 0, 255}]}}
   ]
 }}

iex> Ham.validate!(URI, :char_reserved?, ["a"], true)
** (Ham.TypeMatchError) 1st argument value "a" does not match 1st parameter's type byte().
  Value "a" does not match type 0..255.
```

Arguments and return value can also be validated separately, for example on entry to and
exit from a function:

```elixir
iex> Ham.validate_args(URI, :char_reserved?, [?a])
:ok
iex> Ham.validate_return(URI, :char_reserved?, 1, true)
:ok
```

`validate_return` takes the arity of the function. If the function has many typespecs the
return value can match any of them, so prefer `validate` when the arguments are known.

All these functions accept `behaviours` as an option to declare that the module
implements certain behaviours.

For example let's implement a module that does a poor job of implementing `Access`

```elixir
defmodule CustomAccess do
  @behaviour Access

  def fetch(_data, _key), do: :poor
  def get_and_update(_data, _key, _function), do: :poor
  def pop(_data, _key), do: :poor
end

Ham.apply(CustomAccess.fetch([], "key"), behaviours: [Access])
** (Ham.TypeMatchError) Returned value :poor does not match type {:ok, Access.value()} | :error.
  Value :poor does not match type {:ok, Access.value()} | :error.
```

### Strict mode

By default Ham is lenient. Pass `strict: true` to change the following:

|                                                               | Default | `strict: true` |
| ------------------------------------------------------------- | ------- | -------------- |
| Function without a typespec, or that doesn't exist with that arity | Valid | Error |
| Behaviours declared with `@behaviour`                         | Only checked if passed as `behaviours` | Always checked |
| Function with its own typespec and callbacks                  | Must match one of them | Must match all of them |

```elixir
iex> Ham.validate!(URI, :unknown, ["a"], true)
:ok
iex> Ham.validate!(URI, :unknown, ["a"], true, strict: true)
** (Ham.TypeMatchError) Function URI.unknown/1 is undefined or private.
```

The module `CustomAccess` above doesn't need `behaviours: [Access]` in strict mode:

```elixir
iex> Ham.apply(CustomAccess.fetch([], "key"), strict: true)
** (Ham.TypeMatchError) Call does not match callback Access.fetch/2.
  Returned value :poor does not match type {:ok, Access.value()} | :error.
    Value :poor does not match type {:ok, Access.value()} | :error.
```

### Modules defined in test files

Ham reads typespecs from `.beam` files, which modules defined in `.exs` files don't have. To
validate calls to them, add this to the project in `mix.exs`:

```elixir
def project do
  [
    test_elixirc_options: [debug_info: true, tracers: [Ham.Tracer]],
    ...
  ]
end
```

Modules defined inside of a test or typed into IEx need `@after_compile Ham.Tracer` instead. See
`Ham.Tracer`.

## Why use Ham for my application code when I have Dialyzer?

Dialyzer is a powerful static analysis tool that can uncover serious problems.
But during tests dialyzer is not as useful. Ham can be used to validate function arguments
and return values during tests even if they are randomly generated or loaded from files.

## Protocol types

A `t()` type defined on a protocol is taken by Ham to mean "a struct
implementing the given protocol". Therefore, trying to pass `:atom` for an
`Enumerable.t()` will produce an error, even though the type is defined as
`term()`:

```none
** (Ham.TypeMatchError)
Returned value :atom does not match type Enumerable.t().
  Value :atom does not implement the Enumerable protocol.
```

## Limitations
- For anonymous function types in typespecs, only the arity is checked.
Parameter types and return types are not checked.

- Erlang records are checked field by field, which needs the debug info of the module that
defines them. OTP modules have it.

- Ham reads the typespecs of a module once and keeps them while the VM runs. After recompiling a
module in a running system, such as with `recompile` in IEx, call `Ham.clear_cache/0`.

- Type variables are not checked for consistency, so a typespec like `same(a, a) :: a` accepts
`(1, "x")`.

- A protocol type with parameters, such as `Enumerable.t(integer)`, only checks the protocol, so
it accepts `["a"]`.

## Proofs

Besides tests, the core of Ham is checked by proofs. The laws in `test/laws` state properties
in Elixir, [Lynx](https://github.com/josevalim/lynx) translates the compiled code to
[Lean](https://lean-lang.org), and Lean checks the proofs. A proven law holds for every input
that satisfies it, not only for samples. Each law file also has an ordinary test that calls its
laws with sample values, which guards against a law that no input satisfies.

### What is proven

With `accepts?(value, type)` meaning that `Ham.TypeEngine.match_type(value, type)` returns `:ok`:

- **Built-in types accept exactly the right values**, for every term: `any`, `term`, `dynamic`,
  `none`, `no_return`, `atom`, `module`, `node`, `pid`, `port`, `reference`, `identifier`,
  `float`, `integer`, `number`, `neg_integer`, `non_neg_integer`, `pos_integer`, `byte`,
  `arity`, `char`, `boolean`, `timeout`, `tuple()` and `map()`. A type that Ham doesn't know
  accepts nothing, which is stated for one such name.
- **Literals and ranges**: atoms, integers, negative integers, Erlang characters, `low..high` for
  any two integers, and `0..(1 bsl bits) - 1`.
- **Binaries**: `<<_::size>>`, `<<_::size, _::_*unit>>`, `binary()` and `bitstring()`.
- **Composition**: `name :: type` accepts what `type` accepts. A union accepts a value when some
  member does and those before it reject it without raising, and rejects it when every member
  does. `[]` matches every `list(...)`.
- **Lists and tuples**: `list()` and `nonempty_list()` accept exactly the proper lists, and
  `list(type)` and `nonempty_list(type)` those whose elements `type` accepts. The `nonempty`
  ones also require an element. `{type1, ...}`
  accepts exactly the tuples of that size whose elements each type accepts.
- **Maps and structs**: a map type accepts a map exactly when, for every entry, some field
  accepts its key and value, and every required field accepts some entry. A struct is accepted
  when the type of `__struct__`, if there is one, accepts its name and the other fields accept
  the rest.
- **`match_type/2` never raises and always terminates**, for every term and every type of the
  kinds above, nested to any depth. It returns `:ok` or `{:error, reasons}` with at least one
  reason.
- **Several typespecs for one function** accept a call that one of them accepts, and reject a
  call that all of them reject, with at least one reason. A function without typespecs accepts
  any call.
- **Strict mode** accepts a call exactly when the module's typespecs accept it and so do the
  callbacks of every behaviour. Otherwise it reports the module's reasons, or
  `{:callback_mismatch, {behaviour, name, arity}}` for the first behaviour that rejects it.
- **`Ham.Utils.replace_user_types/2`** replaces every user type with a remote type, at any
  depth, and replacing twice equals replacing once. `ordinalize/1` gives the right English
  suffix for every non-negative integer.

### What is not proven

- What the reasons in `{:error, reasons}` say, only that there are some.
- That `match_type/2` never raises for improper lists, `iolist()` and `iodata()`, functions with
  an arity, remote types and records, which are cut off (see below), or for constant expressions
  with `div` or `rem`, which could divide by zero. Ham turns every user type into a remote type,
  so most specs of real modules include such types.
- That it never raises for constants too large to represent. Lean has no limit on integers,
  while `0..(1 bsl (1 bsl 40))` raises a `SystemLimitError` on the BEAM.
- Which values records, improper lists, functions with an arity, remote types and protocols
  accept, or map types where two fields of the same kind have exactly equal types.
- In `Ham.TypeChecker`: how typespecs are read, `validate_args` and `validate_return`, which
  typespec's reasons a rejected call reports, which behaviours strict mode checks, and the errors
  for a function that doesn't exist or has no typespec.

## Development

`mix test` runs the tests and proves the laws. It needs Elixir 1.18 or later and
[elan](https://github.com/leanprover/elan) with `lake` on the `PATH`, because compiling Lynx
builds its Lean library. `lean-toolchain` must name the Lean version of Lynx.

- The first build takes about 5 minutes and 650 MB in `deps/lynx`. After that, proving every law
  takes a minute or two, and less for those whose results are in Lynx's cache, which is on by
  default.
- `mix test --only laws` runs just the laws.
- Proofs are about the code that the compiler generates, so a new Elixir version may need them
  adjusted. CI runs the latest patch of every version from 1.18.

### Working on the proofs

A `mix test` run has 13 seconds or more of overhead, so iterate on a scratch file:

```console
LYNX_DEBUG=olean mix test test/laws/type_engine_laws_test.exs
cd tmp/Ham.TypeEngineLawsTest/laws-type-engine
L=../../../deps/lynx
LEAN_PATH=$PWD:$L/Lean/.lake/build/lib/lean ELAN_TOOLCHAIN=$(cat $L/lean-toolchain) lean Scratch.lean
```

Start the scratch file like `TypeEngineSteps.lean`, with `module` and `public import`s, or the
name `requires` doesn't parse. Lynx deletes that directory on every run, so keep scratch files
elsewhere.

- The proofs live in "postludes", `.lean` files next to each law file: `TypeEngineSteps.lean` has
  the lemmas the engine's proofs share, `TypeEngine{Reports,Leaves,Hits,Maps,Covered}.lean` prove
  `never_raises` in that order, and `TypeEngineFields.lean` proves the laws about maps and
  structs.
- To fix a defect that a law excludes, correct the code, delete the exclusion from `requires:`
  and from the sample-value test, and repair the proof. The law then proves the fix.
- **Never `unfold` or `simp` with `match_type/2`.** It has about a hundred clauses: `unfold` runs
  for minutes and `simp` fails to generate its equations. Let the kernel evaluate it instead:
  `cases value <;> rfl` proves most types in seconds.
- When a comparison of unknown numbers or atoms blocks `rfl`, state a lemma whose right side is
  the guard itself, prove it with `cases v <;> rfl`, and simplify only the guard.
- For unions, lists and tuples, `union_step`, `nonempty_step` and `tuple_step` hide what follows
  the search behind an existential, so that a proof doesn't repeat the code, and the proofs are
  inductions on the members or elements.
- `never_raises` is an induction on the type. `Checks type` says that some call depth is enough
  for every value, and it must be the same depth for all values.
- Results at different call depths are not known to be equal, so avoid laws like
  `match_type(v, a) === match_type(v, b)` where one side runs a level deeper. Every call through
  a function value, such as the function given to `Enum.map/2`, takes a level. When parts of a
  law run at different depths, instantiate `requires` at each.
- `=:=` doesn't give equality in Lean, because terms like maps can be exactly equal without
  being the same. Carry `Term.compareExact (Term.fuel a b) a b = .eq` instead. Against an atom it
  does give equality: `Lynx.Term.atom_compareExact_eq`.
- When a clause matches on a function call, `rfl` can't see behind the existential. For structs,
  `seal Lynx.Term.getMapKeys in` with `conv => lhs; whnf` reduces up to that match.
- A `def` of a postlude has no body outside its module, so law proofs can't unfold it. State an
  `iff` lemma instead, and write `Lynx.Term.true` in law proofs, where `Term` isn't open.
- Lynx only translates what the laws reach, so a private function needs a public one that calls
  it. That's why `Ham.TypeChecker` has public `match_some/2`, `match_call/3` and `match_all/4`.
- Split large proofs into modules. Those that don't import each other are checked at the same
  time, and a change only checks again what depends on it.

### Cutoffs

A function that is cut off has no definition in the proofs, so a law that reaches it can't be
proven. That keeps the proofs sound, but limits which laws are possible:

| Cut off | Why | Blocks laws about |
| --- | --- | --- |
| `match_improper_list_type/3` | It and `match_type/2` call each other, and Lynx gives such groups a measure of size that is wrong here, because `list(t)` is checked as `nonempty_list([t])`. Its error isn't one that Lynx recognises to fall back to bounding calls by depth. | Improper lists, `iolist`, `iodata` |
| `Stream`, `Stream.Reducers`, `Enumerable.Range` | `Enum.zip/2` mentions `Stream`, which calls `Enum`, and Lynx rejects cycles between modules. The engine only zips lists. | Zipping anything but lists |
| `:erlang.fun_info`, `Access.get` | Lynx doesn't model `fun_info/1` | The arity of functions |
| `Ham.Cache`, `Code.Typespec` | `persistent_term` makes the whole engine concurrent, and reading `.beam` files is outside the model | Remote types and records |
| `Ham.Utils`, `IO`, exceptions, `inspect` | Only reached for remote types, or on error paths that form cycles | - |

## License

Copyright 2019 Michał Szewczak

Copyright 2024 Eduardo Gurgel

Licensed under the Apache License, Version 2.0 (the "License"); you may not
use this file except in compliance with the License. You may obtain a copy of
the License at

http://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law
or agreed to in writing, software distributed under the License is
distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY
KIND, either express or implied. See the License for the specific language
governing permissions and limitations under the License.
