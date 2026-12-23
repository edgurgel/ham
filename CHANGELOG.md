# Changelog

## Unreleased

### Added

- Proofs of 58 laws about `Ham.TypeEngine`, `Ham.TypeChecker` and `Ham.Utils`, stated in Elixir in
  `test/laws`, translated to Lean by [Lynx](https://github.com/josevalim/lynx) and checked by
  Lean as part of `mix test`. They cover, for every input and not only for samples:
  - which values the built-in types, literals, ranges, binaries, unions, annotated types, lists,
    tuples, maps and structs accept,
  - that `match_type/2` never raises and always terminates for those types, nested to any depth,
    and returns at least one reason when it rejects a value,
  - how a function with several typespecs, and strict mode with behaviours, accept or reject a
    call.

  See "Proofs" in the README for what is proven and what isn't.

### Changed

- Ham requires Elixir 1.18 or later, the first version that Lynx supports.

## v0.4.0 (2026-12-23)

### Added

- `:strict` option for every function of `Ham`. With `strict: true`:
  - A function that doesn't exist with that arity, or that has no typespec (not even from a
    behaviour), is an error.
  - A call must match the function's own typespec and also the callback of every behaviour,
    not just one of them.
  - Behaviours that the module declares with `@behaviour` are checked even if they aren't passed
    as `:behaviours`. A declared behaviour that can't be loaded is an error.
- `Ham.validate_args/4`, `Ham.validate_args!/4`, `Ham.validate_return/5` and
  `Ham.validate_return!/5`, to validate the arguments and the return value separately.
- The `Ham.apply/2` macro accepts imported functions and pipes, such as
  `"ham%20" |> String.trim() |> URI.decode() |> Ham.apply()`, where only the last call is
  validated. Anything that isn't a function call raises an `ArgumentError` that says why.
- `Ham.Tracer`, so that modules without a `.beam` file, like those defined in `.exs` test files,
  can be validated. Add `test_elixirc_options: [debug_info: true, tracers: [Ham.Tracer]]` to
  the project in `mix.exs`, or `@after_compile Ham.Tracer` to the module.
- `Ham.clear_cache/0`. Ham keeps the typespecs of a module while the VM runs, so after a module is
  recompiled, like with `recompile` in IEx, calls are validated against its old typespecs until
  the cache is cleared.
- Support for `dynamic()`, `nonempty_string()`, `nonempty_binary()`, `nonempty_bitstring()`,
  and Erlang's constant expressions in types, such as `0..(1 bsl 58) - 1`, `$a..$z`, `$+` and
  `<<_:(8 * 2)>>`.

### Fixed

- A type that Ham didn't know accepted every value, so for example `42` passed for Erlang's
  `nonempty_string()`. It's now an error, `{:unknown_type, value, type}`. No type of Elixir or
  OTP is unknown.
- `Ham.apply/4` and the `Ham.apply/2` macro called the function before validating the
  arguments, so a bad argument surfaced as the function's own error, such as a
  `FunctionClauseError`, instead of a `Ham.TypeMatchError`. Now the function isn't called if
  the arguments are invalid.
- `list()` and `nonempty_list()` accepted improper lists such as `[1 | 2]`.
- Only the tag of a record was checked, so `{:person, 1}` passed for a 3-field `#person{}`. Now
  the size and every field are checked, against the field types of the record type if it gives
  them, or else those of the record's definition. The definition is read from the debug info
  of the module that defines the record. Records can contain themselves.
- Specs with a type variable that has no constraint, like `when elem: var`, or that is inside
  its own constraint, like `deep_list: [elem | deep_list]`, raised or never returned. One such
  spec broke every function of its module, for example all of `List`, `:lists`, `:maps` and
  `:ets`.
- Nothing in `:erlang` could be validated, because its specs name the module, as in
  `-spec erlang:abs(Float) -> float()`.
- Ranges with negative bounds, such as `-5..5`, rejected every value.
- `-1.0` was accepted for the type `-1`.
- `<<_::16, _::_*8>>` accepted binaries shorter than 16 bits.
- Improper lists of two or more elements raised an `ArgumentError` instead of being reported as
  a mismatch, also for valid values like `["a", "b" | "c"]` for `iolist()`.
- A map whose `__struct__` is not an atom, like `%{__struct__: 1}`, raised. It's now checked like
  any other map.
- Structs raised a `CaseClauseError` for map types whose `__struct__` is a user type, a remote
  type or a literal other than an atom, or appears twice. When it appears twice, both types have
  to match.
- A module that couldn't be loaded on the first call kept failing after it existed, because the
  failure was cached.
- Error messages named Erlang modules as an empty string. They are now written like `:lists`.
