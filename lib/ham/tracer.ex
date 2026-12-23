defmodule Ham.Tracer do
  @moduledoc """
  Makes the typespecs of modules defined in memory available to Ham.

  Ham reads typespecs from `.beam` files. Modules defined in test files (`.exs`) don't have one,
  so validating a call to them is an error unless they are compiled with this tracer. It also
  needs the debug info, which is where typespecs are, and which `mix test` leaves out by default.

  To cover all test files add this to the project in `mix.exs`:

      def project do
        [
          test_elixirc_options: [debug_info: true, tracers: [Ham.Tracer]],
          ...
        ]
      end

  Modules typed into IEx, or defined inside of a test, are not traced by Elixir. They can use this
  module as a callback instead:

      defmodule Example do
        @after_compile Ham.Tracer

        @spec double(integer) :: integer
        def double(x), do: x * 2
      end

  If there is a `.beam` file for the module, then Ham uses that one. So replacing a module with a
  mock doesn't replace its typespecs.

  Ham keeps the typespecs that it has read, so after a module is redefined call
  `Ham.clear_cache/0`.
  """

  alias Ham.Cache

  @doc false
  def trace({:on_module, bytecode, _}, env), do: Cache.put_bytecode(env.module, bytecode)
  def trace(_event, _env), do: :ok

  @doc false
  def __after_compile__(env, bytecode), do: Cache.put_bytecode(env.module, bytecode)
end
