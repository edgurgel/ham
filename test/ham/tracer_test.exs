defmodule Ham.TracerTest do
  # `Ham.clear_cache/0` is global, and these tests check what stays cached until it is called
  use ExUnit.Case, async: false

  # `mix.exs` sets up the tracer for test files
  defmodule Callbacks do
    @callback call(integer) :: integer
  end

  defmodule InMemory do
    @behaviour Callbacks

    @type t :: integer

    @spec double(t) :: t
    def double(x), do: x * 2

    @impl true
    def call(x), do: x

    def nospec, do: :ok
  end

  # Elixir traces what is compiled but not what is evaluated, like modules typed into IEx
  defp define(module, type, extra \\ "") do
    Code.eval_string("""
    defmodule #{inspect(module)} do
      #{extra}
      @spec id(#{type}) :: #{type}
      def id(x), do: x
    end
    """)

    on_exit(fn ->
      :code.purge(module)
      :code.delete(module)
    end)

    module
  end

  defp redefine(module, type, extra) do
    :code.purge(module)
    :code.delete(module)
    define(module, type, extra)
  end

  test "typespecs and types of a module defined in a test file" do
    assert :code.get_object_code(InMemory) == :error
    assert Ham.apply(InMemory, :double, [2]) == 4
    assert_raise(Ham.TypeMatchError, fn -> Ham.apply(InMemory, :double, ["a"]) end)
  end

  test "strict" do
    assert Ham.apply(InMemory, :double, [2], strict: true) == 4
    assert Ham.apply(InMemory, :call, [2], strict: true) == 2

    assert {:error, error} = Ham.validate(InMemory, :call, ["a"], 1, strict: true)
    assert Exception.message(error) =~ "does not match callback Ham.TracerTest.Callbacks.call/1"

    assert {:error, error} = Ham.validate(InMemory, :nospec, [], :ok, strict: true)
    assert Exception.message(error) =~ "has no typespec"
  end

  test "module defined inside a test" do
    defmodule Inner do
      # Elixir doesn't trace it because it's defined while the test runs
      @after_compile Ham.Tracer
      @spec id(integer) :: integer
      def id(x), do: x
    end

    assert :ok = Ham.validate(Inner, :id, [1], 1)
    assert {:error, _} = Ham.validate(Inner, :id, ["a"], "a")
  end

  test "module that was not traced" do
    module = define(Ham.TracerTest.NotTraced, "integer")

    assert {:error, error} = Ham.validate(module, :id, [1], 1)
    assert Exception.message(error) == "Could not load module Ham.TracerTest.NotTraced."
  end

  test "callback, and redefining the module" do
    extra = "@after_compile Ham.Tracer"
    module = define(Ham.TracerTest.Redefined, "integer", extra)
    assert :ok = Ham.validate(module, :id, [1], 1)
    assert {:error, _} = Ham.validate(module, :id, ["a"], "a")

    redefine(module, "binary", extra)
    assert :ok = Ham.validate(module, :id, [1], 1)

    Ham.clear_cache()
    assert :ok = Ham.validate(module, :id, ["a"], "a")
    assert {:error, _} = Ham.validate(module, :id, [1], 1)
  end

  @tag :tmp_dir
  test "the file has precedence", %{tmp_dir: tmp_dir} do
    module = Ham.TracerTest.OnDisk
    extra = "@after_compile Ham.Tracer"

    compile = fn type ->
      # It warns if the file already exists
      {{{:module, ^module, bytecode, _}, _}, _warning} =
        ExUnit.CaptureIO.with_io(:stderr, fn ->
          Code.eval_string("""
          defmodule #{inspect(module)} do
            #{extra}
            @spec id(#{type}) :: #{type}
            def id(x), do: x
          end
          """)
        end)

      :code.purge(module)
      :code.delete(module)
      bytecode
    end

    on_disk = compile.("integer")
    compile.("binary")
    assert :ok = Ham.validate(module, :id, ["a"], "a")

    File.write!(Path.join(tmp_dir, "#{module}.beam"), on_disk)
    Code.prepend_path(tmp_dir)
    on_exit(fn -> Code.delete_path(tmp_dir) end)

    Ham.clear_cache()
    assert :ok = Ham.validate(module, :id, [1], 1)
    assert {:error, _} = Ham.validate(module, :id, ["a"], "a")

    compile.("binary")
    Ham.clear_cache()
    assert :ok = Ham.validate(module, :id, [1], 1)
    assert {:error, _} = Ham.validate(module, :id, ["a"], "a")
  end
end
