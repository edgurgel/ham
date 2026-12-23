defmodule Ham.CacheTest do
  # `Ham.clear_cache/0` is global, and these tests check what stays cached until it is called
  use ExUnit.Case, async: false

  @moduletag :tmp_dir

  setup %{tmp_dir: tmp_dir} do
    Code.prepend_path(tmp_dir)
    on_exit(fn -> Code.delete_path(tmp_dir) end)
  end

  defp write(module, beam, tmp_dir) do
    path = Path.join(tmp_dir, "#{module}.beam")
    File.write!(path, beam)
    path
  end

  # The type goes through `t()` to cover types as well as specs
  defp compile(module, type) do
    # Specs are part of the debug info, which `mix test` leaves out
    options = [debug_info: true, ignore_module_conflict: true]
    previous = Enum.map(options, fn {name, _} -> {name, Code.get_compiler_option(name)} end)
    Code.compiler_options(options)

    [{^module, beam}] =
      Code.compile_string("""
      defmodule #{inspect(module)} do
        @type t :: #{type}
        @spec id(t) :: t
        def id(x), do: x
        @spec #{type}_only(#{type}) :: #{type}
        def #{type}_only(x), do: x
        @callback call(#{type}) :: #{type}
      end
      """)

    Code.compiler_options(previous)
    beam
  end

  test "a module that could not be loaded is loaded once it exists", %{tmp_dir: tmp_dir} do
    module = Ham.CacheTest.Late

    assert {:error, error} = Ham.validate(module, :id, [1], 1)
    assert Exception.message(error) == "Could not load module Ham.CacheTest.Late."

    write(module, compile(module, "integer"), tmp_dir)
    assert :ok = Ham.validate(module, :id, [1], 1)
    assert {:error, _} = Ham.validate(module, :id, ["a"], "a")
  end

  test "specs, types and callbacks are kept until the cache is cleared", %{tmp_dir: tmp_dir} do
    module = Ham.CacheTest.Recompiled

    write(module, compile(module, "integer"), tmp_dir)
    assert :ok = Ham.validate(module, :id, [1], 1)
    assert :ok = Ham.validate(module, :integer_only, [1], 1)
    assert :ok = Ham.validate(module, :call, [1], 1, behaviours: [module])
    assert {:error, _} = Ham.validate(module, :id, ["a"], "a")

    write(module, compile(module, "binary"), tmp_dir)
    assert :ok = Ham.validate(module, :id, [1], 1)
    assert :ok = Ham.validate(module, :call, [1], 1, behaviours: [module])

    assert :ok = Ham.clear_cache()
    assert :ok = Ham.validate(module, :id, ["a"], "a")
    assert :ok = Ham.validate(module, :call, ["a"], "a", behaviours: [module])
    assert {:error, _} = Ham.validate(module, :id, [1], 1)
    assert {:error, _} = Ham.validate(module, :binary_only, [1], 1)
    assert {:error, _} = Ham.validate(module, :call, [1], 1, behaviours: [module])
  end
end
