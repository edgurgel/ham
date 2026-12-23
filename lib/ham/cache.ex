defmodule Ham.Cache do
  @moduledoc false

  # Caches what is read from modules, such as their typespecs, until `clear/0`. A module that is
  # recompiled while the VM runs, like with `recompile` in IEx, keeps its previous typespecs.
  #
  # A module without a `.beam` file can only be read if its bytecode was given to
  # `put_bytecode/2`. The file has precedence, because what is defined in memory may be a mock of
  # the actual module.

  @doc """
  Return the cached value or the result of `fetcher`.

  `fetcher` receives what to read the module from: its name or its bytecode, both of which
  `Code.Typespec` accepts. Only `{:ok, value}` is cached. The module may be available next time.
  """
  def fetch(module, key, fetcher) do
    key = {__MODULE__, :value, key}

    with nil <- :persistent_term.get(key, nil) do
      result = module |> source() |> fetcher.()
      if match?({:ok, _}, result), do: :persistent_term.put(key, result)
      result
    end
  end

  @doc "Keep the bytecode of a module, which is used while there is no file for it."
  def put_bytecode(module, bytecode) do
    :persistent_term.put({__MODULE__, :bytecode, module}, bytecode)
  end

  @doc "Forget every cached value. The bytecode given to `put_bytecode/2` is kept."
  def clear do
    for {{__MODULE__, :value, _} = key, _value} <- :persistent_term.get() do
      :persistent_term.erase(key)
    end

    :ok
  end

  defp source(module) do
    case :code.get_object_code(module) do
      {^module, _beam, _path} -> module
      :error -> :persistent_term.get({__MODULE__, :bytecode, module}, module)
    end
  end
end
