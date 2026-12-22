defmodule Ham.Utils do
  @moduledoc false

  # `Foo.Bar` for Elixir modules and `:foo` for Erlang ones
  def module_to_string(module_name), do: inspect(module_name)

  def replace_user_types(type, module_name) do
    type_map(type, fn
      {:user_type, _, name, args} ->
        {:remote_type, 0, [{:atom, 0, module_name}, {:atom, 0, name}, args]}

      other ->
        other
    end)
  end

  @doc """
  Keep the module with each record type in `type`.

  A record type such as `#person{}` doesn't name the module that defines the record, and its
  field types are only in that module's debug info. It must be the last change to a type,
  because `type_map/2` doesn't look inside a record once it's kept with its module.
  """
  def tag_records(type, module_name) do
    type_map(type, fn
      {:type, position, :record, [name | fields]} when is_list(fields) ->
        fields = Enum.map(fields, &tag_records(&1, module_name))
        {:ham_record, module_name, {:type, position, :record, [name | fields]}}

      other ->
        other
    end)
  end

  @doc "Undo `tag_records/2`."
  def untag_records(type) do
    type_map(type, fn
      {:ham_record, _module_name, record} -> record
      other -> other
    end)
  end

  @doc """
  The records that a module defines, with the type of each field in the order of the tuple.

  `source` is the module or its bytecode. A field without a type can have any value.
  """
  @spec fetch_records(module | binary) :: {:ok, %{atom => [{atom, tuple}]}} | :error
  def fetch_records(source) do
    with {:ok, binary} <- object_code(source),
         {:ok, {module, [debug_info: {:debug_info_v1, backend, data}]}} <-
           :beam_lib.chunks(binary, [:debug_info]),
         {:ok, forms} <- backend.debug_info(:erlang_v1, module, data, []) do
      {:ok,
       Map.new(
         for {:attribute, _, :record, {name, fields}} <- forms do
           {name, Enum.map(fields, &record_field/1)}
         end
       )}
    else
      _ -> :error
    end
  end

  defp object_code(module) when is_atom(module) do
    case :code.get_object_code(module) do
      {^module, binary, _path} -> {:ok, binary}
      :error -> :error
    end
  end

  defp object_code(binary) when is_binary(binary), do: {:ok, binary}

  defp record_field({:typed_record_field, field, type}), do: {field_name(field), type}
  defp record_field(field), do: {field_name(field), {:type, 0, :any, []}}

  # With or without a default value
  defp field_name({:record_field, _, {:atom, _, name}}), do: name
  defp field_name({:record_field, _, {:atom, _, name}, _default}), do: name

  def type_map(type, map_fun) do
    case map_fun.(type) do
      {:type, position, name, params} when is_list(params) ->
        {:type, position, name, Enum.map(params, fn param -> type_map(param, map_fun) end)}

      {:user_type, position, name, params} when is_list(params) ->
        {:user_type, position, name, Enum.map(params, fn param -> type_map(param, map_fun) end)}

      {:ann_type, position, [var, ann_type]} ->
        {:ann_type, position, [var, type_map(ann_type, map_fun)]}

      {:remote_type, position, [module_name, name, params]} ->
        {:remote_type, position,
         [module_name, name, Enum.map(params, fn param -> type_map(param, map_fun) end)]}

      other ->
        other
    end
  end

  def check_module_exists(module) do
    Code.ensure_compiled!(module)
  end

  # ordinalize is originally from the Ordinal package
  # https://github.com/andrewhao/ordinal
  # Copyright (c) 2018 Andrew Hao
  @spec ordinalize(non_neg_integer()) :: String.t()
  def ordinalize(number) when is_integer(number) and number >= 0 do
    [to_string(number), suffix(number)]
    |> IO.iodata_to_binary()
  end

  defp suffix(num) when is_integer(num) and num > 100,
    do: rem(num, 100) |> suffix()

  defp suffix(num) when num in 11..13, do: "th"
  defp suffix(num) when num > 10, do: rem(num, 10) |> suffix()
  defp suffix(1), do: "st"
  defp suffix(2), do: "nd"
  defp suffix(3), do: "rd"
  defp suffix(_), do: "th"

  def type_to_string({:type, _, :map_field_exact, [type1, type2]}) do
    "required(#{type_to_string(type1)}) => #{type_to_string(type2)}"
  end

  def type_to_string({:type, _, :map_field_assoc, [type1, type2]}) do
    "optional(#{type_to_string(type1)}) => #{type_to_string(type2)}"
  end

  def type_to_string(type) do
    # We really want to access Code.Typespec.typespec_to_quoted/1 here but it's
    # private... this hack needs to suffice.
    macro =
      {:foo, untag_records(type), []}
      |> Code.Typespec.type_to_quoted()

    macro
    |> Macro.to_string()
    |> String.split("\n")
    |> Enum.map_join(&String.replace(&1, ~r/ +/, " "))
    |> String.split(" :: ", parts: type_parts(macro))
    |> case do
      [_foo, type_string] -> type_string
      [_foo, type_name, type_string] -> "#{type_string} (\"#{type_name}\")"
    end
  end

  defp type_parts(macro) do
    case macro do
      # The type has a name
      {:"::", [], [{:foo, [], []}, {:"::", _, _}]} -> 3
      _ -> 2
    end
  end
end
