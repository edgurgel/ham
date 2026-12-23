defmodule Ham.TypeChecker do
  @moduledoc false
  alias Ham.{Cache, TypeEngine, TypeMatchError, Utils}

  @doc """
  Validate a function call against its typespecs.

  By default the callbacks of `behaviours` are alternatives to the module's own typespecs, and
  a call without any typespec is valid.

  If `strict?` is true there must be a typespec, and the call must satisfy the module's own one
  as well as the callback of every behaviour, including those that the module declares.
  """
  @spec validate(module, atom, [any], any, list(module), boolean) ::
          :ok | {:error, TypeMatchError.t()}
  def validate(module, function_name, args, return_value, behaviours \\ [], strict? \\ false) do
    mfa = {module, function_name, length(args)}
    check(mfa, behaviours, strict?, &match_call(args, return_value, &1))
  end

  @doc "Like `validate/6`, but checks only the arguments."
  @spec validate_args(module, atom, [any], list(module), boolean) ::
          :ok | {:error, TypeMatchError.t()}
  def validate_args(module, function_name, args, behaviours \\ [], strict? \\ false) do
    check({module, function_name, length(args)}, behaviours, strict?, &match_args(args, &1))
  end

  @doc "Like `validate/6`, but checks only the return value."
  @spec validate_return(module, atom, arity, any, list(module), boolean) ::
          :ok | {:error, TypeMatchError.t()}
  def validate_return(
        module,
        function_name,
        arity,
        return_value,
        behaviours \\ [],
        strict? \\ false
      ) do
    mfa = {module, function_name, arity}
    check(mfa, behaviours, strict?, &match_return_value(return_value, &1))
  end

  # `matcher` checks the call, or a part of it, against a single typespec
  defp check({module, function_name, arity} = mfa, behaviours, strict?, matcher)
       when is_atom(module) and is_atom(function_name) and is_integer(arity) and
              is_boolean(strict?) do
    result =
      if strict?,
        do: check_all(mfa, behaviours, matcher),
        else: check_any(mfa, behaviours, matcher)

    with {:error, reasons} <- result, do: {:error, %TypeMatchError{reasons: reasons}}
  end

  defp check_any({module, function_name, arity}, behaviours, matcher) do
    with {:ok, specs} <- fetch_typespecs(module, function_name, arity),
         {:ok, callbacks} <- fetch_behaviours_typespecs(behaviours, function_name, arity) do
      callback_specs = Enum.flat_map(callbacks, fn {_behaviour, specs} -> specs end)
      match_some(callback_specs ++ specs, matcher)
    end
  end

  defp check_all({module, function_name, arity} = mfa, behaviours, matcher) do
    behaviours = Enum.uniq(behaviours ++ declared_behaviours(module))

    with {:ok, specs} <- fetch_typespecs(module, function_name, arity),
         {:ok, callbacks} <- fetch_behaviours_typespecs(behaviours, function_name, arity),
         :ok <- check_typespec_exists(mfa, specs, callbacks) do
      match_all(mfa, specs, callbacks, matcher)
    end
  end

  # The compiler only allows a spec for a function that exists
  defp check_typespec_exists(_mfa, [_ | _], _callbacks), do: :ok

  # A callback says nothing about whether the module implements it
  defp check_typespec_exists({module, function_name, arity} = mfa, [], callbacks) do
    cond do
      not (Code.ensure_loaded?(module) and function_exported?(module, function_name, arity)) ->
        {:error, [{:undefined_function, mfa}]}

      callbacks == [] ->
        {:error, [{:missing_typespec, mfa}]}

      true ->
        :ok
    end
  end

  # `match_all/4`, `match_some/2` and `match_call/3` are public so that the laws in `test/laws`
  # can reach them, because Lynx only translates what a law calls.
  @doc """
  Whether some typespec of the module matches, according to `matcher`, and for each
  `{behaviour, typespecs}` in `callbacks`, some of `typespecs`. Otherwise the reasons of the
  module's typespecs, or those of the first behaviour that has none that match.
  """
  def match_all(mfa, typespecs, callbacks, matcher) do
    with :ok <- match_some(typespecs, matcher), do: check_callbacks(mfa, callbacks, matcher)
  end

  defp check_callbacks({_module, function_name, arity}, callbacks, matcher) do
    Enum.find_value(callbacks, :ok, fn {behaviour, specs} ->
      case match_some(specs, matcher) do
        :ok ->
          nil

        {:error, reasons} ->
          {:error, [{:callback_mismatch, {behaviour, function_name, arity}} | reasons]}
      end
    end)
  end

  @doc """
  Whether some typespec matches, according to `matcher`. Otherwise the reasons of the one with
  the most. Without typespecs there is nothing that could fail.
  """
  def match_some(typespecs, matcher) when is_list(typespecs) do
    typespecs
    |> Enum.reduce_while({:error, []}, fn typespec, {:error, reasons} = result ->
      case matcher.(typespec) do
        :ok ->
          {:halt, :ok}

        {:error, new_reasons} = new_result ->
          {:cont,
           if(length(reasons) >= length(new_reasons),
             do: result,
             else: new_result
           )}
      end
    end)
    |> case do
      {:error, []} -> :ok
      result -> result
    end
  end

  @doc "Match the arguments and the return value of a call against a typespec."
  def match_call(args, return_value, typespec) do
    args_result = match_args(args, typespec)
    return_value_result = match_return_value(return_value, typespec)

    [return_value_result, args_result]
    |> Enum.reduce([], fn result, acc ->
      case result do
        :ok -> acc
        {:error, reasons} -> reasons ++ acc
      end
    end)
    |> case do
      [] -> :ok
      reasons -> {:error, reasons}
    end
  end

  # Typespecs are fetched by arity, so there is a type for each argument.
  #
  # It recurses rather than mapping over the arguments, so that it calls `match_type/2` at the same
  # call depth as `match_return_value/2` does. Every call through a function value takes a level
  # in the proofs, and laws that hold at one depth are simpler.
  defp match_args(args, typespec) do
    {:type, _, :fun, [{:type, _, :product, arg_types}, _]} = typespec
    match_args(args, arg_types, 0, :ok)
  end

  defp match_args([arg | args], [arg_type | arg_types], index, result) do
    result =
      case TypeEngine.match_type(arg, arg_type) do
        :ok ->
          result

        {:error, reasons} ->
          most_reasons(result, [{:arg_type_mismatch, index, arg, arg_type} | reasons])
      end

    match_args(args, arg_types, index + 1, result)
  end

  defp match_args(_args, _arg_types, _index, result), do: result

  defp most_reasons({:error, reasons} = result, new_reasons)
       when length(reasons) >= length(new_reasons),
       do: result

  defp most_reasons(_result, new_reasons), do: {:error, new_reasons}

  defp match_return_value(return_value, typespec) do
    {:type, _, :fun, [_, return_type]} = typespec

    case TypeEngine.match_type(return_value, return_type) do
      {:error, reasons} ->
        {:error, [{:return_type_mismatch, return_value, return_type} | reasons]}

      :ok ->
        :ok
    end
  end

  defp fetch_typespecs(module, function_name, arity) do
    with {:ok, specs} <- fetch_specs(module, :specs, &Code.Typespec.fetch_specs/1) do
      {:ok, Map.get(specs, {function_name, arity}, [])}
    end
  end

  defp fetch_callback_typespecs(module, function_name, arity) do
    with {:ok, specs} <- fetch_specs(module, :callbacks, &Code.Typespec.fetch_callbacks/1) do
      {:ok, Map.get(specs, {function_name, arity}, [])}
    end
  end

  defp fetch_specs(module, key, fetcher) do
    Cache.fetch(module, {key, module}, fn source ->
      case fetcher.(source) do
        {:ok, specs} ->
          {:ok, build_typespecs_map(specs, module)}

        :error ->
          {:error, [{:module_fetch_failure, module}]}
      end
    end)
  end

  defp build_typespecs_map(specs, module) do
    specs
    |> Map.new(fn {function, typespecs} ->
      typespecs =
        typespecs
        |> Enum.map(&guards_to_annotated_types(&1))
        |> Enum.map(&Utils.replace_user_types(&1, module))
        |> Enum.map(&Utils.tag_records(&1, module))

      {name_and_arity(function), typespecs}
    end)
  end

  # `:erlang` names the module in its specs: `-spec erlang:abs(Float) -> float()`
  defp name_and_arity({_module, function_name, arity}), do: {function_name, arity}
  defp name_and_arity({function_name, arity}), do: {function_name, arity}

  defp guards_to_annotated_types({:type, _, :fun, _} = typespec) do
    annotate_vars(typespec, %{})
  end

  defp guards_to_annotated_types(
         {:type, _, :bounded_fun, [{:type, _, :fun, _} = typespec, constraints]}
       ) do
    type_lookup_map =
      constraints
      |> Enum.map(fn {:type, _, :constraint,
                      [{:atom, _, :is_subtype}, [{:var, _, var_name}, type]]} ->
        {var_name, type}
      end)
      |> Enum.into(%{})

    annotate_vars(typespec, type_lookup_map)
  end

  defp annotate_vars(type, type_lookup_map) do
    Utils.type_map(type, fn
      {:var, _, var_name} ->
        {:ann_type, 0, [{:var, 0, var_name}, type_for_var(var_name, type_lookup_map)]}

      other ->
        other
    end)
  end

  # Variables without a constraint, like `elem` in `when elem: var`, can be any type.
  # So can a variable inside its own constraint, like `list` in `when list: [integer | list]`,
  # because it can't be expanded forever.
  defp type_for_var(var_name, type_lookup_map) do
    case Map.pop(type_lookup_map, var_name) do
      {nil, _} -> {:type, 0, :any, []}
      {type, type_lookup_map} -> annotate_vars(type, type_lookup_map)
    end
  end

  # Returns only the behaviours that have such a callback
  defp fetch_behaviours_typespecs(behaviours, function_name, arity) do
    Enum.reduce_while(behaviours, {:ok, []}, fn behaviour, {:ok, acc} ->
      case fetch_callback_typespecs(behaviour, function_name, arity) do
        {:ok, []} -> {:cont, {:ok, acc}}
        {:ok, callback_specs} -> {:cont, {:ok, [{behaviour, callback_specs} | acc]}}
        {:error, reasons} -> {:halt, {:error, reasons}}
      end
    end)
  end

  # Erlang accepts both spellings
  defp declared_behaviours(module) do
    if Code.ensure_loaded?(module) do
      for {name, behaviours} <- module.module_info(:attributes),
          name in [:behaviour, :behavior],
          behaviour <- behaviours,
          do: behaviour
    else
      []
    end
  end
end
