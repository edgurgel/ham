defmodule Ham do
  @moduledoc """
  Ham is a library for rigorous typespec checking for module functions including
  typespecs from implemented behaviours

  ## Options

  All functions accept these options:

    * `:behaviours` - modules whose callbacks are also typespecs of the function. It's
      enough for a call to match one of them, or the function's own typespec.
      Defaults to `[]`.

    * `:strict` - when `true`, a call must match the function's own typespec and also the
      callback of every behaviour. Behaviours that the module declares with `@behaviour`
      are included, so there is no need to list them in `:behaviours`. It's an error if
      there is nothing to check the call against, because the function doesn't exist with
      that arity or has no typespec, not even from a behaviour. Defaults to `false`.
  """

  @doc """
  Apply a module function validating arguments and return value against typespecs

  The function is only called if the arguments are valid.

      iex> Ham.apply(URI, :decode, ["https%3A%2F%2Felixir-lang.org"])
      "https://elixir-lang.org"
      iex> Ham.apply(URI, :char_reserved?, ["a"])
      ** (Ham.TypeMatchError) 1st argument value "a" does not match 1st parameter's type byte().
        Value "a" does not match type 0..255.
  """
  @spec apply(module, atom, [any], Keyword.t()) :: any
  def apply(module, function_name, args, opts \\ []) do
    validate_args!(module, function_name, args, opts)

    return_value = Kernel.apply(module, function_name, args)

    # The arguments are included because the return value must match the same typespec as them
    validate!(module, function_name, args, return_value, opts)

    return_value
  end

  @doc """
  Handy macro to apply a module function validating arguments and return value against typespecs

      iex> Ham.apply(URI.decode("https%3A%2F%2Felixir-lang.org"))
      "https://elixir-lang.org"
      iex> Ham.apply(URI.char_reserved?("a"))
      ** (Ham.TypeMatchError) 1st argument value "a" does not match 1st parameter's type byte().
        Value "a" does not match type 0..255.

  The call can also be to an imported function, or a pipe. Only the last call of a pipe is
  validated:

      iex> "ham%20" |> String.trim() |> URI.decode() |> Ham.apply()
      "ham "

  Functions of the current module must be public and called with the module, as in
  `Ham.apply(__MODULE__.fun(arg))`.
  """
  defmacro apply(call, opts \\ []) do
    call = unpipe(call)
    {module, function_name, args} = decompose!(call, __CALLER__)

    quote do
      unquote(mark_import_as_used(call))
      Ham.apply(unquote(module), unquote(function_name), unquote(args), unquote(opts))
    end
  end

  @doc """
  Validate arguments and return value against typespecs.

      iex> Ham.validate(URI, :char_reserved?, [?a], true)
      :ok

  A call without typespecs is valid, unless it's strict:

      iex> Ham.validate(URI, :unknown, [?a], true)
      :ok
      iex> {:error, error} = Ham.validate(URI, :unknown, [?a], true, strict: true)
      iex> Exception.message(error)
      "Function URI.unknown/1 is undefined or private."
  """
  @spec validate(module, atom, [any], any, Keyword.t()) :: :ok | {:error, Ham.TypeMatchError.t()}
  def validate(module, function_name, args, return_value, opts \\ []) do
    {behaviours, strict?} = parse(opts)

    Ham.TypeChecker.validate(module, function_name, args, return_value, behaviours, strict?)
  end

  @doc """
  Validate arguments and return value against typespecs

      iex> Ham.validate!(URI, :char_reserved?, ["a"], true)
      ** (Ham.TypeMatchError) 1st argument value "a" does not match 1st parameter's type byte().
        Value "a" does not match type 0..255.
  """
  @spec validate!(module, atom, [any], any, Keyword.t()) :: :ok | no_return
  def validate!(module, function_name, args, return_value, opts \\ []) do
    raise_error(validate(module, function_name, args, return_value, opts))
  end

  @doc """
  Validate only the arguments against typespecs, for example before calling the function.

      iex> Ham.validate_args(URI, :char_reserved?, [?a])
      :ok
  """
  @spec validate_args(module, atom, [any], Keyword.t()) :: :ok | {:error, Ham.TypeMatchError.t()}
  def validate_args(module, function_name, args, opts \\ []) do
    {behaviours, strict?} = parse(opts)

    Ham.TypeChecker.validate_args(module, function_name, args, behaviours, strict?)
  end

  @doc """
  Validate only the arguments against typespecs, for example before calling the function.

      iex> Ham.validate_args!(URI, :char_reserved?, ["a"])
      ** (Ham.TypeMatchError) 1st argument value "a" does not match 1st parameter's type byte().
        Value "a" does not match type 0..255.
  """
  @spec validate_args!(module, atom, [any], Keyword.t()) :: :ok | no_return
  def validate_args!(module, function_name, args, opts \\ []) do
    raise_error(validate_args(module, function_name, args, opts))
  end

  @doc """
  Validate only the return value of a function with the given arity against typespecs.

  If the function has many typespecs, the return value can match any of them. Use `validate/5`
  when the arguments are known, so that both must match the same typespec.

      iex> Ham.validate_return(URI, :char_reserved?, 1, true)
      :ok
  """
  @spec validate_return(module, atom, arity, any, Keyword.t()) ::
          :ok | {:error, Ham.TypeMatchError.t()}
  def validate_return(module, function_name, arity, return_value, opts \\ []) do
    {behaviours, strict?} = parse(opts)

    Ham.TypeChecker.validate_return(
      module,
      function_name,
      arity,
      return_value,
      behaviours,
      strict?
    )
  end

  @doc """
  Validate only the return value of a function with the given arity against typespecs.

  See `validate_return/5`.

      iex> Ham.validate_return!(URI, :char_reserved?, 1, :yes)
      ** (Ham.TypeMatchError) Returned value :yes does not match type boolean().
        Value :yes does not match type true | false.
  """
  @spec validate_return!(module, atom, arity, any, Keyword.t()) :: :ok | no_return
  def validate_return!(module, function_name, arity, return_value, opts \\ []) do
    raise_error(validate_return(module, function_name, arity, return_value, opts))
  end

  @doc """
  Forget the typespecs that Ham has read.

  Ham reads the typespecs of a module once and keeps them while the VM runs. Call this after a
  module is recompiled in a running system, such as with `recompile` in IEx, so that calls are
  validated against its new typespecs.

      iex> Ham.clear_cache()
      :ok
  """
  @spec clear_cache() :: :ok
  def clear_cache, do: Ham.Cache.clear()

  defp parse(opts), do: {Keyword.get(opts, :behaviours, []), Keyword.get(opts, :strict, false)}

  defp raise_error(:ok), do: :ok
  defp raise_error({:error, error}), do: raise(error)

  # Pipes in the first argument are left for the compiler
  defp unpipe({:|>, _, [left, right]}), do: Macro.pipe(left, right, 0)
  defp unpipe(call), do: call

  defp decompose!(call, env) do
    case Macro.decompose_call(call) do
      {module, function_name, args} ->
        {module, function_name, args}

      # Variables are also decomposed, as a call without arguments
      {name, args} when is_list(elem(call, 2)) ->
        if Keyword.has_key?(Kernel.SpecialForms.__info__(:macros), name),
          do: invalid_call!(call, "expected a function call such as Mod.fun(arg)"),
          else: {imported_module!(name, args, call, env), name, args}

      _ ->
        invalid_call!(call, "expected a function call such as Mod.fun(arg)")
    end
  end

  defp imported_module!(name, args, call, env) do
    arity = length(args)

    case Macro.Env.lookup_import(env, {name, arity}) do
      [{:function, module} | _] ->
        module

      [{:macro, module} | _] ->
        invalid_call!(call, "#{inspect(module)}.#{name}/#{arity} is a macro")

      [] ->
        invalid_call!(
          call,
          "#{name}/#{arity} is not imported. " <>
            "If it is a public function of this module, call it as __MODULE__.#{name}"
        )
    end
  end

  defp invalid_call!(call, reason) do
    raise ArgumentError, "invalid call #{Macro.to_string(call)}: #{reason}"
  end

  # The call to an imported function is replaced by a call to its module, so without this the
  # compiler would warn that the import is unused
  defp mark_import_as_used({name, meta, args}) when is_atom(name) do
    quote do: _ = &(unquote({name, meta, nil}) / unquote(length(args)))
  end

  defp mark_import_as_used(_call), do: nil
end
