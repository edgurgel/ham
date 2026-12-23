defmodule Ham.TypeCheckerLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  # Verifying without a cache may take longer than the default of one minute.
  @moduletag timeout: :timer.minutes(5)

  alias Ham.{TypeChecker, TypeEngine}

  defp proper_list?([_ | rest]), do: proper_list?(rest)
  defp proper_list?(rest), do: rest === []

  # Whether the type accepts the value (`true`), or rejects it with reasons in a proper list
  # (`false`). Anything else is `nil`.
  defp verdict(value, type) do
    case TypeEngine.match_type(value, type) do
      :ok -> true
      {:error, reasons} -> if proper_list?(reasons), do: false, else: nil
      _other -> nil
    end
  end

  defp both(true, true), do: true
  defp both(first, second) when is_boolean(first) and is_boolean(second), do: false
  defp both(_first, _second), do: nil

  # The verdict of each argument, against the type of the parameter in the same position.
  defp args_verdict([arg | args], [type | types]),
    do: both(verdict(arg, type), args_verdict(args, types))

  defp args_verdict([], []), do: true
  defp args_verdict(_args, _types), do: nil

  # Whether a typespec accepts a call, which is when it accepts every argument and the
  # return value, or rejects it. Its parameters must be as many as the arguments.
  defp call_verdict(args, return_value, {:type, _, :fun, [{:type, _, :product, types}, type]}),
    do: both(args_verdict(args, types), verdict(return_value, type))

  defp call_verdict(_args, _return_value, _typespec), do: nil

  # Whether some typespec accepts the call, and those before it reject it.
  defp some_accepts?([typespec | typespecs], args, return_value) do
    case call_verdict(args, return_value, typespec) do
      true -> true
      false -> some_accepts?(typespecs, args, return_value)
      nil -> false
    end
  end

  defp some_accepts?(_typespecs, _args, _return_value), do: false

  # Whether every typespec rejects the call.
  defp all_reject?([typespec | typespecs], args, return_value),
    do:
      call_verdict(args, return_value, typespec) === false and
        all_reject?(typespecs, args, return_value)

  defp all_reject?(typespecs, _args, _return_value), do: typespecs === []

  # Whether the typespecs accept the call: some typespec does, or there are none.
  defp accepted?(typespecs, args, return_value),
    do: typespecs === [] or some_accepts?(typespecs, args, return_value)

  # Whether the typespecs of every behaviour accept the call.
  defp callbacks_accept?([{_behaviour, typespecs} | callbacks], args, return_value),
    do:
      accepted?(typespecs, args, return_value) and
        callbacks_accept?(callbacks, args, return_value)

  defp callbacks_accept?(callbacks, _args, _return_value), do: callbacks === []

  # Whether the typespecs of `behaviour` reject the call, and those of the behaviours before it
  # accept it.
  defp rejected_by?([{name, typespecs} | callbacks], behaviour, args, return_value) do
    case accepted?(typespecs, args, return_value) do
      true ->
        rejected_by?(callbacks, behaviour, args, return_value)

      false ->
        name === behaviour and typespecs !== [] and
          all_reject?(typespecs, args, return_value)
    end
  end

  defp rejected_by?(_callbacks, _behaviour, _args, _return_value), do: false

  defp matcher(args, return_value), do: &TypeChecker.match_call(args, return_value, &1)

  defp match_some(typespecs, args, return_value),
    do: TypeChecker.match_some(typespecs, matcher(args, return_value))

  defp match_all(mfa, typespecs, callbacks, args, return_value),
    do: TypeChecker.match_all(mfa, typespecs, callbacks, matcher(args, return_value))

  # An error with at least one reason, in a proper list.
  defp reports_error?({:error, [_ | reasons]}), do: proper_list?(reasons)
  defp reports_error?(_outcome), do: false

  # An error that names the callback first, followed by at least one reason, in a proper list.
  defp callback_mismatch?({:error, [{:callback_mismatch, callback}, _ | reasons]}, expected),
    do: callback === expected and proper_list?(reasons)

  defp callback_mismatch?(_outcome, _expected), do: false

  laws "type checker" do
    postlude "type_checker"

    cutoff Ham.Cache
    cutoff Ham.Utils
    cutoff Code.Typespec
    cutoff &Ham.TypeEngine.match_improper_list_type/3
    cutoff IO
    cutoff Stream
    cutoff Stream.Reducers
    cutoff ArgumentError
    cutoff Enum.EmptyError
    cutoff Protocol.UndefinedError
    cutoff &Access.get/2
    cutoff &Access.get/3
    cutoff &Kernel.inspect/1
    cutoff &Kernel.inspect/2
    cutoff &:erlang.fun_info/1
    cutoff &:erlang.fun_info/2
    cutoff_impls Enumerable, except: [List, Map]
    cutoff_impls Collectable

    # A function without typespecs can't be called wrongly.
    law no_typespecs(args, return_value),
      ensures: match_some([], args, return_value) === :ok,
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => by cases depth <;> rfl⟩
      """

    # An overloaded spec, such as `@spec f(integer) :: integer` and `@spec f(atom) :: atom`,
    # accepts a call that one of its clauses accepts.
    law overloaded_accepts(typespecs, args, return_value),
      requires: some_accepts?(typespecs, args, return_value),
      ensures: match_some(typespecs, args, return_value) === :ok,
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      refine ⟨bound + 3, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      have accepted := requires (d + bound + 1) (by omega)
      simp only [Lynx.apply, «overloaded_accepts:requires/3»] at accepted
      simp only [Lynx.apply, «overloaded_accepts:ensures/3», «match_some/3», «matcher/2»,
        ← Nat.add_assoc, pure_bind]
      rw [some_accepted (d + bound) typespecs args return_value accepted]
      rfl
      """

    law overloaded_rejects(typespecs, args, return_value),
      requires: typespecs !== [] and all_reject?(typespecs, args, return_value),
      ensures: reports_error?(match_some(typespecs, args, return_value)),
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      refine ⟨bound + 3, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      have known := requires (d + bound + 1) (by omega)
      simp only [Lynx.apply, «overloaded_rejects:requires/3», Lynx.Term.true] at known
      rw [Lynx.Except.andAlso_eq_true] at known
      obtain ⟨some, rejected⟩ := known
      cases typespecs
      case cons spec rest =>
        obtain ⟨first, reasons, step⟩ := all_rejected (d + bound) spec rest args return_value rejected
        simp only [Lynx.apply, «overloaded_rejects:ensures/3», «match_some/3», «matcher/2»,
          ← Nat.add_assoc, pure_bind]
        rw [step]
        simp [«reports_error?/1», proper_list_true]
      case nil => simp [Erlang.erlang.«=/=/2»] at some
      all_goals simp [«all_reject?/3», Erlang.erlang.«=:=/2»] at rejected
      """

    # In strict mode, a call must satisfy the module's own typespecs, and the callbacks of
    # every behaviour. Typespecs that are not there are satisfied.
    law strict_accepts(module, function_name, arity, typespecs, callbacks, args, return_value),
      requires:
        accepted?(typespecs, args, return_value) and
          callbacks_accept?(callbacks, args, return_value),
      ensures:
        match_all({module, function_name, arity}, typespecs, callbacks, args, return_value) ===
          :ok,
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      refine ⟨bound + 4, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      have own := requires (d + bound + 2) (by omega)
      have behaviours := requires (d + bound + 1) (by omega)
      simp only [Lynx.apply, «strict_accepts:requires/7», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at own behaviours
      have matched : Elixir.Ham.TypeChecker.«match_some/2» (at_ (d + bound + 4)) typespecs
          (matcherOf args return_value) = .ok (.atom "ok") :=
        accepted_ok (d + bound + 1) _ _ _ own.1
      simp only [Lynx.apply, «strict_accepts:ensures/7», «match_all/5», «matcher/2»,
        ← Nat.add_assoc, pure_bind, Elixir.Ham.TypeChecker.«match_all/4», matched,
        Lynx.Except.ok_bind,
        callbacks_checked (d + bound) module function_name arity args return_value callbacks
          behaviours.2]
      rfl
      """

    # A call that the module's own typespecs reject is rejected for their reasons.
    law strict_rejects_own(mfa, typespecs, callbacks, args, return_value),
      requires: typespecs !== [] and all_reject?(typespecs, args, return_value),
      ensures:
        reports_error?(match_all(mfa, typespecs, callbacks, args, return_value)) and
          match_all(mfa, typespecs, callbacks, args, return_value) ===
            match_some(typespecs, args, return_value),
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      refine ⟨bound + 3, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      have known := requires (d + bound + 1) (by omega)
      simp only [Lynx.apply, «strict_rejects_own:requires/5», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at known
      obtain ⟨some, rejected⟩ := known
      cases typespecs
      case cons spec rest =>
        obtain ⟨first, reasons, step⟩ :=
          all_rejected (d + bound) spec rest args return_value rejected
        simp only [Lynx.apply, «strict_rejects_own:ensures/5», «match_all/5», «match_some/3»,
          «matcher/2», ← Nat.add_assoc, pure_bind, Elixir.Ham.TypeChecker.«match_all/4», step,
          Lynx.Except.ok_bind]
        simp [«reports_error?/1», proper_list_true, Erlang.erlang.«=:=/2»]
      case nil => simp [Erlang.erlang.«=/=/2»] at some
      all_goals simp [«all_reject?/3», Erlang.erlang.«=:=/2»] at rejected
      """

    # A call that the module's typespecs accept, but the callbacks of a behaviour reject, is
    # rejected because of the first such behaviour.
    law strict_rejects_callback(
          module,
          function_name,
          arity,
          typespecs,
          callbacks,
          behaviour,
          args,
          return_value
        ),
        requires:
          accepted?(typespecs, args, return_value) and
            rejected_by?(callbacks, behaviour, args, return_value),
        ensures:
          callback_mismatch?(
            match_all({module, function_name, arity}, typespecs, callbacks, args, return_value),
            {behaviour, function_name, arity}
          ),
        proof: ~LEAN"""
        obtain ⟨bound, requires⟩ := requires
        refine ⟨bound + 4, fun depth enough => ?_⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
        have own := requires (d + bound + 2) (by omega)
        have behaviours := requires (d + bound + 1) (by omega)
        simp only [Lynx.apply, «strict_rejects_callback:requires/8», Lynx.Term.true,
          Lynx.Except.andAlso_eq_true] at own behaviours
        have matched : Elixir.Ham.TypeChecker.«match_some/2» (at_ (d + bound + 4)) typespecs
            (matcherOf args return_value) = .ok (.atom "ok") :=
          accepted_ok (d + bound + 1) _ _ _ own.1
        obtain ⟨found, first, rest, same, step⟩ :=
          callback_rejected (d + bound) module function_name arity args return_value behaviour
            callbacks behaviours.2
        simp only [Lynx.apply, «strict_rejects_callback:ensures/8», «match_all/5», «matcher/2»,
          ← Nat.add_assoc, pure_bind, Elixir.Ham.TypeChecker.«match_all/4», matched, step,
          Lynx.Except.ok_bind]
        simp [«callback_mismatch?/2», same_callback function_name arity same, proper_list_true]
        """
  end

  test "the laws hold for sample values" do
    integer = {:type, 1, :integer, []}
    atom = {:type, 1, :atom, []}
    fun = fn params, return -> {:type, 1, :fun, [{:type, 1, :product, params}, return]} end

    # Typespecs are fetched by arity, so all of those of a call have the same.
    by_arity = [
      [fun.([], atom), fun.([], integer)],
      [fun.([integer], integer), fun.([atom], atom), fun.([{:type, 1, :list, [atom]}], atom)],
      [fun.([integer, atom], {:type, 1, :union, [integer, atom]}), fun.([atom, integer], atom)]
    ]

    values = [1, :a, "a", [], [:a], [1], {1}]

    checked =
      for {typespecs, arity} <- Enum.with_index(by_arity),
          subsets =
            Enum.uniq(
              for count <- 0..length(typespecs),
                  specs <- [Enum.take(typespecs, count), Enum.take(typespecs, -count)],
                  do: specs
            ),
          specs <- subsets,
          args <- Enum.uniq(for(v <- values, w <- values, do: Enum.take([v, w], arity))),
          return_value <- values do
        assert no_typespecs(args, return_value)
        accepted = some_accepts?(specs, args, return_value)
        rejected = specs != [] and all_reject?(specs, args, return_value)
        if accepted, do: assert(overloaded_accepts(specs, args, return_value))
        if rejected, do: assert(overloaded_rejects(specs, args, return_value))

        if rejected,
          do: assert(strict_rejects_own({M, :f, arity}, specs, [{B, []}], args, return_value))

        strict =
          for first <- subsets, second <- subsets do
            callbacks = [{B1, first}, {B2, second}]
            all = accepted?(specs, args, return_value)
            behaviours = callbacks_accept?(callbacks, args, return_value)

            if all and behaviours,
              do: assert(strict_accepts(M, :f, arity, specs, callbacks, args, return_value))

            by =
              Enum.find([B1, B2], &rejected_by?(callbacks, &1, args, return_value))

            if all and by,
              do:
                assert(
                  strict_rejects_callback(M, :f, arity, specs, callbacks, by, args, return_value)
                )

            {all and behaviours, all and by}
          end

        {accepted, rejected, strict}
      end

    # The laws apply to some of the samples
    assert Enum.any?(checked, &match?({true, false, _}, &1))
    assert Enum.any?(checked, &match?({false, true, _}, &1))
    strict = Enum.flat_map(checked, &elem(&1, 2))
    assert {true, nil} in strict
    assert {false, B1} in strict
    assert {false, B2} in strict
  end
end
