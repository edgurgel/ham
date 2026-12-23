defmodule Ham.UtilsLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  # Verifying without a cache may take longer than the default of one minute.
  @moduletag timeout: :timer.minutes(5)

  alias Ham.Utils

  # English ordinals: 11, 12 and 13 take "th", whatever the hundreds are, and
  # every other number follows its last digit.
  defp ordinal_suffix(number) do
    cond do
      rem(number, 100) in [11, 12, 13] -> "th"
      rem(number, 10) == 1 -> "st"
      rem(number, 10) == 2 -> "nd"
      rem(number, 10) == 3 -> "rd"
      true -> "th"
    end
  end

  laws "ordinalize" do
    cutoff_impls String.Chars, except: [Integer]
    termination_suffix &Ham.Utils.suffix/1, ~LEAN"partial_fixpoint"

    law ordinalize_follows_english(number),
      requires: is_integer(number) and number >= 0,
      ensures: Utils.ordinalize(number) === Integer.to_string(number) <> ordinal_suffix(number),
      proof: ~LEAN"""
      cases number <;> simp [«ordinalize_follows_english:requires/1»] at requires
      rename_i n
      -- Each clause of suffix/1, as an equation over integers.
      have teen (n : Int) (low : 11 ≤ n) (high : n ≤ 13) :
          Elixir.Ham.Utils.«suffix/1» (.integer n) =
            .ok (.bitstring ⟨#[116, 104]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
        rw [Elixir.Ham.Utils.«suffix/1».eq_def]
        simp [low, high, show ¬ 100 < n by omega]
      have hundreds (n : Int) (low : 100 < n) :
          Elixir.Ham.Utils.«suffix/1» (.integer n) =
            Elixir.Ham.Utils.«suffix/1» (.integer (n % 100)) := by
        rw [Elixir.Ham.Utils.«suffix/1».eq_def]
        simp [low, show 0 ≤ n by omega]
      have tens (n : Int) (low : 13 < n) (high : n ≤ 100) :
          Elixir.Ham.Utils.«suffix/1» (.integer n) =
            Elixir.Ham.Utils.«suffix/1» (.integer (n % 10)) := by
        rw [Elixir.Ham.Utils.«suffix/1».eq_def]
        simp [show 0 ≤ n by omega, show ¬ 100 < n by omega, show ¬ n ≤ 13 by omega,
          show 10 < n by omega]
      have digit (n : Int) (low : 0 ≤ n) (high : n ≤ 10) :
          Elixir.Ham.Utils.«suffix/1» (.integer n) = «ordinal_suffix/1» (.integer n) := by
        have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
            n = 9 ∨ n = 10 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [Elixir.Ham.Utils.«suffix/1».eq_def]; simp [«ordinal_suffix/1», Lynx.Term.isMember])
      -- The specification depends only on the last two digits.
      have periodic (n : Int) (low : 0 ≤ n) :
          «ordinal_suffix/1» (.integer (n % 100)) = «ordinal_suffix/1» (.integer n) := by
        simp [«ordinal_suffix/1», low, show 0 ≤ n % 100 by omega,
          show n % 100 % 10 = n % 10 by omega]
      have lastDigit (n : Int) (low : 13 < n) (high : n ≤ 100) :
          «ordinal_suffix/1» (.integer (n % 10)) = «ordinal_suffix/1» (.integer n) := by
        simp [«ordinal_suffix/1», show 0 ≤ n by omega, show 0 ≤ n % 10 by omega,
          show n % 10 % 100 ≠ 11 by omega, show n % 10 % 100 ≠ 12 by omega,
          show n % 10 % 100 ≠ 13 by omega, show n % 100 ≠ 11 by omega,
          show n % 100 ≠ 12 by omega, show n % 100 ≠ 13 by omega]
      have small (n : Int) (low : 0 ≤ n) (high : n ≤ 100) :
          Elixir.Ham.Utils.«suffix/1» (.integer n) = «ordinal_suffix/1» (.integer n) := by
        by_cases ones : n ≤ 10
        · exact digit n low ones
        by_cases teens : n ≤ 13
        · have : n = 11 ∨ n = 12 ∨ n = 13 := by omega
          rw [teen n (by omega) teens]
          rcases this with rfl | rfl | rfl <;> simp [«ordinal_suffix/1»]
        · rw [tens n (by omega) high, digit _ (by omega) (by omega), lastDigit n (by omega) high]
      have suffix (n : Int) (low : 0 ≤ n) :
          Elixir.Ham.Utils.«suffix/1» (.integer n) = «ordinal_suffix/1» (.integer n) := by
        by_cases high : n ≤ 100
        · exact small n low high
        · rw [hundreds n (by omega), small _ (by omega) (by omega), periodic n low]
      -- The specification always returns one of four binaries.
      have binary : ∃ bytes, «ordinal_suffix/1» (.integer n) =
          .ok (.bitstring bytes 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
        simp only [«ordinal_suffix/1», Erlang.erlang.«rem/2_nonneg» n _ requires (by decide : (100 : Int) ≠ 0),
          Erlang.erlang.«rem/2_nonneg» n _ requires (by decide : (10 : Int) ≠ 0)]
        by_cases a : n % 100 = 11 <;> by_cases b : n % 100 = 12 <;> by_cases c : n % 100 = 13 <;>
          by_cases d : n % 10 = 1 <;> by_cases e : n % 10 = 2 <;> by_cases f : n % 10 = 3 <;>
          simp [a, b, c, d, e, f]
      obtain ⟨bytes, spec⟩ := binary
      have decimal : Elixir.String.Chars.«to_string/1» (.integer n) =
          Erlang.erlang.«integer_to_binary/1» (.integer n) := by
        simp [Elixir.String.Chars.«to_string/1», Elixir.String.Chars.«impl_for!/1»,
          Elixir.String.Chars.«impl_for/1», Elixir.String.Chars.Integer.«to_string/1»]
      have last (b : ByteArray) : Erlang.erlang.«iolist_to_binary/1»
          (.cons (.bitstring b 0 (Lynx.Term.Bitstring.valid_aligned _)) .nil) =
            .ok (.bitstring b 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
        have returned := Erlang.erlang.iolist_to_binary_join _ _ b _
          (Erlang.erlang.iolist_to_binary_binary b) Erlang.erlang.iolist_to_binary_nil
        simpa [show b ++ ByteArray.mk #[] = b from ByteArray.append_empty] using returned
      have joined (a b : ByteArray) := Erlang.erlang.iolist_to_binary_join _ _ a b
        (Erlang.erlang.iolist_to_binary_binary a) (last b)
      simp [«ordinalize_follows_english:ensures/1», Elixir.Ham.Utils.«ordinalize/1», requires,
        decimal, suffix n requires, spec, Erlang.erlang.«integer_to_binary/1», joined,
        Lynx.Term.Bitstring.binarySegment_aligned, Lynx.Term.Bitstring.append, Except.bind]
      """
  end

  # Whether a user type is anywhere in the term.
  defp user_type?({:user_type, _, _, _}), do: true
  defp user_type?(tuple) when is_tuple(tuple), do: user_type?(Tuple.to_list(tuple))
  defp user_type?([term | terms]), do: user_type?(term) or user_type?(terms)
  defp user_type?(_term), do: false

  # The types that `type_map/2` walks. It descends into the parameters, which must be
  # proper lists, and into annotated types. It leaves every other term, such as an atom
  # or a variable, as it is, so those may hold no user type.
  defp type?({:type, anno, name, params}) when is_list(params),
    do: leaf?(anno) and leaf?(name) and types?(params)

  defp type?({:user_type, anno, name, params}),
    do: leaf?(anno) and leaf?(name) and types?(params)

  defp type?({:ann_type, anno, [var, type]}),
    do: leaf?(anno) and leaf?(var) and type?(type)

  defp type?({:remote_type, anno, [module, name, params]}),
    do: leaf?(anno) and leaf?(module) and leaf?(name) and types?(params)

  defp type?(type), do: leaf?(type)

  defp types?([type | types]), do: type?(type) and types?(types)
  defp types?(types), do: types === []

  defp leaf?(term), do: not user_type?(term)

  laws "replace_user_types" do
    postlude "utils"
    cutoff_impls Enumerable, except: [List]

    # The list of a tuple's elements is smaller than the tuple.
    termination_suffix &__MODULE__.user_type?/1, ~LEAN"""
    termination_by sizeOf _0
    decreasing_by
      all_goals simp_all [Erlang.erlang.«tuple_to_list/1»]
      all_goals try omega
      have sizes (l : List Lynx.Term) : sizeOf (Lynx.Term.list l) = sizeOf l := by
        induction l with
        | nil => rfl
        | cons h t ih => simp [ih]
      have array (a : Array Lynx.Term) : sizeOf a = 1 + sizeOf a.toList := by
        cases a; simp
      rename_i returned
      rw [← returned, sizes, array]
      omega
    """

    law unchanged_without_user_types(type, module),
      requires: type?(type) and not user_type?(type),
      ensures: Utils.replace_user_types(type, module) === type,
      proof: ~LEAN"""
      simp only [«unchanged_without_user_types:requires/2», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      have ct : clean type := (leaf_clean type).1 requires.2
      obtain ⟨r, ⟨n, walked⟩, _, same⟩ := (walks module _ type rfl).1 requires.1
      refine ⟨n, fun depth enough => ?_⟩
      simp only [Lynx.apply_eq, «unchanged_without_user_types:ensures/2»,
        Elixir.Ham.Utils.«replace_user_types/2», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
      rw [walked depth enough, same ct]
      simp
      """

    law replaces_every_user_type(type, module),
      requires: type?(type) and is_atom(module),
      ensures: not user_type?(Utils.replace_user_types(type, module)),
      proof: ~LEAN"""
      simp only [«replaces_every_user_type:requires/2», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨typed, atom⟩ := requires
      have cm : clean module := by
        cases module <;> simp [Erlang.erlang.«is_atom/1», Lynx.Term.true] at atom
        exact clean_atom _
      obtain ⟨r, ⟨n, walked⟩, good, _⟩ := (walks module _ type rfl).1 typed
      refine ⟨n, fun depth enough => ?_⟩
      simp only [Lynx.apply_eq, «replaces_every_user_type:ensures/2»,
        Elixir.Ham.Utils.«replace_user_types/2», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
      have cr := (clean_iff r).1 (good cm).2
      rw [walked depth enough]
      simp [cr, Erlang.erlang.«not/1»]
      """

    law replacing_twice(type, module),
      requires: type?(type) and is_atom(module),
      ensures:
        Utils.replace_user_types(Utils.replace_user_types(type, module), module) ===
          Utils.replace_user_types(type, module),
      proof: ~LEAN"""
      simp only [«replacing_twice:requires/2», Lynx.Term.true,
        Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨typed, atom⟩ := requires
      have cm : clean module := by
        cases module <;> simp [Erlang.erlang.«is_atom/1», Lynx.Term.true] at atom
        exact clean_atom _
      obtain ⟨r, ⟨n, walked⟩, good, _⟩ := (walks module _ type rfl).1 typed
      obtain ⟨tr, cr⟩ := good cm
      obtain ⟨r', ⟨n', again⟩, _, same⟩ := (walks module _ r rfl).1 tr
      refine ⟨max n n', fun depth enough => ?_⟩
      simp only [Lynx.apply_eq, «replacing_twice:ensures/2»,
        Elixir.Ham.Utils.«replace_user_types/2», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
      rw [walked depth (by omega)]
      simp only [Lynx.Except.ok_bind]
      rw [again depth (by omega), same cr]
      simp
      """
  end

  test "the laws hold for sample values" do
    for number <- Enum.concat(0..125, [1000, 1011, 1012, 1013, 1021, 1102, 1111, 1_000_003]) do
      assert ordinalize_follows_english(number)
    end

    line = {1, 2}
    user = {:user_type, line, :t, [{:var, line, :a}]}
    list = {:type, line, :list, [user]}
    map = {:type, line, :map, [{:type, line, :map_field_exact, [{:atom, line, :key}, user]}]}

    types = [
      {:type, line, :integer, []},
      {:type, line, :map, :any},
      {:type, line, :union, [user, {:atom, line, :ok}, list]},
      {:user_type, line, :t, [list, {:user_type, line, :u, []}]},
      {:ann_type, line, [{:var, line, :name}, user]},
      {:remote_type, line, [{:atom, line, String}, {:atom, line, :t}, [user, map]]},
      {:type, line, :fun, [{:type, line, :product, [user]}, list]},
      {:type, line, :range, [{:integer, line, 1}, {:op, line, :-, {:integer, line, 1}}]},
      {:var, line, :_},
      map
    ]

    for type <- types, module <- [Ham, :lists] do
      assert type?(type)
      assert replaces_every_user_type(type, module)
      assert replacing_twice(type, module)
      assert user_type?(type) or unchanged_without_user_types(type, module)
    end

    # Each kind of term that the walk leaves as it is, with a user type inside.
    for type <- [
          {:type, line, :tuple, user},
          {:type, line, :union, [user | user]},
          {:type, user, :atom, []},
          {:ann_type, line, [user, user]},
          {:remote_type, line, [user, {:atom, line, :t}, []]},
          {:op, line, :-, user}
        ] do
      refute type?(type)
    end
  end
end
