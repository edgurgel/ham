defmodule Ham.TypeEngineLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  # Verifying without a cache may take longer than the default of one minute.
  @moduletag timeout: :timer.minutes(5)

  alias Ham.TypeEngine

  defp accepts?(value, type), do: TypeEngine.match_type(value, type) === :ok

  # Whether some type accepts the value, and those before it reject the value
  # rather than raising.
  defp accepts_some?(value, [type | types]) do
    case TypeEngine.match_type(value, type) do
      :ok -> true
      {:error, _reasons} -> accepts_some?(value, types)
    end
  end

  defp accepts_some?(_value, []), do: false

  defp proper_list?([_ | rest]), do: proper_list?(rest)
  defp proper_list?(rest), do: rest === []

  # Whether every type rejects the value, with reasons in a proper list.
  defp rejects_all?(value, [type | types]) do
    case TypeEngine.match_type(value, type) do
      :ok -> false
      {:error, reasons} -> proper_list?(reasons) and rejects_all?(value, types)
    end
  end

  defp rejects_all?(_value, []), do: true

  # Whether the value is a proper list of elements that the type accepts.
  defp accepts_all?([elem | rest], type) do
    case TypeEngine.match_type(elem, type) do
      :ok -> accepts_all?(rest, type)
      {:error, _reasons} -> false
    end
  end

  defp accepts_all?(rest, _type), do: rest === []

  # Whether there is a type for each element, which accepts it.
  defp accepts_each?([elem | elems], [type | types]) do
    case TypeEngine.match_type(elem, type) do
      :ok -> accepts_each?(elems, types)
      {:error, _reasons} -> false
    end
  end

  defp accepts_each?(elems, types), do: elems === [] and types === []

  # Whether matching returned what its spec says, with at least one reason.
  defp reports?(:ok), do: true
  defp reports?({:error, [_ | reasons]}), do: proper_list?(reasons)
  defp reports?(_outcome), do: false

  # Whether a type accepted a value, when it reported as `reports?/1` says. Raises otherwise.
  defp verdict(outcome) do
    true = reports?(outcome)
    outcome === :ok
  end

  # Whether the fields of a map type are as the compiler stores them, and no two of the same
  # kind have the same types, which the engine would count as one field.
  defp fields?([{:type, _, kind, [_key_type, _value_type] = types} | fields])
       when kind in [:map_field_exact, :map_field_assoc],
       do: not repeated?(kind, types, fields) and fields?(fields)

  defp fields?(fields), do: fields === []

  defp repeated?(kind, types, [{:type, _, other_kind, other_types} | fields]),
    do: (kind === other_kind and types === other_types) or repeated?(kind, types, fields)

  defp repeated?(_kind, _types, []), do: false

  # The engine checks a map whose `__struct__` is an atom as a struct.
  defp struct?(%{__struct__: name}), do: is_atom(name)
  defp struct?(_value), do: false

  # Whether the key and the value of an entry match the types of a field. Both are
  # matched, as the engine does.
  defp field_matches?({key, value}, {:type, _, kind, [key_type, value_type]})
       when kind in [:map_field_exact, :map_field_assoc] do
    key_matches = verdict(TypeEngine.match_type(key, key_type))
    value_matches = verdict(TypeEngine.match_type(value, value_type))
    key_matches and value_matches
  end

  # Whether some field matches the entry. Every field is matched, as the engine does.
  defp some_field_matches?(entry, [field | fields]) do
    matches = field_matches?(entry, field)
    others = some_field_matches?(entry, fields)
    matches or others
  end

  defp some_field_matches?(_entry, []), do: false

  # Whether some entry matches the field.
  defp some_entry_matches?([entry | entries], field),
    do: field_matches?(entry, field) or some_entry_matches?(entries, field)

  defp some_entry_matches?([], _field), do: false

  # Whether some entry matches each required field.
  defp required_matched?([{:type, _, :map_field_exact, _} = field | fields], entries),
    do: some_entry_matches?(entries, field) and required_matched?(fields, entries)

  defp required_matched?([_optional | fields], entries), do: required_matched?(fields, entries)
  defp required_matched?([], _entries), do: true

  # Whether some field matches each entry. The engine stops at the first entry that no
  # field matches, and so does this.
  defp entries_matched?([entry | entries], fields),
    do: some_field_matches?(entry, fields) and entries_matched?(entries, fields)

  defp entries_matched?([], _fields), do: true

  # Whether the entries of a map match the fields of a map type: some field matches each
  # entry, and some entry each required field.
  defp fields_accept?(entries, fields),
    do: entries_matched?(entries, fields) and required_matched?(fields, entries)

  # The types that the fields of a map type give `__struct__`, and the other fields.
  defp struct_types([{:type, _, :map_field_exact, [{:atom, _, :__struct__}, type]} | fields]),
    do: [type | struct_types(fields)]

  defp struct_types([_field | fields]), do: struct_types(fields)
  defp struct_types([]), do: []

  defp other_fields([{:type, _, :map_field_exact, [{:atom, _, :__struct__}, _]} | fields]),
    do: other_fields(fields)

  defp other_fields([field | fields]), do: [field | other_fields(fields)]
  defp other_fields([]), do: []

  # Whether each type accepts the name of the struct.
  defp name_accepted?(%{__struct__: name} = struct, [type | types]),
    do: verdict(TypeEngine.match_type(name, type)) and name_accepted?(struct, types)

  defp name_accepted?(_struct, []), do: true

  # Constant expressions of integers. Those with `div` and `rem` may divide by zero.
  defp constant?({:integer, _, integer}), do: is_integer(integer)
  defp constant?({:char, _, char}), do: is_integer(char)
  defp constant?({:op, _, name, a}) when name in [:+, :-, :bnot], do: constant?(a)

  defp constant?({:op, _, name, a, b})
       when name in [:+, :-, :*, :band, :bor, :bxor, :bsl, :bsr],
       do: constant?(a) and constant?(b)

  defp constant?(_type), do: false

  @without_arguments ~w(any arity atom binary bitstring bool boolean byte char dynamic float fun
    function identifier integer list map mfa module neg_integer nil no_return node non_neg_integer
    none nonempty_binary nonempty_bitstring nonempty_list nonempty_string number pid port
    pos_integer reference string term timeout tuple)a

  # Well-formed types, except for those that reach a cutoff. See "Cutoffs" in the README.
  defp covered?({:type, _, name, []}), do: name in @without_arguments
  defp covered?({:type, _, name, :any}), do: name in [:map, :tuple]
  defp covered?({:type, _, :tuple, types}), do: all_covered?(types)
  defp covered?({:type, _, :map, fields}), do: covered_fields?(fields)
  # The compiler never stores a union without members, which raises `Enum.EmptyError`.
  defp covered?({:type, _, :union, [type | types]}), do: covered?(type) and all_covered?(types)
  defp covered?({:type, _, :list, [type]}), do: covered?(type)
  defp covered?({:type, _, :nonempty_list, [type]}), do: covered?(type)
  defp covered?({:type, _, :range, [low, high]}), do: constant?(low) and constant?(high)
  defp covered?({:type, _, :binary, [size, unit]}), do: constant?(size) and constant?(unit)
  defp covered?({:type, _, :fun, [{:type, _, :any}, _return_type]}), do: true
  # A record is only checked with the module that defines it, which reaches `Ham.Cache`.
  # Without it, it's an unknown type.
  defp covered?({:type, _, :record, [{:atom, _, _name} | _fields]}), do: true
  defp covered?({:ann_type, _, [_name, type]}), do: covered?(type)
  defp covered?({:var, _, _name}), do: true
  defp covered?({:user_type, _, _name, _args}), do: true
  defp covered?({:atom, _, atom}), do: is_atom(atom)

  defp covered?({:remote_type, _, [{:atom, _, :elixir}, {:atom, _, name}, []]}),
    do: name in [:charlist, :keyword, :nonempty_charlist, :struct]

  defp covered?({:remote_type, _, [{:atom, _, :elixir}, {:atom, _, name}, [type]]}),
    do: name in [:as_boolean, :keyword] and covered?(type)

  defp covered?(type), do: constant?(type)

  defp all_covered?([type | types]), do: covered?(type) and all_covered?(types)
  defp all_covered?(types), do: types === []

  # The compiler stores no other kind of field, which would raise `FunctionClauseError`.
  defp covered_fields?([{:type, _, name, [key, value]} | fields])
       when name in [:map_field_exact, :map_field_assoc],
       do: covered?(key) and covered?(value) and covered_fields?(fields)

  defp covered_fields?(fields), do: fields === []

  defp range(low, high, line),
    do: {:type, line, :range, [bound(low, line), bound(high, line)]}

  # The compiler stores negative integers as the negation of a positive one.
  defp bound(integer, line) when integer < 0,
    do: {:op, line, :-, {:integer, line, -integer}}

  defp bound(integer, line), do: {:integer, line, integer}

  defp bits_range(bits, line) do
    one = {:integer, line, 1}
    high = {:op, line, :-, {:op, line, :bsl, one, {:integer, line, bits}}, one}
    {:type, line, :range, [{:integer, line, 0}, high]}
  end

  defp sized(size, unit, line),
    do: {:type, line, :binary, [{:integer, line, size}, {:integer, line, unit}]}

  # Types whose checks only look at the constructor of the value evaluate.
  @evaluate ~LEAN"""
  refine ⟨8, fun depth enough => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
  cases value <;> rfl
  """

  laws "type engine" do
    postlude "type_engine"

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

    law any_type(value, line),
      ensures: accepts?(value, {:type, line, :any, []}) === true,
      proof: @evaluate

    law term_type(value, line),
      ensures: accepts?(value, {:type, line, :term, []}) === true,
      proof: @evaluate

    law dynamic_type(value, line),
      ensures: accepts?(value, {:type, line, :dynamic, []}) === true,
      proof: @evaluate

    # Any name that is not a built-in type would do.
    law unknown_type(value, line),
      ensures: accepts?(value, {:type, line, :unknown, []}) === false,
      proof: @evaluate

    law none_type(value, line),
      ensures: accepts?(value, {:type, line, :none, []}) === false,
      proof: @evaluate

    law no_return_type(value, line),
      ensures: accepts?(value, {:type, line, :no_return, []}) === false,
      proof: @evaluate

    law atom_type(value, line),
      ensures: accepts?(value, {:type, line, :atom, []}) === is_atom(value),
      proof: @evaluate

    law module_type(value, line),
      ensures: accepts?(value, {:type, line, :module, []}) === is_atom(value),
      proof: @evaluate

    law node_type(value, line),
      ensures: accepts?(value, {:type, line, :node, []}) === is_atom(value),
      proof: @evaluate

    law pid_type(value, line),
      ensures: accepts?(value, {:type, line, :pid, []}) === is_pid(value),
      proof: @evaluate

    law port_type(value, line),
      ensures: accepts?(value, {:type, line, :port, []}) === is_port(value),
      proof: @evaluate

    law reference_type(value, line),
      ensures: accepts?(value, {:type, line, :reference, []}) === is_reference(value),
      proof: @evaluate

    law float_type(value, line),
      ensures: accepts?(value, {:type, line, :float, []}) === is_float(value),
      proof: @evaluate

    law integer_type(value, line),
      ensures: accepts?(value, {:type, line, :integer, []}) === is_integer(value),
      proof: @evaluate

    law number_type(value, line),
      ensures: accepts?(value, {:type, line, :number, []}) === is_number(value),
      proof: @evaluate

    law identifier_type(value, line),
      ensures:
        accepts?(value, {:type, line, :identifier, []}) ===
          (is_pid(value) or is_port(value) or is_reference(value)),
      proof: @evaluate

    law boolean_type(value, line),
      ensures: accepts?(value, {:type, line, :boolean, []}) === is_boolean(value),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      cases value
      case atom name =>
        by_cases yes : name = "true"
        · subst yes; rfl
        by_cases no : name = "false"
        · subst no; rfl
        have rejects (other : String) (differs : name ≠ other) :
            Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 5)) (.atom name)
              (.tuple #[.atom "atom", .integer 0, .atom other]) =
                .ok (mismatch (.atom name) (.tuple #[.atom "atom", .integer 0, .atom other])) := by
          rw [atom_step (d + 4)]
          simp [Erlang.erlang.«==/2», differs, Elixir.Ham.TypeEngine.«type_mismatch/2»]
        obtain ⟨_, _, rejected⟩ := union_rejects (d + 4) (.atom name) (.integer 0)
          (.tuple #[.atom "atom", .integer 0, .atom "true"])
          [.tuple #[.atom "atom", .integer 0, .atom "false"]]
          (List.forall_mem_cons.mpr
            ⟨⟨_, rejects "true" yes⟩, List.forall_mem_singleton.mpr ⟨_, rejects "false" no⟩⟩)
        simp only [Lynx.apply, «boolean_type:ensures/2», «accepts?/2», boolean_step (d + 7)]
        simp [show d + 7 = d + 4 + 3 from rfl, rejected, Erlang.erlang.«is_boolean/1», yes, no]
      all_goals rfl
      """

    law timeout_type(value, line),
      ensures:
        accepts?(value, {:type, line, :timeout, []}) ===
          (value === :infinity or (is_integer(value) and value >= 0)),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      have rejects (infinite : value ≠ .atom "infinity")
          (counted : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 5)) value
            (basic "non_neg_integer" (.integer 0)) =
              .ok (mismatch value (basic "non_neg_integer" (.integer 0)))) :
          ∃ items, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 8)) value (basic "timeout" line) =
            .ok (.tuple items) := by
        rw [timeout_step (d + 7)]
        have other : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 5)) value
            (.tuple #[.atom "atom", .integer 0, .atom "infinity"]) =
              .ok (mismatch value (.tuple #[.atom "atom", .integer 0, .atom "infinity"])) := by
          rw [atom_step (d + 4)]
          simp [Erlang.erlang.«==/2», infinite, Elixir.Ham.TypeEngine.«type_mismatch/2»]
        obtain ⟨_, _, rejected⟩ := union_rejects (d + 4) value (.integer 0)
          (.tuple #[.atom "atom", .integer 0, .atom "infinity"])
          [basic "non_neg_integer" (.integer 0)]
          (List.forall_mem_cons.mpr ⟨⟨_, other⟩, List.forall_mem_singleton.mpr ⟨_, counted⟩⟩)
        exact ⟨_, rejected⟩
      simp only [Lynx.apply, «timeout_type:ensures/2», «accepts?/2»]
      cases value
      case atom name =>
        by_cases infinite : name = "infinity"
        · subst infinite; rfl
        obtain ⟨items, rejected⟩ := rejects (by simpa using infinite) rfl
        simp [rejected, Erlang.erlang.«=:=/2», infinite]
      case integer n =>
        by_cases counted : 0 ≤ n
        · have accepted := union_accepts (d + 5) (.integer n) (.integer 0) (.list
              [.tuple #[.atom "atom", .integer 0, .atom "infinity"],
                basic "non_neg_integer" (.integer 0)]) (by
            simp [«accepts_some?/2», atom_step (d + 4), non_neg_integer_step (d + 4),
              Erlang.erlang.«==/2», Elixir.Ham.TypeEngine.«type_mismatch/2», counted, Lynx.Term.true])
          simp [timeout_step (d + 7), accepted, Erlang.erlang.«=:=/2», counted]
        · obtain ⟨items, rejected⟩ := rejects (by simp) (by
            rw [non_neg_integer_step (d + 4)]
            simp [counted, Elixir.Ham.TypeEngine.«type_mismatch/2»])
          simp [rejected, Erlang.erlang.«=:=/2», counted]
      all_goals rfl
      """

    law tuple_type(value, line),
      ensures: accepts?(value, {:type, line, :tuple, :any}) === is_tuple(value),
      proof: @evaluate

    law map_type(value, line),
      ensures: accepts?(value, {:type, line, :map, :any}) === is_map(value),
      proof: @evaluate

    law neg_integer_type(value, line),
      ensures:
        accepts?(value, {:type, line, :neg_integer, []}) === (is_integer(value) and value < 0),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      simp only [Lynx.apply, «neg_integer_type:ensures/2», «accepts?/2», neg_integer_step (d + 7)]
      cases value <;> simp [Elixir.Ham.TypeEngine.«type_mismatch/2»]
      rename_i n
      by_cases negative : n < 0 <;> simp [negative]
      """

    law non_neg_integer_type(value, line),
      ensures:
        accepts?(value, {:type, line, :non_neg_integer, []}) ===
          (is_integer(value) and value >= 0),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      simp only [Lynx.apply, «non_neg_integer_type:ensures/2», «accepts?/2», non_neg_integer_step (d + 7)]
      cases value <;> simp [Elixir.Ham.TypeEngine.«type_mismatch/2»]
      rename_i n
      by_cases negative : 0 ≤ n <;> simp [negative]
      """

    law pos_integer_type(value, line),
      ensures:
        accepts?(value, {:type, line, :pos_integer, []}) === (is_integer(value) and value > 0),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      simp only [Lynx.apply, «pos_integer_type:ensures/2», «accepts?/2», pos_integer_step (d + 7)]
      cases value <;> simp [Elixir.Ham.TypeEngine.«type_mismatch/2»]
      rename_i n
      by_cases positive : 0 < n <;> simp [positive]
      """

    law byte_type(value, line),
      ensures:
        accepts?(value, {:type, line, :byte, []}) ===
          (is_integer(value) and value >= 0 and value <= 255),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      simp only [Lynx.apply, «byte_type:ensures/2», «accepts?/2», byte_step (d + 6),
        literal_range_step (d + 6)]
      cases value <;> simp [Elixir.Ham.TypeEngine.«type_mismatch/2»]
      rename_i n
      by_cases above : 0 ≤ n <;> by_cases below : n ≤ 255 <;> simp [above, below]
      """

    law arity_type(value, line),
      ensures:
        accepts?(value, {:type, line, :arity, []}) ===
          (is_integer(value) and value >= 0 and value <= 255),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      simp only [Lynx.apply, «arity_type:ensures/2», «accepts?/2», arity_step (d + 6),
        literal_range_step (d + 6)]
      cases value <;> simp [Elixir.Ham.TypeEngine.«type_mismatch/2»]
      rename_i n
      by_cases above : 0 ≤ n <;> by_cases below : n ≤ 255 <;> simp [above, below]
      """

    law char_type(value, line),
      ensures:
        accepts?(value, {:type, line, :char, []}) ===
          (is_integer(value) and value >= 0 and value <= 0x10FFFF),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      simp only [Lynx.apply, «char_type:ensures/2», «accepts?/2», char_step (d + 6),
        literal_range_step (d + 6)]
      cases value <;> simp [Elixir.Ham.TypeEngine.«type_mismatch/2»]
      rename_i n
      by_cases above : 0 ≤ n <;> by_cases below : n ≤ 0x10FFFF <;> simp [above, below]
      """

    law range_type(value, low, high, line),
      requires: is_integer(low) and is_integer(high),
      ensures:
        accepts?(value, range(low, high, line)) ===
          (is_integer(value) and value >= low and value <= high),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      cases low <;> simp [«range_type:requires/4»] at requires
      cases high <;> simp at requires
      rename_i low high
      obtain ⟨low_bound, low_type, low_value⟩ := bound_value low line
      obtain ⟨high_bound, high_type, high_value⟩ := bound_value high line
      simp only [Lynx.apply, «range_type:ensures/4», «range/3», «accepts?/2», low_type, high_type,
        Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, range_step (d + 7) _ _ _ _ low_value high_value]
      cases value <;> simp [Elixir.Ham.TypeEngine.«type_mismatch/2»]
      rename_i n
      by_cases above : low ≤ n <;> by_cases below : n ≤ high <;> simp [above, below]
      """

    # Erlang keeps the bounds of `0..(1 bsl bits) - 1` as expressions.
    law computed_range_type(value, bits, line),
      requires: is_integer(bits) and bits >= 0,
      ensures:
        accepts?(value, bits_range(bits, line)) ===
          (is_integer(value) and value >= 0 and value < Bitwise.bsl(1, bits)),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      cases bits <;> simp [«computed_range_type:requires/3»] at requires
      rename_i bits
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le requires
      simp only [Lynx.apply, «computed_range_type:ensures/3», «bits_range/2», «accepts?/2»,
        Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
        range_step (d + 7) _ _ (literal line (.integer 0)) _ (l := 0) rfl (computed_bound k line)]
      cases value <;> simp [Elixir.Ham.TypeEngine.«type_mismatch/2»]
      rename_i n
      have shifted : Erlang.erlang.«bsl/2» (.integer 1) (.integer k) =
        .ok (.integer ((1 : Int) <<< k)) := rfl
      generalize (1 : Int) <<< k = limit at shifted ⊢
      by_cases above : 0 ≤ n <;> by_cases below : n < limit <;>
        simp [above, below, shifted, show n ≤ limit - 1 ↔ n < limit by omega]
      """

    law atom_literal(value, atom, line),
      requires: is_atom(atom),
      ensures: accepts?(value, {:atom, line, atom}) === (value === atom),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      cases atom <;> simp [«atom_literal:requires/3»] at requires
      rename_i name
      simp only [Lynx.apply, «atom_literal:ensures/3», «accepts?/2», atom_step (d + 7)]
      by_cases same : value = .atom name <;>
        simp [Elixir.Ham.TypeEngine.«type_mismatch/2», Erlang.erlang.«==/2»,
          Erlang.erlang.«=:=/2», same]
      """

    law integer_literal(value, integer, line),
      requires: is_integer(integer),
      ensures: accepts?(value, {:integer, line, integer}) === (value === integer),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      cases integer <;> simp [«integer_literal:requires/3»] at requires
      rename_i n
      simp only [Lynx.apply, «integer_literal:ensures/3», «accepts?/2», integer_step (d + 7)]
      by_cases same : value = .integer n <;>
        simp [Elixir.Ham.TypeEngine.«type_mismatch/2», Erlang.erlang.«=:=/2», same]
      """

    law char_literal(value, char, line),
      requires: is_integer(char),
      ensures: accepts?(value, {:char, line, char}) === (value === char),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      cases char <;> simp [«char_literal:requires/3»] at requires
      rename_i n
      simp only [Lynx.apply, «char_literal:ensures/3», «accepts?/2», char_literal_step (d + 7)]
      by_cases same : value = .integer n <;>
        simp [Elixir.Ham.TypeEngine.«type_mismatch/2», Erlang.erlang.«=:=/2», same]
      """

    law negative_integer_literal(value, integer, line),
      requires: is_integer(integer),
      ensures:
        accepts?(value, {:op, line, :-, {:integer, line, integer}}) === (value === -integer),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      cases integer <;> simp [«negative_integer_literal:requires/3»] at requires
      rename_i n
      simp only [Lynx.apply, «negative_integer_literal:ensures/3», «accepts?/2»,
        negative_step (d + 7)]
      by_cases same : value = .integer (-n) <;>
        simp [Elixir.Ham.TypeEngine.«type_mismatch/2», Erlang.erlang.«=:=/2», same]
      """

    law fixed_size_binary(value, size, line),
      requires: is_integer(size),
      ensures:
        accepts?(value, sized(size, 0, line)) ===
          (is_bitstring(value) and bit_size(value) === size),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      cases size <;> simp [«fixed_size_binary:requires/3»] at requires
      rename_i size
      cases value
      case bitstring bytes bits valid =>
        simp only [Lynx.apply, «fixed_size_binary:ensures/3», «accepts?/2», «sized/3»,
          Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, fixed_size_step (d + 7)]
        by_cases same : (Lynx.Term.Bitstring.bitSize bytes bits : Int) = size <;>
          by_cases long : size ≤ (Lynx.Term.Bitstring.bitSize bytes bits : Int) <;>
          simp [unitGuard, Elixir.Ham.TypeEngine.«type_mismatch/2»,
            Erlang.erlang.«bit_size/1», Erlang.erlang.«rem/2», same, long]
      all_goals rfl
      """

    law sized_binary(value, size, unit, line),
      requires: is_integer(size) and is_integer(unit) and unit > 0,
      ensures:
        accepts?(value, sized(size, unit, line)) ===
          (is_bitstring(value) and bit_size(value) >= size and
             rem(bit_size(value) - size, unit) === 0),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      cases size <;> simp [«sized_binary:requires/4»] at requires
      cases unit <;> simp at requires
      rename_i size unit
      obtain ⟨k, rfl⟩ : ∃ k : Nat, unit = .ofNat (k + 1) := ⟨(unit - 1).toNat, by simp; omega⟩
      cases value
      case bitstring bytes bits valid =>
        simp only [Lynx.apply, «sized_binary:ensures/4», «accepts?/2», «sized/3»,
          Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, sized_step (d + 7)]
        by_cases long : size ≤ (Lynx.Term.Bitstring.bitSize bytes bits : Int)
        case neg => simp [unitGuard, Erlang.erlang.«bit_size/1», Elixir.Ham.TypeEngine.«type_mismatch/2», long]
        have whole : 0 ≤ (Lynx.Term.Bitstring.bitSize bytes bits : Int) - size := by omega
        have nonzero : Int.ofNat (k + 1) ≠ 0 := by omega
        by_cases fits : ((Lynx.Term.Bitstring.bitSize bytes bits : Int) - size) % Int.ofNat (k + 1) = 0 <;>
          simp only [unitGuard, Erlang.erlang.«is_bitstring/1», Erlang.erlang.«bit_size/1»,
            Lynx.Except.ok_bind, Erlang.erlang.«-/2_integers»,
            Erlang.erlang.«rem/2_nonneg» _ _ whole nonzero] <;>
          simp [Elixir.Ham.TypeEngine.«type_mismatch/2»] <;> simp at fits <;> simp [fits, long]
      all_goals rfl
      """

    law binary_type(value, line),
      ensures: accepts?(value, {:type, line, :binary, []}) === is_binary(value),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      simp only [Lynx.apply, «binary_type:ensures/2», «accepts?/2», binary_step (d + 7),
        show (8 : Int) = .ofNat (7 + 1) from rfl, sized_step (d + 6)]
      cases value
      case bitstring bytes bits valid =>
        -- A bitstring divides into whole bytes exactly when its last byte is whole.
        have aligned : (Lynx.Term.Bitstring.bitSize bytes bits : Int) % 8 = 0 ↔ bits = 0 := by
          have nonempty := valid.1
          unfold Lynx.Term.Bitstring.bitSize
          by_cases empty : bytes.size = 0
          · simp [empty, nonempty empty]
          by_cases whole : bits = 0
          · simp [empty, whole]
          have positive : 0 < bits.val := Nat.pos_of_ne_zero (fun zero => whole (Fin.ext zero))
          have small := bits.isLt
          simp [empty, whole]
          omega
        by_cases whole : bits = 0
        · subst whole
          simp [unitGuard, Erlang.erlang.«bit_size/1», aligned]
        · simp [unitGuard, Elixir.Ham.TypeEngine.«type_mismatch/2», Erlang.erlang.«bit_size/1»,
            aligned, whole, Erlang.erlang.«is_binary/1»]
      all_goals simp [unitGuard, Elixir.Ham.TypeEngine.«type_mismatch/2»]
      """

    law bitstring_type(value, line),
      ensures: accepts?(value, {:type, line, :bitstring, []}) === is_bitstring(value),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      simp only [Lynx.apply, «bitstring_type:ensures/2», «accepts?/2», bitstring_step (d + 7),
        show (1 : Int) = .ofNat (0 + 1) from rfl, sized_step (d + 6)]
      cases value
      case bitstring => simp [unitGuard, Erlang.erlang.«bit_size/1»]
      all_goals simp [unitGuard, Elixir.Ham.TypeEngine.«type_mismatch/2»]
      """

    law empty_list(args, line),
      ensures: accepts?([], {:type, line, :list, args}),
      proof: ~LEAN"""
      exact ⟨1, fun depth enough => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
        rfl⟩
      """

    law list_type(value, line),
      ensures: accepts?(value, {:type, line, :list, []}) === proper_list?(value),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      obtain ⟨outcome, verdict, step, agreed, proper⟩ := any_list_accepts (d + 7) value line
      simp [Lynx.apply, «list_type:ensures/2», «accepts?/2», step, agreed, proper]
      """

    law nonempty_list_type(value, line),
      ensures:
        accepts?(value, {:type, line, :nonempty_list, []}) ===
          (value !== [] and proper_list?(value)),
      proof: ~LEAN"""
      refine ⟨8, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      cases value
      case cons first rest =>
        obtain ⟨outcome, verdict, step, agreed, proper⟩ :=
          any_nonempty_list_accepts (d + 6) first rest line
        simp [Lynx.apply, «nonempty_list_type:ensures/2», «accepts?/2», step, agreed, proper,
          Erlang.erlang.«=/=/2»]
      all_goals rfl
      """

    law list_elements(value, type, accepted, line),
      requires: accepts_all?(value, type) === accepted,
      ensures: accepts?(value, {:type, line, :list, [type]}) === accepted,
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      refine ⟨bound + 3, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      obtain ⟨verdict, known, same⟩ := agrees (requires (d + bound) (by omega))
      obtain ⟨outcome, step, agreed⟩ := list_accepts (d + bound) value line type verdict known
      simp only [Lynx.apply, «list_elements:ensures/4», «accepts?/2», ← Nat.add_assoc]
      simp [step, agreed, same]
      """

    law nonempty_list_elements(value, type, accepted, line),
      requires: accepts_all?(value, type) === accepted,
      ensures:
        accepts?(value, {:type, line, :nonempty_list, [type]}) === (value !== [] and accepted),
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      refine ⟨bound + 2, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      obtain ⟨verdict, known, same⟩ := agrees (requires (d + bound) (by omega))
      simp only [Lynx.apply, «nonempty_list_elements:ensures/4», «accepts?/2», ← Nat.add_assoc]
      cases value
      case cons first rest =>
        obtain ⟨outcome, step, agreed, _⟩ :=
          nonempty_accepts (d + bound) first rest line type verdict known
        simp [step, agreed, same, Erlang.erlang.«=/=/2»]
      case nil => rfl
      all_goals
        simp [«accepts_all?/2», Erlang.erlang.«=:=/2»] at known
        subst known
        simp [Erlang.erlang.«=:=/2»] at same
        subst same
        rfl
      """

    law tuple_elements(value, types, accepted, line),
      requires:
        is_list(types) and
          (not is_tuple(value) or accepts_each?(Tuple.to_list(value), types) === accepted),
      ensures: accepts?(value, {:type, line, :tuple, types}) === (is_tuple(value) and accepted),
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      refine ⟨bound + 2, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      have known := requires (d + bound) (by omega)
      simp only [Lynx.apply, «tuple_elements:requires/4»] at known
      cases value
      case tuple elems =>
        simp at known
        obtain ⟨listed, known⟩ := known
        obtain ⟨verdict, known, same⟩ := agrees (outcome :=
          «accepts_each?/2» (at_ (d + bound)) (.list elems.toList) types) known
        obtain ⟨outcome, step, agreed⟩ :=
          tuple_accepts (d + bound) elems line types verdict listed known
        simp only [Lynx.apply, «tuple_elements:ensures/4», «accepts?/2», ← Nat.add_assoc]
        simp [step, agreed, same]
      -- Any other value is rejected, whatever the types are.
      all_goals
        simp at known
        cases types <;> simp [Erlang.erlang.«is_list/1»] at known
        all_goals rfl
      """

    law annotated_type(value, name, type, accepted, line),
      requires: accepts?(value, type) === accepted,
      ensures: accepts?(value, {:ann_type, line, [name, type]}) === accepted,
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      refine ⟨bound + 1, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      have inner := requires (d + bound) (by omega)
      simp only [Lynx.apply, «annotated_type:requires/5», «accepts?/2»] at inner
      simp only [Lynx.apply, «annotated_type:ensures/5», «accepts?/2», ← Nat.add_assoc,
        annotated_step (d + bound)]
      exact inner
      """

    law union_accepts_members(value, types, line),
      requires: is_list(types) and accepts_some?(value, types),
      ensures: accepts?(value, {:type, line, :union, types}),
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      refine ⟨bound + 2, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      have accepted := requires (d + bound) (by omega)
      simp [Lynx.apply, «union_accepts_members:requires/3», Lynx.Term.true] at accepted
      have step := union_accepts (d + bound) value line types accepted.2
      simp only [Lynx.apply, «union_accepts_members:ensures/3», «accepts?/2», ← Nat.add_assoc]
      simp [step]
      """

    # The compiler never stores a union without members, and matching one raises.
    law union_rejects_members(value, types, line),
      requires: types !== [] and rejects_all?(value, types),
      ensures: accepts?(value, {:type, line, :union, types}) === false,
      proof: ~LEAN"""
      obtain ⟨bound, requires⟩ := requires
      refine ⟨bound + 3, fun depth enough => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      have known := requires (d + bound + 1) (by omega)
      simp [Lynx.apply, «union_rejects_members:requires/3», Lynx.Term.true] at known
      obtain ⟨some, known⟩ := known
      obtain ⟨members, rfl, rejected⟩ := all_reject (d + bound + 1) value types known
      cases members with
      | nil => simp [Erlang.erlang.«=/=/2»] at some
      | cons first rest =>
        obtain ⟨_, _, step⟩ := union_rejects (d + bound) value line first rest rejected
        simp only [Lynx.apply, «union_rejects_members:ensures/3», «accepts?/2», ← Nat.add_assoc]
        simp only [unionOf] at step
        simp [step]
      """

    law map_fields(value, fields, accepted, line),
      requires:
        fields?(fields) and not struct?(value) and
          (not is_map(value) or fields_accept?(Map.to_list(value), fields) === accepted),
      ensures: accepts?(value, {:type, line, :map, fields}) === (is_map(value) and accepted),
      proof: ~LEAN"""
      exact map_fields_holds value fields accepted line requires
      """

    # The compiler accepts a map type with `__struct__` twice, which this law leaves out.
    law struct_fields(value, fields, named, matched, line),
      requires:
        fields?(fields) and fields !== [] and struct?(value) and length(struct_types(fields)) <= 1 and
          name_accepted?(value, struct_types(fields)) === named and
          fields_accept?(Map.to_list(Map.delete(value, :__struct__)), other_fields(fields)) ===
            matched,
      ensures: accepts?(value, {:type, line, :map, fields}) === (named and matched),
      proof: ~LEAN"""
      exact struct_fields_holds value fields named matched line requires
      """

    law never_raises(value, type),
      requires: covered?(type),
      ensures: reports?(TypeEngine.match_type(value, type)),
      proof: ~LEAN"""
      obtain ⟨bound, reports⟩ := covered_checks type requires
      exact ⟨bound, fun depth enough => reports_known (reports depth enough value)⟩
      """
  end

  @value_laws ~w(any_type term_type dynamic_type unknown_type none_type no_return_type atom_type module_type node_type
    pid_type port_type reference_type float_type integer_type number_type identifier_type
    boolean_type timeout_type tuple_type map_type neg_integer_type non_neg_integer_type
    pos_integer_type byte_type arity_type char_type binary_type bitstring_type)a

  test "the laws hold for sample values" do
    integers = [-256, -2, -1, 0, 1, 2, 255, 256, 0x10FFFF, 0x110000]
    bitstrings = [<<>>, <<1::3>>, "a", "ab", "abc", <<"ab", 1::4>>]
    atoms = [true, false, nil, :infinity, :other]

    others =
      [1.0, -1.0, 0.0, {}, {1}, {:error, 1}, [], [1], [1 | 2], %{}, %{a: 1}, 1..2] ++
        [self(), make_ref(), &is_atom/1]

    values = integers ++ bitstrings ++ atoms ++ others

    for value <- values, law <- @value_laws do
      assert apply(__MODULE__, law, [value, 1])
    end

    for value <- values do
      for atom <- atoms, do: assert(atom_literal(value, atom, 1))
      for low <- integers, high <- integers, do: assert(range_type(value, low, high, 1))

      for integer <- integers do
        assert integer_literal(value, integer, 1)
        assert negative_integer_literal(value, integer, 1)
      end

      for type <- [{:type, 1, :integer, []}, {:type, 1, :boolean, []}] do
        accepted = Ham.TypeEngine.match_type(value, type) == :ok
        assert annotated_type(value, {:var, 1, :name}, type, accepted, 1)
      end
    end

    for value <- bitstrings ++ values, size <- 0..24 do
      assert fixed_size_binary(value, size, 1)

      for unit <- 1..9 do
        assert sized_binary(value, size, unit, 1)
      end
    end

    types = [{:type, 1, :integer, []}, {:type, 1, :atom, []}, {:atom, 1, :unused}]
    for value <- integers ++ atoms, do: assert(union_accepts_members(value, types, 1))

    # Members whose reasons differ in number, so that the longest is not always the first.
    nested = {:type, 1, :list, [{:type, 1, :list, [{:type, 1, :atom, []}]}]}
    rejecting = types ++ [nested, {:type, 1, :tuple, types}]

    for value <- bitstrings ++ [1.0, {}, {1}, [1], [[1]], [[:a, 1]], [1 | 2], %{}, self()],
        count <- 1..length(rejecting),
        members <- [Enum.take(rejecting, count), Enum.take(rejecting, -count)] do
      assert rejects_all?(value, members)
      assert union_rejects_members(value, members, 1)
    end

    for args <- [[], [{:type, 1, :integer, []}]], do: assert(empty_list(args, 1))

    for value <- values, char <- integers, do: assert(char_literal(value, char, 1))
    for value <- values, bits <- 0..9, do: assert(computed_range_type(value, bits, 1))

    lists = [[], [1], [1, 2], [1, :a], [:a, 1], [1 | 2], [1, 2 | 3], [1, :a | 2], [[1]], 1, {1}]

    for value <- lists ++ values do
      assert list_type(value, 1)
      assert nonempty_list_type(value, 1)

      for type <- types do
        accepted = accepts_all?(value, type)
        assert list_elements(value, type, accepted, 1)
        assert nonempty_list_elements(value, type, accepted, 1)
      end
    end

    for value <- [{}, {1}, {1, :a}, {:a, 1}, {1, :a, 2}] ++ values,
        types <- [[], [hd(types)], Enum.take(types, 2), types] do
      accepted = is_tuple(value) and accepts_each?(Tuple.to_list(value), types)
      assert tuple_elements(value, types, accepted, 1)
    end

    one = {:integer, 1, 1}

    elixir = fn name, args ->
      {:remote_type, 1, [{:atom, 1, :elixir}, {:atom, 1, name}, args]}
    end

    field = fn kind, key, type -> {:type, 1, kind, [key, type]} end
    struct = &field.(:map_field_exact, {:atom, 1, :__struct__}, &1)
    map = &{:type, 1, :map, &1}

    simple =
      for(name <- @without_arguments, do: {:type, 1, name, []}) ++
        for(name <- [:charlist, :keyword, :nonempty_charlist, :struct], do: elixir.(name, [])) ++
        [
          {:type, 1, :map, :any},
          {:type, 1, :tuple, :any},
          {:type, 1, :fun, [{:type, 1, :any}, one]},
          {:type, 1, :record, [{:atom, 1, :error}, one]},
          {:type, 1, :binary, [{:op, 1, :*, {:char, 1, 8}, one}, {:op, 1, :bnot, one}]},
          {:var, 1, :_},
          {:var, 1, :a},
          {:user_type, 1, :t, []},
          {:atom, 1, :a},
          {:op, 1, :bsl, one, {:op, 1, :-, one}},
          range(-1, 1, 1),
          sized(0, 0, 1),
          sized(-1, -1, 1)
        ]

    composed =
      for type <- simple,
          built <- [
            {:type, 1, :list, [type]},
            {:type, 1, :nonempty_list, [type]},
            {:type, 1, :tuple, [type]},
            {:type, 1, :union, [type]},
            {:type, 1, :union, [{:atom, 1, :a}, {:type, 1, :list, [type]}, type]},
            {:ann_type, 1, [{:var, 1, :name}, type]},
            elixir.(:as_boolean, [type]),
            elixir.(:keyword, [type])
          ],
          do: built

    maps =
      for type <- simple,
          key <- [{:atom, 1, :a}, {:type, 1, :atom, []}, type],
          kind <- [:map_field_exact, :map_field_assoc],
          structs <- [[], [struct.(type)], [struct.({:atom, 1, Range}), struct.(type)]] do
        map.([field.(kind, key, type) | structs])
      end

    nested = [%{__struct__: 1}, %{:a => 1, "b" => [1 | 2]}, [a: 1], [[1]], {{1}}, ~r/a/, ~c"a"]

    for value <- nested ++ values, type <- simple ++ composed ++ maps do
      assert covered?(type)
      assert never_raises(value, type)
    end

    a = {:atom, 1, :a}
    integer = {:type, 1, :integer, []}
    atom = {:type, 1, :atom, []}

    field_lists =
      [
        [],
        [field.(:map_field_exact, a, integer)],
        [field.(:map_field_assoc, a, integer)],
        [field.(:map_field_exact, a, integer), field.(:map_field_assoc, a, integer)],
        [field.(:map_field_exact, a, integer), field.(:map_field_assoc, atom, atom)],
        [field.(:map_field_assoc, atom, integer), field.(:map_field_exact, {:atom, 1, :b}, atom)],
        [field.(:map_field_exact, atom, integer), field.(:map_field_assoc, integer, integer)],
        [field.(:map_field_assoc, {:type, 1, :any, []}, {:type, 1, :any, []})],
        [field.(:map_field_assoc, {:atom, 1, :__struct__}, integer)]
      ]

    plain_maps =
      [%{}, %{a: 1}, %{a: :b}, %{a: 1, b: :c}, %{b: :c}, %{1 => 1}, %{"a" => 1, :a => 1}] ++
        [%{a: 1, b: 2}, %{__struct__: 1}, %{__struct__: 1, a: 1}]

    for value <- plain_maps ++ values, not struct?(value), fields <- field_lists do
      accepted = is_map(value) and fields_accept?(Map.to_list(value), fields)
      assert accepts?(value, {:type, 1, :map, fields}) === accepted
      assert map_fields(value, fields, accepted, 1)
    end

    structs = [%{__struct__: Foo}, %{__struct__: Foo, a: 1}, %{__struct__: Foo, a: :b}, 1..2]

    struct_fields =
      for fields <- field_lists,
          extra <-
            [[], [struct.({:atom, 1, Foo})], [struct.({:atom, 1, Range})], [struct.(atom)]] ++
              [[struct.(integer)]],
          fields <- [extra ++ fields, fields ++ extra],
          fields != [],
          uniq: true,
          do: fields

    for value <- structs, fields <- struct_fields do
      named = name_accepted?(value, struct_types(fields))
      matched = fields_accept?(Map.to_list(Map.delete(value, :__struct__)), other_fields(fields))
      assert accepts?(value, {:type, 1, :map, fields}) === (named and matched)
      assert struct_fields(value, fields, named, matched, 1)
    end
  end
end
