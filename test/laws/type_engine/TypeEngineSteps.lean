module

public import Lynx
public import Elixir.Ham.TypeEngineLawsTest
public import Erlang.program

/-!
Each lemma states one step of `Ham.TypeEngine.match_type/2` for one shape of
type, so that laws never unfold its hundred clauses, which takes minutes. They hold
by evaluation, `rfl`, once the constructor of the value is known.
-/

public section

namespace Elixir.Ham.TypeEngineLawsTest

open Lynx (Term)
open Erlang.erlang

/-- The dispatcher laws run with, at a given call depth. -/
abbrev at_ (depth : Nat) : Lynx.Dispatcher :=
  Lynx.Dispatcher.ofTable Erlang.program.fun_table depth

abbrev basic (name : String) (line : Term) : Term :=
  .tuple #[.atom "type", line, .atom name, .nil]

abbrev literal (line : Term) (n : Term) : Term := .tuple #[.atom "integer", line, n]

abbrev parameters (name : String) (line a b : Term) : Term :=
  .tuple #[.atom "type", line, .atom name, .list [literal line a, literal line b]]

/-- A clause with a guard, followed by the clause that reports a mismatch. -/
abbrev guarded (condition : Except Lynx.Exception Term) (value type : Term) :
    Except Lynx.Exception Term :=
  Lynx.Except.guard condition (fun _ => .ok (.atom "ok"))
    (fun _ => Elixir.Ham.TypeEngine.«type_mismatch/2» value type)

-- What the laws compare: outcomes against `:ok`, and Booleans against each other.
@[simp] theorem ok_accepted : «=:=/2» (.atom "ok") (.atom "ok") = .ok (.atom "true") := rfl
@[simp] theorem mismatch_rejected (items : Array Term) :
    «=:=/2» (.tuple items) (.atom "ok") = .ok (.atom "false") := rfl
@[simp] theorem true_agrees : «=:=/2» (.atom "true") (.atom "true") = .ok (.atom "true") := rfl
@[simp] theorem false_agrees : «=:=/2» (.atom "false") (.atom "false") = .ok (.atom "true") := rfl

theorem neg_integer_step (d : Nat) (v line : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (basic "neg_integer" line) =
      guarded (Lynx.Except.andAlso («is_integer/1» v) («</2» v (.integer 0))) v
        (basic "neg_integer" line) := by
  cases v <;> rfl

theorem non_neg_integer_step (d : Nat) (v line : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (basic "non_neg_integer" line) =
      guarded (Lynx.Except.andAlso («is_integer/1» v) («>=/2» v (.integer 0))) v
        (basic "non_neg_integer" line) := by
  cases v <;> rfl

theorem pos_integer_step (d : Nat) (v line : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (basic "pos_integer" line) =
      guarded (Lynx.Except.andAlso («is_integer/1» v) («>/2» v (.integer 0))) v
        (basic "pos_integer" line) := by
  cases v <;> rfl

abbrev rangeOf (line low high : Term) : Term :=
  .tuple #[.atom "type", line, .atom "range", .list [low, high]]

/-- The bounds of a range may be expressions, which `constant/1` evaluates. -/
theorem range_step (d : Nat) (v line low high : Term) {l h : Int}
    (lowValue : Elixir.Ham.TypeEngine.«constant/1» low = .ok (.integer l))
    (highValue : Elixir.Ham.TypeEngine.«constant/1» high = .ok (.integer h)) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (rangeOf line low high) =
      guarded (Lynx.Except.andAlso («is_integer/1» v)
        (Lynx.Except.andAlso («>=/2» v (.integer l)) («=</2» v (.integer h)))) v
        (rangeOf line low high) := by
  cases v
  case integer n =>
    have step : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.integer n)
        (rangeOf line low high) = (do
          let lowest ← Elixir.Ham.TypeEngine.«constant/1» low
          let inside ← Lynx.Except.andAlso («>=/2» (.integer n) lowest) (do
            «=</2» (.integer n) (← Elixir.Ham.TypeEngine.«constant/1» high))
          match inside with
          | .atom "false" =>
            Elixir.Ham.TypeEngine.«type_mismatch/2» (.integer n) (rangeOf line low high)
          | .atom "true" => pure (.atom "ok")
          | other =>
            Except.error (Lynx.Exception.error (.tuple #[.atom "case_clause", other]))) := rfl
    rw [step, lowValue, highValue]
    by_cases above : l ≤ n <;> by_cases below : n ≤ h <;> simp [above, below]
  all_goals rfl

theorem literal_range_step (d : Nat) (v line : Term) (low high : Int) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v
        (parameters "range" line (.integer low) (.integer high)) =
      guarded (Lynx.Except.andAlso («is_integer/1» v)
        (Lynx.Except.andAlso («>=/2» v (.integer low)) («=</2» v (.integer high)))) v
        (parameters "range" line (.integer low) (.integer high)) :=
  range_step d v line _ _ rfl rfl

/-- The bound `(1 bsl bits) - 1`. -/
theorem computed_bound (bits : Nat) (line : Term) :
    Elixir.Ham.TypeEngine.«constant/1» (.tuple #[.atom "op", line, .atom "-",
        .tuple #[.atom "op", line, .atom "bsl", literal line (.integer 1),
          literal line (.integer bits)], literal line (.integer 1)]) =
      .ok (.integer ((1 : Int) <<< bits - 1)) := rfl

/-- How the compiler stores a bound, and what it evaluates to. -/
theorem bound_value (n : Int) (line : Term) :
    ∃ type, «bound/2» (.integer n) line = .ok type ∧
      Elixir.Ham.TypeEngine.«constant/1» type = .ok (.integer n) := by
  by_cases negative : n < 0
  · exact ⟨.tuple #[.atom "op", line, .atom "-", literal line (.integer (-n))],
      by simp [«bound/2», negative], by
        show Except.ok (Term.integer (- -n)) = _
        rw [Int.neg_neg]⟩
  · exact ⟨literal line (.integer n), by simp [«bound/2», negative], rfl⟩

/-- `byte()`, `arity()` and `char()` are checked as ranges. -/
theorem byte_step (d : Nat) (v line : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 2)) v (basic "byte" line) =
      Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v
        (parameters "range" (.integer 0) (.integer 0) (.integer 255)) := by
  cases v <;> rfl

theorem arity_step (d : Nat) (v line : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 2)) v (basic "arity" line) =
      Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v
        (parameters "range" (.integer 0) (.integer 0) (.integer 255)) := by
  cases v <;> rfl

theorem char_step (d : Nat) (v line : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 2)) v (basic "char" line) =
      Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v
        (parameters "range" (.integer 0) (.integer 0) (.integer 0x10FFFF)) := by
  cases v <;> rfl

theorem atom_step (d : Nat) (v atom line : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (.tuple #[.atom "atom", line, atom]) =
      guarded («==/2» v atom) v (.tuple #[.atom "atom", line, atom]) := by
  cases v <;> rfl

theorem integer_step (d : Nat) (v n line : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (literal line n) =
      guarded («=:=/2» v n) v (literal line n) := by
  cases v <;> rfl

theorem char_literal_step (d : Nat) (v n line : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (.tuple #[.atom "char", line, n]) =
      guarded («=:=/2» v n) v (.tuple #[.atom "char", line, n]) := by
  cases v <;> rfl

theorem negative_step (d : Nat) (v line : Term) (n : Int) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v
        (.tuple #[.atom "op", line, .atom "-", literal line (.integer n)]) =
      guarded («=:=/2» v (.integer (-n))) v
        (.tuple #[.atom "op", line, .atom "-", literal line (.integer n)]) := by
  have step : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v
      (.tuple #[.atom "op", line, .atom "-", literal line (.integer n)]) = (do
        let same ← «=:=/2» v (.integer (-n))
        match same with
        | .atom "false" =>
          Elixir.Ham.TypeEngine.«type_mismatch/2» v
            (.tuple #[.atom "op", line, .atom "-", literal line (.integer n)])
        | .atom "true" => pure (.atom "ok")
        | other => Except.error (Lynx.Exception.error (.tuple #[.atom "case_clause", other]))) := by
    cases v <;> rfl
  rw [step]
  by_cases same : v = .integer (-n) <;> simp [«=:=/2», same]

/-- Whether a bitstring has at least the size, followed by a multiple of the unit. -/
abbrev unitGuard (v size unit : Term) : Except Lynx.Exception Term :=
  Lynx.Except.andAlso (Lynx.Except.andAlso («is_bitstring/1» v) (do
    «>=/2» (← «bit_size/1» v) size)) (do
    «==/2» (← «rem/2» (← «-/2» (← «bit_size/1» v) size) unit) (.integer 0))

theorem fixed_size_step (d : Nat) (v size line : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v
        (parameters "binary" line size (.integer 0)) =
      Lynx.Except.guard
        (Lynx.Except.andAlso («is_bitstring/1» v) (do «==/2» (← «bit_size/1» v) size))
        (fun _ => .ok (.atom "ok"))
        (fun _ => guarded (unitGuard v size (.integer 0)) v
          (parameters "binary" line size (.integer 0))) := by
  cases v <;> rfl

theorem sized_step (d : Nat) (v size line : Term) (unit : Nat) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v
        (parameters "binary" line size (.integer (.ofNat (unit + 1)))) =
      guarded (unitGuard v size (.integer (.ofNat (unit + 1)))) v
        (parameters "binary" line size (.integer (.ofNat (unit + 1)))) := by
  cases v <;> rfl

/-- `binary()` is checked as `<<_::0, _::_*8>>`. -/
theorem binary_step (d : Nat) (v line : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (basic "binary" line) =
      Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v
        (parameters "binary" (.integer 0) (.integer 0) (.integer 8)) := by
  cases v <;> rfl

/-- `bitstring()` is checked as `<<_::0, _::_*1>>`. -/
theorem bitstring_step (d : Nat) (v line : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (basic "bitstring" line) =
      Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v
        (parameters "binary" (.integer 0) (.integer 0) (.integer 1)) := by
  cases v <;> rfl

theorem annotated_step (d : Nat) (v line name type : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v
        (.tuple #[.atom "ann_type", line, .list [name, type]]) =
      Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v type := by
  cases v <;> rfl

/-- The function a union folds its members with. -/
abbrev member (v : Term) : Term :=
  .function Bool.false "Elixir.Ham.TypeEngine" "-match_type/2-fun-0-" 2 #[v]

abbrev unionOf (line types : Term) : Term :=
  .tuple #[.atom "type", line, .atom "union", types]

/-- A union folds its members, and turns what they accept or reject, through
`finish`, into its own outcome. -/
theorem union_step (d : Nat) (v line first rest : Term) :
    ∃ finish : Term → Except Lynx.Exception Term,
      Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (unionOf line (.cons first rest)) =
        (Elixir.Enum.«reduce_while/3» (at_ d) (.cons first rest) .nil (member v) >>= finish) ∧
      finish (.atom "ok") = .ok (.atom "ok") := by
  cases v <;> exact ⟨_, rfl, rfl⟩

/-- Folding members halts with `ok` at the first one that accepts the value. -/
theorem fold_accepts (d : Nat) (v : Term) : ∀ (types stacks : Term),
    «accepts_some?/2» (at_ d) v types = .ok Term.true →
      Elixir.Enumerable.List.«reduce/3» (at_ (d + 1)) types
          (.tuple #[.atom "cont", stacks]) (member v) =
        .ok (.tuple #[.atom "halted", .atom "ok"])
  | .cons type types, stacks, accepted => by
    rw [«accepts_some?/2».eq_def] at accepted
    rw [Elixir.Enumerable.List.«reduce/3».eq_def]
    simp only [Erlang.program.«Elixir.Ham.TypeEngine:-match_type/2-fun-0-/2».pure,
      Elixir.Ham.TypeEngine.«-match_type/2-fun-0-/3»]
    cases outcome : Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v type with
    | error => simp [outcome] at accepted
    | ok result =>
      simp only [outcome, Lynx.Except.ok_bind] at accepted ⊢
      split at accepted
      · simp [Elixir.Enumerable.List.«reduce/3»]
      · simpa using fold_accepts d v types _ accepted
      · simp at accepted
  | .nil, _, accepted => by simp [«accepts_some?/2»] at accepted
  | .integer _, _, accepted | .float _, _, accepted | .atom _, _, accepted
  | .reference _, _, accepted | .function .., _, accepted | .pid _, _, accepted
  | .tuple _, _, accepted | .map _, _, accepted | .bitstring .., _, accepted => by
    simp [«accepts_some?/2»] at accepted

theorem union_accepts (d : Nat) (v line types : Term)
    (accepted : «accepts_some?/2» (at_ d) v types = .ok Term.true) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 2)) v (unionOf line types) =
      .ok (.atom "ok") := by
  have folded := fold_accepts d v types .nil accepted
  cases types <;> try (simp [«accepts_some?/2»] at accepted; done)
  rename_i first rest
  obtain ⟨finish, step, finished⟩ := union_step (d + 1) v line first rest
  have reduced : Elixir.Enum.«reduce_while/3» (at_ (d + 1)) (.cons first rest) .nil (member v) =
      .ok (.atom "ok") := by
    simp only [Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3»]
    simp [Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1», folded]
    rfl
  rw [step, reduced, Lynx.Except.ok_bind, finished]

/-- What a clause that rejects a value returns. -/
abbrev mismatch (value type : Term) : Term :=
  .tuple #[.atom "error", .list [.tuple #[.atom "type_mismatch", value, type]]]

/-- What a type that rejects a value returns: reasons, in a proper list. -/
abbrev errors (reasons : List Term) : Term := .tuple #[.atom "error", .list reasons]

abbrev lengthOf : Term := .function Bool.true "erlang" "length" 1 #[]

/-- The function `Enum.max_by/2` folds with, when it compares lengths. -/
abbrev longer : Term :=
  .function Bool.false "Elixir.Enum" "-aggregate_by/4-fun-1-" 2
    #[lengthOf, .function Bool.true "erlang" ">=" 2 #[]]

theorem longest_folds (d : Nat) : ∀ (stacks : List (List Term)) (longest : List Term),
    ∃ result : List Term,
      Elixir.Enum.«-aggregate_by/4-lists^foldl/2-/3» (at_ (d + 2)) (.list (stacks.map .list))
          (.cons (.list longest) (.integer longest.length)) longer =
        .ok (.cons (.list result) (.integer result.length))
  | [], longest => ⟨longest, rfl⟩
  | stack :: stacks, longest => by
    rw [List.map_cons, Term.list_cons, Elixir.Enum.«-aggregate_by/4-lists^foldl/2-/3».eq_def]
    simp only [Erlang.program.«Elixir.Enum:-aggregate_by/4-fun-1-/2».pure,
      Elixir.Enum.«-aggregate_by/4-fun-1-/4», Erlang.program.«erlang:length/1».pure,
      Erlang.program.«erlang:>=/2».pure, Elixir.Ham.TypeEngine.«erlang:length/1»,
      Elixir.Enum.«erlang:>=/2», «length/1_list», «>=/2_integers», Lynx.Except.ok_bind]
    by_cases shorter : (stack.length : Int) ≤ longest.length
    · simpa [shorter, Term.true] using longest_folds d stacks longest
    · simpa [shorter, Term.false] using longest_folds d stacks stack

/-- The longest of some lists is a list. -/
theorem longest_list (d : Nat) (stack : List Term) (stacks : List (List Term)) :
    ∃ result : List Term,
      Elixir.Enum.«max_by/2» (at_ (d + 2)) (.list ((stack :: stacks).map .list)) lengthOf =
        .ok (.list result) := by
  obtain ⟨result, folds⟩ := longest_folds d stacks stack
  refine ⟨result, ?_⟩
  have step : ∃ finish : Term → Except Lynx.Exception Term,
      Elixir.Enum.«max_by/2» (at_ (d + 2)) (.list ((stack :: stacks).map .list)) lengthOf =
        (do
          let first ← Lynx.Dispatcher.pure (at_ (d + 2))
            (.function Bool.false "Elixir.Enum" "-aggregate_by/4-fun-0-" 1 #[lengthOf])
            #[.list stack]
          Elixir.Enum.«-aggregate_by/4-lists^foldl/2-/3» (at_ (d + 2))
            (.list (stacks.map .list)) first longer) >>= finish ∧
      ∀ entry length, finish (.cons entry length) = .ok entry :=
    ⟨_, rfl, fun _ _ => rfl⟩
  obtain ⟨finish, step, finished⟩ := step
  rw [step]
  simp [Erlang.program.«Elixir.Enum:-aggregate_by/4-fun-0-/1».pure,
    Elixir.Enum.«-aggregate_by/4-fun-0-/2», Erlang.program.«erlang:length/1».pure,
    Elixir.Ham.TypeEngine.«erlang:length/1», folds, finished]

/-- Folding members that reject the value collects the reasons of each. -/
theorem fold_rejects (d : Nat) (v : Term) : ∀ (types : List Term) (stacks : List (List Term)),
    (∀ type ∈ types, ∃ reasons,
      Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v type = .ok (errors reasons)) →
    ∃ collected : List (List Term), collected.length = types.length ∧
      Elixir.Enumerable.List.«reduce/3» (at_ (d + 1)) (.list types)
          (.tuple #[.atom "cont", .list (stacks.map .list)]) (member v) =
        .ok (.tuple #[.atom "done", .list ((collected ++ stacks).map .list)])
  | [], stacks, _ => ⟨[], rfl, by simp [Elixir.Enumerable.List.«reduce/3»]⟩
  | type :: types, stacks, rejected => by
    obtain ⟨reasons, rejects⟩ := rejected type (by simp)
    obtain ⟨collected, size, folds⟩ := fold_rejects d v types (reasons :: stacks)
      (fun type known => rejected type (by simp [known]))
    refine ⟨collected ++ [reasons], by simp [size], ?_⟩
    rw [Term.list_cons, Elixir.Enumerable.List.«reduce/3».eq_def]
    simp only [Erlang.program.«Elixir.Ham.TypeEngine:-match_type/2-fun-0-/2».pure,
      Elixir.Ham.TypeEngine.«-match_type/2-fun-0-/3», rejects, Lynx.Except.ok_bind]
    simpa using folds

/-- A union rejects what all its members reject. -/
theorem union_rejects (d : Nat) (v line first : Term) (rest : List Term)
    (rejected : ∀ type ∈ first :: rest, ∃ reasons,
      Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v type = .ok (errors reasons)) :
    ∃ reason reasons, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 3)) v
      (unionOf line (.list (first :: rest))) = .ok (errors (reason :: reasons)) := by
  obtain ⟨collected, size, folded⟩ := fold_rejects (d + 1) v (first :: rest) [] rejected
  obtain ⟨stack, stacks, rfl⟩ : ∃ stack stacks, collected = stack :: stacks := by
    cases collected <;> simp at size ⊢
  obtain ⟨longest, longest_is⟩ := longest_list d stack stacks
  have reduced : Elixir.Enum.«reduce_while/3» (at_ (d + 2)) (.list (first :: rest)) .nil
      (member v) = .ok (.list ((stack :: stacks).map .list)) := by
    simp only [List.append_nil, List.map_nil] at folded
    simp only [Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3»]
    simp only [Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1»] at folded ⊢
    simp [folded]
    rfl
  have step : ∃ finish conclude : Term → Except Lynx.Exception Term, ∃ reason,
      Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 3)) v (unionOf line (.list (first :: rest))) =
        (Elixir.Enum.«reduce_while/3» (at_ (d + 2)) (.list (first :: rest)) .nil (member v) >>=
          finish) ∧
      (∀ stack stacks, finish (.cons stack stacks) =
        Elixir.Enum.«max_by/2» (at_ (d + 2)) (.cons stack stacks) lengthOf >>= conclude) ∧
      ∀ longest, conclude longest = (do
        let same ← «==/2» (← «length/1» longest) (.integer 1)
        (match same with
          | .atom "false" => pure (.cons reason longest)
          | .atom "true" => pure (.list [reason])
          | other => Except.error (Lynx.Exception.error (.tuple #[.atom "case_clause", other]))) >>=
            fun reasons => pure (.tuple #[.atom "error", reasons])) := by
    cases v <;> exact ⟨_, _, _, rfl, fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨finish, conclude, reason, step, finished, concluded⟩ := step
  rw [step, reduced, Lynx.Except.ok_bind, List.map_cons, Term.list_cons, finished,
    ← Term.list_cons, ← List.map_cons, longest_is, Lynx.Except.ok_bind, concluded]
  by_cases single : (longest.length : Int) = 1
  · exact ⟨reason, [], by simp [single]⟩
  · exact ⟨reason, longest, by simp [single]⟩

theorem boolean_step (d : Nat) (v line : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (basic "boolean" line) =
      Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v (unionOf (.integer 0) (.list
        [.tuple #[.atom "atom", .integer 0, .atom "true"],
          .tuple #[.atom "atom", .integer 0, .atom "false"]])) := by
  cases v <;> rfl

theorem timeout_step (d : Nat) (v line : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (basic "timeout" line) =
      Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v (unionOf (.integer 0) (.list
        [.tuple #[.atom "atom", .integer 0, .atom "infinity"],
          basic "non_neg_integer" (.integer 0)])) := by
  cases v <;> rfl

/-- The function that checks one element of a list, given with its index. -/
abbrev elementCheck (type : Term) : Term :=
  .function Bool.false "Elixir.Ham.TypeEngine" "-match_type/2-fun-2-" 1 #[type]

/-- Searching for an element that is rejected finds an error, or nothing. -/
def Found (accepted result : Term) : Prop :=
  (accepted = .atom "true" ∧ result = .atom "nil") ∨
    (accepted = .atom "false" ∧ ∃ items, result = .tuple items)

theorem indexes_list : ∀ (elems : List Term) (i : Int), ∃ indexed,
    Elixir.Enum.«with_index_list/2» (.list elems) (.integer i) = .ok (.list indexed)
  | [], _ => ⟨[], by simp [Elixir.Enum.«with_index_list/2»]⟩
  | elem :: elems, i => by
    obtain ⟨indexed, indexes⟩ := indexes_list elems (i + 1)
    exact ⟨.tuple #[elem, .integer i] :: indexed, by
      simp [Elixir.Enum.«with_index_list/2», indexes]⟩

theorem elements_checked (d : Nat) (type : Term) : ∀ (elems : List Term) (i : Int) (accepted : Term),
    «accepts_all?/2» (at_ d) (.list elems) type = .ok accepted →
      ∃ indexed result,
        Elixir.Enum.«with_index_list/2» (.list elems) (.integer i) = .ok (.list indexed) ∧
        Elixir.Enum.«find_value_list/3» (at_ (d + 1)) (.list indexed) (.atom "nil")
          (elementCheck type) = .ok result ∧ Found accepted result
  | [], i, accepted, known => by
    simp [«accepts_all?/2»] at known
    exact ⟨[], .atom "nil", by simp [Elixir.Enum.«with_index_list/2»],
      by simp [Elixir.Enum.«find_value_list/3»], .inl ⟨by simp [← known], rfl⟩⟩
  | elem :: elems, i, accepted, known => by
    rw [Term.list_cons, «accepts_all?/2».eq_def] at known
    cases outcome : Elixir.Ham.TypeEngine.«match_type/2» (at_ d) elem type with
    | error => simp [outcome] at known
    | ok result =>
      simp only [outcome, Lynx.Except.ok_bind] at known
      split at known
      · obtain ⟨indexed, result, indexes, finds, found⟩ := elements_checked d type elems (i + 1) _ known
        refine ⟨.tuple #[elem, .integer i] :: indexed, result, ?_, ?_, found⟩
        · simp [Elixir.Enum.«with_index_list/2», indexes]
        · simp [Elixir.Enum.«find_value_list/3»,
            Erlang.program.«Elixir.Ham.TypeEngine:-match_type/2-fun-2-/1».pure,
            Elixir.Ham.TypeEngine.«-match_type/2-fun-2-/2», outcome, finds]
      · rename_i reasons
        have rejected : accepted = .atom "false" := by simpa using known.symm
        obtain ⟨indexed, indexes⟩ := indexes_list elems (i + 1)
        refine ⟨.tuple #[elem, .integer i] :: indexed,
          .tuple #[.atom "error", .cons (.tuple #[.atom "elem_type_mismatch", .integer i, elem, type]) reasons],
          ?_, ?_, .inr ⟨rejected, _, rfl⟩⟩
        · simp [Elixir.Enum.«with_index_list/2», indexes]
        · simp [Elixir.Enum.«find_value_list/3»,
            Erlang.program.«Elixir.Ham.TypeEngine:-match_type/2-fun-2-/1».pure,
            Elixir.Ham.TypeEngine.«-match_type/2-fun-2-/2», outcome]
      · simp at known

/-- No type accepts all elements of something that is not a proper list. -/
theorem improper_rejected (d : Nat) (type : Term) : ∀ (v accepted : Term),
    (∀ elems, v ≠ .list elems) → «accepts_all?/2» (at_ d) v type = .ok accepted →
      accepted = .atom "false"
  | .cons elem rest, accepted, improper, known => by
    rw [«accepts_all?/2».eq_def] at known
    cases outcome : Elixir.Ham.TypeEngine.«match_type/2» (at_ d) elem type with
    | error => simp [outcome] at known
    | ok result =>
      simp only [outcome, Lynx.Except.ok_bind] at known
      split at known
      · exact improper_rejected d type rest accepted
          (fun elems proper => improper (elem :: elems) (by simp [proper])) known
      · simpa using known.symm
      · simp at known
  | .nil, _, improper, _ => absurd rfl (improper [])
  | .integer _, _, _, known | .float _, _, _, known | .atom _, _, _, known
  | .reference _, _, _, known | .function .., _, _, known | .pid _, _, _, known
  | .tuple _, _, _, known | .map _, _, _, known | .bitstring .., _, _, known => by
    simpa [«accepts_all?/2», «=:=/2»] using known.symm

/-- Guards that call `length/1` fail, rather than exhaust a limit, without a proper list. -/
theorem length_fails : ∀ (v : Term) {reason}, «length/1» v = .error reason →
    reason = .error (.atom "badarg")
  | .cons _ rest, reason, failed => by
    cases counted : «length/1» rest with
    | error => simpa [«length/1», counted, length_fails rest counted] using failed.symm
    | ok count =>
      obtain ⟨_, _, rfl⟩ := «length/1_eq_ok».mp counted
      simp [«length/1», counted] at failed
  | .nil, _, failed => by simp [«length/1»] at failed
  | .integer _, _, failed | .float _, _, failed | .atom _, _, failed
  | .reference _, _, failed | .function .., _, failed | .pid _, _, failed
  | .tuple _, _, failed | .map _, _, failed | .bitstring .., _, failed => by
    simpa [«length/1», throw, throwThe, MonadExceptOf.throw] using failed.symm

abbrev listOf (name : String) (line type : Term) : Term :=
  .tuple #[.atom "type", line, .atom name, .list [type]]

/-- A list with elements is searched for one that the type rejects, when it is proper. -/
theorem nonempty_step (d : Nat) (first rest line type : Term) :
    ∃ finish : Term → Except Lynx.Exception Term, ∃ improper,
      Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.cons first rest)
          (listOf "nonempty_list" line type) =
        Lynx.Except.guard
          (Lynx.Except.tryWith (do «>=/2» (← «length/1» (.cons first rest)) (.integer 0))
            (fun proper => pure proper) (fun _ => pure (.atom "false")))
          (fun _ => do
            let indexed ← Elixir.Enum.«with_index/1» (at_ d) (.cons first rest)
            finish (← Elixir.Enum.«find_value/2» (at_ d) indexed (elementCheck type)))
          (fun _ => .ok (errors [improper])) ∧
      finish (.atom "nil") = .ok (.atom "ok") ∧
      ∀ items, finish (.tuple items) = .ok (.tuple items) :=
  ⟨_, _, rfl, rfl, fun _ => rfl⟩

theorem list_step (d : Nat) (first rest line type : Term) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.cons first rest) (listOf "list" line type) =
      Elixir.Ham.TypeEngine.«match_type/2» (at_ d) (.cons first rest)
        (listOf "nonempty_list" (.integer 0) type) := rfl

theorem nonempty_accepts (d : Nat) (first rest line type accepted : Term)
    (known : «accepts_all?/2» (at_ d) (.cons first rest) type = .ok accepted) :
    ∃ outcome, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 2)) (.cons first rest)
        (listOf "nonempty_list" line type) = .ok outcome ∧
      «=:=/2» outcome (.atom "ok") = .ok accepted ∧
      (accepted = .atom "true" ∨ accepted = .atom "false") := by
  obtain ⟨finish, improper, step, accepts, rejects⟩ := nonempty_step (d + 1) first rest line type
  by_cases proper : ∃ elems, Term.cons first rest = .list elems
  · obtain ⟨elems, same⟩ := proper
    rw [same] at known step ⊢
    obtain ⟨indexed, result, indexes, finds, found⟩ := elements_checked d type elems 0 _ known
    have list (elems : List Term) : «is_list/1» (.list elems) = .ok (.atom "true") := by
      cases elems <;> rfl
    have counted : (0 : Int) ≤ elems.length := by omega
    simp [Elixir.Enum.«with_index/1», Elixir.Enum.«with_index/2», Elixir.Enum.«find_value/2»,
      Elixir.Enum.«find_value/3», list, indexes, finds, counted] at step
    rcases found with ⟨rfl, rfl⟩ | ⟨rfl, items, rfl⟩
    · exact ⟨_, step.trans accepts, rfl, .inl rfl⟩
    · exact ⟨_, step.trans (rejects _), rfl, .inr rfl⟩
  · have rejected := improper_rejected d type _ _ (fun elems same => proper ⟨elems, same⟩) known
    cases counted : «length/1» (.cons first rest) with
    | ok count =>
      obtain ⟨elems, same, _⟩ := «length/1_eq_ok».mp counted
      exact absurd ⟨elems, same⟩ proper
    | error =>
      rw [counted, length_fails _ counted] at step
      exact ⟨errors [improper], step.trans rfl, by rw [rejected]; rfl, .inr rejected⟩

/-- The function that checks one element of a tuple, given with its type and index. -/
abbrev pairCheck : Term :=
  .function Bool.false "Elixir.Ham.TypeEngine" "-match_type/2-fun-1-" 1 #[]

abbrev pairs (elems types : List Term) : List Term :=
  List.zipWith (fun elem type => .tuple #[elem, type]) elems types

theorem reverses_list : ∀ elems : List Term,
    Erlang.lists.«reverse/1» (.list elems) = .ok (.list elems.reverse)
  | [] | [_] | [_, _] => rfl
  | first :: second :: third :: rest => by
    exact (Erlang.lists.«reverse/2_lists» (third :: rest) [second, first]).trans (by simp)

theorem zips_lists : ∀ (elems types acc : List Term), elems.length = types.length →
    Elixir.Enum.«zip_list/3» (.list elems) (.list types) (.list acc) =
      .ok (.list (acc.reverse ++ pairs elems types))
  | [], [], acc, _ => by simp [Elixir.Enum.«zip_list/3», reverses_list]
  | elem :: elems, type :: types, acc, same => by
    have rest := zips_lists elems types (.tuple #[elem, type] :: acc) (by simpa using same)
    simpa [Elixir.Enum.«zip_list/3»] using rest

theorem pairs_checked (d : Nat) : ∀ (elems types : List Term) (i : Int) (accepted : Term),
    elems.length = types.length →
    «accepts_each?/2» (at_ d) (.list elems) (.list types) = .ok accepted →
      ∃ indexed result,
        Elixir.Enum.«with_index_list/2» (.list (pairs elems types)) (.integer i) =
          .ok (.list indexed) ∧
        Elixir.Enum.«find_value_list/3» (at_ (d + 1)) (.list indexed) (.atom "nil") pairCheck =
          .ok result ∧ Found accepted result
  | [], [], i, accepted, _, known => by
    have accepts : accepted = .atom "true" := by
      simpa [«accepts_each?/2», «=:=/2»] using known.symm
    exact ⟨[], .atom "nil", by simp [Elixir.Enum.«with_index_list/2»],
      by simp [Elixir.Enum.«find_value_list/3»], .inl ⟨accepts, rfl⟩⟩
  | elem :: elems, type :: types, i, accepted, same, known => by
    rw [Term.list_cons, Term.list_cons, «accepts_each?/2».eq_def] at known
    cases outcome : Elixir.Ham.TypeEngine.«match_type/2» (at_ d) elem type with
    | error => simp [outcome] at known
    | ok result =>
      simp only [outcome, Lynx.Except.ok_bind] at known
      split at known
      · obtain ⟨indexed, result, indexes, finds, found⟩ :=
          pairs_checked d elems types (i + 1) _ (by simpa using same) known
        refine ⟨.tuple #[.tuple #[elem, type], .integer i] :: indexed, result, ?_, ?_, found⟩
        · simp [Elixir.Enum.«with_index_list/2», indexes]
        · simp [Elixir.Enum.«find_value_list/3»,
            Erlang.program.«Elixir.Ham.TypeEngine:-match_type/2-fun-1-/1».pure,
            Elixir.Ham.TypeEngine.«-match_type/2-fun-1-/1», outcome, finds]
      · rename_i reasons
        have rejected : accepted = .atom "false" := by simpa using known.symm
        obtain ⟨indexed, indexes⟩ := indexes_list (pairs elems types) (i + 1)
        refine ⟨.tuple #[.tuple #[elem, type], .integer i] :: indexed,
          .tuple #[.atom "error", .cons (.tuple #[.atom "tuple_elem_type_mismatch", .integer i, elem, type]) reasons],
          ?_, ?_, .inr ⟨rejected, _, rfl⟩⟩
        · simp [Elixir.Enum.«with_index_list/2», indexes]
        · simp [Elixir.Enum.«find_value_list/3»,
            Erlang.program.«Elixir.Ham.TypeEngine:-match_type/2-fun-1-/1».pure,
            Elixir.Ham.TypeEngine.«-match_type/2-fun-1-/1», outcome]
      · simp at known

/-- Types reject elements unless there are as many of both. -/
theorem unpaired_rejected (d : Nat) : ∀ (elems : List Term) (types accepted : Term),
    (∀ proper, types = .list proper → elems.length ≠ proper.length) →
    «accepts_each?/2» (at_ d) (.list elems) types = .ok accepted → accepted = .atom "false"
  | elem :: elems, .cons type types, accepted, unpaired, known => by
    rw [Term.list_cons, «accepts_each?/2».eq_def] at known
    cases outcome : Elixir.Ham.TypeEngine.«match_type/2» (at_ d) elem type with
    | error => simp [outcome] at known
    | ok result =>
      simp only [outcome, Lynx.Except.ok_bind] at known
      split at known
      · exact unpaired_rejected d elems types accepted (fun proper same => by
          simpa using unpaired (type :: proper) (by simp [same])) known
      · simpa using known.symm
      · simp at known
  | [], types, accepted, unpaired, known => by
    have some : types ≠ .nil := fun none => unpaired [] none rfl
    cases types <;> simp_all [«accepts_each?/2», «=:=/2»]
  | _ :: _, .nil, _, _, known
  | _ :: _, .integer _, _, _, known | _ :: _, .float _, _, _, known
  | _ :: _, .atom _, _, _, known | _ :: _, .reference _, _, _, known
  | _ :: _, .function .., _, _, known | _ :: _, .pid _, _, _, known
  | _ :: _, .tuple _, _, _, known | _ :: _, .map _, _, _, known
  | _ :: _, .bitstring .., _, _, known => by
    simpa [«accepts_each?/2», «=:=/2»] using known.symm

abbrev tupleOf (line types : Term) : Term :=
  .tuple #[.atom "type", line, .atom "tuple", types]

/-- A tuple is searched for an element that its type rejects, when there is a type for each. -/
theorem tuple_step (d : Nat) (elems : Array Term) (line types : Term)
    (listed : «is_list/1» types = .ok (.atom "true")) :
    ∃ finish : Term → Except Lynx.Exception Term,
      Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.tuple elems) (tupleOf line types) =
        Lynx.Except.guard
          (do «==/2» (.integer elems.size) (← «length/1» types))
          (fun _ => do
            let zipped ← Elixir.Enum.«zip/2» (at_ d) (.list elems.toList) types
            let indexed ← Elixir.Enum.«with_index/1» (at_ d) zipped
            finish (← Elixir.Enum.«find_value/2» (at_ d) indexed pairCheck))
          (fun _ => .ok (mismatch (.tuple elems) (tupleOf line types))) ∧
      finish (.atom "nil") = .ok (.atom "ok") ∧
      ∀ items, finish (.tuple items) = .ok (.tuple items) := by
  cases types <;> first
    | exact ⟨_, rfl, rfl, fun _ => rfl⟩
    | simp [«is_list/1»] at listed

theorem tuple_accepts (d : Nat) (elems : Array Term) (line types accepted : Term)
    (listed : «is_list/1» types = .ok (.atom "true"))
    (known : «accepts_each?/2» (at_ d) (.list elems.toList) types = .ok accepted) :
    ∃ outcome, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 2)) (.tuple elems)
        (tupleOf line types) = .ok outcome ∧ «=:=/2» outcome (.atom "ok") = .ok accepted := by
  obtain ⟨finish, step, accepts, rejects⟩ := tuple_step (d + 1) elems line types listed
  by_cases paired : ∃ proper, types = .list proper ∧ elems.toList.length = proper.length
  · obtain ⟨proper, rfl, same⟩ := paired
    obtain ⟨indexed, result, indexes, finds, found⟩ := pairs_checked d _ proper 0 _ same known
    have zips := zips_lists elems.toList proper [] same
    have list (elems : List Term) : «is_list/1» (.list elems) = .ok (.atom "true") := by
      cases elems <;> rfl
    have size : elems.size = proper.length := by simpa using same
    simp only [List.reverse_nil, List.nil_append] at zips
    simp [Elixir.Enum.«zip/2», Elixir.Enum.«with_index/1», Elixir.Enum.«with_index/2»,
      Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3», list, zips, indexes, finds,
      size] at step
    rcases found with ⟨rfl, rfl⟩ | ⟨rfl, items, rfl⟩
    · exact ⟨_, step.trans accepts, rfl⟩
    · exact ⟨_, step.trans (rejects _), rfl⟩
  · have rejected := unpaired_rejected d _ types _
      (fun proper same paired' => paired ⟨proper, same, paired'⟩) known
    refine ⟨mismatch (.tuple elems) (tupleOf line types), step.trans ?_, by rw [rejected]; rfl⟩
    cases counted : «length/1» types with
    | error => rw [length_fails _ counted]; rfl
    | ok count =>
      obtain ⟨proper, same, rfl⟩ := «length/1_eq_ok».mp counted
      have different : elems.size ≠ proper.length := fun size => paired ⟨proper, same, by simpa using size⟩
      have different' : (elems.size : Int) ≠ proper.length := by omega
      simp [different']

/-- What laws assume about the types that a type depends on: the verdict is `accepted`. -/
theorem agrees {outcome : Except Lynx.Exception Term} {accepted : Term}
    (known : (do «=:=/2» (← outcome) accepted) = .ok (.atom "true")) :
    ∃ verdict, outcome = .ok verdict ∧ «=:=/2» verdict accepted = .ok (.atom "true") := by
  cases outcome with
  | error => simp at known
  | ok verdict => exact ⟨verdict, rfl, by simpa using known⟩

theorem list_accepts (d : Nat) (v line type accepted : Term)
    (known : «accepts_all?/2» (at_ d) v type = .ok accepted) :
    ∃ outcome, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 3)) v (listOf "list" line type) =
      .ok outcome ∧ «=:=/2» outcome (.atom "ok") = .ok accepted := by
  cases v
  case cons first rest =>
    obtain ⟨outcome, step, agreed, _⟩ := nonempty_accepts d first rest (.integer 0) type _ known
    exact ⟨outcome, (list_step (d + 2) first rest line type).trans step, agreed⟩
  all_goals
    have same := known.symm
    simp [«accepts_all?/2», «=:=/2»] at same
    exact ⟨_, rfl, by rw [same]; rfl⟩

theorem proper_list (elems : List Term) : «proper_list?/1» (.list elems) = .ok (.atom "true") := by
  induction elems <;> simp_all [«proper_list?/1»]

theorem improper_list : ∀ v : Term, (∀ elems, v ≠ .list elems) →
    «proper_list?/1» v = .ok (.atom "false")
  | .cons elem rest, improper => by
    simpa [«proper_list?/1»] using improper_list rest
      (fun elems proper => improper (elem :: elems) (by simp [proper]))
  | .nil, improper => absurd rfl (improper [])
  | .integer _, _ | .float _, _ | .atom _, _ | .reference _, _ | .function .., _ | .pid _, _
  | .tuple _, _ | .map _, _ | .bitstring .., _ => by simp [«proper_list?/1», «=:=/2»]

/-- What laws assume about a union that rejects a value: each member does, with reasons. -/
theorem all_reject (d : Nat) (v : Term) : ∀ types : Term,
    «rejects_all?/2» (at_ d) v types = .ok (.atom "true") →
      ∃ members, types = .list members ∧ ∀ type ∈ members, ∃ reasons,
        Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v type = .ok (errors reasons)
  | .cons type types, known => by
    rw [«rejects_all?/2».eq_def] at known
    cases outcome : Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v type with
    | error => simp [outcome] at known
    | ok result =>
      simp only [outcome, Lynx.Except.ok_bind] at known
      split at known
      · simp at known
      · rename_i reasons
        by_cases proper : ∃ elems, reasons = .list elems
        · obtain ⟨elems, rfl⟩ := proper
          simp [proper_list] at known
          obtain ⟨members, rfl, rejected⟩ := all_reject d v types known
          exact ⟨type :: members, by simp, List.forall_mem_cons.mpr ⟨⟨elems, outcome⟩, rejected⟩⟩
        · simp [improper_list reasons (fun elems same => proper ⟨elems, same⟩)] at known
      · simp at known
  | .nil, _ => ⟨[], rfl, by simp⟩
  | .integer _, known | .float _, known | .atom _, known | .reference _, known
  | .function .., known | .pid _, known | .tuple _, known | .map _, known
  | .bitstring .., known => by simp [«rejects_all?/2»] at known

/-- The guard that tells proper lists from improper ones. -/
abbrev properGuard (v : Term) : Except Lynx.Exception Term :=
  Lynx.Except.tryWith (do «>=/2» (← «length/1» v) (.integer 0))
    (fun proper => pure proper) (fun _ => pure (.atom "false"))

theorem guards_proper (v : Term) : ∃ verdict,
    «proper_list?/1» v = .ok verdict ∧ properGuard v = .ok verdict ∧
      (verdict = .atom "true" ∨ verdict = .atom "false") := by
  cases counted : «length/1» v with
  | ok count =>
    obtain ⟨elems, rfl, rfl⟩ := «length/1_eq_ok».mp counted
    exact ⟨_, proper_list elems, by simp [properGuard], .inl rfl⟩
  | error =>
    refine ⟨_, improper_list v (fun elems proper => ?_), ?_, .inr rfl⟩
    · simp [proper] at counted
    · rw [properGuard, counted, length_fails _ counted]; rfl

theorem any_list_accepts (d : Nat) (v line : Term) :
    ∃ outcome verdict, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (basic "list" line) =
      .ok outcome ∧ «=:=/2» outcome (.atom "ok") = .ok verdict ∧
      «proper_list?/1» v = .ok verdict := by
  cases v
  case cons first rest =>
    obtain ⟨verdict, proper, guarded, known⟩ := guards_proper (.cons first rest)
    obtain ⟨improper, step⟩ : ∃ improper,
        Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.cons first rest) (basic "list" line) =
          Lynx.Except.guard (properGuard (.cons first rest)) (fun _ => .ok (.atom "ok"))
            (fun _ => .ok (.tuple improper)) := ⟨_, rfl⟩
    rw [guarded] at step
    rcases known with rfl | rfl <;> exact ⟨_, _, step, rfl, proper⟩
  all_goals exact ⟨_, _, rfl, rfl, rfl⟩

theorem any_nonempty_list_accepts (d : Nat) (first rest line : Term) :
    ∃ outcome verdict, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 2)) (.cons first rest)
        (basic "nonempty_list" line) = .ok outcome ∧
      «=:=/2» outcome (.atom "ok") = .ok verdict ∧
      «proper_list?/1» (.cons first rest) = .ok verdict := by
  obtain ⟨verdict, proper, guarded, known⟩ := guards_proper (.cons first rest)
  have step : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 2)) (.cons first rest)
      (basic "nonempty_list" line) =
        Lynx.Except.guard (properGuard (.cons first rest)) (fun _ => .ok (.atom "ok"))
          (fun _ => Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.cons first rest)
            (listOf "nonempty_list" (.integer 0) (basic "any" (.integer 0)))) := rfl
  obtain ⟨finish, improper, checks, _, _⟩ :=
    nonempty_step d first rest (.integer 0) (basic "any" (.integer 0))
  rw [checks, show Lynx.Except.tryWith _ _ _ = properGuard (.cons first rest) from rfl,
    guarded] at step
  rcases known with rfl | rfl <;> exact ⟨_, _, step, rfl, proper⟩

end Elixir.Ham.TypeEngineLawsTest
