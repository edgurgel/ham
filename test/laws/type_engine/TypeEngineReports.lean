module

public import TypeEngineSteps

/-!
What it means for `Ham.TypeEngine.match_type/2` never to raise, and why it does not
for unions, lists and tuples when it does not for the types that they depend on.
-/

public section

namespace Elixir.Ham.TypeEngineLawsTest

open Lynx (Term)
open Erlang.erlang

/-- What the spec of `match_type/2` says it returns, with at least one reason. -/
abbrev Reports (outcome : Except Lynx.Exception Term) : Prop :=
  outcome = .ok (.atom "ok") ∨ ∃ reason reasons, outcome = .ok (errors (reason :: reasons))

theorem guarded_reports {condition : Except Lynx.Exception Term} (v type : Term)
    (returns : condition ≠ .error .exhausted) : Reports (guarded condition v type) := by
  have rejects : Reports (Elixir.Ham.TypeEngine.«type_mismatch/2» v type) := .inr ⟨_, _, rfl⟩
  cases condition with
  | error exception => cases exception <;> first | exact rejects | exact absurd rfl returns
  | ok value =>
    simp only [guarded, Lynx.Except.guard_ok]
    split
    · exact .inl rfl
    · exact rejects

macro "evaluate" v:ident : tactic =>
  `(tactic| (cases $v:ident <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩))

theorem any_reports (d : Nat) (v line : Term) :
    Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 8)) v (basic "any" line)) := by evaluate v

/-- Matching any value with the type reports, from some call depth on. -/
abbrev Checks (type : Term) : Prop :=
  ∃ bound, ∀ depth, bound ≤ depth → ∀ v,
    Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ depth) v type)

theorem checks_from (bound : Nat) {type : Term}
    (reports : ∀ d v, Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + bound)) v type)) :
    Checks type :=
  ⟨bound, fun depth enough v => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
    exact reports d v⟩

/-- A type checked as another one. -/
theorem checks_as {type other : Term}
    (step : ∀ d v, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v type =
      Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v other) :
    Checks other → Checks type
  | ⟨bound, reports⟩ => checks_from (bound + 1) fun d v => by
    rw [← Nat.add_assoc, step]
    exact reports _ (by omega) v

theorem checks_all : ∀ {types : List Term}, (∀ type ∈ types, Checks type) →
    ∃ bound, ∀ depth, bound ≤ depth → ∀ type ∈ types, ∀ v,
      Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ depth) v type)
  | [], _ => ⟨0, by simp⟩
  | type :: types, checks => by
    obtain ⟨first, reports⟩ := checks type (by simp)
    obtain ⟨others, report⟩ := checks_all (types := types) fun type known => checks type (by simp [known])
    exact ⟨max first others, fun depth enough => List.forall_mem_cons.mpr
      ⟨reports depth (by omega), report depth (by omega)⟩⟩

theorem members_report (d : Nat) (v : Term) : ∀ types : List Term,
    (∀ type ∈ types, Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v type)) →
    «accepts_some?/2» (at_ d) v (.list types) = .ok Term.true ∨
      ∀ type ∈ types, ∃ reasons,
        Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v type = .ok (errors reasons)
  | [], _ => .inr (by simp)
  | type :: types, reports => by
    rcases reports type (by simp) with accepts | ⟨reason, reasons, rejects⟩
    · exact .inl (by simp [«accepts_some?/2», accepts])
    · rcases members_report d v types fun type known => reports type (by simp [known]) with some | none
      · exact .inl (by simpa [«accepts_some?/2», rejects] using some)
      · exact .inr (List.forall_mem_cons.mpr ⟨⟨_, rejects⟩, none⟩)

theorem checks_union (line first : Term) (rest : List Term)
    (checks : ∀ type ∈ first :: rest, Checks type) : Checks (unionOf line (.list (first :: rest))) := by
  obtain ⟨bound, reports⟩ := checks_all checks
  refine checks_from (bound + 3) fun d v => ?_
  rcases members_report (d + bound + 1) v _ fun type known =>
    reports _ (by omega) type known v with accepted | rejected
  · exact .inl (union_accepts (d + bound + 1) v line _ accepted)
  · exact .inr (union_rejects (d + bound) v line first rest rejected)

/-- What searching for an element that is rejected finds. -/
abbrev Finds (outcome : Except Lynx.Exception Term) : Prop :=
  outcome = .ok (.atom "nil") ∨ ∃ reason reasons, outcome = .ok (errors (reason :: reasons))

theorem elements_report (d : Nat) (type : Term)
    (reports : ∀ v, Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v type)) :
    ∀ (elems : List Term) (i : Int), ∃ indexed,
      Elixir.Enum.«with_index_list/2» (.list elems) (.integer i) = .ok (.list indexed) ∧
      Finds (Elixir.Enum.«find_value_list/3» (at_ (d + 1)) (.list indexed) (.atom "nil")
        (elementCheck type))
  | [], i => ⟨[], by simp [Elixir.Enum.«with_index_list/2»],
      .inl (by simp [Elixir.Enum.«find_value_list/3»])⟩
  | elem :: elems, i => by
    obtain ⟨indexed, indexes, finds⟩ := elements_report d type reports elems (i + 1)
    refine ⟨.tuple #[elem, .integer i] :: indexed, by
      simp [Elixir.Enum.«with_index_list/2», indexes], ?_⟩
    rcases reports elem with accepts | ⟨reason, reasons, rejects⟩
    · simpa [Elixir.Enum.«find_value_list/3»,
        Erlang.program.«Elixir.Ham.TypeEngine:-match_type/2-fun-2-/1».pure,
        Elixir.Ham.TypeEngine.«-match_type/2-fun-2-/2», accepts] using finds
    · exact .inr ⟨.tuple #[.atom "elem_type_mismatch", .integer i, elem, type], reason :: reasons, by
        simp [Elixir.Enum.«find_value_list/3»,
          Erlang.program.«Elixir.Ham.TypeEngine:-match_type/2-fun-2-/1».pure,
          Elixir.Ham.TypeEngine.«-match_type/2-fun-2-/2», rejects]⟩

theorem is_proper (elems : List Term) : «is_list/1» (.list elems) = .ok (.atom "true") := by
  cases elems <;> rfl

theorem finish_reports {finish : Term → Except Lynx.Exception Term} {found}
    (accepts : finish (.atom "nil") = .ok (.atom "ok"))
    (rejects : ∀ items, finish (.tuple items) = .ok (.tuple items)) (finds : Finds found) :
    Reports (found >>= finish) := by
  rcases finds with rfl | ⟨_, _, rfl⟩
  · exact .inl (by simpa using accepts)
  · exact .inr ⟨_, _, by simpa using rejects _⟩

theorem checks_nonempty_list (line type : Term) (checks : Checks type) :
    Checks (listOf "nonempty_list" line type) := by
  obtain ⟨bound, reports⟩ := checks
  refine checks_from (bound + 2) fun d v => ?_
  cases v
  case cons first rest =>
    obtain ⟨finish, improper, step, accepts, rejects⟩ :=
      nonempty_step (d + bound + 1) first rest line type
    rw [← Nat.add_assoc, step]
    cases counted : «length/1» (.cons first rest) with
    | error => rw [length_fails _ counted]; exact .inr ⟨_, _, rfl⟩
    | ok count =>
      obtain ⟨elems, same, rfl⟩ := «length/1_eq_ok».mp counted
      obtain ⟨indexed, indexes, finds⟩ :=
        elements_report (d + bound) type (reports _ (by omega)) elems 0
      have some : (0 : Int) ≤ elems.length := by omega
      rw [same]
      simp only [Elixir.Enum.«with_index/1», Elixir.Enum.«with_index/2», Elixir.Enum.«find_value/2»,
        Elixir.Enum.«find_value/3»]
      simp [indexes, some, -bind_pure_comp]
      exact finish_reports accepts rejects finds
  all_goals first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩

theorem checks_list (line type : Term) (checks : Checks type) : Checks (listOf "list" line type) := by
  obtain ⟨bound, reports⟩ := checks_nonempty_list (.integer 0) type checks
  refine checks_from (bound + 1) fun d v => ?_
  cases v
  case cons first rest =>
    rw [← Nat.add_assoc, list_step]
    exact reports _ (by omega) _
  all_goals first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩

theorem pairs_report (d : Nat) : ∀ (elems types : List Term) (i : Int),
    (∀ type ∈ types, ∀ v, Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v type)) →
    ∃ indexed,
      Elixir.Enum.«with_index_list/2» (.list (pairs elems types)) (.integer i) =
        .ok (.list indexed) ∧
      Finds (Elixir.Enum.«find_value_list/3» (at_ (d + 1)) (.list indexed) (.atom "nil") pairCheck)
  | elem :: elems, type :: types, i, reports => by
    obtain ⟨indexed, indexes, finds⟩ := pairs_report d elems types (i + 1)
      fun type known => reports type (by simp [known])
    refine ⟨.tuple #[.tuple #[elem, type], .integer i] :: indexed, by
      simp [Elixir.Enum.«with_index_list/2», indexes], ?_⟩
    rcases reports type (by simp) elem with accepts | ⟨reason, reasons, rejects⟩
    · simpa [Elixir.Enum.«find_value_list/3»,
        Erlang.program.«Elixir.Ham.TypeEngine:-match_type/2-fun-1-/1».pure,
        Elixir.Ham.TypeEngine.«-match_type/2-fun-1-/1», accepts] using finds
    · exact .inr
        ⟨.tuple #[.atom "tuple_elem_type_mismatch", .integer i, elem, type], reason :: reasons, by
        simp [Elixir.Enum.«find_value_list/3»,
          Erlang.program.«Elixir.Ham.TypeEngine:-match_type/2-fun-1-/1».pure,
          Elixir.Ham.TypeEngine.«-match_type/2-fun-1-/1», rejects]⟩
  | [], types, i, _ | elems, [], i, _ => ⟨[], by simp [Elixir.Enum.«with_index_list/2»],
      .inl (by simp [Elixir.Enum.«find_value_list/3»])⟩

theorem checks_tuple (line : Term) (types : List Term) (checks : ∀ type ∈ types, Checks type) :
    Checks (tupleOf line (.list types)) := by
  obtain ⟨bound, reports⟩ := checks_all checks
  refine checks_from (bound + 2) fun d v => ?_
  cases v
  case tuple elems =>
    obtain ⟨finish, step, accepts, rejects⟩ :=
      tuple_step (d + bound + 1) elems line (.list types) (is_proper types)
    rw [← Nat.add_assoc, step]
    by_cases same : elems.toList.length = types.length
    · obtain ⟨indexed, indexes, finds⟩ :=
        pairs_report (d + bound) elems.toList types 0 (reports _ (by omega))
      have zips := zips_lists elems.toList types [] same
      have size : elems.size = types.length := by simpa using same
      simp only [List.reverse_nil, List.nil_append] at zips
      simp only [Elixir.Enum.«zip/2», Elixir.Enum.«with_index/1», Elixir.Enum.«with_index/2»,
        Elixir.Enum.«find_value/2», Elixir.Enum.«find_value/3»]
      simp [zips, indexes, size, -bind_pure_comp]
      exact finish_reports accepts rejects finds
    · have different : (elems.size : Int) ≠ types.length := by simp at same; omega
      exact .inr ⟨.tuple #[.atom "type_mismatch", .tuple elems, tupleOf line (.list types)], [], by
        simp [different]⟩
  all_goals cases types <;> exact .inr ⟨_, _, rfl⟩

end Elixir.Ham.TypeEngineLawsTest
