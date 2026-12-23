module

public import Lynx
public import Elixir.Ham.TypeCheckerLawsTest
public import Erlang.program

/-!
Lemmas about `Ham.TypeChecker.match_some/2` with `match_call/3`, which match a call against
each typespec of a function until one accepts it. `call_accepted` and `call_rejected` give
what `match_call/3` returns from what `call_verdict/3`, in the law file, says of a typespec.
`fold_accepts` and `fold_rejects` follow the fold of `match_some/2` over the typespecs, by
induction on them.

A call runs at a depth one level below that of the fold over typespecs, and the matcher
another one below. `match_call/3` calls `Ham.TypeEngine.match_type/2` for the arguments and
for the return value at its own depth, so that what the laws require of both holds there.
-/

public section

namespace Elixir.Ham.TypeCheckerLawsTest

open Lynx (Term)
open Erlang.erlang

/-- The dispatcher laws run with, at a given call depth. -/
abbrev at_ (depth : Nat) : Lynx.Dispatcher :=
  Lynx.Dispatcher.ofTable Erlang.program.fun_table depth

/-- What a typespec or a type that rejects returns: reasons, in a proper list. -/
abbrev errors (reasons : List Term) : Term := .tuple #[.atom "error", .list reasons]

theorem proper_list_true : ∀ l : List Term, «proper_list?/1» (.list l) = .ok (.atom "true")
  | [] => by simp [«proper_list?/1»]
  | x :: l => by rw [Term.list_cons, «proper_list?/1».eq_def]; exact proper_list_true l

/-- `proper_list?/1` says `true` of proper lists, and `false` of anything else. -/
theorem proper_cases : ∀ {x b : Term}, «proper_list?/1» x = .ok b →
    (b = .atom "true" ∧ ∃ l, x = .list l) ∨ b = .atom "false"
  | .cons a rest, b, h => by
    rw [«proper_list?/1».eq_def] at h
    rcases proper_cases h with ⟨rfl, l, rfl⟩ | rfl
    · exact .inl ⟨rfl, a :: l, by simp⟩
    · exact .inr rfl
  | .nil, b, h => .inl ⟨by simpa [«proper_list?/1»] using h.symm, [], rfl⟩
  | .integer _, b, h | .float _, b, h | .atom _, b, h | .reference _, b, h | .function .., b, h
  | .pid _, b, h | .tuple _, b, h | .map _, b, h | .bitstring .., b, h => by
    exact .inr (by simpa [«proper_list?/1», «=:=/2»] using h.symm)

/-- What a verdict says about matching the value against the type. -/
theorem verdict_cases {d : Nat} {v t x : Term}
    (h : «verdict/2» (at_ d) v t = .ok x) :
    (x = .atom "true" ∧ Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v t = .ok (.atom "ok")) ∨
    (x = .atom "false" ∧ ∃ reasons,
      Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v t = .ok (errors reasons)) ∨
    x = .atom "nil" := by
  unfold «verdict/2» at h
  cases outcome : Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v t with
  | error => simp [outcome] at h
  | ok result =>
    simp only [outcome, Lynx.Except.ok_bind] at h
    split at h
    · exact .inl ⟨by simpa using h.symm, rfl⟩
    · rename_i reasons
      cases proper : «proper_list?/1» reasons with
      | error => simp [proper] at h
      | ok b =>
        simp only [proper, Lynx.Except.ok_bind, Lynx.Except.guard] at h
        rcases proper_cases proper with ⟨rfl, l, rfl⟩ | rfl
        · exact .inr (.inl ⟨by simpa [Lynx.Except.tryWith, Term.isMember] using h.symm, l, rfl⟩)
        · exact .inr (.inr (by simpa [Lynx.Except.tryWith, Term.isMember] using h.symm))
    · exact .inr (.inr (by simpa using h.symm))

/-- What `both/2` accepts. -/
abbrev Boolean (x : Term) : Prop := x = .atom "true" ∨ x = .atom "false"

open Classical in
theorem is_boolean_eq (x : Term) :
    «is_boolean/1» x = .ok (if Boolean x then Term.true else Term.false) := by
  unfold «is_boolean/1»
  split <;> simp_all

/-- `both/2` says `true` when both are, and `false` when both are Booleans but not both
`true`. -/
theorem both_cases {a b x : Term} (h : «both/2» a b = .ok x) :
    (x = .atom "true" ∧ a = .atom "true" ∧ b = .atom "true") ∨
    (x = .atom "false" ∧ Boolean a ∧ Boolean b ∧ ¬(a = .atom "true" ∧ b = .atom "true")) ∨
    x = .atom "nil" := by
  unfold «both/2» at h
  split at h
  · exact .inl ⟨by simpa using h.symm, rfl, rfl⟩
  · rename_i not_both
    simp only [Lynx.Except.guard, Lynx.Except.andAlso, is_boolean_eq] at h
    right
    by_cases ha : Boolean a <;> by_cases hb : Boolean b <;>
      simp [ha, hb, Term.true, Term.false] at h
    · exact .inl ⟨h.symm, ha, hb, fun ⟨x, y⟩ => not_both x y⟩
    all_goals exact .inr h.symm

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

/-- Keeping the error with the most reasons gives an error with some. -/
theorem most_reasons_errors (result reason : Term) (reasons : List Term) :
    ∃ first rest, Elixir.Ham.TypeChecker.«most_reasons/2» result (.cons reason (.list reasons)) =
      .ok (errors (first :: rest)) := by
  unfold Elixir.Ham.TypeChecker.«most_reasons/2»
  split
  · rename_i kept
    have listed : Term.cons reason (.list reasons) = .list (reason :: reasons) := rfl
    rw [listed]
    cases counted : «length/1» kept with
    | error e =>
      obtain rfl := length_fails kept counted
      exact ⟨reason, reasons, by simp [Lynx.Except.tryWith]⟩
    | ok n =>
      obtain ⟨l, rfl, rfl⟩ := «length/1_eq_ok».mp counted
      by_cases longer : (reason :: reasons).length ≤ l.length
      · cases l with
        | nil => simp at longer
        | cons first rest =>
          refine ⟨first, rest, ?_⟩
          have shorter : reasons.length ≤ rest.length := by simpa using longer
          rw [«length/1_list» (reason :: reasons)]
          simp [«>=/2_integers», shorter, Term.true]
      · refine ⟨reason, reasons, ?_⟩
        have shorter : ¬((reasons.length : Int) + 1 ≤ l.length) := by simp at longer; omega
        rw [«length/1_list» (reason :: reasons)]
        simp [«>=/2_integers», shorter, Term.false]
  · exact ⟨reason, reasons, rfl⟩

/-- Arguments that are all accepted leave the result as it was. -/
theorem args_accepted (d : Nat) : ∀ (args types result : Term) (i : Int),
    «args_verdict/2» (at_ d) args types = .ok (.atom "true") →
      Elixir.Ham.TypeChecker.«match_args/4» (at_ d) args types (.integer i) result = .ok result
  | .cons arg args, types, result, i, h => by
    cases types
    case cons type types =>
      rw [«args_verdict/2».eq_def] at h
      cases hv : «verdict/2» (at_ d) arg type with
      | error => simp [hv] at h
      | ok x =>
        cases hr : «args_verdict/2» (at_ d) args types with
        | error => simp [hv, hr] at h
        | ok y =>
          simp only [hv, hr, Lynx.Except.ok_bind] at h
          rcases both_cases h with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | h
          · rcases verdict_cases hv with ⟨-, matched⟩ | ⟨h, -⟩ | h
            · rw [Elixir.Ham.TypeChecker.«match_args/4».eq_def]
              simp [matched, args_accepted d args types result (i + 1) hr]
            all_goals simp at h
          all_goals simp at h
    all_goals simp [«args_verdict/2»] at h
  | .nil, _, _, _, _ | .integer _, _, _, _, _ | .float _, _, _, _, _ | .atom _, _, _, _, _
  | .reference _, _, _, _, _ | .function .., _, _, _, _ | .pid _, _, _, _, _
  | .tuple _, _, _, _, _ | .map _, _, _, _, _ | .bitstring .., _, _, _, _ => by
    simp [Elixir.Ham.TypeChecker.«match_args/4»]

/-- Arguments of which some are rejected give an error with reasons. -/
theorem args_rejected (d : Nat) : ∀ (args types result : Term) (i : Int),
    «args_verdict/2» (at_ d) args types = .ok (.atom "false") →
      ∃ first rest, Elixir.Ham.TypeChecker.«match_args/4» (at_ d) args types (.integer i) result =
        .ok (errors (first :: rest))
  | .cons arg args, types, result, i, h => by
    cases types
    case cons type types =>
      rw [«args_verdict/2».eq_def] at h
      cases hv : «verdict/2» (at_ d) arg type with
      | error => simp [hv] at h
      | ok x =>
        cases hr : «args_verdict/2» (at_ d) args types with
        | error => simp [hv, hr] at h
        | ok y =>
          simp only [hv, hr, Lynx.Except.ok_bind] at h
          rcases both_cases h with ⟨h, -⟩ | ⟨-, hx, hy, not_both⟩ | h
          · simp at h
          · rw [Elixir.Ham.TypeChecker.«match_args/4».eq_def]
            rcases verdict_cases hv with ⟨rfl, matched⟩ | ⟨rfl, reasons, matched⟩ | rfl
            · -- The first argument is accepted, so another one is rejected
              rcases hy with rfl | rfl
              · exact absurd ⟨rfl, rfl⟩ not_both
              · simpa [matched] using args_rejected d args types result (i + 1) hr
            · obtain ⟨first, rest, kept⟩ := most_reasons_errors result
                (.tuple #[.atom "arg_type_mismatch", .integer i, arg, type]) reasons
              simp only [matched, Lynx.Except.ok_bind]
              rcases hy with rfl | rfl
              · exact ⟨first, rest, by simp [kept, args_accepted d args types _ (i + 1) hr]⟩
              · simpa [kept] using args_rejected d args types _ (i + 1) hr
            · rcases hx with h | h <;> simp at h
          · simp at h
    all_goals simp [«args_verdict/2»] at h
  | .nil, types, _, _, h | .integer _, types, _, _, h | .float _, types, _, _, h
  | .atom _, types, _, _, h | .reference _, types, _, _, h | .function .., types, _, _, h
  | .pid _, types, _, _, h | .tuple _, types, _, _, h | .map _, types, _, _, h
  | .bitstring .., types, _, _, h => by
    cases types <;> simp [«args_verdict/2»] at h

abbrev funOf (line product types type : Term) : Term :=
  .tuple #[.atom "type", line, .atom "fun",
    .list [.tuple #[.atom "type", product, .atom "product", types], type]]

/-- A typespec that `call_verdict/3` judges is a function type. -/
theorem judged_fun {d : Nat} {args rv spec x : Term}
    (h : «call_verdict/3» (at_ d) args rv spec = .ok x) (judged : x ≠ .atom "nil") :
    ∃ line product types type, spec = funOf line product types type ∧ ∃ a r,
      «args_verdict/2» (at_ d) args types = .ok a ∧ «verdict/2» (at_ d) rv type = .ok r ∧
      «both/2» a r = .ok x := by
  unfold «call_verdict/3» at h
  split at h
  · rename_i line product types type
    cases ha : «args_verdict/2» (at_ d) args types with
    | error => simp [ha] at h
    | ok a =>
      cases hr : «verdict/2» (at_ d) rv type with
      | error => simp [ha, hr] at h
      | ok r =>
        simp only [ha, hr, Lynx.Except.ok_bind] at h
        exact ⟨line, product, types, type, rfl, a, r, ha, hr, h⟩
  · simp at h
    exact absurd h.symm judged

/-- A typespec accepts a call when it accepts the arguments and the return value. -/
theorem call_accepted {d : Nat} {args rv spec : Term}
    (h : «call_verdict/3» (at_ (d + 1)) args rv spec = .ok (.atom "true")) :
    Elixir.Ham.TypeChecker.«match_call/3» (at_ (d + 1)) args rv spec = .ok (.atom "ok") := by
  obtain ⟨line, product, types, type, rfl, a, r, ha, hr, both⟩ := judged_fun h (by simp)
  rcases both_cases both with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | h
  · rcases verdict_cases hr with ⟨-, matched⟩ | ⟨h, -⟩ | h
    · simp [Elixir.Ham.TypeChecker.«match_call/3», Elixir.Ham.TypeChecker.«match_args/2»,
        Elixir.Ham.TypeChecker.«match_return_value/2», args_accepted (d + 1) args types _ 0 ha, matched]
      simp [Elixir.Enum.«reduce/3», Elixir.Enum.«-reduce/3-lists^foldl/2-/3»,
        Erlang.program.«Elixir.Ham.TypeChecker:-match_call/3-fun-0-/2».pure,
        Elixir.Ham.TypeChecker.«-match_call/3-fun-0-/2», «is_function/2»]
    all_goals simp at h
  all_goals simp at h

/-- A typespec rejects a call with reasons when it rejects an argument or the return value. -/
theorem call_rejected {d : Nat} {args rv spec : Term}
    (h : «call_verdict/3» (at_ (d + 1)) args rv spec = .ok (.atom "false")) :
    ∃ first rest,
      Elixir.Ham.TypeChecker.«match_call/3» (at_ (d + 1)) args rv spec = .ok (errors (first :: rest)) := by
  obtain ⟨line, product, types, type, rfl, a, r, ha, hr, both⟩ := judged_fun h (by simp)
  rcases both_cases both with ⟨h, -⟩ | ⟨-, hx, hy, not_both⟩ | h
  · simp at h
  · simp only [Elixir.Ham.TypeChecker.«match_call/3», Elixir.Ham.TypeChecker.«match_args/2»,
      Elixir.Ham.TypeChecker.«match_return_value/2»]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd ⟨rfl, rfl⟩ not_both
    · rcases verdict_cases hr with ⟨h, -⟩ | ⟨-, reasons, matched⟩ | h
      · simp at h
      · refine ⟨.tuple #[.atom "return_type_mismatch", rv, type], reasons, ?_⟩
        simp [args_accepted (d + 1) args types _ 0 ha, matched, Elixir.Enum.«reduce/3»,
          Elixir.Enum.«-reduce/3-lists^foldl/2-/3»,
          Erlang.program.«Elixir.Ham.TypeChecker:-match_call/3-fun-0-/2».pure,
          Elixir.Ham.TypeChecker.«-match_call/3-fun-0-/2», «is_function/2»]
        rw [← Term.list_cons, «++/2_list_nil»]
        rfl
      · simp at h
    · rcases verdict_cases hr with ⟨-, matched⟩ | ⟨h, -⟩ | h
      · obtain ⟨first, rest, rejected⟩ := args_rejected (d + 1) args types (.atom "ok") 0 ha
        refine ⟨first, rest, ?_⟩
        simp [rejected, matched, Elixir.Enum.«reduce/3»,
          Elixir.Enum.«-reduce/3-lists^foldl/2-/3»,
          Erlang.program.«Elixir.Ham.TypeChecker:-match_call/3-fun-0-/2».pure,
          Elixir.Ham.TypeChecker.«-match_call/3-fun-0-/2», «is_function/2»]
        rw [«++/2_list_nil»]
        rfl
      all_goals simp at h
    · rcases verdict_cases hr with ⟨h, -⟩ | ⟨-, reasons, matched⟩ | h
      · simp at h
      · obtain ⟨first, rest, rejected⟩ := args_rejected (d + 1) args types (.atom "ok") 0 ha
        refine ⟨first, rest ++ .tuple #[.atom "return_type_mismatch", rv, type] :: reasons, ?_⟩
        simp [rejected, matched, Elixir.Enum.«reduce/3»,
          Elixir.Enum.«-reduce/3-lists^foldl/2-/3»,
          Erlang.program.«Elixir.Ham.TypeChecker:-match_call/3-fun-0-/2».pure,
          Elixir.Ham.TypeChecker.«-match_call/3-fun-0-/2», «is_function/2»]
        rw [← Term.list_cons, «++/2_list_nil», Lynx.Except.ok_bind, «++/2_lists»]
        simp
      · simp at h
  · simp at h

/-- The function the laws give `match_some/2`, which matches a call against a typespec. -/
abbrev matcherOf (args rv : Term) : Term :=
  .function false "Elixir.Ham.TypeCheckerLawsTest" "-matcher/2-fun-0-" 1 #[args, rv]

/-- The function `match_some/2` folds the typespecs with. -/
abbrev folder (args rv : Term) : Term :=
  .function false "Elixir.Ham.TypeChecker" "-match_some/2-fun-0-" 2 #[matcherOf args rv]

/-- Folding the typespecs halts with `ok` at the first one that accepts the call. -/
theorem fold_accepts (d : Nat) (args rv : Term) : ∀ (specs : Term) (l : List Term),
    «some_accepts?/3» (at_ (d + 1)) specs args rv = .ok (.atom "true") →
      Elixir.Enumerable.List.«reduce/3» (at_ (d + 3)) specs
          (.tuple #[.atom "cont", errors l]) (folder args rv) =
        .ok (.tuple #[.atom "halted", .atom "ok"])
  | .cons spec specs, l, h => by
    rw [«some_accepts?/3».eq_def] at h
    cases hv : «call_verdict/3» (at_ (d + 1)) args rv spec with
    | error => simp [hv] at h
    | ok x =>
      simp only [hv, Lynx.Except.ok_bind] at h
      rw [Elixir.Enumerable.List.«reduce/3».eq_def]
      simp only [Erlang.program.«Elixir.Ham.TypeChecker:-match_some/2-fun-0-/2».pure,
        Elixir.Ham.TypeChecker.«-match_some/2-fun-0-/3»,
        Erlang.program.«Elixir.Ham.TypeCheckerLawsTest:-matcher/2-fun-0-/1».pure,
        «-matcher/2-fun-0-/3»]
      split at h
      · simp [call_accepted hv, Elixir.Enumerable.List.«reduce/3»]
      · obtain ⟨first, rest, rejected⟩ := call_rejected hv
        simp only [rejected, Lynx.Except.ok_bind]
        rw [«length/1_list», Lynx.Except.ok_bind, «length/1_list», Lynx.Except.ok_bind,
          «>=/2_integers»]
        by_cases keep : (rest.length : Int) + 1 ≤ l.length
        · simpa [keep, Term.true] using fold_accepts d args rv specs l h
        · simpa [keep, Term.false] using fold_accepts d args rv specs (first :: rest) h
      all_goals simp at h
  | .nil, _, h | .integer _, _, h | .float _, _, h | .atom _, _, h | .reference _, _, h
  | .function .., _, h | .pid _, _, h | .tuple _, _, h | .map _, _, h | .bitstring .., _, h => by
    simp [«some_accepts?/3»] at h

/-- Folding typespecs that all reject the call keeps the error with the most reasons, which
has some once a typespec rejected it. -/
theorem fold_rejects (d : Nat) (args rv : Term) : ∀ (specs : Term) (l : List Term),
    «all_reject?/3» (at_ (d + 1)) specs args rv = .ok (.atom "true") →
      ∃ kept, Elixir.Enumerable.List.«reduce/3» (at_ (d + 3)) specs
          (.tuple #[.atom "cont", errors l]) (folder args rv) =
        .ok (.tuple #[.atom "done", errors kept]) ∧
        ((l ≠ [] ∨ specs ≠ .nil) → kept ≠ [])
  | .cons spec specs, l, h => by
    rw [«all_reject?/3».eq_def] at h
    cases hv : «call_verdict/3» (at_ (d + 1)) args rv spec with
    | error => simp [hv] at h
    | ok x =>
      simp only [hv, Lynx.Except.ok_bind] at h
      rw [Lynx.Except.andAlso_eq_true] at h
      obtain ⟨rejects, rest_reject⟩ := h
      simp [«=:=/2»] at rejects
      subst rejects
      obtain ⟨first, rest, rejected⟩ := call_rejected hv
      rw [Elixir.Enumerable.List.«reduce/3».eq_def]
      simp only [Erlang.program.«Elixir.Ham.TypeChecker:-match_some/2-fun-0-/2».pure,
        Elixir.Ham.TypeChecker.«-match_some/2-fun-0-/3»,
        Erlang.program.«Elixir.Ham.TypeCheckerLawsTest:-matcher/2-fun-0-/1».pure,
        «-matcher/2-fun-0-/3», rejected, Lynx.Except.ok_bind]
      rw [«length/1_list», Lynx.Except.ok_bind, «length/1_list», Lynx.Except.ok_bind,
        «>=/2_integers»]
      by_cases keep : (rest.length : Int) + 1 ≤ l.length
      · obtain ⟨kept, folds, some⟩ := fold_rejects d args rv specs l rest_reject
        have filled : l ≠ [] := by rintro rfl; simp at keep; omega
        exact ⟨kept, by simpa [keep, Term.true] using folds, fun _ => some (.inl filled)⟩
      · obtain ⟨kept, folds, some⟩ := fold_rejects d args rv specs (first :: rest) rest_reject
        exact ⟨kept, by simpa [keep, Term.false] using folds, fun _ => some (.inl (by simp))⟩
  | .nil, l, _ => ⟨l, by simp [Elixir.Enumerable.List.«reduce/3»], by simp⟩
  | .integer _, _, h | .float _, _, h | .atom _, _, h | .reference _, _, h
  | .function .., _, h | .pid _, _, h | .tuple _, _, h | .map _, _, h | .bitstring .., _, h => by
    simp [«all_reject?/3», «=:=/2»] at h

/-- `match_some/2` accepts a call that some typespec accepts. -/
theorem some_accepted (d : Nat) (specs args rv : Term)
    (h : «some_accepts?/3» (at_ (d + 1)) specs args rv = .ok (.atom "true")) :
    Elixir.Ham.TypeChecker.«match_some/2» (at_ (d + 3)) specs (matcherOf args rv) =
      .ok (.atom "ok") := by
  have folded := fold_accepts d args rv specs [] h
  cases specs
  case cons spec rest =>
    unfold Elixir.Ham.TypeChecker.«match_some/2»
    simp only [Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3»]
    simp [Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1»]
    rw [show Term.tuple #[.atom "error", .nil] = errors [] from rfl, folded]
    rfl
  all_goals simp [«some_accepts?/3»] at h

/-- `match_some/2` rejects with reasons a call that every typespec rejects. -/
theorem all_rejected (d : Nat) (spec rest args rv : Term)
    (h : «all_reject?/3» (at_ (d + 1)) (.cons spec rest) args rv = .ok (.atom "true")) :
    ∃ first reasons, Elixir.Ham.TypeChecker.«match_some/2» (at_ (d + 3)) (.cons spec rest)
      (matcherOf args rv) = .ok (errors (first :: reasons)) := by
  obtain ⟨kept, folded, some⟩ := fold_rejects d args rv (.cons spec rest) [] h
  obtain ⟨first, reasons, rfl⟩ : ∃ first reasons, kept = first :: reasons := by
    cases kept with
    | nil => exact absurd rfl (some (.inr (by simp)))
    | cons first reasons => exact ⟨first, reasons, rfl⟩
  refine ⟨first, reasons, ?_⟩
  unfold Elixir.Ham.TypeChecker.«match_some/2»
  simp only [Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3»]
  simp [Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1»]
  rw [show Term.tuple #[.atom "error", .nil] = errors [] from rfl, folded]
  rfl

/-! ### Strict mode

`match_all/4` matches the call against the module's own typespecs, at its own depth, and then
`check_callbacks/3` against those of each behaviour, through a function that
`Enum.find_value/3` calls a level below. So what the laws require of the behaviours is used a
level below what they require of the module. -/

/-- `match_some/2` accepts any call when there are no typespecs. -/
theorem none_accepted (d : Nat) (matcher : Term) :
    Elixir.Ham.TypeChecker.«match_some/2» (at_ d) .nil matcher = .ok (.atom "ok") := by
  cases d <;> rfl

/-- `match_some/2` accepts a call that the typespecs accept, or when there are none. -/
theorem accepted_ok (d : Nat) (specs args rv : Term)
    (h : «accepted?/3» (at_ (d + 1)) specs args rv = .ok (.atom "true")) :
    Elixir.Ham.TypeChecker.«match_some/2» (at_ (d + 3)) specs (matcherOf args rv) =
      .ok (.atom "ok") := by
  unfold «accepted?/3» at h
  rw [Lynx.Except.orElse_eq_true] at h
  rcases h with none | ⟨-, some⟩
  · simp [«=:=/2»] at none
    subst none
    exact none_accepted _ _
  · exact some_accepted d specs args rv some

/-- The function `check_callbacks/3` gives `Enum.find_value/3`. -/
abbrev checker (name arity args rv : Term) : Term :=
  .function false "Elixir.Ham.TypeChecker" "-check_callbacks/3-fun-0-" 1
    #[arity, name, matcherOf args rv]

/-- What `check_callbacks/3` reports for a behaviour whose typespecs reject the call. -/
abbrev mismatch (behaviour name arity : Term) : Term :=
  .tuple #[.atom "callback_mismatch", .tuple #[behaviour, name, arity]]

/-- Behaviours whose typespecs all accept the call: nothing is found. -/
theorem callbacks_ok (d : Nat) (name arity args rv : Term) : ∀ callbacks : Term,
    «callbacks_accept?/3» (at_ (d + 1)) callbacks args rv = .ok (.atom "true") →
      Elixir.Enum.«find_value_list/3» (at_ (d + 4)) callbacks (.atom "ok")
        (checker name arity args rv) = .ok (.atom "ok")
  | .cons entry rest, h => by
    rw [«callbacks_accept?/3».eq_def] at h
    split at h
    · rename_i behaviour specs callbacks same
      simp only [Term.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      rw [Lynx.Except.andAlso_eq_true] at h
      obtain ⟨accepted, rest_accept⟩ := h
      rw [Elixir.Enum.«find_value_list/3».eq_def]
      simp only [Erlang.program.«Elixir.Ham.TypeChecker:-check_callbacks/3-fun-0-/1».pure,
        Elixir.Ham.TypeChecker.«-check_callbacks/3-fun-0-/4», accepted_ok d specs args rv accepted]
      simp [Term.isMember, callbacks_ok d name arity args rv rest rest_accept]
    · simp [«=:=/2»] at h
  | .nil, _ => by simp [Elixir.Enum.«find_value_list/3»]
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h | .pid _, h
  | .tuple _, h | .map _, h | .bitstring .., h => by
    simp [«callbacks_accept?/3», «=:=/2»] at h

/-- `check_callbacks/3` accepts a call that the typespecs of every behaviour accept. -/
theorem callbacks_checked (d : Nat) (module name arity args rv callbacks : Term)
    (h : «callbacks_accept?/3» (at_ (d + 1)) callbacks args rv = .ok (.atom "true")) :
    Elixir.Ham.TypeChecker.«check_callbacks/3» (at_ (d + 4)) (.tuple #[module, name, arity])
      callbacks (matcherOf args rv) = .ok (.atom "ok") := by
  have found := callbacks_ok d name arity args rv callbacks h
  simp only [Elixir.Ham.TypeChecker.«check_callbacks/3», Elixir.Enum.«find_value/3»]
  cases callbacks
  case cons | nil => simpa [Lynx.Except.tryWith, «is_list/1»] using found
  all_goals simp [«callbacks_accept?/3», «=:=/2»] at h

/-- The behaviour that `check_callbacks/3` names is exactly equal to the one expected. -/
abbrev Same (found expected : Term) : Prop :=
  Term.compareExact (Term.fuel found expected) found expected = .eq

/-- The first behaviour whose typespecs all reject the call is found, with their reasons. -/
theorem callbacks_rejected (d : Nat) (name arity args rv behaviour : Term) : ∀ callbacks : Term,
    «rejected_by?/4» (at_ (d + 1)) callbacks behaviour args rv = .ok (.atom "true") →
      ∃ found first rest, Same found behaviour ∧
        Elixir.Enum.«find_value_list/3» (at_ (d + 4)) callbacks (.atom "ok")
          (checker name arity args rv) = .ok (errors (mismatch found name arity :: first :: rest))
  | .cons entry callbacks, h => by
    rw [«rejected_by?/4».eq_def] at h
    split at h
    · rename_i found specs rest same
      simp only [Term.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      cases accepted : «accepted?/3» (at_ (d + 1)) specs args rv with
      | error => simp [accepted] at h
      | ok x =>
        simp only [accepted, Lynx.Except.ok_bind] at h
        rw [Elixir.Enum.«find_value_list/3».eq_def]
        simp only [Erlang.program.«Elixir.Ham.TypeChecker:-check_callbacks/3-fun-0-/1».pure,
          Elixir.Ham.TypeChecker.«-check_callbacks/3-fun-0-/4»]
        split at h
        · rw [accepted_ok d specs args rv accepted]
          simpa [Lynx.Except.tryWith, Term.isMember] using
            callbacks_rejected d name arity args rv behaviour callbacks h
        · simp only [Lynx.Except.andAlso_eq_true] at h
          obtain ⟨⟨same, some⟩, rejected⟩ := h
          simp [«=:=/2»] at same
          cases specs
          case cons spec others =>
            obtain ⟨first, reasons, step⟩ := all_rejected d spec others args rv rejected
            refine ⟨found, first, reasons, same, ?_⟩
            simp [step, Term.isMember]
          all_goals simp [«=/=/2», «all_reject?/3», «=:=/2»] at some rejected
        · simp at h
    · simp at h
  | .nil, h | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function .., h
  | .pid _, h | .tuple _, h | .map _, h | .bitstring .., h => by
    simp [«rejected_by?/4»] at h

/-- `check_callbacks/3` rejects a call with the first behaviour whose typespecs reject it. -/
theorem callback_rejected (d : Nat) (module name arity args rv behaviour callbacks : Term)
    (h : «rejected_by?/4» (at_ (d + 1)) callbacks behaviour args rv = .ok (.atom "true")) :
    ∃ found first rest, Same found behaviour ∧ Elixir.Ham.TypeChecker.«check_callbacks/3»
      (at_ (d + 4)) (.tuple #[module, name, arity]) callbacks (matcherOf args rv) =
        .ok (errors (mismatch found name arity :: first :: rest)) := by
  obtain ⟨found, first, rest, same, step⟩ :=
    callbacks_rejected d name arity args rv behaviour callbacks h
  refine ⟨found, first, rest, same, ?_⟩
  simp only [Elixir.Ham.TypeChecker.«check_callbacks/3», Elixir.Enum.«find_value/3»]
  cases callbacks
  case cons => simpa [Lynx.Except.tryWith, «is_list/1»] using step
  all_goals simp [«rejected_by?/4»] at h

/-- A callback that names a behaviour exactly equal to the one expected is the one expected. -/
theorem same_callback {found behaviour : Term} (name arity : Term) (same : Same found behaviour) :
    «=:=/2» (.tuple #[found, name, arity]) (.tuple #[behaviour, name, arity]) =
      .ok (.atom "true") := by
  simp only [«=:=/2», Term.equalExact_eq_decide, Term.compareExact_tuple]
  simp [List.compareLex_cons_cons, List.compareLex_nil_nil, same, Term.true]

end Elixir.Ham.TypeCheckerLawsTest
