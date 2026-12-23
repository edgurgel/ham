module

public import TypeEngineReports

/-!
`Ham.TypeEngine.match_type/2` never raises for literals, ranges, binaries and the
other types that depend on no other type.
-/

public section

namespace Elixir.Ham.TypeEngineLawsTest

open Lynx (Term)
open Erlang.erlang

/-- The forms of a constant expression. -/
inductive Constant : Term → Prop where
  | integer (line : Term) (n : Int) : Constant (.tuple #[.atom "integer", line, .integer n])
  | char (line : Term) (n : Int) : Constant (.tuple #[.atom "char", line, .integer n])
  | unary (line : Term) (name : String) (a : Term) :
    name ∈ ["+", "-", "bnot"] → Constant a → Constant (.tuple #[.atom "op", line, .atom name, a])
  | binary (line : Term) (name : String) (a b : Term) :
    name ∈ ["+", "-", "*", "band", "bor", "bxor", "bsl", "bsr"] → Constant a → Constant b →
      Constant (.tuple #[.atom "op", line, .atom name, a, b])

theorem is_integer {v : Term} (known : «is_integer/1» v = .ok (.atom "true")) :
    ∃ n, v = .integer n := by
  cases v <;> simp at known ⊢

/-- A name that a guard finds among others. -/
theorem is_named {name : Term} : ∀ {names : List String},
    name.isMember (names.map .atom) = .atom "true" → ∃ found ∈ names, name = .atom found
  | [], known => by simp at known
  | candidate :: names, known => by
    by_cases same : name = .atom candidate
    · exact ⟨candidate, by simp, same⟩
    · obtain ⟨found, member, named⟩ := is_named (names := names) (by simpa [same] using known)
      exact ⟨found, by simp [member], named⟩

/-- A clause with a guard returns true when a later clause does, or the guard and the body do. -/
theorem guard_true {condition : Term} {body next : Unit → Except Lynx.Exception Term}
    (known : Lynx.Except.guard (.ok condition) body next = .ok (.atom "true")) :
    condition = .atom "true" ∧ body () = .ok (.atom "true") ∨ next () = .ok (.atom "true") := by
  rw [Lynx.Except.guard_ok] at known
  split at known
  · exact .inl ⟨rfl, known⟩
  · exact .inr known

theorem constant_forms (type : Term) (known : «constant?/1» type = .ok (.atom "true")) :
    Constant type := by
  rw [«constant?/1».eq_def] at known
  split at known
  · obtain ⟨n, rfl⟩ := is_integer known
    exact .integer _ n
  · obtain ⟨n, rfl⟩ := is_integer known
    exact .char _ n
  · simp only at known
    split at known
    · rcases guard_true known with ⟨named, holds⟩ | known
      · obtain ⟨name, member, rfl⟩ := is_named (names := ["+", "-", "bnot"]) named
        exact .unary _ _ _ member (constant_forms _ holds)
      · simp at known
    · split at known
      · rcases guard_true known with ⟨named, holds⟩ | known
        · obtain ⟨name, member, rfl⟩ :=
            is_named (names := ["+", "-", "*", "band", "bor", "bxor", "bsl", "bsr"]) named
          rw [Lynx.Except.andAlso_eq_true] at holds
          exact .binary _ _ _ _ member (constant_forms _ holds.1) (constant_forms _ holds.2)
        · simp at known
      · simp at known
termination_by sizeOf type

theorem constant_value {type : Term} (known : Constant type) :
    ∃ n, Elixir.Ham.TypeEngine.«constant/1» type = .ok (.integer n) := by
  induction known with
  | integer | char => exact ⟨_, rfl⟩
  | unary line name a named _ evaluates =>
    obtain ⟨n, evaluates⟩ := evaluates
    simp only [List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with rfl | rfl | rfl <;>
      simp [Elixir.Ham.TypeEngine.«constant/1», evaluates, «bnot/1»]
  | binary line name a b named _ _ left right =>
    obtain ⟨n, left⟩ := left
    obtain ⟨m, right⟩ := right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Elixir.Ham.TypeEngine.«constant/1», left, right] <;>
      cases n <;> cases m <;> exact ⟨_, rfl⟩

theorem integer_guard (v : Term) (compare : Term → Term → Except Lynx.Exception Term) (n : Int)
    (returns : ∀ m, compare (.integer m) (.integer n) ≠ .error .exhausted) :
    Lynx.Except.andAlso («is_integer/1» v) (compare v (.integer n)) ≠ .error .exhausted := by
  cases v <;> first | exact returns _ | nofun

theorem checks_neg_integer (line : Term) : Checks (basic "neg_integer" line) :=
  checks_from 1 fun d v => by
    rw [neg_integer_step]; exact guarded_reports _ _ (integer_guard v _ _ fun _ => nofun)

theorem checks_non_neg_integer (line : Term) : Checks (basic "non_neg_integer" line) :=
  checks_from 1 fun d v => by
    rw [non_neg_integer_step]; exact guarded_reports _ _ (integer_guard v _ _ fun _ => nofun)

theorem checks_pos_integer (line : Term) : Checks (basic "pos_integer" line) :=
  checks_from 1 fun d v => by
    rw [pos_integer_step]; exact guarded_reports _ _ (integer_guard v _ _ fun _ => nofun)

theorem checks_range (line low high : Term) (lowest : Constant low) (highest : Constant high) :
    Checks (rangeOf line low high) := by
  obtain ⟨l, low_value⟩ := constant_value lowest
  obtain ⟨h, high_value⟩ := constant_value highest
  refine checks_from 1 fun d v => ?_
  rw [range_step d v line low high low_value high_value]
  refine guarded_reports _ _ ?_
  cases v
  case integer n => by_cases above : l ≤ n <;> simp [above]
  all_goals nofun

theorem checks_atom (line atom : Term) : Checks (.tuple #[.atom "atom", line, atom]) :=
  checks_from 1 fun d v => by rw [atom_step]; exact guarded_reports _ _ nofun

/-- Nothing matches a user type, nor a variable other than `_`, so they are unknown types. -/
theorem checks_user_type (line name args : Term) :
    Checks (.tuple #[.atom "user_type", line, name, args]) :=
  checks_from 1 fun d v => by cases v <;> exact .inr ⟨_, _, rfl⟩

theorem checks_var (line name : Term) : Checks (.tuple #[.atom "var", line, name]) :=
  checks_from 1 fun d v => by
    cases name
    case atom s =>
      generalize outcome : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v
        (.tuple #[.atom "var", line, .atom s]) = result
      conv at outcome => lhs; whnf
      split at outcome
      case h_2 => exact .inl outcome.symm
      case h_9 =>
        rename_i value _ _ _ _ _ _ _ _ _ _
        subst outcome
        cases value <;> exact .inr ⟨_, _, rfl⟩
      all_goals (rename_i differs; simp at differs)
    all_goals cases v <;> exact .inr ⟨_, _, rfl⟩

/-- A literal is compared with the integer that an expression evaluates to. -/
abbrev evaluated (d : Nat) (v type : Term) : Prop :=
  Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v type = (do
    let same ← «=:=/2» v (← Elixir.Ham.TypeEngine.«constant/1» type)
    match same with
    | .atom "false" => Elixir.Ham.TypeEngine.«type_mismatch/2» v type
    | .atom "true" => pure (.atom "ok")
    | other => Except.error (Lynx.Exception.error (.tuple #[.atom "case_clause", other])))

theorem checks_expression {type : Term} (constant : Constant type)
    (step : ∀ d v, evaluated d v type) : Checks type := by
  obtain ⟨n, value⟩ := constant_value constant
  refine checks_from 1 fun d v => ?_
  rw [step, value]
  by_cases same : v = .integer n
  · exact .inl (by simp [«=:=/2», same])
  · exact .inr ⟨.tuple #[.atom "type_mismatch", v, type], [], by
      simp [«=:=/2», same, Elixir.Ham.TypeEngine.«type_mismatch/2»]⟩

theorem checks_constant {type : Term} (constant : Constant type) : Checks type := by
  cases constant with
  | integer line n =>
    exact checks_from 1 fun d v => by rw [integer_step]; exact guarded_reports _ _ nofun
  | char line n =>
    exact checks_from 1 fun d v => by rw [char_literal_step]; exact guarded_reports _ _ nofun
  | unary line name a named known =>
    exact checks_expression (.unary line name a named known) fun d v => by cases v <;> rfl
  | binary line name a b named left right =>
    exact checks_expression (.binary line name a b named left right) fun d v => by cases v <;> rfl

theorem checks_any_list (line : Term) : Checks (basic "list" line) :=
  checks_from 1 fun d v => by
    cases v
    case cons first rest =>
      obtain ⟨verdict, _, guards, known⟩ := guards_proper (.cons first rest)
      have step : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.cons first rest)
          (basic "list" line) =
        Lynx.Except.guard (properGuard (.cons first rest)) (fun _ => .ok (.atom "ok"))
          (fun _ => .ok (errors [.tuple #[.atom "improper_list_type_mismatch", basic "list" line]])) :=
        rfl
      rw [step, guards]
      rcases known with rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    all_goals first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩

theorem checks_any (line : Term) : Checks (basic "any" line) := ⟨8, fun depth enough v => by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
  exact any_reports d v line⟩

theorem checks_any_nonempty_list (line : Term) : Checks (basic "nonempty_list" line) := by
  obtain ⟨bound, reports⟩ := checks_nonempty_list (.integer 0) _ (checks_any (.integer 0))
  refine checks_from (bound + 1) fun d v => ?_
  have reports := reports (d + bound) (by omega) v
  cases v
  case cons first rest =>
    obtain ⟨verdict, _, guards, known⟩ := guards_proper (.cons first rest)
    have step : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + bound + 1)) (.cons first rest)
        (basic "nonempty_list" line) =
      Lynx.Except.guard (properGuard (.cons first rest)) (fun _ => .ok (.atom "ok"))
        (fun _ => Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + bound)) (.cons first rest)
          (listOf "nonempty_list" (.integer 0) (basic "any" (.integer 0)))) := rfl
    rw [← Nat.add_assoc, step, guards]
    rcases known with rfl | rfl
    · exact .inl rfl
    · exact reports
  all_goals exact reports

theorem checks_nonempty_binary (line : Term) : Checks (basic "nonempty_binary" line) :=
  checks_from 1 fun d v => by
    have step : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (basic "nonempty_binary" line) =
      guarded (Lynx.Except.andAlso («is_binary/1» v)
        («/=/2» v (.bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)))) v
        (basic "nonempty_binary" line) := by cases v <;> rfl
    rw [step]
    refine guarded_reports _ _ ?_
    cases v
    case bitstring bytes bits valid =>
      by_cases whole : bits = 0
      · subst whole; nofun
      · simp [«is_binary/1», whole]
    all_goals nofun

theorem checks_nonempty_bitstring (line : Term) : Checks (basic "nonempty_bitstring" line) :=
  checks_from 1 fun d v => by
    have step : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (basic "nonempty_bitstring" line) =
      guarded (Lynx.Except.andAlso («is_bitstring/1» v) (do «>/2» (← «bit_size/1» v) (.integer 0))) v
        (basic "nonempty_bitstring" line) := by cases v <;> rfl
    rw [step]
    refine guarded_reports _ _ ?_
    cases v <;> nofun

/-- A record without the module that defines it is an unknown type. -/
theorem checks_record (line name_line name fields : Term) :
    Checks (.tuple #[.atom "type", line, .atom "record",
      .cons (.tuple #[.atom "atom", name_line, name]) fields]) :=
  checks_from 1 fun d v => by cases v <;> exact .inr ⟨_, _, rfl⟩

theorem empty_map_reports (d : Nat) (line v : Term) :
    Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v (basic "map" line)) := by
  cases v
  case map entries =>
    obtain ⟨size, step⟩ : ∃ size : Int, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1))
        (.map entries) (basic "map" line) = (do
      let empty ← «==/2» (.integer size) (.integer 0)
      match empty with
      | .atom "false" => Elixir.Ham.TypeEngine.«type_mismatch/2» (.map entries) (basic "map" line)
      | .atom "true" => pure (.atom "ok")
      | other => Except.error (Lynx.Exception.error (.tuple #[.atom "case_clause", other]))) :=
      ⟨_, rfl⟩
    rw [step]
    by_cases empty : size = 0
    · exact .inl (by simp [empty])
    · exact .inr ⟨.tuple #[.atom "type_mismatch", .map entries, basic "map" line], [], by
        simp [empty, Elixir.Ham.TypeEngine.«type_mismatch/2»]⟩
  all_goals exact .inr ⟨_, _, rfl⟩

/-- `%{}`, which only accepts the empty map. -/
theorem checks_empty_map (line : Term) : Checks (basic "map" line) :=
  checks_from 1 fun d v => empty_map_reports d line v

abbrev elixir (line name_line : Term) (name : String) (module_line args : Term) : Term :=
  .tuple #[.atom "remote_type", line,
    .list [.tuple #[.atom "atom", module_line, .atom "elixir"],
      .tuple #[.atom "atom", name_line, .atom name], args]]

theorem checks_struct (a b c : Term) : Checks (elixir a b "struct" c .nil) :=
  checks_from 1 fun d v => by
    cases v
    case map entries =>
      have step : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.map entries)
          (elixir a b "struct" c .nil) =
        match Term.getMapKeys [.atom "__struct__"] (.map entries) with
        | [_] => .ok (.atom "ok")
        | _ => .ok (mismatch (.map entries) (elixir a b "struct" c .nil)) := rfl
      rw [step]
      split
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    all_goals exact .inr ⟨_, _, rfl⟩

theorem checks_literal_binary (line size_line unit_line : Term) (size unit : Int) :
    Checks (.tuple #[.atom "type", line, .atom "binary",
      .list [literal size_line (.integer size), literal unit_line (.integer unit)]]) := by
  have unit_guard (v : Term) : unitGuard v (.integer size) (.integer unit) ≠ .error .exhausted := by
    cases v
    case bitstring bytes bits valid =>
      by_cases long : size ≤ (Lynx.Term.Bitstring.bitSize bytes bits : Int) <;>
        by_cases zero : unit = 0 <;>
        simp [unitGuard, «bit_size/1», «rem/2», «==/2», long, zero]
    all_goals nofun
  refine checks_from 1 fun d v => ?_
  by_cases zero : unit = 0
  · subst zero
    have step : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v
        (.tuple #[.atom "type", line, .atom "binary",
          .list [literal size_line (.integer size), literal unit_line (.integer 0)]]) =
        Lynx.Except.guard
          (Lynx.Except.andAlso («is_bitstring/1» v) (do «==/2» (← «bit_size/1» v) (.integer size)))
          (fun _ => .ok (.atom "ok"))
          (fun _ => guarded (unitGuard v (.integer size) (.integer 0)) v
            (.tuple #[.atom "type", line, .atom "binary",
              .list [literal size_line (.integer size), literal unit_line (.integer 0)]])) := by
      cases v <;> rfl
    rw [step]
    have rejects := guarded_reports v (.tuple #[.atom "type", line, .atom "binary",
      .list [literal size_line (.integer size), literal unit_line (.integer 0)]]) (unit_guard v)
    cases v
    case bitstring bytes bits valid =>
      by_cases same : (Lynx.Term.Bitstring.bitSize bytes bits : Int) = size
      · exact .inl (by simp [«bit_size/1», same])
      · simpa [«bit_size/1», same] using rejects
    all_goals exact rejects
  · have step : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v
        (.tuple #[.atom "type", line, .atom "binary",
          .list [literal size_line (.integer size), literal unit_line (.integer unit)]]) =
        guarded (unitGuard v (.integer size) (.integer unit)) v
          (.tuple #[.atom "type", line, .atom "binary",
            .list [literal size_line (.integer size), literal unit_line (.integer unit)]]) := by
      cases unit with
      | ofNat unit => cases unit with
        | zero => exact absurd rfl zero
        | succ => cases v <;> rfl
      | negSucc => cases v <;> rfl
    rw [step]
    exact guarded_reports _ _ (unit_guard v)

/-- The size or the unit is an expression, so both are evaluated. -/
theorem checks_binary (line size unit : Term) (sized : Constant size) (united : Constant unit) :
    Checks (.tuple #[.atom "type", line, .atom "binary", .list [size, unit]]) := by
  obtain ⟨s, size_value⟩ := constant_value sized
  obtain ⟨u, unit_value⟩ := constant_value united
  have evaluates (step : ∀ d v, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) v
      (.tuple #[.atom "type", line, .atom "binary", .list [size, unit]]) = (do
        let s ← Elixir.Ham.TypeEngine.«constant/1» size
        let u ← Elixir.Ham.TypeEngine.«constant/1» unit
        Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v (parameters "binary" (.integer 0) s u))) :
      Checks (.tuple #[.atom "type", line, .atom "binary", .list [size, unit]]) :=
    checks_as (fun d v => by rw [step, size_value, unit_value]; rfl)
      (checks_literal_binary (.integer 0) (.integer 0) (.integer 0) s u)
  cases sized with
  | integer => cases united with
    | integer => exact checks_literal_binary ..
    | _ => exact evaluates fun d v => by cases v <;> rfl
  | _ => cases united <;> exact evaluates fun d v => by cases v <;> rfl

end Elixir.Ham.TypeEngineLawsTest
