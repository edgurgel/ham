module

public import TypeEngineMaps

/-!
`Ham.TypeEngine.match_type/2` never raises for the types that `covered?/1` describes,
by induction on them.
-/

public section

namespace Elixir.Ham.TypeEngineLawsTest

open Lynx (Term)
open Erlang.erlang

/-- Types without arguments that evaluate for each kind of value. -/
theorem checks_evaluated {type : Term}
    (reports : ∀ d v, Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 8)) v type)) :
    Checks type := checks_from 8 reports

/-- The built-in types without arguments that never raise. -/
abbrev withoutArguments : List String :=
  ["any", "arity", "atom", "binary", "bitstring", "bool", "boolean", "byte", "char", "dynamic",
    "float", "fun", "function", "identifier", "integer", "list", "map", "mfa", "module",
    "neg_integer", "nil", "no_return", "node", "non_neg_integer", "none", "nonempty_binary",
    "nonempty_bitstring", "nonempty_list", "nonempty_string", "number", "pid", "port",
    "pos_integer", "reference", "string", "term", "timeout", "tuple"]

theorem checks_simple (name : String) (line : Term) (named : name ∈ ["atom", "float", "fun",
    "function", "identifier", "integer", "module", "nil", "no_return", "node", "none", "number",
    "pid", "port", "reference"]) : Checks (basic name line) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at named
  rcases named with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> exact checks_evaluated fun d v => by evaluate v

theorem checks_named (name : String) (line : Term) (named : name ∈ withoutArguments) :
    Checks (basic name line) := by
  have bytes (high : Int) : Checks (parameters "range" (.integer 0) (.integer 0) (.integer high)) :=
    checks_range _ _ _ (.integer _ _) (.integer _ _)
  have boolean (line : Term) : Checks (basic "boolean" line) :=
    checks_as (boolean_step · · line) (checks_union _ _ _ (List.forall_mem_cons.mpr
      ⟨checks_atom _ _, List.forall_mem_singleton.mpr (checks_atom _ _)⟩))
  have char (line : Term) : Checks (basic "char" line) :=
    checks_as (fun d v => by cases v <;> rfl) (bytes 0x10FFFF)
  have byte (line : Term) : Checks (basic "byte" line) :=
    checks_as (fun d v => by cases v <;> rfl) (bytes 255)
  have arity (line : Term) : Checks (basic "arity" line) :=
    checks_as (fun d v => by cases v <;> rfl) (bytes 255)
  simp only [withoutArguments, List.mem_cons, List.not_mem_nil, or_false] at named
  rcases named with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case _ => exact checks_any line
  case _ => exact arity line
  case _ => exact checks_simple _ line (by simp)
  case _ => exact checks_as (binary_step · · line) (checks_literal_binary ..)
  case _ => exact checks_as (bitstring_step · · line) (checks_literal_binary ..)
  case _ => exact checks_as (fun d v => by cases v <;> rfl) (boolean (.integer 0))
  case _ => exact boolean line
  case _ => exact byte line
  case _ => exact char line
  case _ => exact checks_as (fun d v => by cases v <;> rfl) (checks_any (.integer 0))
  case _ => exact checks_simple _ line (by simp)
  case _ => exact checks_simple _ line (by simp)
  case _ => exact checks_simple _ line (by simp)
  case _ => exact checks_simple _ line (by simp)
  case _ => exact checks_simple _ line (by simp)
  case _ => exact checks_any_list line
  case _ => exact checks_empty_map line
  case _ =>
    exact checks_as (fun d v => by cases v <;> rfl) (checks_tuple (.integer 0)
      [basic "module" (.integer 0), basic "atom" (.integer 0), basic "arity" (.integer 0)]
      (by simp [checks_simple, arity]))
  case _ => exact checks_simple _ line (by simp)
  case _ => exact checks_neg_integer line
  case _ => exact checks_simple _ line (by simp)
  case _ => exact checks_simple _ line (by simp)
  case _ => exact checks_simple _ line (by simp)
  case _ => exact checks_non_neg_integer line
  case _ => exact checks_simple _ line (by simp)
  case _ => exact checks_nonempty_binary line
  case _ => exact checks_nonempty_bitstring line
  case _ => exact checks_any_nonempty_list line
  case _ =>
    exact checks_as (fun d v => by cases v <;> rfl)
      (checks_nonempty_list (.integer 0) _ (char (.integer 0)))
  case _ => exact checks_simple _ line (by simp)
  case _ => exact checks_simple _ line (by simp)
  case _ => exact checks_simple _ line (by simp)
  case _ => exact checks_pos_integer line
  case _ => exact checks_simple _ line (by simp)
  case _ =>
    exact checks_as (fun d v => by cases v <;> rfl) (checks_list (.integer 0) _ (char (.integer 0)))
  case _ => exact checks_as (fun d v => by cases v <;> rfl) (checks_any (.integer 0))
  case _ =>
    exact checks_as (timeout_step · · line) (checks_union _ _ _ (List.forall_mem_cons.mpr
      ⟨checks_atom _ _, List.forall_mem_singleton.mpr (checks_non_neg_integer _)⟩))
  case _ => exact checks_tuple line [] (by simp)

theorem checks_keyword (a b c type : Term) (checks : Checks type) :
    Checks (elixir a b "keyword" c (.list [type])) :=
  checks_as (fun d v => by cases v <;> rfl) (checks_list (.integer 0) _
    (checks_tuple (.integer 0) [basic "atom" (.integer 0), type]
      (by simpa using ⟨checks_named "atom" _ (by simp), checks⟩)))

theorem is_listed {name : Term} : ∀ {names : List String},
    Erlang.lists.«member/2» name (.list (names.map .atom)) = .ok (.atom "true") →
      ∃ found ∈ names, name = .atom found
  | [], known => by simp [Erlang.lists.«member/2»] at known
  | candidate :: names, known => by
    by_cases same : name = .atom candidate
    · exact ⟨candidate, by simp, same⟩
    · obtain ⟨found, member, named⟩ := is_listed (names := names) (by
        simpa [Erlang.lists.«member/2», same] using known)
      exact ⟨found, by simp [member], named⟩

mutual

theorem covered_checks (type : Term) (known : «covered?/1» type = .ok (.atom "true")) :
    Checks type := by
  have char := checks_named "char" (.integer 0) (by simp)
  rw [«covered?/1».eq_def] at known
  split at known
  · rename_i line name
    obtain ⟨name, named, rfl⟩ := is_listed (names := withoutArguments) known
    exact checks_named name line named
  · obtain ⟨name, named, rfl⟩ := is_named (names := ["map", "tuple"]) (Except.ok.inj known)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with rfl | rfl <;> exact checks_evaluated fun d v => by evaluate v
  · obtain ⟨types, rfl, checks⟩ := all_covered_check _ known
    exact checks_tuple _ types checks
  · obtain ⟨fields, rfl, checks⟩ := covered_fields_check _ known
    exact checks_map _ _ fields rfl checks
  · rw [Lynx.Except.andAlso_eq_true] at known
    obtain ⟨types, rfl, checks⟩ := all_covered_check _ known.2
    exact checks_union _ _ types (List.forall_mem_cons.mpr ⟨covered_checks _ known.1, checks⟩)
  · exact checks_list _ _ (covered_checks _ known)
  · exact checks_nonempty_list _ _ (covered_checks _ known)
  · rw [Lynx.Except.andAlso_eq_true] at known
    exact checks_range _ _ _ (constant_forms _ known.1) (constant_forms _ known.2)
  · rw [Lynx.Except.andAlso_eq_true] at known
    exact checks_binary _ _ _ (constant_forms _ known.1) (constant_forms _ known.2)
  · exact checks_evaluated fun d v => by evaluate v
  · exact checks_record ..
  · exact checks_as (fun d v => annotated_step d v _ _ _) (covered_checks _ known)
  · exact checks_var ..
  · exact checks_user_type ..
  · exact checks_atom ..
  · obtain ⟨name, named, rfl⟩ :=
      is_named (names := ["charlist", "keyword", "nonempty_charlist", "struct"]) (Except.ok.inj known)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with rfl | rfl | rfl | rfl
    · exact checks_as (fun d v => by cases v <;> rfl) (checks_list (.integer 0) _ char)
    · exact checks_as (fun d v => by cases v <;> rfl)
        (checks_keyword (.integer 0) (.integer 0) (.integer 0) _ (checks_any (.integer 0)))
    · exact checks_as (fun d v => by cases v <;> rfl) (checks_nonempty_list (.integer 0) _ char)
    · exact checks_struct ..
  · rw [Lynx.Except.andAlso_eq_true] at known
    obtain ⟨name, named, rfl⟩ := is_named (names := ["as_boolean", "keyword"]) (Except.ok.inj known.1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with rfl | rfl
    · exact checks_as (fun d v => by cases v <;> rfl) (covered_checks _ known.2)
    · exact checks_keyword _ _ _ _ (covered_checks _ known.2)
  · exact checks_constant (constant_forms _ known)
termination_by sizeOf type

theorem all_covered_check (types : Term) (known : «all_covered?/1» types = .ok (.atom "true")) :
    ∃ members, types = .list members ∧ ∀ type ∈ members, Checks type := by
  rw [«all_covered?/1».eq_def] at known
  split at known
  · rename_i type types
    rw [Lynx.Except.andAlso_eq_true] at known
    obtain ⟨members, rfl, checks⟩ := all_covered_check types known.2
    exact ⟨type :: members, rfl, List.forall_mem_cons.mpr ⟨covered_checks type known.1, checks⟩⟩
  · have none : types = .nil := by simpa [«=:=/2»] using known
    exact ⟨[], none, by simp⟩
termination_by sizeOf types

theorem covered_fields_check (fields : Term)
    (known : «covered_fields?/1» fields = .ok (.atom "true")) :
    ∃ members, fields = .list members ∧ ∀ field ∈ members, Field Checks field := by
  have none (fields : Term) (known : «=:=/2» fields .nil = .ok (.atom "true")) :
      ∃ members, fields = .list members ∧ ∀ field ∈ members, Field Checks field :=
    ⟨[], by simpa [«=:=/2»] using known, by simp⟩
  rw [«covered_fields?/1».eq_def] at known
  simp only at known
  split at known
  · rename_i line name key value fields
    rcases guard_true known with ⟨named, holds⟩ | known
    · obtain ⟨name, member, rfl⟩ := is_named (names := ["map_field_exact", "map_field_assoc"]) named
      rw [Lynx.Except.andAlso_eq_true, Lynx.Except.andAlso_eq_true] at holds
      obtain ⟨members, rfl, checks⟩ := covered_fields_check fields holds.2
      exact ⟨_ :: members, rfl, List.forall_mem_cons.mpr ⟨⟨line, name, key, value, member, rfl,
        covered_checks key holds.1.1, covered_checks value holds.1.2⟩, checks⟩⟩
    · exact none _ known
  · exact none _ known
termination_by sizeOf fields

end

theorem reports_known {outcome : Except Lynx.Exception Term} (reports : Reports outcome) :
    (outcome >>= fun value => «reports?/1» value) = .ok (.atom "true") := by
  rcases reports with rfl | ⟨reason, reasons, rfl⟩
  · rfl
  · simpa [«reports?/1»] using proper_list reasons

end Elixir.Ham.TypeEngineLawsTest
