module

public import TypeEngineHits
public import TypeEngineLeaves

/-!
`Ham.TypeEngine.match_type/2` never raises for map types, structs included, when it
does not for the types of their keys and values.
-/

public section

namespace Elixir.Ham.TypeEngineLawsTest

open Lynx (Term)
open Lynx.Term (mapEntries mapPut mapPutAll mapLookup getMapKeys)
open Erlang.erlang

/-- Reducing a map that is not a struct reduces the list of its entries. -/
theorem reduces_plain (d : Nat) {entries : List (Term × Term)} (plain : Plain entries)
    (acc function : Term) :
    Elixir.Enumerable.«reduce/3» (at_ d) (.map entries) acc function =
      Elixir.Enumerable.List.«reduce/3» (at_ d) (.list ((mapEntries entries).map pair)) acc
        function := by
  simp only [Elixir.Enumerable.«reduce/3», plain_impl plain]
  rfl

theorem finds_unfulfilled (d : Nat) {Good : Term → Prop} {hits : List (Term × Term)}
    (known : Hits Good hits) :
    ∃ found, Elixir.Ham.TypeEngine.«find_unfulfilled_type/1» (at_ (d + 2)) (.map hits) = .ok found ∧
      (found = .atom "nil" ∨ ∃ entry ∈ hits, found = pair entry) := by
  have searches : ∀ entries : List (Term × Term), (∀ entry ∈ entries, entry ∈ hits) →
      ∃ status found, Elixir.Enumerable.List.«reduce/3» (at_ (d + 2)) (.list (entries.map pair))
        (.tuple #[.atom "cont", .atom "nil"]) (.function false "Elixir.Enum" "-find/3-fun-0-" 2
          #[inner "-find_unfulfilled_type/1-fun-0-" 1 #[]]) =
          .ok (.tuple #[.atom status, found]) ∧
        (found = .atom "nil" ∨ ∃ entry ∈ hits, found = pair entry) := by
    intro entries among
    induction entries with
    | nil => exact ⟨"done", _, by simp [Elixir.Enumerable.List.«reduce/3»], .inl rfl⟩
    | cons entry entries ih =>
      have member := among entry (by simp)
      obtain ⟨status, found, rest, holds⟩ := ih fun entry known => among entry (by simp [known])
      have checked : ∃ wanted : Bool, call (d + 1) (inner "-find_unfulfilled_type/1-fun-0-" 1 #[])
          #[pair entry] = .ok (.atom (if wanted then "true" else "false")) := by
        obtain ⟨kind, key, value, n, rfl, _⟩ := known entry member
        simp only [call, inner, Erlang.program.«Elixir.Ham.TypeEngine:-find_unfulfilled_type/1-fun-0-/1».pure,
          Elixir.Ham.TypeEngine.«-find_unfulfilled_type/1-fun-0-/1»]
        split
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
        · rename_i other
          exact absurd rfl (other _ _)
      obtain ⟨wanted, checked⟩ := checked
      simp only [call] at checked
      rw [List.map_cons, Term.list_cons, Elixir.Enumerable.List.«reduce/3».eq_def]
      simp only [Erlang.program.«Elixir.Enum:-find/3-fun-0-/2».pure, Elixir.Enum.«-find/3-fun-0-/3»,
        checked]
      cases wanted
      · exact ⟨status, found, by simpa using rest, holds⟩
      · exact ⟨"halted", pair entry, by simp [Elixir.Enumerable.List.«reduce/3»],
          .inr ⟨entry, member, rfl⟩⟩
  obtain ⟨status, found, step, holds⟩ := searches (mapEntries hits)
    fun _ => Lynx.Term.mem_of_mem_mapEntries
  refine ⟨found, ?_, holds⟩
  simp only [Elixir.Ham.TypeEngine.«find_unfulfilled_type/1», Elixir.Enum.«find/2»,
    Elixir.Enum.«find/3», reduces_plain _ (hits_plain known), Lynx.Except.pure_eq_ok,
    Lynx.Except.ok_bind]
  simp only [inner] at step
  rw [step]
  rfl

theorem unfulfilled_reports {Good : Term → Prop} {hits : List (Term × Term)}
    (known : Hits Good hits) {found : Term}
    (holds : found = .atom "nil" ∨ ∃ entry ∈ hits, found = pair entry) :
    Reports (Elixir.Ham.TypeEngine.«process_unfulfilled_type/1» found) := by
  rcases holds with rfl | ⟨entry, member, rfl⟩
  · exact .inl rfl
  · obtain ⟨kind, key, value, n, rfl, _⟩ := known entry member
    simp only [Elixir.Ham.TypeEngine.«process_unfulfilled_type/1»]
    split
    · exact .inr ⟨_, _, rfl⟩
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl rfl
    · rename_i other _
      exact (other _ _ _ _ rfl).elim

abbrev mapOf (line fields : Term) : Term := .tuple #[.atom "type", line, .atom "map", fields]

section

variable (d : Nat) (line first rest : Term) {entries : List (Term × Term)} (plain : Plain entries)

-- The clause for structs matches on `getMapKeys`, so reduction has to stop there.
seal Lynx.Term.getMapKeys in
include plain in
theorem plain_rejected {reasons : Term}
    (rejected : Elixir.Ham.TypeEngine.«type_match_result/2» (at_ d) (.map entries)
      (.cons first rest) = .ok (.tuple #[.atom "error", reasons])) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.map entries)
      (mapOf line (.cons first rest)) = .ok (.tuple #[.atom "error", reasons]) := by
  conv => lhs; whnf
  split
  · rename_i name found
    exact absurd found (plain name)
  · simp only [rejected, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]

seal Lynx.Term.getMapKeys in
include plain in
theorem plain_counted {hits : List (Term × Term)} {found : Term}
    (counted : Elixir.Ham.TypeEngine.«type_match_result/2» (at_ d) (.map entries)
      (.cons first rest) = .ok (.map hits))
    (finds : Elixir.Ham.TypeEngine.«find_unfulfilled_type/1» (at_ d) (.map hits) = .ok found) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.map entries)
      (mapOf line (.cons first rest)) =
        Elixir.Ham.TypeEngine.«process_unfulfilled_type/1» found := by
  conv => lhs; whnf
  split
  · rename_i name found
    exact absurd found (plain name)
  · simp only [counted, finds, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]

end

/-- A map that is not a struct has its entries matched with the fields. -/
theorem plain_reports (d : Nat) (line first : Term) (rest : List Term) {entries : List (Term × Term)}
    (plain : Plain entries) (fields : ∀ field ∈ first :: rest, Field (Good d) field) :
    Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 5)) (.map entries)
      (mapOf line (.list (first :: rest)))) := by
  obtain ⟨hits, counted, known⟩ := fields_hits (d + 3) (first :: rest) fields
  have result : Elixir.Ham.TypeEngine.«type_match_result/2» (at_ (d + 4)) (.map entries)
      (.list (first :: rest)) = Elixir.Enumerable.List.«reduce/3» (at_ (d + 4))
        (.list ((mapEntries entries).map pair)) (.tuple #[.atom "cont", .map hits])
        (inner "-type_match_result/2-fun-0-" 2 #[]) >>= «element/2» (.integer 2) := by
    simp only [Elixir.Ham.TypeEngine.«type_match_result/2», counted, Elixir.Enum.«reduce_while/3»,
      reduces_plain _ plain, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  rcases entries_fold d (mapEntries entries) hits known with
    ⟨hits, folded, known⟩ | ⟨reason, reasons, folded⟩
  · obtain ⟨found, finds, holds⟩ := finds_unfulfilled (d + 2) known
    rw [folded] at result
    rw [Term.list_cons, plain_counted (d + 4) line first (.list rest) plain result finds]
    exact unfulfilled_reports known holds
  · rw [folded] at result
    exact .inr ⟨reason, reasons, plain_rejected (d + 4) line first (.list rest) plain result⟩

abbrev structField : Term → Bool
  | .tuple ⟨[.atom "type", _, .atom "map_field_exact",
      .cons (.tuple ⟨[.atom "atom", _, .atom "__struct__"]⟩) (.cons _ .nil)]⟩ => true
  | _ => false

abbrev structType (line name_line type : Term) : Term :=
  .tuple #[.atom "type", line, .atom "map_field_exact",
    .list [.tuple #[.atom "atom", name_line, .atom "__struct__"], type]]

theorem struct_form {field : Term} (judged : structField field = true) :
    ∃ line name_line type, field = structType line name_line type := by
  simp only [structField] at judged
  split at judged
  · exact ⟨_, _, _, rfl⟩
  · simp at judged

theorem splits_fields (depth : Nat) (fields : List Term) :
    Elixir.Enum.«split_with/2» (at_ (depth + 2)) (.list fields) (inner "-match_type/2-fun-3-" 1 #[]) =
      .ok (.tuple #[.list (fields.filter structField), .list (fields.filter (!structField ·))]) := by
  have judges (field : Term) : Elixir.Ham.TypeEngine.«-match_type/2-fun-3-/1» field =
      .ok (.atom (if structField field then "true" else "false")) := by
    cases judged : structField field
    · simp only [Elixir.Ham.TypeEngine.«-match_type/2-fun-3-/1»]
      split
      · simp [structField] at judged
      · rfl
    · obtain ⟨_, _, _, rfl⟩ := struct_form judged
      rfl
  have go : ∀ (fields yes no : List Term),
      Elixir.Enum.«-split_with/2-lists^foldl/2-/3» (at_ (depth + 2)) (.list fields)
        (.tuple #[.list yes, .list no]) (.function false "Elixir.Enum" "-split_with/2-fun-0-" 2
          #[inner "-match_type/2-fun-3-" 1 #[]]) =
        .ok (.tuple #[.list ((fields.filter structField).reverse ++ yes),
          .list ((fields.filter (!structField ·)).reverse ++ no)]) := by
    intro fields
    induction fields with
    | nil => simp [Elixir.Enum.«-split_with/2-lists^foldl/2-/3», «is_function/2»]
    | cons field fields ih =>
      intro yes no
      rw [Term.list_cons, Elixir.Enum.«-split_with/2-lists^foldl/2-/3».eq_def]
      simp only [inner, Erlang.program.«Elixir.Enum:-split_with/2-fun-0-/2».pure,
        Elixir.Enum.«-split_with/2-fun-0-/3»,
        Erlang.program.«Elixir.Ham.TypeEngine:-match_type/2-fun-3-/1».pure, judges]
      cases judged : structField field
      · simpa [judged] using ih yes (field :: no)
      · simpa [judged] using ih (field :: yes) no
  have folded := go fields [] []
  simp only [List.append_nil, inner] at folded
  simp only [Elixir.Enum.«split_with/2», is_proper, Lynx.Except.guard_ok, Lynx.Except.pure_eq_ok,
    Lynx.Except.ok_bind, inner, folded]
  simp [reverses_list]

/-- A map without its `__struct__`. -/
abbrev bare (entries : List (Term × Term)) : List (Term × Term) :=
  entries.filter fun entry =>
    !Term.equalExact (Term.fuel (.atom "__struct__") entry.1) (.atom "__struct__") entry.1

theorem bare_plain (entries : List (Term × Term)) : Plain (bare entries) := by
  intro name found
  have none : mapLookup (bare entries) (.atom "__struct__") = .none := by
    simp only [bare, Lynx.Term.equalExact_eq_decide]
    rw [Lynx.Term.mapLookup_filter]
    simp
  rw [Lynx.Term.getMapKeys_single, none] at found
  simp at found

theorem from_struct (depth : Nat) {entries : List (Term × Term)} {name : String}
    (found : getMapKeys [.atom "__struct__"] (.map entries) = [.atom name]) :
    Elixir.Map.«from_struct/1» (at_ depth) (.map entries) = .ok (.map (bare entries)) := by
  simp only [Elixir.Map.«from_struct/1», found]
  rfl

section

variable (d : Nat) (line first rest : Term) {entries : List (Term × Term)} {name : String}
  (found : getMapKeys [.atom "__struct__"] (.map entries) = [.atom name])

seal Lynx.Term.getMapKeys in
include found in
/-- Without a type for `__struct__`, the rest of the struct is checked. -/
theorem untyped_struct {others : Term}
    (splits : Elixir.Enum.«split_with/2» (at_ d) (.cons first rest)
      (inner "-match_type/2-fun-3-" 1 #[]) = .ok (.tuple #[.nil, others])) :
    Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.map entries) (mapOf line (.cons first rest)) =
      Elixir.Ham.TypeEngine.«match_type/2» (at_ d) (.map (bare entries))
        (mapOf line (.cons first rest)) := by
  have removed := from_struct d found
  simp only [inner] at splits
  conv => lhs; whnf
  rw [found]
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, splits, removed]

seal Lynx.Term.getMapKeys in
include found in
theorem typed_struct {a b type others : Term}
    (splits : Elixir.Enum.«split_with/2» (at_ d) (.cons first rest)
      (inner "-match_type/2-fun-3-" 1 #[]) = .ok (.tuple #[.list [structType a b type], others]))
    (named : Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ d) (.atom name) type))
    (bared : Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ d) (.map (bare entries))
      (mapOf (.integer 0) others))) :
    Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.map entries)
      (mapOf line (.cons first rest))) := by
  have removed := from_struct d found
  simp only [inner] at splits
  generalize outcome : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.map entries)
    (mapOf line (.cons first rest)) = result
  conv at outcome => lhs; whnf
  rw [found] at outcome
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, splits, removed] at outcome
  by_cases literal : ∃ literal_line other, type = .tuple #[.atom "atom", literal_line, other]
  · obtain ⟨literal_line, other, rfl⟩ := literal
    by_cases same : other = .atom name
    · subst same
      simp at outcome
      rw [← outcome]
      exact bared
    · simp [«=:=/2», same] at outcome
      exact .inr ⟨_, _, outcome.symm⟩
  · split at outcome
    · rename_i same
      simp at same
      exact absurd ⟨_, _, same.2.2⟩ literal
    · split at outcome
      · rename_i same
        simp at same
        exact absurd ⟨_, _, same.2.2⟩ literal
      · rename_i same
        simp at same
        obtain ⟨_, _, rfl⟩ := same
        rcases named with accepts | ⟨reason, reasons, rejects⟩
        · have bared' : Erlang.maps.«remove/2» (.atom "__struct__") (.map entries) =
              .ok (.map (bare entries)) := rfl
          simp only [accepts, bared', Lynx.Except.ok_bind] at outcome
          rcases bared with accepts | ⟨reason, reasons, rejects⟩
          · simp only [mapOf] at accepts
            simp only [accepts, Lynx.Except.ok_bind] at outcome
            exact .inl outcome.symm
          · simp only [mapOf] at rejects
            simp only [rejects, Lynx.Except.ok_bind] at outcome
            exact .inr ⟨_, _, outcome.symm⟩
        · simp only [rejects, Lynx.Except.ok_bind] at outcome
          exact .inr ⟨_, _, outcome.symm⟩
      · rename_i _ some same
        simp at same
        exact (some same.2.symm).elim
      · rename_i other
        exact (other _ _ _ _ rfl).elim

seal Lynx.Term.getMapKeys in
include found in
/-- The first of many types for `__struct__` is checked, and then the others. -/
theorem retyped_struct {a b type second more others : Term} {joined : Term}
    (splits : Elixir.Enum.«split_with/2» (at_ d) (.cons first rest)
      (inner "-match_type/2-fun-3-" 1 #[]) =
        .ok (.tuple #[.cons (structType a b type) (.cons second more), others]))
    (joins : «++/2» (.cons second more) others = .ok joined)
    (named : Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ d) (.atom name) type))
    (others : Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ d) (.map entries)
      (mapOf (.integer 0) joined))) :
    Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.map entries)
      (mapOf line (.cons first rest))) := by
  simp only [inner] at splits
  generalize outcome : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.map entries)
    (mapOf line (.cons first rest)) = result
  conv at outcome => lhs; whnf
  rw [found] at outcome
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, splits, joins] at outcome
  rcases named with accepts | ⟨reason, reasons, rejects⟩
  · simp only [accepts, Lynx.Except.ok_bind] at outcome
    rw [← outcome]
    exact others
  · simp only [rejects, Lynx.Except.ok_bind] at outcome
    exact .inr ⟨_, _, outcome.symm⟩

end

theorem fields_good : ∀ {fields : List Term}, (∀ field ∈ fields, Field Checks field) →
    ∃ bound, ∀ depth, bound ≤ depth → ∀ field ∈ fields, Field (Good depth) field
  | [], _ => ⟨0, by simp⟩
  | field :: fields, checks => by
    obtain ⟨line, kind, key, value, named, same, ⟨a, goodKey⟩, ⟨b, goodValue⟩⟩ := checks field (by simp)
    obtain ⟨others, good⟩ := fields_good (fields := fields) fun field known => checks field (by simp [known])
    exact ⟨max (max a b) others, fun depth enough => List.forall_mem_cons.mpr
      ⟨⟨line, kind, key, value, named, same, goodKey depth (by omega), goodValue depth (by omega)⟩,
        good depth (by omega)⟩⟩

/-- Maps that are not structs report, whatever the fields. -/
theorem checks_plain {fields : List Term} (checks : ∀ field ∈ fields, Field Checks field) :
    ∃ bound, ∀ depth, bound ≤ depth → ∀ line entries, Plain entries →
      Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ depth) (.map entries)
        (mapOf line (.list fields))) := by
  cases fields with
  | nil => exact ⟨1, fun depth enough line entries _ => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
      exact empty_map_reports d line _⟩
  | cons first rest =>
    obtain ⟨bound, good⟩ := fields_good checks
    refine ⟨bound + 5, fun depth enough line entries plain => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
    exact plain_reports (d + bound) line first rest plain (good _ (by omega))

/-- By induction on how many of the fields are for `__struct__`. -/
theorem checks_map : ∀ (count : Nat) (line : Term) (fields : List Term),
    (fields.filter structField).length = count → (∀ field ∈ fields, Field Checks field) →
    Checks (mapOf line (.list fields))
  | _, line, [], _, _ => checks_empty_map line
  | count, line, first :: rest, counted, checks => by
    have among {field : Term} : field ∈ (first :: rest).filter (!structField ·) → Field Checks field :=
      fun member => checks field (List.mem_filter.mp member).1
    obtain ⟨plain, plains⟩ := checks_plain checks
    obtain ⟨bared, bares⟩ := checks_plain (fields := (first :: rest).filter (!structField ·))
      fun _ => among
    have structs (bound : Nat) (reports : ∀ d entries name,
        getMapKeys [.atom "__struct__"] (.map entries) = [.atom name] →
        Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + bound + plain + bared + 2 + 1))
          (.map entries) (mapOf line (.list (first :: rest))))) :
        Checks (mapOf line (.list (first :: rest))) := by
      refine checks_from (bound + plain + bared + 2 + 1) fun d v => ?_
      simp only [← Nat.add_assoc]
      cases v
      case map entries =>
        by_cases struct : ∃ name, getMapKeys [.atom "__struct__"] (.map entries) = [.atom name]
        · obtain ⟨name, found⟩ := struct
          exact reports d entries name found
        · exact plains _ (by omega) line entries fun name found => struct ⟨name, found⟩
      all_goals exact .inr ⟨_, _, rfl⟩
    have splits (depth : Nat) := splits_fields depth (first :: rest)
    match typed : (first :: rest).filter structField with
    | [] =>
      refine structs 0 fun d entries name found => ?_
      rw [Term.list_cons, untyped_struct _ line first (.list rest) found (by
        rw [← Term.list_cons, splits, typed])]
      exact plains _ (by omega) line _ (bare_plain entries)
    | field :: others =>
      have member : field ∈ (first :: rest).filter structField := by simp [typed]
      obtain ⟨member, judged⟩ := List.mem_filter.mp member
      obtain ⟨a, b, type, rfl⟩ := struct_form judged
      obtain ⟨_, _, _, _, _, same, _, ⟨bound, reports⟩⟩ := checks _ member
      simp at same
      obtain ⟨_, _, _, rfl⟩ := same
      match others with
      | [] =>
        refine structs bound fun d entries name found => ?_
        exact typed_struct _ line first (.list rest) found (by
          rw [← Term.list_cons, splits, typed]) (reports _ (by omega) _)
          (bares _ (by omega) _ _ (bare_plain entries))
      | second :: more =>
        have rest_typed : ∀ field ∈ second :: more, structField field = true := fun field known =>
          (List.mem_filter.mp (typed ▸ List.mem_cons_of_mem _ known :
            field ∈ (first :: rest).filter structField)).2
        have rest_checks : ∀ field ∈ second :: more, Field Checks field := fun field known =>
          checks field (List.mem_filter.mp (typed ▸ List.mem_cons_of_mem _ known :
            field ∈ (first :: rest).filter structField)).1
        have fewer : ((second :: more ++ (first :: rest).filter (!structField ·)).filter
            structField) = second :: more := by
          rw [List.filter_append, List.filter_eq_self.mpr rest_typed, List.filter_filter]
          simp
        obtain ⟨joined, joins⟩ := checks_map (second :: more).length (.integer 0)
          (second :: more ++ (first :: rest).filter (!structField ·)) (by rw [fewer])
          fun field known => (List.mem_append.mp known).elim (rest_checks field) among
        refine structs (bound + joined) fun d entries name found => ?_
        exact retyped_struct _ line first (.list rest) found (by
          rw [← Term.list_cons, splits, typed]) («++/2_lists» (second :: more) _)
          (reports _ (by omega) _) (joins _ (by omega) _)
  termination_by count => count
  decreasing_by rw [typed] at counted; simp at counted ⊢; omega

end Elixir.Ham.TypeEngineLawsTest
