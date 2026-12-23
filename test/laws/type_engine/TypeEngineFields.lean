module

public import TypeEngineMaps

/-!
Which maps a map type accepts, structs included. The engine counts, for each field, the entries
it fully matches; the laws say it with `fields_accept?/2`: some field matches every entry, and
some entry matches every required field. `map_fields_holds` and `struct_fields_holds` prove the
laws `map_fields` and `struct_fields`.
-/

public section

namespace Elixir.Ham.TypeEngineLawsTest

open Lynx (Term)
open Lynx.Term (mapEntries mapPut mapPutAll mapLookup getMapKeys)
open Erlang.erlang

/-- A field of a map type, as the compiler stores it. -/
structure MapField where
  line : Term
  exact : Bool
  key : Term
  value : Term

namespace MapField

abbrev kind (field : MapField) : String :=
  if field.exact then "map_field_exact" else "map_field_assoc"

abbrev term (field : MapField) : Term :=
  .tuple #[.atom "type", field.line, .atom field.kind, .list [field.key, field.value]]

/-- The key of the field in the map that counts its hits. -/
abbrev hit (field : MapField) : Term :=
  hitKey (if field.exact then "required" else "optional") field.key field.value

end MapField

abbrev bool (b : Bool) : Term := .atom (if b then "true" else "false")

/-- The types of a field report on the key and the value of an entry. -/
abbrev Judged (d : Nat) (entry : Term × Term) (field : MapField) : Prop :=
  (∃ outcome, Elixir.Ham.TypeEngine.«match_type/2» (at_ d) entry.1 field.key = .ok outcome ∧
    Verdict outcome) ∧
  ∃ outcome, Elixir.Ham.TypeEngine.«match_type/2» (at_ d) entry.2 field.value = .ok outcome ∧
    Verdict outcome

/-- The types of a field accept the key and the value of an entry. -/
abbrev Full (d : Nat) (entry : Term × Term) (field : MapField) : Prop :=
  Elixir.Ham.TypeEngine.«match_type/2» (at_ d) entry.1 field.key = .ok (.atom "ok") ∧
    Elixir.Ham.TypeEngine.«match_type/2» (at_ d) entry.2 field.value = .ok (.atom "ok")

/-! What the helpers of the laws say. -/

theorem proper_reasons {reasons : Term} (known : «proper_list?/1» reasons = .ok (.atom "true")) :
    ∃ elems, reasons = .list elems := by
  refine Classical.byContradiction fun improper => ?_
  rw [improper_list reasons fun elems same => improper ⟨elems, same⟩] at known
  simp at known

theorem reported {outcome : Term} (known : «reports?/1» outcome = .ok (.atom "true")) :
    Verdict outcome := by
  simp only [«reports?/1»] at known
  split at known
  · exact .inl rfl
  · obtain ⟨elems, rfl⟩ := proper_reasons known
    exact .inr ⟨_, elems, rfl⟩
  · simp at known

theorem verdict_ok {outcome result : Term} (known : «verdict/1» outcome = .ok result) :
    (outcome = .atom "ok" ∧ result = bool true) ∨
      ∃ reason reasons, outcome = errors (reason :: reasons) ∧ result = bool false := by
  simp only [«verdict/1»] at known
  cases reports : «reports?/1» outcome with
  | error => simp [reports] at known
  | ok reported' =>
    simp only [reports, Lynx.Except.ok_bind] at known
    split at known
    · rcases reported reports with rfl | ⟨reason, reasons, rfl⟩
      · exact .inl ⟨rfl, by simpa [bool] using known.symm⟩
      · exact .inr ⟨reason, reasons, rfl, by simpa [bool, «=:=/2»] using known.symm⟩
    · simp at known

theorem field_matches (d : Nat) (entry : Term × Term) (field : MapField) {result : Term}
    (known : «field_matches?/2» (at_ d) (pair entry) field.term = .ok result) :
    Judged d entry field ∧ ∃ b : Bool, result = bool b ∧ (b = true ↔ Full d entry field) := by
  have member : (Term.atom field.kind).isMember
      [.atom "map_field_exact", .atom "map_field_assoc"] = .atom "true" := by
    unfold MapField.kind
    split <;> rfl
  simp only [«field_matches?/2», pair, MapField.term, member] at known
  cases onKey : Elixir.Ham.TypeEngine.«match_type/2» (at_ d) entry.1 field.key with
  | error => simp [onKey] at known
  | ok keyOutcome =>
  cases checkedKey : «verdict/1» keyOutcome with
  | error => simp [onKey, checkedKey] at known
  | ok keyMatches =>
  cases onValue : Elixir.Ham.TypeEngine.«match_type/2» (at_ d) entry.2 field.value with
  | error => simp [onKey, checkedKey, onValue] at known
  | ok valueOutcome =>
  cases checkedValue : «verdict/1» valueOutcome with
  | error => simp [onKey, checkedKey, onValue, checkedValue] at known
  | ok valueMatches =>
  simp only [onKey, checkedKey, onValue, checkedValue, Lynx.Except.ok_bind] at known
  have keyVerdict := verdict_ok checkedKey
  have valueVerdict := verdict_ok checkedValue
  refine ⟨⟨⟨keyOutcome, onKey, ?_⟩, ⟨valueOutcome, onValue, ?_⟩⟩, ?_⟩
  · rcases keyVerdict with ⟨rfl, _⟩ | ⟨r, rs, rfl, _⟩
    · exact .inl rfl
    · exact .inr ⟨r, rs, rfl⟩
  · rcases valueVerdict with ⟨rfl, _⟩ | ⟨r, rs, rfl, _⟩
    · exact .inl rfl
    · exact .inr ⟨r, rs, rfl⟩
  rcases keyVerdict with ⟨rfl, rfl⟩ | ⟨r, rs, rfl, rfl⟩ <;>
    rcases valueVerdict with ⟨rfl, rfl⟩ | ⟨r', rs', rfl, rfl⟩ <;>
    simp [bool] at known
  · exact ⟨true, by simp [bool, known], by simp [Full, onKey, onValue]⟩
  · exact ⟨false, by simp [bool, known], by simp [Full, onKey, onValue]⟩
  · exact ⟨false, by simp [bool, known], by simp [Full, onKey, onValue]⟩
  · exact ⟨false, by simp [bool, known], by simp [Full, onKey, onValue]⟩

/-- Whether some field accepts an entry. Every field reports on it. -/
theorem some_field_matches (d : Nat) (entry : Term × Term) : ∀ (fields : List MapField) {result : Term},
    «some_field_matches?/2» (at_ d) (pair entry) (.list (fields.map MapField.term)) = .ok result →
      (∀ field ∈ fields, Judged d entry field) ∧
        ∃ b : Bool, result = bool b ∧ (b = true ↔ ∃ field ∈ fields, Full d entry field)
  | [], result, known => by
    simp [«some_field_matches?/2»] at known
    exact ⟨by simp, false, by simp [bool, known], by simp⟩
  | field :: fields, result, known => by
    rw [List.map_cons, Term.list_cons, «some_field_matches?/2».eq_def] at known
    cases first : «field_matches?/2» (at_ d) (pair entry) field.term with
    | error => simp [first] at known
    | ok matched =>
    cases rest : «some_field_matches?/2» (at_ d) (pair entry) (.list (fields.map MapField.term)) with
    | error => simp [first, rest] at known
    | ok others =>
    simp only [first, rest, Lynx.Except.ok_bind] at known
    obtain ⟨judged, b, rfl, full⟩ := field_matches d entry field first
    obtain ⟨judgedAll, c, rfl, fulls⟩ := some_field_matches d entry fields rest
    refine ⟨List.forall_mem_cons.mpr ⟨judged, judgedAll⟩, b || c, ?_, ?_⟩
    · cases b <;> cases c <;> simp [bool] at known ⊢ <;> exact known.symm
    · simp only [Bool.or_eq_true, full, fulls, List.mem_cons, exists_eq_or_imp]

/-- An entry that every field reports on, and some accepts. -/
abbrev Matched (d : Nat) (fields : List MapField) (entry : Term × Term) : Prop :=
  (∀ field ∈ fields, Judged d entry field) ∧ ∃ field ∈ fields, Full d entry field

/-- Either some field accepts each entry, or there is a first that none accepts. -/
theorem entries_matched (d : Nat) (fields : List MapField) : ∀ (entries : List (Term × Term)) {result : Term},
    «entries_matched?/2» (at_ d) (.list (entries.map pair)) (.list (fields.map MapField.term)) =
      .ok result →
      (result = bool true ∧ ∀ entry ∈ entries, Matched d fields entry) ∨
        (result = bool false ∧ ∃ before entry after, entries = before ++ entry :: after ∧
          (∀ entry ∈ before, Matched d fields entry) ∧ (∀ field ∈ fields, Judged d entry field) ∧
          ¬∃ field ∈ fields, Full d entry field)
  | [], result, known => by
    simp [«entries_matched?/2»] at known
    exact .inl ⟨by simp [bool, known], by simp⟩
  | entry :: entries, result, known => by
    rw [List.map_cons, Term.list_cons, «entries_matched?/2».eq_def] at known
    cases first : «some_field_matches?/2» (at_ d) (pair entry) (.list (fields.map MapField.term)) with
    | error => simp [first] at known
    | ok matched =>
    obtain ⟨judged, b, rfl, full⟩ := some_field_matches d entry fields first
    cases b
    · simp [first, bool] at known
      refine .inr ⟨by simp [bool, known], [], entry, entries, rfl, by simp, judged, ?_⟩
      simpa using full
    · simp only [first, bool] at known
      have matched : Matched d fields entry := ⟨judged, full.mp rfl⟩
      rcases entries_matched d fields entries (by simpa using known) with
        ⟨rfl, all⟩ | ⟨rfl, before, missed, after, rfl, earlier, judgedMissed, none⟩
      · exact .inl ⟨rfl, List.forall_mem_cons.mpr ⟨matched, all⟩⟩
      · exact .inr ⟨rfl, entry :: before, missed, after, rfl,
          List.forall_mem_cons.mpr ⟨matched, earlier⟩, judgedMissed, none⟩

/-- Whether some entry is accepted by a field. -/
theorem some_entry_matches (d : Nat) (field : MapField) : ∀ (entries : List (Term × Term)) {result : Term},
    «some_entry_matches?/2» (at_ d) (.list (entries.map pair)) field.term = .ok result →
      ∃ b : Bool, result = bool b ∧ (b = true ↔ ∃ entry ∈ entries, Full d entry field)
  | [], result, known => by
    simp [«some_entry_matches?/2»] at known
    exact ⟨false, by simp [bool, known], by simp⟩
  | entry :: entries, result, known => by
    rw [List.map_cons, Term.list_cons, «some_entry_matches?/2».eq_def] at known
    cases first : «field_matches?/2» (at_ d) (pair entry) field.term with
    | error => simp [first] at known
    | ok matched =>
    obtain ⟨_, b, rfl, full⟩ := field_matches d entry field first
    cases b
    · simp [first, bool] at known
      obtain ⟨c, rfl, fulls⟩ := some_entry_matches d field entries known
      refine ⟨c, rfl, fulls.trans ⟨fun ⟨other, member, accepted⟩ =>
        ⟨other, List.mem_cons_of_mem _ member, accepted⟩, fun ⟨other, member, accepted⟩ => ?_⟩⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact absurd (full.mpr accepted) (by simp)
      · exact ⟨other, member, accepted⟩
    · simp [first, bool] at known
      exact ⟨true, by simp [bool, known],
        ⟨fun _ => ⟨entry, List.mem_cons_self .., full.mp rfl⟩, fun _ => rfl⟩⟩

/-- Whether some entry is accepted by each required field. -/
theorem required_matched (d : Nat) (entries : List (Term × Term)) : ∀ (fields : List MapField) {result : Term},
    «required_matched?/2» (at_ d) (.list (fields.map MapField.term)) (.list (entries.map pair)) =
      .ok result →
      ∃ b : Bool, result = bool b ∧
        (b = true ↔ ∀ field ∈ fields, field.exact = true → ∃ entry ∈ entries, Full d entry field)
  | [], result, known => by
    simp [«required_matched?/2»] at known
    exact ⟨true, by simp [bool, known], by simp⟩
  | field :: fields, result, known => by
    rw [List.map_cons, Term.list_cons, «required_matched?/2».eq_def] at known
    obtain ⟨line, exact, key, value⟩ := field
    cases exact
    · simp only [MapField.term, MapField.kind] at known
      obtain ⟨c, rfl, all⟩ := required_matched d entries fields (by simpa using known)
      exact ⟨c, rfl, by simp [all]⟩
    · simp only [MapField.term, MapField.kind] at known
      cases first : «some_entry_matches?/2» (at_ d) (.list (entries.map pair))
          (MapField.term ⟨line, true, key, value⟩) with
      | error =>
        have first' : «some_entry_matches?/2» (at_ d) (.list (entries.map pair))
            (.tuple #[.atom "type", line, .atom "map_field_exact", .list [key, value]]) = .error _ := first
        simp [first'] at known
      | ok matched =>
      obtain ⟨b, rfl, some⟩ := some_entry_matches d ⟨line, true, key, value⟩ entries first
      have first' : «some_entry_matches?/2» (at_ d) (.list (entries.map pair))
          (.tuple #[.atom "type", line, .atom "map_field_exact", .list [key, value]]) = .ok (bool b) := first
      cases b
      · simp [first', bool] at known
        refine ⟨false, by simp [bool, known], ⟨by simp, fun all => ?_⟩⟩
        exact absurd (some.mpr (all _ (List.mem_cons_self ..) rfl)) (by simp)
      · simp [first', bool] at known
        obtain ⟨c, rfl, all⟩ := required_matched d entries fields known
        refine ⟨c, rfl, all.trans ⟨fun rest field member exact => ?_, fun every field member exact =>
          every field (List.mem_cons_of_mem _ member) exact⟩⟩
        rcases List.mem_cons.mp member with rfl | member
        · exact some.mp rfl
        · exact rest field member exact

/-- No two fields count as one, as no two have exactly equal keys in the map of hits. -/
abbrev Distinct (fields : List MapField) : Prop :=
  fields.Pairwise fun a b => Term.compareExact (Term.fuel a.hit b.hit) a.hit b.hit ≠ .eq

theorem hits_same {a b : MapField} (same : Term.compareExact (Term.fuel a.hit b.hit) a.hit b.hit = .eq) :
    a.exact = b.exact ∧ «=:=/2» (.list [a.key, a.value]) (.list [b.key, b.value]) = .ok Term.true := by
  obtain ⟨line, exact, key, value⟩ := a
  obtain ⟨line', exact', key', value'⟩ := b
  simp only [MapField.hit, hitKey, Term.compareExact_tuple, List.compareLex_cons_cons,
    Term.compareExact_atoms, Ordering.then_eq_eq] at same
  obtain ⟨_, kinds, ⟨_, keys, values, _⟩, _⟩ := same
  refine ⟨?_, ?_⟩
  · cases exact <;> cases exact' <;> first | rfl | (simp at kinds; done) | exact absurd kinds (by decide)
  · simp [«=:=/2», Term.compareExact_cons, keys, values]

theorem exact_cases (a b : Term) :
    «=:=/2» a b = .ok Term.true ∨ «=:=/2» a b = .ok Term.false := by
  simp only [«=:=/2»]
  split <;> simp

theorem not_repeated {kind types : Term} : ∀ (fields : List MapField),
    «repeated?/3» kind types (.list (fields.map MapField.term)) = .ok (.atom "false") →
      ∀ field ∈ fields, «=:=/2» kind (.atom field.kind) = .ok Term.true →
        «=:=/2» types (.list [field.key, field.value]) ≠ .ok Term.true
  | [], _ => by simp
  | field :: fields, known => by
    rw [List.map_cons, Term.list_cons, «repeated?/3».eq_def] at known
    simp only [MapField.term] at known
    intro other member kinds same
    rcases exact_cases kind (.atom field.kind) with first | first <;>
      rcases exact_cases types (.list [field.key, field.value]) with second | second
    · rcases List.mem_cons.mp member with rfl | member
      · simp [first, second, Term.true] at known
      · simp [first, second, Term.true] at known
    all_goals
      have rest : «repeated?/3» kind types (.list (fields.map MapField.term)) = .ok (.atom "false") := by
        simpa [first, second, Term.true, Term.false] using known
      rcases List.mem_cons.mp member with rfl | member
      · simp_all [Term.true, Term.false]
      · exact not_repeated fields rest other member kinds same

theorem fields_known (fields : Term) (known : «fields?/1» fields = .ok (.atom "true")) :
    ∃ members : List MapField, fields = .list (members.map MapField.term) ∧ Distinct members := by
  have none (fields : Term) (known : «=:=/2» fields .nil = .ok (.atom "true")) :
      ∃ members : List MapField, fields = .list (members.map MapField.term) ∧ Distinct members :=
    ⟨[], by simpa [«=:=/2»] using known, by simp⟩
  rw [«fields?/1».eq_def] at known
  simp only at known
  split at known
  · rename_i line kind key value fields
    rcases guard_true known with ⟨named, holds⟩ | known
    · obtain ⟨name, member, rfl⟩ := is_named (names := ["map_field_exact", "map_field_assoc"]) named
      cases repeated : «repeated?/3» (Term.atom name) (key.cons (value.cons Term.nil)) fields with
      | error => simp [repeated] at holds
      | ok result =>
      simp only [repeated, Lynx.Except.ok_bind] at holds
      split at holds
      · simp at holds
      · obtain ⟨members, rfl, distinct⟩ := fields_known fields holds
        have exact : ∃ exact : Bool, name = if exact then "map_field_exact" else "map_field_assoc" := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · exact ⟨true, rfl⟩
          · exact ⟨false, rfl⟩
        obtain ⟨exact, rfl⟩ := exact
        refine ⟨⟨line, exact, key, value⟩ :: members, rfl, List.pairwise_cons.mpr ⟨?_, distinct⟩⟩
        intro other among same
        obtain ⟨kinds, types⟩ := hits_same same
        have kinds' : other.kind = if exact then "map_field_exact" else "map_field_assoc" := by
          simp only [MapField.kind, ← kinds]
        exact not_repeated members repeated other among (by rw [kinds']; simp [Term.true]) types
      · simp at holds
    · exact none _ known
  · exact none _ known
termination_by sizeOf fields

/-! The map of hits, with a count for each field. -/

abbrev counted (fields : List MapField) (count : MapField → Int) : List (Term × Term) :=
  fields.map fun field => (field.hit, .integer (count field))

theorem counted_hits (fields : List MapField) (count : MapField → Int) :
    Hits (fun _ => True) (counted fields count) := by
  intro entry member
  simp only [counted, List.mem_map] at member
  obtain ⟨field, _, rfl⟩ := member
  exact ⟨_, field.key, field.value, count field, rfl, trivial, trivial⟩

/-- Binding a key that is not there appends it. -/
theorem mapPut_absent {key value : Term} : ∀ {entries : List (Term × Term)},
    (∀ entry ∈ entries, Term.compareExact (Term.fuel key entry.1) key entry.1 ≠ .eq) →
      mapPut key value entries = entries ++ [(key, value)]
  | [], _ => rfl
  | entry :: entries, absent => by
    rw [Lynx.Term.mapPut_cons_other (absent entry (List.mem_cons_self ..)),
      mapPut_absent fun other member => absent other (List.mem_cons_of_mem _ member)]
    rfl

theorem mapPutAll_distinct : ∀ (pairs entries : List (Term × Term)),
    (entries ++ pairs).Pairwise (fun a b => Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 ≠ .eq) →
      mapPutAll entries pairs = entries ++ pairs
  | [], entries, _ => by simp [mapPutAll]
  | pair :: pairs, entries, distinct => by
    have absent : ∀ entry ∈ entries, Term.compareExact (Term.fuel pair.1 entry.1) pair.1 entry.1 ≠ .eq :=
      fun entry member same => (List.pairwise_append.mp distinct).2.2 entry member pair
        (List.mem_cons_self ..) (Lynx.Term.compareExact_eq_symm same)
    have step : mapPutAll entries (pair :: pairs) = mapPutAll (mapPut pair.1 pair.2 entries) pairs := rfl
    rw [step, mapPut_absent absent, mapPutAll_distinct pairs]
    · simp
    · simpa using distinct

theorem counted_distinct {fields : List MapField} (distinct : Distinct fields) (count : MapField → Int) :
    (counted fields count).Pairwise (fun a b => Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 ≠ .eq) := by
  simpa [counted, List.pairwise_map] using distinct

/-- `Enum.map/2` over a list, with a function that returns for each element. -/
theorem maps_list_eq (d : Nat) {name module_ : String} {captures : Array Term} {α : Type}
    (f g : α → Term) : ∀ elems : List α,
    (∀ elem ∈ elems, call d (.function false module_ name 1 captures) #[f elem] = .ok (g elem)) →
      Elixir.Enum.«map/2» (at_ d) (.list (elems.map f)) (.function false module_ name 1 captures) =
        .ok (.list (elems.map g)) := by
  have go : ∀ elems : List α,
      (∀ elem ∈ elems, call d (.function false module_ name 1 captures) #[f elem] = .ok (g elem)) →
      Elixir.Enum.«-map/2-lists^map/1-/2» (at_ d) (.list (elems.map f))
        (.function false module_ name 1 captures) = .ok (.list (elems.map g)) := by
    intro elems returns
    induction elems with
    | nil => simp [Elixir.Enum.«-map/2-lists^map/1-/2», «is_function/2»]
    | cons elem elems ih =>
      have first := returns elem (by simp)
      simp only [call] at first
      have rest := ih fun elem known => returns elem (by simp [known])
      rw [List.map_cons, Term.list_cons, Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
      simp [first, rest]
  intro elems returns
  simp only [Elixir.Enum.«map/2»]
  simpa using go elems returns

/-- `Enum.map/2` over hits calls the function with each binding. -/
theorem maps_hits_eq (d : Nat) {Good : Term → Prop} {function : Term} {hits : List (Term × Term)}
    (known : Hits Good hits) (g : Term × Term → Term)
    (returns : ∀ entry ∈ hits, call (d + 1) function #[pair entry] = .ok (g entry)) :
    Elixir.Enum.«map/2» (at_ (d + 3)) (.map hits) function =
      .ok (.list ((mapEntries hits).map g)) := by
  have folds : ∀ (entries : List (Term × Term)) (acc : List Term),
      (∀ entry ∈ entries, entry ∈ hits) →
      entries.foldlM (fun acc entry =>
          Lynx.Dispatcher.pure (at_ (d + 3)) (.function false "Elixir.Enum" "-map/2-anonymous-3-" 3
            #[.function false "Elixir.Enum" "-map/2-fun-0-" 2 #[function]])
            #[entry.1, entry.2, acc]) (.list acc) = .ok (.list ((entries.map g).reverse ++ acc)) := by
    intro entries
    induction entries with
    | nil => exact fun acc _ => rfl
    | cons entry entries ih =>
      intro acc among
      have returned := returns entry (among _ (by simp))
      simp only [call] at returned
      have rest := ih (g entry :: acc) (fun entry known => among _ (by simp [known]))
      have step : Lynx.Dispatcher.pure (at_ (d + 3))
          (.function false "Elixir.Enum" "-map/2-anonymous-3-" 3
            #[.function false "Elixir.Enum" "-map/2-fun-0-" 2 #[function]])
          #[entry.1, entry.2, .list acc] = .ok (.list (g entry :: acc)) := by
        simp [Elixir.Enum.«-map/2-anonymous-3-/4», Elixir.Enum.«-map/2-fun-0-/3», returned]
      rw [List.foldlM_cons, step]
      simpa using rest
  have folded := folds (mapEntries hits) [] fun _ => Lynx.Term.mem_of_mem_mapEntries
  have plain := hits_lookup known
  have reversed := reverses_list (((mapEntries hits).map g).reverse ++ [])
  simp only [Elixir.Enum.«map/2», Lynx.Term.getMapKeys_map]
  simp [plain, Erlang.maps.«fold/3», Lynx.Dispatch.dispatch]
  simp only [Erlang.program.«Elixir.Enum:-map/2-anonymous-3-/3».pure] at folded
  rw [folded]
  simpa using reversed

/-- The map of hits starts with no hits for each field. -/
theorem counts_none (depth : Nat) {fields : List MapField} (distinct : Distinct fields) :
    Elixir.Ham.TypeEngine.«compute_hit_map/1» (at_ (depth + 1)) (.list (fields.map MapField.term)) =
      .ok (.map (counted fields fun _ => 0)) := by
  have step := maps_list_eq (depth + 1) (module_ := "Elixir.Ham.TypeEngine")
    (name := "-compute_hit_map/1-fun-0-") (captures := #[]) MapField.term
    (fun field => pair (field.hit, .integer 0)) fields fun field _ => by
      obtain ⟨line, exact, key, value⟩ := field
      cases exact <;> rfl
  have collected : (Term.list (fields.map fun field => pair (field.hit, .integer 0))).pairList? =
      some (counted fields fun _ => 0) := by
    simpa [counted, List.map_map, Function.comp_def] using
      Lynx.Term.pairList?_list (counted fields fun _ => 0)
  have listed : getMapKeys [.atom "__struct__"] (.list (fields.map MapField.term)) = [] := by
    cases fields <;> rfl
  have built : mapPutAll [] (counted fields fun _ => 0) = counted fields fun _ => 0 :=
    mapPutAll_distinct _ [] (by simpa using counted_distinct distinct _)
  simp only [Elixir.Ham.TypeEngine.«compute_hit_map/1», Elixir.Map.«new/2», listed,
    Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  cases fields <;>
    simp [Elixir.Map.«new_from_enum/2», «is_function/2», -Term.list_cons, -Term.list_nil] at step ⊢ <;>
    rw [step] <;> simp only [Erlang.maps.«from_list/1», Lynx.Except.ok_bind] <;>
    simp only [List.map_cons, List.map_nil] at collected <;> rw [collected] <;>
    simp only [counted, List.map_cons, List.map_nil] at built <;> simp only [built]

/-! Bindings with distinct keys. -/

abbrev KeysDistinct (entries : List (Term × Term)) : Prop :=
  entries.Pairwise fun a b => Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 ≠ .eq

theorem same_of_distinct : ∀ {entries : List (Term × Term)}, KeysDistinct entries →
    ∀ {a b : Term × Term}, a ∈ entries → b ∈ entries →
      Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 = .eq → a = b
  | [], _, _, _, member, _, _ => by simp at member
  | entry :: entries, distinct, a, b, first, second, same => by
    obtain ⟨apart, distinct⟩ := List.pairwise_cons.mp distinct
    rcases List.mem_cons.mp first with rfl | inFirst <;>
      rcases List.mem_cons.mp second with rfl | inSecond
    · rfl
    · exact absurd same (apart b inSecond)
    · exact absurd (Lynx.Term.compareExact_eq_symm same) (apart a inFirst)
    · exact same_of_distinct distinct inFirst inSecond same

theorem lookup_of_distinct : ∀ {entries : List (Term × Term)}, KeysDistinct entries →
    ∀ {entry : Term × Term}, entry ∈ entries → mapLookup entries entry.1 = some entry.2
  | [], _, _, member => by simp at member
  | first :: rest, distinct, entry, member => by
    obtain ⟨apart, distinct⟩ := List.pairwise_cons.mp distinct
    rw [Lynx.Term.mapLookup_cons]
    rcases List.mem_cons.mp member with rfl | member
    · simp
    · have miss : Term.compareExact (Term.fuel entry.1 first.1) entry.1 first.1 ≠ .eq := fun same =>
        apart entry member (Lynx.Term.compareExact_eq_symm same)
      simp [miss, lookup_of_distinct distinct member]

/-- Each binding of a map with distinct keys is visible. -/
theorem mem_mapEntries_of_distinct {entries : List (Term × Term)} (distinct : KeysDistinct entries)
    {entry : Term × Term} (member : entry ∈ entries) : entry ∈ mapEntries entries := by
  have found := lookup_of_distinct distinct member
  rw [← Lynx.Term.mapLookup_mapEntries] at found
  simp only [mapLookup, Option.map_eq_some_iff] at found
  obtain ⟨visible, finds, value⟩ := found
  have among := List.mem_of_find?_eq_some finds
  have same := List.find?_some finds
  simp only [Lynx.Term.equalExact_eq_decide, decide_eq_true_eq] at same
  have equal := same_of_distinct distinct member (Lynx.Term.mem_of_mem_mapEntries among) same
  rw [equal]
  exact among

theorem hit_injective {fields : List MapField} (distinct : Distinct fields) :
    ∀ {a b : MapField}, a ∈ fields → b ∈ fields → a.hit = b.hit → a = b := by
  induction fields with
  | nil => simp
  | cons field fields ih =>
    obtain ⟨apart, distinct⟩ := List.pairwise_cons.mp distinct
    intro a b first second same
    rcases List.mem_cons.mp first with rfl | inFirst <;>
      rcases List.mem_cons.mp second with rfl | inSecond
    · rfl
    · exact absurd (by rw [same]; simp) (apart b inSecond)
    · exact absurd (by rw [← same]; simp) (apart a inFirst)
    · exact ih distinct inFirst inSecond same

open Classical in
/-- Counting a hit for one field. -/
theorem mapPut_counted {fields : List MapField} (distinct : Distinct fields) (count : MapField → Int)
    {field : MapField} (member : field ∈ fields) (n : Int) :
    mapPut field.hit (.integer n) (counted fields count) =
      counted fields fun other => if other = field then n else count other := by
  induction fields with
  | nil => simp at member
  | cons first rest ih =>
    obtain ⟨apart, distinct⟩ := List.pairwise_cons.mp distinct
    simp only [counted, List.map_cons]
    by_cases same : first = field
    · subst same
      rw [Lynx.Term.mapPut_cons_same (by simp)]
      have others : ∀ other ∈ rest, other ≠ first := fun other among same =>
        apart other among (by rw [same]; simp)
      refine List.cons.injEq _ _ _ _ ▸ ⟨by simp, List.map_congr_left fun other among => by
        simp [others other among]⟩
    · have among : field ∈ rest := (List.mem_cons.mp member).resolve_left (Ne.symm same)
      rw [Lynx.Term.mapPut_cons_other fun equal => apart field among (Lynx.Term.compareExact_eq_symm equal)]
      refine List.cons.injEq _ _ _ _ ▸ ⟨by simp [same], ?_⟩
      exact ih distinct among

/-- A result of comparing an entry with the field that counts with `key`. -/
abbrev About (key : Term) (result : Term) : Prop := ∃ onKey onValue, result = .tuple #[key, onKey, onValue]

open Classical in
/-- Counting the entry for each field that it matched. -/
theorem updates (depth : Nat) {fields : List MapField} (distinct : Distinct fields) :
    ∀ (full : List Term) (count : MapField → Int),
    (∀ result ∈ full, ∃ field ∈ fields, About field.hit result) →
    ∃ count' : MapField → Int,
      Elixir.Ham.TypeEngine.«process_full_hits/2» (at_ (depth + 2)) (.list full)
        (.map (counted fields count)) = .ok (.map (counted fields count')) ∧
      ∀ field ∈ fields, count field ≤ count' field ∧
        ((∃ result ∈ full, About field.hit result) → count field < count' field) ∧
        ((¬∃ result ∈ full, About field.hit result) → count' field = count field) := by
  have go : ∀ (full : List Term) (count : MapField → Int),
      (∀ result ∈ full, ∃ field ∈ fields, About field.hit result) →
      ∃ count' : MapField → Int,
        Elixir.Enum.«-reduce/3-lists^foldl/2-/3» (at_ (depth + 2)) (.list full)
          (.map (counted fields count)) (inner "-process_full_hits/2-fun-1-" 2 #[]) =
            .ok (.map (counted fields count')) ∧
        ∀ field ∈ fields, count field ≤ count' field ∧
          ((∃ result ∈ full, About field.hit result) → count field < count' field) ∧
          ((¬∃ result ∈ full, About field.hit result) → count' field = count field) := by
    intro full
    induction full with
    | nil =>
      intro count _
      exact ⟨count, by simp [Elixir.Enum.«-reduce/3-lists^foldl/2-/3», «is_function/2»],
        fun field _ => ⟨Int.le_refl _, by simp, fun _ => rfl⟩⟩
    | cons result full ih =>
      intro count about
      obtain ⟨field, member, onKey, onValue, rfl⟩ := about _ (List.mem_cons_self ..)
      have found : mapLookup (counted fields count) field.hit = some (.integer (count field)) :=
        lookup_of_distinct (counted_distinct distinct count) (entry := (field.hit, .integer (count field)))
          (List.mem_map.mpr ⟨field, member, rfl⟩)
      have put := mapPut_counted distinct count member (count field + 1)
      obtain ⟨count', rest, holds⟩ := ih (fun other => if other = field then count field + 1 else count other)
        fun result among => about result (List.mem_cons_of_mem _ among)
      refine ⟨count', ?_, fun other among => ?_⟩
      · rw [Term.list_cons, Elixir.Enum.«-reduce/3-lists^foldl/2-/3».eq_def]
        simp only [inner] at rest ⊢
        simp [Elixir.Ham.TypeEngine.«-process_full_hits/2-fun-1-/2», Elixir.Map.«update!/3»,
          «is_function/2», «map_get/2», found, Elixir.Ham.TypeEngine.«-process_full_hits/2-fun-0-/1»,
          Erlang.maps.«update/3», put, rest]
      · obtain ⟨below, hit, missed⟩ := holds other among
        by_cases same : other = field
        · subst same
          simp at below
          exact ⟨by omega, fun _ => by omega, fun none => absurd ⟨_, List.mem_cons_self .., onKey, onValue, rfl⟩ none⟩
        · simp only [same, ite_false] at below hit missed
          have apart : ¬About other.hit (.tuple #[field.hit, onKey, onValue]) := by
            rintro ⟨_, _, equal⟩
            have hits : field.hit = other.hit :=
              congrArg (fun t : Term => match t with | .tuple ⟨k :: _⟩ => k | _ => .nil) equal
            exact same (hit_injective distinct among member hits.symm)
          refine ⟨below, fun ⟨result, inFull, about⟩ => ?_, fun none => missed fun ⟨result, inFull, about⟩ =>
            none ⟨result, List.mem_cons_of_mem _ inFull, about⟩⟩
          rcases List.mem_cons.mp inFull with rfl | inFull
          · exact absurd about apart
          · exact hit ⟨result, inFull, about⟩
  intro full count about
  obtain ⟨count', step, holds⟩ := go full count about
  refine ⟨count', ?_, holds⟩
  simp only [Elixir.Ham.TypeEngine.«process_full_hits/2», Elixir.Enum.«reduce/3»]
  simpa using step

/-! One entry of a map. -/

/-- What `match_type/2` returned, as a term. -/
abbrev outcomeOf : Except Lynx.Exception Term → Term
  | .ok outcome => outcome
  | .error _ => .atom "nil"

/-- How the engine compares an entry with the field that a binding of the hits counts. -/
abbrev comparison (d : Nat) (k v : Term) (binding : Term × Term) : Term :=
  match binding.1 with
  | .tuple ⟨[_, .tuple ⟨[key, value]⟩]⟩ =>
    .tuple #[binding.1, outcomeOf (Elixir.Ham.TypeEngine.«match_type/2» (at_ d) k key),
      outcomeOf (Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v value)]
  | _ => .atom "nil"

theorem comparison_hit (d : Nat) (k v : Term) (field : MapField) (n : Term) :
    comparison d k v (field.hit, n) = .tuple #[field.hit,
      outcomeOf (Elixir.Ham.TypeEngine.«match_type/2» (at_ d) k field.key),
      outcomeOf (Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v field.value)] := rfl

theorem compares_counted (d : Nat) {fields : List MapField} (count : MapField → Int) {k v : Term}
    (judged : ∀ field ∈ fields, Judged d (k, v) field) :
    Elixir.Ham.TypeEngine.«compute_entry_match_results/3» (at_ (d + 3)) (.map (counted fields count)) k v =
      .ok (.list ((mapEntries (counted fields count)).map (comparison d k v))) := by
  refine maps_hits_eq d (counted_hits fields count) (comparison d k v) fun binding member => ?_
  simp only [counted, List.mem_map] at member
  obtain ⟨field, among, rfl⟩ := member
  obtain ⟨⟨onKey, matchedKey, _⟩, ⟨onValue, matchedValue, _⟩⟩ := judged field among
  rw [comparison_hit, matchedKey, matchedValue]
  simp [Elixir.Ham.TypeEngine.«-compute_entry_match_results/3-fun-0-/3», matchedKey, matchedValue]

theorem full_hit_iff (h a b : Term) :
    fullHit (.tuple #[h, a, b]) = true ↔ a = .atom "ok" ∧ b = .atom "ok" := by
  constructor
  · intro hit
    simp only [fullHit] at hit
    split at hit
    · rename_i same
      simp only [Lynx.Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at same
      exact ⟨same.2.1, same.2.2.1⟩
    · simp at hit
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The comparison of an entry with a field of the hits. -/
theorem compared_field {d : Nat} {fields : List MapField} {count : MapField → Int} {k v : Term}
    (judged : ∀ field ∈ fields, Judged d (k, v) field) {binding : Term × Term}
    (member : binding ∈ mapEntries (counted fields count)) :
    ∃ field ∈ fields, ∃ onKey onValue,
      comparison d k v binding = .tuple #[field.hit, onKey, onValue] ∧
      Elixir.Ham.TypeEngine.«match_type/2» (at_ d) k field.key = .ok onKey ∧ Verdict onKey ∧
      Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v field.value = .ok onValue ∧ Verdict onValue := by
  have among := Lynx.Term.mem_of_mem_mapEntries member
  simp only [counted, List.mem_map] at among
  obtain ⟨field, inFields, rfl⟩ := among
  obtain ⟨⟨onKey, matchedKey, verdictKey⟩, ⟨onValue, matchedValue, verdictValue⟩⟩ := judged field inFields
  exact ⟨field, inFields, onKey, onValue, by rw [comparison_hit, matchedKey, matchedValue], matchedKey, verdictKey,
    matchedValue, verdictValue⟩

theorem compared_shaped' {d : Nat} {fields : List MapField} {count : MapField → Int} {k v : Term}
    (judged : ∀ field ∈ fields, Judged d (k, v) field) :
    ∀ result ∈ (mapEntries (counted fields count)).map (comparison d k v), Shaped result := by
  intro result member
  obtain ⟨binding, inEntries, rfl⟩ := List.mem_map.mp member
  obtain ⟨field, _, onKey, onValue, same, _, verdictKey, _, verdictValue⟩ := compared_field judged inEntries
  rw [same]
  exact ⟨_, field.key, field.value, onKey, onValue, rfl, verdictKey, verdictValue⟩

/-- A comparison that the full hits keep is of a field that accepts the entry. -/
theorem full_compared {d : Nat} {fields : List MapField} {count : MapField → Int} {k v : Term}
    (judged : ∀ field ∈ fields, Judged d (k, v) field) {result : Term}
    (member : result ∈ ((mapEntries (counted fields count)).map (comparison d k v)).filter fullHit) :
    ∃ field ∈ fields, About field.hit result ∧ Full d (k, v) field := by
  obtain ⟨inResults, hit⟩ := List.mem_filter.mp member
  obtain ⟨binding, inEntries, rfl⟩ := List.mem_map.mp inResults
  obtain ⟨field, inFields, onKey, onValue, same, matchedKey, _, matchedValue, _⟩ :=
    compared_field judged inEntries
  rw [same] at hit ⊢
  obtain ⟨rfl, rfl⟩ := (full_hit_iff _ _ _).mp hit
  exact ⟨field, inFields, ⟨_, _, rfl⟩, matchedKey, matchedValue⟩

/-- A field that accepts the entry is among the full hits. -/
theorem full_kept {d : Nat} {fields : List MapField} (distinct : Distinct fields)
    {count : MapField → Int} {k v : Term} {field : MapField} (member : field ∈ fields)
    (full : Full d (k, v) field) :
    .tuple #[field.hit, .atom "ok", .atom "ok"] ∈
      ((mapEntries (counted fields count)).map (comparison d k v)).filter fullHit := by
  have visible : (field.hit, .integer (count field)) ∈ mapEntries (counted fields count) :=
    mem_mapEntries_of_distinct (counted_distinct distinct count) (List.mem_map.mpr ⟨field, member, rfl⟩)
  have compared : comparison d k v (field.hit, .integer (count field)) =
      .tuple #[field.hit, .atom "ok", .atom "ok"] := by
    rw [comparison_hit, full.1, full.2]
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, visible, compared⟩, ?_⟩
  rfl

/-- An entry that some field accepts counts for each such field. -/
theorem entry_step (d : Nat) {fields : List MapField} (distinct : Distinct fields) (count : MapField → Int)
    (entry : Term × Term) (matched : Matched d fields entry) :
    ∃ count' : MapField → Int,
      Elixir.Ham.TypeEngine.«entry_result/3» (at_ (d + 3)) (.map (counted fields count)) entry.1 entry.2 =
        .ok (.map (counted fields count')) ∧
      ∀ field ∈ fields, count field ≤ count' field ∧ (Full d entry field → count field < count' field) ∧
        (¬Full d entry field → count' field = count field) := by
  obtain ⟨k, v⟩ := entry
  obtain ⟨judged, accepting, inFields, accepted⟩ := matched
  have shaped := compared_shaped' (count := count) judged
  simp only [Elixir.Ham.TypeEngine.«entry_result/3», compares_counted d count judged, Lynx.Except.ok_bind,
    filters_full_hits (d + 2) shaped]
  obtain ⟨count', step, holds⟩ := updates (d + 1) distinct
    (((mapEntries (counted fields count)).map (comparison d k v)).filter fullHit) count
    fun result member => by
      obtain ⟨field, inFields, about, _⟩ := full_compared judged member
      exact ⟨field, inFields, about⟩
  refine ⟨count', ?_, fun field member => ?_⟩
  · have kept := full_kept distinct (count := count) inFields accepted
    generalize hits : ((mapEntries (counted fields count)).map (comparison d k v)).filter fullHit = full
      at kept step
    cases full with
    | nil => simp at kept
    | cons first others => simp [step]
  · obtain ⟨below, hit, missed⟩ := holds field member
    refine ⟨below, fun full => hit ⟨_, full_kept distinct member full, _, _, rfl⟩, fun notFull => missed ?_⟩
    rintro ⟨result, among, onKey, onValue, rfl⟩
    obtain ⟨other, inOthers, ⟨_, _, same⟩, full⟩ := full_compared judged among
    have hits : field.hit = other.hit :=
      congrArg (fun t : Term => match t with | .tuple ⟨k :: _⟩ => k | _ => .nil) same
    rw [hit_injective distinct member inOthers hits] at notFull
    exact notFull full

/-- An entry that no field accepts is rejected. -/
theorem entry_rejects (d : Nat) {fields : List MapField} (count : MapField → Int) (entry : Term × Term)
    (judged : ∀ field ∈ fields, Judged d entry field) (none : ¬∃ field ∈ fields, Full d entry field) :
    Rejects (Elixir.Ham.TypeEngine.«entry_result/3» (at_ (d + 3)) (.map (counted fields count))
      entry.1 entry.2) := by
  obtain ⟨k, v⟩ := entry
  have shaped := compared_shaped' (count := count) judged
  have empty : ((mapEntries (counted fields count)).map (comparison d k v)).filter fullHit = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun result member => by
      obtain ⟨field, inFields, _, full⟩ := full_compared judged member
      exact none ⟨field, inFields, full⟩
  simp only [Elixir.Ham.TypeEngine.«entry_result/3», compares_counted d count judged, Lynx.Except.ok_bind,
    filters_full_hits (d + 2) shaped, empty]
  simp only [Elixir.Ham.TypeEngine.«process_key_hits/3», filters_key_hits (d + 2) shaped,
    Lynx.Except.ok_bind]
  have values := values_reject (d + 2) k v shaped empty
  cases keys : ((mapEntries (counted fields count)).map (comparison d k v)).filter keyHit with
  | nil => exact keys_reject (d + 2) k shaped keys
  | cons first others =>
    rw [keys] at values
    exact values

/-! All the entries of a map. -/

/-- When some field accepts each entry, the hits count for each field whether some entry matched it. -/
theorem fold_matched (d : Nat) {fields : List MapField} (distinct : Distinct fields) :
    ∀ (entries : List (Term × Term)) (count : MapField → Int),
    (∀ entry ∈ entries, Matched d fields entry) →
    ∃ count' : MapField → Int,
      Elixir.Enumerable.List.«reduce/3» (at_ (d + 4)) (.list (entries.map pair))
          (.tuple #[.atom "cont", .map (counted fields count)]) (inner "-type_match_result/2-fun-0-" 2 #[]) =
        .ok (.tuple #[.atom "done", .map (counted fields count')]) ∧
      ∀ field ∈ fields, count field ≤ count' field ∧
        (count field < count' field ↔ ∃ entry ∈ entries, Full d entry field)
  | [], count, _ => ⟨count, by simp [Elixir.Enumerable.List.«reduce/3»],
      fun _ _ => ⟨Int.le_refl _, by simp⟩⟩
  | entry :: entries, count, matched => by
    obtain ⟨step, stepped, holds⟩ := entry_step d distinct count entry (matched entry (List.mem_cons_self ..))
    obtain ⟨count', rest, others⟩ := fold_matched d distinct entries step
      fun entry member => matched entry (List.mem_cons_of_mem _ member)
    refine ⟨count', ?_, fun field member => ?_⟩
    · rw [List.map_cons, Term.list_cons, Elixir.Enumerable.List.«reduce/3».eq_def]
      simp only [inner, Erlang.program.«Elixir.Ham.TypeEngine:-type_match_result/2-fun-0-/2».pure,
        Elixir.Ham.TypeEngine.«-type_match_result/2-fun-0-/2»]
      simpa [stepped] using rest
    · obtain ⟨below, full, missed⟩ := holds field member
      obtain ⟨below', more⟩ := others field member
      refine ⟨Int.le_trans below below', ⟨fun grew => ?_, fun found => ?_⟩⟩
      · by_cases accepted : Full d entry field
        · exact ⟨entry, List.mem_cons_self .., accepted⟩
        · have same := missed accepted
          obtain ⟨other, among, full⟩ := more.mp (by omega)
          exact ⟨other, List.mem_cons_of_mem _ among, full⟩
      · obtain ⟨other, among, accepted⟩ := found
        rcases List.mem_cons.mp among with rfl | among
        · have := full accepted
          omega
        · have := more.mpr ⟨other, among, accepted⟩
          omega

/-- The first entry that no field accepts stops the fold with an error. -/
theorem fold_halts (d : Nat) {fields : List MapField} (distinct : Distinct fields) (entry : Term × Term)
    (after : List (Term × Term)) (judged : ∀ field ∈ fields, Judged d entry field)
    (none : ¬∃ field ∈ fields, Full d entry field) :
    ∀ (before : List (Term × Term)) (count : MapField → Int), (∀ entry ∈ before, Matched d fields entry) →
    ∃ reason reasons,
      Elixir.Enumerable.List.«reduce/3» (at_ (d + 4)) (.list ((before ++ entry :: after).map pair))
          (.tuple #[.atom "cont", .map (counted fields count)]) (inner "-type_match_result/2-fun-0-" 2 #[]) =
        .ok (.tuple #[.atom "halted", errors (reason :: reasons)])
  | [], count, _ => by
    obtain ⟨reason, reasons, rejected⟩ := entry_rejects d count entry judged none
    refine ⟨reason, reasons, ?_⟩
    rw [List.nil_append, List.map_cons, Term.list_cons, Elixir.Enumerable.List.«reduce/3».eq_def]
    simp only [inner, Erlang.program.«Elixir.Ham.TypeEngine:-type_match_result/2-fun-0-/2».pure,
      Elixir.Ham.TypeEngine.«-type_match_result/2-fun-0-/2»]
    simp [rejected, Elixir.Enumerable.List.«reduce/3»]
  | first :: before, count, matched => by
    obtain ⟨step, stepped, _⟩ := entry_step d distinct count first (matched first (List.mem_cons_self ..))
    obtain ⟨reason, reasons, rest⟩ := fold_halts d distinct entry after judged none before step
      fun entry member => matched entry (List.mem_cons_of_mem _ member)
    refine ⟨reason, reasons, ?_⟩
    rw [List.cons_append, List.map_cons, Term.list_cons, Elixir.Enumerable.List.«reduce/3».eq_def]
    simp only [inner, Erlang.program.«Elixir.Ham.TypeEngine:-type_match_result/2-fun-0-/2».pure,
      Elixir.Ham.TypeEngine.«-type_match_result/2-fun-0-/2»]
    simpa [stepped] using rest

/-! The required fields that no entry matched. -/

/-- Whether the hits of a field show a required field that no entry matched. -/
abbrev unmatched (field : MapField) (n : Int) : Bool := field.exact && n == 0

theorem wanted (field : MapField) (n : Int) :
    Elixir.Ham.TypeEngine.«-find_unfulfilled_type/1-fun-0-/1» (pair (field.hit, .integer n)) =
      .ok (bool (unmatched field n)) := by
  obtain ⟨line, exact, key, value⟩ := field
  by_cases zero : n = 0
  · subst zero
    cases exact <;> rfl
  · cases exact <;> simp [Elixir.Ham.TypeEngine.«-find_unfulfilled_type/1-fun-0-/1», zero, bool]

theorem searches_counted (d : Nat) {fields : List MapField} (distinct : Distinct fields)
    (count : MapField → Int) : ∀ bindings : List (Term × Term),
    (∀ binding ∈ bindings, ∃ field ∈ fields, binding = (field.hit, .integer (count field))) →
    ∃ status found, Elixir.Enumerable.List.«reduce/3» (at_ (d + 2)) (.list (bindings.map pair))
        (.tuple #[.atom "cont", .atom "nil"]) (.function false "Elixir.Enum" "-find/3-fun-0-" 2
          #[inner "-find_unfulfilled_type/1-fun-0-" 1 #[]]) = .ok (.tuple #[.atom status, found]) ∧
      ((found = .atom "nil" ∧ ∀ field ∈ fields, (field.hit, .integer (count field)) ∈ bindings →
          unmatched field (count field) = false) ∨
        ∃ field ∈ fields, unmatched field (count field) = true ∧
          found = pair (field.hit, .integer (count field)))
  | [], _ => ⟨"done", _, by simp [Elixir.Enumerable.List.«reduce/3»], .inl ⟨rfl, by simp⟩⟩
  | binding :: bindings, among => by
    obtain ⟨field, inFields, rfl⟩ := among binding (List.mem_cons_self ..)
    obtain ⟨status, found, rest, holds⟩ := searches_counted d distinct count bindings
      fun binding member => among binding (List.mem_cons_of_mem _ member)
    rw [List.map_cons, Term.list_cons, Elixir.Enumerable.List.«reduce/3».eq_def]
    simp only [Erlang.program.«Elixir.Enum:-find/3-fun-0-/2».pure, Elixir.Enum.«-find/3-fun-0-/3»,
      inner, Erlang.program.«Elixir.Ham.TypeEngine:-find_unfulfilled_type/1-fun-0-/1».pure, wanted]
    cases unmatchedField : unmatched field (count field)
    · simp only [inner] at rest
      refine ⟨status, found, by simpa [bool] using rest, ?_⟩
      rcases holds with ⟨rfl, none⟩ | found'
      · refine .inl ⟨rfl, fun other inOthers member => ?_⟩
        rcases List.mem_cons.mp member with same | member
        · have hits : other.hit = field.hit := congrArg Prod.fst same
          rw [hit_injective distinct inOthers inFields hits]
          exact unmatchedField
        · exact none other inOthers member
      · exact .inr found'
    · exact ⟨"halted", _, by simp [bool, Elixir.Enumerable.List.«reduce/3»],
        .inr ⟨field, inFields, unmatchedField, rfl⟩⟩

theorem finds_counted (d : Nat) {fields : List MapField} (distinct : Distinct fields)
    (count : MapField → Int) :
    ∃ found, Elixir.Ham.TypeEngine.«find_unfulfilled_type/1» (at_ (d + 2)) (.map (counted fields count)) =
        .ok found ∧
      ((found = .atom "nil" ∧ ∀ field ∈ fields, unmatched field (count field) = false) ∨
        ∃ field ∈ fields, unmatched field (count field) = true ∧
          found = pair (field.hit, .integer (count field))) := by
  obtain ⟨status, found, step, holds⟩ := searches_counted d distinct count (mapEntries (counted fields count))
    fun binding member => by
      have among := Lynx.Term.mem_of_mem_mapEntries member
      simp only [counted, List.mem_map] at among
      obtain ⟨field, inFields, rfl⟩ := among
      exact ⟨field, inFields, rfl⟩
  refine ⟨found, ?_, ?_⟩
  · simp only [Elixir.Ham.TypeEngine.«find_unfulfilled_type/1», Elixir.Enum.«find/2»,
      Elixir.Enum.«find/3», reduces_plain _ (hits_plain (counted_hits fields count)),
      Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
    simp only [inner] at step
    rw [step]
    rfl
  · rcases holds with ⟨rfl, none⟩ | found'
    · exact .inl ⟨rfl, fun field member => none field member
        (mem_mapEntries_of_distinct (counted_distinct distinct count) (List.mem_map.mpr ⟨field, member, rfl⟩))⟩
    · exact .inr found'

theorem unfulfilled_rejects (field : MapField) (n : Int) :
    ∃ reason, Elixir.Ham.TypeEngine.«process_unfulfilled_type/1» (pair (field.hit, .integer n)) =
      .ok (errors [reason]) := by
  simp only [Elixir.Ham.TypeEngine.«process_unfulfilled_type/1»]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · rename_i same
    simp at same
  · rename_i other _
    exact (other _ _ _ _ rfl).elim

/-! Maps that are not structs. -/

theorem loop_nonempty {α : Type} (r : α → α → Bool) : ∀ (elems acc : List α), acc ≠ [] →
    List.eraseDupsBy.loop r elems acc ≠ []
  | [], acc, nonempty => by simpa [List.eraseDupsBy.loop] using nonempty
  | elem :: elems, acc, nonempty => by
    rw [List.eraseDupsBy.loop]
    split
    · exact loop_nonempty r elems acc nonempty
    · exact loop_nonempty r elems _ (by simp)

/-- `%{}`, which accepts only the empty map. -/
theorem empty_fields (d : Nat) (line : Term) (entries : List (Term × Term)) :
    ∃ outcome, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.map entries)
        (mapOf line (.list [])) = .ok outcome ∧ (entries = [] → outcome = .atom "ok") ∧
      (entries ≠ [] → ∃ reasons, outcome = errors reasons) := by
  have step : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1))
      (.map entries) (mapOf line (.list [])) = (do
    let empty ← Erlang.erlang.«==/2» (.integer
      ((entries.map Prod.fst).eraseDupsBy fun a b => Term.equalExact (Term.fuel a b) a b).length)
      (.integer 0)
    match empty with
    | .atom "false" => Elixir.Ham.TypeEngine.«type_mismatch/2» (.map entries) (mapOf line (.list []))
    | .atom "true" => pure (.atom "ok")
    | other => Except.error (Lynx.Exception.error (.tuple #[.atom "case_clause", other]))) :=
    rfl
  rw [step]
  cases entries with
  | nil => exact ⟨_, rfl, fun _ => rfl, fun nonempty => absurd rfl nonempty⟩
  | cons entry entries =>
    have nonempty : ((entry :: entries).map Prod.fst).eraseDupsBy
        (fun a b => Term.equalExact (Term.fuel a b) a b) ≠ [] := by
      simp only [List.map_cons, List.eraseDupsBy, List.eraseDupsBy.loop]
      exact loop_nonempty _ _ _ (by simp)
    refine ⟨mismatch (.map (entry :: entries)) (mapOf line (.list [])), ?_, by simp, fun _ => ⟨_, rfl⟩⟩
    simp only [List.map_cons, Lynx.Term.equalExact_eq_decide] at nonempty
    simp [nonempty, Elixir.Ham.TypeEngine.«type_mismatch/2»]

/-- When some field accepts each entry, the map is accepted when some entry matches each required
field. -/
theorem plain_matched (d : Nat) (line : Term) {fields : List MapField} (distinct : Distinct fields)
    (nonempty : fields ≠ []) {entries : List (Term × Term)} (plain : Plain entries)
    (matched : ∀ entry ∈ mapEntries entries, Matched d fields entry) :
    ∃ outcome, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 5)) (.map entries)
        (mapOf line (.list (fields.map MapField.term))) = .ok outcome ∧
      ((∀ field ∈ fields, field.exact = true → ∃ entry ∈ mapEntries entries, Full d entry field) →
        outcome = .atom "ok") ∧
      (¬(∀ field ∈ fields, field.exact = true → ∃ entry ∈ mapEntries entries, Full d entry field) →
        ∃ reasons, outcome = errors reasons) := by
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, fields = first :: rest := by
    cases fields with
    | nil => exact absurd rfl nonempty
    | cons first rest => exact ⟨first, rest, rfl⟩
  have none := counts_none (d + 3) distinct
  obtain ⟨count', folded, holds⟩ := fold_matched d distinct (mapEntries entries) (fun _ => 0) matched
  obtain ⟨found, finds, which⟩ := finds_counted (d + 2) distinct count'
  have result : Elixir.Ham.TypeEngine.«type_match_result/2» (at_ (d + 4)) (.map entries)
      (.list ((first :: rest).map MapField.term)) = .ok (.map (counted (first :: rest) count')) := by
    simp only [Elixir.Ham.TypeEngine.«type_match_result/2», none, Elixir.Enum.«reduce_while/3»,
      reduces_plain _ plain, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
    rw [folded]
    rfl
  rw [List.map_cons, Term.list_cons] at result
  have outcome := plain_counted (d + 4) line first.term (.list (rest.map MapField.term)) plain result finds
  rw [List.map_cons, Term.list_cons, outcome]
  rcases which with ⟨rfl, none⟩ | ⟨field, member, unmatchedField, rfl⟩
  · refine ⟨_, rfl, fun _ => rfl, fun missing => absurd ?_ missing⟩
    intro field member exact
    have counts := none field member
    simp [unmatched, exact] at counts
    obtain ⟨_, more⟩ := holds field member
    exact more.mp (by omega)
  · obtain ⟨reason, rejected⟩ := unfulfilled_rejects field (count' field)
    refine ⟨_, rejected, fun all => ?_, fun _ => ⟨_, rfl⟩⟩
    simp [unmatched] at unmatchedField
    obtain ⟨_, more⟩ := holds field member
    have := more.mpr (all field member unmatchedField.1)
    omega

/-- A map with an entry that no field accepts is rejected. -/
theorem plain_unmatched (d : Nat) (line : Term) {fields : List MapField} (distinct : Distinct fields)
    (nonempty : fields ≠ []) {entries : List (Term × Term)} (plain : Plain entries)
    {before : List (Term × Term)} {entry : Term × Term} {after : List (Term × Term)}
    (split : mapEntries entries = before ++ entry :: after) (matched : ∀ entry ∈ before, Matched d fields entry)
    (judged : ∀ field ∈ fields, Judged d entry field) (none : ¬∃ field ∈ fields, Full d entry field) :
    ∃ reasons, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 5)) (.map entries)
        (mapOf line (.list (fields.map MapField.term))) = .ok (errors reasons) := by
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, fields = first :: rest := by
    cases fields with
    | nil => exact absurd rfl nonempty
    | cons first rest => exact ⟨first, rest, rfl⟩
  have none' := counts_none (d + 3) distinct
  obtain ⟨reason, reasons, folded⟩ := fold_halts d distinct entry after judged none before (fun _ => 0) matched
  have result : Elixir.Ham.TypeEngine.«type_match_result/2» (at_ (d + 4)) (.map entries)
      (.list ((first :: rest).map MapField.term)) =
        .ok (.tuple #[.atom "error", .list (reason :: reasons)]) := by
    simp only [Elixir.Ham.TypeEngine.«type_match_result/2», none', Elixir.Enum.«reduce_while/3»,
      reduces_plain _ plain, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, split]
    rw [folded]
    rfl
  rw [List.map_cons, Term.list_cons] at result
  rw [List.map_cons, Term.list_cons,
    plain_rejected (d + 4) line first.term (.list (rest.map MapField.term)) plain result]
  exact ⟨_, rfl⟩

/-! The laws. -/

seal Lynx.Term.getMapKeys in
theorem plain_of_struct {entries : List (Term × Term)}
    (known : «struct?/1» (.map entries) = .ok (.atom "false")) : Plain entries := by
  intro name found
  simp only [«struct?/1», found] at known
  simp [«is_atom/1»] at known

theorem mapEntries_empty {entries : List (Term × Term)} (empty : mapEntries entries = []) : entries = [] := by
  cases entries with
  | nil => rfl
  | cons entry entries =>
    have found := Lynx.Term.mapLookup_mapEntries (entry :: entries) entry.1
    rw [empty, Lynx.Term.mapLookup_cons] at found
    simp [mapLookup] at found

theorem accepted_or_not (outcome : Term) (holds : Prop)
    (accepts : holds → outcome = .atom "ok") (rejects : ¬holds → ∃ reasons, outcome = errors reasons) :
    ∃ b : Bool, «=:=/2» outcome (.atom "ok") = .ok (bool b) ∧ (b = true ↔ holds) := by
  by_cases known : holds
  · exact ⟨true, by simp [accepts known, bool, Term.true], by simp [known]⟩
  · obtain ⟨reasons, rfl⟩ := rejects known
    exact ⟨false, by simp [«=:=/2», bool], by simp [known]⟩

theorem not_struct {value : Term}
    (known : (do let struct ← «struct?/1» value; «not/1» struct) = .ok (.atom "true")) :
    «struct?/1» value = .ok (.atom "false") := by
  cases struct : «struct?/1» value with
  | error => simp [struct] at known
  | ok result =>
    simp only [struct, Lynx.Except.ok_bind] at known
    simp only [«not/1»] at known
    split at known <;> simp_all

/-- What the engine says about a map that is not a struct, compared with what the helpers say. -/
theorem plain_verdict (d : Nat) (line : Term) {members : List MapField} (distinct : Distinct members)
    {entries : List (Term × Term)} (plain : Plain entries) {result : Term}
    (accept : «fields_accept?/2» (at_ d) (.list ((mapEntries entries).map pair))
      (.list (members.map MapField.term)) = .ok result) :
    ∃ outcome, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 5)) (.map entries)
        (mapOf line (.list (members.map MapField.term))) = .ok outcome ∧
      ∃ b : Bool, «=:=/2» outcome (.atom "ok") = .ok (bool b) ∧ result = bool b := by
  simp only [«fields_accept?/2»] at accept
  cases entriesMatched : «entries_matched?/2» (at_ d) (.list ((mapEntries entries).map pair))
      (.list (members.map MapField.term)) with
  | error => simp [entriesMatched] at accept
  | ok first =>
  rcases entries_matched d members (mapEntries entries) entriesMatched with
    ⟨rfl, all⟩ | ⟨rfl, before, entry, after, split, earlier, judged, none⟩
  · simp only [entriesMatched, bool, Lynx.Except.andAlso_eq, Lynx.Except.ok_bind] at accept
    obtain ⟨b, rfl, required⟩ := required_matched d (mapEntries entries) members (by simpa using accept)
    cases members with
    | nil =>
      have empty : mapEntries entries = [] := List.eq_nil_iff_forall_not_mem.mpr fun entry member => by
        obtain ⟨_, _, among, _⟩ := all entry member
        simp at among
      obtain ⟨outcome, step, accepts, _⟩ := empty_fields (d + 4) line entries
      obtain ⟨b', decided, holds⟩ := accepted_or_not outcome (entries = []) accepts
        (by intro nonempty; exact absurd (mapEntries_empty empty) nonempty)
      refine ⟨outcome, step, b', decided, ?_⟩
      have : b' = true := holds.mpr (mapEntries_empty empty)
      have : b = true := required.mpr (by simp)
      simp_all
    | cons first rest =>
      obtain ⟨outcome, step, accepts, rejects⟩ := plain_matched d line distinct (by simp) plain all
      obtain ⟨b', decided, holds⟩ := accepted_or_not outcome _ accepts rejects
      refine ⟨outcome, step, b', decided, ?_⟩
      have : b = b' := Bool.eq_iff_iff.mpr (required.trans holds.symm)
      rw [this]
  · simp [entriesMatched, bool] at accept
    cases members with
    | nil =>
      have nonempty : entries ≠ [] := by
        rintro rfl
        simp at split
      obtain ⟨outcome, step, _, rejects⟩ := empty_fields (d + 4) line entries
      obtain ⟨b', decided, holds⟩ := accepted_or_not outcome (entries = []) (fun empty => absurd empty nonempty) rejects
      refine ⟨outcome, step, b', decided, ?_⟩
      have : b' = false := by simpa [nonempty] using holds
      simp_all [bool]
    | cons first rest =>
      obtain ⟨reasons, step⟩ := plain_unmatched d line distinct (by simp) plain split earlier judged none
      exact ⟨_, step, false, by simp [«=:=/2», bool], by simp_all [bool]⟩

/-- The law about maps that are not structs. -/
theorem map_fields_holds (value fields accepted line : Term)
    (requires : ∃ bound, ∀ depth, bound ≤ depth →
      «map_fields:requires/4» (at_ depth) value fields accepted line = .ok Term.true) :
    ∃ bound, ∀ depth, bound ≤ depth →
      «map_fields:ensures/4» (at_ depth) value fields accepted line = .ok Term.true := by
  obtain ⟨bound, requires⟩ := requires
  refine ⟨bound + 5, fun depth enough => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
  have known := requires (d + bound) (by omega)
  simp only [«map_fields:requires/4», Term.true, Lynx.Except.andAlso_eq_true] at known
  obtain ⟨⟨formed, notStruct⟩, rest⟩ := known
  obtain ⟨members, rfl, distinct⟩ := fields_known fields formed
  have struct := not_struct notStruct
  cases value
  case map entries =>
    have plain := plain_of_struct struct
    simp only [«is_map/1», Erlang.maps.«to_list/1», Lynx.Except.ok_bind] at rest
    have listed : Term.list ((mapEntries entries).map fun entry => .tuple #[entry.1, entry.2]) =
        .list ((mapEntries entries).map pair) := rfl
    rw [listed] at rest
    cases accept : «fields_accept?/2» (at_ (d + bound)) (.list ((mapEntries entries).map pair))
        (.list (members.map MapField.term)) with
    | error => simp [accept] at rest
    | ok result =>
    simp only [accept, Lynx.Except.ok_bind] at rest
    obtain ⟨outcome, engine, b, decided, same⟩ := plain_verdict (d + bound) line distinct plain accept
    simp only [«map_fields:ensures/4», «accepts?/2», «is_map/1», show d + (bound + 5) = d + bound + 5 by omega,
      engine, Lynx.Except.ok_bind, decided]
    rw [same] at rest
    simpa using rest
  -- Any other value is rejected, whatever the fields are.
  all_goals
    simp only [«map_fields:ensures/4», «accepts?/2», show d + (bound + 5) = d + bound + 4 + 1 by omega]
    cases members <;> rfl

/-! Structs. -/

/-- The value type of a map field. -/
abbrev fieldType : Term → Term
  | .tuple ⟨[_, _, _, .cons _ (.cons type .nil)]⟩ => type
  | _ => .nil

theorem struct_types_list : ∀ fields : List Term,
    «struct_types/1» (.list fields) = .ok (.list ((fields.filter structField).map fieldType))
  | [] => rfl
  | field :: fields => by
    rw [Term.list_cons, «struct_types/1».eq_def]
    have rest := struct_types_list fields
    cases judged : structField field
    · simp only [List.filter_cons, judged] at rest ⊢
      split
      · rename_i same
        simp only [Term.cons.injEq] at same
        obtain ⟨rfl, _⟩ := same
        simp [structField] at judged
      · rename_i _ _ _ _ same
        simp only [Term.cons.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        simpa using rest
      · simp at *
      · simp at *
    · obtain ⟨line, name_line, type, rfl⟩ := struct_form judged
      simp [rest, structField]

theorem other_fields_list : ∀ fields : List Term,
    «other_fields/1» (.list fields) = .ok (.list (fields.filter (!structField ·)))
  | [] => rfl
  | field :: fields => by
    rw [Term.list_cons, «other_fields/1».eq_def]
    have rest := other_fields_list fields
    cases judged : structField field
    · simp only [List.filter_cons, judged] at rest ⊢
      split
      · rename_i same
        simp only [Term.cons.injEq] at same
        obtain ⟨rfl, _⟩ := same
        simp [structField] at judged
      · rename_i _ _ _ _ same
        simp only [Term.cons.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        simp [rest]
      · simp at *
      · simp at *
    · obtain ⟨line, name_line, type, rfl⟩ := struct_form judged
      simpa [structField] using rest

theorem struct_known {value : Term} (known : «struct?/1» value = .ok (.atom "true")) :
    ∃ entries name, value = .map entries ∧
      getMapKeys [.atom "__struct__"] (.map entries) = [.atom name] := by
  simp only [«struct?/1»] at known
  split at known
  · rename_i name found
    cases value
    case map entries =>
      cases name
      case atom name => exact ⟨entries, name, rfl, found⟩
      all_goals simp [«is_atom/1»] at known
    all_goals simp [getMapKeys] at found
  · simp at known

seal Lynx.Term.getMapKeys in
/-- With one type for `__struct__`, the name is checked, and then the rest of the struct. -/
theorem typed_exact (d : Nat) (line first rest : Term) {entries : List (Term × Term)} {name : String}
    (found : getMapKeys [.atom "__struct__"] (.map entries) = [.atom name]) {a b type others : Term}
    (splits : Elixir.Enum.«split_with/2» (at_ (d + 1)) (.cons first rest)
      (inner "-match_type/2-fun-3-" 1 #[]) = .ok (.tuple #[.list [structType a b type], others]))
    {named : Term}
    (checked : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.atom name) type = .ok named)
    (shape : named = .atom "ok" ∨ ∃ reasons, named = errors reasons) :
    (named = .atom "ok" → ∀ outcome, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 1)) (.map (bare entries))
        (mapOf (.integer 0) others) = .ok outcome →
      Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 2)) (.map entries) (mapOf line (.cons first rest)) =
        .ok outcome) ∧
    (named ≠ .atom "ok" → ∃ reasons, Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 2)) (.map entries)
        (mapOf line (.cons first rest)) = .ok (errors reasons)) := by
  have removed := from_struct (d + 1) found
  simp only [inner] at splits
  generalize outcome : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + 2)) (.map entries)
    (mapOf line (.cons first rest)) = result
  conv at outcome => lhs; whnf
  rw [found] at outcome
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, splits, removed] at outcome
  by_cases literal : ∃ literal_line other, type = .tuple #[.atom "atom", literal_line, other]
  · obtain ⟨literal_line, other, rfl⟩ := literal
    rw [atom_step] at checked
    by_cases same : other = .atom name
    · subst same
      simp at outcome checked
      subst checked
      refine ⟨fun _ bared step => ?_, fun wrong => absurd rfl wrong⟩
      simp only [mapOf] at step
      rw [← outcome, step]
    · simp [«=:=/2», same] at outcome
      have differs : «==/2» (.atom name) other = .ok (.atom "false") := by
        have unequal : Term.compare (Term.fuel (.atom name) other) (.atom name) other ≠ .eq := by
          rw [Lynx.Term.compare_swap]
          intro equal
          rw [Ordering.swap_eq_eq, Lynx.Term.compare_eq_atom] at equal
          exact same equal
        simp [«==/2», unequal]
      simp only [guarded, differs, Lynx.Except.guard_ok, Elixir.Ham.TypeEngine.«type_mismatch/2»] at checked
      refine ⟨fun accepted => ?_, fun _ => ⟨_, outcome.symm⟩⟩
      subst accepted
      simp at checked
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
        have bared' : Erlang.maps.«remove/2» (.atom "__struct__") (.map entries) =
            .ok (.map (bare entries)) := rfl
        simp only [checked, Lynx.Except.ok_bind] at outcome
        rcases shape with rfl | ⟨reasons, rfl⟩
        · simp only [bared', Lynx.Except.ok_bind] at outcome
          refine ⟨fun _ bared step => ?_, fun wrong => absurd rfl wrong⟩
          simp only [mapOf] at step
          rw [← outcome, step, Lynx.Except.ok_bind]
          split <;> simp_all
        · exact ⟨fun wrong => by simp at wrong, fun _ => ⟨_, outcome.symm⟩⟩
      · rename_i _ some same
        simp at same
        exact (some same.2.symm).elim
      · rename_i other
        exact (other _ _ _ _ rfl).elim

section

variable {entries : List (Term × Term)} {name : String}
  (found : getMapKeys [.atom "__struct__"] (.map entries) = [.atom name])

seal Lynx.Term.getMapKeys in
include found in
theorem names_one (dispatch : Lynx.Dispatcher) (type : Term) :
    «name_accepted?/2» dispatch (.map entries) (.list [type]) = (do
      let outcome ← Elixir.Ham.TypeEngine.«match_type/2» dispatch (.atom name) type
      Lynx.Except.andAlso («verdict/1» outcome) (pure (.atom "true")) true) := by
  rw [«name_accepted?/2».eq_def]
  simp only [found]
  rfl

end

theorem exact_atom {name : String} {t : Term} (known : «=:=/2» (.atom name) t = .ok (.atom "true")) :
    t = .atom name := by
  simp only [«=:=/2», Lynx.Term.equalExact_eq_decide, Lynx.Term.atom_compareExact_eq] at known
  by_cases same : t = .atom name
  · exact same
  · simp [same, Term.false] at known

theorem distinct_filter {members : List MapField} (distinct : Distinct members) (keep : MapField → Bool) :
    Distinct (members.filter keep) :=
  distinct.sublist List.filter_sublist

/-- The law about structs with at most one type for `__struct__`. -/
theorem struct_fields_holds (value fields named matched line : Term)
    (requires : ∃ bound, ∀ depth, bound ≤ depth →
      «struct_fields:requires/5» (at_ depth) value fields named matched line = .ok Term.true) :
    ∃ bound, ∀ depth, bound ≤ depth →
      «struct_fields:ensures/5» (at_ depth) value fields named matched line = .ok Term.true := by
  obtain ⟨bound, requires⟩ := requires
  refine ⟨bound + 7, fun depth enough => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' enough
  have low := requires (d + bound + 1) (by omega)
  have high := requires (d + bound + 6) (by omega)
  simp only [«struct_fields:requires/5», Term.true, Lynx.Except.andAlso_eq_true] at low high
  obtain ⟨⟨⟨⟨⟨formed, nonempty⟩, isStruct⟩, few⟩, _⟩, bareKnown⟩ := low
  obtain ⟨_, nameKnown⟩ := high.1
  obtain ⟨members, rfl, distinct⟩ := fields_known fields formed
  obtain ⟨entries, name, rfl, found⟩ := struct_known isStruct
  simp only [struct_types_list, other_fields_list, Lynx.Except.ok_bind] at few nameKnown bareKnown
  clear high requires
  -- What the helpers say about the rest of the struct.
  have bared' : Erlang.maps.«remove/2» (.atom "__struct__") (.map entries) = .ok (.map (bare entries)) := rfl
  have listed : Erlang.maps.«to_list/1» (.map (bare entries)) =
      .ok (.list ((mapEntries (bare entries)).map pair)) := rfl
  have others : (members.map MapField.term).filter (fun x => !structField x) =
      (members.filter fun m => !structField m.term).map MapField.term := by
    rw [List.filter_map]
    rfl
  simp only [bared', listed, others, Lynx.Except.ok_bind] at bareKnown
  cases accept : «fields_accept?/2» (at_ (d + bound + 1)) (.list ((mapEntries (bare entries)).map pair))
      (.list ((members.filter fun m => !structField m.term).map MapField.term)) with
  | error => simp [accept] at bareKnown
  | ok result =>
  simp only [accept, Lynx.Except.ok_bind] at bareKnown
  obtain ⟨m, ms, rfl⟩ : ∃ m ms, members = m :: ms := by
    cases members with
    | nil => simp [«=/=/2»] at nonempty
    | cons m ms => exact ⟨m, ms, rfl⟩
  have splits := splits_fields (d + bound + 4) ((m :: ms).map MapField.term)
  rw [others] at splits
  cases structs : ((m :: ms).map MapField.term).filter structField with
  | nil =>
    rw [structs] at nameKnown splits
    simp only [List.map_nil] at nameKnown
    have namedIs := exact_atom nameKnown
    have kept : (m :: ms).filter (fun m => !structField m.term) = m :: ms := by
      rw [List.filter_eq_self]
      intro member inMembers
      have absent := List.filter_eq_nil_iff.mp structs member.term (List.mem_map_of_mem inMembers)
      simpa using absent
    rw [kept] at accept splits
    obtain ⟨outcome, step, b, decided, rfl⟩ := plain_verdict (d + bound + 1) line distinct (bare_plain entries) accept
    have matchedIs := exact_atom (by simpa [bool] using bareKnown)
    simp only [List.map_cons] at splits step
    simp only [«struct_fields:ensures/5», «accepts?/2», show d + (bound + 7) = d + bound + 6 + 1 by omega,
      List.map_cons]
    rw [untyped_struct (d + bound + 6) line _ _ found splits]
    simp only [mapOf] at step
    simp only [step, namedIs, matchedIs, decided, Lynx.Except.ok_bind, Lynx.Except.andAlso_eq]
    cases b <;> rfl
  | cons f more =>
    cases more with
    | cons g more =>
      rw [structs] at few
      simp [«length/1», «=</2»] at few
      exact absurd (Int.compare_eq_gt.mpr (by omega)) few
    | nil =>
    obtain ⟨a, b', type, rfl⟩ := struct_form (List.mem_filter.mp (structs ▸ List.mem_singleton_self _)).2
    rw [structs] at nameKnown splits
    simp only [List.map_cons, List.map_nil, names_one found] at nameKnown
    cases checked : Elixir.Ham.TypeEngine.«match_type/2» (at_ (d + bound + 6)) (.atom name) type with
    | error => simp [checked] at nameKnown
    | ok nameOutcome =>
    simp only [checked, Lynx.Except.ok_bind] at nameKnown
    obtain ⟨outcome, step, b, decided, rfl⟩ :=
      plain_verdict (d + bound + 1) (.integer 0) (distinct_filter distinct _) (bare_plain entries) accept
    have matchedIs := exact_atom (by simpa [bool] using bareKnown)
    have shape : nameOutcome = .atom "ok" ∨ ∃ reasons, nameOutcome = errors reasons := by
      cases verdict : «verdict/1» nameOutcome with
      | error => simp [verdict] at nameKnown
      | ok r =>
        rcases verdict_ok verdict with ⟨accepted, _⟩ | ⟨_, _, rejected, _⟩
        · exact .inl accepted
        · exact .inr ⟨_, rejected⟩
    rw [List.map_cons, Term.list_cons] at splits
    have typed := typed_exact (d + bound + 5) line _ _ found splits checked shape
    simp only [«struct_fields:ensures/5», «accepts?/2», show d + (bound + 7) = d + bound + 5 + 2 by omega]
    rw [List.map_cons, Term.list_cons]
    cases verdict : «verdict/1» nameOutcome with
    | error => simp [verdict] at nameKnown
    | ok r =>
    simp only [verdict, Lynx.Except.andAlso_eq, Lynx.Except.ok_bind] at nameKnown
    rcases verdict_ok verdict with ⟨rfl, rfl⟩ | ⟨reason, reasons, rfl, rfl⟩
    · have namedIs := exact_atom (by simpa [bool] using nameKnown)
      simp only [mapOf] at step
      rw [typed.1 rfl outcome step]
      simp only [namedIs, matchedIs, decided, Lynx.Except.ok_bind, Lynx.Except.andAlso_eq]
      cases b <;> rfl
    · have namedIs := exact_atom (by simpa [bool] using nameKnown)
      obtain ⟨reasons', rejected⟩ := typed.2 (by simp)
      rw [rejected]
      simp [namedIs, Lynx.Except.andAlso_eq, «=:=/2»]

end Elixir.Ham.TypeEngineLawsTest
