module

public import TypeEngineReports

/-!
How `Ham.TypeEngine.match_type/2` compares the entries of a map with the fields of a
map type. It counts the entries that match each field in a map, called hits.
-/

public section

namespace Elixir.Ham.TypeEngineLawsTest

open Lynx (Term)
open Lynx.Term (mapEntries mapPut mapPutAll mapLookup getMapKeys)
open Erlang.erlang

/-! Lists: what `Enum` does with a function that returns for each element. -/

abbrev call (d : Nat) (function : Term) (arguments : Array Term) : Except Lynx.Exception Term :=
  Lynx.Dispatcher.pure (at_ d) function arguments

theorem maps_list (d : Nat) {name module_ : String} {captures : Array Term} {P : Term → Prop} :
    ∀ elems : List Term,
    (∀ elem ∈ elems, ∃ result,
      call d (.function false module_ name 1 captures) #[elem] = .ok result ∧ P result) →
    ∃ results : List Term,
      Elixir.Enum.«map/2» (at_ d) (.list elems) (.function false module_ name 1 captures) =
        .ok (.list results) ∧ ∀ result ∈ results, P result := by
  have go : ∀ elems : List Term,
      (∀ elem ∈ elems, ∃ result,
        call d (.function false module_ name 1 captures) #[elem] = .ok result ∧ P result) →
      ∃ results : List Term,
        Elixir.Enum.«-map/2-lists^map/1-/2» (at_ d) (.list elems)
          (.function false module_ name 1 captures) = .ok (.list results) ∧
        ∀ result ∈ results, P result := by
    intro elems returns
    induction elems with
    | nil => exact ⟨[], by simp [Elixir.Enum.«-map/2-lists^map/1-/2», «is_function/2»], by simp⟩
    | cons elem elems ih =>
      obtain ⟨result, first, holds⟩ := returns elem (by simp)
      simp only [call] at first
      obtain ⟨results, rest, others⟩ := ih fun elem known => returns elem (by simp [known])
      refine ⟨result :: results, ?_, List.forall_mem_cons.mpr ⟨holds, others⟩⟩
      rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
      simp [first, rest]
  intro elems returns
  simp only [Elixir.Enum.«map/2»]
  simpa using go elems returns

theorem filters_list (d : Nat) {function : Term} (keep : Term → Bool) : ∀ elems : List Term,
    (∀ elem ∈ elems, call d function #[elem] = .ok (.atom (if keep elem then "true" else "false"))) →
    Elixir.Enum.«filter/2» (at_ d) (.list elems) function = .ok (.list (elems.filter keep)) := by
  have go : ∀ elems : List Term,
      (∀ elem ∈ elems, call d function #[elem] = .ok (.atom (if keep elem then "true" else "false"))) →
      Elixir.Enum.«filter_list/2» (at_ d) (.list elems) function = .ok (.list (elems.filter keep)) := by
    intro elems returns
    induction elems with
    | nil => simp [Elixir.Enum.«filter_list/2»]
    | cons elem elems ih =>
      have first := returns elem (by simp)
      simp only [call] at first
      have rest := ih fun elem known => returns elem (by simp [known])
      rw [Term.list_cons, Elixir.Enum.«filter_list/2».eq_def]
      cases kept : keep elem <;> simp [first, rest, kept]
  intro elems returns
  simp only [Elixir.Enum.«filter/2»]
  simp [go elems returns]

/-! Maps: `Enum` folds over their entries, which have no `__struct__`. -/

/-- Without a `__struct__` that is an atom, a map is not a struct. -/
abbrev Plain (entries : List (Term × Term)) : Prop :=
  ∀ name, getMapKeys [.atom "__struct__"] (.map entries) ≠ [.atom name]

theorem plain_impl {entries : List (Term × Term)} (plain : Plain entries) :
    Elixir.Enumerable.«impl_for!/1» (.map entries) = .ok (.atom "Elixir.Enumerable.Map") := by
  simp only [Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1»]
  split
  · rename_i found keys
    cases found
    case atom name => exact absurd keys (plain name)
    all_goals rfl
  · rfl

/-- The key of a field in the map that counts how many entries matched each field. -/
abbrev hitKey (kind : String) (key value : Term) : Term := .tuple #[.atom kind, .tuple #[key, value]]

/-- Each binding counts the entries that matched a field, whose types are `Good`. -/
abbrev Hits (Good : Term → Prop) (hits : List (Term × Term)) : Prop :=
  ∀ entry ∈ hits, ∃ kind key value n,
    entry = (hitKey kind key value, .integer n) ∧ Good key ∧ Good value

abbrev pair (entry : Term × Term) : Term := .tuple #[entry.1, entry.2]

/-- A binding after binding a key is an old one, or has the new value and a key that was there. -/
theorem mem_put {entry : Term × Term} {key value : Term} : ∀ {entries : List (Term × Term)},
    entry ∈ mapPut key value entries →
      entry ∈ entries ∨ entry.2 = value ∧ (entry.1 = key ∨ ∃ old ∈ entries, entry.1 = old.1)
  | [], member => by
    simp only [mapPut, List.mem_singleton] at member
    exact .inr (by simp [member])
  | head :: rest, member => by
    simp only [mapPut] at member
    split at member
    · rcases List.mem_cons.mp member with rfl | member
      · exact .inr ⟨rfl, .inr ⟨head, by simp, rfl⟩⟩
      · exact .inl (by simp [member])
    · rcases List.mem_cons.mp member with rfl | member
      · exact .inl (by simp)
      · rcases mem_put member with old | ⟨same, key | ⟨old, among, key⟩⟩
        · exact .inl (by simp [old])
        · exact .inr ⟨same, .inl key⟩
        · exact .inr ⟨same, .inr ⟨old, by simp [among], key⟩⟩

theorem hits_put {Good : Term → Prop} {hits : List (Term × Term)} (known : Hits Good hits)
    {kind : String} {key value : Term} (goodKey : Good key) (goodValue : Good value) (n : Int) :
    Hits Good (mapPut (hitKey kind key value) (.integer n) hits) := by
  rintro ⟨entryKey, entryValue⟩ member
  rcases mem_put member with old | ⟨rfl, rfl | ⟨old, among, rfl⟩⟩
  · exact known _ old
  · exact ⟨kind, key, value, n, rfl, goodKey, goodValue⟩
  · obtain ⟨kind, key, value, m, rfl, goodKey, goodValue⟩ := known _ among
    exact ⟨kind, key, value, n, rfl, goodKey, goodValue⟩

/-- The keys of hits are tuples, so none is an atom. -/
theorem hits_lookup {Good : Term → Prop} {hits : List (Term × Term)} (known : Hits Good hits)
    (name : String) : mapLookup hits (.atom name) = none := by
  rw [← Option.not_isSome_iff_eq_none, Lynx.Term.mapLookup_isSome]
  rintro ⟨entry, member, same⟩
  obtain ⟨kind, key, value, n, rfl, _⟩ := known _ member
  simp at same

theorem hits_plain {Good : Term → Prop} {hits : List (Term × Term)} (known : Hits Good hits) :
    Plain hits := by
  intro name found
  rw [Lynx.Term.getMapKeys_single, hits_lookup known] at found
  simp at found

/-- `Enum.map/2` over hits calls the function with each binding. -/
theorem maps_hits (d : Nat) {Good P : Term → Prop} {function : Term} {hits : List (Term × Term)}
    (known : Hits Good hits)
    (returns : ∀ entry ∈ hits, ∃ result, call (d + 1) function #[pair entry] = .ok result ∧ P result) :
    ∃ results : List Term,
      Elixir.Enum.«map/2» (at_ (d + 3)) (.map hits) function = .ok (.list results) ∧
      ∀ result ∈ results, P result := by
  have folds : ∀ (entries : List (Term × Term)) (acc : List Term),
      (∀ entry ∈ entries, entry ∈ hits) → (∀ result ∈ acc, P result) →
      ∃ results : List Term, entries.foldlM (fun acc entry =>
          Lynx.Dispatcher.pure (at_ (d + 3)) (.function false "Elixir.Enum" "-map/2-anonymous-3-" 3
            #[.function false "Elixir.Enum" "-map/2-fun-0-" 2 #[function]])
            #[entry.1, entry.2, acc]) (.list acc) = .ok (.list results) ∧
        ∀ result ∈ results, P result := by
    intro entries
    induction entries with
    | nil => exact fun acc _ holds => ⟨acc, rfl, holds⟩
    | cons entry entries ih =>
      intro acc among holds
      obtain ⟨result, returned, holds'⟩ := returns entry (among _ (by simp))
      simp only [call] at returned
      obtain ⟨results, rest, all⟩ := ih (result :: acc) (fun entry known => among _ (by simp [known]))
        (List.forall_mem_cons.mpr ⟨holds', holds⟩)
      refine ⟨results, ?_, all⟩
      have step : Lynx.Dispatcher.pure (at_ (d + 3))
          (.function false "Elixir.Enum" "-map/2-anonymous-3-" 3
            #[.function false "Elixir.Enum" "-map/2-fun-0-" 2 #[function]])
          #[entry.1, entry.2, .list acc] = .ok (.list (result :: acc)) := by
        simp [Elixir.Enum.«-map/2-anonymous-3-/4», Elixir.Enum.«-map/2-fun-0-/3», returned]
      rw [List.foldlM_cons, step]
      exact rest
  obtain ⟨results, folded, all⟩ := folds (mapEntries hits) []
    (fun _ => Lynx.Term.mem_of_mem_mapEntries) (by simp)
  refine ⟨results.reverse, ?_, by simpa using all⟩
  have plain := hits_lookup known
  have reversed := reverses_list results
  simp only [Elixir.Enum.«map/2», Lynx.Term.getMapKeys_map]
  simp [plain, Erlang.maps.«fold/3», Lynx.Dispatch.dispatch]
  simp only [Erlang.program.«Elixir.Enum:-map/2-anonymous-3-/3».pure] at folded
  rw [folded]
  simpa using reversed

/-- What a type that accepts or rejects a value returns. -/
abbrev Verdict (outcome : Term) : Prop :=
  outcome = .atom "ok" ∨ ∃ reason reasons, outcome = errors (reason :: reasons)

theorem reports_verdict {outcome : Except Lynx.Exception Term} (reports : Reports outcome) :
    ∃ verdict, outcome = .ok verdict ∧ Verdict verdict := by
  rcases reports with rfl | ⟨reason, reasons, rfl⟩
  · exact ⟨_, rfl, .inl rfl⟩
  · exact ⟨_, rfl, .inr ⟨_, _, rfl⟩⟩

/-- Every value is reported on at a call depth. -/
abbrev Good (d : Nat) (type : Term) : Prop :=
  ∀ v, Reports (Elixir.Ham.TypeEngine.«match_type/2» (at_ d) v type)

/-- How an entry of a value compares with one field. -/
abbrev Compared (d : Nat) (hits : List (Term × Term)) (result : Term) : Prop :=
  ∃ kind key value onKey onValue, result = .tuple #[hitKey kind key value, onKey, onValue] ∧
    (mapLookup hits (hitKey kind key value)).isSome ∧ Good d key ∧ Good d value ∧
    Verdict onKey ∧ Verdict onValue

/-- What the comparison of an entry with a field looks like, whatever the field's types are. -/
abbrev Shaped (result : Term) : Prop :=
  ∃ kind key value onKey onValue, result = .tuple #[hitKey kind key value, onKey, onValue] ∧
    Verdict onKey ∧ Verdict onValue

theorem compared_shaped {d : Nat} {hits : List (Term × Term)} {results : List Term}
    (compared : ∀ result ∈ results, Compared d hits result) : ∀ result ∈ results, Shaped result :=
  fun result member => by
    obtain ⟨kind, key, value, onKey, onValue, same, _, _, _, onKey', onValue'⟩ := compared result member
    exact ⟨kind, key, value, onKey, onValue, same, onKey', onValue'⟩

/-- A function of the engine that an `Enum` function calls. -/
abbrev inner (name : String) (arity : Nat) (captures : Array Term) : Term :=
  .function false "Elixir.Ham.TypeEngine" name arity captures

theorem compares (d : Nat) {hits : List (Term × Term)} (known : Hits (Good d) hits) (k v : Term) :
    ∃ results : List Term,
      Elixir.Ham.TypeEngine.«compute_entry_match_results/3» (at_ (d + 3)) (.map hits) k v =
        .ok (.list results) ∧ ∀ result ∈ results, Compared d hits result := by
  refine maps_hits d known fun entry member => ?_
  have found := (Lynx.Term.mapLookup_isSome hits entry.1).mpr
    ⟨entry, member, by simp⟩
  obtain ⟨kind, key, value, n, rfl, goodKey, goodValue⟩ := known entry member
  obtain ⟨onKey, matchedKey, verdictKey⟩ := reports_verdict (goodKey k)
  obtain ⟨onValue, matchedValue, verdictValue⟩ := reports_verdict (goodValue v)
  exact ⟨_, by simp [Elixir.Ham.TypeEngine.«-compute_entry_match_results/3-fun-0-/3», matchedKey,
    matchedValue], kind, key, value, onKey, onValue, rfl, found, goodKey, goodValue, verdictKey,
    verdictValue⟩

abbrev fullHit : Term → Bool
  | .tuple ⟨[_, .atom "ok", .atom "ok"]⟩ => true
  | _ => false

abbrev keyHit : Term → Bool
  | .tuple ⟨[_, .atom "ok", _]⟩ => true
  | _ => false

theorem filters_full_hits (depth : Nat) {results : List Term}
    (shaped : ∀ result ∈ results, Shaped result) :
    Elixir.Ham.TypeEngine.«filter_full_hits/1» (at_ (depth + 1)) (.list results) =
      .ok (.list (results.filter fullHit)) := by
  refine filters_list (depth + 1) fullHit results fun result member => ?_
  obtain ⟨kind, key, value, _, _, rfl, rfl | ⟨_, _, rfl⟩, rfl | ⟨_, _, rfl⟩⟩ :=
    shaped result member <;> rfl

theorem filters_key_hits (depth : Nat) {results : List Term}
    (shaped : ∀ result ∈ results, Shaped result) :
    Elixir.Ham.TypeEngine.«filter_key_hits/1» (at_ (depth + 1)) (.list results) =
      .ok (.list (results.filter keyHit)) := by
  refine filters_list (depth + 1) keyHit results fun result member => ?_
  obtain ⟨kind, key, value, _, _, rfl, rfl | ⟨_, _, rfl⟩, rfl | ⟨_, _, rfl⟩⟩ :=
    shaped result member <;> rfl

theorem lookup_value {Good : Term → Prop} {hits : List (Term × Term)} (known : Hits Good hits)
    {key : Term} (some : (mapLookup hits key).isSome) : ∃ n, mapLookup hits key = .some (.integer n) := by
  obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp some
  have looked := found
  simp only [mapLookup, Option.map_eq_some_iff] at looked
  obtain ⟨entry, among, rfl⟩ := looked
  obtain ⟨_, _, _, n, rfl, _⟩ := known entry (List.mem_of_find?_eq_some among)
  exact ⟨n, found⟩

/-- Counting the entry for each field that it matched. -/
theorem counts (d depth : Nat) : ∀ (results : List Term) {hits : List (Term × Term)},
    Hits (Good d) hits → (∀ result ∈ results, Compared d hits result) →
    ∃ counted, Elixir.Ham.TypeEngine.«process_full_hits/2» (at_ (depth + 2)) (.list results) (.map hits) =
      .ok (.map counted) ∧ Hits (Good d) counted := by
  have go : ∀ (results : List Term) {hits : List (Term × Term)},
      Hits (Good d) hits → (∀ result ∈ results, Compared d hits result) →
      ∃ counted, Elixir.Enum.«-reduce/3-lists^foldl/2-/3» (at_ (depth + 2)) (.list results) (.map hits)
        (inner "-process_full_hits/2-fun-1-" 2 #[]) = .ok (.map counted) ∧
        Hits (Good d) counted := by
    intro results
    induction results with
    | nil =>
      intro hits known _
      exact ⟨hits, by simp [Elixir.Enum.«-reduce/3-lists^foldl/2-/3», «is_function/2»], known⟩
    | cons result results ih =>
      intro hits known compared
      obtain ⟨kind, key, value, _, _, rfl, some, goodKey, goodValue, _⟩ := compared result (by simp)
      obtain ⟨n, found⟩ := lookup_value known some
      obtain ⟨counted, rest, all⟩ := ih (hits_put known goodKey goodValue (n + 1) (kind := kind))
        fun result member => by
          obtain ⟨kind', key', value', onKey, onValue, same, some, others⟩ :=
            compared result (by simp [member])
          refine ⟨kind', key', value', onKey, onValue, same, ?_, others⟩
          rw [Lynx.Term.mapLookup_mapPut]
          split <;> simp [some]
      refine ⟨counted, ?_, all⟩
      rw [Term.list_cons, Elixir.Enum.«-reduce/3-lists^foldl/2-/3».eq_def]
      simp only [inner] at rest ⊢
      simp [Elixir.Ham.TypeEngine.«-process_full_hits/2-fun-1-/2», Elixir.Map.«update!/3»,
        «is_function/2», «map_get/2», found, Elixir.Ham.TypeEngine.«-process_full_hits/2-fun-0-/1»,
        Erlang.maps.«update/3», rest]
  intro results hits known compared
  obtain ⟨counted, step, all⟩ := go results known compared
  refine ⟨counted, ?_, all⟩
  simp only [Elixir.Ham.TypeEngine.«process_full_hits/2», Elixir.Enum.«reduce/3»]
  simpa using step

/-- An error, as a term rather than as an outcome. -/
abbrev Rejects (outcome : Except Lynx.Exception Term) : Prop :=
  ∃ reason reasons, outcome = .ok (errors (reason :: reasons))

/-- What the reasons of rejected keys, or values, are collected as. -/
abbrev Reasoned (result : Term) : Prop := ∃ type reasons, result = .tuple #[type, .list reasons]

theorem keys_reject (depth : Nat) {results : List Term} (k : Term)
    (shaped : ∀ result ∈ results, Shaped result) (none : results.filter keyHit = []) :
    Rejects (Elixir.Ham.TypeEngine.«map_key_types_and_reasons/2» (at_ (depth + 1)) (.list results) k) := by
  obtain ⟨reasoned, step, all⟩ := maps_list (depth + 1) (P := Reasoned)
    (module_ := "Elixir.Ham.TypeEngine") (name := "-key_types_and_reasons/1-fun-0-") (captures := #[])
    results fun result member => by
      have missed := List.filter_eq_nil_iff.mp none result member
      obtain ⟨kind, key, value, onKey, _, rfl, rfl | ⟨reason, reasons, rfl⟩, _⟩ :=
        shaped result member
      · exact absurd rfl missed
      · exact ⟨_, rfl, _, reason :: reasons, rfl⟩
  obtain ⟨types, named, _⟩ := maps_list (depth + 1) (P := fun _ => True)
    (module_ := "Elixir.Ham.TypeEngine") (name := "-map_key_types_and_reasons/2-fun-0-") (captures := #[])
    reasoned fun result member => by
      obtain ⟨type, reasons, rfl⟩ := all result member
      exact ⟨_, rfl, trivial⟩
  simp only [Elixir.Ham.TypeEngine.«map_key_types_and_reasons/2»,
    Elixir.Ham.TypeEngine.«key_types_and_reasons/1», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, step]
  split
  · rename_i type reasons same
    cases reasoned with
    | nil => simp at same
    | cons first others =>
      obtain ⟨_, listed, rfl⟩ := all _ (List.mem_cons_self ..)
      simp at same
      obtain ⟨⟨rfl, rfl⟩, _⟩ := same
      exact ⟨_, listed, rfl⟩
  · simp only [named, is_proper]
    exact ⟨_, [], rfl⟩

theorem values_reject (depth : Nat) {results : List Term} (k v : Term)
    (shaped : ∀ result ∈ results, Shaped result) (none : results.filter fullHit = []) :
    Rejects (Elixir.Ham.TypeEngine.«map_value_types_and_reasons/3» (at_ (depth + 1))
      (.list (results.filter keyHit)) k v) := by
  obtain ⟨reasoned, step, all⟩ := maps_list (depth + 1) (P := Reasoned)
    (module_ := "Elixir.Ham.TypeEngine") (name := "-value_types_and_reasons/1-fun-0-") (captures := #[])
    (results.filter keyHit) fun result member => by
      obtain ⟨member, hit⟩ := List.mem_filter.mp member
      have missed := List.filter_eq_nil_iff.mp none result member
      obtain ⟨kind, key, value, _, _, rfl, rfl | ⟨_, _, rfl⟩, rfl | ⟨reason, reasons, rfl⟩⟩ :=
        shaped result member
      · exact absurd rfl missed
      · exact ⟨_, rfl, _, reason :: reasons, rfl⟩
      · simp at hit
      · simp at hit
  obtain ⟨types, named, _⟩ := maps_list (depth + 1) (P := fun _ => True)
    (module_ := "Elixir.Ham.TypeEngine") (name := "-map_value_types_and_reasons/3-fun-0-") (captures := #[])
    reasoned fun result member => by
      obtain ⟨type, reasons, rfl⟩ := all result member
      exact ⟨_, rfl, trivial⟩
  simp only [Elixir.Ham.TypeEngine.«map_value_types_and_reasons/3»,
    Elixir.Ham.TypeEngine.«value_types_and_reasons/1», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, step]
  split
  · rename_i type reasons same
    cases reasoned with
    | nil => simp at same
    | cons first others =>
      obtain ⟨_, listed, rfl⟩ := all _ (List.mem_cons_self ..)
      simp at same
      obtain ⟨⟨rfl, rfl⟩, _⟩ := same
      exact ⟨_, listed, rfl⟩
  · simp only [named]
    exact ⟨_, [], rfl⟩

/-- An entry of a value either counts for the fields it matches, or is rejected. -/
theorem entry_counts (d : Nat) {hits : List (Term × Term)} (known : Hits (Good d) hits) (k v : Term) :
    (∃ counted, Elixir.Ham.TypeEngine.«entry_result/3» (at_ (d + 3)) (.map hits) k v =
        .ok (.map counted) ∧ Hits (Good d) counted) ∨
      Rejects (Elixir.Ham.TypeEngine.«entry_result/3» (at_ (d + 3)) (.map hits) k v) := by
  obtain ⟨results, step, compared⟩ := compares d known k v
  have shaped := compared_shaped compared
  simp only [Elixir.Ham.TypeEngine.«entry_result/3», step, Lynx.Except.ok_bind,
    filters_full_hits (d + 2) shaped]
  cases full : results.filter fullHit with
  | nil =>
    refine .inr ?_
    simp only [Elixir.Ham.TypeEngine.«process_key_hits/3»,
      filters_key_hits (d + 2) shaped, Lynx.Except.ok_bind]
    have values := values_reject (d + 2) k v shaped full
    cases keys : results.filter keyHit with
    | nil => exact keys_reject (d + 2) k shaped keys
    | cons first others =>
      rw [keys] at values
      exact values
  | cons first others =>
    obtain ⟨counted, count, all⟩ := counts d (d + 1) (results.filter fullHit) known
      fun result member => compared result (List.mem_filter.mp member).1
    rw [full] at count
    exact .inl ⟨counted, count, all⟩

/-- What folding the entries of a value ends with: the hits of its fields, or an error. -/
abbrev Folded (d : Nat) (outcome : Except Lynx.Exception Term) : Prop :=
  (∃ hits, outcome = .ok (.tuple #[.atom "done", .map hits]) ∧ Hits (Good d) hits) ∨
    ∃ reason reasons, outcome = .ok (.tuple #[.atom "halted", errors (reason :: reasons)])

theorem entries_fold (d : Nat) : ∀ (entries hits : List (Term × Term)), Hits (Good d) hits →
    Folded d (Elixir.Enumerable.List.«reduce/3» (at_ (d + 4)) (.list (entries.map pair))
      (.tuple #[.atom "cont", .map hits]) (inner "-type_match_result/2-fun-0-" 2 #[]))
  | [], hits, known => .inl ⟨hits, by simp [Elixir.Enumerable.List.«reduce/3»], known⟩
  | entry :: entries, hits, known => by
    rw [List.map_cons, Term.list_cons, Elixir.Enumerable.List.«reduce/3».eq_def]
    simp only [inner, Erlang.program.«Elixir.Ham.TypeEngine:-type_match_result/2-fun-0-/2».pure,
      Elixir.Ham.TypeEngine.«-type_match_result/2-fun-0-/2»]
    rcases entry_counts d known entry.1 entry.2 with ⟨counted, step, all⟩ | ⟨reason, reasons, step⟩
    · simpa [step] using entries_fold d entries counted all
    · exact .inr ⟨reason, reasons, by simp [step, Elixir.Enumerable.List.«reduce/3»]⟩

/-- The kinds of fields that a map type has. -/
abbrev Field (Good : Term → Prop) (field : Term) : Prop :=
  ∃ line kind key value, kind ∈ ["map_field_exact", "map_field_assoc"] ∧
    field = .tuple #[.atom "type", line, .atom kind, .list [key, value]] ∧ Good key ∧ Good value

theorem hits_all {Good : Term → Prop} : ∀ (pairs hits : List (Term × Term)),
    Hits Good hits → Hits Good pairs → Hits Good (mapPutAll hits pairs)
  | [], _, known, _ => known
  | entry :: pairs, hits, known, fields => by
    obtain ⟨kind, key, value, n, rfl, goodKey, goodValue⟩ := fields entry (by simp)
    exact hits_all pairs _ (hits_put known goodKey goodValue n)
      fun entry member => fields entry (by simp [member])

theorem fields_hits (depth : Nat) {Good : Term → Prop} (fields : List Term)
    (known : ∀ field ∈ fields, Field Good field) :
    ∃ hits, Elixir.Ham.TypeEngine.«compute_hit_map/1» (at_ (depth + 1)) (.list fields) =
      .ok (.map hits) ∧ Hits Good hits := by
  obtain ⟨results, step, all⟩ := maps_list (depth + 1)
    (P := fun result => ∃ entry, result = pair entry ∧ Hits Good [entry])
    (module_ := "Elixir.Ham.TypeEngine") (name := "-compute_hit_map/1-fun-0-") (captures := #[])
    fields fun field member => by
      obtain ⟨line, kind, key, value, named, rfl, goodKey, goodValue⟩ := known field member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at named
      rcases named with rfl | rfl
      · exact ⟨_, rfl, (hitKey "required" key value, .integer 0), rfl, by
          simpa using ⟨_, key, value, ⟨rfl, rfl, rfl⟩, goodKey, goodValue⟩⟩
      · exact ⟨_, rfl, (hitKey "optional" key value, .integer 0), rfl, by
          simpa using ⟨_, key, value, ⟨rfl, rfl, rfl⟩, goodKey, goodValue⟩⟩
  obtain ⟨pairs, rfl, counted⟩ : ∃ pairs : List (Term × Term), results = pairs.map pair ∧
      Hits Good pairs := by
    clear step
    induction results with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons result results ih =>
      obtain ⟨pairs, rfl, counted⟩ := ih fun result member => all result (by simp [member])
      obtain ⟨entry, rfl, one⟩ := all _ (List.mem_cons_self ..)
      exact ⟨entry :: pairs, rfl, List.forall_mem_cons.mpr ⟨one entry (by simp), counted⟩⟩
  refine ⟨mapPutAll [] pairs, ?_, hits_all pairs [] (by simp) counted⟩
  have collected := Lynx.Term.pairList?_list pairs
  have listed : getMapKeys [.atom "__struct__"] (.list fields) = [] := by cases fields <;> rfl
  simp only [Elixir.Ham.TypeEngine.«compute_hit_map/1», Elixir.Map.«new/2», listed,
    Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  cases fields <;>
    simp [Elixir.Map.«new_from_enum/2», «is_function/2», -Term.list_cons, -Term.list_nil] <;>
    rw [step] <;> simp [Erlang.maps.«from_list/1», collected]

end Elixir.Ham.TypeEngineLawsTest
