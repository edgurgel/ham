module

public import Lynx
public import Elixir.Ham.UtilsLawsTest
public import Erlang.program

/-!
Lemmas about `Ham.Utils.replace_user_types/2`, which calls `type_map/2` with a function
that turns user types into remote types. The `step_` lemmas state one step of `type_map/2`
for each shape of type, after the function is applied, and `walks` follows a type of any
depth by induction on its size. `type?/1`, `types?/1` and `user_type?/1` come from the law
file.

Each call of `type_map/2` takes one level of the call depth, and so does each call of the
closure that `Enum.map/2` applies to the parameters.
-/

public section

namespace Elixir.Ham.UtilsLawsTest

open Lynx (Term)

/-- The dispatcher laws run with, at a given call depth. -/
abbrev at_ (depth : Nat) : Lynx.Dispatcher :=
  Lynx.Dispatcher.ofTable Erlang.program.fun_table depth

/-- The function that `replace_user_types/2` gives `type_map/2`, for the module `m`. -/
abbrev replacer (m : Term) : Term :=
  .function false "Elixir.Ham.Utils" "-replace_user_types/2-fun-0-" 1 #[m]

/-- A closure of `type_map/2` that walks a parameter with the function `f`. -/
abbrev walker (name : String) (f : Term) : Term := .function false "Elixir.Ham.Utils" name 1 #[f]

theorem replacer_call (d : Nat) (m x : Term) :
    (at_ d).pure (replacer m) #[x] = Elixir.Ham.Utils.«-replace_user_types/2-fun-0-/2» m x := by
  cases d <;> rfl

/-- No user type is anywhere in the term. -/
def clean (t : Term) : Prop := «user_type?/1» t = .ok (.atom "false")

theorem clean_iff (t : Term) : clean t ↔ «user_type?/1» t = .ok (.atom "false") := .rfl

theorem orElse_false (l r : Except Lynx.Exception Term) (b : Bool) :
    Lynx.Except.orElse l r b = .ok (.atom "false") ↔
      l = .ok (.atom "false") ∧ r = .ok (.atom "false") := by
  rw [Lynx.Except.orElse_eq]
  cases l with
  | error => simp
  | ok v => simp only [Lynx.Except.ok_bind]; split <;> simp_all

theorem clean_cons (a b : Term) : clean (.cons a b) ↔ clean a ∧ clean b := by
  simp only [clean]
  rw [«user_type?/1».eq_def]
  simp only
  exact orElse_false _ _ _

/-- What the function of `replace_user_types/2` replaces. -/
abbrev UserType (t : Term) : Prop := ∃ a n ps, t = .tuple #[.atom "user_type", a, n, ps]

theorem clean_tuple (l : List Term) (other : ¬ UserType (.tuple ⟨l⟩)) :
    clean (.tuple ⟨l⟩) ↔ clean (Term.list l) := by
  simp only [clean]
  rw [«user_type?/1».eq_def]
  split
  · rename_i a n ps h
    exact absurd ⟨a, n, ps, h⟩ other
  · rename_i heq
    cases heq
    simp [Erlang.erlang.«tuple_to_list/1»]
  · contradiction
  · rename_i none _
    exact absurd rfl (none _)

theorem replacer_other (m t : Term) (other : ¬ UserType t) :
    Elixir.Ham.Utils.«-replace_user_types/2-fun-0-/2» m t = .ok t := by
  unfold Elixir.Ham.Utils.«-replace_user_types/2-fun-0-/2»
  split
  · rename_i a n ps
    exact absurd ⟨a, n, ps, rfl⟩ other
  · rfl

open Elixir.Ham.Utils in
theorem step_type (d : Nat) (t f a n ps : Term)
    (applied : (at_ d).pure f #[t] = .ok (.tuple #[.atom "type", a, n, ps]))
    (list : Erlang.erlang.«is_list/1» ps = .ok (.atom "true")) :
    «type_map/2» (at_ (d + 1)) t f = (do
      let ps' ← Elixir.Enum.«map/2» (at_ d) ps (walker "-type_map/2-fun-0-" f)
      pure (.tuple #[.atom "type", a, n, ps'])) := by
  conv => lhs; unfold «type_map/2»
  simp only [at_, Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step]
  rw [applied]
  simp [list]

open Elixir.Ham.Utils in
theorem step_ann (d : Nat) (t f a v ty : Term)
    (applied : (at_ d).pure f #[t] = .ok (.tuple #[.atom "ann_type", a, .list [v, ty]])) :
    «type_map/2» (at_ (d + 1)) t f = (do
      let ty' ← «type_map/2» (at_ d) ty f
      pure (.tuple #[.atom "ann_type", a, .list [v, ty']])) := by
  conv => lhs; unfold «type_map/2»
  simp only [at_, Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step]
  rw [applied]
  simp

open Elixir.Ham.Utils in
theorem step_remote (d : Nat) (t f a mo n ps : Term)
    (applied : (at_ d).pure f #[t] = .ok (.tuple #[.atom "remote_type", a, .list [mo, n, ps]])) :
    «type_map/2» (at_ (d + 1)) t f = (do
      let ps' ← Elixir.Enum.«map/2» (at_ d) ps (walker "-type_map/2-fun-2-" f)
      pure (.tuple #[.atom "remote_type", a, .list [mo, n, ps']])) := by
  conv => lhs; unfold «type_map/2»
  simp only [at_, Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step]
  rw [applied]
  simp

theorem is_list_bool (p : Term) :
    Erlang.erlang.«is_list/1» p = .ok (.atom "true") ∨
      Erlang.erlang.«is_list/1» p = .ok (.atom "false") := by
  cases p <;> simp [Erlang.erlang.«is_list/1»]

/-- Terms that `type_map/2` returns as they are, after mapping them. -/
structure Unwalked (g : Term) : Prop where
  type : ∀ a n ps, g = .tuple #[.atom "type", a, n, ps] →
    Erlang.erlang.«is_list/1» ps = .ok (.atom "false")
  user : ¬ UserType g
  ann : ∀ a v ty, g ≠ .tuple #[.atom "ann_type", a, .list [v, ty]]
  remote : ∀ a mo n ps, g ≠ .tuple #[.atom "remote_type", a, .list [mo, n, ps]]

open Elixir.Ham.Utils in
theorem step_other (d : Nat) (t f g : Term) (applied : (at_ d).pure f #[t] = .ok g)
    (other : Unwalked g) : «type_map/2» (at_ (d + 1)) t f = .ok g := by
  conv => lhs; unfold «type_map/2»
  simp only [at_, Lynx.Dispatcher.ofTable, Lynx.Dispatcher.step]
  rw [applied]
  simp only [Lynx.Except.ok_bind]
  split
  · rename_i a n ps
    simp [other.type a n ps rfl]
  · split
    · rename_i a n ps _
      exact absurd ⟨a, n, ps, rfl⟩ other.user
    · split
      · rename_i a v ty _ _
        exact absurd rfl (other.ann a v ty)
      · rename_i a mo n ps _ _
        exact absurd rfl (other.remote a mo n ps)
      · rfl

theorem leaf_clean (t : Term) : «leaf?/1» t = .ok (.atom "true") ↔ clean t := by
  simp only [«leaf?/1», clean]
  cases «user_type?/1» t with
  | error => simp
  | ok v =>
    simp only [Lynx.Except.ok_bind, Erlang.erlang.«not/1»]
    split <;> simp_all [Term.true, Term.false]

/-- What `type?/1` and `types?/1` of the law file describe. -/
abbrev typed (t : Term) : Prop := «type?/1» t = .ok (.atom "true")
abbrev typedAll (t : Term) : Prop := «types?/1» t = .ok (.atom "true")

/-- The clause of `type?/1` that a type takes. -/
theorem type_cases (t : Term) (h : typed t) :
    (∃ a n ps, t = .tuple #[.atom "type", a, n, ps] ∧
      Erlang.erlang.«is_list/1» ps = .ok (.atom "true") ∧ clean a ∧ clean n ∧ typedAll ps) ∨
    (∃ a n ps, t = .tuple #[.atom "user_type", a, n, ps] ∧
      clean a ∧ clean n ∧ typedAll ps) ∨
    (∃ a v ty, t = .tuple #[.atom "ann_type", a, .list [v, ty]] ∧
      clean a ∧ clean v ∧ typed ty) ∨
    (∃ a mo n ps, t = .tuple #[.atom "remote_type", a, .list [mo, n, ps]] ∧
      clean a ∧ clean mo ∧ clean n ∧ typedAll ps) ∨
    (clean t ∧ Unwalked t) := by
  simp only [typed] at h
  rw [«type?/1».eq_def] at h
  simp only at h
  split at h
  · rename_i a n ps
    rcases is_list_bool ps with list | list
    · left
      simp only [list, Lynx.Except.guard_ok, Lynx.Except.andAlso_eq_true, leaf_clean] at h
      exact ⟨a, n, ps, rfl, list, h.1.1, h.1.2, h.2⟩
    · simp [list] at h
      rw [leaf_clean] at h
      refine .inr (.inr (.inr (.inr ⟨h, ?_, ?_, ?_, ?_⟩)))
      · intro a' n' ps' same
        simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at same
        rw [← same.2.2.2.1]
        exact list
      · rintro ⟨_, _, _, same⟩
        simp at same
      · intro _ _ _ same
        simp at same
      · intro _ _ _ _ same
        simp at same
  · split at h
    · rename_i a n ps _
      simp only [Lynx.Except.andAlso_eq_true, leaf_clean] at h
      exact .inr (.inl ⟨a, n, ps, rfl, h.1.1, h.1.2, h.2⟩)
    · rename_i a v ty _
      simp only [Lynx.Except.andAlso_eq_true, leaf_clean] at h
      exact .inr (.inr (.inl ⟨a, v, ty, rfl, h.1.1, h.1.2, h.2⟩))
    · rename_i a mo n ps _
      simp only [Lynx.Except.andAlso_eq_true, leaf_clean] at h
      exact .inr (.inr (.inr (.inl ⟨a, mo, n, ps, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩)))
    · rename_i none_type _ none_user none_ann none_remote
      rw [leaf_clean] at h
      refine .inr (.inr (.inr (.inr ⟨h, ?_, ?_, ?_, ?_⟩)))
      · intro a n ps same
        exact (none_type a n ps same).elim
      · rintro ⟨a, n, ps, same⟩
        exact none_user a n ps same
      · intro a v ty same
        exact none_ann a v ty same
      · intro a mo n ps same
        exact none_remote a mo n ps same

/-- The closures of `type_map/2` that `replace_user_types/2` reaches. -/
abbrev Walker (name : String) : Prop := name = "-type_map/2-fun-0-" ∨ name = "-type_map/2-fun-2-"

/-- `Enum.map/2` on lists, which the compiler inlines from `:lists.map/2`. -/
abbrev lmap := Elixir.Enum.«-map/2-lists^map/1-/2»

/-- The parameters are a proper list of types. -/
theorem types_cases (ps : Term) (h : typedAll ps) :
    ps = .nil ∨ ∃ x xs, ps = .cons x xs ∧ typed x ∧ typedAll xs := by
  simp only [typedAll] at h
  rw [«types?/1».eq_def] at h
  split at h
  · simp only [Lynx.Except.andAlso_eq_true] at h
    exact .inr ⟨_, _, rfl, h.1, h.2⟩
  · rename_i other
    left
    cases ps
    case nil => rfl
    case cons x xs => exact (other x xs rfl).elim
    all_goals
      simp only [Erlang.erlang.«=:=/2», Lynx.Term.fuel, Lynx.Term.equalExact,
        Lynx.Term.Compare.equalStep] at h
      simp [Term.false] at h

theorem walker_calls (name : String) (named : Walker name) (d : Nat) (f x : Term) :
    (at_ (d + 1)).pure (walker name f) #[x] = Elixir.Ham.Utils.«type_map/2» (at_ d) x f := by
  rcases named with rfl | rfl <;> rfl

theorem map_list (d : Nat) (name : String) (f ps : Term)
    (list : Erlang.erlang.«is_list/1» ps = .ok (.atom "true")) :
    Elixir.Enum.«map/2» (at_ d) ps (walker name f) = lmap (at_ d) ps (walker name f) := by
  unfold Elixir.Enum.«map/2»
  simp [list]

theorem lmap_nil (d : Nat) (name : String) (f : Term) :
    lmap (at_ d) .nil (walker name f) = .ok .nil := by
  unfold lmap Elixir.Enum.«-map/2-lists^map/1-/2»
  simp [Erlang.erlang.«is_function/2»]

theorem lmap_cons (d : Nat) (name : String) (f x xs : Term) :
    lmap (at_ d) (.cons x xs) (walker name f) = (do
      let y ← (at_ d).pure (walker name f) #[x]
      let ys ← lmap (at_ d) xs (walker name f)
      pure (.cons y ys)) := by
  conv => lhs; unfold lmap Elixir.Enum.«-map/2-lists^map/1-/2»

theorem clean_atom (s : String) : clean (.atom s) := by simp [clean, «user_type?/1»]
theorem clean_integer (i : Int) : clean (.integer i) := by simp [clean, «user_type?/1»]
theorem clean_nil : clean .nil := by simp [clean, «user_type?/1»]

theorem clean_list (l : List Term) : clean (Term.list l) ↔ ∀ x ∈ l, clean x := by
  induction l with
  | nil => simpa using clean_nil
  | cons x xs ih => simp [clean_cons, ih]

theorem clean_elements (l : List Term) (other : ¬ UserType (.tuple ⟨l⟩)) :
    clean (.tuple ⟨l⟩) ↔ ∀ x ∈ l, clean x := by
  rw [clean_tuple l other, clean_list]

theorem not_clean_user (a n ps : Term) : ¬ clean (.tuple #[.atom "user_type", a, n, ps]) := by
  simp [clean, «user_type?/1»]

theorem is_list_types (ps : Term) (h : typedAll ps) :
    Erlang.erlang.«is_list/1» ps = .ok (.atom "true") := by
  rcases types_cases ps h with rfl | ⟨x, xs, rfl, _, _⟩ <;> rfl

theorem typesd_nil : typedAll .nil := by
  simp only [typedAll]
  rw [«types?/1».eq_def]
  rfl

theorem typesd_cons (x xs : Term) (hx : typed x) (hxs : typedAll xs) : typedAll (.cons x xs) := by
  simp only [typedAll]
  rw [«types?/1».eq_def]
  simp only [Lynx.Except.andAlso_eq_true]
  exact ⟨hx, hxs⟩

theorem typed_type (a n ps : Term) (ca : clean a) (cn : clean n) (tp : typedAll ps) :
    typed (.tuple #[.atom "type", a, n, ps]) := by
  simp only [typed]
  rw [«type?/1».eq_def]
  simp only [is_list_types ps tp, Lynx.Except.guard_ok, Lynx.Except.andAlso_eq_true, leaf_clean]
  exact ⟨⟨ca, cn⟩, tp⟩

theorem typed_ann (a v ty : Term) (ca : clean a) (cv : clean v) (tt : typed ty) :
    typed (.tuple #[.atom "ann_type", a, .list [v, ty]]) := by
  have step : «type?/1» (.tuple #[.atom "ann_type", a, .list [v, ty]]) =
      Lynx.Except.andAlso (Lynx.Except.andAlso («leaf?/1» a) («leaf?/1» v) true)
        («type?/1» ty) true := by
    rw [«type?/1».eq_def]; rfl
  simp only [typed, step, Lynx.Except.andAlso_eq_true, leaf_clean]
  exact ⟨⟨ca, cv⟩, tt⟩

theorem typed_remote (a mo n ps : Term) (ca : clean a) (cm : clean mo) (cn : clean n)
    (tp : typedAll ps) : typed (.tuple #[.atom "remote_type", a, .list [mo, n, ps]]) := by
  have step : «type?/1» (.tuple #[.atom "remote_type", a, .list [mo, n, ps]]) =
      Lynx.Except.andAlso
        (Lynx.Except.andAlso (Lynx.Except.andAlso («leaf?/1» a) («leaf?/1» mo) true)
          («leaf?/1» n) true)
        («types?/1» ps) true := by
    rw [«type?/1».eq_def]; rfl
  simp only [typed, step, Lynx.Except.andAlso_eq_true, leaf_clean]
  exact ⟨⟨⟨ca, cm⟩, cn⟩, tp⟩

/-- `replace_user_types/2` returns `r` for `t`, from some call depth on. -/
abbrev Walks (m t r : Term) : Prop :=
  ∃ n, ∀ d, n ≤ d → Elixir.Ham.Utils.«type_map/2» (at_ d) t (replacer m) = .ok r

/-- Mapping the parameters `ps` returns `rs`, from some call depth on. -/
abbrev WalksAll (m ps rs : Term) : Prop :=
  ∃ n, ∀ d, n ≤ d → ∀ name, Walker name → lmap (at_ d) ps (walker name (replacer m)) = .ok rs

theorem replaced_user (m a n ps : Term) :
    Elixir.Ham.Utils.«-replace_user_types/2-fun-0-/2» m (.tuple #[.atom "user_type", a, n, ps]) =
      .ok (.tuple #[.atom "remote_type", .integer 0,
        .list [.tuple #[.atom "atom", .integer 0, m], .tuple #[.atom "atom", .integer 0, n], ps]]) :=
  rfl

/-- `replace_user_types/2` returns, for every type and every proper list of types. Its result
has no user type when the module has none, and is what it was given when that had none. -/
theorem walks (m : Term) : ∀ s t, sizeOf t = s →
    (typed t → ∃ r, Walks m t r ∧ (clean m → typed r ∧ clean r) ∧ (clean t → r = t)) ∧
    (typedAll t → ∃ rs, WalksAll m t rs ∧ (clean m → typedAll rs ∧ clean rs) ∧
      (clean t → rs = t)) := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro t size
  subst size
  constructor
  · intro h
    rcases type_cases t h with ⟨a, n, ps, rfl, list, ca, cn, tp⟩ |
      ⟨a, n, ps, rfl, ca, cn, tp⟩ | ⟨a, v, ty, rfl, ca, cv, tt⟩ |
      ⟨a, mo, n, ps, rfl, ca, cmo, cn, tp⟩ | ⟨ct, other⟩
    · obtain ⟨rs, ⟨k, walked⟩, good, same⟩ := (ih (sizeOf ps) (by simp; omega) ps rfl).2 tp
      refine ⟨.tuple #[.atom "type", a, n, rs], ⟨k + 1, fun d enough => ?_⟩, ?_, ?_⟩
      · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [step_type d _ _ a n ps (by rw [replacer_call, replacer_other _ _ (by simp)]) list,
          map_list _ _ _ _ list, walked d (by omega) _ (.inl rfl)]
        rfl
      · intro cm
        have ⟨tr, cr⟩ := good cm
        exact ⟨typed_type a n rs ca cn tr,
          (clean_elements _ (by simp)).2 (by simp [clean_atom, ca, cn, cr])⟩
      · intro ct
        rw [same ((clean_elements _ (by simp)).1 ct _ (by simp))]
    · obtain ⟨rs, ⟨k, walked⟩, good, _⟩ := (ih (sizeOf ps) (by simp; omega) ps rfl).2 tp
      refine ⟨.tuple #[.atom "remote_type", .integer 0,
        .list [.tuple #[.atom "atom", .integer 0, m], .tuple #[.atom "atom", .integer 0, n], rs]],
        ⟨k + 1, fun d enough => ?_⟩, ?_, ?_⟩
      · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [step_remote d _ _ _ _ _ ps (by rw [replacer_call, replaced_user]),
          map_list _ _ _ _ (is_list_types ps tp), walked d (by omega) _ (.inr rfl)]
        rfl
      · intro cm
        have ⟨tr, cr⟩ := good cm
        have cmt : clean (.tuple #[.atom "atom", .integer 0, m]) :=
          (clean_elements _ (by simp)).2 (by simp [clean_atom, clean_integer, cm])
        have cnt : clean (.tuple #[.atom "atom", .integer 0, n]) :=
          (clean_elements _ (by simp)).2 (by simp [clean_atom, clean_integer, cn])
        exact ⟨typed_remote _ _ _ _ (clean_integer 0) cmt cnt tr,
          (clean_elements _ (by simp)).2
            (by simp [clean_atom, clean_integer, clean_cons, clean_nil, cmt, cnt, cr])⟩
      · intro ct
        exact absurd ct (not_clean_user a n ps)
    · obtain ⟨r, ⟨k, walked⟩, good, same⟩ := (ih (sizeOf ty) (by simp; omega) ty rfl).1 tt
      refine ⟨.tuple #[.atom "ann_type", a, .list [v, r]],
        ⟨k + 1, fun d enough => ?_⟩, ?_, ?_⟩
      · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [step_ann d _ _ a v ty (by rw [replacer_call, replacer_other _ _ (by simp)]),
          walked d (by omega)]
        rfl
      · intro cm
        have ⟨tr, cr⟩ := good cm
        exact ⟨typed_ann a v r ca cv tr,
          (clean_elements _ (by simp)).2
            (by simp [clean_atom, clean_cons, clean_nil, ca, cv, cr])⟩
      · intro ct
        have parts := (clean_elements _ (by simp)).1 ct
        have inner := (clean_list [v, ty]).1 (parts _ (by simp))
        rw [same (inner _ (by simp))]
    · obtain ⟨rs, ⟨k, walked⟩, good, same⟩ := (ih (sizeOf ps) (by simp; omega) ps rfl).2 tp
      refine ⟨.tuple #[.atom "remote_type", a, .list [mo, n, rs]],
        ⟨k + 1, fun d enough => ?_⟩, ?_, ?_⟩
      · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [step_remote d _ _ a mo n ps (by rw [replacer_call, replacer_other _ _ (by simp)]),
          map_list _ _ _ _ (is_list_types ps tp), walked d (by omega) _ (.inr rfl)]
        rfl
      · intro cm
        have ⟨tr, cr⟩ := good cm
        exact ⟨typed_remote a mo n rs ca cmo cn tr,
          (clean_elements _ (by simp)).2
            (by simp [clean_atom, clean_cons, clean_nil, ca, cmo, cn, cr])⟩
      · intro ct
        have parts := (clean_elements _ (by simp)).1 ct
        have inner := (clean_list [mo, n, ps]).1 (parts _ (by simp))
        rw [same (inner _ (by simp))]
    · refine ⟨t, ⟨1, fun d enough => ?_⟩, fun _ => ⟨h, ct⟩, fun _ => rfl⟩
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      exact step_other d t _ t (by rw [replacer_call, replacer_other _ _ other.user]) other
  · intro h
    rcases types_cases t h with rfl | ⟨x, xs, rfl, tx, txs⟩
    · exact ⟨.nil, ⟨0, fun d _ name _ => lmap_nil d name _⟩, fun _ => ⟨typesd_nil, clean_nil⟩,
        fun _ => rfl⟩
    · obtain ⟨y, ⟨k, wx⟩, gx, sx⟩ := (ih (sizeOf x) (by simp; omega) x rfl).1 tx
      obtain ⟨ys, ⟨k', wxs⟩, gxs, sxs⟩ := (ih (sizeOf xs) (by simp; omega) xs rfl).2 txs
      refine ⟨.cons y ys, ⟨max k k' + 1, fun d enough name named => ?_⟩, ?_, ?_⟩
      · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [lmap_cons, walker_calls name named, wx d (by omega),
          wxs (d + 1) (by omega) name named]
        rfl
      · intro cm
        have ⟨ty, cy⟩ := gx cm
        have ⟨tys, cys⟩ := gxs cm
        exact ⟨typesd_cons y ys ty tys, (clean_cons _ _).2 ⟨cy, cys⟩⟩
      · intro c
        obtain ⟨cx, cxs⟩ := (clean_cons _ _).1 c
        rw [sx cx, sxs cxs]

end Elixir.Ham.UtilsLawsTest
