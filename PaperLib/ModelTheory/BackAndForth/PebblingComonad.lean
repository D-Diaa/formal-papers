module

public import PaperLib.CategoryTheory.Monad.KleisliComonad
public import PaperLib.CategoryTheory.MorphismProperty.FactorizationSystem
public import PaperLib.ModelTheory.BackAndForth.RelationalCategory

import Mathlib.Data.List.OfFn

/-!
# The Pebbling Game Comonad `P_k`

This module constructs the `k`-pebble game comonad `FirstOrder.Language.pebblingComonad` (`P_k`)
on the category `Struc.{max u w} L` of first-order structures over any relational language with
constants `L : Language.{u, v}`, establishes its Kleisli and endofunctor presentations, proves
that `P_k` preserves strong injective homomorphisms and lifts the surjective–strong-injective
proper factorisation system to `(pebblingComonad L k).Coalgebra`, develops the coalgebra forest
partial order `FirstOrder.Language.PebblingCoalgebra.Le` on non-constant elements, and exhibits a
concrete non-vacuity witness on a two-element `Bool`-carried structure with `k = 2` pebbles.

All results are proved under standard Lean axioms.

## Main declarations

- `FirstOrder.Language.PebbleWord`, `FirstOrder.Language.PebbleCarr`,
  `FirstOrder.Language.pebbleCounitFun`, `FirstOrder.Language.pebbleStructure`,
  `FirstOrder.Language.pebbleObj`, `FirstOrder.Language.pebbleCounit`: carrier, counit map,
  relational structure with pebble-overwrite constraints, and bundled object `P_k(A)`.
- `FirstOrder.Language.pebbleWordTake`, `FirstOrder.Language.pebbleCoextList`,
  `FirstOrder.Language.pebbleCoextWord`, `FirstOrder.Language.pebbleCoextFun`,
  `FirstOrder.Language.pebbleCoext`, `FirstOrder.Language.pebblingKleisliComonad`,
  `FirstOrder.Language.pebblingComonad`: coextension operator, Kleisli triple, and
  endofunctor-form comonad `P_k`.
- `FirstOrder.Language.pebblingComonad_preserves_strongInjective`,
  `FirstOrder.Language.isProperFactorizationSystem_pebblingCoalgebra`: preservation of strong
  injective homomorphisms and the lifted proper factorisation system on
  `(pebblingComonad L k).Coalgebra`.
- `FirstOrder.Language.PebblingCoalgebra.IsNonConst`,
  `FirstOrder.Language.PebblingCoalgebra.Le`,
  `FirstOrder.Language.PebblingCoalgebra.le_refl`,
  `FirstOrder.Language.PebblingCoalgebra.le_trans`,
  `FirstOrder.Language.PebblingCoalgebra.le_antisymm`,
  `FirstOrder.Language.PebblingCoalgebra.le_total_of_le`,
  `FirstOrder.Language.PebblingCoalgebra.mem_map_snd_iff_le`,
  `FirstOrder.Language.PebblingCoalgebra.hom_le_of_le`,
  `FirstOrder.Language.PebblingCoalgebra.cofree_le_iff`: the coalgebra prefix order on
  non-constant elements and its compatibility with coalgebra morphisms.
- `FirstOrder.Language.pebblingComonad_bool_witness`: concrete non-vacuity witness on a
  two-element `Bool`-carried relational structure with `k = 2` pebbles.
-/

@[expose] public section

open CategoryTheory

namespace FirstOrder.Language

universe u v w w₁ w₂

/-! ### Private list, homomorphism, and factorisation helpers -/

section PrivateHelpers

private lemma list_take_succ_ne_nil {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_take, List.length_nil] at hlen
  omega

private lemma list_take_succ_getLast {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).getLast (list_take_succ_ne_nil hi) = l[i] := by
  rw [List.getLast_eq_getElem]
  have hlen : (l.take (i + 1)).length = i + 1 := by
    rw [List.length_take]
    omega
  simp [hlen]

private lemma list_take_eq_of_prefix {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂)
    {m : ℕ} (hm : m ≤ l₁.length) : l₂.take m = l₁.take m := by
  obtain ⟨r, rfl⟩ := h
  rw [List.take_append_of_le_length hm]

private lemma list_prefix_of_map_prefix {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {l₁ l₂ : List α} (h : l₁.map f <+: l₂.map f) : l₁ <+: l₂ := by
  obtain ⟨r, hr⟩ := h
  have htake : (l₂.take l₁.length).map f = l₁.map f := by
    rw [List.map_take, ← hr, List.take_left' (by simp)]
  have heq : l₂.take l₁.length = l₁ := List.map_injective_iff.mpr hf htake
  rw [← heq]
  exact List.take_prefix l₁.length l₂

private lemma list_prefix_or_prefix_of_prefixes {α : Type*} {l₁ l₂ l : List α}
    (h₁ : l₁ <+: l) (h₂ : l₂ <+: l) : l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  rcases le_total l₁.length l₂.length with hle | hle
  · left
    have h1 : l₁ = l.take l₁.length := by
      obtain ⟨r, rfl⟩ := h₁
      simp
    have h2 : l₂ = l.take l₂.length := by
      obtain ⟨r, rfl⟩ := h₂
      simp
    rw [h1, h2]
    have htake : l.take l₁.length = (l.take l₂.length).take l₁.length := by
      rw [List.take_take, Nat.min_eq_left hle]
    rw [htake]
    exact List.take_prefix _ _
  · right
    have h1 : l₁ = l.take l₁.length := by
      obtain ⟨r, rfl⟩ := h₁
      simp
    have h2 : l₂ = l.take l₂.length := by
      obtain ⟨r, rfl⟩ := h₂
      simp
    rw [h1, h2]
    have htake : l.take l₂.length = (l.take l₁.length).take l₂.length := by
      rw [List.take_take, Nat.min_eq_left hle]
    rw [htake]
    exact List.take_prefix _ _

private lemma list_eq_of_prefix_of_length_eq {α : Type*} {l₁ l₂ : List α}
    (h : l₁ <+: l₂) (hlen : l₁.length = l₂.length) : l₁ = l₂ := by
  obtain ⟨r, rfl⟩ := h
  have hr : r = [] := by
    rw [List.length_append] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  simp [hr]

private lemma hom_const {L : Language.{u, v}} {A B : Struc.{w} L} (f : A ⟶ B) (c : L.Constants) :
    f (Structure.funMap (L := L) c Fin.elim0) = Structure.funMap (L := L) c Fin.elim0 := by
  have h := (Struc.toHom f).map_fun c Fin.elim0
  have hz : (f ∘ Fin.elim0 : Fin 0 → B) = Fin.elim0 := funext fun i ↦ i.elim0
  rwa [hz] at h

private lemma forall_fst_ne_iff_not_mem_map_fst {α β : Type*} (l : List (α × β)) (a : α) :
    (∀ x ∈ l, x.1 ≠ a) ↔ a ∉ l.map Prod.fst := by
  constructor
  · intro h hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, rfl⟩
    exact h x hx rfl
  · intro h x hx hxa
    exact h (List.mem_map.mpr ⟨x, hx, hxa⟩)

private lemma pebble_no_overwrite_iff_of_map_fst_eq {k : ℕ} {α β : Type*}
    {l₁ l₂ : List (Fin k × α)} {l₁' l₂' : List (Fin k × β)}
    (hne : l₁ ≠ []) (hne' : l₁' ≠ [])
    (h₁ : l₁'.map Prod.fst = l₁.map Prod.fst) (h₂ : l₂'.map Prod.fst = l₂.map Prod.fst) :
    (∀ x ∈ l₂'.drop l₁'.length, x.1 ≠ (l₁'.getLast hne').1) ↔
      (∀ x ∈ l₂.drop l₁.length, x.1 ≠ (l₁.getLast hne).1) := by
  have hlen : l₁'.length = l₁.length := by
    simpa only [List.length_map] using congrArg List.length h₁
  have hlast : (l₁'.getLast hne').1 = (l₁.getLast hne).1 := by
    have hne_map : l₁.map Prod.fst ≠ [] := mt List.map_eq_nil_iff.mp hne
    have hne_map' : l₁'.map Prod.fst ≠ [] := mt List.map_eq_nil_iff.mp hne'
    calc
      (l₁'.getLast hne').1 = (l₁'.map Prod.fst).getLast hne_map' := (List.getLast_map hne_map').symm
      _ = (l₁.map Prod.fst).getLast hne_map := by simp only [h₁]
      _ = (l₁.getLast hne).1 := List.getLast_map hne_map
  have hdrop : (l₂'.drop l₁'.length).map Prod.fst = (l₂.drop l₁.length).map Prod.fst := by
    rw [List.map_drop, List.map_drop, hlen, h₂]
  rw [forall_fst_ne_iff_not_mem_map_fst, forall_fst_ne_iff_not_mem_map_fst, hdrop, hlast]

private theorem isProperFactorizationSystem_struc_aux (L : Language.{u, v}) :
    PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization
      (surjectiveHom.{u, v, w} L) (strongInjectiveHom.{u, v, w} L) := by
  have : (surjectiveHom.{u, v, w} L).IsStableUnderComposition :=
    { comp_mem := fun _ _ hf hg ↦ surjectiveHom_comp hf hg }
  have : (strongInjectiveHom.{u, v, w} L).IsStableUnderComposition :=
    { comp_mem := fun _ _ hf hg ↦ strongInjectiveHom_comp hf hg }
  have : MorphismProperty.HasFactorization
      (surjectiveHom.{u, v, w} L) (strongInjectiveHom.{u, v, w} L) :=
    { nonempty_mapFactorizationData := fun {A B} f ↦
        ⟨{ Z := imageStruc f
           i := imageFactorE f
           p := imageFactorM f
           fac := imageFactorE_comp_imageFactorM f
           hi := surjectiveHom_imageFactorE f
           hp := strongInjectiveHom_imageFactorM f }⟩ }
  rw [PaperLib.CategoryTheory.MorphismProperty.isProperFactorization_iff]
  refine ⟨MorphismProperty.IsOrthogonalFactorization.of_isomorphisms_le
      (surjectiveHom.{u, v, w} L) (strongInjectiveHom.{u, v, w} L)
      (fun _ _ f hf ↦ by have : IsIso f := hf; exact surjectiveHom_of_isIso f)
      (fun _ _ f hf ↦ by have : IsIso f := hf; exact strongInjectiveHom_of_isIso f)
      (fun i p hi hp ↦ (hasUniqueLiftingProperty_iff i p).mpr
        (fun {u v} hsq ↦ existsUnique_lift_surjective_strongInjective hi hp u v hsq)),
    fun _ _ _ he ↦ epi_of_surjectiveHom he,
    fun _ _ _ hm ↦ mono_of_strongInjectiveHom hm⟩

end PrivateHelpers

/-! ### Carrier, counit, structure, and coextension of `P_k` -/

section PebbleComonad

/-- Nonempty lists of `(pebble_index, element)` moves in a `k`-pebble game over `A`. -/
abbrev PebbleWord (k : ℕ) (A : Type w) : Type w :=
  { l : List (Fin k × A) // l ≠ [] }

/-- Carrier of the `k`-pebble game comonad applied to a structure with carrier `A`: nonempty
pebble play histories disjoint-union the constant symbols `L.Constants`. -/
abbrev PebbleCarr (L : Language.{u, v}) (k : ℕ) (A : Type w) : Type (max u w) :=
  { l : List (Fin k × A) // l ≠ [] } ⊕ L.Constants

/-- Unfolding identity for `PebbleCarr`. -/
theorem pebbleCarr_def (L : Language.{u, v}) (k : ℕ) (A : Type w) :
    PebbleCarr L k A = ({ l : List (Fin k × A) // l ≠ [] } ⊕ L.Constants) :=
  rfl

/-- Underlying counit map `P_k(A) → A`, sending each constant symbol `c` to its interpretation
`c^A` and each nonempty pebble play `⟨l, hne⟩` to the element of its final move. -/
def pebbleCounitFun {L : Language.{u, v}} {k : ℕ} {A : Type w} [L.Structure A] :
    PebbleCarr L k A → A
  | Sum.inl w => (w.1.getLast w.2).2
  | Sum.inr c => Structure.funMap (L := L) c Fin.elim0

/-- Explicit formula for `pebbleCounitFun`. -/
theorem pebbleCounitFun_def {L : Language.{u, v}} {k : ℕ} {A : Type w} [L.Structure A] :
    pebbleCounitFun (L := L) (k := k) (A := A) = fun x ↦
      match x with
      | Sum.inl w => (w.1.getLast w.2).2
      | Sum.inr c => Structure.funMap (L := L) c Fin.elim0 :=
  rfl

/-- Evaluation of `pebbleCounitFun` on a nonempty pebble play. -/
@[simp] theorem pebbleCounitFun_inl {L : Language.{u, v}} {k : ℕ} {A : Type w} [L.Structure A]
    (w : PebbleWord k A) :
    pebbleCounitFun (L := L) (k := k) (Sum.inl w) = (w.1.getLast w.2).2 :=
  rfl

/-- Evaluation of `pebbleCounitFun` on a constant symbol. -/
@[simp] theorem pebbleCounitFun_inr {L : Language.{u, v}} {k : ℕ} {A : Type w} [L.Structure A]
    (c : L.Constants) :
    pebbleCounitFun (L := L) (k := k) (A := A) (Sum.inr c) =
      Structure.funMap (L := L) c Fin.elim0 :=
  rfl

/-- The `L`-structure on `PebbleCarr L k A` for a relational language with constants `L`:
constants are interpreted as `Sum.inr c`, and an `n`-ary relation `R` holds on `s` iff
(a) non-constant entries of `s` are pairwise comparable in the prefix order,
(b) whenever `w₁` is a prefix of `w₂` among entries of `s`, the final pebble index of `w₁` does
not reappear in the suffix of `w₁` inside `w₂`, and
(c) `R` holds in `A` on the counit image `pebbleCounitFun ∘ s`. -/
@[instance_reducible]
def pebbleStructure (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Type w) [L.Structure A] : L.Structure (PebbleCarr L k A) where
  funMap {n} f _ :=
    match n, f with
    | 0, c => Sum.inr c
    | _ + 1, f => (IsRelationalWithConstants.isEmpty_functions_succ _).elim f
  RelMap {n} R s :=
    (∀ i j : Fin n, ∀ w₁ w₂ : PebbleWord k A,
      s i = Sum.inl w₁ → s j = Sum.inl w₂ → w₁.1 <+: w₂.1 ∨ w₂.1 <+: w₁.1) ∧
    (∀ i j : Fin n, ∀ w₁ w₂ : PebbleWord k A,
      s i = Sum.inl w₁ → s j = Sum.inl w₂ → w₁.1 <+: w₂.1 →
        ∀ x ∈ w₂.1.drop w₁.1.length, x.1 ≠ (w₁.1.getLast w₁.2).1) ∧
    Structure.RelMap R (fun i ↦ pebbleCounitFun (s i))

/-- Constant interpretation in `pebbleStructure`. -/
@[simp] theorem pebbleStructure_funMap_zero (L : Language.{u, v}) [L.IsRelationalWithConstants]
    (k : ℕ) (A : Type w) [L.Structure A] (c : L.Constants) (x : Fin 0 → PebbleCarr L k A) :
    @Structure.funMap L (PebbleCarr L k A) (pebbleStructure L k A) 0 c x = Sum.inr c :=
  rfl

/-- Relation interpretation in `pebbleStructure`. -/
@[simp] theorem pebbleStructure_relMap (L : Language.{u, v}) [L.IsRelationalWithConstants]
    (k : ℕ) (A : Type w) [L.Structure A] {n : ℕ} (R : L.Relations n)
    (s : Fin n → PebbleCarr L k A) :
    @Structure.RelMap L (PebbleCarr L k A) (pebbleStructure L k A) n R s ↔
      (∀ i j : Fin n, ∀ w₁ w₂ : PebbleWord k A,
        s i = Sum.inl w₁ → s j = Sum.inl w₂ → w₁.1 <+: w₂.1 ∨ w₂.1 <+: w₁.1) ∧
      (∀ i j : Fin n, ∀ w₁ w₂ : PebbleWord k A,
        s i = Sum.inl w₁ → s j = Sum.inl w₂ → w₁.1 <+: w₂.1 →
          ∀ x ∈ w₂.1.drop w₁.1.length, x.1 ≠ (w₁.1.getLast w₁.2).1) ∧
      Structure.RelMap R (fun i ↦ pebbleCounitFun (s i)) :=
  Iff.rfl

/-- Bundled `L`-structure `P_k(A)` in `Struc.{max u w} L`. -/
def pebbleObj (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) : Struc.{max u w} L :=
  { carrier := PebbleCarr L k A.carrier, str := pebbleStructure L k A.carrier }

/-- Underlying carrier of `pebbleObj L k A`. -/
theorem pebbleObj_carrier (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) :
    (pebbleObj L k A).carrier = PebbleCarr L k A.carrier :=
  rfl

/-- Constant interpretation in `pebbleObj L k A`. -/
@[simp] theorem pebbleObj_funMap_zero (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) (c : L.Constants) (x : Fin 0 → pebbleObj L k A) :
    Structure.funMap (L := L) (M := pebbleObj L k A) c x =
      (Sum.inr c : PebbleCarr L k A.carrier) :=
  rfl

/-- Relation interpretation in `pebbleObj L k A`. -/
@[simp] theorem pebbleObj_relMap (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) {n : ℕ} (R : L.Relations n) (s : Fin n → pebbleObj L k A) :
    Structure.RelMap (L := L) (M := pebbleObj L k A) R s ↔
      (∀ i j : Fin n, ∀ w₁ w₂ : PebbleWord k A.carrier,
        s i = Sum.inl w₁ → s j = Sum.inl w₂ → w₁.1 <+: w₂.1 ∨ w₂.1 <+: w₁.1) ∧
      (∀ i j : Fin n, ∀ w₁ w₂ : PebbleWord k A.carrier,
        s i = Sum.inl w₁ → s j = Sum.inl w₂ → w₁.1 <+: w₂.1 →
          ∀ x ∈ w₂.1.drop w₁.1.length, x.1 ≠ (w₁.1.getLast w₁.2).1) ∧
      Structure.RelMap R (fun i ↦ pebbleCounitFun (s i)) :=
  Iff.rfl

/-- The counit morphism `ε_A : pebbleObj L k A ⟶ A` in `Struc.{max u w} L`. -/
def pebbleCounit (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) : pebbleObj L k A ⟶ A :=
  Struc.ofHom
    { toFun := pebbleCounitFun
      map_fun' := fun {n} f x ↦ by
        match n, f with
        | 0, c =>
          change Structure.funMap (L := L) c Fin.elim0 =
            Structure.funMap (L := L) c (pebbleCounitFun ∘ x)
          congr 1
          funext i
          exact i.elim0
        | _ + 1, f => exact (IsRelationalWithConstants.isEmpty_functions_succ _).elim f
      map_rel' := fun _ _ hs ↦ hs.2.2 }

/-- Evaluation of `pebbleCounit L k A`. -/
@[simp] theorem pebbleCounit_apply (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) (x : pebbleObj L k A) :
    pebbleCounit L k A x = pebbleCounitFun x :=
  rfl

/-- The `(i + 1)`-element nonempty prefix of a pebble play `w` for `i < w.1.length`. -/
def pebbleWordTake {k : ℕ} {A : Type w} (w : PebbleWord k A) {i : ℕ}
    (hi : i < w.1.length) : PebbleWord k A :=
  ⟨w.1.take (i + 1), by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_take, List.length_nil] at hlen
    omega⟩

/-- Underlying list of `pebbleWordTake w hi`. -/
@[simp] theorem pebbleWordTake_val {k : ℕ} {A : Type w} (w : PebbleWord k A) {i : ℕ}
    (hi : i < w.1.length) :
    (pebbleWordTake w hi).1 = w.1.take (i + 1) :=
  rfl

/-- Coextension word built from a function `f : PebbleCarr L k A → B` on a nonempty pebble play
`w`, preserving pebble indices and replacing each entry by `f` evaluated on the corresponding
nonempty prefix. -/
def pebbleCoextList {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) (w : PebbleWord k A) : List (Fin k × B) :=
  List.ofFn (fun i : Fin w.1.length ↦ ((w.1[i]).1, f (Sum.inl (pebbleWordTake w i.2))))

/-- Explicit formula for `pebbleCoextList`. -/
theorem pebbleCoextList_def {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) :
    pebbleCoextList f = fun w : PebbleWord k A ↦
      List.ofFn (fun i : Fin w.1.length ↦ ((w.1[i]).1, f (Sum.inl (pebbleWordTake w i.2)))) :=
  rfl

/-- Length of `pebbleCoextList f w` equals `w.1.length`. -/
@[simp] theorem pebbleCoextList_length {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) (w : PebbleWord k A) :
    (pebbleCoextList f w).length = w.1.length := by
  simp [pebbleCoextList]

/-- Entry at index `i` of `pebbleCoextList f w`. -/
@[simp] theorem pebbleCoextList_getElem {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) (w : PebbleWord k A) (i : ℕ)
    (hi : i < (pebbleCoextList f w).length) :
    (pebbleCoextList f w)[i] =
      ((w.1[i]'(by simpa using hi)).1,
        f (Sum.inl (pebbleWordTake w (i := i) (by simpa using hi)))) := by
  simp [pebbleCoextList]

/-- `pebbleCoextList f w` is nonempty. -/
theorem pebbleCoextList_ne_nil {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) (w : PebbleWord k A) :
    pebbleCoextList f w ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [pebbleCoextList_length] at hlen
  exact w.2 (List.eq_nil_of_length_eq_zero hlen)

/-- `pebbleCoextList f w` preserves the sequence of pebble indices verbatim. -/
@[simp] theorem pebbleCoextList_map_fst {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) (w : PebbleWord k A) :
    (pebbleCoextList f w).map Prod.fst = w.1.map Prod.fst := by
  apply List.ext_getElem
  · simp [pebbleCoextList]
  · intro i hi₁ hi₂
    simp [pebbleCoextList]

private lemma pebbleCoextList_getLast_snd {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) (w : PebbleWord k A) :
    ((pebbleCoextList f w).getLast (pebbleCoextList_ne_nil f w)).2 = f (Sum.inl w) := by
  rw [List.getLast_eq_getElem]
  have hpos : 0 < w.1.length := List.length_pos_of_ne_nil w.2
  simp only [pebbleCoextList, List.getElem_ofFn, List.length_ofFn]
  congr 1
  apply congrArg Sum.inl
  apply Subtype.ext
  dsimp only [pebbleWordTake]
  have hsub : w.1.length - 1 + 1 = w.1.length := Nat.sub_add_cancel hpos
  rw [hsub, List.take_length]

private lemma pebbleCoextList_take {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) (w : PebbleWord k A) {i : ℕ} (hi : i < w.1.length) :
    (pebbleCoextList f w).take (i + 1) = pebbleCoextList f (pebbleWordTake w hi) := by
  apply List.ext_getElem
  · simp [pebbleCoextList, pebbleWordTake, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
  · intro j hj₁ hj₂
    have hj : j < i + 1 := by
      have : j < min (i + 1) w.1.length := by simpa [pebbleCoextList] using hj₁
      omega
    simp only [pebbleCoextList, List.getElem_take, List.getElem_ofFn]
    refine Prod.ext (by simp [pebbleWordTake]) ?_
    apply congrArg f
    apply congrArg Sum.inl
    apply Subtype.ext
    dsimp only [pebbleWordTake]
    rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hj)]

private lemma pebbleCoextList_prefix {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) {w₁ w₂ : PebbleWord k A} (h : w₁.1 <+: w₂.1) :
    pebbleCoextList f w₁ <+: pebbleCoextList f w₂ := by
  have hpos : 0 < w₁.1.length := List.length_pos_of_ne_nil w₁.2
  have hle : w₁.1.length ≤ w₂.1.length := h.length_le
  have hlt : w₁.1.length - 1 < w₂.1.length := by omega
  have heq : pebbleCoextList f w₁ = (pebbleCoextList f w₂).take w₁.1.length := by
    have hsub : w₁.1.length - 1 + 1 = w₁.1.length := Nat.sub_add_cancel hpos
    rw [← hsub, pebbleCoextList_take f w₂ hlt]
    congr 1
    apply Subtype.ext
    dsimp only [pebbleWordTake]
    rw [hsub, list_take_eq_of_prefix h (le_refl _), List.take_length]
  rw [heq]
  exact List.take_prefix _ _

/-- Bundled coextension word `pebbleCoextWord f w : PebbleWord k B`. -/
def pebbleCoextWord {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) (w : PebbleWord k A) : PebbleWord k B :=
  ⟨pebbleCoextList f w, pebbleCoextList_ne_nil f w⟩

/-- Underlying list of `pebbleCoextWord f w`. -/
@[simp] theorem pebbleCoextWord_val {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) (w : PebbleWord k A) :
    (pebbleCoextWord f w).1 = pebbleCoextList f w :=
  rfl

/-- Underlying coextension function `f* : PebbleCarr L k A → PebbleCarr L k B`. -/
def pebbleCoextFun {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) : PebbleCarr L k A → PebbleCarr L k B
  | Sum.inl w => Sum.inl (pebbleCoextWord f w)
  | Sum.inr c => Sum.inr c

/-- Explicit formula for `pebbleCoextFun`. -/
theorem pebbleCoextFun_def {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) :
    pebbleCoextFun f = fun x ↦
      match x with
      | Sum.inl w => Sum.inl (pebbleCoextWord f w)
      | Sum.inr c => Sum.inr c :=
  rfl

/-- Evaluation of `pebbleCoextFun f` on a constant symbol. -/
@[simp] theorem pebbleCoextFun_inr {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) (c : L.Constants) :
    pebbleCoextFun f (Sum.inr c) = Sum.inr c :=
  rfl

/-- Evaluation of `pebbleCoextFun f` on a nonempty pebble play. -/
@[simp] theorem pebbleCoextFun_inl {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : PebbleCarr L k A → B) (w : PebbleWord k A) :
    pebbleCoextFun f (Sum.inl w) = Sum.inl (pebbleCoextWord f w) :=
  rfl

/-- Postcomposing `pebbleCoextFun h` with `pebbleCounitFun` recovers `h` for any `L`-homomorphism
`h : pebbleObj L k A ⟶ B`. -/
theorem pebbleCounitFun_pebbleCoextFun {L : Language.{u, v}} [L.IsRelationalWithConstants] {k : ℕ}
    {A B : Struc.{max u w} L} (h : pebbleObj L k A ⟶ B) (x : PebbleCarr L k A.carrier) :
    pebbleCounitFun (pebbleCoextFun (fun y : PebbleCarr L k A.carrier ↦ h y) x) = h x := by
  cases x with
  | inl w => exact pebbleCoextList_getLast_snd (fun y : PebbleCarr L k A.carrier ↦ h y) w
  | inr c => exact (hom_const h c).symm

/-- Coextension morphism `pebbleCoext L k h : pebbleObj L k A ⟶ pebbleObj L k B` induced by a
co-Kleisli morphism `h : pebbleObj L k A ⟶ B`. -/
def pebbleCoext (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    {A B : Struc.{max u w} L} (h : pebbleObj L k A ⟶ B) :
    pebbleObj L k A ⟶ pebbleObj L k B :=
  let hf : PebbleCarr L k A.carrier → B.carrier := fun y ↦ h y
  Struc.ofHom
    { toFun := pebbleCoextFun hf
      map_fun' := fun {n} F _ ↦ by
        match n, F with
        | 0, _ => rfl
        | _ + 1, F => exact (IsRelationalWithConstants.isEmpty_functions_succ _).elim F
      map_rel' := fun {n} R s hs ↦ by
        rcases hs with ⟨ha, hb, hc⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i j u₁ u₂ hu₁ hu₂
          change pebbleCoextFun hf (s i) = Sum.inl u₁ at hu₁
          change pebbleCoextFun hf (s j) = Sum.inl u₂ at hu₂
          cases hsi : s i with
          | inr c =>
            rw [hsi, pebbleCoextFun_inr] at hu₁
            cases hu₁
          | inl w₁ =>
            cases hsj : s j with
            | inr c =>
              rw [hsj, pebbleCoextFun_inr] at hu₂
              cases hu₂
            | inl w₂ =>
              rw [hsi, pebbleCoextFun_inl] at hu₁
              rw [hsj, pebbleCoextFun_inl] at hu₂
              have h1 := Sum.inl.inj hu₁
              have h2 := Sum.inl.inj hu₂
              subst h1
              subst h2
              rcases ha i j w₁ w₂ hsi hsj with hpre | hpre
              · exact Or.inl (pebbleCoextList_prefix hf hpre)
              · exact Or.inr (pebbleCoextList_prefix hf hpre)
        · intro i j u₁ u₂ hu₁ hu₂ hpre'
          change pebbleCoextFun hf (s i) = Sum.inl u₁ at hu₁
          change pebbleCoextFun hf (s j) = Sum.inl u₂ at hu₂
          cases hsi : s i with
          | inr c =>
            rw [hsi, pebbleCoextFun_inr] at hu₁
            cases hu₁
          | inl w₁ =>
            cases hsj : s j with
            | inr c =>
              rw [hsj, pebbleCoextFun_inr] at hu₂
              cases hu₂
            | inl w₂ =>
              rw [hsi, pebbleCoextFun_inl] at hu₁
              rw [hsj, pebbleCoextFun_inl] at hu₂
              have h1 := Sum.inl.inj hu₁
              have h2 := Sum.inl.inj hu₂
              subst h1
              subst h2
              have hpre : w₁.1 <+: w₂.1 := by
                rcases ha i j w₁ w₂ hsi hsj with h12 | h21
                · exact h12
                · have hlen₁ : w₁.1.length ≤ w₂.1.length := by
                    simpa [pebbleCoextWord_val, pebbleCoextList_length] using hpre'.length_le
                  have hlen₂ : w₂.1.length ≤ w₁.1.length := h21.length_le
                  have heq := list_eq_of_prefix_of_length_eq h21 (_root_.le_antisymm hlen₂ hlen₁)
                  rw [heq]
              exact (pebble_no_overwrite_iff_of_map_fst_eq w₁.2 (pebbleCoextList_ne_nil hf w₁)
                (pebbleCoextList_map_fst hf w₁) (pebbleCoextList_map_fst hf w₂)).mpr
                (hb i j w₁ w₂ hsi hsj hpre)
        · convert (Struc.toHom h).map_rel R s ⟨ha, hb, hc⟩ using 1
          funext i
          exact pebbleCounitFun_pebbleCoextFun h (s i) }

/-- Evaluation of `pebbleCoext L k h`. -/
@[simp] theorem pebbleCoext_apply (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    {A B : Struc.{max u w} L} (h : pebbleObj L k A ⟶ B) (x : PebbleCarr L k A.carrier) :
    pebbleCoext L k h x = pebbleCoextFun (fun y : PebbleCarr L k A.carrier ↦ h y) x :=
  rfl

/-- The `k`-pebble game comonad in Kleisli (coextension) form on `Struc.{max u w} L`. -/
def pebblingKleisliComonad (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ) :
    KleisliComonad (Struc.{max u w} L) where
  obj := pebbleObj L k
  counit := pebbleCounit L k
  coext := pebbleCoext L k
  coext_counit A := by
    apply Struc.hom_ext
    intro x
    cases x with
    | inr c => rfl
    | inl w =>
      apply congrArg Sum.inl
      apply Subtype.ext
      apply List.ext_getElem
      · exact pebbleCoextList_length (fun y : PebbleCarr L k A.carrier ↦ pebbleCounit L k A y) w
      · intro i hi₁ hi₂
        change (pebbleCoextList (fun y : PebbleCarr L k A.carrier ↦ pebbleCounit L k A y) w)[i] =
          w.1[i]
        simp only [pebbleCoextList, List.getElem_ofFn, pebbleWordTake]
        change ((w.1[i]).1, ((w.1.take (i + 1)).getLast (list_take_succ_ne_nil hi₂)).2) = w.1[i]
        refine Prod.ext rfl ?_
        dsimp only
        exact congrArg Prod.snd (list_take_succ_getLast hi₂)
  coext_comp_counit {A B} f := by
    apply Struc.hom_ext
    intro x
    exact pebbleCounitFun_pebbleCoextFun f x
  coext_comp {A B D} f g := by
    apply Struc.hom_ext
    intro x
    cases x with
    | inr c => rfl
    | inl w =>
      let hf : PebbleCarr L k A.carrier → B.carrier := fun y ↦ f y
      let hg : PebbleCarr L k B.carrier → D.carrier := fun y ↦ g y
      let hfg : PebbleCarr L k A.carrier → D.carrier := fun y ↦ (pebbleCoext L k f ≫ g) y
      apply congrArg Sum.inl
      apply Subtype.ext
      apply List.ext_getElem
      · change (pebbleCoextList hfg w).length = (pebbleCoextList hg (pebbleCoextWord hf w)).length
        simp only [pebbleCoextList_length, pebbleCoextWord_val]
      · intro i hi₁ hi₂
        have hi : i < w.1.length := by
          simpa [pebbleCoextWord, pebbleCoextList] using hi₁
        change (pebbleCoextList hfg w)[i] = (pebbleCoextList hg (pebbleCoextWord hf w))[i]
        simp only [pebbleCoextList, List.getElem_ofFn]
        refine Prod.ext (by simp [pebbleCoextWord, pebbleCoextList]) ?_
        change g (pebbleCoext L k f (Sum.inl (pebbleWordTake w hi))) =
          g (Sum.inl (pebbleWordTake (pebbleCoextWord hf w) _))
        apply congrArg (fun z ↦ g z)
        apply congrArg Sum.inl
        apply Subtype.ext
        exact (pebbleCoextList_take hf w hi).symm

/-- Object action of `pebblingKleisliComonad L k`. -/
@[simp] theorem pebblingKleisliComonad_obj (L : Language.{u, v}) [L.IsRelationalWithConstants]
    (k : ℕ) (A : Struc.{max u w} L) :
    (pebblingKleisliComonad.{u, v, w} L k).obj A = pebbleObj L k A :=
  rfl

/-- Counit component of `pebblingKleisliComonad L k`. -/
@[simp] theorem pebblingKleisliComonad_counit (L : Language.{u, v}) [L.IsRelationalWithConstants]
    (k : ℕ) (A : Struc.{max u w} L) :
    (pebblingKleisliComonad.{u, v, w} L k).counit A = pebbleCounit L k A :=
  rfl

/-- Coextension operator of `pebblingKleisliComonad L k`. -/
@[simp] theorem pebblingKleisliComonad_coext (L : Language.{u, v}) [L.IsRelationalWithConstants]
    (k : ℕ) {A B : Struc.{max u w} L} (f : pebbleObj L k A ⟶ B) :
    (pebblingKleisliComonad.{u, v, w} L k).coext f = pebbleCoext L k f :=
  rfl

/-- The `k`-pebble game comonad `P_k` on `Struc.{max u w} L`. -/
def pebblingComonad (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ) :
    Comonad (Struc.{max u w} L) :=
  (pebblingKleisliComonad.{u, v, w} L k).toComonad

/-- Unfolding identity for `pebblingComonad`. -/
theorem pebblingComonad_def (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ) :
    pebblingComonad.{u, v, w} L k = (pebblingKleisliComonad.{u, v, w} L k).toComonad :=
  rfl

/-- Object action of `pebblingComonad L k`. -/
@[simp] theorem pebblingComonad_obj (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) :
    (pebblingComonad L k).obj A = pebbleObj L k A :=
  rfl

/-- Counit component of `pebblingComonad L k`. -/
@[simp] theorem pebblingComonad_ε (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) :
    (pebblingComonad L k).ε.app A = pebbleCounit L k A :=
  rfl

/-- Counit evaluation of `pebblingComonad L k` on a nonempty pebble play. -/
theorem pebblingComonad_ε_inl (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) (w : PebbleWord k A.carrier) :
    (pebblingComonad L k).ε.app A (Sum.inl w) = (w.1.getLast w.2).2 :=
  rfl

/-- Counit evaluation of `pebblingComonad L k` on a constant symbol. -/
theorem pebblingComonad_ε_inr (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) (c : L.Constants) :
    (pebblingComonad L k).ε.app A (Sum.inr c) = Structure.funMap (L := L) c Fin.elim0 :=
  rfl

/-- Morphism action of `pebblingComonad L k` on a constant symbol. -/
theorem pebblingComonad_map_inr (L : Language.{u, v}) [L.IsRelationalWithConstants]
    (k : ℕ) {A B : Struc.{max u w} L} (f : A ⟶ B) (c : L.Constants) :
    (pebblingComonad L k).map f (Sum.inr c) = Sum.inr c :=
  rfl

/-- Morphism action of `pebblingComonad L k` on a nonempty pebble play maps the element
components entrywise by `f` while preserving all pebble indices. -/
theorem pebblingComonad_map_inl (L : Language.{u, v}) [L.IsRelationalWithConstants]
    (k : ℕ) {A B : Struc.{max u w} L} (f : A ⟶ B) (w : PebbleWord k A.carrier) :
    (pebblingComonad L k).map f (Sum.inl w) =
      Sum.inl ⟨w.1.map (fun p ↦ (p.1, f p.2)), mt List.map_eq_nil_iff.mp w.2⟩ := by
  change pebbleCoext L k (pebbleCounit L k A ≫ f) (Sum.inl w) = _
  apply congrArg Sum.inl
  apply Subtype.ext
  apply List.ext_getElem
  · simp [pebbleCoextWord, pebbleCoextList]
  · intro i hi₁ hi₂
    have hi : i < w.1.length := by simpa using hi₂
    change (pebbleCoextList (fun y : PebbleCarr L k A.carrier ↦ (pebbleCounit L k A ≫ f) y) w)[i] =
      (w.1.map (fun p ↦ (p.1, f p.2)))[i]
    simp only [pebbleCoextList, pebbleWordTake, List.getElem_ofFn, List.getElem_map]
    exact Prod.ext rfl (congrArg f (congrArg Prod.snd (list_take_succ_getLast hi)))

/-- Comultiplication component of `pebblingComonad L k`. -/
@[simp] theorem pebblingComonad_δ (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) :
    (pebblingComonad L k).δ.app A = pebbleCoext L k (𝟙 (pebbleObj L k A)) :=
  rfl

/-- Comultiplication evaluation of `pebblingComonad L k` on a constant symbol. -/
theorem pebblingComonad_δ_inr (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) (c : L.Constants) :
    (pebblingComonad L k).δ.app A (Sum.inr c) = Sum.inr c :=
  rfl

/-- Comultiplication evaluation of `pebblingComonad L k` on a nonempty pebble play. -/
theorem pebblingComonad_δ_inl (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) (w : PebbleWord k A.carrier) :
    (pebblingComonad L k).δ.app A (Sum.inl w) =
      Sum.inl (pebbleCoextWord (fun y : PebbleCarr L k A.carrier ↦ (𝟙 (pebbleObj L k A)) y) w) :=
  rfl

/-! ### Strong injective preservation and lifted proper factorisation system -/

/-- The `k`-pebble game comonad `pebblingComonad L k` preserves strong injective homomorphisms. -/
theorem pebblingComonad_preserves_strongInjective (L : Language.{u, v})
    [L.IsRelationalWithConstants] (k : ℕ) {A B : Struc.{max u w} L} {m : A ⟶ B}
    (hm : strongInjectiveHom L m) :
    strongInjectiveHom L ((pebblingComonad L k).map m) := by
  have hg_inj : Function.Injective (fun p : Fin k × A.carrier ↦ (p.1, m p.2)) := by
    intro p₁ p₂ hp
    dsimp only at hp
    exact Prod.ext (Prod.mk.inj hp).1 (hm.1 (Prod.mk.inj hp).2)
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ h
    cases x₁ with
    | inr c₁ =>
      cases x₂ with
      | inr c₂ =>
        simp only [pebblingComonad_map_inr] at h
        exact congrArg Sum.inr (Sum.inr.inj h)
      | inl w₂ =>
        simp only [pebblingComonad_map_inr, pebblingComonad_map_inl, reduceCtorEq] at h
    | inl w₁ =>
      cases x₂ with
      | inr c₂ =>
        simp only [pebblingComonad_map_inl, pebblingComonad_map_inr, reduceCtorEq] at h
      | inl w₂ =>
        simp only [pebblingComonad_map_inl] at h
        have hl := congrArg Subtype.val (Sum.inl.inj h)
        exact congrArg Sum.inl (Subtype.ext (List.map_injective_iff.mpr hg_inj hl))
  · intro n R s hs
    rcases hs with ⟨ha', hb', hc'⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j w₁ w₂ hsi hsj
      have hsi' : ((pebblingComonad L k).map m ∘ s) i =
          Sum.inl ⟨w₁.1.map (fun p ↦ (p.1, m p.2)), mt List.map_eq_nil_iff.mp w₁.2⟩ := by
        simp only [Function.comp_apply, hsi, pebblingComonad_map_inl]
        rfl
      have hsj' : ((pebblingComonad L k).map m ∘ s) j =
          Sum.inl ⟨w₂.1.map (fun p ↦ (p.1, m p.2)), mt List.map_eq_nil_iff.mp w₂.2⟩ := by
        simp only [Function.comp_apply, hsj, pebblingComonad_map_inl]
        rfl
      rcases ha' i j _ _ hsi' hsj' with hpre | hpre
      · exact Or.inl (list_prefix_of_map_prefix hg_inj hpre)
      · exact Or.inr (list_prefix_of_map_prefix hg_inj hpre)
    · intro i j w₁ w₂ hsi hsj hpre
      let g : Fin k × A.carrier → Fin k × B.carrier := fun p ↦ (p.1, m p.2)
      let u₁ : PebbleWord k B.carrier := ⟨w₁.1.map g, mt List.map_eq_nil_iff.mp w₁.2⟩
      let u₂ : PebbleWord k B.carrier := ⟨w₂.1.map g, mt List.map_eq_nil_iff.mp w₂.2⟩
      have hsi' : ((pebblingComonad L k).map m ∘ s) i = Sum.inl u₁ := by
        simp only [Function.comp_apply, hsi, pebblingComonad_map_inl, u₁, g]
        rfl
      have hsj' : ((pebblingComonad L k).map m ∘ s) j = Sum.inl u₂ := by
        simp only [Function.comp_apply, hsj, pebblingComonad_map_inl, u₂, g]
        rfl
      have hpre' : u₁.1 <+: u₂.1 := hpre.map g
      have hmap₁ : u₁.1.map Prod.fst = w₁.1.map Prod.fst := by
        simp only [u₁, List.map_map, Function.comp_def, g]
      have hmap₂ : u₂.1.map Prod.fst = w₂.1.map Prod.fst := by
        simp only [u₂, List.map_map, Function.comp_def, g]
      exact (pebble_no_overwrite_iff_of_map_fst_eq w₁.2 u₁.2 hmap₁ hmap₂).mp
        (hb' i j u₁ u₂ hsi' hsj' hpre')
    · apply hm.2 R (fun i ↦ pebbleCounitFun (s i))
      have hcomp : m ∘ (fun i ↦ pebbleCounitFun (s i)) =
          fun i ↦ pebbleCounitFun (((pebblingComonad L k).map m ∘ s) i) := by
        funext i
        have hnat := ConcreteCategory.congr_hom ((pebblingComonad L k).ε.naturality m) (s i)
        change m (pebbleCounitFun (s i)) = pebbleCounitFun ((pebblingComonad L k).map m (s i))
        exact hnat.symm
      rw [hcomp]
      exact hc'

/-- The surjective–strong-injective proper factorisation system on `Struc.{max u w} L` lifts to
the Eilenberg–Moore category `(pebblingComonad L k).Coalgebra`. -/
theorem isProperFactorizationSystem_pebblingCoalgebra (L : Language.{u, v})
    [L.IsRelationalWithConstants] (k : ℕ) :
    PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization
      ((surjectiveHom.{u, v, max u w} L).inverseImage
        (pebblingComonad.{u, v, w} L k).forget)
      ((strongInjectiveHom.{u, v, max u w} L).inverseImage
        (pebblingComonad.{u, v, w} L k).forget) := by
  have := isProperFactorizationSystem_struc_aux.{u, v, max u w} L
  exact Comonad.isProperFactorization_coalgebra
    (fun _ _ _ hm ↦ pebblingComonad_preserves_strongInjective L k hm)

end PebbleComonad

/-! ### Forest partial order on `(pebblingComonad L k).Coalgebra` -/

namespace PebblingCoalgebra

variable {L : Language.{u, v}} [L.IsRelationalWithConstants] {k : ℕ}

/-- An element `x` of a `(pebblingComonad L k)`-coalgebra `α` is non-constant when `α.a x` is a
nonempty pebble play (`Sum.inl`) rather than a constant symbol (`Sum.inr`). -/
def IsNonConst (α : (pebblingComonad.{u, v, w} L k).Coalgebra) (x : α.A) : Prop :=
  (α.a x).isLeft

/-- Unfolding identity for `PebblingCoalgebra.IsNonConst`. -/
theorem isNonConst_def (α : (pebblingComonad.{u, v, w} L k).Coalgebra) :
    IsNonConst α = fun x ↦ (α.a x).isLeft = true :=
  rfl

/-- Characterization of `PebblingCoalgebra.IsNonConst` via `Sum.inl`. -/
@[simp] theorem isNonConst_iff (α : (pebblingComonad.{u, v, w} L k).Coalgebra) (x : α.A) :
    IsNonConst α x ↔ ∃ w : PebbleWord k α.A.carrier, α.a x = Sum.inl w := by
  unfold IsNonConst
  cases hx : α.a x with
  | inl w => exact ⟨fun _ ↦ ⟨w, rfl⟩, fun _ ↦ rfl⟩
  | inr c => simp

/-- Prefix order on non-constant elements of a `(pebblingComonad L k)`-coalgebra `α`: `Le α x y`
holds when `α.a x = Sum.inl w₁` and `α.a y = Sum.inl w₂` with `w₁.1 <+: w₂.1`. -/
def Le (α : (pebblingComonad.{u, v, w} L k).Coalgebra) (x y : α.A) : Prop :=
  ∃ w₁ w₂ : PebbleWord k α.A.carrier,
    α.a x = Sum.inl w₁ ∧ α.a y = Sum.inl w₂ ∧ w₁.1 <+: w₂.1

/-- Unfolding identity for `PebblingCoalgebra.Le`. -/
theorem le_def (α : (pebblingComonad.{u, v, w} L k).Coalgebra) :
    Le α = fun x y ↦
      ∃ w₁ w₂ : PebbleWord k α.A.carrier,
        α.a x = Sum.inl w₁ ∧ α.a y = Sum.inl w₂ ∧ w₁.1 <+: w₂.1 :=
  rfl

/-- Characterization of `PebblingCoalgebra.Le`. -/
@[simp] theorem le_iff (α : (pebblingComonad.{u, v, w} L k).Coalgebra) (x y : α.A) :
    Le α x y ↔
      ∃ w₁ w₂ : PebbleWord k α.A.carrier,
        α.a x = Sum.inl w₁ ∧ α.a y = Sum.inl w₂ ∧ w₁.1 <+: w₂.1 :=
  Iff.rfl

/-- The coalgebra structure map `α.a` is injective (since `α.a ≫ ε = 𝟙`). -/
theorem a_injective (α : (pebblingComonad.{u, v, w} L k).Coalgebra) :
    Function.Injective α.a := by
  intro x y h
  have hx := ConcreteCategory.congr_hom α.counit x
  have hy := ConcreteCategory.congr_hom α.counit y
  simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hx hy
  rw [← hx, ← hy, h]

/-- Counit identity on a pebble play: if `α.a y = Sum.inl w`, then `(w.1.getLast w.2).2 = y`. -/
theorem getLast_snd_eq (α : (pebblingComonad.{u, v, w} L k).Coalgebra) {y : α.A}
    {w : PebbleWord k α.A.carrier} (hy : α.a y = Sum.inl w) :
    (w.1.getLast w.2).2 = y := by
  have hc := ConcreteCategory.congr_hom α.counit y
  simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hc
  rw [hy, pebblingComonad_ε_inl] at hc
  exact hc

/-- Counit identity on a constant: if `α.a x = Sum.inr c`, then `x = c^α`. -/
theorem eq_const_of_a_inr (α : (pebblingComonad.{u, v, w} L k).Coalgebra) {x : α.A}
    {c : L.Constants} (hx : α.a x = Sum.inr c) :
    x = Structure.funMap (L := L) c Fin.elim0 := by
  have hc := ConcreteCategory.congr_hom α.counit x
  simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hc
  rw [hx, pebblingComonad_ε_inr] at hc
  exact hc.symm

/-- The structure map `α.a` sends every interpreted constant `c^α` to `Sum.inr c`. -/
theorem a_const (α : (pebblingComonad.{u, v, w} L k).Coalgebra) (c : L.Constants) :
    α.a (Structure.funMap (L := L) c Fin.elim0) = Sum.inr c :=
  hom_const α.a c

/-- An element of `α.A` fails to be non-constant iff it is the interpretation of a constant
symbol. -/
theorem not_isNonConst_iff_exists_const (α : (pebblingComonad.{u, v, w} L k).Coalgebra) (x : α.A) :
    ¬ IsNonConst α x ↔ ∃ c : L.Constants, x = Structure.funMap (L := L) c Fin.elim0 := by
  constructor
  · intro h
    cases hx : α.a x with
    | inl w => exact (h ((isNonConst_iff α x).mpr ⟨w, hx⟩)).elim
    | inr c => exact ⟨c, eq_const_of_a_inr α hx⟩
  · rintro ⟨c, rfl⟩
    rw [isNonConst_iff, a_const]
    rintro ⟨w, hw⟩
    cases hw

/-- Coassociativity on pebble plays: if `α.a y = Sum.inl w`, then for every `i < w.1.length`,
`α.a (w.1[i]).2` is the `(i + 1)`-element prefix of `w`. -/
theorem a_getElem (α : (pebblingComonad.{u, v, w} L k).Coalgebra) {y : α.A}
    {w : PebbleWord k α.A.carrier} (hy : α.a y = Sum.inl w) {i : ℕ} (hi : i < w.1.length) :
    α.a (w.1[i]).2 = Sum.inl (pebbleWordTake w hi) := by
  let hid : PebbleCarr L k α.A.carrier → (pebbleObj L k α.A).carrier :=
    fun z ↦ (𝟙 (pebbleObj L k α.A)) z
  have hca := ConcreteCategory.congr_hom α.coassoc y
  simp only [CategoryTheory.comp_apply] at hca
  rw [hy, pebblingComonad_δ_inl, pebblingComonad_map_inl] at hca
  have hlist : pebbleCoextList hid w = w.1.map (fun p ↦ (p.1, α.a p.2)) :=
    congrArg Subtype.val (Sum.inl.inj hca)
  have hi₁ : i < (pebbleCoextList hid w).length := by
    rw [pebbleCoextList_length]
    exact hi
  have hi₂ : i < (w.1.map (fun p ↦ (p.1, α.a p.2))).length := by
    rw [List.length_map]
    exact hi
  have hget : (pebbleCoextList hid w)[i]'hi₁ = (w.1.map (fun p ↦ (p.1, α.a p.2)))[i]'hi₂ := by
    simp only [hlist]
    rfl
  simp only [pebbleCoextList, List.getElem_ofFn, List.getElem_map] at hget
  exact (congrArg Prod.snd hget).symm

/-- Every pebble play occurring in the image of `α.a` visits pairwise distinct elements of `α.A`. -/
theorem nodup_map_snd_of_a_inl (α : (pebblingComonad.{u, v, w} L k).Coalgebra) {y : α.A}
    {w : PebbleWord k α.A.carrier} (hy : α.a y = Sum.inl w) :
    (w.1.map Prod.snd).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hi' : i < w.1.length := by simpa using hi
  have hj' : j < w.1.length := by simpa using hj
  simp only [List.getElem_map] at hij
  have ha := congrArg α.a hij
  rw [a_getElem α hy hi', a_getElem α hy hj'] at ha
  have htake : w.1.take (i + 1) = w.1.take (j + 1) := congrArg Subtype.val (Sum.inl.inj ha)
  have hlen := congrArg List.length htake
  simp only [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi'),
    Nat.min_eq_left (Nat.succ_le_of_lt hj')] at hlen
  apply Fin.ext
  dsimp only
  omega

/-- The left argument of `PebblingCoalgebra.Le` is non-constant. -/
theorem isNonConst_left_of_le {α : (pebblingComonad.{u, v, w} L k).Coalgebra} {x y : α.A}
    (h : Le α x y) : IsNonConst α x := by
  rcases h with ⟨w₁, _, hx, _, _⟩
  exact (isNonConst_iff α x).mpr ⟨w₁, hx⟩

/-- The right argument of `PebblingCoalgebra.Le` is non-constant. -/
theorem isNonConst_right_of_le {α : (pebblingComonad.{u, v, w} L k).Coalgebra} {x y : α.A}
    (h : Le α x y) : IsNonConst α y := by
  rcases h with ⟨_, w₂, _, hy, _⟩
  exact (isNonConst_iff α y).mpr ⟨w₂, hy⟩

/-- `PebblingCoalgebra.Le α` is reflexive on non-constant elements. -/
theorem le_refl {α : (pebblingComonad.{u, v, w} L k).Coalgebra} {x : α.A}
    (hx : IsNonConst α x) : Le α x x := by
  obtain ⟨w, hw⟩ := (isNonConst_iff α x).mp hx
  exact ⟨w, w, hw, hw, List.prefix_refl _⟩

/-- `PebblingCoalgebra.Le α` is transitive. -/
theorem le_trans {α : (pebblingComonad.{u, v, w} L k).Coalgebra} {x y z : α.A}
    (hxy : Le α x y) (hyz : Le α y z) : Le α x z := by
  rcases hxy with ⟨w₁, w₂, hx, hy₁, h12⟩
  rcases hyz with ⟨w₂', w₃, hy₂, hz, h23⟩
  have heq : w₂ = w₂' := Sum.inl.inj (hy₁.symm.trans hy₂)
  subst heq
  exact ⟨w₁, w₃, hx, hz, h12.trans h23⟩

/-- `PebblingCoalgebra.Le α` is antisymmetric. -/
theorem le_antisymm {α : (pebblingComonad.{u, v, w} L k).Coalgebra} {x y : α.A}
    (hxy : Le α x y) (hyx : Le α y x) : x = y := by
  rcases hxy with ⟨w₁, w₂, hx, hy, h12⟩
  rcases hyx with ⟨w₂', w₁', hy', hx', h21⟩
  have h1 : w₁ = w₁' := Sum.inl.inj (hx.symm.trans hx')
  have h2 : w₂ = w₂' := Sum.inl.inj (hy.symm.trans hy')
  subst h1
  subst h2
  have hlen : w₁.1.length = w₂.1.length := _root_.le_antisymm h12.length_le h21.length_le
  have hlist : w₁.1 = w₂.1 := list_eq_of_prefix_of_length_eq h12 hlen
  exact a_injective α (by rw [hx, hy, Subtype.ext hlist])

/-- Forest property: predecessors of any element `z` in `PebblingCoalgebra.Le α` are linearly
ordered. -/
theorem le_total_of_le {α : (pebblingComonad.{u, v, w} L k).Coalgebra} {x y z : α.A}
    (hxz : Le α x z) (hyz : Le α y z) : Le α x y ∨ Le α y x := by
  rcases hxz with ⟨w₁, w₃, hx, hz₁, h13⟩
  rcases hyz with ⟨w₂, w₃', hy, hz₂, h23⟩
  have h3 : w₃ = w₃' := Sum.inl.inj (hz₁.symm.trans hz₂)
  subst h3
  rcases list_prefix_or_prefix_of_prefixes h13 h23 with h12 | h21
  · exact Or.inl ⟨w₁, w₂, hx, hy, h12⟩
  · exact Or.inr ⟨w₂, w₁, hy, hx, h21⟩

/-- Membership in the element list `w.1.map Prod.snd` of `y` coincides precisely with being a
predecessor of `y` in `PebblingCoalgebra.Le α`. -/
theorem mem_map_snd_iff_le (α : (pebblingComonad.{u, v, w} L k).Coalgebra) {x y : α.A}
    {w : PebbleWord k α.A.carrier} (hy : α.a y = Sum.inl w) :
    x ∈ w.1.map Prod.snd ↔ Le α x y := by
  constructor
  · intro hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
    have ha := a_getElem α hy hi
    rw [hpi] at ha
    exact ⟨pebbleWordTake w hi, w, ha, hy, List.take_prefix (i + 1) w.1⟩
  · rintro ⟨w₁, w₂, hx, hy', hpre⟩
    cases Sum.inl.inj (hy'.symm.trans hy)
    have hpos : 0 < w₁.1.length := List.length_pos_of_ne_nil w₁.2
    have hlt : w₁.1.length - 1 < w.1.length := by
      have := hpre.length_le
      omega
    have ha := a_getElem α hy hlt
    have hsub : w₁.1.length - 1 + 1 = w₁.1.length := Nat.sub_add_cancel hpos
    have htake : w.1.take (w₁.1.length - 1 + 1) = w₁.1 := by
      rw [hsub, list_take_eq_of_prefix hpre (_root_.le_refl _), List.take_length]
    have ha' : α.a (w.1[w₁.1.length - 1]).2 = α.a x := by
      rw [ha, hx]
      exact congrArg Sum.inl (Subtype.ext htake)
    have heq : (w.1[w₁.1.length - 1]).2 = x := a_injective α ha'
    rw [← heq]
    exact List.mem_map.mpr ⟨w.1[w₁.1.length - 1], List.getElem_mem hlt, rfl⟩

/-- Non-constant entries of any tuple related by a relation symbol `R` in a coalgebra `α` are
pairwise comparable in `PebblingCoalgebra.Le α`. -/
theorem le_or_le_of_relMap (α : (pebblingComonad.{u, v, w} L k).Coalgebra) {n : ℕ}
    (R : L.Relations n) {s : Fin n → α.A} (hs : Structure.RelMap R s)
    {i j : Fin n} (hi : IsNonConst α (s i)) (hj : IsNonConst α (s j)) :
    Le α (s i) (s j) ∨ Le α (s j) (s i) := by
  obtain ⟨w₁, hwi⟩ := (isNonConst_iff α (s i)).mp hi
  obtain ⟨w₂, hwj⟩ := (isNonConst_iff α (s j)).mp hj
  have hrel := (Struc.toHom α.a).map_rel R s hs
  rcases hrel.1 i j w₁ w₂ hwi hwj with h12 | h21
  · exact Or.inl ⟨w₁, w₂, hwi, hwj, h12⟩
  · exact Or.inr ⟨w₂, w₁, hwj, hwi, h21⟩

/-- Action of a coalgebra morphism `f : α ⟶ β` on `β.a (f.f x)`. -/
theorem hom_a_apply {α β : (pebblingComonad.{u, v, w} L k).Coalgebra} (f : α ⟶ β) (x : α.A) :
    β.a (f.f x) = (pebblingComonad L k).map f.f (α.a x) := by
  have h := ConcreteCategory.congr_hom f.h x
  simp only [CategoryTheory.comp_apply] at h
  exact h.symm

/-- Every coalgebra morphism maps a pebble play `w` at `x` entrywise by `f.f`. -/
theorem hom_a_inl {α β : (pebblingComonad.{u, v, w} L k).Coalgebra} (f : α ⟶ β) {x : α.A}
    {w : PebbleWord k α.A.carrier} (hx : α.a x = Sum.inl w) :
    β.a (f.f x) =
      Sum.inl ⟨w.1.map (fun p ↦ (p.1, f.f p.2)), mt List.map_eq_nil_iff.mp w.2⟩ := by
  rw [hom_a_apply, hx, pebblingComonad_map_inl]

/-- Every coalgebra morphism preserves constants (`Sum.inr c`). -/
theorem hom_a_inr {α β : (pebblingComonad.{u, v, w} L k).Coalgebra} (f : α ⟶ β) {x : α.A}
    {c : L.Constants} (hx : α.a x = Sum.inr c) :
    β.a (f.f x) = Sum.inr c := by
  rw [hom_a_apply, hx, pebblingComonad_map_inr]

/-- Every coalgebra morphism both preserves and reflects `PebblingCoalgebra.IsNonConst`. -/
theorem hom_isNonConst_iff {α β : (pebblingComonad.{u, v, w} L k).Coalgebra}
    (f : α ⟶ β) (x : α.A) :
    IsNonConst β (f.f x) ↔ IsNonConst α x := by
  cases hx : α.a x with
  | inl w =>
    rw [isNonConst_iff, isNonConst_iff, hom_a_inl f hx, hx]
    exact ⟨fun _ ↦ ⟨w, rfl⟩, fun _ ↦ ⟨_, rfl⟩⟩
  | inr c =>
    rw [isNonConst_iff, isNonConst_iff, hom_a_inr f hx, hx]
    simp

/-- Every coalgebra morphism is monotone with respect to `PebblingCoalgebra.Le`. -/
theorem hom_le_of_le {α β : (pebblingComonad.{u, v, w} L k).Coalgebra} (f : α ⟶ β) {x y : α.A}
    (h : Le α x y) : Le β (f.f x) (f.f y) := by
  rcases h with ⟨w₁, w₂, hx, hy, hpre⟩
  refine ⟨⟨w₁.1.map (fun p ↦ (p.1, f.f p.2)), mt List.map_eq_nil_iff.mp w₁.2⟩,
    ⟨w₂.1.map (fun p ↦ (p.1, f.f p.2)), mt List.map_eq_nil_iff.mp w₂.2⟩,
    hom_a_inl f hx, hom_a_inl f hy, hpre.map (fun p ↦ (p.1, f.f p.2))⟩

/-- In the cofree coalgebra `(pebblingComonad L k).cofree.obj A`, the coalgebra order
`PebblingCoalgebra.Le` on non-constant elements coincides with the prefix order on pebble plays. -/
theorem cofree_le_iff (A : Struc.{max u w} L) (w₁ w₂ : PebbleWord k A.carrier) :
    Le ((pebblingComonad.{u, v, w} L k).cofree.obj A) (Sum.inl w₁) (Sum.inl w₂) ↔
      w₁.1 <+: w₂.1 := by
  let hid : PebbleCarr L k A.carrier → ((pebblingComonad.{u, v, w} L k).cofree.obj A).A.carrier :=
    fun z ↦ (𝟙 (pebbleObj L k A)) z
  constructor
  · rintro ⟨u₁, u₂, hu₁, hu₂, hpre⟩
    have h1 : u₁ = pebbleCoextWord hid w₁ := Sum.inl.inj hu₁.symm
    have h2 : u₂ = pebbleCoextWord hid w₂ := Sum.inl.inj hu₂.symm
    subst h1
    subst h2
    have hpos : 0 < w₁.1.length := List.length_pos_of_ne_nil w₁.2
    have hlen : w₁.1.length ≤ w₂.1.length := by
      have hlen' := hpre.length_le
      rw [pebbleCoextWord_val, pebbleCoextWord_val, pebbleCoextList_length,
        pebbleCoextList_length] at hlen'
      exact hlen'
    have hlt₁ : w₁.1.length - 1 < (pebbleCoextList hid w₁).length := by
      rw [pebbleCoextList_length]
      omega
    have hlt₂ : w₁.1.length - 1 < (pebbleCoextList hid w₂).length := by
      rw [pebbleCoextList_length]
      omega
    obtain ⟨r, hr⟩ := hpre
    have hget : (pebbleCoextList hid w₁)[w₁.1.length - 1]'hlt₁ =
        (pebbleCoextList hid w₂)[w₁.1.length - 1]'hlt₂ := by
      have happ := List.getElem_append_left hlt₁ (bs := r) (h' := by rw [List.length_append]; omega)
      have hhr : pebbleCoextList hid w₁ ++ r = pebbleCoextList hid w₂ := hr
      simpa only [hhr] using happ.symm
    simp only [pebbleCoextList, List.getElem_ofFn] at hget
    have hval := congrArg Subtype.val (Sum.inl.inj (congrArg Prod.snd hget))
    dsimp only [pebbleWordTake] at hval
    have hsub : w₁.1.length - 1 + 1 = w₁.1.length := Nat.sub_add_cancel hpos
    rw [hsub, List.take_length] at hval
    rw [hval]
    exact List.take_prefix _ _
  · intro hpre
    exact ⟨pebbleCoextWord hid w₁, pebbleCoextWord hid w₂, rfl, rfl,
      pebbleCoextList_prefix hid hpre⟩

end PebblingCoalgebra

/-! ### Concrete non-vacuity witness on a two-element `Bool`-carried structure -/

section Witness

/-- Concrete non-vacuity witness on a two-element `Bool`-carried relational structure with one
constant and one binary relation (`x 0 ≠ x 1`) using `k = 2` pebbles: in the cofree
`(pebblingComonad L 2)`-coalgebra, there exist a constant `r` and three distinct non-constant
elements `w₁`, `w₂`, `w₃` such that `w₁ < w₂` (with distinct final pebbles `0 ≠ 1`, so `R(w₁, w₂)`
holds), `R(r, w₂)` holds, and `w₁ < w₃` (reusing pebble `0` on `true`, so `R(w₁, w₃)` fails despite
`R(ε(w₁), ε(w₃))` holding in the base structure). -/
theorem pebblingComonad_bool_witness :
    ∃ (L : Language.{0, 0}) (hL : L.IsRelationalWithConstants)
      (R : L.Relations 2) (A : Struc.{0} L)
      (r : ((@pebblingComonad.{0, 0, 0} L hL 2).cofree.obj A).A)
      (w₁ w₂ w₃ : PebbleWord 2 A.carrier),
      A.carrier = Bool ∧
      ¬ PebblingCoalgebra.IsNonConst ((@pebblingComonad.{0, 0, 0} L hL 2).cofree.obj A) r ∧
      PebblingCoalgebra.IsNonConst ((@pebblingComonad.{0, 0, 0} L hL 2).cofree.obj A)
        (Sum.inl w₁) ∧
      PebblingCoalgebra.IsNonConst ((@pebblingComonad.{0, 0, 0} L hL 2).cofree.obj A)
        (Sum.inl w₂) ∧
      PebblingCoalgebra.IsNonConst ((@pebblingComonad.{0, 0, 0} L hL 2).cofree.obj A)
        (Sum.inl w₃) ∧
      w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
      (w₁.1.getLast w₁.2).1 ≠ (w₂.1.getLast w₂.2).1 ∧
      (w₁.1.getLast w₁.2).1 = (w₃.1.getLast w₃.2).1 ∧
      PebblingCoalgebra.Le ((@pebblingComonad.{0, 0, 0} L hL 2).cofree.obj A)
        (Sum.inl w₁) (Sum.inl w₂) ∧
      ¬ PebblingCoalgebra.Le ((@pebblingComonad.{0, 0, 0} L hL 2).cofree.obj A)
        (Sum.inl w₂) (Sum.inl w₁) ∧
      PebblingCoalgebra.Le ((@pebblingComonad.{0, 0, 0} L hL 2).cofree.obj A)
        (Sum.inl w₁) (Sum.inl w₃) ∧
      ¬ PebblingCoalgebra.Le ((@pebblingComonad.{0, 0, 0} L hL 2).cofree.obj A)
        (Sum.inl w₃) (Sum.inl w₁) ∧
      Structure.RelMap (L := L) (M := ((@pebblingComonad.{0, 0, 0} L hL 2).cofree.obj A).A)
        R (fun i : Fin 2 ↦ if i = 0 then Sum.inl w₁ else Sum.inl w₂) ∧
      Structure.RelMap (L := L) (M := ((@pebblingComonad.{0, 0, 0} L hL 2).cofree.obj A).A)
        R (fun i : Fin 2 ↦ if i = 0 then r else Sum.inl w₂) ∧
      Structure.RelMap (L := L) (M := A) R (fun i : Fin 2 ↦
        if i = 0 then (@pebblingComonad.{0, 0, 0} L hL 2).ε.app A (Sum.inl w₁)
        else (@pebblingComonad.{0, 0, 0} L hL 2).ε.app A (Sum.inl w₃)) ∧
      ¬ Structure.RelMap (L := L) (M := ((@pebblingComonad.{0, 0, 0} L hL 2).cofree.obj A).A)
        R (fun i : Fin 2 ↦ if i = 0 then Sum.inl w₁ else Sum.inl w₃) := by
  let L : Language.{0, 0} :=
    { Functions := fun n ↦ match n with | 0 => PUnit | _ + 1 => PEmpty
      Relations := fun n ↦ match n with | 2 => PUnit | 0 => PEmpty | 1 => PEmpty | _ + 3 => PEmpty }
  let hL : L.IsRelationalWithConstants := ⟨fun _ ↦ inferInstanceAs (IsEmpty PEmpty)⟩
  let R : L.Relations 2 := PUnit.unit
  let A : Struc.{0} L :=
    { carrier := Bool
      str :=
        { funMap := fun {n} f _ ↦
            match n, f with
            | 0, PUnit.unit => false
            | _ + 1, f => PEmpty.elim f
          RelMap := fun {n} R x ↦
            match n, R with
            | 2, PUnit.unit => x 0 ≠ x 1
            | 0, R => PEmpty.elim R
            | 1, R => PEmpty.elim R
            | _ + 3, R => PEmpty.elim R } }
  let α := (@pebblingComonad.{0, 0, 0} L hL 2).cofree.obj A
  let r : α.A := Sum.inr PUnit.unit
  let w₁ : PebbleWord 2 A.carrier := ⟨[((0 : Fin 2), false)], by simp⟩
  let w₂ : PebbleWord 2 A.carrier := ⟨[((0 : Fin 2), false), ((1 : Fin 2), true)], by simp⟩
  let w₃ : PebbleWord 2 A.carrier := ⟨[((0 : Fin 2), false), ((0 : Fin 2), true)], by simp⟩
  have h12_pre : w₁.1 <+: w₂.1 := ⟨[((1 : Fin 2), true)], rfl⟩
  have h13_pre : w₁.1 <+: w₃.1 := ⟨[((0 : Fin 2), true)], rfl⟩
  have hle12 : PebblingCoalgebra.Le α (Sum.inl w₁) (Sum.inl w₂) :=
    (PebblingCoalgebra.cofree_le_iff A w₁ w₂).mpr h12_pre
  have hle13 : PebblingCoalgebra.Le α (Sum.inl w₁) (Sum.inl w₃) :=
    (PebblingCoalgebra.cofree_le_iff A w₁ w₃).mpr h13_pre
  have hw12 : w₁ ≠ w₂ := fun h ↦ by
    have := congrArg (fun w : PebbleWord 2 A.carrier ↦ w.1.length) h
    simp [w₁, w₂] at this
  have hw13 : w₁ ≠ w₃ := fun h ↦ by
    have := congrArg (fun w : PebbleWord 2 A.carrier ↦ w.1.length) h
    simp [w₁, w₃] at this
  have hw23 : w₂ ≠ w₃ := fun h ↦ by
    have := congrArg (fun w : PebbleWord 2 A.carrier ↦ (w.1.getLast w.2).1) h
    simp [w₂, w₃] at this
  have hnle21 : ¬ PebblingCoalgebra.Le α (Sum.inl w₂) (Sum.inl w₁) := fun h ↦
    hw12 (Sum.inl.inj (PebblingCoalgebra.le_antisymm hle12 h))
  have hnle31 : ¬ PebblingCoalgebra.Le α (Sum.inl w₃) (Sum.inl w₁) := fun h ↦
    hw13 (Sum.inl.inj (PebblingCoalgebra.le_antisymm hle13 h))
  have hrel12 :
      Structure.RelMap (L := L) (M := α.A) R
        (fun i : Fin 2 ↦ if i = 0 then Sum.inl w₁ else Sum.inl w₂) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j u₁ u₂ hu₁ hu₂
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp only [hi, hj, ↓reduceIte, Sum.inl.injEq] at hu₁ hu₂ <;>
        subst hu₁ <;> subst hu₂
      · exact Or.inl (List.prefix_refl _)
      · exact Or.inl h12_pre
      · exact Or.inr h12_pre
      · exact Or.inl (List.prefix_refl _)
    · intro i j u₁ u₂ hu₁ hu₂ hpre x hx
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp only [hi, hj, ↓reduceIte, Sum.inl.injEq] at hu₁ hu₂ <;>
        subst hu₁ <;> subst hu₂
      · simp [w₁] at hx
      · simp only [w₁, w₂, List.length_cons, List.length_nil, Nat.zero_add, List.drop_succ_cons,
          List.drop_zero, List.mem_singleton] at hx
        subst hx
        decide
      · have hlen := hpre.length_le
        simp [w₁, w₂] at hlen
      · simp [w₂] at hx
    · change false ≠ true
      decide
  have hrelr2 :
      Structure.RelMap (L := L) (M := α.A) R
        (fun i : Fin 2 ↦ if i = 0 then r else Sum.inl w₂) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j u₁ u₂ hu₁ hu₂
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte, r, reduceCtorEq] at hu₁
      · by_cases hj : j = 0
        · simp only [hj, ↓reduceIte, r, reduceCtorEq] at hu₂
        · simp only [hi, hj, ↓reduceIte, Sum.inl.injEq] at hu₁ hu₂
          subst hu₁
          subst hu₂
          exact Or.inl (List.prefix_refl _)
    · intro i j u₁ u₂ hu₁ hu₂ _ x hx
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte, r, reduceCtorEq] at hu₁
      · by_cases hj : j = 0
        · simp only [hj, ↓reduceIte, r, reduceCtorEq] at hu₂
        · simp only [hi, hj, ↓reduceIte, Sum.inl.injEq] at hu₁ hu₂
          subst hu₁
          subst hu₂
          simp [w₂] at hx
    · change false ≠ true
      decide
  have hnot_rel13 :
      ¬ Structure.RelMap (L := L) (M := α.A) R
        (fun i : Fin 2 ↦ if i = 0 then Sum.inl w₁ else Sum.inl w₃) := by
    intro hrel
    have hno := hrel.2.1 0 1 w₁ w₃ rfl rfl h13_pre ((0 : Fin 2), true)
    have hmem : ((0 : Fin 2), true) ∈ w₃.1.drop w₁.1.length := by
      simp [w₁, w₃]
    exact hno hmem rfl
  refine ⟨L, hL, R, A, r, w₁, w₂, w₃, rfl, ?_, ?_, ?_, ?_, hw12, hw13, hw23, ?_, ?_,
    hle12, hnle21, hle13, hnle31, hrel12, hrelr2, ?_, hnot_rel13⟩
  · rw [PebblingCoalgebra.isNonConst_iff]
    rintro ⟨w, hw⟩
    cases hw
  · exact (PebblingCoalgebra.isNonConst_iff α (Sum.inl w₁)).mpr
      ⟨pebbleCoextWord (fun z : PebbleCarr L 2 A.carrier ↦ (𝟙 (pebbleObj L 2 A)) z) w₁, rfl⟩
  · exact (PebblingCoalgebra.isNonConst_iff α (Sum.inl w₂)).mpr
      ⟨pebbleCoextWord (fun z : PebbleCarr L 2 A.carrier ↦ (𝟙 (pebbleObj L 2 A)) z) w₂, rfl⟩
  · exact (PebblingCoalgebra.isNonConst_iff α (Sum.inl w₃)).mpr
      ⟨pebbleCoextWord (fun z : PebbleCarr L 2 A.carrier ↦ (𝟙 (pebbleObj L 2 A)) z) w₃, rfl⟩
  · decide
  · rfl
  · change false ≠ true
    decide

end Witness

end FirstOrder.Language
