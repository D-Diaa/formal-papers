module

public import PaperLib.CategoryTheory.Monad.KleisliComonad
public import PaperLib.CategoryTheory.MorphismProperty.FactorizationSystem
public import PaperLib.ModelTheory.BackAndForth.RelationalCategory

import Mathlib.Data.List.OfFn

/-!
# Proper Factorisation on Structures and the Ehrenfeucht–Fraïssé Game Comonad

This module establishes the surjective–strong-injective proper factorisation system on the
category `FirstOrder.Language.Struc` of first-order `L`-structures, constructs the
Ehrenfeucht–Fraïssé game comonad `FirstOrder.Language.efComonad` (`E_k`) on relational
signatures with constants in Kleisli and endofunctor form, and lifts the proper factorisation
system to `(efComonad L k).Coalgebra`.

All results are proved under standard Lean axioms.

## Main declarations

- `FirstOrder.Language.isProperFactorizationSystem_struc`: `(surjectiveHom L, strongInjectiveHom L)`
  is a proper factorisation system on `Struc.{w} L`.
- `FirstOrder.Language.EFWord`, `FirstOrder.Language.EFCarr`, `FirstOrder.Language.efCounitFun`,
  `FirstOrder.Language.efStructure`, `FirstOrder.Language.efObj`,
  `FirstOrder.Language.efCounit`, `FirstOrder.Language.efWordTake`,
  `FirstOrder.Language.efCoextList`, `FirstOrder.Language.efCoextFun`,
  `FirstOrder.Language.efCoext`, `FirstOrder.Language.efKleisliComonad`,
  `FirstOrder.Language.efComonad`: the `k`-round Ehrenfeucht–Fraïssé comonad `E_k` on
  `Struc.{max u w} L`.
- `FirstOrder.Language.efComonad_preserves_strongInjective`,
  `FirstOrder.Language.isProperFactorizationSystem_efCoalgebra`: preservation of strong
  injective homomorphisms by `efComonad L k` and the lifted proper factorisation system on
  `(efComonad L k).Coalgebra`.
- `FirstOrder.Language.EFCoalgebra.IsNonConst`, `FirstOrder.Language.EFCoalgebra.Le`,
  `FirstOrder.Language.EFCoalgebra.le_refl`, `FirstOrder.Language.EFCoalgebra.le_trans`,
  `FirstOrder.Language.EFCoalgebra.le_antisymm`,
  `FirstOrder.Language.EFCoalgebra.le_total_of_le`, `FirstOrder.Language.EFCoalgebra.mem_iff_le`,
  `FirstOrder.Language.EFCoalgebra.hom_le_of_le`, `FirstOrder.Language.EFCoalgebra.cofree_le_iff`:
  the coalgebra forest partial order on non-constant elements and its compatibility with
  coalgebra morphisms.
- `FirstOrder.Language.efComonad_bool_witness`: concrete non-vacuity witness on a two-element
  `Bool`-carried relational structure for `k = 2`.
-/

@[expose] public section

open CategoryTheory

namespace FirstOrder.Language

universe u v w w₁ w₂

/-! ### Proper factorisation system on `Struc L` -/

section ProperFactorizationSystem

/-- Surjective homomorphisms and strong injective homomorphisms form a proper factorisation
system on `Struc.{w} L` for any first-order language `L`. -/
theorem isProperFactorizationSystem_struc (L : Language.{u, v}) :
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

end ProperFactorizationSystem

/-! ### Private list and homomorphism helpers -/

section ListHelpers

private lemma list_take_succ_ne_nil {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_take, List.length_nil] at hlen
  omega

private lemma list_take_succ_length_le {α : Type*} {l : List α} {i k : ℕ} (hlen : l.length ≤ k) :
    (l.take (i + 1)).length ≤ k := by
  rw [List.length_take]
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

end ListHelpers

/-! ### Ehrenfeucht–Fraïssé comonad `efComonad` (`E_k`) -/

section EFComonad

/-- Nonempty words in `A` of length at most `k` in a `k`-round Ehrenfeucht–Fraïssé game. -/
abbrev EFWord (k : ℕ) (A : Type w) : Type w :=
  { l : List A // l ≠ [] ∧ l.length ≤ k }

/-- Carrier of the `k`-round Ehrenfeucht–Fraïssé comonad applied to a type `A`: nonempty words
in `A` of length at most `k`, together with a lifted copy of the constant symbols `L.Constants`. -/
abbrev EFCarr (L : Language.{u, v}) (k : ℕ) (A : Type w) : Type (max u w) :=
  EFWord k A ⊕ ULift.{w} L.Constants

/-- Unfolding identity for `EFCarr`. -/
theorem efCarr_def (L : Language.{u, v}) (k : ℕ) (A : Type w) :
    EFCarr L k A = (EFWord k A ⊕ ULift.{w} L.Constants) :=
  rfl

/-- Underlying counit map `E_k(A) → A`, returning the last entry of a play word and interpreting
each constant symbol in `A`. -/
def efCounitFun {L : Language.{u, v}} {k : ℕ} {A : Type w} [L.Structure A] :
    EFCarr L k A → A
  | Sum.inl ⟨l, hne, _⟩ => l.getLast hne
  | Sum.inr ⟨c⟩ => Structure.funMap (L := L) c Fin.elim0

/-- Explicit formula for `efCounitFun`. -/
theorem efCounitFun_def {L : Language.{u, v}} {k : ℕ} {A : Type w} [L.Structure A] :
    efCounitFun (L := L) (k := k) (A := A) = fun x ↦
      match x with
      | Sum.inl ⟨l, hne, _⟩ => l.getLast hne
      | Sum.inr ⟨c⟩ => Structure.funMap (L := L) c Fin.elim0 :=
  rfl

/-- Evaluation of `efCounitFun` on a nonempty play word. -/
@[simp] theorem efCounitFun_inl {L : Language.{u, v}} {k : ℕ} {A : Type w} [L.Structure A]
    (w : EFWord k A) :
    efCounitFun (L := L) (k := k) (Sum.inl w) = w.1.getLast w.2.1 :=
  rfl

/-- Evaluation of `efCounitFun` on a constant symbol. -/
@[simp] theorem efCounitFun_inr {L : Language.{u, v}} {k : ℕ} {A : Type w} [L.Structure A]
    (c : L.Constants) :
    efCounitFun (L := L) (k := k) (A := A) (Sum.inr ⟨c⟩) = Structure.funMap (L := L) c Fin.elim0 :=
  rfl

/-- The `L`-structure on `EFCarr L k A` for a relational language with constants: each constant
symbol `c` is interpreted as `Sum.inr ⟨c⟩`, and a relation `R` holds on a tuple `s` iff all
non-constant entries are pairwise prefix-comparable and `R` holds on `efCounitFun ∘ s` in `A`. -/
@[instance_reducible]
def efStructure (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Type w) [L.Structure A] : L.Structure (EFCarr L k A) where
  funMap {n} f _ :=
    match n, f with
    | 0, c => Sum.inr (ULift.up c)
    | n + 1, f => (IsRelationalWithConstants.isEmpty_functions_succ (L := L) n).elim f
  RelMap {_} R s :=
    (∀ i j, ∀ w₁ w₂, s i = Sum.inl w₁ → s j = Sum.inl w₂ →
      w₁.1 <+: w₂.1 ∨ w₂.1 <+: w₁.1) ∧
    Structure.RelMap R (efCounitFun (L := L) (k := k) ∘ s)

/-- Constant interpretation in `efStructure`. -/
@[simp] theorem efStructure_funMap_zero (L : Language.{u, v}) [L.IsRelationalWithConstants]
    (k : ℕ) (A : Type w) [L.Structure A] (c : L.Constants) (x : Fin 0 → EFCarr L k A) :
    @Structure.funMap L (EFCarr L k A) (efStructure L k A) 0 c x = Sum.inr (ULift.up c) :=
  rfl

/-- Relation interpretation in `efStructure`. -/
@[simp] theorem efStructure_relMap (L : Language.{u, v}) [L.IsRelationalWithConstants]
    (k : ℕ) (A : Type w) [L.Structure A] {n : ℕ} (R : L.Relations n)
    (s : Fin n → EFCarr L k A) :
    @Structure.RelMap L (EFCarr L k A) (efStructure L k A) n R s ↔
      (∀ i j, ∀ w₁ w₂, s i = Sum.inl w₁ → s j = Sum.inl w₂ →
        w₁.1 <+: w₂.1 ∨ w₂.1 <+: w₁.1) ∧
      Structure.RelMap R (efCounitFun (L := L) (k := k) ∘ s) :=
  Iff.rfl

/-- Bundled `L`-structure `E_k(A)` in `Struc.{max u w} L`. -/
def efObj (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) : Struc.{max u w} L :=
  { carrier := EFCarr L k A.carrier, str := efStructure L k A.carrier }

/-- Underlying carrier of `efObj L k A`. -/
theorem efObj_carrier (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) :
    (efObj L k A).carrier = EFCarr L k A.carrier :=
  rfl

/-- Constant interpretation in `efObj L k A`. -/
@[simp] theorem efObj_funMap_zero (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) (c : L.Constants) (x : Fin 0 → efObj L k A) :
    Structure.funMap (L := L) (M := efObj L k A) c x =
      (Sum.inr (ULift.up c) : EFCarr L k A.carrier) :=
  rfl

/-- Relation interpretation in `efObj L k A`. -/
@[simp] theorem efObj_relMap (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) {n : ℕ} (R : L.Relations n) (s : Fin n → efObj L k A) :
    Structure.RelMap (L := L) (M := efObj L k A) R s ↔
      (∀ i j, ∀ w₁ w₂, s i = Sum.inl w₁ → s j = Sum.inl w₂ →
        w₁.1 <+: w₂.1 ∨ w₂.1 <+: w₁.1) ∧
      Structure.RelMap R (efCounitFun (L := L) (k := k) ∘ s) :=
  Iff.rfl

/-- The counit morphism `ε_A : efObj L k A ⟶ A` in `Struc.{max u w} L`. -/
def efCounit (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) : efObj L k A ⟶ A :=
  Struc.ofHom
    { toFun := efCounitFun
      map_fun' := fun {n} f x ↦ by
        match n, f with
        | 0, c =>
          change Structure.funMap (L := L) c Fin.elim0 =
            Structure.funMap (L := L) c (efCounitFun ∘ x)
          congr 1
          funext i
          exact i.elim0
        | n + 1, f =>
          exact (IsRelationalWithConstants.isEmpty_functions_succ (L := L) n).elim f
      map_rel' := fun _ _ h ↦ h.2 }

/-- Evaluation of `efCounit L k A`. -/
@[simp] theorem efCounit_apply (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) (x : efObj L k A) :
    efCounit L k A x = efCounitFun x :=
  rfl

/-- The `(i + 1)`-element nonempty prefix of a play word `w : EFWord k A` for `i < w.1.length`. -/
def efWordTake {k : ℕ} {A : Type w} (w : EFWord k A) {i : ℕ}
    (hi : i < w.1.length) : EFWord k A :=
  ⟨w.1.take (i + 1),
    ⟨by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_take, List.length_nil] at hlen
      omega,
     by
      rw [List.length_take]
      have hlen := w.2.2
      omega⟩⟩

/-- Underlying list of `efWordTake w hi`. -/
@[simp] theorem efWordTake_val {k : ℕ} {A : Type w} (w : EFWord k A) {i : ℕ}
    (hi : i < w.1.length) :
    (efWordTake w hi).1 = w.1.take (i + 1) :=
  rfl

/-- Coextension word built from a function `f : EFCarr L k A → B` on a nonempty play word
`w : EFWord k A`. -/
def efCoextList {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : EFCarr L k A → B) (w : EFWord k A) : List B :=
  List.ofFn (fun i : Fin w.1.length ↦ f (Sum.inl (efWordTake w i.2)))

/-- Explicit formula for `efCoextList`. -/
theorem efCoextList_def {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : EFCarr L k A → B) (w : EFWord k A) :
    efCoextList f w =
      List.ofFn (fun i : Fin w.1.length ↦ f (Sum.inl (efWordTake w i.2))) :=
  rfl

/-- Length of `efCoextList f w` equals `w.1.length`. -/
@[simp] theorem efCoextList_length {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : EFCarr L k A → B) (w : EFWord k A) :
    (efCoextList f w).length = w.1.length := by
  simp [efCoextList]

/-- `efCoextList f w` is nonempty. -/
theorem efCoextList_ne_nil {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : EFCarr L k A → B) (w : EFWord k A) :
    efCoextList f w ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [efCoextList_length] at this
  exact w.2.1 (List.eq_nil_of_length_eq_zero this)

/-- `efCoextList f w` has length at most `k`. -/
theorem efCoextList_length_le {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : EFCarr L k A → B) (w : EFWord k A) :
    (efCoextList f w).length ≤ k := by
  rw [efCoextList_length]
  exact w.2.2

/-- Indexing into `efCoextList f w` evaluates `f` on the `(i + 1)`-element prefix of `w.1`. -/
@[simp] theorem efCoextList_getElem {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : EFCarr L k A → B) (w : EFWord k A)
    {i : ℕ} (hi : i < (efCoextList f w).length) :
    (efCoextList f w)[i] =
      f (Sum.inl (efWordTake w (efCoextList_length f w ▸ hi))) := by
  simp only [efCoextList, List.getElem_ofFn]

private lemma efCoextList_getLast {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : EFCarr L k A → B) (w : EFWord k A) :
    (efCoextList f w).getLast (efCoextList_ne_nil f w) = f (Sum.inl w) := by
  rw [List.getLast_eq_getElem]
  have hpos : 0 < w.1.length := List.length_pos_of_ne_nil w.2.1
  simp only [efCoextList, List.getElem_ofFn, List.length_ofFn]
  congr 1
  apply congrArg Sum.inl
  apply Subtype.ext
  dsimp only [efWordTake]
  have hsub : w.1.length - 1 + 1 = w.1.length := Nat.sub_add_cancel hpos
  rw [hsub, List.take_length]

private lemma efCoextList_take {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : EFCarr L k A → B) (w : EFWord k A)
    {i : ℕ} (hi : i < w.1.length) :
    (efCoextList f w).take (i + 1) =
      efCoextList f (efWordTake w hi) := by
  apply List.ext_getElem
  · simp [efCoextList, efWordTake, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
  · intro j hj₁ hj₂
    have hj : j < i + 1 := by
      have : j < min (i + 1) w.1.length := by simpa [efCoextList] using hj₁
      omega
    simp only [efCoextList, List.getElem_take, List.getElem_ofFn]
    congr 1
    apply congrArg Sum.inl
    apply Subtype.ext
    dsimp only [efWordTake]
    rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hj)]

private lemma efCoextList_prefix {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : EFCarr L k A → B) {w₁ w₂ : EFWord k A}
    (h : w₁.1 <+: w₂.1) : efCoextList f w₁ <+: efCoextList f w₂ := by
  have hpos : 0 < w₁.1.length := List.length_pos_of_ne_nil w₁.2.1
  have hle : w₁.1.length ≤ w₂.1.length := h.length_le
  have hlt : w₁.1.length - 1 < w₂.1.length := by omega
  have heq : efCoextList f w₁ = (efCoextList f w₂).take w₁.1.length := by
    have hsub : w₁.1.length - 1 + 1 = w₁.1.length := Nat.sub_add_cancel hpos
    rw [← hsub, efCoextList_take f w₂ hlt]
    congr 1
    apply Subtype.ext
    dsimp only [efWordTake]
    rw [hsub, list_take_eq_of_prefix h (_root_.le_refl _), List.take_length]
  rw [heq]
  exact List.take_prefix _ _

/-- Underlying coextension function `f* : EFCarr L k A → EFCarr L k B` induced by a function
`f : EFCarr L k A → B`. -/
def efCoextFun {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : EFCarr L k A → B) : EFCarr L k A → EFCarr L k B
  | Sum.inl w => Sum.inl ⟨efCoextList f w, efCoextList_ne_nil f w, efCoextList_length_le f w⟩
  | Sum.inr ⟨c⟩ => Sum.inr ⟨c⟩

/-- Explicit formula for `efCoextFun`. -/
theorem efCoextFun_def {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : EFCarr L k A → B) :
    efCoextFun f = fun x ↦
      match x with
      | Sum.inl w =>
        Sum.inl ⟨efCoextList f w, efCoextList_ne_nil f w, efCoextList_length_le f w⟩
      | Sum.inr ⟨c⟩ => Sum.inr ⟨c⟩ :=
  rfl

/-- Evaluation of `efCoextFun f` on a constant symbol. -/
@[simp] theorem efCoextFun_inr {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : EFCarr L k A → B) (c : L.Constants) :
    efCoextFun f (Sum.inr ⟨c⟩) = Sum.inr ⟨c⟩ :=
  rfl

/-- Evaluation of `efCoextFun f` on a nonempty play word. -/
@[simp] theorem efCoextFun_inl {L : Language.{u, v}} {k : ℕ} {A : Type w₁} {B : Type w₂}
    (f : EFCarr L k A → B) (w : EFWord k A) :
    efCoextFun f (Sum.inl w) =
      Sum.inl ⟨efCoextList f w, efCoextList_ne_nil f w, efCoextList_length_le f w⟩ :=
  rfl

/-- Postcomposing `efCoextFun f` with `efCounitFun` recovers `f` whenever `f` is an
`L`-homomorphism. -/
theorem efCounitFun_efCoextFun {L : Language.{u, v}} [L.IsRelationalWithConstants] {k : ℕ}
    {A B : Struc.{max u w} L} (f : efObj L k A ⟶ B) (x : EFCarr L k A.carrier) :
    efCounitFun (efCoextFun (fun y : EFCarr L k A.carrier ↦ f y) x) = f x := by
  cases x with
  | inl w =>
    exact efCoextList_getLast (fun y : EFCarr L k A.carrier ↦ f y) w
  | inr c =>
    rcases c with ⟨c⟩
    change Structure.funMap (L := L) c Fin.elim0 = f (Sum.inr ⟨c⟩)
    have hconst : f (Structure.funMap (L := L) (M := efObj L k A) c Fin.elim0) =
        Structure.funMap (L := L) (M := B) c (f ∘ Fin.elim0) :=
      (Struc.toHom f).map_fun c Fin.elim0
    have hzero : (f ∘ Fin.elim0 : Fin 0 → B) = Fin.elim0 := funext fun i ↦ i.elim0
    rw [hzero] at hconst
    exact hconst.symm

/-- Coextension morphism `efCoext f : efObj L k A ⟶ efObj L k B` induced by a co-Kleisli
morphism `f : efObj L k A ⟶ B`. -/
def efCoext {L : Language.{u, v}} [L.IsRelationalWithConstants] {k : ℕ}
    {A B : Struc.{max u w} L} (f : efObj L k A ⟶ B) : efObj L k A ⟶ efObj L k B :=
  let hf : EFCarr L k A.carrier → B.carrier := fun y ↦ f y
  Struc.ofHom
    { toFun := efCoextFun hf
      map_fun' := fun {n} F _ ↦ by
        match n, F with
        | 0, _ => rfl
        | n + 1, F =>
          exact (IsRelationalWithConstants.isEmpty_functions_succ (L := L) n).elim F
      map_rel' := fun R s hs ↦ by
        refine ⟨fun i j u₁ u₂ hu₁ hu₂ ↦ ?_, ?_⟩
        · change efCoextFun hf (s i) = Sum.inl u₁ at hu₁
          change efCoextFun hf (s j) = Sum.inl u₂ at hu₂
          cases hsi : s i with
          | inr c =>
            rw [hsi] at hu₁
            cases hu₁
          | inl w₁ =>
            cases hsj : s j with
            | inr c =>
              rw [hsj] at hu₂
              cases hu₂
            | inl w₂ =>
              rw [hsi] at hu₁
              rw [hsj] at hu₂
              cases hu₁
              cases hu₂
              rcases hs.1 i j w₁ w₂ hsi hsj with h₁₂ | h₂₁
              · exact Or.inl (efCoextList_prefix hf h₁₂)
              · exact Or.inr (efCoextList_prefix hf h₂₁)
        · convert (Struc.toHom f).map_rel R s hs using 1
          funext i
          exact efCounitFun_efCoextFun f (s i) }

/-- Evaluation of `efCoext f`. -/
@[simp] theorem efCoext_apply {L : Language.{u, v}} [L.IsRelationalWithConstants] {k : ℕ}
    {A B : Struc.{max u w} L} (f : efObj L k A ⟶ B) (x : EFCarr L k A.carrier) :
    efCoext f x = efCoextFun (fun y : EFCarr L k A.carrier ↦ f y) x :=
  rfl

/-- The `k`-round Ehrenfeucht–Fraïssé comonad in Kleisli (coextension) form on
`Struc.{max u w} L`. -/
def efKleisliComonad (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ) :
    KleisliComonad (Struc.{max u w} L) where
  obj := efObj L k
  counit := efCounit L k
  coext := efCoext
  coext_counit A := by
    apply Struc.hom_ext
    intro x
    cases x with
    | inr c => rfl
    | inl w =>
      apply congrArg Sum.inl
      apply Subtype.ext
      apply List.ext_getElem
      · exact efCoextList_length (fun y : EFCarr L k A.carrier ↦ efCounit L k A y) w
      · intro i hi₁ hi₂
        change (efCoextList (fun y : EFCarr L k A.carrier ↦ efCounit L k A y) w)[i] = w.1[i]
        simp only [efCoextList, List.getElem_ofFn, efWordTake]
        change efCounit L k A (Sum.inl ⟨w.1.take (i + 1),
          list_take_succ_ne_nil hi₂, list_take_succ_length_le w.2.2⟩) = w.1[i]
        exact list_take_succ_getLast hi₂
  coext_comp_counit {A B} f := by
    apply Struc.hom_ext
    intro x
    exact efCounitFun_efCoextFun f x
  coext_comp {A B D} f g := by
    apply Struc.hom_ext
    intro x
    cases x with
    | inr c => rfl
    | inl w =>
      let hf : EFCarr L k A.carrier → B.carrier := fun y ↦ f y
      let hg : EFCarr L k B.carrier → D.carrier := fun y ↦ g y
      let hfg : EFCarr L k A.carrier → D.carrier := fun y ↦ (efCoext f ≫ g) y
      apply congrArg Sum.inl
      apply Subtype.ext
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        have hi : i < w.1.length := by
          simpa using hi₁
        change (efCoextList hfg w)[i] =
          (efCoextList hg ⟨efCoextList hf w, efCoextList_ne_nil hf w,
            efCoextList_length_le hf w⟩)[i]
        simp only [efCoextList, List.getElem_ofFn, efWordTake]
        apply congrArg (fun z ↦ g z)
        apply congrArg Sum.inl
        apply Subtype.ext
        exact (efCoextList_take hf w hi).symm

/-- Object action of `efKleisliComonad L k`. -/
@[simp] theorem efKleisliComonad_obj (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) :
    (efKleisliComonad.{u, v, w} L k).obj A = efObj L k A :=
  rfl

/-- Counit component of `efKleisliComonad L k`. -/
@[simp] theorem efKleisliComonad_counit (L : Language.{u, v}) [L.IsRelationalWithConstants]
    (k : ℕ) (A : Struc.{max u w} L) :
    (efKleisliComonad.{u, v, w} L k).counit A = efCounit L k A :=
  rfl

/-- Coextension action of `efKleisliComonad L k`. -/
@[simp] theorem efKleisliComonad_coext (L : Language.{u, v}) [L.IsRelationalWithConstants]
    (k : ℕ) {A B : Struc.{max u w} L} (f : efObj L k A ⟶ B) :
    (efKleisliComonad.{u, v, w} L k).coext f = efCoext f :=
  rfl

/-- The `k`-round Ehrenfeucht–Fraïssé comonad `E_k` on `Struc.{max u w} L`. -/
def efComonad (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ) :
    Comonad (Struc.{max u w} L) :=
  (efKleisliComonad.{u, v, w} L k).toComonad

/-- Unfolding identity for `efComonad`. -/
theorem efComonad_def (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ) :
    efComonad.{u, v, w} L k = (efKleisliComonad.{u, v, w} L k).toComonad :=
  rfl

/-- Object action of `efComonad L k`. -/
@[simp] theorem efComonad_obj (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) :
    (efComonad L k).obj A = efObj L k A :=
  rfl

/-- Counit component of `efComonad L k`. -/
@[simp] theorem efComonad_ε (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) :
    (efComonad L k).ε.app A = efCounit L k A :=
  rfl

/-- Counit evaluation of `efComonad L k` on a nonempty play word. -/
theorem efComonad_ε_inl (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) (w : EFWord k A.carrier) :
    (efComonad L k).ε.app A (Sum.inl w) = w.1.getLast w.2.1 :=
  rfl

/-- Counit evaluation of `efComonad L k` on a constant symbol. -/
theorem efComonad_ε_inr (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) (c : L.Constants) :
    (efComonad L k).ε.app A (Sum.inr ⟨c⟩) = Structure.funMap (L := L) c Fin.elim0 :=
  rfl

/-- Morphism action of `efComonad L k` on a constant symbol. -/
theorem efComonad_map_inr (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    {A B : Struc.{max u w} L} (m : A ⟶ B) (c : L.Constants) :
    (efComonad L k).map m (Sum.inr ⟨c⟩) = Sum.inr ⟨c⟩ :=
  rfl

/-- Morphism action of `efComonad L k` on a nonempty play word maps the word entrywise by `m`. -/
theorem efComonad_map_inl (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    {A B : Struc.{max u w} L} (m : A ⟶ B) (w : EFWord k A.carrier) :
    (efComonad L k).map m (Sum.inl w) =
      Sum.inl ⟨w.1.map m, mt List.map_eq_nil_iff.mp w.2.1,
        by simpa only [List.length_map] using w.2.2⟩ := by
  change efCoext (efCounit L k A ≫ m) (Sum.inl w) = _
  apply congrArg Sum.inl
  apply Subtype.ext
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hi : i < w.1.length := by simpa using hi₂
    change (efCoextList (fun y : EFCarr L k A.carrier ↦ (efCounit L k A ≫ m) y) w)[i] =
      (w.1.map m)[i]
    simp only [efCoextList, efWordTake, List.getElem_ofFn, List.getElem_map]
    change (efCounit L k A ≫ m) (Sum.inl ⟨w.1.take (i + 1),
      list_take_succ_ne_nil hi, list_take_succ_length_le w.2.2⟩) = m w.1[i]
    exact congrArg m (list_take_succ_getLast hi)

/-- Comultiplication component of `efComonad L k`. -/
@[simp] theorem efComonad_δ (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) :
    (efComonad L k).δ.app A = efCoext (𝟙 (efObj L k A)) :=
  rfl

/-- Comultiplication evaluation of `efComonad L k` on a constant symbol. -/
theorem efComonad_δ_inr (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) (c : L.Constants) :
    (efComonad L k).δ.app A (Sum.inr ⟨c⟩) = Sum.inr ⟨c⟩ :=
  rfl

/-- Comultiplication evaluation of `efComonad L k` on a nonempty play word lists all nonempty
prefixes of the word. -/
theorem efComonad_δ_inl (L : Language.{u, v}) [L.IsRelationalWithConstants] (k : ℕ)
    (A : Struc.{max u w} L) (w : EFWord k A.carrier) :
    (efComonad L k).δ.app A (Sum.inl w) =
      Sum.inl ⟨efCoextList (fun y : EFCarr L k A.carrier ↦ (𝟙 (efObj L k A)) y) w,
        efCoextList_ne_nil (fun y : EFCarr L k A.carrier ↦ (𝟙 (efObj L k A)) y) w,
        efCoextList_length_le (fun y : EFCarr L k A.carrier ↦ (𝟙 (efObj L k A)) y) w⟩ :=
  rfl

/-- The Ehrenfeucht–Fraïssé comonad `efComonad L k` preserves strong injective homomorphisms. -/
theorem efComonad_preserves_strongInjective (L : Language.{u, v}) [L.IsRelationalWithConstants]
    (k : ℕ) {A B : Struc.{max u w} L} {m : A ⟶ B} (hm : strongInjectiveHom L m) :
    strongInjectiveHom L ((efComonad L k).map m) := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ h
    cases x₁ with
    | inr c₁ =>
      cases x₂ with
      | inr c₂ =>
        rcases c₁ with ⟨c₁⟩
        rcases c₂ with ⟨c₂⟩
        simp only [efComonad_map_inr] at h
        obtain rfl : c₁ = c₂ := ULift.up.inj (Sum.inr.inj h)
        rfl
      | inl w₂ =>
        rcases c₁ with ⟨c₁⟩
        simp only [efComonad_map_inr, efComonad_map_inl, reduceCtorEq] at h
    | inl w₁ =>
      cases x₂ with
      | inr c₂ =>
        rcases c₂ with ⟨c₂⟩
        simp only [efComonad_map_inl, efComonad_map_inr, reduceCtorEq] at h
      | inl w₂ =>
        simp only [efComonad_map_inl] at h
        have hl := congrArg Subtype.val (Sum.inl.inj h)
        exact congrArg Sum.inl (Subtype.ext (List.map_injective_iff.mpr hm.1 hl))
  · intro n R s hs
    refine ⟨fun i j w₁ w₂ hsi hsj ↦ ?_, ?_⟩
    · have hmi : ((efComonad L k).map m ∘ s) i =
          Sum.inl ⟨w₁.1.map m, mt List.map_eq_nil_iff.mp w₁.2.1,
            by simpa only [List.length_map] using w₁.2.2⟩ := by
        simp only [Function.comp_apply, hsi, efComonad_map_inl]
        rfl
      have hmj : ((efComonad L k).map m ∘ s) j =
          Sum.inl ⟨w₂.1.map m, mt List.map_eq_nil_iff.mp w₂.2.1,
            by simpa only [List.length_map] using w₂.2.2⟩ := by
        simp only [Function.comp_apply, hsj, efComonad_map_inl]
        rfl
      rcases hs.1 i j _ _ hmi hmj with h₁₂ | h₂₁
      · exact Or.inl (list_prefix_of_map_prefix hm.1 h₁₂)
      · exact Or.inr (list_prefix_of_map_prefix hm.1 h₂₁)
    · apply hm.2 R (efCounitFun ∘ s)
      have hcomp : m ∘ efCounitFun ∘ s = efCounitFun ∘ (efComonad L k).map m ∘ s := by
        funext i
        have hnat := ConcreteCategory.congr_hom ((efComonad L k).ε.naturality m) (s i)
        simp only [Functor.id_obj, Functor.id_map, efComonad_obj, efComonad_ε] at hnat
        exact hnat.symm
      rw [hcomp]
      exact hs.2

/-- The surjective–strong-injective proper factorisation system on `Struc.{max u w} L` lifts to
the Eilenberg–Moore category `(efComonad L k).Coalgebra`. -/
theorem isProperFactorizationSystem_efCoalgebra (L : Language.{u, v})
    [L.IsRelationalWithConstants] (k : ℕ) :
    PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization
      ((surjectiveHom.{u, v, max u w} L).inverseImage (efComonad.{u, v, w} L k).forget)
      ((strongInjectiveHom.{u, v, max u w} L).inverseImage (efComonad.{u, v, w} L k).forget) := by
  have := isProperFactorizationSystem_struc.{u, v, max u w} L
  exact Comonad.isProperFactorization_coalgebra
    (fun _ _ _ hm ↦ efComonad_preserves_strongInjective L k hm)

end EFComonad

/-! ### Forest partial order on `(efComonad L k).Coalgebra` -/

namespace EFCoalgebra

variable {L : Language.{u, v}} [L.IsRelationalWithConstants] {k : ℕ}

/-- An element `x` of an `(efComonad L k)`-coalgebra `α` is non-constant when `α.a x` is a
nonempty play word (`Sum.inl`) rather than a lifted constant symbol (`Sum.inr`). -/
def IsNonConst (α : (efComonad.{u, v, w} L k).Coalgebra) (x : α.A) : Prop :=
  (α.a x).isLeft

/-- Unfolding identity for `EFCoalgebra.IsNonConst`. -/
theorem isNonConst_def (α : (efComonad.{u, v, w} L k).Coalgebra) :
    IsNonConst α = fun x ↦ (α.a x).isLeft = true :=
  rfl

/-- Characterization of `EFCoalgebra.IsNonConst` via `Sum.inl`. -/
@[simp] theorem isNonConst_iff (α : (efComonad.{u, v, w} L k).Coalgebra) (x : α.A) :
    IsNonConst α x ↔ ∃ w : EFWord k α.A.carrier, α.a x = Sum.inl w := by
  unfold IsNonConst
  cases hx : α.a x with
  | inl w => exact ⟨fun _ ↦ ⟨w, rfl⟩, fun _ ↦ rfl⟩
  | inr c => simp

/-- Prefix order on non-constant elements of an `(efComonad L k)`-coalgebra `α`: `Le α x y`
holds when `α.a x = Sum.inl w₁` and `α.a y = Sum.inl w₂` with `w₁.1 <+: w₂.1`. -/
def Le (α : (efComonad.{u, v, w} L k).Coalgebra) (x y : α.A) : Prop :=
  ∃ w₁ w₂ : EFWord k α.A.carrier,
    α.a x = Sum.inl w₁ ∧ α.a y = Sum.inl w₂ ∧ w₁.1 <+: w₂.1

/-- Unfolding identity for `EFCoalgebra.Le`. -/
theorem le_def (α : (efComonad.{u, v, w} L k).Coalgebra) :
    Le α = fun x y ↦
      ∃ w₁ w₂ : EFWord k α.A.carrier,
        α.a x = Sum.inl w₁ ∧ α.a y = Sum.inl w₂ ∧ w₁.1 <+: w₂.1 :=
  rfl

/-- Characterization of `EFCoalgebra.Le`. -/
@[simp] theorem le_iff (α : (efComonad.{u, v, w} L k).Coalgebra) (x y : α.A) :
    Le α x y ↔
      ∃ w₁ w₂ : EFWord k α.A.carrier,
        α.a x = Sum.inl w₁ ∧ α.a y = Sum.inl w₂ ∧ w₁.1 <+: w₂.1 :=
  Iff.rfl

/-- The coalgebra structure map `α.a` is injective (since `α.a ≫ ε = 𝟙`). -/
theorem a_injective (α : (efComonad.{u, v, w} L k).Coalgebra) :
    Function.Injective α.a := by
  intro x y h
  have hx := ConcreteCategory.congr_hom α.counit x
  have hy := ConcreteCategory.congr_hom α.counit y
  simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hx hy
  rw [← hx, ← hy, h]

/-- Counit identity on a play word: if `α.a y = Sum.inl w`, then `w.1.getLast w.2.1 = y`. -/
theorem getLast_snd_eq (α : (efComonad.{u, v, w} L k).Coalgebra) {y : α.A}
    {w : EFWord k α.A.carrier} (hy : α.a y = Sum.inl w) :
    w.1.getLast w.2.1 = y := by
  have hc := ConcreteCategory.congr_hom α.counit y
  simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hc
  rw [hy, efComonad_ε_inl] at hc
  exact hc

/-- Counit identity on a constant: if `α.a x = Sum.inr ⟨c⟩`, then `x = c^α`. -/
theorem eq_const_of_a_inr (α : (efComonad.{u, v, w} L k).Coalgebra) {x : α.A}
    {c : L.Constants} (hx : α.a x = Sum.inr ⟨c⟩) :
    x = Structure.funMap (L := L) c Fin.elim0 := by
  have hc := ConcreteCategory.congr_hom α.counit x
  simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hc
  rw [hx, efComonad_ε_inr] at hc
  exact hc.symm

/-- The structure map `α.a` sends every interpreted constant `c^α` to `Sum.inr ⟨c⟩`. -/
theorem a_const (α : (efComonad.{u, v, w} L k).Coalgebra) (c : L.Constants) :
    α.a (Structure.funMap (L := L) c Fin.elim0) = Sum.inr ⟨c⟩ :=
  hom_const α.a c

/-- An element of `α.A` fails to be non-constant iff it is the interpretation of a constant
symbol. -/
theorem not_isNonConst_iff_exists_const (α : (efComonad.{u, v, w} L k).Coalgebra) (x : α.A) :
    ¬ IsNonConst α x ↔ ∃ c : L.Constants, x = Structure.funMap (L := L) c Fin.elim0 := by
  constructor
  · intro h
    cases hx : α.a x with
    | inl w => exact (h ((isNonConst_iff α x).mpr ⟨w, hx⟩)).elim
    | inr c =>
      rcases c with ⟨c⟩
      exact ⟨c, eq_const_of_a_inr α hx⟩
  · rintro ⟨c, rfl⟩
    rw [isNonConst_iff, a_const]
    rintro ⟨w, hw⟩
    cases hw

/-- Coassociativity on play words: if `α.a y = Sum.inl w`, then for every `i < w.1.length`,
`α.a w.1[i]` is the `(i + 1)`-element prefix of `w`. -/
theorem a_getElem (α : (efComonad.{u, v, w} L k).Coalgebra) {y : α.A}
    {w : EFWord k α.A.carrier} (hy : α.a y = Sum.inl w) {i : ℕ} (hi : i < w.1.length) :
    α.a w.1[i] = Sum.inl (efWordTake w hi) := by
  let hid : EFCarr L k α.A.carrier → (efObj L k α.A).carrier :=
    fun z ↦ (𝟙 (efObj L k α.A)) z
  have hca := ConcreteCategory.congr_hom α.coassoc y
  simp only [CategoryTheory.comp_apply] at hca
  rw [hy, efComonad_δ_inl, efComonad_map_inl] at hca
  have hlist : efCoextList hid w = w.1.map α.a :=
    congrArg Subtype.val (Sum.inl.inj hca)
  have hi₁ : i < (efCoextList hid w).length := by
    rw [efCoextList_length]
    exact hi
  have hi₂ : i < (w.1.map α.a).length := by
    rw [List.length_map]
    exact hi
  have hget : (efCoextList hid w)[i]'hi₁ = (w.1.map α.a)[i]'hi₂ := by
    simp only [hlist]
    rfl
  simp only [efCoextList, List.getElem_ofFn, List.getElem_map] at hget
  exact hget.symm

/-- Every play word occurring in the image of `α.a` has pairwise distinct entries. -/
theorem nodup_of_a_inl (α : (efComonad.{u, v, w} L k).Coalgebra) {y : α.A}
    {w : EFWord k α.A.carrier} (hy : α.a y = Sum.inl w) :
    w.1.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have ha := congrArg α.a hij
  rw [a_getElem α hy hi, a_getElem α hy hj] at ha
  have htake : w.1.take (i + 1) = w.1.take (j + 1) := congrArg Subtype.val (Sum.inl.inj ha)
  have hlen := congrArg List.length htake
  simp only [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi),
    Nat.min_eq_left (Nat.succ_le_of_lt hj)] at hlen
  apply Fin.ext
  dsimp only
  omega

/-- The left argument of `EFCoalgebra.Le` is non-constant. -/
theorem isNonConst_left_of_le {α : (efComonad.{u, v, w} L k).Coalgebra} {x y : α.A}
    (h : Le α x y) : IsNonConst α x := by
  rcases h with ⟨w₁, _, hx, _, _⟩
  exact (isNonConst_iff α x).mpr ⟨w₁, hx⟩

/-- The right argument of `EFCoalgebra.Le` is non-constant. -/
theorem isNonConst_right_of_le {α : (efComonad.{u, v, w} L k).Coalgebra} {x y : α.A}
    (h : Le α x y) : IsNonConst α y := by
  rcases h with ⟨_, w₂, _, hy, _⟩
  exact (isNonConst_iff α y).mpr ⟨w₂, hy⟩

/-- `EFCoalgebra.Le α` is reflexive on non-constant elements. -/
theorem le_refl {α : (efComonad.{u, v, w} L k).Coalgebra} {x : α.A}
    (hx : IsNonConst α x) : Le α x x := by
  obtain ⟨w, hw⟩ := (isNonConst_iff α x).mp hx
  exact ⟨w, w, hw, hw, List.prefix_refl _⟩

/-- `EFCoalgebra.Le α` is transitive. -/
theorem le_trans {α : (efComonad.{u, v, w} L k).Coalgebra} {x y z : α.A}
    (hxy : Le α x y) (hyz : Le α y z) : Le α x z := by
  rcases hxy with ⟨w₁, w₂, hx, hy₁, h12⟩
  rcases hyz with ⟨w₂', w₃, hy₂, hz, h23⟩
  have heq : w₂ = w₂' := Sum.inl.inj (hy₁.symm.trans hy₂)
  subst heq
  exact ⟨w₁, w₃, hx, hz, h12.trans h23⟩

/-- `EFCoalgebra.Le α` is antisymmetric. -/
theorem le_antisymm {α : (efComonad.{u, v, w} L k).Coalgebra} {x y : α.A}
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

/-- Forest property: predecessors of any element `z` in `EFCoalgebra.Le α` are linearly
ordered. -/
theorem le_total_of_le {α : (efComonad.{u, v, w} L k).Coalgebra} {x y z : α.A}
    (hxz : Le α x z) (hyz : Le α y z) : Le α x y ∨ Le α y x := by
  rcases hxz with ⟨w₁, w₃, hx, hz₁, h13⟩
  rcases hyz with ⟨w₂, w₃', hy, hz₂, h23⟩
  have h3 : w₃ = w₃' := Sum.inl.inj (hz₁.symm.trans hz₂)
  subst h3
  rcases list_prefix_or_prefix_of_prefixes h13 h23 with h12 | h21
  · exact Or.inl ⟨w₁, w₂, hx, hy, h12⟩
  · exact Or.inr ⟨w₂, w₁, hy, hx, h21⟩

/-- Membership in the play word `w.1` of `y` coincides precisely with being a predecessor of `y`
in `EFCoalgebra.Le α`. -/
theorem mem_iff_le (α : (efComonad.{u, v, w} L k).Coalgebra) {x y : α.A}
    {w : EFWord k α.A.carrier} (hy : α.a y = Sum.inl w) :
    x ∈ w.1 ↔ Le α x y := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨efWordTake w hi, w, a_getElem α hy hi, hy, List.take_prefix (i + 1) w.1⟩
  · rintro ⟨w₁, w₂, hx, hy', hpre⟩
    cases Sum.inl.inj (hy'.symm.trans hy)
    have hpos : 0 < w₁.1.length := List.length_pos_of_ne_nil w₁.2.1
    have hlt : w₁.1.length - 1 < w.1.length := by
      have := hpre.length_le
      omega
    have ha := a_getElem α hy hlt
    have hsub : w₁.1.length - 1 + 1 = w₁.1.length := Nat.sub_add_cancel hpos
    have htake : w.1.take (w₁.1.length - 1 + 1) = w₁.1 := by
      rw [hsub, list_take_eq_of_prefix hpre (_root_.le_refl _), List.take_length]
    have ha' : α.a w.1[w₁.1.length - 1] = α.a x := by
      rw [ha, hx]
      exact congrArg Sum.inl (Subtype.ext htake)
    have heq : w.1[w₁.1.length - 1] = x := a_injective α ha'
    rw [← heq]
    exact List.getElem_mem hlt

/-- Non-constant entries of any tuple related by a relation symbol `R` in a coalgebra `α` are
pairwise comparable in `EFCoalgebra.Le α`. -/
theorem le_or_le_of_relMap (α : (efComonad.{u, v, w} L k).Coalgebra) {n : ℕ}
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
theorem hom_a_apply {α β : (efComonad.{u, v, w} L k).Coalgebra} (f : α ⟶ β) (x : α.A) :
    β.a (f.f x) = (efComonad L k).map f.f (α.a x) := by
  have h := ConcreteCategory.congr_hom f.h x
  simp only [CategoryTheory.comp_apply] at h
  exact h.symm

/-- Every coalgebra morphism maps a play word `w` at `x` entrywise by `f.f`. -/
theorem hom_a_inl {α β : (efComonad.{u, v, w} L k).Coalgebra} (f : α ⟶ β) {x : α.A}
    {w : EFWord k α.A.carrier} (hx : α.a x = Sum.inl w) :
    β.a (f.f x) =
      Sum.inl ⟨w.1.map f.f, mt List.map_eq_nil_iff.mp w.2.1,
        by simpa only [List.length_map] using w.2.2⟩ := by
  rw [hom_a_apply, hx, efComonad_map_inl]

/-- Every coalgebra morphism preserves constants (`Sum.inr ⟨c⟩`). -/
theorem hom_a_inr {α β : (efComonad.{u, v, w} L k).Coalgebra} (f : α ⟶ β) {x : α.A}
    {c : L.Constants} (hx : α.a x = Sum.inr ⟨c⟩) :
    β.a (f.f x) = Sum.inr ⟨c⟩ := by
  rw [hom_a_apply, hx, efComonad_map_inr]

/-- Every coalgebra morphism both preserves and reflects `EFCoalgebra.IsNonConst`. -/
theorem hom_isNonConst_iff {α β : (efComonad.{u, v, w} L k).Coalgebra}
    (f : α ⟶ β) (x : α.A) :
    IsNonConst β (f.f x) ↔ IsNonConst α x := by
  cases hx : α.a x with
  | inl w =>
    rw [isNonConst_iff, isNonConst_iff, hom_a_inl f hx, hx]
    exact ⟨fun _ ↦ ⟨w, rfl⟩, fun _ ↦ ⟨_, rfl⟩⟩
  | inr c =>
    rcases c with ⟨c⟩
    rw [isNonConst_iff, isNonConst_iff, hom_a_inr f hx, hx]
    simp

/-- Every coalgebra morphism is monotone with respect to `EFCoalgebra.Le`. -/
theorem hom_le_of_le {α β : (efComonad.{u, v, w} L k).Coalgebra} (f : α ⟶ β) {x y : α.A}
    (h : Le α x y) : Le β (f.f x) (f.f y) := by
  rcases h with ⟨w₁, w₂, hx, hy, hpre⟩
  refine ⟨⟨w₁.1.map f.f, mt List.map_eq_nil_iff.mp w₁.2.1,
      by simpa only [List.length_map] using w₁.2.2⟩,
    ⟨w₂.1.map f.f, mt List.map_eq_nil_iff.mp w₂.2.1,
      by simpa only [List.length_map] using w₂.2.2⟩,
    hom_a_inl f hx, hom_a_inl f hy, hpre.map f.f⟩

/-- In the cofree coalgebra `(efComonad L k).cofree.obj A`, the coalgebra order
`EFCoalgebra.Le` on non-constant elements coincides with the prefix order on play words. -/
theorem cofree_le_iff (A : Struc.{max u w} L) (w₁ w₂ : EFWord k A.carrier) :
    Le ((efComonad.{u, v, w} L k).cofree.obj A) (Sum.inl w₁) (Sum.inl w₂) ↔
      w₁.1 <+: w₂.1 := by
  let hid : EFCarr L k A.carrier → ((efComonad.{u, v, w} L k).cofree.obj A).A.carrier :=
    fun z ↦ (𝟙 (efObj L k A)) z
  constructor
  · rintro ⟨u₁, u₂, hu₁, hu₂, hpre⟩
    have h1 : u₁ = ⟨efCoextList hid w₁, efCoextList_ne_nil hid w₁, efCoextList_length_le hid w₁⟩ :=
      Sum.inl.inj hu₁.symm
    have h2 : u₂ = ⟨efCoextList hid w₂, efCoextList_ne_nil hid w₂, efCoextList_length_le hid w₂⟩ :=
      Sum.inl.inj hu₂.symm
    subst h1
    subst h2
    have hpos : 0 < w₁.1.length := List.length_pos_of_ne_nil w₁.2.1
    have hlen : w₁.1.length ≤ w₂.1.length := by
      have hlen' := hpre.length_le
      rw [efCoextList_length, efCoextList_length] at hlen'
      exact hlen'
    have hlt₁ : w₁.1.length - 1 < (efCoextList hid w₁).length := by
      rw [efCoextList_length]
      omega
    have hlt₂ : w₁.1.length - 1 < (efCoextList hid w₂).length := by
      rw [efCoextList_length]
      omega
    obtain ⟨r, hr⟩ := hpre
    have hget : (efCoextList hid w₁)[w₁.1.length - 1]'hlt₁ =
        (efCoextList hid w₂)[w₁.1.length - 1]'hlt₂ := by
      have happ := List.getElem_append_left hlt₁ (bs := r) (h' := by rw [List.length_append]; omega)
      have hhr : efCoextList hid w₁ ++ r = efCoextList hid w₂ := hr
      simpa only [hhr] using happ.symm
    simp only [efCoextList, List.getElem_ofFn, efWordTake] at hget
    have hval := congrArg Subtype.val (Sum.inl.inj hget)
    dsimp only at hval
    have hsub : w₁.1.length - 1 + 1 = w₁.1.length := Nat.sub_add_cancel hpos
    rw [hsub, List.take_length] at hval
    rw [hval]
    exact List.take_prefix _ _
  · intro hpre
    exact ⟨⟨efCoextList hid w₁, efCoextList_ne_nil hid w₁, efCoextList_length_le hid w₁⟩,
      ⟨efCoextList hid w₂, efCoextList_ne_nil hid w₂, efCoextList_length_le hid w₂⟩,
      rfl, rfl, efCoextList_prefix hid hpre⟩

end EFCoalgebra

/-! ### Concrete non-vacuity witness on a two-element `Bool`-carried structure -/

section Witness

/-- Concrete non-vacuity witness on a two-element `Bool`-carried relational structure with one
constant and one binary relation (`x 0 ≠ x 1`) for `k = 2` rounds: in the cofree
`(efComonad L 2)`-coalgebra, there exist a constant `r` and three pairwise distinct non-constant
play words `w₁`, `w₂`, `w₃` such that `w₁ < w₂` strictly in the coalgebra prefix order, `w₁` and
`w₃` are incomparable, `R(w₁, w₂)` and `R(r, w₂)` hold, and `R(ε(w₁), ε(w₃))` holds in the base
structure whereas `R(w₁, w₃)` fails due to prefix-incomparability. -/
theorem efComonad_bool_witness :
    ∃ (L : Language.{0, 0}) (hL : L.IsRelationalWithConstants)
      (R : L.Relations 2) (A : Struc.{0} L)
      (r : ((@efComonad.{0, 0, 0} L hL 2).cofree.obj A).A)
      (w₁ w₂ w₃ : EFWord 2 A.carrier),
      A.carrier = Bool ∧
      ¬ EFCoalgebra.IsNonConst ((@efComonad.{0, 0, 0} L hL 2).cofree.obj A) r ∧
      EFCoalgebra.IsNonConst ((@efComonad.{0, 0, 0} L hL 2).cofree.obj A) (Sum.inl w₁) ∧
      EFCoalgebra.IsNonConst ((@efComonad.{0, 0, 0} L hL 2).cofree.obj A) (Sum.inl w₂) ∧
      EFCoalgebra.IsNonConst ((@efComonad.{0, 0, 0} L hL 2).cofree.obj A) (Sum.inl w₃) ∧
      w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
      EFCoalgebra.Le ((@efComonad.{0, 0, 0} L hL 2).cofree.obj A) (Sum.inl w₁) (Sum.inl w₂) ∧
      ¬ EFCoalgebra.Le ((@efComonad.{0, 0, 0} L hL 2).cofree.obj A) (Sum.inl w₂) (Sum.inl w₁) ∧
      ¬ EFCoalgebra.Le ((@efComonad.{0, 0, 0} L hL 2).cofree.obj A) (Sum.inl w₁) (Sum.inl w₃) ∧
      ¬ EFCoalgebra.Le ((@efComonad.{0, 0, 0} L hL 2).cofree.obj A) (Sum.inl w₃) (Sum.inl w₁) ∧
      Structure.RelMap (L := L) (M := ((@efComonad.{0, 0, 0} L hL 2).cofree.obj A).A)
        R (fun i : Fin 2 ↦ if i = 0 then Sum.inl w₁ else Sum.inl w₂) ∧
      Structure.RelMap (L := L) (M := ((@efComonad.{0, 0, 0} L hL 2).cofree.obj A).A)
        R (fun i : Fin 2 ↦ if i = 0 then r else Sum.inl w₂) ∧
      Structure.RelMap (L := L) (M := A) R (fun i : Fin 2 ↦
        if i = 0 then (@efComonad.{0, 0, 0} L hL 2).ε.app A (Sum.inl w₁)
        else (@efComonad.{0, 0, 0} L hL 2).ε.app A (Sum.inl w₃)) ∧
      ¬ Structure.RelMap (L := L) (M := ((@efComonad.{0, 0, 0} L hL 2).cofree.obj A).A)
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
  let α := (@efComonad.{0, 0, 0} L hL 2).cofree.obj A
  let r : α.A := Sum.inr ⟨PUnit.unit⟩
  let w₁ : EFWord 2 A.carrier := ⟨[false], by simp, by decide⟩
  let w₂ : EFWord 2 A.carrier := ⟨[false, true], by simp, by decide⟩
  let w₃ : EFWord 2 A.carrier := ⟨[true], by simp, by decide⟩
  have h12_pre : w₁.1 <+: w₂.1 := ⟨[true], rfl⟩
  have hle12 : EFCoalgebra.Le α (Sum.inl w₁) (Sum.inl w₂) :=
    (EFCoalgebra.cofree_le_iff A w₁ w₂).mpr h12_pre
  have hw12 : w₁ ≠ w₂ := fun h ↦ by
    have := congrArg (fun w : EFWord 2 A.carrier ↦ w.1.length) h
    simp [w₁, w₂] at this
  have hw13 : w₁ ≠ w₃ := fun h ↦ by
    have := congrArg Subtype.val h
    simp [w₁, w₃] at this
  have hw23 : w₂ ≠ w₃ := fun h ↦ by
    have := congrArg (fun w : EFWord 2 A.carrier ↦ w.1.length) h
    simp [w₂, w₃] at this
  have hnle21 : ¬ EFCoalgebra.Le α (Sum.inl w₂) (Sum.inl w₁) := fun h ↦
    hw12 (Sum.inl.inj (EFCoalgebra.le_antisymm hle12 h))
  have hnle13 : ¬ EFCoalgebra.Le α (Sum.inl w₁) (Sum.inl w₃) := by
    rw [EFCoalgebra.cofree_le_iff]
    rintro ⟨s, hs⟩
    simp [w₁, w₃] at hs
  have hnle31 : ¬ EFCoalgebra.Le α (Sum.inl w₃) (Sum.inl w₁) := by
    rw [EFCoalgebra.cofree_le_iff]
    rintro ⟨s, hs⟩
    simp [w₁, w₃] at hs
  have hrel12 :
      Structure.RelMap (L := L) (M := α.A) R
        (fun i : Fin 2 ↦ if i = 0 then Sum.inl w₁ else Sum.inl w₂) := by
    refine ⟨?_, ?_⟩
    · intro i j u₁ u₂ hu₁ hu₂
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp only [hi, hj, ↓reduceIte, Sum.inl.injEq] at hu₁ hu₂ <;>
        subst hu₁ <;> subst hu₂
      · exact Or.inl (List.prefix_refl _)
      · exact Or.inl h12_pre
      · exact Or.inr h12_pre
      · exact Or.inl (List.prefix_refl _)
    · change false ≠ true
      decide
  have hrelr2 :
      Structure.RelMap (L := L) (M := α.A) R
        (fun i : Fin 2 ↦ if i = 0 then r else Sum.inl w₂) := by
    refine ⟨?_, ?_⟩
    · intro i j u₁ u₂ hu₁ hu₂
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte, r, reduceCtorEq] at hu₁
      · by_cases hj : j = 0
        · simp only [hj, ↓reduceIte, r, reduceCtorEq] at hu₂
        · simp only [hi, hj, ↓reduceIte, Sum.inl.injEq] at hu₁ hu₂
          subst hu₁
          subst hu₂
          exact Or.inl (List.prefix_refl _)
    · change false ≠ true
      decide
  have hnot_rel13 :
      ¬ Structure.RelMap (L := L) (M := α.A) R
        (fun i : Fin 2 ↦ if i = 0 then Sum.inl w₁ else Sum.inl w₃) := by
    intro hrel
    rcases hrel.1 0 1 w₁ w₃ rfl rfl with h13 | h31
    · exact hnle13 ((EFCoalgebra.cofree_le_iff A w₁ w₃).mpr h13)
    · exact hnle31 ((EFCoalgebra.cofree_le_iff A w₃ w₁).mpr h31)
  refine ⟨L, hL, R, A, r, w₁, w₂, w₃, rfl, ?_, ?_, ?_, ?_, hw12, hw13, hw23,
    hle12, hnle21, hnle13, hnle31, hrel12, hrelr2, ?_, hnot_rel13⟩
  · rw [EFCoalgebra.isNonConst_iff]
    rintro ⟨w, hw⟩
    cases hw
  · exact (EFCoalgebra.isNonConst_iff α (Sum.inl w₁)).mpr
      ⟨⟨efCoextList (fun z : EFCarr L 2 A.carrier ↦ (𝟙 (efObj L 2 A)) z) w₁,
        efCoextList_ne_nil _ w₁, efCoextList_length_le _ w₁⟩, rfl⟩
  · exact (EFCoalgebra.isNonConst_iff α (Sum.inl w₂)).mpr
      ⟨⟨efCoextList (fun z : EFCarr L 2 A.carrier ↦ (𝟙 (efObj L 2 A)) z) w₂,
        efCoextList_ne_nil _ w₂, efCoextList_length_le _ w₂⟩, rfl⟩
  · exact (EFCoalgebra.isNonConst_iff α (Sum.inl w₃)).mpr
      ⟨⟨efCoextList (fun z : EFCarr L 2 A.carrier ↦ (𝟙 (efObj L 2 A)) z) w₃,
        efCoextList_ne_nil _ w₃, efCoextList_length_le _ w₃⟩, rfl⟩
  · change false ≠ true
    decide

end Witness

end FirstOrder.Language

