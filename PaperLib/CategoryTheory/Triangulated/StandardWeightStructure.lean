module

public import PaperLib.CategoryTheory.Exact.WeakIdempotent
public import PaperLib.CategoryTheory.Triangulated.WeightStructure
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic

import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.Algebra.Homology.Embedding.StupidTrunc
import TauCeti.CategoryTheory.Triangulated.FullSubcategory

/-! # Standard Weight Structure on the Bounded Homotopy Category

This module formalizes Bondarko–Vostokov's standard bounded weight structure on the bounded homotopy
category `TauCeti.HomotopyCategory.Bounded A` of a weakly idempotent complete additive category `A`:

1. **Retract stripping (`isStrictlyGE_of_homotopyRetract`, `isStrictlyLE_of_homotopyRetract`)**:
   when `A` is weakly idempotent complete, a cochain complex `K` strictly bounded below by `a` that
   is a homotopy retract of a complex `L` strictly `≥ 0` is homotopy equivalent to a complex
   strictly `≥ 0` (preserving any strict upper bound of `K`), and dually for strictly `≤ 0`. In
   `TauCeti.HomotopyCategory.Bounded A`, this yields retract stability of `stdGe A` and `stdLe A`.
2. **Standard weight structure (`standardWeightStructure`, `standardWeightStructure_isBounded`)**:
   the pair `(stdGe A, stdLe A)` of bounded complexes homotopy equivalent to complexes supported in
   degrees `≥ 0` and `≤ 0` respectively forms a bounded weight structure on
   `TauCeti.HomotopyCategory.Bounded A`, using brutal truncations for weight decompositions.
3. **Core identification (`standardWeightStructure_core_eq_essImage`)**: the core of
   `standardWeightStructure A` equals `(HomotopyCategory.Bounded.singleFunctor A 0).essImage`,
   so `(singleFunctor A 0).essImage` is stable under retracts in `HomotopyCategory.Bounded A`
   whenever `A` is weakly idempotent complete (`isStableUnderRetracts_singleFunctor_essImage`).
4. **Concrete `[Nontrivial]` witness on `FGModuleCat.{0} ℚ`**:
   `standardWeightStructure (FGModuleCat.{0} ℚ)` is a bounded weight structure with nonzero object
   `fgModuleCatRatSingleObj` in its core whose shift by `1` lies outside `ge` and outside `core`.

## Main declarations

- `CategoryTheory.Triangulated.stdGe`, `CategoryTheory.Triangulated.stdGe_iff`,
  `CategoryTheory.Triangulated.stdLe`, `CategoryTheory.Triangulated.stdLe_iff`.
- `CategoryTheory.Triangulated.isStrictlyGE_of_homotopyRetract`,
  `CategoryTheory.Triangulated.isStrictlyLE_of_homotopyRetract`,
  `CategoryTheory.Triangulated.isStableUnderRetracts_stdGe`,
  `CategoryTheory.Triangulated.isStableUnderRetracts_stdLe`.
- `CategoryTheory.Triangulated.hom_eq_zero_of_stdGe_of_stdLe`,
  `CategoryTheory.Triangulated.exists_triangle_std`,
  `CategoryTheory.Triangulated.standardWeightStructure`,
  `CategoryTheory.Triangulated.standardWeightStructure_ge`,
  `CategoryTheory.Triangulated.standardWeightStructure_le`,
  `CategoryTheory.Triangulated.standardWeightStructure_isBounded`,
  `CategoryTheory.Triangulated.standardWeightStructure_core_eq_essImage`,
  `CategoryTheory.Triangulated.isStableUnderRetracts_singleFunctor_essImage`.
- `CategoryTheory.Triangulated.instNontrivialHomotopyCategoryBoundedFGModuleCatRat`,
  `CategoryTheory.Triangulated.fgModuleCatRatSingleObj`,
  `CategoryTheory.Triangulated.not_isZero_fgModuleCatRatSingleObj`,
  `CategoryTheory.Triangulated.fgModuleCatRatSingleObj_mem_core`,
  `CategoryTheory.Triangulated.not_ge_shift_fgModuleCatRatSingleObj`,
  `CategoryTheory.Triangulated.not_mem_core_shift_fgModuleCatRatSingleObj`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Triangulated

open Category Limits Preadditive ZeroObject Pretriangulated TauCeti
open PaperLib.CategoryTheory (IsWeaklyIdempotentComplete)

section RetractStripping

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A]
  [IsWeaklyIdempotentComplete A]

private lemma stripLeftStep {K L : CochainComplex A ℤ} (a : ℤ) (ha : a < 0)
    [K.IsStrictlyGE a] [L.IsStrictlyGE 0] (f : K ⟶ L) (g : L ⟶ K) (h : Homotopy (f ≫ g) (𝟙 K)) :
    ∃ K' : CochainComplex A ℤ, K'.IsStrictlyGE (a + 1) ∧
      (∀ b : ℤ, K.IsStrictlyLE b → K'.IsStrictlyLE b) ∧ Nonempty (HomotopyEquiv K' K) := by
  have hcomp_a : (f ≫ g).f a = 0 := by
    rw [HomologicalComplex.comp_f,
      (L.isZero_of_isStrictlyGE 0 a (by omega)).eq_of_tgt (f.f a) 0, zero_comp]
  have hprev_a : prevD a h.hom = 0 := by
    rw [prevD_eq h.hom (by simp : (ComplexShape.up ℤ).Rel (a - 1) a),
      (K.isZero_of_isStrictlyGE a (a - 1) (by omega)).eq_of_src (K.d (a - 1) a) 0, comp_zero]
  have hdnext_a : dNext a h.hom = K.d a (a + 1) ≫ h.hom (a + 1) a :=
    dNext_eq h.hom (by simp : (ComplexShape.up ℤ).Rel a (a + 1))
  have hsplit : K.d a (a + 1) ≫ (-h.hom (a + 1) a) = 𝟙 (K.X a) := by
    have hc := h.comm a
    rw [hcomp_a, hprev_a, hdnext_a, HomologicalComplex.id_f, add_zero] at hc
    rw [Preadditive.comp_neg, neg_eq_iff_add_eq_zero]
    exact hc.symm
  have : IsSplitMono (K.d a (a + 1)) := ⟨⟨-h.hom (a + 1) a, hsplit⟩⟩
  obtain ⟨C, q, hq, ⟨sp⟩⟩ :=
    IsWeaklyIdempotentComplete.exists_splitting_of_isSplitMono (K.d a (a + 1))
  let X' : ℤ → A := fun i ↦ if i = a then 0 else if i = a + 1 then C else K.X i
  have hX'_a : X' a = 0 := ite_eq_left rfl
  have hX'_a1 : X' (a + 1) = C := by
    dsimp [X']
    rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hX'_other : ∀ {i : ℤ}, i ≠ a → i ≠ a + 1 → X' i = K.X i := fun h1 h2 ↦ by
    dsimp [X']
    rw [ite_eq_right h1, ite_eq_right h2]
  let toK_f : ∀ i : ℤ, X' i ⟶ K.X i := fun i ↦
    if h1 : i = a then 0
    else if h2 : i = a + 1 then eqToHom (h2 ▸ hX'_a1) ≫ sp.s ≫ eqToHom (by rw [h2])
    else eqToHom (hX'_other h1 h2)
  let fromK_f : ∀ i : ℤ, K.X i ⟶ X' i := fun i ↦
    if h1 : i = a then 0
    else if h2 : i = a + 1 then eqToHom (by rw [h2]) ≫ q ≫ eqToHom (h2 ▸ hX'_a1).symm
    else eqToHom (hX'_other h1 h2).symm
  have htoK_a : toK_f a = 0 := dite_eq_left rfl
  have hfromK_a : fromK_f a = 0 := dite_eq_left rfl
  have htoK_a1 : toK_f (a + 1) = eqToHom hX'_a1 ≫ sp.s := by
    dsimp [toK_f]
    rw [dite_eq_right (by omega), dite_eq_left rfl]
    simp
  have hfromK_a1 : fromK_f (a + 1) = q ≫ eqToHom hX'_a1.symm := by
    dsimp [fromK_f]
    rw [dite_eq_right (by omega), dite_eq_left rfl]
    simp
  have htoK_other : ∀ {i : ℤ} (h1 : i ≠ a) (h2 : i ≠ a + 1),
      toK_f i = eqToHom (hX'_other h1 h2) := fun h1 h2 ↦ by
    dsimp [toK_f]
    rw [dite_eq_right h1, dite_eq_right h2]
  have hfromK_other : ∀ {i : ℤ} (h1 : i ≠ a) (h2 : i ≠ a + 1),
      fromK_f i = eqToHom (hX'_other h1 h2).symm := fun h1 h2 ↦ by
    dsimp [fromK_f]
    rw [dite_eq_right h1, dite_eq_right h2]
  have hto_from : ∀ i : ℤ, toK_f i ≫ fromK_f i = 𝟙 (X' i) := fun i ↦ by
    by_cases h1 : i = a
    · rw [h1, htoK_a, zero_comp]
      have hz : IsZero (X' a) := (isZero_zero A).of_iso (eqToIso hX'_a)
      exact hz.eq_of_src _ _
    · by_cases h2 : i = a + 1
      · rw [h2, htoK_a1, hfromK_a1, Category.assoc, ← Category.assoc sp.s, sp.s_g,
          Category.id_comp, eqToHom_trans, eqToHom_refl]
      · rw [htoK_other h1 h2, hfromK_other h1 h2, eqToHom_trans, eqToHom_refl]
  have hfrom_to_other : ∀ {i : ℤ}, i ≠ a → i ≠ a + 1 → fromK_f i ≫ toK_f i = 𝟙 (K.X i) :=
    fun h1 h2 ↦ by rw [hfromK_other h1 h2, htoK_other h1 h2, eqToHom_trans, eqToHom_refl]
  have hfrom_to_a1 : fromK_f (a + 1) ≫ toK_f (a + 1) = q ≫ sp.s := by
    rw [hfromK_a1, htoK_a1, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  let K' : CochainComplex A ℤ :=
    { X := X'
      d := fun i j ↦ toK_f i ≫ K.d i j ≫ fromK_f j
      shape := fun i j hij ↦ by rw [K.shape i j hij, zero_comp, comp_zero]
      d_comp_d' := fun i j k hij hjk ↦ by
        simp only [ComplexShape.up_Rel] at hij hjk
        by_cases hj1 : j = a
        · rw [hj1, hfromK_a]
          simp only [comp_zero, zero_comp]
        · by_cases hj2 : j = a + 1
          · have hi : i = a := by omega
            rw [hi, htoK_a]
            simp only [zero_comp]
          · rw [Category.assoc, Category.assoc, ← Category.assoc (fromK_f j),
              hfrom_to_other hj1 hj2, Category.id_comp, K.d_comp_d_assoc, zero_comp, comp_zero] }
  let toK : K' ⟶ K :=
    { f := toK_f
      comm' := fun i j hij ↦ by
        simp only [ComplexShape.up_Rel] at hij
        dsimp [K']
        by_cases hj1 : j = a
        · rw [hj1, htoK_a, comp_zero,
            (K.isZero_of_isStrictlyGE a i (by omega)).eq_of_src (K.d i a) 0, comp_zero]
        · by_cases hj2 : j = a + 1
          · have hi : i = a := by omega
            rw [hi, htoK_a]
            simp only [zero_comp]
          · rw [Category.assoc, Category.assoc, hfrom_to_other hj1 hj2, Category.comp_id] }
  let fromK : K ⟶ K' :=
    { f := fromK_f
      comm' := fun i j hij ↦ by
        simp only [ComplexShape.up_Rel] at hij
        dsimp [K']
        by_cases hi1 : i = a
        · have hj : j = a + 1 := by omega
          rw [hi1, hj, hfromK_a, zero_comp, hfromK_a1, ← Category.assoc, hq, zero_comp]
        · by_cases hi2 : i = a + 1
          · have hj : j = a + 2 := by omega
            rw [hi2, hj, ← Category.assoc, hfrom_to_a1, sp.g_s, Preadditive.sub_comp,
              Category.id_comp, Category.assoc, K.d_comp_d_assoc, zero_comp, comp_zero, sub_zero]
          · rw [← Category.assoc, hfrom_to_other hi1 hi2, Category.id_comp] }
  have hhom_inv : toK ≫ fromK = 𝟙 K' := by
    ext i
    exact hto_from i
  let ho_hom : ∀ i j : ℤ, K.X i ⟶ K.X j := fun i j ↦
    if hi : i = a + 1 then
      if hj : j = a then eqToHom (by rw [hi]) ≫ (-sp.r) ≫ eqToHom (by rw [hj]) else 0
    else 0
  have ho_hom_self : ho_hom (a + 1) a = -sp.r := by
    dsimp [ho_hom]
    simp
  have ho_hom_zero : ∀ {i j : ℤ}, (i ≠ a + 1 ∨ j ≠ a) → ho_hom i j = 0 := fun {i j} hij ↦ by
    dsimp [ho_hom]
    rcases hij with hi | hj
    · rw [dite_eq_right hi]
    · by_cases hi : i = a + 1
      · rw [dite_eq_left hi, dite_eq_right hj]
      · rw [dite_eq_right hi]
  let ho : Homotopy (fromK ≫ toK) (𝟙 K) :=
    { hom := ho_hom
      zero := fun i j hij ↦ by
        simp only [ComplexShape.up_Rel] at hij
        exact ho_hom_zero (by by_cases hi : i = a + 1 <;> [right; left] <;> omega)
      comm := fun i ↦ by
        rw [dNext_eq _ (by simp : (ComplexShape.up ℤ).Rel i (i + 1)),
          prevD_eq _ (by simp : (ComplexShape.up ℤ).Rel (i - 1) i),
          HomologicalComplex.comp_f, HomologicalComplex.id_f]
        dsimp [fromK, toK]
        by_cases hi1 : i = a
        · rw [hi1, hfromK_a, htoK_a, comp_zero, ho_hom_self, ho_hom_zero (Or.inl (by omega)),
            zero_comp, add_zero, Preadditive.comp_neg, sp.f_r, neg_add_cancel]
        · by_cases hi2 : i = a + 1
          · have hsub : a + 1 - 1 = a := by omega
            rw [hi2, hsub, hfrom_to_a1, ho_hom_zero (Or.inl (by omega)), ho_hom_self, comp_zero,
              zero_add, Preadditive.neg_comp, sp.g_s]
            abel
          · rw [hfrom_to_other hi1 hi2, ho_hom_zero (Or.inl (by omega)), ho_hom_zero (Or.inl hi2),
              comp_zero, zero_comp, add_zero, zero_add] }
  have hK'ge : K'.IsStrictlyGE (a + 1) := (K'.isStrictlyGE_iff (a + 1)).2 fun i hi ↦ by
    by_cases h1 : i = a
    · rw [h1]
      exact (isZero_zero A).of_iso (eqToIso hX'_a)
    · have h2 : i ≠ a + 1 := by omega
      exact (K.isZero_of_isStrictlyGE a i (by omega)).of_iso (eqToIso (hX'_other h1 h2))
  have hK'le : ∀ b : ℤ, K.IsStrictlyLE b → K'.IsStrictlyLE b := fun b hb ↦
    (K'.isStrictlyLE_iff b).2 fun i hi ↦ by
      by_cases h1 : i = a
      · rw [h1]
        exact (isZero_zero A).of_iso (eqToIso hX'_a)
      · by_cases h2 : i = a + 1
        · rw [h2]
          have hz : IsZero (K.X (a + 1)) := K.isZero_of_isStrictlyLE b (a + 1) (by omega)
          have hC : IsZero C := (IsZero.iff_id_eq_zero _).2
            (by rw [← sp.s_g, hz.eq_of_tgt sp.s 0, zero_comp])
          exact hC.of_iso (eqToIso hX'_a1)
        · exact (K.isZero_of_isStrictlyLE b i hi).of_iso (eqToIso (hX'_other h1 h2))
  exact ⟨K', hK'ge, hK'le, ⟨⟨toK, fromK, Homotopy.ofEq hhom_inv, ho⟩⟩⟩

private lemma stripRightStep {K L : CochainComplex A ℤ} (b : ℤ) (hb : 0 < b)
    [K.IsStrictlyLE b] [L.IsStrictlyLE 0] (f : K ⟶ L) (g : L ⟶ K) (h : Homotopy (f ≫ g) (𝟙 K)) :
    ∃ K' : CochainComplex A ℤ, K'.IsStrictlyLE (b - 1) ∧
      (∀ a : ℤ, K.IsStrictlyGE a → K'.IsStrictlyGE a) ∧ Nonempty (HomotopyEquiv K' K) := by
  have hcomp_b : (f ≫ g).f b = 0 := by
    rw [HomologicalComplex.comp_f,
      (L.isZero_of_isStrictlyLE 0 b (by omega)).eq_of_tgt (f.f b) 0, zero_comp]
  have hdnext_b : dNext b h.hom = 0 := by
    rw [dNext_eq h.hom (by simp : (ComplexShape.up ℤ).Rel b (b + 1)),
      (K.isZero_of_isStrictlyLE b (b + 1) (by omega)).eq_of_tgt (K.d b (b + 1)) 0, zero_comp]
  have hprev_b : prevD b h.hom = h.hom b (b - 1) ≫ K.d (b - 1) b :=
    prevD_eq h.hom (by simp : (ComplexShape.up ℤ).Rel (b - 1) b)
  have hsplit : (-h.hom b (b - 1)) ≫ K.d (b - 1) b = 𝟙 (K.X b) := by
    have hc := h.comm b
    rw [hcomp_b, hdnext_b, hprev_b, HomologicalComplex.id_f, zero_add] at hc
    rw [Preadditive.neg_comp, neg_eq_iff_add_eq_zero]
    exact hc.symm
  have : IsSplitEpi (K.d (b - 1) b) := ⟨⟨-h.hom b (b - 1), hsplit⟩⟩
  obtain ⟨D, k, hk, ⟨sp⟩⟩ :=
    IsWeaklyIdempotentComplete.exists_splitting_of_isSplitEpi (K.d (b - 1) b)
  let X' : ℤ → A := fun i ↦ if i = b then 0 else if i = b - 1 then D else K.X i
  have hX'_b : X' b = 0 := ite_eq_left rfl
  have hX'_b1 : X' (b - 1) = D := by
    dsimp [X']
    rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hX'_other : ∀ {i : ℤ}, i ≠ b → i ≠ b - 1 → X' i = K.X i := fun h1 h2 ↦ by
    dsimp [X']
    rw [ite_eq_right h1, ite_eq_right h2]
  let toK_f : ∀ i : ℤ, X' i ⟶ K.X i := fun i ↦
    if h1 : i = b then 0
    else if h2 : i = b - 1 then eqToHom (h2 ▸ hX'_b1) ≫ k ≫ eqToHom (by rw [h2])
    else eqToHom (hX'_other h1 h2)
  let fromK_f : ∀ i : ℤ, K.X i ⟶ X' i := fun i ↦
    if h1 : i = b then 0
    else if h2 : i = b - 1 then eqToHom (by rw [h2]) ≫ sp.r ≫ eqToHom (h2 ▸ hX'_b1).symm
    else eqToHom (hX'_other h1 h2).symm
  have htoK_b : toK_f b = 0 := dite_eq_left rfl
  have hfromK_b : fromK_f b = 0 := dite_eq_left rfl
  have htoK_b1 : toK_f (b - 1) = eqToHom hX'_b1 ≫ k := by
    dsimp [toK_f]
    rw [dite_eq_right (by omega), dite_eq_left rfl]
    simp
  have hfromK_b1 : fromK_f (b - 1) = sp.r ≫ eqToHom hX'_b1.symm := by
    dsimp [fromK_f]
    rw [dite_eq_right (by omega), dite_eq_left rfl]
    simp
  have htoK_other : ∀ {i : ℤ} (h1 : i ≠ b) (h2 : i ≠ b - 1),
      toK_f i = eqToHom (hX'_other h1 h2) := fun h1 h2 ↦ by
    dsimp [toK_f]
    rw [dite_eq_right h1, dite_eq_right h2]
  have hfromK_other : ∀ {i : ℤ} (h1 : i ≠ b) (h2 : i ≠ b - 1),
      fromK_f i = eqToHom (hX'_other h1 h2).symm := fun h1 h2 ↦ by
    dsimp [fromK_f]
    rw [dite_eq_right h1, dite_eq_right h2]
  have hto_from : ∀ i : ℤ, toK_f i ≫ fromK_f i = 𝟙 (X' i) := fun i ↦ by
    by_cases h1 : i = b
    · rw [h1, htoK_b, zero_comp]
      have hz : IsZero (X' b) := (isZero_zero A).of_iso (eqToIso hX'_b)
      exact hz.eq_of_src _ _
    · by_cases h2 : i = b - 1
      · rw [h2, htoK_b1, hfromK_b1, Category.assoc, ← Category.assoc k, sp.f_r,
          Category.id_comp, eqToHom_trans, eqToHom_refl]
      · rw [htoK_other h1 h2, hfromK_other h1 h2, eqToHom_trans, eqToHom_refl]
  have hfrom_to_other : ∀ {i : ℤ}, i ≠ b → i ≠ b - 1 → fromK_f i ≫ toK_f i = 𝟙 (K.X i) :=
    fun h1 h2 ↦ by rw [hfromK_other h1 h2, htoK_other h1 h2, eqToHom_trans, eqToHom_refl]
  have hfrom_to_b1 : fromK_f (b - 1) ≫ toK_f (b - 1) = sp.r ≫ k := by
    rw [hfromK_b1, htoK_b1, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  let K' : CochainComplex A ℤ :=
    { X := X'
      d := fun i j ↦ toK_f i ≫ K.d i j ≫ fromK_f j
      shape := fun i j hij ↦ by rw [K.shape i j hij, zero_comp, comp_zero]
      d_comp_d' := fun i j k' hij hjk ↦ by
        simp only [ComplexShape.up_Rel] at hij hjk
        by_cases hj1 : j = b
        · rw [hj1, hfromK_b]
          simp only [comp_zero, zero_comp]
        · by_cases hj2 : j = b - 1
          · have hk' : k' = b := by omega
            rw [hk', hfromK_b]
            simp only [comp_zero]
          · rw [Category.assoc, Category.assoc, ← Category.assoc (fromK_f j),
              hfrom_to_other hj1 hj2, Category.id_comp, K.d_comp_d_assoc, zero_comp, comp_zero] }
  let toK : K' ⟶ K :=
    { f := toK_f
      comm' := fun i j hij ↦ by
        simp only [ComplexShape.up_Rel] at hij
        dsimp [K']
        by_cases hj1 : j = b
        · have hi : i = b - 1 := by omega
          rw [hi, hj1, htoK_b, comp_zero, htoK_b1, Category.assoc, hk, comp_zero]
        · by_cases hj2 : j = b - 1
          · have hrf : sp.r ≫ k = 𝟙 (K.X (b - 1)) - K.d (b - 1) b ≫ sp.s := sp.r_f
            rw [hj2, Category.assoc, Category.assoc, hfrom_to_b1, hrf, Preadditive.comp_sub,
              Category.comp_id, ← Category.assoc (K.d i (b - 1)), K.d_comp_d, zero_comp, sub_zero]
          · rw [Category.assoc, Category.assoc, hfrom_to_other hj1 hj2, Category.comp_id] }
  let fromK : K ⟶ K' :=
    { f := fromK_f
      comm' := fun i j hij ↦ by
        simp only [ComplexShape.up_Rel] at hij
        dsimp [K']
        by_cases hi1 : i = b
        · rw [hi1, hfromK_b, zero_comp,
            (K.isZero_of_isStrictlyLE b j (by omega)).eq_of_tgt (K.d b j) 0, zero_comp]
        · by_cases hi2 : i = b - 1
          · have hj : j = b := by omega
            rw [hi2, hj, hfromK_b]
            simp only [comp_zero]
          · rw [← Category.assoc, hfrom_to_other hi1 hi2, Category.id_comp] }
  have hhom_inv : toK ≫ fromK = 𝟙 K' := by
    ext i
    exact hto_from i
  let ho_hom : ∀ i j : ℤ, K.X i ⟶ K.X j := fun i j ↦
    if hi : i = b then
      if hj : j = b - 1 then eqToHom (by rw [hi]) ≫ (-sp.s) ≫ eqToHom (by rw [hj]) else 0
    else 0
  have ho_hom_self : ho_hom b (b - 1) = -sp.s := by
    dsimp [ho_hom]
    simp
  have ho_hom_zero : ∀ {i j : ℤ}, (i ≠ b ∨ j ≠ b - 1) → ho_hom i j = 0 := fun {i j} hij ↦ by
    dsimp [ho_hom]
    rcases hij with hi | hj
    · rw [dite_eq_right hi]
    · by_cases hi : i = b
      · rw [dite_eq_left hi, dite_eq_right hj]
      · rw [dite_eq_right hi]
  let ho : Homotopy (fromK ≫ toK) (𝟙 K) :=
    { hom := ho_hom
      zero := fun i j hij ↦ by
        simp only [ComplexShape.up_Rel] at hij
        exact ho_hom_zero (by by_cases hi : i = b <;> [right; left] <;> omega)
      comm := fun i ↦ by
        rw [dNext_eq _ (by simp : (ComplexShape.up ℤ).Rel i (i + 1)),
          prevD_eq _ (by simp : (ComplexShape.up ℤ).Rel (i - 1) i),
          HomologicalComplex.comp_f, HomologicalComplex.id_f]
        dsimp [fromK, toK]
        by_cases hi1 : i = b
        · rw [hi1, hfromK_b, htoK_b, comp_zero, ho_hom_zero (Or.inl (by omega)), ho_hom_self,
            comp_zero, zero_add, Preadditive.neg_comp, sp.s_g, neg_add_cancel]
        · by_cases hi2 : i = b - 1
          · have h1 : b - 1 + 1 = b := by omega
            have hrf : sp.r ≫ k = 𝟙 (K.X (b - 1)) - K.d (b - 1) b ≫ sp.s := sp.r_f
            rw [hi2, h1, hfrom_to_b1, ho_hom_self, ho_hom_zero (Or.inl (by omega)), zero_comp,
              add_zero, Preadditive.comp_neg, hrf]
            abel
          · have h1 : i + 1 ≠ b := fun h ↦ hi2 (by omega)
            rw [hfrom_to_other hi1 hi2, ho_hom_zero (Or.inl h1), ho_hom_zero (Or.inl hi1),
              comp_zero, zero_comp, add_zero, zero_add] }
  have hK'le : K'.IsStrictlyLE (b - 1) := (K'.isStrictlyLE_iff (b - 1)).2 fun i hi ↦ by
    by_cases h1 : i = b
    · rw [h1]
      exact (isZero_zero A).of_iso (eqToIso hX'_b)
    · have h2 : i ≠ b - 1 := by omega
      exact (K.isZero_of_isStrictlyLE b i (by omega)).of_iso (eqToIso (hX'_other h1 h2))
  have hK'ge : ∀ a : ℤ, K.IsStrictlyGE a → K'.IsStrictlyGE a := fun a ha ↦
    (K'.isStrictlyGE_iff a).2 fun i hi ↦ by
      by_cases h1 : i = b
      · rw [h1]
        exact (isZero_zero A).of_iso (eqToIso hX'_b)
      · by_cases h2 : i = b - 1
        · rw [h2]
          have hz : IsZero (K.X (b - 1)) := K.isZero_of_isStrictlyGE a (b - 1) (by omega)
          have hD : IsZero D := (IsZero.iff_id_eq_zero _).2
            (by rw [← sp.f_r, hz.eq_of_src sp.r 0, comp_zero])
          exact hD.of_iso (eqToIso hX'_b1)
        · exact (K.isZero_of_isStrictlyGE a i hi).of_iso (eqToIso (hX'_other h1 h2))
  exact ⟨K', hK'le, hK'ge, ⟨⟨toK, fromK, Homotopy.ofEq hhom_inv, ho⟩⟩⟩

/-- **Left retract stripping**: in a weakly idempotent complete additive category, if `K` is
strictly bounded below by `a` and is a homotopy retract of a complex `L` strictly `≥ 0`, then `K`
is homotopy equivalent to a complex strictly `≥ 0`, preserving all strict upper bounds of `K`. -/
theorem isStrictlyGE_of_homotopyRetract {K L : CochainComplex A ℤ} (a : ℤ)
    [K.IsStrictlyGE a] [L.IsStrictlyGE 0] (f : K ⟶ L) (g : L ⟶ K) (h : Homotopy (f ≫ g) (𝟙 K)) :
    ∃ K' : CochainComplex A ℤ, K'.IsStrictlyGE 0 ∧
      (∀ b : ℤ, K.IsStrictlyLE b → K'.IsStrictlyLE b) ∧ Nonempty (HomotopyEquiv K' K) := by
  suffices key : ∀ (n : ℕ) (a : ℤ) (K : CochainComplex A ℤ), (-a).toNat = n → K.IsStrictlyGE a →
      ∀ (f : K ⟶ L) (g : L ⟶ K), Homotopy (f ≫ g) (𝟙 K) →
      ∃ K' : CochainComplex A ℤ, K'.IsStrictlyGE 0 ∧
        (∀ b : ℤ, K.IsStrictlyLE b → K'.IsStrictlyLE b) ∧ Nonempty (HomotopyEquiv K' K) from
    key (-a).toNat a K rfl inferInstance f g h
  intro n
  induction n with
  | zero =>
    intro a K ha hKa _ _ _
    have h0a : 0 ≤ a := by omega
    exact ⟨K, K.isStrictlyGE_of_ge 0 a h0a, fun _ hb ↦ hb, ⟨HomotopyEquiv.refl K⟩⟩
  | succ n ih =>
    intro a K ha hKa f g h
    have ha0 : a < 0 := by omega
    obtain ⟨K₁, hK₁ge, hK₁le, ⟨e₁⟩⟩ := stripLeftStep a ha0 f g h
    have hret : Homotopy ((e₁.hom ≫ f) ≫ (g ≫ e₁.inv)) (𝟙 K₁) := by
      let h1 : Homotopy ((e₁.hom ≫ (f ≫ g)) ≫ e₁.inv) ((e₁.hom ≫ 𝟙 K) ≫ e₁.inv) :=
        (h.compLeft e₁.hom).compRight e₁.inv
      let h2 : Homotopy ((e₁.hom ≫ 𝟙 K) ≫ e₁.inv) (𝟙 K₁) :=
        (Homotopy.ofEq (by rw [Category.comp_id])).trans e₁.homotopyHomInvId
      exact (Homotopy.ofEq (by simp only [Category.assoc])).trans (h1.trans h2)
    obtain ⟨K', hK'ge, hK'le, ⟨e₂⟩⟩ :=
      ih (a + 1) K₁ (by omega) hK₁ge (e₁.hom ≫ f) (g ≫ e₁.inv) hret
    exact ⟨K', hK'ge, fun b hb ↦ hK'le b (hK₁le b hb), ⟨e₂.trans e₁⟩⟩

/-- **Right retract stripping**: in a weakly idempotent complete additive category, if `K` is
strictly bounded above by `b` and is a homotopy retract of a complex `L` strictly `≤ 0`, then `K`
is homotopy equivalent to a complex strictly `≤ 0`, preserving all strict lower bounds of `K`. -/
theorem isStrictlyLE_of_homotopyRetract {K L : CochainComplex A ℤ} (b : ℤ)
    [K.IsStrictlyLE b] [L.IsStrictlyLE 0] (f : K ⟶ L) (g : L ⟶ K) (h : Homotopy (f ≫ g) (𝟙 K)) :
    ∃ K' : CochainComplex A ℤ, K'.IsStrictlyLE 0 ∧
      (∀ a : ℤ, K.IsStrictlyGE a → K'.IsStrictlyGE a) ∧ Nonempty (HomotopyEquiv K' K) := by
  suffices key : ∀ (n : ℕ) (b : ℤ) (K : CochainComplex A ℤ), b.toNat = n → K.IsStrictlyLE b →
      ∀ (f : K ⟶ L) (g : L ⟶ K), Homotopy (f ≫ g) (𝟙 K) →
      ∃ K' : CochainComplex A ℤ, K'.IsStrictlyLE 0 ∧
        (∀ a : ℤ, K.IsStrictlyGE a → K'.IsStrictlyGE a) ∧ Nonempty (HomotopyEquiv K' K) from
    key b.toNat b K rfl inferInstance f g h
  intro n
  induction n with
  | zero =>
    intro b K hb hKb _ _ _
    have hb0 : b ≤ 0 := by omega
    exact ⟨K, K.isStrictlyLE_of_le b 0 hb0, fun _ ha ↦ ha, ⟨HomotopyEquiv.refl K⟩⟩
  | succ n ih =>
    intro b K hb hKb f g h
    have hb0 : 0 < b := by omega
    obtain ⟨K₁, hK₁le, hK₁ge, ⟨e₁⟩⟩ := stripRightStep b hb0 f g h
    have hret : Homotopy ((e₁.hom ≫ f) ≫ (g ≫ e₁.inv)) (𝟙 K₁) := by
      let h1 : Homotopy ((e₁.hom ≫ (f ≫ g)) ≫ e₁.inv) ((e₁.hom ≫ 𝟙 K) ≫ e₁.inv) :=
        (h.compLeft e₁.hom).compRight e₁.inv
      let h2 : Homotopy ((e₁.hom ≫ 𝟙 K) ≫ e₁.inv) (𝟙 K₁) :=
        (Homotopy.ofEq (by rw [Category.comp_id])).trans e₁.homotopyHomInvId
      exact (Homotopy.ofEq (by simp only [Category.assoc])).trans (h1.trans h2)
    obtain ⟨K', hK'le, hK'ge, ⟨e₂⟩⟩ :=
      ih (b - 1) K₁ (by omega) hK₁le (e₁.hom ≫ f) (g ≫ e₁.inv) hret
    exact ⟨K', hK'le, fun a ha ↦ hK'ge a (hK₁ge a ha), ⟨e₂.trans e₁⟩⟩

end RetractStripping

section StandardWeightStructure

section BasicPredicates

variable (A : Type u) [Category.{v} A] [Preadditive A]

/-- Objects of `TauCeti.HomotopyCategory.Bounded A` isomorphic to bounded complexes strictly
concentrated in degrees `≥ 0`. -/
def stdGe : ObjectProperty (HomotopyCategory.Bounded A) :=
  fun X ↦ ∃ K : CochainComplex.Bounded A, K.obj.IsStrictlyGE 0 ∧
    Nonempty (X ≅ (HomotopyCategory.Bounded.quotient A).obj K)

/-- Characterization of `stdGe`. -/
@[grind =]
theorem stdGe_iff (X : HomotopyCategory.Bounded A) :
    stdGe A X ↔ ∃ K : CochainComplex.Bounded A, K.obj.IsStrictlyGE 0 ∧
      Nonempty (X ≅ (HomotopyCategory.Bounded.quotient A).obj K) :=
  Iff.rfl

/-- Objects of `TauCeti.HomotopyCategory.Bounded A` isomorphic to bounded complexes strictly
concentrated in degrees `≤ 0`. -/
def stdLe : ObjectProperty (HomotopyCategory.Bounded A) :=
  fun X ↦ ∃ K : CochainComplex.Bounded A, K.obj.IsStrictlyLE 0 ∧
    Nonempty (X ≅ (HomotopyCategory.Bounded.quotient A).obj K)

/-- Characterization of `stdLe`. -/
@[grind =]
theorem stdLe_iff (X : HomotopyCategory.Bounded A) :
    stdLe A X ↔ ∃ K : CochainComplex.Bounded A, K.obj.IsStrictlyLE 0 ∧
      Nonempty (X ≅ (HomotopyCategory.Bounded.quotient A).obj K) :=
  Iff.rfl

private lemma bounded_shift_of_bounded {K : CochainComplex A ℤ}
    (hK : CochainComplex.bounded A K) (n : ℤ) : CochainComplex.bounded A (K⟦n⟧) := by
  obtain ⟨a, b, ha, hb⟩ := (CochainComplex.bounded_iff A K).1 hK
  exact (CochainComplex.bounded_iff A (K⟦n⟧)).2
    ⟨a - n, b - n, K.isStrictlyGE_shift a n (a - n) (by omega),
      K.isStrictlyLE_shift b n (b - n) (by omega)⟩

private lemma iso_quotient_shift_of_iso {X : HomotopyCategory.Bounded A}
    {K : CochainComplex.Bounded A} (e : X ≅ (HomotopyCategory.Bounded.quotient A).obj K) (n : ℤ) :
    Nonempty (X⟦n⟧ ≅ (HomotopyCategory.Bounded.quotient A).obj
      ⟨K.obj⟦n⟧, bounded_shift_of_bounded A K.property n⟩) := by
  let K' : CochainComplex.Bounded A := ⟨K.obj⟦n⟧, bounded_shift_of_bounded A K.property n⟩
  have h1 : (HomotopyCategory.Bounded.ι A).obj (X⟦n⟧) ≅
      ((HomotopyCategory.Bounded.ι A).obj X)⟦n⟧ :=
    ((HomotopyCategory.Bounded.ι A).commShiftIso n).app X
  have h2 : ((HomotopyCategory.Bounded.ι A).obj X)⟦n⟧ ≅
      ((_root_.HomotopyCategory.quotient A (.up ℤ)).obj K.obj)⟦n⟧ :=
    (shiftFunctor (_root_.HomotopyCategory A (.up ℤ)) n).mapIso
      ((HomotopyCategory.Bounded.ι A).mapIso e ≪≫
        eqToIso (HomotopyCategory.Bounded.quotient_obj_obj A K))
  have h3 : ((_root_.HomotopyCategory.quotient A (.up ℤ)).obj K.obj)⟦n⟧ ≅
      (HomotopyCategory.Bounded.ι A).obj ((HomotopyCategory.Bounded.quotient A).obj K') :=
    eqToIso ((_root_.HomotopyCategory.shift_quotient_obj K.obj n).trans
      (HomotopyCategory.Bounded.quotient_obj_obj A K').symm)
  exact ⟨(HomotopyCategory.Bounded.fullyFaithfulι A).preimageIso (h1 ≪≫ h2 ≪≫ h3)⟩

/-- `stdGe A` is closed under negative shifts `⟦-1⟧`. -/
instance instIsStableUnderShiftByStdGe : (stdGe A).IsStableUnderShiftBy (-1 : ℤ) where
  le_shift X := by
    rintro ⟨K, hKge, ⟨e⟩⟩
    have hge1 : (K.obj⟦(-1 : ℤ)⟧).IsStrictlyGE 1 :=
      K.obj.isStrictlyGE_shift 0 (-1) 1 (by omega)
    exact ⟨⟨K.obj⟦(-1 : ℤ)⟧, bounded_shift_of_bounded A K.property (-1)⟩,
      (K.obj⟦(-1 : ℤ)⟧).isStrictlyGE_of_ge 0 1 (by omega), iso_quotient_shift_of_iso A e (-1)⟩

/-- `stdLe A` is closed under positive shifts `⟦1⟧`. -/
instance instIsStableUnderShiftByStdLe : (stdLe A).IsStableUnderShiftBy (1 : ℤ) where
  le_shift X := by
    rintro ⟨K, hKle, ⟨e⟩⟩
    have hle1 : (K.obj⟦(1 : ℤ)⟧).IsStrictlyLE (-1) :=
      K.obj.isStrictlyLE_shift 0 1 (-1) (by omega)
    exact ⟨⟨K.obj⟦(1 : ℤ)⟧, bounded_shift_of_bounded A K.property 1⟩,
      (K.obj⟦(1 : ℤ)⟧).isStrictlyLE_of_le (-1) 0 (by omega), iso_quotient_shift_of_iso A e 1⟩

private lemma quotient_obj_as_eq (X : HomotopyCategory.Bounded A) :
    (_root_.HomotopyCategory.quotient A (.up ℤ)).obj X.obj.as = X.obj := by
  rcases X with ⟨⟨_⟩, _⟩
  rfl

private lemma bounded_as (X : HomotopyCategory.Bounded A) :
    CochainComplex.bounded A X.obj.as := by
  rw [← TauCeti.HomotopyCategory.bounded_quotient_obj_iff, quotient_obj_as_eq A X]
  exact X.property

private noncomputable def iso_bounded_quotient_of_homotopyEquiv {X : HomotopyCategory.Bounded A}
    {K' : CochainComplex A ℤ} (hK' : CochainComplex.bounded A K')
    (e : HomotopyEquiv K' X.obj.as) :
    X ≅ (HomotopyCategory.Bounded.quotient A).obj ⟨K', hK'⟩ :=
  let K'_bd : CochainComplex.Bounded A := ⟨K', hK'⟩
  let h1 : (HomotopyCategory.Bounded.ι A).obj X ≅
      (_root_.HomotopyCategory.quotient A (.up ℤ)).obj X.obj.as :=
    eqToIso (quotient_obj_as_eq A X).symm
  let h2 : (_root_.HomotopyCategory.quotient A (.up ℤ)).obj X.obj.as ≅
      (HomotopyCategory.Bounded.ι A).obj ((HomotopyCategory.Bounded.quotient A).obj K'_bd) :=
    (_root_.HomotopyCategory.isoOfHomotopyEquiv e).symm ≪≫
      eqToIso (HomotopyCategory.Bounded.quotient_obj_obj A K'_bd).symm
  (HomotopyCategory.Bounded.fullyFaithfulι A).preimageIso (h1 ≪≫ h2)

private lemma homotopyRetract_of_retract {X Y : HomotopyCategory.Bounded A} (r : Retract X Y)
    {L : CochainComplex.Bounded A} (eY : Y ≅ (HomotopyCategory.Bounded.quotient A).obj L) :
    ∃ (f : X.obj.as ⟶ L.obj) (g : L.obj ⟶ X.obj.as),
      Nonempty (Homotopy (f ≫ g) (𝟙 X.obj.as)) := by
  let eX0 : (_root_.HomotopyCategory.quotient A (.up ℤ)).obj X.obj.as ≅
      (HomotopyCategory.Bounded.ι A).obj X :=
    eqToIso (quotient_obj_as_eq A X)
  let eY0 : (HomotopyCategory.Bounded.ι A).obj Y ≅
      (_root_.HomotopyCategory.quotient A (.up ℤ)).obj L.obj :=
    (HomotopyCategory.Bounded.ι A).mapIso eY ≪≫
      eqToIso (HomotopyCategory.Bounded.quotient_obj_obj A L)
  let r0 : Retract ((_root_.HomotopyCategory.quotient A (.up ℤ)).obj X.obj.as)
      ((_root_.HomotopyCategory.quotient A (.up ℤ)).obj L.obj) :=
    { i := eX0.hom ≫ (HomotopyCategory.Bounded.ι A).map r.i ≫ eY0.hom
      r := eY0.inv ≫ (HomotopyCategory.Bounded.ι A).map r.r ≫ eX0.inv
      retract := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
          r.retract, Functor.map_id, Category.id_comp, Iso.hom_inv_id] }
  obtain ⟨f, hf⟩ := (_root_.HomotopyCategory.quotient A (.up ℤ)).map_surjective r0.i
  obtain ⟨g, hg⟩ := (_root_.HomotopyCategory.quotient A (.up ℤ)).map_surjective r0.r
  exact ⟨f, g, ⟨_root_.HomotopyCategory.homotopyOfEq _ _
    (by rw [Functor.map_comp, hf, hg, r0.retract, Functor.map_id])⟩⟩

/-- Weight orthogonality for `(stdGe A, stdLe A)`: every morphism `X ⟶ Y⟦1⟧` with `stdGe A X`
and `stdLe A Y` is zero. -/
theorem hom_eq_zero_of_stdGe_of_stdLe {X Y : HomotopyCategory.Bounded A}
    (hX : stdGe A X) (hY : stdLe A Y) (f : X ⟶ Y⟦(1 : ℤ)⟧) : f = 0 := by
  obtain ⟨K, hKge, ⟨eX⟩⟩ := hX
  obtain ⟨L, hLle, ⟨eY⟩⟩ := hY
  have hL1 : (L.obj⟦(1 : ℤ)⟧).IsStrictlyLE (-1) :=
    L.obj.isStrictlyLE_shift 0 1 (-1) (by omega)
  let e1 : (_root_.HomotopyCategory.quotient A (.up ℤ)).obj K.obj ≅
      (HomotopyCategory.Bounded.ι A).obj X :=
    eqToIso (HomotopyCategory.Bounded.quotient_obj_obj A K).symm ≪≫
      (HomotopyCategory.Bounded.ι A).mapIso eX.symm
  let e2 : (HomotopyCategory.Bounded.ι A).obj (Y⟦(1 : ℤ)⟧) ≅
      (_root_.HomotopyCategory.quotient A (.up ℤ)).obj (L.obj⟦(1 : ℤ)⟧) :=
    ((HomotopyCategory.Bounded.ι A).commShiftIso (1 : ℤ)).app Y ≪≫
      (shiftFunctor (_root_.HomotopyCategory A (.up ℤ)) (1 : ℤ)).mapIso
        ((HomotopyCategory.Bounded.ι A).mapIso eY ≪≫
          eqToIso (HomotopyCategory.Bounded.quotient_obj_obj A L)) ≪≫
      eqToIso (_root_.HomotopyCategory.shift_quotient_obj L.obj 1)
  let f0 : (_root_.HomotopyCategory.quotient A (.up ℤ)).obj K.obj ⟶
      (_root_.HomotopyCategory.quotient A (.up ℤ)).obj (L.obj⟦(1 : ℤ)⟧) :=
    e1.hom ≫ (HomotopyCategory.Bounded.ι A).map f ≫ e2.hom
  obtain ⟨φ, hφ⟩ := (_root_.HomotopyCategory.quotient A (.up ℤ)).map_surjective f0
  have hφ0 : φ = 0 := by
    ext i
    by_cases hi : i < 0
    · exact (K.obj.isZero_of_isStrictlyGE 0 i hi).eq_of_src _ _
    · exact ((L.obj⟦(1 : ℤ)⟧).isZero_of_isStrictlyLE (-1) i (by omega)).eq_of_tgt _ _
  have hf0 : e1.hom ≫ (HomotopyCategory.Bounded.ι A).map f ≫ e2.hom = 0 := by
    change f0 = 0
    rw [← hφ, hφ0, Functor.map_zero]
  have hmapf : (HomotopyCategory.Bounded.ι A).map f = 0 := by
    rw [← cancel_epi e1.hom, ← cancel_mono e2.hom, comp_zero, zero_comp]
    simpa [Category.assoc] using hf0
  exact (HomotopyCategory.Bounded.ι A).map_injective (by simpa using hmapf)

end BasicPredicates

section RetractClosure

variable (A : Type u) [Category.{v} A] [Preadditive A] [HasZeroObject A]
  [IsWeaklyIdempotentComplete A]

/-- When `A` is weakly idempotent complete, `stdGe A` is closed under retracts. -/
instance isStableUnderRetracts_stdGe : (stdGe A).IsStableUnderRetracts where
  of_retract {X Y} r := by
    rintro ⟨L, hLge, ⟨eY⟩⟩
    obtain ⟨a, b, ha, hb⟩ := HomotopyCategory.Bounded.exists_isStrictlyGE_isStrictlyLE X
    obtain ⟨f, g, ⟨hfg⟩⟩ := homotopyRetract_of_retract A r eY
    obtain ⟨K', hK'ge, hK'le, ⟨e'⟩⟩ := isStrictlyGE_of_homotopyRetract a f g hfg
    have hK'bd : CochainComplex.bounded A K' :=
      (CochainComplex.bounded_iff A K').2 ⟨0, b, hK'ge, hK'le b hb⟩
    exact ⟨⟨K', hK'bd⟩, hK'ge, ⟨iso_bounded_quotient_of_homotopyEquiv A hK'bd e'⟩⟩

/-- When `A` is weakly idempotent complete, `stdLe A` is closed under retracts. -/
instance isStableUnderRetracts_stdLe : (stdLe A).IsStableUnderRetracts where
  of_retract {X Y} r := by
    rintro ⟨L, hLle, ⟨eY⟩⟩
    obtain ⟨a, b, ha, hb⟩ := HomotopyCategory.Bounded.exists_isStrictlyGE_isStrictlyLE X
    obtain ⟨f, g, ⟨hfg⟩⟩ := homotopyRetract_of_retract A r eY
    obtain ⟨K', hK'le, hK'ge, ⟨e'⟩⟩ := isStrictlyLE_of_homotopyRetract b f g hfg
    have hK'bd : CochainComplex.bounded A K' :=
      (CochainComplex.bounded_iff A K').2 ⟨a, 0, hK'ge a ha, hK'le⟩
    exact ⟨⟨K', hK'bd⟩, hK'le, ⟨iso_bounded_quotient_of_homotopyEquiv A hK'bd e'⟩⟩

end RetractClosure

section WeightStructureConstruction

variable (A : Type u) [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]

/-- Brutal-truncation weight decomposition: every object `X` of `TauCeti.HomotopyCategory.Bounded A`
fits into a distinguished triangle `A₀ ⟶ X ⟶ B₀⟦1⟧ ⟶ A₀⟦1⟧` with `stdGe A A₀` and `stdLe A B₀`.
-/
theorem exists_triangle_std (X : HomotopyCategory.Bounded A) :
    ∃ (A₀ B₀ : HomotopyCategory.Bounded A) (u : A₀ ⟶ X) (v : X ⟶ B₀⟦(1 : ℤ)⟧)
      (w : B₀⟦(1 : ℤ)⟧ ⟶ A₀⟦(1 : ℤ)⟧),
      Triangle.mk u v w ∈ distTriang (HomotopyCategory.Bounded A) ∧ stdGe A A₀ ∧ stdLe A B₀ := by
  let K : CochainComplex A ℤ := X.obj.as
  have hK := bounded_as A X
  obtain ⟨a, b, ha, hb⟩ := HomotopyCategory.Bounded.exists_isStrictlyGE_isStrictlyLE X
  let eGE := ComplexShape.embeddingUpIntGE (0 : ℤ)
  let eLE := ComplexShape.embeddingUpIntLE (-1 : ℤ)
  let K_ge : CochainComplex A ℤ := K.stupidTrunc eGE
  let K_le : CochainComplex A ℤ := K.stupidTrunc eLE
  have hK_ge : CochainComplex.bounded A K_ge :=
    (CochainComplex.bounded_iff A K_ge).2 ⟨0, b, inferInstance, inferInstance⟩
  have hK_le : CochainComplex.bounded A K_le :=
    (CochainComplex.bounded_iff A K_le).2 ⟨a, -1, inferInstance, inferInstance⟩
  have hzero : K.ιStupidTrunc eGE ≫ K.πStupidTrunc eLE = 0 := by
    ext i
    rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
    by_cases hi : i < 0
    · exact (K.isZero_stupidTrunc_X eGE i
        (by rw [ComplexShape.notMem_range_embeddingUpIntGE_iff]; exact hi)).eq_of_src _ _
    · exact (K.isZero_stupidTrunc_embeddingUpIntLE_X (-1) (by omega)).eq_of_tgt _ _
  let S : ShortComplex (CochainComplex A ℤ) :=
    ShortComplex.mk (K.ιStupidTrunc eGE) (K.πStupidTrunc eLE) hzero
  let σ : ∀ i : ℤ, (S.map (HomologicalComplex.eval A (.up ℤ) i)).Splitting := fun i ↦ by
    by_cases hi : 0 ≤ i
    · refine ShortComplex.Splitting.ofIsIsoOfIsZero _ ?_ ?_
      · dsimp [S]
        exact K.isIso_ιStupidTrunc_f eGE (i := i.natAbs) (by dsimp [eGE]; simp; omega)
      · dsimp [S]
        exact K.isZero_stupidTrunc_embeddingUpIntLE_X (-1) (by omega)
    · refine ShortComplex.Splitting.ofIsZeroOfIsIso _ ?_ ?_
      · dsimp [S]
        exact K.isZero_stupidTrunc_X eGE i
          (by rw [ComplexShape.notMem_range_embeddingUpIntGE_iff]; omega)
      · dsimp [S]
        exact K.isIso_πStupidTrunc_f eLE (i := (-1 - i).natAbs) (by
          dsimp [eLE]; simp [Int.natAbs_of_nonneg (by omega : 0 ≤ -1 - i)])
  let T₀ := CochainComplex.trianglehOfDegreewiseSplit S σ
  have hT₀ : T₀ ∈ distTriang (_root_.HomotopyCategory A (.up ℤ)) :=
    CochainComplex.trianglehOfDegreewiseSplit_distinguished S σ
  have h₁ : TauCeti.HomotopyCategory.bounded A T₀.obj₁ :=
    (TauCeti.HomotopyCategory.bounded_quotient_obj_iff K_ge).2 hK_ge
  have h₂ : TauCeti.HomotopyCategory.bounded A T₀.obj₂ :=
    (TauCeti.HomotopyCategory.bounded_quotient_obj_iff K).2 hK
  obtain ⟨T, hT, ⟨e⟩⟩ :=
    (TauCeti.HomotopyCategory.bounded A).exists_distTriang_mapTriangle_iso hT₀ h₁ h₂
  let K_ge_bd : CochainComplex.Bounded A := ⟨K_ge, hK_ge⟩
  let K_le_bd : CochainComplex.Bounded A := ⟨K_le, hK_le⟩
  have hA₀ : stdGe A T.obj₁ := by
    let e1 : (HomotopyCategory.Bounded.ι A).obj T.obj₁ ≅
        (HomotopyCategory.Bounded.ι A).obj ((HomotopyCategory.Bounded.quotient A).obj K_ge_bd) :=
      Triangle.π₁.mapIso e ≪≫ eqToIso (HomotopyCategory.Bounded.quotient_obj_obj A K_ge_bd).symm
    exact ⟨K_ge_bd, inferInstance, ⟨(HomotopyCategory.Bounded.fullyFaithfulι A).preimageIso e1⟩⟩
  let B₀ : HomotopyCategory.Bounded A := (T.obj₃)⟦(-1 : ℤ)⟧
  have hB₀ : stdLe A B₀ := by
    let e3 : (HomotopyCategory.Bounded.ι A).obj T.obj₃ ≅
        (_root_.HomotopyCategory.quotient A (.up ℤ)).obj K_le :=
      Triangle.π₃.mapIso e
    let K_le_shift : CochainComplex.Bounded A :=
      ⟨K_le⟦(-1 : ℤ)⟧, bounded_shift_of_bounded A hK_le (-1)⟩
    have hKleShift : K_le_shift.obj.IsStrictlyLE 0 :=
      K_le.isStrictlyLE_shift (-1) (-1) 0 (by omega)
    have hB0_iso : (HomotopyCategory.Bounded.ι A).obj B₀ ≅
        (HomotopyCategory.Bounded.ι A).obj ((HomotopyCategory.Bounded.quotient A).obj K_le_shift) :=
      ((HomotopyCategory.Bounded.ι A).commShiftIso (-1 : ℤ)).app T.obj₃ ≪≫
      (shiftFunctor (_root_.HomotopyCategory A (.up ℤ)) (-1 : ℤ)).mapIso e3 ≪≫
      eqToIso ((_root_.HomotopyCategory.shift_quotient_obj K_le (-1)).trans
        (HomotopyCategory.Bounded.quotient_obj_obj A K_le_shift).symm)
    exact ⟨K_le_shift, hKleShift, ⟨(HomotopyCategory.Bounded.fullyFaithfulι A).preimageIso hB0_iso⟩⟩
  let e2 : T.obj₂ ≅ X :=
    (HomotopyCategory.Bounded.fullyFaithfulι A).preimageIso
      (Triangle.π₂.mapIso e ≪≫ eqToIso (quotient_obj_as_eq A X))
  let e3 : T.obj₃ ≅ B₀⟦(1 : ℤ)⟧ := (shiftNegShift T.obj₃ (1 : ℤ)).symm
  let T' : Triangle (HomotopyCategory.Bounded A) :=
    Triangle.mk (T.mor₁ ≫ e2.hom) (e2.inv ≫ T.mor₂ ≫ e3.hom) (e3.inv ≫ T.mor₃)
  refine ⟨T.obj₁, B₀, T'.mor₁, T'.mor₂, T'.mor₃, ?_, hA₀, hB₀⟩
  refine Pretriangulated.isomorphic_distinguished _ hT _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) e2.symm e3.symm ?_ ?_ ?_
  · dsimp [T']
    simp
  · dsimp [T']
    simp
  · dsimp [T']
    simp

/-- **Bondarko–Vostokov Theorem 4.1**: the standard weight structure `(stdGe A, stdLe A)` on
`TauCeti.HomotopyCategory.Bounded A` for a weakly idempotent complete additive category `A`. -/
noncomputable def standardWeightStructure [IsWeaklyIdempotentComplete A] :
    WeightStructure (HomotopyCategory.Bounded A) where
  ge := stdGe A
  le := stdLe A
  isStableUnderRetracts_ge := isStableUnderRetracts_stdGe A
  isStableUnderRetracts_le := isStableUnderRetracts_stdLe A
  isStableUnderShiftBy_ge := instIsStableUnderShiftByStdGe A
  isStableUnderShiftBy_le := instIsStableUnderShiftByStdLe A
  hom_eq_zero := fun _ _ hX hY f ↦ hom_eq_zero_of_stdGe_of_stdLe A hX hY f
  exists_triangle := exists_triangle_std A

@[simp]
theorem standardWeightStructure_ge [IsWeaklyIdempotentComplete A] :
    (standardWeightStructure A).ge = stdGe A := rfl

@[simp]
theorem standardWeightStructure_le [IsWeaklyIdempotentComplete A] :
    (standardWeightStructure A).le = stdLe A := rfl

/-- The standard weight structure on `TauCeti.HomotopyCategory.Bounded A` is bounded. -/
theorem standardWeightStructure_isBounded [IsWeaklyIdempotentComplete A] :
    (standardWeightStructure A).IsBounded := by
  intro X
  let K : CochainComplex A ℤ := X.obj.as
  have hK := bounded_as A X
  obtain ⟨a, b, ha, hb⟩ := HomotopyCategory.Bounded.exists_isStrictlyGE_isStrictlyLE X
  let m := max a b
  have hm : K.IsStrictlyLE m := K.isStrictlyLE_of_le b m (le_max_right a b)
  let eX : X ≅ (HomotopyCategory.Bounded.quotient A).obj ⟨K, hK⟩ :=
    (HomotopyCategory.Bounded.fullyFaithfulι A).preimageIso
      (eqToIso ((quotient_obj_as_eq A X).symm.trans
        (HomotopyCategory.Bounded.quotient_obj_obj A ⟨K, hK⟩).symm))
  refine ⟨a, m, le_max_left a b, ?_, ?_⟩
  · exact ⟨⟨K⟦a⟧, bounded_shift_of_bounded A hK a⟩,
      K.isStrictlyGE_shift a a 0 (add_zero a), iso_quotient_shift_of_iso A eX a⟩
  · exact ⟨⟨K⟦m⟧, bounded_shift_of_bounded A hK m⟩,
      K.isStrictlyLE_shift m m 0 (add_zero m), iso_quotient_shift_of_iso A eX m⟩

/-- When `A` is weakly idempotent complete, the core of `standardWeightStructure A` equals the
essential image of `TauCeti.HomotopyCategory.Bounded.singleFunctor A 0`. -/
theorem standardWeightStructure_core_eq_essImage [IsWeaklyIdempotentComplete A] :
    (standardWeightStructure A).core =
      (HomotopyCategory.Bounded.singleFunctor A 0).essImage := by
  ext X
  rw [WeightStructure.core_iff, standardWeightStructure_ge, standardWeightStructure_le]
  constructor
  · rintro ⟨⟨L, hLge, ⟨eL⟩⟩, ⟨K, hKle, ⟨eK⟩⟩⟩
    obtain ⟨a, b, ha, hb⟩ := (CochainComplex.bounded_iff A K.obj).1 K.property
    let eKL0 : (_root_.HomotopyCategory.quotient A (.up ℤ)).obj K.obj ≅
        (_root_.HomotopyCategory.quotient A (.up ℤ)).obj L.obj :=
      eqToIso (HomotopyCategory.Bounded.quotient_obj_obj A K).symm ≪≫
        (HomotopyCategory.Bounded.ι A).mapIso (eK.symm ≪≫ eL) ≪≫
        eqToIso (HomotopyCategory.Bounded.quotient_obj_obj A L)
    let he := _root_.HomotopyCategory.homotopyEquivOfIso eKL0
    obtain ⟨K', hK'ge, hK'le, ⟨e'⟩⟩ :=
      isStrictlyGE_of_homotopyRetract a he.hom he.inv he.homotopyHomInvId
    have hK'le0 : K'.IsStrictlyLE 0 := hK'le 0 hKle
    obtain ⟨M, ⟨eM⟩⟩ := K'.exists_iso_single 0
    have hX0 : (HomotopyCategory.Bounded.ι A).obj X ≅
        (HomotopyCategory.Bounded.ι A).obj ((HomotopyCategory.Bounded.singleFunctor A 0).obj M) :=
      (HomotopyCategory.Bounded.ι A).mapIso eK ≪≫
        eqToIso (HomotopyCategory.Bounded.quotient_obj_obj A K) ≪≫
        (_root_.HomotopyCategory.isoOfHomotopyEquiv e').symm ≪≫
        (_root_.HomotopyCategory.quotient A (.up ℤ)).mapIso eM ≪≫
        eqToIso (_root_.HomotopyCategory.quotient_obj_singleFunctors_obj A 0 M) ≪≫
        ((HomotopyCategory.Bounded.singleFunctorCompιIso A 0).symm.app M)
    exact ⟨M, ⟨((HomotopyCategory.Bounded.fullyFaithfulι A).preimageIso hX0).symm⟩⟩
  · rintro ⟨M, ⟨eM⟩⟩
    let S0 : CochainComplex A ℤ := (CochainComplex.singleFunctor A 0).obj M
    have hS0_bd : CochainComplex.bounded A S0 :=
      (CochainComplex.bounded_iff A S0).2 ⟨0, 0, inferInstance, inferInstance⟩
    let S0_bd : CochainComplex.Bounded A := ⟨S0, hS0_bd⟩
    have hX_iso : X ≅ (HomotopyCategory.Bounded.quotient A).obj S0_bd := by
      refine eM.symm ≪≫ (HomotopyCategory.Bounded.fullyFaithfulι A).preimageIso ?_
      exact ((HomotopyCategory.Bounded.singleFunctorCompιIso A 0).app M) ≪≫
        eqToIso ((_root_.HomotopyCategory.quotient_obj_singleFunctors_obj A 0 M).symm.trans
          (HomotopyCategory.Bounded.quotient_obj_obj A S0_bd).symm)
    exact ⟨⟨S0_bd, inferInstance, ⟨hX_iso⟩⟩, ⟨S0_bd, inferInstance, ⟨hX_iso⟩⟩⟩

/-- When `A` is weakly idempotent complete, `(singleFunctor A 0).essImage` is closed under retracts
in `TauCeti.HomotopyCategory.Bounded A`. -/
instance isStableUnderRetracts_singleFunctor_essImage [IsWeaklyIdempotentComplete A] :
    (HomotopyCategory.Bounded.singleFunctor A 0).essImage.IsStableUnderRetracts := by
  rw [← standardWeightStructure_core_eq_essImage A]
  infer_instance

end WeightStructureConstruction

end StandardWeightStructure

section FGModuleCatRatWitness

private lemma fgModuleCatRat_not_isZero_of_single (h : IsZero
    ((_root_.HomotopyCategory.quotient (FGModuleCat.{0} ℚ) (.up ℤ)).obj
      ((CochainComplex.singleFunctor (FGModuleCat.{0} ℚ) 0).obj (FGModuleCat.of ℚ ℚ)))) :
    False := by
  obtain ⟨ho⟩ := (_root_.HomotopyCategory.isZero_quotient_obj_iff _).1 h
  have hc := ho.comm 0
  rw [dNext_eq _ (by simp : (ComplexShape.up ℤ).Rel 0 1),
    prevD_eq _ (by simp : (ComplexShape.up ℤ).Rel (-1) 0)] at hc
  simp only [CochainComplex.singleFunctor_obj_d, zero_comp, comp_zero, add_zero,
    HomologicalComplex.id_f, HomologicalComplex.zero_f] at hc
  have hzS : IsZero
      (((CochainComplex.singleFunctor (FGModuleCat.{0} ℚ) 0).obj (FGModuleCat.of ℚ ℚ)).X 0) :=
    (IsZero.iff_id_eq_zero _).2 hc
  have hzQ : IsZero (FGModuleCat.of ℚ ℚ) :=
    hzS.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (FGModuleCat.of ℚ ℚ)).symm
  have hsub : Subsingleton (FGModuleCat.of ℚ ℚ) := FGModuleCat.isZero_iff_subsingleton.1 hzQ
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)

/-- Canonical nonzero core object `ℚ[0]` in
`TauCeti.HomotopyCategory.Bounded (FGModuleCat.{0} ℚ)`. -/
noncomputable def fgModuleCatRatSingleObj :
    HomotopyCategory.Bounded (FGModuleCat.{0} ℚ) :=
  (HomotopyCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).obj (FGModuleCat.of ℚ ℚ)

/-- Definitional unfolding lemma for `fgModuleCatRatSingleObj`. -/
lemma fgModuleCatRatSingleObj_def :
    fgModuleCatRatSingleObj =
      (HomotopyCategory.Bounded.singleFunctor (FGModuleCat.{0} ℚ) 0).obj (FGModuleCat.of ℚ ℚ) :=
  rfl

/-- `fgModuleCatRatSingleObj` is nonzero in `TauCeti.HomotopyCategory.Bounded (FGModuleCat.{0} ℚ)`.
-/
theorem not_isZero_fgModuleCatRatSingleObj : ¬ IsZero fgModuleCatRatSingleObj := fun hZ ↦
  fgModuleCatRat_not_isZero_of_single <|
    ((HomotopyCategory.Bounded.ι (FGModuleCat.{0} ℚ)).map_isZero hZ).of_iso
      (eqToIso (_root_.HomotopyCategory.quotient_obj_singleFunctors_obj (FGModuleCat.{0} ℚ) 0
        (FGModuleCat.of ℚ ℚ)) ≪≫
        ((HomotopyCategory.Bounded.singleFunctorCompιIso (FGModuleCat.{0} ℚ) 0).symm.app
          (FGModuleCat.of ℚ ℚ)))

/-- `TauCeti.HomotopyCategory.Bounded (FGModuleCat.{0} ℚ)` is nontrivial. -/
instance instNontrivialHomotopyCategoryBoundedFGModuleCatRat :
    Nontrivial (HomotopyCategory.Bounded (FGModuleCat.{0} ℚ)) :=
  ⟨⟨0, fgModuleCatRatSingleObj, fun h ↦
    not_isZero_fgModuleCatRatSingleObj (h ▸ isZero_zero _)⟩⟩

/-- `fgModuleCatRatSingleObj` lies in the core of
`standardWeightStructure (FGModuleCat.{0} ℚ)`. -/
theorem fgModuleCatRatSingleObj_mem_core :
    (standardWeightStructure (FGModuleCat.{0} ℚ)).core fgModuleCatRatSingleObj := by
  rw [standardWeightStructure_core_eq_essImage]
  exact ⟨FGModuleCat.of ℚ ℚ, ⟨Iso.refl _⟩⟩

/-- `fgModuleCatRatSingleObj⟦1⟧` does not lie in `(standardWeightStructure (FGModuleCat.{0} ℚ)).ge`.
-/
theorem not_ge_shift_fgModuleCatRatSingleObj :
    ¬ (standardWeightStructure (FGModuleCat.{0} ℚ)).ge (fgModuleCatRatSingleObj⟦(1 : ℤ)⟧) := by
  intro hge
  have hid : 𝟙 (fgModuleCatRatSingleObj⟦(1 : ℤ)⟧) = 0 :=
    (standardWeightStructure (FGModuleCat.{0} ℚ)).hom_eq_zero hge
      fgModuleCatRatSingleObj_mem_core.2 _
  have hzShift : IsZero (fgModuleCatRatSingleObj⟦(1 : ℤ)⟧) :=
    (IsZero.iff_id_eq_zero _).2 hid
  have hz : IsZero fgModuleCatRatSingleObj :=
    ((shiftFunctor (HomotopyCategory.Bounded (FGModuleCat.{0} ℚ)) (-1 : ℤ)).map_isZero
      hzShift).of_iso (shiftShiftNeg fgModuleCatRatSingleObj 1).symm
  exact not_isZero_fgModuleCatRatSingleObj hz

/-- `fgModuleCatRatSingleObj⟦1⟧` does not lie in the core of
`standardWeightStructure (FGModuleCat.{0} ℚ)`. -/
theorem not_mem_core_shift_fgModuleCatRatSingleObj :
    ¬ (standardWeightStructure (FGModuleCat.{0} ℚ)).core (fgModuleCatRatSingleObj⟦(1 : ℤ)⟧) :=
  fun hcore ↦ not_ge_shift_fgModuleCatRatSingleObj hcore.1

end FGModuleCatRatWitness

end CategoryTheory.Triangulated
