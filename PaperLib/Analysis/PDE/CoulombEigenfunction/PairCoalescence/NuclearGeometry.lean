/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.PairGeometry

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Electron–Nucleus Coalescence Domains, Affine Isometry, and Uniqueness

This module extends `PairGeometry` to electron–nucleus coalescence (`x_j = R_l`, `j : Fin N`,
`l : Fin M`):

1. **Regular and diagonal domains**: `nuclearCoincidenceSetAt`, `nuclearRegularSet`,
   `nuclearDiagonalSet`, `isPathConnected_nuclearDiagonalSet`, `isPreconnected_nuclearDiagonalSet`.
2. **Coulomb splitting**: `nuclearChargeAt`, `coulombPotentialSmoothNuclear`,
   `coulombPotential_eq_smoothNuclear_add`, `analyticOnNhd_coulombPotentialSmoothNuclear`.
3. **Centering affine isometry and uniqueness**: `nuclearIsoEquiv` and
   `nuclearRepresentation_unique` / `nuclearRepresentation_unique_real`.
-/

@[expose] public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped RealInnerProductSpace

section NuclearCoalescenceGeometry

/-- The single-pair electron–nucleus coincidence hyperplane $\{\mathbf{x} : x_j = R_l\}$. -/
def nuclearCoincidenceSetAt {N : ℕ} (j : Fin N) {M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (l : Fin M) : Set (Config N) :=
  {x | x j = R l}

/-- The electron–nucleus regular domain $\mathsf{U}_{j,0}^{(l)}$ allowing coalescence $x_j = R_l$
(and any coincident nucleus $R_{l'} = R_l$) while excluding all other collisions. -/
def nuclearRegularSet {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (l : Fin M) : Set (Config N) :=
  {x | (∀ i l', R l' ≠ R l ∨ i ≠ j → x i ≠ R l') ∧ (∀ a b, a ≠ b → x a ≠ x b)}

/-- The electron–nucleus diagonal $\mathsf{U}_{j,0}^{(l, d)} =
\mathsf{U}_{j,0}^{(l)} \cap \{x_j = R_l\}$. -/
def nuclearDiagonalSet {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (l : Fin M) : Set (Config N) :=
  nuclearRegularSet R j l ∩ nuclearCoincidenceSetAt j R l

@[simp] theorem mem_nuclearCoincidenceSetAt {N M : ℕ} (j : Fin N)
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (l : Fin M) (x : Config N) :
    x ∈ nuclearCoincidenceSetAt j R l ↔ x j = R l := Iff.rfl

@[simp] theorem mem_nuclearRegularSet {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (l : Fin M) (x : Config N) :
    x ∈ nuclearRegularSet R j l ↔
      (∀ i l', R l' ≠ R l ∨ i ≠ j → x i ≠ R l') ∧ (∀ a b, a ≠ b → x a ≠ x b) := Iff.rfl

@[simp] theorem mem_nuclearDiagonalSet {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (l : Fin M) (x : Config N) :
    x ∈ nuclearDiagonalSet R j l ↔ x ∈ nuclearRegularSet R j l ∧ x j = R l := Iff.rfl

theorem isClosed_nuclearCoincidenceSetAt {N M : ℕ} (j : Fin N)
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (l : Fin M) :
    IsClosed (nuclearCoincidenceSetAt j R l) :=
  isClosed_eq (PiLp.continuous_apply 2 _ j) continuous_const

theorem isOpen_nuclearRegularSet {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (l : Fin M) : IsOpen (nuclearRegularSet R j l) := by
  rw [show nuclearRegularSet R j l =
      (⋂ i : Fin N, ⋂ l' : Fin M,
        if R l' ≠ R l ∨ i ≠ j then (nuclearCoincidenceSetAt i R l')ᶜ else univ) ∩
      (⋂ a : Fin N, ⋂ b : Fin N, if a ≠ b then (pairCoincidenceSet a b)ᶜ else univ) by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_nuclearRegularSet]
    refine and_congr (forall₂_congr fun i l' ↦ ?_) (forall₂_congr fun a b ↦ ?_)
    · by_cases hc : R l' ≠ R l ∨ i ≠ j <;> simp [hc]
    · by_cases hc : a ≠ b <;> simp [hc]]
  refine (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun l' ↦ ?_).inter
    (isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦ ?_)
  · split_ifs
    · exact (isClosed_nuclearCoincidenceSetAt i R l').isOpen_compl
    · exact isOpen_univ
  · split_ifs
    · exact (isClosed_pairCoincidenceSet a b).isOpen_compl
    · exact isOpen_univ

theorem regularSet_subset_nuclearRegularSet {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (j : Fin N) (l : Fin M) :
    regularSet N R ⊆ nuclearRegularSet R j l := fun x hx ↦ by
  rw [mem_regularSet] at hx
  rw [mem_nuclearRegularSet]
  exact ⟨fun i l' _ ↦ hx.1 i l', hx.2⟩

theorem volume_nuclearCoincidenceSetAt {N M : ℕ} (j : Fin N)
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (l : Fin M) :
    volume (nuclearCoincidenceSetAt j R l) = 0 :=
  measure_mono_null (fun x hx ↦ (mem_nuclearCoincidenceSet (R := R) x).mpr ⟨j, l, hx⟩)
    (volume_nuclearCoincidenceSet N R)

/-- Total nuclear charge concentrated at position `R l`. -/
def nuclearChargeAt {M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (l : Fin M) : ℝ :=
  ∑ l' : Fin M, if R l' = R l then Z l' else 0

@[simp] theorem nuclearChargeAt_eq_of_injective {M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} (hR : Function.Injective R) (Z : Fin M → ℝ)
    (l : Fin M) : nuclearChargeAt R Z l = Z l := by
  simp [nuclearChargeAt, hR.eq_iff]

/-- The Coulomb potential with the singular attraction at `x j = R l` omitted. -/
def coulombPotentialSmoothNuclear {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (j : Fin N) (l : Fin M) (x : Config N) : ℝ :=
  -(∑ l' : Fin M, ∑ i : Fin N, if R l' = R l ∧ i = j then 0 else Z l' / ‖x i - R l'‖) +
    ∑ a : Fin N, ∑ b : Fin N, if a < b then (1 : ℝ) / ‖x a - x b‖ else 0

theorem coulombPotentialSmoothNuclear_def {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (j : Fin N) (l : Fin M) (x : Config N) :
    coulombPotentialSmoothNuclear R Z j l x =
      -(∑ l' : Fin M, ∑ i : Fin N, if R l' = R l ∧ i = j then 0 else Z l' / ‖x i - R l'‖) +
        ∑ a : Fin N, ∑ b : Fin N, if a < b then (1 : ℝ) / ‖x a - x b‖ else 0 := by
  rw [coulombPotentialSmoothNuclear]

/-- Exact splitting
`coulombPotential = coulombPotentialSmoothNuclear + (-nuclearChargeAt) / ‖x j - R l‖`. -/
theorem coulombPotential_eq_smoothNuclear_add {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (j : Fin N) (l : Fin M)
    (x : Config N) :
    coulombPotential R Z x =
      coulombPotentialSmoothNuclear R Z j l x + (-nuclearChargeAt R Z l) / ‖x j - R l‖ := by
  rw [coulombPotential_def, coulombPotentialSmoothNuclear_def, nuclearChargeAt]
  have hsing : (∑ l' : Fin M, ∑ i : Fin N, Z l' / ‖x i - R l'‖) =
      (∑ l' : Fin M, ∑ i : Fin N, if R l' = R l ∧ i = j then 0 else Z l' / ‖x i - R l'‖) +
        (∑ l' : Fin M, if R l' = R l then Z l' else 0) / ‖x j - R l‖ := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    by_cases hl : R l' = R l
    · simp only [hl, ↓reduceIte, true_and]
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Z l' / ‖x i - R l‖) (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ if i = j then 0 else Z l' / ‖x i - R l‖)
          (Finset.mem_univ j)]
      simp only [↓reduceIte, zero_add]
      have hcongr : ∑ i ∈ Finset.univ.erase j, (if i = j then 0 else Z l' / ‖x i - R l‖) =
          ∑ i ∈ Finset.univ.erase j, Z l' / ‖x i - R l‖ :=
        Finset.sum_congr rfl fun i hi ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1
      rw [hcongr]
      ring
    · simp only [hl, ↓reduceIte, false_and, zero_div, add_zero]
  rw [hsing]; ring

/-- `coulombPotentialSmoothNuclear R Z j l` is real-analytic on `nuclearRegularSet R j l`. -/
theorem analyticOnNhd_coulombPotentialSmoothNuclear {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (j : Fin N) (l : Fin M) :
    AnalyticOnNhd ℝ (coulombPotentialSmoothNuclear R Z j l) (nuclearRegularSet R j l) := by
  intro x hx
  rw [mem_nuclearRegularSet] at hx
  let proj : Fin N → Config N →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun i ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) i
  have h1 : AnalyticAt ℝ (fun y : Config N ↦
      ∑ l' : Fin M, ∑ i : Fin N, if R l' = R l ∧ i = j then 0 else Z l' / ‖y i - R l'‖) x :=
    Finset.analyticAt_fun_sum _ fun l' _ ↦ Finset.analyticAt_fun_sum _ fun i _ ↦ by
      split_ifs with hcond
      · exact analyticAt_const
      · have hne : x i ≠ R l' := hx.1 i l' (not_and_or.mp hcond)
        have ha := (analyticAt_const (𝕜 := ℝ) (v := Z l') (x := x)).mul
          (analyticAt_inv_norm_sub ((proj i).analyticAt x |>.sub analyticAt_const)
            (sub_ne_zero.mpr hne))
        exact ha.congr (Eventually.of_forall fun y ↦ by simp [proj, div_eq_mul_inv])
  have h2 : AnalyticAt ℝ (fun y : Config N ↦
      ∑ a : Fin N, ∑ b : Fin N, if a < b then (1 : ℝ) / ‖y a - y b‖ else 0) x :=
    Finset.analyticAt_fun_sum _ fun a _ ↦ Finset.analyticAt_fun_sum _ fun b _ ↦ by
      split_ifs with hab
      · have ha := analyticAt_inv_norm_sub ((proj a).analyticAt x |>.sub ((proj b).analyticAt x))
          (sub_ne_zero.mpr (hx.2 a b hab.ne))
        exact ha.congr (Eventually.of_forall fun y ↦ by simp [proj, div_eq_mul_inv])
      · exact analyticAt_const
  rw [funext (coulombPotentialSmoothNuclear_def R Z j l)]
  exact (h1.neg.add h2).congr (Eventually.of_forall fun _ ↦ rfl)

/-- Equivalence between `Fin (N - 1)` and indices in `Fin N` distinct from `j`. -/
noncomputable def otherSingleEquiv {N : ℕ} (j : Fin N) :
    Fin (N - 1) ≃ {i : Fin N // i ≠ j} := by
  refine (Fintype.equivFinOfCardEq ?_).symm
  have heq : (Finset.univ.filter fun i : Fin N ↦ i ≠ j) = Finset.univ \ {j} := by
    ext i; simp
  rw [Fintype.card_subtype, heq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.card_singleton]

/-- `nuclearDiagonalSet R j l` is path-connected for all `N, M, j, l`. -/
theorem isPathConnected_nuclearDiagonalSet {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (j : Fin N) (l : Fin M) :
    IsPathConnected (nuclearDiagonalSet R j l) := by
  let e_oth := otherSingleEquiv j
  let diagEmb : Config (N - 1) →ᵃ[ℝ] Config N :=
    { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin N ↦
        if hij : i = j then R l else y (e_oth.symm ⟨i, hij⟩)
      linear :=
        { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin N ↦
            if hij : i = j then 0 else y (e_oth.symm ⟨i, hij⟩)
          map_add' := fun y₁ y₂ ↦ by ext i c; by_cases hij : i = j <;> simp [hij]
          map_smul' := fun r y ↦ by ext i c; by_cases hij : i = j <;> simp [hij] }
      map_vadd' := fun v y ↦ by
        ext i c; by_cases hij : i = j <;> simp [hij, vadd_eq_add] }
  have hdiag_j : ∀ y : Config (N - 1), diagEmb y j = R l := fun y ↦ by
    change (if h : j = j then R l else _) = R l; simp
  have hdiag_oth : ∀ (y : Config (N - 1)) (m : Fin (N - 1)), diagEmb y (e_oth m).1 = y m :=
    fun y m ↦ by
      have hm : (e_oth m).1 ≠ j := (e_oth m).2
      change (if h : (e_oth m).1 = j then R l else y (e_oth.symm ⟨(e_oth m).1, h⟩)) = y m
      simp [hm, e_oth.symm_apply_apply]
  let e_red := (configEquivEuclidean (N - 1)).symm
  let ι := (Fin (N - 1) × Fin M) ⊕ Fin (N - 1) ⊕ {p : Fin (N - 1) × Fin (N - 1) // p.1 < p.2}
  let L : ι → Config (N - 1) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) := fun s ↦ match s with
    | Sum.inl (m, l') =>
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin 3)) m).toAffineMap -
          AffineMap.const ℝ (Config (N - 1)) (R l')
    | Sum.inr (Sum.inl m) =>
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin 3)) m).toAffineMap -
          AffineMap.const ℝ (Config (N - 1)) (R l)
    | Sum.inr (Sum.inr ⟨(a, b), _⟩) =>
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin 3)) a -
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin 3)) b).toAffineMap
  let A : ι → EuclideanSpace ℝ (Fin (3 * (N - 1))) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ (L s).comp e_red.toAffineEquiv.toAffineMap
  have hrank : ∀ s : ι, 2 ≤ Module.finrank ℝ (LinearMap.range (A s).linear) := fun s ↦ by
    have hrg : LinearMap.range (A s).linear = LinearMap.range (L s).linear := by
      ext v
      simp only [LinearMap.mem_range, A, AffineMap.comp_linear, LinearMap.comp_apply]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨e_red y, hy⟩, fun ⟨x, hx⟩ ↦ ⟨e_red.symm x, by
        change (L s).linear (e_red (e_red.symm x)) = v; rwa [e_red.apply_symm_apply]⟩⟩
    rw [hrg]
    rcases s with ⟨m, l'⟩ | m | ⟨⟨a, b⟩, hab⟩
    · have hlin : (L (Sum.inl (m, l'))).linear =
          (PiLp.proj (𝕜 := ℝ) 2
            (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin 3)) m).toLinearMap := by
        ext x; simp [L]
      rw [hlin]; exact finrank_range_eval m
    · have hlin : (L (Sum.inr (Sum.inl m))).linear =
          (PiLp.proj (𝕜 := ℝ) 2
            (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin 3)) m).toLinearMap := by
        ext x; simp [L]
      rw [hlin]; exact finrank_range_eval m
    · exact finrank_range_sub hab.ne
  have hpc := isPathConnected_avoid_affine_range A hrank
  have himg : (fun z ↦ diagEmb (e_red z)) ''
      {y : EuclideanSpace ℝ (Fin (3 * (N - 1))) | ∀ s : ι, A s y ≠ 0} =
      nuclearDiagonalSet R j l := by
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_nuclearDiagonalSet, mem_nuclearRegularSet]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨fun i l' hcond ↦ ?_, fun a b hab ↦ ?_⟩, hdiag_j _⟩
      · by_cases hij : i = j
        · subst hij; rw [hdiag_j]; exact (hcond.resolve_right (not_not.mpr rfl)).symm
        · let m := e_oth.symm ⟨i, hij⟩
          have hsm : (e_oth m).1 = i := congrArg Subtype.val (e_oth.apply_symm_apply ⟨i, hij⟩)
          rw [← hsm, hdiag_oth]
          exact sub_ne_zero.mp (by simpa [A, L] using hz (Sum.inl (m, l')))
      · by_cases haj : a = j
        · subst haj
          let m := e_oth.symm ⟨b, hab.symm⟩
          have hsm : (e_oth m).1 = b := congrArg Subtype.val (e_oth.apply_symm_apply ⟨b, hab.symm⟩)
          rw [← hsm, hdiag_j, hdiag_oth]
          exact (sub_ne_zero.mp (by simpa [A, L] using hz (Sum.inr (Sum.inl m)))).symm
        · by_cases hbj : b = j
          · subst hbj
            let m := e_oth.symm ⟨a, haj⟩
            have hsm : (e_oth m).1 = a := congrArg Subtype.val (e_oth.apply_symm_apply ⟨a, haj⟩)
            rw [← hsm, hdiag_j, hdiag_oth]
            exact sub_ne_zero.mp (by simpa [A, L] using hz (Sum.inr (Sum.inl m)))
          · let ma := e_oth.symm ⟨a, haj⟩
            let mb := e_oth.symm ⟨b, hbj⟩
            have hsma : (e_oth ma).1 = a := congrArg Subtype.val (e_oth.apply_symm_apply ⟨a, haj⟩)
            have hsmb : (e_oth mb).1 = b := congrArg Subtype.val (e_oth.apply_symm_apply ⟨b, hbj⟩)
            have hne : ma ≠ mb := fun h ↦ hab (by rw [← hsma, ← hsmb, h])
            rw [← hsma, ← hsmb, hdiag_oth, hdiag_oth]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact sub_ne_zero.mp (by simpa [A, L] using hz (Sum.inr (Sum.inr ⟨(ma, mb), hlt⟩)))
            · exact (sub_ne_zero.mp
                (by simpa [A, L] using hz (Sum.inr (Sum.inr ⟨(mb, ma), hgt⟩)))).symm
    · rintro ⟨⟨hx1, hx2⟩, hxj⟩
      let y0 : Config (N - 1) := WithLp.toLp 2 fun m : Fin (N - 1) ↦ x (e_oth m).1
      have hdiag_y0 : diagEmb y0 = x := by
        ext i c
        change (if hij : i = j then R l else y0 (e_oth.symm ⟨i, hij⟩)) c = x i c
        by_cases hij : i = j
        · subst hij; simp [hxj]
        · simp [hij, y0]
      refine ⟨e_red.symm y0, fun s h0 ↦ ?_, by simp [hdiag_y0]⟩
      rcases s with ⟨m, l'⟩ | m | ⟨⟨a, b⟩, hab⟩
      · exact hx1 (e_oth m).1 l' (Or.inr (e_oth m).2)
          (sub_eq_zero.mp (by simpa [A, L, y0] using h0))
      · exact hx2 (e_oth m).1 j (e_oth m).2
          (hxj ▸ sub_eq_zero.mp (by simpa [A, L, y0] using h0))
      · exact hx2 (e_oth a).1 (e_oth b).1
          (fun h ↦ hab.ne (e_oth.injective (Subtype.ext h)))
          (sub_eq_zero.mp (by simpa [A, L, y0] using h0))
  rw [← himg]
  have hlin_cont : Continuous (fun z ↦ diagEmb.linear (e_red z)) :=
    (LinearMap.continuous_of_finiteDimensional diagEmb.linear).comp e_red.continuous
  have haff : Continuous (fun z ↦ diagEmb (e_red z)) := by
    have : (fun z ↦ diagEmb (e_red z)) =
        fun z ↦ diagEmb 0 + diagEmb.linear (e_red z) := by
      ext z i c
      have hmap := diagEmb.map_vadd (0 : Config (N - 1)) (e_red z)
      rw [vadd_eq_add, add_zero, vadd_eq_add, add_comm] at hmap
      rw [hmap]
    rw [this]
    exact continuous_const.add hlin_cont
  exact hpc.image haff

/-- `nuclearDiagonalSet R j l` is preconnected for all `N, M, j, l`. -/
theorem isPreconnected_nuclearDiagonalSet {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (j : Fin N) (l : Fin M) :
    IsPreconnected (nuclearDiagonalSet R j l) :=
  (IsPathConnected.isConnected (isPathConnected_nuclearDiagonalSet R j l)).isPreconnected

/-- Linear isometry part of `nuclearIsoEquiv`. -/
def nuclearLinIso {N : ℕ} (j : Fin N) :
    Config N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))) :=
  let e_oth := otherSingleEquiv j
  { toFun := fun x ↦ pair3d (x j) (configEquivEuclidean (N - 1)
      (WithLp.toLp 2 fun m : Fin (N - 1) ↦ x (e_oth m).1))
    invFun := fun y ↦
      let r : EuclideanSpace ℝ (Fin 3) := proj3 y
      let z : Config (N - 1) := (configEquivEuclidean (N - 1)).symm (projY y)
      WithLp.toLp 2 fun i : Fin N ↦
        if hij : i = j then r else z (e_oth.symm ⟨i, hij⟩)
    map_add' := fun x₁ x₂ ↦ by
      rw [← pair3d_proj (pair3d _ _ + pair3d _ _)]
      congr 1
      · ext c; simp [proj3_add]
      · rw [projY_add, projY_pair3d, projY_pair3d, ← map_add]
        congr 1
    map_smul' := fun r x ↦ by
      change pair3d _ _ = r • pair3d _ _
      rw [← pair3d_proj (r • pair3d _ _), proj3_smul, proj3_pair3d, projY_smul, projY_pair3d,
        ← map_smul]
      congr 1
    left_inv := fun x ↦ by
      ext i c
      simp only [proj3_pair3d, projY_pair3d, LinearIsometryEquiv.symm_apply_apply]
      by_cases hij : i = j <;> simp [hij]
    right_inv := fun y ↦ by
      dsimp only
      rw [← pair3d_proj (pair3d _ _)]
      conv_rhs => rw [← pair3d_proj y]
      congr 1
      · simp
      · rw [projY_pair3d]
        refine (LinearIsometryEquiv.eq_symm_apply (configEquivEuclidean (N - 1))).mp ?_
        ext m c
        have hm : (e_oth m).1 ≠ j := (e_oth m).2
        simp [hm]
    norm_map' := fun x ↦ by
      dsimp only
      change ‖pair3d (x j) _‖ = ‖x‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_pair3d_sq,
        (configEquivEuclidean (N - 1)).norm_map,
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin 3)),
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      have hsum_oth : (∑ m : Fin (N - 1), ‖x (e_oth m).1‖ ^ 2) =
          ∑ i ∈ Finset.univ.erase j, ‖x i‖ ^ 2 := by
        conv_rhs => rw [← Finset.sum_coe_sort]
        refine Fintype.sum_equiv
          (e_oth.trans (Equiv.subtypeEquivRight fun i ↦ by simp)) _ _ fun _ ↦ rfl
      exact hsum_oth }

/-- Affine isometry equivalence `Config N ≃ᵃⁱ[ℝ] ℝ^{3 + 3(N-1)}` centering particle `j` at
the nucleus `R l`: `x ↦ (x j - R l, (x_i)_{i ≠ j})`. -/
def nuclearIsoEquiv {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (l : Fin M) :
    Config N ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))) :=
  (nuclearLinIso j).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ (pair3d (-R l) (0 : EuclideanSpace ℝ (Fin (3 * (N - 1))))))

@[simp] theorem proj3_nuclearIsoEquiv {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (l : Fin M) (x : Config N) :
    proj3 (nuclearIsoEquiv R j l x) = x j - R l := by
  have h1 : nuclearIsoEquiv R j l x =
      nuclearLinIso j x + pair3d (-R l) (0 : EuclideanSpace ℝ (Fin (3 * (N - 1)))) := by
    simp [nuclearIsoEquiv, vadd_eq_add]
  have h2 : proj3 (nuclearLinIso j x) = x j := by
    change proj3 (pair3d (x j) _) = x j
    rw [proj3_pair3d]
  rw [h1, proj3_add, h2, proj3_pair3d, sub_eq_add_neg]

theorem nuclearIsoEquiv_mem_nuclearDiagonalSet_iff {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (j : Fin N) (l : Fin M) (x : Config N) :
    x ∈ nuclearDiagonalSet R j l ↔
      proj3 (nuclearIsoEquiv R j l x) = 0 ∧ x ∈ nuclearRegularSet R j l := by
  rw [mem_nuclearDiagonalSet, proj3_nuclearIsoEquiv, sub_eq_zero, and_comm]

theorem measurePreserving_nuclearIsoEquiv {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (l : Fin M) : MeasurePreserving (nuclearIsoEquiv R j l) volume volume := by
  have hfun : (nuclearIsoEquiv R j l : Config N → EuclideanSpace ℝ (Fin (3 + 3 * (N - 1)))) =
      (fun y ↦ y + pair3d (-R l) (0 : EuclideanSpace ℝ (Fin (3 * (N - 1))))) ∘ nuclearLinIso j := by
    ext x c; simp [nuclearIsoEquiv, vadd_eq_add]
  rw [hfun]
  exact (measurePreserving_add_right volume _).comp (nuclearLinIso j).measurePreserving

theorem measurePreserving_nuclearIsoEquiv_symm {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (l : Fin M) : MeasurePreserving (nuclearIsoEquiv R j l).symm volume volume := by
  let c := pair3d (-R l) (0 : EuclideanSpace ℝ (Fin (3 * (N - 1))))
  have hfun : ((nuclearIsoEquiv R j l).symm :
      EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))) → Config N) =
      (nuclearLinIso j).symm ∘ fun y ↦ y + (-c) := by
    funext y
    apply (nuclearIsoEquiv R j l).injective
    rw [AffineIsometryEquiv.apply_symm_apply]
    change y = (nuclearLinIso j ((nuclearLinIso j).symm (y + -c))) +ᵥ c
    rw [LinearIsometryEquiv.apply_symm_apply, vadd_eq_add, neg_add_cancel_right]
  rw [hfun]
  exact (nuclearLinIso j).symm.measurePreserving.comp (measurePreserving_add_right volume (-c))

theorem analyticAt_nuclearIsoEquiv {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (l : Fin M) (x : Config N) :
    AnalyticAt ℝ (nuclearIsoEquiv R j l) x := by
  let e := nuclearIsoEquiv R j l
  have heq : (e : Config N → EuclideanSpace ℝ (Fin (3 + 3 * (N - 1)))) =
      fun z ↦ e.linearIsometryEquiv.toContinuousLinearMap z + e 0 := funext fun z ↦ by
    have h := e.map_vadd (0 : Config N) z
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h
    exact h
  rw [heq]
  exact (e.linearIsometryEquiv.toContinuousLinearMap.analyticAt x).add analyticAt_const

theorem analyticAt_nuclearIsoEquiv_symm {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (l : Fin M) (y : EuclideanSpace ℝ (Fin (3 + 3 * (N - 1)))) :
    AnalyticAt ℝ (nuclearIsoEquiv R j l).symm y := by
  let e := (nuclearIsoEquiv R j l).symm
  have heq : (e : EuclideanSpace ℝ (Fin (3 + 3 * (N - 1))) → Config N) =
      fun z ↦ e.linearIsometryEquiv.toContinuousLinearMap z + e 0 := funext fun z ↦ by
    have h := e.map_vadd 0 z
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h
    exact h
  rw [heq]
  exact (e.linearIsometryEquiv.toContinuousLinearMap.analyticAt y).add analyticAt_const

lemma dist_updateParticle_nuclear_le {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (l : Fin M) {x₀ : Config N} (hx₀ : x₀ ∈ nuclearCoincidenceSetAt j R l)
    (x : Config N) :
    dist (updateParticle x j (R l)) x₀ ≤ dist x x₀ := by
  rw [mem_nuclearCoincidenceSetAt] at hx₀
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3))
      (updateParticle x j (R l) - x₀),
    PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) (x - x₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hj0 : ‖(updateParticle x j (R l) - x₀) j‖ ^ 2 = 0 := by
    change ‖updateParticle x j (R l) j - x₀ j‖ ^ 2 = 0
    simp [hx₀]
  have hoth : ∑ i ∈ Finset.univ.erase j, ‖(updateParticle x j (R l) - x₀) i‖ ^ 2 =
      ∑ i ∈ Finset.univ.erase j, ‖(x - x₀) i‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      change ‖updateParticle x j (R l) i - x₀ i‖ ^ 2 = ‖x i - x₀ i‖ ^ 2
      simp [hij]
  rw [hj0, hoth, zero_add]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- **Uniqueness of real-analytic electron–nucleus representations**: if two real-analytic
representations `ξ₁ + ‖x j - R l‖ η₁` and `ξ₂ + ‖x j - R l‖ η₂` agree a.e. on an open
connected set `Ω` meeting `nuclearCoincidenceSetAt j R l`, then `ξ₁ = ξ₂` and `η₁ = η₂`
everywhere on `Ω`. -/
theorem nuclearRepresentation_unique {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (l : Fin M) {Ω : Set (Config N)} (hΩ : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_diag : (Ω ∩ nuclearCoincidenceSetAt j R l).Nonempty)
    {ξ₁ η₁ ξ₂ η₂ : Config N → ℂ}
    (hξ₁ : AnalyticOnNhd ℝ ξ₁ Ω) (hη₁ : AnalyticOnNhd ℝ η₁ Ω)
    (hξ₂ : AnalyticOnNhd ℝ ξ₂ Ω) (hη₂ : AnalyticOnNhd ℝ η₂ Ω)
    (heq_ae : (fun x ↦ ξ₁ x + (‖x j - R l‖ : ℂ) * η₁ x) =ᵐ[volume.restrict Ω]
      fun x ↦ ξ₂ x + (‖x j - R l‖ : ℂ) * η₂ x) :
    EqOn ξ₁ ξ₂ Ω ∧ EqOn η₁ η₂ Ω := by
  have hcont_1 : ContinuousOn (fun x ↦ ξ₁ x + (‖x j - R l‖ : ℂ) * η₁ x) Ω := by
    have hnorm : Continuous (fun x : Config N ↦ (‖x j - R l‖ : ℂ)) :=
      Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).sub continuous_const).norm
    exact hξ₁.continuousOn.add (hnorm.continuousOn.mul hη₁.continuousOn)
  have hcont_2 : ContinuousOn (fun x ↦ ξ₂ x + (‖x j - R l‖ : ℂ) * η₂ x) Ω := by
    have hnorm : Continuous (fun x : Config N ↦ (‖x j - R l‖ : ℂ)) :=
      Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).sub continuous_const).norm
    exact hξ₂.continuousOn.add (hnorm.continuousOn.mul hη₂.continuousOn)
  have heq_pt : EqOn (fun x ↦ ξ₁ x + (‖x j - R l‖ : ℂ) * η₁ x)
      (fun x ↦ ξ₂ x + (‖x j - R l‖ : ℂ) * η₂ x) Ω :=
    Measure.eqOn_open_of_ae_eq heq_ae hΩ hcont_1 hcont_2
  rcases hΩ_diag with ⟨x₀, hx₀_Ω, hx₀_diag⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀_Ω
  have heq_ball : ∀ x ∈ ball x₀ (r₀ / 4), ξ₁ x = ξ₂ x ∧ η₁ x = η₂ x := by
    have hdiff : ∀ x ∈ ball x₀ (r₀ / 4) \ nuclearCoincidenceSetAt j R l,
        ξ₁ x = ξ₂ x ∧ η₁ x = η₂ x := fun x ⟨hx_ball, hx_ne⟩ ↦ by
      rw [mem_nuclearCoincidenceSetAt] at hx_ne
      let x_diag : Config N := updateParticle x j (R l)
      let u : EuclideanSpace ℝ (Fin 3) := x j - R l
      let d_vec : Config N := updateParticle 0 j u
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hx_ne
      have hx_eq : x_diag + (1 : ℝ) • d_vec = x := by
        ext i c
        by_cases hij : i = j
        · subst hij; simp [x_diag, d_vec, u]
        · simp [x_diag, d_vec, hij]
      have hdiag_dist : dist x_diag x₀ < r₀ / 4 :=
        (dist_updateParticle_nuclear_le R j l hx₀_diag x).trans_lt (mem_ball.mp hx_ball)
      have hd_norm : ‖d_vec‖ < r₀ / 4 := by
        have hdn : ‖d_vec‖ = ‖u‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
            PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) d_vec,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          have hoth : ∑ i ∈ Finset.univ.erase j, ‖d_vec i‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hij : i ≠ j := (Finset.mem_erase.mp hi).1
              simp [d_vec, hij]
          simp [d_vec, hoth]
        have hu_le : ‖u‖ ≤ dist x x₀ := by
          have hx0_j : x₀ j = R l := hx₀_diag
          calc ‖u‖ = ‖(x - x₀) j‖ := by
                  change ‖x j - R l‖ = ‖x j - x₀ j‖; rw [hx0_j]
            _ ≤ ‖x - x₀‖ := PiLp.norm_apply_le (x - x₀) j
            _ = dist x x₀ := (dist_eq_norm x x₀).symm
        rw [hdn]
        exact hu_le.trans_lt (mem_ball.mp hx_ball)
      have hline_in : ∀ t ∈ Ioo (-2 : ℝ) 2, x_diag + t • d_vec ∈ Ω := fun t ht ↦ by
        refine hball ?_
        rw [mem_ball]
        have hdt : dist (x_diag + t • d_vec) x₀ ≤ dist x_diag x₀ + |t| * ‖d_vec‖ := by
          calc dist (x_diag + t • d_vec) x₀
              ≤ dist (x_diag + t • d_vec) x_diag + dist x_diag x₀ := dist_triangle _ _ _
            _ = |t| * ‖d_vec‖ + dist x_diag x₀ := by
                rw [add_comm x_diag (t • d_vec), dist_add_self_left, norm_smul, Real.norm_eq_abs]
            _ = dist x_diag x₀ + |t| * ‖d_vec‖ := add_comm _ _
        have ht2 : |t| ≤ 2 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
        nlinarith [norm_nonneg d_vec]
      let Lline : ℝ → Config N := fun t ↦ x_diag + t • d_vec
      have hL_an : AnalyticOnNhd ℝ Lline (Ioo (-2 : ℝ) 2) := fun t _ ↦
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      let f : ℝ → ℂ := fun t ↦ ξ₁ (Lline t) - ξ₂ (Lline t)
      let g : ℝ → ℂ := fun t ↦ η₁ (Lline t) - η₂ (Lline t)
      have hf_an : AnalyticOnNhd ℝ f (Ioo (-2 : ℝ) 2) := fun t ht ↦
        ((hξ₁ (Lline t) (hline_in t ht)).comp (hL_an t ht)).sub
          ((hξ₂ (Lline t) (hline_in t ht)).comp (hL_an t ht))
      have hg_an : AnalyticOnNhd ℝ g (Ioo (-2 : ℝ) 2) := fun t ht ↦
        ((hη₁ (Lline t) (hline_in t ht)).comp (hL_an t ht)).sub
          ((hη₂ (Lline t) (hline_in t ht)).comp (hL_an t ht))
      have hpos_eq : ∀ t ∈ Ioo (0 : ℝ) 2, f t + ((‖u‖ * t : ℝ) : ℂ) * g t = 0 := fun t ht ↦ by
        have hmem := hline_in t ⟨by linarith [ht.1], ht.2⟩
        have hpt := heq_pt hmem
        have hnorm_t : ‖Lline t j - R l‖ = ‖u‖ * t := by
          have hdiff_j : Lline t j - R l = t • u := by
            simp [Lline, x_diag, d_vec]
          rw [hdiff_j, norm_smul, Real.norm_of_nonneg ht.1.le, mul_comm]
        have hsub : ξ₁ (Lline t) - ξ₂ (Lline t) +
            (‖Lline t j - R l‖ : ℂ) * (η₁ (Lline t) - η₂ (Lline t)) = 0 := by
          linear_combination hpt
        rw [hnorm_t] at hsub
        simpa only [f, g] using hsub
      have hneg_eq : ∀ t ∈ Ioo (-2 : ℝ) 0, f t - ((‖u‖ * t : ℝ) : ℂ) * g t = 0 := fun t ht ↦ by
        have hmem := hline_in t ⟨ht.1, by linarith [ht.2]⟩
        have hpt := heq_pt hmem
        have hnorm_t : ‖Lline t j - R l‖ = -(‖u‖ * t) := by
          have hdiff_j : Lline t j - R l = t • u := by
            simp [Lline, x_diag, d_vec]
          rw [hdiff_j, norm_smul, Real.norm_of_nonpos ht.2.le]; ring
        have hsub : ξ₁ (Lline t) - ξ₂ (Lline t) +
            (‖Lline t j - R l‖ : ℂ) * (η₁ (Lline t) - η₂ (Lline t)) = 0 := by
          linear_combination hpt
        rw [hnorm_t, Complex.ofReal_neg] at hsub
        dsimp only [f, g]
        linear_combination hsub
      let Fpos : ℝ → ℂ := fun t ↦ f t + ((‖u‖ * t : ℝ) : ℂ) * g t
      let Fneg : ℝ → ℂ := fun t ↦ f t - ((‖u‖ * t : ℝ) : ℂ) * g t
      have hFpos_an : AnalyticOnNhd ℝ Fpos (Ioo (-2 : ℝ) 2) :=
        hf_an.add (((Complex.ofRealCLM.analyticOnNhd univ).comp
          (analyticOnNhd_const.mul analyticOnNhd_id) fun _ _ ↦ mem_univ _).mul hg_an)
      have hFneg_an : AnalyticOnNhd ℝ Fneg (Ioo (-2 : ℝ) 2) :=
        hf_an.sub (((Complex.ofRealCLM.analyticOnNhd univ).comp
          (analyticOnNhd_const.mul analyticOnNhd_id) fun _ _ ↦ mem_univ _).mul hg_an)
      have hFpos_zero : EqOn Fpos 0 (Ioo (-2 : ℝ) 2) :=
        hFpos_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioo
          (by norm_num : (1 : ℝ) ∈ Ioo (-2) 2)
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (by norm_num : (1 : ℝ) ∈ Ioo 0 2))
            hpos_eq)
      have hFneg_zero : EqOn Fneg 0 (Ioo (-2 : ℝ) 2) :=
        hFneg_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioo
          (by norm_num : (-1 : ℝ) ∈ Ioo (-2) 2)
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (by norm_num : (-1 : ℝ) ∈ Ioo (-2) 0))
            hneg_eq)
      have hp1 : Fpos 1 = 0 := hFpos_zero (by norm_num)
      have hn1 : Fneg 1 = 0 := hFneg_zero (by norm_num)
      have hf1 : f 1 = 0 := by linear_combination (hp1 + hn1) / 2
      have hg1_mul : ((‖u‖ : ℝ) : ℂ) * g 1 = 0 := by
        have hsub : (2 : ℂ) * (((‖u‖ * (1 : ℝ) : ℝ) : ℂ) * g 1) = 0 := by
          linear_combination hp1 - hn1
        have h2 : (((‖u‖ * (1 : ℝ) : ℝ) : ℂ) * g 1) = 0 :=
          (mul_eq_zero.mp hsub).resolve_left two_ne_zero
        simpa only [mul_one] using h2
      have hg1 : g 1 = 0 :=
        (mul_eq_zero.mp hg1_mul).resolve_left
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne))
      have hL1 : Lline 1 = x := hx_eq
      dsimp only [f, g] at hf1 hg1
      rw [hL1] at hf1 hg1
      exact ⟨sub_eq_zero.mp hf1, sub_eq_zero.mp hg1⟩
    have hξ_ae : ξ₁ =ᵐ[volume.restrict (ball x₀ (r₀ / 4))] ξ₂ := by
      have h0 : volume (nuclearCoincidenceSetAt j R l) = 0 := volume_nuclearCoincidenceSetAt j R l
      have hae : ∀ᵐ x ∂volume.restrict (ball x₀ (r₀ / 4)),
          x ∉ nuclearCoincidenceSetAt j R l :=
        ae_restrict_of_ae (ae_iff.mpr
          (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using h0))
      filter_upwards [ae_restrict_mem measurableSet_ball, hae] with x hxb hxn
      exact (hdiff x ⟨hxb, hxn⟩).1
    have hη_ae : η₁ =ᵐ[volume.restrict (ball x₀ (r₀ / 4))] η₂ := by
      have h0 : volume (nuclearCoincidenceSetAt j R l) = 0 := volume_nuclearCoincidenceSetAt j R l
      have hae : ∀ᵐ x ∂volume.restrict (ball x₀ (r₀ / 4)),
          x ∉ nuclearCoincidenceSetAt j R l :=
        ae_restrict_of_ae (ae_iff.mpr
          (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using h0))
      filter_upwards [ae_restrict_mem measurableSet_ball, hae] with x hxb hxn
      exact (hdiff x ⟨hxb, hxn⟩).2
    have hξ_eq := Measure.eqOn_open_of_ae_eq hξ_ae isOpen_ball
      (hξ₁.continuousOn.mono ((ball_subset_ball (by linarith)).trans hball))
      (hξ₂.continuousOn.mono ((ball_subset_ball (by linarith)).trans hball))
    have hη_eq := Measure.eqOn_open_of_ae_eq hη_ae isOpen_ball
      (hη₁.continuousOn.mono ((ball_subset_ball (by linarith)).trans hball))
      (hη₂.continuousOn.mono ((ball_subset_ball (by linarith)).trans hball))
    exact fun x hx ↦ ⟨hξ_eq hx, hη_eq hx⟩
  have hξ_ev : ξ₁ =ᶠ[𝓝 x₀] ξ₂ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball x₀ (r₀ / 4), isOpen_ball.mem_nhds (mem_ball_self (by positivity)),
        fun x hx ↦ (heq_ball x hx).1⟩
  have hη_ev : η₁ =ᶠ[𝓝 x₀] η₂ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball x₀ (r₀ / 4), isOpen_ball.mem_nhds (mem_ball_self (by positivity)),
        fun x hx ↦ (heq_ball x hx).2⟩
  exact ⟨hξ₁.eqOn_of_preconnected_of_eventuallyEq hξ₂ hΩ_conn hx₀_Ω hξ_ev,
    hη₁.eqOn_of_preconnected_of_eventuallyEq hη₂ hΩ_conn hx₀_Ω hη_ev⟩

/-- Real-valued version of `nuclearRepresentation_unique`. -/
theorem nuclearRepresentation_unique_real {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (l : Fin M) {Ω : Set (Config N)} (hΩ : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_diag : (Ω ∩ nuclearCoincidenceSetAt j R l).Nonempty)
    {ξ₁ η₁ ξ₂ η₂ : Config N → ℝ}
    (hξ₁ : AnalyticOnNhd ℝ ξ₁ Ω) (hη₁ : AnalyticOnNhd ℝ η₁ Ω)
    (hξ₂ : AnalyticOnNhd ℝ ξ₂ Ω) (hη₂ : AnalyticOnNhd ℝ η₂ Ω)
    (heq_ae : (fun x ↦ ξ₁ x + ‖x j - R l‖ * η₁ x) =ᵐ[volume.restrict Ω]
      fun x ↦ ξ₂ x + ‖x j - R l‖ * η₂ x) :
    EqOn ξ₁ ξ₂ Ω ∧ EqOn η₁ η₂ Ω := by
  have hC : ∀ {f : Config N → ℝ}, AnalyticOnNhd ℝ f Ω →
      AnalyticOnNhd ℝ (fun x ↦ (f x : ℂ)) Ω := fun hf x hx ↦
    (Complex.ofRealCLM.analyticAt _).comp (hf x hx)
  have h := nuclearRepresentation_unique R j l hΩ hΩ_conn hΩ_diag
    (hC hξ₁) (hC hη₁) (hC hξ₂) (hC hη₂)
    (heq_ae.mono fun x hx ↦ by
      dsimp only at hx ⊢
      have hx' := congrArg (Complex.ofReal) hx
      simpa [Complex.ofReal_add, Complex.ofReal_mul] using hx')
  exact ⟨fun x hx ↦ Complex.ofReal_injective (h.1 hx),
    fun x hx ↦ Complex.ofReal_injective (h.2 hx)⟩

end NuclearCoalescenceGeometry

end CoulombEigenfunction
