/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.RationalCuspLift

import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.NumberTheory.NumberField.SUnits.Lattice
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

/-!
# Cross-Place Balanced Siegel Coverings via Dirichlet Units and Congruence Shears

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`PaperLib.Algebra.KTheory.GarlandSiegel.RationalCuspLift`, global finite-cusp
covering into the cross-place balanced Siegel domain `BalSiegel F₀ N c₀ M B`:

1. **Denominator Clearing, Congruence Conjugation, and Column Shears**:
   proves `clear_gl_denom`, `conj_congruent_sl`, simultaneous Minkowski congruence approximation
   `exists_cong_approx`, and upper-unitriangular column-shear identities `colShearMat`, `colShear`,
   `colShear_coe`, `colShear_mul_lt`, and `colShear_mul_eq`.
2. **Balanced Finite-Cusp Siegel Covering (`CuspCover`)**:
   balances local Iwasawa diagonals across all infinite places using congruent `m`-th power
   Dirichlet units in `SL_N(𝓞 F₀)` and sweeps upper-unitriangular columns left-to-right to prove
   `exists_cusp_cover`, `cuspCover`, `cuspCover_posRatio`, and `ground_siegel_cover`.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.RationalCuspLift
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal Pointwise

namespace PaperLib.Algebra.KTheory.GarlandSiegel.BalancedSiegelCover

/-! ### 1. Denominator Clearing, Congruence Conjugation, and Column Shears -/

/-- Common nonzero denominator clearer in `𝓞 F₀` for `δ ∈ GL_N(F₀)` and `δ⁻¹`
(`\label{lem:gs-bsc-cong}`). -/
theorem clear_gl_denom {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (δ : GL (Fin N) F₀) :
    ∃ D : 𝓞 F₀, D ≠ 0 ∧
      (∀ i j : Fin N, ∃ a : 𝓞 F₀,
        algebraMap (𝓞 F₀) F₀ D * (δ : Matrix (Fin N) (Fin N) F₀) i j =
          algebraMap (𝓞 F₀) F₀ a) ∧
      (∀ i j : Fin N, ∃ b : 𝓞 F₀,
        algebraMap (𝓞 F₀) F₀ D * ((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j =
          algebraMap (𝓞 F₀) F₀ b) := by
  have hfrac₁ := fun i j : Fin N ↦
    IsFractionRing.div_surjective (A := 𝓞 F₀) ((δ : Matrix (Fin N) (Fin N) F₀) i j)
  have hfrac₂ := fun i j : Fin N ↦
    IsFractionRing.div_surjective (A := 𝓞 F₀)
      (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j)
  choose num₁ den₁ hden₁ hp₁ using hfrac₁
  choose num₂ den₂ hden₂ hp₂ using hfrac₂
  let D₁ : 𝓞 F₀ := ∏ i : Fin N, ∏ j : Fin N, den₁ i j
  let D₂ : 𝓞 F₀ := ∏ i : Fin N, ∏ j : Fin N, den₂ i j
  let D : 𝓞 F₀ := D₁ * D₂
  have hD₁_ne : D₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ mem_nonZeroDivisors_iff_ne_zero.mp (hden₁ i j)
  have hD₂_ne : D₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ mem_nonZeroDivisors_iff_ne_zero.mp (hden₂ i j)
  refine ⟨D, mul_ne_zero hD₁_ne hD₂_ne, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have hdvd : den₁ i j ∣ D :=
      dvd_mul_of_dvd_left
        (dvd_trans
          (Finset.dvd_prod_of_mem (fun j' ↦ den₁ i j') (Finset.mem_univ j))
          (Finset.dvd_prod_of_mem (fun i' ↦ ∏ j' : Fin N, den₁ i' j') (Finset.mem_univ i))) D₂
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q * num₁ i j, ?_⟩
    have hden_ne : algebraMap (𝓞 F₀) F₀ (den₁ i j) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hden₁ i j)
    rw [hq, map_mul, map_mul, ← hp₁ i j, mul_comm (algebraMap _ _ (den₁ i j)),
      mul_assoc, mul_div_cancel₀ _ hden_ne]
  · have hdvd : den₂ i j ∣ D :=
      dvd_mul_of_dvd_right
        (dvd_trans
          (Finset.dvd_prod_of_mem (fun j' ↦ den₂ i j') (Finset.mem_univ j))
          (Finset.dvd_prod_of_mem (fun i' ↦ ∏ j' : Fin N, den₂ i' j') (Finset.mem_univ i))) D₁
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q * num₂ i j, ?_⟩
    have hden_ne : algebraMap (𝓞 F₀) F₀ (den₂ i j) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hden₂ i j)
    rw [hq, map_mul, map_mul, ← hp₂ i j, mul_comm (algebraMap _ _ (den₂ i j)),
      mul_assoc, mul_div_cancel₀ _ hden_ne]

/-- Conjugating `η ∈ SL_N(𝓞 F₀)` congruent to `1` modulo `D^2` by `δ⁻¹ · δ` stays in `SL_N(𝓞 F₀)`
(`\label{lem:gs-bsc-cong}`). -/
theorem conj_congruent_sl {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (δ : GL (Fin N) F₀) {D : 𝓞 F₀}
    (hD₁ : ∀ i j : Fin N, ∃ a : 𝓞 F₀,
      algebraMap (𝓞 F₀) F₀ D * (δ : Matrix (Fin N) (Fin N) F₀) i j =
        algebraMap (𝓞 F₀) F₀ a)
    (hD₂ : ∀ i j : Fin N, ∃ b : 𝓞 F₀,
      algebraMap (𝓞 F₀) F₀ D * ((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j =
        algebraMap (𝓞 F₀) F₀ b)
    (η : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
    (hη : ∀ i j : Fin N,
      D ^ 2 ∣ ((η : Matrix (Fin N) (Fin N) (𝓞 F₀)) - 1) i j) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀),
      Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL =
        δ⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) η.toGL * δ := by
  choose A hA using hD₁
  choose B hB using hD₂
  choose Z hZ using hη
  let γMat : Matrix (Fin N) (Fin N) (𝓞 F₀) :=
    1 + Matrix.of B * Matrix.of Z * Matrix.of A
  have hmap_eq : (algebraMap (𝓞 F₀) F₀).mapMatrix γMat =
      ((δ⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) η.toGL * δ :
        GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) := by
    have hη_split : (η : Matrix (Fin N) (Fin N) (𝓞 F₀)) =
        1 + (D ^ 2) • Matrix.of Z := by
      ext i j
      have hz := hZ i j
      rw [Matrix.sub_apply] at hz
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← hz]
      exact (add_sub_cancel _ _).symm
    have hDA : (algebraMap (𝓞 F₀) F₀).mapMatrix (Matrix.of A) =
        algebraMap (𝓞 F₀) F₀ D • (δ : Matrix (Fin N) (Fin N) F₀) := by
      ext i j
      exact (hA i j).symm
    have hDB : (algebraMap (𝓞 F₀) F₀).mapMatrix (Matrix.of B) =
        algebraMap (𝓞 F₀) F₀ D • ((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) := by
      ext i j
      exact (hB i j).symm
    have hmap_η : ((Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) η.toGL :
        GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) =
        1 + (algebraMap (𝓞 F₀) F₀ D ^ 2) • (algebraMap (𝓞 F₀) F₀).mapMatrix (Matrix.of Z) := by
      change (algebraMap (𝓞 F₀) F₀).mapMatrix (η : Matrix (Fin N) (Fin N) (𝓞 F₀)) = _
      rw [hη_split, map_add, map_one]
      ext i j
      simp [pow_two]
    rw [Units.val_mul, Units.val_mul, hmap_η]
    dsimp [γMat]
    rw [map_add, map_one, map_mul, map_mul, hDB, hDA]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Units.inv_mul]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, pow_two]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hdet_F : algebraMap (𝓞 F₀) F₀ γMat.det = 1 := by
    rw [(algebraMap (𝓞 F₀) F₀).map_det γMat, hmap_eq,
      Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
    have hη_det : ((Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) η.toGL :
        GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀).det = 1 := by
      change ((algebraMap (𝓞 F₀) F₀).mapMatrix (η : Matrix (Fin N) (Fin N) (𝓞 F₀))).det = 1
      rw [← (algebraMap (𝓞 F₀) F₀).map_det, η.2, map_one]
    rw [hη_det, mul_one, ← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  have hdet : γMat.det = 1 :=
    (IsFractionRing.injective (𝓞 F₀) F₀) (hdet_F.trans (map_one _).symm)
  refine ⟨⟨γMat, hdet⟩, ?_⟩
  ext i j
  exact congrFun (congrFun hmap_eq i) j

/-- Simultaneous archimedean approximation in any nonzero principal ideal `K • 𝓞 F₀`
(`\label{lem:gs-bsc-shear}`). -/
theorem exists_cong_approx {F₀ : Type*} [Field F₀] [NumberField F₀]
    {K : 𝓞 F₀} (hK : K ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (zR : RealPlace F₀ → ℝ) (zC : ComplexPlace F₀ → ℂ),
        ∃ y : 𝓞 F₀,
          (∀ w : RealPlace F₀,
            ‖realFieldHom w (algebraMap (𝓞 F₀) F₀ (K * y)) - zR w‖ ≤ C) ∧
          (∀ w : ComplexPlace F₀,
            ‖cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (K * y)) - zC w‖ ≤ C) := by
  classical
  let kF : F₀ := algebraMap (𝓞 F₀) F₀ K
  have hkF : kF ≠ 0 := fun h0 ↦ hK ((IsFractionRing.injective (𝓞 F₀) F₀)
    (h0.trans (map_zero _).symm))
  let b := mixedEmbedding.latticeBasis F₀
  have hb_cpt : IsCompact (parallelepiped b) := b.parallelepiped.isCompact
  obtain ⟨M₀, hM₀⟩ := hb_cpt.isBounded.exists_norm_le
  let M_lat : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M_lat := le_max_right M₀ 0
  have hM_le : ∀ v ∈ parallelepiped b, ‖v‖ ≤ M_lat :=
    fun v hv ↦ (hM₀ v hv).trans (le_max_left M₀ 0)
  let K_sum : ℝ := (∑ w : RealPlace F₀, ‖realFieldHom w kF‖) +
    (∑ w : ComplexPlace F₀, ‖cpxFieldHom w kF‖)
  have hK_nn : 0 ≤ K_sum :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine ⟨K_sum * M_lat, mul_nonneg hK_nn hM_nn, fun zR zC ↦ ?_⟩
  let q : mixedEmbedding.mixedSpace F₀ :=
    (fun w ↦ zR w / realFieldHom w kF, fun w ↦ zC w / cpxFieldHom w kF)
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F₀
  obtain ⟨y, hy⟩ :=
    InfiniteAdeleRing.exists_sub_algebraMap_integer_mem_parallelepiped F₀ (e.symm q)
  set v : mixedEmbedding.mixedSpace F₀ :=
    e (e.symm q - algebraMap F₀ (InfiniteAdeleRing F₀) (algebraMap (𝓞 F₀) F₀ y))
  have hv_eq : v = q - e (algebraMap F₀ (InfiniteAdeleRing F₀) (algebraMap (𝓞 F₀) F₀ y)) := by
    dsimp [v]
    rw [map_sub, e.apply_symm_apply]
  have hv_norm : ‖v‖ ≤ M_lat := hM_le v hy
  refine ⟨y, fun w ↦ ?_, fun w ↦ ?_⟩
  · have hkw_ne : realFieldHom w kF ≠ 0 :=
      (map_ne_zero_iff (realFieldHom w) (realFieldHom w).injective).mpr hkF
    have hv_w : v.1 w = zR w / realFieldHom w kF - realFieldHom w (algebraMap (𝓞 F₀) F₀ y) := by
      rw [hv_eq]
      rfl
    have hdiff : realFieldHom w (algebraMap (𝓞 F₀) F₀ (K * y)) - zR w =
        -(realFieldHom w kF * v.1 w) := by
      rw [hv_w, map_mul, map_mul]
      change realFieldHom w kF * realFieldHom w (algebraMap (𝓞 F₀) F₀ y) - zR w = _
      field_simp [hkw_ne]
      ring
    have hvw_le : ‖v.1 w‖ ≤ M_lat :=
      ((norm_le_pi_norm v.1 w).trans (le_max_left ‖v.1‖ ‖v.2‖)).trans hv_norm
    have hkw_le : ‖realFieldHom w kF‖ ≤ K_sum := by
      have h1 : ‖realFieldHom w kF‖ ≤ ∑ w' : RealPlace F₀, ‖realFieldHom w' kF‖ :=
        Finset.single_le_sum (f := fun w' : RealPlace F₀ ↦ ‖realFieldHom w' kF‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ w)
      linarith [Finset.sum_nonneg fun w' (_ : w' ∈ Finset.univ) ↦ norm_nonneg (cpxFieldHom w' kF)]
    rw [hdiff, norm_neg, norm_mul]
    exact mul_le_mul hkw_le hvw_le (norm_nonneg _) hK_nn
  · have hkw_ne : cpxFieldHom w kF ≠ 0 :=
      (map_ne_zero_iff (cpxFieldHom w) (cpxFieldHom w).injective).mpr hkF
    have hv_w : v.2 w = zC w / cpxFieldHom w kF - cpxFieldHom w (algebraMap (𝓞 F₀) F₀ y) := by
      rw [hv_eq]
      rfl
    have hdiff : cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (K * y)) - zC w =
        -(cpxFieldHom w kF * v.2 w) := by
      rw [hv_w, map_mul, map_mul]
      change cpxFieldHom w kF * cpxFieldHom w (algebraMap (𝓞 F₀) F₀ y) - zC w = _
      field_simp [hkw_ne]
      ring
    have hvw_le : ‖v.2 w‖ ≤ M_lat :=
      ((norm_le_pi_norm v.2 w).trans (le_max_right ‖v.1‖ ‖v.2‖)).trans hv_norm
    have hkw_le : ‖cpxFieldHom w kF‖ ≤ K_sum := by
      have h1 : ‖cpxFieldHom w kF‖ ≤ ∑ w' : ComplexPlace F₀, ‖cpxFieldHom w' kF‖ :=
        Finset.single_le_sum (f := fun w' : ComplexPlace F₀ ↦ ‖cpxFieldHom w' kF‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ w)
      linarith [Finset.sum_nonneg fun w' (_ : w' ∈ Finset.univ) ↦ norm_nonneg (realFieldHom w' kF)]
    rw [hdiff, norm_neg, norm_mul]
    exact mul_le_mul hkw_le hvw_le (norm_nonneg _) hK_nn

/-- Upper-unitriangular column shear matrix `1 + ∑_{i < b} r i • E_{i, b}`
(`\label{lem:gs-bsc-shear}`). -/
@[expose] def colShearMat {R : Type*} [CommRing R] {N : ℕ} (b : Fin N) (r : Fin N → R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ if i = j then 1 else if j = b ∧ i < b then r i else 0

private theorem colShearMat_row_mul {R : Type*} [CommRing R] {N : ℕ}
    (b : Fin N) (r : Fin N → R) (A : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    (colShearMat b r * A) i j = if i < b then A i j + r i * A b j else A i j := by
  rw [Matrix.mul_apply]
  by_cases hib : i < b
  · simp only [hib, ↓reduceIte]
    have hne : i ≠ b := hib.ne
    have hterm : ∀ k : Fin N, colShearMat b r i k * A k j =
        (if k = i then A k j else 0) + (if k = b then r i * A k j else 0) := fun k ↦ by
      dsimp [colShearMat]
      by_cases hki : k = i
      · simp [hki, hne]
      · by_cases hkb : k = b
        · simp [hkb, hne, hne.symm, hib]
        · simp [Ne.symm hki, hki, hkb]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  · simp only [hib, ↓reduceIte]
    have hterm : ∀ k : Fin N, colShearMat b r i k * A k j = if k = i then A k j else 0 := fun k ↦ by
      dsimp [colShearMat]
      by_cases hki : k = i
      · simp [hki]
      · simp [Ne.symm hki, hki, hib]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq']

private theorem colShearMat_mul {R : Type*} [CommRing R] {N : ℕ}
    (b : Fin N) (r₁ r₂ : Fin N → R) :
    colShearMat b r₁ * colShearMat b r₂ = colShearMat b (r₁ + r₂) := by
  ext i j
  rw [colShearMat_row_mul]
  by_cases hib : i < b
  · simp only [hib, ↓reduceIte]
    have hbj : colShearMat b r₂ b j = if b = j then 1 else 0 := by
      dsimp [colShearMat]
      simp
    rw [hbj]
    dsimp [colShearMat]
    by_cases hij : i = j
    · subst hij
      simp [hib.ne']
    · by_cases hjb : j = b
      · subst hjb
        simp [hib.ne, hib, add_comm]
      · simp [hij, hjb, Ne.symm hjb]
  · simp only [hib, ↓reduceIte]
    dsimp [colShearMat]
    simp [hib]

private theorem colShearMat_zero {R : Type*} [CommRing R] {N : ℕ} (b : Fin N) :
    colShearMat b (0 : Fin N → R) = 1 := by
  ext i j
  dsimp [colShearMat]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Matrix.one_apply_ne hij]

/-- Invertible upper-unitriangular column shear in `GL (Fin N) R`
(`\label{lem:gs-bsc-shear}`). -/
@[expose] def colShear {R : Type*} [CommRing R] {N : ℕ} (b : Fin N) (r : Fin N → R) :
    GL (Fin N) R where
  val := colShearMat b r
  inv := colShearMat b (-r)
  val_inv := by rw [colShearMat_mul, add_neg_cancel, colShearMat_zero]
  inv_val := by rw [colShearMat_mul, neg_add_cancel, colShearMat_zero]

/-- Underlying matrix of `colShear b r` (`\label{lem:gs-bsc-shear}`). -/
@[scoped simp]
theorem colShear_coe {R : Type*} [CommRing R] {N : ℕ} (b : Fin N) (r : Fin N → R) :
    (colShear b r : Matrix (Fin N) (Fin N) R) = colShearMat b r :=
  rfl

private theorem colShear_mem_upper {R : Type*} [CommRing R] {N : ℕ}
    (b : Fin N) (r : Fin N → R) :
    colShear b r ∈ TauCeti.upperUnitriangularGroup (Fin N) R := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, colShear_coe, Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hji : j < i := hij
    have hne : i ≠ j := hji.ne'
    have hnot : ¬ (j = b ∧ i < b) := by
      rintro ⟨rfl, hib⟩
      exact lt_asymm hji hib
    dsimp [colShearMat]
    simp only [hne, hnot, ↓reduceIte]
  · dsimp [colShearMat]
    simp

/-- Left-multiplying an upper-unitriangular matrix by `colShear b r` preserves all columns `j < b`
(`\label{lem:gs-bsc-shear}`). -/
theorem colShear_mul_lt {R : Type*} [CommRing R] {N : ℕ}
    (b : Fin N) (r : Fin N → R) {u : GL (Fin N) R}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin N) R)
    (i : Fin N) {j : Fin N} (hjb : j < b) :
    ((colShear b r * u : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) i j =
      (u : Matrix (Fin N) (Fin N) R) i j := by
  have hu_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  rw [Units.val_mul, colShear_coe, colShearMat_row_mul, hu_tri.isUpperTriangular hjb,
    mul_zero, add_zero, ite_self]

/-- Left-multiplying an upper-unitriangular matrix by `colShear b r` shifts column `b` at `i < b`
by `r i` (`\label{lem:gs-bsc-shear}`). -/
theorem colShear_mul_eq {R : Type*} [CommRing R] {N : ℕ}
    (b : Fin N) (r : Fin N → R) {u : GL (Fin N) R}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin N) R)
    {i : Fin N} (hib : i < b) :
    ((colShear b r * u : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) i b =
      (u : Matrix (Fin N) (Fin N) R) i b + r i := by
  have hu_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  rw [Units.val_mul, colShear_coe, colShearMat_row_mul]
  simp only [hib, ↓reduceIte, hu_tri.apply_diag b, mul_one]

/-! ### 2. Balanced Finite-Cusp Siegel Covering (`CuspCover`) -/

private theorem prod_diag_eq_one {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) {u k : GL (Fin N) 𝕜} {d : Fin N → ℝ}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜)
    (hd : ∀ i, 0 < d i)
    (hk : k ∈ unitarySubgroup (GL (Fin N) 𝕜))
    (hg : g.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
      (k : Matrix (Fin N) (Fin N) 𝕜)) :
    ∏ i : Fin N, d i = 1 := by
  have hu_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  have hdet_u : (u : Matrix (Fin N) (Fin N) 𝕜).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hu_tri.isUpperTriangular]
    exact Finset.prod_eq_one fun i _ ↦ hu_tri.apply_diag i
  have hk_mat := (TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk)
  rw [Matrix.mem_unitaryGroup_iff'] at hk_mat
  have hk_det_sq : ‖(k : Matrix (Fin N) (Fin N) 𝕜).det‖ * ‖(k : Matrix (Fin N) (Fin N) 𝕜).det‖ =
      1 := by
    have h1 := congrArg (fun M : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖M.det‖) hk_mat
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      norm_mul, norm_star, Matrix.det_one, norm_one] at h1
    exact h1
  have hk_norm : ‖(k : Matrix (Fin N) (Fin N) 𝕜).det‖ = 1 := by
    nlinarith [norm_nonneg (k : Matrix (Fin N) (Fin N) 𝕜).det, hk_det_sq]
  have hg_det : ‖g.1.det‖ = ∏ i : Fin N, d i := by
    rw [hg, Matrix.det_mul, Matrix.det_mul, hdet_u, one_mul, Matrix.det_diagonal,
      norm_mul, hk_norm, mul_one, norm_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [RCLike.norm_ofReal, abs_of_pos (hd i)]
  have hg_one : ‖g.1.det‖ = 1 := by rw [g.2, norm_one]
  exact hg_det.symm.trans hg_one

private theorem mul_diag_iwasawa {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (α : Fin N → 𝕜ˣ) {u k : GL (Fin N) 𝕜} {d : Fin N → ℝ}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜)
    (hk : k ∈ unitarySubgroup (GL (Fin N) 𝕜)) :
    ∃ (u' k' : GL (Fin N) 𝕜),
      u' ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜 ∧
      k' ∈ unitarySubgroup (GL (Fin N) 𝕜) ∧
      Matrix.diagonal (fun i ↦ (α i : 𝕜)) *
          ((u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
            (k : Matrix (Fin N) (Fin N) 𝕜)) =
        (u' : Matrix (Fin N) (Fin N) 𝕜) *
          Matrix.diagonal (fun i ↦ ((‖(α i : 𝕜)‖ * d i : ℝ) : 𝕜)) *
          (k' : Matrix (Fin N) (Fin N) 𝕜) := by
  let Dα : GL (Fin N) 𝕜 := TauCeti.diagGL α
  let u' : GL (Fin N) 𝕜 := Dα * u * Dα⁻¹
  have hD_inv : ((Dα⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) =
      Matrix.diagonal (fun i ↦ (α i : 𝕜)⁻¹) := by
    change ((TauCeti.diagGL α)⁻¹ : GL (Fin N) 𝕜).val = _
    rw [← map_inv, TauCeti.diagGL_coe]
    exact congrArg Matrix.diagonal (funext fun i ↦ Units.val_inv_eq_inv_val (α i))
  have hent : ∀ i j : Fin N,
      (u' : Matrix (Fin N) (Fin N) 𝕜) i j =
        (α i : 𝕜) * (u : Matrix (Fin N) (Fin N) 𝕜) i j * (α j : 𝕜)⁻¹ := fun i j ↦ by
    change ((Dα * u * Dα⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i j = _
    rw [Units.val_mul, Units.val_mul, hD_inv, TauCeti.diagGL_coe,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hu'_mem : u' ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜 := by
    have hu_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
    rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hij ↦ by rw [hent, hu_tri.isUpperTriangular hij, mul_zero, zero_mul],
      fun i ↦ by rw [hent, hu_tri.apply_diag i, mul_one, mul_inv_cancel₀ (α i).ne_zero]⟩
  have hα_pos : ∀ i : Fin N, 0 < ‖(α i : 𝕜)‖ := fun i ↦ norm_pos_iff.mpr (α i).ne_zero
  let ω (i : Fin N) : 𝕜 := ((‖(α i : 𝕜)‖⁻¹ : ℝ) : 𝕜) * (α i : 𝕜)
  have hω_norm : ∀ i : Fin N, ‖ω i‖ = 1 := fun i ↦ by
    dsimp [ω]
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hα_pos i)),
      inv_mul_cancel₀ (hα_pos i).ne']
  have hω_star : ∀ i : Fin N, star (ω i) * ω i = 1 := fun i ↦ by
    have hsq : star (ω i) * ω i = ((‖ω i‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]
    rw [hsq, hω_norm i, one_pow, RCLike.ofReal_one]
  have hω_ne : ∀ i : Fin N, ω i ≠ 0 :=
    fun i h0 ↦ one_ne_zero (by rw [← hω_norm i, h0, norm_zero])
  let Dω : GL (Fin N) 𝕜 := TauCeti.diagGL (fun i ↦ Units.mk0 (ω i) (hω_ne i))
  have hDω_u : Dω ∈ unitarySubgroup (GL (Fin N) 𝕜) := by
    rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff']
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [Dω, TauCeti.diagGL_coe, Matrix.mul_apply, Matrix.diagonal_apply] using hω_star i
    · simp [Dω, TauCeti.diagGL_coe, Matrix.mul_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
  refine ⟨u', Dω * k, hu'_mem, mul_mem hDω_u hk, ?_⟩
  have hmid :
      Matrix.diagonal (fun i ↦ (α i : 𝕜)⁻¹) *
        Matrix.diagonal (fun i ↦ ((‖(α i : 𝕜)‖ * d i : ℝ) : 𝕜)) *
        Matrix.diagonal (fun i ↦ ω i) =
      Matrix.diagonal (fun i ↦ (d i : 𝕜)) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
    have hsplit : (‖(α i : 𝕜)‖ : 𝕜) * ω i = (α i : 𝕜) := by
      dsimp [ω]
      rw [← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ (hα_pos i).ne',
        RCLike.ofReal_one, one_mul]
    rw [RCLike.ofReal_mul]
    calc (α i : 𝕜)⁻¹ * ((‖(α i : 𝕜)‖ : 𝕜) * (d i : 𝕜)) * ω i
        = (α i : 𝕜)⁻¹ * ((‖(α i : 𝕜)‖ : 𝕜) * ω i) * (d i : 𝕜) := by ring
      _ = (d i : 𝕜) := by rw [hsplit, inv_mul_cancel₀ (α i).ne_zero, one_mul]
  dsimp only [u']
  rw [Units.val_mul, Units.val_mul, Units.val_mul, hD_inv, TauCeti.diagGL_coe, TauCeti.diagGL_coe]
  simp only [Units.val_mk0]
  calc Matrix.diagonal (fun i ↦ (α i : 𝕜)) *
          ((u : Matrix _ _ 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) * (k : Matrix _ _ 𝕜))
      = Matrix.diagonal (fun i ↦ (α i : 𝕜)) * (u : Matrix _ _ 𝕜) *
          (Matrix.diagonal (fun i ↦ (α i : 𝕜)⁻¹) *
            Matrix.diagonal (fun i ↦ ((‖(α i : 𝕜)‖ * d i : ℝ) : 𝕜)) *
            Matrix.diagonal (fun i ↦ ω i)) * (k : Matrix _ _ 𝕜) := by
        rw [hmid]
        simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Cross-place balanced finite-cusp Siegel covering data for `(F₀, N)`
(`\label{def:gs-bsc-cover}`). -/
structure CuspCover (F₀ : Type*) [Field F₀] [NumberField F₀] (N : ℕ) where
  /-- Number of rational cusps. -/
  numCusps : ℕ
  /-- Consecutive diagonal ratio bound `c₀ > 0`. -/
  ratioParam : ℝ
  /-- Upper-unitriangular entry bound `M ≥ 0`. -/
  unipParam : ℝ
  /-- Cross-place diagonal balancing factor `B ≥ 1`. -/
  balParam : ℝ
  /-- Positivity `0 < ratioParam`. -/
  posRatio : 0 < ratioParam
  /-- Nonnegativity `0 ≤ unipParam`. -/
  nonnegUnip : 0 ≤ unipParam
  /-- Lower bound `1 ≤ balParam`. -/
  oneLeBal : 1 ≤ balParam
  /-- Rational cusp representatives in `GL_N(F₀)`. -/
  ratMat : Fin numCusps → GL (Fin N) F₀
  /-- Determinant-`1` archimedean cusp shifts in `ArchProd F₀ N`. -/
  archMat : Fin numCusps → ArchProd F₀ N
  /-- Nonzero denominator clearers in `𝓞 F₀` for `ratMat a` and `(ratMat a)⁻¹`. -/
  denom : Fin numCusps → 𝓞 F₀
  /-- Nonvanishing `denom a ≠ 0`. -/
  denomNe : ∀ a : Fin numCusps, denom a ≠ 0
  /-- Entrywise integrality of `denom a • ratMat a` and `denom a • (ratMat a)⁻¹`. -/
  denomClear : ∀ (a : Fin numCusps) (i j : Fin N),
    (∃ p : 𝓞 F₀,
      algebraMap (𝓞 F₀) F₀ (denom a) * (ratMat a : Matrix (Fin N) (Fin N) F₀) i j =
        algebraMap (𝓞 F₀) F₀ p) ∧
    (∃ q : 𝓞 F₀,
      algebraMap (𝓞 F₀) F₀ (denom a) *
        (((ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j =
        algebraMap (𝓞 F₀) F₀ q)
  /-- Local diagonal scaling factors at real places. -/
  realScale : Fin numCusps → RealPlace F₀ → Fin N → ℝˣ
  /-- Local diagonal scaling factors at complex places. -/
  cpxScale : Fin numCusps → ComplexPlace F₀ → Fin N → ℂˣ
  /-- Unit modulus of real scaling ratios `|s_{a,w,i} * s_{a,w,j}⁻¹| = 1`. -/
  realUnit : ∀ (a : Fin numCusps) (w : RealPlace F₀) (i j : Fin N),
    |(realScale a w i : ℝ) * ((realScale a w j)⁻¹ : ℝ)| = 1
  /-- Constancy of complex scaling factors across indices `i, j`. -/
  cpxSame : ∀ (a : Fin numCusps) (w : ComplexPlace F₀) (i j : Fin N),
    cpxScale a w i = cpxScale a w j
  /-- Exact entrywise relation between `archMat` and `ratMat` at real places. -/
  realEntry : ∀ (a b : Fin numCusps) (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
    (w : RealPlace F₀) (i j : Fin N),
    ((archMat b * archEmbed F₀ N γ * (archMat a)⁻¹).1 w).1 i j =
      (realScale b w i : ℝ) *
        realFieldHom w (((ratMat b *
          Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
            (ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j) *
        ((realScale a w j)⁻¹ : ℝ)
  /-- Exact entrywise relation between `archMat` and `ratMat` at complex places. -/
  cpxEntry : ∀ (a b : Fin numCusps) (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
    (w : ComplexPlace F₀) (i j : Fin N),
    ((archMat b * archEmbed F₀ N γ * (archMat a)⁻¹).2 w).1 i j =
      (cpxScale b w i : ℂ) *
        cpxFieldHom w (((ratMat b *
          Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
            (ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j) *
        ((cpxScale a w j)⁻¹ : ℂ)
  /-- Global `SL_N(𝓞 F₀)` covering into `BalSiegel F₀ N ratioParam unipParam balParam`. -/
  cover : ∀ x : ArchProd F₀ N,
    ∃ (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (a : Fin numCusps),
      archMat a * (archEmbed F₀ N γ * x) ∈ BalSiegel F₀ N ratioParam unipParam balParam

private theorem exists_column_sweep {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (raw : RawCusps F₀ N) (a : Fin raw.numCusps)
    {D : 𝓞 F₀}
    (hD₁ : ∀ i j : Fin N, ∃ p : 𝓞 F₀,
      algebraMap (𝓞 F₀) F₀ D * (raw.ratMat a : Matrix (Fin N) (Fin N) F₀) i j =
        algebraMap (𝓞 F₀) F₀ p)
    (hD₂ : ∀ i j : Fin N, ∃ q : 𝓞 F₀,
      algebraMap (𝓞 F₀) F₀ D *
        (((raw.ratMat a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j =
        algebraMap (𝓞 F₀) F₀ q)
    {C_a : ℝ}
    (hC_approx : ∀ (zR : RealPlace F₀ → ℝ) (zC : ComplexPlace F₀ → ℂ),
      ∃ y : 𝓞 F₀,
        (∀ w : RealPlace F₀,
          ‖realFieldHom w (algebraMap (𝓞 F₀) F₀ (D ^ 2 * y)) - zR w‖ ≤ C_a) ∧
        (∀ w : ComplexPlace F₀,
          ‖cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (D ^ 2 * y)) - zC w‖ ≤ C_a))
    (x : ArchProd F₀ N) (γ₁ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
    (uR₁ kR₁ : RealPlace F₀ → GL (Fin N) ℝ)
    (uC₁ kC₁ : ComplexPlace F₀ → GL (Fin N) ℂ)
    (dR : RealPlace F₀ → Fin N → ℝ) (dC : ComplexPlace F₀ → Fin N → ℝ)
    (huR₁ : ∀ w, uR₁ w ∈ TauCeti.upperUnitriangularGroup (Fin N) ℝ)
    (huC₁ : ∀ w, uC₁ w ∈ TauCeti.upperUnitriangularGroup (Fin N) ℂ)
    (hEqR₁ : ∀ w : RealPlace F₀,
      ((raw.archMat a * (archEmbed F₀ N γ₁ * x)).1 w).1 =
        (uR₁ w : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (dR w) *
          (kR₁ w : Matrix (Fin N) (Fin N) ℝ))
    (hEqC₁ : ∀ w : ComplexPlace F₀,
      ((raw.archMat a * (archEmbed F₀ N γ₁ * x)).2 w).1 =
        (uC₁ w : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (dC w i : ℂ)) *
          (kC₁ w : Matrix (Fin N) (Fin N) ℂ)) :
    ∃ (γN : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
      (uRN : RealPlace F₀ → GL (Fin N) ℝ)
      (uCN : ComplexPlace F₀ → GL (Fin N) ℂ),
      (∀ w, uRN w ∈ TauCeti.upperUnitriangularGroup (Fin N) ℝ) ∧
      (∀ w, uCN w ∈ TauCeti.upperUnitriangularGroup (Fin N) ℂ) ∧
      (∀ (w : RealPlace F₀) (i j : Fin N), i < j →
        ‖(uRN w : Matrix (Fin N) (Fin N) ℝ) i j‖ ≤ C_a) ∧
      (∀ (w : ComplexPlace F₀) (i j : Fin N), i < j →
        ‖(uCN w : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ C_a) ∧
      (∀ w : RealPlace F₀, ((raw.archMat a * (archEmbed F₀ N γN * x)).1 w).1 =
        (uRN w : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (dR w) *
          (kR₁ w : Matrix (Fin N) (Fin N) ℝ)) ∧
      (∀ w : ComplexPlace F₀, ((raw.archMat a * (archEmbed F₀ N γN * x)).2 w).1 =
        (uCN w : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (dC w i : ℂ)) *
          (kC₁ w : Matrix (Fin N) (Fin N) ℂ)) := by
  have hsweep : ∀ n : ℕ, n ≤ N →
      ∃ (γn : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
        (uRn : RealPlace F₀ → GL (Fin N) ℝ)
        (uCn : ComplexPlace F₀ → GL (Fin N) ℂ),
        (∀ w, uRn w ∈ TauCeti.upperUnitriangularGroup (Fin N) ℝ) ∧
        (∀ w, uCn w ∈ TauCeti.upperUnitriangularGroup (Fin N) ℂ) ∧
        (∀ (w : RealPlace F₀) (i j : Fin N), i < j → j.1 < n →
          ‖(uRn w : Matrix (Fin N) (Fin N) ℝ) i j‖ ≤ C_a) ∧
        (∀ (w : ComplexPlace F₀) (i j : Fin N), i < j → j.1 < n →
          ‖(uCn w : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ C_a) ∧
        (∀ w : RealPlace F₀, ((raw.archMat a * (archEmbed F₀ N γn * x)).1 w).1 =
          (uRn w : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (dR w) *
            (kR₁ w : Matrix (Fin N) (Fin N) ℝ)) ∧
        (∀ w : ComplexPlace F₀, ((raw.archMat a * (archEmbed F₀ N γn * x)).2 w).1 =
          (uCn w : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (dC w i : ℂ)) *
            (kC₁ w : Matrix (Fin N) (Fin N) ℂ)) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨γ₁, uR₁, uC₁, huR₁, huC₁,
        fun _ _ _ _ hj ↦ False.elim (Nat.not_lt_zero _ hj),
        fun _ _ _ _ hj ↦ False.elim (Nat.not_lt_zero _ hj),
        hEqR₁, hEqC₁⟩
    | succ n ih =>
      intro hn
      obtain ⟨γn, uRn, uCn, huRn, huCn, hbndRn, hbndCn, hEqRn, hEqCn⟩ :=
        ih (Nat.le_of_succ_le hn)
      let b : Fin N := ⟨n, hn⟩
      let σR (w : RealPlace F₀) (i : Fin N) : ℝ :=
        (raw.realScale a w i : ℝ) * ((raw.realScale a w b)⁻¹ : ℝ)
      have hσ_abs : ∀ (w : RealPlace F₀) (i : Fin N), |σR w i| = 1 :=
        fun w i ↦ raw.realUnit a w i b
      have hσ_ne : ∀ (w : RealPlace F₀) (i : Fin N), σR w i ≠ 0 :=
        fun w i h0 ↦ one_ne_zero (by rw [← hσ_abs w i, h0, abs_zero])
      have hy_ex : ∀ i : Fin N, ∃ y : 𝓞 F₀,
          (∀ w : RealPlace F₀,
            ‖σR w i * realFieldHom w (algebraMap (𝓞 F₀) F₀ (D ^ 2 * y)) +
              (uRn w : Matrix (Fin N) (Fin N) ℝ) i b‖ ≤ C_a) ∧
          (∀ w : ComplexPlace F₀,
            ‖cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (D ^ 2 * y)) +
              (uCn w : Matrix (Fin N) (Fin N) ℂ) i b‖ ≤ C_a) := by
        intro i
        let zR (w : RealPlace F₀) : ℝ :=
          -((σR w i)⁻¹ * (uRn w : Matrix (Fin N) (Fin N) ℝ) i b)
        let zC (w : ComplexPlace F₀) : ℂ := -((uCn w : Matrix (Fin N) (Fin N) ℂ) i b)
        obtain ⟨y, hyR, hyC⟩ := hC_approx zR zC
        refine ⟨y, fun w ↦ ?_, fun w ↦ ?_⟩
        · have hrew : σR w i * realFieldHom w (algebraMap (𝓞 F₀) F₀ (D ^ 2 * y)) +
              (uRn w : Matrix (Fin N) (Fin N) ℝ) i b =
              σR w i *
                (realFieldHom w (algebraMap (𝓞 F₀) F₀ (D ^ 2 * y)) - zR w) := by
            dsimp [zR]
            field_simp [hσ_ne w i]
            ring
          rw [hrew, norm_mul, Real.norm_eq_abs (σR w i), hσ_abs w i, one_mul]
          exact hyR w
        · simpa [zC, sub_neg_eq_add] using hyC w
      choose yCol hyCol using hy_ex
      let rInt (i : Fin N) : 𝓞 F₀ := if i < b then D ^ 2 * yCol i else 0
      have hdet_shear : (colShearMat b rInt).det = 1 := by
        have htri := (TauCeti.UpperUnitriangularGroup.mem_iff.mp (colShear_mem_upper b rInt))
        rw [colShear_coe] at htri
        rw [Matrix.det_of_isUpperTriangular htri.isUpperTriangular]
        exact Finset.prod_eq_one fun i _ ↦ htri.apply_diag i
      let ηStep : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) := ⟨colShearMat b rInt, hdet_shear⟩
      have hηStep_dvd : ∀ i j : Fin N,
          D ^ 2 ∣ ((ηStep : Matrix (Fin N) (Fin N) (𝓞 F₀)) - 1) i j := fun i j ↦ by
        rw [Matrix.sub_apply]
        by_cases hij : i = j
        · subst hij
          simp [ηStep, colShearMat]
        · rw [Matrix.one_apply_ne hij, sub_zero]
          change D ^ 2 ∣ colShearMat b rInt i j
          dsimp [colShearMat]
          simp only [hij, ↓reduceIte]
          by_cases hjb : j = b ∧ i < b
          · simp only [hjb, and_self, ↓reduceIte]
            dsimp [rInt]
            simp only [hjb.2, ↓reduceIte]
            exact dvd_mul_right _ _
          · simp only [hjb, ↓reduceIte]
            exact dvd_zero _
      obtain ⟨γStep, hγStep⟩ := conj_congruent_sl (raw.ratMat a) hD₁ hD₂ ηStep hηStep_dvd
      have hconj_step :
          raw.ratMat a * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γStep.toGL *
            (raw.ratMat a)⁻¹ =
          Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) ηStep.toGL := by
        rw [hγStep]
        group
      let rR (w : RealPlace F₀) (i : Fin N) : ℝ :=
        σR w i * realFieldHom w (algebraMap (𝓞 F₀) F₀ (D ^ 2 * yCol i))
      let rC (w : ComplexPlace F₀) (i : Fin N) : ℂ :=
        cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (D ^ 2 * yCol i))
      have hL_step_R : ∀ w : RealPlace F₀,
          ((raw.archMat a * archEmbed F₀ N γStep * (raw.archMat a)⁻¹).1 w).1 =
            colShearMat b (rR w) := by
        intro w
        ext i j
        rw [raw.realEntry a a γStep w i j, hconj_step]
        change (raw.realScale a w i : ℝ) *
          realFieldHom w (((colShearMat b rInt).map (algebraMap (𝓞 F₀) F₀)) i j) *
          ((raw.realScale a w j)⁻¹ : ℝ) = _
        dsimp [colShearMat, rInt]
        by_cases hij : i = j
        · subst hij
          simp
        · simp only [hij, ↓reduceIte]
          by_cases hjb : j = b ∧ i < b
          · rcases hjb with ⟨rfl, hib⟩
            simp only [and_self, ↓reduceIte, hib]
            dsimp [rR, σR]
            ring
          · simp [hjb]
      have hL_step_C : ∀ w : ComplexPlace F₀,
          ((raw.archMat a * archEmbed F₀ N γStep * (raw.archMat a)⁻¹).2 w).1 =
            colShearMat b (rC w) := by
        intro w
        ext i j
        rw [raw.cpxEntry a a γStep w i j, hconj_step]
        change (raw.cpxScale a w i : ℂ) *
          cpxFieldHom w (((colShearMat b rInt).map (algebraMap (𝓞 F₀) F₀)) i j) *
          ((raw.cpxScale a w j)⁻¹ : ℂ) = _
        have hsame : raw.cpxScale a w i = raw.cpxScale a w j := raw.cpxSame a w i j
        dsimp [colShearMat, rInt]
        by_cases hij : i = j
        · subst hij
          simp
        · simp only [hij, ↓reduceIte]
          by_cases hjb : j = b ∧ i < b
          · rcases hjb with ⟨rfl, hib⟩
            simp only [and_self, ↓reduceIte, hib, hsame]
            dsimp [rC]
            calc (raw.cpxScale a w b : ℂ) *
                    cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (D ^ 2 * yCol i)) *
                    (raw.cpxScale a w b : ℂ)⁻¹
                = ((raw.cpxScale a w b : ℂ) * (raw.cpxScale a w b : ℂ)⁻¹) *
                    cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (D ^ 2 * yCol i)) := by ring
              _ = cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (D ^ 2 * yCol i)) := by
                    rw [mul_inv_cancel₀ (raw.cpxScale a w b).ne_zero, one_mul]
          · simp [hjb]
      let uRn' (w : RealPlace F₀) : GL (Fin N) ℝ := colShear b (rR w) * uRn w
      let uCn' (w : ComplexPlace F₀) : GL (Fin N) ℂ := colShear b (rC w) * uCn w
      refine ⟨γStep * γn, uRn', uCn',
        fun w ↦ mul_mem (colShear_mem_upper b (rR w)) (huRn w),
        fun w ↦ mul_mem (colShear_mem_upper b (rC w)) (huCn w),
        fun w i j hij hj ↦ ?_, fun w i j hij hj ↦ ?_,
        fun w ↦ ?_, fun w ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
        · have hjb : j < b := hj_lt
          rw [colShear_mul_lt b (rR w) (huRn w) i hjb]
          exact hbndRn w i j hij hj_lt
        · have hjb_eq : j = b := Fin.ext hj_eq
          subst hjb_eq
          rw [colShear_mul_eq b (rR w) (huRn w) hij, add_comm]
          exact (hyCol i).1 w
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
        · have hjb : j < b := hj_lt
          rw [colShear_mul_lt b (rC w) (huCn w) i hjb]
          exact hbndCn w i j hij hj_lt
        · have hjb_eq : j = b := Fin.ext hj_eq
          subst hjb_eq
          rw [colShear_mul_eq b (rC w) (huCn w) hij, add_comm]
          exact (hyCol i).2 w
      · have hassoc : raw.archMat a * (archEmbed F₀ N (γStep * γn) * x) =
            (raw.archMat a * archEmbed F₀ N γStep * (raw.archMat a)⁻¹) *
              (raw.archMat a * (archEmbed F₀ N γn * x)) := by
          rw [map_mul]
          group
        rw [hassoc]
        change ((raw.archMat a * archEmbed F₀ N γStep * (raw.archMat a)⁻¹).1 w).1 *
          ((raw.archMat a * (archEmbed F₀ N γn * x)).1 w).1 = _
        rw [hL_step_R w, hEqRn w]
        simp only [uRn', Units.val_mul, colShear_coe, Matrix.mul_assoc]
      · have hassoc : raw.archMat a * (archEmbed F₀ N (γStep * γn) * x) =
            (raw.archMat a * archEmbed F₀ N γStep * (raw.archMat a)⁻¹) *
              (raw.archMat a * (archEmbed F₀ N γn * x)) := by
          rw [map_mul]
          group
        rw [hassoc]
        change ((raw.archMat a * archEmbed F₀ N γStep * (raw.archMat a)⁻¹).2 w).1 *
          ((raw.archMat a * (archEmbed F₀ N γn * x)).2 w).1 = _
        rw [hL_step_C w, hEqCn w]
        simp only [uCn', Units.val_mul, colShear_coe, Matrix.mul_assoc]
  obtain ⟨γN, uRN, uCN, huRN, huCN, hbndRN, hbndCN, hEqRN, hEqCN⟩ := hsweep N le_rfl
  exact ⟨γN, uRN, uCN, huRN, huCN,
    fun w i j hij ↦ hbndRN w i j hij j.isLt,
    fun w i j hij ↦ hbndCN w i j hij j.isLt,
    hEqRN, hEqCN⟩

private theorem exists_unit_log_approx (F₀ : Type*) [Field F₀] [NumberField F₀] :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {inst : Fintype (InfinitePlace F₀)} (z : InfinitePlace F₀ → ℝ),
      @Finset.sum _ _ _ (@Finset.univ _ inst) z = 0 →
      ∃ u : (𝓞 F₀)ˣ, ∀ w : InfinitePlace F₀,
        |(w.mult : ℝ) * Real.log (w (algebraMap (𝓞 F₀) F₀ (u : 𝓞 F₀))) - z w| ≤ R := by
  obtain ⟨R, hR, hA⟩ :=
    TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le
      (∅ : Finset (HeightOneSpectrum (𝓞 F₀)))
  refine ⟨R, hR, fun {inst} z hz ↦ ?_⟩
  obtain ⟨u_s, hu_s, _⟩ := hA z (fun _ ↦ 0) (by
    rw [Finset.sum_empty, add_zero]
    exact (Finset.sum_bij
      (s := @Finset.univ (InfinitePlace F₀) InfinitePlace.fintype)
      (t := @Finset.univ (InfinitePlace F₀) inst)
      (fun w _ ↦ w)
      (fun w _ ↦ @Finset.mem_univ _ inst w)
      (fun _ _ _ _ h ↦ h)
      (fun w _ ↦ ⟨w, @Finset.mem_univ _ InfinitePlace.fintype w, rfl⟩)
      (fun _ _ ↦ rfl)).trans hz)
  have hmem : (u_s : F₀ˣ) ∈ (∅ : Set (HeightOneSpectrum (𝓞 F₀))).unit F₀ := by
    simpa only [Finset.coe_empty] using u_s.2
  obtain ⟨u₀, hu₀⟩ := (Set.mem_unit_empty_iff (R := 𝓞 F₀) F₀).mp hmem
  refine ⟨u₀, fun w ↦ ?_⟩
  rw [hu₀]
  exact hu_s w

/-- **Existence of Cross-Place Balanced Finite-Cusp Siegel Coverings (`1 ≤ N`)**: every number
field `F₀` and rank `1 ≤ N` admit a `CuspCover F₀ N` (`\label{thm:gs-bsc-main}`). -/
theorem exists_cusp_cover (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N) :
    Nonempty (CuspCover F₀ N) := by
  classical
  let raw := rawCusps F₀ hN
  let r := raw.numCusps
  let c₁ := raw.ratioParam
  have hc₁ : 0 < c₁ := raw.posRatio
  let δ := raw.ratMat
  let θ := raw.archMat
  have hclear_all : ∀ a : Fin r, ∃ D : 𝓞 F₀, D ≠ 0 ∧
      (∀ i j : Fin N, ∃ p : 𝓞 F₀,
        algebraMap (𝓞 F₀) F₀ D * (δ a : Matrix (Fin N) (Fin N) F₀) i j =
          algebraMap (𝓞 F₀) F₀ p) ∧
      (∀ i j : Fin N, ∃ q : 𝓞 F₀,
        algebraMap (𝓞 F₀) F₀ D * (((δ a)⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j =
          algebraMap (𝓞 F₀) F₀ q) :=
    fun a ↦ clear_gl_denom (δ a)
  choose D hD_ne hD₁ hD₂ using hclear_all
  have hfin_quot : ∀ a : Fin r, Finite (𝓞 F₀ ⧸ Ideal.span {(D a) ^ 2}) := fun a ↦
    Ring.HasFiniteQuotients.finiteQuotient
      (Submodule.span_singleton_eq_bot.not.mpr (pow_ne_zero 2 (hD_ne a)))
  let m : ℕ := ∏ a : Fin r, Nat.card (𝓞 F₀ ⧸ Ideal.span {(D a) ^ 2})ˣ
  have hm_pos : 0 < m := Finset.prod_pos fun a _ ↦ by
    have _ := hfin_quot a
    exact Nat.card_pos
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hpow_dvd : ∀ (v : (𝓞 F₀)ˣ) (a : Fin r),
      (D a) ^ 2 ∣ (((v ^ m : (𝓞 F₀)ˣ) : 𝓞 F₀) - 1) := fun v a ↦ by
    have _ := hfin_quot a
    let qHom := Ideal.Quotient.mk (Ideal.span {(D a) ^ 2})
    let vBar : (𝓞 F₀ ⧸ Ideal.span {(D a) ^ 2})ˣ := Units.map qHom.toMonoidHom v
    rcases Finset.dvd_prod_of_mem (fun b ↦ Nat.card (𝓞 F₀ ⧸ Ideal.span {(D b) ^ 2})ˣ)
      (Finset.mem_univ a) with ⟨k, hk⟩
    have hv_one : vBar ^ m = 1 := by
      dsimp [m]
      rw [hk, pow_mul, pow_card_eq_one', one_pow]
    have hq_eq : qHom (((v ^ m : (𝓞 F₀)ˣ) : 𝓞 F₀) - 1) = 0 := by
      rw [map_sub, map_one]
      have hval : qHom (((v ^ m : (𝓞 F₀)ˣ) : 𝓞 F₀)) = ((vBar ^ m : _) : _) := by
        rw [← map_pow]
        rfl
      rw [hval, hv_one, Units.val_one, sub_self]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq_eq)
  obtain ⟨R_unit, hR_nn, hR_approx⟩ := exists_unit_log_approx F₀
  let E_bal : ℝ := (N : ℝ) * ((m : ℝ) * R_unit)
  have hE_nn : 0 ≤ E_bal := by positivity
  let B : ℝ := Real.exp E_bal
  have hB_ge : 1 ≤ B := Real.one_le_exp hE_nn
  have hB_pos : 0 < B := Real.exp_pos E_bal
  let c₀ : ℝ := c₁ * (B ^ 2)⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le : c₀ ≤ c₁ := by
    have hB2 : 1 ≤ B ^ 2 := by nlinarith
    exact mul_le_of_le_one_right hc₁.le (inv_le_one_of_one_le₀ hB2)
  have hC_all : ∀ a : Fin r, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (zR : RealPlace F₀ → ℝ) (zC : ComplexPlace F₀ → ℂ),
        ∃ y : 𝓞 F₀,
          (∀ w : RealPlace F₀,
            ‖realFieldHom w (algebraMap (𝓞 F₀) F₀ ((D a) ^ 2 * y)) - zR w‖ ≤ C) ∧
          (∀ w : ComplexPlace F₀,
            ‖cpxFieldHom w (algebraMap (𝓞 F₀) F₀ ((D a) ^ 2 * y)) - zC w‖ ≤ C) :=
    fun a ↦ exists_cong_approx (pow_ne_zero 2 (hD_ne a))
  choose C_cusp hC_nn hC_approx using hC_all
  let M : ℝ := ∑ a : Fin r, C_cusp a
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun a _ ↦ hC_nn a
  refine ⟨⟨r, c₀, M, B, hc₀_pos, hM_nn, hB_ge, δ, θ, D, hD_ne,
    fun a i j ↦ ⟨hD₁ a i j, hD₂ a i j⟩, raw.realScale, raw.cpxScale, raw.realUnit, raw.cpxSame,
    raw.realEntry, raw.cpxEntry, fun x ↦ ?_⟩⟩
  obtain ⟨γ₀, a, hR₀, hC₀⟩ := raw.cover x
  have hR_iw : ∀ w : RealPlace F₀, ∃ (u : GL (Fin N) ℝ) (d : Fin N → ℝ) (k : GL (Fin N) ℝ),
      u ∈ TauCeti.upperUnitriangularGroup (Fin N) ℝ ∧
      (∀ i, 0 < d i) ∧
      (∀ (i : ℕ) (hi : i + 1 < N), c₁ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
      k ∈ unitarySubgroup (GL (Fin N) ℝ) ∧
      ((θ a * (archEmbed F₀ N γ₀ * x)).1 w).1 =
        (u : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal d * (k : Matrix (Fin N) (Fin N) ℝ) := by
    intro w
    have hw := hR₀ w
    rw [mem_siegelSL, Dynamics.siegelSetGL_def] at hw
    rcases hw with ⟨u, d, k, hu, _, hd_pos, hd_rat, hk, hEq⟩
    exact ⟨u, d, k, hu, hd_pos, hd_rat, hk, hEq⟩
  have hC_iw : ∀ w : ComplexPlace F₀, ∃ (u : GL (Fin N) ℂ) (d : Fin N → ℝ) (k : GL (Fin N) ℂ),
      u ∈ TauCeti.upperUnitriangularGroup (Fin N) ℂ ∧
      (∀ i, 0 < d i) ∧
      (∀ (i : ℕ) (hi : i + 1 < N), c₁ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
      k ∈ unitarySubgroup (GL (Fin N) ℂ) ∧
      ((θ a * (archEmbed F₀ N γ₀ * x)).2 w).1 =
        (u : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
          (k : Matrix (Fin N) (Fin N) ℂ) := by
    intro w
    have hw := hC₀ w
    rw [mem_siegelSL, Dynamics.siegelSetGL_def] at hw
    rcases hw with ⟨u, d, k, hu, _, hd_pos, hd_rat, hk, hEq⟩
    exact ⟨u, d, k, hu, hd_pos, hd_rat, hk, hEq⟩
  choose uR₀ dR₀ kR₀ huR₀ hdR₀_pos hdR₀_rat hkR₀ hEqR₀ using hR_iw
  choose uC₀ dC₀ kC₀ huC₀ hdC₀_pos hdC₀_rat hkC₀ hEqC₀ using hC_iw
  let dLoc (w : InfinitePlace F₀) (i : Fin N) : ℝ :=
    if hw : w.IsReal then dR₀ ⟨w, hw⟩ i
    else dC₀ ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩ i
  have hdLoc_pos : ∀ (w : InfinitePlace F₀) (i : Fin N), 0 < dLoc w i := fun w i ↦ by
    dsimp [dLoc]
    by_cases hw : w.IsReal
    · simp only [hw, ↓reduceDIte]
      exact hdR₀_pos ⟨w, hw⟩ i
    · simp only [hw, ↓reduceDIte]
      exact hdC₀_pos ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩ i
  have hdLoc_rat : ∀ (w : InfinitePlace F₀) (i : ℕ) (hi : i + 1 < N),
      c₁ * dLoc w ⟨i + 1, hi⟩ ≤ dLoc w ⟨i, Nat.lt_of_succ_lt hi⟩ := fun w i hi ↦ by
    dsimp [dLoc]
    by_cases hw : w.IsReal
    · simp only [hw, ↓reduceDIte]
      exact hdR₀_rat ⟨w, hw⟩ i hi
    · simp only [hw, ↓reduceDIte]
      exact hdC₀_rat ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩ i hi
  have hdLoc_sum_log : ∀ w : InfinitePlace F₀, ∑ i : Fin N, Real.log (dLoc w i) = 0 := fun w ↦ by
    rw [← Real.log_prod fun i _ ↦ (hdLoc_pos w i).ne']
    have hprod : ∏ i : Fin N, dLoc w i = 1 := by
      dsimp [dLoc]
      by_cases hw : w.IsReal
      · simp only [hw, ↓reduceDIte]
        exact prod_diag_eq_one ((θ a * (archEmbed F₀ N γ₀ * x)).1 ⟨w, hw⟩)
          (huR₀ ⟨w, hw⟩) (hdR₀_pos ⟨w, hw⟩) (hkR₀ ⟨w, hw⟩) (hEqR₀ ⟨w, hw⟩)
      · simp only [hw, ↓reduceDIte]
        let wC : ComplexPlace F₀ := ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
        exact prod_diag_eq_one ((θ a * (archEmbed F₀ N γ₀ * x)).2 wC)
          (huC₀ wC) (hdC₀_pos wC) (hkC₀ wC) (hEqC₀ wC)
    rw [hprod, Real.log_one]
  let Wsum : ℝ := ∑ w : InfinitePlace F₀, (w.mult : ℝ)
  have hW_pos : 0 < Wsum := by
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F₀))
    have hw₀ : 0 < (w₀.mult : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero w₀.mult_ne_zero)
    exact lt_of_lt_of_le hw₀
      (Finset.single_le_sum (fun w _ ↦ Nat.cast_nonneg w.mult) (Finset.mem_univ w₀))
  let logT (i : Fin N) : ℝ :=
    Wsum⁻¹ * ∑ w : InfinitePlace F₀, (w.mult : ℝ) * Real.log (dLoc w i)
  let t (i : Fin N) : ℝ := Real.exp (logT i)
  have ht_pos : ∀ i : Fin N, 0 < t i := fun i ↦ Real.exp_pos (logT i)
  have hlogT_sum : ∑ i : Fin N, logT i = 0 := by
    dsimp [logT]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hz : (∑ w : InfinitePlace F₀, ∑ i : Fin N, (w.mult : ℝ) * Real.log (dLoc w i)) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      rw [← Finset.mul_sum, hdLoc_sum_log w, mul_zero]
    rw [hz, mul_zero]
  have ht_prod : ∏ i : Fin N, t i = 1 := by
    dsimp [t]
    rw [← Real.exp_sum, hlogT_sum, Real.exp_zero]
  have ht_rat_c₁ : ∀ (i : ℕ) (hi : i + 1 < N),
      c₁ * t ⟨i + 1, hi⟩ ≤ t ⟨i, Nat.lt_of_succ_lt hi⟩ := fun i hi ↦ by
    have hlog_le : Real.log c₁ + logT ⟨i + 1, hi⟩ ≤ logT ⟨i, Nat.lt_of_succ_lt hi⟩ := by
      have hw_le : ∀ w : InfinitePlace F₀,
          (w.mult : ℝ) * Real.log c₁ + (w.mult : ℝ) * Real.log (dLoc w ⟨i + 1, hi⟩) ≤
            (w.mult : ℝ) * Real.log (dLoc w ⟨i, Nat.lt_of_succ_lt hi⟩) := fun w ↦ by
        rw [← mul_add, ← Real.log_mul hc₁.ne' (hdLoc_pos w ⟨i + 1, hi⟩).ne']
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (mul_pos hc₁ (hdLoc_pos w ⟨i + 1, hi⟩)) (hdLoc_rat w i hi))
          (Nat.cast_nonneg w.mult)
      have hsum_le := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hw_le w
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_le
      have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hW_pos).le
      dsimp [logT]
      rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hW_pos.ne', one_mul] at hmul
    rw [← Real.exp_log hc₁]
    dsimp [t]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hlog_le
  have ht_rat : ∀ (i : ℕ) (hi : i + 1 < N),
      c₀ * t ⟨i + 1, hi⟩ ≤ t ⟨i, Nat.lt_of_succ_lt hi⟩ :=
    fun i hi ↦ (mul_le_mul_of_nonneg_right hc₀_le (ht_pos _).le).trans (ht_rat_c₁ i hi)
  have hu_base_ex : ∀ j : Fin N, ∃ u : (𝓞 F₀)ˣ, ∀ w : InfinitePlace F₀,
      |(w.mult : ℝ) * Real.log (w (algebraMap (𝓞 F₀) F₀ (u : 𝓞 F₀))) -
        (m : ℝ)⁻¹ * ((w.mult : ℝ) * ( logT j - Real.log (dLoc w j)))| ≤ R_unit := by
    intro j
    let z (w : InfinitePlace F₀) : ℝ :=
      (m : ℝ)⁻¹ * ((w.mult : ℝ) * (logT j - Real.log (dLoc w j)))
    have hz_sum : ∑ w : InfinitePlace F₀, z w = 0 := by
      dsimp [z]
      rw [← Finset.mul_sum]
      have hsub : (∑ w : InfinitePlace F₀, (w.mult : ℝ) * (logT j - Real.log (dLoc w j))) =
          Wsum * logT j - ∑ w : InfinitePlace F₀, (w.mult : ℝ) * Real.log (dLoc w j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rfl
      rw [hsub]
      dsimp [logT]
      rw [← mul_assoc, mul_inv_cancel₀ hW_pos.ne', one_mul, sub_self, mul_zero]
    exact hR_approx z hz_sum
  choose uBase huBase using hu_base_ex
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  let vRaw (i : Fin N) : (𝓞 F₀)ˣ :=
    if i = iLast then (∏ j ∈ Finset.univ.erase iLast, uBase j)⁻¹ else uBase i
  let uVec (i : Fin N) : (𝓞 F₀)ˣ := (vRaw i) ^ m
  have hv_prod : ∏ i : Fin N, vRaw i = 1 := by
    rw [← Finset.mul_prod_erase Finset.univ vRaw (Finset.mem_univ iLast)]
    have hrest : (∏ j ∈ Finset.univ.erase iLast, vRaw j) =
        ∏ j ∈ Finset.univ.erase iLast, uBase j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ iLast := (Finset.mem_erase.mp hj).1
      dsimp [vRaw]
      simp only [hj_ne, ↓reduceIte]
    rw [hrest]
    dsimp [vRaw]
    simp only [↓reduceIte, inv_mul_cancel]
  have huVec_prod : ∏ i : Fin N, uVec i = 1 := by
    dsimp [uVec]
    rw [Finset.prod_pow, hv_prod, one_pow]
  have huVec_val_pos : ∀ (w : InfinitePlace F₀) (i : Fin N),
      0 < w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) := fun w i ↦ by
    have hne : algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀) ≠ 0 :=
      fun h0 ↦ (uVec i).ne_zero ((IsFractionRing.injective (𝓞 F₀) F₀)
        (h0.trans (map_zero _).symm))
    exact w.pos_iff.mpr hne
  have huVec_err : ∀ (w : InfinitePlace F₀) (i : Fin N),
      |Real.log (w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) * dLoc w i) - logT i| ≤ E_bal := by
    intro w i
    let L (j : Fin N) : ℝ :=
      (w.mult : ℝ) *
        (Real.log (w (algebraMap (𝓞 F₀) F₀ (uVec j : 𝓞 F₀))) + Real.log (dLoc w j) - logT j)
    have hL_ne : ∀ j ∈ Finset.univ.erase iLast, |L j| ≤ (m : ℝ) * R_unit := fun j hj ↦ by
      have hj_ne : j ≠ iLast := (Finset.mem_erase.mp hj).1
      have huv : uVec j = (uBase j) ^ m := by
        dsimp [uVec, vRaw]
        simp only [hj_ne, ↓reduceIte]
      have hlog_pow : Real.log (w (algebraMap (𝓞 F₀) F₀ (uVec j : 𝓞 F₀))) =
          (m : ℝ) * Real.log (w (algebraMap (𝓞 F₀) F₀ (uBase j : 𝓞 F₀))) := by
        rw [huv, Units.val_pow_eq_pow_val, map_pow, map_pow, Real.log_pow]
      have hmul : |(m : ℝ) *
          ((w.mult : ℝ) * Real.log (w (algebraMap (𝓞 F₀) F₀ (uBase j : 𝓞 F₀))) -
            (m : ℝ)⁻¹ * ((w.mult : ℝ) * (logT j - Real.log (dLoc w j))))| ≤
          (m : ℝ) * R_unit := by
        rw [abs_mul, abs_of_pos hm_real_pos]
        exact mul_le_mul_of_nonneg_left (huBase j w) hm_real_pos.le
      have hEq : (m : ℝ) *
          ((w.mult : ℝ) * Real.log (w (algebraMap (𝓞 F₀) F₀ (uBase j : 𝓞 F₀))) -
            (m : ℝ)⁻¹ * ((w.mult : ℝ) * (logT j - Real.log (dLoc w j)))) = L j := by
        dsimp [L]
        rw [hlog_pow, mul_sub, ← mul_assoc (m : ℝ) (m : ℝ)⁻¹, mul_inv_cancel₀ hm_real_pos.ne',
          one_mul]
        ring
      rwa [congrArg abs hEq] at hmul
    have hL_sum : ∑ j : Fin N, L j = 0 := by
      dsimp [L]
      rw [← Finset.mul_sum]
      have hsum_u : ∑ j : Fin N, Real.log (w (algebraMap (𝓞 F₀) F₀ (uVec j : 𝓞 F₀))) = 0 := by
        rw [← Real.log_prod fun j _ ↦ (huVec_val_pos w j).ne', ← map_prod, ← map_prod]
        have hp : (∏ j : Fin N, (uVec j : 𝓞 F₀)) = 1 := by
          change (∏ j : Fin N, Units.coeHom (𝓞 F₀) (uVec j)) = 1
          rw [← map_prod, huVec_prod, map_one]
        rw [hp, map_one, map_one, Real.log_one]
      have hsplit : (∑ j : Fin N,
          (Real.log (w (algebraMap (𝓞 F₀) F₀ (uVec j : 𝓞 F₀))) + Real.log (dLoc w j) -
            logT j)) =
          (∑ j : Fin N, Real.log (w (algebraMap (𝓞 F₀) F₀ (uVec j : 𝓞 F₀)))) +
            (∑ j : Fin N, Real.log (dLoc w j)) - (∑ j : Fin N, logT j) := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsplit, hsum_u, hdLoc_sum_log w, hlogT_sum]
      ring
    have hL_all : |L i| ≤ E_bal := by
      by_cases hi : i = iLast
      · subst hi
        have hlast_eq : L iLast = -∑ j ∈ Finset.univ.erase iLast, L j := by
          rw [← Finset.add_sum_erase Finset.univ L (Finset.mem_univ iLast)] at hL_sum
          linarith
        rw [hlast_eq, abs_neg]
        calc |∑ j ∈ Finset.univ.erase iLast, L j|
            ≤ ∑ j ∈ Finset.univ.erase iLast, |L j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.univ.erase iLast, ((m : ℝ) * R_unit) :=
              Finset.sum_le_sum hL_ne
          _ = ((Finset.univ.erase iLast).card : ℝ) * ((m : ℝ) * R_unit) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * ((m : ℝ) * R_unit) := by
              have hcard : ((Finset.univ.erase iLast).card : ℝ) ≤ (N : ℝ) := by
                exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
      · have hmem : i ∈ Finset.univ.erase iLast := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        exact (hL_ne i hmem).trans (le_mul_of_one_le_left (by positivity) h1N)
    have hmult_ge : (1 : ℝ) ≤ (w.mult : ℝ) :=
      Nat.one_le_cast.mpr (Nat.pos_of_ne_zero w.mult_ne_zero)
    have hlog_mul : Real.log (w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) * dLoc w i) - logT i =
        Real.log (w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀))) + Real.log (dLoc w i) - logT i := by
      rw [Real.log_mul (huVec_val_pos w i).ne' (hdLoc_pos w i).ne']
    rw [hlog_mul]
    have hle1 : |Real.log (w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀))) +
        Real.log (dLoc w i) - logT i| ≤ |L i| := by
      have hm_nn : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg w.mult
      have habs_m : |(w.mult : ℝ)| = (w.mult : ℝ) := abs_of_nonneg hm_nn
      dsimp [L]
      rw [abs_mul, habs_m]
      exact le_mul_of_one_le_left (abs_nonneg _) hmult_ge
    exact hle1.trans hL_all
  have hbal_bounds : ∀ (w : InfinitePlace F₀) (i : Fin N),
      B⁻¹ * t i ≤ w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) * dLoc w i ∧
        w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) * dLoc w i ≤ B * t i := fun w i ↦ by
    have habs := abs_le.mp (huVec_err w i)
    have hpos : 0 < w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) * dLoc w i :=
      mul_pos (huVec_val_pos w i) (hdLoc_pos w i)
    constructor
    · dsimp [B, t]
      rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (by linarith [habs.1])
    · dsimp [B, t]
      rw [← Real.exp_add, ← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (by linarith [habs.2])
  let ηBal : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) :=
    ⟨Matrix.diagonal (fun i ↦ (uVec i : 𝓞 F₀)), by
      rw [Matrix.det_diagonal]
      change (∏ i : Fin N, Units.coeHom (𝓞 F₀) (uVec i)) = 1
      rw [← map_prod, huVec_prod, map_one]⟩
  have hηBal_dvd : ∀ i j : Fin N,
      (D a) ^ 2 ∣ ((ηBal : Matrix (Fin N) (Fin N) (𝓞 F₀)) - 1) i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      rw [Matrix.sub_apply]
      change (D a) ^ 2 ∣ Matrix.diagonal (fun l ↦ (uVec l : 𝓞 F₀)) i i -
        (1 : Matrix (Fin N) (Fin N) (𝓞 F₀)) i i
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact hpow_dvd (vRaw i) a
    · simp [ηBal, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  obtain ⟨γBal, hγBal⟩ := conj_congruent_sl (δ a) (hD₁ a) (hD₂ a) ηBal hηBal_dvd
  have hconj_bal : δ a * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γBal.toGL *
      (δ a)⁻¹ = Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) ηBal.toGL := by
    rw [hγBal]
    group
  let γ₁ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) := γBal * γ₀
  have hL_bal_R : ∀ w : RealPlace F₀,
      ((θ a * archEmbed F₀ N γBal * (θ a)⁻¹).1 w).1 =
        Matrix.diagonal (fun i ↦ realFieldHom w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀))) := by
    intro w
    ext i j
    rw [raw.realEntry a a γBal w i j, hconj_bal]
    change (raw.realScale a w i : ℝ) *
      realFieldHom w (((ηBal : Matrix (Fin N) (Fin N) (𝓞 F₀)).map (algebraMap (𝓞 F₀) F₀)) i j) *
      ((raw.realScale a w j)⁻¹ : ℝ) = _
    by_cases hij : i = j
    · subst hij
      simp only [ηBal, Matrix.map_apply, Matrix.diagonal_apply_eq]
      calc (raw.realScale a w i : ℝ) *
              realFieldHom w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) *
              (raw.realScale a w i : ℝ)⁻¹
          = ((raw.realScale a w i : ℝ) * (raw.realScale a w i : ℝ)⁻¹) *
              realFieldHom w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) := by ring
        _ = realFieldHom w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) := by
              rw [mul_inv_cancel₀ (raw.realScale a w i).ne_zero, one_mul]
    · simp [ηBal, Matrix.diagonal_apply_ne _ hij]
  have hL_bal_C : ∀ w : ComplexPlace F₀,
      ((θ a * archEmbed F₀ N γBal * (θ a)⁻¹).2 w).1 =
        Matrix.diagonal (fun i ↦ cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀))) := by
    intro w
    ext i j
    rw [raw.cpxEntry a a γBal w i j, hconj_bal]
    change (raw.cpxScale a w i : ℂ) *
      cpxFieldHom w (((ηBal : Matrix (Fin N) (Fin N) (𝓞 F₀)).map (algebraMap (𝓞 F₀) F₀)) i j) *
      ((raw.cpxScale a w j)⁻¹ : ℂ) = _
    by_cases hij : i = j
    · subst hij
      simp only [ηBal, Matrix.map_apply, Matrix.diagonal_apply_eq]
      calc (raw.cpxScale a w i : ℂ) *
              cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) *
              (raw.cpxScale a w i : ℂ)⁻¹
          = ((raw.cpxScale a w i : ℂ) * (raw.cpxScale a w i : ℂ)⁻¹) *
              cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) := by ring
        _ = cpxFieldHom w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) := by
              rw [mul_inv_cancel₀ (raw.cpxScale a w i).ne_zero, one_mul]
    · simp [ηBal, Matrix.diagonal_apply_ne _ hij]
  let αR (w : RealPlace F₀) (i : Fin N) : ℝˣ :=
    Units.map ((realFieldHom w).comp (algebraMap (𝓞 F₀) F₀)).toMonoidHom (uVec i)
  let αC (w : ComplexPlace F₀) (i : Fin N) : ℂˣ :=
    Units.map ((cpxFieldHom w).comp (algebraMap (𝓞 F₀) F₀)).toMonoidHom (uVec i)
  have hR₁_ex : ∀ w : RealPlace F₀, ∃ (u' k' : GL (Fin N) ℝ),
      u' ∈ TauCeti.upperUnitriangularGroup (Fin N) ℝ ∧
      k' ∈ unitarySubgroup (GL (Fin N) ℝ) ∧
      ((θ a * (archEmbed F₀ N γ₁ * x)).1 w).1 =
        (u' : Matrix (Fin N) (Fin N) ℝ) *
          Matrix.diagonal (fun i ↦ ‖(αR w i : ℝ)‖ * dR₀ w i) *
          (k' : Matrix (Fin N) (Fin N) ℝ) := by
    intro w
    obtain ⟨u', k', hu', hk', hmul⟩ := mul_diag_iwasawa (αR w) (huR₀ w) (hkR₀ w)
    refine ⟨u', k', hu', hk', ?_⟩
    have hassoc : θ a * (archEmbed F₀ N γ₁ * x) =
        (θ a * archEmbed F₀ N γBal * (θ a)⁻¹) * (θ a * (archEmbed F₀ N γ₀ * x)) := by
      dsimp [γ₁]
      rw [map_mul]
      group
    rw [hassoc]
    change ((θ a * archEmbed F₀ N γBal * (θ a)⁻¹).1 w).1 *
      ((θ a * (archEmbed F₀ N γ₀ * x)).1 w).1 = _
    rw [hL_bal_R w, hEqR₀ w]
    exact hmul
  have hC₁_ex : ∀ w : ComplexPlace F₀, ∃ (u' k' : GL (Fin N) ℂ),
      u' ∈ TauCeti.upperUnitriangularGroup (Fin N) ℂ ∧
      k' ∈ unitarySubgroup (GL (Fin N) ℂ) ∧
      ((θ a * (archEmbed F₀ N γ₁ * x)).2 w).1 =
        (u' : Matrix (Fin N) (Fin N) ℂ) *
          Matrix.diagonal (fun i ↦ ((‖(αC w i : ℂ)‖ * dC₀ w i : ℝ) : ℂ)) *
          (k' : Matrix (Fin N) (Fin N) ℂ) := by
    intro w
    obtain ⟨u', k', hu', hk', hmul⟩ := mul_diag_iwasawa (αC w) (huC₀ w) (hkC₀ w)
    refine ⟨u', k', hu', hk', ?_⟩
    have hassoc : θ a * (archEmbed F₀ N γ₁ * x) =
        (θ a * archEmbed F₀ N γBal * (θ a)⁻¹) * (θ a * (archEmbed F₀ N γ₀ * x)) := by
      dsimp [γ₁]
      rw [map_mul]
      group
    rw [hassoc]
    change ((θ a * archEmbed F₀ N γBal * (θ a)⁻¹).2 w).1 *
      ((θ a * (archEmbed F₀ N γ₀ * x)).2 w).1 = _
    rw [hL_bal_C w, hEqC₀ w]
    exact hmul
  choose uR₁ kR₁ huR₁ hkR₁ hEqR₁ using hR₁_ex
  choose uC₁ kC₁ huC₁ hkC₁ hEqC₁ using hC₁_ex
  let dR (w : RealPlace F₀) (i : Fin N) : ℝ := ‖(αR w i : ℝ)‖ * dR₀ w i
  let dC (w : ComplexPlace F₀) (i : Fin N) : ℝ := ‖(αC w i : ℂ)‖ * dC₀ w i
  have hdR_eq_loc : ∀ (w : RealPlace F₀) (i : Fin N),
      dR w i = w.1 (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) * dLoc w.1 i := fun w i ↦ by
    have hn : ‖(αR w i : ℝ)‖ = w.1 (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) :=
      realFieldHom_norm w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀))
    dsimp only [dR]
    rw [hn]
    rcases w with ⟨w₀, hw₀⟩
    dsimp [dLoc]
    simp only [hw₀, ↓reduceDIte]
  have hdC_eq_loc : ∀ (w : ComplexPlace F₀) (i : Fin N),
      dC w i = w.1 (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) * dLoc w.1 i := fun w i ↦ by
    have hn : ‖(αC w i : ℂ)‖ = w.1 (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀)) :=
      cpxFieldHom_norm w (algebraMap (𝓞 F₀) F₀ (uVec i : 𝓞 F₀))
    dsimp only [dC]
    rw [hn]
    rcases w with ⟨w₀, hw₀⟩
    have hnot : ¬ w₀.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw₀
    dsimp [dLoc]
    simp only [hnot, ↓reduceDIte]
  have hd_from_bal : ∀ {d : Fin N → ℝ},
      (∀ i, B⁻¹ * t i ≤ d i ∧ d i ≤ B * t i) →
        (∀ i, 0 < d i) ∧
        (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) := by
    intro d hdb
    refine ⟨fun i ↦ lt_of_lt_of_le (mul_pos (inv_pos.mpr hB_pos) (ht_pos i)) (hdb i).1,
      fun i hi ↦ ?_⟩
    have h1 : B⁻¹ * d ⟨i + 1, hi⟩ ≤ t ⟨i + 1, hi⟩ := by
      have hm := mul_le_mul_of_nonneg_left (hdb ⟨i + 1, hi⟩).2 (inv_pos.mpr hB_pos).le
      rwa [inv_mul_cancel_left₀ hB_pos.ne'] at hm
    calc c₀ * d ⟨i + 1, hi⟩
        = (c₁ * B⁻¹) * (B⁻¹ * d ⟨i + 1, hi⟩) := by
          dsimp [c₀]
          ring
      _ ≤ (c₁ * B⁻¹) * t ⟨i + 1, hi⟩ :=
          mul_le_mul_of_nonneg_left h1 (mul_pos hc₁ (inv_pos.mpr hB_pos)).le
      _ = B⁻¹ * (c₁ * t ⟨i + 1, hi⟩) := by ring
      _ ≤ B⁻¹ * t ⟨i, Nat.lt_of_succ_lt hi⟩ :=
          mul_le_mul_of_nonneg_left (ht_rat_c₁ i hi) (inv_pos.mpr hB_pos).le
      _ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩ := (hdb ⟨i, Nat.lt_of_succ_lt hi⟩).1
  obtain ⟨γN, uRN, uCN, huRN, huCN, hbndRN, hbndCN, hEqRN, hEqCN⟩ :=
    exists_column_sweep raw a (hD₁ a) (hD₂ a) (hC_approx a) x γ₁ uR₁ kR₁ uC₁ kC₁ dR dC
      huR₁ huC₁ hEqR₁ hEqC₁
  have hCa_le_M : C_cusp a ≤ M :=
    Finset.single_le_sum (fun b _ ↦ hC_nn b) (Finset.mem_univ a)
  refine ⟨γN, a, t, ht_pos, ht_rat, ht_prod, fun w ↦ ?_, fun w ↦ ?_⟩
  · have hbalR : ∀ i : Fin N, B⁻¹ * t i ≤ dR w i ∧ dR w i ≤ B * t i := fun i ↦ by
      rw [hdR_eq_loc w i]
      exact hbal_bounds w.1 i
    obtain ⟨hdR_pos, hdR_rat⟩ := hd_from_bal hbalR
    exact ⟨uRN w, dR w, kR₁ w, huRN w,
      fun i j hij ↦ (hbndRN w i j hij).trans hCa_le_M,
      hdR_pos, hdR_rat, hbalR, hkR₁ w, hEqRN w⟩
  · have hbalC : ∀ i : Fin N, B⁻¹ * t i ≤ dC w i ∧ dC w i ≤ B * t i := fun i ↦ by
      rw [hdC_eq_loc w i]
      exact hbal_bounds w.1 i
    obtain ⟨hdC_pos, hdC_rat⟩ := hd_from_bal hbalC
    exact ⟨uCN w, dC w, kC₁ w, huCN w,
      fun i j hij ↦ (hbndCN w i j hij).trans hCa_le_M,
      hdC_pos, hdC_rat, hbalC, hkC₁ w, hEqCN w⟩

/-- Chosen balanced finite-cusp Siegel covering `cuspCover F₀ hN`
(`\label{thm:gs-bsc-main}`). -/
@[expose] def cuspCover (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N) :
    CuspCover F₀ N :=
  Classical.choice (exists_cusp_cover F₀ hN)

/-- Positivity of `(cuspCover F₀ hN).ratioParam` (`\label{thm:gs-bsc-main}`). -/
@[scoped simp]
theorem cuspCover_posRatio (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N) :
    0 < (cuspCover F₀ hN).ratioParam :=
  (cuspCover F₀ hN).posRatio

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness exercising `CuspCover`, `exists_cusp_cover`, and `cuspCover` over `ℚ` at rank
`12` (`\label{prop:gs-bsc-ground}`). -/
theorem ground_siegel_cover :
    Nonempty (CuspCover ℚ 12) ∧ 0 < (cuspCover ℚ (by omega : 1 ≤ 12)).ratioParam :=
  ⟨exists_cusp_cover ℚ (by omega), cuspCover_posRatio ℚ (by omega)⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.BalancedSiegelCover

end
