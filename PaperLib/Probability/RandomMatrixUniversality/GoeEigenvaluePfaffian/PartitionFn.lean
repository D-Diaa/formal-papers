/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.GOEDensity
public import PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.OrderedDensity

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Exact GOE Partition Function, Ratio Formula, and Unscaled Eigenvalue Density

This module connects the Hermite-rescaled GOE normalization constant
`ProbabilityTheory.goeRescaledNormConst` (from `GoeEigenvaluePfaffian.OrderedDensity`) to the
exact Gamma-product constant `ProbabilityTheory.goeOrderedNormalizingConst` (from `GOEDensity`),
defines the ordered eigenvalues and unscaled Weyl-chamber weight `exp (-∑ λ_i^2 / 4) * ∏_{i < j}
(λ_i - λ_j)` for the unscaled GOE (`N(0, 2)` diagonal and `N(0, 1)` off-diagonal entries, via
both `ProbabilityTheory.unscaledGoeMatrix` and `ProbabilityTheory.unscaledGoeMatrixReal`),
evaluates the exact partition function `Z_m` in both Gamma-product and `Γ(1 + j / 2) / Γ(3 / 2)`
forms, derives the exact pushforward density law, and proves the partition-function ratio identities
`2 * Z_{m - 1} / Z_m`.

## Main declarations

* `ProbabilityTheory.setIntegral_goeRescaledWeight_eq` and
  `ProbabilityTheory.goeRescaledNormConst_eq`: exact identification of `goeRescaledNormConst` with
  `(goeOrderedNormalizingConst N)⁻¹`.
* `ProbabilityTheory.goeUnscaledOrderedEigenvalues`,
  `ProbabilityTheory.goeUnscaledOrderedEigenvalues_eq_real`: decreasingly ordered eigenvalues of
  the unscaled GOE matrix and exact equivalence between `unscaledGoeMatrix` and
  `unscaledGoeMatrixReal`.
* `ProbabilityTheory.goeUnscaledWeight`, `ProbabilityTheory.goeUnscaledPartitionFn`,
  `ProbabilityTheory.goeUnscaledPartitionFn_eq_normgoe`,
  `ProbabilityTheory.setIntegral_goeUnscaledWeight_eq`: unscaled GOE Weyl-chamber weight and exact
  partition function `Z_m` in both product forms.
* `ProbabilityTheory.two_mul_goeUnscaledPartitionFn_div`,
  `ProbabilityTheory.two_mul_goeUnscaledPartitionFn_div_eq_paper`: exact partition-function ratio
  identities `2 * Z_{m - 1} / Z_m`.
* `ProbabilityTheory.goeUnscaledOrderedDensity`,
  `ProbabilityTheory.map_goeUnscaledOrderedEigenvalues_eq_withDensity`,
  `ProbabilityTheory.map_eigenvalues₀_unscaledGoeMatrixReal_eq_withDensity`,
  `ProbabilityTheory.ae_strictAnti_goeUnscaledOrderedEigenvalues`,
  `ProbabilityTheory.measureReal_goeUnscaledOrderedEigenvalues_eq_setIntegral`: exact unscaled GOE
  joint eigenvalue density law and almost-sure eigenvalue simplicity.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Identification of `goeRescaledNormConst` with `goeOrderedNormalizingConst` -/

/-- On strictly decreasing tuples, `twVdmProd₁` agrees with `tmVdmProd`. -/
theorem twVdmProd_eq_tmVdmProd_of_strictAnti {N : ℕ} {x : Fin N → ℝ} (hx : StrictAnti x) :
    twVdmProd₁ x = tmVdmProd x := by
  rw [twVdmProd_def, vandermondeProd_eq_prod_Ioi]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
  exact abs_of_pos (sub_pos.mpr (hx (Finset.mem_Ioi.mp hj)))

/-- On `{x : Fin N → ℝ | StrictAnti x}`, `goeOrderedPDFReal N x` equals
`(goeOrderedNormalizingConst N)⁻¹ * goeRescaledWeight x`. -/
theorem goeOrderedPDFReal_eq_mul_goeRescaledWeight {N : ℕ} {x : Fin N → ℝ} (hx : StrictAnti x) :
    goeOrderedPDFReal N x = (goeOrderedNormalizingConst N)⁻¹ * goeRescaledWeight x := by
  have hx_mem : x ∈ goeOrderedChamber N := by rwa [goeOrderedChamber_def]
  rw [goeOrderedPDFReal_of_mem N hx_mem, goeRescaledWeight_def,
    twVdmProd_eq_tmVdmProd_of_strictAnti hx]
  ring

private lemma measurableSet_strictAnti_fin (N : ℕ) :
    MeasurableSet {x : Fin N → ℝ | StrictAnti x} := by
  rw [← goeOrderedChamber_def N]
  exact measurableSet_goeOrderedChamber N

/-- Exact Lebesgue integral of `ENNReal.ofReal ∘ goeRescaledWeight` over the strictly decreasing
Weyl chamber. -/
theorem setLIntegral_goeRescaledWeight_eq (N : ℕ) :
    ∫⁻ x in {x : Fin N → ℝ | StrictAnti x}, ENNReal.ofReal (goeRescaledWeight x) ∂volume =
      ENNReal.ofReal (goeOrderedNormalizingConst N) := by
  have h1 := lintegral_goeOrderedPDF_eq_one N
  have hS := measurableSet_strictAnti_fin N
  have hC_pos : 0 < goeOrderedNormalizingConst N := goeOrderedNormalizingConst_pos N
  have h_eq :
      (fun x : Fin N → ℝ ↦ goeOrderedPDF N x) =
        {x : Fin N → ℝ | StrictAnti x}.indicator
          (fun x ↦ ENNReal.ofReal (goeOrderedNormalizingConst N)⁻¹ *
            ENNReal.ofReal (goeRescaledWeight x)) := by
    funext x
    by_cases hx : StrictAnti x
    · have hmem : x ∈ {y : Fin N → ℝ | StrictAnti y} := hx
      rw [Set.indicator_of_mem hmem, goeOrderedPDF_def,
        goeOrderedPDFReal_eq_mul_goeRescaledWeight hx,
        ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le)]
    · have hnot : x ∉ goeOrderedChamber N := by simpa [goeOrderedChamber_def] using hx
      have hnot' : x ∉ {y : Fin N → ℝ | StrictAnti y} := hx
      rw [Set.indicator_of_notMem hnot', goeOrderedPDF_def, goeOrderedPDFReal_of_not_mem N hnot,
        ENNReal.ofReal_zero]
  rw [h_eq, lintegral_indicator hS,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  have hmul := congrArg (ENNReal.ofReal (goeOrderedNormalizingConst N) * ·) h1
  rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le,
    mul_inv_cancel₀ hC_pos.ne', ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

/-- Exact Bochner integral of `goeRescaledWeight` over `{x : Fin N → ℝ | StrictAnti x}`. -/
theorem setIntegral_goeRescaledWeight_eq (N : ℕ) :
    ∫ x in {x : Fin N → ℝ | StrictAnti x}, goeRescaledWeight x ∂volume =
      goeOrderedNormalizingConst N := by
  have hS := measurableSet_strictAnti_fin N
  have hnn : 0 ≤ᵐ[volume.restrict {x : Fin N → ℝ | StrictAnti x}] goeRescaledWeight (N := N) :=
    (ae_restrict_iff' hS).mpr (.of_forall fun _ hx ↦ (goeRescaledWeight_pos_of_strictAnti hx).le)
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    (measurable_goeRescaledWeight N).aestronglyMeasurable,
    setLIntegral_goeRescaledWeight_eq N,
    ENNReal.toReal_ofReal (goeOrderedNormalizingConst_pos N).le]

/-- Exact formula for `ProbabilityTheory.goeRescaledNormConst N`:
`goeRescaledNormConst N = (goeOrderedNormalizingConst N)⁻¹`. -/
theorem goeRescaledNormConst_eq (N : ℕ) :
    goeRescaledNormConst N = (goeOrderedNormalizingConst N)⁻¹ := by
  rw [goeRescaledNormConst_def, setIntegral_goeRescaledWeight_eq N]

/-! ### Unscaled GOE ordered eigenvalues -/

/-- Decreasingly ordered eigenvalues of the unscaled GOE matrix `unscaledGoeMatrix m g`,
indexed by `Fin m`. -/
def goeUnscaledOrderedEigenvalues (m : ℕ) (g : Fin m × Fin m → ℝ) (i : Fin m) : ℝ :=
  (isHermitian_unscaledGoeMatrix m g).eigenvalues₀ (finCongr (Fintype.card_fin m).symm i)

/-- Definitional expansion of `ProbabilityTheory.goeUnscaledOrderedEigenvalues`. -/
theorem goeUnscaledOrderedEigenvalues_def (m : ℕ) (g : Fin m × Fin m → ℝ) (i : Fin m) :
    goeUnscaledOrderedEigenvalues m g i =
      (isHermitian_unscaledGoeMatrix m g).eigenvalues₀
        (finCongr (Fintype.card_fin m).symm i) := (rfl)

/-- `goeUnscaledOrderedEigenvalues m g` is nonincreasing (antitone) on `Fin m`. -/
theorem goeUnscaledOrderedEigenvalues_antitone (m : ℕ) (g : Fin m × Fin m → ℝ) :
    Antitone (goeUnscaledOrderedEigenvalues m g) := fun _ _ hij ↦
  (isHermitian_unscaledGoeMatrix m g).eigenvalues₀_antitone (Fin.le_def.mpr (by simpa using hij))

/-- `goeUnscaledOrderedEigenvalues m` is continuous in the Gaussian matrix entries `g`. -/
@[fun_prop]
theorem continuous_goeUnscaledOrderedEigenvalues (m : ℕ) :
    Continuous (goeUnscaledOrderedEigenvalues m) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun g ↦ (isHermitian_unscaledGoeMatrix m g).eigenvalues₀
    (finCongr (Fintype.card_fin m).symm i)
  exact (continuous_apply (finCongr (Fintype.card_fin m).symm i)).comp
    ((Matrix.continuous_eigenvalues₀ (n := Fin m) (𝕜 := ℂ)).comp
      ((continuous_unscaledGoeMatrix m).subtype_mk (isHermitian_unscaledGoeMatrix m)))

/-- `goeUnscaledOrderedEigenvalues m` is Borel measurable in the Gaussian matrix entries `g`. -/
@[fun_prop]
theorem measurable_goeUnscaledOrderedEigenvalues (m : ℕ) :
    Measurable (goeUnscaledOrderedEigenvalues m) :=
  (continuous_goeUnscaledOrderedEigenvalues m).measurable

/-- `goeUnscaledOrderedEigenvalues m g` agrees entrywise with the ordered eigenvalues of the real
symmetric unscaled GOE matrix `unscaledGoeMatrixReal m g`. -/
theorem goeUnscaledOrderedEigenvalues_eq_real (m : ℕ) (g : Fin m × Fin m → ℝ) (i : Fin m) :
    goeUnscaledOrderedEigenvalues m g i =
      (isHermitian_unscaledGoeMatrixReal m g).eigenvalues₀
        (finCongr (Fintype.card_fin m).symm i) := by
  have hmap := isHermitian_ofReal_map (isHermitian_unscaledGoeMatrixReal m g)
  have hcongr :
      (isHermitian_unscaledGoeMatrix m g).eigenvalues₀ = hmap.eigenvalues₀ := by
    refine eigenvalues₀_eq_of_charpoly_eq _ _ ?_
    rw [unscaledGoeMatrix_eq_map_real]
  rw [goeUnscaledOrderedEigenvalues_def, hcongr,
    eigenvalues₀_map_ofReal (isHermitian_unscaledGoeMatrixReal m g)]

/-- `goeUnscaledOrderedEigenvalues m g` is `√2` times the Hermite-rescaled GOE eigenvalues of
`GoeEigenvaluePfaffian.OrderedDensity`. -/
theorem goeUnscaledOrderedEigenvalues_eq_sqrt_two_mul (m : ℕ) (g : Fin m × Fin m → ℝ)
    (i : Fin m) :
    goeUnscaledOrderedEigenvalues m g i =
      Real.sqrt 2 *
        ((Real.sqrt 2)⁻¹ * (isHermitian_unscaledGoeMatrix m g).eigenvalues₀
          (finCongr (Fintype.card_fin m).symm i)) := by
  rw [goeUnscaledOrderedEigenvalues_def, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_mul]

/-- Entrywise identity `unscaledGoeMatrixReal m g = √2 • goeRealMatrix m g`. -/
theorem unscaledGoeMatrixReal_eq_sqrt_two_smul_goeRealMatrix (m : ℕ) (g : Fin m × Fin m → ℝ) :
    unscaledGoeMatrixReal m g = Real.sqrt 2 • goeRealMatrix m g := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [unscaledGoeMatrixReal_apply, hij.ne, hij,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
  · simp [unscaledGoeMatrixReal_apply]
  · simp [unscaledGoeMatrixReal_apply, hji.ne', hji.not_gt, goeRealMatrix_apply_of_gt g hji,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']

/-- `goeUnscaledOrderedEigenvalues m g` equals `√2` times `goeOrderedEigenvalues m g`. -/
theorem goeUnscaledOrderedEigenvalues_eq_sqrt_two_mul_goeOrderedEigenvalues
    (m : ℕ) (g : Fin m × Fin m → ℝ) (i : Fin m) :
    goeUnscaledOrderedEigenvalues m g i = Real.sqrt 2 * goeOrderedEigenvalues m g i := by
  rw [goeUnscaledOrderedEigenvalues_def, goeOrderedEigenvalues_def]
  have hmat : unscaledGoeMatrix m g =
      ((Real.sqrt 2 : ℝ) : ℂ) • (goeRealMatrix m g).map Complex.ofReal := by
    rw [unscaledGoeMatrix_eq_map_real, unscaledGoeMatrixReal_eq_sqrt_two_smul_goeRealMatrix]
    ext a b
    simp
  have hmap := isHermitian_ofReal_map (isHermitian_goeRealMatrix m g)
  have hsc : (((Real.sqrt 2 : ℝ) : ℂ) • (goeRealMatrix m g).map Complex.ofReal).IsHermitian :=
    hmap.smul (Complex.conj_ofReal (Real.sqrt 2))
  have heq : (isHermitian_unscaledGoeMatrix m g).eigenvalues₀ = hsc.eigenvalues₀ :=
    eigenvalues₀_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly hmat)
  have hev := congr_fun heq (finCongr (Fintype.card_fin m).symm i)
  rw [hev, hmap.eigenvalues₀_smul_of_pos (Real.sqrt_pos.mpr zero_lt_two),
    eigenvalues₀_map_ofReal (isHermitian_goeRealMatrix m g)]
  rfl

/-! ### Unscaled GOE weight and exact partition function `Z_m` -/

/-- Unnormalized ordered unscaled GOE Weyl-chamber weight
`exp (-(∑ i, λ_i ^ 2) / 4) * tmVdmProd λ` on `Fin m → ℝ`. -/
def goeUnscaledWeight {m : ℕ} (lam : Fin m → ℝ) : ℝ :=
  Real.exp (-(∑ i : Fin m, lam i ^ 2) / 4) * tmVdmProd lam

/-- Definitional expansion of `ProbabilityTheory.goeUnscaledWeight`. -/
theorem goeUnscaledWeight_def {m : ℕ} (lam : Fin m → ℝ) :
    goeUnscaledWeight lam = Real.exp (-(∑ i : Fin m, lam i ^ 2) / 4) * tmVdmProd lam := (rfl)

/-- `goeUnscaledWeight lam` is strictly positive whenever `lam` is strictly decreasing. -/
theorem goeUnscaledWeight_pos_of_strictAnti {m : ℕ} {lam : Fin m → ℝ} (hlam : StrictAnti lam) :
    0 < goeUnscaledWeight lam := by
  rw [goeUnscaledWeight_def]
  exact mul_pos (Real.exp_pos _) (vandermondeProd_pos_of_strictAnti hlam)

/-- `goeUnscaledWeight lam` is nonnegative whenever `lam` is nonincreasing (`Antitone`). -/
theorem goeUnscaledWeight_nonneg_of_antitone {m : ℕ} {lam : Fin m → ℝ} (hlam : Antitone lam) :
    0 ≤ goeUnscaledWeight lam := by
  rw [goeUnscaledWeight_def, vandermondeProd_eq_prod_Ioi]
  refine mul_nonneg (Real.exp_pos _).le ?_
  exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦
    sub_nonneg.mpr (hlam (Finset.mem_Ioi.mp hj).le)

/-- `goeUnscaledWeight` is Borel measurable on `Fin m → ℝ`. -/
@[fun_prop]
theorem measurable_goeUnscaledWeight (m : ℕ) :
    Measurable (goeUnscaledWeight (m := m)) := by
  have hfun : goeUnscaledWeight (m := m) =
      fun lam ↦ Real.exp (-(∑ i : Fin m, lam i ^ 2) / 4) * tmVdmProd lam :=
    funext goeUnscaledWeight_def
  rw [hfun]
  exact (Real.continuous_exp.measurable.comp
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const 2).neg).div_const 4)).mul
    (continuous_tm_vdmProd m).measurable

/-- `goeUnscaledWeight` on `Fin 0 → ℝ` equals `1`. -/
@[simp, grind =]
theorem goeUnscaledWeight_zero_card (lam : Fin 0 → ℝ) : goeUnscaledWeight lam = 1 := by
  simp [goeUnscaledWeight_def]

/-- `goeUnscaledWeight` on `Fin 1 → ℝ` equals `exp (-lam 0 ^ 2 / 4)`. -/
@[simp, grind =]
theorem goeUnscaledWeight_one_card (lam : Fin 1 → ℝ) :
    goeUnscaledWeight lam = Real.exp (-lam 0 ^ 2 / 4) := by
  simp [goeUnscaledWeight_def]

/-- Exact partition function `Z_m` of the unscaled `m × m` GOE ordered eigenvalue density:
`Z_m = 2 ^ (m * (m + 3) / 4) * ∏ j ∈ Icc 1 m, Γ(j / 2)`. -/
def goeUnscaledPartitionFn (m : ℕ) : ℝ :=
  (2 : ℝ) ^ ((m : ℝ) * (m + 3) / 4) * ∏ j ∈ Finset.Icc 1 m, Real.Gamma ((j : ℝ) / 2)

/-- Definitional expansion of `ProbabilityTheory.goeUnscaledPartitionFn`. -/
theorem goeUnscaledPartitionFn_def (m : ℕ) :
    goeUnscaledPartitionFn m =
      (2 : ℝ) ^ ((m : ℝ) * (m + 3) / 4) * ∏ j ∈ Finset.Icc 1 m, Real.Gamma ((j : ℝ) / 2) :=
  (rfl)

/-- Base value `Z_0 = 1`. -/
@[simp, grind =]
theorem goeUnscaledPartitionFn_zero : goeUnscaledPartitionFn 0 = 1 := by
  simp [goeUnscaledPartitionFn_def]

/-- One-dimensional GOE partition function `Z_1 = 2 √π`. -/
@[simp, grind =]
theorem goeUnscaledPartitionFn_one : goeUnscaledPartitionFn 1 = 2 * Real.sqrt Real.pi := by
  rw [goeUnscaledPartitionFn_def]
  norm_num [Finset.Icc_self, Real.Gamma_one_half_eq]

/-- `goeUnscaledPartitionFn m` is strictly positive for all `m : ℕ`. -/
theorem goeUnscaledPartitionFn_pos (m : ℕ) : 0 < goeUnscaledPartitionFn m := by
  rw [goeUnscaledPartitionFn_def]
  refine mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Finset.prod_pos fun j hj ↦ ?_)
  have hj1 : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
  exact Real.Gamma_pos_of_pos (by positivity)

/-- Relation between `goeUnscaledPartitionFn m` and `goeOrderedNormalizingConst m`:
`Z_m = 2 ^ (m * (m + 1) / 4) * goeOrderedNormalizingConst m`. -/
theorem goeUnscaledPartitionFn_eq_mul_goeOrderedNormalizingConst (m : ℕ) :
    goeUnscaledPartitionFn m =
      (2 : ℝ) ^ ((m : ℝ) * (m + 1) / 4) * goeOrderedNormalizingConst m := by
  rw [goeUnscaledPartitionFn_def, goeOrderedNormalizingConst_def]
  have hprod :
      ∏ j ∈ Finset.Icc 1 m, Real.Gamma ((j : ℝ) / 2) =
        ∏ k ∈ Finset.range m, Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ih]
  have hexp : (m : ℝ) * (m + 3) / 4 = (m : ℝ) * (m + 1) / 4 + (m : ℝ) / 2 := by ring
  rw [hexp, Real.rpow_add zero_lt_two, hprod, mul_assoc]

/-- Exact equality with the partition-function formula
`2 ^ (m(m + 1)/4) (2π)^(m/2) (m!)⁻¹ ∏_{j = 1}^m Γ(1 + j/2) / Γ(3/2)`. -/
theorem goeUnscaledPartitionFn_eq_normgoe (m : ℕ) :
    goeUnscaledPartitionFn m =
      (2 : ℝ) ^ ((m : ℝ) * (m + 1) / 4) * (2 * Real.pi) ^ ((m : ℝ) / 2) *
        (m.factorial : ℝ)⁻¹ *
        ∏ j ∈ Finset.Icc 1 m, Real.Gamma (1 + (j : ℝ) / 2) / Real.Gamma (3 / 2) := by
  have hgamma32 : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hterm :
      ∏ j ∈ Finset.Icc 1 m, Real.Gamma (1 + (j : ℝ) / 2) / Real.Gamma (3 / 2) =
        (∏ j ∈ Finset.Icc 1 m, ((j : ℝ) / Real.sqrt Real.pi)) *
          ∏ j ∈ Finset.Icc 1 m, Real.Gamma ((j : ℝ) / 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_pos : (0 : ℝ) < (j : ℝ) / 2 := by
      have : 0 < j := (Finset.mem_Icc.mp hj).1
      positivity
    rw [add_comm (1 : ℝ), Real.Gamma_add_one hj_pos.ne', hgamma32]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  have hfac : ∏ j ∈ Finset.Icc 1 m, (j : ℝ) = (m.factorial : ℝ) := by
    clear hterm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]
  have hpi_pow : ∏ _j ∈ Finset.Icc 1 m, (Real.sqrt Real.pi) = Real.pi ^ ((m : ℝ) / 2) := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  have hratio_prod :
      ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) / Real.sqrt Real.pi) =
        (m.factorial : ℝ) / Real.pi ^ ((m : ℝ) / 2) := by
    rw [Finset.prod_div_distrib, hfac, hpi_pow]
  rw [hterm, hratio_prod, Real.mul_rpow zero_le_two Real.pi_pos.le]
  have hexp : (m : ℝ) * (m + 3) / 4 = (m : ℝ) * (m + 1) / 4 + (m : ℝ) / 2 := by ring
  rw [goeUnscaledPartitionFn_def, hexp, Real.rpow_add zero_lt_two]
  have hpi_ne : Real.pi ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hpi_ne, hfac_ne]

/-- Exact ratio `2 * Z_{m - 1} / Z_m = 2 ^ ((1 - m) / 2) / Γ(m / 2)` for `m ≥ 1`. -/
theorem two_mul_goeUnscaledPartitionFn_div {m : ℕ} (hm : 1 ≤ m) :
    2 * goeUnscaledPartitionFn (m - 1) / goeUnscaledPartitionFn m =
      (2 : ℝ) ^ ((1 - (m : ℝ)) / 2) / Real.Gamma ((m : ℝ) / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, goeUnscaledPartitionFn_def, goeUnscaledPartitionFn_def,
    Finset.prod_Icc_succ_top (by omega)]
  have hexp : (k : ℝ) * ((k : ℝ) + 3) / 4 - (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3) / 4) =
      -((k : ℝ) + 2) / 2 := by
    push_cast
    ring
  have hbase :
      2 * ((2 : ℝ) ^ ((k : ℝ) * (k + 3) / 4) * ∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2)) /
        ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3) / 4) *
          ((∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2)) *
            Real.Gamma (((k + 1 : ℕ) : ℝ) / 2))) =
      2 * (2 : ℝ) ^ (-((k : ℝ) + 2) / 2) / Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) := by
    have hprod_ne : (∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2)) ≠ 0 :=
      (Finset.prod_pos fun j hj ↦ Real.Gamma_pos_of_pos (by
        have : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
        positivity)).ne'
    have hgamma_ne : Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h2_ne : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3) / 4) ≠ 0 := by positivity
    rw [← hexp, Real.rpow_sub zero_lt_two]
    field_simp [hprod_ne, hgamma_ne, h2_ne]
  rw [hbase]
  congr 1
  conv_lhs =>
    arg 1
    rw [← Real.rpow_one 2]
  rw [← Real.rpow_add zero_lt_two]
  congr 1
  push_cast
  ring

/-- Paper form of the partition-function ratio:
`2 * Z_{m - 1} / Z_m = m * 2 ^ (-(1 + m) / 2) / Γ(1 + m / 2)` for `m ≥ 1`. -/
theorem two_mul_goeUnscaledPartitionFn_div_eq_paper {m : ℕ} (hm : 1 ≤ m) :
    2 * goeUnscaledPartitionFn (m - 1) / goeUnscaledPartitionFn m =
      (m : ℝ) * (2 : ℝ) ^ (-((1 + (m : ℝ)) / 2)) / Real.Gamma (1 + (m : ℝ) / 2) := by
  rw [two_mul_goeUnscaledPartitionFn_div hm]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hgm : Real.Gamma (1 + (m : ℝ) / 2) = ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2) := by
    rw [add_comm (1 : ℝ), Real.Gamma_add_one (by positivity)]
  have h2eq : (2 : ℝ) ^ ((1 - (m : ℝ)) / 2) = 2 * (2 : ℝ) ^ (-((1 + (m : ℝ)) / 2)) := by
    conv_rhs =>
      arg 1
      rw [← Real.rpow_one 2]
    rw [← Real.rpow_add zero_lt_two]
    congr 1
    ring
  rw [hgm, h2eq]
  have hgamma_ne : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hm_pos.ne', hgamma_ne]

/-- Intermediate Gamma-ratio identity:
`2 * Z_{m - 1} / Z_m = m * (2π)^(-1/2) * Γ(3/2) / Γ(1 + m / 2) * 2^(1 - m/2)` for `m ≥ 1`. -/
theorem goeUnscaledPartitionFn_ratio_eq_paper_mid {m : ℕ} (hm : 1 ≤ m) :
    2 * goeUnscaledPartitionFn (m - 1) / goeUnscaledPartitionFn m =
      (m : ℝ) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (3 / 2) /
        Real.Gamma (1 + (m : ℝ) / 2) * (2 : ℝ) ^ (1 - (m : ℝ) / 2) := by
  rw [two_mul_goeUnscaledPartitionFn_div_eq_paper hm]
  have hgamma32 : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have h2pi : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) =
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt Real.pi)⁻¹ := by
    rw [Real.mul_rpow zero_le_two Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le,
      ← Real.sqrt_eq_rpow]
  have h2pow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 - (m : ℝ) / 2) =
      2 * (2 : ℝ) ^ (-((1 + (m : ℝ)) / 2)) := by
    rw [← Real.rpow_add zero_lt_two]
    conv_rhs =>
      arg 1
      rw [← Real.rpow_one 2]
    rw [← Real.rpow_add zero_lt_two]
    congr 1
    ring
  rw [hgamma32, h2pi]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hgm : Real.Gamma (1 + (m : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  calc
    (m : ℝ) * (2 : ℝ) ^ (-((1 + (m : ℝ)) / 2)) / Real.Gamma (1 + (m : ℝ) / 2)
      = (m : ℝ) * (1 / 2 : ℝ) * (2 * (2 : ℝ) ^ (-((1 + (m : ℝ)) / 2))) /
          Real.Gamma (1 + (m : ℝ) / 2) := by ring
    _ = (m : ℝ) * (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 - (m : ℝ) / 2)) /
          Real.Gamma (1 + (m : ℝ) / 2) := by rw [h2pow]
    _ = (m : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt Real.pi)⁻¹) *
          ((1 / 2 : ℝ) * Real.sqrt Real.pi) / Real.Gamma (1 + (m : ℝ) / 2) *
          (2 : ℝ) ^ (1 - (m : ℝ) / 2) := by
          field_simp [hpi, hgm]

/-! ### Unscaled GOE Weyl-chamber integral and pushforward density law -/

private lemma nat_add_choose_two_eq (m : ℕ) :
    ((m + m.choose 2 : ℕ) : ℝ) / 2 = (m : ℝ) * ((m : ℝ) + 1) / 4 := by
  have hmul : 2 * (m + m.choose 2) = m * (m + 1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      linarith
  have hcast : ((2 * (m + m.choose 2) : ℕ) : ℝ) = ((m * (m + 1) : ℕ) : ℝ) :=
    congrArg Nat.cast hmul
  push_cast at hcast ⊢
  linarith

private lemma sqrt_two_pow_add_choose_two (m : ℕ) :
    Real.sqrt 2 ^ (m + m.choose 2) = (2 : ℝ) ^ ((m : ℝ) * (m + 1) / 4) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    one_div_mul_eq_div, nat_add_choose_two_eq]

/-- Change of variables `λ = √2 • x` relating integrals against `goeUnscaledWeight` to integrals
against `goeRescaledWeight` on the strictly decreasing Weyl chamber. -/
theorem lintegral_goeUnscaledWeight_mul_eq (m : ℕ) (G : (Fin m → ℝ) → ℝ≥0∞) :
    ∫⁻ lam in {lam : Fin m → ℝ | StrictAnti lam},
        ENNReal.ofReal (goeUnscaledWeight lam) * G lam ∂volume =
      ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (m + 1) / 4)) *
        ∫⁻ x in {x : Fin m → ℝ | StrictAnti x},
          ENNReal.ofReal (goeRescaledWeight x) * G (Real.sqrt 2 • x) ∂volume := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let f : (Fin m → ℝ) → (Fin m → ℝ) := fun x ↦ Real.sqrt 2 • x
  have hf_fderiv : ∀ x : Fin m → ℝ,
      HasFDerivAt f (Real.sqrt 2 • ContinuousLinearMap.id ℝ (Fin m → ℝ)) x :=
    fun x ↦ (hasFDerivAt_id x).const_smul (Real.sqrt 2)
  have hf_det :
      (Real.sqrt 2 • ContinuousLinearMap.id ℝ (Fin m → ℝ)).det = (Real.sqrt 2) ^ m := by
    change LinearMap.det (Real.sqrt 2 • LinearMap.id (R := ℝ) (M := Fin m → ℝ)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
  have hf_inj : Function.Injective f := fun x y h ↦ by
    ext i
    exact mul_left_cancel₀ hs2.ne' (by simpa [f] using congrFun h i)
  have himg :
      f '' {x : Fin m → ℝ | StrictAnti x} = {lam : Fin m → ℝ | StrictAnti lam} := by
    ext lam
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx, hxlam⟩ i j hij ↦ hxlam ▸ mul_lt_mul_of_pos_left (hx hij) hs2,
      fun hlam ↦ ⟨fun i ↦ (Real.sqrt 2)⁻¹ * lam i,
        fun i j hij ↦ mul_lt_mul_of_pos_left (hlam hij) (inv_pos.mpr hs2),
        by ext i; simp [f, hs2.ne']⟩⟩
  have hS := measurableSet_strictAnti_fin m
  nth_rw 1 [← himg]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
      (fun x _ ↦ (hf_fderiv x).hasFDerivWithinAt) hf_inj.injOn,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hS fun x _ ↦ ?_
  rw [hf_det, abs_of_pos (pow_pos hs2 m), ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg hs2.le _),
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos zero_lt_two _).le]
  congr 2
  rw [goeUnscaledWeight_def, goeRescaledWeight_def]
  have hsum : -(∑ r : Fin m, (f x r) ^ 2) / 4 = -(∑ r : Fin m, x r ^ 2) / 2 := by
    have hterm : ∀ r : Fin m, (f x r) ^ 2 = 2 * x r ^ 2 := fun r ↦ by
      simp [f, mul_pow, Real.sq_sqrt zero_le_two]
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  have hfx : f x = fun i ↦ Real.sqrt 2 * x i := rfl
  rw [hsum, hfx, vandermondeProd_smul, ← sqrt_two_pow_add_choose_two m, pow_add]
  ring

/-- Exact `ENNReal` integral of `goeUnscaledWeight` over `{lam : Fin m → ℝ | StrictAnti lam}`. -/
theorem lintegral_goeUnscaledWeight_eq (m : ℕ) :
    ∫⁻ lam in {lam : Fin m → ℝ | StrictAnti lam},
        ENNReal.ofReal (goeUnscaledWeight lam) ∂volume =
      ENNReal.ofReal (goeUnscaledPartitionFn m) := by
  have h1 := lintegral_goeUnscaledWeight_mul_eq m (fun _ ↦ 1)
  simp only [mul_one] at h1
  rw [h1, setLIntegral_goeRescaledWeight_eq m,
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos zero_lt_two _).le,
    goeUnscaledPartitionFn_eq_mul_goeOrderedNormalizingConst m]

/-- `goeUnscaledWeight` is Lebesgue integrable on `{lam : Fin m → ℝ | StrictAnti lam}`. -/
theorem integrableOn_goeUnscaledWeight (m : ℕ) :
    IntegrableOn (goeUnscaledWeight (m := m)) {lam : Fin m → ℝ | StrictAnti lam} volume := by
  have hS := measurableSet_strictAnti_fin m
  have hnn : 0 ≤ᵐ[volume.restrict {lam : Fin m → ℝ | StrictAnti lam}]
      goeUnscaledWeight (m := m) :=
    (ae_restrict_iff' hS).mpr
      (.of_forall fun _ hlam ↦ (goeUnscaledWeight_pos_of_strictAnti hlam).le)
  refine (lintegral_ofReal_ne_top_iff_integrable
    (measurable_goeUnscaledWeight m).aestronglyMeasurable hnn).mp ?_
  rw [lintegral_goeUnscaledWeight_eq m]
  exact ENNReal.ofReal_ne_top

/-- Exact Weyl-chamber integral of `goeUnscaledWeight`:
`∫ lam in {lam : Fin m → ℝ | StrictAnti lam}, goeUnscaledWeight lam ∂volume =
  goeUnscaledPartitionFn m`. -/
theorem setIntegral_goeUnscaledWeight_eq (m : ℕ) :
    ∫ lam in {lam : Fin m → ℝ | StrictAnti lam}, goeUnscaledWeight lam ∂volume =
      goeUnscaledPartitionFn m := by
  have hS := measurableSet_strictAnti_fin m
  have hnn : 0 ≤ᵐ[volume.restrict {lam : Fin m → ℝ | StrictAnti lam}]
      goeUnscaledWeight (m := m) :=
    (ae_restrict_iff' hS).mpr
      (.of_forall fun _ hlam ↦ (goeUnscaledWeight_pos_of_strictAnti hlam).le)
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    (measurable_goeUnscaledWeight m).aestronglyMeasurable,
    lintegral_goeUnscaledWeight_eq m, ENNReal.toReal_ofReal (goeUnscaledPartitionFn_pos m).le]

/-- Normalized ordered unscaled GOE eigenvalue density
`(goeUnscaledPartitionFn m)⁻¹ * goeUnscaledWeight lam` on `{lam : Fin m → ℝ | StrictAnti lam}`. -/
def goeUnscaledOrderedDensity (m : ℕ) (lam : Fin m → ℝ) : ℝ :=
  (goeUnscaledPartitionFn m)⁻¹ * goeUnscaledWeight lam

/-- Definitional expansion of `ProbabilityTheory.goeUnscaledOrderedDensity`. -/
theorem goeUnscaledOrderedDensity_def (m : ℕ) (lam : Fin m → ℝ) :
    goeUnscaledOrderedDensity m lam = (goeUnscaledPartitionFn m)⁻¹ * goeUnscaledWeight lam :=
  (rfl)

/-- `goeUnscaledOrderedDensity m lam` is strictly positive whenever `lam` is strictly decreasing. -/
theorem goeUnscaledOrderedDensity_pos_of_strictAnti {m : ℕ} {lam : Fin m → ℝ}
    (hlam : StrictAnti lam) : 0 < goeUnscaledOrderedDensity m lam :=
  mul_pos (inv_pos.mpr (goeUnscaledPartitionFn_pos m)) (goeUnscaledWeight_pos_of_strictAnti hlam)

/-- `goeUnscaledOrderedDensity m lam` is nonnegative whenever `lam` is nonincreasing. -/
theorem goeUnscaledOrderedDensity_nonneg_of_antitone {m : ℕ} {lam : Fin m → ℝ}
    (hlam : Antitone lam) : 0 ≤ goeUnscaledOrderedDensity m lam :=
  mul_nonneg (inv_nonneg.mpr (goeUnscaledPartitionFn_pos m).le)
    (goeUnscaledWeight_nonneg_of_antitone hlam)

/-- `goeUnscaledOrderedDensity m` is Borel measurable on `Fin m → ℝ`. -/
@[fun_prop]
theorem measurable_goeUnscaledOrderedDensity (m : ℕ) :
    Measurable (goeUnscaledOrderedDensity m) :=
  measurable_const.mul (measurable_goeUnscaledWeight m)

/-- Exact ordered joint eigenvalue pushforward law of `unscaledGoeMatrix m` under
`gaussianMatrixMeasure m`: density `goeUnscaledOrderedDensity m` on
`{lam : Fin m → ℝ | StrictAnti lam}`. -/
theorem map_goeUnscaledOrderedEigenvalues_eq_withDensity (m : ℕ) :
    (gaussianMatrixMeasure m).map (goeUnscaledOrderedEigenvalues m) =
      volume.withDensity (fun lam ↦
        {lam : Fin m → ℝ | StrictAnti lam}.indicator
          (fun lam ↦ ENNReal.ofReal (goeUnscaledOrderedDensity m lam)) lam) := by
  cases m with
  | zero =>
    ext s _
    by_cases h0 : (Fin.elim0 : Fin 0 → ℝ) ∈ s
    · have hs : s = univ := by
        ext x
        simp only [mem_univ, iff_true]
        rwa [Subsingleton.elim x]
      rw [hs, Measure.map_apply (measurable_goeUnscaledOrderedEigenvalues 0) MeasurableSet.univ,
        preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      have h1 :
          (fun lam : Fin 0 → ℝ ↦
            {lam : Fin 0 → ℝ | StrictAnti lam}.indicator
              (fun lam ↦ ENNReal.ofReal (goeUnscaledOrderedDensity 0 lam)) lam) =
          fun _ ↦ 1 := by
        funext x
        have hx : StrictAnti x := fun i _ _ ↦ i.elim0
        simp [hx, goeUnscaledOrderedDensity_def]
      rw [h1, lintegral_const, volume_pi, Measure.pi_univ]
      simp
    · have hs : s = ∅ := by
        ext x
        simp only [mem_empty_iff_false, iff_false]
        rwa [Subsingleton.elim x]
      rw [hs]
      simp
  | succ k =>
    let f : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun x ↦ Real.sqrt 2 • x
    let resc : (Fin (k + 1) × Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun g i ↦
      (Real.sqrt 2)⁻¹ * (isHermitian_unscaledGoeMatrix (k + 1) g).eigenvalues₀
        (finCongr (Fintype.card_fin (k + 1)).symm i)
    have hf_meas : Measurable f := measurable_id.const_smul (Real.sqrt 2)
    have hresc_meas : Measurable resc := by
      refine measurable_pi_iff.mpr fun i ↦ measurable_const.mul ?_
      change Measurable fun g ↦ (isHermitian_unscaledGoeMatrix (k + 1) g).eigenvalues₀
        (finCongr (Fintype.card_fin (k + 1)).symm i)
      exact ((continuous_apply (finCongr (Fintype.card_fin (k + 1)).symm i)).comp
        ((Matrix.continuous_eigenvalues₀ (n := Fin (k + 1)) (𝕜 := ℂ)).comp
          ((continuous_unscaledGoeMatrix (k + 1)).subtype_mk
            (isHermitian_unscaledGoeMatrix (k + 1))))).measurable
    have hcomp : goeUnscaledOrderedEigenvalues (k + 1) = f ∘ resc := by
      funext g i
      exact goeUnscaledOrderedEigenvalues_eq_sqrt_two_mul (k + 1) g i
    rw [hcomp, ← Measure.map_map hf_meas hresc_meas,
      map_rescaled_eigenvalues₀_unscaledGoeMatrix_eq_withDensity (k + 1) (Nat.succ_pos k)]
    have hS := measurableSet_strictAnti_fin (k + 1)
    have hpow_pos : 0 < (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) + 1) / 4) :=
      Real.rpow_pos_of_pos zero_lt_two _
    have hZ_pos : 0 < goeUnscaledPartitionFn (k + 1) := goeUnscaledPartitionFn_pos (k + 1)
    have hC_pos : 0 < goeOrderedNormalizingConst (k + 1) := goeOrderedNormalizingConst_pos (k + 1)
    ext s hs
    rw [Measure.map_apply hf_meas hs, withDensity_apply _ (hf_meas hs),
      withDensity_apply _ hs, ← lintegral_indicator (hf_meas hs), ← lintegral_indicator hs]
    have hlhs :
        ∫⁻ x : Fin (k + 1) → ℝ,
          (f ⁻¹' s).indicator (fun x ↦ {x : Fin (k + 1) → ℝ | StrictAnti x}.indicator
            (fun x ↦ ENNReal.ofReal (goeRescaledOrderedDensity (k + 1) x)) x) x ∂volume =
        ENNReal.ofReal (goeOrderedNormalizingConst (k + 1))⁻¹ *
          ∫⁻ x in {x : Fin (k + 1) → ℝ | StrictAnti x},
            ENNReal.ofReal (goeRescaledWeight x) *
              (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) (Real.sqrt 2 • x) ∂volume := by
      have h_eq :
          (fun x : Fin (k + 1) → ℝ ↦
            (f ⁻¹' s).indicator (fun x ↦ {x : Fin (k + 1) → ℝ | StrictAnti x}.indicator
              (fun x ↦ ENNReal.ofReal (goeRescaledOrderedDensity (k + 1) x)) x) x) =
          {x : Fin (k + 1) → ℝ | StrictAnti x}.indicator (fun x ↦
            ENNReal.ofReal (goeOrderedNormalizingConst (k + 1))⁻¹ *
              (ENNReal.ofReal (goeRescaledWeight x) *
                (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) (Real.sqrt 2 • x))) := by
        funext x
        by_cases hx : StrictAnti x
        · have hx_mem : x ∈ {y : Fin (k + 1) → ℝ | StrictAnti y} := hx
          by_cases hfx : f x ∈ s
          · have hfx' : x ∈ f ⁻¹' s := hfx
            have hfx_s : Real.sqrt 2 • x ∈ s := hfx
            rw [Set.indicator_of_mem hfx', Set.indicator_of_mem hx_mem,
              Set.indicator_of_mem hx_mem, Set.indicator_of_mem hfx_s, mul_one,
              goeRescaledOrderedDensity_def, goeRescaledNormConst_eq,
              ENNReal.ofReal_mul (inv_nonneg.mpr hC_pos.le)]
          · have hfx' : x ∉ f ⁻¹' s := hfx
            have hfx_s : Real.sqrt 2 • x ∉ s := hfx
            rw [Set.indicator_of_notMem hfx', Set.indicator_of_mem hx_mem,
              Set.indicator_of_notMem hfx_s, mul_zero, mul_zero]
        · have hx_not : x ∉ {y : Fin (k + 1) → ℝ | StrictAnti y} := hx
          by_cases hfx : f x ∈ s <;> simp [hx_not, hfx]
      rw [h_eq, lintegral_indicator hS, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hrhs :
        ∫⁻ lam : Fin (k + 1) → ℝ,
          s.indicator (fun lam ↦ {lam : Fin (k + 1) → ℝ | StrictAnti lam}.indicator
            (fun lam ↦ ENNReal.ofReal (goeUnscaledOrderedDensity (k + 1) lam)) lam) lam ∂volume =
        ENNReal.ofReal (goeUnscaledPartitionFn (k + 1))⁻¹ *
          ∫⁻ lam in {lam : Fin (k + 1) → ℝ | StrictAnti lam},
            ENNReal.ofReal (goeUnscaledWeight lam) *
              (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) lam ∂volume := by
      have h_eq :
          (fun lam : Fin (k + 1) → ℝ ↦
            s.indicator (fun lam ↦ {lam : Fin (k + 1) → ℝ | StrictAnti lam}.indicator
              (fun lam ↦ ENNReal.ofReal (goeUnscaledOrderedDensity (k + 1) lam)) lam) lam) =
          {lam : Fin (k + 1) → ℝ | StrictAnti lam}.indicator (fun lam ↦
            ENNReal.ofReal (goeUnscaledPartitionFn (k + 1))⁻¹ *
              (ENNReal.ofReal (goeUnscaledWeight lam) *
                (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) lam)) := by
        funext lam
        by_cases hlam : StrictAnti lam
        · have hmem : lam ∈ {y : Fin (k + 1) → ℝ | StrictAnti y} := hlam
          by_cases hs_mem : lam ∈ s
          · rw [Set.indicator_of_mem hs_mem, Set.indicator_of_mem hmem,
              Set.indicator_of_mem hmem, Set.indicator_of_mem hs_mem, mul_one,
              goeUnscaledOrderedDensity_def, ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
          · rw [Set.indicator_of_notMem hs_mem, Set.indicator_of_mem hmem,
              Set.indicator_of_notMem hs_mem, mul_zero, mul_zero]
        · have hnot : lam ∉ {y : Fin (k + 1) → ℝ | StrictAnti y} := hlam
          by_cases hs_mem : lam ∈ s <;> simp [hnot, hs_mem]
      rw [h_eq, lintegral_indicator hS, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hlhs, hrhs, lintegral_goeUnscaledWeight_mul_eq (k + 1) (s.indicator fun _ ↦ (1 : ℝ≥0∞)),
      ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le),
      goeUnscaledPartitionFn_eq_mul_goeOrderedNormalizingConst (k + 1)]
    congr 2
    field_simp [hpow_pos.ne', hC_pos.ne']

/-- Exact pushforward density law for the ordered eigenvalues of `unscaledGoeMatrixReal m` under
`gaussianMatrixMeasure m`. -/
theorem map_eigenvalues₀_unscaledGoeMatrixReal_eq_withDensity (m : ℕ) :
    (gaussianMatrixMeasure m).map (fun g i ↦
        (isHermitian_unscaledGoeMatrixReal m g).eigenvalues₀
          (finCongr (Fintype.card_fin m).symm i)) =
      volume.withDensity (fun lam ↦
        {lam : Fin m → ℝ | StrictAnti lam}.indicator
          (fun lam ↦ ENNReal.ofReal (goeUnscaledOrderedDensity m lam)) lam) := by
  have hfun :
      (fun g (i : Fin m) ↦ (isHermitian_unscaledGoeMatrixReal m g).eigenvalues₀
        (finCongr (Fintype.card_fin m).symm i)) =
      goeUnscaledOrderedEigenvalues m := by
    funext g i
    exact (goeUnscaledOrderedEigenvalues_eq_real m g i).symm
  rw [hfun]
  exact map_goeUnscaledOrderedEigenvalues_eq_withDensity m

/-- Almost-sure eigenvalue simplicity: the ordered eigenvalues of `unscaledGoeMatrix m` (and
`unscaledGoeMatrixReal m`) are almost surely strictly decreasing. -/
theorem ae_strictAnti_goeUnscaledOrderedEigenvalues (m : ℕ) :
    ∀ᵐ g ∂(gaussianMatrixMeasure m), StrictAnti (goeUnscaledOrderedEigenvalues m g) := by
  have hS := measurableSet_strictAnti_fin m
  have h0 : ((gaussianMatrixMeasure m).map (goeUnscaledOrderedEigenvalues m))
      {lam : Fin m → ℝ | StrictAnti lam}ᶜ = 0 := by
    rw [map_goeUnscaledOrderedEigenvalues_eq_withDensity m, withDensity_apply _ hS.compl]
    exact setLIntegral_eq_zero hS.compl fun x hx ↦ by simp [Set.indicator_of_notMem hx]
  rw [Measure.map_apply (measurable_goeUnscaledOrderedEigenvalues m) hS.compl] at h0
  exact ae_iff.mpr h0

/-- Lebesgue expectation of any measurable `ℝ≥0∞`-valued function of
`goeUnscaledOrderedEigenvalues m` against `gaussianMatrixMeasure m`. -/
theorem lintegral_goeUnscaledOrderedEigenvalues_eq (m : ℕ) {F : (Fin m → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ g, F (goeUnscaledOrderedEigenvalues m g) ∂(gaussianMatrixMeasure m) =
      ∫⁻ lam in {lam : Fin m → ℝ | StrictAnti lam},
        ENNReal.ofReal (goeUnscaledOrderedDensity m lam) * F lam ∂volume := by
  have hS := measurableSet_strictAnti_fin m
  have hdens_meas : Measurable (fun lam : Fin m → ℝ ↦
      {lam : Fin m → ℝ | StrictAnti lam}.indicator
        (fun lam ↦ ENNReal.ofReal (goeUnscaledOrderedDensity m lam)) lam) :=
    (ENNReal.measurable_ofReal.comp (measurable_goeUnscaledOrderedDensity m)).indicator hS
  rw [← lintegral_map hF (measurable_goeUnscaledOrderedEigenvalues m),
    map_goeUnscaledOrderedEigenvalues_eq_withDensity m,
    lintegral_withDensity_eq_lintegral_mul₀ hdens_meas.aemeasurable hF.aemeasurable]
  have h_eq :
      (fun lam : Fin m → ℝ ↦
        {lam : Fin m → ℝ | StrictAnti lam}.indicator
          (fun lam ↦ ENNReal.ofReal (goeUnscaledOrderedDensity m lam)) lam * F lam) =
      {lam : Fin m → ℝ | StrictAnti lam}.indicator
        (fun lam ↦ ENNReal.ofReal (goeUnscaledOrderedDensity m lam) * F lam) := by
    funext lam
    by_cases hlam : StrictAnti lam <;> simp [hlam]
  simp only [Pi.mul_apply]
  rw [h_eq, lintegral_indicator hS]

/-- Exact Weyl-chamber integral formula for event probabilities of
`goeUnscaledOrderedEigenvalues m` under `gaussianMatrixMeasure m`. -/
theorem measureReal_goeUnscaledOrderedEigenvalues_eq_setIntegral (m : ℕ)
    {s : Set (Fin m → ℝ)} (hs : MeasurableSet s) :
    (gaussianMatrixMeasure m).real {g | goeUnscaledOrderedEigenvalues m g ∈ s} =
      ∫ lam in s ∩ {lam : Fin m → ℝ | StrictAnti lam},
        goeUnscaledOrderedDensity m lam ∂volume := by
  have hS := measurableSet_strictAnti_fin m
  have hpre :
      {g | goeUnscaledOrderedEigenvalues m g ∈ s} = goeUnscaledOrderedEigenvalues m ⁻¹' s := rfl
  have hmeas_lhs := lintegral_goeUnscaledOrderedEigenvalues_eq m
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs)
  have hind1 :
      (fun g ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (goeUnscaledOrderedEigenvalues m g)) =
        (goeUnscaledOrderedEigenvalues m ⁻¹' s).indicator (fun _ ↦ 1) := by
    funext g
    by_cases hg : goeUnscaledOrderedEigenvalues m g ∈ s <;> simp [hg]
  have hind2 :
      (fun lam : Fin m → ℝ ↦
        ENNReal.ofReal (goeUnscaledOrderedDensity m lam) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) lam) =
      s.indicator (fun lam ↦ ENNReal.ofReal (goeUnscaledOrderedDensity m lam)) := by
    funext lam
    by_cases hlam : lam ∈ s <;> simp [hlam]
  rw [hind1, lintegral_indicator ((measurable_goeUnscaledOrderedEigenvalues m) hs),
    setLIntegral_one, hind2, setLIntegral_indicator hs] at hmeas_lhs
  have hnn : 0 ≤ᵐ[volume.restrict (s ∩ {lam : Fin m → ℝ | StrictAnti lam})]
      goeUnscaledOrderedDensity m :=
    (ae_restrict_iff' (hs.inter hS)).mpr
      (.of_forall fun _ hlam ↦ (goeUnscaledOrderedDensity_pos_of_strictAnti hlam.2).le)
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    (measurable_goeUnscaledOrderedDensity m).aestronglyMeasurable,
    ← hmeas_lhs, measureReal_def, hpre]

end ProbabilityTheory

end
