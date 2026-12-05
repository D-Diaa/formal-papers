/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.InfiniteProgramming.Defs
public import PaperLib.Optimization.VariationalAnalysis.AsplundRenorming
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff

import PaperLib.Optimization.VariationalAnalysis.AsplundSumRule
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Normal-Cone Representations and Necessary Optimality Conditions under PMFCQ

Normal-cone representations, weak-* normal regularity, nonlinear Farkas–Minkowski collapse,
Karush–Kuhn–Tucker necessary optimality conditions, and positive and sharpness witnesses for
nonconvex infinite programs on real Banach spaces, building on
`PaperLib.Optimization.NonlinearProgramming.InfiniteProgramming.Defs`:

1. **Normal-cone representations, normal regularity, and NFMCQ collapse** for inequality- and
   equality-constrained feasible sets on real Banach spaces.
2. **Constrained optimality conditions** on general Banach spaces and Asplund spaces.
3. **Non-vacuity and sharpness witnesses**: positive witnesses on `ℝ × ℝ` and `ℓ²(ℕ, ℝ)` plus
   sharpness witnesses for `HasBoundedGradientsAt` and `IsUniformlyFDerivAt`.

## Main results

All declarations live in `namespace PaperLib.Optimization.InfiniteProgram`:

- `frechetNormalCone_feasibleSet_eq_iInter_add_range`,
  `frechetNormalCone_feasibleSet_eq_iInter_perturbedGradientCone`,
  `mordukhovichNormalCone_feasibleSet_eq_iInter_add_range`,
  `mordukhovichNormalCone_feasibleSet_eq_frechetNormalCone`,
  `isWeakStarNormallyRegularAt_feasibleSet`,
  `frechetNormalCone_ineqFeasibleSet_eq_iInter`,
  `mordukhovichNormalCone_ineqFeasibleSet_eq_iInter`,
  `iInter_ineqPerturbedGradientCone_eq_ineqUnperturbed`,
  `frechetNormalCone_feasibleSet_eq_unperturbedGradientCone`,
  `mordukhovichNormalCone_feasibleSet_eq_unperturbedGradientCone`.
- `exists_pos_isClosed_feasibleSet_inter_closedBall`,
  `zero_mem_perturbed_kkt_of_isLocalMinOn_hasFDerivAt`,
  `satisfiesKKTAt_of_isLocalMinOn_hasFDerivAt_of_isNFMCQAt`,
  `zero_mem_perturbed_kkt_of_isLocalMinOn_ereal_of_upperFDeriv`,
  `satisfiesKKTAt_of_isLocalMinOn_ereal_of_upperFDeriv_of_isNFMCQAt`,
  `zero_mem_perturbed_kkt_of_isLocalMinOn_ereal_of_hasFDerivAt`,
  `zero_mem_mordukhovichSubdiff_add_perturbed`,
  `zero_mem_mordukhovichSubdiff_add_unperturbed`,
  `zero_mem_mordukhovichSubdiffReal_add_perturbed_of_lipschitzOnWith`.
- `exists_posWitness_prod_real`, `exists_posWitness_l2`,
  `exists_sharpness_unboundedGradients`, `exists_sharpness_notUniformlyFDeriv`.

## References

- B. S. Mordukhovich and T. T. A. Nghia, *Constraint qualifications and optimality conditions for
  nonconvex semi-infinite and infinite programs*, Math. Program. 139 (2013), 271–300.
-/

public section

noncomputable section

open Filter Function Metric Set VariationalAnalysis
open scoped Topology Pointwise NNReal

namespace PaperLib.Optimization.InfiniteProgram

/-! ### Normal Cone Representations, Normal Regularity, and NFMCQ Collapse -/

section NormalConeTheory
variable {T X Y : Type*}

private lemma exists_unit_dir_of_notMem_perturbedGradientCone_le
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {A : X →L[ℝ] Y} {xBar d : X} (hd : A d = 0)
    {ε₀ c₀ : ℝ} (hc₀ : 0 < c₀) (hdc : ∀ t ∈ perturbedActiveIndexSet g xBar ε₀, g' t d ≤ -c₀)
    {ε : ℝ} (hεle : ε ≤ ε₀)
    (hclosed : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹'
      perturbedGradientCone g g' A xBar ε))
    {xStar : StrongDual ℝ X} (hnot : xStar ∉ perturbedGradientCone g g' A xBar ε) :
    ∃ (v : X) (δ₁ : ℝ), ‖v‖ = 1 ∧ A v = 0 ∧ 0 < xStar v ∧ 0 < δ₁ ∧
      ∀ t ∈ perturbedActiveIndexSet g xBar ε, g' t v ≤ -δ₁ := by
  have hnot_cl : xStar ∉ weakStarClosure (perturbedGradientCone g g' A xBar ε) := by
    rwa [weakStarClosure_eq_self_of_isClosed hclosed]
  obtain ⟨x₀, u, hlt, hgt⟩ := exists_weakStar_sep_of_notMem_weakStarClosure
    (convex_perturbedGradientCone g g' A xBar ε) hnot_cl
  have hu_pos : 0 < u := by
    simpa using hlt 0 (subset_weakStarClosure (zero_mem_perturbedGradientCone g g' A xBar ε))
  have hcone_nonpos : ∀ η ∈ perturbedGradientCone g g' A xBar ε, η x₀ ≤ 0 := fun η hη ↦ by
    by_contra hpos; push Not at hpos
    have hstrict := hlt _ (subset_weakStarClosure
      (smul_mem_perturbedGradientCone (div_nonneg hu_pos.le hpos.le) hη))
    simp only [smul_apply, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hstrict
    exact lt_irrefl u hstrict
  have hAx₀ : A x₀ = 0 := SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun yStar ↦
    le_antisymm
      (by simpa using hcone_nonpos (adjointCLM A yStar) (mem_perturbedGradientCone_iff.2
        ⟨0, zero_mem_ineqPerturbedGradientCone g g' xBar ε, yStar, zero_add _⟩))
      (by simpa using hcone_nonpos (adjointCLM A (-yStar)) (mem_perturbedGradientCone_iff.2
        ⟨0, zero_mem_ineqPerturbedGradientCone g g' xBar ε, -yStar, zero_add _⟩))
  have hx₀_ineq : ∀ t ∈ perturbedActiveIndexSet g xBar ε, g' t x₀ ≤ 0 := fun t ht ↦
    hcone_nonpos (g' t) (mem_perturbedGradientCone_iff.2 ⟨g' t,
      (ineqPerturbedGradientCone_def g g' xBar ε).symm ▸
        subset_weakStarClosure (mem_indexedConicHull_of_mem ht), 0, by simp⟩)
  have hx0_pos : 0 < xStar x₀ := lt_trans hu_pos hgt
  set α : ℝ := (xStar x₀ / 2) / ((‖xStar‖ + 1) * (‖d‖ + 1))
  have hα : 0 < α := by positivity
  set xHat : X := x₀ + α • d
  have hxHat_xStar : xStar x₀ / 2 ≤ xStar xHat := by
    have hbd_xd : -(xStar d) ≤ ‖xStar‖ * ‖d‖ :=
      (neg_le_abs _).trans ((Real.norm_eq_abs _).symm ▸ xStar.le_opNorm d)
    have hmul_le : α * -(xStar d) ≤ xStar x₀ / 2 := calc
      α * -(xStar d) ≤ α * (‖xStar‖ * ‖d‖) := mul_le_mul_of_nonneg_left hbd_xd hα.le
      _ ≤ α * ((‖xStar‖ + 1) * (‖d‖ + 1)) := by
          gcongr <;> linarith [norm_nonneg xStar, norm_nonneg d]
      _ = xStar x₀ / 2 := div_mul_cancel₀ _ (by positivity)
    simp only [xHat, map_add, map_smul, smul_eq_mul]; linarith
  have hxHat_norm : 0 < ‖xHat‖ := norm_pos_iff.2 fun h0 ↦ by simp [h0] at hxHat_xStar; linarith
  refine ⟨‖xHat‖⁻¹ • xHat, (α * c₀) / ‖xHat‖,
    by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxHat_norm.le),
      inv_mul_cancel₀ hxHat_norm.ne'],
    by simp [xHat, hAx₀, hd],
    by rw [map_smul, smul_eq_mul]; exact mul_pos (inv_pos.mpr hxHat_norm) (by linarith),
    by positivity, fun t ht ↦ ?_⟩
  have hg_xHat : g' t xHat ≤ -(α * c₀) := by
    simp only [xHat, map_add, map_smul, smul_eq_mul]
    linarith [hx₀_ineq t ht,
      mul_le_mul_of_nonneg_left (hdc t (perturbedActiveIndexSet_mono hεle ht)) hα.le]
  rw [map_smul, smul_eq_mul]
  calc ‖xHat‖⁻¹ * g' t xHat ≤ ‖xHat‖⁻¹ * (-(α * c₀)) :=
        mul_le_mul_of_nonneg_left hg_xHat (inv_nonneg.mpr hxHat_norm.le)
    _ = -((α * c₀) / ‖xHat‖) := by ring

private lemma contradiction_of_epsNormalSet_approx
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {h : X → Y} {A : X →L[ℝ] Y} {xBar u v : X}
    {η : StrongDual ℝ X} {ε M δ₁ C σ c₁ δ_LG δ₂ : ℝ}
    (hsa : StandingAssumptionsAt g g' h A xBar) (hM : 0 < M) (hMbd : ∀ t, ‖g' t‖ ≤ M)
    (hε : 0 < ε) (hδ₁ : 0 < δ₁) (hv_norm : ‖v‖ = 1) (hAv : A v = 0)
    (hv_grad : ∀ t ∈ perturbedActiveIndexSet g xBar ε, g' t v ≤ -δ₁)
    (hc₁ : 0 < c₁) (hC : ‖η‖ ≤ C) (hC0 : 0 ≤ C) (hσ : σ ≤ c₁ / 16)
    (hηv : c₁ / 2 ≤ η v) (hu : u ∈ feasibleSet g h)
    (hLG : ∀ x ∈ Metric.ball xBar δ_LG, h x = h xBar → ∀ w : X, A w = 0 → ∀ q : ℝ, 0 ≤ q →
      x + q • w ∈ Metric.ball xBar δ_LG → ∃ z : X, h z = h xBar ∧
        ‖z - (x + q • w)‖ ≤
          min (1 / 2 : ℝ) (min (c₁ / (4 * (C + 1))) (δ₁ / (4 * (M + 1)))) * q * ‖w‖)
    (hδ_LG : 0 < δ_LG) (hδ₂ : 0 < δ₂)
    (hu_norm : ‖u - xBar‖ < min δ_LG (min δ₂ (ε / (M + δ₁ / 4))) / 4)
    (happrox_u : ∀ z ∈ Metric.ball xBar δ₂, ∀ t : T,
      g t z ≤ g t u + g' t (z - u) + (δ₁ / 4) * ‖z - u‖)
    (happrox_xBar : ∀ z ∈ Metric.ball xBar δ₂, ∀ t : T,
      g t z ≤ g t xBar + g' t (z - xBar) + (δ₁ / 4) * ‖z - xBar‖)
    (hη_eps : η ∈ epsNormalSet σ (feasibleSet g h) u) : False := by
  set μ₁ : ℝ := min (1 / 2 : ℝ) (min (c₁ / (4 * (C + 1))) (δ₁ / (4 * (M + 1))))
  have hμ₁ : 0 < μ₁ := lt_min (by norm_num)
    (lt_min (div_pos hc₁ (by linarith)) (div_pos hδ₁ (by linarith)))
  have hμ₁_half : μ₁ ≤ 1 / 2 := min_le_left _ _
  have hCμ : ‖η‖ * μ₁ ≤ c₁ / 4 := calc
    ‖η‖ * μ₁ ≤ (C + 1) * (c₁ / (4 * (C + 1))) :=
      mul_le_mul (by linarith) ((min_le_right _ _).trans (min_le_left _ _)) hμ₁.le (by positivity)
    _ = c₁ / 4 := by field_simp
  have hMμ : M * μ₁ ≤ δ₁ / 4 := calc
    M * μ₁ ≤ (M + 1) * (δ₁ / (4 * (M + 1))) :=
      mul_le_mul (by linarith) ((min_le_right _ _).trans (min_le_right _ _)) hμ₁.le (by positivity)
    _ = δ₁ / 4 := by field_simp
  set δ : ℝ := min δ_LG (min δ₂ (ε / (M + δ₁ / 4)))
  have hδ : 0 < δ := lt_min hδ_LG (lt_min hδ₂ (div_pos hε (by positivity)))
  obtain ⟨r, hr, hball_r⟩ := (mem_epsNormalSet_iff_exists_pos.1 hη_eps).2.2 (c₁ / 16)
    (div_pos hc₁ (by norm_num))
  set q : ℝ := min (δ / 4) (r / 2)
  have hq : 0 < q := lt_min (by positivity) (by positivity)
  have hun_LG : u ∈ Metric.ball xBar δ_LG := Metric.mem_ball.2 (by
    rw [dist_eq_norm]; exact hu_norm.trans_le ((by linarith : δ / 4 ≤ δ).trans (min_le_left _ _)))
  have hxq_LG : u + q • v ∈ Metric.ball xBar δ_LG := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖u + q • v - xBar‖ = ‖(u - xBar) + q • v‖ := by congr 1; abel
      _ ≤ ‖u - xBar‖ + ‖q • v‖ := norm_add_le _ _
      _ = ‖u - xBar‖ + q := by rw [norm_smul, Real.norm_of_nonneg hq.le, hv_norm, mul_one]
      _ < δ / 4 + δ / 4 := add_lt_add_of_lt_of_le hu_norm (min_le_left _ _)
      _ ≤ δ_LG := (by linarith : δ / 4 + δ / 4 ≤ δ).trans (min_le_left _ _)
  have hxBar_h : h xBar = 0 := (mem_feasibleSet_iff.1 (standingAssumptionsAt_iff.1 hsa).1).1
  obtain ⟨z, hz_h, hz_approx⟩ := hLG u hun_LG (by rw [(mem_feasibleSet_iff.1 hu).1, hxBar_h])
    v hAv q hq.le hxq_LG
  rw [hv_norm, mul_one] at hz_approx
  have hzu_le : ‖z - u‖ ≤ (3 / 2 : ℝ) * q := calc
    ‖z - u‖ = ‖(z - (u + q • v)) + q • v‖ := by congr 1; abel
    _ ≤ ‖z - (u + q • v)‖ + ‖q • v‖ := norm_add_le _ _
    _ ≤ μ₁ * q + q := by rw [norm_smul, Real.norm_of_nonneg hq.le, hv_norm, mul_one]; linarith
    _ ≤ (3 / 2 : ℝ) * q := by nlinarith
  have hz_xBar : ‖z - xBar‖ < δ := calc
    ‖z - xBar‖ = ‖(z - u) + (u - xBar)‖ := by congr 1; abel
    _ ≤ ‖z - u‖ + ‖u - xBar‖ := norm_add_le _ _
    _ < (3 / 2 : ℝ) * (δ / 4) + δ / 4 := by
        linarith [mul_le_mul_of_nonneg_left (min_le_left (δ / 4) (r / 2))
          (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    _ < δ := by linarith
  have hz_ball₂ : z ∈ Metric.ball xBar δ₂ := Metric.mem_ball.2 (by
    rw [dist_eq_norm]; exact hz_xBar.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hz_eps : (M + δ₁ / 4) * ‖z - xBar‖ ≤ ε := calc
    (M + δ₁ / 4) * ‖z - xBar‖ ≤ (M + δ₁ / 4) * δ :=
      mul_le_mul_of_nonneg_left hz_xBar.le (by positivity)
    _ ≤ (M + δ₁ / 4) * (ε / (M + δ₁ / 4)) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)
  have hz_feas : z ∈ feasibleSet g h := mem_feasibleSet_iff.2 ⟨by simpa [hxBar_h] using hz_h,
    fun t ↦ by
    by_cases ht : t ∈ perturbedActiveIndexSet g xBar ε
    · have herr_bd : g' t (z - (u + q • v)) ≤ M * (μ₁ * q) :=
        ((Real.le_norm_self _).trans ((g' t).le_opNorm _)).trans
          (mul_le_mul (hMbd t) hz_approx (norm_nonneg _) hM.le)
      have hsplit : g' t (z - u) = q * g' t v + g' t (z - (u + q • v)) := by
        rw [show z - u = q • v + (z - (u + q • v)) by abel, map_add, map_smul, smul_eq_mul]
      calc g t z ≤ g t u + g' t (z - u) + (δ₁ / 4) * ‖z - u‖ := happrox_u z hz_ball₂ t
        _ ≤ 0 + (q * (-δ₁) + M * (μ₁ * q)) + (δ₁ / 4) * ((3 / 2 : ℝ) * q) := by
            rw [hsplit]; linarith [(mem_feasibleSet_iff.1 hu).2 t,
              mul_le_mul_of_nonneg_left (hv_grad t ht) hq.le,
              mul_le_mul_of_nonneg_left hzu_le (by positivity : 0 ≤ δ₁ / 4)]
        _ = q * (-((5 / 8 : ℝ) * δ₁) + M * μ₁) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le (by linarith)
    · rw [mem_perturbedActiveIndexSet_iff, not_le] at ht
      have hgx : g' t (z - xBar) ≤ M * ‖z - xBar‖ :=
        ((Real.le_norm_self _).trans ((g' t).le_opNorm _)).trans
          (mul_le_mul_of_nonneg_right (hMbd t) (norm_nonneg _))
      exact (calc g t z ≤ g t xBar + g' t (z - xBar) + (δ₁ / 4) * ‖z - xBar‖ :=
            happrox_xBar z hz_ball₂ t
        _ ≤ g t xBar + (M + δ₁ / 4) * ‖z - xBar‖ := by linarith
        _ < -ε + ε := add_lt_add_of_lt_of_le ht hz_eps
        _ = 0 := neg_add_cancel ε).le⟩
  have hz_r : ‖z - u‖ < r := hzu_le.trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) (by linarith))
  have hsplit : η (z - u) = q * η v + η (z - (u + q • v)) := by
    rw [show z - u = q • v + (z - (u + q • v)) by abel, map_add, map_smul, smul_eq_mul]
  have herr : -(η (z - (u + q • v))) ≤ ‖η‖ * (μ₁ * q) :=
    ((neg_le_abs _).trans ((Real.norm_eq_abs _).symm ▸ η.le_opNorm _)).trans
      (mul_le_mul_of_nonneg_left hz_approx (norm_nonneg _))
  have hlower : (c₁ / 4) * q ≤ η (z - u) := by
    rw [hsplit]; linarith [mul_le_mul_of_nonneg_left hηv hq.le,
      show ‖η‖ * (μ₁ * q) ≤ (c₁ / 4) * q by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCμ hq.le]
  have hupper : η (z - u) ≤ (3 / 16 : ℝ) * c₁ * q := calc
    η (z - u) ≤ (σ + c₁ / 16) * ‖z - u‖ := hball_r z hz_feas hz_r
    _ ≤ (c₁ / 16 + c₁ / 16) * ((3 / 2 : ℝ) * q) :=
        mul_le_mul (by linarith) hzu_le (norm_nonneg _) (by positivity)
    _ = (3 / 16 : ℝ) * c₁ * q := by ring
  linarith [mul_pos hc₁ hq]

private theorem mem_perturbedGradientCone_of_mem_frechetNormalCone
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar)
    {xStar : StrongDual ℝ X} (hxStar : xStar ∈ frechetNormalCone (feasibleSet g h) xBar) :
    xStar ∈ (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
      Set.range (adjointCLM A) := by
  rw [← iInter_perturbedGradientCone_eq_add_range_adjointCLM hsa.hasPerturbedGradientBoundAt hpmfcq]
  obtain ⟨ε_cl, hε_cl, hclosed⟩ :=
    isClosed_preimage_perturbedGradientCone hsa.hasPerturbedGradientBoundAt hpmfcq
  obtain ⟨hxBar_feas, hstr_h, _, hbd⟩ := standingAssumptionsAt_iff.1 hsa
  obtain ⟨M, hM, hMbd⟩ := hasBoundedGradientsAt_iff.1 hbd
  obtain ⟨hsurj, d, hd, ε₀, hε₀, c₀, hc₀, hdc⟩ := isPMFCQAt_iff.1 hpmfcq
  refine mem_iInter.2 fun ⟨ε_raw, hε_raw⟩ ↦ ?_
  let ε := min ε_raw (min ε₀ ε_cl)
  have hε_pos : 0 < ε := lt_min hε_raw (lt_min hε₀ hε_cl)
  suffices hmem : xStar ∈ perturbedGradientCone g g' A xBar ε from
    perturbedGradientCone_mono g g' A xBar (min_le_left _ _) hmem
  by_contra hnot
  obtain ⟨v, δ₁, hv_norm, hAv, hxv, hδ₁, hv_grad⟩ :=
    exists_unit_dir_of_notMem_perturbedGradientCone_le hd hc₀ hdc
      ((min_le_right _ _).trans (min_le_left _ _))
      (hclosed ε hε_pos ((min_le_right _ _).trans (min_le_right _ _))) hnot
  set μ₁ : ℝ := min (1 / 2 : ℝ) (min (xStar v / (4 * (‖xStar‖ + 1))) (δ₁ / (4 * (M + 1))))
  have hμ₁ : 0 < μ₁ := lt_min (by norm_num) (lt_min (div_pos hxv (by positivity))
    (div_pos hδ₁ (by positivity)))
  obtain ⟨δ_LG, hδ_LG, hLG⟩ :=
    exists_levelSet_approx_add_smul_of_hasStrictFDerivAt_surjective hstr_h hsurj hμ₁
  obtain ⟨δ₂, hδ₂, hball₂⟩ := isUniformlyFDerivAt_iff.1 hunif (δ₁ / 4) (by positivity)
  have happrox : ∀ z ∈ Metric.ball xBar δ₂, ∀ t : T,
      g t z ≤ g t xBar + g' t (z - xBar) + (δ₁ / 4) * ‖z - xBar‖ := fun z hz t ↦ by
    linarith [(le_abs_self _).trans (hball₂ z hz t)]
  exact contradiction_of_epsNormalSet_approx hsa hM hMbd hε_pos hδ₁ hv_norm hAv hv_grad hxv
    le_rfl (norm_nonneg _) (by positivity) (by linarith) hxBar_feas hLG hδ_LG hδ₂
    (by rw [sub_self, norm_zero]; exact div_pos (lt_min hδ_LG (lt_min hδ₂ (div_pos hε_pos
      (by positivity)))) (by norm_num))
    happrox happrox (epsNormalSet_zero_eq_frechetNormalCone (feasibleSet g h) xBar ▸ hxStar)

private theorem mem_perturbedGradientCone_of_mem_mordukhovichNormalCone
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyStrictFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar)
    {xStar : StrongDual ℝ X} (hxStar : xStar ∈ mordukhovichNormalCone (feasibleSet g h) xBar) :
    xStar ∈ (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
      Set.range (adjointCLM A) := by
  rw [← iInter_perturbedGradientCone_eq_add_range_adjointCLM hsa.hasPerturbedGradientBoundAt hpmfcq]
  obtain ⟨ε_cl, hε_cl, hclosed⟩ :=
    isClosed_preimage_perturbedGradientCone hsa.hasPerturbedGradientBoundAt hpmfcq
  obtain ⟨_, hstr_h, _, hbd⟩ := standingAssumptionsAt_iff.1 hsa
  obtain ⟨M, hM, hMbd⟩ := hasBoundedGradientsAt_iff.1 hbd
  obtain ⟨hsurj, d, hd, ε₀, hε₀, c₀, hc₀, hdc⟩ := isPMFCQAt_iff.1 hpmfcq
  refine mem_iInter.2 fun ⟨ε_raw, hε_raw⟩ ↦ ?_
  let ε := min ε_raw (min ε₀ ε_cl)
  have hε_pos : 0 < ε := lt_min hε_raw (lt_min hε₀ hε_cl)
  suffices hmem : xStar ∈ perturbedGradientCone g g' A xBar ε from
    perturbedGradientCone_mono g g' A xBar (min_le_left _ _) hmem
  by_contra hnot
  obtain ⟨v, δ₁, hv_norm, hAv, hxv, hδ₁, hv_grad⟩ :=
    exists_unit_dir_of_notMem_perturbedGradientCone_le hd hc₀ hdc
      ((min_le_right _ _).trans (min_le_left _ _))
      (hclosed ε hε_pos ((min_le_right _ _).trans (min_le_right _ _))) hnot
  rcases mem_mordukhovichNormalCone_iff.1 hxStar with
    ⟨_, u, σ, η, _, hσ_lim, hu_feas, hu_lim, hη_eps, hweak⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ n : ℕ, ‖η n‖ ≤ C := banach_steinhaus fun x ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
      (((WeakDual.eval_continuous x).tendsto (WeakDual.toStrongDual.symm xStar)).comp hweak)
      1 zero_lt_one
    refine ⟨max (‖xStar x‖ + 1) (Finset.sup' (Finset.range (N + 1)) (by simp) fun k ↦ ‖η k x‖),
      fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have h1 : ‖η n x - xStar x‖ < 1 := by simpa [dist_eq_norm] using hN n hn
      calc ‖η n x‖ = ‖(η n x - xStar x) + xStar x‖ := by abel_nf
        _ ≤ ‖η n x - xStar x‖ + ‖xStar x‖ := norm_add_le _ _
        _ ≤ _ := (by linarith : ‖η n x - xStar x‖ + ‖xStar x‖ ≤ ‖xStar x‖ + 1).trans
            (le_max_left _ _)
    · exact (Finset.le_sup' (fun k ↦ ‖η k x‖) (Finset.mem_range.2 (by omega))).trans
        (le_max_right _ _)
  have hC0 : 0 ≤ C := (norm_nonneg (η 0)).trans (hC 0)
  set μ₁ : ℝ := min (1 / 2 : ℝ) (min (xStar v / (4 * (C + 1))) (δ₁ / (4 * (M + 1))))
  have hμ₁ : 0 < μ₁ := lt_min (by norm_num) (lt_min (div_pos hxv (by linarith))
    (div_pos hδ₁ (by linarith)))
  obtain ⟨δ_LG, hδ_LG, hLG⟩ :=
    exists_levelSet_approx_add_smul_of_hasStrictFDerivAt_surjective hstr_h hsurj hμ₁
  obtain ⟨δ₂, hδ₂, hball₂⟩ := isUniformlyStrictFDerivAt_iff.1 hunif (δ₁ / 4) (by positivity)
  set δ : ℝ := min δ_LG (min δ₂ (ε / (M + δ₁ / 4)))
  have hδ : 0 < δ := lt_min hδ_LG (lt_min hδ₂ (div_pos hε_pos (by positivity)))
  have hδ4 : 0 < δ / 4 := div_pos hδ (by norm_num)
  have hxv16 : 0 < xStar v / 16 := div_pos hxv (by norm_num)
  have hxv_lt : xStar v / 2 < (WeakDual.toStrongDual.symm xStar) v := by
    change xStar v / 2 < xStar v; linarith
  obtain ⟨n, ⟨⟨hun, hσn⟩, hηn⟩⟩ :=
    (((hu_lim.eventually (Metric.ball_mem_nhds xBar hδ4)).and
      (hσ_lim.eventually (Iic_mem_nhds hxv16))).and
      ((((WeakDual.eval_continuous v).tendsto (WeakDual.toStrongDual.symm xStar)).comp
        hweak).eventually (Ici_mem_nhds hxv_lt))).exists
  have hun_norm : ‖u n - xBar‖ < δ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hun
  have hun_ball₂ : u n ∈ Metric.ball xBar δ₂ := Metric.mem_ball.2 (by
    rw [dist_eq_norm]; exact hun_norm.trans_le ((by linarith : δ / 4 ≤ δ).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  exact contradiction_of_epsNormalSet_approx hsa hM hMbd hε_pos hδ₁ hv_norm hAv hv_grad hxv
    (hC n) hC0 hσn hηn (hu_feas n) hLG hδ_LG hδ₂ hun_norm
    (fun z hz t ↦ by linarith [(le_abs_self _).trans (hball₂ z hz (u n) hun_ball₂ t)])
    (fun z hz t ↦ by
      linarith [(le_abs_self _).trans (hball₂ z hz xBar (Metric.mem_ball_self hδ₂) t)])
    (hη_eps n)

private theorem iInter_add_range_subset_frechetNormalCone
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) :
    (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
      Set.range (adjointCLM A) ⊆ frechetNormalCone (feasibleSet g h) xBar := by
  rintro xStar ⟨ξ, hξ, _, ⟨yStar, rfl⟩, rfl⟩
  obtain ⟨hxBar_feas, hstr_h, _, _⟩ := standingAssumptionsAt_iff.1 hsa
  obtain ⟨_, d, _, ε₀, hε₀, c, hc, hdc⟩ := isPMFCQAt_iff.1 hpmfcq
  have hξ_d_nonpos : ξ d ≤ 0 := apply_nonpos_of_mem_weakStarClosure_indexedConicHull
    (fun t ht ↦ (hdc t ht).trans (by linarith)) ξ
    (ineqPerturbedGradientCone_def g g' xBar ε₀ ▸ mem_iInter.1 hξ ⟨ε₀, hε₀⟩)
  set K : ℝ := -(ξ d) / c
  have hK : 0 ≤ K := div_nonneg (neg_nonneg.mpr hξ_d_nonpos) hc.le
  refine mem_frechetNormalCone_iff_exists_pos.2 ⟨hxBar_feas, fun η hη ↦ ?_⟩
  let η₁ : ℝ := η / (2 * (K + 1)); let η₂ : ℝ := η / (2 * (‖yStar‖ + 1))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := isUniformlyFDerivAt_iff.1 hunif η₁ (by positivity)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.1
    (hstr_h.hasFDerivAt.isLittleO.bound (show 0 < η₂ by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hx_norm ↦ ?_⟩
  have hAdiff : ‖A (x - xBar)‖ ≤ η₂ * ‖x - xBar‖ := by
    have h1 := hball₂ (by rw [dist_eq_norm]; exact hx_norm.trans_le (min_le_right _ _))
    rwa [(mem_feasibleSet_iff.1 hx).1, (mem_feasibleSet_iff.1 hxBar_feas).1,
      sub_zero, zero_sub, norm_neg] at h1
  have hyStar_bd : adjointCLM A yStar (x - xBar) ≤ (η / 2) * ‖x - xBar‖ := calc
    adjointCLM A yStar (x - xBar) = yStar (A (x - xBar)) := rfl
    _ ≤ ‖yStar‖ * ‖A (x - xBar)‖ := (Real.le_norm_self _).trans (yStar.le_opNorm _)
    _ ≤ (‖yStar‖ * η₂) * ‖x - xBar‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hAdiff (norm_nonneg _)
    _ ≤ ((‖yStar‖ + 1) * η₂) * ‖x - xBar‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (norm_nonneg _)
    _ = (η / 2) * ‖x - xBar‖ := by dsimp [η₂]; field_simp
  have hx₁ : x ∈ Metric.ball xBar δ₁ :=
    Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hx_norm.trans_le (min_le_left _ _))
  have hξ_eta : ξ (x - xBar) ≤ K * (η₁ * ‖x - xBar‖) := le_of_forall_pos_le_add fun τ hτ ↦ by
    let ε := min (ε₀ / 2) (τ / (K + 1))
    have hε_pos : 0 < ε := lt_min (half_pos hε₀) (div_pos hτ (by positivity))
    have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
    let α : ℝ := (ε + η₁ * ‖x - xBar‖) / c
    have hnonpos : ∀ t ∈ perturbedActiveIndexSet g xBar ε, g' t ((x - xBar) + α • d) ≤ 0 :=
      fun t ht ↦ by
        have hgt : g' t (x - xBar) ≤ g t x - g t xBar + η₁ * ‖x - xBar‖ := by
          linarith [(neg_le_abs _).trans (hball₁ x hx₁ t)]
        have hg_diff : g t x - g t xBar ≤ ε := by
          linarith [(mem_feasibleSet_iff.1 hx).2 t, mem_perturbedActiveIndexSet_iff.1 ht]
        rw [map_add, map_smul, smul_eq_mul]
        calc g' t (x - xBar) + α * g' t d ≤ (ε + η₁ * ‖x - xBar‖) + α * (-c) :=
              add_le_add (by linarith)
                (mul_le_mul_of_nonneg_left (hdc t (perturbedActiveIndexSet_mono hε_lt.le ht))
                  (by positivity))
          _ = 0 := by dsimp [α]; field_simp; ring
    have hξ_comb := apply_nonpos_of_mem_weakStarClosure_indexedConicHull hnonpos ξ
      (ineqPerturbedGradientCone_def g g' xBar ε ▸ mem_iInter.1 hξ ⟨ε, hε_pos⟩)
    rw [map_add, map_smul, smul_eq_mul] at hξ_comb
    have h1 : ξ (x - xBar) ≤ K * ε + K * (η₁ * ‖x - xBar‖) := calc
      ξ (x - xBar) ≤ α * -(ξ d) := by linarith
      _ = K * ε + K * (η₁ * ‖x - xBar‖) := by dsimp [α, K]; ring
    have hKε : K * ε ≤ τ := calc
      K * ε ≤ (K + 1) * (τ / (K + 1)) :=
        mul_le_mul (by linarith) (min_le_right _ _) hε_pos.le (by positivity)
      _ = τ := mul_div_cancel₀ τ (by positivity)
    linarith
  have hξ_bd : ξ (x - xBar) ≤ (η / 2) * ‖x - xBar‖ := calc
    ξ (x - xBar) ≤ (K * η₁) * ‖x - xBar‖ := by linarith
    _ ≤ ((K + 1) * η₁) * ‖x - xBar‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (norm_nonneg _)
    _ = (η / 2) * ‖x - xBar‖ := by dsimp [η₁]; field_simp
  change ξ (x - xBar) + adjointCLM A yStar (x - xBar) ≤ η * ‖x - xBar‖; linarith

section BanachNormalCones
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Fréchet normal cone representation under PMFCQ**. -/
theorem frechetNormalCone_feasibleSet_eq_iInter_add_range
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) :
    frechetNormalCone (feasibleSet g h) xBar =
      (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
        Set.range (adjointCLM A) :=
  Subset.antisymm
    (fun _ hξ ↦ mem_perturbedGradientCone_of_mem_frechetNormalCone hsa hunif hpmfcq hξ)
    (iInter_add_range_subset_frechetNormalCone hsa hunif hpmfcq)

/-- Perturbed intersection form of the Fréchet normal cone representation under PMFCQ. -/
theorem frechetNormalCone_feasibleSet_eq_iInter_perturbedGradientCone
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) :
    frechetNormalCone (feasibleSet g h) xBar =
      ⋂ ε : {ε : ℝ // 0 < ε}, perturbedGradientCone g g' A xBar ε.1 := by
  rw [frechetNormalCone_feasibleSet_eq_iInter_add_range hsa hunif hpmfcq,
    iInter_perturbedGradientCone_eq_add_range_adjointCLM hsa.hasPerturbedGradientBoundAt hpmfcq]

/-- **Mordukhovich normal cone representation under PMFCQ**. -/
theorem mordukhovichNormalCone_feasibleSet_eq_iInter_add_range
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyStrictFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) :
    mordukhovichNormalCone (feasibleSet g h) xBar =
      (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
        Set.range (adjointCLM A) := by
  refine Subset.antisymm
    (fun _ hξ ↦ mem_perturbedGradientCone_of_mem_mordukhovichNormalCone hsa hunif hpmfcq hξ) ?_
  rw [← frechetNormalCone_feasibleSet_eq_iInter_add_range hsa hunif.isUniformlyFDerivAt hpmfcq]
  exact frechetNormalCone_subset_mordukhovichNormalCone (feasibleSet g h) xBar

/-- Equality of Mordukhovich and Fréchet normal cones to `feasibleSet g h` at `xBar`. -/
theorem mordukhovichNormalCone_feasibleSet_eq_frechetNormalCone
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyStrictFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) :
    mordukhovichNormalCone (feasibleSet g h) xBar = frechetNormalCone (feasibleSet g h) xBar := by
  rw [mordukhovichNormalCone_feasibleSet_eq_iInter_add_range hsa hunif hpmfcq,
    frechetNormalCone_feasibleSet_eq_iInter_add_range hsa hunif.isUniformlyFDerivAt hpmfcq]

/-- Weak-\* normal regularity of `feasibleSet g h` at `xBar`. -/
theorem isWeakStarNormallyRegularAt_feasibleSet
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyStrictFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) : IsWeakStarNormallyRegularAt (feasibleSet g h) xBar :=
  ⟨(standingAssumptionsAt_iff.1 hsa).1,
    mordukhovichNormalCone_feasibleSet_eq_frechetNormalCone hsa hunif hpmfcq⟩

/-- Inequality-only Fréchet normal cone representation under `IsIneqPMFCQAt`. -/
theorem frechetNormalCone_ineqFeasibleSet_eq_iInter
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {xBar : X}
    (hx : xBar ∈ ineqFeasibleSet g) (hbd : HasBoundedGradientsAt g')
    (hunif : IsUniformlyFDerivAt g g' xBar) (hpmfcq : IsIneqPMFCQAt g g' xBar) :
    frechetNormalCone (ineqFeasibleSet g) xBar =
      ⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1 := by
  have hsa0 : StandingAssumptionsAt g g' (0 : X → PUnit.{1}) (0 : X →L[ℝ] PUnit.{1}) xBar :=
    standingAssumptionsAt_iff.2 ⟨mem_feasibleSet_iff.2 ⟨rfl, mem_ineqFeasibleSet_iff.1 hx⟩,
      hasStrictFDerivAt_const _ _, hunif.hasFDerivAt, hbd⟩
  have h := frechetNormalCone_feasibleSet_eq_iInter_add_range hsa0 hunif
    (isPMFCQAt_zero_punit_iff.2 hpmfcq)
  rw [feasibleSet_zero_eq_ineqFeasibleSet,
    show Set.range (adjointCLM (0 : X →L[ℝ] PUnit.{1})) = {(0 : StrongDual ℝ X)} by ext; simp] at h
  simpa using h

/-- Inequality-only Mordukhovich normal cone representation under `IsIneqPMFCQAt`. -/
theorem mordukhovichNormalCone_ineqFeasibleSet_eq_iInter
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {xBar : X}
    (hx : xBar ∈ ineqFeasibleSet g) (hbd : HasBoundedGradientsAt g')
    (hunif : IsUniformlyStrictFDerivAt g g' xBar) (hpmfcq : IsIneqPMFCQAt g g' xBar) :
    mordukhovichNormalCone (ineqFeasibleSet g) xBar =
      ⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1 := by
  have hsa0 : StandingAssumptionsAt g g' (0 : X → PUnit.{1}) (0 : X →L[ℝ] PUnit.{1}) xBar :=
    standingAssumptionsAt_iff.2 ⟨mem_feasibleSet_iff.2 ⟨rfl, mem_ineqFeasibleSet_iff.1 hx⟩,
      hasStrictFDerivAt_const _ _, hunif.isUniformlyFDerivAt.hasFDerivAt, hbd⟩
  have h := mordukhovichNormalCone_feasibleSet_eq_iInter_add_range hsa0 hunif
    (isPMFCQAt_zero_punit_iff.2 hpmfcq)
  rw [feasibleSet_zero_eq_ineqFeasibleSet,
    show Set.range (adjointCLM (0 : X →L[ℝ] PUnit.{1})) = {(0 : StrongDual ℝ X)} by ext; simp] at h
  simpa using h

end BanachNormalCones

/-- **NFMCQ collapse**: under `xBar ∈ ineqFeasibleSet g`, `IsIneqPMFCQAt`, and `IsNFMCQAt`,
`(⋂ ε > 0, ineqPerturbedGradientCone g g' xBar ε) = ineqUnperturbedGradientCone g g' xBar`. -/
theorem iInter_ineqPerturbedGradientCone_eq_ineqUnperturbed
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {xBar : X}
    (hx : xBar ∈ ineqFeasibleSet g) (hpmfcq : IsIneqPMFCQAt g g' xBar)
    (hnfmcq : IsNFMCQAt g g' xBar) :
    (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) =
      ineqUnperturbedGradientCone g g' xBar := by
  refine Subset.antisymm (fun xStar hxStar ↦ ?_)
    (ineqUnperturbedGradientCone_subset_iInter g g' xBar)
  obtain ⟨d, ε₀, hε₀, c, hc, hdc⟩ := isIneqPMFCQAt_iff.1 hpmfcq
  have hprod_cl : (xStar, xStar xBar) ∈ weakStarClosureProd (nfmcqCone g g' xBar) := by
    rw [nfmcqCone_def]
    by_contra hnot
    obtain ⟨v, r, u, hlt, hgt⟩ := exists_weakStarProd_sep_of_notMem_weakStarClosureProd
      (convex_indexedConicHull (nfmcqGenerator g g' xBar) Set.univ) hnot
    have hu_pos : 0 < u := by
      simpa using hlt (0, 0) (subset_weakStarClosureProd (zero_mem_indexedConicHull _ _))
    have hcone_nonpos :
        ∀ p ∈ indexedConicHull (nfmcqGenerator g g' xBar) Set.univ, p.1 v + r * p.2 ≤ 0 :=
      fun p hp ↦ by
      by_contra hpos; push Not at hpos
      have hstrict := hlt _ (subset_weakStarClosureProd
        (smul_mem_indexedConicHull (div_nonneg hu_pos.le hpos.le) hp))
      have hval : ((u / (p.1 v + r * p.2)) • p).1 v +
          r * ((u / (p.1 v + r * p.2)) • p).2 = u := by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_apply, smul_eq_mul]
        calc u / (p.1 v + r * p.2) * p.1 v + r * (u / (p.1 v + r * p.2) * p.2)
            = u / (p.1 v + r * p.2) * (p.1 v + r * p.2) := by ring
          _ = u := div_mul_cancel₀ _ hpos.ne'
      linarith
    have hgen_le : ∀ t : T, g' t (v + r • xBar) ≤ r * g t xBar := fun t ↦ by
      have h1 := hcone_nonpos (nfmcqGenerator g g' xBar t)
        (mem_indexedConicHull_of_mem (Set.mem_univ t))
      simp only [nfmcqGenerator_apply, map_add, map_smul, smul_eq_mul] at h1 ⊢; linarith
    rcases le_or_gt 0 r with hr | hr
    · have hξ := apply_nonpos_of_mem_weakStarClosure_indexedConicHull
        (fun t _ ↦ (hgen_le t).trans
          (mul_nonpos_of_nonneg_of_nonpos hr (mem_ineqFeasibleSet_iff.1 hx t))) xStar
        (ineqPerturbedGradientCone_def g g' xBar ε₀ ▸ mem_iInter.1 hxStar ⟨ε₀, hε₀⟩)
      rw [map_add, map_smul, smul_eq_mul] at hξ; linarith
    · have hnr : 0 < -r := neg_pos.mpr hr
      have hxStar_d : xStar d ≤ 0 := apply_nonpos_of_mem_weakStarClosure_indexedConicHull
        (fun t ht ↦ (hdc t ht).trans (by linarith)) xStar
        (ineqPerturbedGradientCone_def g g' xBar ε₀ ▸ mem_iInter.1 hxStar ⟨ε₀, hε₀⟩)
      set K : ℝ := (-r) * -(xStar d) / c
      have hK : 0 ≤ K := div_nonneg (mul_nonneg hnr.le (neg_nonneg.mpr hxStar_d)) hc.le
      have hξ_nonpos : xStar (v + r • xBar) ≤ 0 := le_of_forall_pos_le_add fun τ hτ ↦ by
        let ε := min (ε₀ / 2) (τ / (K + 1))
        have hε_pos : 0 < ε := lt_min (half_pos hε₀) (div_pos hτ (by positivity))
        have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
        let α : ℝ := ((-r) * ε) / c
        have hnonpos : ∀ t ∈ perturbedActiveIndexSet g xBar ε,
            g' t (v + r • xBar + α • d) ≤ 0 := fun t ht ↦ by
          have h1 : g' t (v + r • xBar) ≤ (-r) * ε := calc
            g' t (v + r • xBar) ≤ r * g t xBar := hgen_le t
            _ ≤ r * (-ε) := mul_le_mul_of_nonpos_left (mem_perturbedActiveIndexSet_iff.1 ht) hr.le
            _ = (-r) * ε := by ring
          rw [map_add, map_smul, smul_eq_mul]
          calc g' t (v + r • xBar) + α * g' t d ≤ (-r) * ε + α * (-c) :=
                add_le_add h1
                  (mul_le_mul_of_nonneg_left (hdc t (perturbedActiveIndexSet_mono hε_lt.le ht))
                    (by positivity))
            _ = 0 := by dsimp [α]; field_simp; ring
        have hξ := apply_nonpos_of_mem_weakStarClosure_indexedConicHull hnonpos xStar
          (ineqPerturbedGradientCone_def g g' xBar ε ▸ mem_iInter.1 hxStar ⟨ε, hε_pos⟩)
        rw [map_add, map_smul, smul_eq_mul] at hξ
        have hmul : xStar (v + r • xBar) ≤ K * ε := calc
          xStar (v + r • xBar) ≤ α * -(xStar d) := by linarith
          _ = K * ε := by dsimp [α, K]; ring
        have hKε : K * ε ≤ τ := calc
          K * ε ≤ (K + 1) * (τ / (K + 1)) :=
            mul_le_mul (by linarith) (min_le_right _ _) hε_pos.le (by positivity)
          _ = τ := mul_div_cancel₀ τ (by positivity)
        linarith
      rw [map_add, map_smul, smul_eq_mul] at hξ_nonpos; linarith
  have hmem_cone : (xStar, xStar xBar) ∈ nfmcqCone g g' xBar := by
    rwa [← weakStarClosureProd_eq_self_of_isClosed (isNFMCQAt_iff.1 hnfmcq)]
  obtain ⟨μ, hμ, hsum⟩ := mem_nfmcqCone_iff.1 hmem_cone
  rw [show nfmcqGenerator g g' xBar = fun t ↦ (g' t, g' t xBar - g t xBar) from
      funext fun t ↦ nfmcqGenerator_apply g g' xBar t,
    finsuppCombo_prod] at hsum
  obtain ⟨hsum1, hsum2⟩ := Prod.mk.inj hsum
  have h1_eval : μ.sum (fun t a ↦ a * g' t xBar) = xStar xBar := by
    simpa [apply_finsuppCombo] using congrArg (fun f : StrongDual ℝ X ↦ f xBar) hsum1
  have h2_eval : μ.sum (fun t a ↦ a * (g' t xBar - g t xBar)) = xStar xBar := by
    simpa [finsuppCombo_def, Finsupp.sum, smul_eq_mul] using hsum2
  have hsum_g : μ.sum (fun t a ↦ a * g t xBar) = 0 := by
    have hdiff : (μ.sum fun t a ↦ a * g' t xBar) -
        (μ.sum fun t a ↦ a * (g' t xBar - g t xBar)) = 0 := by linarith
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib] at hdiff
    rwa [show (∑ t ∈ μ.support, (μ t * g' t xBar - μ t * (g' t xBar - g t xBar))) =
        μ.sum (fun t a ↦ a * g t xBar) from by
      rw [Finsupp.sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at hdiff
  refine mem_ineqUnperturbedGradientCone_iff.2 ⟨μ, hμ, fun t ht ↦ ?_, hsum1⟩
  have hneg_sum : (∑ s ∈ μ.support, -(μ s * g s xBar)) = 0 := by
    rw [Finset.sum_neg_distrib]; simpa [Finsupp.sum] using hsum_g
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hμ s) (mem_ineqFeasibleSet_iff.1 hx s))).1
      hneg_sum t ht
  exact mem_activeIndexSet_iff.2 <| (mul_eq_zero.1 (by linarith : μ t * g t xBar = 0)).resolve_left
    (Finsupp.mem_support_iff.1 ht)

section BanachUnperturbed
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Unperturbed Fréchet normal cone representation under PMFCQ + NFMCQ**. -/
theorem frechetNormalCone_feasibleSet_eq_unperturbedGradientCone
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) (hnfmcq : IsNFMCQAt g g' xBar) :
    frechetNormalCone (feasibleSet g h) xBar = unperturbedGradientCone g g' A xBar := by
  rw [frechetNormalCone_feasibleSet_eq_iInter_add_range hsa hunif hpmfcq,
    iInter_ineqPerturbedGradientCone_eq_ineqUnperturbed hsa.mem_ineqFeasibleSet
      hpmfcq.isIneqPMFCQAt hnfmcq, unperturbedGradientCone_def]

/-- **Unperturbed Mordukhovich normal cone representation under PMFCQ + NFMCQ**. -/
theorem mordukhovichNormalCone_feasibleSet_eq_unperturbedGradientCone
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyStrictFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) (hnfmcq : IsNFMCQAt g g' xBar) :
    mordukhovichNormalCone (feasibleSet g h) xBar = unperturbedGradientCone g g' A xBar := by
  rw [mordukhovichNormalCone_feasibleSet_eq_frechetNormalCone hsa hunif hpmfcq,
    frechetNormalCone_feasibleSet_eq_unperturbedGradientCone hsa hunif.isUniformlyFDerivAt
      hpmfcq hnfmcq]

end BanachUnperturbed

end NormalConeTheory

/-! ### Optimality Conditions in Infinite Programming -/

section OptimalityHelpers
variable {T X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

private lemma neg_mem_frechetNormalCone_of_isLocalMinOn_ereal_upper
    {S : Set X} {f : X → EReal} {f' : StrongDual ℝ X} {xBar : X}
    (hx : xBar ∈ S) (hf_bot : f xBar ≠ ⊥) (hf_top : f xBar ≠ ⊤) (hmin : IsLocalMinOn f S xBar)
    (hf_upper : ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 xBar,
      f y ≤ (((f xBar).toReal + f' (y - xBar) + ε * ‖y - xBar‖ : ℝ) : EReal)) :
    -f' ∈ frechetNormalCone S xBar := by
  refine mem_frechetNormalCone_iff.2 ⟨hx, fun ε hε ↦ ?_⟩
  filter_upwards [hmin, (hf_upper ε hε).filter_mono nhdsWithin_le_nhds] with y hy_min hy_up
  have hle : ((f xBar).toReal : EReal) ≤
      (((f xBar).toReal + f' (y - xBar) + ε * ‖y - xBar‖ : ℝ) : EReal) :=
    (EReal.coe_toReal hf_top hf_bot).symm ▸ hy_min.trans hy_up
  rw [EReal.coe_le_coe_iff] at hle; change -(f' (y - xBar)) ≤ ε * ‖y - xBar‖; linarith

private lemma zero_mem_singleton_add_of_neg_mem_add {C D : Set (StrongDual ℝ X)}
    {f' : StrongDual ℝ X} (hneg : -f' ∈ C + D) :
    (0 : StrongDual ℝ X) ∈ ({f'} : Set (StrongDual ℝ X)) + C + D := by
  rcases hneg with ⟨ξ, hξ, η, hη, hsum⟩; change ξ + η = -f' at hsum
  refine ⟨f' + ξ, ⟨f', rfl, ξ, hξ, rfl⟩, η, hη, ?_⟩
  calc (f' + ξ) + η = f' + (ξ + η) := add_assoc _ _ _
    _ = f' + -f' := by rw [hsum]
    _ = 0 := add_neg_cancel f'

/-- **Local closedness of `feasibleSet g h` around `xBar`**. -/
theorem exists_pos_isClosed_feasibleSet_inter_closedBall
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : T → X → ℝ} {g' : T → StrongDual ℝ X} {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyStrictFDerivAt g g' xBar) :
    ∃ r > (0 : ℝ), IsClosed (feasibleSet g h ∩ Metric.closedBall xBar r) := by
  obtain ⟨_, hstr_h, _, hbd⟩ := standingAssumptionsAt_iff.1 hsa
  have hstr := hstr_h.isLittleO.def zero_lt_one
  rw [nhds_prod_eq, Filter.Eventually, mem_prod_same_iff] at hstr
  obtain ⟨s, hs_nhds, hs_app⟩ := hstr
  obtain ⟨δh, hδh, hball_h⟩ := Metric.mem_nhds_iff.1 hs_nhds
  obtain ⟨δg, hδg, hball_g⟩ := isUniformlyStrictFDerivAt_iff.1 hunif 1 zero_lt_one
  obtain ⟨M, _, hMbd⟩ := hasBoundedGradientsAt_iff.1 hbd
  set r : ℝ := min (δh / 2) (δg / 2)
  have hr : 0 < r := lt_min (half_pos hδh) (half_pos hδg)
  have hcb_h : Metric.closedBall xBar r ⊆ s := fun x hx ↦ hball_h (Metric.mem_ball.2
    ((Metric.mem_closedBall.1 hx).trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδh))))
  have hcb_g : Metric.closedBall xBar r ⊆ Metric.ball xBar δg := fun x hx ↦ Metric.mem_ball.2
    ((Metric.mem_closedBall.1 hx).trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδg)))
  let Kh : ℝ≥0 := ⟨‖A‖ + 1, by positivity⟩
  have hcont_h : ContinuousOn h (Metric.closedBall xBar r) :=
    LipschitzOnWith.continuousOn (K := Kh) fun x hx y hy ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiff : ‖h x - h y - A (x - y)‖ ≤ 1 * ‖x - y‖ :=
        hs_app (Set.mk_mem_prod (hcb_h hx) (hcb_h hy))
      calc ‖h x - h y‖ = ‖(h x - h y - A (x - y)) + A (x - y)‖ := by congr 1; abel
        _ ≤ ‖h x - h y - A (x - y)‖ + ‖A (x - y)‖ := norm_add_le _ _
        _ ≤ 1 * ‖x - y‖ + ‖A‖ * ‖x - y‖ := add_le_add hdiff (A.le_opNorm _)
        _ = (Kh : ℝ) * ‖x - y‖ := by
            calc 1 * ‖x - y‖ + ‖A‖ * ‖x - y‖ = (‖A‖ + 1) * ‖x - y‖ := by ring
              _ = (Kh : ℝ) * ‖x - y‖ := rfl
  let Kg : ℝ≥0 := ⟨M + 1, by positivity⟩
  have hcont_g : ∀ t : T, ContinuousOn (g t) (Metric.closedBall xBar r) := fun t ↦
    LipschitzOnWith.continuousOn (K := Kg) fun x hx y hy ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiff := abs_le.1 (hball_g x (hcb_g hx) y (hcb_g hy) t)
      have hgt := abs_le.1 ((Real.norm_eq_abs _ ▸ (g' t).le_opNorm (x - y)).trans
        (mul_le_mul_of_nonneg_right (hMbd t) (norm_nonneg _)))
      change |g t x - g t y| ≤ (M + 1) * ‖x - y‖; rw [abs_le]; constructor <;> linarith
  have heq : feasibleSet g h ∩ Metric.closedBall xBar r =
      (Metric.closedBall xBar r ∩ h ⁻¹' {(0 : Y)}) ∩
        ⋂ t : T, (Metric.closedBall xBar r ∩ (g t) ⁻¹' Set.Iic 0) := by
    ext x; simp only [Set.mem_inter_iff, mem_feasibleSet_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_iInter, Set.mem_Iic]
    exact ⟨fun ⟨⟨hh, hg⟩, hcb⟩ ↦ ⟨⟨hcb, hh⟩, fun t ↦ ⟨hcb, hg t⟩⟩,
      fun ⟨⟨hcb, hh⟩, hg⟩ ↦ ⟨⟨hh, fun t ↦ (hg t).2⟩, hcb⟩⟩
  exact ⟨r, hr, heq ▸ (hcont_h.preimage_isClosed_of_isClosed Metric.isClosed_closedBall
    isClosed_singleton).inter (isClosed_iInter fun t ↦
      (hcont_g t).preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic)⟩

end OptimalityHelpers

section OptimalityConditions
variable {T X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Perturbed Lagrange multiplier rule for Fréchet differentiable objectives**. -/
theorem zero_mem_perturbed_kkt_of_isLocalMinOn_hasFDerivAt
    {f : X → ℝ} {f' : StrongDual ℝ X} {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hmin : IsLocalMinOn f (feasibleSet g h) xBar) (hf : HasFDerivAt f f' xBar)
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) :
    (0 : StrongDual ℝ X) ∈ ({f'} : Set (StrongDual ℝ X)) +
      (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
      Set.range (adjointCLM A) :=
  zero_mem_singleton_add_of_neg_mem_add
    (frechetNormalCone_feasibleSet_eq_iInter_add_range hsa hunif hpmfcq ▸
      neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
        (standingAssumptionsAt_iff.1 hsa).1 hmin hf)

/-- **KKT optimality rule for Fréchet differentiable objectives under PMFCQ + NFMCQ**. -/
theorem satisfiesKKTAt_of_isLocalMinOn_hasFDerivAt_of_isNFMCQAt
    {f : X → ℝ} {f' : StrongDual ℝ X} {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hmin : IsLocalMinOn f (feasibleSet g h) xBar) (hf : HasFDerivAt f f' xBar)
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) (hnfmcq : IsNFMCQAt g g' xBar) :
    SatisfiesKKTAt f' g g' A xBar := by
  have hpert := zero_mem_perturbed_kkt_of_isLocalMinOn_hasFDerivAt hmin hf hsa hunif hpmfcq
  rw [iInter_ineqPerturbedGradientCone_eq_ineqUnperturbed hsa.mem_ineqFeasibleSet
    hpmfcq.isIneqPMFCQAt hnfmcq] at hpert
  exact satisfiesKKTAt_iff_zero_mem.2 hpert

/-- **Extended-real perturbed Lagrange multiplier rule** under a Fréchet upper approximation. -/
theorem zero_mem_perturbed_kkt_of_isLocalMinOn_ereal_of_upperFDeriv
    {f : X → EReal} {f' : StrongDual ℝ X} {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hf_bot : f xBar ≠ ⊥) (hf_top : f xBar ≠ ⊤) (hmin : IsLocalMinOn f (feasibleSet g h) xBar)
    (hf_upper : ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 xBar,
      f y ≤ (((f xBar).toReal + f' (y - xBar) + ε * ‖y - xBar‖ : ℝ) : EReal))
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) :
    (0 : StrongDual ℝ X) ∈ ({f'} : Set (StrongDual ℝ X)) +
      (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
      Set.range (adjointCLM A) :=
  zero_mem_singleton_add_of_neg_mem_add
    (frechetNormalCone_feasibleSet_eq_iInter_add_range hsa hunif hpmfcq ▸
      neg_mem_frechetNormalCone_of_isLocalMinOn_ereal_upper
        (standingAssumptionsAt_iff.1 hsa).1 hf_bot hf_top hmin hf_upper)

/-- **Extended-real KKT optimality rule under PMFCQ + NFMCQ**. -/
theorem satisfiesKKTAt_of_isLocalMinOn_ereal_of_upperFDeriv_of_isNFMCQAt
    {f : X → EReal} {f' : StrongDual ℝ X} {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hf_bot : f xBar ≠ ⊥) (hf_top : f xBar ≠ ⊤) (hmin : IsLocalMinOn f (feasibleSet g h) xBar)
    (hf_upper : ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 xBar,
      f y ≤ (((f xBar).toReal + f' (y - xBar) + ε * ‖y - xBar‖ : ℝ) : EReal))
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) (hnfmcq : IsNFMCQAt g g' xBar) :
    SatisfiesKKTAt f' g g' A xBar := by
  have hpert := zero_mem_perturbed_kkt_of_isLocalMinOn_ereal_of_upperFDeriv hf_bot hf_top hmin
    hf_upper hsa hunif hpmfcq
  rw [iInter_ineqPerturbedGradientCone_eq_ineqUnperturbed hsa.mem_ineqFeasibleSet
    hpmfcq.isIneqPMFCQAt hnfmcq] at hpert
  exact satisfiesKKTAt_iff_zero_mem.2 hpert

/-- **Extended-real Fréchet-differentiable optimality rule**. -/
theorem zero_mem_perturbed_kkt_of_isLocalMinOn_ereal_of_hasFDerivAt
    {f : X → EReal} {f' : StrongDual ℝ X} {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {h : X → Y} {A : X →L[ℝ] Y} {xBar : X} (hf_fin : ∀ᶠ y in 𝓝 xBar, f y ≠ ⊥ ∧ f y ≠ ⊤)
    (hf_deriv : HasFDerivAt (fun y ↦ (f y).toReal) f' xBar)
    (hmin : IsLocalMinOn f (feasibleSet g h) xBar) (hsa : StandingAssumptionsAt g g' h A xBar)
    (hunif : IsUniformlyFDerivAt g g' xBar) (hpmfcq : IsPMFCQAt g g' A xBar) :
    f' ∈ frechetSubdiff f xBar ∧ (0 : StrongDual ℝ X) ∈ ({f'} : Set (StrongDual ℝ X)) +
      (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
      Set.range (adjointCLM A) := by
  have hxBar_fin : f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ := hf_fin.self_of_nhds
  refine ⟨⟨hxBar_fin.1, hxBar_fin.2, fun ε hε ↦ ?_⟩,
      zero_mem_perturbed_kkt_of_isLocalMinOn_ereal_of_upperFDeriv hxBar_fin.1 hxBar_fin.2
        hmin (fun ε hε ↦ ?_) hsa hunif hpmfcq⟩
  · filter_upwards [hf_fin, hf_deriv.isLittleO.bound hε] with y hy hbd
    have h1 := ((neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm).trans hbd
    rw [← EReal.coe_toReal hy.2 hy.1, EReal.coe_le_coe_iff]; linarith
  · filter_upwards [hf_fin, hf_deriv.isLittleO.bound hε] with y hy hbd
    have h1 := (Real.le_norm_self _).trans hbd
    rw [← EReal.coe_toReal hy.2 hy.1, EReal.coe_le_coe_iff]; linarith

/-- **Asplund-space nonsmooth perturbed optimality (`EReal`)**. -/
theorem zero_mem_mordukhovichSubdiff_add_perturbed
    (hX : IsAsplundSpace X) {f : X → EReal} {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : f xBar ≠ ⊤) (hmin : IsLocalMinOn f (feasibleSet g h) xBar)
    (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x) (hsnec : IsSNECAt f xBar)
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyStrictFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar)
    (hqual : ∀ ξ : StrongDual ℝ X, ξ ∈ singularSubdiff f xBar →
      -ξ ∈ (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
        Set.range (adjointCLM A) → ξ = 0) :
    (0 : StrongDual ℝ X) ∈ mordukhovichSubdiff f xBar +
      ((⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
        Set.range (adjointCLM A)) := by
  have hnorm := mordukhovichNormalCone_feasibleSet_eq_iInter_add_range hsa hunif hpmfcq
  rw [← hnorm]
  exact zero_mem_mordukhovichSubdiff_add_mordukhovichNormalCone hX hf_bot hf_top
    (standingAssumptionsAt_iff.1 hsa).1 hmin hf_lsc
    (exists_pos_isClosed_feasibleSet_inter_closedBall hsa hunif) (Or.inl hsnec)
    fun ξ hξ hneg ↦ hqual ξ hξ (hnorm ▸ hneg)

/-- **Asplund-space nonsmooth KKT optimality (`EReal`) under PMFCQ + NFMCQ**. -/
theorem zero_mem_mordukhovichSubdiff_add_unperturbed
    (hX : IsAsplundSpace X) {f : X → EReal} {g : T → X → ℝ} {g' : T → StrongDual ℝ X}
    {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : f xBar ≠ ⊤) (hmin : IsLocalMinOn f (feasibleSet g h) xBar)
    (hf_lsc : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x) (hsnec : IsSNECAt f xBar)
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyStrictFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) (hnfmcq : IsNFMCQAt g g' xBar)
    (hqual : ∀ ξ : StrongDual ℝ X, ξ ∈ singularSubdiff f xBar →
      -ξ ∈ unperturbedGradientCone g g' A xBar → ξ = 0) :
    (0 : StrongDual ℝ X) ∈ mordukhovichSubdiff f xBar + unperturbedGradientCone g g' A xBar := by
  have heq : (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
      Set.range (adjointCLM A) = unperturbedGradientCone g g' A xBar := by
    rw [iInter_ineqPerturbedGradientCone_eq_ineqUnperturbed hsa.mem_ineqFeasibleSet
      hpmfcq.isIneqPMFCQAt hnfmcq, unperturbedGradientCone_def]
  rw [← heq]
  exact zero_mem_mordukhovichSubdiff_add_perturbed hX hf_bot hf_top hmin hf_lsc hsnec hsa hunif
    hpmfcq fun ξ hξ hneg ↦ hqual ξ hξ (heq ▸ hneg)

/-- **Asplund-space locally Lipschitz perturbed optimality (`ℝ`)**. -/
theorem zero_mem_mordukhovichSubdiffReal_add_perturbed_of_lipschitzOnWith
    (hX : IsAsplundSpace X) {f : X → ℝ} {K : ℝ≥0} {s : Set X} {g : T → X → ℝ}
    {g' : T → StrongDual ℝ X} {h : X → Y} {A : X →L[ℝ] Y} {xBar : X}
    (hmin : IsLocalMinOn f (feasibleSet g h) xBar) (hs : s ∈ 𝓝 xBar) (hLip : LipschitzOnWith K f s)
    (hsa : StandingAssumptionsAt g g' h A xBar) (hunif : IsUniformlyStrictFDerivAt g g' xBar)
    (hpmfcq : IsPMFCQAt g g' A xBar) :
    (0 : StrongDual ℝ X) ∈ mordukhovichSubdiffReal f xBar +
      ((⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
        Set.range (adjointCLM A)) := by
  rw [← mordukhovichNormalCone_feasibleSet_eq_iInter_add_range hsa hunif hpmfcq]
  exact zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone_of_lipschitzOnWith hX
    (standingAssumptionsAt_iff.1 hsa).1 hmin hs hLip
    (exists_pos_isClosed_feasibleSet_inter_closedBall hsa hunif)

end OptimalityConditions

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma opNorm_fst_le_one : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simpa using norm_fst_le x

private lemma opNorm_snd_le_one : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simpa using norm_snd_le x

private lemma opNorm_add_inv_smul_le_two {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : StrongDual ℝ E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a + ((n : ℝ) + 1)⁻¹ • b‖ ≤ 2 := by
  calc ‖a + ((n : ℝ) + 1)⁻¹ • b‖ ≤ ‖a‖ + ‖((n : ℝ) + 1)⁻¹ • b‖ := norm_add_le _ _
    _ ≤ 1 + ‖((n : ℝ) + 1)⁻¹‖ * ‖b‖ := add_le_add ha (norm_smul_le ((n : ℝ) + 1)⁻¹ b)
    _ ≤ 1 + 1 * 1 := by
        gcongr; rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    _ = 2 := by norm_num

private def posWitnessG (n : ℕ) (x : ℝ × ℝ) : ℝ :=
  x.1 + ((n : ℝ) + 1)⁻¹ * x.2 - ((n : ℝ) + 1)⁻¹

private def posWitnessG' (n : ℕ) : StrongDual ℝ (ℝ × ℝ) :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- **Positive infinite-constraint witness on `ℝ × ℝ`** with `T = ℕ`, surjective `A = snd`, and
`activeIndexSet = ∅` at the global minimizer `(0, 0)`. -/
theorem exists_posWitness_prod_real :
    ∃ (g : ℕ → (ℝ × ℝ) → ℝ) (g' : ℕ → StrongDual ℝ (ℝ × ℝ))
      (h : (ℝ × ℝ) → ℝ) (A : (ℝ × ℝ) →L[ℝ] ℝ) (f : (ℝ × ℝ) → ℝ)
      (f' : StrongDual ℝ (ℝ × ℝ)) (xBar : ℝ × ℝ),
      StandingAssumptionsAt g g' h A xBar ∧ IsUniformlyStrictFDerivAt g g' xBar ∧
      IsPMFCQAt g g' A xBar ∧ activeIndexSet g xBar = ∅ ∧ IsMinOn f (feasibleSet g h) xBar ∧
      HasFDerivAt f f' xBar ∧
      mordukhovichNormalCone (feasibleSet g h) xBar = frechetNormalCone (feasibleSet g h) xBar ∧
      (0 : StrongDual ℝ (ℝ × ℝ)) ∈ ({f'} : Set (StrongDual ℝ (ℝ × ℝ))) +
        (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
        Set.range (adjointCLM A) := by
  let A : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let f : (ℝ × ℝ) → ℝ := fun x ↦ -x.1
  let f' : StrongDual ℝ (ℝ × ℝ) := -(ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hfeas : (0 : ℝ × ℝ) ∈ feasibleSet posWitnessG A := mem_feasibleSet_iff.2 ⟨rfl, fun n ↦ by
    change 0 + ((n : ℝ) + 1)⁻¹ * 0 - ((n : ℝ) + 1)⁻¹ ≤ 0
    have : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith⟩
  have hunif : IsUniformlyStrictFDerivAt posWitnessG posWitnessG' (0 : ℝ × ℝ) :=
    isUniformlyStrictFDerivAt_iff.2 fun η hη ↦ ⟨1, zero_lt_one, fun x _ x' _ n ↦ by
      have hd : posWitnessG n x - posWitnessG n x' - posWitnessG' n (x - x') = 0 := by
        simp [posWitnessG, posWitnessG']; ring
      rw [hd, abs_zero]; exact mul_nonneg hη.le (norm_nonneg _)⟩
  have hsa : StandingAssumptionsAt posWitnessG posWitnessG' A A (0 : ℝ × ℝ) :=
    standingAssumptionsAt_iff.2 ⟨hfeas, A.hasStrictFDerivAt,
      hunif.isUniformlyFDerivAt.hasFDerivAt, hasBoundedGradientsAt_iff.2 ⟨2, by norm_num, fun n ↦
        opNorm_add_inv_smul_le_two _ _ opNorm_fst_le_one opNorm_snd_le_one n⟩⟩
  have hpmfcq : IsPMFCQAt posWitnessG posWitnessG' A (0 : ℝ × ℝ) :=
    isPMFCQAt_iff.2 ⟨fun y ↦ ⟨(0, y), rfl⟩, (-1, 0), rfl, 1, zero_lt_one, 1, zero_lt_one,
      fun n _ ↦ by simp [posWitnessG']⟩
  have hactive : activeIndexSet posWitnessG (0 : ℝ × ℝ) = ∅ := by
    ext n; simp only [mem_activeIndexSet_iff, Set.mem_empty_iff_false, iff_false]
    change (0 : ℝ) + ((n : ℝ) + 1)⁻¹ * 0 - ((n : ℝ) + 1)⁻¹ ≠ 0
    have : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hmin : IsMinOn f (feasibleSet posWitnessG A) (0 : ℝ × ℝ) := fun x hx ↦ by
    change -(0 : ℝ) ≤ -x.1
    have hx_le : x.1 ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / x.1)
      have hn1 : ((n : ℝ) + 1)⁻¹ < x.1 := by
        rw [inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith [(div_lt_iff₀ hpos).1 hn]
      have hgn := (mem_feasibleSet_iff.1 hx).2 n
      simp only [posWitnessG, show x.2 = 0 from (mem_feasibleSet_iff.1 hx).1,
        mul_zero, add_zero] at hgn
      linarith
    linarith
  have hf : HasFDerivAt f f' (0 : ℝ × ℝ) := f'.hasStrictFDerivAt.hasFDerivAt
  exact ⟨posWitnessG, posWitnessG', A, A, f, f', 0, hsa, hunif, hpmfcq, hactive, hmin, hf,
    mordukhovichNormalCone_feasibleSet_eq_frechetNormalCone hsa hunif hpmfcq,
    zero_mem_perturbed_kkt_of_isLocalMinOn_hasFDerivAt hmin.isLocalMinOn hf hsa
      hunif.isUniformlyFDerivAt hpmfcq⟩

private def l2WitnessG (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  x 1 + ((n : ℝ) + 1)⁻¹ * x (n + 2) - ((n : ℝ) + 1)⁻¹

private def l2WitnessG' (n : ℕ) : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 1 +
    ((n : ℝ) + 1)⁻¹ • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (n + 2)

private lemma opNorm_lp_evalCLM_le_one (i : ℕ) : ‖lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    change ‖x i‖ ≤ 1 * ‖x‖; simpa [one_mul] using lp.norm_apply_le_norm (p := 2) (by norm_num) x i

/-- **Infinite-dimensional Hilbert space positive witness on `ℓ²(ℕ, ℝ)`**. -/
theorem exists_posWitness_l2 :
    ∃ (g : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) (g' : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (h : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ)
      (f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) (f' : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (xBar : lp (fun _ : ℕ ↦ ℝ) 2),
      Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) ∧ StandingAssumptionsAt g g' h A xBar ∧
      IsUniformlyStrictFDerivAt g g' xBar ∧ IsPMFCQAt g g' A xBar ∧
      IsMinOn f (feasibleSet g h) xBar ∧ HasFDerivAt f f' xBar ∧
      mordukhovichNormalCone (feasibleSet g h) xBar = frechetNormalCone (feasibleSet g h) xBar ∧
      (0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∈
        ({f'} : Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) +
          (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
          Set.range (adjointCLM A) := by
  have hl2 : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨⟨lp.single 2 0 1, 0, fun h0 ↦ by
    have h1 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) h0; simp at h1⟩⟩
  let A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
  let f' : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := -(lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 1)
  have hfeas : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ feasibleSet l2WitnessG A :=
    mem_feasibleSet_iff.2 ⟨rfl, fun n ↦ by
    change 0 + ((n : ℝ) + 1)⁻¹ * 0 - ((n : ℝ) + 1)⁻¹ ≤ 0
    have : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith⟩
  have hunif : IsUniformlyStrictFDerivAt l2WitnessG l2WitnessG' 0 :=
    isUniformlyStrictFDerivAt_iff.2 fun η hη ↦ ⟨1, zero_lt_one, fun x _ x' _ n ↦ by
      have hd : l2WitnessG n x - l2WitnessG n x' - l2WitnessG' n (x - x') = 0 := by
        change (x 1 + ((n : ℝ) + 1)⁻¹ * x (n + 2) - ((n : ℝ) + 1)⁻¹) -
          (x' 1 + ((n : ℝ) + 1)⁻¹ * x' (n + 2) - ((n : ℝ) + 1)⁻¹) -
          ((x - x') 1 + ((n : ℝ) + 1)⁻¹ * (x - x') (n + 2)) = 0
        simp; ring
      rw [hd, abs_zero]; exact mul_nonneg hη.le (norm_nonneg _)⟩
  have hsa : StandingAssumptionsAt l2WitnessG l2WitnessG' A A 0 :=
    standingAssumptionsAt_iff.2 ⟨hfeas, A.hasStrictFDerivAt,
      hunif.isUniformlyFDerivAt.hasFDerivAt, hasBoundedGradientsAt_iff.2 ⟨2, by norm_num, fun n ↦
        opNorm_add_inv_smul_le_two _ _
          (opNorm_lp_evalCLM_le_one 1) (opNorm_lp_evalCLM_le_one (n + 2)) n⟩⟩
  have hpmfcq : IsPMFCQAt l2WitnessG l2WitnessG' A 0 :=
    isPMFCQAt_iff.2 ⟨fun y ↦ ⟨(lp.single 2 0 y : lp (fun _ : ℕ ↦ ℝ) 2), by
        change (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 y) 0 = y; simp⟩,
      -(lp.single 2 1 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
      by change -(lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ) 0) = 0; simp,
      1, zero_lt_one, 1, zero_lt_one, fun n _ ↦ by
        change -(lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ) 1) +
          ((n : ℝ) + 1)⁻¹ * -(lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ) (n + 2)) ≤ -1
        simp [lp.single_apply]⟩
  have hmin : IsMinOn (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -(x 1)) (feasibleSet l2WitnessG A) 0 := by
    intro x hx; change -((0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ≤ -(x 1)
    have hx1 : x 1 ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨n, hn⟩ := exists_nat_gt ((‖x‖ + 1) / x 1)
      have hn1 : ((n : ℝ) + 1)⁻¹ * ‖x‖ + ((n : ℝ) + 1)⁻¹ < x 1 := by
        have hmul : ((n : ℝ) + 1)⁻¹ * (‖x‖ + 1) < x 1 := by
          rw [inv_mul_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hpos).1 hn]
        linarith
      have hcoord := lp.norm_apply_le_norm (p := 2) (by norm_num) x (n + 2)
      rw [Real.norm_eq_abs] at hcoord
      have hneg_c : -‖x‖ ≤ x (n + 2) := by linarith [neg_abs_le (x (n + 2))]
      have hmul : -((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ ((n : ℝ) + 1)⁻¹ * x (n + 2) := by
        nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity]
      have hgn : l2WitnessG n x ≤ 0 := (mem_feasibleSet_iff.1 hx).2 n
      dsimp [l2WitnessG] at hgn; linarith
    simp [hx1]
  have hf : HasFDerivAt (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -(x 1)) f' 0 :=
    f'.hasStrictFDerivAt.hasFDerivAt
  exact ⟨l2WitnessG, l2WitnessG', A, A, fun x ↦ -(x 1), f', 0, hl2, hsa, hunif, hpmfcq, hmin, hf,
    mordukhovichNormalCone_feasibleSet_eq_frechetNormalCone hsa hunif hpmfcq,
    zero_mem_perturbed_kkt_of_isLocalMinOn_hasFDerivAt hmin.isLocalMinOn hf hsa
      hunif.isUniformlyFDerivAt hpmfcq⟩

private def sharpG1 (n : ℕ) (x : ℝ × ℝ) : ℝ :=
  match n with | 0 => x.1 | k + 1 => ((k : ℝ) + 1) * x.2 - 1

private def sharpG1' (n : ℕ) : StrongDual ℝ (ℝ × ℝ) :=
  match n with
  | 0 => ContinuousLinearMap.fst ℝ ℝ ℝ
  | k + 1 => ((k : ℝ) + 1) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- **Sharpness witness A (necessity of `HasBoundedGradientsAt`)**. -/
theorem exists_sharpness_unboundedGradients :
    ∃ (g : ℕ → (ℝ × ℝ) → ℝ) (g' : ℕ → StrongDual ℝ (ℝ × ℝ))
      (h : (ℝ × ℝ) → PUnit) (A : (ℝ × ℝ) →L[ℝ] PUnit) (xBar : ℝ × ℝ),
      xBar ∈ feasibleSet g h ∧ (∀ t, ContDiff ℝ 1 (g t)) ∧ HasStrictFDerivAt h A xBar ∧
      IsUniformlyStrictFDerivAt g g' xBar ∧ HasPerturbedGradientBoundAt g g' xBar ∧
      (∀ ε > (0 : ℝ), (perturbedActiveIndexSet g xBar ε).Nonempty) ∧ IsPMFCQAt g g' A xBar ∧
      ¬ HasBoundedGradientsAt g' ∧
      frechetNormalCone (feasibleSet g h) xBar ≠
        (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
          Set.range (adjointCLM A) := by
  have hfeas : (0 : ℝ × ℝ) ∈ feasibleSet sharpG1 (0 : (ℝ × ℝ) → PUnit) :=
    mem_feasibleSet_iff.2 ⟨rfl, fun n ↦ by cases n <;> simp [sharpG1]⟩
  refine ⟨sharpG1, sharpG1', 0, 0, 0, hfeas, fun n ↦ by
      cases n with
      | zero => exact contDiff_fst.of_le le_top
      | succ k => exact ((contDiff_const.mul contDiff_snd).sub contDiff_const).of_le le_top,
    hasStrictFDerivAt_const _ _,
    isUniformlyStrictFDerivAt_iff.2 fun η hη ↦ ⟨1, zero_lt_one, fun x _ x' _ n ↦ by
      have hd : sharpG1 n x - sharpG1 n x' - sharpG1' n (x - x') = 0 := by
        cases n <;> simp [sharpG1, sharpG1']; ring
      rw [hd, abs_zero]; exact mul_nonneg hη.le (norm_nonneg _)⟩,
    hasPerturbedGradientBoundAt_iff.2 ⟨1 / 2, by norm_num, 1, zero_lt_one, fun n hn ↦ by
      cases n with
      | zero => exact opNorm_fst_le_one
      | succ k =>
        rw [mem_perturbedActiveIndexSet_iff] at hn; simp [sharpG1] at hn
        linarith [Nat.cast_nonneg (α := ℝ) k]⟩,
    fun ε hε ↦ ⟨0, by simp [sharpG1, hε.le]⟩,
    isPMFCQAt_zero_punit_iff.2 <| isIneqPMFCQAt_iff.2 ⟨(-1, 0), 1 / 2, by norm_num, 1,
      zero_lt_one, fun n hn ↦ by
      cases n with
      | zero => simp [sharpG1']
      | succ k =>
        rw [mem_perturbedActiveIndexSet_iff] at hn; simp [sharpG1] at hn
        linarith [Nat.cast_nonneg (α := ℝ) k]⟩,
    fun hbd ↦ by
      obtain ⟨M, _, hM⟩ := hasBoundedGradientsAt_iff.1 hbd
      obtain ⟨k, hk⟩ := exists_nat_gt M
      have hle := hM (k + 1); have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      have hge : (k : ℝ) + 1 ≤ ‖sharpG1' (k + 1)‖ := by
        simpa [sharpG1', Real.norm_of_nonneg hk1] using
          (sharpG1' (k + 1)).le_opNorm ((0 : ℝ), (1 : ℝ))
      linarith,
    fun heq ↦ ?_⟩
  have hsnd_in : ContinuousLinearMap.snd ℝ ℝ ℝ ∈
      frechetNormalCone (feasibleSet sharpG1 (0 : (ℝ × ℝ) → PUnit)) 0 :=
    mem_frechetNormalCone_iff.2 ⟨hfeas, fun ε hε ↦
      eventually_nhdsWithin_iff.2 (Eventually.of_forall fun y hy ↦ by
        have hy2 : y.2 ≤ 0 := by
          by_contra hpos; push Not at hpos
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / y.2)
          have h1 : 1 < ((k : ℝ) + 1) * y.2 := by linarith [(div_lt_iff₀ hpos).1 hk]
          have hgy := (mem_feasibleSet_iff.1 hy).2 (k + 1); simp [sharpG1] at hgy; linarith
        change y.2 - 0 ≤ ε * ‖y - 0‖; linarith [mul_nonneg hε.le (norm_nonneg (y - 0))])⟩
  rw [heq] at hsnd_in
  rcases hsnd_in with ⟨ξ, hξ, _, ⟨yStar, rfl⟩, hsum⟩
  have hη0 : adjointCLM (0 : (ℝ × ℝ) →L[ℝ] PUnit) yStar = 0 := by ext <;> simp
  change ξ + adjointCLM (0 : (ℝ × ℝ) →L[ℝ] PUnit) yStar = ContinuousLinearMap.snd ℝ ℝ ℝ at hsum
  rw [hη0, add_zero] at hsum
  have hnonpos : ∀ t ∈ perturbedActiveIndexSet sharpG1 (0 : ℝ × ℝ) (1 / 2),
      sharpG1' t (0, 1) ≤ 0 := fun n hn ↦ by
    cases n with
    | zero => simp [sharpG1']
    | succ k =>
      rw [mem_perturbedActiveIndexSet_iff] at hn; simp [sharpG1] at hn
      linarith [Nat.cast_nonneg (α := ℝ) k]
  have hle := apply_nonpos_of_mem_weakStarClosure_indexedConicHull hnonpos ξ
    (ineqPerturbedGradientCone_def sharpG1 sharpG1' 0 (1 / 2) ▸
      mem_iInter.1 hξ ⟨1 / 2, by norm_num⟩)
  have hsnd_val := congrArg (fun f : StrongDual ℝ (ℝ × ℝ) ↦ f (0, 1)) hsum
  simp at hsnd_val; linarith

private def sharpG2 (t : Set.Ioo (0 : ℝ) 1) (x : ℝ × ℝ) : ℝ := x.1 + (t.1)⁻¹ * x.2 ^ 3

private def sharpG2' (_ : Set.Ioo (0 : ℝ) 1) : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.fst ℝ ℝ ℝ

private lemma indexedConicHull_const_eq_unit {α E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : E) (a : α) :
    indexedConicHull (fun _ : α ↦ p) Set.univ = indexedConicHull (fun _ : Unit ↦ p) Set.univ := by
  classical
  ext w; simp only [mem_indexedConicHull_iff, Set.subset_univ, true_and]
  refine ⟨fun ⟨μ, hμ, hsum⟩ ↦ ⟨Finsupp.single () (μ.sum fun _ c ↦ c), fun x ↦ by
      rw [Finsupp.single_apply]; split_ifs
      · exact Finsupp.sum_nonneg fun t _ ↦ hμ t
      · exact le_rfl,
      by rw [finsuppCombo_single, ← hsum, finsuppCombo_def, Finsupp.sum, Finsupp.sum,
        Finset.sum_smul]⟩,
    fun ⟨μ, hμ, hsum⟩ ↦ ⟨Finsupp.single a (μ ()), fun x ↦ by
      rw [Finsupp.single_apply]; split_ifs
      · exact hμ ()
      · exact le_rfl,
      by
        rw [finsuppCombo_single, ← hsum, finsuppCombo_def, Finsupp.sum,
          Finset.sum_eq_single () (fun u _ hu ↦ absurd (Subsingleton.elim u ()) hu)
            (fun h ↦ by simp [Finsupp.notMem_support_iff.1 h])]⟩⟩

/-- **Sharpness witness B (necessity of `IsUniformlyFDerivAt`)**. -/
theorem exists_sharpness_notUniformlyFDeriv :
    ∃ (g : Set.Ioo (0 : ℝ) 1 → (ℝ × ℝ) → ℝ) (g' : Set.Ioo (0 : ℝ) 1 → StrongDual ℝ (ℝ × ℝ))
      (h : (ℝ × ℝ) → PUnit) (A : (ℝ × ℝ) →L[ℝ] PUnit) (f : (ℝ × ℝ) → ℝ)
      (f' : StrongDual ℝ (ℝ × ℝ)) (xBar : ℝ × ℝ),
      StandingAssumptionsAt g g' h A xBar ∧ (∀ t, ContDiff ℝ 1 (g t)) ∧
      IsPMFCQAt g g' A xBar ∧ IsNFMCQAt g g' xBar ∧ ¬ IsUniformlyFDerivAt g g' xBar ∧
      frechetNormalCone (feasibleSet g h) xBar ≠
        (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone g g' xBar ε.1) +
          Set.range (adjointCLM A) ∧
      IsMinOn f (feasibleSet g h) xBar ∧ HasFDerivAt f f' xBar ∧
      ¬ SatisfiesKKTAt f' g g' A xBar := by
  let f : (ℝ × ℝ) → ℝ := fun x ↦ -x.2
  let f' : StrongDual ℝ (ℝ × ℝ) := -(ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hfeas : (0 : ℝ × ℝ) ∈ feasibleSet sharpG2 (0 : (ℝ × ℝ) → PUnit) :=
    mem_feasibleSet_iff.2 ⟨rfl, fun t ↦ by simp [sharpG2]⟩
  have hderiv : ∀ t : Set.Ioo (0 : ℝ) 1, HasFDerivAt (sharpG2 t) (sharpG2' t) 0 := fun t ↦ by
    refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
    have ht0 : 0 < t.1 := t.2.1
    set δ : ℝ := min 1 (c * t.1)
    have hδ : 0 < δ := lt_min zero_lt_one (mul_pos hc ht0)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with x hx
    have hx_norm : ‖x‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hx2_le : |x.2| ≤ ‖x‖ := (Real.norm_eq_abs x.2).symm ▸ norm_snd_le x
    have hx2_one : |x.2| ≤ 1 := hx2_le.trans (hx_norm.le.trans (min_le_left _ _))
    have hx2_ct : |x.2| ≤ c * t.1 := hx2_le.trans (hx_norm.le.trans (min_le_right _ _))
    have hdiff : sharpG2 t x - sharpG2 t 0 - sharpG2' t (x - 0) = t.1⁻¹ * x.2 ^ 3 := by
      simp [sharpG2, sharpG2']
    rw [hdiff, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ht0), abs_pow]
    have hpow3 : |x.2| ^ 3 ≤ (c * t.1) * ‖x‖ := calc
      |x.2| ^ 3 = (|x.2| * |x.2|) * |x.2| := by ring
      _ ≤ (c * t.1 * 1) * ‖x‖ := mul_le_mul
          (mul_le_mul hx2_ct hx2_one (abs_nonneg _) (mul_pos hc ht0).le)
          hx2_le (abs_nonneg _) (by positivity)
      _ = (c * t.1) * ‖x‖ := by ring
    calc t.1⁻¹ * |x.2| ^ 3 ≤ t.1⁻¹ * ((c * t.1) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hpow3 (inv_pos.2 ht0).le
      _ = c * ‖x‖ := by field_simp [ht0.ne']
  have hsa : StandingAssumptionsAt sharpG2 sharpG2' (0 : (ℝ × ℝ) → PUnit) 0 0 :=
    standingAssumptionsAt_iff.2 ⟨hfeas, hasStrictFDerivAt_const _ _, hderiv,
      hasBoundedGradientsAt_iff.2 ⟨1, zero_lt_one, fun _ ↦ opNorm_fst_le_one⟩⟩
  have hnfmcq : IsNFMCQAt sharpG2 sharpG2' (0 : ℝ × ℝ) := by
    rw [isNFMCQAt_iff_isClosed_valPair]
    have hfun : (fun t : Set.Ioo (0 : ℝ) 1 ↦ (sharpG2' t, sharpG2 t 0)) =
        fun _ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ, (0 : ℝ)) :=
      funext fun t ↦ Prod.ext (ContinuousLinearMap.ext fun _ ↦ rfl) (by simp [sharpG2])
    rw [hfun, indexedConicHull_const_eq_unit (ContinuousLinearMap.fst ℝ ℝ ℝ, (0 : ℝ))
      (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Ioo (0 : ℝ) 1)]
    exact isClosed_preimage_prod_indexedConicHull_of_finite Set.finite_univ
  have hnot_unif : ¬ IsUniformlyFDerivAt sharpG2 sharpG2' 0 := fun hunif ↦ by
    obtain ⟨δ, hδ, hball⟩ := isUniformlyFDerivAt_iff.1 hunif 1 zero_lt_one
    set r : ℝ := min (δ / 2) 1
    have hr : 0 < r := lt_min (half_pos hδ) zero_lt_one
    have hr0 : 0 ≤ r := le_of_lt hr
    have hy_ball : ((0 : ℝ), r) ∈ Metric.ball (0 : ℝ × ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      simp only [norm_zero, Real.norm_of_nonneg hr0, max_eq_right hr0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    set t : ℝ := min (1 / 2) (r ^ 2 / 2)
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0, (min_le_left _ _).trans_lt (by norm_num)⟩
    have h1 := hball ((0 : ℝ), r) hy_ball ⟨t, ht_mem⟩
    have hdiff : sharpG2 ⟨t, ht_mem⟩ (0, r) - sharpG2 ⟨t, ht_mem⟩ 0 -
        sharpG2' ⟨t, ht_mem⟩ ((0, r) - 0) = t⁻¹ * r ^ 3 := by simp [sharpG2, sharpG2']
    have hnorm : ‖((0 : ℝ), r) - 0‖ = r := by
      rw [sub_zero, Prod.norm_def, norm_zero, Real.norm_of_nonneg hr0, max_eq_right hr0]
    rw [hdiff, hnorm, abs_of_nonneg (mul_nonneg (inv_nonneg.2 (le_of_lt ht0)) (pow_nonneg hr0 3)),
      one_mul] at h1
    have h2 : 2 * r ≤ t⁻¹ * r ^ 3 := calc
      2 * r = (r ^ 2 / 2)⁻¹ * r ^ 3 := by field_simp
      _ ≤ t⁻¹ * r ^ 3 := mul_le_mul_of_nonneg_right (inv_anti₀ ht0 (min_le_right _ _))
        (pow_nonneg hr0 3)
    linarith
  have hy2_nonpos : ∀ y ∈ feasibleSet sharpG2 (0 : (ℝ × ℝ) → PUnit), y.2 ≤ 0 := fun y hy ↦ by
    by_contra hpos; push Not at hpos
    set M : ℝ := |y.1| + 1; set t : ℝ := min (1 / 2) (y.2 ^ 3 / (2 * M))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (pow_pos hpos 3) (by positivity))
    have hgt := (mem_feasibleSet_iff.1 hy).2 ⟨t, ht0, (min_le_left _ _).trans_lt (by norm_num)⟩
    have hge : 2 * M ≤ t⁻¹ * y.2 ^ 3 := calc
      2 * M = (y.2 ^ 3 / (2 * M))⁻¹ * y.2 ^ 3 := by field_simp
      _ ≤ t⁻¹ * y.2 ^ 3 := mul_le_mul_of_nonneg_right (inv_anti₀ ht0 (min_le_right _ _))
        (pow_pos hpos 3).le
    have hy1 : -|y.1| ≤ y.1 := neg_abs_le y.1
    dsimp [sharpG2] at hgt; linarith [show (0 : ℝ) < |y.1| + 2 by positivity]
  have hsnd_mem : ContinuousLinearMap.snd ℝ ℝ ℝ ∈
      frechetNormalCone (feasibleSet sharpG2 (0 : (ℝ × ℝ) → PUnit)) 0 :=
    mem_frechetNormalCone_iff.2 ⟨hfeas, fun ε hε ↦ eventually_nhdsWithin_iff.2
      (Eventually.of_forall fun y hy ↦ by
        change y.2 - 0 ≤ ε * ‖y - 0‖
        linarith [hy2_nonpos y hy, mul_nonneg hε.le (norm_nonneg (y - 0))])⟩
  have hsnd_notMem : ContinuousLinearMap.snd ℝ ℝ ℝ ∉
      (⋂ ε : {ε : ℝ // 0 < ε}, ineqPerturbedGradientCone sharpG2 sharpG2' 0 ε.1) +
        Set.range (adjointCLM (0 : (ℝ × ℝ) →L[ℝ] PUnit)) := by
    rintro ⟨ξ, hξ, _, ⟨yStar, rfl⟩, hsum⟩
    have hη0 : adjointCLM (0 : (ℝ × ℝ) →L[ℝ] PUnit) yStar = 0 := by ext <;> simp
    change ξ + adjointCLM (0 : (ℝ × ℝ) →L[ℝ] PUnit) yStar = ContinuousLinearMap.snd ℝ ℝ ℝ at hsum
    rw [hη0, add_zero] at hsum
    have hle := apply_nonpos_of_mem_weakStarClosure_indexedConicHull (d := ((0 : ℝ), (1 : ℝ)))
      (fun _ _ ↦ by simp [sharpG2']) ξ
      (ineqPerturbedGradientCone_def sharpG2 sharpG2' 0 1 ▸ mem_iInter.1 hξ ⟨1, zero_lt_one⟩)
    have hsnd_val := congrArg (fun f : StrongDual ℝ (ℝ × ℝ) ↦ f (0, 1)) hsum
    simp at hsnd_val; linarith
  have hnot_kkt : ¬ SatisfiesKKTAt f' sharpG2 sharpG2' (0 : (ℝ × ℝ) →L[ℝ] PUnit) 0 := by
    intro hkkt; rw [satisfiesKKTAt_iff_zero_mem] at hkkt
    rcases hkkt with ⟨w, ⟨f₀, hf₀, ξ, hξ, hw⟩, _, ⟨yStar, rfl⟩, hsum⟩
    rw [Set.mem_singleton_iff] at hf₀; subst hf₀
    have hη0 : adjointCLM (0 : (ℝ × ℝ) →L[ℝ] PUnit) yStar = 0 := by ext <;> simp
    change f' + ξ = w at hw; change w + adjointCLM (0 : (ℝ × ℝ) →L[ℝ] PUnit) yStar = 0 at hsum
    rw [hη0, add_zero] at hsum
    have hsnd : ContinuousLinearMap.snd ℝ ℝ ℝ = ξ := by
      simpa [f'] using (eq_neg_of_add_eq_zero_right (hw.trans hsum)).symm
    refine hsnd_notMem ⟨ξ, ineqUnperturbedGradientCone_subset_iInter sharpG2 sharpG2' 0 hξ, 0,
      ⟨0, map_zero _⟩, ?_⟩
    change ξ + 0 = ContinuousLinearMap.snd ℝ ℝ ℝ; rw [add_zero]; exact hsnd.symm
  exact ⟨sharpG2, sharpG2', 0, 0, f, f', 0, hsa,
    fun _ ↦ (contDiff_fst.add (contDiff_const.mul (contDiff_snd.pow 3))).of_le le_top,
    isPMFCQAt_zero_punit_iff.2 <| isIneqPMFCQAt_iff.2 ⟨(-1, 0), 1, zero_lt_one, 1, zero_lt_one,
      fun _ _ ↦ by simp [sharpG2']⟩,
    hnfmcq, hnot_unif, fun heq ↦ hsnd_notMem (heq ▸ hsnd_mem),
    fun y hy ↦ by change -(0 : ℝ) ≤ -y.2; linarith [hy2_nonpos y hy],
    f'.hasStrictFDerivAt.hasFDerivAt, hnot_kkt⟩

end Witnesses

end PaperLib.Optimization.InfiniteProgram

end
