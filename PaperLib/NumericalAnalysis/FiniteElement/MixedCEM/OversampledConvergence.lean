/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.MixedCEM.OversamplingDecay
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Oversampled Mixed CEM Inf-Sup Stability, Well-Posedness, and Contrast-Free Convergence

Establishes the discrete inf-sup stability, saddle-point well-posedness, and contrast-free a priori
Darcy velocity convergence rate $O(H \Lambda^{-1/2})$ for the $\ell$-layer oversampled mixed CEM
method whenever $\ell \ge \ell_0(\kappa_{\max}/\kappa_{\min}, \Lambda, G)$, together with
full-oversampling exactness ($\ell \ge \max(N_{c,1}, N_{c,2})$) and a $\ell = 0$ no-oversampling
counterexample witnessing inf-sup collapse against coarse zero-mean pressures. All declarations are
proved under standard Lean axioms.

## Main declarations

* `FiniteElement.MixedCEM.κInvL2Norm`,
  `FiniteElement.MixedCEM.κInvL2Norm_le_inv_sqrt_mul_l2`,
  `FiniteElement.MixedCEM.l2PressureNormOn_le_sqrt_mul_κInvL2Norm`:
  weighted $L^2$ source norm $\|\kappa^{-1/2} F\|_{L^2(\Omega)}$ and two-sided $L^2(\Omega)$ bounds.
* `FiniteElement.MixedCEM.oversamplingAuxScale`,
  `FiniteElement.MixedCEM.oversamplingInfSupScale`,
  `FiniteElement.MixedCEM.oversamplingLocScale`,
  `FiniteElement.MixedCEM.exists_oversamplingLevel`:
  explicit stability constants and existence of the oversampling threshold $\ell_0 \ge 1$.
* `FiniteElement.MixedCEM.exists_unique_oversampledCemGalerkinSol`,
  `FiniteElement.MixedCEM.darcyNormOn_sub_oversampledCem_le`,
  `FiniteElement.MixedCEM.darcyNormOn_sub_oversampledCem_le_l2`:
  oversampled mixed CEM Galerkin well-posedness and contrast-free velocity convergence.
* `FiniteElement.MixedCEM.oversampledCemGalerkinSol_eq_global_of_full`,
  `FiniteElement.MixedCEM.oversampledCem_zero_annihilates_coarse_zeroMean`:
  full-oversampling coincidence with global CEM and $\ell = 0$ coarse inf-sup sharpness.
-/

public section

noncomputable section

namespace FiniteElement.MixedCEM

/-! ### 1. Weighted Source Norm and Oversampling Stability Scales -/

/-- Weighted $L^2$-norm $\|\kappa^{-1/2} F\|_{L^2(\Omega)}$. -/
def κInvL2Norm (G : NestedGrid2D) (κ F : P0Space G.fineN1 G.fineN2) : ℝ :=
  Real.sqrt (∑ c ∈ G.fullCells, G.cellArea c.1 c.2 * (κ c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2)

lemma κInvL2Norm_def (G : NestedGrid2D) (κ F : P0Space G.fineN1 G.fineN2) :
    κInvL2Norm G κ F =
      Real.sqrt (∑ c ∈ G.fullCells, G.cellArea c.1 c.2 * (κ c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2) := by
  rfl

lemma κInvL2Norm_nonneg (G : NestedGrid2D) (κ F : P0Space G.fineN1 G.fineN2) :
    0 ≤ κInvL2Norm G κ F := Real.sqrt_nonneg _

lemma sq_κInvL2Norm (G : NestedGrid2D) {κ : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 ≤ κ i j) (F : P0Space G.fineN1 G.fineN2) :
    κInvL2Norm G κ F ^ 2 =
      ∑ c ∈ G.fullCells, G.cellArea c.1 c.2 * (κ c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2 := by
  rw [κInvL2Norm_def, Real.sq_sqrt]
  exact Finset.sum_nonneg fun c _ ↦
    mul_nonneg (mul_nonneg (G.cellArea_pos c.1 c.2).le (inv_nonneg.2 (hκ c.1 c.2))) (sq_nonneg _)

@[simp] lemma κInvL2Norm_zero (G : NestedGrid2D) (κ : P0Space G.fineN1 G.fineN2) :
    κInvL2Norm G κ 0 = 0 := by
  simp [κInvL2Norm_def]

@[simp] lemma κInvL2Norm_neg (G : NestedGrid2D) (κ F : P0Space G.fineN1 G.fineN2) :
    κInvL2Norm G κ (-F) = κInvL2Norm G κ F := by
  simp [κInvL2Norm_def]

/-- When `0 < κmin ≤ κ`,
`κInvL2Norm G κ F ≤ (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells F`. -/
theorem κInvL2Norm_le_inv_sqrt_mul_l2 {G : NestedGrid2D} {κ : P0Space G.fineN1 G.fineN2}
    {κmin : ℝ} (hκmin_pos : 0 < κmin) (hκmin : ∀ p ∈ G.fullCells, κmin ≤ κ p.1 p.2)
    (F : P0Space G.fineN1 G.fineN2) :
    κInvL2Norm G κ F ≤ (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells F := by
  rw [κInvL2Norm_def, l2PressureNormOn_def, ← Real.sqrt_inv,
    ← Real.sqrt_mul (inv_nonneg.2 hκmin_pos.le), l2PressureFormOn_def, Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun c hc ↦ ?_)
  have h := inv_anti₀ hκmin_pos (hκmin c hc)
  nlinarith [mul_nonneg (G.cellArea_pos c.1 c.2).le (sq_nonneg (F c.1 c.2))]

/-- When `0 < κ ≤ κmax`,
`l2PressureNormOn G G.fullCells F ≤ Real.sqrt κmax * κInvL2Norm G κ F`. -/
theorem l2PressureNormOn_le_sqrt_mul_κInvL2Norm {G : NestedGrid2D} {κ : P0Space G.fineN1 G.fineN2}
    {κmax : ℝ} (hκ : ∀ p ∈ G.fullCells, 0 < κ p.1 p.2)
    (hκmax : ∀ p ∈ G.fullCells, κ p.1 p.2 ≤ κmax) (hκmax0 : 0 ≤ κmax)
    (F : P0Space G.fineN1 G.fineN2) :
    l2PressureNormOn G G.fullCells F ≤ Real.sqrt κmax * κInvL2Norm G κ F := by
  rw [l2PressureNormOn_def, κInvL2Norm_def, ← Real.sqrt_mul hκmax0, l2PressureFormOn_def,
    Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun c hc ↦ ?_)
  have hkc : κ c.1 c.2 ≠ 0 := (hκ c hc).ne'
  have h1 : (F c.1 c.2) ^ 2 = κ c.1 c.2 * ((κ c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2) := by
    field_simp
  have ha : 0 ≤ G.cellArea c.1 c.2 * ((κ c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2) :=
    mul_nonneg (G.cellArea_pos c.1 c.2).le
      (mul_nonneg (inv_nonneg.2 (hκ c hc).le) (sq_nonneg _))
  calc G.cellArea c.1 c.2 * F c.1 c.2 * F c.1 c.2
    _ = κ c.1 c.2 * (G.cellArea c.1 c.2 * ((κ c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2)) := by
        field_simp
    _ ≤ κmax * (G.cellArea c.1 c.2 * ((κ c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2)) :=
        mul_le_mul_of_nonneg_right (hκmax c hc) ha
    _ = κmax * (G.cellArea c.1 c.2 * (κ c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2) := by ring

private lemma l2PressureNormOn_mixedDarcyPress_full_le_vel {G : NestedGrid2D}
    {κ : P0Space G.fineN1 G.fineN2} {κmin : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ G.fullCells, κmin ≤ κ p.1 p.2) (F : P0Space G.fineN1 G.fineN2) :
    l2PressureNormOn G G.fullCells (mixedDarcyPress G G.fullRect κ F) ≤
      max G.length1 G.length2 / Real.sqrt κmin *
        darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F) := by
  have hκ : ∀ i j, 0 < κ i j := fun i j ↦ hκmin_pos.trans_le (hκmin (i, j) (by simp))
  let u := mixedDarcyVel G G.fullRect κ F
  let p := mixedDarcyPress G G.fullRect κ F
  have hp : p ∈ zeroMeanSubmodule G G.fullRect := mixedDarcyPress_mem_zeroMean G G.fullRect κ F
  let vp := rightInverseOp G G.fullRect p
  have hvp : vp ∈ patchBubbleSubmodule G G.fullRect := rightInverseOp_mem_patchBubble G G.fullRect p
  have hsq : l2PressureNormOn G G.fullCells p ^ 2 ≤
      (max G.length1 G.length2 / Real.sqrt κmin * darcyNormOn G G.fullCells κ u) *
        l2PressureNormOn G G.fullCells p := by
    have heq1 := darcyFormOn_mixedDarcyVel_eq hκ F hvp
    have hb : l2PressureNormOn G G.fullCells p ^ 2 = darcyFormOn G G.fullCells κ u vp := by
      rw [sq_l2PressureNormOn, ← G.fullRect_cells,
        ← bFormOn_rightInverseOp_of_zeroMean (mem_zeroMeanSubmodule_iff.1 hp).2 p]
      linarith
    have hcs := (le_abs_self _).trans (abs_darcyFormOn_le_mul_darcyNormOn G G.fullCells hκ u vp)
    have hvp_le := darcyNormOn_rightInverseOp_fullRect_le G hκmin_pos hκmin p
    calc l2PressureNormOn G G.fullCells p ^ 2
      _ = darcyFormOn G G.fullCells κ u vp := hb
      _ ≤ darcyNormOn G G.fullCells κ u * darcyNormOn G G.fullCells κ vp := hcs
      _ ≤ darcyNormOn G G.fullCells κ u *
            (max G.length1 G.length2 / Real.sqrt κmin * l2PressureNormOn G G.fullCells p) :=
          mul_le_mul_of_nonneg_left hvp_le (darcyNormOn_nonneg G G.fullCells κ u)
      _ = (max G.length1 G.length2 / Real.sqrt κmin * darcyNormOn G G.fullCells κ u) *
            l2PressureNormOn G G.fullCells p := by ring
  by_cases hp0 : l2PressureNormOn G G.fullCells p = 0
  · rw [hp0]
    exact mul_nonneg (div_nonneg (le_trans G.length1_pos.le (le_max_left _ _))
      (Real.sqrt_nonneg _)) (darcyNormOn_nonneg _ _ _ _)
  · have hp_pos : 0 < l2PressureNormOn G G.fullCells p :=
      lt_of_le_of_ne (l2PressureNormOn_nonneg _ _ _) (Ne.symm hp0)
    nlinarith

private lemma abs_bFormOn_le_graphNormOn_mul_sNormOn {G : NestedGrid2D}
    {κ w : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    (e : RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    |bFormOn G G.fullCells e q| ≤
      graphNormOn G G.fullCells κ w e * sNormOn G w G.fullCells q := by
  let a : Fin G.fineN1 × Fin G.fineN2 → ℝ := fun c ↦
    Real.sqrt (G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹) * RT0Space.divOp G e c.1 c.2
  let b : Fin G.fineN1 × Fin G.fineN2 → ℝ := fun c ↦
    Real.sqrt (G.cellArea c.1 c.2 * w c.1 c.2) * q c.1 c.2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq G.fullCells a b
  have hsum_eq : bFormOn G G.fullCells e q = ∑ c ∈ G.fullCells, a c * b c := by
    rw [bFormOn_def]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    have ha : 0 ≤ G.cellArea c.1 c.2 := (G.cellArea_pos c.1 c.2).le
    have hwc : w c.1 c.2 ≠ 0 := (hw c.1 c.2).ne'
    have hsq : Real.sqrt (G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹) *
        Real.sqrt (G.cellArea c.1 c.2 * w c.1 c.2) = G.cellArea c.1 c.2 := by
      rw [← Real.sqrt_mul (mul_nonneg ha (inv_nonneg.2 (hw c.1 c.2).le)),
        show G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (G.cellArea c.1 c.2 * w c.1 c.2) =
          (G.cellArea c.1 c.2) ^ 2 by field_simp, Real.sqrt_sq ha]
    calc G.cellArea c.1 c.2 * RT0Space.divOp G e c.1 c.2 * q c.1 c.2
      _ = (Real.sqrt (G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹) *
            Real.sqrt (G.cellArea c.1 c.2 * w c.1 c.2)) *
          RT0Space.divOp G e c.1 c.2 * q c.1 c.2 := by rw [hsq]
      _ = a c * b c := by dsimp [a, b]; ring
  have ha_sq : ∑ c ∈ G.fullCells, a c ^ 2 ≤ graphNormSqOn G G.fullCells κ w e := by
    have h1 : ∑ c ∈ G.fullCells, a c ^ 2 = ∑ c ∈ G.fullCells,
        G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (RT0Space.divOp G e c.1 c.2) ^ 2 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp [a]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (G.cellArea_pos c.1 c.2).le
        (inv_nonneg.2 (hw c.1 c.2).le))]
    have hd := darcyFormOn_self_nonneg G G.fullCells hκ e
    rw [← darcyNormSqOn_eq] at hd
    rw [h1, graphNormSqOn_def]; linarith
  have hb_sq : ∑ c ∈ G.fullCells, b c ^ 2 = sFormOn G w G.fullCells q q := by
    rw [sFormOn_def]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp [b]; rw [mul_pow, Real.sq_sqrt (mul_nonneg (G.cellArea_pos c.1 c.2).le
      (hw c.1 c.2).le)]
    ring
  have hprod : (bFormOn G G.fullCells e q) ^ 2 ≤
      graphNormSqOn G G.fullCells κ w e * sFormOn G w G.fullCells q q := by
    rw [hsum_eq]
    exact hcs.trans (mul_le_mul ha_sq hb_sq.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (graphNormSqOn_nonneg G G.fullCells hκ (fun i j ↦ (hw i j).le) e))
  have hr := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (graphNormSqOn_nonneg G G.fullCells hκ
    (fun i j ↦ (hw i j).le) e), ← graphNormOn_def, ← sNormOn_def] at hr
  exact hr

private lemma sNormOn_auxWeight_le {G : NestedGrid2D} {κ : P0Space G.fineN1 G.fineN2}
    {κmax : ℝ} (hκ : ∀ i j, 0 ≤ κ i j) (hκmax : ∀ p ∈ G.fullCells, κ p.1 p.2 ≤ κmax)
    (hκmax0 : 0 ≤ κmax) (q : P0Space G.fineN1 G.fineN2) :
    sNormOn G (auxWeight G κ) G.fullCells q ≤
      (2 * Real.sqrt κmax / G.coarseMinWidth) * l2PressureNormOn G G.fullCells q := by
  have hc : 0 ≤ 2 * Real.sqrt κmax / G.coarseMinWidth :=
    div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) G.coarseMinWidth_pos.le
  rw [sNormOn_def, l2PressureNormOn_def, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg _),
    sFormOn_def, l2PressureFormOn_def, Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun c hc_mem ↦ ?_)
  have hw1 := auxWeight_le_four_div_coarseMinWidth_sq_mul G (hκ c.1 c.2)
  have hw2 :
      4 / G.coarseMinWidth ^ 2 * κ c.1 c.2 ≤ (2 * Real.sqrt κmax / G.coarseMinWidth) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hκmax0]
    have hcm : (0 : ℝ) < G.coarseMinWidth ^ 2 := pow_pos G.coarseMinWidth_pos 2
    rw [show (2 ^ 2 * κmax) / G.coarseMinWidth ^ 2 = (4 / G.coarseMinWidth ^ 2) * κmax by ring]
    exact mul_le_mul_of_nonneg_left (hκmax c hc_mem) (div_nonneg (by norm_num) hcm.le)
  have ha : 0 ≤ G.cellArea c.1 c.2 * q c.1 c.2 * q c.1 c.2 := by
    rw [mul_assoc, ← sq]; exact mul_nonneg (G.cellArea_pos c.1 c.2).le (sq_nonneg _)
  calc G.cellArea c.1 c.2 * auxWeight G κ c.1 c.2 * q c.1 c.2 * q c.1 c.2
    _ = auxWeight G κ c.1 c.2 * (G.cellArea c.1 c.2 * q c.1 c.2 * q c.1 c.2) := by ring
    _ ≤ (2 * Real.sqrt κmax / G.coarseMinWidth) ^ 2 *
          (G.cellArea c.1 c.2 * q c.1 c.2 * q c.1 c.2) :=
        mul_le_mul_of_nonneg_right (hw1.trans hw2) ha
    _ = (2 * Real.sqrt κmax / G.coarseMinWidth) ^ 2 *
          (G.cellArea c.1 c.2 * q c.1 c.2 * q c.1 c.2) := rfl

/-- Auxiliary CEM basis coefficient stability constant relative to `κInvL2Norm`. -/
def oversamplingAuxScale (G : NestedGrid2D) (κmin κmax Λ : ℝ) : ℝ :=
  G.coarseMeshSize / Real.sqrt 2 +
    (2 * Real.sqrt κmax / G.coarseMinWidth) * (max G.length1 G.length2 / Real.sqrt κmin) *
      (max G.length1 G.length2 * Real.sqrt κmax / Real.sqrt κmin +
        G.coarseMeshSize / Real.sqrt (2 * Λ))

lemma oversamplingAuxScale_def (G : NestedGrid2D) (κmin κmax Λ : ℝ) :
    oversamplingAuxScale G κmin κmax Λ =
      G.coarseMeshSize / Real.sqrt 2 +
        (2 * Real.sqrt κmax / G.coarseMinWidth) * (max G.length1 G.length2 / Real.sqrt κmin) *
          (max G.length1 G.length2 * Real.sqrt κmax / Real.sqrt κmin +
            G.coarseMeshSize / Real.sqrt (2 * Λ)) := by rfl

/-- Inf-sup velocity stability scale `‖v_q‖_{a} / ‖q‖_{L^2}` on `oversampledCemSubmodule`. -/
def oversamplingInfSupScale (G : NestedGrid2D) (κmin κmax Λ : ℝ) : ℝ :=
  max G.length1 G.length2 / Real.sqrt κmin +
    G.coarseMeshSize / Real.sqrt (2 * Λ * κmin) +
    G.coarseMinWidth / (4 * Real.sqrt κmax)

lemma oversamplingInfSupScale_def (G : NestedGrid2D) (κmin κmax Λ : ℝ) :
    oversamplingInfSupScale G κmin κmax Λ =
      max G.length1 G.length2 / Real.sqrt κmin +
        G.coarseMeshSize / Real.sqrt (2 * Λ * κmin) +
        G.coarseMinWidth / (4 * Real.sqrt κmax) := by rfl

/-- Total localization scale mapping `oversamplingDecayFactor` to `‖u_glo - u_ms‖_a`. -/
def oversamplingLocScale (G : NestedGrid2D) (κmin κmax Λ : ℝ) : ℝ :=
  (1 + 4 * oversamplingInfSupScale G κmin κmax Λ * Real.sqrt κmax / G.coarseMinWidth) *
    oversamplingAuxScale G κmin κmax Λ

lemma oversamplingLocScale_def (G : NestedGrid2D) (κmin κmax Λ : ℝ) :
    oversamplingLocScale G κmin κmax Λ =
      (1 + 4 * oversamplingInfSupScale G κmin κmax Λ * Real.sqrt κmax / G.coarseMinWidth) *
        oversamplingAuxScale G κmin κmax Λ := by rfl

private lemma oversamplingAuxScale_pos (G : NestedGrid2D) {κmin κmax Λ : ℝ}
    (hκmin : 0 < κmin) (hκmax : 0 < κmax) (hΛ : 0 < Λ) :
    0 < oversamplingAuxScale G κmin κmax Λ := by
  rw [oversamplingAuxScale_def]
  have h1 := G.coarseMeshSize_pos
  have h2 := G.coarseMinWidth_pos
  have h3 : 0 < max G.length1 G.length2 := lt_of_lt_of_le G.length1_pos (le_max_left _ _)
  have h4 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have h5 : 0 < Real.sqrt κmin := Real.sqrt_pos.2 hκmin
  have h6 : 0 < Real.sqrt κmax := Real.sqrt_pos.2 hκmax
  have h7 : 0 < Real.sqrt (2 * Λ) := Real.sqrt_pos.2 (mul_pos zero_lt_two hΛ)
  positivity

private lemma oversamplingInfSupScale_pos (G : NestedGrid2D) {κmin κmax Λ : ℝ}
    (hκmin : 0 < κmin) (hκmax : 0 < κmax) (hΛ : 0 < Λ) :
    0 < oversamplingInfSupScale G κmin κmax Λ := by
  rw [oversamplingInfSupScale_def]
  have h1 : 0 < max G.length1 G.length2 := lt_of_lt_of_le G.length1_pos (le_max_left _ _)
  have h2 := G.coarseMeshSize_pos
  have h3 := G.coarseMinWidth_pos
  have h4 : 0 < Real.sqrt κmin := Real.sqrt_pos.2 hκmin
  have h5 : 0 < Real.sqrt κmax := Real.sqrt_pos.2 hκmax
  have h6 : 0 < Real.sqrt (2 * Λ * κmin) :=
    Real.sqrt_pos.2 (mul_pos (mul_pos zero_lt_two hΛ) hκmin)
  positivity

private lemma oversamplingLocScale_pos (G : NestedGrid2D) {κmin κmax Λ : ℝ}
    (hκmin : 0 < κmin) (hκmax : 0 < κmax) (hΛ : 0 < Λ) :
    0 < oversamplingLocScale G κmin κmax Λ := by
  rw [oversamplingLocScale_def]
  have haux := oversamplingAuxScale_pos G hκmin hκmax hΛ
  have hinf := oversamplingInfSupScale_pos G hκmin hκmax hΛ
  have hcm := G.coarseMinWidth_pos
  have hs := Real.sqrt_pos.2 hκmax
  have h1 :
      0 < 1 + 4 * oversamplingInfSupScale G κmin κmax Λ * Real.sqrt κmax / G.coarseMinWidth := by
    positivity
  exact mul_pos h1 haux

/-! ### 2. Oversampled Inf-Sup Stability and Saddle-Point Well-Posedness -/

private lemma globalCem_pCem_bounds {G : NestedGrid2D} {κ : P0Space G.fineN1 G.fineN2}
    {κmin κmax : ℝ} (hκmin_pos : 0 < κmin) (hκmin : ∀ p ∈ G.fullCells, κmin ≤ κ p.1 p.2)
    (hκmax_pos : 0 < κmax) (hκmax : ∀ p ∈ G.fullCells, κ p.1 p.2 ≤ κmax)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (F : P0Space G.fineN1 G.fineN2) :
    let w := auxWeight G κ
    let Λ := spectralGap G κ w Jcount
    let F' := sProjSource G κ w Jcount F
    let pCem := sProj G κ w Jcount (fun r s ↦ (w r s)⁻¹ * F r s) +
      sProj G κ w Jcount (mixedDarcyPress G G.fullRect κ F')
    pCem ∈ auxPressureSubmodule G κ w Jcount ∧
      (rectIntegral G G.fullRect F = 0 →
        globalCemBasisVel G κ w Jcount pCem = mixedDarcyVel G G.fullRect κ F') ∧
      darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F') ≤
        (max G.length1 G.length2 / Real.sqrt κmin +
          G.coarseMeshSize / Real.sqrt (2 * Λ * κmin)) * l2PressureNormOn G G.fullCells F ∧
      sNormOn G w G.fullCells pCem ≤ oversamplingAuxScale G κmin κmax Λ * κInvL2Norm G κ F := by
  intro w Λ F' pCem
  have hκ : ∀ i j, 0 < κ i j := fun i j ↦ hκmin_pos.trans_le (hκmin (i, j) (by simp))
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j ↦ (hw i j).le
  have hpCem : pCem ∈ auxPressureSubmodule G κ w Jcount :=
    (auxPressureSubmodule G κ w Jcount).add_mem
      (sProj_mem_auxPressure G κ w Jcount _) (sProj_mem_auxPressure G κ w Jcount _)
  have heq_vel : rectIntegral G G.fullRect F = 0 →
      globalCemBasisVel G κ w Jcount pCem = mixedDarcyVel G G.fullRect κ F' := fun hF ↦ by
    have hF' : rectIntegral G G.fullRect F' = 0 := by
      rw [show F' = sProjSource G κ w Jcount F from rfl,
        rectIntegral_sProjSource_eq hκ hw hJ F, hF]
    rw [globalCemBasisVel_def]
    exact ((eq_cemBasis_of_equations (isCoarseAligned_fullRect G) hκ hw hJ pCem
      (mixedDarcyVel_mem_patchBubble G G.fullRect κ F')
      (zeroMeanSubmodule_le_rectPressureSubmodule G G.fullRect
        (mixedDarcyPress_mem_zeroMean G G.fullRect κ F'))
      (fun v hv ↦ darcyFormOn_mixedDarcyVel_eq hκ F' hv) fun r _ ↦ by
        rw [bFormOn_mixedDarcyVel_eq_of_zeroMean hκ hF' r, G.fullRect_cells, sFormOn_symm_sProj,
          sProj_idem hκ hw, ← sFormOn_symm_sProj]
        rw [show F' = sProjSource G κ w Jcount F from rfl]
        have hl : l2PressureFormOn G G.fullCells (sProjSource G κ w Jcount F) r =
            sFormOn G w G.fullCells (sProj G κ w Jcount (fun a b ↦ (w a b)⁻¹ * F a b)) r := by
          rw [l2PressureFormOn_def, sFormOn_def]
          exact Finset.sum_congr rfl fun c _ ↦ by rw [sProjSource_apply]; ring
        rw [hl, add_comm, ← sFormOn_add_left]).1).symm
  have hF_kinv : darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F') ≤
      (max G.length1 G.length2 * Real.sqrt κmax / Real.sqrt κmin +
        G.coarseMeshSize / Real.sqrt (2 * Λ)) * κInvL2Norm G κ F := by
    have hdiff := darcyNormOn_sub_globalCem_auxWeight_le hκ hJ F
    rw [← κInvL2Norm_def] at hdiff
    have huh_l2 := darcyNormOn_mixedDarcyVel_le G G.fullRect hκmin_pos
      (by rwa [G.fullRect_cells]) F
    rw [G.fullRect_cells, G.fullRect_xWidth, G.fullRect_yWidth] at huh_l2
    have hl2_k := l2PressureNormOn_le_sqrt_mul_κInvL2Norm (fun p _ ↦ hκ p.1 p.2) hκmax
      hκmax_pos.le F
    have huh_k : darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F) ≤
        max G.length1 G.length2 * Real.sqrt κmax / Real.sqrt κmin * κInvL2Norm G κ F := by
      refine huh_l2.trans ((mul_le_mul_of_nonneg_left hl2_k
        (div_nonneg (le_trans G.length1_pos.le (le_max_left _ _)) (Real.sqrt_nonneg _))).trans_eq
          (by ring))
    have hneg : darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F') ≤
        darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F) +
          darcyNormOn G G.fullCells κ
            (mixedDarcyVel G G.fullRect κ F - mixedDarcyVel G G.fullRect κ F') := by
      have htri := darcyNormOn_add_le G G.fullCells hκ (mixedDarcyVel G G.fullRect κ F)
        (-(mixedDarcyVel G G.fullRect κ F - mixedDarcyVel G G.fullRect κ F'))
      have hneg_norm : darcyNormOn G G.fullCells κ
            (-(mixedDarcyVel G G.fullRect κ F - mixedDarcyVel G G.fullRect κ F')) =
          darcyNormOn G G.fullCells κ
            (mixedDarcyVel G G.fullRect κ F - mixedDarcyVel G G.fullRect κ F') := by
        rw [darcyNormOn_def, darcyNormOn_def, darcyNormSqOn_eq, darcyNormSqOn_eq,
          darcyFormOn_neg_left, darcyFormOn_neg_right, neg_neg]
      rw [show mixedDarcyVel G G.fullRect κ F +
          -(mixedDarcyVel G G.fullRect κ F - mixedDarcyVel G G.fullRect κ F') =
        mixedDarcyVel G G.fullRect κ F' by abel, hneg_norm] at htri
      exact htri
    refine hneg.trans ((add_le_add huh_k hdiff).trans_eq ?_)
    ring
  have hF_l2 : darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F') ≤
      (max G.length1 G.length2 / Real.sqrt κmin +
        G.coarseMeshSize / Real.sqrt (2 * Λ * κmin)) * l2PressureNormOn G G.fullCells F := by
    have hdiff := darcyNormOn_sub_globalCem_auxWeight_le_l2 hκmin_pos hκmin hJ F
    have huh := darcyNormOn_mixedDarcyVel_le G G.fullRect hκmin_pos
      (by rwa [G.fullRect_cells]) F
    rw [G.fullRect_cells, G.fullRect_xWidth, G.fullRect_yWidth] at huh
    have hneg : darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F') ≤
        darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F) +
          darcyNormOn G G.fullCells κ
            (mixedDarcyVel G G.fullRect κ F - mixedDarcyVel G G.fullRect κ F') := by
      have htri := darcyNormOn_add_le G G.fullCells hκ (mixedDarcyVel G G.fullRect κ F)
        (-(mixedDarcyVel G G.fullRect κ F - mixedDarcyVel G G.fullRect κ F'))
      have hneg_norm : darcyNormOn G G.fullCells κ
            (-(mixedDarcyVel G G.fullRect κ F - mixedDarcyVel G G.fullRect κ F')) =
          darcyNormOn G G.fullCells κ
            (mixedDarcyVel G G.fullRect κ F - mixedDarcyVel G G.fullRect κ F') := by
        rw [darcyNormOn_def, darcyNormOn_def, darcyNormSqOn_eq, darcyNormSqOn_eq,
          darcyFormOn_neg_left, darcyFormOn_neg_right, neg_neg]
      rw [show mixedDarcyVel G G.fullRect κ F +
          -(mixedDarcyVel G G.fullRect κ F - mixedDarcyVel G G.fullRect κ F') =
        mixedDarcyVel G G.fullRect κ F' by abel, hneg_norm] at htri
      exact htri
    refine hneg.trans ((add_le_add huh hdiff).trans_eq ?_)
    rw [Real.sqrt_mul (mul_nonneg zero_le_two (spectralGap_pos hκ hw hJ).le),
      Real.sqrt_mul zero_le_two, mul_assoc (Real.sqrt 2)]
    have h1 :
        (Real.sqrt 2 * Real.sqrt (spectralGap G κ (auxWeight G κ) Jcount))⁻¹ *
            (Real.sqrt κmin)⁻¹ =
          (Real.sqrt 2 *
            (Real.sqrt (spectralGap G κ (auxWeight G κ) Jcount) * Real.sqrt κmin))⁻¹ := by
      rw [← mul_inv, mul_assoc]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc G.coarseMeshSize, h1]
    ring
  have hs_le :
      sNormOn G w G.fullCells pCem ≤ oversamplingAuxScale G κmin κmax Λ * κInvL2Norm G κ F := by
    let p1 := sProj G κ w Jcount (fun r s ↦ (w r s)⁻¹ * F r s)
    let p2 := sProj G κ w Jcount (mixedDarcyPress G G.fullRect κ F')
    have htri := sNormOn_add_le G hw0 G.fullCells p1 p2
    have hp1 :
        sNormOn G w G.fullCells p1 ≤ G.coarseMeshSize / Real.sqrt 2 * κInvL2Norm G κ F := by
      have hpy := sFormOn_eq_sProj_add_sub_sProj hκ hw Jcount (fun r s ↦ (w r s)⁻¹ * F r s)
      have hnn := sFormOn_self_nonneg G hw0 G.fullCells
        ((fun r s ↦ (w r s)⁻¹ * F r s) - sProj G κ w Jcount (fun r s ↦ (w r s)⁻¹ * F r s))
      have hbound : sFormOn G w G.fullCells (fun r s ↦ (w r s)⁻¹ * F r s)
            (fun r s ↦ (w r s)⁻¹ * F r s) ≤
          (G.coarseMeshSize / Real.sqrt 2) ^ 2 * κInvL2Norm G κ F ^ 2 := by
        rw [sFormOn_def, sq_κInvL2Norm G (fun i j ↦ (hκ i j).le), Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ ↦ ?_
        have hwc := (hw c.1 c.2).ne'
        have hlow := inv_anti₀ (mul_pos (div_pos zero_lt_two (sq_pos_of_pos G.coarseMeshSize_pos))
          (hκ c.1 c.2)) (two_div_coarseMeshSize_sq_mul_le_auxWeight G (hκ c.1 c.2).le)
        rw [mul_inv, inv_div] at hlow
        have heq1 : G.cellArea c.1 c.2 * w c.1 c.2 * ((w c.1 c.2)⁻¹ * F c.1 c.2) *
            ((w c.1 c.2)⁻¹ * F c.1 c.2) =
            G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (F c.1 c.2) ^ 2 := by field_simp
        have heq2 : (G.coarseMeshSize / Real.sqrt 2) ^ 2 = G.coarseMeshSize ^ 2 / 2 := by
          rw [div_pow, Real.sq_sqrt zero_le_two]
        rw [heq1, heq2]
        nlinarith [mul_nonneg (G.cellArea_pos c.1 c.2).le (sq_nonneg (F c.1 c.2))]
      have hsq : sNormOn G w G.fullCells p1 ^ 2 ≤
          (G.coarseMeshSize / Real.sqrt 2 * κInvL2Norm G κ F) ^ 2 := by
        rw [sq_sNormOn G hw0, mul_pow]
        exact (by linarith : sFormOn G w G.fullCells p1 p1 ≤ _).trans hbound
      exact le_of_sq_le_sq hsq (mul_nonneg (div_nonneg G.coarseMinWidth_pos.le
        (Real.sqrt_nonneg _) |>.trans (div_le_div_of_nonneg_right G.coarseMinWidth_le_coarseMeshSize
        (Real.sqrt_nonneg _))) (κInvL2Norm_nonneg G κ F))
    have hp2 : sNormOn G w G.fullCells p2 ≤
        ((2 * Real.sqrt κmax / G.coarseMinWidth) * (max G.length1 G.length2 / Real.sqrt κmin) *
          (max G.length1 G.length2 * Real.sqrt κmax / Real.sqrt κmin +
            G.coarseMeshSize / Real.sqrt (2 * Λ))) * κInvL2Norm G κ F := by
      have hpy := sFormOn_eq_sProj_add_sub_sProj hκ hw Jcount (mixedDarcyPress G G.fullRect κ F')
      have hnn := sFormOn_self_nonneg G hw0 G.fullCells
        (mixedDarcyPress G G.fullRect κ F' - p2)
      have hsp : sNormOn G w G.fullCells p2 ≤
          sNormOn G w G.fullCells (mixedDarcyPress G G.fullRect κ F') := by
        rw [sNormOn_def, sNormOn_def]; exact Real.sqrt_le_sqrt (by linarith)
      have hs_aw := sNormOn_auxWeight_le (fun i j ↦ (hκ i j).le) hκmax hκmax_pos.le
        (mixedDarcyPress G G.fullRect κ F')
      have hpr := l2PressureNormOn_mixedDarcyPress_full_le_vel hκmin_pos hκmin F'
      have hc1 : 0 ≤ 2 * Real.sqrt κmax / G.coarseMinWidth :=
        div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) G.coarseMinWidth_pos.le
      have hc2 : 0 ≤ max G.length1 G.length2 / Real.sqrt κmin :=
        div_nonneg (le_trans G.length1_pos.le (le_max_left _ _)) (Real.sqrt_nonneg _)
      calc sNormOn G w G.fullCells p2
        _ ≤ sNormOn G w G.fullCells (mixedDarcyPress G G.fullRect κ F') := hsp
        _ ≤ 2 * Real.sqrt κmax / G.coarseMinWidth *
              l2PressureNormOn G G.fullCells (mixedDarcyPress G G.fullRect κ F') := hs_aw
        _ ≤ 2 * Real.sqrt κmax / G.coarseMinWidth *
              (max G.length1 G.length2 / Real.sqrt κmin *
                darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F')) :=
            mul_le_mul_of_nonneg_left hpr hc1
        _ ≤ 2 * Real.sqrt κmax / G.coarseMinWidth *
              (max G.length1 G.length2 / Real.sqrt κmin *
                ((max G.length1 G.length2 * Real.sqrt κmax / Real.sqrt κmin +
                  G.coarseMeshSize / Real.sqrt (2 * Λ)) * κInvL2Norm G κ F)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF_kinv hc2) hc1
        _ = _ := by ring
    exact htri.trans ((add_le_add hp1 hp2).trans_eq (by rw [oversamplingAuxScale_def]; ring))
  exact ⟨hpCem, heq_vel, hF_l2, hs_le⟩

private def oversampledCemMap (G : NestedGrid2D) (ℓ : ℕ) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) :
    (↥(oversampledCemSubmodule G ℓ κ w Jcount) ×
        ↥(auxPressureSubmodule G κ w Jcount ⊓ zeroMeanSubmodule G G.fullRect)) →ₗ[ℝ]
      Module.Dual ℝ
        (↥(oversampledCemSubmodule G ℓ κ w Jcount) ×
          ↥(auxPressureSubmodule G κ w Jcount ⊓ zeroMeanSubmodule G G.fullRect)) where
  toFun x :=
    { toFun := fun y ↦
        darcyFormOn G G.fullCells κ x.1.1 y.1.1 - bFormOn G G.fullCells y.1.1 x.2.1 -
          bFormOn G G.fullCells x.1.1 y.2.1
      map_add' := fun y₁ y₂ ↦ by
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, darcyFormOn_add_right,
          bFormOn_add_left, bFormOn_add_right]; ring
      map_smul' := fun c y ↦ by
        simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, darcyFormOn_smul_right,
          bFormOn_smul_left, bFormOn_smul_right, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
      Prod.fst_add, Prod.snd_add, darcyFormOn_add_left, bFormOn_add_left, bFormOn_add_right]; ring
  map_smul' c x := LinearMap.ext fun y ↦ by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul,
      Prod.smul_fst, Prod.smul_snd, darcyFormOn_smul_left, bFormOn_smul_left, bFormOn_smul_right,
      smul_eq_mul, RingHom.id_apply]; ring

private lemma oversampledCemMap_apply (G : NestedGrid2D) (ℓ : ℕ) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (x y : ↥(oversampledCemSubmodule G ℓ κ w Jcount) ×
      ↥(auxPressureSubmodule G κ w Jcount ⊓ zeroMeanSubmodule G G.fullRect)) :
    oversampledCemMap G ℓ κ w Jcount x y =
      darcyFormOn G G.fullCells κ x.1.1 y.1.1 - bFormOn G G.fullCells y.1.1 x.2.1 -
        bFormOn G G.fullCells x.1.1 y.2.1 := rfl

private lemma exists_vel_infSup_oversampled {G : NestedGrid2D} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {κ : P0Space G.fineN1 G.fineN2} {κmin κmax : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ G.fullCells, κmin ≤ κ p.1 p.2) (hκmax_pos : 0 < κmax)
    (hκmax : ∀ p ∈ G.fullCells, κ p.1 p.2 ≤ κmax)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (hinf : oversamplingDecayFactor G (spectralGap G κ (auxWeight G κ) Jcount) ℓ *
        (2 * Real.sqrt κmax * oversamplingAuxScale G κmin κmax
          (spectralGap G κ (auxWeight G κ) Jcount) /
          (G.coarseMinWidth * Real.sqrt κmin)) ≤ 1 / 2)
    {q : P0Space G.fineN1 G.fineN2}
    (hq : q ∈ auxPressureSubmodule G κ (auxWeight G κ) Jcount ⊓ zeroMeanSubmodule G G.fullRect) :
    ∃ v ∈ oversampledCemSubmodule G ℓ κ (auxWeight G κ) Jcount,
      l2PressureNormOn G G.fullCells q ^ 2 / 2 ≤ bFormOn G G.fullCells v q ∧
      darcyNormOn G G.fullCells κ v ≤
        oversamplingInfSupScale G κmin κmax (spectralGap G κ (auxWeight G κ) Jcount) *
          l2PressureNormOn G G.fullCells q := by
  let w := auxWeight G κ
  let Λ := spectralGap G κ w Jcount
  have hκ : ∀ i j, 0 < κ i j := fun i j ↦ hκmin_pos.trans_le (hκmin (i, j) (by simp))
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j ↦ (hw i j).le
  obtain ⟨hpCem, heq_vel, hF_l2, hs_le⟩ :=
    globalCem_pCem_bounds hκmin_pos hκmin hκmax_pos hκmax hJ q
  let F' := sProjSource G κ w Jcount q
  let pCem := sProj G κ w Jcount (fun r s ↦ (w r s)⁻¹ * q r s) +
    sProj G κ w Jcount (mixedDarcyPress G G.fullRect κ F')
  let uglo := globalCemBasisVel G κ w Jcount pCem
  let v := localCemSumMap G ℓ κ w Jcount pCem
  have huglo_eq : uglo = mixedDarcyVel G G.fullRect κ F' :=
    heq_vel (mem_zeroMeanSubmodule_iff.1 hq.2).2
  have hb_uglo : bFormOn G G.fullCells uglo q = l2PressureNormOn G G.fullCells q ^ 2 := by
    have hF' : rectIntegral G G.fullRect F' = 0 := by
      rw [show F' = sProjSource G κ w Jcount q from rfl, rectIntegral_sProjSource_eq hκ hw hJ q,
        (mem_zeroMeanSubmodule_iff.1 hq.2).2]
    rw [huglo_eq, ← G.fullRect_cells, bFormOn_mixedDarcyVel_eq_of_zeroMean hκ hF' q,
      G.fullRect_cells, l2PressureFormOn_sProjSource_eq_of_mem_auxPressure hκ hw q hq.1,
      sq_l2PressureNormOn]
  have hdiff_g : graphNormOn G G.fullCells κ w (uglo - v) ≤
      oversamplingDecayFactor G Λ ℓ *
        (oversamplingAuxScale G κmin κmax Λ / Real.sqrt κmin) *
        l2PressureNormOn G G.fullCells q := by
    have hg1 := graphNormOn_globalCemBasisVel_sub_localCemSumMap_le hℓ hκ hJ hpCem
    have hs_l2 : sNormOn G w G.fullCells pCem ≤
        (oversamplingAuxScale G κmin κmax Λ / Real.sqrt κmin) *
          l2PressureNormOn G G.fullCells q := by
      exact hs_le.trans ((mul_le_mul_of_nonneg_left (κInvL2Norm_le_inv_sqrt_mul_l2 hκmin_pos
        hκmin q) (oversamplingAuxScale_pos G hκmin_pos hκmax_pos
        (spectralGap_pos hκ hw hJ)).le).trans_eq (by ring))
    exact hg1.trans ((mul_le_mul_of_nonneg_left hs_l2
      (oversamplingDecayFactor_nonneg G Λ ℓ)).trans_eq (by ring))
  have hq_s : sNormOn G w G.fullCells q ≤
      (2 * Real.sqrt κmax / G.coarseMinWidth) * l2PressureNormOn G G.fullCells q :=
    sNormOn_auxWeight_le (fun i j ↦ (hκ i j).le) hκmax hκmax_pos.le q
  have hb_diff :
      |bFormOn G G.fullCells (uglo - v) q| ≤ l2PressureNormOn G G.fullCells q ^ 2 / 2 := by
    have h1 := abs_bFormOn_le_graphNormOn_mul_sNormOn hκ hw (uglo - v) q
    have h2 := mul_le_mul hdiff_g hq_s (sNormOn_nonneg _ _ _ _)
      (mul_nonneg (mul_nonneg (oversamplingDecayFactor_nonneg G Λ ℓ)
        (div_nonneg (oversamplingAuxScale_pos G hκmin_pos hκmax_pos
          (spectralGap_pos hκ hw hJ)).le (Real.sqrt_nonneg _)))
        (l2PressureNormOn_nonneg _ _ _))
    refine h1.trans (h2.trans ?_)
    have hmul : (oversamplingDecayFactor G Λ ℓ *
          (oversamplingAuxScale G κmin κmax Λ / Real.sqrt κmin) *
          l2PressureNormOn G G.fullCells q) *
        (2 * Real.sqrt κmax / G.coarseMinWidth * l2PressureNormOn G G.fullCells q) =
        (oversamplingDecayFactor G Λ ℓ *
          (2 * Real.sqrt κmax * oversamplingAuxScale G κmin κmax Λ /
            (G.coarseMinWidth * Real.sqrt κmin))) *
          l2PressureNormOn G G.fullCells q ^ 2 := by ring
    rw [hmul]
    calc _ ≤ (1 / 2) * l2PressureNormOn G G.fullCells q ^ 2 :=
          mul_le_mul_of_nonneg_right hinf (sq_nonneg _)
      _ = l2PressureNormOn G G.fullCells q ^ 2 / 2 := by ring
  have hb_low : l2PressureNormOn G G.fullCells q ^ 2 / 2 ≤ bFormOn G G.fullCells v q := by
    rw [← hb_uglo, show v = uglo - (uglo - v) by abel, bFormOn_sub_left]
    linarith [(le_abs_self _).trans hb_diff]
  have hdiff_d : darcyNormOn G G.fullCells κ (uglo - v) ≤
      G.coarseMinWidth / (4 * Real.sqrt κmax) * l2PressureNormOn G G.fullCells q := by
    have hd_g := darcyNormOn_le_graphNormOn G G.fullCells κ hw0 (uglo - v)
    have hcm := G.coarseMinWidth_pos
    have hs_pos : 0 < Real.sqrt κmax := Real.sqrt_pos.2 hκmax_pos
    have hsc : oversamplingDecayFactor G Λ ℓ *
          (oversamplingAuxScale G κmin κmax Λ / Real.sqrt κmin) ≤
        G.coarseMinWidth / (4 * Real.sqrt κmax) := by
      have hfac : oversamplingDecayFactor G Λ ℓ *
            (oversamplingAuxScale G κmin κmax Λ / Real.sqrt κmin) =
          (oversamplingDecayFactor G Λ ℓ *
            (2 * Real.sqrt κmax * oversamplingAuxScale G κmin κmax Λ /
              (G.coarseMinWidth * Real.sqrt κmin))) *
            (G.coarseMinWidth / (2 * Real.sqrt κmax)) := by
        have hcne := hcm.ne'; have hsne := hs_pos.ne'; field_simp
      rw [hfac]
      calc _ ≤ (1 / 2) * (G.coarseMinWidth / (2 * Real.sqrt κmax)) :=
            mul_le_mul_of_nonneg_right hinf (div_nonneg hcm.le (mul_nonneg zero_le_two hs_pos.le))
        _ = G.coarseMinWidth / (4 * Real.sqrt κmax) := by ring
    exact hd_g.trans (hdiff_g.trans (mul_le_mul_of_nonneg_right hsc
      (l2PressureNormOn_nonneg _ _ _)))
  have hv_le : darcyNormOn G G.fullCells κ v ≤
      oversamplingInfSupScale G κmin κmax Λ * l2PressureNormOn G G.fullCells q := by
    have htri := darcyNormOn_add_le G G.fullCells hκ uglo (-(uglo - v))
    have hneg :
        darcyNormOn G G.fullCells κ (-(uglo - v)) = darcyNormOn G G.fullCells κ (uglo - v) := by
      rw [darcyNormOn_def, darcyNormOn_def, darcyNormSqOn_eq, darcyNormSqOn_eq,
        darcyFormOn_neg_left, darcyFormOn_neg_right, neg_neg]
    rw [show uglo + -(uglo - v) = v by abel, hneg, huglo_eq] at htri
    refine htri.trans ((add_le_add hF_l2 (by simpa only [huglo_eq] using hdiff_d)).trans_eq ?_)
    dsimp only [Λ, w]; rw [oversamplingInfSupScale_def]; ring
  exact ⟨v, localCemSumMap_mem_oversampledCemSubmodule G ℓ κ w Jcount pCem, hb_low, hv_le⟩

private lemma ker_oversampledCemMap_eq_bot {G : NestedGrid2D} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {κ : P0Space G.fineN1 G.fineN2} {κmin κmax : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ G.fullCells, κmin ≤ κ p.1 p.2) (hκmax_pos : 0 < κmax)
    (hκmax : ∀ p ∈ G.fullCells, κ p.1 p.2 ≤ κmax)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (hinf : oversamplingDecayFactor G (spectralGap G κ (auxWeight G κ) Jcount) ℓ *
        (2 * Real.sqrt κmax * oversamplingAuxScale G κmin κmax
          (spectralGap G κ (auxWeight G κ) Jcount) /
          (G.coarseMinWidth * Real.sqrt κmin)) ≤ 1 / 2) :
    LinearMap.ker (oversampledCemMap G ℓ κ (auxWeight G κ) Jcount) = ⊥ := by
  let w := auxWeight G κ
  have hκ : ∀ i j, 0 < κ i j := fun i j ↦ hκmin_pos.trans_le (hκmin (i, j) (by simp))
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ
  rw [Submodule.eq_bot_iff]; rintro ⟨u, p⟩ hx
  have hself := LinearMap.congr_fun (LinearMap.mem_ker.1 hx) (u, -p)
  simp only [oversampledCemMap_apply, Submodule.coe_neg, bFormOn_neg_right, sub_neg_eq_add,
    sub_add_cancel, LinearMap.zero_apply] at hself
  have hdd : darcyNormSqOn G G.fullCells κ u.1 = 0 := by rw [darcyNormSqOn_eq]; exact hself
  have hu_pb : u.1 ∈ patchBubbleSubmodule G G.fullRect :=
    mem_globalNoFlowSubmodule_iff_patchBubble.1
      (divOrthSubmodule_le_globalNoFlowSubmodule G κ w Jcount
        (oversampledCemSubmodule_le_divOrthSubmodule ℓ hκ hw hJ u.2))
  have hu0 : u.1 = 0 := by
    by_contra hne
    exact (darcyNormSqOn_pos_of_mem_patchBubble hκ hu_pb hne).ne' (by rwa [G.fullRect_cells])
  obtain ⟨v, hv, hbv, _⟩ := exists_vel_infSup_oversampled hℓ hκmin_pos hκmin hκmax_pos hκmax hJ hinf
    p.2
  have hvt := LinearMap.congr_fun (LinearMap.mem_ker.1 hx) (⟨v, hv⟩, 0)
  simp only [oversampledCemMap_apply, Submodule.coe_zero, bFormOn_zero_right, sub_zero,
    LinearMap.zero_apply] at hvt
  rw [hu0, darcyFormOn_zero_left, zero_sub, neg_eq_zero] at hvt
  rw [hvt] at hbv
  have hl2 : l2PressureNormOn G G.fullCells p.1 = 0 := by
    nlinarith [sq_nonneg (l2PressureNormOn G G.fullCells p.1),
      l2PressureNormOn_nonneg G G.fullCells p.1]
  have hsq : l2PressureFormOn G G.fullRect.cells p.1 p.1 = 0 := by
    rw [G.fullRect_cells, ← sq_l2PressureNormOn, hl2, sq, zero_mul]
  have hp0 : p.1 = 0 :=
    (l2PressureFormOn_eq_zero_iff_of_mem_rectPressure (mem_zeroMeanSubmodule_iff.1 p.2.2).1).1 hsq
  exact Prod.ext (Subtype.ext hu0) (Subtype.ext hp0)

private noncomputable def oversampledCemEquiv {G : NestedGrid2D} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {κ : P0Space G.fineN1 G.fineN2} {κmin κmax : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ G.fullCells, κmin ≤ κ p.1 p.2) (hκmax_pos : 0 < κmax)
    (hκmax : ∀ p ∈ G.fullCells, κ p.1 p.2 ≤ κmax)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (hinf : oversamplingDecayFactor G (spectralGap G κ (auxWeight G κ) Jcount) ℓ *
        (2 * Real.sqrt κmax * oversamplingAuxScale G κmin κmax
          (spectralGap G κ (auxWeight G κ) Jcount) /
          (G.coarseMinWidth * Real.sqrt κmin)) ≤ 1 / 2) :
    (↥(oversampledCemSubmodule G ℓ κ (auxWeight G κ) Jcount) ×
        ↥(auxPressureSubmodule G κ (auxWeight G κ) Jcount ⊓ zeroMeanSubmodule G G.fullRect)) ≃ₗ[ℝ]
      Module.Dual ℝ
        (↥(oversampledCemSubmodule G ℓ κ (auxWeight G κ) Jcount) ×
          ↥(auxPressureSubmodule G κ (auxWeight G κ) Jcount ⊓ zeroMeanSubmodule G G.fullRect)) := by
  have hinj : Function.Injective (oversampledCemMap G ℓ κ (auxWeight G κ) Jcount) :=
    LinearMap.ker_eq_bot.1
      (ker_oversampledCemMap_eq_bot hℓ hκmin_pos hκmin hκmax_pos hκmax hJ hinf)
  have hsurj : Function.Surjective (oversampledCemMap G ℓ κ (auxWeight G κ) Jcount) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj
  exact LinearEquiv.ofBijective (oversampledCemMap G ℓ κ (auxWeight G κ) Jcount) ⟨hinj, hsurj⟩

/-- Existence of a sufficiently large oversampling layer threshold `ℓ₀ ≥ 1` ensuring both
oversampled inf-sup stability and contrast-free localization accuracy for all `ℓ ≥ ℓ₀`. -/
theorem exists_oversamplingLevel (G : NestedGrid2D) {κmin κmax Λ : ℝ}
    (hκmin : 0 < κmin) (hκmax : 0 < κmax) (hΛ : 0 < Λ) :
    ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
      oversamplingDecayFactor G Λ ℓ *
          (2 * Real.sqrt κmax * oversamplingAuxScale G κmin κmax Λ /
            (G.coarseMinWidth * Real.sqrt κmin)) ≤ 1 / 2 ∧
        oversamplingDecayFactor G Λ ℓ * oversamplingLocScale G κmin κmax Λ ≤
          G.coarseMeshSize / Real.sqrt (2 * Λ) := by
  let C₁ : ℝ := 2 * Real.sqrt κmax * oversamplingAuxScale G κmin κmax Λ /
    (G.coarseMinWidth * Real.sqrt κmin)
  let C₂ : ℝ := oversamplingLocScale G κmin κmax Λ
  have hC₁ : 0 < C₁ := by
    have := G.coarseMinWidth_pos
    have := oversamplingAuxScale_pos G hκmin hκmax hΛ
    have := Real.sqrt_pos.2 hκmax
    have := Real.sqrt_pos.2 hκmin
    positivity
  have hC₂ : 0 < C₂ := oversamplingLocScale_pos G hκmin hκmax hΛ
  have hε₁ : 0 < (1 / 2 : ℝ) / C₁ := div_pos (by norm_num) hC₁
  have hε₂ : 0 < (G.coarseMeshSize / Real.sqrt (2 * Λ)) / C₂ :=
    div_pos (div_pos G.coarseMeshSize_pos (Real.sqrt_pos.2 (mul_pos zero_lt_two hΛ))) hC₂
  have ht := Metric.tendsto_atTop.1 (tendsto_oversamplingDecayFactor_atTop G Λ)
  obtain ⟨N₁, hN₁⟩ := ht _ hε₁
  obtain ⟨N₂, hN₂⟩ := ht _ hε₂
  refine ⟨max 1 (max N₁ N₂), le_max_left _ _, fun ℓ hℓ ↦ ⟨?_, ?_⟩⟩
  · have h1 := hN₁ ℓ (le_trans (le_trans (le_max_left _ _) (le_max_right 1 _)) hℓ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (oversamplingDecayFactor_nonneg G Λ ℓ)] at h1
    exact (le_div_iff₀ hC₁).1 h1.le
  · have h2 := hN₂ ℓ (le_trans (le_trans (le_max_right _ _) (le_max_right 1 _)) hℓ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (oversamplingDecayFactor_nonneg G Λ ℓ)] at h2
    exact (le_div_iff₀ hC₂).1 h2.le

/-- Existence and uniqueness of the oversampled mixed CEM Galerkin solution whenever `1 ≤ ℓ`
and the oversampled inf-sup threshold holds. -/
theorem exists_unique_oversampledCemGalerkinSol {G : NestedGrid2D} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {κ : P0Space G.fineN1 G.fineN2} {κmin κmax : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ G.fullCells, κmin ≤ κ p.1 p.2) (hκmax_pos : 0 < κmax)
    (hκmax : ∀ p ∈ G.fullCells, κ p.1 p.2 ≤ κmax)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (hinf : oversamplingDecayFactor G (spectralGap G κ (auxWeight G κ) Jcount) ℓ *
        (2 * Real.sqrt κmax * oversamplingAuxScale G κmin κmax
          (spectralGap G κ (auxWeight G κ) Jcount) /
          (G.coarseMinWidth * Real.sqrt κmin)) ≤ 1 / 2)
    {F : P0Space G.fineN1 G.fineN2} (hF : rectIntegral G G.fullRect F = 0) :
    ∃! sol : RT0Space G.fineN1 G.fineN2 × P0Space G.fineN1 G.fineN2,
      IsMixedCemGalerkinSol G (oversampledCemSubmodule G ℓ κ (auxWeight G κ) Jcount)
        κ (auxWeight G κ) Jcount F sol.1 sol.2 := by
  let w := auxWeight G κ
  have hκ : ∀ i j, 0 < κ i j := fun i j ↦ hκmin_pos.trans_le (hκmin (i, j) (by simp))
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ
  let eqv := oversampledCemEquiv hℓ hκmin_pos hκmin hκmax_pos hκmax hJ hinf
  let rhs : Module.Dual ℝ
      (↥(oversampledCemSubmodule G ℓ κ w Jcount) ×
        ↥(auxPressureSubmodule G κ w Jcount ⊓ zeroMeanSubmodule G G.fullRect)) :=
    { toFun := fun y ↦ -l2PressureFormOn G G.fullCells F y.2.1
      map_add' := fun y₁ y₂ ↦ by simp only [Prod.snd_add, Submodule.coe_add,
        l2PressureFormOn_add_right]; ring
      map_smul' := fun c y ↦ by simp only [Prod.smul_snd, SetLike.val_smul,
        l2PressureFormOn_smul_right, smul_eq_mul, RingHom.id_apply]; ring }
  let solSub := eqv.symm rhs
  have hmap : oversampledCemMap G ℓ κ w Jcount solSub = rhs := eqv.apply_symm_apply rhs
  refine ⟨(solSub.1.1, solSub.2.1), ?_, ?_⟩
  · dsimp only; rw [isMixedCemGalerkinSol_iff]
    refine ⟨solSub.1.2, solSub.2.2.1, (mem_zeroMeanSubmodule_iff.1 solSub.2.2.2).2, ?_, ?_⟩
    · intro v hv
      have hv0 := LinearMap.congr_fun hmap (⟨v, hv⟩, 0)
      simp only [oversampledCemMap_apply, Submodule.coe_zero, bFormOn_zero_right, sub_zero, rhs,
        LinearMap.coe_mk, AddHom.coe_mk, l2PressureFormOn_zero_right, neg_zero] at hv0
      exact hv0
    · intro q hq
      have hq_zm : zeroMeanProj G G.fullRect q ∈
          auxPressureSubmodule G κ w Jcount ⊓ zeroMeanSubmodule G G.fullRect := by
        refine ⟨?_, zeroMeanProj_mem G G.fullRect q⟩
        rw [zeroMeanProj_eq_restrictPressure_sub, restrictPressure_eq_self (by simp)]
        exact (auxPressureSubmodule G κ w Jcount).sub_mem hq
          ((auxPressureSubmodule G κ w Jcount).smul_mem _ (one_mem_auxPressureSubmodule G κ w hJ))
      have hqt := LinearMap.congr_fun hmap (0, ⟨zeroMeanProj G G.fullRect q, hq_zm⟩)
      simp only [oversampledCemMap_apply, Submodule.coe_zero, darcyFormOn_zero_right,
        bFormOn_zero_left, sub_zero, zero_sub, rhs, LinearMap.coe_mk, AddHom.coe_mk] at hqt
      have hu_pb : solSub.1.1 ∈ patchBubbleSubmodule G G.fullRect :=
        mem_globalNoFlowSubmodule_iff_patchBubble.1
          (divOrthSubmodule_le_globalNoFlowSubmodule G κ w Jcount
            (oversampledCemSubmodule_le_divOrthSubmodule ℓ hκ hw hJ solSub.1.2))
      rw [← G.fullRect_cells, bFormOn_zeroMeanProj_of_mem_patchBubble hu_pb, G.fullRect_cells]
        at hqt
      rw [← G.fullRect_cells, l2PressureFormOn_zeroMeanProj_right_of_zeroMean hF,
        G.fullRect_cells] at hqt
      linarith
  · rintro ⟨u, p⟩ hsol
    rw [isMixedCemGalerkinSol_iff] at hsol
    have hdiff_mem : (⟨u, hsol.1⟩ - solSub.1,
        (⟨p, hsol.2.1, mem_zeroMeanSubmodule_iff.2
            ⟨mem_rectPressureSubmodule_iff.2 (fun _ _ h ↦ by simp at h), hsol.2.2.1⟩⟩ -
          solSub.2 :
          ↥(auxPressureSubmodule G κ w Jcount ⊓ zeroMeanSubmodule G G.fullRect))) ∈
        LinearMap.ker (oversampledCemMap G ℓ κ w Jcount) := by
      rw [LinearMap.mem_ker]; refine LinearMap.ext fun y ↦ ?_
      have h1 := hsol.2.2.2.1 y.1.1 y.1.2
      have hy0 := LinearMap.congr_fun hmap (y.1, 0)
      simp only [oversampledCemMap_apply, Submodule.coe_zero, bFormOn_zero_right, sub_zero, rhs,
        LinearMap.coe_mk, AddHom.coe_mk, l2PressureFormOn_zero_right, neg_zero] at hy0
      have h2 := hsol.2.2.2.2 y.2.1 y.2.2.1
      have hy1 := LinearMap.congr_fun hmap (0, y.2)
      simp only [oversampledCemMap_apply, Submodule.coe_zero, darcyFormOn_zero_right,
        bFormOn_zero_left, sub_zero, zero_sub, rhs, LinearMap.coe_mk, AddHom.coe_mk] at hy1
      simp only [oversampledCemMap_apply, AddSubgroupClass.coe_sub,
        darcyFormOn_sub_left, bFormOn_sub_right, bFormOn_sub_left, LinearMap.zero_apply]
      linarith
    rw [ker_oversampledCemMap_eq_bot hℓ hκmin_pos hκmin hκmax_pos hκmax hJ hinf,
      Submodule.mem_bot, Prod.ext_iff] at hdiff_mem
    exact Prod.ext (sub_eq_zero.1 (congrArg Subtype.val hdiff_mem.1))
      (sub_eq_zero.1 (congrArg Subtype.val hdiff_mem.2))

/-! ### 3. Contrast-Free Velocity Convergence and Oversampling Endpoints -/

/-- Contrast-free a priori Darcy velocity convergence for the oversampled mixed CEM Galerkin
solution: whenever `1 ≤ ℓ` and both oversampling conditions hold,
`‖u_h - u_ms‖_a ≤ (H / √Λ) ‖κ^{-1/2} F‖_{L^2}`. -/
theorem darcyNormOn_sub_oversampledCem_le {G : NestedGrid2D} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {κ : P0Space G.fineN1 G.fineN2} {κmin κmax : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ G.fullCells, κmin ≤ κ p.1 p.2) (hκmax_pos : 0 < κmax)
    (hκmax : ∀ p ∈ G.fullCells, κ p.1 p.2 ≤ κmax)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (hinf : oversamplingDecayFactor G (spectralGap G κ (auxWeight G κ) Jcount) ℓ *
        (2 * Real.sqrt κmax * oversamplingAuxScale G κmin κmax
          (spectralGap G κ (auxWeight G κ) Jcount) /
          (G.coarseMinWidth * Real.sqrt κmin)) ≤ 1 / 2)
    (hloc : oversamplingDecayFactor G (spectralGap G κ (auxWeight G κ) Jcount) ℓ *
        oversamplingLocScale G κmin κmax (spectralGap G κ (auxWeight G κ) Jcount) ≤
      G.coarseMeshSize / Real.sqrt (2 * spectralGap G κ (auxWeight G κ) Jcount))
    {F : P0Space G.fineN1 G.fineN2} (hF : rectIntegral G G.fullRect F = 0)
    {ums : RT0Space G.fineN1 G.fineN2} {pms : P0Space G.fineN1 G.fineN2}
    (hsol : IsMixedCemGalerkinSol G (oversampledCemSubmodule G ℓ κ (auxWeight G κ) Jcount)
      κ (auxWeight G κ) Jcount F ums pms) :
    darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F - ums) ≤
      G.coarseMeshSize / Real.sqrt (spectralGap G κ (auxWeight G κ) Jcount) *
        κInvL2Norm G κ F := by
  let w := auxWeight G κ
  let Λ := spectralGap G κ w Jcount
  have hκ : ∀ i j, 0 < κ i j := fun i j ↦ hκmin_pos.trans_le (hκmin (i, j) (by simp))
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j ↦ (hw i j).le
  have hΛ : 0 < Λ := spectralGap_pos hκ hw hJ
  have hVms : oversampledCemSubmodule G ℓ κ w Jcount ≤ divOrthSubmodule G κ w Jcount :=
    oversampledCemSubmodule_le_divOrthSubmodule ℓ hκ hw hJ
  obtain ⟨hpCem, heq_vel, _, hs_le⟩ :=
    globalCem_pCem_bounds hκmin_pos hκmin hκmax_pos hκmax hJ F
  let F' := sProjSource G κ w Jcount F
  let pCem := sProj G κ w Jcount (fun r s ↦ (w r s)⁻¹ * F r s) +
    sProj G κ w Jcount (mixedDarcyPress G G.fullRect κ F')
  let uglo := mixedDarcyVel G G.fullRect κ F'
  let v₀ := localCemSumMap G ℓ κ w Jcount pCem
  have hv₀_mem : v₀ ∈ oversampledCemSubmodule G ℓ κ w Jcount :=
    localCemSumMap_mem_oversampledCemSubmodule G ℓ κ w Jcount pCem
  let eqv := oversampledCemEquiv hℓ hκmin_pos hκmin hκmax_pos hκmax hJ hinf
  let rhs_δ : Module.Dual ℝ
      (↥(oversampledCemSubmodule G ℓ κ w Jcount) ×
        ↥(auxPressureSubmodule G κ w Jcount ⊓ zeroMeanSubmodule G G.fullRect)) :=
    { toFun := fun y ↦ -bFormOn G G.fullCells (uglo - v₀) y.2.1
      map_add' := fun y₁ y₂ ↦ by
        simp only [Prod.snd_add, Submodule.coe_add, bFormOn_add_right]; ring
      map_smul' := fun c y ↦ by simp only [Prod.smul_snd, SetLike.val_smul, bFormOn_smul_right,
        smul_eq_mul, RingHom.id_apply]; ring }
  let sol_δ := eqv.symm rhs_δ
  have hmap_δ : oversampledCemMap G ℓ κ w Jcount sol_δ = rhs_δ := eqv.apply_symm_apply rhs_δ
  let δv := sol_δ.1.1
  let δp := sol_δ.2.1
  have hδv_mem : δv ∈ oversampledCemSubmodule G ℓ κ w Jcount := sol_δ.1.2
  have hδv_sq : darcyNormOn G G.fullCells κ δv ^ 2 = bFormOn G G.fullCells (uglo - v₀) δp := by
    have ht1 := LinearMap.congr_fun hmap_δ (sol_δ.1, 0)
    simp only [oversampledCemMap_apply, Submodule.coe_zero, bFormOn_zero_right, sub_zero, rhs_δ,
      LinearMap.coe_mk, AddHom.coe_mk, neg_zero] at ht1
    have ht2 := LinearMap.congr_fun hmap_δ (0, sol_δ.2)
    simp only [oversampledCemMap_apply, Submodule.coe_zero, darcyFormOn_zero_right,
      bFormOn_zero_left, sub_zero, zero_sub, rhs_δ, LinearMap.coe_mk, AddHom.coe_mk] at ht2
    rw [sq_darcyNormOn G G.fullCells hκ δv]
    change darcyFormOn G G.fullCells κ δv δv - bFormOn G G.fullCells δv δp = 0 at ht1
    change -bFormOn G G.fullCells δv δp = -bFormOn G G.fullCells (uglo - v₀) δp at ht2
    linarith
  have hδp_le : l2PressureNormOn G G.fullCells δp ≤
      2 * oversamplingInfSupScale G κmin κmax Λ * darcyNormOn G G.fullCells κ δv := by
    obtain ⟨vq, hvq, hbvq, hvq_le⟩ :=
      exists_vel_infSup_oversampled hℓ hκmin_pos hκmin hκmax_pos hκmax hJ hinf sol_δ.2.2
    have htq := LinearMap.congr_fun hmap_δ (⟨vq, hvq⟩, 0)
    simp only [oversampledCemMap_apply, Submodule.coe_zero, bFormOn_zero_right, sub_zero, rhs_δ,
      LinearMap.coe_mk, AddHom.coe_mk] at htq
    have hbq : bFormOn G G.fullCells vq δp = darcyFormOn G G.fullCells κ δv vq := by linarith
    have hcs := (le_abs_self _).trans (abs_darcyFormOn_le_mul_darcyNormOn G G.fullCells hκ δv vq)
    have hq_sq : l2PressureNormOn G G.fullCells δp ^ 2 ≤
        (2 * oversamplingInfSupScale G κmin κmax Λ * darcyNormOn G G.fullCells κ δv) *
          l2PressureNormOn G G.fullCells δp := by
      have h1 : l2PressureNormOn G G.fullCells δp ^ 2 ≤
          2 * (darcyNormOn G G.fullCells κ δv *
            (oversamplingInfSupScale G κmin κmax Λ * l2PressureNormOn G G.fullCells δp)) := by
        calc l2PressureNormOn G G.fullCells δp ^ 2
          _ ≤ 2 * bFormOn G G.fullCells vq δp := by linarith
          _ = 2 * darcyFormOn G G.fullCells κ δv vq := by rw [hbq]
          _ ≤ 2 * (darcyNormOn G G.fullCells κ δv * darcyNormOn G G.fullCells κ vq) := by
              linarith [hcs]
          _ ≤ 2 * (darcyNormOn G G.fullCells κ δv *
                (oversamplingInfSupScale G κmin κmax Λ * l2PressureNormOn G G.fullCells δp)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hvq_le (darcyNormOn_nonneg _ _ _ _)) zero_le_two
      exact h1.trans_eq (by ring)
    by_cases h0 : l2PressureNormOn G G.fullCells δp = 0
    · rw [h0]; exact mul_nonneg (mul_nonneg zero_le_two
        (oversamplingInfSupScale_pos G hκmin_pos hκmax_pos hΛ).le)
        (darcyNormOn_nonneg _ _ _ _)
    · have hp_pos : 0 < l2PressureNormOn G G.fullCells δp :=
        lt_of_le_of_ne (l2PressureNormOn_nonneg _ _ _) (Ne.symm h0)
      nlinarith
  have hδv_le : darcyNormOn G G.fullCells κ δv ≤
      4 * oversamplingInfSupScale G κmin κmax Λ * Real.sqrt κmax / G.coarseMinWidth *
        graphNormOn G G.fullCells κ w (uglo - v₀) := by
    have h1 := (le_abs_self _).trans (abs_bFormOn_le_graphNormOn_mul_sNormOn hκ hw (uglo - v₀) δp)
    have h2 := sNormOn_auxWeight_le (fun i j ↦ (hκ i j).le) hκmax hκmax_pos.le δp
    have hsq : darcyNormOn G G.fullCells κ δv ^ 2 ≤
        (4 * oversamplingInfSupScale G κmin κmax Λ * Real.sqrt κmax / G.coarseMinWidth *
          graphNormOn G G.fullCells κ w (uglo - v₀)) * darcyNormOn G G.fullCells κ δv := by
      have hg_nn := graphNormOn_nonneg G G.fullCells κ w (uglo - v₀)
      have hc2 : 0 ≤ 2 * Real.sqrt κmax / G.coarseMinWidth :=
        div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) G.coarseMinWidth_pos.le
      calc darcyNormOn G G.fullCells κ δv ^ 2
        _ = bFormOn G G.fullCells (uglo - v₀) δp := hδv_sq
        _ ≤ graphNormOn G G.fullCells κ w (uglo - v₀) * sNormOn G w G.fullCells δp := h1
        _ ≤ graphNormOn G G.fullCells κ w (uglo - v₀) *
              (2 * Real.sqrt κmax / G.coarseMinWidth * l2PressureNormOn G G.fullCells δp) :=
            mul_le_mul_of_nonneg_left h2 hg_nn
        _ ≤ graphNormOn G G.fullCells κ w (uglo - v₀) *
              (2 * Real.sqrt κmax / G.coarseMinWidth *
                (2 * oversamplingInfSupScale G κmin κmax Λ * darcyNormOn G G.fullCells κ δv)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδp_le hc2) hg_nn
        _ = _ := by ring
    by_cases h0 : darcyNormOn G G.fullCells κ δv = 0
    · rw [h0]
      exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (oversamplingInfSupScale_pos G hκmin_pos hκmax_pos hΛ).le) (Real.sqrt_nonneg _))
        G.coarseMinWidth_pos.le) (graphNormOn_nonneg _ _ _ _ _)
    · have hv_pos : 0 < darcyNormOn G G.fullCells κ δv :=
        lt_of_le_of_ne (darcyNormOn_nonneg _ _ _ _) (Ne.symm h0)
      nlinarith
  let v := v₀ + δv
  have hv_mem : v ∈ oversampledCemSubmodule G ℓ κ w Jcount :=
    (oversampledCemSubmodule G ℓ κ w Jcount).add_mem hv₀_mem hδv_mem
  have hbv : ∀ q ∈ auxPressureSubmodule G κ w Jcount,
      bFormOn G G.fullCells v q = l2PressureFormOn G G.fullCells F q := by
    intro q hq
    have hq_zm : zeroMeanProj G G.fullRect q ∈
        auxPressureSubmodule G κ w Jcount ⊓ zeroMeanSubmodule G G.fullRect := by
      refine ⟨?_, zeroMeanProj_mem G G.fullRect q⟩
      rw [zeroMeanProj_eq_restrictPressure_sub, restrictPressure_eq_self (by simp)]
      exact (auxPressureSubmodule G κ w Jcount).sub_mem hq
        ((auxPressureSubmodule G κ w Jcount).smul_mem _ (one_mem_auxPressureSubmodule G κ w hJ))
    have htq := LinearMap.congr_fun hmap_δ (0, ⟨zeroMeanProj G G.fullRect q, hq_zm⟩)
    simp only [oversampledCemMap_apply, Submodule.coe_zero, darcyFormOn_zero_right,
      bFormOn_zero_left, sub_zero, zero_sub, rhs_δ, LinearMap.coe_mk, AddHom.coe_mk] at htq
    have hv_pb : v ∈ patchBubbleSubmodule G G.fullRect :=
      mem_globalNoFlowSubmodule_iff_patchBubble.1
        (divOrthSubmodule_le_globalNoFlowSubmodule G κ w Jcount (hVms hv_mem))
    have hu_v0_pb : uglo - v₀ ∈ patchBubbleSubmodule G G.fullRect :=
      (patchBubbleSubmodule G G.fullRect).sub_mem (mixedDarcyVel_mem_patchBubble G G.fullRect κ F')
        (mem_globalNoFlowSubmodule_iff_patchBubble.1
          (divOrthSubmodule_le_globalNoFlowSubmodule G κ w Jcount (hVms hv₀_mem)))
    have hδv_pb : δv ∈ patchBubbleSubmodule G G.fullRect :=
      mem_globalNoFlowSubmodule_iff_patchBubble.1
        (divOrthSubmodule_le_globalNoFlowSubmodule G κ w Jcount (hVms hδv_mem))
    rw [← G.fullRect_cells, bFormOn_zeroMeanProj_of_mem_patchBubble hδv_pb,
      bFormOn_zeroMeanProj_of_mem_patchBubble hu_v0_pb, G.fullRect_cells] at htq
    have hF' : rectIntegral G G.fullRect F' = 0 := by
      rw [show F' = sProjSource G κ w Jcount F from rfl, rectIntegral_sProjSource_eq hκ hw hJ F, hF]
    have hbu : bFormOn G G.fullCells uglo q = l2PressureFormOn G G.fullCells F q := by
      rw [← G.fullRect_cells, bFormOn_mixedDarcyVel_eq_of_zeroMean hκ hF' q, G.fullRect_cells,
        l2PressureFormOn_sProjSource_eq_of_mem_auxPressure hκ hw F hq]
    have hbv_eq : bFormOn G G.fullCells δv q = bFormOn G G.fullCells (uglo - v₀) q := by linarith
    dsimp only [v]
    rw [bFormOn_add_left, hbv_eq, bFormOn_sub_left]
    linarith
  have hcea := darcyNormOn_globalCem_sub_le_of_isMixedCemGalerkinSol hκ hw hVms hsol hv_mem hbv
  have hdiff_v : darcyNormOn G G.fullCells κ (uglo - v) ≤
      G.coarseMeshSize / Real.sqrt (2 * Λ) * κInvL2Norm G κ F := by
    have htri := darcyNormOn_add_le G G.fullCells hκ (uglo - v₀) (-δv)
    have hneg : darcyNormOn G G.fullCells κ (-δv) = darcyNormOn G G.fullCells κ δv := by
      rw [darcyNormOn_def, darcyNormOn_def, darcyNormSqOn_eq, darcyNormSqOn_eq,
        darcyFormOn_neg_left, darcyFormOn_neg_right, neg_neg]
    have hvsub : uglo - v₀ + -δv = uglo - v := by dsimp only [v]; abel
    rw [hvsub, hneg] at htri
    have hd_g := darcyNormOn_le_graphNormOn G G.fullCells κ hw0 (uglo - v₀)
    have hcomb : darcyNormOn G G.fullCells κ (uglo - v) ≤
        (1 + 4 * oversamplingInfSupScale G κmin κmax Λ * Real.sqrt κmax / G.coarseMinWidth) *
          graphNormOn G G.fullCells κ w (uglo - v₀) :=
      htri.trans ((add_le_add hd_g hδv_le).trans_eq (by ring))
    have hg_eq : graphNormOn G G.fullCells κ w (uglo - v₀) ≤
        oversamplingDecayFactor G Λ ℓ * oversamplingAuxScale G κmin κmax Λ * κInvL2Norm G κ F := by
      have hg1 := graphNormOn_globalCemBasisVel_sub_localCemSumMap_le hℓ hκ hJ hpCem
      dsimp only at hg1
      rw [heq_vel hF] at hg1
      exact hg1.trans ((mul_le_mul_of_nonneg_left hs_le
        (oversamplingDecayFactor_nonneg G Λ ℓ)).trans_eq (by ring))
    have h1c : 0 ≤ 1 + 4 * oversamplingInfSupScale G κmin κmax Λ * Real.sqrt κmax /
        G.coarseMinWidth := by
      have := G.coarseMinWidth_pos
      have := (oversamplingInfSupScale_pos G hκmin_pos hκmax_pos hΛ).le
      positivity
    calc darcyNormOn G G.fullCells κ (uglo - v)
      _ ≤ _ := hcomb
      _ ≤ (1 + 4 * oversamplingInfSupScale G κmin κmax Λ * Real.sqrt κmax / G.coarseMinWidth) *
            (oversamplingDecayFactor G Λ ℓ * oversamplingAuxScale G κmin κmax Λ *
              κInvL2Norm G κ F) := mul_le_mul_of_nonneg_left hg_eq h1c
      _ = (oversamplingDecayFactor G Λ ℓ * oversamplingLocScale G κmin κmax Λ) *
            κInvL2Norm G κ F := by rw [oversamplingLocScale_def]; ring
      _ ≤ G.coarseMeshSize / Real.sqrt (2 * Λ) * κInvL2Norm G κ F :=
          mul_le_mul_of_nonneg_right hloc (κInvL2Norm_nonneg G κ F)
  have hloc_le : darcyNormOn G G.fullCells κ (uglo - ums) ≤
      G.coarseMeshSize / Real.sqrt (2 * Λ) * κInvL2Norm G κ F := hcea.trans hdiff_v
  have hglo_le := darcyNormOn_sub_globalCem_auxWeight_le hκ hJ F
  rw [← κInvL2Norm_def] at hglo_le
  have hpy := darcyNormSqOn_sub_eq_add_sub_globalCem hκ hw hJ hVms hF hsol
  have hsq1 : darcyNormSqOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F - uglo) ≤
      (G.coarseMeshSize / Real.sqrt (2 * Λ) * κInvL2Norm G κ F) ^ 2 := by
    rw [darcyNormSqOn_eq, ← sq_darcyNormOn G G.fullCells hκ]
    exact pow_le_pow_left₀ (darcyNormOn_nonneg _ _ _ _) hglo_le 2
  have hsq2 : darcyNormSqOn G G.fullCells κ (uglo - ums) ≤
      (G.coarseMeshSize / Real.sqrt (2 * Λ) * κInvL2Norm G κ F) ^ 2 := by
    rw [darcyNormSqOn_eq, ← sq_darcyNormOn G G.fullCells hκ]
    exact pow_le_pow_left₀ (darcyNormOn_nonneg _ _ _ _) hloc_le 2
  have htot : darcyNormSqOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F - ums) ≤
      (G.coarseMeshSize / Real.sqrt Λ * κInvL2Norm G κ F) ^ 2 := by
    calc darcyNormSqOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F - ums)
      _ ≤ (G.coarseMeshSize / Real.sqrt (2 * Λ) * κInvL2Norm G κ F) ^ 2 +
            (G.coarseMeshSize / Real.sqrt (2 * Λ) * κInvL2Norm G κ F) ^ 2 := by linarith
      _ = (G.coarseMeshSize / Real.sqrt Λ * κInvL2Norm G κ F) ^ 2 := by
          rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt (mul_pos zero_lt_two hΛ).le,
            Real.sq_sqrt hΛ.le]
          field_simp; ring
  rw [darcyNormSqOn_eq, ← sq_darcyNormOn G G.fullCells hκ] at htot
  exact le_of_sq_le_sq htot (mul_nonneg (div_nonneg G.coarseMeshSize_pos.le
    (Real.sqrt_nonneg _)) (κInvL2Norm_nonneg G κ F))

/-- $L^2(\Omega)$-source form of the contrast-free oversampled mixed CEM velocity error bound. -/
theorem darcyNormOn_sub_oversampledCem_le_l2 {G : NestedGrid2D} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {κ : P0Space G.fineN1 G.fineN2} {κmin κmax : ℝ} (hκmin_pos : 0 < κmin)
    (hκmin : ∀ p ∈ G.fullCells, κmin ≤ κ p.1 p.2) (hκmax_pos : 0 < κmax)
    (hκmax : ∀ p ∈ G.fullCells, κ p.1 p.2 ≤ κmax)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (hinf : oversamplingDecayFactor G (spectralGap G κ (auxWeight G κ) Jcount) ℓ *
        (2 * Real.sqrt κmax * oversamplingAuxScale G κmin κmax
          (spectralGap G κ (auxWeight G κ) Jcount) /
          (G.coarseMinWidth * Real.sqrt κmin)) ≤ 1 / 2)
    (hloc : oversamplingDecayFactor G (spectralGap G κ (auxWeight G κ) Jcount) ℓ *
        oversamplingLocScale G κmin κmax (spectralGap G κ (auxWeight G κ) Jcount) ≤
      G.coarseMeshSize / Real.sqrt (2 * spectralGap G κ (auxWeight G κ) Jcount))
    {F : P0Space G.fineN1 G.fineN2} (hF : rectIntegral G G.fullRect F = 0)
    {ums : RT0Space G.fineN1 G.fineN2} {pms : P0Space G.fineN1 G.fineN2}
    (hsol : IsMixedCemGalerkinSol G (oversampledCemSubmodule G ℓ κ (auxWeight G κ) Jcount)
      κ (auxWeight G κ) Jcount F ums pms) :
    darcyNormOn G G.fullCells κ (mixedDarcyVel G G.fullRect κ F - ums) ≤
      G.coarseMeshSize / Real.sqrt (spectralGap G κ (auxWeight G κ) Jcount) *
        (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells F := by
  have h1 := darcyNormOn_sub_oversampledCem_le hℓ hκmin_pos hκmin hκmax_pos hκmax hJ hinf hloc
    hF hsol
  have h2 := κInvL2Norm_le_inv_sqrt_mul_l2 hκmin_pos hκmin F
  have hnn : 0 ≤ G.coarseMeshSize / Real.sqrt (spectralGap G κ (auxWeight G κ) Jcount) :=
    div_nonneg G.coarseMeshSize_pos.le (Real.sqrt_nonneg _)
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hnn).trans_eq (by ring))

/-- Full-oversampling exactness: once `G.coarseN1 ≤ ℓ` and `G.coarseN2 ≤ ℓ`, the oversampled CEM
Galerkin velocity coincides with the global CEM velocity. -/
theorem oversampledCemGalerkinSol_eq_global_of_full {G : NestedGrid2D} {ℓ : ℕ}
    (h1 : G.coarseN1 ≤ ℓ) (h2 : G.coarseN2 ≤ ℓ) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {F : P0Space G.fineN1 G.fineN2} (hF : rectIntegral G G.fullRect F = 0)
    {u : RT0Space G.fineN1 G.fineN2} {p : P0Space G.fineN1 G.fineN2}
    (hsol : IsMixedCemGalerkinSol G (oversampledCemSubmodule G ℓ κ w Jcount) κ w Jcount F u p) :
    u = mixedDarcyVel G G.fullRect κ (sProjSource G κ w Jcount F) := by
  rw [oversampledCemSubmodule_eq_globalCemSubmodule_of_full h1 h2] at hsol
  exact eq_mixedDarcyVel_sProjSource_of_globalCemGalerkinSol hκ hw hJ hF hsol

/-- Sharpness at `ℓ = 0` (no oversampling): whenever there are at least two distinct coarse
blocks, there is a nonzero zero-mean coarse piecewise-constant pressure in `Q_ms ∩ Q_{h,0}(Ω)`
annihilated by `b(v, q)` for every `v ∈ oversampledCemSubmodule G 0 κ w Jcount`. -/
theorem oversampledCem_zero_annihilates_coarse_zeroMean {G : NestedGrid2D}
    (h2 : ∃ p₁ p₂ : Fin G.coarseN1 × Fin G.coarseN2, p₁ ≠ p₂)
    (κ w : P0Space G.fineN1 G.fineN2) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) :
    ∃ q ∈ auxPressureSubmodule G κ w Jcount ⊓ zeroMeanSubmodule G G.fullRect, q ≠ 0 ∧
      ∀ v ∈ oversampledCemSubmodule G 0 κ w Jcount, bFormOn G G.fullCells v q = 0 := by
  rcases h2 with ⟨p₁, p₂, hne⟩
  let A₁ := rectArea G (G.coarseRect p₁.1 p₁.2)
  let A₂ := rectArea G (G.coarseRect p₂.1 p₂.2)
  let q : P0Space G.fineN1 G.fineN2 :=
    A₂ • coarseIndicator G p₁.1 p₁.2 - A₁ • coarseIndicator G p₂.1 p₂.2
  have hmem_aux : q ∈ auxPressureSubmodule G κ w Jcount :=
    (auxPressureSubmodule G κ w Jcount).sub_mem
      ((auxPressureSubmodule G κ w Jcount).smul_mem _
        (coarseIndicator_mem_auxPressureSubmodule G p₁.1 p₁.2 κ w (hJ p₁.1 p₁.2)))
      ((auxPressureSubmodule G κ w Jcount).smul_mem _
        (coarseIndicator_mem_auxPressureSubmodule G p₂.1 p₂.2 κ w (hJ p₂.1 p₂.2)))
  have hci_one : ∀ (p : Fin G.coarseN1 × Fin G.coarseN2) {c : Fin G.fineN1 × Fin G.fineN2},
      c ∈ (G.coarseRect p.1 p.2).cells → coarseIndicator G p.1 p.2 c.1 c.2 = 1 := fun p c hc ↦ by
    rw [coarseIndicator_apply, ite_eq_left_iff.2 fun h ↦ absurd hc h]
  have hci_zero : ∀ (p : Fin G.coarseN1 × Fin G.coarseN2) {c : Fin G.fineN1 × Fin G.fineN2},
      c ∉ (G.coarseRect p.1 p.2).cells → coarseIndicator G p.1 p.2 c.1 c.2 = 0 := fun p c hc ↦ by
    rw [coarseIndicator_apply, ite_eq_right_iff.2 fun h ↦ absurd h hc]
  have hint_ci (p : Fin G.coarseN1 × Fin G.coarseN2) :
      rectIntegral G G.fullRect (coarseIndicator G p.1 p.2) =
        rectArea G (G.coarseRect p.1 p.2) := by
    rw [rectIntegral_def, G.fullRect_cells, ← G.biUnion_coarseRect_cells]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin G.coarseN1 × Fin G.coarseN2))
        (fun (x : Fin G.coarseN1 × Fin G.coarseN2) ↦ (G.coarseRect x.1 x.2).cells) :=
      fun x _ y _ hxy ↦ G.coarseRect_cells_disjoint hxy
    rw [Finset.sum_biUnion hdisj, Finset.sum_eq_single p
      (fun x _ hxp ↦ Finset.sum_eq_zero fun c hc ↦ by
        rw [hci_zero p (Finset.disjoint_left.1 (G.coarseRect_cells_disjoint hxp) hc), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hsum : ∑ c ∈ (G.coarseRect p.1 p.2).cells,
          G.cellArea c.1 c.2 * coarseIndicator G p.1 p.2 c.1 c.2 =
        ∑ c ∈ (G.coarseRect p.1 p.2).cells, G.cellArea c.1 c.2 :=
      Finset.sum_congr rfl fun c hc ↦ by rw [hci_one p hc, mul_one]
    rw [hsum, sum_cells_cellArea, rectArea_def]
  have hmem_zm : q ∈ zeroMeanSubmodule G G.fullRect := by
    refine mem_zeroMeanSubmodule_iff.2 ⟨mem_rectPressureSubmodule_iff.2 (fun _ _ h ↦ by simp at h),
      ?_⟩
    rw [show q = A₂ • coarseIndicator G p₁.1 p₁.2 - A₁ • coarseIndicator G p₂.1 p₂.2 from rfl,
      rectIntegral_sub, rectIntegral_smul, rectIntegral_smul, hint_ci p₁, hint_ci p₂]
    dsimp [A₁, A₂]; ring
  have hq_ne : q ≠ 0 := by
    intro h0
    let c₀ : Fin G.fineN1 × Fin G.fineN2 :=
      (G.fineColIdx p₁.1 ⟨0, G.subN1_pos⟩, G.fineRowIdx p₁.2 ⟨0, G.subN2_pos⟩)
    have hc1 : c₀ ∈ (G.coarseRect p₁.1 p₁.2).cells :=
      G.mem_coarseRect_fineIdx p₁.1 p₁.2 ⟨0, G.subN1_pos⟩ ⟨0, G.subN2_pos⟩
    have hc2 : c₀ ∉ (G.coarseRect p₂.1 p₂.2).cells :=
      Finset.disjoint_left.1 (G.coarseRect_cells_disjoint hne) hc1
    have hval := congrArg (fun f : P0Space G.fineN1 G.fineN2 ↦ f c₀.1 c₀.2) h0
    dsimp [q] at hval
    rw [hci_one p₁ hc1, hci_zero p₂ hc2, mul_one, mul_zero, sub_zero] at hval
    exact (rectArea_pos G (G.coarseRect p₂.1 p₂.2)).ne' hval
  refine ⟨q, ⟨hmem_aux, hmem_zm⟩, hq_ne, fun v hv ↦ ?_⟩
  rw [oversampledCemSubmodule_def, Submodule.mem_iSup] at hv
  let kerSub : Submodule ℝ (RT0Space G.fineN1 G.fineN2) :=
    { carrier := {v | bFormOn G G.fullCells v q = 0}
      zero_mem' := bFormOn_zero_left G G.fullCells q
      add_mem' := fun {a b} ha hb ↦ by
        change bFormOn G G.fullCells a q = 0 at ha
        change bFormOn G G.fullCells b q = 0 at hb
        change bFormOn G G.fullCells (a + b) q = 0
        rw [bFormOn_add_left, ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by
        change bFormOn G G.fullCells a q = 0 at ha
        change bFormOn G G.fullCells (c • a) q = 0
        rw [bFormOn_smul_left, ha, mul_zero] }
  change v ∈ kerSub
  refine hv kerSub fun x ↦ ?_
  rintro _ ⟨r, _, rfl⟩
  change bFormOn G G.fullCells (localCemBasisVel G x.1 x.2 0 κ w Jcount r) q = 0
  have hpb : localCemBasisVel G x.1 x.2 0 κ w Jcount r ∈
      patchBubbleSubmodule G (G.coarseRect x.1 x.2) := by
    rw [localCemBasisVel_def, ← G.patchRect_zero x.1 x.2]
    exact cemBasisVel_mem_patchBubble G (G.patchRect x.1 x.2 0) κ w Jcount r
  have hsub : (G.coarseRect x.1 x.2).cells ⊆ G.fullCells := fun _ _ ↦ by simp
  rw [bFormOn_eq_of_mem_patchBubble hsub hpb]
  let c₀ : ℝ := (if x = p₁ then A₂ else 0) - (if x = p₂ then A₁ else 0)
  have hq_const : ∀ d ∈ (G.coarseRect x.1 x.2).cells, q d.1 d.2 = c₀ := fun d hd ↦ by
    have hp_iff (y : Fin G.coarseN1 × Fin G.coarseN2) :
        coarseIndicator G y.1 y.2 d.1 d.2 = if x = y then 1 else 0 := by
      by_cases hxy : x = y
      · subst hxy; rw [hci_one x hd]; simp
      · rw [hci_zero y (Finset.disjoint_left.1 (G.coarseRect_cells_disjoint hxy) hd)]; simp [hxy]
    dsimp [q, c₀]
    rw [hp_iff p₁, hp_iff p₂]
    split_ifs <;> ring
  have hconst_b : bFormOn G (G.coarseRect x.1 x.2).cells
        (localCemBasisVel G x.1 x.2 0 κ w Jcount r) q =
      bFormOn G (G.coarseRect x.1 x.2).cells
        (localCemBasisVel G x.1 x.2 0 κ w Jcount r) (fun _ _ ↦ c₀) := by
    rw [bFormOn_def, bFormOn_def]
    exact Finset.sum_congr rfl fun d hd ↦ by rw [hq_const d hd]
  rw [hconst_b, bFormOn_const_eq_zero_of_mem_patchBubble hpb c₀]

end FiniteElement.MixedCEM
