/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
public import PaperLib.Analysis.Fourier.ClassicalKernels.PoissonHeat
public import PaperLib.Analysis.PDE.NeumannSemigroup.ContinuousSemigroup
public import PaperLib.Analysis.PDE.SchauderLayerFoundation.Defs
public import TauCeti.Analysis.PDE.HeatKernel.BoundedContinuous
public import TauCeti.Analysis.PDE.HeatKernel.UniformContinuous.Semigroup
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Semilinear Parabolic Fixed-Point Theory and Mild Duhamel Well-Posedness

Fixed-point and perturbation-stability theory on Banach spaces and scales, abstract short-time
semilinear Duhamel contraction for `C₀`-semigroups and singular smoothing families, and concrete
instantiations for the homogeneous Neumann semilinear heat equation on bounded Lipschitz domains,
whole-space Euclidean heat flows, and quadratic blow-up sharpness. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.IsMildC0SemigroupSol`: mild Duhamel solution
  predicate on `[0, T]` for `TauCeti.Semigroups.StronglyContinuousSemigroup E`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.continuousNemytskii`, `bcfNemytskii`: continuous
  and bounded-continuous Nemytskii superposition operators.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.IsMildNeumannSemilinearSol`: mild solution
  predicate in `C(closure Ω, ℝ)` for `∂_t u - Δ u = f(t, u)` with Neumann boundary condition.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.IsMildEuclidHeatSemilinearSol`: mild solution
  predicate in `BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ`.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.existsUnique_fixedPoint_of_clEquiv_lipschitz`,
  `dist_fixedPoint_le_of_clEquiv_lipschitz`: Banach-scale fixed-point existence and stability.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.existsUnique_duhamel_fixedPoint_of_c0Semigroup`,
  `existsUnique_smoothing_duhamel_fixedPoint`: short-time Duhamel contraction (`C₀` and `t^{-θ}`).
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.existsUnique_mildNeumannSemilinearSol`:
  short-time existence and uniqueness for the semilinear Neumann heat equation.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.existsUnique_euclidHeat_semilinear_mild`:
  short-time existence and uniqueness for the whole-space Euclidean semilinear heat equation.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.existsUnique_semilinearNeumann_quadratic_unitBall`,
  `not_exists_global_ode_quadratic_blowup`: quadratic unit-ball Neumann existence and blow-up.

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences 44, Springer, 1983, Chapter 6.
* D. Henry, *Geometric Theory of Semilinear Parabolic Equations*, Lecture Notes in Mathematics 840,
  Springer, 1981, Chapter 3.
* O. A. Ladyzhenskaya, V. A. Solonnikov, and N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, Translations of Mathematical Monographs 23, AMS, 1968.

## Tags

semilinear parabolic, Duhamel formula, Banach fixed point, contraction, Neumann heat, blow-up
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Bornology Filter MeasureTheory Metric Set Topology
open TopologicalSpace (Opens)
open scoped BoundedContinuousFunction Convolution ENNReal NNReal

/-! ### 1. Banach-Scale Equiv-Perturbation Fixed-Point and Stability Theory -/

section ClEquivFixedPoint

variable {E₁ E₀ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]

/-- **Banach fixed-point theorem for continuous linear equivalence perturbations** (inverse-side
initial defect formulation): if `L : E₁ ≃L[ℝ] E₀` with `E₁` complete, `N : E₁ → E₀` is
`K`-Lipschitz on `closedBall u₀ r` with `K * ‖L.symm‖ < 1`, and
`‖L.symm (N u₀) - u₀‖ ≤ (1 - K * ‖L.symm‖) * r`, then there exists a unique `u ∈ closedBall u₀ r`
solving `L u = N u`. -/
theorem existsUnique_fixedPoint_of_clEquiv_lipschitz_symm [CompleteSpace E₁]
    (L : E₁ ≃L[ℝ] E₀) (N : E₁ → E₀) (u₀ : E₁) {r : ℝ} (hr : 0 ≤ r)
    {K : ℝ≥0} (hN_lip : LipschitzOnWith K N (Metric.closedBall u₀ r))
    (hq_lt : (K : ℝ) * ‖(L.symm : E₀ →L[ℝ] E₁)‖ < 1)
    (hN_init : ‖L.symm (N u₀) - u₀‖ ≤
      (1 - (K : ℝ) * ‖(L.symm : E₀ →L[ℝ] E₁)‖) * r) :
    ∃! u : E₁, u ∈ Metric.closedBall u₀ r ∧ L u = N u := by
  let Sinv : E₀ →L[ℝ] E₁ := (L.symm : E₀ →L[ℝ] E₁)
  let q : ℝ≥0 := ‖Sinv‖₊ * K
  have hq1 : q < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, NNReal.coe_one, mul_comm]; exact hq_lt
  let Φ : E₁ → E₁ := fun u ↦ Sinv (N u)
  let B : Set E₁ := Metric.closedBall u₀ r
  have hΦ_lip : LipschitzOnWith q Φ B := Sinv.lipschitzWith.comp_lipschitzOnWith hN_lip
  have hΦ_maps : MapsTo Φ B B := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri : ‖Φ u - u₀‖ ≤ ‖Φ u - Φ u₀‖ + ‖Φ u₀ - u₀‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (Φ u - Φ u₀) (Φ u₀ - u₀)
    have h1 : ‖Φ u - Φ u₀‖ ≤ (q : ℝ) * r := by
      have hdist := hΦ_lip.dist_le_mul u hu u₀ (Metric.mem_closedBall_self hr)
      rw [dist_eq_norm, dist_eq_norm] at hdist
      have hu' : ‖u - u₀‖ ≤ r := by
        change u ∈ Metric.closedBall u₀ r at hu; rwa [Metric.mem_closedBall, dist_eq_norm] at hu
      exact hdist.trans (mul_le_mul_of_nonneg_left hu' q.coe_nonneg)
    have h2 : ‖Φ u₀ - u₀‖ ≤ (1 - (q : ℝ)) * r := by
      change ‖L.symm (N u₀) - u₀‖ ≤ (1 - ‖Sinv‖ * (K : ℝ)) * r
      rw [mul_comm ‖Sinv‖ (K : ℝ)]; exact hN_init
    linarith
  have hcontr : ContractingWith q (hΦ_maps.restrict Φ B B) :=
    ⟨hq1, LipschitzWith.of_dist_le_mul fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ hΦ_lip.dist_le_mul u hu v hv⟩
  obtain ⟨u, hu_mem, hu_fix, _⟩ := hcontr.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hΦ_maps (Metric.mem_closedBall_self hr)
    (edist_ne_top u₀ (Φ u₀))
  refine ⟨u, ⟨hu_mem, by calc L u = L (Sinv (N u)) := congrArg L hu_fix.eq.symm
    _ = N u := L.apply_symm_apply (N u)⟩, fun v ⟨hv_mem, hv_eq⟩ ↦ ?_⟩
  have hv_fix : Φ v = v := by
    change Sinv (N v) = v
    calc Sinv (N v) = Sinv (L v) := congrArg Sinv hv_eq.symm
      _ = v := L.symm_apply_apply v
  have hdist : dist v u ≤ (q : ℝ) * dist v u := by
    simpa only [hv_fix, hu_fix.eq] using hΦ_lip.dist_le_mul v hv_mem u hu_mem
  have hq_nn : (q : ℝ) < 1 := by exact_mod_cast hq1
  exact dist_eq_zero.mp (le_antisymm (by nlinarith [dist_nonneg (x := v) (y := u)]) dist_nonneg)

/-- **Banach fixed-point theorem for continuous linear equivalence perturbations**: given
`L : E₁ ≃L[ℝ] E₀` with `E₁` complete and `N : E₁ → E₀` `K`-Lipschitz on `closedBall u₀ r` with
`K * ‖L.symm‖ < 1` and `‖N u₀ - L u₀‖ ≤ (1 - K * ‖L.symm‖) * r / max ‖L.symm‖ 1`,
there exists a unique `u ∈ closedBall u₀ r` solving `L u = N u`. -/
theorem existsUnique_fixedPoint_of_clEquiv_lipschitz [CompleteSpace E₁]
    (L : E₁ ≃L[ℝ] E₀) (N : E₁ → E₀) (u₀ : E₁) {r : ℝ} (hr : 0 ≤ r)
    {K : ℝ≥0} (hN_lip : LipschitzOnWith K N (Metric.closedBall u₀ r))
    (hq_lt : (K : ℝ) * ‖(L.symm : E₀ →L[ℝ] E₁)‖ < 1)
    (hN_init : ‖N u₀ - L u₀‖ ≤
      (1 - (K : ℝ) * ‖(L.symm : E₀ →L[ℝ] E₁)‖) * r / max ‖(L.symm : E₀ →L[ℝ] E₁)‖ 1) :
    ∃! u : E₁, u ∈ Metric.closedBall u₀ r ∧ L u = N u := by
  let Sinv : E₀ →L[ℝ] E₁ := (L.symm : E₀ →L[ℝ] E₁)
  have hdiv : ‖Sinv‖ / max ‖Sinv‖ 1 ≤ 1 :=
    (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).mpr (le_max_left _ _)
  have h1q : 0 ≤ (1 - (K : ℝ) * ‖Sinv‖) * r := mul_nonneg (sub_nonneg.mpr hq_lt.le) hr
  refine existsUnique_fixedPoint_of_clEquiv_lipschitz_symm L N u₀ hr hN_lip hq_lt ?_
  change ‖Sinv (N u₀) - u₀‖ ≤ _
  calc ‖Sinv (N u₀) - u₀‖ = ‖Sinv (N u₀ - L u₀)‖ := by
        rw [map_sub, show Sinv (L u₀) = u₀ from L.symm_apply_apply u₀]
    _ ≤ ‖Sinv‖ * ‖N u₀ - L u₀‖ := Sinv.le_opNorm _
    _ ≤ ‖Sinv‖ * ((1 - (K : ℝ) * ‖Sinv‖) * r / max ‖Sinv‖ 1) :=
        mul_le_mul_of_nonneg_left hN_init (norm_nonneg _)
    _ = (‖Sinv‖ / max ‖Sinv‖ 1) * ((1 - (K : ℝ) * ‖Sinv‖) * r) := by ring
    _ ≤ 1 * ((1 - (K : ℝ) * ‖Sinv‖) * r) := mul_le_mul_of_nonneg_right hdiv h1q
    _ = (1 - (K : ℝ) * ‖Sinv‖) * r := one_mul _

/-- **Quantitative Lipschitz stability of fixed points** for `L u = N u` under perturbation of the
nonlinear map `N`: if `L u₁ = N₁ u₁` and `L u₂ = N₂ u₂` in `s`, with `N₁` `K`-Lipschitz on `s`
and `K * ‖L.symm‖ < 1`, then
`dist u₁ u₂ ≤ ‖L.symm‖ * dist (N₁ u₂) (N₂ u₂) / (1 - K * ‖L.symm‖)`. -/
theorem dist_fixedPoint_le_of_clEquiv_lipschitz
    (L : E₁ ≃L[ℝ] E₀) {N₁ N₂ : E₁ → E₀} {s : Set E₁} {K : ℝ≥0}
    (hN₁_lip : LipschitzOnWith K N₁ s) (hq_lt : (K : ℝ) * ‖(L.symm : E₀ →L[ℝ] E₁)‖ < 1)
    {u₁ u₂ : E₁} (hu₁ : u₁ ∈ s) (hu₂ : u₂ ∈ s) (hfix₁ : L u₁ = N₁ u₁) (hfix₂ : L u₂ = N₂ u₂) :
    dist u₁ u₂ ≤ ‖(L.symm : E₀ →L[ℝ] E₁)‖ * dist (N₁ u₂) (N₂ u₂) /
      (1 - (K : ℝ) * ‖(L.symm : E₀ →L[ℝ] E₁)‖) := by
  let Sinv : E₀ →L[ℝ] E₁ := (L.symm : E₀ →L[ℝ] E₁)
  have hsub : u₁ - u₂ = Sinv (N₁ u₁ - N₁ u₂) + Sinv (N₁ u₂ - N₂ u₂) := by
    rw [← map_add, sub_add_sub_cancel, map_sub, ← hfix₁, ← hfix₂,
      show Sinv (L u₁) = u₁ from L.symm_apply_apply u₁,
      show Sinv (L u₂) = u₂ from L.symm_apply_apply u₂]
  have h1 : ‖Sinv (N₁ u₁ - N₁ u₂)‖ ≤ ‖Sinv‖ * ((K : ℝ) * dist u₁ u₂) :=
    (Sinv.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (by simpa only [dist_eq_norm] using hN₁_lip.dist_le_mul u₁ hu₁ u₂ hu₂) (norm_nonneg _))
  have h2 : ‖Sinv (N₁ u₂ - N₂ u₂)‖ ≤ ‖Sinv‖ * dist (N₁ u₂) (N₂ u₂) := by
    rw [dist_eq_norm]; exact Sinv.le_opNorm _
  have hdist : dist u₁ u₂ ≤ ‖Sinv‖ * ((K : ℝ) * dist u₁ u₂) + ‖Sinv‖ * dist (N₁ u₂) (N₂ u₂) :=
    (by rw [dist_eq_norm, hsub] : dist u₁ u₂ = _).trans_le
      ((norm_add_le _ _).trans (add_le_add h1 h2))
  rw [le_div_iff₀ (sub_pos.mpr hq_lt)]; linarith

end ClEquivFixedPoint

/-! ### 2. Abstract Semilinear Parabolic Duhamel Contraction on `C([0, T], E)` -/

section AbstractDuhamel

/-- Predicate characterizing a continuous mild solution `u : C(Set.Icc 0 T, E)` on `[0, T]`
(`0 ≤ T`) for a strongly continuous semigroup `S` on `E`, forcing `F : ℝ → E → E`, and initial
datum `u₀ : E`. -/
def IsMildC0SemigroupSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E) (F : ℝ → E → E) (u₀ : E)
    (T : ℝ) (hT : 0 ≤ T) (u : C(Set.Icc (0 : ℝ) T, E)) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) T,
    u t = S.realOperator t.1 u₀ +
      ∫ s in (0 : ℝ)..t.1, S.realOperator (t.1 - s) (F s (u (Set.projIcc 0 T hT s)))

/-- Logical equivalence unfolding `IsMildC0SemigroupSol`. -/
theorem isMildC0SemigroupSol_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E) (F : ℝ → E → E) (u₀ : E)
    (T : ℝ) (hT : 0 ≤ T) (u : C(Set.Icc (0 : ℝ) T, E)) :
    IsMildC0SemigroupSol S F u₀ T hT u ↔
      ∀ t : Set.Icc (0 : ℝ) T,
        u t = S.realOperator t.1 u₀ +
          ∫ s in (0 : ℝ)..t.1,
            S.realOperator (t.1 - s) (F s (u (Set.projIcc 0 T hT s))) :=
  Iff.rfl

/-- Evaluating a mild solution at `t = 0` recovers the initial datum `u₀`. -/
theorem IsMildC0SemigroupSol.apply_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup E} {F : ℝ → E → E} {u₀ : E}
    {T : ℝ} {hT : 0 ≤ T} {u : C(Set.Icc (0 : ℝ) T, E)}
    (hu : IsMildC0SemigroupSol S F u₀ T hT u) :
    u ⟨0, left_mem_Icc.mpr hT⟩ = u₀ := by
  simpa using hu ⟨0, left_mem_Icc.mpr hT⟩

section DuhamelFixedPoint

private lemma integrableOn_Ioo_rpow {θ a b : ℝ} (hθ : θ < 1) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ (-θ)) (Set.Ioo a b) volume := by
  rcases le_or_gt a b with _hab | hab
  · exact ((intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b)
      (by linarith : (-1 : ℝ) < -θ)).1).mono_set Ioo_subset_Ioc_self
  · rw [Set.Ioo_eq_empty (not_lt.mpr hab.le)]; exact integrableOn_empty

private lemma integrableOn_singular_duhamel_shift {E₁ E₀ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (S₀₁ : ℝ → E₀ →L[ℝ] E₁) {M₁ θ T : ℝ} (hM₁ : 0 ≤ M₁) (hθ1 : θ < 1)
    (hS_cont : ContinuousOn (fun p : ℝ × E₀ ↦ S₀₁ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ))
    (hS_bd : ∀ τ ∈ Set.Ioc 0 T, ‖S₀₁ τ‖ ≤ M₁ * τ ^ (-θ))
    {g : ℝ → E₀} {t a b : ℝ} (_ht₀ : 0 ≤ t) (htT : t ≤ T)
    (hg_cont : ContinuousOn g (Set.Icc 0 t)) (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ t) :
    IntegrableOn (fun τ ↦ S₀₁ τ (g (t - τ))) (Set.Ioo a b) volume := by
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hmaps_g : MapsTo (fun τ : ℝ ↦ t - τ) (Set.Ioo a b) (Set.Icc 0 t) :=
    fun τ hτ ↦ ⟨sub_nonneg.mpr (hτ.2.le.trans hb), sub_le_self t (ha.trans hτ.1.le)⟩
  have hcont_seg : ContinuousOn (fun τ ↦ S₀₁ τ (g (t - τ))) (Set.Ioo a b) := hS_cont.comp
    (continuousOn_id.prodMk (hg_cont.comp (continuous_const.sub
      continuous_id).continuousOn hmaps_g)) fun τ hτ ↦ ⟨ha.trans_lt hτ.1, mem_univ _⟩
  refine ((integrableOn_Ioo_rpow hθ1).const_mul (M₁ * Mg)).mono'
    (hcont_seg.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  calc ‖S₀₁ τ (g (t - τ))‖ ≤ ‖S₀₁ τ‖ * ‖g (t - τ)‖ := (S₀₁ τ).le_opNorm _
    _ ≤ (M₁ * τ ^ (-θ)) * Mg :=
      mul_le_mul (hS_bd τ ⟨ha.trans_lt hτ.1, (hτ.2.le.trans hb).trans htT⟩)
        (hMg _ (hmaps_g hτ)) (norm_nonneg _)
          (mul_nonneg hM₁ (Real.rpow_nonneg (ha.trans hτ.1.le) _))
    _ = M₁ * Mg * τ ^ (-θ) := by ring

private lemma intervalIntegrable_singular_duhamel {E₁ E₀ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (S₀₁ : ℝ → E₀ →L[ℝ] E₁) {M₁ θ T : ℝ} (hM₁ : 0 ≤ M₁) (hθ1 : θ < 1)
    (hS_cont : ContinuousOn (fun p : ℝ × E₀ ↦ S₀₁ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ))
    (hS_bd : ∀ τ ∈ Set.Ioc 0 T, ‖S₀₁ τ‖ ≤ M₁ * τ ^ (-θ))
    {g : ℝ → E₀} (hg_cont : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ S₀₁ (t - s) (g s)) volume 0 t := by
  have hint_shift : IntervalIntegrable (fun τ ↦ S₀₁ τ (g (t - τ))) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr (integrableOn_singular_duhamel_shift
      S₀₁ hM₁ hθ1 hS_cont hS_bd ht.1 ht.2 (hg_cont.mono (Icc_subset_Icc_right ht.2)) le_rfl ht.1
      le_rfl)
  simpa [sub_zero, sub_sub_cancel] using (hint_shift.comp_sub_left t).symm

private lemma norm_integral_singular_duhamel_le {E₁ E₀ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (S₀₁ : ℝ → E₀ →L[ℝ] E₁) {M₁ θ T : ℝ} (hM₁ : 0 ≤ M₁) (hθ1 : θ < 1)
    (hS_cont : ContinuousOn (fun p : ℝ × E₀ ↦ S₀₁ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ))
    (hS_bd : ∀ τ ∈ Set.Ioc 0 T, ‖S₀₁ τ‖ ≤ M₁ * τ ^ (-θ))
    {g : ℝ → E₀} {t a b : ℝ} (ht₀ : 0 ≤ t) (htT : t ≤ T)
    (hg_cont : ContinuousOn g (Set.Icc 0 t)) {C : ℝ} (hC : ∀ s ∈ Set.Icc 0 t, ‖g s‖ ≤ C)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    ‖∫ τ in a..b, S₀₁ τ (g (t - τ))‖ ≤ M₁ * C * (b ^ (1 - θ) - a ^ (1 - θ)) / (1 - θ) := by
  have hint := integrableOn_singular_duhamel_shift
    S₀₁ hM₁ hθ1 hS_cont hS_bd ht₀ htT hg_cont ha hab hb
  have h1 : ‖∫ τ in a..b, S₀₁ τ (g (t - τ))‖ ≤ ∫ τ in Set.Ioo a b, M₁ * C * τ ^ (-θ) := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint.norm
      ((integrableOn_Ioo_rpow hθ1).const_mul (M₁ * C)) measurableSet_Ioo fun τ hτ ↦ ?_)
    calc ‖S₀₁ τ (g (t - τ))‖ ≤ ‖S₀₁ τ‖ * ‖g (t - τ)‖ := (S₀₁ τ).le_opNorm _
      _ ≤ (M₁ * τ ^ (-θ)) * C := mul_le_mul
          (hS_bd τ ⟨ha.trans_lt hτ.1, (hτ.2.le.trans hb).trans htT⟩)
          (hC _ ⟨sub_nonneg.mpr (hτ.2.le.trans hb), sub_le_self t (ha.trans hτ.1.le)⟩)
          (norm_nonneg _) (mul_nonneg hM₁ (Real.rpow_nonneg (ha.trans hτ.1.le) _))
      _ = M₁ * C * τ ^ (-θ) := by ring
  refine h1.trans_eq ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, _root_.integral_rpow (Or.inl (by linarith)),
    show -θ + 1 = 1 - θ by ring]
  ring

private lemma continuousOn_singular_duhamel {E₁ E₀ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (S₀₁ : ℝ → E₀ →L[ℝ] E₁) {M₁ θ T : ℝ} (hM₁ : 0 ≤ M₁) (hθ1 : θ < 1) (hT : 0 ≤ T)
    (hS_cont : ContinuousOn (fun p : ℝ × E₀ ↦ S₀₁ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ))
    (hS_bd : ∀ τ ∈ Set.Ioc 0 T, ‖S₀₁ τ‖ ≤ M₁ * τ ^ (-θ))
    {g : ℝ → E₀} (hg_cont : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, S₀₁ (t - s) (g s)) (Set.Icc 0 T) := by
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hMg_nn : 0 ≤ Mg := (norm_nonneg (g 0)).trans (hMg 0 (left_mem_Icc.mpr hT))
  have hI_eq : ∀ t ∈ Set.Icc 0 T,
      (∫ s in (0 : ℝ)..t, S₀₁ (t - s) (g s)) = ∫ τ in (0 : ℝ)..t, S₀₁ τ (g (t - τ)) := fun t _ ↦ by
    simpa [sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun τ : ℝ ↦ S₀₁ τ (g (t - τ))) t (a := 0) (b := t)
  have hint_seg : ∀ {t a b : ℝ}, t ∈ Set.Icc 0 T → 0 ≤ a → a ≤ b → b ≤ t →
      IntervalIntegrable (fun τ ↦ S₀₁ τ (g (t - τ))) volume a b := fun {t a b} ht ha hab hb ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (integrableOn_singular_duhamel_shift S₀₁ hM₁ hθ1 hS_cont hS_bd ht.1 ht.2
        (hg_cont.mono (Icc_subset_Icc_right ht.2)) ha hab hb)
  have hdiff_bound : ∀ t₁ t₂ : ℝ, t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → t₁ ≤ t₂ →
      ∀ ε' : ℝ, 0 ≤ ε' →
      (∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T, dist s₁ s₂ ≤ t₂ - t₁ → ‖g s₁ - g s₂‖ ≤ ε') →
      ‖(∫ s in (0 : ℝ)..t₂, S₀₁ (t₂ - s) (g s)) -
          ∫ s in (0 : ℝ)..t₁, S₀₁ (t₁ - s) (g s)‖ ≤
        M₁ * Mg / (1 - θ) * (t₂ ^ (1 - θ) - t₁ ^ (1 - θ)) +
          M₁ * (T ^ (1 - θ) / (1 - θ)) * ε' := by
    intro t₁ t₂ ht₁ ht₂ h12 ε' _ hε'
    rw [hI_eq t₂ ht₂, hI_eq t₁ ht₁]
    have hint1 := hint_seg ht₂ le_rfl ht₁.1 h12
    have hint2 := hint_seg ht₂ ht₁.1 h12 le_rfl
    have hint3 := hint_seg ht₁ le_rfl ht₁.1 le_rfl
    have hsplit : (∫ τ in (0 : ℝ)..t₂, S₀₁ τ (g (t₂ - τ))) -
        (∫ τ in (0 : ℝ)..t₁, S₀₁ τ (g (t₁ - τ))) =
        (∫ τ in t₁..t₂, S₀₁ τ (g (t₂ - τ))) +
          ∫ τ in (0 : ℝ)..t₁, S₀₁ τ (g (t₂ - τ) - g (t₁ - τ)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_right_comm,
        add_comm (∫ τ in t₁..t₂, _), ← intervalIntegral.integral_sub hint1 hint3]
      exact congrArg (fun x ↦ x + ∫ τ in t₁..t₂, S₀₁ τ (g (t₂ - τ)))
        (intervalIntegral.integral_congr fun τ _ ↦
          (map_sub (S₀₁ τ) (g (t₂ - τ)) (g (t₁ - τ))).symm)
    rw [hsplit]
    have hterm1 : ‖∫ τ in t₁..t₂, S₀₁ τ (g (t₂ - τ))‖ ≤
        M₁ * Mg / (1 - θ) * (t₂ ^ (1 - θ) - t₁ ^ (1 - θ)) := by
      have h := norm_integral_singular_duhamel_le S₀₁ hM₁ hθ1 hS_cont hS_bd ht₂.1 ht₂.2
        (hg_cont.mono (Icc_subset_Icc_right ht₂.2))
        (fun s hs ↦ hMg s (Icc_subset_Icc_right ht₂.2 hs)) ht₁.1 h12 le_rfl
      linarith [show M₁ * Mg * (t₂ ^ (1 - θ) - t₁ ^ (1 - θ)) / (1 - θ) =
        M₁ * Mg / (1 - θ) * (t₂ ^ (1 - θ) - t₁ ^ (1 - θ)) by ring]
    let dg : ℝ → E₀ := fun s ↦ g (s + (t₂ - t₁)) - g s
    have hdg_cont : ContinuousOn dg (Set.Icc 0 t₁) :=
      (hg_cont.comp (continuousOn_id.add continuousOn_const) fun s hs ↦
        ⟨by dsimp; linarith [hs.1, h12], by dsimp; linarith [hs.2, ht₂.2]⟩).sub
        (hg_cont.mono (Icc_subset_Icc_right ht₁.2))
    have hdg_bd : ∀ s ∈ Set.Icc 0 t₁, ‖dg s‖ ≤ ε' := fun s hs ↦ by
      refine hε' (s + (t₂ - t₁)) ⟨by linarith [hs.1, h12], by linarith [hs.2, ht₂.2]⟩ s
        ⟨hs.1, hs.2.trans ht₁.2⟩ ?_
      rw [Real.dist_eq, show s + (t₂ - t₁) - s =
        t₂ - t₁ by ring, abs_of_nonneg (sub_nonneg.mpr h12)]
    have hterm2 : ‖∫ τ in (0 : ℝ)..t₁, S₀₁ τ (g (t₂ - τ) - g (t₁ - τ))‖ ≤
        M₁ * (T ^ (1 - θ) / (1 - θ)) * ε' := by
      rw [show (fun τ ↦ S₀₁ τ (g (t₂ - τ) - g (t₁ - τ))) = fun τ ↦ S₀₁ τ (dg (t₁ - τ)) from
        funext fun τ ↦ by simp only [dg, show t₁ - τ + (t₂ - t₁) = t₂ - τ by ring]]
      have h := norm_integral_singular_duhamel_le S₀₁ hM₁ hθ1 hS_cont hS_bd ht₁.1 ht₁.2
        hdg_cont hdg_bd le_rfl ht₁.1 le_rfl
      rw [Real.zero_rpow (sub_ne_zero.mpr hθ1.ne'), sub_zero] at h
      have hpow : t₁ ^ (1 - θ) ≤ T ^ (1 - θ) := Real.rpow_le_rpow ht₁.1 ht₁.2 (sub_pos.mpr hθ1).le
      calc ‖∫ τ in (0 : ℝ)..t₁, S₀₁ τ (dg (t₁ - τ))‖ ≤ M₁ * ε' * t₁ ^ (1 - θ) / (1 - θ) := h
        _ = M₁ * (t₁ ^ (1 - θ) / (1 - θ)) * ε' := by ring
        _ ≤ M₁ * (T ^ (1 - θ) / (1 - θ)) * ε' := by gcongr
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let C₁ : ℝ := M₁ * Mg / (1 - θ) + 1
  let C₂ : ℝ := M₁ * (T ^ (1 - θ) / (1 - θ)) + 1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr h1θ_pos.le)) (ε / (2 * C₁)) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont) (ε / (2 * C₂)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdt ↦ ?_⟩
  rw [dist_eq_norm]
  have hrpow_bd : |t ^ (1 - θ) - t₀ ^ (1 - θ)| ≤ ε / (2 * C₁) := by
    simpa only [Real.dist_eq, id_eq] using
      (hδ₁_uc t ht t₀ ht₀ (hdt.trans_le (min_le_left _ _))).le
  have ht2 : M₁ * (T ^ (1 - θ) / (1 - θ)) * (ε / (2 * C₂)) < ε / 2 := by
    have hlt2 := mul_lt_mul_of_pos_right (show M₁ * (T ^ (1 - θ) / (1 - θ)) < C₂ by
      dsimp only [C₂]; linarith) (by positivity : 0 < ε / (2 * C₂))
    have hcancel : C₂ * (ε / (2 * C₂)) = ε / 2 := by field_simp [hC₂.ne']
    linarith
  have hstep : ∀ {a b : ℝ}, a ∈ Set.Icc 0 T → b ∈ Set.Icc 0 T → a ≤ b →
      dist a b < δ₂ → |b ^ (1 - θ) - a ^ (1 - θ)| ≤ ε / (2 * C₁) →
      ‖(∫ s in (0 : ℝ)..b, S₀₁ (b - s) (g s)) - ∫ s in (0 : ℝ)..a, S₀₁ (a - s) (g s)‖ < ε := by
    intro a b ha hb hab hdab hrp
    have hg_bd : ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T, dist s₁ s₂ ≤ b - a →
        ‖g s₁ - g s₂‖ ≤ ε / (2 * C₂) := fun s₁ hs₁ s₂ hs₂ hs ↦ by
      have hlt : dist s₁ s₂ < δ₂ := hs.trans_lt (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at hdab; exact hdab)
      rw [← dist_eq_norm]; exact (hδ₂_uc s₁ hs₁ s₂ hs₂ hlt).le
    have hbound := hdiff_bound a b ha hb hab (ε / (2 * C₂)) (by positivity) hg_bd
    have ht1 : M₁ * Mg / (1 - θ) * (b ^ (1 - θ) - a ^ (1 - θ)) < ε / 2 := by
      have hle1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hrp)
        (div_nonneg (mul_nonneg hM₁ hMg_nn) h1θ_pos.le)
      have hlt1 := mul_lt_mul_of_pos_right (show M₁ * Mg / (1 - θ) < C₁ by
        dsimp only [C₁]; linarith) (by positivity : 0 < ε / (2 * C₁))
      have hcancel : C₁ * (ε / (2 * C₁)) = ε / 2 := by field_simp [hC₁.ne']
      linarith
    linarith
  rcases le_total t₀ t with hle | hle
  · exact hstep ht₀ ht hle (by rw [dist_comm]; exact hdt.trans_le (min_le_right _ _)) hrpow_bd
  · rw [norm_sub_rev]
    exact hstep ht ht₀ hle (hdt.trans_le (min_le_right _ _))
      (by rwa [← abs_neg, neg_sub] at hrpow_bd)

/-- **Smoothing-scale semilinear Duhamel contraction**: given a strongly continuous semigroup `S₁`
on a Banach space `E₁`, a smoothing operator family `S₀₁ : ℝ → (E₀ →L[ℝ] E₁)` satisfying
`‖S₀₁ τ‖ ≤ M₁ * τ ^ (-θ)` (`θ < 1`) on `(0, T₀]`, and a forcing `F : ℝ → E₁ → E₀` that is
jointly continuous and uniformly `K`-Lipschitz on `[0, T₀] × closedBall u₀ r`, there exists an
explicit `T ∈ (0, T₀]` and a unique continuous mild solution `u ∈ C([0, T], E₁)` remaining in
`closedBall u₀ r` and solving `u(t) = S₁(t) u₀ + ∫_0^t S₀₁(t - s) (F s (u s)) ds`. -/
theorem existsUnique_smoothing_duhamel_fixedPoint
    {E₁ E₀ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (S₁ : TauCeti.Semigroups.StronglyContinuousSemigroup E₁) (S₀₁ : ℝ → E₀ →L[ℝ] E₁)
    {M₁ θ : ℝ} (hM₁ : 0 ≤ M₁) (hθ1 : θ < 1)
    (F : ℝ → E₁ → E₀) (u₀ : E₁) {r T₀ : ℝ} (hr : 0 < r) (hT₀ : 0 < T₀) {K : ℝ≥0}
    (hS_cont : ContinuousOn (fun p : ℝ × E₀ ↦ S₀₁ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ))
    (hS_bd : ∀ τ ∈ Set.Ioc 0 T₀, ‖S₀₁ τ‖ ≤ M₁ * τ ^ (-θ))
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Metric.closedBall u₀ r))
    (hF_lip : ∀ t ∈ Set.Icc 0 T₀, LipschitzOnWith K (F t) (Metric.closedBall u₀ r)) :
    ∃ (T : ℝ) (hT : 0 < T), T ≤ T₀ ∧
      ∃! u : C(Set.Icc (0 : ℝ) T, E₁),
        (∀ t : Set.Icc (0 : ℝ) T, u t ∈ Metric.closedBall u₀ r) ∧
        ∀ t : Set.Icc (0 : ℝ) T,
          u t = S₁.realOperator t.1 u₀ +
            ∫ s in (0 : ℝ)..t.1, S₀₁ (t.1 - s) (F s (u (Set.projIcc 0 T hT.le s))) := by
  classical
  have hS_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖S₁.realOperator t u₀ - u₀‖ < r / 4 := by
    have h0 : S₁.realOperator 0 u₀ = u₀ := S₁.realOperator_zero_apply u₀
    simpa only [Metric.mem_ball, dist_eq_norm,
      h0] using ((S₁.continuous_realOperator_apply u₀).tendsto
      0).eventually (Metric.ball_mem_nhds _ (by linarith))
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.eventually_nhds_iff.mp hS_ev
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht ↦ ⟨ht, Metric.mem_closedBall_self hr.le⟩ :
      ContinuousOn (fun t ↦ F t u₀) (Set.Icc 0 T₀))
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 (left_mem_Icc.mpr hT₀.le))
  let M_F : ℝ := (K : ℝ) * r + M₀
  have hM_F_nn : 0 ≤ M_F := by positivity
  have hF_bd : ∀ t ∈ Set.Icc 0 T₀, ∀ u ∈ Metric.closedBall u₀ r, ‖F t u‖ ≤ M_F := fun t ht u hu ↦ by
    have h1 := (hF_lip t ht).dist_le_mul u hu u₀ (Metric.mem_closedBall_self hr.le)
    rw [dist_eq_norm, dist_eq_norm] at h1
    have hu' : ‖u - u₀‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hu
    have h4 : ‖F t u₀‖ ≤ M₀ := hM₀ t ht
    linarith [norm_le_insert' (F t u) (F t u₀), mul_le_mul_of_nonneg_left hu' K.coe_nonneg]
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  let denom : ℝ := (M₁ + 1) * (M_F + (K : ℝ) + 1)
  have hdenom_pos : 0 < denom := by positivity
  let a : ℝ := min 1 ((1 - θ) * min (r / 4) (1 / 2) / denom)
  have ha_pos : 0 < a :=
    lt_min zero_lt_one (div_pos (mul_pos h1θ_pos (lt_min (by linarith) (by norm_num))) hdenom_pos)
  let T : ℝ := min (min T₀ (δ₁ / 2)) (a ^ (1 - θ)⁻¹)
  have hT_pos : 0 < T := lt_min (lt_min hT₀ (half_pos hδ₁)) (Real.rpow_pos_of_pos ha_pos _)
  have hT_le_T₀ : T ≤ T₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hT_lt_δ₁ : T < δ₁ := by
    have h1 : T ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hT_bound : denom * (T ^ (1 - θ) / (1 - θ)) ≤ min (r / 4) (1 / 2) := by
    have hT_rpow : T ^ (1 - θ) ≤ a :=
      (Real.rpow_le_rpow hT_pos.le (min_le_right _ _) h1θ_pos.le).trans_eq
        (Real.rpow_inv_rpow ha_pos.le h1θ_pos.ne')
    calc denom * (T ^ (1 - θ) / (1 - θ))
        ≤ denom * (((1 - θ) * min (r / 4) (1 / 2) / denom) / (1 - θ)) := by
          gcongr; exact hT_rpow.trans (min_le_right _ _)
      _ = min (r / 4) (1 / 2) := by field_simp [hdenom_pos.ne', h1θ_pos.ne']
  have hM₁_F_T : M₁ * M_F * (T ^ (1 - θ) / (1 - θ)) ≤ r / 4 := by
    have h1 : M₁ * M_F ≤ denom := (mul_le_mul_of_nonneg_right (by linarith) hM_F_nn).trans
      (mul_le_mul_of_nonneg_left (by linarith [K.coe_nonneg]) (by positivity))
    exact (mul_le_mul_of_nonneg_right h1
      (div_nonneg (Real.rpow_nonneg hT_pos.le _) h1θ_pos.le)).trans
      (hT_bound.trans (min_le_left _ _))
  have hM₁_K_T : M₁ * (K : ℝ) * (T ^ (1 - θ) / (1 - θ)) ≤ 1 / 2 := by
    have h1 : M₁ * (K : ℝ) ≤ denom := (mul_le_mul_of_nonneg_right (by linarith) K.coe_nonneg).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    exact (mul_le_mul_of_nonneg_right h1
      (div_nonneg (Real.rpow_nonneg hT_pos.le _) h1θ_pos.le)).trans
      (hT_bound.trans (min_le_right _ _))
  have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT_pos.le⟩⟩
  let X := C(Set.Icc (0 : ℝ) T, E₁)
  let v₀ : X := ContinuousMap.const (Set.Icc (0 : ℝ) T) u₀
  have hS_bd_T : ∀ τ ∈ Set.Ioc 0 T, ‖S₀₁ τ‖ ≤ M₁ * τ ^ (-θ) :=
    fun τ hτ ↦ hS_bd τ ⟨hτ.1, hτ.2.trans hT_le_T₀⟩
  let clamp : ℝ → Set.Icc (0 : ℝ) T := Set.projIcc 0 T hT_pos.le
  let g_of : X → ℝ → E₀ := fun v s ↦ F s (v (clamp s))
  have hv_ball : ∀ v ∈ Metric.closedBall v₀ r, ∀ s : Set.Icc (0 : ℝ) T,
      v s ∈ Metric.closedBall u₀ r := fun v hv s ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact ((v - v₀).norm_coe_le_norm s).trans (by simpa only [Metric.mem_closedBall,
      dist_eq_norm] using hv)
  have hg_cont_in : ∀ v ∈ Metric.closedBall v₀ r, ContinuousOn (g_of v) (Set.Icc 0 T) := fun v hv ↦
    hF_cont.comp (continuousOn_id.prodMk (v.continuous.comp continuous_projIcc).continuousOn)
      fun s hs ↦ ⟨⟨hs.1, hs.2.trans hT_le_T₀⟩, hv_ball v hv (clamp s)⟩
  let N : X → X := fun v ↦
    if hv : v ∈ Metric.closedBall v₀ r then
      ⟨fun t ↦ S₁.realOperator t.1 u₀ + ∫ s in (0 : ℝ)..t.1, S₀₁ (t.1 - s) (g_of v s),
        ((S₁.continuous_realOperator_apply u₀).comp continuous_subtype_val).add
          ((continuousOn_singular_duhamel S₀₁ hM₁ hθ1 hT_pos.le hS_cont hS_bd_T
            (hg_cont_in v hv)).comp_continuous continuous_subtype_val fun t ↦ t.2)⟩
    else v₀
  have hN_apply : ∀ v ∈ Metric.closedBall v₀ r, ∀ t : Set.Icc (0 : ℝ) T,
      N v t = S₁.realOperator t.1 u₀ + ∫ s in (0 : ℝ)..t.1, S₀₁ (t.1 - s) (g_of v s) := by
    intro v hv t; simp only [N, hv, ↓reduceDIte]; rfl
  have hN_lip : LipschitzOnWith (1 / 2 : ℝ≥0) N (Metric.closedBall v₀ r) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro v₁ hv₁ v₂ hv₂
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    change ‖N v₁ t - N v₂ t‖ ≤ (1 / 2) * ‖v₁ - v₂‖
    rw [hN_apply v₁ hv₁ t, hN_apply v₂ hv₂ t, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_singular_duhamel S₀₁ hM₁ hθ1 hS_cont hS_bd_T (hg_cont_in v₁ hv₁) t.2)
        (intervalIntegrable_singular_duhamel S₀₁ hM₁ hθ1 hS_cont hS_bd_T (hg_cont_in v₂ hv₂) t.2)]
    rw [show (∫ s in (0 : ℝ)..t.1, S₀₁ (t.1 - s) (g_of v₁ s) - S₀₁ (t.1 - s) (g_of v₂ s)) =
        ∫ τ in (0 : ℝ)..t.1, S₀₁ τ (g_of v₁ (t.1 - τ) - g_of v₂ (t.1 - τ)) by
      rw [show (fun s ↦ S₀₁ (t.1 - s) (g_of v₁ s) - S₀₁ (t.1 - s) (g_of v₂ s)) =
          fun s ↦ S₀₁ (t.1 - s) (g_of v₁ s - g_of v₂ s) from funext fun s ↦ (map_sub _ _ _).symm]
      simpa [sub_zero, sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
        (fun τ : ℝ ↦ S₀₁ τ (g_of v₁ (t.1 - τ) - g_of v₂ (t.1 - τ))) t.1 (a := 0) (b := t.1)]
    have hdg_bd : ∀ s ∈ Set.Icc (0 : ℝ) t.1, ‖g_of v₁ s - g_of v₂ s‖ ≤ (K : ℝ) * ‖v₁ - v₂‖ :=
      fun s hs ↦ by
      have hlip := (hF_lip s ⟨hs.1, hs.2.trans (t.2.2.trans hT_le_T₀)⟩).dist_le_mul
        (v₁ (clamp s)) (hv_ball v₁ hv₁ (clamp s)) (v₂ (clamp s)) (hv_ball v₂ hv₂ (clamp s))
      rw [dist_eq_norm, dist_eq_norm] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left ((v₁ -
        v₂).norm_coe_le_norm (clamp s)) K.coe_nonneg)
    have hbd := norm_integral_singular_duhamel_le S₀₁ hM₁ hθ1 hS_cont hS_bd_T t.2.1 t.2.2
      ((hg_cont_in v₁ hv₁).sub (hg_cont_in v₂ hv₂) |>.mono (Icc_subset_Icc_right t.2.2))
      hdg_bd le_rfl t.2.1 le_rfl
    rw [Real.zero_rpow (sub_ne_zero.mpr hθ1.ne'), sub_zero] at hbd
    have hpow : t.1 ^ (1 - θ) ≤ T ^ (1 - θ) := Real.rpow_le_rpow t.2.1 t.2.2 h1θ_pos.le
    calc ‖∫ τ in (0 : ℝ)..t.1, S₀₁ τ (g_of v₁ (t.1 - τ) - g_of v₂ (t.1 - τ))‖
        ≤ M₁ * ((K : ℝ) * ‖v₁ - v₂‖) * t.1 ^ (1 - θ) / (1 - θ) := hbd
      _ = M₁ * (K : ℝ) * (t.1 ^ (1 - θ) / (1 - θ)) * ‖v₁ - v₂‖ := by ring
      _ ≤ M₁ * (K : ℝ) * (T ^ (1 - θ) / (1 - θ)) * ‖v₁ - v₂‖ := by gcongr
      _ ≤ (1 / 2) * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_right hM₁_K_T (norm_nonneg _)
  let L : X ≃L[ℝ] X := ContinuousLinearEquiv.refl ℝ X
  have hL_norm : ‖(L.symm : X →L[ℝ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hq_lt : ((1 / 2 : ℝ≥0) : ℝ) * ‖(L.symm : X →L[ℝ] X)‖ < 1 := by
    have h1 : ((1 / 2 : ℝ≥0) : ℝ) * ‖(L.symm : X →L[ℝ] X)‖ ≤ (1 / 2 : ℝ) * 1 := by gcongr; norm_num
    linarith
  have hN_init : ‖N v₀ - L v₀‖ ≤
      (1 - ((1 / 2 : ℝ≥0) : ℝ) * ‖(L.symm : X →L[ℝ] X)‖) * r / max ‖(L.symm : X →L[ℝ] X)‖ 1 := by
    have hv₀_mem : v₀ ∈ Metric.closedBall v₀ r := Metric.mem_closedBall_self hr.le
    have hnorm_v₀ : ‖N v₀ - v₀‖ ≤ r / 2 := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
      change ‖N v₀ t - v₀ t‖ ≤ r / 2; rw [hN_apply v₀ hv₀_mem t]
      have h1 : ‖S₁.realOperator t.1 u₀ - u₀‖ ≤ r / 4 := (hδ₁_bd (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]; exact t.2.2.trans_lt hT_lt_δ₁)).le
      have h2 : ‖∫ s in (0 : ℝ)..t.1, S₀₁ (t.1 - s) (g_of v₀ s)‖ ≤ r / 4 := by
        rw [show (∫ s in (0 : ℝ)..t.1, S₀₁ (t.1 - s) (g_of v₀ s)) =
            ∫ τ in (0 : ℝ)..t.1, S₀₁ τ (g_of v₀ (t.1 - τ)) by
          simpa [sub_zero] using intervalIntegral.integral_comp_sub_left
            (fun τ : ℝ ↦ S₀₁ τ (g_of v₀ (t.1 - τ))) t.1 (a := 0) (b := t.1)]
        have hbd := norm_integral_singular_duhamel_le S₀₁ hM₁ hθ1 hS_cont hS_bd_T t.2.1 t.2.2
          ((hg_cont_in v₀ hv₀_mem).mono (Icc_subset_Icc_right t.2.2))
          (fun s hs ↦ hF_bd s ⟨hs.1, hs.2.trans (t.2.2.trans hT_le_T₀)⟩ u₀
            (Metric.mem_closedBall_self hr.le)) le_rfl t.2.1 le_rfl
        rw [Real.zero_rpow (sub_ne_zero.mpr hθ1.ne'), sub_zero] at hbd
        have hpow : t.1 ^ (1 - θ) ≤ T ^ (1 - θ) := Real.rpow_le_rpow t.2.1 t.2.2 h1θ_pos.le
        calc ‖∫ τ in (0 : ℝ)..t.1, S₀₁ τ (g_of v₀ (t.1 - τ))‖
            ≤ M₁ * M_F * t.1 ^ (1 - θ) / (1 - θ) := hbd
          _ = M₁ * M_F * (t.1 ^ (1 - θ) / (1 - θ)) := by ring
          _ ≤ M₁ * M_F * (T ^ (1 - θ) / (1 - θ)) := by gcongr
          _ ≤ r / 4 := hM₁_F_T
      have htri : ‖S₁.realOperator t.1 u₀ +
          (∫ s in (0 : ℝ)..t.1, S₀₁ (t.1 - s) (g_of v₀ s)) - u₀‖ ≤
          ‖S₁.realOperator t.1 u₀ - u₀‖ + ‖∫ s in (0 : ℝ)..t.1, S₀₁ (t.1 - s) (g_of v₀ s)‖ := by
        rw [add_sub_right_comm]; exact norm_add_le _ _
      exact htri.trans (by linarith)
    have hr2 : r / 2 ≤ (1 - ((1 / 2 : ℝ≥0) : ℝ) * ‖(L.symm : X →L[ℝ] X)‖) * r := by
      have hle : ((1 / 2 : ℝ≥0) : ℝ) * ‖(L.symm : X →L[ℝ] X)‖ ≤ (1 / 2 : ℝ) * 1 := by
        gcongr; norm_num
      nlinarith
    rw [max_eq_right hL_norm, div_one]; exact hnorm_v₀.trans hr2
  obtain ⟨u, ⟨hu_mem, hu_fix⟩, hu_uniq⟩ :=
    existsUnique_fixedPoint_of_clEquiv_lipschitz L N v₀ hr.le hN_lip hq_lt hN_init
  refine ⟨T, hT_pos, hT_le_T₀, u, ⟨hv_ball u hu_mem, fun t ↦ ?_⟩, fun v ⟨hv_b, hv_eq⟩ ↦ ?_⟩
  · have h := congrArg (fun f : X ↦ f t) hu_fix; change u t =
    N u t at h; rwa [hN_apply u hu_mem t] at h
  · have hv_mem : v ∈ Metric.closedBall v₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine (ContinuousMap.norm_le _ hr.le).mpr fun t ↦ ?_
      change ‖v t - u₀‖ ≤ r; rw [← dist_eq_norm, ← Metric.mem_closedBall]; exact hv_b t
    exact hu_uniq v ⟨hv_mem, by ext t; change v t = N v t; rw [hN_apply v hv_mem t]; exact hv_eq t⟩

/-- **Short-time Duhamel contraction for `C₀`-semigroups**: given a strongly continuous semigroup
`S` on a Banach space `E`, an initial datum `u₀ : E`, and locally Lipschitz jointly continuous
forcing `F : ℝ → E → E` on `[0, T₀] × closedBall u₀ r`, there exists an explicit `T ∈ (0, T₀]` and
a unique continuous mild solution `u : C([0, T], E)` in `closedBall u₀ r` satisfying
`IsMildC0SemigroupSol S F u₀ T hT.le u`. -/
theorem existsUnique_duhamel_fixedPoint_of_c0Semigroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    (F : ℝ → E → E) (u₀ : E) {r T₀ : ℝ} (hr : 0 < r) (hT₀ : 0 < T₀) {K : ℝ≥0}
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc 0 T₀ ×ˢ Metric.closedBall u₀ r))
    (hF_lip : ∀ t ∈ Set.Icc 0 T₀, LipschitzOnWith K (F t) (Metric.closedBall u₀ r)) :
    ∃ (T : ℝ) (hT : 0 < T), T ≤ T₀ ∧
      ∃! u : C(Set.Icc (0 : ℝ) T, E),
        (∀ t : Set.Icc (0 : ℝ) T, u t ∈ Metric.closedBall u₀ r) ∧
        IsMildC0SemigroupSol S F u₀ T hT.le u := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let M₁ : ℝ := M * Real.exp (max ω 0 * T₀)
  have hM₁ : 0 ≤ M₁ := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  have hS_cont : ContinuousOn (fun p : ℝ × E ↦ S.realOperator p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) :=
    S.continuousOn_realOperator_apply continuous_fst.continuousOn continuous_snd.continuousOn
  have hS_bd : ∀ τ ∈ Set.Ioc 0 T₀, ‖S.realOperator τ‖ ≤ M₁ * τ ^ (-(0 : ℝ)) := fun τ hτ ↦ by
    rw [neg_zero, Real.rpow_zero, mul_one]
    exact hb.norm_le_mul_exp_max_zero_mul_of_le hτ.1.le hτ.2
  obtain ⟨T, hT, hTT₀, u, hu, huniq⟩ :=
    existsUnique_smoothing_duhamel_fixedPoint S S.realOperator hM₁ zero_lt_one F u₀ hr hT₀
      hS_cont hS_bd hF_cont hF_lip
  refine ⟨T, hT, hTT₀, u, ⟨hu.1, (isMildC0SemigroupSol_iff ..).mpr hu.2⟩, fun v hv ↦ ?_⟩
  exact huniq v ⟨hv.1, (isMildC0SemigroupSol_iff ..).mp hv.2⟩

end DuhamelFixedPoint

section DuhamelUniqueness

private lemma eq_zero_of_le_mul_intervalIntegral {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Icc 0 T)) (hφ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ φ t)
    (hgron : ∀ t ∈ Set.Icc 0 T, φ t ≤ K * ∫ s in (0 : ℝ)..t, φ s) :
    ∀ t ∈ Set.Icc 0 T, φ t = 0 := by
  let lam : ℝ := 2 * K + 1
  have hlam : 0 < lam := by positivity
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * φ t
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hφ_cont
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hψ_cont
  have hM_nn : 0 ≤ ψ t₀ := mul_nonneg (Real.exp_nonneg _) (hφ_nn t₀ ht₀)
  have hφ_int : IntervalIntegrable φ volume 0 t₀ :=
    (hφ_cont.mono (by rw [uIcc_of_le ht₀.1]; exact Icc_subset_Icc_right ht₀.2)).intervalIntegrable
  have hexp_int : IntervalIntegrable (fun s : ℝ ↦ Real.exp (lam * s) * ψ t₀) volume 0 t₀ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 t₀
  have hpt : ∀ s ∈ Set.Icc 0 t₀, φ s ≤ Real.exp (lam * s) * ψ t₀ := fun s hs ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hmax ⟨hs.1,
      hs.2.trans ht₀.2⟩) (Real.exp_nonneg (lam * s))
    have hcancel : Real.exp (lam * s) * ψ s = φ s := by
      dsimp only [ψ]
      rw [← mul_assoc, ← Real.exp_add, show lam * s + -lam * s = 0 by ring, Real.exp_zero, one_mul]
    rwa [hcancel] at hmul
  have hint_exp : (∫ s in (0 : ℝ)..t₀, Real.exp (lam * s) * ψ t₀) =
      (Real.exp (lam * t₀) - 1) / lam * ψ t₀ := by
    rw [intervalIntegral.integral_mul_const]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t₀,
        HasDerivAt (fun r ↦ Real.exp (lam * r) / lam) (Real.exp (lam * s)) s := fun s _ ↦ by
      refine ((((hasDerivAt_id s).const_mul lam).exp).div_const lam).congr_deriv ?_
      simp only [id_eq]; field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.intervalIntegrable),
      mul_zero, Real.exp_zero, sub_div]
  have hle_t₀ : φ t₀ ≤ K * ((Real.exp (lam * t₀) - 1) / lam * ψ t₀) := (hgron t₀ ht₀).trans
    ((mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht₀.1 hφ_int hexp_int hpt)
      hK).trans_eq (by rw [hint_exp]))
  have hψ_le : ψ t₀ ≤ (K / lam) * ψ t₀ := by
    have hmul := mul_le_mul_of_nonneg_left hle_t₀ (Real.exp_nonneg (-lam * t₀))
    have hcancel : Real.exp (-lam * t₀) * (Real.exp (lam * t₀) - 1) ≤ 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, show -lam * t₀ + lam * t₀ = 0 by ring, Real.exp_zero]
      linarith [Real.exp_pos (-lam * t₀)]
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcancel (div_nonneg hK hlam.le)) hM_nn
    have hrhs : Real.exp (-lam * t₀) * (K * ((Real.exp (lam * t₀) - 1) / lam * ψ t₀)) =
        (K / lam) * (Real.exp (-lam * t₀) * (Real.exp (lam * t₀) - 1)) * ψ t₀ := by ring
    dsimp only [ψ] at hmul ⊢; linarith
  have hK_div : K / lam ≤ 1 / 2 := by rw [div_le_div_iff₀ hlam two_pos]; dsimp only [lam]; linarith
  have hM0 : ψ t₀ = 0 := le_antisymm (by nlinarith) hM_nn
  intro t ht
  exact le_antisymm
    (nonpos_of_mul_nonpos_right ((hmax ht).trans_eq hM0) (Real.exp_pos (-lam * t))) (hφ_nn t ht)

/-- **Grönwall uniqueness for `IsMildC0SemigroupSol`**: if `F` is locally Lipschitz on closed balls
uniformly for `t ∈ [0, T]` and `s ↦ F s (u s)` and `s ↦ F s (v s)` are continuous on `[0, T]`,
then any two mild solutions starting at the same `u₀` coincide. -/
theorem eq_of_isMildC0SemigroupSol_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup E} {F : ℝ → E → E} {u₀ : E}
    {T : ℝ} (hT : 0 ≤ T)
    (hF_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Set.Icc 0 T, LipschitzOnWith L (F t) (Metric.closedBall 0 R))
    {u v : C(Set.Icc (0 : ℝ) T, E)}
    (hu : IsMildC0SemigroupSol S F u₀ T hT u) (hv : IsMildC0SemigroupSol S F u₀ T hT v)
    (hFu : ContinuousOn (fun s ↦ F s (u (Set.projIcc 0 T hT s))) (Set.Icc 0 T))
    (hFv : ContinuousOn (fun s ↦ F s (v (Set.projIcc 0 T hT s))) (Set.Icc 0 T)) :
    u = v := by
  have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  obtain ⟨L, hL_lip⟩ := hF_lip (max ‖u‖ ‖v‖) (le_max_of_le_left (norm_nonneg u))
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let C : ℝ := M * Real.exp (max ω 0 * T)
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  let cl : ℝ → Set.Icc (0 : ℝ) T := Set.projIcc 0 T hT
  let φ : ℝ → ℝ := fun t ↦ ‖u (cl t) - v (cl t)‖
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := ((u.continuous.comp continuous_projIcc).sub
    (v.continuous.comp continuous_projIcc)).norm.continuousOn
  have hS_cont : ContinuousOn (fun p : ℝ × E ↦ S.realOperator p.1 p.2) (Set.Ici 0 ×ˢ Set.univ) :=
    S.continuousOn_realOperator_apply continuous_fst.continuousOn continuous_snd.continuousOn
  have hgron : ∀ t ∈ Set.Icc 0 T, φ t ≤ C * (L : ℝ) * ∫ s in (0 : ℝ)..t, φ s := fun t ht ↦ by
    have hcl_t : cl t = ⟨t, ht⟩ := Set.projIcc_of_mem hT ht
    have hsub_eq : u (cl t) - v (cl t) =
        ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F s (u (cl s)) - F s (v (cl s))) := by
      rw [hcl_t, hu ⟨t, ht⟩, hv ⟨t, ht⟩, add_sub_add_left_eq_sub]
      have hint : ∀ w : C(Set.Icc (0 : ℝ) T, E),
        ContinuousOn (fun s ↦ F s (w (cl s))) (Set.Icc 0 T) →
          IntervalIntegrable (fun s ↦ S.realOperator (t - s) (F s (w (cl s)))) volume 0 t :=
            fun w hFw ↦
        ((hS_cont.comp ((continuous_const.sub continuous_id).continuousOn.prodMk
          (hFw.mono (Icc_subset_Icc_right ht.2))) fun s hs ↦
            ⟨sub_nonneg.mpr hs.2, mem_univ _⟩).mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
      rw [← intervalIntegral.integral_sub (hint u hFu) (hint v hFv)]
      exact intervalIntegral.integral_congr fun s _ ↦ (map_sub _ _ _).symm
    have hint_l : IntervalIntegrable
        (fun s ↦ ‖S.realOperator (t - s) (F s (u (cl s)) - F s (v (cl s)))‖) volume 0 t :=
      (((hS_cont.comp ((continuous_const.sub continuous_id).continuousOn.prodMk
        ((hFu.sub hFv).mono (Icc_subset_Icc_right ht.2))) fun s hs ↦
          ⟨sub_nonneg.mpr hs.2,
            mem_univ _⟩).norm).mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
    have hint_r : IntervalIntegrable (fun s ↦ C * (L : ℝ) * φ s) volume 0 t :=
      ((hφ_cont.const_mul (C * (L : ℝ))).mono (by
        rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    calc φ t = ‖∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F s (u (cl s)) - F s (v (cl s)))‖ := by
          dsimp only [φ]; rw [hsub_eq]
      _ ≤ ∫ s in (0 : ℝ)..t, ‖S.realOperator (t - s) (F s (u (cl s)) - F s (v (cl s)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, C * (L : ℝ) * φ s :=
        intervalIntegral.integral_mono_on ht.1 hint_l hint_r fun s hs ↦ by
          have hS_le : ‖S.realOperator (t - s)‖ ≤ C :=
            hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2) (by linarith [hs.1, ht.2])
          have hFl := (hL_lip s ⟨hs.1, hs.2.trans ht.2⟩).dist_le_mul (u (cl s))
            (by rw [Metric.mem_closedBall, dist_zero_right]
                exact (u.norm_coe_le_norm (cl s)).trans (le_max_left _ _))
            (v (cl s))
            (by rw [Metric.mem_closedBall, dist_zero_right]
                exact (v.norm_coe_le_norm (cl s)).trans (le_max_right _ _))
          rw [dist_eq_norm, dist_eq_norm] at hFl
          calc ‖S.realOperator (t - s) (F s (u (cl s)) - F s (v (cl s)))‖
              ≤ ‖S.realOperator (t - s)‖ * ‖F s (u (cl s)) - F s (v (cl s))‖ :=
                (S.realOperator _).le_opNorm _
            _ ≤ C * ((L : ℝ) * φ s) := mul_le_mul hS_le hFl (norm_nonneg _) hC
            _ = C * (L : ℝ) * φ s := by ring
      _ = C * (L : ℝ) * ∫ s in (0 : ℝ)..t, φ s := intervalIntegral.integral_const_mul _ _
  have hzero := eq_zero_of_le_mul_intervalIntegral hT (mul_nonneg hC L.coe_nonneg)
    hφ_cont (fun _ _ ↦ norm_nonneg _) hgron
  ext ⟨t, ht⟩
  have hφ0 := hzero t ht; have hcl_t : cl t = ⟨t, ht⟩ := Set.projIcc_of_mem hT ht
  dsimp only [φ] at hφ0; rw [hcl_t] at hφ0; exact sub_eq_zero.mp (norm_eq_zero.mp hφ0)

end DuhamelUniqueness

end AbstractDuhamel

/-! ### 3. Shared Nemytskii Regularity and Semilinear Neumann Heat Equation -/

section NemytskiiHelpers

private lemma continuousOn_uncurry_of_timeCont_locLip {f : ℝ → ℝ → ℝ}
    (hf_cont : ∀ y : ℝ, Continuous (fun t ↦ f t y))
    (hf_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) R, LipschitzOnWith L (f t) (Metric.closedBall (0 : ℝ) R)) :
    ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, y₀⟩ ⟨_ht₀, _⟩ ε hε
  let R : ℝ := max (t₀ + 1) (|y₀| + 1)
  obtain ⟨L, hL⟩ := hf_lip R (le_trans (by positivity) (le_max_right _ _))
  obtain ⟨δ₁, hδ₁, hδ₁_c⟩ := Metric.continuous_iff.mp (hf_cont y₀) t₀ (ε / 2) (half_pos hε)
  let δ : ℝ := min (min δ₁ 1) (ε / (2 * ((L : ℝ) + 1)))
  refine ⟨δ, lt_min (lt_min hδ₁ zero_lt_one) (div_pos hε (by positivity)), fun ⟨t, y⟩ ⟨ht,
    _⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  have hdt : dist t t₀ < δ := (le_max_left _ _).trans_lt hdist
  have hdy : dist y y₀ < δ := (le_max_right _ _).trans_lt hdist
  have ht_mem : t ∈ Set.Icc (0 : ℝ) R := ⟨ht, by
    have : |t - t₀| < 1 := by
      simpa only [Real.dist_eq] using hdt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    linarith [(abs_lt.mp this).2, le_max_left (t₀ + 1) (|y₀| + 1)]⟩
  have hy_mem : y ∈ Metric.closedBall (0 : ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have h1 : |y - y₀| < 1 := by
      simpa only [Real.dist_eq] using hdy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h2 := abs_add_le y₀ (y - y₀); rw [add_sub_cancel] at h2
    linarith [le_max_right (t₀ + 1) (|y₀| + 1)]
  have hy₀_mem : y₀ ∈ Metric.closedBall (0 : ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    linarith [le_max_right (t₀ + 1) (|y₀| + 1)]
  have h1 : |f t y - f t y₀| ≤ (L : ℝ) * |y - y₀| := by
    simpa only [Real.dist_eq] using (hL t ht_mem).dist_le_mul y hy_mem y₀ hy₀_mem
  have h1_lt : |f t y - f t y₀| < ε / 2 := by
    have hdy' : |y - y₀| < ε / (2 * ((L : ℝ) + 1)) := by
      simpa only [Real.dist_eq] using hdy.trans_le (min_le_right _ _)
    calc |f t y - f t y₀| ≤ (L : ℝ) * |y - y₀| := h1
      _ ≤ ((L : ℝ) + 1) * |y - y₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < ((L : ℝ) + 1) * (ε / (2 * ((L : ℝ) + 1))) := mul_lt_mul_of_pos_left hdy' (by positivity)
      _ = ε / 2 := by field_simp [show (L : ℝ) + 1 ≠ 0 by positivity]
  have h2_lt : |f t y₀ - f t₀ y₀| < ε / 2 := by
    simpa only [Real.dist_eq] using
      hδ₁_c t (hdt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  dsimp only [Function.uncurry]; rw [Real.dist_eq]
  have htri := abs_add_le (f t y - f t y₀) (f t y₀ - f t₀ y₀)
  rw [sub_add_sub_cancel] at htri; linarith

private lemma abs_f_le_of_locLip {f : ℝ → ℝ → ℝ}
    (hf_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) R, LipschitzOnWith L (f t) (Metric.closedBall (0 : ℝ) R))
    {T₀ : ℝ} (hT₀ : 0 < T₀) {t M : ℝ} (ht : t ∈ Set.Icc 0 T₀) (_hM : 0 ≤ M) :
    ∃ C : ℝ, ∀ y : ℝ, |y| ≤ M → |f t y| ≤ C := by
  let R : ℝ := max T₀ M
  obtain ⟨L, hL⟩ := hf_lip R (le_trans hT₀.le (le_max_left _ _))
  refine ⟨(L : ℝ) * M + |f t 0|, fun y hy ↦ ?_⟩
  have hlip := (hL t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩).dist_le_mul y
    (by rw [Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs]; exact hy.trans (le_max_right _ _))
    0 (Metric.mem_closedBall_self (le_trans hT₀.le (le_max_left _ _)))
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at hlip
  have htri := abs_add_le (f t 0) (f t y - f t 0); rw [add_sub_cancel] at htri
  linarith [mul_le_mul_of_nonneg_left hy L.coe_nonneg]

private lemma nemytskii_lip_and_cont_of_eval
    {X : Type*} [NormedAddCommGroup X] {α : Type*}
    (eval : X → α → ℝ) (heval_sub : ∀ v₁ v₂ x, eval (v₁ - v₂) x = eval v₁ x - eval v₂ x)
    (heval_bd : ∀ (v : X) (x : α), |eval v x| ≤ ‖v‖)
    (hnorm_le : ∀ (v : X) {C : ℝ}, 0 ≤ C → (∀ x, |eval v x| ≤ C) → ‖v‖ ≤ C)
    (N : ℝ → X → X) {f : ℝ → ℝ → ℝ}
    (hf_cont : ∀ y : ℝ, Continuous (fun t ↦ f t y))
    (hf_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) R, LipschitzOnWith L (f t) (Metric.closedBall (0 : ℝ) R))
    (hN_eval : ∀ t ∈ Set.Ici (0 : ℝ), ∀ (v : X) (x : α), eval (N t v) x = f t (eval v x))
    (u₀ : X) {T₀ r : ℝ} (hT₀ : 0 < T₀) (_hr : 0 ≤ r) :
    (∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T₀, LipschitzOnWith K (N t) (Metric.closedBall u₀ r)) ∧
      ContinuousOn (Function.uncurry N) (Set.Icc 0 T₀ ×ˢ Metric.closedBall u₀ r) := by
  let R : ℝ := max T₀ (‖u₀‖ + r)
  obtain ⟨L, hL⟩ := hf_lip R (le_trans hT₀.le (le_max_left _ _))
  have hfun_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) :=
    continuousOn_uncurry_of_timeCont_locLip hf_cont hf_lip
  have hpt_bd : ∀ v ∈ Metric.closedBall u₀ r, ∀ x : α, eval v x ∈ Metric.closedBall (0 : ℝ) R := by
    intro v hv x; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have h1 : |eval v x - eval u₀ x| ≤ r := by
      rw [← heval_sub v u₀ x]
      exact (heval_bd (v -
        u₀) x).trans (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hv)
    have h3 := abs_add_le (eval u₀ x) (eval v x - eval u₀ x); rw [add_sub_cancel] at h3
    linarith [heval_bd u₀ x, le_max_right T₀ (‖u₀‖ + r)]
  have hlip_all : ∀ t ∈ Set.Icc 0 T₀, LipschitzOnWith L (N t) (Metric.closedBall u₀ r) :=
    fun t ht ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro v₁ hv₁ v₂ hv₂; rw [dist_eq_norm, dist_eq_norm]
    refine hnorm_le (N t v₁ - N t v₂) (mul_nonneg L.coe_nonneg (norm_nonneg _)) fun x ↦ ?_
    rw [heval_sub, hN_eval t ht.1 v₁ x, hN_eval t ht.1 v₂ x]
    have hpt := (hL t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩).dist_le_mul
      (eval v₁ x) (hpt_bd v₁ hv₁ x) (eval v₂ x) (hpt_bd v₂ hv₂ x)
    rw [Real.dist_eq, Real.dist_eq] at hpt
    exact hpt.trans (mul_le_mul_of_nonneg_left (by rw [← heval_sub v₁ v₂ x]; exact heval_bd _ x)
      L.coe_nonneg)
  refine ⟨⟨L, hlip_all⟩, ?_⟩
  have huc : UniformContinuousOn (Function.uncurry f) (Set.Icc 0 T₀ ×ˢ Set.Icc (-R) R) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hfun_cont.mono fun p hp ↦ ⟨hp.1.1, mem_univ _⟩)
  rw [Metric.continuousOn_iff]; rintro ⟨t₀, v₀⟩ ⟨ht₀, hv₀⟩ ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / (2 * ((L : ℝ) + 1))), lt_min hδ₁ (div_pos hε (by positivity)),
    fun ⟨t, v⟩ ⟨ht, hv⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  have hdt : dist t t₀ < δ₁ := ((le_max_left _ _).trans_lt hdist).trans_le (min_le_left _ _)
  have hdv : dist v v₀ < ε / (2 * ((L : ℝ) + 1)) :=
    ((le_max_right _ _).trans_lt hdist).trans_le (min_le_right _ _)
  have h1 : dist (N t v) (N t v₀) < ε / 2 := calc
    dist (N t v) (N t v₀) ≤ (L : ℝ) * dist v v₀ := (hlip_all t ht).dist_le_mul v hv v₀ hv₀
    _ ≤ ((L : ℝ) + 1) * dist v v₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < ((L : ℝ) + 1) * (ε / (2 * ((L : ℝ) + 1))) := mul_lt_mul_of_pos_left hdv (by positivity)
    _ = ε / 2 := by field_simp [show (L : ℝ) + 1 ≠ 0 by positivity]
  have h2 : dist (N t v₀) (N t₀ v₀) ≤ ε / 2 := by
    rw [dist_eq_norm]; refine hnorm_le (N t v₀ - N t₀ v₀) (half_pos hε).le fun x ↦ ?_
    rw [heval_sub, hN_eval t ht.1 v₀ x, hN_eval t₀ ht₀.1 v₀ x]
    have hv₀_x : eval v₀ x ∈ Set.Icc (-R) R := by
      have hm := hpt_bd v₀ hv₀ x; rw [Metric.mem_closedBall, dist_zero_right,
        Real.norm_eq_abs] at hm
      exact abs_le.mp hm
    have hpd : dist (t, eval v₀ x) (t₀, eval v₀ x) < δ₁ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdt
    simpa only [Real.dist_eq, Function.uncurry_apply_pair] using
      (hδ₁_uc (t, eval v₀ x) ⟨ht, hv₀_x⟩ (t₀, eval v₀ x) ⟨ht₀, hv₀_x⟩ hpd).le
  dsimp only [Function.uncurry]
  exact (dist_triangle (N t v) (N t v₀) (N t₀ v₀)).trans_lt
    ((add_lt_add_of_lt_of_le h1 h2).trans_eq (add_halves ε))

end NemytskiiHelpers

section NeumannSemilinear

/-- Continuous Nemytskii superposition operator `v ↦ (x ↦ f t (v x))` on `C(S, ℝ)` (totalized
to `0` when the composition fails to be continuous). -/
def continuousNemytskii (S : Type*) [TopologicalSpace S] (f : ℝ → ℝ → ℝ)
    (t : ℝ) (v : C(S, ℝ)) : C(S, ℝ) := by
  classical
  exact if h : Continuous (fun x : S ↦ f t (v x)) then ⟨fun x ↦ f t (v x), h⟩ else 0

/-- Evaluation of `continuousNemytskii` when `x ↦ f t (v x)` is continuous. -/
@[simp]
theorem continuousNemytskii_apply_of_continuous {S : Type*} [TopologicalSpace S]
    {f : ℝ → ℝ → ℝ} {t : ℝ} {v : C(S, ℝ)} (hf : Continuous (fun x : S ↦ f t (v x))) (x : S) :
    continuousNemytskii S f t v x = f t (v x) := by
  classical
  rw [continuousNemytskii]
  simp only [hf, ↓reduceDIte]
  rfl

private lemma continuousNemytskii_lip_and_cont {S : Type*} [TopologicalSpace S]
    [CompactSpace S] {f : ℝ → ℝ → ℝ}
    (hf_cont : ∀ y : ℝ, Continuous (fun t ↦ f t y))
    (hf_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) R, LipschitzOnWith L (f t) (Metric.closedBall (0 : ℝ) R))
    (u₀ : C(S, ℝ)) {T₀ r : ℝ} (hT₀ : 0 < T₀) (hr : 0 ≤ r) :
    (∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T₀,
        LipschitzOnWith K (continuousNemytskii S f t) (Metric.closedBall u₀ r)) ∧
      ContinuousOn (Function.uncurry (continuousNemytskii S f))
        (Set.Icc 0 T₀ ×ˢ Metric.closedBall u₀ r) := by
  have hfun_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) :=
    continuousOn_uncurry_of_timeCont_locLip hf_cont hf_lip
  refine nemytskii_lip_and_cont_of_eval (fun v x ↦ v x) (fun _ _ _ ↦ rfl)
    (fun v x ↦ by rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm x)
    (fun v _ hC0 hC ↦ (ContinuousMap.norm_le v hC0).mpr fun x ↦ by
      simpa only [Real.norm_eq_abs] using hC x)
    (continuousNemytskii S f) hf_cont hf_lip
    (fun t ht v x ↦ continuousNemytskii_apply_of_continuous
      (hfun_cont.comp_continuous (continuous_const.prodMk v.continuous) fun _ ↦ ⟨ht, mem_univ _⟩) x)
    u₀ hT₀ hr

/-- Mild solution predicate in `C(closure Ω, ℝ)` for the semilinear Neumann heat equation
`∂_t u - Δ u = f(t, u)` with homogeneous Neumann boundary condition on a nonempty bounded
Lipschitz domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), driven by `TauCeti.PDE.neumannSemigroupC0`. -/
def IsMildNeumannSemilinearSol {n : ℕ} {E : Type*} (hn : 0 < n)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hlip : (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain E)
    (f : ℝ → ℝ → ℝ) (u₀ : C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ℝ))
    (T : ℝ) (hT : 0 ≤ T)
    (u : C(Set.Icc (0 : ℝ) T, C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ℝ))) : Prop :=
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isCompact_iff_compactSpace.mp hbd.isCompact_closure
  (∀ s ∈ Set.Icc (0 : ℝ) T,
    Continuous (fun x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ↦
      f s (u (Set.projIcc 0 T hT s) x))) ∧
  IsMildC0SemigroupSol
    (TauCeti.PDE.neumannSemigroupC0 hne hbd hlip).toStronglyContinuousSemigroup
    (continuousNemytskii (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) f) u₀ T hT u

/-- Logical equivalence unfolding `IsMildNeumannSemilinearSol`. -/
theorem isMildNeumannSemilinearSol_iff {n : ℕ} {E : Type*} (hn : 0 < n)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hlip : (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain E)
    (f : ℝ → ℝ → ℝ) (u₀ : C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ℝ))
    (T : ℝ) (hT : 0 ≤ T)
    (u : C(Set.Icc (0 : ℝ) T, C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ℝ))) :
    IsMildNeumannSemilinearSol hn Ω hne hbd hlip f u₀ T hT u ↔
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      have : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
        isCompact_iff_compactSpace.mp hbd.isCompact_closure
      (∀ s ∈ Set.Icc (0 : ℝ) T, Continuous (fun x : closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ↦
        f s (u (Set.projIcc 0 T hT s) x))) ∧ IsMildC0SemigroupSol
        (TauCeti.PDE.neumannSemigroupC0 hne hbd hlip).toStronglyContinuousSemigroup
        (continuousNemytskii (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) f) u₀ T hT u :=
  Iff.rfl

/-- Evaluating a mild Neumann semilinear solution at `t = 0` recovers `u₀`. -/
theorem IsMildNeumannSemilinearSol.apply_zero {n : ℕ} {E : Type*} {hn : 0 < n}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    {hbd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hlip : (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain E}
    {f : ℝ → ℝ → ℝ} {u₀ : C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ℝ)} {T : ℝ} {hT : 0 ≤ T}
    {u : C(Set.Icc (0 : ℝ) T, C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ℝ))}
    (hu : IsMildNeumannSemilinearSol hn Ω hne hbd hlip f u₀ T hT u) :
    u ⟨0, left_mem_Icc.mpr hT⟩ = u₀ := by
  have : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isCompact_iff_compactSpace.mp hbd.isCompact_closure
  exact hu.2.apply_zero

/-- **Short-time existence and uniqueness for the semilinear Neumann heat equation**: for any
nonempty bounded Lipschitz domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), arbitrary continuous datum
`u₀ ∈ C(closure Ω, ℝ)`, and nonlinearity `f : ℝ → ℝ → ℝ` continuous in `t` and locally Lipschitz
in `u`, there exists `T > 0` and a unique mild solution on `[0, T]`. -/
theorem existsUnique_mildNeumannSemilinearSol {n : ℕ} {E : Type*} (hn : 0 < n)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hlip : (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain E) (f : ℝ → ℝ → ℝ)
    (hf_cont : ∀ y : ℝ, Continuous (fun t ↦ f t y))
    (hf_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) R, LipschitzOnWith L (f t) (Metric.closedBall (0 : ℝ) R))
    (u₀ : C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∃ (T : ℝ) (hT : 0 < T),
      ∃! u : C(Set.Icc (0 : ℝ) T, C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ℝ)),
        IsMildNeumannSemilinearSol hn Ω hne hbd hlip f u₀ T hT.le u := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isCompact_iff_compactSpace.mp hbd.isCompact_closure
  have : Nonempty (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨⟨hne.some, subset_closure hne.some_mem⟩⟩
  let S := (TauCeti.PDE.neumannSemigroupC0 hne hbd hlip).toStronglyContinuousSemigroup
  let F := continuousNemytskii (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) f
  obtain ⟨⟨K, hK_lip⟩, hF_cont⟩ :=
    continuousNemytskii_lip_and_cont hf_cont hf_lip u₀ one_pos zero_le_one
  obtain ⟨T, hT, hT1, u, ⟨_, hu_mild⟩, _⟩ :=
    existsUnique_duhamel_fixedPoint_of_c0Semigroup S F u₀ one_pos one_pos hF_cont hK_lip
  have hfun_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) :=
    continuousOn_uncurry_of_timeCont_locLip hf_cont hf_lip
  have hFu_cont : ∀ v : C(Set.Icc (0 : ℝ) T, C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ℝ)),
      ContinuousOn (fun s ↦ F s (v (Set.projIcc 0 T hT.le s))) (Set.Icc 0 T) := fun v ↦ by
    have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT.le⟩⟩
    obtain ⟨_, hF_cont'⟩ := continuousNemytskii_lip_and_cont hf_cont hf_lip
      (0 : C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ℝ)) one_pos (norm_nonneg v)
    exact hF_cont'.comp (continuousOn_id.prodMk (v.continuous.comp continuous_projIcc).continuousOn)
      fun s hs ↦ ⟨⟨hs.1, hs.2.trans hT1⟩, by
        rw [Metric.mem_closedBall, dist_zero_right]; exact v.norm_coe_le_norm _⟩
  have hF_ball_lip : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) T,
      LipschitzOnWith L (F t) (Metric.closedBall 0 R) := fun R hR ↦ by
    obtain ⟨⟨L, hL⟩, _⟩ := continuousNemytskii_lip_and_cont hf_cont hf_lip
      (0 : C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ℝ)) one_pos hR
    exact ⟨L, fun t ht ↦ hL t ⟨ht.1, ht.2.trans hT1⟩⟩
  refine ⟨T, hT, u, ⟨fun s hs ↦ hfun_cont.comp_continuous (continuous_const.prodMk
    (u (Set.projIcc 0 T hT.le s)).continuous) fun _ ↦ ⟨hs.1, mem_univ _⟩, hu_mild⟩, fun v hv ↦ ?_⟩
  exact eq_of_isMildC0SemigroupSol_of_lipschitz hT.le hF_ball_lip hv.2 hu_mild
    (hFu_cont v) (hFu_cont u)

end NeumannSemilinear

/-! ### 4. Concrete Instantiation 2: Whole-Space Semilinear Heat Duhamel Fixed-Point -/

section EuclidHeatSemilinear

/-- Bounded continuous Nemytskii operator `v ↦ (x ↦ f t (v x))` on `E →ᵇ ℝ` (totalized to `0`
when the composition fails to be bounded and continuous). -/
def bcfNemytskii {E : Type*} [TopologicalSpace E] (f : ℝ → ℝ → ℝ) (t : ℝ)
    (v : BoundedContinuousFunction E ℝ) : BoundedContinuousFunction E ℝ := by
  classical
  exact if h : ∃ C : ℝ, Continuous (fun x : E ↦ f t (v x)) ∧ ∀ x : E, ‖f t (v x)‖ ≤ C then
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ f t (v x)) h.choose_spec.1
      h.choose h.choose_spec.2
  else 0

/-- Evaluation of `bcfNemytskii` when `x ↦ f t (v x)` is bounded and continuous. -/
@[simp]
theorem bcfNemytskii_apply_of_bounded_continuous {E : Type*} [TopologicalSpace E]
    {f : ℝ → ℝ → ℝ} {t : ℝ} {v : BoundedContinuousFunction E ℝ}
    (hc : Continuous (fun x : E ↦ f t (v x)))
    (hb : ∃ C : ℝ, ∀ x : E, |f t (v x)| ≤ C) (x : E) :
    bcfNemytskii f t v x = f t (v x) := by
  classical
  have h : ∃ C : ℝ, Continuous (fun y : E ↦ f t (v y)) ∧ ∀ y : E, ‖f t (v y)‖ ≤ C :=
    ⟨hb.choose, hc, fun y ↦ by simpa only [Real.norm_eq_abs] using hb.choose_spec y⟩
  rw [bcfNemytskii]
  simp only [h, ↓reduceDIte]
  rfl

/-- Mild solution predicate in `BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ` for the
whole-space semilinear heat equation `u(t) = G_t ⋆ u₀ + ∫_0^t G_{t - s} ⋆ f(s, u(s)) ds`. -/
def IsMildEuclidHeatSemilinearSol (n : ℕ) (f : ℝ → ℝ → ℝ)
    (u₀ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ)
    (T : ℝ) (hT : 0 ≤ T)
    (u : C(Set.Icc (0 : ℝ) T, BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ)) : Prop :=
  (∀ s ∈ Set.Icc (0 : ℝ) T,
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ f s (u (Set.projIcc 0 T hT s) x))) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) T,
    ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |f s (u (Set.projIcc 0 T hT s) x)| ≤ C) ∧
  ∀ (t : Set.Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin n)),
    (u t) x =
      (if t.1 = 0 then u₀ x else (FourierKernels.euclidHeatKernel n t.1 ⋆ ⇑u₀) x) +
        ∫ s in (0 : ℝ)..t.1,
          (FourierKernels.euclidHeatKernel n (t.1 - s) ⋆
            (fun y ↦ f s (u (Set.projIcc 0 T hT s) y))) x

/-- Logical equivalence unfolding `IsMildEuclidHeatSemilinearSol`. -/
theorem isMildEuclidHeatSemilinearSol_iff (n : ℕ) (f : ℝ → ℝ → ℝ)
    (u₀ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ)
    (T : ℝ) (hT : 0 ≤ T)
    (u : C(Set.Icc (0 : ℝ) T, BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ)) :
    IsMildEuclidHeatSemilinearSol n f u₀ T hT u ↔
      (∀ s ∈ Set.Icc (0 : ℝ) T,
          Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ f s (u (Set.projIcc 0 T hT s) x))) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) T,
          ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |f s (u (Set.projIcc 0 T hT s) x)| ≤ C) ∧
        ∀ (t : Set.Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin n)),
          (u t) x =
            (if t.1 = 0 then u₀ x else (FourierKernels.euclidHeatKernel n t.1 ⋆ ⇑u₀) x) +
              ∫ s in (0 : ℝ)..t.1,
                (FourierKernels.euclidHeatKernel n (t.1 - s) ⋆
                  (fun y ↦ f s (u (Set.projIcc 0 T hT s) y))) x :=
  Iff.rfl

/-- Evaluating a mild Euclidean heat solution at `t = 0` recovers `u₀`. -/
theorem IsMildEuclidHeatSemilinearSol.apply_zero {n : ℕ} {f : ℝ → ℝ → ℝ}
    {u₀ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ} {T : ℝ} {hT : 0 ≤ T}
    {u : C(Set.Icc (0 : ℝ) T, BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ)}
    (hu : IsMildEuclidHeatSemilinearSol n f u₀ T hT u) :
    u ⟨0, left_mem_Icc.mpr hT⟩ = u₀ := by
  ext x; simpa using hu.2.2 ⟨0, left_mem_Icc.mpr hT⟩ x

private lemma bcfNemytskii_lip_and_cont {E : Type*} [MetricSpace E] {f : ℝ → ℝ → ℝ}
    (hf_cont : ∀ y : ℝ, Continuous (fun t ↦ f t y))
    (hf_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) R, LipschitzOnWith L (f t) (Metric.closedBall (0 : ℝ) R))
    (u₀ : BoundedContinuousFunction E ℝ) {T₀ r : ℝ} (hT₀ : 0 < T₀) (hr : 0 ≤ r) :
    (∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T₀,
        LipschitzOnWith K (bcfNemytskii f t) (Metric.closedBall u₀ r)) ∧
      ContinuousOn (Function.uncurry (bcfNemytskii f))
        (Set.Icc 0 T₀ ×ˢ Metric.closedBall u₀ r) := by
  have hfun_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) :=
    continuousOn_uncurry_of_timeCont_locLip hf_cont hf_lip
  refine nemytskii_lip_and_cont_of_eval (fun v x ↦ v x) (fun _ _ _ ↦ rfl)
    (fun v x ↦ by rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm x)
    (fun v _ hC0 hC ↦ (BoundedContinuousFunction.norm_le hC0).mpr fun x ↦ by
      simpa only [Real.norm_eq_abs] using hC x)
    (bcfNemytskii f) hf_cont hf_lip (fun t ht v x ↦ ?_) u₀ hT₀ hr
  have hc : Continuous (fun y : E ↦ f t (v y)) :=
    hfun_cont.comp_continuous (continuous_const.prodMk v.continuous) fun _ ↦ ⟨ht, mem_univ _⟩
  obtain ⟨C, hC⟩ := abs_f_le_of_locLip hf_lip (by linarith [mem_Ici.mp ht] : 0 < t + 1)
    ⟨mem_Ici.mp ht, by linarith⟩ (norm_nonneg v)
  exact bcfNemytskii_apply_of_bounded_continuous hc
    ⟨C, fun y ↦ hC (v y) (by rw [← Real.norm_eq_abs]; exact v.norm_coe_le_norm y)⟩ x

private lemma intervalIntegrable_heatCauchyPotential_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : ℝ → BoundedContinuousFunction E ℝ} {T t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) (x : E) :
    IntervalIntegrable (fun s ↦ TauCeti.heatCauchyPotential (⇑(g s)) (t - s) x) volume 0 t := by
  have hg_all : ContinuousOn (fun s ↦ TauCeti.heatCauchyPotential (⇑(g s)) (t - s) x)
      (Set.Icc 0 t) := by
    rw [Metric.continuousOn_iff]; intro s₀ hs₀ ε hε; let gs₀ := g s₀
    have hcp : Continuous (fun τ : ℝ ↦ TauCeti.heatCauchyPotential (⇑gs₀) τ x) :=
      (TauCeti.continuous_heatCauchyPotential gs₀.continuous
        (fun y ↦ gs₀.norm_coe_le_norm y)).comp (continuous_id.prodMk continuous_const)
    obtain ⟨δ₁, hδ₁, hδ₁_c⟩ := Metric.continuous_iff.mp hcp (t - s₀) (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hδ₂_c⟩ := Metric.continuousOn_iff.mp hg_cont s₀
      ⟨hs₀.1, hs₀.2.trans ht.2⟩ (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hds ↦ ?_⟩
    have h1 : |TauCeti.heatCauchyPotential (⇑(g s) - ⇑gs₀) (t - s) x| < ε / 2 := by
      have hb : ‖TauCeti.heatCauchyPotentialBCF (t - s) (g s - gs₀)‖ ≤ ‖g s - gs₀‖ :=
        ((TauCeti.heatCauchyPotentialBCF (t - s)).le_opNorm (g s - gs₀)).trans
          (mul_le_of_le_one_left (norm_nonneg (g s - gs₀))
            (TauCeti.norm_heatCauchyPotentialBCF_le (t - s)))
      have hpt := ((TauCeti.heatCauchyPotentialBCF (t - s) (g s - gs₀)).norm_coe_le_norm x).trans hb
      rw [TauCeti.heatCauchyPotentialBCF_apply, Real.norm_eq_abs] at hpt
      exact hpt.trans_lt (by
        rw [← dist_eq_norm]
        exact hδ₂_c s ⟨hs.1, hs.2.trans ht.2⟩ (hds.trans_le (min_le_right _ _)))
    have h2 : |TauCeti.heatCauchyPotential (⇑gs₀) (t - s) x -
        TauCeti.heatCauchyPotential (⇑gs₀) (t - s₀) x| < ε / 2 := by
      have hdt : dist (t - s) (t - s₀) < δ₁ := by
        rw [Real.dist_eq, show (t - s) - (t - s₀) = -(s - s₀) by ring, abs_neg]
        exact hds.trans_le (min_le_left _ _)
      rw [← Real.dist_eq]; exact hδ₁_c (t - s) hdt
    have hadd : TauCeti.heatCauchyPotential (⇑(g s)) (t - s) x =
        TauCeti.heatCauchyPotential (⇑(g s) - ⇑gs₀) (t - s) x +
          TauCeti.heatCauchyPotential (⇑gs₀) (t - s) x := by
      have heq := TauCeti.heatCauchyPotential_add (g s - gs₀).continuous
        (fun y ↦ (g s - gs₀).norm_coe_le_norm y) gs₀.continuous
        (fun y ↦ gs₀.norm_coe_le_norm y) (t - s) x
      have hfn : (⇑(g s - gs₀) + ⇑gs₀ : E → ℝ) = ⇑(g s) := by
        ext y; simp only [Pi.add_apply, FunLike.coe_sub, Pi.sub_apply, sub_add_cancel, gs₀]
      rwa [hfn] at heq
    rw [Real.dist_eq, hadd]
    have htri : |TauCeti.heatCauchyPotential (⇑(g s) - ⇑gs₀) (t - s) x +
        TauCeti.heatCauchyPotential (⇑gs₀) (t - s) x -
        TauCeti.heatCauchyPotential (⇑gs₀) (t - s₀) x| ≤
        |TauCeti.heatCauchyPotential (⇑(g s) - ⇑gs₀) (t - s) x| +
        |TauCeti.heatCauchyPotential (⇑gs₀) (t - s) x -
        TauCeti.heatCauchyPotential (⇑gs₀) (t - s₀) x| := by
          rw [add_sub_assoc]; exact abs_add_le _ _
    exact htri.trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))
  exact (hg_all.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable

/-- **Whole-space semilinear heat Duhamel fixed-point theorem**: given a bounded uniformly
continuous initial datum `u₀ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ` and a
nonlinearity `f : ℝ → ℝ → ℝ` continuous in `t` and locally Lipschitz in `u`, there exists `T > 0`
and a unique continuous mild solution `u : C([0, T], BoundedContinuousFunction ℝⁿ ℝ)` solving
`u(t) = euclidHeatKernel n t ⋆ u₀ + ∫_0^t euclidHeatKernel n (t - s) ⋆ f(s, u(s)) ds`. -/
theorem existsUnique_euclidHeat_semilinear_mild (n : ℕ)
    (f : ℝ → ℝ → ℝ)
    (hf_cont : ∀ y : ℝ, Continuous (fun t ↦ f t y))
    (hf_lip : ∀ R : ℝ, 0 ≤ R →
      ∃ L : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) R, LipschitzOnWith L (f t) (Metric.closedBall (0 : ℝ) R))
    (u₀ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ) (hu₀ : UniformContinuous u₀) :
    ∃ (T : ℝ) (hT : 0 < T),
      ∃! u : C(Set.Icc (0 : ℝ) T, BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ),
        IsMildEuclidHeatSemilinearSol n f u₀ T hT.le u := by
  let E := EuclideanSpace ℝ (Fin n)
  let BUC := BoundedContinuousFunction.uniformContinuousSubmodule ℝ E ℝ
  let incl : ↥BUC →L[ℝ] BoundedContinuousFunction E ℝ := BUC.subtypeL
  let u₀_buc : ↥BUC := ⟨u₀, (BoundedContinuousFunction.mem_uniformContinuousSubmodule u₀).mpr hu₀⟩
  let S := (TauCeti.heatSemigroupBUC (E := E) (F := ℝ)).toStronglyContinuousSemigroup
  have hfun_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) :=
    continuousOn_uncurry_of_timeCont_locLip hf_cont hf_lip
  have hF_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v : ↥BUC, bcfNemytskii f s (v : E →ᵇ ℝ) ∈ BUC := by
    intro s hs v; rw [BoundedContinuousFunction.mem_uniformContinuousSubmodule]
    let R : ℝ := max 1 ‖(v : E →ᵇ ℝ)‖
    obtain ⟨L, hL⟩ := hf_lip R (le_trans zero_le_one (le_max_left _ _))
    have hc : Continuous (fun x : E ↦ f s (v.1 x)) :=
      hfun_cont.comp_continuous (continuous_const.prodMk v.1.continuous) fun _ ↦ ⟨hs.1, mem_univ _⟩
    obtain ⟨C, hC⟩ := abs_f_le_of_locLip hf_lip one_pos hs (norm_nonneg (v : E →ᵇ ℝ))
    rw [show (⇑(bcfNemytskii f s v.1) : E → ℝ) = fun x ↦ f s (v.1 x) from
      funext (bcfNemytskii_apply_of_bounded_continuous hc
        ⟨C, fun x ↦ hC (v.1 x) (by rw [← Real.norm_eq_abs]; exact v.1.norm_coe_le_norm x)⟩),
      ← uniformContinuousOn_univ]
    exact ((hL s ⟨hs.1, hs.2.trans (le_max_left _ _)⟩).uniformContinuousOn).comp
      ((BoundedContinuousFunction.mem_uniformContinuousSubmodule v.1).mp v.2).uniformContinuousOn
      fun x _ ↦ by rw [Metric.mem_closedBall,
        dist_zero_right]; exact (v.1.norm_coe_le_norm x).trans (le_max_right _ _)
  let F_buc : ℝ → ↥BUC → ↥BUC := fun s v ↦
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then ⟨bcfNemytskii f s v.1, hF_mem s hs v⟩ else 0
  obtain ⟨⟨K, hK_lip⟩, _⟩ := bcfNemytskii_lip_and_cont hf_cont hf_lip u₀ one_pos zero_le_one
  have hF_buc_cont_r : ∀ r : ℝ, 0 ≤ r →
      ContinuousOn (Function.uncurry F_buc) (Set.Icc 0 1 ×ˢ Metric.closedBall u₀_buc r) := by
    intro r hr; obtain ⟨_, hFc⟩ := bcfNemytskii_lip_and_cont hf_cont hf_lip u₀ one_pos hr
    have hmaps : MapsTo (fun p : ℝ × ↥BUC ↦ (p.1, incl p.2))
        (Set.Icc 0 1 ×ˢ Metric.closedBall u₀_buc r) (Set.Icc 0 1 ×ˢ Metric.closedBall u₀ r) :=
      fun p hp ↦ ⟨hp.1, by
        change dist p.2.1 u₀_buc.1 ≤ r; rw [← Subtype.dist_eq]; exact Metric.mem_closedBall.mp hp.2⟩
    have hc := hFc.comp
      (continuous_fst.prodMk (incl.continuous.comp continuous_snd)).continuousOn hmaps
    rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
    refine Continuous.subtype_mk (hc.congr fun ⟨⟨s, v⟩, hs⟩ ↦ ?_) _
    change bcfNemytskii f s v.1 = (F_buc s v).1; dsimp only [F_buc]; simp only [hs.1, ↓reduceDIte]
  have hF_buc_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      LipschitzOnWith K (F_buc t) (Metric.closedBall u₀_buc 1) := fun t ht ↦ by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro v₁ hv₁ v₂ hv₂
    have h1 : (F_buc t v₁ : E →ᵇ ℝ) = bcfNemytskii f t v₁.1 := by
      dsimp only [F_buc]; simp only [ht, ↓reduceDIte]
    have h2 : (F_buc t v₂ : E →ᵇ ℝ) = bcfNemytskii f t v₂.1 := by
      dsimp only [F_buc]; simp only [ht, ↓reduceDIte]
    rw [Subtype.dist_eq, h1, h2]; exact (hK_lip t ht).dist_le_mul v₁.1 hv₁ v₂.1 hv₂
  obtain ⟨T, hT, hT1, u_buc, ⟨_, hu_buc_mild⟩, _⟩ :=
    existsUnique_duhamel_fixedPoint_of_c0Semigroup S F_buc u₀_buc one_pos one_pos
      (hF_buc_cont_r 1 zero_le_one) hF_buc_lip
  let u : C(Set.Icc (0 : ℝ) T, E →ᵇ ℝ) :=
    ⟨fun t ↦ incl (u_buc t), incl.continuous.comp u_buc.continuous⟩
  have hS_coe : ∀ (τ : ℝ) (g : ↥BUC),
      incl (S.realOperator τ g) = TauCeti.heatCauchyPotentialBCF τ (incl g) := fun τ g ↦ by
    have h1 := congrArg (fun L : ↥BUC →L[ℝ] ↥BUC ↦ L g)
      (TauCeti.heatSemigroupBUC_realOperator (E := E) (F := ℝ) τ)
    change incl (S.realOperator τ g) = _
    rw [show S.realOperator τ g = TauCeti.heatSemigroupBUC.realOperator τ g from rfl, h1]
    exact TauCeti.coe_heatCauchyPotentialBUC τ g
  have h_cont_of : ∀ v : C(Set.Icc (0 : ℝ) T, E →ᵇ ℝ), ∀ s ∈ Set.Icc (0 : ℝ) T,
      Continuous (fun x : E ↦ f s (v (Set.projIcc 0 T hT.le s) x)) := fun v s hs ↦
    hfun_cont.comp_continuous (continuous_const.prodMk (v (Set.projIcc 0 T hT.le s)).continuous)
      fun _ ↦ ⟨hs.1, mem_univ _⟩
  have h_bd_of : ∀ v : C(Set.Icc (0 : ℝ) T, E →ᵇ ℝ), ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∃ C : ℝ, ∀ x : E, |f s (v (Set.projIcc 0 T hT.le s) x)| ≤ C := fun v s hs ↦ by
    let vs := v (Set.projIcc 0 T hT.le s)
    obtain ⟨C, hC⟩ := abs_f_le_of_locLip hf_lip hT hs (norm_nonneg vs)
    exact ⟨C, fun x ↦ hC (vs x) (by rw [← Real.norm_eq_abs]; exact vs.norm_coe_le_norm x)⟩
  have hFu_buc_cont :
      ContinuousOn (fun s ↦ F_buc s (u_buc (Set.projIcc 0 T hT.le s))) (Set.Icc 0 T) := by
    have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT.le⟩⟩
    exact (hF_buc_cont_r (‖u_buc‖ + ‖u₀_buc‖) (by positivity)).comp
      (continuousOn_id.prodMk (u_buc.continuous.comp continuous_projIcc).continuousOn)
      fun s hs ↦ ⟨⟨hs.1, hs.2.trans hT1⟩, by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_sub_le _ _).trans (add_le_add (u_buc.norm_coe_le_norm _) le_rfl)⟩
  have hu_sol : IsMildEuclidHeatSemilinearSol n f u₀ T hT.le u := by
    refine ⟨h_cont_of u, h_bd_of u, fun t x ↦ ?_⟩
    have h1 := congrArg incl (hu_buc_mild t)
    have hc_buc : ContinuousOn
        (fun s ↦ S.realOperator (t.1 - s) (F_buc s (u_buc (Set.projIcc 0 T hT.le s))))
        (Set.Icc 0 t.1) :=
      (S.continuousOn_realOperator_apply (s := Set.Ici (0 : ℝ) ×ˢ Set.univ)
        continuous_fst.continuousOn continuous_snd.continuousOn).comp
        ((continuous_const.sub continuous_id).continuousOn.prodMk
          (hFu_buc_cont.mono (Icc_subset_Icc_right t.2.2)))
        fun s hs ↦ ⟨sub_nonneg.mpr hs.2, mem_univ _⟩
    have hint_buc : IntervalIntegrable
        (fun s ↦ S.realOperator (t.1 - s) (F_buc s (u_buc (Set.projIcc 0 T hT.le s))))
        volume 0 t.1 := (hc_buc.mono (by rw [uIcc_of_le t.2.1])).intervalIntegrable
    have hint_bcf : IntervalIntegrable
        (fun s ↦ incl (S.realOperator (t.1 - s) (F_buc s (u_buc (Set.projIcc 0 T hT.le s)))))
        volume 0 t.1 := ((incl.continuous.comp_continuousOn hc_buc).mono
      (by rw [uIcc_of_le t.2.1])).intervalIntegrable
    rw [map_add, ← incl.intervalIntegral_comp_comm hint_buc, hS_coe] at h1
    let ev : (E →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
    have h2 := congrArg ev h1; rw [map_add, ← ev.intervalIntegral_comp_comm hint_bcf] at h2
    change (u t) x = _ at h2; rw [h2]
    have hinit : (ev (TauCeti.heatCauchyPotentialBCF t.1 (incl u₀_buc))) =
        (if t.1 = 0 then u₀ x else (FourierKernels.euclidHeatKernel n t.1 ⋆ ⇑u₀) x) := by
      rcases t.2.1.eq_or_lt with ht0 | ht_pos
      · rw [← ht0]; simp only [↓reduceIte, ev, BoundedContinuousFunction.evalCLM_apply]
        rw [TauCeti.heatCauchyPotentialBCF_of_nonpos le_rfl, ContinuousLinearMap.id_apply]; rfl
      · simp only [ht_pos.ne', ↓reduceIte, ev, BoundedContinuousFunction.evalCLM_apply]
        change (TauCeti.heatCauchyPotentialBCF t.1 u₀) x = _
        rw [TauCeti.coe_heatCauchyPotentialBCF_of_pos ht_pos u₀,
          show TauCeti.heatKernel t.1 = FourierKernels.euclidHeatKernel n t.1 from
            funext fun z ↦ (FourierKernels.euclidHeatKernel_eq_tauCeti_heatKernel n t.1 z).symm]
    rw [hinit]; congr 1
    rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hF_eq : incl (F_buc s (u_buc (Set.projIcc 0 T hT.le s))) =
        bcfNemytskii f s (u (Set.projIcc 0 T hT.le s)) := by
      dsimp only [F_buc]; simp only [show s ∈ Set.Icc (0 : ℝ) 1 from
        ⟨hs.1.le, hs.2.le.trans (t.2.2.trans hT1)⟩, ↓reduceDIte]; rfl
    rw [BoundedContinuousFunction.evalCLM_apply, hS_coe, hF_eq]
    change (TauCeti.heatCauchyPotentialBCF (t.1 - s)
        (bcfNemytskii f s (u (Set.projIcc 0 T hT.le s)))) x = _
    rw [TauCeti.coe_heatCauchyPotentialBCF_of_pos (sub_pos.mpr hs.2),
      show TauCeti.heatKernel (t.1 - s) = FourierKernels.euclidHeatKernel n (t.1 - s) from
        funext fun z ↦ (FourierKernels.euclidHeatKernel_eq_tauCeti_heatKernel n (t.1 - s) z).symm,
      show ⇑(bcfNemytskii f s (u (Set.projIcc 0 T hT.le s))) =
        fun y ↦ f s (u (Set.projIcc 0 T hT.le s) y) from funext
        (bcfNemytskii_apply_of_bounded_continuous
          (h_cont_of u s ⟨hs.1.le, hs.2.le.trans t.2.2⟩)
          (h_bd_of u s ⟨hs.1.le, hs.2.le.trans t.2.2⟩))]
  refine ⟨T, hT, u, hu_sol, fun v hv ↦ ?_⟩
  have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT.le⟩⟩
  let R : ℝ := max T (max ‖v‖ ‖u‖)
  obtain ⟨L, hL⟩ := hf_lip R (le_trans hT.le (le_max_left _ _))
  let cl : ℝ → Set.Icc (0 : ℝ) T := Set.projIcc 0 T hT.le
  let φ : ℝ → ℝ := fun t ↦ ‖v (cl t) - u (cl t)‖
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := ((v.continuous.comp continuous_projIcc).sub
    (u.continuous.comp continuous_projIcc)).norm.continuousOn
  have hcont_b : ∀ (w : C(Set.Icc (0 : ℝ) T, E →ᵇ ℝ)),
      ContinuousOn (fun s ↦ bcfNemytskii f s (w (cl s))) (Set.Icc 0 T) := fun w ↦ by
    obtain ⟨_, hFc⟩ := bcfNemytskii_lip_and_cont hf_cont hf_lip (0 : E →ᵇ ℝ) one_pos (norm_nonneg w)
    exact hFc.comp (continuousOn_id.prodMk (w.continuous.comp continuous_projIcc).continuousOn)
      fun s hs ↦ ⟨⟨hs.1, hs.2.trans hT1⟩, by
        rw [Metric.mem_closedBall, dist_zero_right]; exact w.norm_coe_le_norm _⟩
  have hgron : ∀ t ∈ Set.Icc 0 T, φ t ≤ (L : ℝ) * ∫ s in (0 : ℝ)..t, φ s := fun t ht ↦ by
    dsimp only [φ]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg L.coe_nonneg
      (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _))).mpr fun x ↦ ?_
    change |v (cl t) x - u (cl t) x| ≤ _
    rw [show cl t = ⟨t, ht⟩ from Set.projIcc_of_mem hT.le ht,
      hv.2.2 ⟨t, ht⟩ x, hu_sol.2.2 ⟨t, ht⟩ x, add_sub_add_left_eq_sub]
    let g₁ : ℝ → E →ᵇ ℝ := fun s ↦ bcfNemytskii f s (v (cl s))
    let g₂ : ℝ → E →ᵇ ℝ := fun s ↦ bcfNemytskii f s (u (cl s))
    have hrew : ∀ (w : C(Set.Icc (0 : ℝ) T, E →ᵇ ℝ)),
        (∀ s ∈ Set.Icc (0 : ℝ) T, Continuous (fun y : E ↦ f s (w (cl s) y))) →
        (∀ s ∈ Set.Icc (0 : ℝ) T, ∃ C : ℝ, ∀ y : E, |f s (w (cl s) y)| ≤ C) →
        (∫ s in (0 : ℝ)..t, (FourierKernels.euclidHeatKernel n (t - s) ⋆
          (fun y ↦ f s (w (cl s) y))) x) = ∫ s in (0 : ℝ)..t,
          TauCeti.heatCauchyPotential (⇑(bcfNemytskii f s (w (cl s)))) (t - s) x := by
      intro w hw1 hw2
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      rw [show FourierKernels.euclidHeatKernel n (t - s) = TauCeti.heatKernel (t - s) from
          funext (FourierKernels.euclidHeatKernel_eq_tauCeti_heatKernel n (t - s)),
        show (fun y ↦ f s (w (cl s) y)) = ⇑(bcfNemytskii f s (w (cl s))) from
          funext fun y ↦ (bcfNemytskii_apply_of_bounded_continuous (hw1 s hsT) (hw2 s hsT) y).symm,
        ← TauCeti.heatCauchyPotential_eq_convolution _ (sub_pos.mpr hs.2)]
    rw [hrew v hv.1 hv.2.1, hrew u hu_sol.1 hu_sol.2.1]
    have hint1 := intervalIntegrable_heatCauchyPotential_comp ht (hcont_b v) x
    have hint2 := intervalIntegrable_heatCauchyPotential_comp ht (hcont_b u) x
    rw [← intervalIntegral.integral_sub hint1 hint2, ← Real.norm_eq_abs]
    have hint_rhs : IntervalIntegrable (fun s ↦ (L : ℝ) * φ s) volume 0 t :=
      ((hφ_cont.const_mul (L : ℝ)).mono (by
        rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    calc ‖∫ s in (0 : ℝ)..t,
          (TauCeti.heatCauchyPotential (⇑(g₁ s)) (t - s) x -
            TauCeti.heatCauchyPotential (⇑(g₂ s)) (t - s) x)‖
        ≤ ∫ s in (0 : ℝ)..t, ‖TauCeti.heatCauchyPotential (⇑(g₁ s)) (t - s) x -
            TauCeti.heatCauchyPotential (⇑(g₂ s)) (t - s) x‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, (L : ℝ) * φ s :=
          intervalIntegral.integral_mono_on ht.1 (hint1.sub hint2).norm hint_rhs fun s hs ↦ by
            have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
            have hadd := TauCeti.heatCauchyPotential_add (g₁ s - g₂ s).continuous
              (fun y ↦ (g₁ s - g₂ s).norm_coe_le_norm y) (g₂ s).continuous
              (fun y ↦ (g₂ s).norm_coe_le_norm y) (t - s) x
            rw [show (⇑(g₁ s - g₂ s) + ⇑(g₂ s) : E → ℝ) = ⇑(g₁ s) from by ext y; simp] at hadd
            have hsub_cp : TauCeti.heatCauchyPotential (⇑(g₁ s)) (t - s) x -
                TauCeti.heatCauchyPotential (⇑(g₂ s)) (t - s) x =
                TauCeti.heatCauchyPotential (⇑(g₁ s - g₂ s)) (t - s) x := by linarith
            rw [hsub_cp, ← TauCeti.heatCauchyPotentialBCF_apply]
            have hcp_le : ‖TauCeti.heatCauchyPotentialBCF (t - s) (g₁ s - g₂ s) x‖ ≤
              ‖g₁ s - g₂ s‖ :=
              ((TauCeti.heatCauchyPotentialBCF (t - s) (g₁ s - g₂ s)).norm_coe_le_norm x).trans
                (((TauCeti.heatCauchyPotentialBCF (t - s)).le_opNorm (g₁ s - g₂ s)).trans
                  (mul_le_of_le_one_left (norm_nonneg (g₁ s - g₂ s))
                    (TauCeti.norm_heatCauchyPotentialBCF_le (t - s))))
            refine hcp_le.trans ((BoundedContinuousFunction.norm_le
              (mul_nonneg L.coe_nonneg (norm_nonneg _))).mpr fun y ↦ ?_)
            change |bcfNemytskii f s (v (cl s)) y - bcfNemytskii f s (u (cl s)) y| ≤ (L : ℝ) * φ s
            rw [bcfNemytskii_apply_of_bounded_continuous (hv.1 s hsT) (hv.2.1 s hsT) y,
              bcfNemytskii_apply_of_bounded_continuous (hu_sol.1 s hsT) (hu_sol.2.1 s hsT) y]
            have hlip := (hL s ⟨hsT.1, hsT.2.trans (le_max_left _ _)⟩).dist_le_mul (v (cl s) y)
              (by rw [Metric.mem_closedBall, dist_zero_right]
                  exact ((v (cl s)).norm_coe_le_norm y).trans ((v.norm_coe_le_norm (cl s)).trans
                    ((le_max_left ‖v‖ ‖u‖).trans (le_max_right T _))))
              (u (cl s) y)
              (by rw [Metric.mem_closedBall, dist_zero_right]
                  exact ((u (cl s)).norm_coe_le_norm y).trans ((u.norm_coe_le_norm (cl s)).trans
                    ((le_max_right ‖v‖ ‖u‖).trans (le_max_right T _))))
            rw [Real.dist_eq, Real.dist_eq] at hlip
            exact hlip.trans (mul_le_mul_of_nonneg_left (by
              rw [← Real.norm_eq_abs]; exact (v (cl s) - u (cl s)).norm_coe_le_norm y) L.coe_nonneg)
      _ = (L : ℝ) * ∫ s in (0 : ℝ)..t, ‖v (cl s) - u (cl s)‖ :=
          intervalIntegral.integral_const_mul (L : ℝ) φ
  have hzero := eq_zero_of_le_mul_intervalIntegral hT.le L.coe_nonneg hφ_cont
    (fun _ _ ↦ norm_nonneg _) hgron
  ext ⟨t, ht⟩ x
  have hφ0 := hzero t ht; have hcl_t : cl t = ⟨t, ht⟩ := Set.projIcc_of_mem hT.le ht
  dsimp only [φ] at hφ0; rw [hcl_t] at hφ0
  exact congrArg (fun g : E →ᵇ ℝ ↦ g x) (sub_eq_zero.mp (norm_eq_zero.mp hφ0))

end EuclidHeatSemilinear

/-! ### 5. Concrete Non-Degenerate Existence and Blow-Up Sharpness -/

section ConcreteAndBlowUp

/-- **Concrete unit-ball quadratic Neumann existence**: on the Euclidean open unit ball
`Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1` (`n ≥ 1`) with quadratic forcing `f(t, u) = u^2`
and constant initial datum `u₀ ≡ 1`, `IsMildNeumannSemilinearSol` admits a unique short-time
continuous mild solution on `[0, T]` for some `T > 0`. -/
theorem existsUnique_semilinearNeumann_quadratic_unitBall {n : ℕ} (hn : 0 < n) :
    let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty := ⟨0, Metric.mem_ball_self one_pos⟩
    let hbd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) := Metric.isBounded_ball
    let hlip : (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
        (EuclideanSpace ℝ (Fin (n - 1))) :=
      Convex.isLipschitzDomain_of_affineIsometryEquiv
        (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        Metric.isOpen_ball (TauCeti.PDE.euclideanSplitEquiv hn).toAffineIsometryEquiv
    ∃ (T : ℝ) (hT : 0 < T),
      ∃! u : C(Set.Icc (0 : ℝ) T, C(closure (Ω : Set (EuclideanSpace ℝ (Fin n))), ℝ)),
        IsMildNeumannSemilinearSol hn Ω hne hbd hlip
          (fun _ y ↦ y ^ 2) (ContinuousMap.const _ 1) T hT.le u := by
  refine existsUnique_mildNeumannSemilinearSol hn _ _ _ _ (fun _ y ↦ y ^ 2)
    (fun _ ↦ continuous_const) (fun R hR ↦ ⟨Real.toNNReal (2 * R), fun _ _ ↦ ?_⟩)
    (ContinuousMap.const _ 1)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx hy
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by linarith),
    show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le x y).trans (by linarith)) (abs_nonneg _)

/-- **Quadratic blow-up sharpness**: the scalar Cauchy problem `y'(t) = y(t)^2`, `y(0) = 1` admits
no continuous solution on `[0, T]` differentiable on `(0, T)` whenever `T ≥ 1`. -/
theorem not_exists_global_ode_quadratic_blowup {T : ℝ} (hT : 1 ≤ T) :
    ¬ ∃ y : ℝ → ℝ, ContinuousOn y (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Ioo 0 T, HasDerivAt y (y t ^ 2) t) ∧ y 0 = 1 := by
  rintro ⟨y, hy_cont, hy_deriv, hy0⟩
  have hy_mono : MonotoneOn y (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ y t ^ 2) (convex_Icc 0 T) hy_cont
      (fun t ht ↦ by rw [interior_Icc] at ht; exact (hy_deriv t ht).hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Icc] at ht; exact sq_nonneg (y t))
  have hy_ge_one : ∀ t ∈ Set.Icc 0 T, 1 ≤ y t := fun t ht ↦
    hy0.symm.trans_le (hy_mono (left_mem_Icc.mpr (zero_le_one.trans hT)) ht ht.1)
  have hy_ne_zero : ∀ t ∈ Set.Icc 0 1, y t ≠ 0 := fun t ht ↦
    (zero_lt_one.trans_le (hy_ge_one t ⟨ht.1, ht.2.trans hT⟩)).ne'
  let φ : ℝ → ℝ := fun t ↦ (y t)⁻¹ + t
  have hφ_anti : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun _ ↦ 0) (convex_Icc 0 1)
      (((hy_cont.mono (Icc_subset_Icc_right hT)).inv₀ hy_ne_zero).add continuousOn_id)
      (fun t ht ↦ ?_) (fun _ _ ↦ le_rfl)
    rw [interior_Icc] at ht
    have hy_ne : y t ≠ 0 := hy_ne_zero t ⟨ht.1.le, ht.2.le⟩
    have hinv' : HasDerivAt (fun s ↦ (y s)⁻¹) (-1) t := by
      refine ((hy_deriv t ⟨ht.1, ht.2.trans_le hT⟩).inv hy_ne).congr_deriv ?_; field_simp [hy_ne]
    exact ((hinv'.add (hasDerivAt_id t)).congr_deriv (by ring)).hasDerivWithinAt
  have hle : φ 1 ≤ φ 0 :=
    hφ_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hy1_pos : 0 < (y 1)⁻¹ :=
    inv_pos.mpr (zero_lt_one.trans_le (hy_ge_one 1 ⟨zero_le_one, hT⟩))
  simp only [φ, hy0, inv_one] at hle; linarith

end ConcreteAndBlowUp

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
