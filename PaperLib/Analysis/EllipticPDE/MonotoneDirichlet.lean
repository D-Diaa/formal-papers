/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.YoungMeasure
public import TauCeti.Analysis.PDE.DirichletProblem

import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.MaximumPrinciple.Strong
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Strong Positivity and Monotone Bounded Carathéodory Dirichlet Solvability

Strong positivity on arbitrary open domains, bounded Poincaré coercivity, and existence,
uniqueness, `L²`-stability, and `W^{1,2}_0`-convergence for `-div(a ∇u) + f(x, u) = Φ` with
bounded monotone Carathéodory `f` and symmetric `a`.

## Main declarations

* `TauCeti.PDE.UniformlyEllipticOn.ae_pos_of_energyFormH1_ge_const`,
  `TauCeti.PDE.UniformlyEllipticOn.ae_pos_of_isBounded_of_energyFormH1_ge_const`,
  `TauCeti.PDE.UniformlyEllipticOn.exists_coercive_energyFormH1_of_isBounded`,
  `TauCeti.PDE.UniformlyEllipticOn.norm_sub_le_of_monotone_dirichlet`,
  `TauCeti.PDE.UniformlyEllipticOn.existsUnique_monotone_dirichlet`,
  `TauCeti.PDE.UniformlyEllipticOn.tendsto_of_monotone_dirichlet`,
  `EllipticPDE.exists_monotone_dirichlet_witness_unitBall3`.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix Topology

namespace TauCeti.PDE

section StrongPositivityHelpers

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}

omit [mu.IsAddHaarMeasure] in
private lemma exists_closedBall_pos_measure_of_restrict_ne_zero
    (Omega : Opens (EuclideanSpace ℝ ι)) {S : Set (EuclideanSpace ℝ ι)}
    (hS : mu.restrict Omega S ≠ 0) : ∃ q : EuclideanSpace ℝ ι, ∃ r : ℝ, 0 < r ∧
      ball q (3 * r) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) ∧ mu.restrict (closedBall q r) S ≠ 0 := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ ι)
  have : Countable D := hDc.to_subtype
  let I := {p : D × {r : ℚ // 0 < r} //
    ball (p.1 : EuclideanSpace ℝ ι) (3 * (p.2 : ℝ)) ⊆ (Omega : Set (EuclideanSpace ℝ ι))}
  have hcov : (Omega : Set (EuclideanSpace ℝ ι)) ⊆
      ⋃ i : I, closedBall (i.1.1 : EuclideanSpace ℝ ι) (i.1.2 : ℝ) := fun x hx ↦ by
    obtain ⟨R, _, hRΩ⟩ := Metric.isOpen_iff.1 Omega.isOpen x hx
    obtain ⟨r, hr0, _⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < R / 4)
    obtain ⟨q, hq_ball, hqD⟩ := hDd.inter_open_nonempty (ball x (r : ℝ)) isOpen_ball
      ⟨x, mem_ball_self hr0⟩
    refine mem_iUnion.2 ⟨⟨(⟨q, hqD⟩, ⟨r, Rat.cast_pos.mp hr0⟩), fun y hy ↦ hRΩ ?_⟩,
      (mem_ball'.1 hq_ball).le⟩
    rw [mem_ball] at hy hq_ball ⊢; linarith [dist_triangle y q x, dist_comm x q ▸ hq_ball]
  by_contra! hall; apply hS; rw [Measure.restrict_apply' Omega.isOpen.measurableSet]
  have hsub_union : S ∩ (Omega : Set (EuclideanSpace ℝ ι)) ⊆
      ⋃ i : I, S ∩ closedBall (i.1.1 : EuclideanSpace ℝ ι) (i.1.2 : ℝ) := fun _ ⟨hxS, hxΩ⟩ ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hxΩ); exact mem_iUnion.2 ⟨i, hxS, hi⟩
  refine measure_mono_null hsub_union (measure_iUnion_null fun i ↦ by
    simpa only [Measure.restrict_apply' measurableSet_closedBall] using
      hall (i.1.1 : EuclideanSpace ℝ ι) (i.1.2 : ℝ) (Rat.cast_pos.mpr i.1.2.2) i.2)

private lemma restrictL_nonneg_supersolution {c₀ : ℝ} (hc₀ : 0 < c₀) {w : W1p0 mu Omega 2}
    (hw_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (w : W1p mu Omega 2) x)
    (hw_super : ∀ v : W1p0 mu Omega 2, (∀ᵐ x ∂mu.restrict Omega,
      0 ≤ W1p.value (v : W1p mu Omega 2) x) → ∫ x in Omega,
        c₀ * W1p.value (v : W1p mu Omega 2) x ∂mu ≤
          energyFormH1 a 0 0 (w : W1p mu Omega 2) (v : W1p mu Omega 2))
    {U : Opens (EuclideanSpace ℝ ι)} (hU : U ≤ Omega) :
    (∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (W1p.restrictL hU (w : W1p mu Omega 2)) x) ∧
    (∀ v : W1p0 mu U 2, (∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (v : W1p mu U 2) x) →
      0 ≤ energyFormH1 a 0 0 (W1p.restrictL hU (w : W1p mu Omega 2)) (v : W1p mu U 2)) := by
  have hwU : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value (W1p.restrictL hU (w : W1p mu Omega 2)) x := by
    filter_upwards [W1p.value_restrictL_ae hU (w : W1p mu Omega 2),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU) hw_nonneg]
      with _ hval hnn; exact hval ▸ hnn
  refine ⟨hwU, fun v hv ↦ ?_⟩
  let vExt : W1p0 mu Omega 2 := W1p0.extendByZeroL hU v
  have hvExt_val : (W1p.value (vExt : W1p mu Omega 2) : _ → ℝ) =ᵐ[mu.restrict Omega]
      (U : Set (EuclideanSpace ℝ ι)).indicator (W1p.value (v : W1p mu U 2) : _ → ℝ) := by
    simpa only [vExt, W1p0.value_extendByZeroL] using coeFn_extendByZeroLpₗᵢ ℝ
      U.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hU) (W1p.value (v : W1p mu U 2))
  have hvExt_nn : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (vExt : W1p mu Omega 2) x := by
    filter_upwards [hvExt_val, ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 hv)]
      with x hval hmem
    rw [hval]; by_cases hx : x ∈ (U : Set (EuclideanSpace ℝ ι))
    · rw [indicator_of_mem hx]; exact hmem hx
    · rw [indicator_of_notMem hx]
  refine ((integral_nonneg_of_ae (hvExt_nn.mono fun _ hx ↦ mul_nonneg hc₀.le hx)).trans
    (hw_super vExt hvExt_nn)).trans_eq ?_
  have hvExt_grad : (W1p.gradient (vExt : W1p mu Omega 2) : _ → _) =ᵐ[mu.restrict Omega]
      (U : Set (EuclideanSpace ℝ ι)).indicator (W1p.gradient (v : W1p mu U 2) : _ → _) := by
    simpa only [vExt, W1p0.gradient_extendByZeroL] using coeFn_extendByZeroLpₗᵢ ℝ
      U.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hU) (W1p.gradient (v : W1p mu U 2))
  rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
  have hcongr : (fun x ↦ matrixBilinearForm (a x) (W1p.gradient (vExt : W1p mu Omega 2) x)
      (W1p.gradient (w : W1p mu Omega 2) x)) =ᵐ[mu.restrict Omega]
      (U : Set (EuclideanSpace ℝ ι)).indicator (fun x ↦ matrixBilinearForm (a x)
        (W1p.gradient (v : W1p mu U 2) x)
        (W1p.gradient (W1p.restrictL hU (w : W1p mu Omega 2)) x)) := by
    filter_upwards [hvExt_grad, ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1
      (W1p.gradient_restrictL_ae hU (w : W1p mu Omega 2)))] with x hgv hgw
    by_cases hx : x ∈ (U : Set (EuclideanSpace ℝ ι))
    · rw [indicator_of_mem hx, hgv, indicator_of_mem hx, hgw hx]
    · rw [indicator_of_notMem hx, hgv, indicator_of_notMem hx, map_zero, zero_apply]
  rw [integral_congr_ae hcongr, integral_indicator U.isOpen.measurableSet,
    Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.mpr hU)]

private lemma pos_integral_mul_bump {q : EuclideanSpace ℝ ι} (b : ContDiffBump q)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hballΩ : ball q b.rOut ⊆ (Omega : Set (EuclideanSpace ℝ ι))) :
    0 < ∫ x in Omega, c₀ * b x ∂mu := by
  have hmono : ∫ x in ball q b.rIn, c₀ * b x ∂mu ≤ ∫ x in Omega, c₀ * b x ∂mu :=
    setIntegral_mono_set ((continuous_const.mul b.continuous).integrable_of_hasCompactSupport
      b.hasCompactSupport.mul_left |>.integrableOn)
      (ae_of_all _ fun _ ↦ mul_nonneg hc₀.le b.nonneg)
      ((ball_subset_ball b.rIn_lt_rOut.le).trans hballΩ).eventuallySubset
  have hball_eq : ∫ x in ball q b.rIn, c₀ * b x ∂mu = c₀ * mu.real (ball q b.rIn) := by
    have h1 : (fun x ↦ c₀ * b x) =ᵐ[mu.restrict (ball q b.rIn)] fun _ ↦ c₀ :=
      (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
        dsimp only; rw [b.one_of_mem_closedBall (ball_subset_closedBall hx), mul_one]
    rw [integral_congr_ae h1, setIntegral_const, smul_eq_mul, mul_comm]
  have hball_pos : 0 < mu.real (ball q b.rIn) :=
    ENNReal.toReal_pos (measure_ball_pos mu q b.rIn_pos).ne' measure_ball_lt_top.ne
  linarith [mul_pos hc₀ hball_pos]

end StrongPositivityHelpers

section StrongPositivity

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}

/-- **Strong positivity on arbitrary (possibly disconnected) open domains.** -/
theorem UniformlyEllipticOn.ae_pos_of_energyFormH1_ge_const
    (hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {c₀ : ℝ} (hc₀ : 0 < c₀) {w : W1p0 mu Omega 2}
    (hw_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (w : W1p mu Omega 2) x)
    (hw_super : ∀ v : W1p0 mu Omega 2, (∀ᵐ x ∂mu.restrict Omega,
      0 ≤ W1p.value (v : W1p mu Omega 2) x) → ∫ x in Omega,
        c₀ * W1p.value (v : W1p mu Omega 2) x ∂mu ≤
          energyFormH1 a 0 0 (w : W1p mu Omega 2) (v : W1p mu Omega 2)) :
    ∀ᵐ x ∂mu.restrict Omega, 0 < W1p.value (w : W1p mu Omega 2) x := by
  by_contra hnot
  let S : Set (EuclideanSpace ℝ ι) := {x | W1p.value (w : W1p mu Omega 2) x ≤ 0}
  have hS_pos : mu.restrict Omega S ≠ 0 := fun h0 ↦
    hnot (by rw [ae_iff]; exact measure_mono_null (fun _ hx ↦ le_of_not_gt hx) h0)
  obtain ⟨q, r, hr, hballΩ, hi_pos⟩ :=
    exists_closedBall_pos_measure_of_restrict_ne_zero Omega hS_pos
  set U : Opens (EuclideanSpace ℝ ι) := ⟨ball q (3 * r), isOpen_ball⟩
  have hU : U ≤ Omega := hballΩ
  have hKU : closedBall q r ⊆ (U : Set (EuclideanSpace ℝ ι)) := closedBall_subset_ball (by linarith)
  obtain ⟨hwU_nn, hwU_super⟩ := restrictL_nonneg_supersolution hc₀ hw_nonneg hw_super hU
  have hfreq : ∀ ε > 0, ∃ᵐ x ∂mu.restrict (closedBall q r),
      W1p.value (W1p.restrictL hU (w : W1p mu Omega 2)) x < 0 + ε := fun ε hε ↦ by
    have hfreqS : ∃ᵐ x ∂mu.restrict (closedBall q r), x ∈ S := by
      rw [Filter.Frequently, ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hi_pos
    exact (hfreqS.and_eventually (ae_restrict_of_ae_restrict_of_subset hKU
      (W1p.value_restrictL_ae hU (w : W1p mu Omega 2)))).mono fun _ ⟨hxS, hxeq⟩ ↦ by
      rw [hxeq, zero_add]; exact lt_of_le_of_lt hxS hε
  have hw_grad_U := W1p.gradient_ae_eq_zero_of_value_ae_eq_zero hU <| by
    have hwU_zero := (hEll.mono_set hU).ae_value_eq_of_frequently_lt_add_of_isCompact
      (ha.mono_measure (Measure.restrict_mono hU le_rfl))
      (convex_ball q (3 * r)).isPreconnected hwU_super hwU_nn (isCompact_closedBall q r) hKU hfreq
    filter_upwards [hwU_zero, W1p.value_restrictL_ae hU (w : W1p mu Omega 2)] with _ hx hxeq
    exact hxeq.symm.trans hx
  let b : ContDiffBump q := ⟨r, 2 * r, hr, by linarith⟩
  let φ : 𝓓(Omega, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport,
    b.tsupport_eq ▸ (closedBall_subset_ball (by linarith)).trans hU⟩
  let vφ : W1p0 mu Omega 2 :=
    ⟨W1p.ofTestFunctionₗ mu Omega 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have henergy_zero : energyFormH1 a 0 0 (w : W1p mu Omega 2) (vφ : W1p mu Omega 2) = 0 := by
    rw [energyFormH1_zero_zero_eq_setIntegral]
    have hgradφ_ae : W1p.gradient (vφ : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
        fun x ↦ ∇ (b : EuclideanSpace ℝ ι → ℝ) x := by
      change W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) =ᵐ[mu.restrict Omega] _
      rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae (mu := mu) 2 φ
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 hw_grad_U),
      hgradφ_ae] with x hgw hgφ
    simp only [Pi.zero_apply]; by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
    · rw [hgw hxU, map_zero]
    · have hxt : x ∉ tsupport (b : EuclideanSpace ℝ ι → ℝ) := fun hx ↦
        hxU (closedBall_subset_ball (by linarith) (b.tsupport_eq ▸ hx))
      rw [hgφ, gradient_of_notMem_tsupport hxt, map_zero, zero_apply]
  have hint_pos : 0 < ∫ x in Omega, c₀ * W1p.value (vφ : W1p mu Omega 2) x ∂mu := by
    rw [integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) φ).mono fun x hx ↦ by
      change c₀ * W1p.value (W1p.ofTestFunctionₗ mu Omega 2 φ) x = c₀ * b x; rw [hx]; rfl)]
    exact pos_integral_mul_bump b hc₀ ((ball_subset_ball (by linarith : 2 * r ≤ 3 * r)).trans hU)
  linarith [hw_super vφ ((W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := 2) φ).mono
    fun _ hx ↦ hx ▸ b.nonneg)]

/-- **Coercivity of the principal divergence energy form on bounded domains.** -/
theorem UniformlyEllipticOn.exists_coercive_energyFormH1_of_isBounded
    (hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) :
    ∃ c_coer : ℝ, 0 < c_coer ∧ ∀ w : W1p0 mu Omega 2,
      c_coer * ‖w‖ ^ 2 ≤ energyFormH1 a 0 0 (w : W1p mu Omega 2) (w : W1p mu Omega 2) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  have hOm_lt : mu (Omega : Set (EuclideanSpace ℝ ι)) ≠ ∞ := hOmega.measure_lt_top.ne
  obtain ⟨P, hPfin, hP⟩ : ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ v : W1p0 mu Omega 2,
      eLpNorm (W1p.value (v : W1p mu Omega 2)) 2 (mu.restrict Omega) ≤
        P * ‖W1p.gradient (v : W1p mu Omega 2)‖ₑ :=
    ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hfin, sub_zero]; positivity) hOm_lt), fun v ↦
      W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (mu := mu) (q := 2)
        ENNReal.ofNat_ne_top hOm_lt le_rfl (δ := 0) (by simp) (by rw [hfin]; positivity) v.2⟩
  have hPR : ∀ v : W1p0 mu Omega 2, ‖W1p.value (v : W1p mu Omega 2)‖ ≤
      P.toReal * ‖W1p.gradient (v : W1p mu Omega 2)‖ := fun v ↦ by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hPfin eNorm_ne_top) (hP v)
    rwa [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_def] at hle
  refine ⟨lam / (P.toReal ^ 2 + 1), div_pos hEll.pos (by positivity), fun w ↦ ?_⟩
  simpa only [Submodule.norm_coe] using
    hEll.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift (b := 0) (c := 0) (gamma := 0)
      ha aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) (hPR w)

/-- **Strong positivity on bounded open domains.** -/
theorem UniformlyEllipticOn.ae_pos_of_isBounded_of_energyFormH1_ge_const
    (hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {w : W1p0 mu Omega 2} (hw_super : ∀ v : W1p0 mu Omega 2, (∀ᵐ x ∂mu.restrict Omega,
      0 ≤ W1p.value (v : W1p mu Omega 2) x) → ∫ x in Omega,
        c₀ * W1p.value (v : W1p mu Omega 2) x ∂mu ≤
          energyFormH1 a 0 0 (w : W1p mu Omega 2) (v : W1p mu Omega 2)) :
    ∀ᵐ x ∂mu.restrict Omega, 0 < W1p.value (w : W1p mu Omega 2) x := by
  obtain ⟨c_coer, hc_coer, hcoer⟩ := hEll.exists_coercive_energyFormH1_of_isBounded ha hOmega
  have hnonpos : ∀ᵐ x ∂mu.restrict Omega, W1p.value (-(w : W1p mu Omega 2)) x ≤ 0 := by
    refine value_nonpos_of_energyFormH1_nonpos (W1p.posPart_mem_w1p0Submodule ENNReal.ofNat_ne_top
      ((w1p0Submodule mu Omega 2).neg_mem w.2)) hc_coer hcoer fun v hv ↦ ?_
    rw [energyFormH1_neg_left]
    linarith [hw_super v hv, integral_nonneg_of_ae (hv.mono fun _ hx ↦ mul_nonneg hc₀.le hx)]
  exact hEll.ae_pos_of_energyFormH1_ge_const ha hc₀ (by
    filter_upwards [hnonpos, W1p.value_neg_ae (w : W1p mu Omega 2)] with _ hx hneg
    rw [hneg, Pi.neg_apply] at hx; linarith) hw_super

end StrongPositivity

section PotentialHelpers

variable {E : Type*} [MeasurableSpace E]

private def caratheodoryPotential (f : E → ℝ → ℝ) (x : E) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, f x t

private lemma hasDerivAt_caratheodoryPotential {f : E → ℝ → ℝ}
    (hf_car : IsCaratheodoryIntegrand f) (x : E) (s : ℝ) :
    HasDerivAt (caratheodoryPotential f x) (f x s) s :=
  intervalIntegral.integral_hasDerivAt_right ((hf_car.continuous_snd x).intervalIntegrable 0 s)
    ((hf_car.continuous_snd x).stronglyMeasurableAtFilter volume (𝓝 s))
    (hf_car.continuous_snd x).continuousAt

private lemma isCaratheodoryIntegrand_caratheodoryPotential {f : E → ℝ → ℝ}
    (hf_car : IsCaratheodoryIntegrand f) : IsCaratheodoryIntegrand (caratheodoryPotential f) := by
  refine isCaratheodoryIntegrand_iff.2 ⟨fun s ↦ ?_, fun x ↦ continuous_iff_continuousAt.2
    fun s ↦ (hasDerivAt_caratheodoryPotential hf_car x s).continuousAt⟩
  let c : ℝ := if (0 : ℝ) ≤ s then 1 else -1
  rw [show (fun x ↦ caratheodoryPotential f x s) = fun x ↦ c • ∫ t in uIoc (0 : ℝ) s, f x t
    from funext fun x ↦ intervalIntegral.intervalIntegral_eq_integral_uIoc (f x) 0 s volume]
  exact ((hf_car.stronglyMeasurable_uncurry.integral_prod_right
    (ν := volume.restrict (uIoc (0 : ℝ) s))).const_smul c).measurable

private lemma convexOn_caratheodoryPotential {f : E → ℝ → ℝ}
    (hf_car : IsCaratheodoryIntegrand f) {x : E} (hmono : Monotone (f x)) :
    ConvexOn ℝ univ (caratheodoryPotential f x) :=
  Monotone.convexOn_univ_of_deriv
    (fun s ↦ (hasDerivAt_caratheodoryPotential hf_car x s).differentiableAt)
    ((funext fun s ↦ (hasDerivAt_caratheodoryPotential hf_car x s).deriv).symm ▸ hmono)

private lemma abs_caratheodoryPotential_sub_le {f : E → ℝ → ℝ} (hf_car : IsCaratheodoryIntegrand f)
    {x : E} {M : ℝ} (hbdd : ∀ s : ℝ, |f x s| ≤ M) (s₁ s₂ : ℝ) :
    |caratheodoryPotential f x s₂ - caratheodoryPotential f x s₁| ≤ M * |s₂ - s₁| := by
  dsimp only [caratheodoryPotential]
  rw [intervalIntegral.integral_interval_sub_left
    ((hf_car.continuous_snd x).intervalIntegrable 0 s₂)
    ((hf_car.continuous_snd x).intervalIntegrable 0 s₁), ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦
    (Real.norm_eq_abs _).trans_le (hbdd t)

private lemma abs_caratheodoryPotential_le {f : E → ℝ → ℝ} (hf_car : IsCaratheodoryIntegrand f)
    {x : E} {M : ℝ} (hbdd : ∀ s : ℝ, |f x s| ≤ M) (s : ℝ) :
    |caratheodoryPotential f x s| ≤ M * |s| := by
  have h0 : caratheodoryPotential f x 0 = 0 := intervalIntegral.integral_same
  simpa only [h0, sub_zero] using abs_caratheodoryPotential_sub_le hf_car hbdd 0 s

end PotentialHelpers

section MonotoneDirichletHelpers

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}

omit [mu.IsAddHaarMeasure] in
private lemma memLp_energyIntegrand_zero_zero [DecidableEq ι]
    (hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) :
    MemLp (fun x ↦ energyIntegrand (a x) ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
      ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
    hEll.upper_nonneg ha aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx eta xi ↦ hEll.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma value_smul_add_smul_ae (s t : ℝ) (u v : W1p0 mu Omega 2) :
    W1p.value ((s • u + t • v : W1p0 mu Omega 2) : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
      fun x ↦ s * W1p.value (u : W1p mu Omega 2) x + t * W1p.value (v : W1p mu Omega 2) x := by
  rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
  filter_upwards [W1p.value_add_ae (s • (u : W1p mu Omega 2)) (t • (v : W1p mu Omega 2)),
    W1p.value_smul_ae s (u : W1p mu Omega 2),
    W1p.value_smul_ae t (v : W1p mu Omega 2)] with x hadd hsu htv
  rw [hadd, Pi.add_apply, hsu, htv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma integral_mul_value_le_l2_mul_norm {g : EuclideanSpace ℝ ι → ℝ}
    (hg : MemLp g 2 (mu.restrict Omega)) (w : W1p0 mu Omega 2) :
    ∫ x in Omega, |g x * W1p.value (w : W1p mu Omega 2) x| ∂mu ≤
      (∫ x in Omega, g x ^ 2 ∂mu) ^ (1 / 2 : ℝ) * ‖w‖ := by
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hg :
      MemLp g (ENNReal.ofReal 2) (mu.restrict Omega))
    (by simpa only [ENNReal.ofReal_ofNat] using Lp.memLp (W1p.value (w : W1p mu Omega 2)) :
      MemLp (fun x ↦ W1p.value (w : W1p mu Omega 2) x) (ENNReal.ofReal 2) (mu.restrict Omega))
  have hlhs : ∫ x in Omega, |g x * W1p.value (w : W1p mu Omega 2) x| ∂mu =
      ∫ x in Omega, ‖g x‖ * ‖W1p.value (w : W1p mu Omega 2) x‖ ∂mu :=
    integral_congr_ae (.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, abs_mul])
  rw [hlhs]; refine hcs.trans ?_
  rw [show (∫ x in Omega, ‖g x‖ ^ (2 : ℝ) ∂mu) ^ (1 / 2 : ℝ) = (∫ x in Omega, g x ^ 2 ∂mu) ^
      (1 / 2 : ℝ) from by simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs],
    show (∫ x in Omega, ‖W1p.value (w : W1p mu Omega 2) x‖ ^ (2 : ℝ) ∂mu) ^ (1 / 2 : ℝ) =
      ‖W1p.value (w : W1p mu Omega 2)‖ from by
      simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, W1p.integral_value_sq_eq_norm_value_sq,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]]
  exact mul_le_mul_of_nonneg_left ((W1p.norm_value_le (w : W1p mu Omega 2)).trans_eq
    (Submodule.norm_coe w).symm) (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)

private lemma setIntegral_abs_value_le
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (v : W1p0 mu Omega 2) :
    ∫ x in Omega, |W1p.value (v : W1p mu Omega 2) x| ∂mu ≤
      √(mu.real (Omega : Set (EuclideanSpace ℝ ι))) * ‖v‖ := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
  simpa only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one,
    Measure.restrict_apply_univ, measureReal_def, Real.sqrt_eq_rpow] using
    integral_mul_value_le_l2_mul_norm ((memLp_top_const (1 : ℝ)).mono_exponent le_top) v

private lemma setIntegral_monotone_mul_sub_nonneg
    {f : EuclideanSpace ℝ ι → ℝ → ℝ} (hf_mono : ∀ᵐ x ∂mu.restrict Omega, Monotone (f x))
    (u₁ u₂ : W1p0 mu Omega 2) :
    0 ≤ ∫ x in Omega, (f x (W1p.value (u₁ : W1p mu Omega 2) x) -
      f x (W1p.value (u₂ : W1p mu Omega 2) x)) *
      W1p.value ((u₁ - u₂ : W1p0 mu Omega 2) : W1p mu Omega 2) x ∂mu := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf_mono, W1p.value_sub_ae (u₁ : W1p mu Omega 2) (u₂ : W1p mu Omega 2)]
    with x hx hxsub
  change (f x (W1p.value (u₁ : W1p mu Omega 2) x) - f x (W1p.value (u₂ : W1p mu Omega 2) x)) *
      W1p.value ((u₁ : W1p mu Omega 2) - (u₂ : W1p mu Omega 2)) x ≥ 0
  rw [hxsub, Pi.sub_apply]
  rcases le_total (W1p.value (u₂ : W1p mu Omega 2) x) (W1p.value (u₁ : W1p mu Omega 2) x) with h | h
  · exact mul_nonneg (sub_nonneg.2 (hx h)) (sub_nonneg.2 h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hx h)) (sub_nonpos.2 h)

private lemma integrable_caratheodoryPotential_comp
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {f : EuclideanSpace ℝ ι → ℝ → ℝ} (hf_car : IsCaratheodoryIntegrand f)
    {M' : ℝ} (hf_bdd' : ∀ᵐ x ∂mu.restrict Omega, ∀ s : ℝ, |f x s| ≤ M') (u : W1p0 mu Omega 2) :
    Integrable (fun x ↦ caratheodoryPotential f x (W1p.value (u : W1p mu Omega 2) x))
      (mu.restrict Omega) := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
  refine (isCaratheodoryIntegrand_caratheodoryPotential hf_car).integrable_comp_of_bound
    (Lp.memLp (W1p.value (u : W1p mu Omega 2))).aestronglyMeasurable
    (((Lp.memLp (W1p.value (u : W1p mu Omega 2))).integrable one_le_two).norm.const_mul M')
    (hf_bdd'.mono fun _ hx ↦ by
      simpa only [Real.norm_eq_abs] using abs_caratheodoryPotential_le hf_car hx _)

private lemma abs_integral_caratheodoryPotential_sub_le
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {f : EuclideanSpace ℝ ι → ℝ → ℝ} (hf_car : IsCaratheodoryIntegrand f)
    {M' : ℝ} (hM'_nn : 0 ≤ M') (hf_bdd' : ∀ᵐ x ∂mu.restrict Omega, ∀ s : ℝ, |f x s| ≤ M')
    (v u : W1p0 mu Omega 2) :
    |∫ x in Omega, caratheodoryPotential f x (W1p.value (v : W1p mu Omega 2) x) ∂mu -
        ∫ x in Omega, caratheodoryPotential f x (W1p.value (u : W1p mu Omega 2) x) ∂mu| ≤
      M' * √(mu.real (Omega : Set (EuclideanSpace ℝ ι))) * ‖v - u‖ := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
  have hv_int := integrable_caratheodoryPotential_comp hOmega hf_car hf_bdd' v
  have hu_int := integrable_caratheodoryPotential_comp hOmega hf_car hf_bdd' u
  rw [← integral_sub hv_int hu_int]
  have hint_diff := ((Lp.memLp (W1p.value ((v - u : W1p0 mu Omega 2) : W1p mu Omega 2))).integrable
    one_le_two).norm.const_mul M'
  have hae_le : (fun x ↦ |caratheodoryPotential f x (W1p.value (v : W1p mu Omega 2) x) -
        caratheodoryPotential f x (W1p.value (u : W1p mu Omega 2) x)|) ≤ᵐ[mu.restrict Omega]
      fun x ↦ M' * |W1p.value ((v - u : W1p0 mu Omega 2) : W1p mu Omega 2) x| := by
    filter_upwards [hf_bdd', W1p.value_sub_ae (v : W1p mu Omega 2) (u : W1p mu Omega 2)]
      with x hx hsv
    change |caratheodoryPotential f x (W1p.value (v : W1p mu Omega 2) x) -
        caratheodoryPotential f x (W1p.value (u : W1p mu Omega 2) x)| ≤
      M' * |W1p.value ((v : W1p mu Omega 2) - (u : W1p mu Omega 2)) x|
    rw [hsv, Pi.sub_apply]; exact abs_caratheodoryPotential_sub_le hf_car hx _ _
  calc _ ≤ ∫ x in Omega, |caratheodoryPotential f x (W1p.value (v : W1p mu Omega 2) x) -
          caratheodoryPotential f x (W1p.value (u : W1p mu Omega 2) x)| ∂mu :=
        abs_integral_le_integral_abs
    _ ≤ M' * ∫ x in Omega, |W1p.value ((v - u : W1p0 mu Omega 2) : W1p mu Omega 2) x| ∂mu := by
        rw [← integral_const_mul]; exact integral_mono_ae (hv_int.sub hu_int).abs hint_diff hae_le
    _ ≤ M' * (√(mu.real (Omega : Set (EuclideanSpace ℝ ι))) * ‖v - u‖) :=
        mul_le_mul_of_nonneg_left (setIntegral_abs_value_le hOmega (v - u)) hM'_nn
    _ = _ := by ring

private def monoDirichletJ (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → ℝ → ℝ) (Φ : Lp ℝ 2 (mu.restrict Omega))
    (u : W1p0 mu Omega 2) : ℝ :=
  (1 / 2 : ℝ) * energyFormH1 a 0 0 (u : W1p mu Omega 2) (u : W1p mu Omega 2) +
    ∫ x in Omega, caratheodoryPotential f x (W1p.value (u : W1p mu Omega 2) x) ∂mu -
    ∫ x in Omega, Φ x * W1p.value (u : W1p mu Omega 2) x ∂mu

private lemma real_half_quad_strict_lt {s t buu buv bvv d : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : s + t = 1) (hd : 0 < d) (hsub : d = buu - 2 * buv + bvv) :
    (1 / 2 : ℝ) * (s ^ 2 * buu + 2 * s * t * buv + t ^ 2 * bvv) <
      s * ((1 / 2 : ℝ) * buu) + t * ((1 / 2 : ℝ) * bvv) := by
  have hid : s * ((1 / 2 : ℝ) * buu) + t * ((1 / 2 : ℝ) * bvv) -
      (1 / 2 : ℝ) * (s ^ 2 * buu + 2 * s * t * buv + t ^ 2 * bvv) = (1 / 2 : ℝ) * (s * t * d) := by
    rw [hsub]; linear_combination -((1 / 2 : ℝ) * s * buu + (1 / 2 : ℝ) * t * bvv) * hst
  linarith [mul_pos (mul_pos hs ht) hd]

private lemma energyFormH1_half_strict_lt [DecidableEq ι]
    (hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_symm : ∀ᵐ x ∂mu.restrict Omega, (a x).IsSymm)
    {c_coer : ℝ} (hc_coer : 0 < c_coer) (hcoer : ∀ w : W1p0 mu Omega 2,
      c_coer * ‖w‖ ^ 2 ≤ energyFormH1 a 0 0 (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    {u v : W1p0 mu Omega 2} (huv : u ≠ v) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) :
    (1 / 2 : ℝ) * energyFormH1 a 0 0 ((s • u + t • v : W1p0 mu Omega 2) : W1p mu Omega 2)
        ((s • u + t • v : W1p0 mu Omega 2) : W1p mu Omega 2) <
      s * ((1 / 2 : ℝ) * energyFormH1 a 0 0 (u : W1p mu Omega 2) (u : W1p mu Omega 2)) +
        t * ((1 / 2 : ℝ) * energyFormH1 a 0 0 (v : W1p mu Omega 2) (v : W1p mu Omega 2)) := by
  let B := energyFormH1L0 (memLp_energyIntegrand_zero_zero hEll ha)
  have hsymm : B u v = B v u := by
    simp only [B, energyFormH1L0_apply]; exact energyFormH1_comm_of_isSymm_ae ha_symm _ _
  have hB_exp : B (s • u + t • v) (s • u + t • v) =
      s ^ 2 * B u u + 2 * s * t * B u v + t ^ 2 * B v v := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]; ring
  have hB_sub : B (u - v) (u - v) = B u u - 2 * B u v + B v v := by
    simp only [map_sub, sub_apply, hsymm]; ring
  have hnorm_pos : 0 < ‖u - v‖ := by
    change 0 < ‖((u - v : W1p0 mu Omega 2) : Sobolev1JetLp mu Omega 2)‖
    exact norm_pos_iff.mpr fun h0 ↦ huv (sub_eq_zero.mp (Subtype.ext (Subtype.ext h0)))
  have hdiff_pos : 0 < B (u - v) (u - v) := (mul_pos hc_coer (pow_pos hnorm_pos 2)).trans_le
    (by simpa only [B, energyFormH1L0_apply] using hcoer (u - v))
  have hlt := real_half_quad_strict_lt hs ht hst hdiff_pos hB_sub
  rw [← hB_exp] at hlt; simpa only [B, energyFormH1L0_apply] using hlt

private lemma monoDirichletJ_strictConvexOn [DecidableEq ι]
    (hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_symm : ∀ᵐ x ∂mu.restrict Omega, (a x).IsSymm)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {c_coer : ℝ}
    (hc_coer : 0 < c_coer) (hcoer : ∀ w : W1p0 mu Omega 2,
      c_coer * ‖w‖ ^ 2 ≤ energyFormH1 a 0 0 (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    {f : EuclideanSpace ℝ ι → ℝ → ℝ} (hf_car : IsCaratheodoryIntegrand f)
    (hf_mono : ∀ᵐ x ∂mu.restrict Omega, Monotone (f x)) {M' : ℝ}
    (hf_bdd' : ∀ᵐ x ∂mu.restrict Omega, ∀ s : ℝ, |f x s| ≤ M') (Φ : Lp ℝ 2 (mu.restrict Omega)) :
    StrictConvexOn ℝ univ (monoDirichletJ (mu := mu) (Omega := Omega) a f Φ) := by
  refine ⟨convex_univ, fun u _ v _ huv s t hs ht hst ↦ ?_⟩
  have hF_int := integrable_caratheodoryPotential_comp hOmega hf_car hf_bdd'
  have hF_conv : ∫ x in Omega, caratheodoryPotential f x
        (W1p.value ((s • u + t • v : W1p0 mu Omega 2) : W1p mu Omega 2) x) ∂mu ≤
      s * ∫ x in Omega, caratheodoryPotential f x (W1p.value (u : W1p mu Omega 2) x) ∂mu +
        t * ∫ x in Omega, caratheodoryPotential f x (W1p.value (v : W1p mu Omega 2) x) ∂mu := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hF_int u).const_mul s) ((hF_int v).const_mul t)]
    refine integral_mono_ae (hF_int (s • u + t • v))
      (((hF_int u).const_mul s).add ((hF_int v).const_mul t)) ?_
    filter_upwards [value_smul_add_smul_ae s t u v, hf_mono] with _ hx hmono
    rw [hx]; simpa only [smul_eq_mul] using
      (convexOn_caratheodoryPotential hf_car hmono).2 (mem_univ _) (mem_univ _) hs.le ht.le hst
  have hΦ_lin : ∫ x in Omega, Φ x * W1p.value ((s • u + t • v : W1p0 mu Omega 2) :
        W1p mu Omega 2) x ∂mu = s * ∫ x in Omega, Φ x * W1p.value (u : W1p mu Omega 2) x ∂mu +
      t * ∫ x in Omega, Φ x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
    simp only [← dirichletForcing_apply_eq_setIntegral, map_add, map_smul, smul_eq_mul]
  have hJ1 := energyFormH1_half_strict_lt hEll ha ha_symm hc_coer hcoer huv hs ht hst
  dsimp only [monoDirichletJ]; simp only [smul_eq_mul]; linarith [hF_conv, hΦ_lin]

private lemma monoDirichletJ_continuous [DecidableEq ι]
    (hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {f : EuclideanSpace ℝ ι → ℝ → ℝ} (hf_car : IsCaratheodoryIntegrand f) {M' : ℝ}
    (hM'_nn : 0 ≤ M') (hf_bdd' : ∀ᵐ x ∂mu.restrict Omega, ∀ s : ℝ, |f x s| ≤ M')
    (Φ : Lp ℝ 2 (mu.restrict Omega)) : Continuous (monoDirichletJ (mu := mu) a f Φ) := by
  have hcoeff := memLp_energyIntegrand_zero_zero hEll ha
  have h1 : Continuous fun u : W1p0 mu Omega 2 ↦
      (1 / 2 : ℝ) * energyFormH1 a 0 0 (u : W1p mu Omega 2) (u : W1p mu Omega 2) :=
    continuous_const.mul (((energyFormH1L0 hcoeff).isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)).congr fun u ↦ energyFormH1L0_apply hcoeff u u)
  have h2 : Continuous fun u : W1p0 mu Omega 2 ↦
      ∫ x in Omega, caratheodoryPotential f x (W1p.value (u : W1p mu Omega 2) x) ∂mu := by
    rw [Metric.continuous_iff]; intro u ε hε
    set K : ℝ := M' * √(mu.real (Omega : Set (EuclideanSpace ℝ ι))) + 1
    have hK : 0 < K := by positivity
    refine ⟨ε / K, div_pos hε hK, fun v hv ↦ ?_⟩; rw [dist_eq_norm] at hv; rw [Real.dist_eq]
    have hsub := abs_integral_caratheodoryPotential_sub_le hOmega hf_car hM'_nn hf_bdd' v u
    have hmul := mul_le_mul_of_nonneg_left hv.le (by positivity :
      0 ≤ M' * √(mu.real (Omega : Set (EuclideanSpace ℝ ι))))
    have hlt := mul_lt_mul_of_pos_right (by dsimp [K]; linarith :
      M' * √(mu.real (Omega : Set (EuclideanSpace ℝ ι))) < K) (div_pos hε hK)
    rw [mul_div_cancel₀ ε hK.ne'] at hlt; linarith
  exact (h1.add h2).sub ((dirichletForcing Φ).continuous.congr fun u ↦
    dirichletForcing_apply_eq_setIntegral Φ u)

private lemma monoDirichletJ_coercive
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {c_coer : ℝ}
    (hc_coer : 0 < c_coer) (hcoer : ∀ w : W1p0 mu Omega 2,
      c_coer * ‖w‖ ^ 2 ≤ energyFormH1 a 0 0 (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    {f : EuclideanSpace ℝ ι → ℝ → ℝ} (hf_car : IsCaratheodoryIntegrand f) {M' : ℝ}
    (hM'_nn : 0 ≤ M') (hf_bdd' : ∀ᵐ x ∂mu.restrict Omega, ∀ s : ℝ, |f x s| ≤ M')
    (Φ : Lp ℝ 2 (mu.restrict Omega)) : IsNormCoerciveOn (fun u : W1p0 mu Omega 2 ↦
      (monoDirichletJ (mu := mu) (Omega := Omega) a f Φ u : EReal)) univ := by
  set C₁ : ℝ := M' * √(mu.real (Omega : Set (EuclideanSpace ℝ ι))) + ‖Φ‖
  refine isNormCoerciveOn_of_rpow_norm_le (α := c_coer / 4) (β := C₁ ^ 2 / c_coer) (p := 2)
    (by positivity) (by norm_num) fun u _ ↦ EReal.coe_le_coe_iff.mpr ?_
  have h0 : ∫ x in Omega, caratheodoryPotential f x
      (W1p.value ((0 : W1p0 mu Omega 2) : W1p mu Omega 2) x) ∂mu = 0 := integral_eq_zero_of_ae (by
    have hv0 : W1p.value ((0 : W1p0 mu Omega 2) : W1p mu Omega 2) =ᵐ[mu.restrict Omega] 0 := by
      rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
    refine hv0.mono fun x hx ↦ ?_
    change caratheodoryPotential f x (W1p.value ((0 : W1p0 mu Omega 2) : W1p mu Omega 2) x) = 0
    rw [hx, Pi.zero_apply]; exact intervalIntegral.integral_same)
  have h2 := abs_integral_caratheodoryPotential_sub_le hOmega hf_car hM'_nn hf_bdd' u 0
  rw [sub_zero, h0, sub_zero] at h2
  have h3 : |∫ x in Omega, Φ x * W1p.value (u : W1p mu Omega 2) x ∂mu| ≤ ‖Φ‖ * ‖u‖ := by
    rw [← dirichletForcing_apply_eq_setIntegral]
    exact (Real.norm_eq_abs _).symm.trans_le (norm_dirichletForcing_apply_le Φ u)
  have hsq : 0 ≤ (c_coer / 4) * ‖u‖ ^ 2 + C₁ ^ 2 / c_coer - C₁ * ‖u‖ :=
    le_of_le_of_eq (div_nonneg (sq_nonneg (c_coer / 2 * ‖u‖ - C₁)) hc_coer.le)
      (by field_simp [hc_coer.ne']; ring)
  rw [Real.rpow_two]; dsimp only [monoDirichletJ]
  linarith [hcoer u, h2, h3, hsq, neg_abs_le (∫ x in Omega, caratheodoryPotential f x
    (W1p.value (u : W1p mu Omega 2) x) ∂mu),
    le_abs_self (∫ x in Omega, Φ x * W1p.value (u : W1p mu Omega 2) x ∂mu)]

private lemma monoDirichletJ_potential_diff_quot_tendsto
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {f : EuclideanSpace ℝ ι → ℝ → ℝ} (hf_car : IsCaratheodoryIntegrand f)
    {M' : ℝ} (hf_bdd' : ∀ᵐ x ∂mu.restrict Omega, ∀ s : ℝ, |f x s| ≤ M') (u v : W1p0 mu Omega 2) :
    Tendsto (fun n : ℕ ↦ (∫ x in Omega, caratheodoryPotential f x
        (W1p.value ((u + (1 / ((n : ℝ) + 1)) • v : W1p0 mu Omega 2) : W1p mu Omega 2) x) ∂mu -
      ∫ x in Omega, caratheodoryPotential f x (W1p.value (u : W1p mu Omega 2) x) ∂mu) /
        (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (∫ x in Omega, f x (W1p.value (u : W1p mu Omega 2) x) *
        W1p.value (v : W1p mu Omega 2) x ∂mu)) := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
  have hF_car := isCaratheodoryIntegrand_caratheodoryPotential hf_car
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp [t]; positivity
  let g : ℕ → EuclideanSpace ℝ ι → ℝ := fun n x ↦
    (caratheodoryPotential f x (W1p.value ((u + t n • v : W1p0 mu Omega 2) : W1p mu Omega 2) x) -
      caratheodoryPotential f x (W1p.value (u : W1p mu Omega 2) x)) / t n
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) (mu.restrict Omega) := fun n ↦
    (((hF_car.aestronglyMeasurable_comp_of_forall (Lp.memLp (W1p.value ((u + t n • v :
      W1p0 mu Omega 2) : W1p mu Omega 2))).aestronglyMeasurable).sub
      (hF_car.aestronglyMeasurable_comp_of_forall (Lp.memLp (W1p.value (u :
        W1p mu Omega 2))).aestronglyMeasurable)).mul_const (t n)⁻¹).congr
      (.of_forall fun _ ↦ by simp [g, div_eq_mul_inv])
  have hval_n : ∀ n : ℕ, W1p.value ((u + t n • v : W1p0 mu Omega 2) : W1p mu Omega 2)
      =ᵐ[mu.restrict Omega] fun x ↦
        W1p.value (u : W1p mu Omega 2) x + t n * W1p.value (v : W1p mu Omega 2) x := fun n ↦ by
    simpa only [one_smul, one_mul] using value_smul_add_smul_ae 1 (t n) u v
  have hg_bound : ∀ n : ℕ, ∀ᵐ x ∂mu.restrict Omega,
      ‖g n x‖ ≤ M' * |W1p.value (v : W1p mu Omega 2) x| := fun n ↦ by
    filter_upwards [hf_bdd', hval_n n] with x hx hvn
    dsimp only [g]; rw [hvn, Real.norm_eq_abs, abs_div, abs_of_pos (ht_pos n),
      div_le_iff₀ (ht_pos n)]
    have hle := abs_caratheodoryPotential_sub_le hf_car hx (W1p.value (u : W1p mu Omega 2) x)
      (W1p.value (u : W1p mu Omega 2) x + t n * W1p.value (v : W1p mu Omega 2) x)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (ht_pos n)] at hle; exact hle.trans_eq (by ring)
  have hg_lim : ∀ᵐ x ∂mu.restrict Omega, Tendsto (fun n ↦ g n x) atTop
      (𝓝 (f x (W1p.value (u : W1p mu Omega 2) x) * W1p.value (v : W1p mu Omega 2) x)) := by
    filter_upwards [ae_all_iff.2 hval_n] with x hx
    let ux := W1p.value (u : W1p mu Omega 2) x; let vx := W1p.value (v : W1p mu Omega 2) x
    have hd0 : HasDerivAt (caratheodoryPotential f x) (f x ux) (ux + 0 * vx) := by
      simpa only [zero_mul, add_zero] using hasDerivAt_caratheodoryPotential hf_car x ux
    refine ((hd0.comp (0 : ℝ) (by
      simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const vx).const_add ux
        : HasDerivAt (fun r : ℝ ↦ ux + r * vx) vx 0)).tendsto_slope_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (Eventually.of_forall fun n ↦ (ht_pos n).ne'))).congr fun n ↦ ?_
    have hxn := hx n
    simp only [Function.comp_apply, smul_eq_mul, zero_add, zero_mul, add_zero, g, ux, vx, hxn,
      div_eq_inv_mul]; simp only [t, one_div, mul_one]
  have hF_int := integrable_caratheodoryPotential_comp hOmega hf_car hf_bdd'
  refine (tendsto_integral_of_dominated_convergence _ hg_meas
    (((Lp.memLp (W1p.value (v : W1p mu Omega 2))).integrable one_le_two).norm.const_mul M')
    hg_bound hg_lim).congr fun n ↦ ?_
  dsimp only [g, t]; rw [integral_div, ← integral_sub (hF_int (u + (1 / ((n : ℝ) + 1)) • v))
    (hF_int u)]

private lemma energyFormH1_diff_quot_tendsto [DecidableEq ι]
    (hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_symm : ∀ᵐ x ∂mu.restrict Omega, (a x).IsSymm) (u v : W1p0 mu Omega 2) :
    Tendsto (fun n : ℕ ↦ (energyFormH1 a 0 0 ((u + (1 / ((n : ℝ) + 1)) • v : W1p0 mu Omega 2) :
        W1p mu Omega 2) ((u + (1 / ((n : ℝ) + 1)) • v : W1p0 mu Omega 2) : W1p mu Omega 2) -
      energyFormH1 a 0 0 (u : W1p mu Omega 2) (u : W1p mu Omega 2)) / (2 * (1 / ((n : ℝ) + 1))))
      atTop (𝓝 (energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2))) := by
  have hcoeff := memLp_energyIntegrand_zero_zero hEll ha; simp only [← energyFormH1L0_apply hcoeff]
  let B := energyFormH1L0 hcoeff
  have hsymm : B v u = B u v := by
    simp only [B, energyFormH1L0_apply]; exact energyFormH1_comm_of_isSymm_ae ha_symm _ _
  rw [show (fun n : ℕ ↦ (B (u + (1 / ((n : ℝ) + 1)) • v) (u + (1 / ((n : ℝ) + 1)) • v) - B u u) /
      (2 * (1 / ((n : ℝ) + 1)))) = fun n : ℕ ↦ B u v + (1 / ((n : ℝ) + 1)) / 2 * B v v from
    funext fun n ↦ by
      have htn : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]
      field_simp [htn]; ring]
  simpa only [zero_div, zero_mul, add_zero] using tendsto_const_nhds.add
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2).mul_const (B v v))

private lemma diff_quot_algebra {bu1 bu0 fu1 fu0 phi1 phi0 phiv t : ℝ}
    (hphi : (phi1 - phi0) / t = phiv) :
    ((1 / 2 : ℝ) * bu1 + fu1 - phi1 - ((1 / 2 : ℝ) * bu0 + fu0 - phi0)) / t =
      (bu1 - bu0) / (2 * t) + (fu1 - fu0) / t - phiv := by rw [← hphi]; ring

private lemma monoDirichletJ_euler_lagrange_ge [DecidableEq ι]
    (hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_symm : ∀ᵐ x ∂mu.restrict Omega, (a x).IsSymm)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {f : EuclideanSpace ℝ ι → ℝ → ℝ} (hf_car : IsCaratheodoryIntegrand f) {M' : ℝ}
    (hf_bdd' : ∀ᵐ x ∂mu.restrict Omega, ∀ s : ℝ, |f x s| ≤ M') {Φ : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (hu_min : IsMinOn (monoDirichletJ (mu := mu) a f Φ) univ u)
    (v : W1p0 mu Omega 2) : ∫ x in Omega, Φ x * W1p.value (v : W1p mu Omega 2) x ∂mu ≤
      energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) +
        ∫ x in Omega, f x (W1p.value (u : W1p mu Omega 2) x) *
          W1p.value (v : W1p mu Omega 2) x ∂mu := by
  have hB_lim := energyFormH1_diff_quot_tendsto hEll ha ha_symm u v
  have hF_lim := monoDirichletJ_potential_diff_quot_tendsto hOmega hf_car hf_bdd' u v
  have hdiff_eq : ∀ n : ℕ, (monoDirichletJ a f Φ (u + (1 / ((n : ℝ) + 1)) • v) -
      monoDirichletJ a f Φ u) / (1 / ((n : ℝ) + 1)) =
      (energyFormH1 a 0 0 ((u + (1 / ((n : ℝ) + 1)) • v : W1p0 mu Omega 2) : W1p mu Omega 2)
        ((u + (1 / ((n : ℝ) + 1)) • v : W1p0 mu Omega 2) : W1p mu Omega 2) -
        energyFormH1 a 0 0 (u : W1p mu Omega 2) (u : W1p mu Omega 2)) / (2 * (1 / ((n : ℝ) + 1))) +
      (∫ x in Omega, caratheodoryPotential f x (W1p.value ((u + (1 / ((n : ℝ) + 1)) • v :
        W1p0 mu Omega 2) : W1p mu Omega 2) x) ∂mu -
        ∫ x in Omega, caratheodoryPotential f x (W1p.value (u : W1p mu Omega 2) x) ∂mu) /
        (1 / ((n : ℝ) + 1)) - ∫ x in Omega, Φ x * W1p.value (v : W1p mu Omega 2) x ∂mu := fun n ↦ by
    have hΦ_diff : (∫ x in Omega, Φ x * W1p.value ((u + (1 / ((n : ℝ) + 1)) • v :
          W1p0 mu Omega 2) : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, Φ x * W1p.value (u : W1p mu Omega 2) x ∂mu) / (1 / ((n : ℝ) + 1)) =
        ∫ x in Omega, Φ x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
      simp only [← dirichletForcing_apply_eq_setIntegral, map_add, map_smul, smul_eq_mul]
      field_simp [(by positivity : (1 / ((n : ℝ) + 1)) ≠ 0)]; ring
    dsimp only [monoDirichletJ]; exact diff_quot_algebra hΦ_diff
  linarith [ge_of_tendsto (((hB_lim.add hF_lim).sub tendsto_const_nhds).congr fun n ↦
    (hdiff_eq n).symm) (Eventually.of_forall fun n ↦ div_nonneg (sub_nonneg.2
      (isMinOn_iff.1 hu_min _ (mem_univ _))) (by positivity))]

private lemma monoDirichletJ_euler_lagrange [DecidableEq ι]
    (hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_symm : ∀ᵐ x ∂mu.restrict Omega, (a x).IsSymm)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {f : EuclideanSpace ℝ ι → ℝ → ℝ} (hf_car : IsCaratheodoryIntegrand f) {M' : ℝ}
    (hf_bdd' : ∀ᵐ x ∂mu.restrict Omega, ∀ s : ℝ, |f x s| ≤ M') {Φ : Lp ℝ 2 (mu.restrict Omega)}
    {u : W1p0 mu Omega 2} (hu_min : IsMinOn (monoDirichletJ (mu := mu) a f Φ) univ u)
    (v : W1p0 mu Omega 2) : energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) +
      ∫ x in Omega, f x (W1p.value (u : W1p mu Omega 2) x) *
        W1p.value (v : W1p mu Omega 2) x ∂mu =
      ∫ x in Omega, Φ x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  have hpos := monoDirichletJ_euler_lagrange_ge hEll ha ha_symm hOmega hf_car hf_bdd' hu_min v
  have hneg := monoDirichletJ_euler_lagrange_ge hEll ha ha_symm hOmega hf_car hf_bdd' hu_min (-v)
  have hf_neg : ∫ x in Omega, f x (W1p.value (u : W1p mu Omega 2) x) *
        W1p.value ((-v : W1p0 mu Omega 2) : W1p mu Omega 2) x ∂mu = -∫ x in Omega,
      f x (W1p.value (u : W1p mu Omega 2) x) * W1p.value (v : W1p mu Omega 2) x ∂mu := by
    rw [← integral_neg]
    refine integral_congr_ae ((W1p.value_neg_ae (v : W1p mu Omega 2)).mono fun x hx ↦ ?_)
    change f x (W1p.value (u : W1p mu Omega 2) x) * W1p.value (-(v : W1p mu Omega 2)) x = _
    rw [hx, Pi.neg_apply, mul_neg]
  have hΦ_neg : ∫ x in Omega, Φ x * W1p.value ((-v : W1p0 mu Omega 2) : W1p mu Omega 2) x ∂mu =
      -∫ x in Omega, Φ x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
    simp only [← dirichletForcing_apply_eq_setIntegral, map_neg]
  have hB_neg : energyFormH1 a 0 0 (u : W1p mu Omega 2) ((-v : W1p0 mu Omega 2) : W1p mu Omega 2) =
      -energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) := by
    change energyFormH1 a 0 0 (u : W1p mu Omega 2) (-(v : W1p mu Omega 2)) = _
    rw [← neg_one_smul ℝ (v : W1p mu Omega 2), energyFormH1_smul_right, neg_one_mul]
  rw [hf_neg, hΦ_neg, hB_neg] at hneg; linarith

end MonotoneDirichletHelpers

section MonotoneDirichlet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}

/-- **Stability estimate for monotone elliptic Dirichlet problems.** -/
theorem UniformlyEllipticOn.norm_sub_le_of_monotone_dirichlet
    (hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {c_coer : ℝ}
    (hcoer : ∀ w : W1p0 mu Omega 2,
      c_coer * ‖w‖ ^ 2 ≤ energyFormH1 a 0 0 (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    {f₁ f₂ : EuclideanSpace ℝ ι → ℝ → ℝ} {Φ₁ Φ₂ : Lp ℝ 2 (mu.restrict Omega)}
    {u₁ u₂ : W1p0 mu Omega 2}
    (hu₁ : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 (u₁ : W1p mu Omega 2) (v : W1p mu Omega 2) +
        ∫ x in Omega, f₁ x (W1p.value (u₁ : W1p mu Omega 2) x) *
          W1p.value (v : W1p mu Omega 2) x ∂mu =
      ∫ x in Omega, Φ₁ x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hu₂ : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 (u₂ : W1p mu Omega 2) (v : W1p mu Omega 2) +
        ∫ x in Omega, f₂ x (W1p.value (u₂ : W1p mu Omega 2) x) *
          W1p.value (v : W1p mu Omega 2) x ∂mu =
      ∫ x in Omega, Φ₂ x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hf₁_mono : ∀ᵐ x ∂mu.restrict Omega, Monotone (f₁ x))
    (hf₁_u₁ : MemLp (fun x ↦ f₁ x (W1p.value (u₁ : W1p mu Omega 2) x)) 2 (mu.restrict Omega))
    (hf₁_u₂ : MemLp (fun x ↦ f₁ x (W1p.value (u₂ : W1p mu Omega 2) x)) 2 (mu.restrict Omega))
    (hf₂_u₂ : MemLp (fun x ↦ f₂ x (W1p.value (u₂ : W1p mu Omega 2) x)) 2 (mu.restrict Omega)) :
    c_coer * ‖u₁ - u₂‖ ≤ ‖Φ₁ - Φ₂‖ +
      (∫ x in Omega, (f₁ x (W1p.value (u₂ : W1p mu Omega 2) x) -
        f₂ x (W1p.value (u₂ : W1p mu Omega 2) x)) ^ 2 ∂mu) ^ (1 / 2 : ℝ) := by
  let w : W1p0 mu Omega 2 := u₁ - u₂
  have hw_mem := Lp.memLp (W1p.value (w : W1p mu Omega 2))
  have hsplit {g₁ g₂ : EuclideanSpace ℝ ι → ℝ} (hg₁ : MemLp g₁ 2 (mu.restrict Omega))
      (hg₂ : MemLp g₂ 2 (mu.restrict Omega)) : ∫ x in Omega, (g₁ x - g₂ x) *
        W1p.value (w : W1p mu Omega 2) x ∂mu = (∫ x in Omega, g₁ x *
        W1p.value (w : W1p mu Omega 2) x ∂mu) - ∫ x in Omega, g₂ x *
        W1p.value (w : W1p mu Omega 2) x ∂mu := by
    rw [← integral_sub (by have h := hg₁.integrable_mul hw_mem; rwa [Pi.mul_def] at h)
      (by have h := hg₂.integrable_mul hw_mem; rwa [Pi.mul_def] at h)]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  have heq_B : energyFormH1 a 0 0 (u₁ : W1p mu Omega 2) (w : W1p mu Omega 2) -
      energyFormH1 a 0 0 (u₂ : W1p mu Omega 2) (w : W1p mu Omega 2) =
      energyFormH1 a 0 0 (w : W1p mu Omega 2) (w : W1p mu Omega 2) := by
    rw [← energyFormH1_sub_left (memLp_energyIntegrand_zero_zero hEll ha)]; rfl
  have hsplit1 := hsplit hf₁_u₁ hf₁_u₂; have hsplit2 := hsplit hf₁_u₂ hf₂_u₂
  have hmono_nn := setIntegral_monotone_mul_sub_nonneg hf₁_mono u₁ u₂
  have hΦ_le : ∫ x in Omega, Φ₁ x * W1p.value (w : W1p mu Omega 2) x ∂mu -
      ∫ x in Omega, Φ₂ x * W1p.value (w : W1p mu Omega 2) x ∂mu ≤ ‖Φ₁ - Φ₂‖ * ‖w‖ := by
    simp only [← dirichletForcing_apply_eq_setIntegral,
      show dirichletForcing Φ₁ w - dirichletForcing Φ₂ w = dirichletForcing (Φ₁ - Φ₂) w by
        simp only [dirichletForcing_apply, inner_sub_left]]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      (norm_dirichletForcing_apply_le (Φ₁ - Φ₂) w))
  have hf_diff : MemLp (fun x ↦ f₁ x (W1p.value (u₂ : W1p mu Omega 2) x) -
      f₂ x (W1p.value (u₂ : W1p mu Omega 2) x)) 2 (mu.restrict Omega) := by
    have h := hf₁_u₂.sub hf₂_u₂; rwa [Pi.sub_def] at h
  have hcs_f : -∫ x in Omega, (f₁ x (W1p.value (u₂ : W1p mu Omega 2) x) -
        f₂ x (W1p.value (u₂ : W1p mu Omega 2) x)) * W1p.value (w : W1p mu Omega 2) x ∂mu ≤
      (∫ x in Omega, (f₁ x (W1p.value (u₂ : W1p mu Omega 2) x) -
        f₂ x (W1p.value (u₂ : W1p mu Omega 2) x)) ^ 2 ∂mu) ^ (1 / 2 : ℝ) * ‖w‖ :=
    (neg_le_abs _).trans (abs_integral_le_integral_abs.trans
      (integral_mul_value_le_l2_mul_norm hf_diff w))
  have hmain : c_coer * ‖w‖ ^ 2 ≤ (‖Φ₁ - Φ₂‖ + (∫ x in Omega, (f₁ x (W1p.value (u₂ :
      W1p mu Omega 2) x) - f₂ x (W1p.value (u₂ : W1p mu Omega 2) x)) ^ 2 ∂mu) ^ (1 / 2 : ℝ)) *
        ‖w‖ := by have h1 := hu₁ w; have h2 := hu₂ w; have hcoer_w := hcoer w; linarith
  rcases eq_or_lt_of_le (norm_nonneg w) with hzero | hpos
  · rw [← hzero, mul_zero]; exact _root_.add_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)
  · nlinarith

/-- **Existence and uniqueness for the monotone bounded Carathéodory Dirichlet problem.** -/
theorem UniformlyEllipticOn.existsUnique_monotone_dirichlet [Nonempty ι]
    (hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_symm : ∀ᵐ x ∂mu.restrict Omega, (a x).IsSymm)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {f : EuclideanSpace ℝ ι → ℝ → ℝ} (hf_car : IsCaratheodoryIntegrand f)
    (hf_mono : ∀ᵐ x ∂mu.restrict Omega, Monotone (f x)) {M : ℝ}
    (hf_bdd : ∀ᵐ x ∂mu.restrict Omega, ∀ s : ℝ, |f x s| ≤ M) (Φ : Lp ℝ 2 (mu.restrict Omega)) :
    ∃! u : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) +
        ∫ x in Omega, f x (W1p.value (u : W1p mu Omega 2) x) *
          W1p.value (v : W1p mu Omega 2) x ∂mu =
      ∫ x in Omega, Φ x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
  obtain ⟨c_coer, hc_coer, hcoer⟩ := hEll.exists_coercive_energyFormH1_of_isBounded ha hOmega
  let M' : ℝ := max M 0; have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hf_bdd' : ∀ᵐ x ∂mu.restrict Omega, ∀ s : ℝ, |f x s| ≤ M' :=
    hf_bdd.mono fun _ hx s ↦ (hx s).trans (le_max_left M 0)
  obtain ⟨u, ⟨-, hu_min⟩, -⟩ := @existsUnique_isMinOn_of_strictConvexOn (W1p0 mu Omega 2)
    W1p0.instNormedAddCommGroup instNormedSpaceW1p0 (W1p0.surjective_inclusionInDoubleDual
      ENNReal.one_lt_two ENNReal.ofNat_ne_top) univ univ_nonempty isClosed_univ
    (monoDirichletJ a f Φ) (monoDirichletJ_strictConvexOn hEll ha ha_symm hOmega hc_coer hcoer
      hf_car hf_mono hf_bdd' Φ) ((monoDirichletJ_continuous hEll ha hOmega hf_car hM'_nn hf_bdd'
      Φ).lowerSemicontinuous.lowerSemicontinuousOn univ)
    (Or.inr (monoDirichletJ_coercive hOmega hc_coer hcoer hf_car hM'_nn hf_bdd' Φ))
  have hu_eq := monoDirichletJ_euler_lagrange hEll ha ha_symm hOmega hf_car hf_bdd' hu_min
  refine ⟨u, hu_eq, fun u' hu' ↦ ?_⟩
  have hf_mem (z : W1p0 mu Omega 2) :
      MemLp (fun x ↦ f x (W1p.value (z : W1p mu Omega 2) x)) 2 (mu.restrict Omega) :=
    MemLp.of_bound (hf_car.aestronglyMeasurable_comp_of_forall
      (Lp.memLp (W1p.value (z : W1p mu Omega 2))).aestronglyMeasurable) M'
      (hf_bdd'.mono fun _ hx ↦ by rw [Real.norm_eq_abs]; exact hx _)
  have hstab := hEll.norm_sub_le_of_monotone_dirichlet ha hcoer hu' hu_eq hf_mono
    (hf_mem u') (hf_mem u) (hf_mem u)
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, integral_zero,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), add_zero] at hstab
  exact sub_eq_zero.mp (Subtype.ext (Subtype.ext (norm_eq_zero.mp (le_antisymm
    (le_of_not_gt fun hpos ↦ by have hne : 0 < ‖u' - u‖ := hpos; nlinarith) (norm_nonneg _)))))

/-- **Strong convergence in `W^{1,2}_0(Omega)` for monotone elliptic Dirichlet problems.** -/
theorem UniformlyEllipticOn.tendsto_of_monotone_dirichlet [Nonempty ι]
    (hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {f : EuclideanSpace ℝ ι → ℝ → ℝ} {Φ : Lp ℝ 2 (mu.restrict Omega)} {u : W1p0 mu Omega 2}
    {f_seq : ℕ → EuclideanSpace ℝ ι → ℝ → ℝ}
    {Φ_seq : ℕ → Lp ℝ 2 (mu.restrict Omega)} {u_seq : ℕ → W1p0 mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2) +
        ∫ x in Omega, f x (W1p.value (u : W1p mu Omega 2) x) *
          W1p.value (v : W1p mu Omega 2) x ∂mu =
      ∫ x in Omega, Φ x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hu_seq : ∀ (k : ℕ) (v : W1p0 mu Omega 2),
      energyFormH1 a 0 0 (u_seq k : W1p mu Omega 2) (v : W1p mu Omega 2) +
        ∫ x in Omega, f_seq k x (W1p.value (u_seq k : W1p mu Omega 2) x) *
          W1p.value (v : W1p mu Omega 2) x ∂mu =
      ∫ x in Omega, Φ_seq k x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hf_seq_mono : ∀ k, ∀ᵐ x ∂mu.restrict Omega, Monotone (f_seq k x))
    (hf_seq_uk : ∀ k, MemLp (fun x ↦ f_seq k x (W1p.value (u_seq k : W1p mu Omega 2) x)) 2
      (mu.restrict Omega))
    (hf_seq_u : ∀ k, MemLp (fun x ↦ f_seq k x (W1p.value (u : W1p mu Omega 2) x)) 2
      (mu.restrict Omega))
    (hf_u : MemLp (fun x ↦ f x (W1p.value (u : W1p mu Omega 2) x)) 2 (mu.restrict Omega))
    (hΦ_tend : Tendsto Φ_seq atTop (𝓝 Φ))
    (hf_tend : Tendsto (fun k ↦ ∫ x in Omega, (f_seq k x (W1p.value (u : W1p mu Omega 2) x) -
        f x (W1p.value (u : W1p mu Omega 2) x)) ^ 2 ∂mu) atTop (𝓝 0)) :
    Tendsto u_seq atTop (𝓝 u) := by
  obtain ⟨c_coer, hc_coer, hcoer⟩ := hEll.exists_coercive_energyFormH1_of_isBounded ha hOmega
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hf_rpow : Tendsto (fun k ↦ (∫ x in Omega, (f_seq k x (W1p.value (u : W1p mu Omega 2) x) -
      f x (W1p.value (u : W1p mu Omega 2) x)) ^ 2 ∂mu) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      hf_tend.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hrhs_lim : Tendsto (fun k ↦ (‖Φ_seq k - Φ‖ +
      (∫ x in Omega, (f_seq k x (W1p.value (u : W1p mu Omega 2) x) -
        f x (W1p.value (u : W1p mu Omega 2) x)) ^ 2 ∂mu) ^ (1 / 2 : ℝ)) / c_coer) atTop (𝓝 0) := by
    simpa only [add_zero, zero_div] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hΦ_tend).add hf_rpow).div_const c_coer
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hrhs_lim
  rw [le_div_iff₀ hc_coer, mul_comm]
  exact hEll.norm_sub_le_of_monotone_dirichlet ha hcoer (hu_seq k) hu (hf_seq_mono k)
    (hf_seq_uk k) (hf_seq_u k) hf_u

end MonotoneDirichlet

end TauCeti.PDE

namespace EllipticPDE

open TauCeti TauCeti.PDE

private lemma unitBall3_monotone_sol_ne_zero
    {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2 : ℝ) ⊆ (Omega : Set _))
    (hball_open : ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2 : ℝ) ⊆ (Omega : Set _))
    {Φ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))}
    (hΦ_ae : ∀ᵐ x ∂volume.restrict Omega, Φ x = 1) {u : W1p0 volume Omega 2}
    (hu_sol : ∀ v : W1p0 volume Omega 2, energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (u : W1p volume Omega 2) (v : W1p volume Omega 2) + ∫ x in Omega,
          max (-1) (min 1 (W1p.value (u : W1p volume Omega 2) x)) *
            W1p.value (v : W1p volume Omega 2) x ∂volume =
        ∫ x in Omega, Φ x * W1p.value (v : W1p volume Omega 2) x ∂volume) :
    u ≠ 0 := by
  intro hu0; subst hu0
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓓(Omega, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, b.tsupport_eq ▸ hball⟩
  let v : W1p0 volume Omega 2 :=
    ⟨W1p.ofTestFunctionₗ volume Omega 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have htest := hu_sol v
  have hlhs0 : energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
      ((0 : W1p0 volume Omega 2) : W1p volume Omega 2) (v : W1p volume Omega 2) = 0 := by
    rw [Submodule.coe_zero, energyFormH1_zero_left]
  have hf0 : ∫ x in Omega, max (-1) (min 1 (W1p.value ((0 : W1p0 volume Omega 2) :
      W1p volume Omega 2) x)) * W1p.value (v : W1p volume Omega 2) x ∂volume = 0 :=
    integral_eq_zero_of_ae ((by
      rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 _ : W1p.value ((0 : W1p0 volume Omega 2) : W1p volume Omega 2)
        =ᵐ[volume.restrict Omega] 0).mono fun x hx ↦ by dsimp only; rw [hx]; simp)
  have hrhs_pos : 0 < ∫ x in Omega, Φ x * W1p.value (v : W1p volume Omega 2) x ∂volume := by
    rw [integral_congr_ae ((hΦ_ae.and (W1p.value_ofTestFunctionₗ_ae (mu := volume)
      (Omega := Omega) (p := 2) φ)).mono fun x ⟨h1, h2⟩ ↦ by
        change Φ x * W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ) x = (1 : ℝ) * b x
        rw [h1, h2]; rfl)]
    exact pos_integral_mul_bump b one_pos hball_open
  linarith

private lemma unitBall3_witness_parts {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    (hOm_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    (Φ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))) :
    (∃! u : W1p0 volume Omega 2, ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 (u : W1p volume Omega 2)
        (v : W1p volume Omega 2) + ∫ x in Omega, max (-1) (min 1 (W1p.value
        (u : W1p volume Omega 2) x)) * W1p.value (v : W1p volume Omega 2) x ∂volume =
        ∫ x in Omega, Φ x * W1p.value (v : W1p volume Omega 2) x ∂volume) ∧
    (∃! w : W1p0 volume Omega 2, ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 (w : W1p volume Omega 2)
        (v : W1p volume Omega 2) =
        ∫ x in Omega, Φ x * W1p.value (v : W1p volume Omega 2) x ∂volume) := by
  let a : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  have hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin 3))) a 1 1 :=
    uniformlyEllipticOn_const_one_one _
  have ha_symm : ∀ᵐ x ∂volume.restrict Omega, (a x).IsSymm := ae_of_all _ fun _ ↦ Matrix.isSymm_one
  refine ⟨hEll.existsUnique_monotone_dirichlet aestronglyMeasurable_const ha_symm hOm_bdd
    (isCaratheodoryIntegrand_snd (continuous_const.max (continuous_const.min continuous_id)))
    (ae_of_all _ fun _ _ _ h ↦ max_le_max_left (-1) (min_le_min_left 1 h))
    (ae_of_all _ fun _ s ↦ abs_le.2 ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 s)⟩)
    Φ, ?_⟩
  simpa only [zero_mul, integral_zero, add_zero] using
    hEll.existsUnique_monotone_dirichlet aestronglyMeasurable_const ha_symm hOm_bdd
      (isCaratheodoryIntegrand_const 0) (ae_of_all _ fun _ _ _ _ ↦ le_rfl)
      (M := 0) (ae_of_all _ fun _ _ ↦ by simp) Φ

private lemma unitBall3_poisson_pos {Omega : Opens (EuclideanSpace ℝ (Fin 3))}
    (hOm_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    {Φ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))}
    (hΦ_ae : ∀ᵐ x ∂volume.restrict Omega, Φ x = 1) {w : W1p0 volume Omega 2}
    (hw_sol : ∀ v : W1p0 volume Omega 2, energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
        (w : W1p volume Omega 2) (v : W1p volume Omega 2) =
        ∫ x in Omega, Φ x * W1p.value (v : W1p volume Omega 2) x ∂volume) :
    ∀ᵐ x ∂volume.restrict Omega, 0 < W1p.value (w : W1p volume Omega 2) x :=
  (uniformlyEllipticOn_const_one_one (Omega : Set (EuclideanSpace ℝ (Fin 3))) :
    UniformlyEllipticOn _ (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 1
    ).ae_pos_of_isBounded_of_energyFormH1_ge_const aestronglyMeasurable_const hOm_bdd one_pos
    fun v _ ↦ by rw [hw_sol v]; exact le_of_eq (integral_congr_ae (hΦ_ae.mono fun x hx ↦ by
      change (1 : ℝ) * W1p.value (v : W1p volume Omega 2) x =
        Φ x * W1p.value (v : W1p volume Omega 2) x; rw [hx]))

private lemma exists_monotone_dirichlet_witness_open (Omega : Opens (EuclideanSpace ℝ (Fin 3)))
    (hOm_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 3))))
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2 : ℝ) ⊆ (Omega : Set _))
    (hball_open : ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2 : ℝ) ⊆ (Omega : Set _)) :
    ∃ Φ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))),
      (∀ᵐ x ∂volume.restrict Omega, Φ x = 1) ∧
      (∃! u : W1p0 volume Omega 2, ∀ v : W1p0 volume Omega 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 (u : W1p volume Omega 2)
          (v : W1p volume Omega 2) + ∫ x in Omega, max (-1) (min 1 (W1p.value
          (u : W1p volume Omega 2) x)) * W1p.value (v : W1p volume Omega 2) x ∂volume =
          ∫ x in Omega, Φ x * W1p.value (v : W1p volume Omega 2) x ∂volume) ∧
      (∃ u : W1p0 volume Omega 2, u ≠ 0 ∧ ∀ v : W1p0 volume Omega 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 (u : W1p volume Omega 2)
          (v : W1p volume Omega 2) + ∫ x in Omega, max (-1) (min 1 (W1p.value
          (u : W1p volume Omega 2) x)) * W1p.value (v : W1p volume Omega 2) x ∂volume =
          ∫ x in Omega, Φ x * W1p.value (v : W1p volume Omega 2) x ∂volume) ∧
      (∃! w : W1p0 volume Omega 2, ∀ v : W1p0 volume Omega 2, energyFormH1
        (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 (w : W1p volume Omega 2)
        (v : W1p volume Omega 2) =
          ∫ x in Omega, Φ x * W1p.value (v : W1p volume Omega 2) x ∂volume) ∧
      (∃ w : W1p0 volume Omega 2, (∀ v : W1p0 volume Omega 2, energyFormH1
        (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 (w : W1p volume Omega 2)
        (v : W1p volume Omega 2) =
          ∫ x in Omega, Φ x * W1p.value (v : W1p volume Omega 2) x ∂volume) ∧
        ∀ᵐ x ∂volume.restrict Omega, 0 < W1p.value (w : W1p volume Omega 2) x) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isFiniteMeasure_restrict.2 hOm_bdd.measure_lt_top.ne
  let Φ := Lp.const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ)
  have hΦ_ae : ∀ᵐ x ∂volume.restrict Omega, Φ x = 1 :=
    (Lp.coeFn_const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ)).mono
      fun _ hx ↦ hx
  have hparts := unitBall3_witness_parts hOm_bdd Φ
  exact ⟨Φ, hΦ_ae, hparts.1, ⟨hparts.1.choose, unitBall3_monotone_sol_ne_zero hball hball_open hΦ_ae
      hparts.1.choose_spec.1, hparts.1.choose_spec.1⟩, hparts.2,
    ⟨hparts.2.choose, hparts.2.choose_spec.1,
      unitBall3_poisson_pos hOm_bdd hΦ_ae hparts.2.choose_spec.1⟩⟩

/-- Non-vacuity witness on the unit ball `ball 0 1 ⊆ ℝ³`. -/
theorem exists_monotone_dirichlet_witness_unitBall3 :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin 3)))
      (Φ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))),
      (Omega : Set (EuclideanSpace ℝ (Fin 3))) = Metric.ball 0 1 ∧
      (∀ᵐ x ∂volume.restrict Omega, Φ x = 1) ∧
      (∃! u : W1p0 volume Omega 2, ∀ v : W1p0 volume Omega 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 (u : W1p volume Omega 2)
          (v : W1p volume Omega 2) + ∫ x in Omega, max (-1) (min 1 (W1p.value
          (u : W1p volume Omega 2) x)) * W1p.value (v : W1p volume Omega 2) x ∂volume =
          ∫ x in Omega, Φ x * W1p.value (v : W1p volume Omega 2) x ∂volume) ∧
      (∃ u : W1p0 volume Omega 2, u ≠ 0 ∧ ∀ v : W1p0 volume Omega 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 (u : W1p volume Omega 2)
          (v : W1p volume Omega 2) + ∫ x in Omega, max (-1) (min 1 (W1p.value
          (u : W1p volume Omega 2) x)) * W1p.value (v : W1p volume Omega 2) x ∂volume =
          ∫ x in Omega, Φ x * W1p.value (v : W1p volume Omega 2) x ∂volume) ∧
      (∃! w : W1p0 volume Omega 2, ∀ v : W1p0 volume Omega 2, energyFormH1
        (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 (w : W1p volume Omega 2)
        (v : W1p volume Omega 2) =
          ∫ x in Omega, Φ x * W1p.value (v : W1p volume Omega 2) x ∂volume) ∧
      (∃ w : W1p0 volume Omega 2, (∀ v : W1p0 volume Omega 2, energyFormH1
        (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 (w : W1p volume Omega 2)
        (v : W1p volume Omega 2) =
          ∫ x in Omega, Φ x * W1p.value (v : W1p volume Omega 2) x ∂volume) ∧
        ∀ᵐ x ∂volume.restrict Omega, 0 < W1p.value (w : W1p volume Omega 2) x) :=
  ⟨⟨Metric.ball 0 1, isOpen_ball⟩, (exists_monotone_dirichlet_witness_open
    ⟨Metric.ball 0 1, isOpen_ball⟩ isBounded_ball (closedBall_subset_ball (by norm_num))
    (ball_subset_ball (by norm_num))).imp fun _ hΦ ↦ ⟨rfl, hΦ⟩⟩

end EllipticPDE

end
