/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.IteratedLog
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Pigola–Rigoli–Setti Barriers and the Omori–Yau Hessian Maximum Principle

This module develops Pigola–Rigoli–Setti (PRS) comparison functions, quotient-perturbation
maximizer calculus, the exponential PRS barrier transform, the abstract local upper-barrier
Omori–Yau Hessian maximum principle, the PRS barrier criterion, and concrete `[Nontrivial]`
positive and sharpness witnesses.

## Main declarations

* `TauCeti.Manifold.IsPRSComparisonFunction`, `TauCeti.Manifold.isPRSComparisonFunction_def`,
  `TauCeti.Manifold.isPRSComparisonFunction_iff`,
  `TauCeti.Manifold.IsPRSComparisonFunction.monotoneOn`,
  `TauCeti.Manifold.IsPRSComparisonFunction.pos`,
  `TauCeti.Manifold.IsPRSComparisonFunction.zero_le`,
  `TauCeti.Manifold.isPRSComparisonFunction_iteratedLogPRSKernel`:
  PRS comparison functions and verification for `Real.iteratedLogPRSKernel k`.
* `TauCeti.Manifold.exists_isMaxOn_div_rpow_of_tendsto_cocompact`,
  `TauCeti.Manifold.tendsto_comp_of_isMaxOn_div_rpow`,
  `TauCeti.Manifold.tendsto_cocompact_or_exists_isMaxOn`,
  `TauCeti.Manifold.mgradient_eq_of_isLocalMax_div_rpow`,
  `TauCeti.Manifold.hessian_le_of_isLocalMax_div_rpow`,
  `TauCeti.Manifold.hessian_le_mul_hessian_of_isLocalMax_div_rpow`:
  quotient-perturbation maximizer calculus for `(f - c) / ψ ^ a`.
* `TauCeti.Manifold.continuousOn_prsExpTransform`,
  `TauCeti.Manifold.prsExpTransform_comp_grad_hess_le`,
  `TauCeti.Manifold.exists_omoriYau_point_of_local_upperBarrier`,
  `TauCeti.Manifold.exists_omoriYau_hessian_point_of_prs_barrier`,
  `TauCeti.Manifold.exists_omoriYau_hessian_sequence_of_prs_barrier`:
  the exponential PRS transform, local upper-barrier Omori–Yau engine, and the
  Pigola–Rigoli–Setti Omori–Yau Hessian maximum principle.
* `TauCeti.Manifold.isPRSComparisonFunction_iteratedLogPRSKernel_one`,
  `TauCeti.Manifold.not_isPRSComparisonFunction_add_one_pow_four`,
  `TauCeti.Manifold.exists_omoriYau_hessian_sequence_euclideanSpace_two`:
  concrete `[Nontrivial]` positive and sharpness witnesses.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Real Set
  Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Pigola–Rigoli–Setti comparison functions -/

section PRSComparison

/-- A **Pigola–Rigoli–Setti (PRS) comparison function** is `G : ℝ → ℝ` that is `C^∞` on `[0, ∞)`,
satisfies `0 < G 0` and `0 ≤ deriv G t` for `t ≥ 0`, has divergent Osgood integral
`∫ t in 0..R, (√(G t))⁻¹ → ∞`, and obeys `t * G (√t) / G t ≤ C` eventually for some `C > 0`. -/
def IsPRSComparisonFunction (G : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ G (Ici 0) ∧ 0 < G 0 ∧ (∀ t ≥ 0, 0 ≤ deriv G t) ∧
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, (Real.sqrt (G t))⁻¹) atTop atTop ∧
    ∃ C > 0, ∀ᶠ t in atTop, t * G (Real.sqrt t) / G t ≤ C

/-- Definitional expansion of `IsPRSComparisonFunction`. -/
theorem isPRSComparisonFunction_def (G : ℝ → ℝ) :
    IsPRSComparisonFunction G ↔
      ContDiffOn ℝ ∞ G (Ici 0) ∧ 0 < G 0 ∧ (∀ t ≥ 0, 0 ≤ deriv G t) ∧
        Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, (Real.sqrt (G t))⁻¹) atTop atTop ∧
        ∃ C > 0, ∀ᶠ t in atTop, t * G (Real.sqrt t) / G t ≤ C :=
  Iff.rfl

/-- Characterization of `IsPRSComparisonFunction`. -/
@[simp, grind =]
theorem isPRSComparisonFunction_iff (G : ℝ → ℝ) :
    IsPRSComparisonFunction G ↔
      ContDiffOn ℝ ∞ G (Ici 0) ∧ 0 < G 0 ∧ (∀ t ≥ 0, 0 ≤ deriv G t) ∧
        Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, (Real.sqrt (G t))⁻¹) atTop atTop ∧
        ∃ C > 0, ∀ᶠ t in atTop, t * G (Real.sqrt t) / G t ≤ C :=
  Iff.rfl

namespace IsPRSComparisonFunction

/-- Every PRS comparison function is monotone on `[0, ∞)`. -/
theorem monotoneOn {G : ℝ → ℝ} (hG : IsPRSComparisonFunction G) : MonotoneOn G (Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0) hG.1.continuousOn
    ((hG.1.mono interior_subset).differentiableOn (by simp))
    fun t ht ↦ hG.2.2.1 t (interior_Ici (a := (0 : ℝ)) ▸ ht).le

/-- Every PRS comparison function is strictly positive on `[0, ∞)`. -/
theorem pos {G : ℝ → ℝ} (hG : IsPRSComparisonFunction G) {t : ℝ} (ht : 0 ≤ t) : 0 < G t :=
  hG.2.1.trans_le (hG.monotoneOn le_rfl ht ht)

/-- Every PRS comparison function satisfies `G 0 ≤ G t` for `t ≥ 0`. -/
theorem zero_le {G : ℝ → ℝ} (hG : IsPRSComparisonFunction G) {t : ℝ} (ht : 0 ≤ t) : G 0 ≤ G t :=
  hG.monotoneOn le_rfl ht ht

end IsPRSComparisonFunction

/-- Every shifted iterated-logarithm kernel `Real.iteratedLogPRSKernel k` is a PRS comparison
function. -/
theorem isPRSComparisonFunction_iteratedLogPRSKernel (k : ℕ) :
    IsPRSComparisonFunction (Real.iteratedLogPRSKernel k) :=
  ⟨Real.contDiffOn_iteratedLogPRSKernel k, Real.iteratedLogPRSKernel_zero_pos k,
    fun _ ht ↦ Real.deriv_iteratedLogPRSKernel_nonneg k ht,
    Real.tendsto_integral_inv_sqrt_iteratedLogPRSKernel_atTop k,
    2, by norm_num, Real.eventually_mul_iteratedLogPRSKernel_sqrt_div_le k⟩

end PRSComparison

/-! ### 2. Quotient-perturbation maximizer calculus -/

section QuotientMaximizer

/-- On any topological space, if `f` is continuous with supremum `fstar`, `ψ` is continuous,
strictly positive, and diverges along `cocompact M`, then `(f x - f x₀ + 1) / (ψ x) ^ (1 / k)`
attains a strictly positive global maximum on `M` for every `x₀` and `k ≥ 1`. -/
theorem exists_isMaxOn_div_rpow_of_tendsto_cocompact {M : Type*} [TopologicalSpace M]
    {f ψ : M → ℝ} {fstar : ℝ} (hf : Continuous f) (hψ : Continuous ψ)
    (hLUB : IsLUB (range f) fstar) (hψ_pos : ∀ x, 0 < ψ x)
    (hψ_lim : Tendsto ψ (cocompact M) atTop) (x₀ : M) {k : ℕ} (hk : 1 ≤ k) :
    ∃ xk : M,
      IsMaxOn (fun x ↦ (f x - f x₀ + 1) / (ψ x) ^ (1 / (k : ℝ))) univ xk ∧
        0 < (f xk - f x₀ + 1) / (ψ xk) ^ (1 / (k : ℝ)) := by
  set a : ℝ := 1 / (k : ℝ)
  have ha_pos : 0 < a := by positivity
  let g : M → ℝ := fun x ↦ (f x - f x₀ + 1) / (ψ x) ^ a
  have hg_cont : Continuous g :=
    ((hf.sub continuous_const).add continuous_const).div
      (hψ.rpow_const fun x ↦ Or.inl (hψ_pos x).ne') fun x ↦ (Real.rpow_pos_of_pos (hψ_pos x) a).ne'
  have hg_x₀_pos : 0 < g x₀ := by
    simpa only [g, sub_self, zero_add] using div_pos one_pos (Real.rpow_pos_of_pos (hψ_pos x₀) a)
  have hle_star : ∀ x, f x ≤ fstar := fun x ↦ hLUB.1 ⟨x, rfl⟩
  have hpow_lim : Tendsto (fun x ↦ (ψ x) ^ a) (cocompact M) atTop :=
    (tendsto_rpow_atTop ha_pos).comp hψ_lim
  have hev : ∀ᶠ x in cocompact M, g x ≤ g x₀ := by
    filter_upwards [hpow_lim.eventually_ge_atTop ((fstar - f x₀ + 1) / g x₀)] with x hx
    have hden : 0 < (ψ x) ^ a := Real.rpow_pos_of_pos (hψ_pos x) a
    have h1 : (fstar - f x₀ + 1) / (ψ x) ^ a ≤ g x₀ := by
      rw [div_le_iff₀ hden]
      have h2 := mul_le_mul_of_nonneg_left hx hg_x₀_pos.le
      rw [mul_div_cancel₀ _ hg_x₀_pos.ne'] at h2
      linarith
    exact (div_le_div_of_nonneg_right (by linarith [hle_star x]) hden.le).trans h1
  obtain ⟨xk, hxk⟩ := hg_cont.exists_forall_ge' x₀ hev
  exact ⟨xk, fun x _ ↦ hxk x, hg_x₀_pos.trans_le (hxk x₀)⟩

/-- If `1 ≤ ψ x` everywhere and `xSeq k` maximizes `(f x - f x₀ + 1) / (ψ x) ^ (1 / k)` for every
`k ≥ 1`, then `f (xSeq k) → fstar = sup f` as `k → ∞`. -/
theorem tendsto_comp_of_isMaxOn_div_rpow {M : Type*} {f ψ : M → ℝ} {fstar : ℝ}
    (hLUB : IsLUB (range f) fstar) (hψ_one : ∀ x, 1 ≤ ψ x) (x₀ : M) {xSeq : ℕ → M}
    (hmax : ∀ k : ℕ, 1 ≤ k →
      IsMaxOn (fun x ↦ (f x - f x₀ + 1) / (ψ x) ^ (1 / (k : ℝ))) univ (xSeq k)) :
    Tendsto (fun k ↦ f (xSeq k)) atTop (𝓝 fstar) := by
  have hle_star : ∀ x, f x ≤ fstar := fun x ↦ hLUB.1 ⟨x, rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnot : ¬ (fstar - ε / 2) ∈ upperBounds (range f) := fun h ↦
    (hLUB.2 h).not_gt (by linarith)
  simp only [upperBounds, mem_ofPred_eq, not_forall, not_le] at hnot
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hnot
  have hy_pos : 0 < ψ y := zero_lt_one.trans_le (hψ_one y)
  have hlim_pow : Tendsto (fun k : ℕ ↦ (ψ y) ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hc : Tendsto (fun t : ℝ ↦ (ψ y) ^ t) (𝓝 0) (𝓝 ((ψ y) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hy_pos.ne').tendsto
    rw [Real.rpow_zero] at hc
    exact hc.comp hinv
  have hlim_quot :
      Tendsto (fun k : ℕ ↦ (f y - f x₀ + 1) / (ψ y) ^ (1 / (k : ℝ))) atTop
        (𝓝 (f y - f x₀ + 1)) := by
    have h := (tendsto_const_nhds (x := f y - f x₀ + 1)).div hlim_pow one_ne_zero
    rwa [div_one] at h
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_quot) (ε / 2) (half_pos hε)
  refine ⟨max N₁ 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_right N₁ 1).trans hk
  have h1_le_pow : 1 ≤ (ψ (xSeq k)) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow (hψ_one (xSeq k)) (by positivity)
  have hnum_pos : 0 < f (xSeq k) - f x₀ + 1 := by
    have h0 : 0 < (f x₀ - f x₀ + 1) / (ψ x₀) ^ (1 / (k : ℝ)) := by
      simpa only [sub_self, zero_add] using
        div_pos one_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hψ_one x₀)) _)
    exact (div_pos_iff_of_pos_right (zero_lt_one.trans_le h1_le_pow)).mp
      (h0.trans_le (hmax k hk1 (mem_univ x₀)))
  have hle_num := div_le_self hnum_pos.le h1_le_pow
  have hmax_y := hmax k hk1 (mem_univ y)
  have hdist_y := hN₁ k ((le_max_left N₁ 1).trans hk)
  rw [Real.dist_eq, abs_lt] at hdist_y
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle_star (xSeq k)))]
  have h1 : f y - f x₀ + 1 - ε / 2 < (f y - f x₀ + 1) / (ψ y) ^ (1 / (k : ℝ)) := by linarith
  have h2 : (f y - f x₀ + 1) / (ψ y) ^ (1 / (k : ℝ)) ≤
      (f (xSeq k) - f x₀ + 1) / (ψ (xSeq k)) ^ (1 / (k : ℝ)) := hmax_y
  linarith

/-- Dichotomy for maximizing sequences on a proper metric space: either a subsequence escapes
every compact set (`Tendsto (xSeq ∘ φ) atTop (cocompact M)`), or `f` attains its global maximum
`fstar` at some point `xinf : M`. -/
theorem tendsto_cocompact_or_exists_isMaxOn {M : Type*} [MetricSpace M] [ProperSpace M]
    {f : M → ℝ} {fstar : ℝ} (hf : Continuous f) (hLUB : IsLUB (range f) fstar)
    {xSeq : ℕ → M} (hlim : Tendsto (f ∘ xSeq) atTop (𝓝 fstar)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (xSeq ∘ φ) atTop (cocompact M)) ∨
      ∃ xinf : M, IsMaxOn f univ xinf ∧ f xinf = fstar := by
  have hle_star : ∀ x, f x ≤ fstar := fun x ↦ hLUB.1 ⟨x, rfl⟩
  by_cases hbdd : ∃ (x₀ : M) (R : ℝ), ∃ᶠ k in atTop, dist x₀ (xSeq k) ≤ R
  · right
    obtain ⟨x₀, R, hfreq⟩ := hbdd
    obtain ⟨φ, hφ_mono, hφ_mem⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨xinf, -, ψ, hψ_mono, hx_lim⟩ :=
      (isCompact_closedBall x₀ R).tendsto_subseq fun n ↦ by
        rw [mem_closedBall, dist_comm]; exact hφ_mem n
    have hfx : f xinf = fstar := tendsto_nhds_unique ((hf.continuousAt.tendsto).comp hx_lim)
      (hlim.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
    exact ⟨xinf, fun x _ ↦ hfx ▸ hle_star x, hfx⟩
  · left
    push Not at hbdd
    refine ⟨id, strictMono_id, tendsto_cocompact_of_tendsto_dist_comp_atTop (xSeq 0) ?_⟩
    rw [Filter.tendsto_atTop]
    intro R
    filter_upwards [hbdd (xSeq 0) R] with k hk
    rw [Function.comp_apply, id_eq, dist_comm]
    exact hk.le

end QuotientMaximizer

/-! ### 3. Local-maximum gradient and Hessian calculus for quotient perturbations -/

section LocalMaxQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private theorem isLocalMax_log_sub_mul_log_of_div_rpow {f ψ : M → ℝ} {x : M} {c a : ℝ}
    (hf : ContinuousAt f x) (hψ : ContinuousAt ψ x) (hfc : 0 < f x - c) (hψx : 0 < ψ x)
    (hmax : IsLocalMax (fun y ↦ (f y - c) / (ψ y) ^ a) x) :
    IsLocalMax (fun y ↦ Real.log (f y - c) - a * Real.log (ψ y)) x := by
  filter_upwards [hmax, (hf.sub continuousAt_const).eventually (Ioi_mem_nhds hfc),
    hψ.eventually (Ioi_mem_nhds hψx)] with y hy hfy hψy
  have hlog := Real.log_le_log (div_pos hfy (Real.rpow_pos_of_pos hψy a)) hy
  rw [Real.log_div hfy.ne' (Real.rpow_pos_of_pos hψy a).ne',
    Real.log_div hfc.ne' (Real.rpow_pos_of_pos hψx a).ne',
    Real.log_rpow hψy, Real.log_rpow hψx] at hlog
  exact hlog

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private theorem mgradient_sub_at {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (fun y ↦ f y - g y) x = mgradient I f x - mgradient I g x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_mgradient, inner_sub_left, inner_mgradient, inner_mgradient]
  have h1 : mvfderiv I (f - g) x v = (mvfderiv I f x - mvfderiv I g x) v :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v) (mvfderiv_sub hf hg)
  exact h1

omit [I.Boundaryless] in
private theorem hessian_sub_at {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (v w : TangentSpace I x) :
    hessian I (fun y ↦ f y - g y) x v w = hessian I f x v w - hessian I g x v w := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hf' : ContMDiffAt I 𝓘(ℝ) ((1 : ℕ∞ω) + 1) f x := by simpa only [one_add_one_eq_two] using hf
  have hg' : ContMDiffAt I 𝓘(ℝ) ((1 : ℕ∞ω) + 1) g x := by simpa only [one_add_one_eq_two] using hg
  have hGf : MDiffAt (T% (mgradient I f)) x :=
    (contMDiffAt_mgradient (n := 1) hf').mdifferentiableAt one_ne_zero
  have hGg : MDiffAt (T% (mgradient I g)) x :=
    (contMDiffAt_mgradient (n := 1) hg').mdifferentiableAt one_ne_zero
  have hGfg : MDiffAt (T% (mgradient I (fun y ↦ f y - g y))) x :=
    (contMDiffAt_mgradient (n := 1) (hf'.sub hg')).mdifferentiableAt one_ne_zero
  have hev : ∀ᶠ y in 𝓝 x,
      mgradient I (fun z ↦ f z - g z) y = mgradient I f y - mgradient I g y := by
    filter_upwards [hf.eventually_mdifferentiableAt two_ne_zero,
      hg.eventually_mdifferentiableAt two_ne_zero] with y hfy hgy
    exact mgradient_sub_at hfy hgy
  have hcov := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
  have hdiff : MDiffAt (T% (fun y ↦ mgradient I f y - mgradient I g y)) x :=
    mdifferentiableAt_sub_section hGf hGg
  rw [hessian_def, hcov.congr_of_eventuallyEq hGfg hdiff univ_mem hev]
  have hsub := hcov.sub hGf hGg
  change inner ℝ (((leviCivitaConnection I M) (mgradient I f - mgradient I g) x) v) w = _
  rw [hsub]
  change inner ℝ (((leviCivitaConnection I M) (mgradient I f) x) v -
      ((leviCivitaConnection I M) (mgradient I g) x) v) w = _
  rw [inner_sub_left, hessian_def, hessian_def]

omit [I.Boundaryless] in
private theorem hessian_const_mul_at (a : ℝ) {g : M → ℝ} {x : M}
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (v w : TangentSpace I x) :
    hessian I (fun y ↦ a * g y) x v w = a * hessian I g x v w := by
  have h := hessian_comp (I := I) (h := fun t : ℝ ↦ a * t) (f := g) (x := x)
    (contDiffAt_const.mul contDiffAt_id) hg v w
  have hd : deriv (fun t : ℝ ↦ a * t) = fun _ ↦ a :=
    funext fun t ↦ by
      have hd1 : HasDerivAt (fun y : ℝ ↦ a * y) (a * 1) t := (hasDerivAt_id' t).const_mul a
      simpa only [mul_one] using hd1.deriv
  have hdd : deriv (deriv (fun t : ℝ ↦ a * t)) (g x) = 0 := by rw [hd, deriv_const]
  rw [hdd, hd] at h
  change hessian I ((fun t : ℝ ↦ a * t) ∘ g) x v w = _
  rw [h]
  ring

omit [I.Boundaryless] in
private theorem hessian_log_sub_const_at {f : M → ℝ} {x : M} (c : ℝ)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hfc : 0 < f x - c) (v w : TangentSpace I x) :
    hessian I (fun y ↦ Real.log (f y - c)) x v w =
      (f x - c)⁻¹ * hessian I f x v w -
        (f x - c)⁻¹ ^ 2 * mvfderiv I f x v * mvfderiv I f x w := by
  have h := hessian_comp (I := I) (h := Real.log) (f := fun y ↦ f y - c) (x := x)
    (Real.contDiffAt_log.mpr hfc.ne') (hf.sub contMDiffAt_const) v w
  have hd2 : deriv (deriv Real.log) (f x - c) = -((f x - c)⁻¹ ^ 2) := by
    have hev : deriv Real.log =ᶠ[𝓝 (f x - c)] fun t ↦ t⁻¹ :=
      Filter.Eventually.of_forall Real.deriv_log
    rw [hev.deriv_eq, (hasDerivAt_inv hfc.ne').deriv, inv_pow]
  have hhess_sub : hessian I (fun y ↦ f y - c) x v w = hessian I f x v w := by
    rw [hessian_sub_at hf contMDiffAt_const, hessian_const, sub_zero]
  have hmvf : ∀ u, mvfderiv I (fun y ↦ f y - c) x u = mvfderiv I f x u := fun u ↦ by
    have h1 := mvfderiv_sub (hf.mdifferentiableAt two_ne_zero) (mdifferentiableAt_const (c := c))
    have h2 : mvfderiv I (fun y ↦ f y - c) x u =
        (mvfderiv I f x - mvfderiv I (fun _ : M ↦ c) x) u :=
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L u) h1
    change mvfderiv I (fun y ↦ f y - c) x u =
      mvfderiv I f x u - mvfderiv I (fun _ : M ↦ c) x u at h2
    rw [h2, mvfderiv_const]
    exact sub_zero _
  rw [Real.deriv_log, hd2, hhess_sub, hmvf v, hmvf w] at h
  change hessian I (Real.log ∘ fun y ↦ f y - c) x v w = _
  rw [h]; ring

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- First-order criticality relation at a local maximum of `(f y - c) / (ψ y) ^ a`:
`grad f (x) = (a * (f x - c) / ψ x) • grad ψ (x)`. -/
theorem mgradient_eq_of_isLocalMax_div_rpow {f ψ : M → ℝ} {x : M} {c a : ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hψ : ContMDiffAt I 𝓘(ℝ) 2 ψ x)
    (hfc : 0 < f x - c) (hψx : 0 < ψ x)
    (hmax : IsLocalMax (fun y ↦ (f y - c) / (ψ y) ^ a) x) :
    mgradient I f x = (a * (f x - c) / ψ x) • mgradient I ψ x := by
  have hgrad0 : mgradient I (fun y ↦ Real.log (f y - c) - a * Real.log (ψ y)) x = 0 :=
    (mgradient_eq_zero_iff (I := I)).mpr <| mem_criticalPoints.mp <|
      (isLocalMax_log_sub_mul_log_of_div_rpow hf.continuousAt hψ.continuousAt hfc hψx
        hmax).mem_criticalPoints (I := I)
  have hf_md := hf.mdifferentiableAt two_ne_zero
  have hψ_md := hψ.mdifferentiableAt two_ne_zero
  have hsub_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ f y - c) x :=
    hf_md.sub (mdifferentiableAt_const (c := c))
  have h1_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ Real.log (f y - c)) x :=
    (Real.differentiableAt_log hfc.ne').mdifferentiableAt.comp x hsub_md
  have h2_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ a * Real.log (ψ y)) x :=
    (mdifferentiableAt_const (c := a)).mul
      ((Real.differentiableAt_log hψx.ne').mdifferentiableAt.comp x hψ_md)
  rw [mgradient_sub_at h1_md h2_md] at hgrad0
  have hg1 : mgradient I (fun y ↦ Real.log (f y - c)) x = (f x - c)⁻¹ • mgradient I f x := by
    rw [mgradient_log hsub_md, mgradient_sub_at hf_md (mdifferentiableAt_const (c := c)),
      mgradient_const, Pi.zero_apply, sub_zero]
  have hg2 : mgradient I (fun y ↦ a * Real.log (ψ y)) x = (a * (ψ x)⁻¹) • mgradient I ψ x := by
    have hsm : mgradient I (fun y ↦ a * Real.log (ψ y)) x =
        a • mgradient I (fun y ↦ Real.log (ψ y)) x :=
      congrFun (mgradient_smul (I := I) a (f := fun y ↦ Real.log (ψ y))) x
    rw [hsm, mgradient_log hψ_md, smul_smul]
  rw [hg1, hg2, sub_eq_zero] at hgrad0
  have hmul := congrArg (fun v : TangentSpace I x ↦ (f x - c) • v) hgrad0
  simp only [smul_smul, mul_inv_cancel₀ hfc.ne', one_smul] at hmul
  rw [hmul]; congr 1; field_simp [hψx.ne']

/-- Second-order Hessian inequality at a local maximum of `(f y - c) / (ψ y) ^ a`. -/
theorem hessian_le_of_isLocalMax_div_rpow {f ψ : M → ℝ} {x : M} {c a : ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hψ : ContMDiffAt I 𝓘(ℝ) 2 ψ x)
    (hfc : 0 < f x - c) (hψx : 0 < ψ x)
    (hmax : IsLocalMax (fun y ↦ (f y - c) / (ψ y) ^ a) x) (v : TangentSpace I x) :
    hessian I f x v v ≤
      (a * (f x - c) / ψ x) *
        (hessian I ψ x v v + ((a - 1) / ψ x) * (inner ℝ (mgradient I ψ x) v) ^ 2) := by
  have h1_c2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ Real.log (f y - c)) x :=
    (Real.contDiffAt_log.mpr hfc.ne').contMDiffAt.comp x (hf.sub contMDiffAt_const)
  have hlogψ_c2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ Real.log (ψ y)) x :=
    (Real.contDiffAt_log.mpr hψx.ne').contMDiffAt.comp x hψ
  have h2_c2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ a * Real.log (ψ y)) x := contMDiffAt_const.mul hlogψ_c2
  have hnonpos := hessian_self_nonpos_of_isLocalMax (h1_c2.sub h2_c2)
    (isLocalMax_log_sub_mul_log_of_div_rpow hf.continuousAt hψ.continuousAt hfc hψx hmax) v
  rw [hessian_sub_at h1_c2 h2_c2, hessian_const_mul_at a hlogψ_c2,
    hessian_log_sub_const_at c hf hfc] at hnonpos
  have hlogψ : hessian I (fun y ↦ Real.log (ψ y)) x v v =
      (ψ x)⁻¹ * hessian I ψ x v v - (ψ x)⁻¹ ^ 2 * mvfderiv I ψ x v * mvfderiv I ψ x v := by
    simpa only [sub_zero] using hessian_log_sub_const_at 0 hψ (by linarith) v v
  rw [hlogψ] at hnonpos
  have hgrad_eq := mgradient_eq_of_isLocalMax_div_rpow hf hψ hfc hψx hmax
  have hmvf_f : mvfderiv I f x v = (a * (f x - c) / ψ x) * inner ℝ (mgradient I ψ x) v := by
    rw [← inner_mgradient, hgrad_eq, real_inner_smul_left]
  rw [hmvf_f, (inner_mgradient (I := I) (f := ψ) v).symm] at hnonpos
  have hmul := mul_nonpos_of_nonneg_of_nonpos hfc.le hnonpos
  have hsimp :
      (f x - c) *
          ((f x - c)⁻¹ * hessian I f x v v -
              (f x - c)⁻¹ ^ 2 *
                ((a * (f x - c) / ψ x) * inner ℝ (mgradient I ψ x) v) *
                ((a * (f x - c) / ψ x) * inner ℝ (mgradient I ψ x) v) -
            a * ((ψ x)⁻¹ * hessian I ψ x v v -
              (ψ x)⁻¹ ^ 2 * inner ℝ (mgradient I ψ x) v * inner ℝ (mgradient I ψ x) v)) =
        hessian I f x v v -
          (a * (f x - c) / ψ x) *
            (hessian I ψ x v v + ((a - 1) / ψ x) * (inner ℝ (mgradient I ψ x) v) ^ 2) := by
    field_simp [hfc.ne', hψx.ne']; ring
  linarith

/-- Simplified second-order Hessian bound when `0 < a ≤ 1`:
`Hess f (v, v) ≤ (a * (f x - c) / ψ x) * Hess ψ (v, v)`. -/
theorem hessian_le_mul_hessian_of_isLocalMax_div_rpow {f ψ : M → ℝ} {x : M} {c a : ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hψ : ContMDiffAt I 𝓘(ℝ) 2 ψ x)
    (ha_pos : 0 < a) (ha_le : a ≤ 1) (hfc : 0 < f x - c) (hψx : 0 < ψ x)
    (hmax : IsLocalMax (fun y ↦ (f y - c) / (ψ y) ^ a) x) (v : TangentSpace I x) :
    hessian I f x v v ≤ (a * (f x - c) / ψ x) * hessian I ψ x v v := by
  have h := hessian_le_of_isLocalMax_div_rpow hf hψ hfc hψx hmax v
  have hcoeff : 0 ≤ a * (f x - c) / ψ x := by positivity
  have hterm : ((a - 1) / ψ x) * (inner ℝ (mgradient I ψ x) v) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hψx.le)
      (sq_nonneg _)
  nlinarith

end LocalMaxQuotient

/-! ### 4. Pigola–Rigoli–Setti Omori–Yau Hessian maximum principle -/

section PRSOmoriYau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Continuity on `[0, ∞)` of the exponential PRS barrier transform
`r ↦ exp (∫ s in 0..r, (√(G s))⁻¹)`. -/
theorem continuousOn_prsExpTransform {G : ℝ → ℝ} (hG : IsPRSComparisonFunction G) :
    ContinuousOn (fun r : ℝ ↦ Real.exp (∫ s in (0 : ℝ)..r, (Real.sqrt (G s))⁻¹)) (Ici 0) := by
  have hG_inv : ContinuousOn (fun s ↦ (Real.sqrt (G s))⁻¹) (Ici 0) :=
    hG.1.continuousOn.sqrt.inv₀ fun s hs ↦ (Real.sqrt_pos.mpr (hG.pos hs)).ne'
  refine Real.continuous_exp.comp_continuousOn fun r hr ↦ ?_
  have hr0 : 0 ≤ r := mem_Ici.mp hr
  have hr1 : 0 ≤ r + 1 := by linarith
  have hint : IntervalIntegrable (fun s ↦ (Real.sqrt (G s))⁻¹) volume 0 (r + 1) :=
    (hG_inv.mono (by rw [uIcc_of_le hr1]; exact fun y hy ↦ hy.1)).intervalIntegrable
  have h := intervalIntegral.continuousOn_primitive_interval' hint
    (by rw [uIcc_of_le hr1]; exact left_mem_Icc.mpr hr1)
  rw [uIcc_of_le hr1] at h
  refine (h r ⟨hr0, by linarith⟩).mono_of_mem_nhdsWithin ?_
  have hlt : r < r + 1 := by linarith
  exact Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (isOpen_Iio.mem_nhds hlt))
    fun y hy ↦ ⟨hy.1, le_of_lt hy.2⟩

private theorem contDiffAt_prsExpTransform {G : ℝ → ℝ} (hG : IsPRSComparisonFunction G)
    {t : ℝ} (ht : 0 < t) :
    let Φ : ℝ → ℝ := fun r ↦ Real.exp (∫ s in (0 : ℝ)..r, (Real.sqrt (G s))⁻¹)
    ContDiffAt ℝ 2 Φ t ∧
      deriv Φ t = Φ t / Real.sqrt (G t) ∧
      deriv (deriv Φ) t =
        Φ t * (1 / G t - deriv G t / (2 * (Real.sqrt (G t)) ^ 3)) := by
  intro Φ
  let F : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, (Real.sqrt (G s))⁻¹
  let g : ℝ → ℝ := fun s ↦ (Real.sqrt (G s))⁻¹
  have hg_c1 : ContDiffOn ℝ 1 g (Ioi 0) :=
    (((hG.1.mono Ioi_subset_Ici_self).of_le (by simp)).sqrt fun s hs ↦ (hG.pos hs.le).ne').inv
      fun s hs ↦ (Real.sqrt_pos.mpr (hG.pos hs.le)).ne'
  have hg_cont : ContinuousOn g (Ici 0) :=
    hG.1.continuousOn.sqrt.inv₀ fun s hs ↦ (Real.sqrt_pos.mpr (hG.pos hs)).ne'
  have hF_deriv : ∀ r > 0, HasDerivAt F (g r) r := fun r hr ↦ by
    have hcont_at : ContinuousAt g r := hg_cont.continuousAt (Ici_mem_nhds hr)
    exact intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (by rw [uIcc_of_le hr.le]; exact fun y hy ↦ hy.1)).intervalIntegrable)
      ((hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr)
      hcont_at
  have hF_c2 : ContDiffOn ℝ 2 F (Ioi 0) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun r hr ↦ (hF_deriv r hr).differentiableAt.differentiableWithinAt, by simp,
      hg_c1.congr fun r hr ↦ (hF_deriv r hr).deriv⟩
  have hΦ_c2 : ContDiffOn ℝ 2 Φ (Ioi 0) :=
    Real.contDiff_exp.contDiffOn.comp hF_c2 (mapsTo_univ _ _)
  have hΦ_deriv : ∀ r > 0, HasDerivAt Φ (Φ r * g r) r := fun r hr ↦
    ((Real.hasDerivAt_exp (F r)).comp r (hF_deriv r hr)).congr_deriv (by simp [Φ, F])
  have hΦ_d1 : deriv Φ t = Φ t / Real.sqrt (G t) := by
    rw [(hΦ_deriv t ht).deriv]; simp only [g, div_eq_mul_inv]
  have hΦ_d1_ev : deriv Φ =ᶠ[𝓝 t] fun r ↦ Φ r * g r := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr; exact (hΦ_deriv r hr).deriv
  have hG_at : DifferentiableAt ℝ G t :=
    ((hG.1.mono Ioi_subset_Ici_self).differentiableOn (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds ht)
  have hGt_pos : 0 < G t := hG.pos ht.le
  have hsqrt_pos : 0 < Real.sqrt (G t) := Real.sqrt_pos.mpr hGt_pos
  have hg_deriv : HasDerivAt g (-(deriv G t / (2 * (Real.sqrt (G t)) ^ 3))) t := by
    have hsq : HasDerivAt (fun r ↦ Real.sqrt (G r)) (deriv G t / (2 * Real.sqrt (G t))) t :=
      ((Real.hasDerivAt_sqrt hGt_pos.ne').comp t hG_at.hasDerivAt).congr_deriv (by ring)
    exact (hsq.inv hsqrt_pos.ne').congr_deriv (by field_simp [hsqrt_pos.ne'])
  have hΦ_d2 : deriv (deriv Φ) t =
      Φ t * (1 / G t - deriv G t / (2 * (Real.sqrt (G t)) ^ 3)) := by
    rw [hΦ_d1_ev.deriv_eq, ((hΦ_deriv t ht).fun_mul hg_deriv).deriv]
    have hsq : (Real.sqrt (G t)) ^ 2 = G t := Real.sq_sqrt hGt_pos.le
    have hinv_sq : (Real.sqrt (G t))⁻¹ * (Real.sqrt (G t))⁻¹ = 1 / G t := by
      rw [← mul_inv, ← sq, hsq, one_div]
    dsimp only [g]
    calc Φ t * (Real.sqrt (G t))⁻¹ * (Real.sqrt (G t))⁻¹ +
          Φ t * -(deriv G t / (2 * (Real.sqrt (G t)) ^ 3))
        = Φ t * ((Real.sqrt (G t))⁻¹ * (Real.sqrt (G t))⁻¹) -
          Φ t * (deriv G t / (2 * (Real.sqrt (G t)) ^ 3)) := by ring
      _ = Φ t * (1 / G t) - Φ t * (deriv G t / (2 * (Real.sqrt (G t)) ^ 3)) := by rw [hinv_sq]
      _ = Φ t * (1 / G t - deriv G t / (2 * (Real.sqrt (G t)) ^ 3)) := by ring
  exact ⟨hΦ_c2.contDiffAt (isOpen_Ioi.mem_nhds ht), hΦ_d1, hΦ_d2⟩

omit [I.Boundaryless] in
/-- Pointwise gradient and Hessian ratio bounds for `Φ ∘ g`, where
`Φ(r) = exp (∫_0^r ds / √(G s))` and `g` is `C²` at `q` with `g q > 0`. -/
theorem prsExpTransform_comp_grad_hess_le {G : ℝ → ℝ} (hG : IsPRSComparisonFunction G)
    {g : M → ℝ} {q : M} (hg : ContMDiffAt I 𝓘(ℝ) 2 g q) (hgq : 0 < g q)
    {a b : ℝ} (ha : ‖mgradient I g q‖ ≤ a)
    (hb : ∀ v : TangentSpace I q, hessian I g q v v ≤ b * ‖v‖ ^ 2) :
    let Φ : ℝ → ℝ := fun r ↦ Real.exp (∫ s in (0 : ℝ)..r, (Real.sqrt (G s))⁻¹)
    ContMDiffAt I 𝓘(ℝ) 2 (Φ ∘ g) q ∧
      ‖mgradient I (Φ ∘ g) q‖ / (Φ ∘ g) q ≤ a / Real.sqrt (G (g q)) ∧
      ∀ v : TangentSpace I q,
        hessian I (Φ ∘ g) q v v / (Φ ∘ g) q ≤
          (b / Real.sqrt (G (g q)) + a ^ 2 / G (g q)) * ‖v‖ ^ 2 := by
  intro Φ
  obtain ⟨hΦ_c2, hΦ_d1, hΦ_d2⟩ := contDiffAt_prsExpTransform hG hgq
  have hΦq_pos : 0 < Φ (g q) := Real.exp_pos _
  have hG_pos : 0 < G (g q) := hG.pos hgq.le
  have hsqG_pos : 0 < Real.sqrt (G (g q)) := Real.sqrt_pos.mpr hG_pos
  have ha_nn : 0 ≤ a := (norm_nonneg _).trans ha
  refine ⟨hΦ_c2.contMDiffAt.comp q hg, ?_, fun v ↦ ?_⟩
  · have hgr := mgradient_comp_deriv (hΦ_c2.differentiableAt two_ne_zero)
      (hg.mdifferentiableAt two_ne_zero)
    rw [hgr, hΦ_d1, norm_smul, Real.norm_of_nonneg (div_nonneg hΦq_pos.le hsqG_pos.le)]
    have heq : Φ (g q) / Real.sqrt (G (g q)) * ‖mgradient I g q‖ / Φ (g q) =
        ‖mgradient I g q‖ / Real.sqrt (G (g q)) := by field_simp [hΦq_pos.ne']
    rw [Function.comp_apply, heq]
    exact div_le_div_of_nonneg_right ha hsqG_pos.le
  · rw [hessian_comp hΦ_c2 hg v v, hΦ_d1, hΦ_d2, Function.comp_apply]
    have hderiv_nn : 0 ≤ deriv G (g q) := hG.2.2.1 (g q) hgq.le
    have hcoef_le : 1 / G (g q) - deriv G (g q) / (2 * (Real.sqrt (G (g q))) ^ 3) ≤
        1 / G (g q) := by
      have hsub_nn : 0 ≤ deriv G (g q) / (2 * (Real.sqrt (G (g q))) ^ 3) := by positivity
      linarith
    have hcs : (mvfderiv I g q v) ^ 2 ≤ a ^ 2 * ‖v‖ ^ 2 := by
      rw [← inner_mgradient]
      have h1 : |inner ℝ (mgradient I g q) v| ≤ a * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg v))
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa only [sq_abs, mul_pow] using h2
    have hdiv :
        (Φ (g q) / Real.sqrt (G (g q)) * hessian I g q v v +
          Φ (g q) * (1 / G (g q) - deriv G (g q) / (2 * (Real.sqrt (G (g q))) ^ 3)) *
            mvfderiv I g q v * mvfderiv I g q v) / Φ (g q) =
        hessian I g q v v / Real.sqrt (G (g q)) +
          (1 / G (g q) - deriv G (g q) / (2 * (Real.sqrt (G (g q))) ^ 3)) *
            (mvfderiv I g q v) ^ 2 := by
      field_simp [hΦq_pos.ne']
    rw [hdiv]
    have hterm1 : hessian I g q v v / Real.sqrt (G (g q)) ≤
        b / Real.sqrt (G (g q)) * ‖v‖ ^ 2 := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hb v) hsqG_pos.le
    have hterm2 :
        (1 / G (g q) - deriv G (g q) / (2 * (Real.sqrt (G (g q))) ^ 3)) *
          (mvfderiv I g q v) ^ 2 ≤ a ^ 2 / G (g q) * ‖v‖ ^ 2 :=
      calc (1 / G (g q) - deriv G (g q) / (2 * (Real.sqrt (G (g q))) ^ 3)) *
            (mvfderiv I g q v) ^ 2
          ≤ (1 / G (g q)) * (mvfderiv I g q v) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)
        _ ≤ (1 / G (g q)) * (a ^ 2 * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = a ^ 2 / G (g q) * ‖v‖ ^ 2 := by ring
    linarith

/-- Abstract barrier-to-point Omori–Yau engine using local `C²` upper support barriers. -/
theorem exists_omoriYau_point_of_local_upperBarrier [Nonempty M]
    {K₁ : Set M} (hK₁ : IsCompact K₁) {φ : M → ℝ} (hφ_cont : Continuous φ)
    (hφ_one : ∀ x, 1 ≤ φ x) (hφ_lim : Tendsto φ (cocompact M) atTop)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hbar : ∀ q ∉ K₁, ∃ φg : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 φg q ∧ φg q = φ q ∧
      (∀ᶠ x in 𝓝 q, φ x ≤ φg x) ∧
      ‖mgradient I φg q‖ / φg q ≤ M₁ ∧
      ∀ v : TangentSpace I q, hessian I φg q v v / φg q ≤ M₂ * ‖v‖ ^ 2)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hubdd : BddAbove (range u))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : M,
      sSup (range u) - ε < u x ∧ ‖mgradient I u x‖ < ε ∧
        (∀ v : TangentSpace I x, hessian I u x v v ≤ ε * ‖v‖ ^ 2) ∧
        (∀ v : TangentSpace I x, v ≠ 0 → hessian I u x v v < ε * ‖v‖ ^ 2) := by
  set ustar : ℝ := sSup (range u)
  have hLUB : IsLUB (range u) ustar := isLUB_csSup (range_nonempty u) hubdd
  have hle_star : ∀ x, u x ≤ ustar := fun x ↦ hLUB.1 ⟨x, rfl⟩
  by_cases hglob : ∃ x : M, IsMaxOn u univ x ∧ u x = ustar
  · obtain ⟨x, hxmax, hux⟩ := hglob
    have hloc := hxmax.isLocalMax univ_mem
    have hgrad0 : mgradient I u x = 0 :=
      (mgradient_eq_zero_iff (I := I)).mpr
        (mem_criticalPoints.mp (hloc.mem_criticalPoints (I := I)))
    refine ⟨x, by linarith, by simpa [hgrad0] using hε, fun v ↦ ?_, fun v hv ↦ ?_⟩
    · exact (hessian_self_nonpos_of_isLocalMax (hu x) hloc v).trans (by positivity)
    · exact (hessian_self_nonpos_of_isLocalMax (hu x) hloc v).trans_lt
        (mul_pos hε (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  · push Not at hglob
    have hgap : ∃ δ > 0, ∀ x ∈ K₁, u x ≤ ustar - δ := by
      rcases K₁.eq_empty_or_nonempty with hEmp | hNe
      · exact ⟨1, one_pos, fun x hx ↦ absurd (hEmp ▸ hx) (notMem_empty x)⟩
      · obtain ⟨y₀, -, hy₀_max⟩ := hK₁.exists_isMaxOn hNe hu.continuous.continuousOn
        have hlt : u y₀ < ustar := lt_of_le_of_ne (hle_star y₀) fun heq ↦
          hglob y₀ (fun z _ ↦ heq ▸ hle_star z) heq
        refine ⟨ustar - u y₀, sub_pos.mpr hlt, fun x hx ↦ ?_⟩
        have hle : u x ≤ u y₀ := hy₀_max hx
        linarith
    obtain ⟨δ, hδ_pos, hK₁_gap⟩ := hgap
    have hnot_ub : ¬ (ustar - δ / 2) ∈ upperBounds (range u) := fun h ↦
      (hLUB.2 h).not_gt (by linarith)
    simp only [upperBounds, mem_ofPred_eq, not_forall, not_le] at hnot_ub
    obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := hnot_ub
    have hmax_ex : ∀ k : ℕ, 1 ≤ k → ∃ xk : M,
        IsMaxOn (fun x ↦ (u x - u x₀ + 1) / (φ x) ^ (1 / (k : ℝ))) univ xk ∧
          0 < (u xk - u x₀ + 1) / (φ xk) ^ (1 / (k : ℝ)) :=
      fun k hk ↦ exists_isMaxOn_div_rpow_of_tendsto_cocompact hu.continuous hφ_cont hLUB
        (fun x ↦ zero_lt_one.trans_le (hφ_one x)) hφ_lim x₀ hk
    let xSeq : ℕ → M := fun k ↦ if hk : 1 ≤ k then (hmax_ex k hk).choose else x₀
    have hxSeq_max : ∀ k : ℕ, 1 ≤ k →
        IsMaxOn (fun x ↦ (u x - u x₀ + 1) / (φ x) ^ (1 / (k : ℝ))) univ (xSeq k) := fun k hk ↦ by
      simpa only [xSeq, hk, ↓reduceDIte] using (hmax_ex k hk).choose_spec.1
    have hxSeq_pos : ∀ k : ℕ, 1 ≤ k →
        0 < (u (xSeq k) - u x₀ + 1) / (φ (xSeq k)) ^ (1 / (k : ℝ)) := fun k hk ↦ by
      simpa only [xSeq, hk, ↓reduceDIte] using (hmax_ex k hk).choose_spec.2
    have hlim_u := tendsto_comp_of_isMaxOn_div_rpow hLUB hφ_one x₀ hxSeq_max
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_u) (min ε (δ / 2))
      (lt_min hε (half_pos hδ_pos))
    set S : ℝ := (ustar - u x₀ + 1) * max M₁ M₂
    have hS_nn : 0 ≤ S := mul_nonneg (by linarith [hle_star x₀]) (le_trans hM₁ (le_max_left M₁ M₂))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (S / ε)
    set k : ℕ := max (max N₁ N₂) 1
    have hk1 : 1 ≤ k := le_max_right _ 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hN₂_le_k : N₂ ≤ k := (le_max_right N₁ N₂).trans (le_max_left _ 1)
    have hk_gt : S / ε < (k : ℝ) := hN₂.trans_le (Nat.cast_le.mpr hN₂_le_k)
    have hS_div_k : S / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hk_pos]
      have h1 := (div_lt_iff₀ hε).mp hk_gt
      linarith
    set q : M := xSeq k
    have hq_dist := hN₁ k ((le_max_left N₁ N₂).trans (le_max_left _ 1))
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle_star q))] at hq_dist
    have hq_eps : ustar - ε < u q := by linarith [min_le_left ε (δ / 2)]
    have hq_not_K₁ : q ∉ K₁ := fun hmem ↦ by
      linarith [hK₁_gap q hmem, min_le_right ε (δ / 2)]
    obtain ⟨φg, hφg_c2, hφg_q, hφg_ge, hgrad_φg, hhess_φg⟩ := hbar q hq_not_K₁
    have hφq_pos : 0 < φ q := zero_lt_one.trans_le (hφ_one q)
    have hφgq_pos : 0 < φg q := hφg_q ▸ hφq_pos
    have huq_c_pos : 0 < u q - (u x₀ - 1) := by
      have h0 := hxSeq_pos k hk1
      have hden : 0 < (φ q) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hφq_pos _
      have h1 := (div_pos_iff_of_pos_right hden).mp h0
      linarith
    have hloc_max : IsLocalMax (fun y ↦ (u y - (u x₀ - 1)) / (φg y) ^ (1 / (k : ℝ))) q := by
      filter_upwards [hφg_ge] with y hy
      have hpow_le : (φ y) ^ (1 / (k : ℝ)) ≤ (φg y) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (zero_le_one.trans (hφ_one y)) hy (by positivity)
      have hden_φ : 0 < (φ y) ^ (1 / (k : ℝ)) :=
        Real.rpow_pos_of_pos (zero_lt_one.trans_le (hφ_one y)) _
      have hden_φg : 0 < (φg y) ^ (1 / (k : ℝ)) := hden_φ.trans_le hpow_le
      have h2 : (u y - u x₀ + 1) / (φ y) ^ (1 / (k : ℝ)) ≤
          (u q - u x₀ + 1) / (φ q) ^ (1 / (k : ℝ)) := hxSeq_max k hk1 (mem_univ y)
      by_cases hnum : 0 ≤ u y - (u x₀ - 1)
      · have h1 : (u y - (u x₀ - 1)) / (φg y) ^ (1 / (k : ℝ)) ≤
            (u y - (u x₀ - 1)) / (φ y) ^ (1 / (k : ℝ)) :=
          div_le_div_of_nonneg_left hnum hden_φ hpow_le
        have heq1 : u y - (u x₀ - 1) = u y - u x₀ + 1 := by ring
        have heq2 : u q - (u x₀ - 1) = u q - u x₀ + 1 := by ring
        rw [hφg_q, heq1, heq2]; rw [heq1] at h1; exact h1.trans h2
      · push Not at hnum
        have hneg : (u y - (u x₀ - 1)) / (φg y) ^ (1 / (k : ℝ)) < 0 :=
          div_neg_of_neg_of_pos hnum hden_φg
        have hpos : 0 < (u q - (u x₀ - 1)) / (φg q) ^ (1 / (k : ℝ)) :=
          div_pos huq_c_pos (Real.rpow_pos_of_pos hφgq_pos _)
        exact (hneg.trans hpos).le
    have hcoeff_le : (u q - (u x₀ - 1)) ≤ ustar - u x₀ + 1 := by linarith [hle_star q]
    have hgrad_eq := mgradient_eq_of_isLocalMax_div_rpow (hu q) hφg_c2 huq_c_pos hφgq_pos hloc_max
    have hgrad_lt : ‖mgradient I u q‖ < ε := by
      rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hrew : (1 / (k : ℝ) * (u q - (u x₀ - 1)) / φg q) * ‖mgradient I φg q‖ =
          (u q - (u x₀ - 1)) * (‖mgradient I φg q‖ / φg q) / (k : ℝ) := by ring
      rw [hrew]
      have hle_S : (u q - (u x₀ - 1)) * (‖mgradient I φg q‖ / φg q) ≤ S :=
        mul_le_mul hcoeff_le (hgrad_φg.trans (le_max_left M₁ M₂)) (by positivity)
          (by linarith [hle_star x₀])
      exact (div_le_div_of_nonneg_right hle_S hk_pos.le).trans_lt hS_div_k
    have ha_le : (1 : ℝ) / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]; exact_mod_cast hk1
    have hhess_le : ∀ v : TangentSpace I q,
        hessian I u q v v ≤ (S / (k : ℝ)) * ‖v‖ ^ 2 := fun v ↦ by
      have h1 := hessian_le_mul_hessian_of_isLocalMax_div_rpow (hu q) hφg_c2 (by positivity)
        ha_le huq_c_pos hφgq_pos hloc_max v
      have hrew : (1 / (k : ℝ) * (u q - (u x₀ - 1)) / φg q) * hessian I φg q v v =
          ((u q - (u x₀ - 1)) / (k : ℝ)) * (hessian I φg q v v / φg q) := by ring
      rw [hrew] at h1
      have h2 := mul_le_mul_of_nonneg_left (hhess_φg v) (show 0 ≤ (u q - (u x₀ - 1)) / (k : ℝ) by
        positivity)
      have h3 : ((u q - (u x₀ - 1)) / (k : ℝ)) * (M₂ * ‖v‖ ^ 2) ≤ (S / (k : ℝ)) * ‖v‖ ^ 2 := by
        have hle_S : (u q - (u x₀ - 1)) * M₂ ≤ S :=
          mul_le_mul hcoeff_le (le_max_right M₁ M₂) hM₂ (by linarith [hle_star x₀])
        calc ((u q - (u x₀ - 1)) / (k : ℝ)) * (M₂ * ‖v‖ ^ 2)
            = ((u q - (u x₀ - 1)) * M₂ / (k : ℝ)) * ‖v‖ ^ 2 := by ring
          _ ≤ (S / (k : ℝ)) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle_S hk_pos.le) (sq_nonneg _)
      exact h1.trans (h2.trans h3)
    refine ⟨q, hq_eps, hgrad_lt, fun v ↦ (hhess_le v).trans
      (mul_le_mul_of_nonneg_right hS_div_k.le (sq_nonneg _)), fun v hv ↦
      (hhess_le v).trans_lt
        (mul_lt_mul_of_pos_right hS_div_k (sq_pos_of_pos (norm_pos_iff.mpr hv)))⟩

/-- **Pigola–Rigoli–Setti Omori–Yau Hessian maximum principle (pointwise form).**
On a boundaryless `C²` Hausdorff Riemannian manifold `M`, suppose `G` is a PRS comparison function
and `ψ : M → ℝ` is a continuous nonnegative cocompact exhaustion that is `C²` outside a compact
set `K`, satisfying `‖grad ψ‖ ≤ A √ψ` and `Hess ψ (v, v) ≤ B √(ψ G(√ψ)) ‖v‖²` outside `K`. Then
for every bounded-above `C²` function `u : M → ℝ` and every `ε > 0`, there exists `x ∈ M` with
`sup u - ε < u x`, `‖grad u x‖ < ε`, and `Hess u x (v, v) < ε ‖v‖²` for all `v ≠ 0`. -/
theorem exists_omoriYau_hessian_point_of_prs_barrier [T2Space M] [Nonempty M]
    {G : ℝ → ℝ} (hG : IsPRSComparisonFunction G) {K : Set M} (hK : IsCompact K)
    {ψ : M → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_lim : Tendsto ψ (cocompact M) atTop) (hψ_c2 : ContMDiffOn I 𝓘(ℝ) 2 ψ Kᶜ)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hgrad : ∀ x ∉ K, ‖mgradient I ψ x‖ ≤ A * Real.sqrt (ψ x))
    (hhess : ∀ x ∉ K, ∀ v : TangentSpace I x,
      hessian I ψ x v v ≤ B * Real.sqrt (ψ x * G (Real.sqrt (ψ x))) * ‖v‖ ^ 2)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hubdd : BddAbove (range u))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : M,
      sSup (range u) - ε < u x ∧ ‖mgradient I u x‖ < ε ∧
        (∀ v : TangentSpace I x, hessian I u x v v ≤ ε * ‖v‖ ^ 2) ∧
        (∀ v : TangentSpace I x, v ≠ 0 → hessian I u x v v < ε * ‖v‖ ^ 2) := by
  obtain ⟨C, hC_pos, hC_ev⟩ := hG.2.2.2.2
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hC_ev
  set R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := zero_lt_one.trans_le (le_max_right R₀ 1)
  have hsub_cocompact : {x : M | ψ x ≤ R₁}ᶜ ∈ cocompact M := by
    filter_upwards [hψ_lim.eventually_gt_atTop R₁] with x hx
    exact not_le.mpr hx
  obtain ⟨K₀, hK₀, hK₀_sub⟩ := mem_cocompact.mp hsub_cocompact
  set K₁ : Set M := K ∪ K₀
  have hK₁ : IsCompact K₁ := hK.union hK₀
  let Φ : ℝ → ℝ := fun r ↦ Real.exp (∫ s in (0 : ℝ)..r, (Real.sqrt (G s))⁻¹)
  let φ : M → ℝ := Φ ∘ ψ
  have hφ_cont : Continuous φ :=
    (continuousOn_prsExpTransform hG).comp_continuous hψ_cont fun x ↦ mem_Ici.mpr (hψ_nn x)
  have hφ_one : ∀ x, 1 ≤ φ x := fun x ↦
    Real.one_le_exp <| intervalIntegral.integral_nonneg (hψ_nn x) fun s _ ↦
      inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hφ_lim : Tendsto φ (cocompact M) atTop :=
    (Real.tendsto_exp_atTop.comp hG.2.2.2.1).comp hψ_lim
  set M₁ : ℝ := A * Real.sqrt (C / G 0)
  set M₂ : ℝ := B * Real.sqrt C + A ^ 2 * (C / G 0)
  have hG0_pos : 0 < G 0 := hG.2.1
  refine exists_omoriYau_point_of_local_upperBarrier (M₁ := M₁) (M₂ := M₂) hK₁ hφ_cont hφ_one
    hφ_lim (by positivity) (by positivity) (fun q hq ↦ ?_) hu hubdd hε
  have hqK : q ∉ K := fun h ↦ hq (Or.inl h)
  have hqK₀ : q ∉ K₀ := fun h ↦ hq (Or.inr h)
  have hψq_gt : R₁ < ψ q := not_le.mp (hK₀_sub hqK₀)
  have hψq_pos : 0 < ψ q := hR₁_pos.trans hψq_gt
  have hGψ_pos : 0 < G (ψ q) := hG.pos hψq_pos.le
  have hψ_at : ContMDiffAt I 𝓘(ℝ) 2 ψ q := hψ_c2.contMDiffAt (hK.isClosed.isOpen_compl.mem_nhds hqK)
  have hC_q : ψ q * G (Real.sqrt (ψ q)) / G (ψ q) ≤ C :=
    hR₀ (ψ q) ((le_max_left R₀ 1).trans hψq_gt.le)
  have hratio_le : ψ q / G (ψ q) ≤ C / G 0 := by
    have hGsq_ge : G 0 ≤ G (Real.sqrt (ψ q)) := hG.zero_le (Real.sqrt_nonneg _)
    calc ψ q / G (ψ q)
        = (ψ q * G 0 / G (ψ q)) / G 0 := by field_simp [hG0_pos.ne']
      _ ≤ (ψ q * G (Real.sqrt (ψ q)) / G (ψ q)) / G 0 :=
          div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGsq_ge hψq_pos.le) hGψ_pos.le)
            hG0_pos.le
      _ ≤ C / G 0 := div_le_div_of_nonneg_right hC_q hG0_pos.le
  obtain ⟨hφ_c2, hgrad_b, hhess_b⟩ := prsExpTransform_comp_grad_hess_le hG hψ_at hψq_pos
    (hgrad q hqK) (hhess q hqK)
  refine ⟨φ, hφ_c2, rfl, Filter.Eventually.of_forall fun _ ↦ le_rfl, ?_, fun v ↦ ?_⟩
  · refine hgrad_b.trans ?_
    rw [mul_div_assoc, ← Real.sqrt_div hψq_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio_le) hA.le
  · refine (hhess_b v).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have h1 : B * Real.sqrt (ψ q * G (Real.sqrt (ψ q))) / Real.sqrt (G (ψ q)) ≤
        B * Real.sqrt C := by
      rw [mul_div_assoc, ← Real.sqrt_div (mul_nonneg hψq_pos.le (hG.pos (Real.sqrt_nonneg _)).le)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hC_q) hB.le
    have h2 : (A * Real.sqrt (ψ q)) ^ 2 / G (ψ q) ≤ A ^ 2 * (C / G 0) := by
      rw [mul_pow, Real.sq_sqrt hψq_pos.le, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hratio_le (sq_nonneg A)
    linarith

/-- **Pigola–Rigoli–Setti Omori–Yau Hessian maximum principle (sequence form).**
Under the hypotheses of `exists_omoriYau_hessian_point_of_prs_barrier`, there exists a sequence
`xSeq : ℕ → M` such that for all `k ≥ 1`, `sup u - 1/k < u (xSeq k)`,
`‖grad u (xSeq k)‖ < 1/k`, and `Hess u (xSeq k) (v, v) < (1/k) ‖v‖²` for all `v ≠ 0`. -/
theorem exists_omoriYau_hessian_sequence_of_prs_barrier [T2Space M] [Nonempty M]
    {G : ℝ → ℝ} (hG : IsPRSComparisonFunction G) {K : Set M} (hK : IsCompact K)
    {ψ : M → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_lim : Tendsto ψ (cocompact M) atTop) (hψ_c2 : ContMDiffOn I 𝓘(ℝ) 2 ψ Kᶜ)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hgrad : ∀ x ∉ K, ‖mgradient I ψ x‖ ≤ A * Real.sqrt (ψ x))
    (hhess : ∀ x ∉ K, ∀ v : TangentSpace I x,
      hessian I ψ x v v ≤ B * Real.sqrt (ψ x * G (Real.sqrt (ψ x))) * ‖v‖ ^ 2)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hubdd : BddAbove (range u)) :
    ∃ xSeq : ℕ → M, ∀ k : ℕ, 1 ≤ k →
      sSup (range u) - 1 / (k : ℝ) < u (xSeq k) ∧
        ‖mgradient I u (xSeq k)‖ < 1 / (k : ℝ) ∧
        (∀ v : TangentSpace I (xSeq k), hessian I u (xSeq k) v v ≤ (1 / (k : ℝ)) * ‖v‖ ^ 2) ∧
        (∀ v : TangentSpace I (xSeq k), v ≠ 0 →
          hessian I u (xSeq k) v v < (1 / (k : ℝ)) * ‖v‖ ^ 2) := by
  have hex : ∀ k : ℕ, ∃ x : M, 1 ≤ k →
      sSup (range u) - 1 / (k : ℝ) < u x ∧ ‖mgradient I u x‖ < 1 / (k : ℝ) ∧
        (∀ v : TangentSpace I x, hessian I u x v v ≤ (1 / (k : ℝ)) * ‖v‖ ^ 2) ∧
        (∀ v : TangentSpace I x, v ≠ 0 → hessian I u x v v < (1 / (k : ℝ)) * ‖v‖ ^ 2) := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨x, hx⟩ := exists_omoriYau_hessian_point_of_prs_barrier hG hK hψ_cont hψ_nn hψ_lim
        hψ_c2 hA hB hgrad hhess hu hubdd (ε := 1 / (k : ℝ)) (by positivity)
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨Classical.arbitrary M, fun h ↦ absurd h hk⟩
  exact ⟨fun k ↦ (hex k).choose, fun k hk ↦ (hex k).choose_spec hk⟩

end PRSOmoriYau

/-! ### 5. Concrete `[Nontrivial]` positive and sharpness witnesses -/

section Witnesses

/-- Positive witness: `Real.iteratedLogPRSKernel 1` is a PRS comparison function. -/
theorem isPRSComparisonFunction_iteratedLogPRSKernel_one :
    IsPRSComparisonFunction (Real.iteratedLogPRSKernel 1) :=
  isPRSComparisonFunction_iteratedLogPRSKernel 1

/-- Sharpness witness: `t ↦ (t + 1) ^ 4` fails `IsPRSComparisonFunction` because
`(√((t + 1) ^ 4))⁻¹ = (t + 1)⁻¹ ^ 2` has bounded integral `≤ 1` on `[0, ∞)`. -/
theorem not_isPRSComparisonFunction_add_one_pow_four :
    ¬ IsPRSComparisonFunction (fun t : ℝ ↦ (t + 1) ^ 4) := by
  intro hG
  have hlim := hG.2.2.2.1
  have hbound : ∀ R : ℝ, 0 ≤ R →
      ∫ t in (0 : ℝ)..R, (Real.sqrt ((t + 1) ^ 4))⁻¹ ≤ 1 := fun R hR ↦ by
    have hcongr : EqOn (fun t : ℝ ↦ (Real.sqrt ((t + 1) ^ 4))⁻¹)
        (fun t : ℝ ↦ ((t + 1) ^ 2)⁻¹) (uIcc 0 R) := fun t ht ↦ by
      rw [uIcc_of_le hR] at ht
      have hsq : Real.sqrt ((t + 1) ^ 4) = (t + 1) ^ 2 := by
        rw [show (t + 1) ^ 4 = ((t + 1) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
      dsimp only
      rw [hsq]
    rw [intervalIntegral.integral_congr hcongr]
    have hF : ∀ t ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun s : ℝ ↦ -((s + 1)⁻¹)) (((t + 1) ^ 2)⁻¹) t := fun t ht ↦ by
      rw [uIcc_of_le hR] at ht
      have hpos : (t + 1 : ℝ) ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := by
        simpa using (hasDerivAt_id' t).add_const (1 : ℝ)
      have h2 := (h1.inv hpos).neg
      refine h2.congr_deriv ?_; field_simp [hpos]
    have hint : IntervalIntegrable (fun t : ℝ ↦ ((t + 1) ^ 2)⁻¹) volume 0 R := by
      refine ContinuousOn.intervalIntegrable_of_Icc hR ?_
      refine ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_
      exact pow_ne_zero 2 (by linarith [ht.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    have hposR : 0 < (R + 1)⁻¹ := inv_pos.mpr (by linarith)
    have h0 : -((0 + 1 : ℝ)⁻¹) = -1 := by norm_num
    linarith
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop 2)
  linarith [hbound (max R 0) (le_max_right R 0), hR (max R 0) (le_max_left R 0)]

/-- Concrete `[Nontrivial]` positive witness: the Omori–Yau Hessian maximum principle holds on
`EuclideanSpace ℝ (Fin 2)` via the PRS barrier `ψ(x) = ‖x‖ ^ 2` and
`Real.iteratedLogPRSKernel 1`. -/
theorem exists_omoriYau_hessian_sequence_euclideanSpace_two
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 2 u) (hubdd : BddAbove (range u)) :
    ∃ xSeq : ℕ → EuclideanSpace ℝ (Fin 2), ∀ k : ℕ, 1 ≤ k →
      sSup (range u) - 1 / (k : ℝ) < u (xSeq k) ∧
        ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u (xSeq k)‖ < 1 / (k : ℝ) ∧
        (∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (xSeq k),
          hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u (xSeq k) v v ≤ (1 / (k : ℝ)) * ‖v‖ ^ 2) ∧
        (∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (xSeq k), v ≠ 0 →
          hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) u (xSeq k) v v < (1 / (k : ℝ)) * ‖v‖ ^ 2) := by
  let F := EuclideanSpace ℝ (Fin 2)
  let ψ : F → ℝ := fun x ↦ ‖x‖ ^ 2
  have hψ_sm : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) 2 ψ :=
    (contDiff_norm_sq ℝ (E := F) (n := 2)).contMDiff
  have hψ_lim : Tendsto ψ (cocompact F) atTop := by
    have hdist : Tendsto (fun x : F ↦ dist (0 : F) x) (cocompact F) atTop :=
      tendsto_dist_left_cocompact_atTop 0
    have hnorm : Tendsto (fun x : F ↦ ‖x‖) (cocompact F) atTop := by
      simpa only [dist_zero_left] using hdist
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm
  refine exists_omoriYau_hessian_sequence_of_prs_barrier (I := 𝓘(ℝ, F))
    (isPRSComparisonFunction_iteratedLogPRSKernel 1) (isCompact_closedBall (0 : F) 1)
    hψ_sm.continuous (fun x ↦ sq_nonneg _) hψ_lim hψ_sm.contMDiffOn
    (A := 2) (B := 2) (by norm_num) (by norm_num) ?_ ?_ hu hubdd
  · intro x _
    have hgr : mgradient 𝓘(ℝ, F) ψ x = (2 : ℕ) • x := mgradient_norm_sq_model_space (F := F) x
    have hn : ‖mgradient 𝓘(ℝ, F) ψ x‖ = ‖NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, F) ψ x)‖ :=
      norm_tangentSpace_vectorSpace
    rw [hn, hgr]
    change ‖(2 : ℕ) • x‖ ≤ 2 * Real.sqrt (‖x‖ ^ 2)
    have h2x : (2 : ℕ) • x = (2 : ℝ) • x := by rw [two_smul, two_smul]
    rw [h2x, norm_smul, Real.norm_of_nonneg (by norm_num), Real.sqrt_sq (norm_nonneg x)]
  · intro x hx v
    have hx_gt : 1 < ‖x‖ := by
      simpa only [mem_closedBall, dist_zero_right, not_le] using hx
    have hgrad_eq : ∇ ψ = fun y : F ↦ (2 : ℝ) • y := funext fun y ↦ by
      have hm : mgradient 𝓘(ℝ, F) ψ y = (2 : ℕ) • y := mgradient_norm_sq_model_space (F := F) y
      rw [mgradient_eq_gradient] at hm
      rw [hm, two_smul, two_smul]
    have hgrad_diff : DifferentiableAt ℝ (∇ ψ) x := by
      rw [hgrad_eq]
      exact differentiableAt_id.const_smul (2 : ℝ)
    rw [hessian_eq_iteratedFDeriv_model_space hgrad_diff v v,
      iteratedFDeriv_two_apply, TauCeti.fderiv_fderiv_norm_sq_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_self_eq_norm_sq]
    have hnv : ‖NormedSpace.fromTangentSpace x v‖ = ‖v‖ := norm_tangentSpace_vectorSpace.symm
    rw [hnv]
    have h1_le_G : 1 ≤ Real.iteratedLogPRSKernel 1 (Real.sqrt (ψ x)) :=
      (Real.one_le_iteratedLogPRSKernel_zero 1).trans
        ((isPRSComparisonFunction_iteratedLogPRSKernel 1).zero_le (Real.sqrt_nonneg _))
    have h1_le_prod : 1 ≤ Real.sqrt (ψ x * Real.iteratedLogPRSKernel 1 (Real.sqrt (ψ x))) := by
      rw [← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      have hψ1 : 1 ≤ ψ x := by dsimp only [ψ]; nlinarith
      nlinarith
    nlinarith [sq_nonneg ‖v‖]

end Witnesses

end TauCeti.Manifold

end
