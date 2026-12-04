module

public import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cylindrical Fractional Brownian Motion and Molchan–Golosov Martingale Kernel

This module develops cylindrical fractional Brownian motion indexed by an arbitrary orthonormal
Hilbert basis, its $L^2(P)$ covariance and Gaussian projection structure, the Molchan–Golosov /
Norros–Valkeila–Virtamo kernel and clock constants for Hurst parameter $H \in (1/2, 1)$ together
with Euler's Beta-integral normalization identity, and concrete positive and negative witnesses
under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsCylindricalFractionalBrownian`,
  `ProbabilityTheory.isCylindricalFractionalBrownian_def`,
  `ProbabilityTheory.isCylindricalFractionalBrownian_iff`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.isProbabilityMeasure`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.isFractionalBrownianMotion`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.iIndepFun`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.iIndepFun_eval`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.indepFun_eval`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.covariance_eval_of_ne`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.comp_injective`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.comp_equiv`,
  `ProbabilityTheory.isCylindricalFractionalBrownian_comp_equiv_iff`:
  predicate for a family of mutually independent one-dimensional fractional Brownian motions,
  coordinate projections, pairwise independence and vanishing cross-covariance, and reindexing.
* `ProbabilityTheory.cylindricalFbmEval`,
  `ProbabilityTheory.cylindricalFbmEval_def`,
  `ProbabilityTheory.cylindricalFbmEval_apply`,
  `ProbabilityTheory.cylindricalFbmEval_zero`,
  `ProbabilityTheory.cylindricalFbmEval_basis`,
  `ProbabilityTheory.cylindricalFbmEval_add`,
  `ProbabilityTheory.cylindricalFbmEval_sub`,
  `ProbabilityTheory.cylindricalFbmEval_smul`,
  `ProbabilityTheory.cylindricalFbmEval_neg`:
  Hilbert-basis coordinate pairing `∑' k, e.repr f k * W k t ω` and its linearity API.
* `ProbabilityTheory.IsCylindricalFractionalBrownian.summable_sq_mul_eval`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.summable_mul_eval`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.memLp_cylindricalFbmEval`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.integrable_cylindricalFbmEval`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.integral_cylindricalFbmEval`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.covariance_cylindricalFbmEval`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.variance_cylindricalFbmEval`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.isGaussianProcess_cylindricalFbmEval`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.`
    `isFractionalBrownianMotion_cylindricalFbmEval`,
  `ProbabilityTheory.IsCylindricalFractionalBrownian.`
    `isFractionalBrownianMotion_cylindricalFbmEval_of_finite`:
  almost-sure square summability, $L^2(P)$ convergence, zero expectation, covariance identity
  `cov[cylindricalFbmEval e W f s, cylindricalFbmEval e W g t; P] = fbmCov H s t * inner ℝ f g`,
  Gaussian process law, and one-dimensional fractional Brownian motion projections for unit vectors.
* `ProbabilityTheory.fbmMartingaleNormConst`,
  `ProbabilityTheory.fbmMartingaleNormConst_def`,
  `ProbabilityTheory.fbmMartingaleNormConst_pos`,
  `ProbabilityTheory.fbmMartingaleScaleConst`,
  `ProbabilityTheory.fbmMartingaleScaleConst_def`,
  `ProbabilityTheory.fbmMartingaleScaleConst_pos`,
  `ProbabilityTheory.fbmMartingaleKernel`,
  `ProbabilityTheory.fbmMartingaleKernel_def`,
  `ProbabilityTheory.fbmMartingaleKernel_apply`,
  `ProbabilityTheory.fbmMartingaleClock`,
  `ProbabilityTheory.fbmMartingaleClock_def`,
  `ProbabilityTheory.fbmMartingaleClock_apply`,
  `ProbabilityTheory.fbmMartingaleClock_zero`,
  `ProbabilityTheory.fbmMartingaleClock_pos`,
  `ProbabilityTheory.strictMonoOn_fbmMartingaleClock`,
  `ProbabilityTheory.hasDerivAt_fbmMartingaleClock`,
  `ProbabilityTheory.integral_fbmMartingaleKernel_eq_clock`:
  Molchan–Golosov / Norros–Valkeila–Virtamo normalization constants $k_H$ and $\lambda_H$, kernel
  $K_H(t, s)$, deterministic clock $w_H(t)$, derivative and strict monotonicity on $[0, \infty)$,
  and the Beta-integral identity $\int_0^t K_H(t, s)\,ds = w_H(t)$ for $H \in (1/2, 1)$.
* `ProbabilityTheory.exists_isCylindricalFractionalBrownian_nat`,
  `ProbabilityTheory.not_isCylindricalFractionalBrownian_zero`:
  product-measure existence of a countably infinite cylindrical fractional Brownian motion for
  every $0 < H \le 1$, and a non-tautology witness showing the zero family fails for $H \ne 0$.
-/

@[expose] public section

open Complex Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Cylindrical fractional Brownian motion predicate and reindexing -/

section CylindricalFbmDef

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω}

/-- A `κ`-indexed family `W : κ → ℝ≥0 → Ω → ℝ` of real-valued stochastic processes on `(Ω, P)` is
a **cylindrical fractional Brownian motion** with Hurst parameter `H : ℝ` if `P` is a probability
measure, each coordinate process `W k` is a fractional Brownian motion with Hurst exponent `H`, and
the coordinate processes `k ↦ (ω ↦ (W k · ω))` are mutually independent (`iIndepFun`). -/
def IsCylindricalFractionalBrownian (H : ℝ) (W : κ → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop :=
  IsProbabilityMeasure P ∧ (∀ k : κ, IsFractionalBrownianMotion H (W k) P) ∧
    iIndepFun (fun k ω t ↦ W k t ω) P

/-- Definitional unfolding of `IsCylindricalFractionalBrownian`. -/
theorem isCylindricalFractionalBrownian_def (H : ℝ) (W : κ → ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    IsCylindricalFractionalBrownian H W P ↔
      IsProbabilityMeasure P ∧ (∀ k : κ, IsFractionalBrownianMotion H (W k) P) ∧
        iIndepFun (fun k ω t ↦ W k t ω) P :=
  Iff.rfl

/-- Equivalence characterization of `IsCylindricalFractionalBrownian`. -/
@[simp low, grind =]
theorem isCylindricalFractionalBrownian_iff {H : ℝ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsCylindricalFractionalBrownian H W P ↔
      IsProbabilityMeasure P ∧ (∀ k : κ, IsFractionalBrownianMotion H (W k) P) ∧
        iIndepFun (fun k ω t ↦ W k t ω) P :=
  Iff.rfl

namespace IsCylindricalFractionalBrownian

variable {H : ℝ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- The underlying measure `P` of a cylindrical fractional Brownian motion is a probability
measure. -/
theorem isProbabilityMeasure (hW : IsCylindricalFractionalBrownian H W P) :
    IsProbabilityMeasure P :=
  hW.1

/-- Each coordinate `W k` of a cylindrical fractional Brownian motion is a one-dimensional
fractional Brownian motion with Hurst exponent `H`. -/
theorem isFractionalBrownianMotion (hW : IsCylindricalFractionalBrownian H W P) (k : κ) :
    IsFractionalBrownianMotion H (W k) P :=
  hW.2.1 k

/-- Mutual independence of the coordinate sample paths `k ↦ (ω ↦ (W k · ω))` under `P`. -/
protected theorem iIndepFun (hW : IsCylindricalFractionalBrownian H W P) :
    iIndepFun (fun k ω t ↦ W k t ω) P :=
  hW.2.2

/-- Fixed-time coordinate evaluations `ω ↦ W k t ω` are mutually independent under `P`. -/
theorem iIndepFun_eval (hW : IsCylindricalFractionalBrownian H W P) (t : ℝ≥0) :
    iIndepFun (fun k ω ↦ W k t ω) P :=
  hW.iIndepFun.comp (fun _ f ↦ f t) (fun _ ↦ measurable_pi_apply t)

/-- Distinct coordinate evaluations `W j s` and `W k t` (`j ≠ k`) are independent under `P`. -/
theorem indepFun_eval (hW : IsCylindricalFractionalBrownian H W P) {j k : κ} (hjk : j ≠ k)
    (s t : ℝ≥0) : IndepFun (W j s) (W k t) P :=
  (hW.iIndepFun.indepFun hjk).comp (measurable_pi_apply s) (measurable_pi_apply t)

/-- Cross-covariance of distinct coordinates vanishes at all times: `cov[W j s, W k t; P] = 0` for
`j ≠ k`. -/
theorem covariance_eval_of_ne (hW : IsCylindricalFractionalBrownian H W P) {j k : κ} (hjk : j ≠ k)
    (s t : ℝ≥0) : cov[W j s, W k t; P] = 0 := by
  have := hW.isProbabilityMeasure
  exact (hW.indepFun_eval hjk s t).covariance_eq_zero
    ((hW.isFractionalBrownianMotion j).isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    ((hW.isFractionalBrownianMotion k).isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- Reindexing a cylindrical fractional Brownian motion along an injective map preserves the
cylindrical fractional Brownian motion property. -/
theorem comp_injective {κ' : Type*} (hW : IsCylindricalFractionalBrownian H W P) {φ : κ' → κ}
    (hφ : Function.Injective φ) :
    IsCylindricalFractionalBrownian H (fun k' ↦ W (φ k')) P :=
  ⟨hW.isProbabilityMeasure, fun k' ↦ hW.isFractionalBrownianMotion (φ k'),
    hW.iIndepFun.precomp hφ⟩

/-- Reindexing a cylindrical fractional Brownian motion along an equivalence preserves the
cylindrical fractional Brownian motion property. -/
theorem comp_equiv {κ' : Type*} (hW : IsCylindricalFractionalBrownian H W P) (e : κ' ≃ κ) :
    IsCylindricalFractionalBrownian H (fun k' ↦ W (e k')) P :=
  hW.comp_injective e.injective

end IsCylindricalFractionalBrownian

/-- Reindexing a cylindrical fractional Brownian motion along an equivalence `e : κ' ≃ κ` is a
logical equivalence. -/
theorem isCylindricalFractionalBrownian_comp_equiv_iff {κ' : Type*} {H : ℝ}
    {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (e : κ' ≃ κ) :
    IsCylindricalFractionalBrownian H (fun k' ↦ W (e k')) P ↔
      IsCylindricalFractionalBrownian H W P :=
  ⟨fun h ↦ by simpa only [Equiv.apply_symm_apply] using h.comp_equiv e.symm,
    fun h ↦ h.comp_equiv e⟩

end CylindricalFbmDef

/-! ### Hilbert-basis evaluation and linearity API -/

section CylindricalFbmEval

variable {Ω κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluation of a `κ`-indexed process family `W` on a vector `f : E` with respect to an
orthonormal Hilbert basis `e : HilbertBasis κ ℝ E`:
`cylindricalFbmEval e W f t ω = ∑' k : κ, e.repr f k * W k t ω`. -/
noncomputable def cylindricalFbmEval (e : HilbertBasis κ ℝ E) (W : κ → ℝ≥0 → Ω → ℝ) (f : E)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' k : κ, e.repr f k * W k t ω

/-- Definitional unfolding of `cylindricalFbmEval`. -/
theorem cylindricalFbmEval_def (e : HilbertBasis κ ℝ E) (W : κ → ℝ≥0 → Ω → ℝ) :
    cylindricalFbmEval e W = fun f t ω ↦ ∑' k : κ, e.repr f k * W k t ω :=
  rfl

/-- Pointwise evaluation formula for `cylindricalFbmEval`. -/
@[grind =]
theorem cylindricalFbmEval_apply (e : HilbertBasis κ ℝ E) (W : κ → ℝ≥0 → Ω → ℝ) (f : E)
    (t : ℝ≥0) (ω : Ω) :
    cylindricalFbmEval e W f t ω = ∑' k : κ, e.repr f k * W k t ω :=
  rfl

/-- Evaluation at `0 : E` vanishes identically. -/
@[simp]
theorem cylindricalFbmEval_zero (e : HilbertBasis κ ℝ E) (W : κ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : cylindricalFbmEval e W 0 t ω = 0 := by
  simp [cylindricalFbmEval_apply]

/-- Evaluation at the `j`-th basis element `e j` recovers the `j`-th coordinate process `W j`. -/
@[simp]
theorem cylindricalFbmEval_basis (e : HilbertBasis κ ℝ E) (W : κ → ℝ≥0 → Ω → ℝ) (j : κ)
    (t : ℝ≥0) (ω : Ω) :
    cylindricalFbmEval e W (e j) t ω = W j t ω := by
  classical
  rw [cylindricalFbmEval_apply]
  refine (tsum_eq_single j fun k hk ↦ ?_).trans ?_
  · rw [e.repr_self, lp.single_apply, Pi.single_eq_of_ne hk, zero_mul]
  · rw [e.repr_self, lp.single_apply, Pi.single_eq_same, one_mul]

/-- Additivity of `cylindricalFbmEval` in `f` when both coordinate series are summable. -/
theorem cylindricalFbmEval_add (e : HilbertBasis κ ℝ E) (W : κ → ℝ≥0 → Ω → ℝ) {f g : E}
    {t : ℝ≥0} {ω : Ω} (hf : Summable fun k : κ ↦ e.repr f k * W k t ω)
    (hg : Summable fun k : κ ↦ e.repr g k * W k t ω) :
    cylindricalFbmEval e W (f + g) t ω =
      cylindricalFbmEval e W f t ω + cylindricalFbmEval e W g t ω := by
  simp only [cylindricalFbmEval_apply, map_add, lp.coeFn_add, Pi.add_apply, add_mul]
  exact hf.tsum_add hg

/-- Subtractivity of `cylindricalFbmEval` in `f` when both coordinate series are summable. -/
theorem cylindricalFbmEval_sub (e : HilbertBasis κ ℝ E) (W : κ → ℝ≥0 → Ω → ℝ) {f g : E}
    {t : ℝ≥0} {ω : Ω} (hf : Summable fun k : κ ↦ e.repr f k * W k t ω)
    (hg : Summable fun k : κ ↦ e.repr g k * W k t ω) :
    cylindricalFbmEval e W (f - g) t ω =
      cylindricalFbmEval e W f t ω - cylindricalFbmEval e W g t ω := by
  simp only [cylindricalFbmEval_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, sub_mul]
  exact hf.tsum_sub hg

/-- Real scalar homogeneity of `cylindricalFbmEval` in `f`. -/
@[simp]
theorem cylindricalFbmEval_smul (e : HilbertBasis κ ℝ E) (W : κ → ℝ≥0 → Ω → ℝ) (c : ℝ) (f : E)
    (t : ℝ≥0) (ω : Ω) :
    cylindricalFbmEval e W (c • f) t ω = c * cylindricalFbmEval e W f t ω := by
  simp only [cylindricalFbmEval_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    mul_assoc, tsum_mul_left]

/-- Negation equivariance of `cylindricalFbmEval` in `f`. -/
@[simp]
theorem cylindricalFbmEval_neg (e : HilbertBasis κ ℝ E) (W : κ → ℝ≥0 → Ω → ℝ) (f : E) (t : ℝ≥0)
    (ω : Ω) :
    cylindricalFbmEval e W (-f) t ω = -cylindricalFbmEval e W f t ω := by
  simpa using cylindricalFbmEval_smul e W (-1) f t ω

end CylindricalFbmEval

/-! ### $L^2(P)$ convergence, covariance identity, and Gaussian projection -/

section CylindricalFbmL2

variable {Ω κ E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma lp_norm_sq_eq_integral_sq {P : Measure Ω} (g : Lp ℝ 2 P) :
    ‖g‖ ^ 2 = ∫ ω, (g ω) ^ 2 ∂P := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma memLp_l2_norm_eq_sqrt {P : Measure Ω} {g : Ω → ℝ} (hg : MemLp g 2 P) :
    ‖(hg.toLp g : Lp ℝ 2 P)‖ = √(∫ ω, (g ω) ^ 2 ∂P) := by
  rw [← Real.sqrt_sq (norm_nonneg _), hg.norm_toLp_sq]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma integral_abs_le_sqrt_integral_sq {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → ℝ}
    (hg : MemLp g 2 P) :
    ∫ ω, |g ω| ∂P ≤ √(∫ ω, (g ω) ^ 2 ∂P) := by
  have h := Lp.integral_norm_le_mul_norm (hg.toLp g)
  have h1 : ∫ ω, ‖((hg.toLp g : Lp ℝ 2 P) : Ω → ℝ) ω‖ ∂P = ∫ ω, |g ω| ∂P :=
    integral_congr_ae
      (hg.coeFn_toLp.mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω, Real.norm_eq_abs])
  have h2 : (P Set.univ ^ (1 - 1 / ENNReal.toReal 2)).toReal = 1 := by simp
  rw [h1, h2, one_mul, memLp_l2_norm_eq_sqrt hg] at h
  exact h

private lemma fbmCov_self_nonneg {H : ℝ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsCylindricalFractionalBrownian H W P) [Nonempty κ] (t : ℝ≥0) :
    0 ≤ fbmCov H t t := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  rw [← (hW.isFractionalBrownianMotion k₀).covariance_eval t t,
    covariance_self ((hW.isFractionalBrownianMotion k₀).aemeasurable t)]
  exact variance_nonneg _ _

private lemma integral_coord_eval_sq {H : ℝ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsCylindricalFractionalBrownian H W P) (k : κ) (t : ℝ≥0) :
    ∫ ω, (W k t ω) ^ 2 ∂P = fbmCov H t t := by
  have := hW.isProbabilityMeasure
  have hk := hW.isFractionalBrownianMotion k
  have hvar := variance_eq_sub (hk.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  simp only [Pi.pow_apply] at hvar
  rw [← covariance_self (hk.aemeasurable t), hk.covariance_eval t t, hk.integral_eval t] at hvar
  linarith

private lemma summable_repr_sq (e : HilbertBasis κ ℝ E) (f : E) :
    Summable fun k : κ ↦ (e.repr f k) ^ 2 := by
  have hs := Memℓp.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (e.repr f).2
  refine hs.congr fun k ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma tsum_repr_mul_eq_inner (e : HilbertBasis κ ℝ E) (f g : E) :
    ∑' k : κ, e.repr f k * e.repr g k = inner ℝ f g := by
  have hs := lp.hasSum_inner (𝕜 := ℝ) (G := fun _ : κ ↦ ℝ) (e.repr f) (e.repr g)
  rw [e.repr.inner_map_map] at hs
  refine (tsum_congr fun k ↦ ?_).trans hs.tsum_eq
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma exists_seq_ae_tendsto_of_tendsto_lp {P : Measure Ω}
    {u : ℕ → Lp ℝ 2 P} {U : Lp ℝ 2 P} (hu : Tendsto u atTop (𝓝 U)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (u (ψ n) : Ω → ℝ) ω) atTop (𝓝 ((U : Ω → ℝ) ω)) := by
  have hstep : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, ‖u m - U‖ < (1 / 2 : ℝ) ^ n := fun n ↦ by
    simpa only [dist_eq_norm] using Metric.tendsto_atTop.mp hu ((1 / 2 : ℝ) ^ n) (by positivity)
  choose N hN using hstep
  let ψ : ℕ → ℕ := Nat.rec (N 0) fun n prev ↦ max (prev + 1) (N (n + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp only [ψ]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hψ_bound (n : ℕ) : ‖u (ψ n) - U‖ < (1 / 2 : ℝ) ^ n := by
    cases n with
    | zero => exact hN 0 (N 0) le_rfl
    | succ n => exact hN (n + 1) (ψ (n + 1)) (le_max_right _ _)
  have hmeas (n : ℕ) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (((u (ψ n) - U : Lp ℝ 2 P) : Ω → ℝ) ω ^ 2)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((Lp.memLp (u (ψ n) - U)).aemeasurable.pow_const 2)
  have hsum_geom : Summable fun n : ℕ ↦ ((1 / 4 : ℝ)) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hlt_top : ∫⁻ ω, ∑' n : ℕ,
      ENNReal.ofReal (((u (ψ n) - U : Lp ℝ 2 P) : Ω → ℝ) ω ^ 2) ∂P < ∞ := by
    rw [lintegral_tsum hmeas]
    have hterm (n : ℕ) :
        ∫⁻ ω, ENNReal.ofReal (((u (ψ n) - U : Lp ℝ 2 P) : Ω → ℝ) ω ^ 2) ∂P ≤
          ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
      have hint_mem : Integrable (fun ω ↦ ((u (ψ n) - U : Lp ℝ 2 P) : Ω → ℝ) ω ^ 2) P := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp (u (ψ n) - U)).integrable_norm_pow (by norm_num)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_mem (.of_forall fun _ ↦ sq_nonneg _),
        ← lp_norm_sq_eq_integral_sq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : ‖u (ψ n) - U‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hψ_bound n).le 2
      have hq : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      linarith
    calc ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (((u (ψ n) - U : Lp ℝ 2 P) : Ω → ℝ) ω ^ 2) ∂P
        ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' n : ℕ, (1 / 4 : ℝ) ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_geom).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  refine ⟨ψ, hψ_mono, ?_⟩
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlt_top.ne,
    ae_all_iff.mpr fun n : ℕ ↦ Lp.coeFn_sub (u (ψ n)) U] with ω hω hsub
  have hsumm : Summable fun n : ℕ ↦ (((u (ψ n) - U : Lp ℝ 2 P) : Ω → ℝ) ω) ^ 2 := by
    refine summable_of_sum_le
      (c := (∑' n : ℕ, ENNReal.ofReal (((u (ψ n) - U : Lp ℝ 2 P) : Ω → ℝ) ω ^ 2)).toReal)
      (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, ENNReal.ofReal_toReal hω.ne]
    exact sum_le_tsum s
  have hzero : Tendsto (fun n : ℕ ↦ ((u (ψ n) : Ω → ℝ) ω - (U : Ω → ℝ) ω) ^ 2) atTop (𝓝 0) := by
    have h0 := hsumm.tendsto_atTop_zero
    refine h0.congr fun n ↦ ?_
    rw [hsub n, Pi.sub_apply]
  have habs0 : Tendsto (fun n : ℕ ↦ |(u (ψ n) : Ω → ℝ) ω - (U : Ω → ℝ) ω|) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs] using hzero.sqrt
  exact tendsto_sub_nhds_zero_iff.mp
    ((tendsto_zero_iff_abs_tendsto_zero (f := fun n ↦ (u (ψ n) : Ω → ℝ) ω - (U : Ω → ℝ) ω)).mpr
      habs0)

namespace IsCylindricalFractionalBrownian

variable {H : ℝ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **$L^2(P)$ almost-sure square summability**: for any countable orthonormal Hilbert basis `e`,
any `f : E`, and any time `t : ℝ≥0`, the squared basis coordinates `(e.repr f k * W k t ω) ^ 2`
are summable for `P`-almost every `ω`. -/
theorem summable_sq_mul_eval [Countable κ] (hW : IsCylindricalFractionalBrownian H W P)
    (e : HilbertBasis κ ℝ E) (f : E) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Summable fun k : κ ↦ (e.repr f k * W k t ω) ^ 2 := by
  cases isEmpty_or_nonempty κ with
  | inl _ => exact ae_of_all _ fun _ ↦ Summable.of_finite
  | inr _ =>
    have := hW.isProbabilityMeasure
    have hc_nn : 0 ≤ fbmCov H t t := fbmCov_self_nonneg hW t
    have hmeas : ∀ k : κ,
        AEMeasurable (fun ω ↦ ENNReal.ofReal ((e.repr f k * W k t ω) ^ 2)) P := fun k ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((hW.isFractionalBrownianMotion k).aemeasurable t).const_mul (e.repr f k) |>.pow_const 2)
    have hint_k (k : κ) :
        ∫⁻ ω, ENNReal.ofReal ((e.repr f k * W k t ω) ^ 2) ∂P =
          ENNReal.ofReal ((e.repr f k) ^ 2 * fbmCov H t t) := by
      have hint_eq : ∫ ω, (e.repr f k * W k t ω) ^ 2 ∂P = (e.repr f k) ^ 2 * fbmCov H t t := by
        simp_rw [mul_pow]; rw [integral_const_mul, integral_coord_eval_sq hW k t]
      have hint_mem : Integrable (fun ω ↦ (e.repr f k * W k t ω) ^ 2) P := by
        have hmem := (((hW.isFractionalBrownianMotion k).isGaussianProcess.hasGaussianLaw_eval
          t).memLp_two.const_mul (e.repr f k)).integrable_norm_pow (by norm_num)
        simpa only [Real.norm_eq_abs, sq_abs] using hmem
      rw [← ofReal_integral_eq_lintegral_ofReal hint_mem (.of_forall fun _ ↦ sq_nonneg _), hint_eq]
    have hlt_top : ∫⁻ ω, ∑' k : κ, ENNReal.ofReal ((e.repr f k * W k t ω) ^ 2) ∂P < ∞ := by
      rw [lintegral_tsum hmeas]
      simp_rw [hint_k]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (sq_nonneg _) hc_nn)
        ((summable_repr_sq e f).mul_right (fbmCov H t t))]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlt_top.ne] with ω hω
    refine summable_of_sum_le
      (c := (∑' k : κ, ENNReal.ofReal ((e.repr f k * W k t ω) ^ 2)).toReal)
      (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, ENNReal.ofReal_toReal hω.ne]
    exact sum_le_tsum s

/-- **Almost-sure absolute summability for $\ell^1(\kappa)$ coefficient vectors**: when `κ` is
countable and `Summable (e.repr f)`, the series `k ↦ e.repr f k * W k t ω` is unconditionally
summable for `P`-almost every `ω`. -/
theorem summable_mul_eval [Countable κ] (hW : IsCylindricalFractionalBrownian H W P)
    (e : HilbertBasis κ ℝ E) {f : E} (hf : Summable (e.repr f)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Summable fun k : κ ↦ e.repr f k * W k t ω := by
  cases isEmpty_or_nonempty κ with
  | inl _ => exact ae_of_all _ fun _ ↦ Summable.of_finite
  | inr _ =>
    have := hW.isProbabilityMeasure
    have hmeas : ∀ k : κ,
        AEMeasurable (fun ω ↦ ENNReal.ofReal |e.repr f k * W k t ω|) P := fun k ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((hW.isFractionalBrownianMotion k).aemeasurable t).const_mul (e.repr f k)).norm
    have hbound_k (k : κ) :
        ∫⁻ ω, ENNReal.ofReal |e.repr f k * W k t ω| ∂P ≤
          ENNReal.ofReal (|e.repr f k| * √(fbmCov H t t)) := by
      have hk_int : Integrable (W k t) P := (hW.isFractionalBrownianMotion k).integrable_eval t
      have hk_mem2 : MemLp (W k t) 2 P :=
        ((hW.isFractionalBrownianMotion k).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
      have h_int_abs : ∫ ω, |W k t ω| ∂P ≤ √(fbmCov H t t) := by
        rw [← integral_coord_eval_sq hW k t]
        exact integral_abs_le_sqrt_integral_sq hk_mem2
      rw [← ofReal_integral_eq_lintegral_ofReal (hk_int.norm.const_mul |e.repr f k| |>.congr
        (.of_forall fun ω ↦ by simp [abs_mul])) (.of_forall fun _ ↦ abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : ∫ ω, |e.repr f k * W k t ω| ∂P = |e.repr f k| * ∫ ω, |W k t ω| ∂P := by
        simp_rw [abs_mul]; exact integral_const_mul _ _
      rw [heq]
      exact mul_le_mul_of_nonneg_left h_int_abs (abs_nonneg _)
    have hlt_top : ∫⁻ ω, ∑' k : κ, ENNReal.ofReal |e.repr f k * W k t ω| ∂P < ∞ := by
      rw [lintegral_tsum hmeas]
      calc ∑' k : κ, ∫⁻ ω, ENNReal.ofReal |e.repr f k * W k t ω| ∂P
          ≤ ∑' k : κ, ENNReal.ofReal (|e.repr f k| * √(fbmCov H t t)) := tsum_le_tsum hbound_k
        _ = ENNReal.ofReal (∑' k : κ, |e.repr f k| * √(fbmCov H t t)) :=
            (ENNReal.ofReal_tsum_of_nonneg
              (fun _ ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
              (hf.norm.mul_right (√(fbmCov H t t)))).symm
        _ < ∞ := ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlt_top.ne] with ω hω
    refine Summable.of_norm (summable_of_sum_le
      (c := (∑' k : κ, ENNReal.ofReal |e.repr f k * W k t ω|).toReal)
      (fun _ ↦ norm_nonneg _) fun s ↦ ?_)
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _, ENNReal.ofReal_toReal hω.ne]
    simpa only [Real.norm_eq_abs] using sum_le_tsum s

private lemma partialSum_memLp (hW : IsCylindricalFractionalBrownian H W P)
    (e : HilbertBasis κ ℝ E) (f : E) (t : ℝ≥0) (s : Finset κ) :
    MemLp (fun ω ↦ ∑ k ∈ s, e.repr f k * W k t ω) 2 P :=
  memLp_finsetSum s fun k _ ↦
    ((hW.isFractionalBrownianMotion k).isGaussianProcess.hasGaussianLaw_eval t).memLp_two.const_mul
      (e.repr f k)

private lemma integral_partialSum_mul (hW : IsCylindricalFractionalBrownian H W P)
    (e : HilbertBasis κ ℝ E) (f g : E) (s t : ℝ≥0) (F : Finset κ) :
    ∫ ω, (∑ j ∈ F, e.repr f j * W j s ω) * (∑ k ∈ F, e.repr g k * W k t ω) ∂P =
      fbmCov H s t * ∑ k ∈ F, e.repr f k * e.repr g k := by
  classical
  have := hW.isProbabilityMeasure
  have hint_jk (j k : κ) :
      Integrable (fun ω ↦ (e.repr f j * W j s ω) * (e.repr g k * W k t ω)) P :=
    (((hW.isFractionalBrownianMotion j).isGaussianProcess.hasGaussianLaw_eval s).memLp_two.const_mul
      (e.repr f j)).integrable_mul
      (((hW.isFractionalBrownianMotion k).isGaussianProcess.hasGaussianLaw_eval
        t).memLp_two.const_mul (e.repr g k))
  have hterm (j k : κ) :
      ∫ ω, (e.repr f j * W j s ω) * (e.repr g k * W k t ω) ∂P =
        if j = k then fbmCov H s t * (e.repr f j * e.repr g j) else 0 := by
    have hmul : ∫ ω, (e.repr f j * W j s ω) * (e.repr g k * W k t ω) ∂P =
        (e.repr f j * e.repr g k) * ∫ ω, W j s ω * W k t ω ∂P := by
      have : (fun ω ↦ (e.repr f j * W j s ω) * (e.repr g k * W k t ω)) =
          fun ω ↦ (e.repr f j * e.repr g k) * (W j s ω * W k t ω) := funext fun _ ↦ by ring
      rw [this, integral_const_mul]
    have hcov_eq : ∫ ω, W j s ω * W k t ω ∂P = cov[W j s, W k t; P] := by
      rw [covariance_eq_sub
        ((hW.isFractionalBrownianMotion j).isGaussianProcess.hasGaussianLaw_eval s).memLp_two
        ((hW.isFractionalBrownianMotion k).isGaussianProcess.hasGaussianLaw_eval t).memLp_two,
        (hW.isFractionalBrownianMotion j).integral_eval s,
        (hW.isFractionalBrownianMotion k).integral_eval t]
      simp only [Pi.mul_apply]
      ring
    rw [hmul, hcov_eq]
    split_ifs with hjk
    · subst hjk; rw [(hW.isFractionalBrownianMotion j).covariance_eval s t]; ring
    · rw [hW.covariance_eval_of_ne hjk s t, mul_zero]
  have hprod : (fun ω ↦ (∑ j ∈ F, e.repr f j * W j s ω) * (∑ k ∈ F, e.repr g k * W k t ω)) =
      fun ω ↦ ∑ j ∈ F, ∑ k ∈ F, (e.repr f j * W j s ω) * (e.repr g k * W k t ω) := funext fun ω ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [hprod, integral_finsetSum F fun j _ ↦ integrable_finsetSum F fun k _ ↦ hint_jk j k,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum F fun k _ ↦ hint_jk j k]
  simp_rw [hterm]
  simp [hj]

private lemma exists_L2_limit_partialSum [Countable κ]
    (hW : IsCylindricalFractionalBrownian H W P) (e : HilbertBasis κ ℝ E)
    {f : E} (hf : Summable (e.repr f)) (t : ℝ≥0) :
    MemLp (cylindricalFbmEval e W f t) 2 P ∧
      Tendsto (fun F : Finset κ ↦
        ∫ ω, ((∑ k ∈ F, e.repr f k * W k t ω) - cylindricalFbmEval e W f t ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    have heq : cylindricalFbmEval e W f t = 0 := funext fun ω ↦ by simp [cylindricalFbmEval_apply]
    have hsum0 (F : Finset κ) (ω : Ω) : ∑ k ∈ F, e.repr f k * W k t ω = 0 :=
      Finset.sum_of_isEmpty _
    rw [heq]
    refine ⟨MemLp.zero, ?_⟩
    simp [hsum0]
  | inr _ =>
    have := hW.isProbabilityMeasure
    have hc_nn : 0 ≤ fbmCov H t t := fbmCov_self_nonneg hW t
    let g : κ → Ω → ℝ := fun k ω ↦ e.repr f k * W k t ω
    have hg_lp (k : κ) : MemLp (g k) 2 P :=
      ((hW.isFractionalBrownianMotion k).isGaussianProcess.hasGaussianLaw_eval
        t).memLp_two.const_mul (e.repr f k)
    let u : κ → Lp ℝ 2 P := fun k ↦ (hg_lp k).toLp (g k)
    have hu_sum_ae (F : Finset κ) :
        ((∑ k ∈ F, u k : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ k ∈ F, g k ω := by
      filter_upwards [Lp.coeFn_finsetSum F u,
        (ae_ball_iff F.countable_toSet).2 fun k _ ↦ (hg_lp k).coeFn_toLp] with ω hω1 hω2
      rw [hω1, Finset.sum_apply]; exact Finset.sum_congr rfl hω2
    have hu_norm_sq (F : Finset κ) :
        ‖∑ k ∈ F, u k‖ ^ 2 = fbmCov H t t * ∑ k ∈ F, (e.repr f k) ^ 2 := by
      have hconv : ∫ ω, ((∑ k ∈ F, u k : Lp ℝ 2 P) : Ω → ℝ) ω ^ 2 ∂P =
          ∫ ω, (∑ k ∈ F, g k ω) ^ 2 ∂P :=
        integral_congr_ae ((hu_sum_ae F).mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
      rw [lp_norm_sq_eq_integral_sq, hconv]
      simpa only [sq] using integral_partialSum_mul hW e f f t t F
    let C : ℝ := fbmCov H t t + 1
    have hC_pos : 0 < C := by positivity
    have hu_summable : Summable u := summable_iff_vanishing_norm.2 fun ε hε ↦ by
      obtain ⟨F₀, hF₀⟩ := summable_iff_vanishing_norm.1 (summable_repr_sq e f) (ε ^ 2 / C)
        (by positivity)
      refine ⟨F₀, fun F hdisj ↦ ?_⟩
      have hF_lt : ∑ k ∈ F, (e.repr f k) ^ 2 < ε ^ 2 / C := by
        simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using hF₀ F hdisj
      have hle : ‖∑ k ∈ F, u k‖ ^ 2 ≤ C * ∑ k ∈ F, (e.repr f k) ^ 2 := by
        rw [hu_norm_sq F]
        exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hlt : ‖∑ k ∈ F, u k‖ ^ 2 < ε ^ 2 :=
        hle.trans_lt ((mul_lt_mul_of_pos_left hF_lt hC_pos).trans_eq (mul_div_cancel₀ _ hC_pos.ne'))
      nlinarith [norm_nonneg (∑ k ∈ F, u k)]
    let U : Lp ℝ 2 P := ∑' k : κ, u k
    have hU_tendsto : Tendsto (fun F : Finset κ ↦ ∑ k ∈ F, u k) atTop (𝓝 U) := by
      have hu := hu_summable.hasSum
      rwa [HasSum, SummationFilter.unconditional_filter] at hu
    have hU_ae_eq : (U : Ω → ℝ) =ᵐ[P] cylindricalFbmEval e W f t := by
      obtain ⟨φ, hφ_top⟩ := exists_seq_tendsto (atTop : Filter (Finset κ))
      obtain ⟨ψ, hψ_mono, hψ_ae⟩ := exists_seq_ae_tendsto_of_tendsto_lp (hU_tendsto.comp hφ_top)
      filter_upwards [hψ_ae, ae_all_iff.mpr fun n : ℕ ↦ hu_sum_ae (φ (ψ n)),
        hW.summable_mul_eval e hf t] with ω hω_lim hω_sum hω_summable
      have h1 : Tendsto (fun n : ℕ ↦ ∑ k ∈ φ (ψ n), g k ω) atTop (𝓝 (U ω)) :=
        hω_lim.congr fun n ↦ hω_sum n
      have h2 : Tendsto (fun n : ℕ ↦ ∑ k ∈ φ (ψ n), g k ω) atTop
          (𝓝 (cylindricalFbmEval e W f t ω)) := by
        have hhas := hω_summable.hasSum
        rw [HasSum, SummationFilter.unconditional_filter] at hhas
        exact hhas.comp (hφ_top.comp hψ_mono.tendsto_atTop)
      exact tendsto_nhds_unique h1 h2
    refine ⟨(Lp.memLp U).ae_eq hU_ae_eq, ?_⟩
    have hcongr (F : Finset κ) :
        ∫ ω, ((∑ k ∈ F, e.repr f k * W k t ω) - cylindricalFbmEval e W f t ω) ^ 2 ∂P =
          ‖(∑ k ∈ F, u k) - U‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (∑ k ∈ F, u k) U, hu_sum_ae F, hU_ae_eq] with ω hsub hsum hU
      dsimp only [g] at hsum ⊢
      rw [hsub, Pi.sub_apply, hsum, hU]
    simp_rw [hcongr]
    have hdiff := hU_tendsto.sub (tendsto_const_nhds (x := U))
    rw [sub_self] at hdiff
    simpa using hdiff.norm.pow 2

/-- Second-order `MemLp` integrability of `cylindricalFbmEval e W f t` for `Summable (e.repr f)`. -/
theorem memLp_cylindricalFbmEval [Countable κ] (hW : IsCylindricalFractionalBrownian H W P)
    (e : HilbertBasis κ ℝ E) {f : E} (hf : Summable (e.repr f)) (t : ℝ≥0) :
    MemLp (cylindricalFbmEval e W f t) 2 P :=
  (exists_L2_limit_partialSum hW e hf t).1

/-- Bochner integrability of `cylindricalFbmEval e W f t` for `Summable (e.repr f)`. -/
theorem integrable_cylindricalFbmEval [Countable κ] (hW : IsCylindricalFractionalBrownian H W P)
    (e : HilbertBasis κ ℝ E) {f : E} (hf : Summable (e.repr f)) (t : ℝ≥0) :
    Integrable (cylindricalFbmEval e W f t) P := by
  have := hW.isProbabilityMeasure
  exact (hW.memLp_cylindricalFbmEval e hf t).integrable one_le_two

private lemma abs_integral_sub_sq_le {g₁ g₂ : Ω → ℝ} (hg₁ : MemLp g₁ 2 P) (hg₂ : MemLp g₂ 2 P)
    [IsProbabilityMeasure P] :
    |∫ ω, (g₁ ω - g₂ ω) ∂P| ^ 2 ≤ ∫ ω, (g₁ ω - g₂ ω) ^ 2 ∂P := by
  have habs : |∫ ω, (g₁ ω - g₂ ω) ∂P| ≤ √(∫ ω, (g₁ ω - g₂ ω) ^ 2 ∂P) :=
    abs_integral_le_integral_abs.trans (integral_abs_le_sqrt_integral_sq (hg₁.sub hg₂))
  calc |∫ ω, (g₁ ω - g₂ ω) ∂P| ^ 2
      ≤ (√(∫ ω, (g₁ ω - g₂ ω) ^ 2 ∂P)) ^ 2 :=
        sq_le_sq.2 (by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using habs)
    _ = ∫ ω, (g₁ ω - g₂ ω) ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Zero expectation**: for countable `κ` and `Summable (e.repr f)`,
`∫ ω, cylindricalFbmEval e W f t ω ∂P = 0`. -/
theorem integral_cylindricalFbmEval [Countable κ] (hW : IsCylindricalFractionalBrownian H W P)
    (e : HilbertBasis κ ℝ E) {f : E} (hf : Summable (e.repr f)) (t : ℝ≥0) :
    ∫ ω, cylindricalFbmEval e W f t ω ∂P = 0 := by
  cases isEmpty_or_nonempty κ with
  | inl _ => simp [cylindricalFbmEval_apply]
  | inr _ =>
    have := hW.isProbabilityMeasure
    obtain ⟨hmem, hlim⟩ := exists_L2_limit_partialSum hW e hf t
    refine tendsto_nhds_unique (f := fun _ : Finset κ ↦ ∫ ω, cylindricalFbmEval e W f t ω ∂P)
      (l := atTop) tendsto_const_nhds ?_
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2))] with F hF
    have hF_mem := partialSum_memLp hW e f t F
    have hF_int : ∫ ω, (∑ k ∈ F, e.repr f k * W k t ω) ∂P = 0 := by
      rw [integral_finsetSum F fun k _ ↦
        ((hW.isFractionalBrownianMotion k).integrable_eval t).const_mul (e.repr f k)]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [integral_const_mul, (hW.isFractionalBrownianMotion k).integral_eval t, mul_zero]
    rw [dist_eq_norm, Real.norm_eq_abs, ← hF_int,
      ← integral_sub (hmem.integrable one_le_two) (hF_mem.integrable one_le_two)]
    have hcs := abs_integral_sub_sq_le hmem hF_mem
    have hsym : ∫ ω, (cylindricalFbmEval e W f t ω - ∑ k ∈ F, e.repr f k * W k t ω) ^ 2 ∂P =
        ∫ ω, ((∑ k ∈ F, e.repr f k * W k t ω) - cylindricalFbmEval e W f t ω) ^ 2 ∂P :=
      integral_congr_ae (.of_forall fun _ ↦ by ring)
    rw [hsym] at hcs
    nlinarith [abs_nonneg (∫ ω, (cylindricalFbmEval e W f t ω -
      ∑ k ∈ F, e.repr f k * W k t ω) ∂P)]

private lemma abs_integral_mul_le_sqrt_mul {g₁ g₂ : Ω → ℝ} (hg₁ : MemLp g₁ 2 P)
    (hg₂ : MemLp g₂ 2 P) :
    |∫ ω, g₁ ω * g₂ ω ∂P| ≤ √(∫ ω, g₁ ω ^ 2 ∂P) * √(∫ ω, g₂ ω ^ 2 ∂P) := by
  have hinner : inner ℝ (hg₁.toLp g₁) (hg₂.toLp g₂) = ∫ ω, g₁ ω * g₂ ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg₁.coeFn_toLp, hg₂.coeFn_toLp] with ω hω₁ hω₂
    rw [hω₁, hω₂, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← hinner, ← memLp_l2_norm_eq_sqrt hg₁, ← memLp_l2_norm_eq_sqrt hg₂]
  exact abs_real_inner_le_norm _ _

/-- **Covariance identity**: for countable `κ` and `Summable (e.repr f)`, `Summable (e.repr g)`,
`cov[cylindricalFbmEval e W f s, cylindricalFbmEval e W g t; P] = fbmCov H s t * inner ℝ f g`. -/
theorem covariance_cylindricalFbmEval [Countable κ] (hW : IsCylindricalFractionalBrownian H W P)
    (e : HilbertBasis κ ℝ E) {f g : E} (hf : Summable (e.repr f)) (hg : Summable (e.repr g))
    (s t : ℝ≥0) :
    cov[cylindricalFbmEval e W f s, cylindricalFbmEval e W g t; P] =
      fbmCov H s t * inner ℝ f g := by
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    have hf0 : f = 0 := e.repr.injective (by ext k; exact IsEmpty.elim ‹IsEmpty κ› k)
    have h0 : cylindricalFbmEval e W 0 s = 0 := funext fun ω ↦ cylindricalFbmEval_zero e W s ω
    rw [hf0, h0, covariance_zero_left, inner_zero_left, mul_zero]
  | inr _ =>
    have := hW.isProbabilityMeasure
    obtain ⟨hf_mem, hf_lim⟩ := exists_L2_limit_partialSum hW e hf s
    obtain ⟨hg_mem, hg_lim⟩ := exists_L2_limit_partialSum hW e hg t
    have hcov_eq : cov[cylindricalFbmEval e W f s, cylindricalFbmEval e W g t; P] =
        ∫ ω, cylindricalFbmEval e W f s ω * cylindricalFbmEval e W g t ω ∂P := by
      rw [covariance_eq_sub hf_mem hg_mem, hW.integral_cylindricalFbmEval e hf s,
        hW.integral_cylindricalFbmEval e hg t]
      simp only [Pi.mul_apply]; ring
    rw [hcov_eq]
    have hlim_rhs : Tendsto (fun F : Finset κ ↦ fbmCov H s t * ∑ k ∈ F, e.repr f k * e.repr g k)
        atTop (𝓝 (fbmCov H s t * inner ℝ f g)) := by
      have hhas := (lp.hasSum_inner (𝕜 := ℝ) (e.repr f) (e.repr g)).congr_fun fun k ↦ by
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [e.repr.inner_map_map, HasSum, SummationFilter.unconditional_filter] at hhas
      exact tendsto_const_nhds.mul hhas
    refine tendsto_nhds_unique (f := fun _ : Finset κ ↦
        ∫ ω, cylindricalFbmEval e W f s ω * cylindricalFbmEval e W g t ω ∂P) (l := atTop)
      tendsto_const_nhds ?_
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    let Mf : ℝ := √(∫ ω, cylindricalFbmEval e W f s ω ^ 2 ∂P) + 1
    let Mg : ℝ := √(∫ ω, cylindricalFbmEval e W g t ω ^ 2 ∂P) + 1
    have hMf : 0 < Mf := by positivity
    have hMg : 0 < Mg := by positivity
    let δ : ℝ := min 1 ((ε / (2 * (Mf + Mg))) ^ 2)
    have hδ : 0 < δ := by positivity
    filter_upwards [hf_lim.eventually (gt_mem_nhds hδ), hg_lim.eventually (gt_mem_nhds hδ),
      hlim_rhs.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with F hFf hFg hFrhs
    let cf : κ → ℝ := fun k ↦ e.repr f k
    let cg : κ → ℝ := fun k ↦ e.repr g k
    let Sf : Ω → ℝ := fun ω ↦ ∑ k ∈ F, cf k * W k s ω
    let Sg : Ω → ℝ := fun ω ↦ ∑ k ∈ F, cg k * W k t ω
    have hSf_mem : MemLp Sf 2 P := partialSum_memLp hW e f s F
    have hSg_mem : MemLp Sg 2 P := partialSum_memLp hW e g t F
    have hdiff_id : ∫ ω, cylindricalFbmEval e W f s ω * cylindricalFbmEval e W g t ω ∂P -
        fbmCov H s t * ∑ k ∈ F, cf k * cg k =
        (∫ ω, (cylindricalFbmEval e W f s ω - Sf ω) * cylindricalFbmEval e W g t ω ∂P +
          ∫ ω, Sf ω * (cylindricalFbmEval e W g t ω - Sg ω) ∂P) +
        (∫ ω, Sf ω * Sg ω ∂P - fbmCov H s t * ∑ k ∈ F, cf k * cg k) := by
      have hint1 := (hf_mem.sub hSf_mem).integrable_mul hg_mem
      have hint2 := hSf_mem.integrable_mul (hg_mem.sub hSg_mem)
      have hint3 := hSf_mem.integrable_mul hSg_mem
      have hi_eq : ∫ ω, cylindricalFbmEval e W f s ω * cylindricalFbmEval e W g t ω ∂P =
          ∫ ω, (((cylindricalFbmEval e W f s - Sf) * cylindricalFbmEval e W g t +
            Sf * (cylindricalFbmEval e W g t - Sg)) + Sf * Sg) ω ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by
          simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; ring)
      have hi1 := integral_add (hint1.add hint2) hint3
      have hi2 := integral_add hint1 hint2
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at hi_eq hi1 hi2
      linarith
    have hdf_sq : ∫ ω, (cylindricalFbmEval e W f s ω - Sf ω) ^ 2 ∂P < δ := by
      have : (fun ω ↦ (cylindricalFbmEval e W f s ω - Sf ω) ^ 2) =
          fun ω ↦ (Sf ω - cylindricalFbmEval e W f s ω) ^ 2 := funext fun _ ↦ by ring
      rwa [this]
    have hdg_sq : ∫ ω, (cylindricalFbmEval e W g t ω - Sg ω) ^ 2 ∂P < δ := by
      have : (fun ω ↦ (cylindricalFbmEval e W g t ω - Sg ω) ^ 2) =
          fun ω ↦ (Sg ω - cylindricalFbmEval e W g t ω) ^ 2 := funext fun _ ↦ by ring
      rwa [this]
    have hSf_sq_le : √(∫ ω, Sf ω ^ 2 ∂P) ≤ Mf := by
      let uS : Lp ℝ 2 P := hSf_mem.toLp Sf
      let uf : Lp ℝ 2 P := hf_mem.toLp (cylindricalFbmEval e W f s)
      have htri : ‖uS‖ ≤ ‖uS - uf‖ + ‖uf‖ := by
        simpa only [sub_add_cancel] using norm_add_le (uS - uf) uf
      have h3_sq : ‖uS - uf‖ ^ 2 < 1 := by
        rw [lp_norm_sq_eq_integral_sq]
        have hcongr3 : ∫ ω, ((uS - uf) ω) ^ 2 ∂P =
            ∫ ω, (Sf ω - cylindricalFbmEval e W f s ω) ^ 2 ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub uS uf, hSf_mem.coeFn_toLp, hf_mem.coeFn_toLp] with ω hs ha hb
          rw [hs, Pi.sub_apply, ha, hb]
        rw [hcongr3]; exact hFf.trans_le (min_le_left _ _)
      have h3 : ‖uS - uf‖ ≤ 1 := by nlinarith [norm_nonneg (uS - uf)]
      rw [memLp_l2_norm_eq_sqrt hSf_mem, memLp_l2_norm_eq_sqrt hf_mem] at htri
      dsimp only [Mf]; linarith
    have hsqrt_le : ∀ x : ℝ, 0 ≤ x → x < δ → √x ≤ ε / (2 * (Mf + Mg)) := fun x hx0 hxδ ↦ by
      have hsq : √x ^ 2 ≤ (ε / (2 * (Mf + Mg))) ^ 2 := by
        rw [Real.sq_sqrt hx0]; exact (hxδ.trans_le (min_le_right _ _)).le
      nlinarith [Real.sqrt_nonneg x, show 0 ≤ ε / (2 * (Mf + Mg)) by positivity]
    have hterm1 : |∫ ω, (cylindricalFbmEval e W f s ω - Sf ω) *
        cylindricalFbmEval e W g t ω ∂P| ≤ (ε / (2 * (Mf + Mg))) * Mg :=
      (abs_integral_mul_le_sqrt_mul (hf_mem.sub hSf_mem) hg_mem).trans
        (mul_le_mul (hsqrt_le _ (integral_nonneg fun _ ↦ sq_nonneg _) hdf_sq)
          (by dsimp only [Mg]; linarith) (Real.sqrt_nonneg _) (by positivity))
    have hterm2 : |∫ ω, Sf ω * (cylindricalFbmEval e W g t ω - Sg ω) ∂P| ≤
        Mf * (ε / (2 * (Mf + Mg))) :=
      (abs_integral_mul_le_sqrt_mul hSf_mem (hg_mem.sub hSg_mem)).trans
        (mul_le_mul hSf_sq_le (hsqrt_le _ (integral_nonneg fun _ ↦ sq_nonneg _) hdg_sq)
          (Real.sqrt_nonneg _) hMf.le)
    have hsum_terms : (ε / (2 * (Mf + Mg))) * Mg + Mf * (ε / (2 * (Mf + Mg))) = ε / 2 := by
      have hne : Mf + Mg ≠ 0 := by linarith
      field_simp [hne]; ring
    have htri_all : |∫ ω, cylindricalFbmEval e W f s ω * cylindricalFbmEval e W g t ω ∂P -
        fbmCov H s t * inner ℝ f g| ≤
        (|∫ ω, (cylindricalFbmEval e W f s ω - Sf ω) * cylindricalFbmEval e W g t ω ∂P| +
          |∫ ω, Sf ω * (cylindricalFbmEval e W g t ω - Sg ω) ∂P|) +
        |fbmCov H s t * ∑ k ∈ F, cf k * cg k - fbmCov H s t * inner ℝ f g| := by
      have heq2 : ∫ ω, cylindricalFbmEval e W f s ω * cylindricalFbmEval e W g t ω ∂P -
          fbmCov H s t * inner ℝ f g =
          (∫ ω, (cylindricalFbmEval e W f s ω - Sf ω) * cylindricalFbmEval e W g t ω ∂P +
            ∫ ω, Sf ω * (cylindricalFbmEval e W g t ω - Sg ω) ∂P) +
          (fbmCov H s t * ∑ k ∈ F, cf k * cg k - fbmCov H s t * inner ℝ f g) := by
        have hip : ∫ ω, Sf ω * Sg ω ∂P = fbmCov H s t * ∑ k ∈ F, cf k * cg k :=
          integral_partialSum_mul hW e f g s t F
        linarith
      rw [heq2]; exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    rw [Real.dist_eq] at hFrhs ⊢
    change |fbmCov H s t * ∑ k ∈ F, cf k * cg k - fbmCov H s t * inner ℝ f g| < ε / 2 at hFrhs
    linarith

/-- Variance of `cylindricalFbmEval e W f t` for `H ≠ 0` and `Summable (e.repr f)`:
`Var[cylindricalFbmEval e W f t; P] = (t : ℝ) ^ (2 * H) * ‖f‖ ^ 2`. -/
theorem variance_cylindricalFbmEval [Countable κ] (hW : IsCylindricalFractionalBrownian H W P)
    (e : HilbertBasis κ ℝ E) {f : E} (hf : Summable (e.repr f)) (hH : H ≠ 0) (t : ℝ≥0) :
    Var[cylindricalFbmEval e W f t; P] = (t : ℝ) ^ (2 * H) * ‖f‖ ^ 2 := by
  rw [← covariance_self (hW.memLp_cylindricalFbmEval e hf t).aemeasurable,
    hW.covariance_cylindricalFbmEval e hf hf t t, fbmCov_self hH, real_inner_self_eq_norm_sq]

private lemma isGaussianProcess_uncurry (hW : IsCylindricalFractionalBrownian H W P) :
    IsGaussianProcess (fun (p : κ × ℝ≥0) ω ↦ W p.1 p.2 ω) P where
  hasGaussianLaw J := by
    have := hW.isProbabilityMeasure
    classical
    let K : Finset κ := J.image Prod.fst
    let T : Finset ℝ≥0 := J.image Prod.snd
    have hcomp : ∀ k : K, HasGaussianLaw (fun ω (t : T) ↦ W k.1 t.1 ω) P :=
      fun k ↦ (hW.isFractionalBrownianMotion k.1).isGaussianProcess.hasGaussianLaw T
    have hindK : iIndepFun (fun (k : K) ω (t : T) ↦ W k.1 t.1 ω) P :=
      (hW.iIndepFun.precomp Subtype.val_injective).comp
        (fun _ g (t : T) ↦ g t.1) (fun _ ↦ by fun_prop)
    let L : ((k : K) → T → ℝ) →L[ℝ] (J → ℝ) :=
      { toFun f p := f ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩
          ⟨p.1.2, Finset.mem_image_of_mem _ p.2⟩
        map_add' _ _ := by ext; simp
        map_smul' _ _ := by ext; simp }
    exact (hindK.hasGaussianLaw hcomp).map L

private lemma norm_cexp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖exp ((a : ℂ) * I) - exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  rw [show exp ((a : ℂ) * I) - exp ((b : ℂ) * I) =
      exp ((b : ℂ) * I) * (exp (((a - b : ℝ) : ℂ) * I) - 1) by
    rw [mul_sub, mul_one, ← Complex.exp_add, ← add_mul, ← ofReal_add, add_sub_cancel],
    norm_mul, norm_exp_ofReal_mul_I, one_mul]
  let x : ℝ := a - b
  have hsq : ‖exp ((x : ℂ) * I) - 1‖ ^ 2 = 4 * Real.sin (x / 2) ^ 2 := by
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, add_re, cos_ofReal_re, mul_re, sin_ofReal_re, I_re, mul_zero,
      sin_ofReal_im, I_im, mul_one, sub_zero, add_zero, one_re, sub_im, add_im,
      cos_ofReal_im, mul_im, zero_add, one_im]
    have hcos := Real.cos_two_mul (x / 2)
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    ring_nf at hcos hsc ⊢; nlinarith [Real.sin_sq_add_cos_sq x]
  have h1 : |Real.sin (x / 2)| ^ 2 ≤ |x / 2| ^ 2 := sq_le_sq.2 (by simpa using Real.abs_sin_le_abs)
  have h2 : 4 * |x / 2| ^ 2 = |x| ^ 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [← sq_abs (Real.sin (x / 2))] at hsq
  nlinarith [norm_nonneg (exp ((x : ℂ) * I) - 1), abs_nonneg x]

private lemma tendsto_variance_of_L2 [IsProbabilityMeasure P] {ι : Type*} {l : Filter ι}
    {ZS : ι → Ω → ℝ} {Z : Ω → ℝ} (hZS_mem : ∀ i, MemLp (ZS i) 2 P)
    (hZ_mem : MemLp Z 2 P) (hZS_mean : ∀ i, ∫ ω, ZS i ω ∂P = 0) (hZ_mean : ∫ ω, Z ω ∂P = 0)
    (hL2 : Tendsto (fun i ↦ ∫ ω, (ZS i ω - Z ω) ^ 2 ∂P) l (𝓝 0)) :
    Tendsto (fun i ↦ Var[ZS i; P]) l (𝓝 Var[Z; P]) := by
  have hsq_lim : Tendsto (fun i ↦ ∫ ω, ZS i ω ^ 2 ∂P) l (𝓝 (∫ ω, Z ω ^ 2 ∂P)) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    let MZ : ℝ := √(∫ ω, Z ω ^ 2 ∂P) + 1
    have hMZ : 0 < MZ := by positivity
    let δ : ℝ := min 1 ((ε / (4 * MZ)) ^ 2)
    filter_upwards [hL2.eventually (gt_mem_nhds (by positivity : 0 < δ))] with i hi
    have hnorm_diff : ‖((hZS_mem i).toLp (ZS i) : Lp ℝ 2 P) -
        (hZ_mem.toLp Z : Lp ℝ 2 P)‖ < √δ := by
      have hsq : ‖((hZS_mem i).toLp (ZS i) : Lp ℝ 2 P) -
          (hZ_mem.toLp Z : Lp ℝ 2 P)‖ ^ 2 < δ := by
        rw [lp_norm_sq_eq_integral_sq]
        have hc : ∫ ω, (((hZS_mem i).toLp (ZS i) : Lp ℝ 2 P) -
            (hZ_mem.toLp Z : Lp ℝ 2 P)) ω ^ 2 ∂P = ∫ ω, (ZS i ω - Z ω) ^ 2 ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub ((hZS_mem i).toLp (ZS i)) (hZ_mem.toLp Z),
            (hZS_mem i).coeFn_toLp, hZ_mem.coeFn_toLp] with ω hs ha hb
          rw [hs, Pi.sub_apply, ha, hb]
        rwa [hc]
      nlinarith [norm_nonneg (((hZS_mem i).toLp (ZS i) : Lp ℝ 2 P) -
        (hZ_mem.toLp Z : Lp ℝ 2 P)), Real.sqrt_nonneg δ, Real.sq_sqrt (by positivity : 0 ≤ δ)]
    have habs_diff : |√(∫ ω, ZS i ω ^ 2 ∂P) - √(∫ ω, Z ω ^ 2 ∂P)| < √δ := by
      rw [← memLp_l2_norm_eq_sqrt (hZS_mem i), ← memLp_l2_norm_eq_sqrt hZ_mem]
      exact (abs_norm_sub_norm_le _ _).trans_lt hnorm_diff
    have hsqrt_le : √δ ≤ ε / (4 * MZ) := by
      have hsq : √δ ^ 2 ≤ (ε / (4 * MZ)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; exact min_le_right _ _
      nlinarith [Real.sqrt_nonneg δ, show 0 ≤ ε / (4 * MZ) by positivity]
    have hsqrt_le1 : √δ ≤ 1 := by
      have hsq : √δ ^ 2 ≤ 1 ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; exact (min_le_left _ _).trans (by norm_num)
      nlinarith [Real.sqrt_nonneg δ]
    have hsum_le : √(∫ ω, ZS i ω ^ 2 ∂P) + √(∫ ω, Z ω ^ 2 ∂P) ≤ 3 * MZ := by
      have := (abs_lt.mp habs_diff).2
      dsimp only [MZ] at *; linarith [Real.sqrt_nonneg (∫ ω, Z ω ^ 2 ∂P)]
    have hdiff_sq : ∫ ω, ZS i ω ^ 2 ∂P - ∫ ω, Z ω ^ 2 ∂P =
        (√(∫ ω, ZS i ω ^ 2 ∂P) - √(∫ ω, Z ω ^ 2 ∂P)) *
        (√(∫ ω, ZS i ω ^ 2 ∂P) + √(∫ ω, Z ω ^ 2 ∂P)) := by
      calc ∫ ω, ZS i ω ^ 2 ∂P - ∫ ω, Z ω ^ 2 ∂P
          = √(∫ ω, ZS i ω ^ 2 ∂P) ^ 2 - √(∫ ω, Z ω ^ 2 ∂P) ^ 2 := by
            rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
              Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        _ = (√(∫ ω, ZS i ω ^ 2 ∂P) - √(∫ ω, Z ω ^ 2 ∂P)) *
              (√(∫ ω, ZS i ω ^ 2 ∂P) + √(∫ ω, Z ω ^ 2 ∂P)) := by ring
    rw [dist_eq_norm, Real.norm_eq_abs, hdiff_sq, abs_mul,
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    calc |√(∫ ω, ZS i ω ^ 2 ∂P) - √(∫ ω, Z ω ^ 2 ∂P)| *
          (√(∫ ω, ZS i ω ^ 2 ∂P) + √(∫ ω, Z ω ^ 2 ∂P))
        ≤ √δ * (√(∫ ω, ZS i ω ^ 2 ∂P) + √(∫ ω, Z ω ^ 2 ∂P)) :=
          mul_le_mul_of_nonneg_right habs_diff.le
            (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ ≤ √δ * (3 * MZ) := mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)
      _ ≤ (ε / (4 * MZ)) * (3 * MZ) := mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
      _ < ε := by
        have h34 : (ε / (4 * MZ)) * (3 * MZ) = (3 / 4) * ε := by
          field_simp [show MZ ≠ 0 by linarith]
        linarith
  have hvar_i (i : ι) : Var[ZS i; P] = ∫ ω, ZS i ω ^ 2 ∂P := by
    have h := variance_eq_sub (hZS_mem i); simp only [Pi.pow_apply] at h; rw [h, hZS_mean i]; ring
  have hvar_Z : Var[Z; P] = ∫ ω, Z ω ^ 2 ∂P := by
    have h := variance_eq_sub hZ_mem; simp only [Pi.pow_apply] at h; rw [h, hZ_mean]; ring
  simp_rw [hvar_i, hvar_Z]; exact hsq_lim

/-- **Gaussian process property**: for countable `κ` and `Summable (e.repr f)`, the evaluated
process `cylindricalFbmEval e W f` is a Gaussian stochastic process under `P`. -/
theorem isGaussianProcess_cylindricalFbmEval [Countable κ]
    (hW : IsCylindricalFractionalBrownian H W P) (e : HilbertBasis κ ℝ E) {f : E}
    (hf : Summable (e.repr f)) :
    IsGaussianProcess (cylindricalFbmEval e W f) P where
  hasGaussianLaw I := by
    have := hW.isProbabilityMeasure
    classical
    let Y : Ω → (I → ℝ) := fun ω t ↦ cylindricalFbmEval e W f t.1 ω
    have hY_meas : AEMeasurable Y P :=
      aemeasurable_pi_iff.mpr fun t ↦ (hW.memLp_cylindricalFbmEval e hf t.1).aemeasurable
    refine ⟨hY_meas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let Z : Ω → ℝ := fun ω ↦ L (Y ω)
    have hZ_mem : MemLp Z 2 P :=
      L.comp_memLp' (memLp_pi_iff.mpr fun t ↦ hW.memLp_cylindricalFbmEval e hf t.1)
    refine ⟨0, (Var[Z; P]).toNNReal, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
    change charFun ((P.map Y).map L) u = charFun (gaussianReal 0 (Var[Z; P]).toNNReal) u
    rw [AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hY_meas]
    let YS (F : Finset κ) (ω : Ω) (t : I) : ℝ := ∑ k ∈ F, e.repr f k * W k t.1 ω
    let ZS (F : Finset κ) (ω : Ω) : ℝ := L (YS F ω)
    have hZS_gauss (F : Finset κ) : HasGaussianLaw (ZS F) P := by
      let J : Finset (κ × ℝ≥0) := F ×ˢ I
      let M0 : (J → ℝ) →L[ℝ] (I → ℝ) :=
        { toFun x (t : I) := ∑ k ∈ F.attach,
            e.repr f k.1 * x ⟨(k.1, t.1), Finset.mk_mem_product k.2 t.2⟩
          map_add' x y := by
            ext t; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          map_smul' c x := by
            ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      let M : (J → ℝ) →L[ℝ] ℝ := L.comp M0
      exact ((hW.isGaussianProcess_uncurry.hasGaussianLaw J).map M).congr
        (.of_forall fun ω ↦ by
          dsimp only [ZS, YS, M, M0, ContinuousLinearMap.comp_apply, LinearMap.coe_mk,
            AddHom.coe_mk]
          exact congrArg L (funext fun t ↦ Finset.sum_attach F fun k ↦ e.repr f k * W k t.1 ω))
    have hZS_mem (F : Finset κ) : MemLp (ZS F) 2 P := (hZS_gauss F).memLp_two
    have hZS_mean (F : Finset κ) : ∫ ω, ZS F ω ∂P = 0 := by
      have hYS_int : Integrable (YS F) P :=
        integrable_pi_iff.mpr fun t ↦ (partialSum_memLp hW e f t.1 F).integrable one_le_two
      rw [show (∫ ω, ZS F ω ∂P) = L (∫ ω, YS F ω ∂P) from L.integral_comp_comm hYS_int]
      have h0 : ∫ ω, YS F ω ∂P = 0 := by
        ext t
        rw [eval_integral (fun s ↦ (partialSum_memLp hW e f s.1 F).integrable one_le_two) t,
          Pi.zero_apply, integral_finsetSum F fun k _ ↦
            ((hW.isFractionalBrownianMotion k).integrable_eval t.1).const_mul (e.repr f k)]
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [integral_const_mul, (hW.isFractionalBrownianMotion k).integral_eval t.1, mul_zero]
      rw [h0, map_zero]
    have hZS_L2 : Tendsto (fun F : Finset κ ↦ ∫ ω, (ZS F ω - Z ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have hL_bound (F : Finset κ) (ω : Ω) : (ZS F ω - Z ω) ^ 2 ≤
          ‖L‖ ^ 2 * ∑ t : I, ((∑ k ∈ F, e.repr f k * W k t.1 ω) -
            cylindricalFbmEval e W f t.1 ω) ^ 2 := by
        have hsub_L : ZS F ω - Z ω = L (YS F ω - Y ω) := (map_sub L (YS F ω) (Y ω)).symm
        have hnorm_pi : ‖YS F ω - Y ω‖ ^ 2 ≤
            ∑ t : I, ((∑ k ∈ F, e.repr f k * W k t.1 ω) -
              cylindricalFbmEval e W f t.1 ω) ^ 2 := by
          rw [Pi.norm_def]
          let M : ℝ≥0 := Finset.univ.sup fun t : I ↦ ‖(YS F ω - Y ω) t‖₊
          have hsup_le : M ≤
              (√(∑ t : I, ((∑ k ∈ F, e.repr f k * W k t.1 ω) -
                cylindricalFbmEval e W f t.1 ω) ^ 2)).toNNReal := by
            refine Finset.sup_le fun t _ ↦ ?_
            rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
            refine Real.le_sqrt_of_sq_le ?_
            have hterm : ‖(YS F ω - Y ω) t‖ ^ 2 =
                ((∑ k ∈ F, e.repr f k * W k t.1 ω) -
                  cylindricalFbmEval e W f t.1 ω) ^ 2 := by
              simp [YS, Y, Real.norm_eq_abs, sq_abs]
            rw [hterm]
            exact Finset.single_le_sum (f := fun u : I ↦
              ((∑ k ∈ F, e.repr f k * W k u.1 ω) - cylindricalFbmEval e W f u.1 ω) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ t)
          have hcoe := NNReal.coe_le_coe.mpr hsup_le
          rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hcoe
          calc (M : ℝ) ^ 2
              ≤ (√(∑ t : I, ((∑ k ∈ F, e.repr f k * W k t.1 ω) -
                  cylindricalFbmEval e W f t.1 ω) ^ 2)) ^ 2 :=
                pow_le_pow_left₀ M.coe_nonneg hcoe 2
            _ = ∑ t : I, ((∑ k ∈ F, e.repr f k * W k t.1 ω) -
                  cylindricalFbmEval e W f t.1 ω) ^ 2 :=
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        calc (ZS F ω - Z ω) ^ 2 = ‖L (YS F ω - Y ω)‖ ^ 2 := by
              rw [hsub_L, Real.norm_eq_abs, sq_abs]
          _ ≤ (‖L‖ * ‖YS F ω - Y ω‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2
          _ = ‖L‖ ^ 2 * ‖YS F ω - Y ω‖ ^ 2 := by ring
          _ ≤ ‖L‖ ^ 2 * ∑ t : I, ((∑ k ∈ F, e.repr f k * W k t.1 ω) -
                cylindricalFbmEval e W f t.1 ω) ^ 2 :=
              mul_le_mul_of_nonneg_left hnorm_pi (sq_nonneg _)
      have hsum_lim : Tendsto (fun F : Finset κ ↦ ‖L‖ ^ 2 * ∑ t : I,
          ∫ ω, ((∑ k ∈ F, e.repr f k * W k t.1 ω) - cylindricalFbmEval e W f t.1 ω) ^ 2 ∂P)
          atTop (𝓝 0) := by
        have h0 : ‖L‖ ^ 2 * ∑ _t : I, (0 : ℝ) = 0 := by simp
        rw [← h0]
        refine tendsto_const_nhds.mul ?_
        have hfin : ∀ S : Finset I, Tendsto (fun F : Finset κ ↦ ∑ t ∈ S,
            ∫ ω, ((∑ k ∈ F, e.repr f k * W k t.1 ω) - cylindricalFbmEval e W f t.1 ω) ^ 2 ∂P)
            atTop (𝓝 (∑ _t ∈ S, (0 : ℝ))) := fun S ↦ by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert t S' ht ih =>
            simp_rw [Finset.sum_insert ht]
            exact (exists_L2_limit_partialSum hW e hf t.1).2.add ih
        exact hfin Finset.univ
      have hint_t (F : Finset κ) (t : I) :
          Integrable (fun ω ↦ ((∑ k ∈ F, e.repr f k * W k t.1 ω) -
            cylindricalFbmEval e W f t.1 ω) ^ 2) P :=
        ((partialSum_memLp hW e f t.1 F).sub
          (hW.memLp_cylindricalFbmEval e hf t.1)).integrable_norm_pow (by norm_num) |>.congr
          (.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (.of_forall fun F ↦ ?_)
      refine (integral_mono ((hZS_mem F).sub hZ_mem |>.integrable_norm_pow (by norm_num) |>.congr
        (.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs]))
        ((integrable_finsetSum Finset.univ fun t _ ↦ hint_t F t).const_mul _)
        (hL_bound F)).trans_eq ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ fun t _ ↦ hint_t F t]
    have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
      have hY_int : Integrable Y P :=
        integrable_pi_iff.mpr fun t ↦ hW.integrable_cylindricalFbmEval e hf t.1
      rw [show (∫ ω, Z ω ∂P) = L (∫ ω, Y ω ∂P) from L.integral_comp_comm hY_int]
      have h0 : ∫ ω, Y ω ∂P = 0 := by
        ext t
        rw [eval_integral (fun s ↦ hW.integrable_cylindricalFbmEval e hf s.1) t, Pi.zero_apply]
        exact hW.integral_cylindricalFbmEval e hf t.1
      rw [h0, map_zero]
    have hvar_lim := tendsto_variance_of_L2 hZS_mem hZ_mem hZS_mean hZ_mean hZS_L2
    have hcf_lim1 : Tendsto (fun F : Finset κ ↦ charFun (P.map (ZS F)) u) atTop
        (𝓝 (charFun (P.map Z) u)) := by
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      filter_upwards [hZS_L2.eventually (gt_mem_nhds
        (by positivity : 0 < (ε / (|u| + 1)) ^ 2))] with F hF
      have hexp_cont : Continuous (fun x : ℝ ↦ exp ((u : ℂ) * (x : ℂ) * Complex.I)) :=
        ((Complex.continuous_ofReal.const_mul (u : ℂ)).mul continuous_const).cexp
      have hexp_F : AEStronglyMeasurable (fun ω ↦ exp ((u : ℂ) * (ZS F ω : ℂ) * Complex.I)) P :=
        hexp_cont.aestronglyMeasurable.comp_aemeasurable (hZS_mem F).aemeasurable
      have hexp_Z : AEStronglyMeasurable (fun ω ↦ exp ((u : ℂ) * (Z ω : ℂ) * Complex.I)) P :=
        hexp_cont.aestronglyMeasurable.comp_aemeasurable hZ_mem.aemeasurable
      have hint_expF : Integrable (fun ω ↦ exp ((u : ℂ) * (ZS F ω : ℂ) * Complex.I)) P :=
        Integrable.of_bound hexp_F 1 (.of_forall fun x ↦ by
          rw [← ofReal_mul]; exact (norm_exp_ofReal_mul_I (u * ZS F x)).le)
      have hint_expZ : Integrable (fun ω ↦ exp ((u : ℂ) * (Z ω : ℂ) * Complex.I)) P :=
        Integrable.of_bound hexp_Z 1 (.of_forall fun x ↦ by
          rw [← ofReal_mul]; exact (norm_exp_ofReal_mul_I (u * Z x)).le)
      rw [charFun_apply_real, charFun_apply_real,
        integral_map (hZS_mem F).aemeasurable hexp_cont.aestronglyMeasurable,
        integral_map hZ_mem.aemeasurable hexp_cont.aestronglyMeasurable,
        dist_eq_norm, ← integral_sub hint_expF hint_expZ]
      have hpt (ω : Ω) :
          ‖exp ((u : ℂ) * (ZS F ω : ℂ) * Complex.I) -
            exp ((u : ℂ) * (Z ω : ℂ) * Complex.I)‖ ≤ |u| * |ZS F ω - Z ω| := by
        rw [← ofReal_mul, ← ofReal_mul]
        have h := norm_cexp_ofReal_mul_I_sub_le (u * ZS F ω) (u * Z ω)
        rwa [← mul_sub, abs_mul] at h
      have hL1_le : ∫ ω, |ZS F ω - Z ω| ∂P ≤ √(∫ ω, (ZS F ω - Z ω) ^ 2 ∂P) :=
        integral_abs_le_sqrt_integral_sq ((hZS_mem F).sub hZ_mem)
      have hsqrt_lt : √(∫ ω, (ZS F ω - Z ω) ^ 2 ∂P) < ε / (|u| + 1) := by
        have hsq : √(∫ ω, (ZS F ω - Z ω) ^ 2 ∂P) ^ 2 < (ε / (|u| + 1)) ^ 2 := by
          rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        nlinarith [Real.sqrt_nonneg (∫ ω, (ZS F ω - Z ω) ^ 2 ∂P),
          show 0 ≤ ε / (|u| + 1) by positivity]
      calc ‖∫ ω, (exp ((u : ℂ) * (ZS F ω : ℂ) * Complex.I) -
              exp ((u : ℂ) * (Z ω : ℂ) * Complex.I)) ∂P‖
          ≤ ∫ ω, ‖exp ((u : ℂ) * (ZS F ω : ℂ) * Complex.I) -
              exp ((u : ℂ) * (Z ω : ℂ) * Complex.I)‖ ∂P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ω, |u| * |ZS F ω - Z ω| ∂P :=
            integral_mono (hint_expF.sub hint_expZ).norm
              (((hZS_mem F).sub hZ_mem |>.integrable one_le_two).norm.const_mul |u|) hpt
        _ = |u| * ∫ ω, |ZS F ω - Z ω| ∂P := integral_const_mul _ _
        _ ≤ |u| * √(∫ ω, (ZS F ω - Z ω) ^ 2 ∂P) :=
            mul_le_mul_of_nonneg_left hL1_le (abs_nonneg u)
        _ ≤ (|u| + 1) * √(∫ ω, (ZS F ω - Z ω) ^ 2 ∂P) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ < (|u| + 1) * (ε / (|u| + 1)) := mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
        _ = ε := mul_div_cancel₀ _ (by linarith [abs_nonneg u] : |u| + 1 ≠ 0)
    have hcf_lim2 : Tendsto (fun F : Finset κ ↦ charFun (P.map (ZS F)) u) atTop
        (𝓝 (charFun (gaussianReal 0 (Var[Z; P]).toNNReal) u)) := by
      have hcf_F (F : Finset κ) :
          charFun (P.map (ZS F)) u = exp (- (((Var[ZS F; P] * u ^ 2 / 2 : ℝ) : ℂ))) := by
        rw [(hZS_gauss F).map_eq_gaussianReal, hZS_mean F, charFun_gaussianReal,
          Real.coe_toNNReal _ (variance_nonneg _ _)]
        congr 1; push_cast; ring
      simp_rw [hcf_F]
      rw [charFun_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _)]
      have hlim_arg : Tendsto (fun F : Finset κ ↦ - (((Var[ZS F; P] * u ^ 2 / 2 : ℝ) : ℂ)))
          atTop
          (𝓝 ((u : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - ((Var[Z; P] : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2)) := by
        have h1 : Tendsto (fun F : Finset κ ↦ - (((Var[ZS F; P] * u ^ 2 / 2 : ℝ) : ℂ)))
            atTop (𝓝 (- (((Var[Z; P] * u ^ 2 / 2 : ℝ) : ℂ)))) :=
          ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const |>.div_const 2)).neg
            |>.tendsto _).comp hvar_lim
        convert h1 using 2
        push_cast; ring
      exact (Complex.continuous_exp.tendsto _).comp hlim_arg
    exact tendsto_nhds_unique hcf_lim1 hcf_lim2

/-- **One-dimensional fractional Brownian motion projection for finitely supported unit vectors**:
for countable `κ`, any Hilbert basis `e`, and any unit vector `f : E` (`‖f‖ = 1`) with finite
basis support `(Function.support (e.repr f)).Finite`, `cylindricalFbmEval e W f` is a fractional
Brownian motion with Hurst parameter `H`. -/
theorem isFractionalBrownianMotion_cylindricalFbmEval [Countable κ]
    (hW : IsCylindricalFractionalBrownian H W P) (e : HilbertBasis κ ℝ E) {f : E}
    (hsupp : (Function.support (e.repr f)).Finite) (hf_norm : ‖f‖ = 1) :
    IsFractionalBrownianMotion H (cylindricalFbmEval e W f) P := by
  have := hW.isProbabilityMeasure
  let s : Finset κ := hsupp.toFinset
  have hf_sum : Summable (e.repr f) := summable_of_ne_finset_zero fun k hk ↦ by
    by_contra hne; exact hk (hsupp.mem_toFinset.mpr hne)
  have hrepr_sum (t : ℝ≥0) (ω : Ω) :
      cylindricalFbmEval e W f t ω = ∑ k ∈ s, e.repr f k * W k t ω := by
    rw [cylindricalFbmEval_apply]
    refine tsum_eq_sum fun k hk ↦ ?_
    have hk0 : e.repr f k = 0 := by
      by_contra hne; exact hk (hsupp.mem_toFinset.mpr hne)
    rw [hk0, zero_mul]
  have h_ae_cont : ∀ᵐ ω ∂P, Continuous (cylindricalFbmEval e W f · ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ k ∈ s, Continuous (W k · ω) :=
      (ae_ball_iff s.countable_toSet).mpr fun k _ ↦ (hW.isFractionalBrownianMotion k).ae_continuous
    filter_upwards [hall] with ω hω
    have heq : (cylindricalFbmEval e W f · ω) = fun t ↦ ∑ k ∈ s, e.repr f k * W k t ω :=
      funext fun t ↦ hrepr_sum t ω
    rw [heq]
    classical
    have hsum_cont : ∀ s' : Finset κ, (∀ k ∈ s', Continuous (W k · ω)) →
        Continuous (fun t ↦ ∑ k ∈ s', e.repr f k * W k t ω) := fun s' ↦ by
      induction s' using Finset.induction_on with
      | empty => intro _; simpa using continuous_const
      | @insert k s'' hk ih =>
        intro hω'
        simp_rw [Finset.sum_insert hk]
        exact (continuous_const.mul (hω' k (Finset.mem_insert_self k s''))).add
          (ih fun j hj ↦ hω' j (Finset.mem_insert_of_mem hj))
    exact hsum_cont s hω
  exact
    { isGaussianProcess := hW.isGaussianProcess_cylindricalFbmEval e hf_sum
      integral_eval := hW.integral_cylindricalFbmEval e hf_sum
      covariance_eval := fun s t ↦ by
        rw [hW.covariance_cylindricalFbmEval e hf_sum hf_sum s t, real_inner_self_eq_norm_sq,
          hf_norm, one_pow, mul_one]
      ae_continuous := h_ae_cont }

/-- **Finite-dimensional specialization**: when `κ` is finite (`[Finite κ]`), for every unit
vector `f : E` (`‖f‖ = 1`), `cylindricalFbmEval e W f` is a fractional Brownian motion with Hurst
parameter `H`. -/
theorem isFractionalBrownianMotion_cylindricalFbmEval_of_finite [Finite κ]
    (hW : IsCylindricalFractionalBrownian H W P) (e : HilbertBasis κ ℝ E) {f : E}
    (hf_norm : ‖f‖ = 1) :
    IsFractionalBrownianMotion H (cylindricalFbmEval e W f) P :=
  hW.isFractionalBrownianMotion_cylindricalFbmEval e (Set.toFinite _) hf_norm

end IsCylindricalFractionalBrownian

end CylindricalFbmL2

/-! ### Molchan–Golosov / Norros–Valkeila–Virtamo kernel and clock constants -/

section MolchanGolosovKernel

/-- The **Molchan–Golosov / Norros–Valkeila–Virtamo normalization constant**
$k_H = 2 H \, \Gamma(3/2 - H) \, \Gamma(H + 1/2)$ for Hurst exponent $H$. -/
noncomputable def fbmMartingaleNormConst (H : ℝ) : ℝ :=
  2 * H * Real.Gamma (3 / 2 - H) * Real.Gamma (H + 1 / 2)

/-- Definitional unfolding of `fbmMartingaleNormConst`. -/
theorem fbmMartingaleNormConst_def (H : ℝ) :
    fbmMartingaleNormConst H = 2 * H * Real.Gamma (3 / 2 - H) * Real.Gamma (H + 1 / 2) := rfl

/-- Strict positivity of `fbmMartingaleNormConst H` for `0 < H < 3 / 2`. -/
theorem fbmMartingaleNormConst_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 3 / 2) :
    0 < fbmMartingaleNormConst H :=
  mul_pos (mul_pos (mul_pos two_pos hH0) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith))

/-- The **Molchan–Golosov / Norros–Valkeila–Virtamo scale constant**
$\lambda_H = \frac{2 H \, \Gamma(3 - 2H) \, \Gamma(H + 1/2)}{\Gamma(3/2 - H)}$ for Hurst
exponent $H$. -/
noncomputable def fbmMartingaleScaleConst (H : ℝ) : ℝ :=
  2 * H * Real.Gamma (3 - 2 * H) * Real.Gamma (H + 1 / 2) / Real.Gamma (3 / 2 - H)

/-- Definitional unfolding of `fbmMartingaleScaleConst`. -/
theorem fbmMartingaleScaleConst_def (H : ℝ) :
    fbmMartingaleScaleConst H =
      2 * H * Real.Gamma (3 - 2 * H) * Real.Gamma (H + 1 / 2) / Real.Gamma (3 / 2 - H) := rfl

/-- Strict positivity of `fbmMartingaleScaleConst H` for `0 < H < 3 / 2`. -/
theorem fbmMartingaleScaleConst_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 3 / 2) :
    0 < fbmMartingaleScaleConst H :=
  div_pos (mul_pos (mul_pos (mul_pos two_pos hH0) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))

/-- The **Molchan–Golosov / Norros–Valkeila–Virtamo fundamental martingale kernel**
$K_H(t, s) = k_H^{-1} s^{1/2 - H} (t - s)^{1/2 - H}$ for $0 < s < t$. -/
noncomputable def fbmMartingaleKernel (H t s : ℝ) : ℝ :=
  (fbmMartingaleNormConst H)⁻¹ * s ^ (1 / 2 - H) * (t - s) ^ (1 / 2 - H)

/-- Definitional unfolding of `fbmMartingaleKernel`. -/
theorem fbmMartingaleKernel_def (H : ℝ) :
    fbmMartingaleKernel H = fun t s : ℝ ↦
      (fbmMartingaleNormConst H)⁻¹ * s ^ (1 / 2 - H) * (t - s) ^ (1 / 2 - H) := rfl

/-- Pointwise evaluation formula for `fbmMartingaleKernel`. -/
@[grind =]
theorem fbmMartingaleKernel_apply (H t s : ℝ) :
    fbmMartingaleKernel H t s =
      (fbmMartingaleNormConst H)⁻¹ * s ^ (1 / 2 - H) * (t - s) ^ (1 / 2 - H) := rfl

/-- The **fundamental martingale variance clock** $w_H(t) = \lambda_H^{-1} t^{2 - 2H}$. -/
noncomputable def fbmMartingaleClock (H t : ℝ) : ℝ :=
  (fbmMartingaleScaleConst H)⁻¹ * t ^ (2 - 2 * H)

/-- Definitional unfolding of `fbmMartingaleClock`. -/
theorem fbmMartingaleClock_def (H : ℝ) :
    fbmMartingaleClock H = fun t : ℝ ↦ (fbmMartingaleScaleConst H)⁻¹ * t ^ (2 - 2 * H) := rfl

/-- Pointwise evaluation formula for `fbmMartingaleClock`. -/
@[grind =]
theorem fbmMartingaleClock_apply (H t : ℝ) :
    fbmMartingaleClock H t = (fbmMartingaleScaleConst H)⁻¹ * t ^ (2 - 2 * H) := rfl

/-- Boundary value of `fbmMartingaleClock H` at `t = 0` for `H ≠ 1`. -/
@[simp]
theorem fbmMartingaleClock_zero {H : ℝ} (hH : H ≠ 1) : fbmMartingaleClock H 0 = 0 := by
  rw [fbmMartingaleClock_apply, Real.zero_rpow (by grind), mul_zero]

/-- Strict positivity of `fbmMartingaleClock H t` for `0 < H < 3 / 2` and `0 < t`. -/
theorem fbmMartingaleClock_pos {H t : ℝ} (hH0 : 0 < H) (hH1 : H < 3 / 2) (ht : 0 < t) :
    0 < fbmMartingaleClock H t :=
  mul_pos (inv_pos.mpr (fbmMartingaleScaleConst_pos hH0 hH1)) (Real.rpow_pos_of_pos ht _)

/-- Strict monotonicity of the deterministic clock `t ↦ fbmMartingaleClock H t` on `[0, ∞)` for
`0 < H < 1`. -/
theorem strictMonoOn_fbmMartingaleClock {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    StrictMonoOn (fbmMartingaleClock H) (Set.Ici (0 : ℝ)) := fun s hs t _ hst ↦ by
  dsimp only [fbmMartingaleClock]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (Set.mem_Ici.mp hs) hst (by linarith))
    (inv_pos.mpr (fbmMartingaleScaleConst_pos hH0 (by linarith)))

/-- Derivative of `fbmMartingaleClock H` at any `t > 0`:
`HasDerivAt (fbmMartingaleClock H)
  ((fbmMartingaleScaleConst H)⁻¹ * (2 - 2 * H) * t ^ (1 - 2 * H)) t`. -/
theorem hasDerivAt_fbmMartingaleClock (H : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fbmMartingaleClock H)
      ((fbmMartingaleScaleConst H)⁻¹ * (2 - 2 * H) * t ^ (1 - 2 * H)) t := by
  have hd := (Real.hasDerivAt_rpow_const (p := 2 - 2 * H) (Or.inl ht.ne')).const_mul
    (fbmMartingaleScaleConst H)⁻¹
  have hexp : (2 - 2 * H) - 1 = 1 - 2 * H := by ring
  rw [hexp, ← mul_assoc] at hd
  exact hd

/-- **Beta-integral clock identity**: for every Hurst parameter `1 / 2 < H < 1` and `0 ≤ t`,
`∫ s in (0 : ℝ)..t, fbmMartingaleKernel H t s = fbmMartingaleClock H t`. -/
theorem integral_fbmMartingaleKernel_eq_clock {H t : ℝ} (hH0 : 1 / 2 < H) (hH1 : H < 1)
    (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, fbmMartingaleKernel H t s = fbmMartingaleClock H t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [intervalIntegral.integral_same, fbmMartingaleClock_zero hH1.ne]
  · have ha : 0 < 3 / 2 - H := by linarith
    have hbeta := Real.betaIntegral_eq_gamma_div ha ha
    have harg : (3 / 2 - H) + (3 / 2 - H) = 3 - 2 * H := by ring
    have hexp : (3 / 2 - H) - 1 = 1 / 2 - H := by ring
    rw [harg, hexp, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      at hbeta
    have hchg := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ s ^ (1 / 2 - H) * (t - s) ^ (1 / 2 - H)) ht_pos.ne' (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hchg
    have hsub_u : ∫ u in (0 : ℝ)..1, (t * u) ^ (1 / 2 - H) * (t - t * u) ^ (1 / 2 - H) =
        t ^ (1 - 2 * H) * ∫ u in (0 : ℝ)..1, u ^ (1 / 2 - H) * (1 - u) ^ (1 / 2 - H) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (.of_forall fun u hu ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at hu
      have htu : (t * u) ^ (1 / 2 - H) = t ^ (1 / 2 - H) * u ^ (1 / 2 - H) :=
        Real.mul_rpow ht_pos.le hu.1.le
      have ht1u : (t - t * u) ^ (1 / 2 - H) = t ^ (1 / 2 - H) * (1 - u) ^ (1 / 2 - H) := by
        rw [show t - t * u = t * (1 - u) by ring]
        exact Real.mul_rpow ht_pos.le (sub_nonneg.mpr hu.2)
      rw [htu, ht1u]
      calc t ^ (1 / 2 - H) * u ^ (1 / 2 - H) * (t ^ (1 / 2 - H) * (1 - u) ^ (1 / 2 - H))
          = (t ^ (1 / 2 - H) * t ^ (1 / 2 - H)) * (u ^ (1 / 2 - H) * (1 - u) ^ (1 / 2 - H)) := by
            ring
        _ = t ^ (1 - 2 * H) * (u ^ (1 / 2 - H) * (1 - u) ^ (1 / 2 - H)) := by
            rw [← Real.rpow_add ht_pos, show (1 / 2 - H) + (1 / 2 - H) = 1 - 2 * H by ring]
    have hraw : ∫ s in (0 : ℝ)..t, s ^ (1 / 2 - H) * (t - s) ^ (1 / 2 - H) =
        (Real.Gamma (3 / 2 - H) * Real.Gamma (3 / 2 - H) / Real.Gamma (3 - 2 * H)) *
          t ^ (2 - 2 * H) := by
      have hmul_t := congrArg (fun x : ℝ ↦ t * x) hchg
      rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul_t
      rw [← hmul_t, hsub_u, hbeta, ← mul_assoc,
        show t * t ^ (1 - 2 * H) = t ^ (1 : ℝ) * t ^ (1 - 2 * H) by rw [Real.rpow_one],
        ← Real.rpow_add ht_pos, show (1 : ℝ) + (1 - 2 * H) = 2 - 2 * H by ring, mul_comm]
    have hker : ∫ s in (0 : ℝ)..t, fbmMartingaleKernel H t s =
        (fbmMartingaleNormConst H)⁻¹ *
          ∫ s in (0 : ℝ)..t, s ^ (1 / 2 - H) * (t - s) ^ (1 / 2 - H) := by
      simp_rw [fbmMartingaleKernel_apply, mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    rw [hker, hraw, fbmMartingaleClock_apply, ← mul_assoc]
    congr 1
    have hG1 : Real.Gamma (3 / 2 - H) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hG2 : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG3 : Real.Gamma (3 - 2 * H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hH_ne : H ≠ 0 := (by linarith : 0 < H).ne'
    rw [fbmMartingaleNormConst_def, fbmMartingaleScaleConst_def]
    field_simp [hG1, hG2, hG3, hH_ne]

end MolchanGolosovKernel

/-! ### Positive and negative witnesses -/

section CylindricalFbmWitnesses

/-- **Positive product-measure witness**: for every Hurst exponent `0 < H ≤ 1`, there exist a
probability measure `P` on the `[Nontrivial]` infinite product path space `ℕ → (ℝ≥0 → ℝ)` and a
countably infinite cylindrical fractional Brownian motion `W : ℕ → ℝ≥0 → (ℕ → ℝ≥0 → ℝ) → ℝ`
under `P` whose coordinate sample paths `t ↦ W k t ω` are everywhere continuous on `ℝ≥0`. -/
theorem exists_isCylindricalFractionalBrownian_nat {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    ∃ (P : Measure (ℕ → (ℝ≥0 → ℝ))) (_ : IsProbabilityMeasure P)
      (W : ℕ → ℝ≥0 → (ℕ → ℝ≥0 → ℝ) → ℝ),
      IsCylindricalFractionalBrownian H W P ∧ ∀ k : ℕ, ∀ ω, Continuous (W k · ω) := by
  obtain ⟨P₀, hP₀, X₀, hX₀_fbm, hX₀_cont, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion hH0 hH1
  let P : Measure (ℕ → (ℝ≥0 → ℝ)) := Measure.infinitePi fun _ : ℕ ↦ P₀
  let W : ℕ → ℝ≥0 → (ℕ → ℝ≥0 → ℝ) → ℝ := fun k t ω ↦ X₀ t (ω k)
  have hmp (k : ℕ) : MeasurePreserving (fun ω : ℕ → (ℝ≥0 → ℝ) ↦ ω k) P P₀ :=
    ⟨measurable_pi_apply k, Measure.infinitePi_map_eval _ k⟩
  have hcoord (k : ℕ) : IsFractionalBrownianMotion H (W k) P :=
    { isGaussianProcess :=
        { hasGaussianLaw := fun I ↦ by
            have h0 := hX₀_fbm.isGaussianProcess.hasGaussianLaw I
            have h0_ae : AEMeasurable (fun path : ℝ≥0 → ℝ ↦ I.restrict (X₀ · path))
                (P.map (fun ω : ℕ → (ℝ≥0 → ℝ) ↦ ω k)) := by
              rw [(hmp k).map_eq]; exact h0.aemeasurable
            have hae_comp : AEMeasurable (fun ω : ℕ → (ℝ≥0 → ℝ) ↦ I.restrict (W k · ω)) P :=
              h0_ae.comp_aemeasurable (measurable_pi_apply k).aemeasurable
            refine ⟨hae_comp, ?_⟩
            have hmap : P.map (fun ω : ℕ → (ℝ≥0 → ℝ) ↦ I.restrict (W k · ω)) =
                (P.map (fun ω : ℕ → (ℝ≥0 → ℝ) ↦ ω k)).map
                  (fun path : ℝ≥0 → ℝ ↦ I.restrict (X₀ · path)) :=
              (AEMeasurable.map_map_of_aemeasurable h0_ae
                (measurable_pi_apply k).aemeasurable).symm
            rw [hmap, (hmp k).map_eq]
            exact h0.isGaussian_map }
      integral_eval := fun t ↦ by
        have hae_t : AEStronglyMeasurable (X₀ t) (P.map (fun ω : ℕ → (ℝ≥0 → ℝ) ↦ ω k)) := by
          rw [(hmp k).map_eq]; exact (hX₀_fbm.aemeasurable t).aestronglyMeasurable
        rw [show W k t = fun ω ↦ X₀ t (ω k) from rfl,
          ← integral_map (measurable_pi_apply k).aemeasurable hae_t, (hmp k).map_eq,
          hX₀_fbm.integral_eval t]
      covariance_eval := fun s t ↦ by
        have hae (u : ℝ≥0) : AEStronglyMeasurable (X₀ u) (P.map (fun ω : ℕ → (ℝ≥0 → ℝ) ↦ ω k)) := by
          rw [(hmp k).map_eq]; exact (hX₀_fbm.aemeasurable u).aestronglyMeasurable
        rw [show W k s = X₀ s ∘ (fun ω : ℕ → (ℝ≥0 → ℝ) ↦ ω k) from rfl,
          show W k t = X₀ t ∘ (fun ω : ℕ → (ℝ≥0 → ℝ) ↦ ω k) from rfl,
          ← covariance_map (hae s) (hae t) (measurable_pi_apply k).aemeasurable, (hmp k).map_eq,
          hX₀_fbm.covariance_eval s t]
      ae_continuous := .of_forall fun ω ↦ hX₀_cont (ω k) }
  have hindep : iIndepFun (fun k ω t ↦ W k t ω) P := by
    let g : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun path t ↦ (hX₀_fbm.aemeasurable t).mk (X₀ t) path
    have hg_meas : Measurable g :=
      measurable_pi_iff.mpr fun t ↦ (hX₀_fbm.aemeasurable t).measurable_mk
    have hind_g : iIndepFun (fun (k : ℕ) (ω : ℕ → (ℝ≥0 → ℝ)) ↦ g (ω k)) P :=
      iIndepFun_infinitePi fun _ ↦ hg_meas
    have hpre_ae (E : Set (ℝ≥0 → ℝ)) (hE : MeasurableSet E) :
        (fun path : ℝ≥0 → ℝ ↦ fun t ↦ X₀ t path) ⁻¹' E =ᵐ[P₀] g ⁻¹' E := by
      let m_ae : MeasurableSpace (ℝ≥0 → ℝ) :=
        { MeasurableSet' := fun A ↦
            (fun path : ℝ≥0 → ℝ ↦ fun t ↦ X₀ t path) ⁻¹' A =ᵐ[P₀] g ⁻¹' A
          measurableSet_empty := Filter.EventuallyEqSet.rfl
          measurableSet_compl := fun _ hA ↦ hA.compl
          measurableSet_iUnion := fun A hA ↦ by
            change ((fun path : ℝ≥0 → ℝ ↦ fun t ↦ X₀ t path) ⁻¹' ⋃ i, A i) =ᵐ[P₀]
              g ⁻¹' ⋃ i, A i
            rw [Set.preimage_iUnion, Set.preimage_iUnion]
            exact Filter.EventuallyEqSet.countable_iUnion hA }
      have hle : (MeasurableSpace.pi : MeasurableSpace (ℝ≥0 → ℝ)) ≤ m_ae := by
        refine iSup_le fun t A ⟨B, _, hAB⟩ ↦ ?_
        have hmk : X₀ t =ᵐ[P₀] fun path ↦ g path t := (hX₀_fbm.aemeasurable t).ae_eq_mk
        change ((fun path : ℝ≥0 → ℝ ↦ fun u ↦ X₀ u path) ⁻¹' A) =ᵐ[P₀] g ⁻¹' A
        rw [← hAB]
        filter_upwards [hmk] with path hp
        simp only [Set.mem_preimage]
        rw [hp]
      exact hle E hE
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_g ⊢
    intro S sets hsets
    have hae_k (k : ℕ) (hk : k ∈ S) :
        ((fun ω t ↦ W k t ω) ⁻¹' (sets k)) =ᵐ[P] ((fun ω ↦ g (ω k)) ⁻¹' (sets k)) :=
      (hmp k).quasiMeasurePreserving.preimage_ae_eq (hpre_ae (sets k) (hsets k hk))
    have hinter_ae : (⋂ k ∈ S, (fun ω t ↦ W k t ω) ⁻¹' (sets k)) =ᵐ[P]
        (⋂ k ∈ S, (fun ω ↦ g (ω k)) ⁻¹' (sets k)) :=
      Filter.EventuallyEqSet.biInter S.finite_toSet hae_k
    rw [measure_congr hinter_ae, hind_g S hsets]
    exact Finset.prod_congr rfl fun k hk ↦ measure_congr (hae_k k hk).symm
  exact ⟨P, inferInstance, W, ⟨inferInstance, hcoord, hindep⟩, fun k ω ↦ hX₀_cont (ω k)⟩

/-- **Non-tautology witness**: for any nonzero Hurst parameter `H ≠ 0` and any probability
measure `P` on `Ω`, the identically zero `ℕ`-indexed process family is not a cylindrical
fractional Brownian motion. -/
theorem not_isCylindricalFractionalBrownian_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : ℝ} (hH : H ≠ 0) (P : Measure Ω) :
    ¬ IsCylindricalFractionalBrownian H (fun (_ : ℕ) (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) P := fun hW ↦ by
  have hvar := (hW.isFractionalBrownianMotion 0).variance_eval hH 1
  change Var[(0 : Ω → ℝ); P] = ((1 : ℝ≥0) : ℝ) ^ (2 * H) at hvar
  rw [variance_zero, NNReal.coe_one, Real.one_rpow] at hvar
  exact zero_ne_one hvar
end CylindricalFbmWitnesses
end ProbabilityTheory
