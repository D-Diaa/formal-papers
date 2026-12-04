module

public import PaperLib.Probability.Moments.PolynomialChaos.Whitening
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Moments.Determinacy

/-!
# Multivariate Moment Determinacy and Completeness of GPCE and DD-GPCE

This module establishes the analytic completeness and convergence theory for generalized polynomial
chaos expansion (GPCE) and dimensionally decomposed GPCE (DD-GPCE) in $L^2(\mu)$, in probability,
and in distribution over multivariate probability measures with exponential moments or compact
support:

1. **Norm equivalence, exponential integrability, and finite polynomial moments**:
   proves that every definite `Seminorm ℝ (ι → ℝ)` bounds `‖·‖` below by a positive constant
   (`PaperLib.exists_pos_mul_norm_le_seminorm`), deduces
   `∃ α > 0, Integrable (fun x ↦ exp (α * ‖x‖)) μ` from either compact support
   (`PaperLib.MeasureTheory.exists_integrable_exp_of_compact_support`) or any seminorm exponential
   moment (`PaperLib.MeasureTheory.exists_integrable_exp_of_seminorm`), and derives integrability
   and $L^2(\mu)$ membership for all monomials and `MvPolynomial ι ℝ` evaluations
   (`PaperLib.MeasureTheory.mvPolynomialEvalLp`).
2. **Multivariate vanishing moments
   (`PaperLib.MeasureTheory.ae_eq_zero_of_forall_integral_monomial_mul_eq_zero`)**:
   proves that if $\int e^{\alpha\|x\|}\,d\mu < \infty$ for some $\alpha > 0$, then any
   $g \in L^2(\mu)$ orthogonal to every monomial is $\mu$-almost everywhere zero, by pushing the
   positive and negative part measures forward along arbitrary continuous linear functionals
   `L : StrongDual ℝ (ι → ℝ)`, invoking 1D moment determinacy
   (`TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp`), and concluding via
   `MeasureTheory.Measure.ext_of_charFunDual`.
3. **$L^2$, in-measure, and in-distribution convergence of GPCE and DD-GPCE**:
   identifies the finite-dimensional subspaces `PaperLib.MeasureTheory.totalDegSubspaceLp` and
   `PaperLib.MeasureTheory.ddSubspaceLp` with spans of whitened orthonormal bases, proves
   orthogonal completeness `(⨆ m, totalDegSubspaceLp hexp m)ᗮ = ⊥` and
   `(⨆ m, ddSubspaceLp hexp m m).topologicalClosure = ⊤`, characterizes `Submodule.starProjection`
   via Fourier coefficients (`PaperLib.Orthonormal.starProjection_span_eq_sum`), establishes exact
   polynomial recovery, and proves $L^2$, `TendstoInMeasure`, and `TendstoInDistribution`
   convergence for both GPCE (`m → ∞`) and DD-GPCE (`min (S k) (m k) → ∞`) on `ι → ℝ` and on any
   probability space via a random vector `X : Ω → ι → ℝ`.

## Main definitions

* `PaperLib.MeasureTheory.mvPolynomialEvalLp`, `PaperLib.MeasureTheory.totalDegSubspaceLp`,
  `PaperLib.MeasureTheory.ddSubspaceLp`.
* `PaperLib.MeasureTheory.pcCoeffs`, `PaperLib.MeasureTheory.pcApproxFun`,
  `PaperLib.MeasureTheory.pcApproxPoly`.

## Main results

* `PaperLib.exists_pos_mul_norm_le_seminorm`.
* `PaperLib.MeasureTheory.isFiniteMeasure_of_exists_integrable_exp`,
  `PaperLib.MeasureTheory.exists_integrable_exp_of_compact_support`,
  `PaperLib.MeasureTheory.exists_integrable_exp_of_seminorm`,
  `PaperLib.MeasureTheory.integrable_pow_norm_of_exists_integrable_exp`,
  `PaperLib.MeasureTheory.integrable_monomial_of_exists_integrable_exp`,
  `PaperLib.MeasureTheory.memLp_monomial_of_exists_integrable_exp`,
  `PaperLib.MeasureTheory.memLp_mvPolynomial_of_exists_integrable_exp`,
  `PaperLib.MeasureTheory.integrable_mvPolynomial_of_exists_integrable_exp`,
  `PaperLib.MeasureTheory.coeFn_mvPolynomialEvalLp`.
* `PaperLib.MeasureTheory.ae_eq_zero_of_forall_integral_monomial_mul_eq_zero`,
  `PaperLib.MeasureTheory.ae_eq_zero_of_forall_integral_mvPolynomial_mul_eq_zero`.
* `PaperLib.MeasureTheory.iSup_totalDegSubspaceLp_orthogonal_eq_bot`,
  `PaperLib.MeasureTheory.iSup_totalDegSubspaceLp_topologicalClosure_eq_top`,
  `PaperLib.MeasureTheory.iSup_ddSubspaceLp_topologicalClosure_eq_top`,
  `PaperLib.Orthonormal.starProjection_span_eq_sum`,
  `PaperLib.MeasureTheory.span_whitenedFamilyLp_eq_map_span`,
  `PaperLib.MeasureTheory.toLp_pcApproxFun_eq_starProjection`,
  `PaperLib.MeasureTheory.toLp_ddgpce_eq_starProjection`,
  `PaperLib.MeasureTheory.ddgpceApproxFun_eq_of_mem_ddSubmodule`,
  `PaperLib.MeasureTheory.tendsto_gpceProj_Lp`, `PaperLib.MeasureTheory.tendsto_ddgpceProj_Lp`,
  `PaperLib.MeasureTheory.tendsto_rv_ddgpce_Lp`,
  `PaperLib.MeasureTheory.tendstoInMeasure_rv_ddgpce`,
  `PaperLib.MeasureTheory.tendstoInDistribution_rv_ddgpce`,
  `PaperLib.MeasureTheory.tendsto_gpce_L2_measure_distribution`.

## References

* D. Xiu, *Numerical Methods for Stochastic Computations*, Princeton University Press, 2010,
  `doi:10.1515/9781400835348`.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Texts in Applied Mathematics,
  Springer, 2015, `doi:10.1007/978-3-319-23395-6`.
* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Probability and Its
  Applications, Springer, Berlin, 2006, `doi:10.1007/3-540-28329-3`.
* O. G. Ernst, A. Mugler, H.-J. Starkloff, and E. Ullmann, *On the convergence of generalized
  polynomial chaos expansions*, ESAIM Math. Model. Numer. Anal. 46 (2012), 317–339,
  `doi:10.1051/m2an/2011045`.
* S. Rahman, *A polynomial chaos expansion in dependent random variables*, J. Math. Anal. Appl.
  464 (2018), 749–775, `doi:10.1016/j.jmaa.2018.04.032`.
* D. Xiu and G. E. Karniadakis, *The Wiener–Askey Polynomial Chaos for Stochastic Differential
  Equations*, SIAM J. Sci. Comput. 24 (2002), 619–644, `doi:10.1137/s1064827501387826`.
-/

public section

open Filter Set Topology
open _root_.MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace PaperLib

section SeminormAndExpMoments

private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    x = ∑ d : ι, x d • Pi.single d (1 : ℝ) := by
  ext d'
  simp [Finset.sum_apply, Pi.single_apply]

private lemma seminorm_sum_le {E κ : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (s : Finset κ) (f : κ → E) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [map_zero p]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add p _ _).trans (add_le_add_right ih _)

private lemma seminorm_le_sum_mul_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Seminorm ℝ (ι → ℝ)) (x : ι → ℝ) :
    p x ≤ (∑ d : ι, p (Pi.single d 1)) * ‖x‖ := by
  have hde := pi_eq_sum_single x
  calc p x
      = p (∑ d : ι, x d • Pi.single d (1 : ℝ)) := by rw [← hde]
    _ ≤ ∑ d : ι, p (x d • Pi.single d (1 : ℝ)) := seminorm_sum_le p Finset.univ _
    _ = ∑ d : ι, |x d| * p (Pi.single d 1) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ d : ι, p (Pi.single d 1) * ‖x‖ := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [mul_comm (p (Pi.single d 1)) ‖x‖]
        exact mul_le_mul_of_nonneg_right
          ((Real.norm_eq_abs (x d)).symm.le.trans (norm_le_pi_norm x d)) (apply_nonneg p _)
    _ = (∑ d : ι, p (Pi.single d 1)) * ‖x‖ := by rw [Finset.sum_mul]

/-- Any definite seminorm `p` on `ι → ℝ` (`[Fintype ι]`) bounds the standard sup norm below by
a positive constant: `∃ c > 0, ∀ x, c * ‖x‖ ≤ p x`. -/
theorem exists_pos_mul_norm_le_seminorm {ι : Type*} [Fintype ι] (p : Seminorm ℝ (ι → ℝ))
    (hp : ∀ x, p x = 0 → x = 0) : ∃ c : ℝ, 0 < c ∧ ∀ x : ι → ℝ, c * ‖x‖ ≤ p x := by
  classical
  rcases isEmpty_or_nonempty ι with hE | hNE
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  · let C : ℝ := ∑ d : ι, p (Pi.single d 1)
    have hp_cont : Continuous p := by
      refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
      refine ⟨ε / (C + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
      rw [Real.dist_eq]
      have hC_nn : 0 ≤ C := Finset.sum_nonneg fun d _ ↦ apply_nonneg p _
      have h1 : p y - p x ≤ C * ‖y - x‖ := by
        have hadd := map_add_le_add p (y - x) x
        rw [sub_add_cancel] at hadd
        have htri : p y - p x ≤ p (y - x) := by linarith
        exact htri.trans (seminorm_le_sum_mul_norm p (y - x))
      have h2 : p x - p y ≤ C * ‖y - x‖ := by
        have hadd := map_add_le_add p (x - y) y
        rw [sub_add_cancel] at hadd
        have hneg : p (x - y) = p (y - x) := by
          have h := map_neg_eq_map p (y - x)
          rwa [neg_sub] at h
        have htri : p x - p y ≤ p (y - x) := by linarith
        exact htri.trans (seminorm_le_sum_mul_norm p (y - x))
      have habs : |p y - p x| ≤ C * dist y x := by
        rw [abs_sub_le_iff, dist_eq_norm]
        exact ⟨h1, h2⟩
      have hdist : dist y x < ε / (C + 1) := hy
      have hmul : C * dist y x ≤ C * (ε / (C + 1)) :=
        mul_le_mul_of_nonneg_left hdist.le hC_nn
      have hlt : C * (ε / (C + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      exact habs.trans_lt (hmul.trans_lt hlt)
    have hcomp : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere 0 1
    let d₀ : ι := hNE.some
    have hne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty := by
      refine ⟨Pi.single d₀ (1 : ℝ), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right]
      simp [Pi.norm_single]
    obtain ⟨u, hu_mem, hu_min⟩ := hcomp.exists_isMinOn hne hp_cont.continuousOn
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_mem
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
    have hc_pos : 0 < p u :=
      lt_of_le_of_ne (apply_nonneg p u) (Ne.symm fun h0 ↦ hu_ne (hp u h0))
    refine ⟨p u, hc_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsph : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : ι → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hx_pos.ne']
      have hmin : p u ≤ p (‖x‖⁻¹ • x) := hu_min hsph
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos)] at hmin
      rw [mul_comm] at hmin
      exact (mul_le_mul_of_nonneg_right hmin hx_pos.le).trans_eq
        (inv_mul_cancel_right₀ hx_pos.ne' (p x))

end SeminormAndExpMoments

namespace MeasureTheory

section ExponentialAndPolynomialMoments

/-- A measure on `ι → ℝ` admitting `Integrable (fun x ↦ exp (α * ‖x‖)) μ` for some `α > 0`
is a finite measure. -/
theorem isFiniteMeasure_of_exists_integrable_exp {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ) :
    IsFiniteMeasure μ := by
  obtain ⟨α, ha, hint⟩ := hexp
  exact hint.isFiniteMeasure_of_one_le_norm (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.one_le_exp (mul_nonneg ha.le (norm_nonneg x)))

/-- Every finite measure on `ι → ℝ` supported on a compact set has an integrable exponential
moment `Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ` for some `α > 0`. -/
theorem exists_integrable_exp_of_compact_support {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)}
    [IsFiniteMeasure μ] {K : Set (ι → ℝ)} (hK : IsCompact K) (hsupp : μ Kᶜ = 0) :
    ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ι → ℝ)
  refine ⟨1, one_pos, Integrable.of_bound ?_ (Real.exp (max R 0)) ?_⟩
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
  · filter_upwards [ae_iff.mpr hsupp] with x hx
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by simpa [one_mul] using hxR.trans (le_max_left R 0))

/-- Exponential integrability with respect to any definite seminorm `p : Seminorm ℝ (ι → ℝ)`
implies exponential integrability with respect to the standard norm `‖·‖`. -/
theorem exists_integrable_exp_of_seminorm {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)}
    (p : Seminorm ℝ (ι → ℝ)) (hp : ∀ x, p x = 0 → x = 0)
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * p x)) μ) :
    ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_norm_le_seminorm p hp
  obtain ⟨α, ha, hint⟩ := hexp
  refine ⟨α * c, mul_pos ha hc, hint.mono' ?_ (ae_of_all _ fun x ↦ ?_)⟩
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle x) ha.le)

/-- From one finite exponential moment `∫ exp (α * ‖x‖) dμ < ∞` (`α > 0`), all norm power
moments `∫ ‖x‖ ^ k dμ` are finite. -/
theorem integrable_pow_norm_of_exists_integrable_exp {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ) (k : ℕ) :
    Integrable (fun x : ι → ℝ ↦ ‖x‖ ^ k) μ := by
  obtain ⟨α, ha, hint⟩ := hexp
  have hconst : (0 : ℝ) < (k.factorial : ℝ) / α ^ k :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos ha k)
  refine (hint.const_mul ((k.factorial : ℝ) / α ^ k)).mono'
    ((continuous_norm.pow k).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  have hterm : (α * ‖x‖) ^ k / (k.factorial : ℝ) ≤ Real.exp (α * ‖x‖) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg ha.le (norm_nonneg x)) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    refine le_trans ?_ hsum
    exact Finset.single_le_sum
      (fun i _ ↦ div_nonneg (pow_nonneg (mul_nonneg ha.le (norm_nonneg x)) i) (Nat.cast_nonneg _))
      hmem
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg x) k)]
  calc ‖x‖ ^ k
      = ((k.factorial : ℝ) / α ^ k) * ((α * ‖x‖) ^ k / (k.factorial : ℝ)) := by
        rw [mul_pow]
        field_simp [ha.ne']
    _ ≤ ((k.factorial : ℝ) / α ^ k) * Real.exp (α * ‖x‖) :=
        mul_le_mul_of_nonneg_left hterm hconst.le

/-- Every coordinate monomial `x ↦ ∏ d, x d ^ e d` is `μ`-integrable when `μ` has a finite
exponential moment. -/
theorem integrable_monomial_of_exists_integrable_exp {ι : Type*} [Fintype ι]
    {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ) (e : ι →₀ ℕ) :
    Integrable (fun x : ι → ℝ ↦ ∏ d, x d ^ e d) μ := by
  classical
  have hmeas : AEStronglyMeasurable (fun x : ι → ℝ ↦ ∏ d, x d ^ e d) μ :=
    (by fun_prop : Continuous fun x : ι → ℝ ↦ ∏ d, x d ^ e d).aestronglyMeasurable
  refine (integrable_pow_norm_of_exists_integrable_exp hexp (∑ d, e d)).mono' hmeas
    (ae_of_all _ fun x ↦ ?_)
  have hprod : ∀ s : Finset ι, ∏ d ∈ s, |x d| ^ e d ≤ ∏ d ∈ s, ‖x‖ ^ e d := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert d s hd ih =>
      rw [Finset.prod_insert hd, Finset.prod_insert hd]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg (x d))
        ((Real.norm_eq_abs (x d)).symm.le.trans (norm_le_pi_norm x d)) (e d)) ih
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _) (pow_nonneg (norm_nonneg x) _)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc ∏ d : ι, |x d ^ e d|
      = ∏ d : ι, |x d| ^ e d := by simp [abs_pow]
    _ ≤ ∏ d : ι, ‖x‖ ^ e d := hprod Finset.univ
    _ = ‖x‖ ^ (∑ d : ι, e d) := by rw [Finset.prod_pow_eq_pow_sum]

/-- Every coordinate monomial `x ↦ ∏ d, x d ^ e d` lies in `L²(μ)` when `μ` has a finite
exponential moment. -/
theorem memLp_monomial_of_exists_integrable_exp {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ) (e : ι →₀ ℕ) :
    MemLp (fun x : ι → ℝ ↦ ∏ d, x d ^ e d) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x : ι → ℝ ↦ ∏ d, x d ^ e d) μ :=
    (by fun_prop : Continuous fun x : ι → ℝ ↦ ∏ d, x d ^ e d).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hsq : (fun x : ι → ℝ ↦ (∏ d, x d ^ e d) ^ 2) = fun x ↦ ∏ d, x d ^ (2 • e) d := by
    ext x
    simp only [_root_.Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm 2, pow_mul,
      Finset.prod_pow]
  rw [hsq]
  exact integrable_monomial_of_exists_integrable_exp hexp (2 • e)

/-- Every multivariate polynomial evaluation `x ↦ MvPolynomial.eval x p` lies in `L²(μ)` when `μ`
has a finite exponential moment. -/
theorem memLp_mvPolynomial_of_exists_integrable_exp {ι : Type*} [Fintype ι]
    {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ)
    (p : _root_.MvPolynomial ι ℝ) : MemLp (fun x : ι → ℝ ↦ _root_.MvPolynomial.eval x p) 2 μ := by
  classical
  have hev : (fun x : ι → ℝ ↦ _root_.MvPolynomial.eval x p) =
      ∑ α ∈ p.support, fun x : ι → ℝ ↦ p.coeff α * ∏ d, x d ^ α d := by
    ext x
    rw [Finset.sum_apply]
    conv_lhs => rw [← p.support_sum_monomial_coeff]
    simp only [map_sum, _root_.MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [_root_.Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  rw [hev]
  exact memLp_finsetSum' _ fun α _ ↦
    (memLp_monomial_of_exists_integrable_exp hexp α).const_mul (p.coeff α)

/-- Every multivariate polynomial evaluation `x ↦ MvPolynomial.eval x p` is `μ`-integrable when `μ`
has a finite exponential moment. -/
theorem integrable_mvPolynomial_of_exists_integrable_exp {ι : Type*} [Fintype ι]
    {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ)
    (p : _root_.MvPolynomial ι ℝ) : Integrable (fun x : ι → ℝ ↦ _root_.MvPolynomial.eval x p) μ :=
  let _ := isFiniteMeasure_of_exists_integrable_exp hexp
  (memLp_mvPolynomial_of_exists_integrable_exp hexp p).integrable one_le_two

/-- Bundled `ℝ`-linear embedding `MvPolynomial ι ℝ →ₗ[ℝ] Lp ℝ 2 μ` for a measure on `ι → ℝ`
admitting an exponential moment. -/
@[expose]
noncomputable def mvPolynomialEvalLp {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ) :
    _root_.MvPolynomial ι ℝ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun p := (memLp_mvPolynomial_of_exists_integrable_exp hexp p).toLp _
  map_add' p q := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ by simp)
  map_smul' c p := by
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ by simp)

/-- Definitional evaluation formula for `PaperLib.MeasureTheory.mvPolynomialEvalLp`. -/
theorem mvPolynomialEvalLp_def {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ)
    (p : _root_.MvPolynomial ι ℝ) :
    mvPolynomialEvalLp hexp p = (memLp_mvPolynomial_of_exists_integrable_exp hexp p).toLp _ :=
  rfl

/-- Almost-everywhere representative of `PaperLib.MeasureTheory.mvPolynomialEvalLp hexp p`. -/
theorem coeFn_mvPolynomialEvalLp {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ)
    (p : _root_.MvPolynomial ι ℝ) :
    ⇑(mvPolynomialEvalLp hexp p) =ᵐ[μ] fun x ↦ _root_.MvPolynomial.eval x p :=
  MemLp.coeFn_toLp (memLp_mvPolynomial_of_exists_integrable_exp hexp p)

end ExponentialAndPolynomialMoments

section MultivariateVanishingMoments

private lemma linearContinuous_pow_eq_mvPolynomial {ι : Type*} [Finite ι]
    (L : StrongDual ℝ (ι → ℝ)) (n : ℕ) :
    ∃ p : _root_.MvPolynomial ι ℝ, ∀ x : ι → ℝ, (L x) ^ n = _root_.MvPolynomial.eval x p := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨(∑ d : ι, _root_.MvPolynomial.C (L (Pi.single d 1)) * _root_.MvPolynomial.X d) ^ n,
    fun x ↦ ?_⟩
  have hLx : L x = ∑ d : ι, L (Pi.single d 1) * x d := by
    conv_lhs => rw [pi_eq_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hLx, map_pow, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [map_mul, _root_.MvPolynomial.eval_C, _root_.MvPolynomial.eval_X]

private lemma integrable_exp_dual_withDensity_ofReal {ι : Type*} [Fintype ι]
    {μ : Measure (ι → ℝ)} {b : ℝ} {f g : (ι → ℝ) → ℝ} (hb : 0 < b)
    (hexpg : Integrable (fun x : ι → ℝ ↦ Real.exp (b * ‖x‖) * |g x|) μ)
    (hgm : AEMeasurable (fun x : ι → ℝ ↦ ENNReal.ofReal (f x)) μ)
    (hle : ∀ x, |max (f x) 0| ≤ |g x|) (L : StrongDual ℝ (ι → ℝ)) :
    ∃ r : ℝ, 0 < r ∧ Integrable (fun y : ℝ ↦ Real.exp (r * |y|))
      ((μ.withDensity fun x ↦ ENNReal.ofReal (f x)).map L) := by
  let r : ℝ := b / (‖L‖ + 1)
  have hr : 0 < r := div_pos hb (by positivity)
  have hL_meas : Measurable (L : (ι → ℝ) → ℝ) := L.continuous.measurable
  refine ⟨r, hr, (integrable_map_measure
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    hL_meas.aemeasurable).mpr ?_⟩
  rw [integrable_withDensity_iff_integrable_smul₀' hgm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hexpg.mono (hgm.ennreal_toReal.aestronglyMeasurable.smul
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_abs.comp L.continuous))).aestronglyMeasurable)) (ae_of_all _ fun x ↦ ?_)
  have hL_bd : r * |L x| ≤ b * ‖x‖ := by
    have h1 : |L x| ≤ ‖L‖ * ‖x‖ := by
      simpa only [Real.norm_eq_abs] using L.le_opNorm x
    have h2 : r * ‖L‖ ≤ b := by
      dsimp only [r]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg L]
    calc r * |L x|
        ≤ r * (‖L‖ * ‖x‖) := mul_le_mul_of_nonneg_left h1 hr.le
      _ = (r * ‖L‖) * ‖x‖ := by ring
      _ ≤ b * ‖x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
  simp only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal', Real.norm_eq_abs,
    abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
  calc |max (f x) 0| * Real.exp (r * |L x|)
      ≤ |g x| * Real.exp (b * ‖x‖) :=
        mul_le_mul (hle x) (Real.exp_le_exp.mpr hL_bd) (Real.exp_pos _).le (abs_nonneg _)
    _ = Real.exp (b * ‖x‖) * |g x| := mul_comm _ _

/-- **Multivariate vanishing moments.** If `μ : Measure (ι → ℝ)` admits a finite exponential moment
`∫ exp (α * ‖x‖) dμ < ∞` for some `α > 0`, and `g ∈ L²(μ)` is orthogonal to every monomial
`x ↦ ∏ d, x d ^ e d`, then `g =ᵐ[μ] 0`. -/
theorem ae_eq_zero_of_forall_integral_monomial_mul_eq_zero {ι : Type*} [Fintype ι]
    {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ)
    {g : (ι → ℝ) → ℝ} (hg : MemLp g 2 μ)
    (hmom : ∀ e : ι →₀ ℕ, ∫ x, (∏ d, x d ^ e d) * g x ∂μ = 0) :
    g =ᵐ[μ] 0 := by
  classical
  have _ : IsFiniteMeasure μ := isFiniteMeasure_of_exists_integrable_exp hexp
  have hg1 : Integrable g μ := hg.integrable one_le_two
  obtain ⟨α, ha, hexpa⟩ := hexp
  let b : ℝ := α / 2
  have hb : 0 < b := by positivity
  have hexp2 : MemLp (fun x : ι → ℝ ↦ Real.exp (b * ‖x‖)) 2 μ := by
    refine (memLp_two_iff_integrable_sq
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable).2 ?_
    have hfun : (fun x : ι → ℝ ↦ Real.exp (α * ‖x‖)) =
        fun x ↦ Real.exp (b * ‖x‖) ^ 2 := by
      ext x
      rw [sq, ← Real.exp_add]
      congr 1
      dsimp only [b]
      ring
    exact hfun ▸ hexpa
  have hexpg : Integrable (fun x : ι → ℝ ↦ Real.exp (b * ‖x‖) * |g x|) μ := by
    simpa only [Pi.mul_def, Pi.abs_apply] using hexp2.integrable_mul hg.abs
  have hpoly_zero : ∀ p : _root_.MvPolynomial ι ℝ,
      ∫ x : ι → ℝ, _root_.MvPolynomial.eval x p * g x ∂μ = 0 := by
    intro p
    have hev : (fun x : ι → ℝ ↦ _root_.MvPolynomial.eval x p * g x) =
        fun x ↦ ∑ e ∈ p.support, p.coeff e * ((∏ d, x d ^ e d) * g x) := by
      ext x
      conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [_root_.MvPolynomial.eval_monomial,
        _root_.Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        mul_assoc]
    rw [hev, integral_finsetSum p.support (f := fun e x ↦ p.coeff e * ((∏ d, x d ^ e d) * g x))
      fun e _ ↦ ((memLp_monomial_of_exists_integrable_exp ⟨α, ha, hexpa⟩ e).integrable_mul
        hg).const_mul _]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [integral_const_mul, hmom e, mul_zero]
  let νp : Measure (ι → ℝ) := μ.withDensity fun x ↦ ENNReal.ofReal (g x)
  let νn : Measure (ι → ℝ) := μ.withDensity fun x ↦ ENNReal.ofReal (-g x)
  have _ : IsFiniteMeasure νp := isFiniteMeasure_withDensity_ofReal hg1.2
  have _ : IsFiniteMeasure νn := isFiniteMeasure_withDensity_ofReal hg1.neg.2
  have hgm_p : AEMeasurable (fun x : ι → ℝ ↦ ENNReal.ofReal (g x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg1.aestronglyMeasurable.aemeasurable
  have hgm_n : AEMeasurable (fun x : ι → ℝ ↦ ENNReal.ofReal (-g x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg1.neg.aestronglyMeasurable.aemeasurable
  have hlep : ∀ x, |max (g x) 0| ≤ |g x| := fun x ↦ by
    simpa using abs_max_sub_max_le_abs (g x) 0 0
  have hlen : ∀ x, |max (-g x) 0| ≤ |g x| := fun x ↦ by
    simpa using abs_max_sub_max_le_abs (-g x) 0 0
  have hchar : charFunDual νp = charFunDual νn := by
    ext L
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
    have hexp_p := integrable_exp_dual_withDensity_ofReal hb hexpg hgm_p hlep L
    have hexp_n := integrable_exp_dual_withDensity_ofReal hb hexpg hgm_n hlen L
    have hmom_L : ∀ n : ℕ, ∫ y : ℝ, y ^ n ∂(νp.map L) = ∫ y : ℝ, y ^ n ∂(νn.map L) := by
      intro n
      obtain ⟨p, hp⟩ := linearContinuous_pow_eq_mvPolynomial L n
      have hL_meas : Measurable (L : (ι → ℝ) → ℝ) := L.continuous.measurable
      have hint_abs : Integrable (fun x : ι → ℝ ↦ _root_.MvPolynomial.eval x p * |g x|) μ := by
        simpa only [Pi.mul_def, Pi.abs_apply] using
          (memLp_mvPolynomial_of_exists_integrable_exp ⟨α, ha, hexpa⟩ p).integrable_mul hg.abs
      have hint_p : Integrable (fun x : ι → ℝ ↦ (ENNReal.ofReal (g x)).toReal • (L x) ^ n) μ := by
        refine hint_abs.mono
          ((hgm_p.ennreal_toReal.aestronglyMeasurable).smul
            ((continuous_pow n).comp L.continuous).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [smul_eq_mul, ENNReal.toReal_ofReal', Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_mul, abs_abs, hp x, mul_comm |_root_.MvPolynomial.eval x p|]
        exact mul_le_mul_of_nonneg_right (hlep x) (abs_nonneg _)
      have hint_n :
          Integrable (fun x : ι → ℝ ↦ (ENNReal.ofReal (-g x)).toReal • (L x) ^ n) μ := by
        refine hint_abs.mono
          ((hgm_n.ennreal_toReal.aestronglyMeasurable).smul
            ((continuous_pow n).comp L.continuous).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [smul_eq_mul, ENNReal.toReal_ofReal', Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_mul, abs_abs, hp x, mul_comm |_root_.MvPolynomial.eval x p|]
        exact mul_le_mul_of_nonneg_right (hlen x) (abs_nonneg _)
      rw [integral_map hL_meas.aemeasurable ((continuous_pow n).aestronglyMeasurable),
        integral_map hL_meas.aemeasurable ((continuous_pow n).aestronglyMeasurable),
        integral_withDensity_eq_integral_toReal_smul₀ hgm_p
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul₀ hgm_n
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hsub : (fun x : ι → ℝ ↦
          (ENNReal.ofReal (g x)).toReal • (L x) ^ n -
            (ENNReal.ofReal (-g x)).toReal • (L x) ^ n) =
          fun x ↦ _root_.MvPolynomial.eval x p * g x := by
        ext x
        rw [smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', ← sub_mul,
          max_zero_sub_max_neg_zero_eq_self, hp x, mul_comm]
      have hz : ∫ x : ι → ℝ,
          ((ENNReal.ofReal (g x)).toReal • (L x) ^ n -
            (ENNReal.ofReal (-g x)).toReal • (L x) ^ n) ∂μ = 0 := by
        rw [hsub]
        exact hpoly_zero p
      rw [integral_sub hint_p hint_n] at hz
      linarith
    have hmap_eq : νp.map L = νn.map L :=
      TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp hexp_p hexp_n hmom_L
    rw [hmap_eq]
  have hν_eq : νp = νn := Measure.ext_of_charFunDual hchar
  refine Integrable.ae_eq_of_withDensityᵥ_eq hg1 (integrable_zero _ _ _) ?_
  rw [withDensityᵥ_zero, withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hg1,
    sub_eq_zero]
  ext s hs
  rw [Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs]
  exact congrArg (fun ρ : Measure (ι → ℝ) ↦ ρ.real s) hν_eq

/-- Equivalent `MvPolynomial`-form of multivariate vanishing moments: if `g ∈ L²(μ)` is
orthogonal to `MvPolynomial.eval · p` for all `p : MvPolynomial ι ℝ`, then `g =ᵐ[μ] 0`. -/
theorem ae_eq_zero_of_forall_integral_mvPolynomial_mul_eq_zero {ι : Type*} [Fintype ι]
    {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ)
    {g : (ι → ℝ) → ℝ} (hg : MemLp g 2 μ)
    (hpoly : ∀ p : _root_.MvPolynomial ι ℝ, ∫ x, _root_.MvPolynomial.eval x p * g x ∂μ = 0) :
    g =ᵐ[μ] 0 := by
  refine ae_eq_zero_of_forall_integral_monomial_mul_eq_zero hexp hg fun e ↦ ?_
  have hev : (fun x : ι → ℝ ↦ (∏ d, x d ^ e d) * g x) =
      fun x ↦ _root_.MvPolynomial.eval x (_root_.MvPolynomial.monomial e (1 : ℝ)) * g x := by
    ext x
    rw [_root_.MvPolynomial.eval_monomial, one_mul,
      _root_.Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  rw [hev]
  exact hpoly (_root_.MvPolynomial.monomial e 1)

end MultivariateVanishingMoments

section PolynomialSubspacesAndProjections

/-- The finite-dimensional subspace of `Lp ℝ 2 μ` consisting of total-degree `≤ m`
multivariate polynomials. -/
@[expose]
noncomputable def totalDegSubspaceLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ) (m : ℕ) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.map (mvPolynomialEvalLp hexp) (PaperLib.MvPolynomial.totalDegSubmodule ι m)

/-- Definitional formula for `PaperLib.MeasureTheory.totalDegSubspaceLp`. -/
theorem totalDegSubspaceLp_def {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ) (m : ℕ) :
    totalDegSubspaceLp hexp m =
      Submodule.map (mvPolynomialEvalLp hexp) (PaperLib.MvPolynomial.totalDegSubmodule ι m) :=
  rfl

/-- The finite-dimensional subspace of `Lp ℝ 2 μ` consisting of `S`-variate, `m`-th-order
DD-GPCE polynomials. -/
@[expose]
noncomputable def ddSubspaceLp {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ) (S m : ℕ) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.map (mvPolynomialEvalLp hexp) (PaperLib.MvPolynomial.ddSubmodule ι S m)

/-- Definitional formula for `PaperLib.MeasureTheory.ddSubspaceLp`. -/
theorem ddSubspaceLp_def {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℝ)}
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ) (S m : ℕ) :
    ddSubspaceLp hexp S m =
      Submodule.map (mvPolynomialEvalLp hexp) (PaperLib.MvPolynomial.ddSubmodule ι S m) :=
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℝ)}
  (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ)

/-- `totalDegSubspaceLp hexp` is monotone in the total degree bound `m`. -/
theorem totalDegSubspaceLp_mono : Monotone (totalDegSubspaceLp hexp) := by
  intro m₁ m₂ hm
  refine Submodule.map_mono ?_
  rw [PaperLib.MvPolynomial.totalDegSubmodule_def, PaperLib.MvPolynomial.totalDegSubmodule_def]
  exact Submodule.span_mono (Set.image_mono (PaperLib.Finsupp.totalDegFinset_mono hm))

/-- Every DD-GPCE subspace is contained in the corresponding total-degree subspace. -/
theorem ddSubspaceLp_le_totalDegSubspaceLp (S m : ℕ) :
    ddSubspaceLp hexp S m ≤ totalDegSubspaceLp hexp m :=
  Submodule.map_mono (PaperLib.MvPolynomial.ddSubmodule_le_totalDegSubmodule S m)

/-- `ddSubspaceLp hexp S m` is monotone in the interaction order `S`. -/
theorem ddSubspaceLp_mono_left {S₁ S₂ : ℕ} (hS : S₁ ≤ S₂) (m : ℕ) :
    ddSubspaceLp hexp S₁ m ≤ ddSubspaceLp hexp S₂ m := by
  refine Submodule.map_mono ?_
  rw [PaperLib.MvPolynomial.ddSubmodule_def, PaperLib.MvPolynomial.ddSubmodule_def]
  exact Submodule.span_mono (Set.image_mono (PaperLib.Finsupp.ddMultiIndexFinset_mono_left hS m))

/-- `ddSubspaceLp hexp S m` is monotone in the total degree bound `m`. -/
theorem ddSubspaceLp_mono_right (S : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ddSubspaceLp hexp S m₁ ≤ ddSubspaceLp hexp S m₂ := by
  refine Submodule.map_mono ?_
  rw [PaperLib.MvPolynomial.ddSubmodule_def, PaperLib.MvPolynomial.ddSubmodule_def]
  exact Submodule.span_mono (Set.image_mono (PaperLib.Finsupp.ddMultiIndexFinset_mono_right S hm))

/-- When `m ≤ S`, `ddSubspaceLp hexp S m` equals `totalDegSubspaceLp hexp m`. -/
theorem ddSubspaceLp_eq_totalDegSubspaceLp_of_le {S m : ℕ} (hmS : m ≤ S) :
    ddSubspaceLp hexp S m = totalDegSubspaceLp hexp m := by
  rw [ddSubspaceLp_def, totalDegSubspaceLp_def,
    PaperLib.MvPolynomial.ddSubmodule_eq_totalDegSubmodule_of_le hmS]

/-- When `Fintype.card ι ≤ S`, `ddSubspaceLp hexp S m` equals `totalDegSubspaceLp hexp m`. -/
theorem ddSubspaceLp_eq_totalDegSubspaceLp_of_card_le {S : ℕ} (hS : Fintype.card ι ≤ S)
    (m : ℕ) : ddSubspaceLp hexp S m = totalDegSubspaceLp hexp m := by
  rw [ddSubspaceLp_def, totalDegSubspaceLp_def,
    PaperLib.MvPolynomial.ddSubmodule_eq_totalDegSubmodule_of_card_le hS m]

omit [DecidableEq ι] in
/-- Any subspace spanned by a finite set of multi-indices maps under `mvPolynomialEvalLp hexp`
to the finite-dimensional `L²(μ)` span of the corresponding monomials. -/
theorem map_span_monomial_eq_span_range (s : Finset (ι →₀ ℕ)) :
    Submodule.map (mvPolynomialEvalLp hexp)
        (Submodule.span ℝ ((fun α : ι →₀ ℕ ↦ _root_.MvPolynomial.monomial α (1 : ℝ)) ''
          (s : Set (ι →₀ ℕ)))) =
      Submodule.span ℝ (Set.range fun α : s ↦
        (memLp_monomial_of_exists_integrable_exp hexp α.1).toLp _) := by
  rw [Submodule.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨p, ⟨α, hα, rfl⟩, rfl⟩
    refine ⟨α, hα, ?_⟩
    rw [mvPolynomialEvalLp_def]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [_root_.MvPolynomial.eval_monomial, one_mul,
      _root_.Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  · rintro ⟨α, hα, rfl⟩
    refine ⟨_root_.MvPolynomial.monomial α 1, ⟨α, hα, rfl⟩, ?_⟩
    rw [mvPolynomialEvalLp_def]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [_root_.MvPolynomial.eval_monomial, one_mul,
      _root_.Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]

omit [DecidableEq ι] in
/-- Every subspace spanned by finitely many monomials in `Lp ℝ 2 μ` is finite dimensional. -/
instance instFiniteDimensionalMapSpanMonomial (s : Finset (ι →₀ ℕ)) :
    FiniteDimensional ℝ (Submodule.map (mvPolynomialEvalLp hexp)
      (Submodule.span ℝ ((fun α : ι →₀ ℕ ↦ _root_.MvPolynomial.monomial α (1 : ℝ)) ''
        (s : Set (ι →₀ ℕ))))) := by
  rw [map_span_monomial_eq_span_range hexp s]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Every total-degree GPCE subspace `PaperLib.MeasureTheory.totalDegSubspaceLp hexp m` is finite
dimensional. -/
instance instFiniteDimensionalTotalDegSubspaceLp (m : ℕ) :
    FiniteDimensional ℝ (totalDegSubspaceLp hexp m) := by
  rw [totalDegSubspaceLp_def, PaperLib.MvPolynomial.totalDegSubmodule_def]
  exact instFiniteDimensionalMapSpanMonomial hexp _

/-- Every DD-GPCE subspace `PaperLib.MeasureTheory.ddSubspaceLp hexp S m` is finite dimensional. -/
instance instFiniteDimensionalDdSubspaceLp (S m : ℕ) :
    FiniteDimensional ℝ (ddSubspaceLp hexp S m) := by
  rw [ddSubspaceLp_def, PaperLib.MvPolynomial.ddSubmodule_def]
  exact instFiniteDimensionalMapSpanMonomial hexp _

/-- **Orthogonal completeness of GPCE polynomial subspaces**: the orthogonal complement of
`⨆ m, totalDegSubspaceLp hexp m` in `Lp ℝ 2 μ` is trivial (`⊥`). -/
theorem iSup_totalDegSubspaceLp_orthogonal_eq_bot :
    (⨆ m : ℕ, totalDegSubspaceLp hexp m)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal'] at hf
  have hmom : ∀ e : ι →₀ ℕ, ∫ x : ι → ℝ, (∏ d, x d ^ e d) * f x ∂μ = 0 := by
    intro e
    let pLp : Lp ℝ 2 μ := (memLp_monomial_of_exists_integrable_exp hexp e).toLp _
    have hp_mem : pLp ∈ ⨆ m : ℕ, totalDegSubspaceLp hexp m := by
      refine Submodule.mem_iSup_of_mem e.degree ?_
      rw [totalDegSubspaceLp_def]
      refine ⟨_root_.MvPolynomial.monomial e 1, ?_, ?_⟩
      · change _root_.MvPolynomial.monomial e (1 : ℝ) ∈
            PaperLib.MvPolynomial.totalDegSubmodule ι e.degree
        rw [PaperLib.MvPolynomial.mem_totalDegSubmodule_iff,
          _root_.MvPolynomial.totalDegree_monomial _ one_ne_zero,
          _root_.Finsupp.degree_apply, _root_.Finsupp.sum]
      · rw [mvPolynomialEvalLp_def]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [_root_.MvPolynomial.eval_monomial, one_mul,
          _root_.Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    have h0 := hf pLp hp_mem
    rw [_root_.MeasureTheory.L2.inner_def] at h0
    have hae : (fun x : ι → ℝ ↦ inner ℝ (f x) (pLp x)) =ᵐ[μ]
        fun x ↦ (∏ d, x d ^ e d) * f x := by
      filter_upwards [(memLp_monomial_of_exists_integrable_exp hexp e).coeFn_toLp] with x hx
      rw [hx, Real.inner_apply, mul_comm]
    rwa [integral_congr_ae hae] at h0
  have hae0 : (f : (ι → ℝ) → ℝ) =ᵐ[μ] 0 :=
    ae_eq_zero_of_forall_integral_monomial_mul_eq_zero hexp (Lp.memLp f) hmom
  exact Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 μ).symm)

/-- The union of total-degree polynomial subspaces is dense in `Lp ℝ 2 μ`. -/
theorem iSup_totalDegSubspaceLp_topologicalClosure_eq_top :
    (⨆ m : ℕ, totalDegSubspaceLp hexp m).topologicalClosure = ⊤ :=
  Submodule.topologicalClosure_eq_top_iff.mpr (iSup_totalDegSubspaceLp_orthogonal_eq_bot hexp)

/-- The union of diagonal DD-GPCE subspaces is dense in `Lp ℝ 2 μ`. -/
theorem iSup_ddSubspaceLp_topologicalClosure_eq_top :
    (⨆ m : ℕ, ddSubspaceLp hexp m m).topologicalClosure = ⊤ := by
  simp_rw [ddSubspaceLp_eq_totalDegSubspaceLp_of_le hexp le_rfl]
  exact iSup_totalDegSubspaceLp_topologicalClosure_eq_top hexp

end PolynomialSubspacesAndProjections

end MeasureTheory

section OrthonormalProjectionFormula

/-- Orthogonal projection of any vector `x` in a real inner product space `E` onto the span of
a finite orthonormal family `ψ : κ → E` equals the finite Fourier expansion `∑ i, ⟪ψ i, x⟫ • ψ i`.
-/
theorem Orthonormal.starProjection_span_eq_sum {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype κ] {ψ : κ → E} (hψ : Orthonormal ℝ ψ)
    [FiniteDimensional ℝ (Submodule.span ℝ (Set.range ψ))] (x : E) :
    (Submodule.span ℝ (Set.range ψ)).starProjection x = ∑ i : κ, ⟪ψ i, x⟫ • ψ i := by
  classical
  let U : Submodule ℝ E := Submodule.span ℝ (Set.range ψ)
  have hv_mem : (∑ i : κ, ⟪ψ i, x⟫ • ψ i) ∈ U :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv_mem fun w hw ↦ ?_
  induction hw using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩
    rw [inner_sub_left, sum_inner]
    have hsum : (∑ j : κ, ⟪⟪ψ j, x⟫ • ψ j, ψ i⟫) = ⟪x, ψ i⟫ := by
      simp_rw [inner_smul_left, RCLike.conj_to_real, (orthonormal_iff_ite.mp hψ)]
      simp [real_inner_comm]
    rw [hsum, sub_self]
  | zero => simp
  | add a b _ _ iha ihb => rw [inner_add_right, iha, ihb, add_zero]
  | smul c a _ iha => rw [inner_smul_right, iha, mul_zero]

end OrthonormalProjectionFormula

namespace MeasureTheory

section WhitenedSpansAndApproximation

private lemma coeFn_sum_smul_lp {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (μ : Measure α) {f : κ → Lp ℝ 2 μ} (c : κ → ℝ) :
    ⇑(∑ j, c j • f j) =ᵐ[μ] fun x ↦ ∑ j, c j * f j x := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (c j • f j) (∑ k ∈ s, c k • f k),
      Lp.coeFn_smul (c j) (f j), ih] with x hadd hsmul hsum
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsum]

private lemma starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hUV : U = V) (x : E) : U.starProjection x = V.starProjection x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [hUV]
    exact V.starProjection_apply_mem x
  · intro w hw
    rw [hUV] at hw
    exact V.starProjection_inner_eq_zero x w hw

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℝ)}
  (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μ)

omit [DecidableEq ι] in
/-- The whitened `L²(μ)` family over a bijection `e : κ ≃ s` spans the exact image of
`Submodule.span ℝ ((monomial · 1) '' s)` in `Lp ℝ 2 μ`. -/
theorem span_whitenedFamilyLp_eq_map_span {κ : Type*} [Fintype κ] [LinearOrder κ]
    [LocallyFiniteOrderBot κ] (s : Finset (ι →₀ ℕ)) (e : κ ≃ s)
    (hG : (momentGram μ (fun j x ↦ ∏ d, x d ^ (e j : ι →₀ ℕ) d)).PosDef) :
    Submodule.span ℝ (Set.range fun i ↦
        (memLp_whitenedFamily (fun j ↦ memLp_monomial_of_exists_integrable_exp hexp (e j : ι →₀ ℕ))
          hG i).toLp _) =
      Submodule.map (mvPolynomialEvalLp hexp)
        (Submodule.span ℝ ((fun α : ι →₀ ℕ ↦ _root_.MvPolynomial.monomial α (1 : ℝ)) ''
          (s : Set (ι →₀ ℕ)))) := by
  let hφ : ∀ j : κ, MemLp (fun x : ι → ℝ ↦ ∏ d, x d ^ (e j : ι →₀ ℕ) d) 2 μ :=
    fun j ↦ memLp_monomial_of_exists_integrable_exp hexp (e j : ι →₀ ℕ)
  rw [span_whitenedFamilyLp_eq hφ hG, map_span_monomial_eq_span_range hexp s]
  congr 1
  ext f
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨e j, rfl⟩
  · rintro ⟨α, rfl⟩
    refine ⟨e.symm α, ?_⟩
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ by simp)

/-- Specialization of `span_whitenedFamilyLp_eq_map_span` to the GPCE subspace
`totalDegSubspaceLp hexp m`. -/
theorem span_whitenedFamilyLp_totalDeg_eq [LinearOrder ι] (m : ℕ)
    (hG : (momentGram μ (fun j : Fin (PaperLib.Finsupp.totalDegFinset ι m).card ↦ fun x ↦
      ∏ d, x d ^ (PaperLib.Finsupp.gradedEnum
        (PaperLib.Finsupp.totalDegFinset ι m) j : ι →₀ ℕ) d)).PosDef) :
    Submodule.span ℝ (Set.range fun i ↦
        (memLp_whitenedFamily
          (fun j ↦ memLp_monomial_of_exists_integrable_exp hexp
            (PaperLib.Finsupp.gradedEnum (PaperLib.Finsupp.totalDegFinset ι m) j : ι →₀ ℕ))
          hG i).toLp _) =
      totalDegSubspaceLp hexp m := by
  rw [totalDegSubspaceLp_def, PaperLib.MvPolynomial.totalDegSubmodule_def]
  exact span_whitenedFamilyLp_eq_map_span hexp (PaperLib.Finsupp.totalDegFinset ι m)
    (PaperLib.Finsupp.gradedEnum (PaperLib.Finsupp.totalDegFinset ι m)) hG

/-- Specialization of `span_whitenedFamilyLp_eq_map_span` to the DD-GPCE subspace
`ddSubspaceLp hexp S m`. -/
theorem span_whitenedFamilyLp_dd_eq [LinearOrder ι] (S m : ℕ)
    (hG : (momentGram μ (fun j : Fin (PaperLib.Finsupp.ddMultiIndexFinset ι S m).card ↦ fun x ↦
      ∏ d, x d ^ (PaperLib.Finsupp.gradedEnum
        (PaperLib.Finsupp.ddMultiIndexFinset ι S m) j : ι →₀ ℕ) d)).PosDef) :
    Submodule.span ℝ (Set.range fun i ↦
        (memLp_whitenedFamily
          (fun j ↦ memLp_monomial_of_exists_integrable_exp hexp
            (PaperLib.Finsupp.gradedEnum (PaperLib.Finsupp.ddMultiIndexFinset ι S m) j : ι →₀ ℕ))
          hG i).toLp _) =
      ddSubspaceLp hexp S m := by
  rw [ddSubspaceLp_def, PaperLib.MvPolynomial.ddSubmodule_def]
  exact span_whitenedFamilyLp_eq_map_span hexp (PaperLib.Finsupp.ddMultiIndexFinset ι S m)
    (PaperLib.Finsupp.gradedEnum (PaperLib.Finsupp.ddMultiIndexFinset ι S m)) hG

omit [DecidableEq ι] in
/-- Polynomial-chaos expansion coefficients `c_i = ∫ x, y x * ψ_i x ∂μ` relative to a
whitened monomial basis indexed by `e : κ → ι →₀ ℕ`. -/
noncomputable def pcCoeffs {κ : Type*} [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderBot κ]
    (μ : Measure (ι → ℝ)) (e : κ → ι →₀ ℕ)
    (hG : (momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)).PosDef)
    (y : (ι → ℝ) → ℝ) (i : κ) : ℝ :=
  ∫ x : ι → ℝ, y x * whitenedFamily μ (fun j z ↦ ∏ d, z d ^ e j d) hG i x ∂μ

omit [DecidableEq ι] in
/-- Definitional formula for `PaperLib.MeasureTheory.pcCoeffs`. -/
theorem pcCoeffs_def {κ : Type*} [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderBot κ]
    (μ : Measure (ι → ℝ)) (e : κ → ι →₀ ℕ)
    (hG : (momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)).PosDef)
    (y : (ι → ℝ) → ℝ) (i : κ) :
    pcCoeffs μ e hG y i =
      ∫ x : ι → ℝ, y x * whitenedFamily μ (fun j z ↦ ∏ d, z d ^ e j d) hG i x ∂μ := by
  rw [pcCoeffs]

omit [DecidableEq ι] in
/-- Polynomial-chaos expansion approximation `∑ i, c_i * ψ_i(x)` using the whitened polynomial
basis. -/
noncomputable def pcApproxFun {κ : Type*} [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderBot κ]
    (μ : Measure (ι → ℝ)) (e : κ → ι →₀ ℕ)
    (hG : (momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)).PosDef)
    (y : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i : κ, pcCoeffs μ e hG y i * whitenedFamily μ (fun j z ↦ ∏ d, z d ^ e j d) hG i x

omit [DecidableEq ι] in
/-- Definitional formula for `PaperLib.MeasureTheory.pcApproxFun`. -/
theorem pcApproxFun_def {κ : Type*} [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderBot κ]
    (μ : Measure (ι → ℝ)) (e : κ → ι →₀ ℕ)
    (hG : (momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)).PosDef)
    (y : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    pcApproxFun μ e hG y x =
      ∑ i : κ, pcCoeffs μ e hG y i * whitenedFamily μ (fun j z ↦ ∏ d, z d ^ e j d) hG i x := by
  rw [pcApproxFun]

omit [DecidableEq ι] in
/-- Algebraic `MvPolynomial ι ℝ` polynomial representing `PaperLib.MeasureTheory.pcApproxFun`. -/
noncomputable def pcApproxPoly {κ : Type*} [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderBot κ]
    (μ : Measure (ι → ℝ)) (e : κ → ι →₀ ℕ)
    (hG : (momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)).PosDef)
    (y : (ι → ℝ) → ℝ) : _root_.MvPolynomial ι ℝ :=
  ∑ i : κ, pcCoeffs μ e hG y i • PaperLib.MvPolynomial.whitenedPolyFamily μ e hG i

omit [DecidableEq ι] in
/-- Definitional formula for `PaperLib.MeasureTheory.pcApproxPoly`. -/
theorem pcApproxPoly_def {κ : Type*} [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderBot κ]
    (μ : Measure (ι → ℝ)) (e : κ → ι →₀ ℕ)
    (hG : (momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)).PosDef)
    (y : (ι → ℝ) → ℝ) :
    pcApproxPoly μ e hG y =
      ∑ i : κ, pcCoeffs μ e hG y i • PaperLib.MvPolynomial.whitenedPolyFamily μ e hG i := by
  rw [pcApproxPoly]

omit [DecidableEq ι] in
/-- Zero function has vanishing polynomial-chaos coefficients. -/
@[simp]
theorem pcCoeffs_zero {κ : Type*} [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderBot κ]
    (μ : Measure (ι → ℝ)) (e : κ → ι →₀ ℕ)
    (hG : (momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)).PosDef) (i : κ) :
    pcCoeffs μ e hG 0 i = 0 := by
  simp [pcCoeffs_def]

omit [DecidableEq ι] in
/-- Zero function has identically zero polynomial-chaos approximation. -/
@[simp]
theorem pcApproxFun_zero {κ : Type*} [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderBot κ]
    (μ : Measure (ι → ℝ)) (e : κ → ι →₀ ℕ)
    (hG : (momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)).PosDef) (x : ι → ℝ) :
    pcApproxFun μ e hG 0 x = 0 := by
  simp [pcApproxFun_def]

omit [DecidableEq ι] in
/-- Pointwise evaluation of `PaperLib.MeasureTheory.pcApproxPoly` equals
`PaperLib.MeasureTheory.pcApproxFun`. -/
@[simp]
theorem eval_pcApproxPoly {κ : Type*} [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderBot κ]
    (μ : Measure (ι → ℝ)) (e : κ → ι →₀ ℕ)
    (hG : (momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)).PosDef)
    (y : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    _root_.MvPolynomial.eval x (pcApproxPoly μ e hG y) = pcApproxFun μ e hG y x := by
  rw [pcApproxPoly_def, pcApproxFun_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.MvPolynomial.smul_eval, PaperLib.MvPolynomial.eval_whitenedPolyFamily]

omit [DecidableEq ι] in
include hexp in
/-- `pcApproxFun μ e hG y` belongs to `L²(μ)` whenever `μ` admits an exponential moment. -/
theorem memLp_pcApproxFun {κ : Type*} [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderBot κ]
    (e : κ → ι →₀ ℕ) (hG : (momentGram μ (fun j x ↦ ∏ d, x d ^ e j d)).PosDef)
    (y : (ι → ℝ) → ℝ) : MemLp (pcApproxFun μ e hG y) 2 μ := by
  have heq : pcApproxFun μ e hG y = fun x ↦ _root_.MvPolynomial.eval x (pcApproxPoly μ e hG y) := by
    ext x
    exact (eval_pcApproxPoly μ e hG y x).symm
  rw [heq]
  exact memLp_mvPolynomial_of_exists_integrable_exp hexp _

omit [DecidableEq ι] in
/-- In `Lp ℝ 2 μ`, the whitened polynomial-chaos expansion `pcApproxFun μ e hG y` equals the
orthogonal projection of `y` onto the span of the corresponding monomials. -/
theorem toLp_pcApproxFun_eq_starProjection {κ : Type*} [Fintype κ] [LinearOrder κ]
    [LocallyFiniteOrderBot κ] (s : Finset (ι →₀ ℕ)) (e : κ ≃ s)
    (hG : (momentGram μ (fun j x ↦ ∏ d, x d ^ (e j : ι →₀ ℕ) d)).PosDef)
    {y : (ι → ℝ) → ℝ} (hy : MemLp y 2 μ) :
    (memLp_pcApproxFun hexp (fun j ↦ (e j : ι →₀ ℕ)) hG y).toLp _ =
      (Submodule.map (mvPolynomialEvalLp hexp)
        (Submodule.span ℝ ((fun α : ι →₀ ℕ ↦ _root_.MvPolynomial.monomial α (1 : ℝ)) ''
          (s : Set (ι →₀ ℕ))))).starProjection (hy.toLp y) := by
  classical
  let e' : κ → ι →₀ ℕ := fun j ↦ (e j : ι →₀ ℕ)
  let hφ : ∀ j : κ, MemLp (fun x : ι → ℝ ↦ ∏ d, x d ^ e' j d) 2 μ :=
    fun j ↦ memLp_monomial_of_exists_integrable_exp hexp (e' j)
  let ψLp : κ → Lp ℝ 2 μ := fun i ↦ (memLp_whitenedFamily hφ hG i).toLp _
  have horth : Orthonormal ℝ ψLp := orthonormal_whitenedFamilyLp hφ hG
  let U : Submodule ℝ (Lp ℝ 2 μ) :=
    Submodule.map (mvPolynomialEvalLp hexp)
      (Submodule.span ℝ ((fun α : ι →₀ ℕ ↦ _root_.MvPolynomial.monomial α (1 : ℝ)) ''
        (s : Set (ι →₀ ℕ))))
  have _ : FiniteDimensional ℝ U := instFiniteDimensionalMapSpanMonomial hexp s
  have hspan_eq : U = Submodule.span ℝ (Set.range ψLp) :=
    (span_whitenedFamilyLp_eq_map_span hexp s e hG).symm
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range ψLp)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  rw [starProjection_congr hspan_eq (hy.toLp y),
    PaperLib.Orthonormal.starProjection_span_eq_sum horth (hy.toLp y)]
  apply Lp.ext
  have hL : ⇑((memLp_pcApproxFun hexp e' hG y).toLp _) =ᵐ[μ] pcApproxFun μ e' hG y :=
    (memLp_pcApproxFun hexp e' hG y).coeFn_toLp
  have hR : ⇑(∑ i : κ, ⟪ψLp i, hy.toLp y⟫ • ψLp i) =ᵐ[μ]
      fun x ↦ ∑ i : κ,
        ⟪ψLp i, hy.toLp y⟫ * whitenedFamily μ (fun j z ↦ ∏ d, z d ^ e' j d) hG i x := by
    have h1 := coeFn_sum_smul_lp μ (f := ψLp) (fun i ↦ ⟪ψLp i, hy.toLp y⟫)
    have hall : ∀ᵐ x ∂μ, ∀ i, ψLp i x =
        whitenedFamily μ (fun j z ↦ ∏ d, z d ^ e' j d) hG i x :=
      ae_all_iff.mpr fun i ↦ (memLp_whitenedFamily hφ hG i).coeFn_toLp
    filter_upwards [h1, hall] with x hx1 hxall
    rw [hx1]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (⟪ψLp i, hy.toLp y⟫ * ·) (hxall i)
  have hcoeff : ∀ i : κ, ⟪ψLp i, hy.toLp y⟫ = pcCoeffs μ e' hG y i := by
    intro i
    rw [_root_.MeasureTheory.L2.inner_def, pcCoeffs_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_whitenedFamily hφ hG i).coeFn_toLp, hy.coeFn_toLp] with x hi hyx
    rw [hi, hyx, Real.inner_apply, mul_comm]
  filter_upwards [hL, hR] with x hxL hxR
  rw [hxL, hxR, pcApproxFun_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcoeff i]

/-- **DD-GPCE `L²` orthogonal projection** of `y` onto `ddSubspaceLp hexp S m`, specialized via
`PaperLib.Finsupp.gradedEnum`. -/
theorem toLp_ddgpce_eq_starProjection [LinearOrder ι] (S m : ℕ)
    (hG : (momentGram μ (fun j : Fin (PaperLib.Finsupp.ddMultiIndexFinset ι S m).card ↦ fun x ↦
      ∏ d, x d ^ (PaperLib.Finsupp.gradedEnum
        (PaperLib.Finsupp.ddMultiIndexFinset ι S m) j : ι →₀ ℕ) d)).PosDef)
    {y : (ι → ℝ) → ℝ} (hy : MemLp y 2 μ) :
    (memLp_pcApproxFun hexp (fun j ↦
      (PaperLib.Finsupp.gradedEnum
        (PaperLib.Finsupp.ddMultiIndexFinset ι S m) j : ι →₀ ℕ)) hG y).toLp _ =
      (ddSubspaceLp hexp S m).starProjection (hy.toLp y) := by
  have h := toLp_pcApproxFun_eq_starProjection hexp (PaperLib.Finsupp.ddMultiIndexFinset ι S m)
    (PaperLib.Finsupp.gradedEnum (PaperLib.Finsupp.ddMultiIndexFinset ι S m)) hG hy
  have hsub : Submodule.map (mvPolynomialEvalLp hexp)
      (Submodule.span ℝ ((fun α : ι →₀ ℕ ↦ _root_.MvPolynomial.monomial α (1 : ℝ)) ''
        (PaperLib.Finsupp.ddMultiIndexFinset ι S m : Set (ι →₀ ℕ)))) = ddSubspaceLp hexp S m := by
    rw [ddSubspaceLp_def, PaperLib.MvPolynomial.ddSubmodule_def]
  exact h.trans (starProjection_congr hsub (hy.toLp y))

include hexp in
/-- **Polynomial exactness of DD-GPCE**: when `y = MvPolynomial.eval · p` with
`p ∈ PaperLib.MvPolynomial.ddSubmodule ι S m`, `ddSubspaceLp hexp S m` reproduces `y` identically
on `L²(μ)`, and when additionally `μ ≠ 0` and `μ ≪ volume`, `pcApproxFun` agrees pointwise
everywhere with `y`. -/
theorem ddgpceApproxFun_eq_of_mem_ddSubmodule [LinearOrder ι] (S m : ℕ)
    (hμ_ne : μ ≠ 0) (hμ_ac : μ ≪ volume)
    (hG : (momentGram μ (fun j : Fin (PaperLib.Finsupp.ddMultiIndexFinset ι S m).card ↦ fun x ↦
      ∏ d, x d ^ (PaperLib.Finsupp.gradedEnum
        (PaperLib.Finsupp.ddMultiIndexFinset ι S m) j : ι →₀ ℕ) d)).PosDef)
    {p : _root_.MvPolynomial ι ℝ} (hp : p ∈ PaperLib.MvPolynomial.ddSubmodule ι S m) (x : ι → ℝ) :
    pcApproxFun μ (fun j ↦ (PaperLib.Finsupp.gradedEnum
      (PaperLib.Finsupp.ddMultiIndexFinset ι S m) j : ι →₀ ℕ))
      hG (fun z ↦ _root_.MvPolynomial.eval z p) x = _root_.MvPolynomial.eval x p := by
  let e' : Fin (PaperLib.Finsupp.ddMultiIndexFinset ι S m).card → ι →₀ ℕ :=
    fun j ↦ (PaperLib.Finsupp.gradedEnum (PaperLib.Finsupp.ddMultiIndexFinset ι S m) j : ι →₀ ℕ)
  let hy := memLp_mvPolynomial_of_exists_integrable_exp hexp p
  have hmem : hy.toLp _ ∈ ddSubspaceLp hexp S m := by
    rw [ddSubspaceLp_def]
    exact ⟨p, hp, rfl⟩
  have hproj : (memLp_pcApproxFun hexp e' hG (fun z ↦ _root_.MvPolynomial.eval z p)).toLp _ =
      hy.toLp _ := by
    rw [toLp_ddgpce_eq_starProjection hexp S m hG hy,
      Submodule.starProjection_eq_self_iff.mpr hmem]
  have hae : pcApproxFun μ e' hG (fun z ↦ _root_.MvPolynomial.eval z p) =ᵐ[μ]
      fun z ↦ _root_.MvPolynomial.eval z p := by
    have hcoe := Lp.ext_iff.mp hproj
    have hL := (memLp_pcApproxFun hexp e' hG (fun z ↦ _root_.MvPolynomial.eval z p)).coeFn_toLp
    have hR := hy.coeFn_toLp
    filter_upwards [hcoe, hL, hR] with z hzc hzL hzR
    rw [← hzL, hzc, hzR]
  have hdiff_ae : (fun z : ι → ℝ ↦ _root_.MvPolynomial.eval z
      (pcApproxPoly μ e' hG (fun w ↦ _root_.MvPolynomial.eval w p) - p)) =ᵐ[μ] 0 := by
    filter_upwards [hae] with z hz
    simp only [map_sub, eval_pcApproxPoly, Pi.zero_apply, sub_eq_zero]
    exact hz
  have hdiff0 := (mvPolynomial_eval_eq_zero_ae_iff hμ_ne hμ_ac _).mp hdiff_ae
  have heq := congrArg (_root_.MvPolynomial.eval x) (sub_eq_zero.mp hdiff0)
  simpa only [eval_pcApproxPoly] using heq

/-- **Mean-square (`L²`) convergence of regular GPCE**: for every `fLp : Lp ℝ 2 μ`, its GPCE
orthogonal projections `(totalDegSubspaceLp hexp m).starProjection fLp` converge to `fLp` in
`Lp ℝ 2 μ` as `m → ∞`. -/
theorem tendsto_gpceProj_Lp (fLp : Lp ℝ 2 μ) :
    Tendsto (fun m : ℕ ↦ (totalDegSubspaceLp hexp m).starProjection fLp) atTop (𝓝 fLp) :=
  Submodule.starProjection_tendsto_self (totalDegSubspaceLp hexp)
    (totalDegSubspaceLp_mono hexp) fLp
    (le_of_eq (iSup_totalDegSubspaceLp_topologicalClosure_eq_top hexp).symm)

private lemma norm_sub_starProjection_le_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U V : Submodule ℝ E}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (hUV : U ≤ V) (x : E) :
    ‖x - V.starProjection x‖ ≤ ‖x - U.starProjection x‖ := by
  rw [V.starProjection_minimal x]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    (⟨U.starProjection x, hUV (U.starProjection_apply_mem x)⟩ : V)

/-- **Mean-square (`L²`) convergence of DD-GPCE**: for any schedules `S m : ℕ → ℕ` such that
`min (S k) (m k) → ∞`, the DD-GPCE orthogonal projections
`(ddSubspaceLp hexp (S k) (m k)).starProjection fLp` converge to `fLp` in `Lp ℝ 2 μ`. -/
theorem tendsto_ddgpceProj_Lp {S m : ℕ → ℕ}
    (hmin : Tendsto (fun k ↦ min (S k) (m k)) atTop atTop) (fLp : Lp ℝ 2 μ) :
    Tendsto (fun k ↦ (ddSubspaceLp hexp (S k) (m k)).starProjection fLp) atTop (𝓝 fLp) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp ((tendsto_gpceProj_Lp hexp fLp).comp hmin))
  have hle : totalDegSubspaceLp hexp (min (S k) (m k)) ≤ ddSubspaceLp hexp (S k) (m k) := by
    rw [← ddSubspaceLp_eq_totalDegSubspaceLp_of_le hexp (min_le_left (S k) (m k))]
    exact ddSubspaceLp_mono_right hexp (S k) (min_le_right (S k) (m k))
  dsimp only [Function.comp_def]
  rw [norm_sub_rev, norm_sub_rev _ fLp]
  exact norm_sub_starProjection_le_of_le hle fLp

end WhitenedSpansAndApproximation

section ProbabilitySpaceLifting

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} {X : Ω → ι → ℝ}

/-- **`L²(P)` convergence of DD-GPCE** on an abstract probability space `(Ω, P)` for any
`y ∈ L²(P.map X)` whenever `min (S k) (m k) → ∞`. -/
theorem tendsto_rv_ddgpce_Lp (hX : Measurable X)
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) (P.map X))
    {S m : ℕ → ℕ} (hmin : Tendsto (fun k ↦ min (S k) (m k)) atTop atTop)
    {y : (ι → ℝ) → ℝ} (hy : MemLp y 2 (P.map X)) :
    let hmp : MeasurePreserving X P (P.map X) := { measurable := hX, map_eq := rfl }
    Tendsto (fun k ↦ Lp.compMeasurePreserving X hmp
      ((ddSubspaceLp hexp (S k) (m k)).starProjection (hy.toLp y)))
      atTop (𝓝 (Lp.compMeasurePreserving X hmp (hy.toLp y))) := by
  intro hmp
  have hcont : Continuous (Lp.compMeasurePreserving (E := ℝ) (p := 2) X hmp) :=
    (Lp.isometry_compMeasurePreserving hmp).continuous
  exact (hcont.tendsto _).comp (tendsto_ddgpceProj_Lp hexp hmin (hy.toLp y))

/-- **Convergence in probability (`TendstoInMeasure`) of DD-GPCE** along any schedule with
`min (S k) (m k) → ∞`, for any polynomial-basis family `(yApprox k)` matching the orthogonal
projections on `ddSubspaceLp hexp (S k) (m k)` (in particular `pcApproxFun`). -/
theorem tendstoInMeasure_rv_ddgpce (hX : Measurable X)
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) (P.map X))
    {S m : ℕ → ℕ} (hmin : Tendsto (fun k ↦ min (S k) (m k)) atTop atTop)
    {y : (ι → ℝ) → ℝ} (hy : MemLp y 2 (P.map X))
    {yApprox : ℕ → (ι → ℝ) → ℝ}
    (hyA : ∀ k, MemLp (yApprox k) 2 (P.map X))
    (hproj : ∀ k, (hyA k).toLp (yApprox k) =
      (ddSubspaceLp hexp (S k) (m k)).starProjection (hy.toLp y)) :
    TendstoInMeasure P (fun k ω ↦ yApprox k (X ω)) atTop (fun ω ↦ y (X ω)) := by
  let hmp : MeasurePreserving X P (P.map X) := { measurable := hX, map_eq := rfl }
  have hLp := tendsto_rv_ddgpce_Lp hX hexp hmin hy
  have hmeas := tendstoInMeasure_of_tendsto_Lp hLp
  refine hmeas.congr (fun k ↦ ?_) ?_
  · rw [← hproj k, Lp.toLp_compMeasurePreserving]
    exact (hyA k |>.comp_measurePreserving hmp).coeFn_toLp
  · rw [Lp.toLp_compMeasurePreserving]
    exact (hy.comp_measurePreserving hmp).coeFn_toLp

/-- **Convergence in distribution (`TendstoInDistribution`) of DD-GPCE** along any schedule with
`min (S k) (m k) → ∞`. -/
theorem tendstoInDistribution_rv_ddgpce [IsProbabilityMeasure P] (hX : Measurable X)
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) (P.map X))
    {S m : ℕ → ℕ} (hmin : Tendsto (fun k ↦ min (S k) (m k)) atTop atTop)
    {y : (ι → ℝ) → ℝ} (hy : MemLp y 2 (P.map X))
    {yApprox : ℕ → (ι → ℝ) → ℝ}
    (hyA : ∀ k, MemLp (yApprox k) 2 (P.map X))
    (hproj : ∀ k, (hyA k).toLp (yApprox k) =
      (ddSubspaceLp hexp (S k) (m k)).starProjection (hy.toLp y)) :
    TendstoInDistribution (fun k ω ↦ yApprox k (X ω)) atTop (fun ω ↦ y (X ω))
      (fun _ ↦ P) P := by
  refine (tendstoInMeasure_rv_ddgpce hX hexp hmin hy hyA hproj).tendstoInDistribution fun k ↦ ?_
  exact ((hyA k).aestronglyMeasurable.comp_quasiMeasurePreserving
    ⟨hX.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩).aemeasurable

/-- **`L²`, in-measure, and in-distribution convergence of regular GPCE** on `(Ω, P)` as `m → ∞`.
-/
theorem tendsto_gpce_L2_measure_distribution [IsProbabilityMeasure P] (hX : Measurable X)
    (hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) (P.map X))
    {y : (ι → ℝ) → ℝ} (hy : MemLp y 2 (P.map X))
    {yApprox : ℕ → (ι → ℝ) → ℝ}
    (hyA : ∀ m, MemLp (yApprox m) 2 (P.map X))
    (hproj : ∀ m, (hyA m).toLp (yApprox m) =
      (totalDegSubspaceLp hexp m).starProjection (hy.toLp y)) :
    TendstoInMeasure P (fun m ω ↦ yApprox m (X ω)) atTop (fun ω ↦ y (X ω)) ∧
      TendstoInDistribution (fun m ω ↦ yApprox m (X ω)) atTop (fun ω ↦ y (X ω))
        (fun _ ↦ P) P := by
  have hproj' : ∀ m, (hyA m).toLp (yApprox m) =
      (ddSubspaceLp hexp m m).starProjection (hy.toLp y) := fun m ↦ by
    rw [hproj m]
    exact starProjection_congr (ddSubspaceLp_eq_totalDegSubspaceLp_of_le hexp le_rfl).symm
      (hy.toLp y)
  have hmin : Tendsto (fun m : ℕ ↦ min m m) atTop atTop := by
    simp only [min_self]
    exact tendsto_id
  exact ⟨tendstoInMeasure_rv_ddgpce hX hexp hmin hy hyA hproj',
    tendstoInDistribution_rv_ddgpce hX hexp hmin hy hyA hproj'⟩

end ProbabilitySpaceLifting

section CompletenessWitness

/-- Non-vacuity and completeness witness on `[0, 1]²`: the product uniform measure admits
exponential moments of all orders and orthogonal completeness `(⨆ m, ddSubspaceLp hexp m m)ᗮ = ⊥`.
-/
private theorem unitSquare_ddgpce_completeness_witness :
    let μsq : Measure (Fin 2 → ℝ) :=
      Measure.pi fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
    ∃ hexp : ∃ α : ℝ, 0 < α ∧ Integrable (fun x ↦ Real.exp (α * ‖x‖)) μsq,
      (⨆ m : ℕ, ddSubspaceLp hexp m m).topologicalClosure = ⊤ := by
  intro μsq
  have huniv : μsq Set.univ = 1 := by
    have hpi : (Set.univ.pi fun _ : Fin 2 ↦ (Set.univ : Set ℝ)) = Set.univ := by ext; simp
    rw [← hpi, Measure.pi_pi]
    simp
  have _ : IsFiniteMeasure μsq := ⟨by simp [huniv]⟩
  let K : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsupp : μsq Kᶜ = 0 := by
    have hsq1 : μsq K = 1 := by
      rw [Measure.pi_pi]
      simp [Measure.restrict_apply measurableSet_Icc]
    have hm : MeasurableSet K := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    rw [measure_compl hm (by rw [hsq1]; exact ENNReal.one_ne_top), huniv, hsq1, tsub_self]
  obtain ⟨α, ha, hint⟩ := exists_integrable_exp_of_compact_support hK hsupp
  exact ⟨⟨α, ha, hint⟩, iSup_ddSubspaceLp_topologicalClosure_eq_top ⟨α, ha, hint⟩⟩

end CompletenessWitness

end MeasureTheory

end PaperLib
