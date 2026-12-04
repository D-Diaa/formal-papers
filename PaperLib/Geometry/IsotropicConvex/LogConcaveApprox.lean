module

public import PaperLib.Geometry.IsotropicConvex.SteinKernel

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Convolution.Density
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Smooth Strictly Convex Domains and Log-Concave Approximation Reduction

Coordinate-free, 100% theory (under standard Lean axioms) of smooth strictly convex bounded domains
(`Convex.IsSmoothStrictlyConvexDomain`) and the Gaussian-convolution plus ball-truncation
approximation reduction (`MeasureTheory.IsLogConcaveMeasure.variance_norm_sq_le_of_smooth_ball`)
reducing thin-shell quadratic variance bounds for arbitrary centered log-concave probability
measures on finite-dimensional real inner product spaces $E$ to centered measures with smooth
log-concave densities $\mathrm{e}^{-V}$ restricted to Euclidean balls.

## Main declarations

- **Smooth strictly convex bounded domains (`Convex`)**:
  `Convex.IsSmoothStrictlyConvexDomain`, `Convex.isSmoothStrictlyConvexDomain_def`,
  `Convex.isSmoothStrictlyConvexDomain_iff`, `Convex.IsSmoothStrictlyConvexDomain.isOpen`,
  `Convex.IsSmoothStrictlyConvexDomain.convex`, `Convex.IsSmoothStrictlyConvexDomain.nonempty`,
  `Convex.IsSmoothStrictlyConvexDomain.isBounded`,
  `Convex.IsSmoothStrictlyConvexDomain.isCompact_closure`,
  `Convex.isSmoothStrictlyConvexDomain_ball`,
  `Convex.not_isSmoothStrictlyConvexDomain_empty`,
  `Convex.not_isSmoothStrictlyConvexDomain_univ`.
- **Log-concave approximation reduction (`MeasureTheory`)**:
  `MeasureTheory.IsLogConcaveMeasure.variance_norm_sq_le_of_smooth_ball`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Convolution ENNReal Nat Pointwise RealInnerProductSpace

/-! ### 1. Smooth Strictly Convex Bounded Domains -/

namespace Convex

section SmoothStrictlyConvexDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A subset $K \subseteq E$ of a finite-dimensional real inner product space is a **smooth
strictly convex bounded domain** if $K$ is open, convex, nonempty, and bounded, and admits a
$C^\infty$ defining function $\rho \colon E \to \mathbb{R}$ with $K = \{\rho < 0\}$,
$\partial K = \{\rho = 0\}$, nonvanishing gradient on $\partial K$, and strictly positive-definite
second Fréchet derivative on $\overline{K}$. -/
def IsSmoothStrictlyConvexDomain (K : Set E) : Prop :=
  IsOpen K ∧ Convex ℝ K ∧ K.Nonempty ∧ Bornology.IsBounded K ∧
    ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧
      K = {x : E | ρ x < 0} ∧
      frontier K = {x : E | ρ x = 0} ∧
      (∀ x ∈ frontier K, gradient ρ x ≠ 0) ∧
      (∀ x ∈ closure K, ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ρ) x v v)

/-- Definitional unfolding of `Convex.IsSmoothStrictlyConvexDomain`. -/
theorem isSmoothStrictlyConvexDomain_def (K : Set E) :
    IsSmoothStrictlyConvexDomain K ↔
      IsOpen K ∧ Convex ℝ K ∧ K.Nonempty ∧ Bornology.IsBounded K ∧
        ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧
          K = {x : E | ρ x < 0} ∧
          frontier K = {x : E | ρ x = 0} ∧
          (∀ x ∈ frontier K, gradient ρ x ≠ 0) ∧
          (∀ x ∈ closure K, ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ρ) x v v) :=
  Iff.rfl

@[simp, grind =]
theorem isSmoothStrictlyConvexDomain_iff {K : Set E} :
    IsSmoothStrictlyConvexDomain K ↔
      IsOpen K ∧ Convex ℝ K ∧ K.Nonempty ∧ Bornology.IsBounded K ∧
        ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧
          K = {x : E | ρ x < 0} ∧
          frontier K = {x : E | ρ x = 0} ∧
          (∀ x ∈ frontier K, gradient ρ x ≠ 0) ∧
          (∀ x ∈ closure K, ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ρ) x v v) :=
  Iff.rfl

/-- Every `IsSmoothStrictlyConvexDomain` is open. -/
theorem IsSmoothStrictlyConvexDomain.isOpen {K : Set E} (hK : IsSmoothStrictlyConvexDomain K) :
    IsOpen K := hK.1

/-- Every `IsSmoothStrictlyConvexDomain` is convex. -/
theorem IsSmoothStrictlyConvexDomain.convex {K : Set E} (hK : IsSmoothStrictlyConvexDomain K) :
    Convex ℝ K := hK.2.1

/-- Every `IsSmoothStrictlyConvexDomain` is nonempty. -/
theorem IsSmoothStrictlyConvexDomain.nonempty {K : Set E} (hK : IsSmoothStrictlyConvexDomain K) :
    K.Nonempty := hK.2.2.1

/-- Every `IsSmoothStrictlyConvexDomain` is bounded. -/
theorem IsSmoothStrictlyConvexDomain.isBounded {K : Set E} (hK : IsSmoothStrictlyConvexDomain K) :
    Bornology.IsBounded K := hK.2.2.2.1

/-- The closure of every `IsSmoothStrictlyConvexDomain` is compact. -/
theorem IsSmoothStrictlyConvexDomain.isCompact_closure {K : Set E}
    (hK : IsSmoothStrictlyConvexDomain K) : IsCompact (closure K) :=
  hK.isBounded.isCompact_closure

/-- Positive witness: every open Euclidean ball `Metric.ball c R` (`R > 0`) in a
finite-dimensional real inner product space is a smooth strictly convex bounded domain, witnessed
by the quadratic defining function $\rho(x) = \|x - c\|^2 - R^2$. -/
theorem isSmoothStrictlyConvexDomain_ball (c : E) {R : ℝ} (hR : 0 < R) :
    IsSmoothStrictlyConvexDomain (Metric.ball c R) := by
  have hfd_sub : ∀ x : E,
      HasFDerivAt (fun y : E ↦ ‖y - c‖ ^ 2 - R ^ 2) ((2 : ℝ) • innerSL ℝ (x - c)) x := fun x ↦
    (((hasFDerivAt_id x).sub_const c).norm_sq.sub_const (R ^ 2)).congr_fderiv
      (by ext v; simp [two_smul])
  refine ⟨Metric.isOpen_ball, convex_ball c R, ⟨c, Metric.mem_ball_self hR⟩,
    Metric.isBounded_ball, fun x ↦ ‖x - c‖ ^ 2 - R ^ 2, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const
  · ext x; simp only [Metric.mem_ball, dist_eq_norm, mem_ofPred_eq, sub_lt_zero]
    exact ⟨fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero,
      fun h ↦ lt_of_pow_lt_pow_left₀ 2 hR.le h⟩
  · rw [frontier_ball c hR.ne']; ext x
    simp only [Metric.mem_sphere, dist_eq_norm, mem_ofPred_eq, sub_eq_zero]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (sq_eq_sq₀ (norm_nonneg _) hR.le).mp h⟩
  · have hgrad : ∀ x : E, gradient (fun y : E ↦ ‖y - c‖ ^ 2 - R ^ 2) x = (2 : ℝ) • (x - c) :=
      fun x ↦ HasGradientAt.gradient <| hasGradientAt_iff_hasFDerivAt.mpr <|
        (hfd_sub x).congr_fderiv (by ext v; simp)
    rw [frontier_ball c hR.ne']; intro x hx; rw [hgrad x]
    refine smul_ne_zero two_ne_zero fun h0 ↦ hR.ne ?_
    have hnorm : ‖x - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
    rwa [h0, norm_zero] at hnorm
  · have hf1 : fderiv ℝ (fun y : E ↦ ‖y - c‖ ^ 2 - R ^ 2) =
        fun y : E ↦ (2 : ℝ) • innerSL ℝ y - (2 : ℝ) • innerSL ℝ c := by
      ext y v; rw [(hfd_sub y).fderiv]
      simp only [sub_apply, smul_apply, innerSL_apply_apply, inner_sub_left, smul_eq_mul]; ring
    intro x _ v hv
    have hf2 : HasFDerivAt (fderiv ℝ (fun y : E ↦ ‖y - c‖ ^ 2 - R ^ 2))
        ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) x := by
      rw [hf1]
      simpa using (((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).hasFDerivAt (x := x)).sub_const
        ((2 : ℝ) • innerSL ℝ c)
    rw [hf2.fderiv, show (((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) v) v = 2 * ‖v‖ ^ 2 by
      simp [smul_apply]]
    exact mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hv))

/-- Negative witness: the empty set is not a smooth strictly convex bounded domain. -/
theorem not_isSmoothStrictlyConvexDomain_empty :
    ¬ IsSmoothStrictlyConvexDomain (∅ : Set E) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- Negative witness: on a nontrivial space, `Set.univ` is not a smooth strictly convex bounded
domain. -/
theorem not_isSmoothStrictlyConvexDomain_univ [Nontrivial E] :
    ¬ IsSmoothStrictlyConvexDomain (Set.univ : Set E) := by
  intro h
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp h.isBounded
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (max R 0 + 1) / ‖v‖
  have ht_pos : 0 < t := div_pos (by positivity) hv_pos
  have hmem := hR (mem_univ (t • v))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
    div_mul_cancel₀ _ hv_pos.ne'] at hmem
  linarith [le_max_left R 0]

end SmoothStrictlyConvexDomain

end Convex

/-! ### 2. Gaussian-Convolution and Ball-Truncation Reduction for Log-Concave Measures -/

namespace MeasureTheory

/-! #### 2a. Norm, Hilbert--Schmidt, and Variance Limit Helpers -/

section NormHelpers

variable {E : Type*} [NormedAddCommGroup E]

private lemma norm_add_pow_four_le (x y : E) :
    ‖x + y‖ ^ 4 ≤ 16 * (‖x‖ ^ 4 + ‖y‖ ^ 4) := by
  have h1 : ‖x + y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    have := norm_add_le x y; linarith [le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖]
  calc ‖x + y‖ ^ 4 ≤ (2 * max ‖x‖ ‖y‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h1 4
    _ = 16 * (max ‖x‖ ‖y‖) ^ 4 := by ring
    _ ≤ 16 * (‖x‖ ^ 4 + ‖y‖ ^ 4) := by
        rcases le_total ‖x‖ ‖y‖ with h | h
        · rw [max_eq_right h]; nlinarith [pow_nonneg (norm_nonneg x) 4]
        · rw [max_eq_left h]; nlinarith [pow_nonneg (norm_nonneg y) 4]

private lemma norm_sub_pow_four_le (x y : E) :
    ‖x - y‖ ^ 4 ≤ 16 * (‖x‖ ^ 4 + ‖y‖ ^ 4) := by
  simpa [sub_eq_add_neg] using norm_add_pow_four_le x (-y)

private def gaussKernel (d : ℕ) (ε : ℝ) (z : E) : ℝ :=
  (2 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * ε ^ 2))

private lemma gaussKernel_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) (z : E) : 0 < gaussKernel d ε z := by
  unfold gaussKernel; positivity

end NormHelpers

section HSHelpers

private lemma tendsto_finset_sum_nhds {ι α : Type*} {l : Filter ι} (s : Finset α)
    {f : α → ι → ℝ} {g : α → ℝ} (h : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma hsNormSq_eq_sum_inner_sq (A : E →ₗ[ℝ] E) :
    A.hsNormSq =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ⟪A (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E j⟫ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [A.hsNormSq_eq_sum_sq_basis b]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa [real_inner_comm] using (b.sum_sq_inner_right (A (b i))).symm

private lemma tendsto_hsNormSq_of_tendsto_inner {ι : Type*} {l : Filter ι}
    {A : ι → E →ₗ[ℝ] E} {B : E →ₗ[ℝ] E}
    (h : ∀ u v : E, Tendsto (fun k ↦ ⟪A k u, v⟫) l (𝓝 ⟪B u, v⟫)) :
    Tendsto (fun k ↦ (A k).hsNormSq) l (𝓝 B.hsNormSq) := by
  simp_rw [hsNormSq_eq_sum_inner_sq]
  exact tendsto_finset_sum_nhds _ fun _ _ ↦ tendsto_finset_sum_nhds _ fun _ _ ↦ (h _ _).pow 2

end HSHelpers

section KernelSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiff_gaussKernel (d : ℕ) (ε : ℝ) : ContDiff ℝ ∞ (gaussKernel (E := E) d ε) := by
  have h1 : gaussKernel (E := E) d ε = fun z : E ↦
      (2 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(2 * ε ^ 2)⁻¹ * ‖z‖ ^ 2) := by
    ext z; simp only [gaussKernel]; congr 2; ring
  rw [h1]
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))

private lemma logConcave_ofReal_gaussKernel (d : ℕ) (ε : ℝ) :
    TauCeti.LogConcave (fun z : E ↦ ENNReal.ofReal (gaussKernel d ε z)) := by
  have h1 : (fun z : E ↦ ENNReal.ofReal (gaussKernel d ε z)) =
      (fun _ : E ↦ ENNReal.ofReal ((2 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2))) *
      (fun z : E ↦ ENNReal.ofReal (Real.exp (-(2 * ε ^ 2)⁻¹ * ‖z‖ ^ 2))) := by
    ext z; rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), gaussKernel]
    congr 3; ring
  rw [h1]
  exact (TauCeti.logConcave_const _).mul
    (TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (by positivity))

end KernelSmooth

section VarianceHelpers

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

private lemma variance_norm_sq_eq_sub {ν : Measure E} [IsProbabilityMeasure ν]
    (h4 : Integrable (fun x : E ↦ ‖x‖ ^ 4) ν) :
    variance (fun x : E ↦ ‖x‖ ^ 2) ν = (∫ x, ‖x‖ ^ 4 ∂ν) - (∫ x, ‖x‖ ^ 2 ∂ν) ^ 2 := by
  have h2cont : Continuous (fun x : E ↦ ‖x‖ ^ 2) := by fun_prop
  have hmem : MemLp (fun x : E ↦ ‖x‖ ^ 2) 2 ν := by
    rw [← integrable_norm_rpow_iff h2cont.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top]
    exact h4.congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _)]; ring)
  rw [variance_eq_sub hmem]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [Pi.pow_apply]; ring)

end VarianceHelpers

section LogConcaveApprox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_two_id_of_integrable_norm_sq {ν : Measure E}
    (h2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) ν) : MemLp (id : E → E) 2 ν := by
  rw [← integrable_norm_rpow_iff aestronglyMeasurable_id two_ne_zero ENNReal.ofNat_ne_top]
  exact h2.congr (ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofNat])

private lemma variance_norm_sq_le_of_quartic_tendsto {C : ℝ} {μn : ℕ → Measure E} {ν : Measure E}
    (hprob_n : ∀ n, IsProbabilityMeasure (μn n)) (hν_lc : IsLogConcaveMeasure ν)
    (hstep : ∀ n,
      variance (fun z : E ↦ ‖z‖ ^ 2) (μn n) ≤ C * (measureCovarianceOp (μn n)).hsNormSq)
    (htend : ∀ (G : E → ℝ) {M₀ : ℝ}, Continuous G → 0 ≤ M₀ →
      (∀ z : E, |G z| ≤ M₀ * (1 + ‖z‖ ^ 4)) →
      (∀ n : ℕ, Integrable G (μn n)) ∧
        Tendsto (fun n : ℕ ↦ ∫ z, G z ∂μn n) atTop (𝓝 (∫ z, G z ∂ν))) :
    variance (fun z : E ↦ ‖z‖ ^ 2) ν ≤ C * (measureCovarianceOp ν).hsNormSq := by
  have _ := hν_lc.isProbabilityMeasure
  have hsq_le (z : E) : ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 4 := by
    nlinarith [sq_nonneg (‖z‖ ^ 2 - 1), sq_nonneg ‖z‖]
  obtain ⟨hint2, htend_m2⟩ := htend (fun z ↦ ‖z‖ ^ 2) (by fun_prop) zero_le_one
    (fun z ↦ by rw [abs_of_nonneg (sq_nonneg _), one_mul]; exact hsq_le z)
  obtain ⟨hint4, htend_m4⟩ := htend (fun z ↦ ‖z‖ ^ 4) (by fun_prop) zero_le_one
    (fun z ↦ by rw [abs_of_nonneg (pow_nonneg (norm_nonneg z) 4)]; linarith)
  have htend_var : Tendsto (fun n ↦ variance (fun z : E ↦ ‖z‖ ^ 2) (μn n))
      atTop (𝓝 (variance (fun z : E ↦ ‖z‖ ^ 2) ν)) := by
    have hvar_n : (fun n ↦ variance (fun z : E ↦ ‖z‖ ^ 2) (μn n)) =
        fun n ↦ (∫ z, ‖z‖ ^ 4 ∂μn n) - (∫ z, ‖z‖ ^ 2 ∂μn n) ^ 2 := funext fun n ↦ by
      have _ := hprob_n n
      exact variance_norm_sq_eq_sub (hint4 n)
    rw [hvar_n, variance_norm_sq_eq_sub (hν_lc.integrable_norm_pow 4)]
    exact htend_m4.sub (htend_m2.pow 2)
  have htend_hs : Tendsto (fun n ↦ (measureCovarianceOp (μn n)).hsNormSq)
      atTop (𝓝 (measureCovarianceOp ν).hsNormSq) := by
    refine tendsto_hsNormSq_of_tendsto_inner fun u v ↦ ?_
    obtain ⟨_, ht_uv⟩ := htend (fun z ↦ ⟪z, u⟫ * ⟪z, v⟫) (M₀ := ‖u‖ * ‖v‖)
      (by fun_prop) (by positivity) fun z ↦ by
        rw [abs_mul]
        calc |⟪z, u⟫| * |⟪z, v⟫| ≤ (‖z‖ * ‖u‖) * (‖z‖ * ‖v‖) :=
              mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
                (abs_nonneg _) (by positivity)
          _ = ‖u‖ * ‖v‖ * ‖z‖ ^ 2 := by ring
          _ ≤ ‖u‖ * ‖v‖ * (1 + ‖z‖ ^ 4) :=
              mul_le_mul_of_nonneg_left (hsq_le z) (by positivity)
    have hcov_n : (fun n ↦ ⟪measureCovarianceOp (μn n) u, v⟫) =
        fun n ↦ ∫ z, ⟪z, u⟫ * ⟪z, v⟫ ∂μn n :=
      funext fun n ↦ inner_measureCovarianceOp (memLp_two_id_of_integrable_norm_sq (hint2 n)) u v
    rw [hcov_n, inner_measureCovarianceOp (hν_lc.memLp_id_nat 2) u v]
    exact ht_uv
  exact le_of_tendsto_of_tendsto htend_var (tendsto_const_nhds.mul htend_hs)
    (Eventually.of_forall hstep)

/-! #### 2b. Step A (Gaussian Convolution Regularization) -/

private lemma integrable_gaussKernel {ε : ℝ} (hε : 0 < ε) :
    Integrable (gaussKernel (E := E) (Module.finrank ℝ E) ε) volume := by
  set d : ℕ := Module.finrank ℝ E
  set α : ℝ := (2 * ε ^ 2)⁻¹
  have hα : 0 < α := by positivity
  set c : ℝ := (2 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) * Real.exp α
  refine ((TauCeti.integrable_exp_neg_mul_norm (volume : Measure E) hα).const_mul c).mono'
    (contDiff_gaussKernel d ε).continuous.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (gaussKernel_pos d hε z).le]
  simp only [gaussKernel, c, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
  have hsq : ‖z‖ - 1 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
  rw [show -‖z‖ ^ 2 / (2 * ε ^ 2) = -α * ‖z‖ ^ 2 by simp only [α]; ring]
  nlinarith

private lemma exists_integrable_bound_iteratedFDeriv_gaussKernel {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ ψ : E → ℝ, Integrable ψ volume ∧
      ∀ z h : E, ‖h‖ ≤ 1 →
        ‖iteratedFDeriv ℝ n (gaussKernel (Module.finrank ℝ E) ε) (z + h)‖ ≤ ψ z := by
  set d : ℕ := Module.finrank ℝ E
  set α : ℝ := (2 * ε ^ 2)⁻¹
  have hα : 0 < α := by positivity
  set c : ℝ := (2 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2)
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  set q : E → ℝ := fun w ↦ -α * ‖w‖ ^ 2
  have hq : q.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (-α)).mul (Function.hasTemperateGrowth_norm_sq E)
  obtain ⟨k, C₁, hC₁, h₁⟩ := hq.norm_iteratedFDeriv_le_uniform n
  set m : ℕ := k * n
  set K₀ : ℝ := n ! * (1 + C₁) ^ n * (m ! / (α / 2 / 2) ^ m * Real.exp (α / 2))
  set M : ℝ := c * K₀ * Real.exp α
  refine ⟨fun z ↦ M * Real.exp (-(α / 2 * ‖z‖)),
    (TauCeti.integrable_exp_neg_mul_norm (volume : Measure E) (half_pos hα)).const_mul M,
    fun z h hh ↦ ?_⟩
  set w : E := z + h
  have hg_eq : gaussKernel (E := E) d ε = c • (Real.exp ∘ q) := by
    ext u; simp only [gaussKernel, Pi.smul_apply, Function.comp_apply, q, smul_eq_mul, c, α]
    congr 2; ring
  have hD : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i q w‖ ≤ ((1 + C₁) * (1 + ‖w‖) ^ k) ^ i := fun i hi hin ↦
    calc ‖iteratedFDeriv ℝ i q w‖ ≤ C₁ * (1 + ‖w‖) ^ k := h₁ i hin w
      _ ≤ (1 + C₁) * (1 + ‖w‖) ^ k := by gcongr; linarith
      _ ≤ _ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
          (one_le_pow₀ (by linarith [norm_nonneg w]))) (by omega)
  have hexpD : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i Real.exp (q w)‖ ≤ Real.exp (q w) := fun i _ ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hcomp := norm_iteratedFDeriv_comp_le Real.contDiff_exp hq.1 (mod_cast le_top) w hexpD hD
  have hsplit : Real.exp (q w) * ((1 + C₁) * (1 + ‖w‖) ^ k) ^ n =
      (1 + C₁) ^ n * ((1 + ‖w‖) ^ m * Real.exp (-(α / 2 * ‖w‖ ^ 2))) *
        Real.exp (-(α / 2) * ‖w‖ ^ 2) := by
    rw [show Real.exp (q w) = Real.exp (-(α / 2 * ‖w‖ ^ 2)) * Real.exp (-(α / 2) * ‖w‖ ^ 2) by
      rw [← Real.exp_add]; congr 1; simp only [q]; ring, mul_pow, ← pow_mul]
    ring
  have hpoly : (1 + ‖w‖) ^ m * Real.exp (-(α / 2 * ‖w‖ ^ 2)) ≤
      m ! / (α / 2 / 2) ^ m * Real.exp (α / 2) := by
    simpa [neg_mul] using TauCeti.one_add_pow_mul_exp_neg_mul_sq_le (half_pos hα) m
  have hshift : Real.exp (-(α / 2) * ‖w‖ ^ 2) ≤ Real.exp α * Real.exp (-(α / 2 * ‖z‖)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hzw : ‖z‖ ≤ ‖w‖ + 1 := by
      calc ‖z‖ = ‖w - h‖ := by simp [w]
        _ ≤ ‖w‖ + ‖h‖ := norm_sub_le w h
        _ ≤ ‖w‖ + 1 := by linarith
    have hw2 : ‖w‖ - 1 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg (‖w‖ - 1 / 2)]
    nlinarith
  have hcd_at : ContDiffAt ℝ n (Real.exp ∘ q) w :=
    ((Real.contDiff_exp.comp hq.1).of_le (mod_cast le_top)).contDiffAt
  rw [hg_eq, iteratedFDeriv_const_smul_apply hcd_at, norm_smul, Real.norm_of_nonneg hc]
  calc c * ‖iteratedFDeriv ℝ n (Real.exp ∘ q) w‖
      ≤ c * (n ! * Real.exp (q w) * ((1 + C₁) * (1 + ‖w‖) ^ k) ^ n) :=
        mul_le_mul_of_nonneg_left hcomp hc
    _ = c * ((n ! * (1 + C₁) ^ n * ((1 + ‖w‖) ^ m * Real.exp (-(α / 2 * ‖w‖ ^ 2)))) *
          Real.exp (-(α / 2) * ‖w‖ ^ 2)) := by rw [mul_assoc (n ! : ℝ), hsplit]; ring
    _ ≤ c * (K₀ * (Real.exp α * Real.exp (-(α / 2 * ‖z‖)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity))
          hshift (Real.exp_nonneg _) (by positivity)) hc
    _ = M * Real.exp (-(α / 2 * ‖z‖)) := by simp only [M]; ring

private lemma map_smul_stdGaussian_eq_withDensity {ε : ℝ} (hε : 0 < ε) :
    (stdGaussian E).map (fun y : E ↦ ε • y) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (gaussKernel (Module.finrank ℝ E) ε z)) := by
  let S : E ≃L[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E ε hε.ne').toContinuousLinearEquiv
  have hfun : (fun y : E ↦ ε • y) = fun y : E ↦ (0 : E) + S y := by ext y; simp [S]
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E, hfun,
    Measure.map_affine_withDensity volume S 0]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hSL : (S : E →ₗ[ℝ] E) = ε • LinearMap.id := by ext y; simp [S]
  have hdet : LinearMap.det (S : E →ₗ[ℝ] E) = ε ^ Module.finrank ℝ E := by
    rw [hSL, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hsymm : S.symm (z - 0) = ε⁻¹ • z := by
    apply S.injective
    rw [S.apply_symm_apply, sub_zero]
    have hSz : S (ε⁻¹ • z) = (ε * ε⁻¹) • z := by
      rw [map_smul, show S z = ε • z from rfl, smul_smul, mul_comm]
    rw [hSz, mul_inv_cancel₀ hε.ne', one_smul]
  have hrpow : (ε ^ Module.finrank ℝ E)⁻¹ = (ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [← Real.rpow_two ε, ← Real.rpow_mul hε.le,
      show (2 : ℝ) * (-(Module.finrank ℝ E : ℝ) / 2) = -(Module.finrank ℝ E : ℝ) by ring,
      Real.rpow_neg hε.le, Real.rpow_natCast]
  rw [hdet, abs_of_pos (inv_pos.mpr (pow_pos hε _)), hsymm, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [gaussKernel, show (2 * Real.pi * ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (ε ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) from
      Real.mul_rpow (by positivity) (by positivity), hrpow, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  ring_nf

private lemma map_add_smul_prod_eq_conv (μ : Measure E) (ε : ℝ) :
    (μ.prod (stdGaussian E)).map (fun p : E × E ↦ p.1 + ε • p.2) =
      μ ∗ ((stdGaussian E).map (fun y : E ↦ ε • y)) := by
  have hcomp : (fun p : E × E ↦ p.1 + ε • p.2) =
      (fun q : E × E ↦ q.1 + q.2) ∘ Prod.map id (fun y : E ↦ ε • y) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map μ (stdGaussian E) measurable_id (by fun_prop), Measure.map_id]; rfl

private lemma exists_smooth_density_map_add_smul_stdGaussian {μ : Measure E}
    (hlc : IsLogConcaveMeasure μ) (hc : IsCenteredMeasure μ) {ε : ℝ} (hε : 0 < ε) :
    let μ_ε : Measure E := (μ.prod (stdGaussian E)).map (fun p : E × E ↦ p.1 + ε • p.2)
    ∃ w : E → ℝ, (∀ x, 0 < w x) ∧ ContDiff ℝ ∞ w ∧
      ConvexOn ℝ Set.univ (fun x ↦ -Real.log (w x)) ∧
      μ_ε = volume.withDensity (fun x ↦ ENNReal.ofReal (w x)) ∧
      IsLogConcaveMeasure μ_ε ∧ IsCenteredMeasure μ_ε := by
  intro μ_ε
  set d : ℕ := Module.finrank ℝ E
  obtain ⟨hprob, f, hf_meas, hf_lc, hμf⟩ := hlc
  obtain ⟨x₀, A, B, hA, hB, hf_decay⟩ :=
    IsLogConcaveMeasure.exists_exp_decay_density hprob hf_lc hμf
  set f₀ : E → ℝ := fun y ↦ (f y).toReal
  have hf₀_meas : Measurable f₀ := hf_meas.ennreal_toReal
  have hf₀_nn : 0 ≤ f₀ := fun _ ↦ ENNReal.toReal_nonneg
  have hf₀_ofReal : ∀ y, ENNReal.ofReal (f₀ y) = f y := fun y ↦
    ENNReal.ofReal_toReal ((hf_decay y).trans_lt ENNReal.ofReal_lt_top).ne
  have hf₀_bdd : ∀ y, ‖f₀ y‖ ≤ A := fun y ↦ by
    rw [Real.norm_of_nonneg (hf₀_nn y)]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hf_decay y)).trans
      (mul_le_of_le_one_right hA.le
        (Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg (y - x₀), hB])))
  have hlint_one : ∫⁻ y, ENNReal.ofReal (f₀ y) = 1 := by
    simp_rw [hf₀_ofReal]; have hu := hprob.measure_univ
    rwa [hμf, withDensity_apply f MeasurableSet.univ, Measure.restrict_univ] at hu
  have hf₀_int : Integrable f₀ volume := ⟨hf₀_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_def]
    exact lt_of_eq_of_lt (lintegral_congr fun y ↦ Real.eNorm_eq_ofReal (hf₀_nn y))
      (hlint_one.trans_lt ENNReal.one_lt_top)⟩
  have hf₀_one : ∫ y, f₀ y = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hf₀_int (ae_of_all _ hf₀_nn)
    rw [hlint_one, ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf₀_nn) zero_le_one).mp h1
  set w : E → ℝ := f₀ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] gaussKernel d ε
  have hconv : ConvolutionExists f₀ (gaussKernel d ε) (ContinuousLinearMap.mul ℝ ℝ) volume :=
    convolutionExists_of_ae_norm_le_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
      hf₀_meas.aestronglyMeasurable (ae_of_all _ hf₀_bdd) (integrable_gaussKernel hε)
  have hw_pos : ∀ x, 0 < w x := fun x ↦ by
    by_contra hle; push Not at hle
    have hnn : ∀ y, 0 ≤ f₀ y * gaussKernel d ε (x - y) :=
      fun y ↦ mul_nonneg (hf₀_nn y) (gaussKernel_pos d hε _).le
    have hae := (integral_eq_zero_iff_of_nonneg hnn (hconv x).integrable).mp
      (le_antisymm hle (integral_nonneg hnn))
    exact one_ne_zero (hf₀_one.symm.trans (integral_eq_zero_of_ae (hae.mono fun y hy ↦
      (mul_eq_zero.mp hy).resolve_right (gaussKernel_pos d hε _).ne')))
  have hw_smooth : ContDiff ℝ ∞ w :=
    contDiff_convolution_right_of_dominated (ContinuousLinearMap.mul ℝ ℝ)
      hf₀_meas.aestronglyMeasurable (ae_of_all _ hf₀_bdd) (contDiff_gaussKernel d ε)
      (fun n _ ↦ exists_integrable_bound_iteratedFDeriv_gaussKernel hε n)
  have hμε_eq : μ_ε = volume.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
    rw [show μ_ε = (μ.prod (stdGaussian E)).map (fun p : E × E ↦ p.1 + ε • p.2) from rfl,
      map_add_smul_prod_eq_conv μ ε, map_smul_stdGaussian_eq_withDensity hε,
      show μ = volume.withDensity (fun y ↦ ENNReal.ofReal (f₀ y)) from
        hμf.trans (withDensity_congr_ae (ae_of_all _ fun y ↦ (hf₀_ofReal y).symm))]
    exact conv_withDensity_ofReal_eq_withDensity_convolution hf₀_meas
      (contDiff_gaussKernel d ε).continuous.measurable hf₀_nn
      (fun z ↦ (gaussKernel_pos d hε z).le) (ae_of_all _ hconv)
  have hw_lc : TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (w x)) := by
    rw [← lconvolution_ofReal_eq_ofReal_convolution hf₀_nn
      (fun z ↦ (gaussKernel_pos d hε z).le) hconv]
    let F : E × E → ℝ≥0∞ := fun p ↦ f p.2 * ENNReal.ofReal (gaussKernel d ε (p.1 - p.2))
    have hF_meas : Measurable F := (hf_meas.comp measurable_snd).mul
      ((contDiff_gaussKernel d ε).continuous.measurable.ennreal_ofReal.comp
        (measurable_fst.sub measurable_snd))
    have hF_lc : TauCeti.LogConcave F := (hf_lc.comp_linearMap (LinearMap.snd ℝ E E)).mul
      ((logConcave_ofReal_gaussKernel d ε).comp_linearMap
        (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E))
    convert hF_lc.lintegral_prod_right (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume E h0 h1)
      hF_meas using 1
    ext x; rw [lconvolution_def]
    exact lintegral_congr fun y ↦ by simp only [F, hf₀_ofReal, sub_eq_add_neg, add_comm x]
  have hV_conv : ConvexOn ℝ Set.univ (fun x ↦ -Real.log (w x)) := by
    have hexp : (fun x ↦ ENNReal.ofReal (Real.exp (Real.log (w x)))) =
        fun x ↦ ENNReal.ofReal (w x) := funext fun x ↦ by rw [Real.exp_log (hw_pos x)]
    exact (TauCeti.logConcave_ofReal_exp_iff.mp (hexp.symm ▸ hw_lc)).neg
  have hprob_με : IsProbabilityMeasure μ_ε :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hlc_με : IsLogConcaveMeasure μ_ε :=
    ⟨hprob_με, _, hw_smooth.continuous.measurable.ennreal_ofReal, hw_lc, hμε_eq⟩
  have hc_με : IsCenteredMeasure μ_ε := by
    refine ⟨hprob_με, hlc_με.integrable_id, ?_⟩
    have hc_γ : IsCenteredMeasure (stdGaussian E) :=
      (isProbIsotropicMeasure_stdGaussian E).isCenteredMeasure
    have hi1 : Integrable (fun p : E × E ↦ p.1) (μ.prod (stdGaussian E)) :=
      hc.integrable_id.comp_fst (stdGaussian E)
    have hi2_raw : Integrable (fun p : E × E ↦ p.2) (μ.prod (stdGaussian E)) :=
      hc_γ.integrable_id.comp_snd μ
    have hi2 : Integrable (fun p : E × E ↦ ε • p.2) (μ.prod (stdGaussian E)) :=
      hi2_raw.smul ε
    rw [show (∫ x, x ∂μ_ε) = ∫ x, id x ∂μ_ε from rfl,
      integral_map (by fun_prop) aestronglyMeasurable_id]
    simp only [id_eq]
    rw [integral_add hi1 hi2, integral_prod _ hi1, integral_smul, integral_prod _ hi2_raw]
    have hμ0 : ∫ x, x ∂μ = 0 := hc.integral_id
    have hγ0 : ∫ y, y ∂(stdGaussian E) = 0 := hc_γ.integral_id
    simp [hμ0, hγ0]
  exact ⟨w, hw_pos, hw_smooth, hV_conv, hμε_eq, hlc_με, hc_με⟩

/-! #### 2c. Step B (Ball Truncation at Fixed Smooth Density) -/

private lemma tendsto_setIntegral_ball_atTop {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} (hh : Integrable h volume) :
    Tendsto (fun k : ℕ ↦ ∫ x in Metric.ball (0 : E) ((k : ℝ) + 1), h x)
      atTop (𝓝 (∫ x, h x)) := by
  simp_rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖h x‖)
    (fun _ ↦ hh.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet) hh.norm
    (fun _ ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _) (ae_of_all _ fun x ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have hx : x ∈ Metric.ball (0 : E) ((k : ℝ) + 1) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith [show (N : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk]
  simp [hx]

private lemma integrable_mul_of_withDensity_ofReal {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {w : E → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x)
    {g : E → F} (hg : Integrable g (volume.withDensity fun x ↦ ENNReal.ofReal (w x))) :
    Integrable (fun x : E ↦ w x • g x) volume := by
  rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hg
  exact hg.congr (ae_of_all _ fun x ↦ by dsimp only; rw [ENNReal.toReal_ofReal (hw_nn x)])

private lemma integral_withDensity_ofReal_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : E → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (g : E → F) :
    ∫ x, g x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (w x)) = ∫ x, w x • g x := by
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [ENNReal.toReal_ofReal (hw_nn x)])

private lemma integral_withDensity_indicator_ofReal {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set E} (hs : MeasurableSet s) {c : ℝ} (hc : 0 ≤ c)
    {w : E → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ x, 0 ≤ w x) (g : E → F) :
    ∫ x, g x ∂(volume.withDensity (s.indicator fun x ↦ ENNReal.ofReal (c * w x))) =
      c • ∫ x in s, w x • g x := by
  have hm : Measurable (s.indicator fun x ↦ c * w x) := (hw_meas.const_mul c).indicator hs
  have hnn : ∀ x, 0 ≤ (s.indicator fun y ↦ c * w y) x := fun x ↦ by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]; exact mul_nonneg hc (hw_nn x)
    · simp [hx]
  have hd : volume.withDensity (s.indicator fun x ↦ ENNReal.ofReal (c * w x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal ((s.indicator fun y ↦ c * w y) x)) :=
    withDensity_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])
  rw [hd, integral_withDensity_ofReal_eq hm hnn, ← integral_smul, ← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ s <;> simp [hx, mul_smul]

private lemma integrable_pow_withDensity_indicator_ofReal {s : Set E} (hs : MeasurableSet s)
    {c : ℝ} (hc : 0 ≤ c) {w : E → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x)
    {p : ℕ} (hpow : Integrable (fun x : E ↦ w x * ‖x‖ ^ p) volume) :
    Integrable (fun x : E ↦ ‖x‖ ^ p)
      (volume.withDensity (s.indicator fun x ↦ ENNReal.ofReal (c * w x))) := by
  have hd : volume.withDensity (s.indicator fun x ↦ ENNReal.ofReal (c * w x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal ((s.indicator fun y ↦ c * w y) x)) :=
    withDensity_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])
  rw [hd, integrable_withDensity_iff
    (((hw_cont.measurable.const_mul c).indicator hs).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have haesm : AEStronglyMeasurable
      (fun x : E ↦ ‖x‖ ^ p * (ENNReal.ofReal ((s.indicator fun y ↦ c * w y) x)).toReal) volume := by
    refine (((continuous_norm.pow p).mul (hw_cont.const_mul c)).aestronglyMeasurable.indicator hs)
      |>.congr (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]; dsimp only [Pi.mul_apply, Pi.pow_apply]
      rw [indicator_of_mem hx, ENNReal.toReal_ofReal (mul_nonneg hc (hw_nn x))]
    · rw [indicator_of_notMem hx]; dsimp only
      rw [indicator_of_notMem hx, ENNReal.ofReal_zero, ENNReal.toReal_zero, mul_zero]
  refine (hpow.const_mul c).mono' haesm (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, ENNReal.toReal_ofReal (mul_nonneg hc (hw_nn x)),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) p) (mul_nonneg hc (hw_nn x)))]
    exact le_of_eq (by ring)
  · rw [indicator_of_notMem hx, ENNReal.ofReal_zero, ENNReal.toReal_zero, mul_zero, norm_zero]
    exact mul_nonneg hc (mul_nonneg (hw_nn x) (pow_nonneg (norm_nonneg x) p))

private lemma tendsto_quartic_truncated_ball {w : E → ℝ} (hw_cont : Continuous w)
    (hw_nn : ∀ x, 0 ≤ w x) (hw_int : Integrable w volume)
    (hw4 : Integrable (fun x : E ↦ w x * ‖x‖ ^ 4) volume) {Z : ℕ → ℝ}
    (hZ_pos : ∀ k, 0 < Z k) (hZinv_tend : Tendsto (fun k ↦ (Z k)⁻¹) atTop (𝓝 1))
    {b : ℕ → E} (hb_tend : Tendsto b atTop (𝓝 0))
    {G : E → ℝ} {M₀ : ℝ} (hG_cont : Continuous G) (hM₀ : 0 ≤ M₀)
    (hG_le : ∀ z : E, |G z| ≤ M₀ * (1 + ‖z‖ ^ 4)) :
    let B : ℕ → Set E := fun k ↦ Metric.ball (0 : E) ((k : ℝ) + 1)
    let ν : ℕ → Measure E := fun k ↦
      volume.withDensity ((B k).indicator fun x ↦ ENNReal.ofReal ((Z k)⁻¹ * w x))
    (∀ k : ℕ, Integrable G ((ν k).map (fun x ↦ x - b k))) ∧
      Tendsto (fun k : ℕ ↦ ∫ z, G z ∂((ν k).map (fun x ↦ x - b k)))
        atTop (𝓝 (∫ z, G z ∂(volume.withDensity fun x ↦ ENNReal.ofReal (w x)))) := by
  intro B ν
  have hint_k (k : ℕ) : Integrable G ((ν k).map (fun x ↦ x - b k)) := by
    have hν4 : Integrable (fun x : E ↦ ‖x‖ ^ 4) (ν k) :=
      integrable_pow_withDensity_indicator_ofReal Metric.isOpen_ball.measurableSet
        (inv_nonneg.mpr (hZ_pos k).le) hw_cont hw_nn hw4
    have hν0 : Integrable (fun _ : E ↦ (1 : ℝ)) (ν k) := by
      simpa using integrable_pow_withDensity_indicator_ofReal (p := 0)
        Metric.isOpen_ball.measurableSet (inv_nonneg.mpr (hZ_pos k).le) hw_cont hw_nn
        (by simpa using hw_int)
    rw [integrable_map_measure hG_cont.aestronglyMeasurable (by fun_prop)]
    refine (((hν4.const_mul (16 * M₀)).add
      (hν0.const_mul (M₀ * (1 + 16 * ‖b k‖ ^ 4))))).mono'
      (hG_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.comp_apply, Pi.add_apply]; rw [Real.norm_eq_abs]
    have hsub4 := norm_sub_pow_four_le x (b k)
    calc |G (x - b k)| ≤ M₀ * (1 + ‖x - b k‖ ^ 4) := hG_le _
      _ ≤ M₀ * (1 + 16 * (‖x‖ ^ 4 + ‖b k‖ ^ 4)) := by nlinarith
      _ = 16 * M₀ * ‖x‖ ^ 4 + M₀ * (1 + 16 * ‖b k‖ ^ 4) * 1 := by ring
  refine ⟨hint_k, ?_⟩
  have heq_int (k : ℕ) : ∫ z, G z ∂((ν k).map (fun x ↦ x - b k)) =
      (Z k)⁻¹ * ∫ x, (B k).indicator (fun x ↦ w x * G (x - b k)) x := by
    rw [integral_map (by fun_prop) hG_cont.aestronglyMeasurable]
    have hi := integral_withDensity_indicator_ofReal (s := B k) Metric.isOpen_ball.measurableSet
      (inv_nonneg.mpr (hZ_pos k).le) hw_cont.measurable hw_nn (fun x ↦ G (x - b k))
    rw [hi, smul_eq_mul, ← integral_indicator Metric.isOpen_ball.measurableSet]
    simp [B, smul_eq_mul]
  simp_rw [heq_int]
  have hdom : Integrable (fun x : E ↦ M₀ * 17 * w x + M₀ * 16 * (w x * ‖x‖ ^ 4)) volume :=
    (hw_int.const_mul _).add (hw4.const_mul _)
  have ht_ind : Tendsto (fun k : ℕ ↦ ∫ x, (B k).indicator (fun x ↦ w x * G (x - b k)) x)
      atTop (𝓝 (∫ x, w x * G x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun k ↦
        ((hw_cont.mul (hG_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
          |>.indicator Metric.isOpen_ball.measurableSet))
      ?_ hdom (ae_of_all _ fun x ↦ ?_)
    · filter_upwards [hb_tend.eventually (Metric.ball_mem_nhds 0 one_pos)] with k hbk
      have hbk1 : ‖b k‖ ≤ 1 := by simpa [Metric.mem_ball, dist_zero_right] using hbk.le
      have hbk4 : ‖b k‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) hbk1
      refine ae_of_all _ fun x ↦ (norm_indicator_le_norm_self _ _).trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn x)]
      have hsub4 := norm_sub_pow_four_le x (b k)
      have hGx : |G (x - b k)| ≤ M₀ * 17 + M₀ * 16 * ‖x‖ ^ 4 := by
        calc |G (x - b k)| ≤ M₀ * (1 + ‖x - b k‖ ^ 4) := hG_le _
          _ ≤ M₀ * (1 + 16 * (‖x‖ ^ 4 + 1)) := by nlinarith
          _ = M₀ * 17 + M₀ * 16 * ‖x‖ ^ 4 := by ring
      calc w x * |G (x - b k)| ≤ w x * (M₀ * 17 + M₀ * 16 * ‖x‖ ^ 4) :=
            mul_le_mul_of_nonneg_left hGx (hw_nn x)
        _ = M₀ * 17 * w x + M₀ * 16 * (w x * ‖x‖ ^ 4) := by ring
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      have ht_val : Tendsto (fun k : ℕ ↦ w x * G (x - b k)) atTop (𝓝 (w x * G x)) :=
        tendsto_const_nhds.mul (hG_cont.continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.sub hb_tend))
      refine ht_val.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hx : x ∈ B k := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [show (N : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk]
      simp [hx]
  rw [integral_withDensity_ofReal_eq hw_cont.measurable hw_nn,
    show (∫ x, w x • G x) = 1 * ∫ x, w x * G x by simp [smul_eq_mul]]
  exact hZinv_tend.mul ht_ind

private lemma recentered_ball_measure_eq_and_centered {w : E → ℝ} (hw_pos : ∀ x, 0 < w x)
    (hw_cont : Continuous w) (hw_int : Integrable w volume)
    (hw1 : Integrable (fun x : E ↦ w x * ‖x‖ ^ 1) volume)
    (hV_conv : ConvexOn ℝ Set.univ (fun x ↦ -Real.log (w x)))
    {R Z : ℝ} (hZ_eq : Z = ∫ x in Metric.ball (0 : E) R, w x) (hZ_pos : 0 < Z) :
    let ν : Measure E :=
      volume.withDensity ((Metric.ball (0 : E) R).indicator fun x ↦ ENNReal.ofReal (Z⁻¹ * w x))
    let b : E := ∫ x, x ∂ν
    let V : E → ℝ := fun z ↦ -Real.log (w (z + b)) + Real.log Z
    let μ₀ : Measure E := ν.map (fun x ↦ x - b)
    IsProbabilityMeasure μ₀ ∧ ConvexOn ℝ Set.univ V ∧ IsCenteredMeasure μ₀ ∧
      μ₀ = (volume.restrict (Metric.ball (-b) R)).withDensity
        (fun z ↦ ENNReal.ofReal (Real.exp (-V z))) := by
  intro ν b V μ₀
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ (hw_pos x).le
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator Metric.isOpen_ball.measurableSet]
    have h1 := ofReal_integral_eq_lintegral_ofReal
      ((hw_int.integrableOn (s := Metric.ball (0 : E) R)).const_mul Z⁻¹)
      (ae_of_all (volume.restrict (Metric.ball (0 : E) R)) fun x ↦
        mul_nonneg (inv_nonneg.mpr hZ_pos.le) (hw_nn x))
    rw [← h1, integral_const_mul, ← hZ_eq, inv_mul_cancel₀ hZ_pos.ne', ENNReal.ofReal_one]⟩
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hV_c : ConvexOn ℝ Set.univ V := ⟨convex_univ,
    fun z₁ _ z₂ _ a c ha hc hac ↦ by
      have haff : (a • z₁ + c • z₂) + b = a • (z₁ + b) + c • (z₂ + b) := by
        calc (a • z₁ + c • z₂) + b = (a • z₁ + c • z₂) + (a + c) • b := by rw [hac, one_smul]
          _ = a • (z₁ + b) + c • (z₂ + b) := by rw [add_smul, smul_add, smul_add]; abel
      have h1 := hV_conv.2 trivial trivial ha hc hac (x := z₁ + b) (y := z₂ + b)
      simp only [V, smul_eq_mul] at h1 ⊢; rw [haff]
      linarith [show a * Real.log Z + c * Real.log Z = Real.log Z by rw [← add_mul, hac, one_mul]]⟩
  have hν_id : Integrable (fun x : E ↦ x) ν := by
    change Integrable (id : E → E) ν
    rw [← integrable_norm_iff aestronglyMeasurable_id]
    simpa using integrable_pow_withDensity_indicator_ofReal Metric.isOpen_ball.measurableSet
      (inv_nonneg.mpr hZ_pos.le) hw_cont hw_nn hw1
  have hm : AEMeasurable (fun x : E ↦ x - b) ν := by fun_prop
  have hcent : IsCenteredMeasure μ₀ := by
    refine ⟨hμ₀_prob,
      (integrable_map_measure aestronglyMeasurable_id hm).mpr (hν_id.sub (integrable_const _)), ?_⟩
    rw [show (∫ z, z ∂μ₀) = ∫ z, id z ∂μ₀ from rfl, integral_map hm aestronglyMeasurable_id]
    simp only [id_eq]
    rw [integral_sub hν_id (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self b
  refine ⟨hμ₀_prob, hV_c, hcent, ?_⟩
  rw [show μ₀ = ν.map (fun x ↦ x - b) from rfl,
    show (fun x : E ↦ x - b) = (· + (-b)) by ext x; abel,
    Measure.map_add_right_withDensity volume _ (-b),
    ← withDensity_indicator (s := Metric.ball (-b) R) Metric.isOpen_ball.measurableSet]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hmem : z - -b ∈ Metric.ball (0 : E) R ↔ z ∈ Metric.ball (-b) R := by
    simp [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
  by_cases hz : z ∈ Metric.ball (-b) R
  · rw [indicator_of_mem (hmem.mpr hz), indicator_of_mem hz, sub_neg_eq_add]; congr 1
    simp only [V, neg_add_rev, neg_neg]
    rw [← sub_eq_neg_add, Real.exp_sub, Real.exp_log (hw_pos _), Real.exp_log hZ_pos,
      div_eq_inv_mul]
  · rw [indicator_of_notMem (mt hmem.mp hz), indicator_of_notMem hz]

private lemma variance_norm_sq_le_of_smooth_density [Nontrivial E] {C : ℝ}
    (hsmooth : ∀ [Nontrivial E] (c : E) (R : ℝ), 0 < R → ∀ (V : E → ℝ),
      ContDiff ℝ ∞ V → ConvexOn ℝ Set.univ V →
      let μ₀ : Measure E :=
        (volume.restrict (Metric.ball c R)).withDensity
          (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
      IsCenteredMeasure μ₀ →
        variance (fun x : E ↦ ‖x‖ ^ 2) μ₀ ≤ C * (measureCovarianceOp μ₀).hsNormSq)
    {μ_ε : Measure E} {w : E → ℝ} (hw_pos : ∀ x, 0 < w x) (hw_smooth : ContDiff ℝ ∞ w)
    (hV_conv : ConvexOn ℝ Set.univ (fun x ↦ -Real.log (w x)))
    (hμε_eq : μ_ε = volume.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    (hlc_με : IsLogConcaveMeasure μ_ε) (hc_με : IsCenteredMeasure μ_ε) :
    variance (fun x : E ↦ ‖x‖ ^ 2) μ_ε ≤ C * (measureCovarianceOp μ_ε).hsNormSq := by
  have _ := hlc_με.isProbabilityMeasure
  have hw_cont : Continuous w := hw_smooth.continuous
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ (hw_pos x).le
  have hint_pow (p : ℕ) : Integrable (fun x : E ↦ w x * ‖x‖ ^ p) volume := by
    have h := hlc_με.integrable_norm_pow p; rw [hμε_eq] at h
    simpa [smul_eq_mul] using integrable_mul_of_withDensity_ofReal hw_cont.measurable hw_nn h
  have hw_int : Integrable w volume := by simpa using hint_pow 0
  have hw_one : ∫ x, w x = 1 := by
    have h1 : ∫ x, (1 : ℝ) ∂μ_ε = 1 := by simp
    rw [hμε_eq, integral_withDensity_ofReal_eq hw_cont.measurable hw_nn] at h1; simpa using h1
  have hwx_int : Integrable (fun x : E ↦ w x • x) volume := by
    have h := hc_με.integrable_id; rw [hμε_eq] at h
    exact integrable_mul_of_withDensity_ofReal hw_cont.measurable hw_nn h
  have hwx_zero : ∫ x : E, w x • x = 0 := by
    have h := hc_με.integral_id
    rwa [hμε_eq, integral_withDensity_ofReal_eq hw_cont.measurable hw_nn] at h
  let R : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hR_pos (k : ℕ) : 0 < R k := by positivity [R]
  let B : ℕ → Set E := fun k ↦ Metric.ball (0 : E) (R k)
  let Z : ℕ → ℝ := fun k ↦ ∫ x in B k, w x
  have hZ_pos (k : ℕ) : 0 < Z k := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hw_nn) hw_int.integrableOn,
      show Function.support w ∩ B k = B k by ext x; simp [(hw_pos x).ne']]
    exact Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (hR_pos k)⟩
  have hZ_tend : Tendsto Z atTop (𝓝 1) := hw_one ▸ tendsto_setIntegral_ball_atTop hw_int
  have hZinv_tend : Tendsto (fun k ↦ (Z k)⁻¹) atTop (𝓝 1) := by
    simpa using hZ_tend.inv₀ one_ne_zero
  let ν : ℕ → Measure E := fun k ↦
    volume.withDensity ((B k).indicator fun x ↦ ENNReal.ofReal ((Z k)⁻¹ * w x))
  let b : ℕ → E := fun k ↦ ∫ x, x ∂ν k
  have hb_tend : Tendsto b atTop (𝓝 0) := by
    have heq : b = fun k ↦ (Z k)⁻¹ • ∫ x in B k, w x • x := funext fun k ↦
      integral_withDensity_indicator_ofReal Metric.isOpen_ball.measurableSet
        (inv_nonneg.mpr (hZ_pos k).le) hw_cont.measurable hw_nn id
    rw [heq, show (0 : E) = (1 : ℝ) • (0 : E) by simp]
    exact hZinv_tend.smul (hwx_zero ▸ tendsto_setIntegral_ball_atTop hwx_int)
  let μk : ℕ → Measure E := fun k ↦ (ν k).map (fun x ↦ x - b k)
  have hprops (k : ℕ) := recentered_ball_measure_eq_and_centered hw_pos hw_cont hw_int (hint_pow 1)
    hV_conv (R := R k) rfl (hZ_pos k)
  have hstep (k : ℕ) :
      variance (fun z : E ↦ ‖z‖ ^ 2) (μk k) ≤ C * (measureCovarianceOp (μk k)).hsNormSq := by
    obtain ⟨_, hVk_conv, hμk_cent, hμk_eq⟩ := hprops k
    have h := hsmooth (-b k) (R k) (hR_pos k) (fun z ↦ -Real.log (w (z + b k)) + Real.log (Z k))
      ((((hw_smooth.comp (contDiff_id.add contDiff_const)).log fun _ ↦ (hw_pos _).ne').neg).add
        contDiff_const) hVk_conv
    dsimp only at h; rw [← hμk_eq] at h; exact h hμk_cent
  exact variance_norm_sq_le_of_quartic_tendsto (fun k ↦ (hprops k).1) hlc_με hstep
    fun G M₀ hGc hM₀ hGle ↦ by
      rw [hμε_eq]
      exact tendsto_quartic_truncated_ball hw_cont hw_nn hw_int (hint_pow 4) hZ_pos hZinv_tend
        hb_tend hGc hM₀ hGle

/-! #### 2d. Step C (`ε → 0⁺` Limit) and Main Reduction Theorem -/

private lemma tendsto_quartic_map_add_smul_stdGaussian {μ : Measure E}
    (hlc : IsLogConcaveMeasure μ) {G : E → ℝ} {M₀ : ℝ} (hG_cont : Continuous G) (hM₀ : 0 ≤ M₀)
    (hG_le : ∀ z : E, |G z| ≤ M₀ * (1 + ‖z‖ ^ 4)) :
    Tendsto
      (fun m : ℕ ↦ ∫ z, G z ∂((μ.prod (stdGaussian E)).map
        (fun p : E × E ↦ p.1 + ((m : ℝ) + 1)⁻¹ • p.2)))
      atTop (𝓝 (∫ x, G x ∂μ)) := by
  have _ := hlc.isProbabilityMeasure
  set πμ : Measure (E × E) := μ.prod (stdGaussian E)
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_nn (m : ℕ) : 0 ≤ ε m := by positivity [ε]
  have hε_le1 (m : ℕ) : ε m ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have heq (m : ℕ) :
      ∫ z, G z ∂(πμ.map (fun p : E × E ↦ p.1 + ((m : ℝ) + 1)⁻¹ • p.2)) =
        ∫ p, G (p.1 + ε m • p.2) ∂πμ :=
    integral_map (by fun_prop) hG_cont.aestronglyMeasurable
  simp_rw [heq]
  have hp1 : Integrable (fun p : E × E ↦ ‖p.1‖ ^ 4) πμ :=
    (hlc.integrable_norm_pow 4).comp_fst (stdGaussian E)
  have hp2 : Integrable (fun p : E × E ↦ ‖p.2‖ ^ 4) πμ :=
    ((isLogConcaveMeasure_stdGaussian E).integrable_norm_pow 4).comp_snd μ
  have hdom : Integrable (fun p : E × E ↦ M₀ + 16 * M₀ * ‖p.1‖ ^ 4 + 16 * M₀ * ‖p.2‖ ^ 4) πμ :=
    ((integrable_const M₀).add (hp1.const_mul _)).add (hp2.const_mul _)
  have ht_prod : Tendsto (fun m : ℕ ↦ ∫ p, G (p.1 + ε m • p.2) ∂πμ)
      atTop (𝓝 (∫ p, G p.1 ∂πμ)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun m ↦ (hG_cont.comp
        (continuous_fst.add (continuous_const.smul continuous_snd))).aestronglyMeasurable)
      hdom (fun m ↦ ae_of_all _ fun p ↦ ?_) (ae_of_all _ fun p ↦ ?_)
    · rw [Real.norm_eq_abs]
      have hsmul4 : ‖ε m • p.2‖ ^ 4 ≤ ‖p.2‖ ^ 4 := by
        rw [norm_smul, Real.norm_of_nonneg (hε_nn m)]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_of_le_one_left (norm_nonneg p.2) (hε_le1 m)) 4
      have hadd4 := norm_add_pow_four_le p.1 (ε m • p.2)
      calc |G (p.1 + ε m • p.2)| ≤ M₀ * (1 + ‖p.1 + ε m • p.2‖ ^ 4) := hG_le _
        _ ≤ M₀ * (1 + 16 * (‖p.1‖ ^ 4 + ‖p.2‖ ^ 4)) := by nlinarith
        _ = M₀ + 16 * M₀ * ‖p.1‖ ^ 4 + 16 * M₀ * ‖p.2‖ ^ 4 := by ring
    · exact hG_cont.continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.add (hε_tend.smul_const p.2))
  have hGx_int : Integrable G μ :=
    ((integrable_const M₀).add ((hlc.integrable_norm_pow 4).const_mul M₀)).mono'
      hG_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; linarith [hG_le x])
  have hprod_eq : ∫ p, G p.1 ∂πμ = ∫ x, G x ∂μ := by
    rw [integral_prod _ (hGx_int.comp_fst (stdGaussian E))]; simp
  rwa [hprod_eq] at ht_prod

/-- **Gaussian-convolution and ball-truncation reduction for centered log-concave measures**:
if the quadratic variance bound $\mathrm{Var}_\mu(\|x\|^2) \le C\,\|\Sigma_\mu\|_{\mathrm{HS}}^2$
(`C ≥ 0`) holds on nontrivial spaces for every centered probability measure of the form
$\mathrm{e}^{-V(x)}\,\mathrm{d}x|_{B(c, R)}$ with $R > 0$ and smooth convex potential
$V \colon E \to \mathbb{R}$, then it holds for every centered log-concave probability measure
$\mu$ on $E$. -/
theorem IsLogConcaveMeasure.variance_norm_sq_le_of_smooth_ball
    {C : ℝ} (hC : 0 ≤ C)
    (hsmooth : ∀ [Nontrivial E] (c : E) (R : ℝ), 0 < R → ∀ (V : E → ℝ),
      ContDiff ℝ ∞ V → ConvexOn ℝ Set.univ V →
      let μ₀ : Measure E :=
        (volume.restrict (Metric.ball c R)).withDensity
          (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
      IsCenteredMeasure μ₀ →
        variance (fun x : E ↦ ‖x‖ ^ 2) μ₀ ≤ C * (measureCovarianceOp μ₀).hsNormSq)
    {μ : Measure E} (hlc : IsLogConcaveMeasure μ) (hc : IsCenteredMeasure μ) :
    variance (fun x : E ↦ ‖x‖ ^ 2) μ ≤ C * (measureCovarianceOp μ).hsNormSq := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [show (fun x : E ↦ ‖x‖ ^ 2) = 0 by ext x; simp [Subsingleton.elim x 0], variance_zero]
    exact mul_nonneg hC (LinearMap.hsNormSq_nonneg _)
  · have _ := hlc.isProbabilityMeasure
    let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
    have hε_pos (m : ℕ) : 0 < ε m := by positivity [ε]
    let μm : ℕ → Measure E := fun m ↦
      (μ.prod (stdGaussian E)).map (fun p : E × E ↦ p.1 + ε m • p.2)
    have hstep_m (m : ℕ) :
        variance (fun x : E ↦ ‖x‖ ^ 2) (μm m) ≤ C * (measureCovarianceOp (μm m)).hsNormSq ∧
          IsLogConcaveMeasure (μm m) := by
      obtain ⟨w, hw_pos, hw_smooth, hV_conv, hμm_eq, hlc_m, hc_m⟩ :=
        exists_smooth_density_map_add_smul_stdGaussian hlc hc (hε_pos m)
      exact ⟨variance_norm_sq_le_of_smooth_density hsmooth hw_pos hw_smooth hV_conv hμm_eq
        hlc_m hc_m, hlc_m⟩
    refine variance_norm_sq_le_of_quartic_tendsto (fun m ↦ (hstep_m m).2.isProbabilityMeasure) hlc
      (fun m ↦ (hstep_m m).1) fun G M₀ hGc hM₀ hGle ↦ ⟨fun m ↦ ?_,
        tendsto_quartic_map_add_smul_stdGaussian hlc hGc hM₀ hGle⟩
    exact ((integrable_const M₀).add (((hstep_m m).2.integrable_norm_pow 4).const_mul M₀)).mono'
      hGc.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]; linarith [hGle z])

end LogConcaveApprox

end MeasureTheory
