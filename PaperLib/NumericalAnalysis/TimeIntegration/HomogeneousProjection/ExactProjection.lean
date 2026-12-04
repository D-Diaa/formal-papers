module

public import PaperLib.NumericalAnalysis.TimeIntegration.HomogeneousProjection.Symmetries
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Exact, Modulating, Multi-Invariant, and Alternating Homogeneous Projection Methods

Structure-preserving one-step numerical integration via continuous homogeneous symmetry flows in
`namespace PaperLib.NumericalAnalysis`, formalized under standard Lean axioms.

## Main definitions

- `IsProjectionMethodAt`, `IsProjectionMethod`: pointwise and global standard projection method
  predicates.
- `homProjTime`, `homProjStep`, `modProjTime`, `modProjStep`: closed-form scalar projection
  times and projected steps for exact and invariant-modulating homogeneous projection.
- `homProjDir`: displacement direction realizing `homProjStep` as a standard projection method.
- `commutingLinearAction`, `multiLinearHomProjStep`: multi-parameter commuting linear flow and
  simultaneous multi-invariant linear homogeneous projection step.
- `altHomProjStep`: `j`-step cyclic alternating homogeneous projection sequence.

## Main results

- `homProjTime_eq_modProjTime`, `homProjStep_eq_modProjStep`, `apply_modProjStep_on`,
  `apply_modProjStep`, `apply_homProjStep_on`, `apply_homProjStep`: exact and modulated invariant
  preservation along flow-homogeneous directions.
- `eventually_apply_modProjStep_within`, `eventually_apply_modProjStep`,
  `norm_modProjStep_sub_flow_isBigO_within`, `norm_modProjStep_sub_flow_isBigO`,
  `eventually_apply_homProjStep_within`, `eventually_apply_homProjStep`,
  `norm_homProjStep_sub_flow_isBigO_within`, `norm_homProjStep_sub_flow_isBigO`,
  `exists_uniform_bound_homProjStep_sub_flow`: asymptotic invariant preservation, order-`p` local
  error retention, and uniform compact estimates.
- `homProjDir_eq_intervalIntegral`, `isProjectionMethodAt_homProjStep`,
  `isProjectionMethodAt_homProjStep_dir`, `homProjDir_linearAction`: equivalence with standard
  projection methods and closed-form linear matrix exponential displacement direction.
- `commutingLinearAction_zero`, `commutingLinearAction_eq_prod`, `apply_commutingLinearAction`,
  `apply_multiLinearHomProjStep`, `norm_multiLinearHomProjStep_sub_flow_isBigO`: commuting
  product factorization, simultaneous multi-invariant preservation, and order-`p` retention.
- `altHomProjStep_zero`, `altHomProjStep_succ`, `apply_last_altHomProjStep`,
  `norm_altHomProjStep_sub_flow_isBigO`: cyclic alternating sub-step invariant restoration and
  full-cycle order-`p` local error retention.

## References

- E. Hairer, *Symmetric Projection Methods for Differential Equations on Manifolds*,
  BIT Numerical Mathematics (2000), `doi:10.1023/a:1022344502818`.
- E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, Springer, 2002,
  `doi:10.1007/978-3-662-05018-7`.
- B. Leimkuhler and S. Reich, *Simulating Hamiltonian Dynamics*, Cambridge University Press, 2005,
  `doi:10.1017/cbo9780511614118`.
- M. Calvo, D. Hernández-Abreu, J. I. Montijano, and L. Rández, *On the Preservation of
  Invariants by Explicit Runge–Kutta Methods*, SIAM Journal on Scientific Computing (2006),
  `doi:10.1137/04061979x`.
-/

public section

open Asymptotics Filter MeasureTheory Metric Set
open scoped Matrix Topology

namespace PaperLib.NumericalAnalysis

/-! ### 1. Standard Projection Methods -/

section StandardProjection
variable {E Y : Type*} [AddCommGroup E] [Module ℝ E]

/-- Pointwise standard projection method predicate at step size `h` and state `x`:
`\hat{\Phi}_h(x) = \Phi_h(x) + \lambda V_h(x)` for some `\lambda \in \mathbb{R}` with
`H(\hat{\Phi}_h(x)) = H(x)`. -/
@[expose] def IsProjectionMethodAt (H : E → Y) (Φhat Φ V : ℝ → E → E) (h : ℝ) (x : E) : Prop :=
  ∃ lam : ℝ, Φhat h x = Φ h x + lam • V h x ∧ H (Φhat h x) = H x

/-- Definitional unfolding of `IsProjectionMethodAt`. -/
lemma isProjectionMethodAt_def (H : E → Y) (Φhat Φ V : ℝ → E → E) (h : ℝ) (x : E) :
    IsProjectionMethodAt H Φhat Φ V h x =
      (∃ lam : ℝ, Φhat h x = Φ h x + lam • V h x ∧ H (Φhat h x) = H x) := rfl

/-- Characterization of `IsProjectionMethodAt`. -/
@[grind =] lemma isProjectionMethodAt_iff {H : E → Y} {Φhat Φ V : ℝ → E → E} {h : ℝ}
    {x : E} : IsProjectionMethodAt H Φhat Φ V h x ↔
      ∃ lam : ℝ, Φhat h x = Φ h x + lam • V h x ∧ H (Φhat h x) = H x := Iff.rfl

/-- Global standard projection method predicate across all step sizes `h` and states `x`. -/
@[expose] def IsProjectionMethod (H : E → Y) (Φhat Φ V : ℝ → E → E) : Prop :=
  ∀ h x, IsProjectionMethodAt H Φhat Φ V h x

/-- Definitional unfolding of `IsProjectionMethod`. -/
lemma isProjectionMethod_def (H : E → Y) (Φhat Φ V : ℝ → E → E) :
    IsProjectionMethod H Φhat Φ V = ∀ h x, IsProjectionMethodAt H Φhat Φ V h x := rfl

/-- Characterization of `IsProjectionMethod`. -/
@[grind =] lemma isProjectionMethod_iff {H : E → Y} {Φhat Φ V : ℝ → E → E} :
    IsProjectionMethod H Φhat Φ V ↔ ∀ h x, IsProjectionMethodAt H Φhat Φ V h x := Iff.rfl

/-- Every global standard projection method satisfies `IsProjectionMethodAt` at each `(h, x)`. -/
theorem IsProjectionMethod.isProjectionMethodAt {H : E → Y} {Φhat Φ V : ℝ → E → E}
    (hproj : IsProjectionMethod H Φhat Φ V) (h : ℝ) (x : E) :
    IsProjectionMethodAt H Φhat Φ V h x := hproj h x

end StandardProjection

/-! ### 2. Exact and Invariant-Modulating Homogeneous Projection -/

section HomogeneousAndModulating
variable {E : Type*}

/-- Closed-form scalar projection time `s(x, h) = \frac{1}{k} \ln(H(x) / H(\Phi_h(x)))` for
homogeneous projection of degree `k`. -/
noncomputable def homProjTime (H : E → ℝ) (k : ℝ) (Φ : ℝ → E → E) (h : ℝ) (x : E) : ℝ :=
  (1 / k) * Real.log (H x / H (Φ h x))

/-- Definitional unfolding of `homProjTime`. -/
lemma homProjTime_def (H : E → ℝ) (k : ℝ) (Φ : ℝ → E → E) (h : ℝ) (x : E) :
    homProjTime H k Φ h x = (1 / k) * Real.log (H x / H (Φ h x)) := by rfl

/-- Evaluation lemma for `homProjTime`. -/
@[simp, grind =] lemma homProjTime_apply (H : E → ℝ) (k : ℝ) (Φ : ℝ → E → E) (h : ℝ) (x : E) :
    homProjTime H k Φ h x = (1 / k) * Real.log (H x / H (Φ h x)) := by rfl

/-- Exact homogeneous projection step `\psi_{s(x, h)}(\Phi_h(x))` along a symmetry flow `\psi`. -/
noncomputable def homProjStep (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ) (Φ : ℝ → E → E) (h : ℝ)
    (x : E) : E := ψ (homProjTime H k Φ h x) (Φ h x)

/-- Definitional unfolding of `homProjStep`. -/
lemma homProjStep_def (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ) (Φ : ℝ → E → E) (h : ℝ) (x : E) :
    homProjStep ψ H k Φ h x = ψ (homProjTime H k Φ h x) (Φ h x) := by rfl

/-- Evaluation lemma for `homProjStep`. -/
@[simp, grind =] lemma homProjStep_apply (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ) (Φ : ℝ → E → E)
    (h : ℝ) (x : E) : homProjStep ψ H k Φ h x = ψ (homProjTime H k Φ h x) (Φ h x) := by rfl

/-- Scalar projection time `s_{\mathrm{mod}}(x, h) = \frac{1}{k} \ln(\alpha(h, x) / H(\Phi_h(x)))`
for invariant-modulating homogeneous projection. -/
noncomputable def modProjTime (H : E → ℝ) (k : ℝ) (α : ℝ → E → ℝ) (Φ : ℝ → E → E) (h : ℝ)
    (x : E) : ℝ := (1 / k) * Real.log (α h x / H (Φ h x))

/-- Definitional unfolding of `modProjTime`. -/
lemma modProjTime_def (H : E → ℝ) (k : ℝ) (α : ℝ → E → ℝ) (Φ : ℝ → E → E) (h : ℝ) (x : E) :
    modProjTime H k α Φ h x = (1 / k) * Real.log (α h x / H (Φ h x)) := by rfl

/-- Evaluation lemma for `modProjTime`. -/
@[simp, grind =] lemma modProjTime_apply (H : E → ℝ) (k : ℝ) (α : ℝ → E → ℝ) (Φ : ℝ → E → E)
    (h : ℝ) (x : E) : modProjTime H k α Φ h x = (1 / k) * Real.log (α h x / H (Φ h x)) := by rfl

/-- Invariant-modulating homogeneous projection step `\psi_{s_{\mathrm{mod}}(x, h)}(\Phi_h(x))`. -/
noncomputable def modProjStep (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ) (α : ℝ → E → ℝ)
    (Φ : ℝ → E → E) (h : ℝ) (x : E) : E := ψ (modProjTime H k α Φ h x) (Φ h x)

/-- Definitional unfolding of `modProjStep`. -/
lemma modProjStep_def (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ) (α : ℝ → E → ℝ) (Φ : ℝ → E → E)
    (h : ℝ) (x : E) : modProjStep ψ H k α Φ h x = ψ (modProjTime H k α Φ h x) (Φ h x) := by rfl

/-- Evaluation lemma for `modProjStep`. -/
@[simp, grind =] lemma modProjStep_apply (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ) (α : ℝ → E → ℝ)
    (Φ : ℝ → E → E) (h : ℝ) (x : E) :
    modProjStep ψ H k α Φ h x = ψ (modProjTime H k α Φ h x) (Φ h x) := by rfl

/-- Exact homogeneous projection time equals `modProjTime` with constant target `H(x)`. -/
theorem homProjTime_eq_modProjTime (H : E → ℝ) (k : ℝ) (Φ : ℝ → E → E) (h : ℝ) (x : E) :
    homProjTime H k Φ h x = modProjTime H k (fun _ y ↦ H y) Φ h x := by rfl

/-- Exact homogeneous projection is the constant-target case `\alpha(h, x) = H(x)` of
`modProjStep`. -/
theorem homProjStep_eq_modProjStep (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ) (Φ : ℝ → E → E) (h : ℝ)
    (x : E) : homProjStep ψ H k Φ h x = modProjStep ψ H k (fun _ y ↦ H y) Φ h x := by rfl

private lemma div_pos_of_mul_pos {a b : ℝ} (hab : 0 < a * b) : 0 < a / b := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero (right_ne_zero_of_mul hab.ne')
  rw [show a / b = (a * b) / b ^ 2 by field_simp [right_ne_zero_of_mul hab.ne']]
  exact div_pos hab hb2

/-- Subset invariant-modulating preservation: when `\alpha(h, x) H(\Phi_h(x)) > 0` and both
`\Phi_h(x)` and `modProjStep` stay in `U`, `H(modProjStep ...) = \alpha(h, x)`. -/
theorem apply_modProjStep_on {ψ : ℝ → E → E} {H : E → ℝ} {U : Set E} {k : ℝ}
    (hψ : IsFlowHomogeneousOn ψ H U k) (hk : k ≠ 0) (α : ℝ → E → ℝ) (Φ : ℝ → E → E) (h : ℝ)
    (x : E) (hΦU : Φ h x ∈ U) (hstepU : modProjStep ψ H k α Φ h x ∈ U)
    (hpos : 0 < α h x * H (Φ h x)) : H (modProjStep ψ H k α Φ h x) = α h x := by
  rw [modProjStep_def, hψ (modProjTime H k α Φ h x) (Φ h x) hΦU hstepU, modProjTime_def,
    ← mul_assoc, mul_one_div_cancel hk, one_mul, Real.exp_log (div_pos_of_mul_pos hpos),
    div_mul_cancel₀ _ (right_ne_zero_of_mul hpos.ne')]

/-- Exact target preservation for `modProjStep` when `H` is globally flow-homogeneous of degree
`k \ne 0` and `\alpha(h, x) H(\Phi_h(x)) > 0`. -/
theorem apply_modProjStep {ψ : ℝ → E → E} {H : E → ℝ} {k : ℝ} (hψ : IsFlowHomogeneous ψ H k)
    (hk : k ≠ 0) (α : ℝ → E → ℝ) (Φ : ℝ → E → E) (h : ℝ) (x : E)
    (hpos : 0 < α h x * H (Φ h x)) : H (modProjStep ψ H k α Φ h x) = α h x :=
  apply_modProjStep_on (hψ.isFlowHomogeneousOn Set.univ) hk α Φ h x trivial trivial hpos

/-- Subset exact invariant preservation `H(\hat{\Phi}_h(x)) = H(x)` for `homProjStep` on `U`. -/
theorem apply_homProjStep_on {ψ : ℝ → E → E} {H : E → ℝ} {U : Set E} {k : ℝ}
    (hψ : IsFlowHomogeneousOn ψ H U k) (hk : k ≠ 0) (Φ : ℝ → E → E) (h : ℝ) (x : E)
    (hΦU : Φ h x ∈ U) (hstepU : homProjStep ψ H k Φ h x ∈ U) (hpos : 0 < H x * H (Φ h x)) :
    H (homProjStep ψ H k Φ h x) = H x :=
  apply_modProjStep_on hψ hk (fun _ y ↦ H y) Φ h x hΦU hstepU hpos

/-- Global exact invariant preservation `H(\hat{\Phi}_h(x)) = H(x)` whenever
`H(x) H(\Phi_h(x)) > 0` and `k \ne 0`. -/
theorem apply_homProjStep {ψ : ℝ → E → E} {H : E → ℝ} {k : ℝ} (hψ : IsFlowHomogeneous ψ H k)
    (hk : k ≠ 0) (Φ : ℝ → E → E) (h : ℝ) (x : E) (hpos : 0 < H x * H (Φ h x)) :
    H (homProjStep ψ H k Φ h x) = H x :=
  apply_modProjStep hψ hk (fun _ y ↦ H y) Φ h x hpos

end HomogeneousAndModulating

/-! ### 3. Order-`p` Accuracy Retention and Uniform Compact Estimates -/

section OrderRetention

private lemma tendsto_pow_succ_nhdsWithin (s : Set ℝ) (p : ℕ) :
    Tendsto (fun h : ℝ ↦ h ^ (p + 1)) (𝓝[s] 0) (𝓝 0) :=
  (by simpa using (continuous_pow (p + 1)).tendsto (0 : ℝ) :
    Tendsto (fun h : ℝ ↦ h ^ (p + 1)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds

private lemma abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) : |Real.log (1 + u)| ≤ 2 * |u| := by
  have habs := abs_le.mp hu; have hpos : 0 < 1 + u := by linarith
  have hlower : -Real.log (1 + u) ≤ 2 * |u| := by
    rw [← Real.log_inv]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have h2 : (1 + u)⁻¹ - 1 = (-u) / (1 + u) := by field_simp [hpos.ne']; ring
    have h3 : (-u) / (1 + u) ≤ |u| / (1 / 2) :=
      div_le_div₀ (abs_nonneg u) (neg_le_abs u) (by norm_num) (by linarith)
    linarith
  exact abs_le.mpr ⟨by linarith,
    (Real.log_le_sub_one_of_pos hpos).trans (by linarith [le_abs_self u, abs_nonneg u])⟩

private lemma exists_lipschitz_ball_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {H : E → F} {x : E}
    (hH : ContDiffAt ℝ 1 H x) :
    ∃ r > 0, ∃ L ≥ 0, ∀ u ∈ Metric.ball x r, ∀ v ∈ Metric.ball x r, ‖H u - H v‖ ≤ L * ‖u - v‖ := by
  obtain ⟨r₁, hr₁, hbound⟩ :=
    Metric.continuousAt_iff.mp (hH.continuousAt_fderiv one_ne_zero) 1 zero_lt_one
  obtain ⟨r₂, hr₂, hdiff⟩ := Metric.eventually_nhds_iff_ball.mp (hH.eventually (by simp))
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, ‖fderiv ℝ H x‖ + 1, by positivity, fun u hu v hv ↦
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ ((hdiff y (Metric.ball_subset_ball (min_le_right _ _) hy)).differentiableAt
        one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy ↦ by linarith [norm_sub_norm_le (fderiv ℝ H y) (fderiv ℝ H x), (by
        simpa [dist_eq_norm] using hbound (lt_of_lt_of_le (Metric.mem_ball.mp hy)
          (min_le_left _ _)) : ‖fderiv ℝ H y - fderiv ℝ H x‖ < 1)])
      (convex_ball x (min r₁ r₂)) hv hu⟩

private lemma norm_flow_sub_le_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ψ : ℝ → E → E} {g : E → E} {z : E} (s : ℝ)
    (hψ_zero : ψ 0 z = z) (hψ_deriv : ∀ τ, HasDerivAt (fun t ↦ ψ t z) (g (ψ τ z)) τ)
    (hg_cont : Continuous g) {Cg : ℝ} (hCg : ∀ τ ∈ uIcc 0 s, ‖g (ψ τ z)‖ ≤ Cg) :
    ‖ψ s z - z‖ ≤ Cg * |s| := by
  rw [show ψ s z - z = ∫ τ in (0 : ℝ)..s, g (ψ τ z) by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hψ_deriv τ) ((hg_cont.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hψ_deriv t).continuousAt)).intervalIntegrable
      0 s), hψ_zero]]
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := s) (f := fun τ ↦ g (ψ τ z)) fun τ hτ ↦ hCg τ (Ioc_subset_Icc_self hτ)

private lemma abs_le_abs_of_mem_uIcc {τ s : ℝ} (hτ : τ ∈ uIcc 0 s) : |τ| ≤ |s| := by
  rcases le_total 0 s with hs0 | hs0
  · rw [uIcc_of_le hs0] at hτ
    exact (abs_of_nonneg hτ.1 ▸ hτ.2).trans ((abs_of_nonneg hs0).symm ▸ le_rfl)
  · rw [uIcc_of_ge hs0] at hτ
    exact (abs_of_nonpos hτ.2 ▸ neg_le_neg hτ.1).trans ((abs_of_nonpos hs0).symm ▸ le_rfl)

private lemma log_div_within_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℝ} {α : ℝ → E → ℝ} {Φ φ : ℝ → E → E} (s : Set ℝ) (x : E) (p : ℕ)
    (hH : ContDiffAt ℝ 1 H x) (hx : H x ≠ 0) (hφ0 : φ 0 x = x)
    (hφc : ContinuousWithinAt (fun h ↦ φ h x) s 0)
    (hΦ : (fun h ↦ Φ h x - φ h x) =O[𝓝[s] 0] (fun h ↦ h ^ (p + 1)))
    (hα : (fun h ↦ α h x - H (φ h x)) =O[𝓝[s] 0] (fun h ↦ h ^ (p + 1))) :
    (∀ᶠ h in 𝓝[s] 0, 0 < α h x * H (Φ h x)) ∧
      (fun h ↦ Real.log (α h x / H (Φ h x))) =O[𝓝[s] 0] (fun h ↦ h ^ (p + 1)) := by
  have hpow := tendsto_pow_succ_nhdsWithin s p
  have hφ_tend : Tendsto (fun h ↦ φ h x) (𝓝[s] 0) (𝓝 x) :=
    (by simpa [ContinuousWithinAt, hφ0] using hφc)
  have hΦ_tend : Tendsto (fun h ↦ Φ h x) (𝓝[s] 0) (𝓝 x) :=
    (by simpa using hφ_tend.add (hΦ.trans_tendsto hpow))
  have hα_tend : Tendsto (fun h ↦ α h x) (𝓝[s] 0) (𝓝 (H x)) :=
    (by simpa using (hH.continuousAt.tendsto.comp hφ_tend).add (hα.trans_tendsto hpow))
  obtain ⟨r, hr, L, _, hLip⟩ := exists_lipschitz_ball_of_contDiffAt hH
  have hδ : (fun h ↦ H (Φ h x) - α h x) =O[𝓝[s] 0] (fun h ↦ h ^ (p + 1)) :=
    (((Asymptotics.isBigO_iff.mpr ⟨L, ((hΦ_tend.eventually (Metric.ball_mem_nhds x hr)).and
      (hφ_tend.eventually (Metric.ball_mem_nhds x hr))).mono fun h ⟨h1, h2⟩ ↦ by
      simpa [Real.norm_eq_abs] using hLip (Φ h x) h1 (φ h x) h2⟩).trans hΦ).sub hα).congr'
      (Eventually.of_forall fun h ↦ by ring) EventuallyEq.rfl
  have hm_pos : 0 < |H x| / 2 := half_pos (abs_pos.mpr hx)
  have hα_lower : ∀ᶠ h in 𝓝[s] 0, |H x| / 2 ≤ |α h x| :=
    (hα_tend.eventually (Metric.ball_mem_nhds (H x) hm_pos)).mono fun h hh ↦ by
      rw [Real.dist_eq] at hh
      linarith [abs_sub_comm (α h x) (H x) ▸ abs_sub_abs_le_abs_sub (H x) (α h x)]
  have hu_isBigO : (fun h ↦ (H (Φ h x) - α h x) / α h x) =O[𝓝[s] 0] (fun h ↦ h ^ (p + 1)) := by
    have hα_inv : (fun h ↦ (α h x)⁻¹) =O[𝓝[s] 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      Asymptotics.isBigO_iff.mpr ⟨(|H x| / 2)⁻¹, hα_lower.mono fun h hh ↦ by
        simp only [Real.norm_eq_abs, abs_inv, abs_one, mul_one]; exact inv_anti₀ hm_pos hh⟩
    simpa [div_eq_mul_inv, one_mul] using hδ.mul hα_inv
  have hu_small : ∀ᶠ h in 𝓝[s] 0, |(H (Φ h x) - α h x) / α h x| ≤ 1 / 2 :=
    (Metric.tendsto_nhds.mp (hu_isBigO.trans_tendsto hpow) (1 / 2) (by norm_num)).mono
      fun h hh ↦ by rw [Real.dist_eq, sub_zero] at hh; exact hh.le
  refine ⟨(hα_lower.and hu_small).mono fun h ⟨hαh, huh⟩ ↦ ?_,
    (Asymptotics.isBigO_iff.mpr ⟨2, (hα_lower.and hu_small).mono fun h ⟨hαh, huh⟩ ↦ ?_⟩).trans
      hu_isBigO⟩
  · have hα_ne : α h x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hm_pos hαh)
    rw [show α h x * H (Φ h x) = (α h x) ^ 2 * (1 + (H (Φ h x) - α h x) / α h x) by
      field_simp [hα_ne]; ring]
    exact mul_pos (sq_pos_of_ne_zero hα_ne) (by linarith [(abs_le.mp huh).1])
  · have hα_ne : α h x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hm_pos hαh)
    rw [show α h x / H (Φ h x) = (1 + (H (Φ h x) - α h x) / α h x)⁻¹ by
      field_simp [hα_ne]; ring, Real.log_inv, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs]
    exact abs_log_one_add_le huh

/-- Eventually along `𝓝[s] 0`, `modProjStep` achieves the exact modulated target value
`\alpha(h, x)`. -/
theorem eventually_apply_modProjStep_within {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ) (α : ℝ → E → ℝ) (Φ φ : ℝ → E → E) (s : Set ℝ)
    (x : E) (p : ℕ) (hψ_hom : IsFlowHomogeneous ψ H k) (hk : k ≠ 0) (hH : ContDiffAt ℝ 1 H x)
    (hx : H x ≠ 0) (hφ0 : φ 0 x = x) (hφc : ContinuousWithinAt (fun h ↦ φ h x) s 0)
    (hΦ : (fun h ↦ Φ h x - φ h x) =O[𝓝[s] 0] (fun h ↦ h ^ (p + 1)))
    (hα : (fun h ↦ α h x - H (φ h x)) =O[𝓝[s] 0] (fun h ↦ h ^ (p + 1))) :
    ∀ᶠ h in 𝓝[s] 0, H (modProjStep ψ H k α Φ h x) = α h x :=
  (log_div_within_spec s x p hH hx hφ0 hφc hΦ hα).1.mono fun h hh ↦
    apply_modProjStep hψ_hom hk α Φ h x hh

/-- Eventually as `h \to 0`, `modProjStep` achieves the exact modulated target value
`\alpha(h, x)`. -/
theorem eventually_apply_modProjStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ) (α : ℝ → E → ℝ) (Φ φ : ℝ → E → E) (x : E)
    (p : ℕ) (hψ_hom : IsFlowHomogeneous ψ H k) (hk : k ≠ 0) (hH : ContDiffAt ℝ 1 H x)
    (hx : H x ≠ 0) (hφ0 : φ 0 x = x) (hφc : ContinuousAt (fun h ↦ φ h x) 0)
    (hΦ : (fun h ↦ Φ h x - φ h x) =O[𝓝 0] (fun h ↦ h ^ (p + 1)))
    (hα : (fun h ↦ α h x - H (φ h x)) =O[𝓝 0] (fun h ↦ h ^ (p + 1))) :
    ∀ᶠ h in 𝓝 0, H (modProjStep ψ H k α Φ h x) = α h x := by
  rw [← nhdsWithin_univ] at hΦ hα ⊢
  exact eventually_apply_modProjStep_within ψ H k α Φ φ Set.univ x p hψ_hom hk hH hx hφ0
    hφc.continuousWithinAt hΦ hα

/-- Restricted-step order-`p` error retention for `modProjStep`: if `\Phi_h(x) - \varphi_h(x)`
and `\alpha(h, x) - H(\varphi_h(x))` are `O(h^{p+1})` along `𝓝[s] 0`, then so is
`\hat{\Phi}_h^{\mathrm{mod}}(x) - \varphi_h(x)`. -/
theorem norm_modProjStep_sub_flow_isBigO_within {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ψ : ℝ → E → E) (g : E → E) (H : E → ℝ) (k : ℝ)
    (α : ℝ → E → ℝ) (Φ φ : ℝ → E → E) (s : Set ℝ) (x : E) (p : ℕ)
    (hψ_cont : ContinuousAt (Function.uncurry ψ) (0, x)) (hψ_zero : ∀ y, ψ 0 y = y)
    (hψ_deriv : ∀ t y, HasDerivAt (fun τ ↦ ψ τ y) (g (ψ t y)) t) (hg_cont : Continuous g)
    (hH : ContDiffAt ℝ 1 H x) (hx : H x ≠ 0) (hφ0 : φ 0 x = x)
    (hφc : ContinuousWithinAt (fun h ↦ φ h x) s 0)
    (hΦ : (fun h ↦ Φ h x - φ h x) =O[𝓝[s] 0] (fun h ↦ h ^ (p + 1)))
    (hα : (fun h ↦ α h x - H (φ h x)) =O[𝓝[s] 0] (fun h ↦ h ^ (p + 1))) :
    (fun h ↦ modProjStep ψ H k α Φ h x - φ h x) =O[𝓝[s] 0] (fun h ↦ h ^ (p + 1)) := by
  have hpow := tendsto_pow_succ_nhdsWithin s p
  have hφ_tend : Tendsto (fun h ↦ φ h x) (𝓝[s] 0) (𝓝 x) :=
    (by simpa [ContinuousWithinAt, hφ0] using hφc)
  have hΦ_tend : Tendsto (fun h ↦ Φ h x) (𝓝[s] 0) (𝓝 x) :=
    (by simpa using hφ_tend.add (hΦ.trans_tendsto hpow))
  have hs_isBigO : (fun h ↦ modProjTime H k α Φ h x) =O[𝓝[s] 0] (fun h ↦ h ^ (p + 1)) :=
    (by simpa [modProjTime_def] using
      (log_div_within_spec s x p hH hx hφ0 hφc hΦ hα).2.const_mul_left (1 / k))
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp
    (hg_cont.continuousAt.comp (by simpa [hψ_zero x] using hψ_cont)) 1 zero_lt_one
  have hproj_diff : (fun h ↦ modProjStep ψ H k α Φ h x - Φ h x) =O[𝓝[s] 0]
      (fun h ↦ modProjTime H k α Φ h x) := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖g x‖ + 1,
      (((hs_isBigO.trans_tendsto hpow).eventually (Metric.ball_mem_nhds 0 hδ)).and
        (hΦ_tend.eventually (Metric.ball_mem_nhds x hδ))).mono fun h ⟨hsδ, hΦδ⟩ ↦ ?_⟩
    rw [modProjStep_def]
    refine norm_flow_sub_le_of_deriv (modProjTime H k α Φ h x) (hψ_zero (Φ h x))
      (fun τ ↦ hψ_deriv τ (Φ h x)) hg_cont fun τ hτ ↦ ?_
    have hdist : dist (τ, Φ h x) (0, x) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using
        lt_of_le_of_lt (abs_le_abs_of_mem_uIcc hτ) (by simpa [Real.dist_eq] using hsδ), hΦδ⟩
    have hsub : dist (g (ψ τ (Φ h x))) (g x) < 1 :=
      (by simpa [Function.uncurry, hψ_zero x] using hbound hdist)
    rw [dist_eq_norm] at hsub; linarith [norm_sub_norm_le (g (ψ τ (Φ h x))) (g x)]
  exact ((hproj_diff.trans hs_isBigO).add hΦ).congr'
    (Eventually.of_forall fun h ↦ by abel_nf) EventuallyEq.rfl

/-- Order-`p` local error retention as `h \to 0` for `modProjStep`. -/
theorem norm_modProjStep_sub_flow_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ψ : ℝ → E → E) (g : E → E) (H : E → ℝ) (k : ℝ) (α : ℝ → E → ℝ)
    (Φ φ : ℝ → E → E) (x : E) (p : ℕ) (hψ_cont : ContinuousAt (Function.uncurry ψ) (0, x))
    (hψ_zero : ∀ y, ψ 0 y = y) (hψ_deriv : ∀ t y, HasDerivAt (fun τ ↦ ψ τ y) (g (ψ t y)) t)
    (hg_cont : Continuous g) (hH : ContDiffAt ℝ 1 H x) (hx : H x ≠ 0) (hφ0 : φ 0 x = x)
    (hφc : ContinuousAt (fun h ↦ φ h x) 0)
    (hΦ : (fun h ↦ Φ h x - φ h x) =O[𝓝 0] (fun h ↦ h ^ (p + 1)))
    (hα : (fun h ↦ α h x - H (φ h x)) =O[𝓝 0] (fun h ↦ h ^ (p + 1))) :
    (fun h ↦ modProjStep ψ H k α Φ h x - φ h x) =O[𝓝 0] (fun h ↦ h ^ (p + 1)) := by
  rw [← nhdsWithin_univ] at hΦ hα ⊢
  exact norm_modProjStep_sub_flow_isBigO_within ψ g H k α Φ φ Set.univ x p hψ_cont hψ_zero
    hψ_deriv hg_cont hH hx hφ0 hφc.continuousWithinAt hΦ hα

/-- Eventually along `𝓝[s] 0`, `homProjStep` preserves `H(x)` identically. -/
theorem eventually_apply_homProjStep_within {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ) (Φ φ : ℝ → E → E) (s : Set ℝ) (x : E) (p : ℕ)
    (hψ_hom : IsFlowHomogeneous ψ H k) (hk : k ≠ 0) (hH : ContDiffAt ℝ 1 H x) (hx : H x ≠ 0)
    (hφ0 : φ 0 x = x) (hφc : ContinuousWithinAt (fun h ↦ φ h x) s 0)
    (hφ_inv : ∀ᶠ h in 𝓝[s] 0, H (φ h x) = H x)
    (hΦ : (fun h ↦ Φ h x - φ h x) =O[𝓝[s] 0] (fun h ↦ h ^ (p + 1))) :
    ∀ᶠ h in 𝓝[s] 0, H (homProjStep ψ H k Φ h x) = H x := by
  simpa [homProjStep_eq_modProjStep] using
    eventually_apply_modProjStep_within ψ H k (fun _ y ↦ H y) Φ φ s x p hψ_hom hk hH hx hφ0
      hφc hΦ ((Asymptotics.isBigO_zero (fun h : ℝ ↦ h ^ (p + 1)) (𝓝[s] 0)).congr'
        (hφ_inv.mono fun h hh ↦ by simp [hh]) EventuallyEq.rfl)

/-- Eventually as `h \to 0`, `homProjStep` preserves `H(x)` identically. -/
theorem eventually_apply_homProjStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ) (Φ φ : ℝ → E → E) (x : E) (p : ℕ)
    (hψ_hom : IsFlowHomogeneous ψ H k) (hk : k ≠ 0) (hH : ContDiffAt ℝ 1 H x) (hx : H x ≠ 0)
    (hφ0 : φ 0 x = x) (hφc : ContinuousAt (fun h ↦ φ h x) 0)
    (hφ_inv : ∀ᶠ h in 𝓝 0, H (φ h x) = H x)
    (hΦ : (fun h ↦ Φ h x - φ h x) =O[𝓝 0] (fun h ↦ h ^ (p + 1))) :
    ∀ᶠ h in 𝓝 0, H (homProjStep ψ H k Φ h x) = H x := by
  rw [← nhdsWithin_univ] at hφ_inv hΦ ⊢
  exact eventually_apply_homProjStep_within ψ H k Φ φ Set.univ x p hψ_hom hk hH hx hφ0
    hφc.continuousWithinAt hφ_inv hΦ

/-- Restricted-step order-`p` local error retention for exact homogeneous projection. -/
theorem norm_homProjStep_sub_flow_isBigO_within {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ψ : ℝ → E → E) (g : E → E) (H : E → ℝ) (k : ℝ)
    (Φ φ : ℝ → E → E) (s : Set ℝ) (x : E) (p : ℕ)
    (hψ_cont : ContinuousAt (Function.uncurry ψ) (0, x)) (hψ_zero : ∀ y, ψ 0 y = y)
    (hψ_deriv : ∀ t y, HasDerivAt (fun τ ↦ ψ τ y) (g (ψ t y)) t) (hg_cont : Continuous g)
    (hH : ContDiffAt ℝ 1 H x) (hx : H x ≠ 0) (hφ0 : φ 0 x = x)
    (hφc : ContinuousWithinAt (fun h ↦ φ h x) s 0) (hφ_inv : ∀ᶠ h in 𝓝[s] 0, H (φ h x) = H x)
    (hΦ : (fun h ↦ Φ h x - φ h x) =O[𝓝[s] 0] (fun h ↦ h ^ (p + 1))) :
    (fun h ↦ homProjStep ψ H k Φ h x - φ h x) =O[𝓝[s] 0] (fun h ↦ h ^ (p + 1)) := by
  simpa [homProjStep_eq_modProjStep] using
    norm_modProjStep_sub_flow_isBigO_within ψ g H k (fun _ y ↦ H y) Φ φ s x p hψ_cont hψ_zero
      hψ_deriv hg_cont hH hx hφ0 hφc hΦ
      ((Asymptotics.isBigO_zero (fun h : ℝ ↦ h ^ (p + 1)) (𝓝[s] 0)).congr'
        (hφ_inv.mono fun h hh ↦ by simp [hh]) EventuallyEq.rfl)

/-- Order-`p` local error retention as `h \to 0` for exact homogeneous projection. -/
theorem norm_homProjStep_sub_flow_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ψ : ℝ → E → E) (g : E → E) (H : E → ℝ) (k : ℝ) (Φ φ : ℝ → E → E)
    (x : E) (p : ℕ) (hψ_cont : ContinuousAt (Function.uncurry ψ) (0, x))
    (hψ_zero : ∀ y, ψ 0 y = y) (hψ_deriv : ∀ t y, HasDerivAt (fun τ ↦ ψ τ y) (g (ψ t y)) t)
    (hg_cont : Continuous g) (hH : ContDiffAt ℝ 1 H x) (hx : H x ≠ 0) (hφ0 : φ 0 x = x)
    (hφc : ContinuousAt (fun h ↦ φ h x) 0) (hφ_inv : ∀ᶠ h in 𝓝 0, H (φ h x) = H x)
    (hΦ : (fun h ↦ Φ h x - φ h x) =O[𝓝 0] (fun h ↦ h ^ (p + 1))) :
    (fun h ↦ homProjStep ψ H k Φ h x - φ h x) =O[𝓝 0] (fun h ↦ h ^ (p + 1)) := by
  rw [← nhdsWithin_univ] at hφ_inv hΦ ⊢
  exact norm_homProjStep_sub_flow_isBigO_within ψ g H k Φ φ Set.univ x p hψ_cont hψ_zero
    hψ_deriv hg_cont hH hx hφ0 hφc.continuousWithinAt hφ_inv hΦ

private lemma mem_cthickening_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {x y z : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ U) (hy : ‖y - x‖ < r / 2)
    (hz : ‖z - y‖ ≤ r / 2) : segment ℝ y z ⊆ Metric.cthickening r U := by
  intro w hw; rcases (segment_eq_image ℝ y z ▸ hw) with ⟨t, ht, rfl⟩
  rw [Metric.mem_cthickening_iff]
  have hwy : ‖((1 - t) • y + t • z) - y‖ ≤ r / 2 := by
    rw [show (1 - t) • y + t • z - y = t • (z - y) by rw [sub_smul, one_smul, smul_sub]; abel_nf,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz
  calc Metric.infEDist ((1 - t) • y + t • z) U
      ≤ edist ((1 - t) • y + t • z) y + (edist y x + Metric.infEDist x U) :=
        Metric.infEDist_le_edist_add_infEDist.trans
          (add_le_add_right Metric.infEDist_le_edist_add_infEDist _)
    _ ≤ ENNReal.ofReal (r / 2) + (ENNReal.ofReal (r / 2) + 0) := by
        simp only [Metric.infEDist_zero_of_mem hx, add_zero, edist_dist, dist_eq_norm]
        exact add_le_add (ENNReal.ofReal_le_ofReal hwy) (ENNReal.ofReal_le_ofReal hy.le)
    _ = ENNReal.ofReal r := by
        rw [add_zero, ← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves]

private lemma exists_uniform_bound_homProjStep_sub_flow_abs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace E] (ψ : ℝ → E → E) (g : E → E) (H : E → ℝ) (k : ℝ)
    (Φ φ : ℝ → E → E) (U V : Set E) (p : ℕ) (h₀ CΦ : ℝ) (hU_compact : IsCompact U)
    (hU_ne : ∀ x ∈ U, H x ≠ 0) (hV_open : IsOpen V) (hUV : U ⊆ V)
    (hH_at : ∀ y ∈ V, ContDiffAt ℝ 1 H y) (hψ_hom : IsFlowHomogeneous ψ H k) (hk : k ≠ 0)
    (hψ_cont : Continuous (Function.uncurry ψ)) (hψ_zero : ∀ y, ψ 0 y = y)
    (hψ_deriv : ∀ t y, HasDerivAt (fun τ ↦ ψ τ y) (g (ψ t y)) t) (hg_cont : Continuous g)
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc (-h₀) h₀ ×ˢ U)) (hφ_zero : ∀ x ∈ U, φ 0 x = x)
    (hh₀ : 0 < h₀) (hφ_inv : ∀ h, |h| ≤ h₀ → ∀ x ∈ U, H (φ h x) = H x)
    (hΦ_err : ∀ h, |h| ≤ h₀ → ∀ x ∈ U, ‖Φ h x - φ h x‖ ≤ CΦ * |h| ^ (p + 1)) :
    ∃ h₁ ∈ Ioc 0 h₀, ∃ C ≥ 0, ∀ h, |h| ≤ h₁ → ∀ x ∈ U,
      H (homProjStep ψ H k Φ h x) = H x ∧
        ‖homProjStep ψ H k Φ h x - φ h x‖ ≤ C * |h| ^ (p + 1) := by
  rcases U.eq_empty_or_nonempty with rfl | hU_ne_empty
  · exact ⟨h₀, ⟨hh₀, le_rfl⟩, 0, le_rfl, fun _ _ _ hx ↦ False.elim hx⟩
  obtain ⟨x₀, hx₀, hx₀_min⟩ := hU_compact.exists_isMinOn hU_ne_empty
    (continuous_abs.comp_continuousOn fun y hy ↦ (hH_at y (hUV hy)).continuousAt.continuousWithinAt)
  obtain ⟨δ₁, hδ₁, hcthickV⟩ := hU_compact.exists_cthickening_subset_open hV_open hUV
  obtain ⟨δ₂, hδ₂, hcthickComp⟩ := hU_compact.exists_isCompact_cthickening
  set mH : ℝ := |H x₀|; set r : ℝ := min δ₁ δ₂; set K₁ : Set E := Metric.cthickening r U
  have hmH : 0 < mH := abs_pos.mpr (hU_ne x₀ hx₀); have hr : 0 < r := lt_min hδ₁ hδ₂
  have hK₁_compact : IsCompact K₁ := hcthickComp.of_isClosed_subset Metric.isClosed_cthickening
    (Metric.cthickening_mono (min_le_right _ _) U)
  have hK₁V : K₁ ⊆ V := (Metric.cthickening_mono (min_le_left _ _) U).trans hcthickV
  obtain ⟨y₀, _, hy₀_max⟩ := hK₁_compact.exists_isMaxOn ⟨x₀, Metric.self_subset_cthickening U hx₀⟩
    (ContinuousOn.norm fun y hy ↦
      (hH_at y (hK₁V hy)).continuousAt_fderiv one_ne_zero |>.continuousWithinAt)
  set LH : ℝ := ‖fderiv ℝ H y₀‖; have _hLH : 0 ≤ LH := norm_nonneg _
  obtain ⟨δφ', hδφ', hφ_ball⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hU_compact).uniformContinuousOn_of_continuous hφ_cont)
    (r / 2) (half_pos hr)
  set δφ : ℝ := min h₀ (δφ' / 2); set CΦ' : ℝ := max CΦ 0; set M₀ : ℝ := max CΦ' (LH * CΦ')
  have hCΦ' : 0 ≤ CΦ' := le_max_right _ _; have hM₀ : 0 ≤ M₀ := le_max_of_le_left hCΦ'
  set h₁ : ℝ := min δφ (min 1 (min (r / (2 * (M₀ + 1))) (mH / (2 * (M₀ + 1)))))
  have hh₁_pos : 0 < h₁ := lt_min (lt_min hh₀ (half_pos hδφ'))
    (lt_min one_pos (lt_min (div_pos hr (by positivity)) (div_pos hmH (by positivity))))
  have hh₁_le_h₀ : h₁ ≤ h₀ := (min_le_left _ _).trans (min_le_left _ _)
  set Smax : ℝ := (2 * LH * CΦ' / (|k| * mH)) * h₁ ^ (p + 1)
  have hSmax : 0 ≤ Smax := by have := abs_pos.mpr hk; positivity
  obtain ⟨⟨τ₀, z₀⟩, _, hτ₀_max⟩ := (isCompact_Icc.prod hK₁_compact).exists_isMaxOn
    ⟨(0, x₀), ⟨⟨neg_nonpos.mpr hSmax, hSmax⟩, Metric.self_subset_cthickening U hx₀⟩⟩
    (hg_cont.comp hψ_cont).norm.continuousOn
  set Cg : ℝ := ‖g (ψ τ₀ z₀)‖
  refine ⟨h₁, ⟨hh₁_pos, hh₁_le_h₀⟩, (2 * Cg * LH / (|k| * mH) + 1) * CΦ',
    by have := abs_pos.mpr hk; positivity, fun h hh x hx ↦ ?_⟩
  have hh_h₀ : |h| ≤ h₀ := hh.trans hh₁_le_h₀
  have hpow_le : |h| ^ (p + 1) ≤ h₁ := (pow_le_pow_left₀ (abs_nonneg h) hh (p + 1)).trans
    ((pow_le_pow_of_le_one hh₁_pos.le ((min_le_right _ _).trans (min_le_left _ _))
      (Nat.succ_pos p)).trans_eq (pow_one h₁))
  have hφ_dist : ‖φ h x - x‖ < r / 2 := by
    have h1 : |h| < δφ' :=
      ((hh.trans (min_le_left _ _)).trans (min_le_right _ _)).trans_lt (half_lt_self hδφ')
    have hdist : dist (h, x) (0, x) < δφ' := by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨by simpa [Real.dist_eq] using h1, by simp [hδφ']⟩
    simpa [Function.uncurry, hφ_zero x hx, dist_eq_norm] using
      hφ_ball (h, x) ⟨abs_le.mp hh_h₀, hx⟩ (0, x) ⟨⟨neg_nonpos.mpr hh₀.le, hh₀.le⟩, hx⟩ hdist
  have hΦ_err_le : ‖Φ h x - φ h x‖ ≤ CΦ' * |h| ^ (p + 1) :=
    (hΦ_err h hh_h₀ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left CΦ 0) (by positivity))
  have hΦ_dist : ‖Φ h x - φ h x‖ ≤ r / 2 :=
    (hΦ_err_le.trans ((mul_le_mul (le_max_left _ _) hpow_le (by positivity) hM₀).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))) hM₀))).trans
      (by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have hsegK₁ := mem_cthickening_segment hr hx hφ_dist hΦ_dist
  have hH_err : |H (Φ h x) - H x| ≤ LH * CΦ' * |h| ^ (p + 1) := by
    rw [← hφ_inv h hh_h₀ x hx, ← Real.norm_eq_abs]
    exact (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ ((hH_at y (hK₁V (hsegK₁ hy))).differentiableAt
        one_ne_zero).hasFDerivAt.hasFDerivWithinAt) (fun y hy ↦ hy₀_max (hsegK₁ hy))
      (convex_segment (φ h x) (Φ h x)) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans
      ((mul_le_mul_of_nonneg_left hΦ_err_le (norm_nonneg _)).trans_eq (by ring))
  have hmHx : mH ≤ |H x| := hx₀_min hx; have hHx_ne : H x ≠ 0 := hU_ne x hx
  have hu_small : |(H (Φ h x) - H x) / H x| ≤ 1 / 2 := by
    rw [abs_div]
    refine ((div_le_div₀ (by positivity) hH_err hmH hmHx).trans (div_le_div_of_nonneg_right
      ((mul_le_mul (le_max_right _ _) hpow_le (by positivity) hM₀).trans (mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hM₀))
      hmH.le)).trans ((div_le_iff₀ hmH).mpr ?_)
    rw [mul_div_assoc']; exact div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith)
  have hmul_pos : 0 < H x * H (Φ h x) := by
    rw [show H x * H (Φ h x) = (H x) ^ 2 * (1 + (H (Φ h x) - H x) / H x) by
      field_simp [hHx_ne]; ring]
    exact mul_pos (sq_pos_of_ne_zero hHx_ne) (by linarith [(abs_le.mp hu_small).1])
  have hs_le : |homProjTime H k Φ h x| ≤ (2 * LH * CΦ' / (|k| * mH)) * |h| ^ (p + 1) := by
    rw [homProjTime_def, one_div, abs_mul, abs_inv, show H x / H (Φ h x) =
      (1 + (H (Φ h x) - H x) / H x)⁻¹ by field_simp [hHx_ne]; ring, Real.log_inv, abs_neg]
    refine (mul_le_mul_of_nonneg_left (abs_log_one_add_le hu_small) (by positivity)).trans ?_
    rw [abs_div]; refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div₀ (by positivity) hH_err hmH hmHx) (by norm_num)) ?_).trans_eq (by ring)
    positivity
  have hproj_err : ‖homProjStep ψ H k Φ h x - Φ h x‖ ≤
      (2 * Cg * LH * CΦ' / (|k| * mH)) * |h| ^ (p + 1) := by
    rw [homProjStep_def]
    exact ((@norm_flow_sub_le_of_deriv E _ _
      (@complete_of_proper E _ (ProperSpace.of_locallyCompactSpace ℝ)) ψ g (Φ h x)
      (homProjTime H k Φ h x) (hψ_zero (Φ h x)) (fun τ ↦ hψ_deriv τ (Φ h x)) hg_cont Cg fun τ hτ ↦
      hτ₀_max (Set.mk_mem_prod (abs_le.mp ((abs_le_abs_of_mem_uIcc hτ).trans (hs_le.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg h) hh (p + 1)) (by positivity)))))
        (hsegK₁ (right_mem_segment ℝ _ _)))).trans
      (mul_le_mul_of_nonneg_left hs_le (norm_nonneg _))).trans_eq (by ring)
  exact ⟨apply_homProjStep hψ_hom hk Φ h x hmul_pos, ((norm_sub_le_norm_sub_add_norm_sub _ (Φ h x)
    _).trans (add_le_add hproj_err hΦ_err_le)).trans_eq (by ring)⟩

/-- Uniform-on-compact-set exact invariant preservation and order-`p` error retention for
`homProjStep` over small positive step sizes `h \in (0, h_1]`. -/
theorem exists_uniform_bound_homProjStep_sub_flow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace E] (ψ : ℝ → E → E) (g : E → E) (H : E → ℝ) (k : ℝ)
    (Φ φ : ℝ → E → E) (U V : Set E) (p : ℕ) (h₀ CΦ : ℝ) (hU_compact : IsCompact U)
    (hU_ne : ∀ x ∈ U, H x ≠ 0) (hV_open : IsOpen V) (hUV : U ⊆ V)
    (hH_diff : ContDiffOn ℝ 1 H V) (hψ_hom : IsFlowHomogeneous ψ H k) (hk : k ≠ 0)
    (hψ_cont : Continuous (Function.uncurry ψ)) (hψ_zero : ∀ y, ψ 0 y = y)
    (hψ_deriv : ∀ t y, HasDerivAt (fun τ ↦ ψ τ y) (g (ψ t y)) t) (hg_cont : Continuous g)
    (hφ_cont : Continuous (Function.uncurry φ)) (hφ_zero : ∀ x ∈ U, φ 0 x = x) (hh₀ : 0 < h₀)
    (hφ_inv : ∀ h ∈ Ioc 0 h₀, ∀ x ∈ U, H (φ h x) = H x)
    (hΦ_err : ∀ h ∈ Ioc 0 h₀, ∀ x ∈ U, ‖Φ h x - φ h x‖ ≤ CΦ * h ^ (p + 1)) :
    ∃ h₁ ∈ Ioc 0 h₀, ∃ C ≥ 0, ∀ h ∈ Ioc 0 h₁, ∀ x ∈ U,
      H (homProjStep ψ H k Φ h x) = H x ∧ ‖homProjStep ψ H k Φ h x - φ h x‖ ≤ C * h ^ (p + 1) := by
  obtain ⟨h₁, hh₁, C, hC, hbound⟩ := exists_uniform_bound_homProjStep_sub_flow_abs ψ g H k
    (fun h x ↦ if 0 < h then Φ h x else x) (fun h x ↦ φ (max h 0) x) U V p h₀ (max CΦ 0)
    hU_compact hU_ne hV_open hUV (fun y hy ↦ hH_diff.contDiffAt (hV_open.mem_nhds hy))
    hψ_hom hk hψ_cont hψ_zero hψ_deriv hg_cont
    (hφ_cont.comp ((continuous_fst.max continuous_const).prodMk continuous_snd)).continuousOn
    (fun x hx ↦ by simp [hφ_zero x hx]) hh₀
    (fun h hh x hx ↦ by
      rcases lt_or_ge 0 h with ht | ht
      · simp only [max_eq_left ht.le]; exact hφ_inv h ⟨ht, (abs_le.mp hh).2⟩ x hx
      · simp [max_eq_right ht, hφ_zero x hx])
    (fun h hh x hx ↦ by
      rcases lt_or_ge 0 h with ht | ht
      · simp only [ht, ↓reduceIte, max_eq_left ht.le, abs_of_pos ht]
        exact (hΦ_err h ⟨ht, (abs_le.mp hh).2⟩ x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left CΦ 0) (by positivity))
      · simp only [not_lt.mpr ht, ↓reduceIte, max_eq_right ht, hφ_zero x hx, sub_self, norm_zero]
        positivity)
  refine ⟨h₁, hh₁, C, hC, fun h hh x hx ↦ ?_⟩
  have hspec := hbound h (by rw [abs_of_pos hh.1]; exact hh.2) x hx
  rwa [show homProjStep ψ H k (fun h x ↦ if 0 < h then Φ h x else x) h x = homProjStep ψ H k Φ h x
    by simp only [homProjStep_def, homProjTime_def, hh.1, ↓reduceIte],
    show φ (max h 0) x = φ h x by simp [hh.1.le], abs_of_pos hh.1] at hspec

end OrderRetention

/-! ### 4. Equivalence with Standard Projection Methods -/

section StandardEquivalence

/-- Displacement direction `v_h(x) = \psi_{s(x, h)}(\Phi_h(x)) - \Phi_h(x)` realizing
`homProjStep` as a standard projection method with unit multiplier `\lambda = 1`. -/
noncomputable def homProjDir {E : Type*} [Sub E] (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ)
    (Φ : ℝ → E → E) (h : ℝ) (x : E) : E := ψ (homProjTime H k Φ h x) (Φ h x) - Φ h x

/-- Definitional unfolding of `homProjDir`. -/
lemma homProjDir_def {E : Type*} [Sub E] (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ) (Φ : ℝ → E → E)
    (h : ℝ) (x : E) : homProjDir ψ H k Φ h x = ψ (homProjTime H k Φ h x) (Φ h x) - Φ h x := by
  rfl

/-- Evaluation lemma for `homProjDir`. -/
@[simp, grind =] lemma homProjDir_apply {E : Type*} [Sub E] (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ)
    (Φ : ℝ → E → E) (h : ℝ) (x : E) :
    homProjDir ψ H k Φ h x = ψ (homProjTime H k Φ h x) (Φ h x) - Φ h x := by rfl

/-- Integral representation of `homProjDir` along the generator `g` of `\psi`. -/
theorem homProjDir_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ψ : ℝ → E → E) (g : E → E) (H : E → ℝ) (k : ℝ) (Φ : ℝ → E → E)
    (h : ℝ) (x : E) (hψ_zero : ψ 0 (Φ h x) = Φ h x)
    (hψ_deriv : ∀ τ, HasDerivAt (fun t ↦ ψ t (Φ h x)) (g (ψ τ (Φ h x))) τ)
    (hg_cont : Continuous g) :
    homProjDir ψ H k Φ h x = ∫ τ in (0 : ℝ)..homProjTime H k Φ h x, g (ψ τ (Φ h x)) := by
  rw [homProjDir_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hψ_deriv τ) ((hg_cont.comp (continuous_iff_continuousAt.mpr fun t ↦
      (hψ_deriv t).continuousAt)).intervalIntegrable 0 (homProjTime H k Φ h x)), hψ_zero]

/-- Exact homogeneous projection is a standard projection method at `(h, x)` with unit multiplier
`\lambda = 1` and integral tangent-average direction
`\int_0^{s(x, h)} g(\psi_\tau(\Phi_h(x)))\,d\tau`. -/
theorem isProjectionMethodAt_homProjStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ψ : ℝ → E → E) (g : E → E) (H : E → ℝ) (k : ℝ) (Φ : ℝ → E → E)
    (h : ℝ) (x : E) (hψ_hom : IsFlowHomogeneous ψ H k) (hk : k ≠ 0)
    (hpos : 0 < H x * H (Φ h x)) (hψ_zero : ∀ y, ψ 0 y = y)
    (hψ_deriv : ∀ t y, HasDerivAt (fun τ ↦ ψ τ y) (g (ψ t y)) t) (hg_cont : Continuous g) :
    IsProjectionMethodAt H (homProjStep ψ H k Φ) Φ
      (fun h' x' ↦ ∫ τ in (0 : ℝ)..homProjTime H k Φ h' x', g (ψ τ (Φ h' x'))) h x := by
  refine ⟨1, ?_, apply_homProjStep hψ_hom hk Φ h x hpos⟩
  dsimp only; rw [one_smul, ← homProjDir_eq_intervalIntegral ψ g H k Φ h x (hψ_zero (Φ h x))
    (fun τ ↦ hψ_deriv τ (Φ h x)) hg_cont, homProjDir_def, homProjStep_def, add_sub_cancel]

/-- Exact homogeneous projection is a standard projection method at `(h, x)` with unit multiplier
`\lambda = 1` and displacement direction `homProjDir`. -/
theorem isProjectionMethodAt_homProjStep_dir {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ψ : ℝ → E → E) (H : E → ℝ) (k : ℝ) (Φ : ℝ → E → E) (h : ℝ) (x : E)
    (hψ_hom : IsFlowHomogeneous ψ H k) (hk : k ≠ 0) (hpos : 0 < H x * H (Φ h x)) :
    IsProjectionMethodAt H (homProjStep ψ H k Φ) Φ (homProjDir ψ H k Φ) h x :=
  ⟨1, by rw [one_smul, homProjDir_def, homProjStep_def, add_sub_cancel],
    apply_homProjStep hψ_hom hk Φ h x hpos⟩

/-- Closed-form matrix exponential displacement direction `(e^{s(x, h) A} - I)\Phi_h(x)` for a
linear symmetry flow `linearAction A`. -/
theorem homProjDir_linearAction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (k : ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) : homProjDir (linearAction A) H k Φ h x =
      WithLp.toLp 2 ((NormedSpace.exp (homProjTime H k Φ h x • A) - 1) *ᵥ (Φ h x).ofLp) := by
  ext i; simp [linearAction_def, Matrix.sub_mulVec, Matrix.one_mulVec]

end StandardEquivalence

/-! ### 5. Simultaneous Multi-Invariant Linear Homogeneous Projection -/

section MultiInvariantLinear

open scoped Matrix.Norms.Operator

/-- Multi-parameter commuting linear flow `\psi_s(x) = \exp(\sum_j s_j A_j) x` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def commutingLinearAction {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (s : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (NormedSpace.exp (∑ j : Fin m, s j • A j) *ᵥ x.ofLp)

/-- Definitional unfolding of `commutingLinearAction`. -/
lemma commutingLinearAction_def {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (s : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) : commutingLinearAction A s x =
      WithLp.toLp 2 (NormedSpace.exp (∑ j : Fin m, s j • A j) *ᵥ x.ofLp) := by rfl

/-- Coordinatewise evaluation of `commutingLinearAction`. -/
@[simp, grind =] lemma commutingLinearAction_apply {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (s : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : commutingLinearAction A s x i =
      (NormedSpace.exp (∑ j : Fin m, s j • A j) *ᵥ x.ofLp) i := by rfl

/-- Evaluating `commutingLinearAction` at `s = 0` gives the identity. -/
@[simp] theorem commutingLinearAction_zero {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : commutingLinearAction A 0 x = x := by
  ext i; simp [commutingLinearAction_def, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- Product factorization `\exp(\sum_j s_j A_j) x = (\prod_j \exp(s_j A_j)) x` for pairwise
commuting matrices `A_j`. -/
theorem commutingLinearAction_eq_prod {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hcomm : ∀ i j : Fin m, Commute (A i) (A j)) (s : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : commutingLinearAction A s x =
      WithLp.toLp 2 ((Finset.univ.noncommProd (fun j : Fin m ↦ NormedSpace.exp (s j • A j))
        fun i _ j _ _ ↦ ((hcomm i j).smul_left (s i)).smul_right (s j) |>.exp) *ᵥ x.ofLp) := by
  rw [commutingLinearAction_def, Matrix.exp_sum_of_commute Finset.univ (fun j : Fin m ↦ s j • A j)
    fun i _ j _ _ ↦ ((hcomm i j).smul_left (s i)).smul_right (s j)]

/-- Multi-parameter scaling law `H_i(\psi_s(x)) = \exp((K s)_i) H_i(x)` when each `H_i` is
flow-homogeneous of degree `K_{ij}` under `linearAction (A j)`. -/
theorem apply_commutingLinearAction {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hcomm : ∀ i j : Fin m, Commute (A i) (A j)) (H : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ)
    (hH : ∀ i j : Fin m, IsFlowHomogeneous (linearAction (A j)) (H i) (K i j))
    (s : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    H i (commutingLinearAction A s x) = Real.exp ((K *ᵥ s) i) * H i x := by
  classical
  have hsubset : ∀ S : Finset (Fin m),
      H i (WithLp.toLp 2 (NormedSpace.exp (∑ j ∈ S, s j • A j) *ᵥ x.ofLp)) =
        Real.exp (∑ j ∈ S, K i j * s j) * H i x := by
    intro S; induction S using Finset.induction_on with
    | empty => simp [NormedSpace.exp_zero, Matrix.one_mulVec]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.exp_add_of_commute _ _
        (Commute.sum_right S _ _ fun j _ ↦ ((hcomm a j).smul_left (s a)).smul_right (s j)),
        ← Matrix.mulVec_mulVec, ← linearAction_def (A a) (s a)
          (WithLp.toLp 2 (NormedSpace.exp (∑ j ∈ S, s j • A j) *ᵥ x.ofLp)),
        hH i a (s a) _, ih, Real.exp_add, mul_assoc]
  simpa [commutingLinearAction_def, Matrix.mulVec, dotProduct] using hsubset Finset.univ

/-- Simultaneous multi-invariant linear homogeneous projection step
`\psi_{K^{-1} b}(\Phi_h(x))` where `b_i = \ln(H_i(x) / H_i(\Phi_h(x)))`. -/
noncomputable def multiLinearHomProjStep {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (H : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  commutingLinearAction A (K⁻¹ *ᵥ fun i ↦ Real.log (H i x / H i (Φ h x))) (Φ h x)

/-- Definitional unfolding of `multiLinearHomProjStep`. -/
lemma multiLinearHomProjStep_def {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (H : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : multiLinearHomProjStep A H K Φ h x =
      commutingLinearAction A (K⁻¹ *ᵥ fun i ↦ Real.log (H i x / H i (Φ h x))) (Φ h x) := by rfl

/-- Coordinatewise evaluation of `multiLinearHomProjStep`. -/
@[simp, grind =] lemma multiLinearHomProjStep_apply {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (H : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) : multiLinearHomProjStep A H K Φ h x j =
      commutingLinearAction A (K⁻¹ *ᵥ fun i ↦ Real.log (H i x / H i (Φ h x))) (Φ h x) j := by
  rfl

/-- Simultaneous exact preservation of all `m` invariants `H_i` by `multiLinearHomProjStep`
when the degree matrix `K` is invertible and `H_i(x) H_i(\Phi_h(x)) > 0` for each `i`. -/
theorem apply_multiLinearHomProjStep {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hcomm : ∀ i j : Fin m, Commute (A i) (A j)) (H : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ)
    (hH : ∀ i j : Fin m, IsFlowHomogeneous (linearAction (A j)) (H i) (K i j))
    (hK : IsUnit K.det) (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hpos : ∀ i : Fin m, 0 < H i x * H i (Φ h x)) (i : Fin m) :
    H i (multiLinearHomProjStep A H K Φ h x) = H i x := by
  rw [multiLinearHomProjStep_def, apply_commutingLinearAction A hcomm H K hH,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hK, Matrix.one_mulVec,
    Real.exp_log (div_pos_of_mul_pos (hpos i)),
    div_mul_cancel₀ _ (right_ne_zero_of_mul (hpos i).ne')]

private lemma norm_toLp_mulVec_le {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖WithLp.toLp 2 (N *ᵥ v.ofLp)‖ ≤ (n : ℝ) * ‖N‖ * ‖v‖ := by
  have hcomp : ∀ i : Fin n, ‖(N *ᵥ v.ofLp) i‖ ≤ ‖N‖ * ‖v‖ := fun i ↦
    (norm_le_pi_norm _ i).trans ((Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ PiLp.norm_apply_le _ j)
      (norm_nonneg _)))
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2)).trans ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg n),
    Real.sqrt_sq (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (Nat.one_le_cast.mpr hn) (by norm_num)⟩

/-- Order-`p` local error retention as `h \to 0` for `multiLinearHomProjStep`. -/
theorem norm_multiLinearHomProjStep_sub_flow_isBigO {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (H : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) (Φ φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : ℕ) (hH_diff : ∀ i : Fin m, ContDiffAt ℝ 1 (H i) x)
    (hx : ∀ i : Fin m, H i x ≠ 0) (hφ0 : φ 0 x = x) (hφc : ContinuousAt (fun h ↦ φ h x) 0)
    (hφ_inv : ∀ i : Fin m, ∀ᶠ h in 𝓝 0, H i (φ h x) = H i x)
    (hΦ : (fun h ↦ Φ h x - φ h x) =O[𝓝 0] (fun h ↦ h ^ (p + 1))) :
    (fun h ↦ multiLinearHomProjStep A H K Φ h x - φ h x) =O[𝓝 0] (fun h ↦ h ^ (p + 1)) := by
  have hpow : Tendsto (fun h : ℝ ↦ h ^ (p + 1)) (𝓝 0) (𝓝 0) :=
    (by simpa using (continuous_pow (p + 1)).tendsto (0 : ℝ))
  have hb_isBigO : ∀ i : Fin m,
      (fun h ↦ Real.log (H i x / H i (Φ h x))) =O[𝓝 0] (fun h ↦ h ^ (p + 1)) := fun i ↦ by
    simpa using (log_div_within_spec Set.univ x p (hH_diff i) (hx i) hφ0
      hφc.continuousWithinAt (by simpa using hΦ) (by
        simpa using (Asymptotics.isBigO_zero (fun h : ℝ ↦ h ^ (p + 1)) (𝓝 0)).congr'
          ((hφ_inv i).mono fun h hh ↦ by simp [hh]) EventuallyEq.rfl)).2
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun h ↦ ∑ j : Fin m, (K⁻¹ *ᵥ fun i ↦ Real.log (H i x / H i (Φ h x))) j • A j
  have hM_isBigO : M =O[𝓝 0] (fun h ↦ h ^ (p + 1)) := by
    refine Asymptotics.IsBigO.fun_sum fun j _ ↦ ?_
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (show
        (fun h ↦ (K⁻¹ *ᵥ fun i ↦ Real.log (H i x / H i (Φ h x))) j) =O[𝓝 0] _ by
      simp only [Matrix.mulVec, dotProduct]
      exact Asymptotics.IsBigO.fun_sum fun i _ ↦ (hb_isBigO i).const_mul_left (K⁻¹ j i))
    exact Asymptotics.isBigO_iff.mpr ⟨C * ‖A j‖, hC.mono fun h hh ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq (by ring)⟩
  have hexpM : (fun h ↦ NormedSpace.exp (M h) - 1) =O[𝓝 0] (fun h ↦ h ^ (p + 1)) := by
    have hexp_diff := (NormedSpace.exp_analytic (𝕂 := ℝ)
      (0 : Matrix (Fin n) (Fin n) ℝ)).differentiableAt.isBigO_sub
    have hcomp := hexp_diff.comp_tendsto (hM_isBigO.trans_tendsto hpow)
    simp only [Function.comp_def, sub_zero, NormedSpace.exp_zero] at hcomp
    exact hcomp.trans hM_isBigO
  obtain ⟨CΦb, hCΦb⟩ := (by simpa [hφ0] using hφc.tendsto.add (hΦ.trans_tendsto hpow) :
    Tendsto (fun h ↦ Φ h x) (𝓝 0) (𝓝 x)).norm.isBoundedUnder_le
  obtain ⟨CM, hCM⟩ := Asymptotics.isBigO_iff.mp hexpM
  have hproj_diff : (fun h ↦ multiLinearHomProjStep A H K Φ h x - Φ h x) =O[𝓝 0]
      (fun h ↦ h ^ (p + 1)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(n : ℝ) * CM * max CΦb 0,
      (hCM.and hCΦb).mono fun h ⟨hhM, hhΦ⟩ ↦ ?_⟩
    rw [show multiLinearHomProjStep A H K Φ h x - Φ h x =
        WithLp.toLp 2 ((NormedSpace.exp (M h) - 1) *ᵥ (Φ h x).ofLp) by
      ext i; simp [multiLinearHomProjStep_def, commutingLinearAction_def, M,
        Matrix.sub_mulVec, Matrix.one_mulVec]]
    exact (norm_toLp_mulVec_le _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hhM
      (Nat.cast_nonneg n)) (hhΦ.trans (le_max_left CΦb 0)) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg n) ((norm_nonneg _).trans hhM))).trans_eq (by ring))
  exact (hproj_diff.add hΦ).congr' (Eventually.of_forall fun h ↦ by abel_nf) EventuallyEq.rfl

end MultiInvariantLinear

/-! ### 6. Cyclic Alternating Homogeneous Projection -/

section AlternatingProjection

/-- `j`-step cyclic alternating homogeneous projection sequence `x^{(j)}` cycling through `m`
invariants `H_0, \dots, H_{m-1}` via `homProjStep`. -/
noncomputable def altHomProjStep {E : Type*} {m : ℕ} [NeZero m]
    (ψ : Fin m → ℝ → E → E) (H : Fin m → E → ℝ) (k : Fin m → ℝ)
    (Φ : ℝ → E → E) (h : ℝ) (x : E) : ℕ → E
  | 0 => x
  | j + 1 =>
    let idx : Fin m := ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩
    homProjStep (ψ idx) (H idx) (k idx) Φ h (altHomProjStep ψ H k Φ h x j)

/-- Definitional unfolding of `altHomProjStep`. -/
lemma altHomProjStep_def {E : Type*} {m : ℕ} [NeZero m]
    (ψ : Fin m → ℝ → E → E) (H : Fin m → E → ℝ) (k : Fin m → ℝ)
    (Φ : ℝ → E → E) (h : ℝ) (x : E) :
    altHomProjStep ψ H k Φ h x = fun n ↦ match n with
      | 0 => x
      | j + 1 =>
        let idx : Fin m := ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩
        homProjStep (ψ idx) (H idx) (k idx) Φ h (altHomProjStep ψ H k Φ h x j) := by
  funext n; cases n with
  | zero => rfl
  | succ j => rfl

/-- Base step `j = 0` of `altHomProjStep` equals the initial state `x`. -/
@[simp, grind =] lemma altHomProjStep_zero {E : Type*} {m : ℕ} [NeZero m]
    (ψ : Fin m → ℝ → E → E) (H : Fin m → E → ℝ) (k : Fin m → ℝ)
    (Φ : ℝ → E → E) (h : ℝ) (x : E) : altHomProjStep ψ H k Φ h x 0 = x := by rfl

/-- Recursive step `j + 1` of `altHomProjStep` applies `homProjStep` to invariant `j % m`. -/
@[simp, grind =] lemma altHomProjStep_succ {E : Type*} {m : ℕ} [NeZero m]
    (ψ : Fin m → ℝ → E → E) (H : Fin m → E → ℝ) (k : Fin m → ℝ)
    (Φ : ℝ → E → E) (h : ℝ) (x : E) (j : ℕ) : altHomProjStep ψ H k Φ h x (j + 1) =
      homProjStep (ψ ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩) (H ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩)
        (k ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩) Φ h (altHomProjStep ψ H k Φ h x j) := by rfl

/-- Sub-step invariant restoration: step `j + 1` of `altHomProjStep` restores the `(j % m)`-th
invariant relative to the state after `j` sub-steps. -/
theorem apply_last_altHomProjStep {E : Type*} {m : ℕ} [NeZero m]
    (ψ : Fin m → ℝ → E → E) (H : Fin m → E → ℝ) (k : Fin m → ℝ)
    (Φ : ℝ → E → E) (h : ℝ) (x : E) (j : ℕ)
    (hψ : IsFlowHomogeneous (ψ ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩)
      (H ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩) (k ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩))
    (hk : k ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩ ≠ 0)
    (hpos : 0 < H ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩ (altHomProjStep ψ H k Φ h x j) *
      H ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩ (Φ h (altHomProjStep ψ H k Φ h x j))) :
    H ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩ (altHomProjStep ψ H k Φ h x (j + 1)) =
      H ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩ (altHomProjStep ψ H k Φ h x j) := by
  rw [altHomProjStep_succ]; exact apply_homProjStep hψ hk Φ h (altHomProjStep ψ H k Φ h x j) hpos

private lemma prod_mem_ball_of_half {E : Type*} [NormedAddCommGroup E] {x z : E} {t a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht : |t| ≤ a / 2) (hz : z ∈ Metric.closedBall x (a / 2)) :
    (t, z) ∈ Metric.ball (0, x) b := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨by rw [Real.dist_eq, sub_zero]; exact (lt_of_le_of_lt ht (half_lt_self ha)).trans_le hab,
    (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self ha)).trans_le hab⟩

private lemma prod_mem_ball_step {E : Type*} [NormedAddCommGroup E] {x z : E}
    {h a b r δ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : |h| ≤ δ) (hδ : δ ≤ a / 2)
    (hr : r ≤ a / 2) (hz : z ∈ Metric.closedBall x r) :
    (h, z) ∈ Metric.ball (0, x) b :=
  prod_mem_ball_of_half ha hab (hh.trans hδ) (Metric.closedBall_subset_closedBall hr hz)

/-- Order-`p` local error retention over a full `m`-step cycle of cyclic alternating homogeneous
projection: `altHomProjStep \psi H k \Phi h x m - \varphi_{m h}(x) = O(h^{p+1})`. -/
theorem norm_altHomProjStep_sub_flow_isBigO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace E] {m : ℕ} [NeZero m] (ψ : Fin m → ℝ → E → E)
    (g : Fin m → E → E) (H : Fin m → E → ℝ) (k : Fin m → ℝ) (Φ φ : ℝ → E → E) (x : E) (p : ℕ)
    (hψ_hom : ∀ i : Fin m, IsFlowHomogeneous (ψ i) (H i) (k i)) (hk : ∀ i : Fin m, k i ≠ 0)
    (hψ_cont : ∀ i : Fin m, Continuous (Function.uncurry (ψ i)))
    (hψ_zero : ∀ i : Fin m, ∀ y, ψ i 0 y = y)
    (hψ_deriv : ∀ i : Fin m, ∀ t y, HasDerivAt (fun τ ↦ ψ i τ y) (g i (ψ i t y)) t)
    (hg_cont : ∀ i : Fin m, Continuous (g i)) (hH_diff : ∀ i : Fin m, ContDiffAt ℝ 1 (H i) x)
    (hx : ∀ i : Fin m, H i x ≠ 0) (hφ_diff : ContDiffAt ℝ 1 (Function.uncurry φ) (0, x))
    (hφ_zero : ∀ y, φ 0 y = y) (hφ_add : ∀ s t y, φ (s + t) y = φ s (φ t y))
    (hφ_inv : ∀ i : Fin m, ∀ᶠ q : ℝ × E in 𝓝 (0, x), H i (φ q.1 q.2) = H i q.2)
    (hΦ : ∃ h₀ > 0, ∃ r₀ > 0, ∃ CΦ ≥ 0,
      ∀ h, |h| ≤ h₀ → ∀ z ∈ Metric.closedBall x r₀, ‖Φ h z - φ h z‖ ≤ CΦ * |h| ^ (p + 1)) :
    (fun h ↦ altHomProjStep ψ H k Φ h x m - φ (m * h) x) =O[𝓝 0] (fun h ↦ h ^ (p + 1)) := by
  obtain ⟨h₀, hh₀, r₀, hr₀, CΦ, _, hΦ_err⟩ := hΦ
  have hH_open : ∀ i : Fin m, ∃ r₁ > 0, (∀ y ∈ Metric.ball x r₁, ContDiffAt ℝ 1 (H i) y) ∧
      (∀ y ∈ Metric.ball x r₁, H i y ≠ 0) := fun i ↦ by
    obtain ⟨r₁, hr₁, hdiff₁⟩ :=
      Metric.eventually_nhds_iff_ball.mp ((hH_diff i).eventually (by simp))
    obtain ⟨r₂, hr₂, hne₂⟩ :=
      Metric.eventually_nhds_iff_ball.mp ((hH_diff i).continuousAt.eventually_ne (hx i))
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ hdiff₁ y (Metric.ball_subset_ball
      (min_le_left _ _) hy), fun y hy ↦ hne₂ y (Metric.ball_subset_ball (min_le_right _ _) hy)⟩
  choose rH hrH hH_ball hH_ne_ball using hH_open
  obtain ⟨rφ, hrφ, Lφ, _, hφ_lip_ball⟩ := exists_lipschitz_ball_of_contDiffAt hφ_diff
  obtain ⟨rφ_c, hrφ_c, hφ_at_ball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hφ_diff.eventually (by simp))
  obtain ⟨r_inv, hr_inv, hinv_ball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (eventually_all.mpr hφ_inv)
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, NeZero.pos m⟩, Finset.mem_univ _⟩
  set r_Hmin : ℝ := (Finset.univ : Finset (Fin m)).inf' hm_ne rH; set rφ' : ℝ := min rφ rφ_c
  set r : ℝ := min r₀ (min (rφ' / 2) (min (r_inv / 2) (r_Hmin / 2)))
  set U : Set E := Metric.closedBall x r; set δφ : ℝ := min h₀ (min (rφ' / 2) (r_inv / 2))
  have hr_Hmin : 0 < r_Hmin := (Finset.lt_inf'_iff hm_ne).mpr fun i _ ↦ hrH i
  have hrφ' : 0 < rφ' := lt_min hrφ hrφ_c
  have hr : 0 < r :=
    lt_min hr₀ (lt_min (half_pos hrφ') (lt_min (half_pos hr_inv) (half_pos hr_Hmin)))
  have hδφ : 0 < δφ := lt_min hh₀ (lt_min (half_pos hrφ') (half_pos hr_inv))
  have hr_rφ : r ≤ rφ' / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδφ_rφ : δφ ≤ rφ' / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hstep_bound : ∀ i : Fin m, ∃ h₁ ∈ Ioc 0 δφ, ∃ C ≥ 0, ∀ h, |h| ≤ h₁ → ∀ z ∈ U,
      ‖homProjStep (ψ i) (H i) (k i) Φ h z - φ h z‖ ≤ C * |h| ^ (p + 1) := fun i ↦ by
    have hUVi : U ⊆ Metric.ball x (rH i) := fun z hz ↦ lt_of_le_of_lt
      ((Metric.mem_closedBall.mp hz).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))))
      ((half_lt_self hr_Hmin).trans_le (Finset.inf'_le rH (Finset.mem_univ i)))
    obtain ⟨h₁, hh₁, C, hC, hb⟩ := exists_uniform_bound_homProjStep_sub_flow_abs (ψ i) (g i) (H i)
      (k i) Φ φ U (Metric.ball x (rH i)) p δφ CΦ
      (@isCompact_closedBall E _ (ProperSpace.of_locallyCompactSpace ℝ (E := E)) x r)
      (fun z hz ↦ hH_ne_ball i z (hUVi hz)) Metric.isOpen_ball hUVi (hH_ball i) (hψ_hom i)
      (hk i) (hψ_cont i) (hψ_zero i) (hψ_deriv i) (hg_cont i) (fun ⟨t, z⟩ ⟨ht, hz⟩ ↦
        (hφ_at_ball (t, z) (prod_mem_ball_step hrφ' (min_le_right rφ rφ_c) (abs_le.mpr ht) hδφ_rφ
          hr_rφ hz)).continuousAt.continuousWithinAt) (fun z _ ↦ hφ_zero z) hδφ
      (fun h hh z hz ↦ hinv_ball (h, z) (prod_mem_ball_step hr_inv le_rfl hh
        ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))) hz) i)
      fun h hh z hz ↦ hΦ_err h (hh.trans (min_le_left _ _)) z
        (Metric.closedBall_subset_closedBall (min_le_left _ _) hz)
    exact ⟨h₁, hh₁, C, hC, fun h hh z hz ↦ (hb h hh z hz).2⟩
  choose h₁ hh₁ C_step _ hb_step using hstep_bound
  set h_star : ℝ := (Finset.univ : Finset (Fin m)).inf' hm_ne h₁
  set C_star : ℝ := (Finset.univ : Finset (Fin m)).sup' hm_ne C_step
  have hh_star_pos : 0 < h_star := (Finset.lt_inf'_iff hm_ne).mpr fun i _ ↦ (hh₁ i).1
  have hpow : Tendsto (fun h : ℝ ↦ h ^ (p + 1)) (𝓝 0) (𝓝 0) :=
    (by simpa using (continuous_pow (p + 1)).tendsto (0 : ℝ))
  have hφ_mul_tend : ∀ c : ℝ, Tendsto (fun h : ℝ ↦ φ (c * h) x) (𝓝 0) (𝓝 x) := fun c ↦ by
    have h0 : Function.uncurry φ ((0 : ℝ), x) = x := hφ_zero x
    exact (h0 ▸ hφ_diff.continuousAt.tendsto).comp
      (((continuous_const.mul continuous_id).prodMk continuous_const).tendsto' 0 (0, x) (by simp))
  have hind : ∀ j : ℕ, Tendsto (fun h ↦ altHomProjStep ψ H k Φ h x j) (𝓝 0) (𝓝 x) ∧
      (fun h ↦ altHomProjStep ψ H k Φ h x j - φ ((j : ℝ) * h) x) =O[𝓝 0]
        (fun h ↦ h ^ (p + 1)) := by
    intro j; induction j with
    | zero => exact ⟨by simp [altHomProjStep_zero], by
        simp only [altHomProjStep_zero, Nat.cast_zero, zero_mul, hφ_zero x, sub_self]
        exact Asymptotics.isBigO_zero _ _⟩
    | succ j ih =>
      rcases ih with ⟨hy_tend, hy_err⟩
      let idx : Fin m := ⟨j % m, Nat.mod_lt j (NeZero.pos m)⟩
      have hev_h : ∀ᶠ h in 𝓝 (0 : ℝ), |h| ≤ h_star :=
        eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hh_star_pos) fun h hh ↦ by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh; exact hh.le
      have hev_y : ∀ᶠ h in 𝓝 (0 : ℝ), altHomProjStep ψ H k Φ h x j ∈ U :=
        (hy_tend.eventually (Metric.ball_mem_nhds x hr)).mono fun _ hh ↦
          Metric.ball_subset_closedBall hh
      have hev_φ : ∀ᶠ h in 𝓝 (0 : ℝ), φ ((j : ℝ) * h) x ∈ U :=
        ((hφ_mul_tend j).eventually (Metric.ball_mem_nhds x hr)).mono fun _ hh ↦
          Metric.ball_subset_closedBall hh
      have hterm1 : (fun h ↦ homProjStep (ψ idx) (H idx) (k idx) Φ h
          (altHomProjStep ψ H k Φ h x j) - φ h (altHomProjStep ψ H k Φ h x j)) =O[𝓝 0]
          (fun h ↦ h ^ (p + 1)) :=
        Asymptotics.isBigO_iff.mpr ⟨C_star, (hev_h.and hev_y).mono fun h ⟨hh, hy⟩ ↦ by
          simpa [Real.norm_eq_abs] using (hb_step idx h (hh.trans (Finset.inf'_le h₁
            (Finset.mem_univ idx))) _ hy).trans (mul_le_mul_of_nonneg_right
            (Finset.le_sup' C_step (Finset.mem_univ idx)) (by positivity))⟩
      have hterm2 : (fun h ↦ φ h (altHomProjStep ψ H k Φ h x j) -
          φ h (φ ((j : ℝ) * h) x)) =O[𝓝 0] (fun h ↦ h ^ (p + 1)) :=
        (Asymptotics.isBigO_iff.mpr ⟨Lφ,
          (hev_h.and (hev_y.and hev_φ)).mono fun h ⟨hh, hy, hφj⟩ ↦ by
          simpa [Function.uncurry, Real.norm_eq_abs, show ‖(h, altHomProjStep ψ H k Φ h x j) -
            (h, φ ((j : ℝ) * h) x)‖ = ‖altHomProjStep ψ H k Φ h x j - φ ((j : ℝ) * h) x‖ by
              simp [Prod.norm_def]] using hφ_lip_ball _
            (prod_mem_ball_step hrφ' (min_le_left rφ rφ_c) (hh.trans
              ((Finset.inf'_le h₁ (Finset.mem_univ idx)).trans (hh₁ idx).2)) hδφ_rφ hr_rφ hy) _
            (prod_mem_ball_step hrφ' (min_le_left rφ rφ_c) (hh.trans
              ((Finset.inf'_le h₁ (Finset.mem_univ idx)).trans (hh₁ idx).2))
              hδφ_rφ hr_rφ hφj)⟩).trans hy_err
      have herr_succ : (fun h ↦ altHomProjStep ψ H k Φ h x (j + 1) -
          φ (((j + 1 : ℕ) : ℝ) * h) x) =O[𝓝 0] (fun h ↦ h ^ (p + 1)) :=
        (hterm1.add hterm2).congr' (Eventually.of_forall fun h ↦ by
          dsimp only [idx]; rw [altHomProjStep_succ, show ((j + 1 : ℕ) : ℝ) * h = h + (j : ℝ) * h
            by push_cast; ring, hφ_add h ((j : ℝ) * h) x]; abel_nf) EventuallyEq.rfl
      exact ⟨by simpa using (hφ_mul_tend (j + 1 : ℕ)).add (herr_succ.trans_tendsto hpow), herr_succ⟩
  exact (hind m).2

end AlternatingProjection

/-! ### 7. Concrete Domain Witnesses -/

section DomainWitnesses

/-- Positive domain witness: explicit Euler on a 2D linear Hamiltonian system drifts off the
quadratic energy ellipse `H(x) = x_0^2 + 2 x_1^2`, whereas `homProjStep` with the non-diagonal
linear symmetry flow `linearAction !![1, 2; -1, 1]` restores `H` identically. -/
private theorem homProjStep_quadratic_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; -1, 1]
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    let H : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticFormFun S
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun h x ↦ x + h • WithLp.toLp 2 ![2 * x 1, -x 0]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    H (Φ 1 x) ≠ H x ∧ H (homProjStep (linearAction A) H 2 Φ 1 x) = H x := by
  intro A S H Φ x
  have hHx : H x = 1 := by simp [H, quadraticFormFun_apply, x, S, dotProduct, Fin.sum_univ_two]
  have hHΦ : H (Φ 1 x) = 3 := by
    simp [H, quadraticFormFun_apply, Φ, x, S, dotProduct, Fin.sum_univ_two]; norm_num
  have hS : S.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hhom : IsFlowHomogeneous (linearAction A) H 2 := by
    refine (isFlowHomogeneous_quadraticFormFun_iff_sylvester A S hS 2).mpr ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, S, Matrix.mul_apply] <;> norm_num
  refine ⟨by rw [hHΦ, hHx]; norm_num, apply_homProjStep hhom
    (by norm_num) Φ 1 x (by rw [hHx, hHΦ]; norm_num)⟩

/-- Simultaneous multi-invariant witness: `multiLinearHomProjStep` with two commuting diagonal
generators simultaneously restores two independent quadratic invariants `H_0(x) = x_0^2` and
`H_1(x) = x_1^2` on `EuclideanSpace ℝ (Fin 2)`. -/
private theorem multiLinearHomProjStep_quadratic_witness :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![!![1, 0; 0, 0], !![0, 0; 0, 1]]
    let H : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      ![quadraticFormFun !![1, 0; 0, 0], quadraticFormFun !![0, 0; 0, 1]]
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 2]
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun h x ↦ (1 + h) • x
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    ∀ i : Fin 2, H i (multiLinearHomProjStep A H K Φ 1 x) = H i x := by
  intro A H K Φ x
  refine apply_multiLinearHomProjStep A (fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      · ext a b; fin_cases a <;> fin_cases b <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two])
    H K (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        · refine (isFlowHomogeneous_quadraticFormFun_iff_sylvester _ _ ?_ _).mpr ?_
          · ext a b; fin_cases a <;> fin_cases b <;> simp
          · ext a b; fin_cases a <;> fin_cases b <;>
              simp [A, K, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two])
    (by rw [show K.det = 4 by simp [K, Matrix.det_fin_two]; norm_num]
        exact isUnit_iff_ne_zero.mpr (by norm_num))
    Φ 1 x fun i ↦ by
      fin_cases i <;> simp [H, quadraticFormFun_apply, Φ, x, dotProduct, Fin.sum_univ_two]

/-- Negative sharpness witness: when the homogeneity degree is `k = 0` (e.g. Euclidean norm
squared under planar rotation), `homProjStep` fails to restore `H(x)` even when
`H(x) H(\Phi_h(x)) > 0`. -/
private theorem not_apply_homProjStep_zero_degree_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let H : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticFormFun 1
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun h x ↦ (1 + h) • x
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsFlowHomogeneous (linearAction A) H 0 ∧
      0 < H x * H (Φ 1 x) ∧
      H (homProjStep (linearAction A) H 0 Φ 1 x) ≠ H x := by
  intro A H Φ x
  have hhom : IsFlowHomogeneous (linearAction A) H 0 :=
    (isFlowHomogeneous_quadraticFormFun_iff_sylvester A 1 Matrix.isSymm_one 0).mpr
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [A])
  refine ⟨hhom, by
    simp only [H, quadraticFormFun_apply, Φ, x, dotProduct, Fin.sum_univ_two]; norm_num, by
    rw [homProjStep_def, hhom (homProjTime H 0 Φ 1 x) (Φ 1 x), zero_mul, Real.exp_zero, one_mul]
    simp [H, quadraticFormFun_apply, Φ, x, dotProduct, Fin.sum_univ_two]; norm_num⟩

end DomainWitnesses

end PaperLib.NumericalAnalysis
