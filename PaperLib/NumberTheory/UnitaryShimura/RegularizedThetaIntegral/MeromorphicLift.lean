module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Meromorphic Continuation and Operator Independence of Regularized Theta Integrals

Analytic and algebraic foundations of Kudla--Rallis regularized theta integrals
$I^{\mathrm{reg}}(g, s; \varphi) = c_z(s)^{-1} I_z(g, s; \varphi)$ (Kudla--Rallis 1994,
Sections 3--5; Ichino 2004, Section 2; Yamana 2014, Section 3):

1. **Parametric Holomorphicity of Regularized Theta Numerators**: Bochner integral definition of
   `regularizedNumerator` and `regularizedGroupNumerator`, algebraic `@[simp]` API, dominated
   triangle bound `norm_regularizedNumerator_le`, dominated derivative under the integral
   `hasDerivAt_regularizedNumerator_of_deriv_le`, and Cauchy-estimate parametric holomorphicity
   `differentiableOn_regularizedNumerator` and `analyticOnNhd_regularizedNumerator`.
2. **Meromorphic Continuation and Pole-Order Bounds**: division by nonzero complex polynomials
   `regularizedThetaLift`, meromorphicity and non-root holomorphicity
   `meromorphicOn_regularizedThetaLift`, monic root-factor quotient `clearedPoleLift`,
   holomorphic extension across roots `analyticAt_clearedPoleLift`, and meromorphic-order lower
   bound `neg_rootMultiplicity_le_meromorphicOrderAt`.
3. **Canonical Operator Independence and Weil-Range Agreement**: coboundary adjoint identity
   `regularizedNumerator_eq_mul_of_coboundary`, exact independence of commuting central
   regularizers `regularizedThetaLift_eq_of_joint_regularizer`, punctured-neighborhood germ and
   order invariance `eventuallyEq_regularizedThetaLift_of_joint_regularizer`, and agreement with
   Weil's classical theta integral across both non-roots and removable roots of $c(s)$.
4. **Unconditional Witnesses on $[1, \infty)$ and Simple-Pole Sharpness**: closed-form evaluation
   $(2 - s)^{-1}$ for $\omega \mapsto (\omega : \mathbb{C})^{s - 3}$ on $[1, \infty)$, operator
   independence for $c_1(s) = s - 1$ vs $c_2(s) = (s - 1)(s + 2)$, coboundary continuation across
   $\mathrm{Re}(s) \ge 2$, and simple-pole blow-up $\|I^{\mathrm{reg}}(s)\| \to +\infty$.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Polynomial Set WithTop.LinearOrderedAddCommGroup
open scoped Polynomial Topology

namespace UnitaryShimura.MeromorphicLift

/-! ### 1. Parametric Holomorphicity of Regularized Theta Numerators -/

/-- The regularized theta numerator $I_z(s) = \int_\Omega K_z(\omega, s)\, d\mu(\omega)$ attached
to a kernel family `K_z : Ω → ℂ → ℂ` on a measure space `(Ω, μ)`
(\label{def:us-regularized-numerator}). -/
def regularizedNumerator {Ω : Type*} [MeasurableSpace Ω]
    (K_z : Ω → ℂ → ℂ) (μ : Measure Ω) (s : ℂ) : ℂ :=
  ∫ ω, K_z ω s ∂μ

/-- The two-variable group-indexed regularized theta numerator
$I_z(g, s) = \int_\Omega K_z(g, \omega, s)\, d\mu(\omega)$ for `K_z : G → Ω → ℂ → ℂ`
(\label{def:us-regularized-group-numerator}). -/
def regularizedGroupNumerator {G Ω : Type*} [MeasurableSpace Ω]
    (K_z : G → Ω → ℂ → ℂ) (μ : Measure Ω) (g : G) (s : ℂ) : ℂ :=
  regularizedNumerator (K_z g) μ s

/-- Evaluation of `regularizedGroupNumerator` at `(g, s)` reduces to the slice numerator
`regularizedNumerator (K_z g) μ s` (\label{lem:us-group-numerator-apply}). -/
@[simp]
lemma regularizedGroupNumerator_apply {G Ω : Type*} [MeasurableSpace Ω]
    (K_z : G → Ω → ℂ → ℂ) (μ : Measure Ω) (g : G) (s : ℂ) :
    regularizedGroupNumerator K_z μ g s = regularizedNumerator (K_z g) μ s :=
  rfl

/-- The identically zero kernel has vanishing `regularizedNumerator`
(\label{lem:us-numerator-zero-kernel}). -/
@[simp]
lemma regularizedNumerator_zero_kernel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : ℂ) :
    regularizedNumerator (0 : Ω → ℂ → ℂ) μ s = 0 := by
  simp [regularizedNumerator]

/-- Integrating against the zero measure gives a vanishing `regularizedNumerator`
(\label{lem:us-numerator-zero-measure}). -/
@[simp]
lemma regularizedNumerator_zero_measure {Ω : Type*} [MeasurableSpace Ω]
    (K_z : Ω → ℂ → ℂ) (s : ℂ) :
    regularizedNumerator K_z (0 : Measure Ω) s = 0 := by
  simp [regularizedNumerator]

/-- Negating the kernel negates `regularizedNumerator` (\label{lem:us-numerator-neg}). -/
@[simp]
lemma regularizedNumerator_neg {Ω : Type*} [MeasurableSpace Ω]
    (K_z : Ω → ℂ → ℂ) (μ : Measure Ω) (s : ℂ) :
    regularizedNumerator (-K_z) μ s = -regularizedNumerator K_z μ s := by
  simp [regularizedNumerator, integral_neg]

/-- Constant complex factors pull out of `regularizedNumerator`
(\label{lem:us-numerator-const-mul}). -/
@[simp]
lemma regularizedNumerator_const_mul {Ω : Type*} [MeasurableSpace Ω]
    (K_z : Ω → ℂ → ℂ) (μ : Measure Ω) (a s : ℂ) :
    regularizedNumerator (fun ω w ↦ a * K_z ω w) μ s = a * regularizedNumerator K_z μ s := by
  simp [regularizedNumerator, integral_const_mul]

/-- Additivity of `regularizedNumerator` on integrable kernel slices
(\label{lem:us-numerator-add}). -/
lemma regularizedNumerator_add {Ω : Type*} [MeasurableSpace Ω]
    {K₁ K₂ : Ω → ℂ → ℂ} {μ : Measure Ω} {s : ℂ}
    (h₁ : Integrable (fun ω ↦ K₁ ω s) μ) (h₂ : Integrable (fun ω ↦ K₂ ω s) μ) :
    regularizedNumerator (K₁ + K₂) μ s =
      regularizedNumerator K₁ μ s + regularizedNumerator K₂ μ s := by
  simpa [regularizedNumerator] using integral_add h₁ h₂

/-- Dominated triangle bound $\|I_z(s)\| \le \int_\Omega B(\omega)\, d\mu(\omega)$ for
`regularizedNumerator` (\label{prop:us-numerator-norm-bound}). -/
theorem norm_regularizedNumerator_le {Ω : Type*} [MeasurableSpace Ω]
    {K_z : Ω → ℂ → ℂ} {μ : Measure Ω} {B : Ω → ℝ} {s : ℂ}
    (hB : Integrable B μ) (h_le : ∀ᵐ ω ∂μ, ‖K_z ω s‖ ≤ B ω) :
    ‖regularizedNumerator K_z μ s‖ ≤ ∫ ω, B ω ∂μ := by
  rw [regularizedNumerator]
  by_cases hK : Integrable (fun ω ↦ K_z ω s) μ
  · exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hK.norm hB h_le)
  · rw [integral_undef hK, norm_zero]
    exact integral_nonneg_of_ae (h_le.mono fun ω hω ↦ (norm_nonneg _).trans hω)

/-- Complex differentiation under `regularizedNumerator` when the $s$-derivative is locally
dominated by an integrable majorant (\label{thm:us-numerator-has-deriv-dominated}). -/
theorem hasDerivAt_regularizedNumerator_of_deriv_le {Ω : Type*} [MeasurableSpace Ω]
    {K_z K_z' : Ω → ℂ → ℂ} {μ : Measure Ω} {B' : Ω → ℝ} {s₀ : ℂ} {V : Set ℂ}
    (hV : V ∈ 𝓝 s₀)
    (hK_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (fun ω ↦ K_z ω s) μ)
    (hK_int : Integrable (fun ω ↦ K_z ω s₀) μ)
    (hK'_meas : AEStronglyMeasurable (fun ω ↦ K_z' ω s₀) μ)
    (h_bound : ∀ᵐ ω ∂μ, ∀ s ∈ V, ‖K_z' ω s‖ ≤ B' ω)
    (hB' : Integrable B' μ)
    (h_diff : ∀ᵐ ω ∂μ, ∀ s ∈ V, HasDerivAt (K_z ω) (K_z' ω s) s) :
    Integrable (fun ω ↦ K_z' ω s₀) μ ∧
      HasDerivAt (regularizedNumerator K_z μ) (regularizedNumerator K_z' μ s₀) s₀ := by
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s ω ↦ K_z ω s)
    (F' := fun s ω ↦ K_z' ω s) hV hK_meas hK_int hK'_meas h_bound hB' h_diff

private lemma step_ne_zero {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (((r / 2 : ℝ) : ℂ) / ((n : ℂ) + 1)) ≠ 0 := by
  have hcast : ((r / 2 : ℝ) : ℂ) / ((n : ℂ) + 1) = (((r / 2) / ((n : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast]
  have hpos : 0 < (r / 2) / ((n : ℝ) + 1) := div_pos (half_pos hr) (by positivity)
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private lemma tendsto_step_show_zero {r : ℝ} :
    Tendsto (fun n : ℕ ↦ ((r / 2 : ℝ) : ℂ) / ((n : ℂ) + 1)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n : ℕ ↦ (r / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using h1.const_mul (r / 2)
  have hcast : (fun n : ℕ ↦ ((r / 2 : ℝ) : ℂ) / ((n : ℂ) + 1)) =
      fun n : ℕ ↦ (((r / 2) / ((n : ℝ) + 1) : ℝ) : ℂ) := by
    ext n
    push_cast
    rfl
  rw [hcast]
  exact (Complex.continuous_ofReal.tendsto 0).comp hreal

private lemma step_add_mem_ball {s₀ : ℂ} {r : ℝ} (hr : 0 < r) (n : ℕ) :
    s₀ + ((r / 2 : ℝ) : ℂ) / ((n : ℂ) + 1) ∈ ball s₀ r := by
  rw [mem_ball, dist_self_add_left]
  have hcast : ((r / 2 : ℝ) : ℂ) / ((n : ℂ) + 1) = (((r / 2) / ((n : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (half_pos hr) (by positivity))]
  have hle : (r / 2) / ((n : ℝ) + 1) ≤ r / 2 :=
    div_le_self (half_pos hr).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

/-- Parametric holomorphicity of `regularizedNumerator` on an open set `U ⊆ ℂ` under uniform
$L^1(\Omega, \mu)$ domination, via Cauchy's derivative estimate and dominated Bochner
differentiation (\label{thm:us-numerator-holomorphic}). -/
theorem differentiableOn_regularizedNumerator {Ω : Type*} [MeasurableSpace Ω]
    {K_z : Ω → ℂ → ℂ} {μ : Measure Ω} {B : Ω → ℝ} {U : Set ℂ}
    (hU : IsOpen U)
    (hB : Integrable B μ)
    (h_meas : ∀ s ∈ U, AEStronglyMeasurable (fun ω ↦ K_z ω s) μ)
    (h_diff : ∀ᵐ ω ∂μ, DifferentiableOn ℂ (K_z ω) U)
    (h_bound : ∀ᵐ ω ∂μ, ∀ s ∈ U, ‖K_z ω s‖ ≤ B ω) :
    DifferentiableOn ℂ (regularizedNumerator K_z μ) U := by
  intro s₀ hs₀
  obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp hU s₀ hs₀
  set r : ℝ := ε / 3 with hr_def
  have hr : 0 < r := by positivity
  have hball_r_sub : ball s₀ r ⊆ U :=
    (ball_subset_ball (by linarith [hr_def])).trans hball_ε
  have hcball_sub : ∀ s ∈ ball s₀ r, closedBall s r ⊆ U := by
    intro s hs w hw
    apply hball_ε
    rw [mem_ball] at hs ⊢
    rw [mem_closedBall] at hw
    have htri : dist w s₀ ≤ dist w s + dist s s₀ := dist_triangle w s s₀
    linarith [hr_def]
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (fun ω ↦ K_z ω s) μ :=
    eventually_of_mem (hU.mem_nhds hs₀) h_meas
  have hF_int : Integrable (fun ω ↦ K_z ω s₀) μ :=
    hB.mono' (h_meas s₀ hs₀) (h_bound.mono fun ω hω ↦ hω s₀ hs₀)
  set δ : ℕ → ℂ := fun n ↦ ((r / 2 : ℝ) : ℂ) / ((n : ℂ) + 1) with hδ_def
  have hδ_in_U : ∀ n : ℕ, s₀ + δ n ∈ U :=
    fun n ↦ hball_r_sub (step_add_mem_ball hr n)
  have hq_meas : ∀ n : ℕ,
      AEStronglyMeasurable (fun ω ↦ slope (K_z ω) s₀ (s₀ + δ n)) μ := by
    intro n
    simp only [slope_def_field, add_sub_cancel_left, div_eq_inv_mul]
    exact ((h_meas (s₀ + δ n) (hδ_in_U n)).sub (h_meas s₀ hs₀)).const_mul (δ n)⁻¹
  have hq_lim : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ slope (K_z ω) s₀ (s₀ + δ n)) atTop (𝓝 (deriv (K_z ω) s₀)) := by
    refine h_diff.mono fun ω hω ↦ ?_
    have hd₀ : HasDerivAt (K_z ω) (deriv (K_z ω) s₀) s₀ :=
      (hω.differentiableAt (hU.mem_nhds hs₀)).hasDerivAt
    have hshift : Tendsto (fun n : ℕ ↦ s₀ + δ n) atTop (𝓝[≠] s₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hsum := (tendsto_const_nhds (x := s₀)).add (tendsto_step_show_zero (r := r))
        rw [add_zero] at hsum
        exact hsum
      · refine Eventually.of_forall fun n ↦ ?_
        rw [mem_compl_iff, mem_singleton_iff]
        intro heq
        have hδ0 : δ n = 0 := by linear_combination heq
        exact step_ne_zero hr n hδ0
    exact hd₀.tendsto_slope.comp hshift
  have hF'_meas : AEStronglyMeasurable (fun ω ↦ deriv (K_z ω) s₀) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hq_meas hq_lim
  have h_cachy : ∀ᵐ ω ∂μ, ∀ s ∈ ball s₀ r, ‖deriv (K_z ω) s‖ ≤ B ω / r := by
    refine (h_diff.and h_bound).mono fun ω ⟨hω_diff, hω_bd⟩ s hs ↦ ?_
    have hsub : closedBall s r ⊆ U := hcball_sub s hs
    have hd_cl : DiffContOnCl ℂ (K_z ω) (ball s r) :=
      (hω_diff.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd_cl fun w hw ↦ ?_
    exact hω_bd w (hsub (sphere_subset_closedBall hw))
  have h_hasDeriv : ∀ᵐ ω ∂μ, ∀ s ∈ ball s₀ r,
      HasDerivAt (K_z ω) (deriv (K_z ω) s) s := by
    refine h_diff.mono fun ω hω s hs ↦ ?_
    exact (hω.differentiableAt (hU.mem_nhds (hball_r_sub hs))).hasDerivAt
  have h_res := hasDerivAt_regularizedNumerator_of_deriv_le (ball_mem_nhds s₀ hr)
    hF_meas hF_int hF'_meas h_cachy (hB.div_const r) h_hasDeriv
  exact h_res.2.differentiableAt.differentiableWithinAt

/-- Neighborhood complex analyticity and meromorphicity of `regularizedNumerator` on an open set
`U ⊆ ℂ` under uniform $L^1$ domination (\label{cor:us-numerator-analytic}). -/
theorem analyticOnNhd_regularizedNumerator {Ω : Type*} [MeasurableSpace Ω]
    {K_z : Ω → ℂ → ℂ} {μ : Measure Ω} {B : Ω → ℝ} {U : Set ℂ}
    (hU : IsOpen U)
    (hB : Integrable B μ)
    (h_meas : ∀ s ∈ U, AEStronglyMeasurable (fun ω ↦ K_z ω s) μ)
    (h_diff : ∀ᵐ ω ∂μ, DifferentiableOn ℂ (K_z ω) U)
    (h_bound : ∀ᵐ ω ∂μ, ∀ s ∈ U, ‖K_z ω s‖ ≤ B ω) :
    AnalyticOnNhd ℂ (regularizedNumerator K_z μ) U ∧
      MeromorphicOn (regularizedNumerator K_z μ) U := by
  have han : AnalyticOnNhd ℂ (regularizedNumerator K_z μ) U :=
    (differentiableOn_regularizedNumerator hU hB h_meas h_diff h_bound).analyticOnNhd hU
  exact ⟨han, han.meromorphicOn⟩

/-- Two-variable slice analyticity and uniform norm bound for `regularizedGroupNumerator`
(\label{cor:us-group-numerator-analytic}). -/
theorem analyticOnNhd_regularizedGroupNumerator {G Ω : Type*} [MeasurableSpace Ω]
    {K_z : G → Ω → ℂ → ℂ} {μ : Measure Ω} {B : G → Ω → ℝ} {U : Set ℂ} (g : G)
    (hU : IsOpen U)
    (hB : Integrable (B g) μ)
    (h_meas : ∀ s ∈ U, AEStronglyMeasurable (fun ω ↦ K_z g ω s) μ)
    (h_diff : ∀ᵐ ω ∂μ, DifferentiableOn ℂ (K_z g ω) U)
    (h_bound : ∀ᵐ ω ∂μ, ∀ s ∈ U, ‖K_z g ω s‖ ≤ B g ω) :
    AnalyticOnNhd ℂ (regularizedGroupNumerator K_z μ g) U ∧
      ∀ s ∈ U, ‖regularizedGroupNumerator K_z μ g s‖ ≤ ∫ ω, B g ω ∂μ := by
  refine ⟨(analyticOnNhd_regularizedNumerator hU hB h_meas h_diff h_bound).1, fun s hs ↦ ?_⟩
  exact norm_regularizedNumerator_le hB (h_bound.mono fun ω hω ↦ hω s hs)

/-! ### 2. Meromorphic Continuation of the Regularized Theta Lift and Pole-Order Bounds -/

/-- The Kudla--Rallis regularized theta lift $I^{\mathrm{reg}}(s) = c(s)^{-1} I_z(s)$ obtained by
dividing `regularizedNumerator K_z μ s` by `c.eval s` (\label{def:us-regularized-theta-lift}). -/
def regularizedThetaLift {Ω : Type*} [MeasurableSpace Ω]
    (K_z : Ω → ℂ → ℂ) (μ : Measure Ω) (c : ℂ[X]) (s : ℂ) : ℂ :=
  regularizedNumerator K_z μ s / c.eval s

/-- `regularizedThetaLift` vanishes for the identically zero kernel
(\label{lem:us-theta-lift-zero-numerator}). -/
@[simp]
lemma regularizedThetaLift_zero_kernel {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (c : ℂ[X]) (s : ℂ) :
    regularizedThetaLift (0 : Ω → ℂ → ℂ) μ c s = 0 := by
  simp [regularizedThetaLift]

/-- `regularizedThetaLift` with the unit polynomial `1` equals `regularizedNumerator`
(\label{lem:us-theta-lift-one-poly}). -/
@[simp]
lemma regularizedThetaLift_one {Ω : Type*} [MeasurableSpace Ω]
    (K_z : Ω → ℂ → ℂ) (μ : Measure Ω) (s : ℂ) :
    regularizedThetaLift K_z μ 1 s = regularizedNumerator K_z μ s := by
  simp [regularizedThetaLift]

/-- `regularizedThetaLift` is odd in the kernel argument (\label{lem:us-theta-lift-neg}). -/
@[simp]
lemma regularizedThetaLift_neg_kernel {Ω : Type*} [MeasurableSpace Ω]
    (K_z : Ω → ℂ → ℂ) (μ : Measure Ω) (c : ℂ[X]) (s : ℂ) :
    regularizedThetaLift (-K_z) μ c s = -regularizedThetaLift K_z μ c s := by
  simp [regularizedThetaLift, neg_div]

/-- Meromorphicity on `U`, complex differentiability on `{s ∈ U | c.eval s ≠ 0}`, and finiteness
of the root set in `U` for `regularizedThetaLift` when `c ≠ 0`
(\label{thm:us-theta-lift-meromorphic}). -/
theorem meromorphicOn_regularizedThetaLift {Ω : Type*} [MeasurableSpace Ω]
    {K_z : Ω → ℂ → ℂ} {μ : Measure Ω} {c : ℂ[X]} {U : Set ℂ}
    (hc : c ≠ 0)
    (hN : AnalyticOnNhd ℂ (regularizedNumerator K_z μ) U) :
    MeromorphicOn (regularizedThetaLift K_z μ c) U ∧
      DifferentiableOn ℂ (regularizedThetaLift K_z μ c) {s ∈ U | c.eval s ≠ 0} ∧
      {s ∈ U | c.eval s = 0}.Finite := by
  have hc_mero : MeromorphicOn (fun s ↦ c.eval s) U :=
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) c).mono (subset_univ U)).meromorphicOn
  have h_mero : MeromorphicOn (regularizedThetaLift K_z μ c) U :=
    hN.meromorphicOn.div hc_mero
  have hsub : {s ∈ U | c.eval s ≠ 0} ⊆ U := fun _ hs ↦ hs.1
  have hN_diff : DifferentiableOn ℂ (regularizedNumerator K_z μ) {s ∈ U | c.eval s ≠ 0} :=
    (hN.mono hsub).differentiableOn
  have h_diff : DifferentiableOn ℂ (regularizedThetaLift K_z μ c) {s ∈ U | c.eval s ≠ 0} :=
    hN_diff.div c.differentiableOn (fun _ hs ↦ hs.2)
  have h_fin : {s ∈ U | c.eval s = 0}.Finite :=
    (finite_setOfPred_isRoot hc).subset (fun _ hs ↦ hs.2)
  exact ⟨h_mero, h_diff, h_fin⟩

/-- The pole-cleared regularized lift around $s_0 \in \mathbb{C}$, dividing `regularizedNumerator`
by the monic root-free quotient $c /_{\mathrm{m}} (X - s_0)^{\mathrm{mult}(s_0, c)}$
(\label{def:us-cleared-pole-lift}). -/
def clearedPoleLift {Ω : Type*} [MeasurableSpace Ω]
    (K_z : Ω → ℂ → ℂ) (μ : Measure Ω) (c : ℂ[X]) (s₀ s : ℂ) : ℂ :=
  regularizedNumerator K_z μ s /
    (c /ₘ (X - C s₀) ^ Polynomial.rootMultiplicity s₀ c).eval s

private lemma eval_divByMonic_rootMultiplicity_ne_zero {c : ℂ[X]} (hc : c ≠ 0) (s₀ : ℂ) :
    (c /ₘ (X - C s₀) ^ Polynomial.rootMultiplicity s₀ c).eval s₀ ≠ 0 := by
  set k := Polynomial.rootMultiplicity s₀ c
  set q := c /ₘ (X - C s₀) ^ k
  intro hq₀
  have hdvd_q : X - C s₀ ∣ q := dvd_iff_isRoot.mpr hq₀
  obtain ⟨r, hr⟩ := hdvd_q
  have hc_eq : c = (X - C s₀) ^ (k + 1) * r := by
    calc
      c = (X - C s₀) ^ k * q := (pow_mul_divByMonic_rootMultiplicity_eq c s₀).symm
      _ = (X - C s₀) ^ k * ((X - C s₀) * r) := by rw [hr]
      _ = (X - C s₀) ^ (k + 1) * r := by rw [pow_succ, mul_assoc]
  exact pow_rootMultiplicity_not_dvd hc s₀ ⟨r, hc_eq⟩

/-- Pole-order bound and holomorphic extension: if `c ≠ 0` has root multiplicity `k` at `s₀`, then
`(s - s₀) ^ k * regularizedThetaLift K_z μ c s` agrees for all `s ≠ s₀` with `clearedPoleLift`,
which is complex analytic at `s₀` (\label{thm:us-pole-order-bound}). -/
theorem analyticAt_clearedPoleLift {Ω : Type*} [MeasurableSpace Ω]
    {K_z : Ω → ℂ → ℂ} {μ : Measure Ω} {c : ℂ[X]} {s₀ : ℂ}
    (hc : c ≠ 0)
    (hN : AnalyticAt ℂ (regularizedNumerator K_z μ) s₀) :
    (X - C s₀) ^ Polynomial.rootMultiplicity s₀ c *
        (c /ₘ (X - C s₀) ^ Polynomial.rootMultiplicity s₀ c) = c ∧
      (c /ₘ (X - C s₀) ^ Polynomial.rootMultiplicity s₀ c).eval s₀ ≠ 0 ∧
      AnalyticAt ℂ (clearedPoleLift K_z μ c s₀) s₀ ∧
      ∀ s : ℂ, s ≠ s₀ →
        (s - s₀) ^ Polynomial.rootMultiplicity s₀ c * regularizedThetaLift K_z μ c s =
          clearedPoleLift K_z μ c s₀ s := by
  set k := Polynomial.rootMultiplicity s₀ c
  set q := c /ₘ (X - C s₀) ^ k
  have hfac : (X - C s₀) ^ k * q = c := pow_mul_divByMonic_rootMultiplicity_eq c s₀
  have hq₀ : q.eval s₀ ≠ 0 := eval_divByMonic_rootMultiplicity_ne_zero hc s₀
  have hq_an : AnalyticAt ℂ (fun s ↦ q.eval s) s₀ :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q) s₀ (mem_univ s₀)
  have hclr_an : AnalyticAt ℂ (clearedPoleLift K_z μ c s₀) s₀ :=
    hN.div hq_an hq₀
  refine ⟨hfac, hq₀, hclr_an, fun s hs ↦ ?_⟩
  have hpow_ne : (s - s₀) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hs)
  have hc_eval : c.eval s = (s - s₀) ^ k * q.eval s := by
    calc
      c.eval s = ((X - C s₀) ^ k * q).eval s := by rw [hfac]
      _ = (s - s₀) ^ k * q.eval s := by simp
  simp only [regularizedThetaLift, clearedPoleLift, hc_eval]
  rw [← mul_div_assoc, mul_div_mul_left _ _ hpow_ne]

/-- Lower bound on `meromorphicOrderAt`: the pole order of `regularizedThetaLift` at `s₀` is at
most `Polynomial.rootMultiplicity s₀ c` (\label{cor:us-meromorphic-order-lower-bound}). -/
theorem neg_rootMultiplicity_le_meromorphicOrderAt {Ω : Type*} [MeasurableSpace Ω]
    {K_z : Ω → ℂ → ℂ} {μ : Measure Ω} {c : ℂ[X]} {s₀ : ℂ}
    (hc : c ≠ 0)
    (hN : AnalyticAt ℂ (regularizedNumerator K_z μ) s₀) :
    -(Polynomial.rootMultiplicity s₀ c : WithTop ℤ) ≤
      meromorphicOrderAt (regularizedThetaLift K_z μ c) s₀ := by
  set k := Polynomial.rootMultiplicity s₀ c
  obtain ⟨-, -, hclr_an, heq⟩ := analyticAt_clearedPoleLift hc hN
  have hc_an : AnalyticAt ℂ (fun s ↦ c.eval s) s₀ :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) c) s₀ (mem_univ s₀)
  have hf_mero : MeromorphicAt (regularizedThetaLift K_z μ c) s₀ :=
    hN.meromorphicAt.div hc_an.meromorphicAt
  have hpow_mero : MeromorphicAt ((· - s₀) ^ k) s₀ :=
    (((MeromorphicAt.id s₀).sub (.const s₀ s₀)).pow k)
  have hprod_ev : (fun s : ℂ ↦ (s - s₀) ^ k * regularizedThetaLift K_z μ c s)
      =ᶠ[𝓝[≠] s₀] clearedPoleLift K_z μ c s₀ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact heq s hs
  have hnonneg : 0 ≤ meromorphicOrderAt
      (fun s : ℂ ↦ (s - s₀) ^ k * regularizedThetaLift K_z μ c s) s₀ := by
    rw [meromorphicOrderAt_congr hprod_ev]
    exact hclr_an.meromorphicOrderAt_nonneg
  have hmul_ord : meromorphicOrderAt
      (fun s : ℂ ↦ (s - s₀) ^ k * regularizedThetaLift K_z μ c s) s₀ =
      (k : WithTop ℤ) + meromorphicOrderAt (regularizedThetaLift K_z μ c) s₀ := by
    change meromorphicOrderAt (((· - s₀) ^ k) * regularizedThetaLift K_z μ c) s₀ = _
    rw [meromorphicOrderAt_mul hpow_mero hf_mero, meromorphicOrderAt_pow_id_sub_const]
  rw [hmul_ord] at hnonneg
  cases hord : meromorphicOrderAt (regularizedThetaLift K_z μ c) s₀ with
  | top => exact le_top
  | coe m =>
    rw [hord] at hnonneg
    have hneg_eq : ((-(k : ℤ) : ℤ) : WithTop ℤ) = -(k : WithTop ℤ) := by norm_cast
    rw [← hneg_eq]
    norm_cast at hnonneg ⊢
    omega

/-! ### 3. Canonical Independence of Central Regularizers and Weil-Range Agreement -/

/-- Kudla--Rallis adjoint eigenvalue identity derived from a vanishing boundary coboundary
$K_z(\omega, s) = c(s) K_0(\omega, s) + D(\omega, s)$ with $\int_\Omega D(\omega, s)\, d\mu = 0$
(\label{lem:us-numerator-coboundary}). -/
lemma regularizedNumerator_eq_mul_of_coboundary {Ω : Type*} [MeasurableSpace Ω]
    {K₀ K_z D : Ω → ℂ → ℂ} {μ : Measure Ω} {c : ℂ[X]} {s : ℂ}
    (hK₀ : Integrable (fun ω ↦ K₀ ω s) μ)
    (hD : Integrable (fun ω ↦ D ω s) μ)
    (hD_zero : ∫ ω, D ω s ∂μ = 0)
    (h_decomp : ∀ᵐ ω ∂μ, K_z ω s = c.eval s * K₀ ω s + D ω s) :
    regularizedNumerator K_z μ s = c.eval s * ∫ ω, K₀ ω s ∂μ := by
  rw [regularizedNumerator, integral_congr_ae h_decomp,
    integral_add (hK₀.const_mul (c.eval s)) hD, integral_const_mul, hD_zero, add_zero]

/-- Exact operator independence of `regularizedThetaLift`: two central regularizers `(K₁, c₁)` and
`(K₂, c₂)` admitting a commuting joint regularizer `K₁₂` agree wherever `c₁.eval s ≠ 0` and
`c₂.eval s ≠ 0`, and equal the joint lift for `c₁ * c₂` (\label{thm:us-operator-independence}). -/
theorem regularizedThetaLift_eq_of_joint_regularizer {Ω : Type*} [MeasurableSpace Ω]
    {K₁ K₂ K₁₂ : Ω → ℂ → ℂ} {μ : Measure Ω} {c₁ c₂ : ℂ[X]} {s : ℂ}
    (h₁₂_left : ∫ ω, K₁₂ ω s ∂μ = c₂.eval s * ∫ ω, K₁ ω s ∂μ)
    (h₁₂_right : ∫ ω, K₁₂ ω s ∂μ = c₁.eval s * ∫ ω, K₂ ω s ∂μ)
    (hc₁ : c₁.eval s ≠ 0)
    (hc₂ : c₂.eval s ≠ 0) :
    regularizedThetaLift K₁ μ c₁ s = regularizedThetaLift K₂ μ c₂ s ∧
      regularizedThetaLift K₁ μ c₁ s = regularizedThetaLift K₁₂ μ (c₁ * c₂) s := by
  simp only [regularizedThetaLift, regularizedNumerator, eval_mul]
  have heq : c₂.eval s * ∫ ω, K₁ ω s ∂μ = c₁.eval s * ∫ ω, K₂ ω s ∂μ :=
    h₁₂_left.symm.trans h₁₂_right
  refine ⟨?_, ?_⟩
  · rw [div_eq_div_iff hc₁ hc₂]
    linear_combination heq
  · rw [h₁₂_left, div_eq_div_iff hc₁ (mul_ne_zero hc₁ hc₂)]
    ring

private lemma eventually_eval_ne_zero_nhdsNE {c : ℂ[X]} (hc : c ≠ 0) (s₀ : ℂ) :
    ∀ᶠ s in 𝓝[≠] s₀, c.eval s ≠ 0 := by
  have hfin : ({s : ℂ | c.eval s = 0} \ {s₀}).Finite :=
    (finite_setOfPred_isRoot hc).sdiff
  have hclosed : IsClosed ({s : ℂ | c.eval s = 0} \ {s₀}) := hfin.isClosed
  have hnot_mem : s₀ ∉ {s : ℂ | c.eval s = 0} \ {s₀} :=
    fun h ↦ h.2 (mem_singleton s₀)
  have hnhds : ({s : ℂ | c.eval s = 0} \ {s₀})ᶜ ∈ 𝓝 s₀ :=
    hclosed.isOpen_compl.mem_nhds hnot_mem
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnhds, self_mem_nhdsWithin]
    with s hs hne
  intro hzero
  exact hs ⟨hzero, hne⟩

/-- Punctured-neighborhood germ and `meromorphicOrderAt` invariance between any two commuting
central regularizers across all points of an open set `U` (including roots of `c₁` or `c₂`)
(\label{cor:us-operator-independence-meromorphic}). -/
theorem eventuallyEq_regularizedThetaLift_of_joint_regularizer {Ω : Type*} [MeasurableSpace Ω]
    {K₁ K₂ K₁₂ : Ω → ℂ → ℂ} {μ : Measure Ω} {c₁ c₂ : ℂ[X]} {U : Set ℂ} {s₀ : ℂ}
    (hU : IsOpen U) (hs₀ : s₀ ∈ U)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h₁₂_left : ∀ s ∈ U, ∫ ω, K₁₂ ω s ∂μ = c₂.eval s * ∫ ω, K₁ ω s ∂μ)
    (h₁₂_right : ∀ s ∈ U, ∫ ω, K₁₂ ω s ∂μ = c₁.eval s * ∫ ω, K₂ ω s ∂μ) :
    (regularizedThetaLift K₁ μ c₁ =ᶠ[𝓝[≠] s₀] regularizedThetaLift K₂ μ c₂) ∧
      meromorphicOrderAt (regularizedThetaLift K₁ μ c₁) s₀ =
        meromorphicOrderAt (regularizedThetaLift K₂ μ c₂) s₀ := by
  have hev : regularizedThetaLift K₁ μ c₁ =ᶠ[𝓝[≠] s₀] regularizedThetaLift K₂ μ c₂ := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hs₀),
      eventually_eval_ne_zero_nhdsNE hc₁ s₀,
      eventually_eval_ne_zero_nhdsNE hc₂ s₀] with s hsU hs₁ hs₂
    exact (regularizedThetaLift_eq_of_joint_regularizer
      (h₁₂_left s hsU) (h₁₂_right s hsU) hs₁ hs₂).1
  exact ⟨hev, meromorphicOrderAt_congr hev⟩

/-- Agreement of `regularizedThetaLift` with Weil's unregularized theta integral away from the
roots of `c` (\label{thm:us-weil-range-agreement}). -/
theorem regularizedThetaLift_eq_integral_of_adjoint {Ω : Type*} [MeasurableSpace Ω]
    {K₀ K_z : Ω → ℂ → ℂ} {μ : Measure Ω} {c : ℂ[X]} {s : ℂ}
    (hadj : ∫ ω, K_z ω s ∂μ = c.eval s * ∫ ω, K₀ ω s ∂μ)
    (hc : c.eval s ≠ 0) :
    regularizedThetaLift K_z μ c s = ∫ ω, K₀ ω s ∂μ := by
  simp only [regularizedThetaLift, regularizedNumerator, hadj]
  exact mul_div_cancel_left₀ _ hc

/-- Removable-root continuation in Weil's convergence range: when the unregularized kernel `K₀`
is uniformly $L^1$-dominated and holomorphic on `U`, `regularizedThetaLift K_z μ c` converges at
every point `s₀ ∈ U` (even when `c.eval s₀ = 0`) to `∫ ω, K₀ ω s₀ ∂μ` via polynomial factor
cancellation (\label{thm:us-weil-range-removable-root}). -/
theorem tendsto_regularizedThetaLift_eq_integral_at_root {Ω : Type*} [MeasurableSpace Ω]
    {K₀ K_z : Ω → ℂ → ℂ} {μ : Measure Ω} {B₀ : Ω → ℝ} {c : ℂ[X]} {U : Set ℂ} {s₀ : ℂ}
    (hU : IsOpen U) (hs₀ : s₀ ∈ U)
    (hB₀ : Integrable B₀ μ)
    (hc : c ≠ 0)
    (h_meas : ∀ s ∈ U, AEStronglyMeasurable (fun ω ↦ K₀ ω s) μ)
    (h_diff : ∀ᵐ ω ∂μ, DifferentiableOn ℂ (K₀ ω) U)
    (h_bound : ∀ᵐ ω ∂μ, ∀ s ∈ U, ‖K₀ ω s‖ ≤ B₀ ω)
    (hadj : ∀ s ∈ U, ∫ ω, K_z ω s ∂μ = c.eval s * ∫ ω, K₀ ω s ∂μ) :
    AnalyticOnNhd ℂ (fun s ↦ ∫ ω, K₀ ω s ∂μ) U ∧
      Tendsto (regularizedThetaLift K_z μ c) (𝓝[≠] s₀) (𝓝 (∫ ω, K₀ ω s₀ ∂μ)) ∧
      0 ≤ meromorphicOrderAt (regularizedThetaLift K_z μ c) s₀ := by
  have han : AnalyticOnNhd ℂ (regularizedNumerator K₀ μ) U :=
    (analyticOnNhd_regularizedNumerator hU hB₀ h_meas h_diff h_bound).1
  have hev : regularizedThetaLift K_z μ c =ᶠ[𝓝[≠] s₀] regularizedNumerator K₀ μ := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hs₀),
      eventually_eval_ne_zero_nhdsNE hc s₀] with s hsU hcs
    exact regularizedThetaLift_eq_integral_of_adjoint (hadj s hsU) hcs
  have htend : Tendsto (regularizedThetaLift K_z μ c) (𝓝[≠] s₀)
      (𝓝 (regularizedNumerator K₀ μ s₀)) :=
    ((han s₀ hs₀).continuousAt.continuousWithinAt.tendsto).congr' hev.symm
  have hord : 0 ≤ meromorphicOrderAt (regularizedThetaLift K_z μ c) s₀ := by
    rw [meromorphicOrderAt_congr hev]
    exact (han s₀ hs₀).meromorphicOrderAt_nonneg
  exact ⟨han, htend, hord⟩

/-! ### 4. Unconditional Witnesses on `[1, ∞)` and Simple-Pole Sharpness -/

/-- Restricted Lebesgue measure $\mu_{[1, \infty)} = \mathrm{volume}|_{[1, \infty)}$ on the closed
half-line `[1, ∞) ⊆ ℝ` (\label{def:us-ici-one-measure}). -/
def iciOneMeasure : Measure ℝ :=
  Measure.restrict volume (Set.Ici (1 : ℝ))

/-- The model decaying complex power kernel
$K_{\mathrm{pow}}(\omega, s) = (\omega : \mathbb{C})^{s - 3}$ on `[1, ∞)`
(\label{def:us-power-reg-kernel}). -/
def powerRegKernel (ω : ℝ) (s : ℂ) : ℂ :=
  (ω : ℂ) ^ (s - 3)

private lemma iciOneMeasure_eq_restrict_Ioi :
    iciOneMeasure = Measure.restrict volume (Set.Ioi (1 : ℝ)) := by
  simpa [iciOneMeasure] using (restrict_Ioi_eq_restrict_Ici (μ := volume) (a := (1 : ℝ))).symm

private lemma integrable_powerRegKernel_of_re_lt_two {s : ℂ} (hs : s.re < 2) :
    Integrable (fun ω ↦ powerRegKernel ω s) iciOneMeasure := by
  rw [iciOneMeasure_eq_restrict_Ioi]
  have hre : (s - 3).re < -1 := by
    simp only [sub_re, re_ofNat]
    linarith
  exact integrableOn_Ioi_cpow_of_lt hre zero_lt_one

/-- Unconditional verification of the uniform $L^1$ domination and parametric holomorphicity
hypotheses on every open half-plane $\{s \in \mathbb{C} \mid \mathrm{Re}(s) < \sigma\}$ with
$\sigma < 2$ (\label{thm:us-power-kernel-domination}). -/
theorem powerRegKernel_dominated_on_halfPlane {σ : ℝ} (hσ : σ < 2) :
    IsOpen {s : ℂ | s.re < σ} ∧
      Integrable (fun ω : ℝ ↦ ω ^ (σ - 3)) iciOneMeasure ∧
      (∀ᵐ ω ∂iciOneMeasure, DifferentiableOn ℂ (powerRegKernel ω) {s : ℂ | s.re < σ}) ∧
      (∀ᵐ ω ∂iciOneMeasure, ∀ s ∈ {s : ℂ | s.re < σ},
        ‖powerRegKernel ω s‖ ≤ ω ^ (σ - 3)) ∧
      DifferentiableOn ℂ (regularizedNumerator powerRegKernel iciOneMeasure)
        {s : ℂ | s.re < σ} ∧
      ∀ s : ℂ, s.re < σ →
        ‖regularizedNumerator powerRegKernel iciOneMeasure s‖ ≤ 1 / (2 - σ) := by
  set U : Set ℂ := {s : ℂ | s.re < σ}
  have hU : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hexp : σ - 3 < -1 := by linarith
  have hB : Integrable (fun ω : ℝ ↦ ω ^ (σ - 3)) iciOneMeasure := by
    rw [iciOneMeasure_eq_restrict_Ioi]
    exact integrableOn_Ioi_rpow_of_lt hexp zero_lt_one
  have hae_ici : ∀ᵐ ω ∂iciOneMeasure, 1 ≤ ω :=
    ae_restrict_mem measurableSet_Ici
  have h_meas : ∀ s ∈ U, AEStronglyMeasurable (fun ω ↦ powerRegKernel ω s) iciOneMeasure := by
    intro s _
    refine ContinuousOn.aestronglyMeasurable (fun ω hω ↦ ?_) measurableSet_Ici
    have hpos : (0 : ℝ) < ω := zero_lt_one.trans_le hω
    exact (Complex.continuousAt_ofReal_cpow_const ω (s - 3)
      (Or.inr hpos.ne')).continuousWithinAt
  have h_diff : ∀ᵐ ω ∂iciOneMeasure, DifferentiableOn ℂ (powerRegKernel ω) U := by
    refine hae_ici.mono fun ω hω ↦ ?_
    have hne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hω).ne'
    exact (differentiableOn_id.sub (differentiableOn_const 3)).const_cpow (Or.inl hne)
  have h_bd : ∀ᵐ ω ∂iciOneMeasure, ∀ s ∈ U, ‖powerRegKernel ω s‖ ≤ ω ^ (σ - 3) := by
    refine hae_ici.mono fun ω hω s hs ↦ ?_
    have hpos : 0 < ω := zero_lt_one.trans_le hω
    rw [powerRegKernel, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hre_le : (s - 3).re ≤ σ - 3 := by
      simp only [sub_re, re_ofNat]
      exact sub_le_sub_right hs.le 3
    exact Real.rpow_le_rpow_of_exponent_le hω hre_le
  have h_hol : DifferentiableOn ℂ (regularizedNumerator powerRegKernel iciOneMeasure) U :=
    differentiableOn_regularizedNumerator hU hB h_meas h_diff h_bd
  have h_int_B : ∫ ω, ω ^ (σ - 3) ∂iciOneMeasure = 1 / (2 - σ) := by
    rw [iciOneMeasure_eq_restrict_Ioi, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
    have hden : σ - 3 + 1 ≠ 0 := by linarith
    have hden2 : 2 - σ ≠ 0 := by linarith
    field_simp [hden, hden2]
    ring
  refine ⟨hU, hB, h_diff, h_bd, h_hol, fun s hs ↦ ?_⟩
  rw [← h_int_B]
  exact norm_regularizedNumerator_le hB (h_bd.mono fun ω hω ↦ hω s hs)

/-- Closed-form evaluation $(2 - s)^{-1}$, half-plane analyticity, and exact $\mathrm{Re}(s) < 2$
integrability threshold for `powerRegKernel` on `[1, ∞)`
(\label{thm:us-power-kernel-holomorphic-eval}). -/
theorem regularizedNumerator_powerRegKernel :
    (∀ s : ℂ, s.re < 2 → Integrable (fun ω ↦ powerRegKernel ω s) iciOneMeasure ∧
      regularizedNumerator powerRegKernel iciOneMeasure s = 1 / (2 - s)) ∧
    AnalyticOnNhd ℂ (regularizedNumerator powerRegKernel iciOneMeasure) {s : ℂ | s.re < 2} ∧
    ∀ s : ℂ, 2 ≤ s.re → ¬ Integrable (fun ω ↦ powerRegKernel ω s) iciOneMeasure := by
  have heval : ∀ s : ℂ, s.re < 2 →
      Integrable (fun ω ↦ powerRegKernel ω s) iciOneMeasure ∧
        regularizedNumerator powerRegKernel iciOneMeasure s = 1 / (2 - s) := by
    intro s hs
    refine ⟨integrable_powerRegKernel_of_re_lt_two hs, ?_⟩
    rw [regularizedNumerator, iciOneMeasure_eq_restrict_Ioi]
    have hre : (s - 3).re < -1 := by
      simp only [sub_re, re_ofNat]
      linarith
    have h_int := integral_Ioi_cpow_of_lt hre zero_lt_one
    simp only [powerRegKernel, ofReal_one, one_cpow] at h_int ⊢
    rw [h_int]
    have hs1 : s - 3 + 1 ≠ 0 := by
      intro h0
      have hre0 : (s - 3 + 1).re = 0 := by rw [h0, zero_re]
      simp only [add_re, sub_re, re_ofNat, one_re] at hre0
      linarith
    have hs2 : 2 - s ≠ 0 := by
      intro h0
      have hre0 : (2 - s).re = 0 := by rw [h0, zero_re]
      simp only [sub_re, re_ofNat] at hre0
      linarith
    field_simp [hs1, hs2]
    ring
  have hU2 : IsOpen {s : ℂ | s.re < 2} := isOpen_lt Complex.continuous_re continuous_const
  have han_closed : AnalyticOnNhd ℂ (fun s : ℂ ↦ 1 / (2 - s)) {s : ℂ | s.re < 2} := by
    intro s hs
    have hs_lt : s.re < 2 := hs
    have hne : (2 : ℂ) - s ≠ 0 := by
      intro h0
      have hre0 : ((2 : ℂ) - s).re = 0 := by rw [h0, zero_re]
      simp only [sub_re, re_ofNat] at hre0
      linarith
    exact analyticAt_const.div (analyticAt_const.sub analyticAt_id) hne
  have han : AnalyticOnNhd ℂ (regularizedNumerator powerRegKernel iciOneMeasure)
      {s : ℂ | s.re < 2} := by
    intro s₀ hs₀
    refine (han_closed s₀ hs₀).congr ?_
    filter_upwards [hU2.mem_nhds hs₀] with s hs
    exact (heval s hs).2.symm
  have hnot_int : ∀ s : ℂ, 2 ≤ s.re →
      ¬ Integrable (fun ω ↦ powerRegKernel ω s) iciOneMeasure := by
    intro s hs hint
    rw [iciOneMeasure_eq_restrict_Ioi] at hint
    have hiff : (s - 3).re < -1 := (integrableOn_Ioi_cpow_iff zero_lt_one).mp hint
    simp only [sub_re, re_ofNat] at hiff
    linarith
  exact ⟨heval, han, hnot_int⟩

/-- Unconditional operator independence on `[1, ∞)` between $c_1(s) = s - 1$ and
$c_2(s) = (s - 1)(s + 2)$, both evaluating to $(2 - s)^{-1}$
(\label{thm:us-power-kernel-operator-independence}). -/
theorem powerRegKernel_operator_independence {s : ℂ}
    (hs : s.re < 2) (hs₁ : s ≠ 1) (hs₂ : s ≠ -2) :
    regularizedThetaLift (fun ω w ↦ (w - 1) * powerRegKernel ω w)
        iciOneMeasure (X - C 1) s =
      regularizedThetaLift (fun ω w ↦ (w - 1) * (w + 2) * powerRegKernel ω w)
        iciOneMeasure ((X - C 1) * (X + C 2)) s ∧
    regularizedThetaLift (fun ω w ↦ (w - 1) * powerRegKernel ω w)
        iciOneMeasure (X - C 1) s = 1 / (2 - s) := by
  set K₁ : ℝ → ℂ → ℂ := fun ω w ↦ (w - 1) * powerRegKernel ω w
  set K₂ : ℝ → ℂ → ℂ := fun ω w ↦ (w - 1) * (w + 2) * powerRegKernel ω w
  set K₁₂ : ℝ → ℂ → ℂ := fun ω w ↦ (w - 1) ^ 2 * (w + 2) * powerRegKernel ω w
  set c₁ : ℂ[X] := X - C 1
  set c₂ : ℂ[X] := (X - C 1) * (X + C 2)
  have hc₁ : c₁.eval s ≠ 0 := by
    simp only [c₁, eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr hs₁
  have hc₂ : c₂.eval s ≠ 0 := by
    simp only [c₂, eval_mul, eval_sub, eval_add, eval_X, eval_C]
    refine mul_ne_zero (sub_ne_zero.mpr hs₁) ?_
    intro h0
    apply hs₂
    linear_combination h0
  have h₁₂_left : ∫ ω, K₁₂ ω s ∂iciOneMeasure = c₂.eval s * ∫ ω, K₁ ω s ∂iciOneMeasure := by
    simp only [K₁₂, K₁, c₂, eval_mul, eval_sub, eval_add, eval_X, eval_C]
    rw [integral_const_mul, integral_const_mul, ← mul_assoc]
    congr 1
    ring
  have h₁₂_right : ∫ ω, K₁₂ ω s ∂iciOneMeasure = c₁.eval s * ∫ ω, K₂ ω s ∂iciOneMeasure := by
    simp only [K₁₂, K₂, c₁, eval_sub, eval_X, eval_C]
    rw [integral_const_mul, integral_const_mul, ← mul_assoc]
    congr 1
    ring
  have hind := (regularizedThetaLift_eq_of_joint_regularizer h₁₂_left h₁₂_right hc₁ hc₂).1
  have hadj : ∫ ω, K₁ ω s ∂iciOneMeasure =
      c₁.eval s * ∫ ω, powerRegKernel ω s ∂iciOneMeasure := by
    simp only [K₁, c₁, eval_sub, eval_X, eval_C, integral_const_mul]
  have hval : regularizedThetaLift K₁ iciOneMeasure c₁ s = 1 / (2 - s) := by
    rw [regularizedThetaLift_eq_integral_of_adjoint hadj hc₁]
    exact (regularizedNumerator_powerRegKernel.1 s hs).2
  exact ⟨hind, hval⟩

/-- The coboundary-regularized kernel
$K^{\mathrm{ext}}_p(\omega, s) = 2 p(s) (\omega : \mathbb{C})^{-3}$ eliminating the divergent
$\omega^{s - 3}$ cusp tail for $\mathrm{Re}(s) \ge 2$ (\label{def:us-coboundary-ext-kernel}). -/
def coboundaryExtKernel (p : ℂ[X]) (ω : ℝ) (s : ℂ) : ℂ :=
  2 * p.eval s * (ω : ℂ) ^ (-3 : ℂ)

/-- Closed-form regularized continuation $(2 - s)^{-1}$ across $\mathrm{Re}(s) \ge 2$:
`coboundaryExtKernel p` has entire numerator $p(s)$, satisfies the Kudla--Rallis adjoint identity
on $\mathrm{Re}(s) < 2$, and continues $(2 - s)^{-1}$ meromorphically to all of $\mathbb{C}$
(\label{thm:us-continuation-across-re-ge-two}). -/
theorem regularizedThetaLift_coboundaryExtKernel {p : ℂ[X]} (hp : p ≠ 0) :
    (∀ s : ℂ, regularizedNumerator (coboundaryExtKernel p) iciOneMeasure s = p.eval s) ∧
    AnalyticOnNhd ℂ (regularizedNumerator (coboundaryExtKernel p) iciOneMeasure) univ ∧
    (∀ s : ℂ, s.re < 2 →
      ∫ ω, coboundaryExtKernel p ω s ∂iciOneMeasure =
        (p * (C 2 - X)).eval s * ∫ ω, powerRegKernel ω s ∂iciOneMeasure) ∧
    MeromorphicOn (regularizedThetaLift (coboundaryExtKernel p) iciOneMeasure (p * (C 2 - X)))
      univ ∧
    ∀ s : ℂ, p.eval s ≠ 0 → s ≠ 2 →
      regularizedThetaLift (coboundaryExtKernel p) iciOneMeasure (p * (C 2 - X)) s =
        1 / (2 - s) := by
  have hbase : ∫ ω : ℝ, (ω : ℂ) ^ (-3 : ℂ) ∂iciOneMeasure = 1 / 2 := by
    have h0 := (regularizedNumerator_powerRegKernel.1 0 (by norm_num)).2
    simpa [regularizedNumerator, powerRegKernel] using h0
  have hnum : ∀ s : ℂ,
      regularizedNumerator (coboundaryExtKernel p) iciOneMeasure s = p.eval s := by
    intro s
    rw [regularizedNumerator]
    simp only [coboundaryExtKernel]
    rw [integral_const_mul, hbase]
    ring
  have han : AnalyticOnNhd ℂ
      (regularizedNumerator (coboundaryExtKernel p) iciOneMeasure) univ := by
    have heq : regularizedNumerator (coboundaryExtKernel p) iciOneMeasure = fun s ↦ p.eval s :=
      funext hnum
    rw [heq]
    exact AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p
  have hadj : ∀ s : ℂ, s.re < 2 →
      ∫ ω, coboundaryExtKernel p ω s ∂iciOneMeasure =
        (p * (C 2 - X)).eval s * ∫ ω, powerRegKernel ω s ∂iciOneMeasure := by
    intro s hs
    have hpow := (regularizedNumerator_powerRegKernel.1 s hs).2
    rw [regularizedNumerator] at hpow
    have hnum_s : ∫ ω, coboundaryExtKernel p ω s ∂iciOneMeasure = p.eval s := hnum s
    have hs2 : (2 : ℂ) - s ≠ 0 := by
      intro h0
      have hre0 : ((2 : ℂ) - s).re = 0 := by rw [h0, zero_re]
      simp only [sub_re, re_ofNat] at hre0
      linarith
    rw [hnum_s, hpow]
    simp only [eval_mul, eval_sub, eval_C, eval_X]
    field_simp [hs2]
  have h2X_ne : (C 2 - X : ℂ[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp at hev
  have hc_ne : p * (C 2 - X) ≠ 0 := mul_ne_zero hp h2X_ne
  have hmero : MeromorphicOn
      (regularizedThetaLift (coboundaryExtKernel p) iciOneMeasure (p * (C 2 - X))) univ :=
    (meromorphicOn_regularizedThetaLift hc_ne han).1
  refine ⟨hnum, han, hadj, hmero, fun s hps hs2 ↦ ?_⟩
  rw [regularizedThetaLift, hnum s]
  simp only [eval_mul, eval_sub, eval_C, eval_X]
  have hsub2 : (2 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs2.symm
  field_simp [hps, hsub2]

/-- General norm blow-up theorem: whenever `c ≠ 0` vanishes at `s₀` while the analytic numerator
`regularizedNumerator K_z μ` is nonzero at `s₀`, the lift has negative meromorphic order
`-rootMultiplicity s₀ c < 0` and its norm diverges to `+∞` along `𝓝[≠] s₀`
(\label{thm:us-general-pole-blowup}). -/
theorem tendsto_norm_regularizedThetaLift_atTop_of_isRoot {Ω : Type*} [MeasurableSpace Ω]
    {K_z : Ω → ℂ → ℂ} {μ : Measure Ω} {c : ℂ[X]} {s₀ : ℂ}
    (hc : c ≠ 0)
    (hN_an : AnalyticAt ℂ (regularizedNumerator K_z μ) s₀)
    (hc₀ : c.eval s₀ = 0)
    (hN₀ : regularizedNumerator K_z μ s₀ ≠ 0) :
    meromorphicOrderAt (regularizedThetaLift K_z μ c) s₀ =
        -(Polynomial.rootMultiplicity s₀ c : WithTop ℤ) ∧
      meromorphicOrderAt (regularizedThetaLift K_z μ c) s₀ < 0 ∧
      Tendsto (fun s ↦ ‖regularizedThetaLift K_z μ c s‖) (𝓝[≠] s₀) atTop := by
  set k := Polynomial.rootMultiplicity s₀ c
  have hk_pos : 1 ≤ k := by
    rw [le_rootMultiplicity_iff hc, pow_one, dvd_iff_isRoot]
    exact hc₀
  obtain ⟨-, hq₀, hclr_an, heq⟩ := analyticAt_clearedPoleLift hc hN_an
  have hclr_ne : clearedPoleLift K_z μ c s₀ s₀ ≠ 0 :=
    div_ne_zero hN₀ hq₀
  have hc_an : AnalyticAt ℂ (fun s ↦ c.eval s) s₀ :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) c) s₀ (mem_univ s₀)
  have hf_mero : MeromorphicAt (regularizedThetaLift K_z μ c) s₀ :=
    hN_an.meromorphicAt.div hc_an.meromorphicAt
  have hord_int : meromorphicOrderAt (regularizedThetaLift K_z μ c) s₀ =
      ((-(k : ℤ) : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff hf_mero]
    refine ⟨clearedPoleLift K_z μ c s₀, hclr_an, hclr_ne, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hpow_ne : (s - s₀) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hs)
    have hmul := heq s hs
    rw [smul_eq_mul, zpow_neg, zpow_natCast, ← hmul, inv_mul_cancel_left₀ hpow_ne]
  have hord_cast : meromorphicOrderAt (regularizedThetaLift K_z μ c) s₀ =
      -(k : WithTop ℤ) := by
    rw [hord_int]
    norm_cast
  have hord_neg : meromorphicOrderAt (regularizedThetaLift K_z μ c) s₀ < 0 := by
    rw [hord_int]
    norm_cast
    omega
  have hcob : Tendsto (regularizedThetaLift K_z μ c) (𝓝[≠] s₀) (Bornology.cobounded ℂ) :=
    tendsto_cobounded_of_meromorphicOrderAt_neg hord_neg
  rw [← tendsto_norm_atTop_iff_cobounded] at hcob
  exact ⟨hord_cast, hord_neg, hcob⟩

/-- Unconditional simple-pole sharpness witness on `[1, ∞)`: at $s_0 = 1$, `c₁ = X - C 1` vanishes
while `regularizedNumerator powerRegKernel iciOneMeasure 1 = 1 ≠ 0`, forcing
`‖regularizedThetaLift powerRegKernel iciOneMeasure (X - C 1) s‖ → +∞` along `𝓝[≠] 1`
(\label{thm:us-power-kernel-simple-pole-sharpness}). -/
theorem tendsto_norm_powerRegKernel_lift_atTop :
    (X - C (1 : ℂ)).eval (1 : ℂ) = 0 ∧
      regularizedNumerator powerRegKernel iciOneMeasure 1 = 1 ∧
      Tendsto
        (fun s ↦ ‖regularizedThetaLift powerRegKernel iciOneMeasure (X - C 1) s‖)
        (𝓝[≠] 1) atTop := by
  have hc₀ : (X - C (1 : ℂ)).eval (1 : ℂ) = 0 := by simp
  have h1_lt : (1 : ℂ).re < 2 := by norm_num
  have hnum1 : regularizedNumerator powerRegKernel iciOneMeasure 1 = 1 := by
    rw [(regularizedNumerator_powerRegKernel.1 1 h1_lt).2]
    norm_num
  have hc_ne : (X - C (1 : ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have han1 : AnalyticAt ℂ (regularizedNumerator powerRegKernel iciOneMeasure) 1 :=
    regularizedNumerator_powerRegKernel.2.1 1 h1_lt
  have hN1_ne : regularizedNumerator powerRegKernel iciOneMeasure 1 ≠ 0 := by
    rw [hnum1]
    exact one_ne_zero
  have hpole := tendsto_norm_regularizedThetaLift_atTop_of_isRoot hc_ne han1 hc₀ hN1_ne
  exact ⟨hc₀, hnum1, hpole.2.2⟩

end UnitaryShimura.MeromorphicLift
