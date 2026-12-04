module

public import PaperLib.Probability.SpinGlassConformalKPZ.SpinOverlap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Continuous-Time Binary Jump Control and Discounted Two-State HJB Verification

Analytical and Hamilton–Jacobi–Bellman (HJB) verification infrastructure for continuous-time
controlled Markov jump dynamics on `Bool` (embedded into $\{-1, 1\}$ via
`ProbabilityTheory.boolSpin` from `PaperLib.Probability.SpinGlassConformalKPZ.SpinOverlap`).

## Main declarations

- `ProbabilityTheory.boolSpin_not`, `ProbabilityTheory.boolSpin_pow_two`,
  `ProbabilityTheory.abs_boolSpin`, `ProbabilityTheory.boolSpin_injective`: additional spin
  identities extending `ProbabilityTheory.boolSpin`.
- `ProbabilityTheory.twoStateMean`, `ProbabilityTheory.twoStateFlipGrad`,
  `ProbabilityTheory.twoStateMasterDrift`, `ProbabilityTheory.mem_Icc_of_twoStateMasterDrift`,
  `ProbabilityTheory.hasDerivAt_twoStateMean_of_master`: two-state mean, discrete flip gradient,
  Kolmogorov forward equation, $[-1, 1]$ invariance, and Kolmogorov–Dynkin derivative identity.
- `ProbabilityTheory.quadJumpHamiltonian`, `ProbabilityTheory.optJumpRate`,
  `ProbabilityTheory.quadJumpHamiltonian_le_opt`, `ProbabilityTheory.quadJumpHamiltonian_opt`,
  `ProbabilityTheory.quadJumpHamiltonian_eq_opt_iff`,
  `ProbabilityTheory.sq_max_zero_sub_sq_max_neg_zero`,
  `ProbabilityTheory.sq_max_zero_add_sq_max_neg_zero`,
  `ProbabilityTheory.max_zero_add_max_neg_zero`, `ProbabilityTheory.max_zero_sub_max_neg_zero`:
  quadratic jump Hamiltonian, unique feedback maximizer, and positive/negative-part identities.
- `ProbabilityTheory.hasDerivAt_discounted_tail_integral`,
  `ProbabilityTheory.abs_discounted_tail_integral_le`,
  `ProbabilityTheory.discounted_dynkin_ito_integral`,
  `ProbabilityTheory.hjb_verification_finite_le`, `ProbabilityTheory.hjb_verification_infinite_le`,
  `ProbabilityTheory.hjb_verification_infinite_eq`,
  `ProbabilityTheory.twoState_hjb_verification_le`,
  `ProbabilityTheory.twoState_hjb_verification_eq`: discounted tail ODE and self-contained HJB
  verification without external Dynkin–Itô axioms.
- `ProbabilityTheory.stationarySpinValue`, `ProbabilityTheory.stationarySpinOptRate`,
  `ProbabilityTheory.stationarySpinOptTrajectory`,
  `ProbabilityTheory.stationarySpin_zero_control_strictly_suboptimal`: concrete stationary witness.
-/

open MeasureTheory Set Filter
open scoped Topology

@[expose] public section

namespace ProbabilityTheory

section TwoStateMaster

/-- Flipping a Boolean state negates its $\pm 1$ spin readout. -/
@[simp, grind =]
theorem boolSpin_not (b : Bool) : boolSpin (!b) = -boolSpin b := by
  cases b <;> simp only [Bool.not_true, Bool.not_false, boolSpin_true, boolSpin_false, neg_neg]

/-- The squared $\pm 1$ spin value equals $1$. -/
@[simp, grind =]
theorem boolSpin_pow_two (b : Bool) : boolSpin b ^ 2 = 1 := by cases b <;> norm_num

/-- Every $\pm 1$ spin value has unit absolute value. -/
@[simp, grind =]
theorem abs_boolSpin (b : Bool) : |boolSpin b| = 1 := by cases b <;> norm_num

/-- The spin embedding `boolSpin : Bool → ℝ` is injective. -/
theorem boolSpin_injective : Function.Injective boolSpin := by
  intro a b hab
  cases a <;> cases b <;> try rfl
  · simp only [boolSpin_true, boolSpin_false] at hab; norm_num at hab
  · simp only [boolSpin_true, boolSpin_false] at hab; norm_num at hab

/-- Expectation of $f : \mathrm{Bool} \to \mathbb{R}$ under the two-state law with mean spin $m$,
assigning weight $(1 + m)/2$ to `true` and $(1 - m)/2$ to `false`. -/
noncomputable def twoStateMean (m : ℝ) (f : Bool → ℝ) : ℝ :=
  ((1 + m) / 2) * f true + ((1 - m) / 2) * f false

/-- Definitional equality for `twoStateMean`. -/
theorem twoStateMean_def (m : ℝ) (f : Bool → ℝ) :
    twoStateMean m f = ((1 + m) / 2) * f true + ((1 - m) / 2) * f false := rfl

/-- Evaluation formula for `twoStateMean`. -/
@[simp, grind =]
theorem twoStateMean_apply (m : ℝ) (f : Bool → ℝ) :
    twoStateMean m f = ((1 + m) / 2) * f true + ((1 - m) / 2) * f false := rfl

/-- The two-state mean of `boolSpin` recovers the magnetization $m$. -/
theorem twoStateMean_boolSpin (m : ℝ) : twoStateMean m boolSpin = m := by
  simp only [twoStateMean_apply, boolSpin_true, boolSpin_false]; ring

/-- The two-state mean preserves constant observables. -/
theorem twoStateMean_const (m c : ℝ) : twoStateMean m (fun _ ↦ c) = c := by
  rw [twoStateMean_def]; ring

/-- Additivity of `twoStateMean` in the observable. -/
theorem twoStateMean_add (m : ℝ) (f g : Bool → ℝ) :
    twoStateMean m (fun b ↦ f b + g b) = twoStateMean m f + twoStateMean m g := by
  rw [twoStateMean_def, twoStateMean_def, twoStateMean_def]; ring

/-- Subtraction linearity of `twoStateMean` in the observable. -/
theorem twoStateMean_sub (m : ℝ) (f g : Bool → ℝ) :
    twoStateMean m (fun b ↦ f b - g b) = twoStateMean m f - twoStateMean m g := by
  rw [twoStateMean_def, twoStateMean_def, twoStateMean_def]; ring

/-- Left scalar linearity of `twoStateMean`. -/
theorem twoStateMean_const_mul (m c : ℝ) (f : Bool → ℝ) :
    twoStateMean m (fun b ↦ c * f b) = c * twoStateMean m f := by
  rw [twoStateMean_def, twoStateMean_def]; ring

/-- Right scalar linearity of `twoStateMean`. -/
theorem twoStateMean_mul_const (m : ℝ) (f : Bool → ℝ) (c : ℝ) :
    twoStateMean m (fun b ↦ f b * c) = twoStateMean m f * c := by
  rw [twoStateMean_def, twoStateMean_def]; ring

/-- At $m = 1$, `twoStateMean` evaluates at `true`. -/
theorem twoStateMean_one (f : Bool → ℝ) : twoStateMean 1 f = f true := by
  rw [twoStateMean_def]; ring

/-- At $m = -1$, `twoStateMean` evaluates at `false`. -/
theorem twoStateMean_neg_one (f : Bool → ℝ) : twoStateMean (-1) f = f false := by
  rw [twoStateMean_def]; ring

/-- Nonnegativity of `twoStateMean` for $m \in [-1, 1]$ and nonnegative observables. -/
theorem twoStateMean_nonneg {m : ℝ} {f : Bool → ℝ} (hm : m ∈ Set.Icc (-1 : ℝ) 1)
    (hf : ∀ b, 0 ≤ f b) : 0 ≤ twoStateMean m f := by
  rw [twoStateMean_def]
  exact add_nonneg (mul_nonneg (by linarith [hm.1]) (hf true))
    (mul_nonneg (by linarith [hm.2]) (hf false))

/-- Monotonicity of `twoStateMean` in the observable for $m \in [-1, 1]$. -/
theorem twoStateMean_mono {m : ℝ} {f g : Bool → ℝ} (hm : m ∈ Set.Icc (-1 : ℝ) 1)
    (hfg : ∀ b, f b ≤ g b) : twoStateMean m f ≤ twoStateMean m g := by
  have h := twoStateMean_nonneg hm fun b ↦ sub_nonneg.mpr (hfg b)
  rw [twoStateMean_sub] at h; linarith

/-- Uniform magnitude bound for `twoStateMean` when $m \in [-1, 1]$. -/
theorem abs_twoStateMean_le {m : ℝ} {f : Bool → ℝ} {M : ℝ} (hm : m ∈ Set.Icc (-1 : ℝ) 1)
    (hf : ∀ b, |f b| ≤ M) : |twoStateMean m f| ≤ M :=
  abs_le.mpr ⟨by simpa only [twoStateMean_const] using
      twoStateMean_mono hm (f := fun _ ↦ -M) (g := f) fun b ↦ (abs_le.mp (hf b)).1,
    by simpa only [twoStateMean_const] using
      twoStateMean_mono hm (f := f) (g := fun _ ↦ M) fun b ↦ (abs_le.mp (hf b)).2⟩

/-- Discrete flip gradient $(\Delta V)(b) = V(\neg b) - V(b)$ of a function on `Bool`. -/
def twoStateFlipGrad (V : Bool → ℝ) (b : Bool) : ℝ := V (!b) - V b

/-- Definitional equality for `twoStateFlipGrad`. -/
theorem twoStateFlipGrad_def (V : Bool → ℝ) (b : Bool) : twoStateFlipGrad V b = V (!b) - V b := rfl

/-- Pointwise evaluation of `twoStateFlipGrad`. -/
@[simp, grind =]
theorem twoStateFlipGrad_apply (V : Bool → ℝ) (b : Bool) :
    twoStateFlipGrad V b = V (!b) - V b := rfl

/-- Flipping the state negates `twoStateFlipGrad`. -/
theorem twoStateFlipGrad_not (V : Bool → ℝ) (b : Bool) :
    twoStateFlipGrad V (!b) = -twoStateFlipGrad V b := by
  cases b <;> simp only [twoStateFlipGrad_apply, Bool.not_true, Bool.not_false] <;> ring

/-- The two flip gradients on `Bool` sum to zero. -/
theorem twoStateFlipGrad_true_add_false (V : Bool → ℝ) :
    twoStateFlipGrad V true + twoStateFlipGrad V false = 0 := by
  simp only [twoStateFlipGrad_apply, Bool.not_true, Bool.not_false]; ring

/-- Kolmogorov forward master drift $-(1 + m) u_+ + (1 - m) u_-$ for the mean spin $m$. -/
def twoStateMasterDrift (m uPos uNeg : ℝ) : ℝ := -(1 + m) * uPos + (1 - m) * uNeg

/-- Definitional equality for `twoStateMasterDrift`. -/
theorem twoStateMasterDrift_def (m uPos uNeg : ℝ) :
    twoStateMasterDrift m uPos uNeg = -(1 + m) * uPos + (1 - m) * uNeg := rfl

/-- The Kolmogorov forward drift equals the two-state mean of the jump generator on `boolSpin`. -/
theorem twoStateMasterDrift_eq_twoStateMean (m : ℝ) (u : Bool → ℝ) :
    twoStateMasterDrift m (u true) (u false) =
      twoStateMean m (fun b ↦ u b * twoStateFlipGrad boolSpin b) := by
  simp only [twoStateMasterDrift_def, twoStateMean_apply, twoStateFlipGrad_apply, Bool.not_true,
    Bool.not_false, boolSpin_true, boolSpin_false]; ring

/-- At $m = 1$, a nonnegative exit rate $u_+ \ge 0$ gives an inward-pointing drift. -/
theorem twoStateMasterDrift_one_nonpos {uPos uNeg : ℝ} (hPos : 0 ≤ uPos) :
    twoStateMasterDrift 1 uPos uNeg ≤ 0 := by rw [twoStateMasterDrift_def]; linarith

/-- At $m = -1$, a nonnegative exit rate $u_- \ge 0$ gives an inward-pointing drift. -/
theorem twoStateMasterDrift_neg_one_nonneg {uPos uNeg : ℝ} (hNeg : 0 ≤ uNeg) :
    0 ≤ twoStateMasterDrift (-1) uPos uNeg := by rw [twoStateMasterDrift_def]; linarith

private lemma nonneg_right_of_hasDerivAt_nonneg {t₀ T : ℝ} {F F' : ℝ → ℝ} (hT : t₀ ≤ T)
    (hcont : ContinuousOn F (Set.Icc t₀ T))
    (hderiv : ∀ t ∈ Set.Ioo t₀ T, HasDerivAt F (F' t) t)
    (hnonneg : ∀ t ∈ Set.Ioo t₀ T, 0 ≤ F' t) (h0 : 0 ≤ F t₀) : 0 ≤ F T := by
  have hmono : MonotoneOn F (Set.Icc t₀ T) := monotoneOn_of_deriv_nonneg (convex_Icc t₀ T) hcont
    (by rw [interior_Icc]; exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro t ht; rw [(hderiv t ht).deriv]; exact hnonneg t ht)
  exact h0.trans (hmono (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT)

/-- Forward invariance of $[-1, 1]$ under the two-state Kolmogorov forward equation on
$[t_0, \infty)$ with continuous nonnegative flip rates $u_+, u_-$. -/
theorem mem_Icc_of_twoStateMasterDrift_within {t₀ : ℝ} {uPos uNeg m : ℝ → ℝ}
    (huPos_cont : ContinuousOn uPos (Set.Ici t₀)) (huNeg_cont : ContinuousOn uNeg (Set.Ici t₀))
    (huPos_nonneg : ∀ t ≥ t₀, 0 ≤ uPos t) (huNeg_nonneg : ∀ t ≥ t₀, 0 ≤ uNeg t)
    (hm0 : m t₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hm_deriv : ∀ t ≥ t₀,
      HasDerivWithinAt m (twoStateMasterDrift (m t) (uPos t) (uNeg t)) (Set.Ici t₀) t) :
    ∀ t ≥ t₀, m t ∈ Set.Icc (-1 : ℝ) 1 := by
  intro T hT
  let g : ℝ → ℝ := fun s ↦ uPos s + uNeg s
  let E : ℝ → ℝ := fun t ↦ Real.exp (∫ s in t₀..t, g s)
  have hg_cont : ContinuousOn g (Set.Ici t₀) := huPos_cont.add huNeg_cont
  have hm_cont : ContinuousOn m (Set.Icc t₀ T) :=
    ContinuousOn.mono (fun t ht ↦ (hm_deriv t ht).continuousWithinAt) Set.Icc_subset_Ici_self
  have hE_cont : ContinuousOn E (Set.Icc t₀ T) := by
    have hgi : IntegrableOn g (Set.uIcc t₀ T) volume := by
      rw [Set.uIcc_of_le hT]; exact (hg_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
    exact Real.continuous_exp.comp_continuousOn <| by
      simpa only [Set.uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hgi
  have hE_deriv : ∀ t ∈ Set.Ioo t₀ T, HasDerivAt E (g t * E t) t := fun t ht ↦ by
    have hgt : IntervalIntegrable g volume t₀ t := by
      refine (hg_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le ht.1.le]; exact Set.Icc_subset_Ici_self
    have hA := intervalIntegral.integral_hasDerivAt_right hgt
      ((hg_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter (μ := volume)
        isOpen_Ioi t ht.1)
      (hg_cont.continuousAt (Ici_mem_nhds ht.1))
    convert hA.exp using 1; ring
  have hm_at : ∀ t ∈ Set.Ioo t₀ T,
      HasDerivAt m (twoStateMasterDrift (m t) (uPos t) (uNeg t)) t :=
    fun t ht ↦ (hm_deriv t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
  have hE0 : E t₀ = 1 := by simp only [E, intervalIntegral.integral_same, Real.exp_zero]
  have h1 : 0 ≤ E T * (1 - m T) := nonneg_right_of_hasDerivAt_nonneg
    (F := fun t ↦ E t * (1 - m t)) (F' := fun t ↦ E t * (2 * uPos t))
    hT (hE_cont.mul (continuousOn_const.sub hm_cont))
    (fun t ht ↦ by
      convert (hE_deriv t ht).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub (hm_at t ht)) using 1
      simp only [g, twoStateMasterDrift_def]; ring)
    (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (by linarith [huPos_nonneg t ht.1.le]))
    (by rw [hE0, one_mul]; linarith [hm0.2])
  have h2 : 0 ≤ E T * (1 + m T) := nonneg_right_of_hasDerivAt_nonneg
    (F := fun t ↦ E t * (1 + m t)) (F' := fun t ↦ E t * (2 * uNeg t))
    hT (hE_cont.mul (continuousOn_const.add hm_cont))
    (fun t ht ↦ by
      convert (hE_deriv t ht).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_add (hm_at t ht)) using 1
      simp only [g, twoStateMasterDrift_def]; ring)
    (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (by linarith [huNeg_nonneg t ht.1.le]))
    (by rw [hE0, one_mul]; linarith [hm0.1])
  exact ⟨by linarith [nonneg_of_mul_nonneg_right h2 (Real.exp_pos _)],
    by linarith [nonneg_of_mul_nonneg_right h1 (Real.exp_pos _)]⟩

/-- Forward invariance of $[-1, 1]$ on $[0, \infty)$ under the two-state Kolmogorov forward
equation with full derivatives. -/
theorem mem_Icc_of_twoStateMasterDrift {uPos uNeg m : ℝ → ℝ}
    (huPos_cont : ContinuousOn uPos (Set.Ici 0)) (huNeg_cont : ContinuousOn uNeg (Set.Ici 0))
    (huPos_nonneg : ∀ t ≥ 0, 0 ≤ uPos t) (huNeg_nonneg : ∀ t ≥ 0, 0 ≤ uNeg t)
    (hm0 : m 0 ∈ Set.Icc (-1 : ℝ) 1)
    (hm_deriv : ∀ t ≥ 0, HasDerivAt m (twoStateMasterDrift (m t) (uPos t) (uNeg t)) t) :
    ∀ t ≥ 0, m t ∈ Set.Icc (-1 : ℝ) 1 :=
  mem_Icc_of_twoStateMasterDrift_within huPos_cont huNeg_cont huPos_nonneg huNeg_nonneg hm0
    fun t ht ↦ (hm_deriv t ht).hasDerivWithinAt

/-- Exact two-state Kolmogorov–Dynkin derivative identity along a solution of the forward master
equation. -/
theorem hasDerivAt_twoStateMean_of_master {m : ℝ → ℝ} {u V : Bool → ℝ → ℝ} {t vPos' vNeg' : ℝ}
    (hm : HasDerivAt m (twoStateMasterDrift (m t) (u true t) (u false t)) t)
    (hVPos : HasDerivAt (V true) vPos' t) (hVNeg : HasDerivAt (V false) vNeg' t) :
    HasDerivAt (fun s ↦ twoStateMean (m s) (fun b ↦ V b s))
      (twoStateMean (m t) (fun b ↦
        (if b then vPos' else vNeg') + u b t * twoStateFlipGrad (fun b' ↦ V b' t) b)) t := by
  have hsum : HasDerivAt (fun s ↦ twoStateMean (m s) (fun b ↦ V b s)) _ t :=
    ((((hasDerivAt_const t (1 : ℝ)).fun_add hm).div_const 2).fun_mul hVPos).fun_add
      ((((hasDerivAt_const t (1 : ℝ)).fun_sub hm).div_const 2).fun_mul hVNeg)
  convert hsum using 1
  simp only [twoStateMean_apply, twoStateFlipGrad_apply, twoStateMasterDrift_def,
    Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]; ring

end TwoStateMaster

section QuadraticJumpHamiltonian

/-- Quadratic jump-control Hamiltonian $H_\mu(g, u) = u g - u^2 / (2 \mu)$. -/
noncomputable def quadJumpHamiltonian (μ g u : ℝ) : ℝ := u * g - u ^ 2 / (2 * μ)

/-- Definitional equality for `quadJumpHamiltonian`. -/
theorem quadJumpHamiltonian_def (μ g u : ℝ) :
    quadJumpHamiltonian μ g u = u * g - u ^ 2 / (2 * μ) := rfl

/-- Evaluating `quadJumpHamiltonian` at zero control rate gives $0$. -/
@[simp]
theorem quadJumpHamiltonian_zero (μ g : ℝ) : quadJumpHamiltonian μ g 0 = 0 := by
  simp only [quadJumpHamiltonian_def]; norm_num

/-- Optimal nonnegative feedback jump rate $u^*(g) = \mu \max(g, 0)$. -/
def optJumpRate (μ g : ℝ) : ℝ := μ * max g 0

/-- Definitional equality for `optJumpRate`. -/
theorem optJumpRate_def (μ g : ℝ) : optJumpRate μ g = μ * max g 0 := rfl

/-- The optimal jump rate is nonnegative whenever $\mu \ge 0$. -/
theorem optJumpRate_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (g : ℝ) : 0 ≤ optJumpRate μ g :=
  mul_nonneg hμ (le_max_right g 0)

/-- For $g \le 0$, the optimal jump rate vanishes. -/
theorem optJumpRate_eq_zero_of_nonpos {μ g : ℝ} (hg : g ≤ 0) : optJumpRate μ g = 0 := by
  simp only [optJumpRate_def, max_eq_right hg, mul_zero]

/-- For $g \ge 0$, the optimal jump rate equals $\mu g$. -/
theorem optJumpRate_eq_mul_of_nonneg {μ g : ℝ} (hg : 0 ≤ g) : optJumpRate μ g = μ * g := by
  simp only [optJumpRate_def, max_eq_left hg]

/-- Exact quadratic-plus-slack optimality deficit identity for `quadJumpHamiltonian`. -/
theorem quadJumpHamiltonian_sub_opt {μ : ℝ} (hμ : μ ≠ 0) (g u : ℝ) :
    (μ / 2) * (max g 0) ^ 2 - quadJumpHamiltonian μ g u =
      (u - optJumpRate μ g) ^ 2 / (2 * μ) + u * (max g 0 - g) := by
  simp only [quadJumpHamiltonian_def, optJumpRate_def]; field_simp [hμ]; ring

/-- Upper bound for `quadJumpHamiltonian`: for $\mu > 0$ and $u \ge 0$,
$u g - u^2 / (2 \mu) \le (\mu / 2) \max(g, 0)^2$. -/
theorem quadJumpHamiltonian_le_opt {μ g u : ℝ} (hμ : 0 < μ) (hu : 0 ≤ u) :
    quadJumpHamiltonian μ g u ≤ (μ / 2) * (max g 0) ^ 2 := by
  have h1 : 0 ≤ (u - optJumpRate μ g) ^ 2 / (2 * μ) := div_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ u * (max g 0 - g) := mul_nonneg hu (sub_nonneg.mpr (le_max_left g 0))
  linarith [quadJumpHamiltonian_sub_opt hμ.ne' g u]

/-- Attainment of the quadratic jump Hamiltonian maximum at `optJumpRate μ g` for $\mu \ne 0$. -/
theorem quadJumpHamiltonian_opt {μ : ℝ} (hμ : μ ≠ 0) (g : ℝ) :
    quadJumpHamiltonian μ g (optJumpRate μ g) = (μ / 2) * (max g 0) ^ 2 := by
  have hdef := quadJumpHamiltonian_sub_opt hμ g (optJumpRate μ g)
  have hslack : optJumpRate μ g * (max g 0 - g) = 0 := by
    rw [optJumpRate_def]
    rcases le_total g 0 with hg | hg <;> simp only [max_eq_right, max_eq_left, hg, sub_self,
      mul_zero, zero_mul]
  rw [sub_self, zero_pow two_ne_zero, zero_div, zero_add, hslack] at hdef; linarith

/-- Uniqueness of the maximizer of `quadJumpHamiltonian μ g` over $u \ge 0$ when $\mu > 0$. -/
theorem quadJumpHamiltonian_eq_opt_iff {μ g u : ℝ} (hμ : 0 < μ) (hu : 0 ≤ u) :
    quadJumpHamiltonian μ g u = (μ / 2) * (max g 0) ^ 2 ↔ u = optJumpRate μ g := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ quadJumpHamiltonian_opt hμ.ne' g⟩
  have hdef := quadJumpHamiltonian_sub_opt hμ.ne' g u
  have h1 : 0 ≤ (u - optJumpRate μ g) ^ 2 / (2 * μ) := div_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ u * (max g 0 - g) := mul_nonneg hu (sub_nonneg.mpr (le_max_left g 0))
  have hsq : (u - optJumpRate μ g) ^ 2 = 0 :=
    (div_eq_zero_iff.mp (by linarith : (u - optJumpRate μ g) ^ 2 / (2 * μ) = 0)).resolve_right
      (by linarith)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Difference of squared positive and negative parts: $\max(z, 0)^2 - \max(-z, 0)^2 = z |z|$. -/
theorem sq_max_zero_sub_sq_max_neg_zero (z : ℝ) :
    (max z 0) ^ 2 - (max (-z) 0) ^ 2 = z * |z| := by
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz), abs_of_nonpos hz]; ring
  · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), abs_of_nonneg hz]; ring

/-- Sum of squared positive and negative parts: $\max(z, 0)^2 + \max(-z, 0)^2 = z^2$. -/
theorem sq_max_zero_add_sq_max_neg_zero (z : ℝ) :
    (max z 0) ^ 2 + (max (-z) 0) ^ 2 = z ^ 2 := by
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz)]; ring
  · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz)]; ring

/-- Sum of positive and negative parts: $\max(z, 0) + \max(-z, 0) = |z|$. -/
theorem max_zero_add_max_neg_zero (z : ℝ) : max z 0 + max (-z) 0 = |z| := by
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz), abs_of_nonpos hz, zero_add]
  · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), abs_of_nonneg hz, add_zero]

/-- Difference of positive and negative parts: $\max(z, 0) - \max(-z, 0) = z$. -/
theorem max_zero_sub_max_neg_zero (z : ℝ) : max z 0 - max (-z) 0 = z := by
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz)]; ring
  · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz)]; ring

end QuadraticJumpHamiltonian

section DiscountedTailAndHJB

private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (c * Real.exp (c * t)) t := by
  have hmul : HasDerivAt (fun u : ℝ ↦ c * u) c t := by
    convert (hasDerivAt_id' t).const_mul c using 1; ring
  convert hmul.exp using 1; ring

private lemma exp_mul_exp_neg_mul (c t : ℝ) : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
  rw [← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero]

/-- For $\lambda > 0$ and continuous bounded $f$ on $[t, \infty)$, $s \mapsto e^{-\lambda s} f(s)$
is integrable on $[t, \infty)$. -/
theorem integrableOn_exp_neg_mul_of_bdd {lam M t : ℝ} {f : ℝ → ℝ} (hlam : 0 < lam)
    (hf_cont : ContinuousOn f (Set.Ici t)) (hf_bdd : ∀ s ≥ t, |f s| ≤ M) :
    IntegrableOn (fun s ↦ Real.exp (-lam * s) * f s) (Set.Ici t) volume := by
  have hexp : IntegrableOn (fun s ↦ Real.exp (-lam * s) * M) (Set.Ici t) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (a := -lam) (by linarith) t).mul_const M
  refine hexp.mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hf_cont).aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hf_bdd s hs) (Real.exp_pos _).le

private lemma integral_Ioi_split {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (ha : IntegrableOn g (Set.Ici a) volume) (hb : IntegrableOn g (Set.Ici b) volume) :
    ∫ s in Set.Ioi a, g s = (∫ s in Set.Ioc a b, g s) + ∫ s in Set.Ioi b, g s := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hab, setIntegral_union
    (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc a b) (h2 : _ ∈ Set.Ioi b) ↦ not_lt.mpr h1.2 h2)
    measurableSet_Ioi (ha.mono_set (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self))
    (hb.mono_set Set.Ioi_subset_Ici_self)]

private lemma integral_Ici_eq_sub_intervalIntegral {g : ℝ → ℝ}
    (hg : ∀ a : ℝ, IntegrableOn g (Set.Ici a) volume) (t : ℝ) :
    ∫ s in Set.Ici t, g s = (∫ s in Set.Ici (0 : ℝ), g s) - ∫ s in (0 : ℝ)..t, g s := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  rcases le_total (0 : ℝ) t with ht | ht
  · have h := integral_Ioi_split ht (hg 0) (hg t)
    rw [intervalIntegral.integral_of_le ht]; linarith
  · have h := integral_Ioi_split ht (hg t) (hg 0)
    rw [intervalIntegral.integral_symm t 0, intervalIntegral.integral_of_le ht]; linarith

/-- Discounted tail integral ODE: for $\lambda > 0$ and continuous bounded $f$ on $\mathbb{R}$,
$I(t) = e^{\lambda t} \int_t^\infty e^{-\lambda s} f(s)\,ds$ satisfies
$I'(t) = \lambda I(t) - f(t)$. -/
theorem hasDerivAt_discounted_tail_integral {lam M : ℝ} {f : ℝ → ℝ} (hlam : 0 < lam)
    (hf_cont : Continuous f) (hf_bdd : ∀ s, |f s| ≤ M) (t : ℝ) :
    HasDerivAt
      (fun u ↦ Real.exp (lam * u) * ∫ s in Set.Ici u, Real.exp (-lam * s) * f s)
      (lam * (Real.exp (lam * t) * ∫ s in Set.Ici t, Real.exp (-lam * s) * f s) - f t) t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-lam * s) * f s
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf_cont
  have hg_int : ∀ a : ℝ, IntegrableOn g (Set.Ici a) volume := fun a ↦
    integrableOn_exp_neg_mul_of_bdd hlam hf_cont.continuousOn fun s _ ↦ hf_bdd s
  have htail : HasDerivAt (fun u ↦ ∫ s in Set.Ici u, g s) (-g t) t := by
    rw [funext (integral_Ici_eq_sub_intervalIntegral hg_int)]
    convert (hasDerivAt_const t (∫ s in Set.Ici (0 : ℝ), g s)).fun_sub
      (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt using 1; ring
  convert (hasDerivAt_exp_const_mul lam t).fun_mul htail using 1
  simp only [g]
  have hc := exp_mul_exp_neg_mul lam t
  linear_combination (f t) * hc

/-- Uniform bound $|e^{\lambda t} \int_t^\infty e^{-\lambda s} f(s)\,ds| \le M / \lambda$ for
$\lambda > 0$ and continuous $f$ with $|f| \le M$ on $[t, \infty)$. -/
theorem abs_discounted_tail_integral_le {lam M t : ℝ} {f : ℝ → ℝ} (hlam : 0 < lam)
    (hf_cont : ContinuousOn f (Set.Ici t)) (hf_bdd : ∀ s ≥ t, |f s| ≤ M) :
    |Real.exp (lam * t) * ∫ s in Set.Ici t, Real.exp (-lam * s) * f s| ≤ M / lam := by
  have hint := integrableOn_exp_neg_mul_of_bdd hlam hf_cont hf_bdd
  have hexp_int : IntegrableOn (fun s ↦ Real.exp (-lam * s) * M) (Set.Ici t) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (a := -lam) (by linarith) t).mul_const M
  have hnorm_le : |∫ s in Set.Ici t, Real.exp (-lam * s) * f s| ≤
      ∫ s in Set.Ici t, Real.exp (-lam * s) * M :=
    (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans <|
      setIntegral_mono_on hint.norm hexp_int measurableSet_Ici fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hf_bdd s hs) (Real.exp_pos _).le
  have hexp_eval : ∫ s in Set.Ici t, Real.exp (-lam * s) * M =
      (Real.exp (-lam * t) / lam) * M := by
    rw [integral_mul_const, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (a := -lam) (by linarith) t]
    have hlam_ne : lam ≠ 0 := hlam.ne'; field_simp [hlam_ne]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (lam * t) * |∫ s in Set.Ici t, Real.exp (-lam * s) * f s|
    _ ≤ Real.exp (lam * t) * ∫ s in Set.Ici t, Real.exp (-lam * s) * M :=
        mul_le_mul_of_nonneg_left hnorm_le (Real.exp_pos _).le
    _ = (Real.exp (lam * t) * Real.exp (-lam * t)) * (M / lam) := by rw [hexp_eval]; ring
    _ = M / lam := by rw [exp_mul_exp_neg_mul, one_mul]

/-- Exact finite-horizon discounted Dynkin–Itô FTC identity on $[t, T]$. -/
theorem discounted_dynkin_ito_integral {lam t T : ℝ} {φ φ' : ℝ → ℝ}
    (hderiv : ∀ s ∈ Set.uIcc t T, HasDerivAt φ (φ' s) s)
    (hint : IntervalIntegrable (fun s ↦ Real.exp (-lam * s) * (lam * φ s - φ' s)) volume t T) :
    ∫ s in t..T, Real.exp (-lam * s) * (lam * φ s - φ' s) =
      Real.exp (-lam * t) * φ t - Real.exp (-lam * T) * φ T := by
  have hF : ∀ s ∈ Set.uIcc t T, HasDerivAt (fun u ↦ -(Real.exp (-lam * u) * φ u))
      (Real.exp (-lam * s) * (lam * φ s - φ' s)) s := fun s hs ↦ by
    convert ((hasDerivAt_exp_const_mul (-lam) s).fun_mul (hderiv s hs)).fun_neg using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]; ring

/-- Finite-horizon discounted HJB verification inequality on $[t, T]$. -/
theorem hjb_verification_finite_le {lam t T : ℝ} {φ φ' r : ℝ → ℝ} (htT : t ≤ T)
    (hderiv : ∀ s ∈ Set.Icc t T, HasDerivAt φ (φ' s) s)
    (hHJB : ∀ s ∈ Set.Icc t T, φ' s + r s ≤ lam * φ s)
    (hint_r : IntervalIntegrable (fun s ↦ Real.exp (-lam * s) * r s) volume t T)
    (hint_φ : IntervalIntegrable (fun s ↦ Real.exp (-lam * s) * (lam * φ s - φ' s)) volume t T) :
    (∫ s in t..T, Real.exp (-lam * s) * r s) + Real.exp (-lam * T) * φ T ≤
      Real.exp (-lam * t) * φ t := by
  have hmono := intervalIntegral.integral_mono_on htT hint_r hint_φ fun s hs ↦
    mul_le_mul_of_nonneg_left (by linarith [hHJB s hs]) (Real.exp_pos _).le
  linarith [discounted_dynkin_ito_integral
    (fun s hs ↦ hderiv s (by rwa [Set.uIcc_of_le htT] at hs)) hint_φ]

/-- Finite-horizon discounted HJB verification equality on $[t, T]$. -/
theorem hjb_verification_finite_eq {lam t T : ℝ} {φ φ' r : ℝ → ℝ} (htT : t ≤ T)
    (hderiv : ∀ s ∈ Set.Icc t T, HasDerivAt φ (φ' s) s)
    (hHJB : ∀ s ∈ Set.Icc t T, φ' s + r s = lam * φ s)
    (hint_r : IntervalIntegrable (fun s ↦ Real.exp (-lam * s) * r s) volume t T) :
    (∫ s in t..T, Real.exp (-lam * s) * r s) + Real.exp (-lam * T) * φ T =
      Real.exp (-lam * t) * φ t := by
  have hcongr : Set.EqOn (fun s ↦ Real.exp (-lam * s) * r s)
      (fun s ↦ Real.exp (-lam * s) * (lam * φ s - φ' s)) (Set.uIcc t T) := by
    intro s hs; rw [Set.uIcc_of_le htT] at hs
    dsimp only; rw [show r s = lam * φ s - φ' s by linarith [hHJB s hs]]
  have hint_φ := hint_r.congr (hcongr.mono Set.uIoc_subset_uIcc)
  have hint_eq := intervalIntegral.integral_congr (μ := volume) hcongr
  linarith [discounted_dynkin_ito_integral
    (fun s hs ↦ hderiv s (by rwa [Set.uIcc_of_le htT] at hs)) hint_φ]

/-- Transversality helper: if $\lambda > 0$ and $|\varphi(T)| \le M$ for $T \ge t$, then
$e^{-\lambda T} \varphi(T) \to 0$ as $T \to \infty$. -/
theorem tendsto_exp_neg_mul_of_bdd {lam M t : ℝ} {φ : ℝ → ℝ} (hlam : 0 < lam)
    (hφ : ∀ T ≥ t, |φ T| ≤ M) : Tendsto (fun T ↦ Real.exp (-lam * T) * φ T) atTop (𝓝 0) := by
  have hexp0 : Tendsto (fun T : ℝ ↦ Real.exp (-lam * T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      (tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop hlam)).congr fun T ↦ by
        simp only [Function.comp_apply, id_eq, neg_mul]
  have hbound : Tendsto (fun T : ℝ ↦ Real.exp (-lam * T) * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using hexp0.mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hbound.neg)
    hbound ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop t] with T hT <;>
    nlinarith [abs_le.mp (hφ T hT), Real.exp_pos (-lam * T)]

private lemma tendsto_intervalIntegral_Ici {g : ℝ → ℝ} {t : ℝ}
    (hg : IntegrableOn g (Set.Ici t) volume) :
    Tendsto (fun T ↦ ∫ s in t..T, g s) atTop (𝓝 (∫ s in Set.Ici t, g s)) := by
  rw [integral_Ici_eq_integral_Ioi]
  exact intervalIntegral_tendsto_integral_Ioi t (hg.mono_set Set.Ioi_subset_Ici_self) tendsto_id

/-- Infinite-horizon discounted HJB verification inequality under transversality. -/
theorem hjb_verification_infinite_le {lam t : ℝ} {φ φ' r : ℝ → ℝ}
    (hderiv : ∀ s ≥ t, HasDerivAt φ (φ' s) s) (hHJB : ∀ s ≥ t, φ' s + r s ≤ lam * φ s)
    (hint_r : IntegrableOn (fun s ↦ Real.exp (-lam * s) * r s) (Set.Ici t) volume)
    (hint_φ : ∀ T ≥ t,
      IntervalIntegrable (fun s ↦ Real.exp (-lam * s) * (lam * φ s - φ' s)) volume t T)
    (htrans : Tendsto (fun T ↦ Real.exp (-lam * T) * φ T) atTop (𝓝 0)) :
    ∫ s in Set.Ici t, Real.exp (-lam * s) * r s ≤ Real.exp (-lam * t) * φ t := by
  refine le_of_tendsto_of_tendsto (tendsto_intervalIntegral_Ici hint_r)
    (by simpa only [sub_zero] using htrans.const_sub (Real.exp (-lam * t) * φ t)) ?_
  filter_upwards [eventually_ge_atTop t] with T hT
  linarith [hjb_verification_finite_le hT (fun s hs ↦ hderiv s hs.1) (fun s hs ↦ hHJB s hs.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hint_r.mono_set fun _ hs ↦ hs.1.le))
    (hint_φ T hT)]

/-- Infinite-horizon discounted HJB verification equality under transversality. -/
theorem hjb_verification_infinite_eq {lam t : ℝ} {φ φ' r : ℝ → ℝ}
    (hderiv : ∀ s ≥ t, HasDerivAt φ (φ' s) s) (hHJB : ∀ s ≥ t, φ' s + r s = lam * φ s)
    (hint_r : IntegrableOn (fun s ↦ Real.exp (-lam * s) * r s) (Set.Ici t) volume)
    (htrans : Tendsto (fun T ↦ Real.exp (-lam * T) * φ T) atTop (𝓝 0)) :
    ∫ s in Set.Ici t, Real.exp (-lam * s) * r s = Real.exp (-lam * t) * φ t := by
  have hlim_rhs : Tendsto (fun T ↦ Real.exp (-lam * t) * φ t - Real.exp (-lam * T) * φ T) atTop
      (𝓝 (Real.exp (-lam * t) * φ t)) := by
    simpa only [sub_zero] using htrans.const_sub (Real.exp (-lam * t) * φ t)
  refine tendsto_nhds_unique (tendsto_intervalIntegral_Ici hint_r) (hlim_rhs.congr' ?_)
  filter_upwards [eventually_ge_atTop t] with T hT
  linarith [hjb_verification_finite_eq hT (fun s hs ↦ hderiv s hs.1) (fun s hs ↦ hHJB s hs.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hint_r.mono_set fun _ hs ↦ hs.1.le))]

section TwoStateHJB

variable {lam t : ℝ} {m : ℝ → ℝ} {V V' r : Bool → ℝ → ℝ}

/-- Self-contained infinite-horizon two-state HJB verification inequality along a solution of the
Kolmogorov forward equation. -/
theorem twoState_hjb_verification_le {u : Bool → ℝ → ℝ}
    (hm_mem : ∀ s ≥ t, m s ∈ Set.Icc (-1 : ℝ) 1)
    (hm_deriv : ∀ s ≥ t, HasDerivAt m (twoStateMasterDrift (m s) (u true s) (u false s)) s)
    (hV_deriv : ∀ b, ∀ s ≥ t, HasDerivAt (V b) (V' b s) s)
    (hHJB : ∀ b, ∀ s ≥ t,
      r b s + u b s * twoStateFlipGrad (fun b' ↦ V b' s) b + V' b s ≤ lam * V b s)
    (hint_r : IntegrableOn
      (fun s ↦ Real.exp (-lam * s) * twoStateMean (m s) (fun b ↦ r b s)) (Set.Ici t) volume)
    (hint_V : ∀ T ≥ t, IntervalIntegrable
      (fun s ↦ Real.exp (-lam * s) * (lam * twoStateMean (m s) (fun b ↦ V b s) -
        twoStateMean (m s) (fun b ↦
          V' b s + u b s * twoStateFlipGrad (fun b' ↦ V b' s) b))) volume t T)
    (htrans : Tendsto
      (fun T ↦ Real.exp (-lam * T) * twoStateMean (m T) (fun b ↦ V b T)) atTop (𝓝 0)) :
    ∫ s in Set.Ici t, Real.exp (-lam * s) * twoStateMean (m s) (fun b ↦ r b s) ≤
      Real.exp (-lam * t) * twoStateMean (m t) (fun b ↦ V b t) := by
  refine hjb_verification_infinite_le (φ := fun s ↦ twoStateMean (m s) (fun b ↦ V b s))
    (φ' := fun s ↦ twoStateMean (m s) (fun b ↦
      V' b s + u b s * twoStateFlipGrad (fun b' ↦ V b' s) b)) ?_ ?_ hint_r hint_V htrans
  · intro s hs
    convert hasDerivAt_twoStateMean_of_master (hm_deriv s hs) (hV_deriv true s hs)
      (hV_deriv false s hs) using 1
    simp only [twoStateMean_apply, ↓reduceIte, Bool.false_eq_true]
  · intro s hs
    have hmean := twoStateMean_mono (hm_mem s hs) fun b ↦
      show V' b s + u b s * twoStateFlipGrad (fun b' ↦ V b' s) b + r b s ≤ lam * V b s by
        linarith [hHJB b s hs]
    rwa [twoStateMean_add, twoStateMean_const_mul] at hmean

/-- Self-contained infinite-horizon two-state HJB verification equality along a solution of the
Kolmogorov forward equation. -/
theorem twoState_hjb_verification_eq {u : Bool → ℝ → ℝ}
    (hm_deriv : ∀ s ≥ t, HasDerivAt m (twoStateMasterDrift (m s) (u true s) (u false s)) s)
    (hV_deriv : ∀ b, ∀ s ≥ t, HasDerivAt (V b) (V' b s) s)
    (hHJB : ∀ b, ∀ s ≥ t,
      r b s + u b s * twoStateFlipGrad (fun b' ↦ V b' s) b + V' b s = lam * V b s)
    (hint_r : IntegrableOn
      (fun s ↦ Real.exp (-lam * s) * twoStateMean (m s) (fun b ↦ r b s)) (Set.Ici t) volume)
    (htrans : Tendsto
      (fun T ↦ Real.exp (-lam * T) * twoStateMean (m T) (fun b ↦ V b T)) atTop (𝓝 0)) :
    ∫ s in Set.Ici t, Real.exp (-lam * s) * twoStateMean (m s) (fun b ↦ r b s) =
      Real.exp (-lam * t) * twoStateMean (m t) (fun b ↦ V b t) := by
  refine hjb_verification_infinite_eq (φ := fun s ↦ twoStateMean (m s) (fun b ↦ V b s))
    (φ' := fun s ↦ twoStateMean (m s) (fun b ↦
      V' b s + u b s * twoStateFlipGrad (fun b' ↦ V b' s) b)) ?_ ?_ hint_r htrans
  · intro s hs
    convert hasDerivAt_twoStateMean_of_master (hm_deriv s hs) (hV_deriv true s hs)
      (hV_deriv false s hs) using 1
    simp only [twoStateMean_apply, ↓reduceIte, Bool.false_eq_true]
  · intro s hs
    rw [← twoStateMean_add, ← twoStateMean_const_mul]; congr 1; funext b; linarith [hHJB b s hs]

end TwoStateHJB

end DiscountedTailAndHJB

section StationaryWitness

/-- Stationary value function for `r = boolSpin`, $\mu = 1$, $\lambda = 1$: $V(\mathrm{true}) = 1$
and $V(\mathrm{false}) = 2 - \sqrt{5}$. -/
noncomputable def stationarySpinValue (b : Bool) : ℝ := if b then 1 else 2 - Real.sqrt 5

/-- Definitional equality for `stationarySpinValue`. -/
theorem stationarySpinValue_def (b : Bool) :
    stationarySpinValue b = if b then 1 else 2 - Real.sqrt 5 := rfl

/-- Optimal stationary jump rate for the unit-parameter spin control problem. -/
noncomputable def stationarySpinOptRate (b : Bool) : ℝ :=
  optJumpRate 1 (twoStateFlipGrad stationarySpinValue b)

/-- Definitional equality for `stationarySpinOptRate`. -/
theorem stationarySpinOptRate_def (b : Bool) :
    stationarySpinOptRate b = optJumpRate 1 (twoStateFlipGrad stationarySpinValue b) := rfl

/-- Exact mean-spin trajectory $m^*(t) = 1 - 2 e^{-(\sqrt{5} - 1) t}$ starting at $-1$. -/
noncomputable def stationarySpinOptTrajectory (t : ℝ) : ℝ :=
  1 - 2 * Real.exp (-(Real.sqrt 5 - 1) * t)

/-- Definitional equality for `stationarySpinOptTrajectory`. -/
theorem stationarySpinOptTrajectory_def (t : ℝ) :
    stationarySpinOptTrajectory t = 1 - 2 * Real.exp (-(Real.sqrt 5 - 1) * t) := rfl

private lemma sqrt_five_bounds : (1 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 :=
  ⟨by simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) ^ 2 < 5),
   by simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) < 3 ^ 2)⟩

/-- Evaluation of `stationarySpinOptRate` at `true`. -/
theorem stationarySpinOptRate_true : stationarySpinOptRate true = 0 := by
  rw [stationarySpinOptRate_def, optJumpRate_eq_zero_of_nonpos]
  simp only [twoStateFlipGrad_apply, Bool.not_true, stationarySpinValue_def,
    Bool.false_eq_true, ↓reduceIte]; linarith [sqrt_five_bounds.1]

/-- Evaluation of `stationarySpinOptRate` at `false`. -/
theorem stationarySpinOptRate_false : stationarySpinOptRate false = Real.sqrt 5 - 1 := by
  rw [stationarySpinOptRate_def, optJumpRate_eq_mul_of_nonneg]
  · simp only [twoStateFlipGrad_apply, Bool.not_false, stationarySpinValue_def,
      Bool.false_eq_true, ↓reduceIte]; ring
  · simp only [twoStateFlipGrad_apply, Bool.not_false, stationarySpinValue_def,
      Bool.false_eq_true, ↓reduceIte]; linarith [sqrt_five_bounds.1]

/-- `stationarySpinValue` solves the stationary quadratic-cost HJB equation for `boolSpin`,
$\mu = 1$, and $\lambda = 1$. -/
theorem stationarySpinValue_hjb (b : Bool) :
    0 + boolSpin b + ((1 : ℝ) / 2) * (max (twoStateFlipGrad stationarySpinValue b) 0) ^ 2 =
      1 * stationarySpinValue b := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  cases b
  · rw [max_eq_left (by simp only [twoStateFlipGrad_apply, Bool.not_false,
      stationarySpinValue_def, Bool.false_eq_true, ↓reduceIte]; linarith [sqrt_five_bounds.1])]
    simp only [boolSpin_false, twoStateFlipGrad_apply, Bool.not_false,
      stationarySpinValue_def, Bool.false_eq_true, ↓reduceIte]; nlinarith [hsq]
  · rw [max_eq_right (by simp only [twoStateFlipGrad_apply, Bool.not_true,
      stationarySpinValue_def, Bool.false_eq_true, ↓reduceIte]; linarith [sqrt_five_bounds.1])]
    simp only [boolSpin_true, stationarySpinValue_def, ↓reduceIte]; norm_num

/-- `stationarySpinOptTrajectory` solves the Kolmogorov forward equation driven by
`stationarySpinOptRate`. -/
theorem hasDerivAt_stationarySpinOptTrajectory (t : ℝ) :
    HasDerivAt stationarySpinOptTrajectory
      (twoStateMasterDrift (stationarySpinOptTrajectory t)
        (stationarySpinOptRate true) (stationarySpinOptRate false)) t := by
  have htraj : HasDerivAt stationarySpinOptTrajectory
      (0 - 2 * (-(Real.sqrt 5 - 1) * Real.exp (-(Real.sqrt 5 - 1) * t))) t :=
    (hasDerivAt_const t (1 : ℝ)).fun_sub
      ((hasDerivAt_exp_const_mul (-(Real.sqrt 5 - 1)) t).const_mul 2)
  convert htraj using 1
  rw [stationarySpinOptTrajectory_def, twoStateMasterDrift_def,
    stationarySpinOptRate_true, stationarySpinOptRate_false]; ring

/-- Forward invariance of $[-1, 1]$ for `stationarySpinOptTrajectory`. -/
theorem stationarySpinOptTrajectory_mem_Icc (t : ℝ) (ht : 0 ≤ t) :
    stationarySpinOptTrajectory t ∈ Set.Icc (-1 : ℝ) 1 :=
  mem_Icc_of_twoStateMasterDrift (uPos := fun _ ↦ stationarySpinOptRate true)
    (uNeg := fun _ ↦ stationarySpinOptRate false) continuousOn_const continuousOn_const
    (fun _ _ ↦ by rw [stationarySpinOptRate_true])
    (fun _ _ ↦ by rw [stationarySpinOptRate_false]; linarith [sqrt_five_bounds.1])
    (by simp only [stationarySpinOptTrajectory_def, mul_zero, Real.exp_zero, Set.mem_Icc]; norm_num)
    (fun s _ ↦ hasDerivAt_stationarySpinOptTrajectory s) t ht

/-- Exact discounted infinite-horizon payoff of `stationarySpinOptRate` starting from $-1$. -/
theorem stationarySpinOptTrajectory_payoff :
    ∫ s in Set.Ici (0 : ℝ), Real.exp (-(1 : ℝ) * s) *
        twoStateMean (stationarySpinOptTrajectory s)
          (fun b ↦ boolSpin b - (stationarySpinOptRate b) ^ 2 / (2 * 1)) =
      2 - Real.sqrt 5 := by
  let rOpt : Bool → ℝ := fun b ↦ boolSpin b - (stationarySpinOptRate b) ^ 2 / (2 * 1)
  have hcont_m : Continuous stationarySpinOptTrajectory := continuous_const.sub
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hcont_r : ContinuousOn (fun s ↦ twoStateMean (stationarySpinOptTrajectory s) rOpt)
      (Set.Ici 0) := by
    simp_rw [twoStateMean_apply]
    exact ((((continuous_const.add hcont_m).div_const 2).mul continuous_const).add
      (((continuous_const.sub hcont_m).div_const 2).mul continuous_const)).continuousOn
  have hint_r : IntegrableOn (fun s ↦ Real.exp (-(1 : ℝ) * s) *
      twoStateMean (stationarySpinOptTrajectory s) rOpt) (Set.Ici 0) volume :=
    integrableOn_exp_neg_mul_of_bdd (M := max |rOpt true| |rOpt false|) zero_lt_one hcont_r
      fun s hs ↦ abs_twoStateMean_le (stationarySpinOptTrajectory_mem_Icc s hs) fun b ↦ by
        cases b <;> [exact le_max_right _ _; exact le_max_left _ _]
  have htrans : Tendsto (fun T ↦ Real.exp (-(1 : ℝ) * T) *
      twoStateMean (stationarySpinOptTrajectory T) stationarySpinValue) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_of_bdd (t := 0)
      (M := max |stationarySpinValue true| |stationarySpinValue false|) zero_lt_one fun T hT ↦
      abs_twoStateMean_le (stationarySpinOptTrajectory_mem_Icc T hT) fun b ↦ by
        cases b <;> [exact le_max_right _ _; exact le_max_left _ _]
  have heq := twoState_hjb_verification_eq (lam := 1) (t := 0)
    (m := stationarySpinOptTrajectory) (u := fun b _ ↦ stationarySpinOptRate b)
    (V := fun b _ ↦ stationarySpinValue b) (V' := fun _ _ ↦ 0) (r := fun b _ ↦ rOpt b)
    (fun s _ ↦ hasDerivAt_stationarySpinOptTrajectory s)
    (fun b s _ ↦ hasDerivAt_const s (stationarySpinValue b))
    (fun b _ _ ↦ by
      have hopt := quadJumpHamiltonian_opt one_ne_zero (twoStateFlipGrad stationarySpinValue b)
      rw [quadJumpHamiltonian_def, ← stationarySpinOptRate_def] at hopt
      dsimp only [rOpt]; linarith [stationarySpinValue_hjb b])
    hint_r htrans
  have hm0 : stationarySpinOptTrajectory 0 = -1 := by
    simp only [stationarySpinOptTrajectory_def, mul_zero, Real.exp_zero]; norm_num
  rw [hm0, mul_zero, Real.exp_zero, one_mul, twoStateMean_neg_one, stationarySpinValue_def] at heq
  simpa only [Bool.false_eq_true, ↓reduceIte] using heq

/-- Strict suboptimality of zero control starting from $m(0) = -1$ ($-1 < 2 - \sqrt{5}$). -/
theorem stationarySpin_zero_control_strictly_suboptimal :
    (∫ s in Set.Ici (0 : ℝ), Real.exp (-(1 : ℝ) * s) *
        twoStateMean (-1 : ℝ) (fun b ↦ boolSpin b - (0 : ℝ) ^ 2 / (2 * 1))) <
      ∫ s in Set.Ici (0 : ℝ), Real.exp (-(1 : ℝ) * s) *
        twoStateMean (stationarySpinOptTrajectory s)
          (fun b ↦ boolSpin b - (stationarySpinOptRate b) ^ 2 / (2 * 1)) := by
  rw [stationarySpinOptTrajectory_payoff]
  have hconst : ∀ s : ℝ, Real.exp (-(1 : ℝ) * s) *
      twoStateMean (-1 : ℝ) (fun b ↦ boolSpin b - (0 : ℝ) ^ 2 / (2 * 1)) =
      -(Real.exp (-(1 : ℝ) * s)) := fun s ↦ by rw [twoStateMean_neg_one, boolSpin_false]; ring
  simp_rw [hconst, integral_neg, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (a := -(1 : ℝ)) (by norm_num) (0 : ℝ)]
  norm_num; linarith [sqrt_five_bounds.2]

end StationaryWitness

end ProbabilityTheory
