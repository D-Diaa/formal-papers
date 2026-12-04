module

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stochastic Stability, Sample Lyapunov Exponents, and Time-Inhomogeneous Itô Generators

Foundational definitions and properties for Lyapunov stability analysis of finite-dimensional
time-inhomogeneous Itô stochastic differential equations in the `ProbabilityTheory` namespace:

* $C^{2,1}$ regularity predicate `ProbabilityTheory.IsC21On` on spatial-temporal product domains.
* Time-inhomogeneous Itô differential operator `ProbabilityTheory.timeInhomogItoGenerator`
  expressed via `gradient` and `EuclideanGeometry.euclideanHessian`, together with the quadratic
  Lyapunov identity and Frobenius norm trace identity.
* `EReal`-valued pathwise sample Lyapunov exponent `ProbabilityTheory.sampleLyapunovExponent`,
  avoiding logarithmic totalization at zero and unbounded real `limsup` defaults.
* Five standard stochastic stability notions for parameterized process families:
  `ProbabilityTheory.IsStochasticallyStable`,
  `ProbabilityTheory.IsStochasticallyAsymptoticallyStable`,
  `ProbabilityTheory.IsAlmostSurelyExponentiallyStable`,
  `ProbabilityTheory.IsAlmostSurelyGloballyExponentiallyStable`, and
  `ProbabilityTheory.IsPthMomentExponentiallyStable`.
* Canonical non-vacuity and sharpness witnesses via deterministic exponential decay and growth.

All results are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsC21On`, `ProbabilityTheory.isC21On_def`, `ProbabilityTheory.isC21On_iff`,
  `ProbabilityTheory.IsC21On.mono`, `ProbabilityTheory.isC21On_norm_sq`.
* `ProbabilityTheory.timeInhomogItoGenerator`, `ProbabilityTheory.timeInhomogItoGenerator_def`,
  `ProbabilityTheory.timeInhomogItoGenerator_apply`,
  `ProbabilityTheory.trace_mul_transpose_eq_frobenius_norm_sq`,
  `ProbabilityTheory.timeInhomogItoGenerator_norm_sq`,
  `ProbabilityTheory.timeInhomogItoGenerator_norm_sq_eq`.
* `ProbabilityTheory.sampleLyapunovExponent`, `ProbabilityTheory.sampleLyapunovExponent_def`,
  `ProbabilityTheory.sampleLyapunovExponent_zero`,
  `ProbabilityTheory.sampleLyapunovExponent_exp_smul`,
  `ProbabilityTheory.sampleLyapunovExponent_le_of_eventually_norm_le`,
  `ProbabilityTheory.tendsto_zero_of_sampleLyapunovExponent_lt_zero`.
* `ProbabilityTheory.IsStochasticallyStable`,
  `ProbabilityTheory.IsStochasticallyAsymptoticallyStable`,
  `ProbabilityTheory.IsAlmostSurelyExponentiallyStable`,
  `ProbabilityTheory.IsAlmostSurelyGloballyExponentiallyStable`,
  `ProbabilityTheory.IsPthMomentExponentiallyStable` and their `_def`/`_iff` APIs.
* `ProbabilityTheory.IsAlmostSurelyGloballyExponentiallyStable.isAlmostSurelyExponentiallyStable`,
  `ProbabilityTheory.IsStochasticallyAsymptoticallyStable.isStochasticallyStable`.
* `ProbabilityTheory.isStochasticallyStable_exp_neg_smul`,
  `ProbabilityTheory.isStochasticallyAsymptoticallyStable_exp_neg_smul`,
  `ProbabilityTheory.isAlmostSurelyGloballyExponentiallyStable_exp_neg_smul`,
  `ProbabilityTheory.isAlmostSurelyExponentiallyStable_exp_neg_smul`,
  `ProbabilityTheory.isPthMomentExponentiallyStable_exp_neg_smul`,
  `ProbabilityTheory.not_isAlmostSurelyGloballyExponentiallyStable_exp_pos_smul`,
  `ProbabilityTheory.not_isStochasticallyStable_exp_pos_smul`, and their concrete witnesses on
  `Fin 1` with `Measure.dirac ()`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

namespace ProbabilityTheory

/-! ### Space-time $C^{2,1}$ regularity -/

section C21Regularity

/-- Space-time regularity class $C^{2,1}(D \times I; \mathbb{R})$: twice continuously
differentiable in the spatial variable on $D$ for each fixed $t \in I$, and once continuously
differentiable in the time variable on $I$ for each fixed $x \in D$. -/
def IsC21On {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ V x t) D) ∧ (∀ x ∈ D, ContDiffOn ℝ 1 (fun t ↦ V x t) I)

theorem isC21On_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsC21On D I V =
      ((∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ V x t) D) ∧
        (∀ x ∈ D, ContDiffOn ℝ 1 (fun t ↦ V x t) I)) := rfl

@[simp]
theorem isC21On_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {I : Set ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsC21On D I V ↔
      (∀ t ∈ I, ContDiffOn ℝ 2 (fun x ↦ V x t) D) ∧
        (∀ x ∈ D, ContDiffOn ℝ 1 (fun t ↦ V x t) I) := Iff.rfl

/-- Restriction monotonicity for $C^{2,1}$ regularity on smaller spatial and temporal domains. -/
theorem IsC21On.mono {d : ℕ} {D D' : Set (EuclideanSpace ℝ (Fin d))} {I I' : Set ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsC21On D I V)
    (hD : D' ⊆ D) (hI : I' ⊆ I) : IsC21On D' I' V :=
  ⟨fun t ht ↦ (hV.1 t (hI ht)).mono hD, fun x hx ↦ (hV.2 x (hD hx)).mono hI⟩

/-- The time-independent quadratic Lyapunov function $(x, t) \mapsto \|x\|^2$ is $C^{2,1}$ on
$\mathbb{R}^d \times \mathbb{R}$. -/
theorem isC21On_norm_sq {d : ℕ} :
    IsC21On Set.univ Set.univ (fun (x : EuclideanSpace ℝ (Fin d)) (_ : ℝ) ↦ ‖x‖ ^ 2) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ contDiffOn_const⟩
  have hsq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) := by
    have hinner : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, x⟫_ℝ) :=
      contDiff_id.inner ℝ contDiff_id
    simpa only [real_inner_self_eq_norm_sq] using hinner
  exact hsq.contDiffOn

end C21Regularity

/-! ### Time-inhomogeneous Itô generator and quadratic Lyapunov identity -/

section ItoGenerator

/-- The time-inhomogeneous Itô differential generator associated with drift $b$ and diffusion
matrix $\sigma$:
$$(\mathcal{L} V)(x, t) = \partial_t V(x, t) + \langle b(x, t), \nabla_x V(x, t) \rangle
  + \tfrac{1}{2}\,\mathrm{tr}\!\left(\sigma(x, t)\sigma(x, t)^{\mathsf{T}}
    \nabla_x^2 V(x, t)\right).$$ -/
noncomputable def timeInhomogItoGenerator {d m : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ V x s) t + ⟪b x t, gradient (fun y ↦ V y t) x⟫_ℝ +
    (1 / 2 : ℝ) *
      Matrix.trace (σ x t * (σ x t)ᵀ * EuclideanGeometry.euclideanHessian (fun y ↦ V y t) x)

theorem timeInhomogItoGenerator_def {d m : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    timeInhomogItoGenerator b σ V =
      fun x t ↦
        deriv (fun s ↦ V x s) t + ⟪b x t, gradient (fun y ↦ V y t) x⟫_ℝ +
          (1 / 2 : ℝ) *
            Matrix.trace
              (σ x t * (σ x t)ᵀ * EuclideanGeometry.euclideanHessian (fun y ↦ V y t) x) := rfl

@[simp]
theorem timeInhomogItoGenerator_apply {d m : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    timeInhomogItoGenerator b σ V x t =
      deriv (fun s ↦ V x s) t + ⟪b x t, gradient (fun y ↦ V y t) x⟫_ℝ +
        (1 / 2 : ℝ) *
          Matrix.trace
            (σ x t * (σ x t)ᵀ * EuclideanGeometry.euclideanHessian (fun y ↦ V y t) x) := rfl

private lemma gradient_norm_sq_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  simpa using TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) x

private lemma euclideanHessian_norm_sq_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanGeometry.euclideanHessian (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x =
      (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  rw [EuclideanGeometry.euclideanHessian_apply]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (2 : ℝ) • EuclideanSpace.proj i
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
      gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) y i) = L := by
    ext y
    rw [gradient_norm_sq_eq]
    simp [L, EuclideanSpace.proj]
  rw [hfun, L.fderiv]
  simp only [L, smul_apply, EuclideanSpace.proj, ← EuclideanGeometry.stdBasisVec_def,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij]

/-- Trace identity relating $\mathrm{tr}(A A^{\mathsf{T}})$ to the squared Frobenius norm
$\|A\|_F^2$ for a real finite matrix $A$. -/
theorem trace_mul_transpose_eq_frobenius_norm_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) :
    Matrix.trace (A * Aᵀ) = ‖A‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : ι, ∑ j : κ, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hsq : ((∑ i : ι, ∑ j : κ, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 =
      ∑ i : ι, ∑ j : κ, ‖A i j‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    norm_num
  rw [hsq, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs, sq]

/-- Action of the time-inhomogeneous Itô generator on the quadratic Lyapunov function
$V(x, t) = \|x\|^2$, expressed with the diffusion trace. -/
theorem timeInhomogItoGenerator_norm_sq {d m : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    timeInhomogItoGenerator b σ (fun y _ ↦ ‖y‖ ^ 2) x t =
      2 * ⟪b x t, x⟫_ℝ + Matrix.trace (σ x t * (σ x t)ᵀ) := by
  rw [timeInhomogItoGenerator_apply, deriv_const, zero_add, gradient_norm_sq_eq,
    real_inner_smul_right, euclideanHessian_norm_sq_eq, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- Action of the time-inhomogeneous Itô generator on $V(x, t) = \|x\|^2$, expressed with the
squared Frobenius norm $\|\sigma(x, t)\|_F^2$. -/
theorem timeInhomogItoGenerator_norm_sq_eq {d m : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    timeInhomogItoGenerator b σ (fun y _ ↦ ‖y‖ ^ 2) x t =
      2 * ⟪b x t, x⟫_ℝ + ‖σ x t‖ ^ 2 := by
  rw [timeInhomogItoGenerator_norm_sq, trace_mul_transpose_eq_frobenius_norm_sq]

end ItoGenerator

/-! ### Sample Lyapunov exponent -/

section SampleLyapunovExponent

/-- The pathwise upper Lyapunov exponent
$$\limsup_{t \to \infty} \frac{1}{t} \log \|X(t, \omega)\| \in [-\infty, +\infty]$$
of an $\mathbb{R}^d$-valued stochastic process $X$, taking the value $\bot = -\infty$ at times
where $X(t, \omega) = 0$. -/
noncomputable def sampleLyapunovExponent {Ω : Type*} {d : ℕ}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : EReal :=
  Filter.limsup
    (fun t : ℝ ↦
      if X t.toNNReal ω = 0 then (⊥ : EReal)
      else ((t⁻¹ * Real.log ‖X t.toNNReal ω‖ : ℝ) : EReal))
    Filter.atTop

theorem sampleLyapunovExponent_def {Ω : Type*} {d : ℕ}
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sampleLyapunovExponent X ω =
      Filter.limsup
        (fun t : ℝ ↦
          if X t.toNNReal ω = 0 then (⊥ : EReal)
          else ((t⁻¹ * Real.log ‖X t.toNNReal ω‖ : ℝ) : EReal))
        Filter.atTop := rfl

/-- The identically zero process has sample Lyapunov exponent $-\infty$ on every sample path. -/
theorem sampleLyapunovExponent_zero {Ω : Type*} {d : ℕ} (ω : Ω) :
    sampleLyapunovExponent
      (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : EuclideanSpace ℝ (Fin d))) ω = ⊥ := by
  rw [sampleLyapunovExponent_def]
  simp only [↓reduceIte, Filter.limsup_const]

private lemma tendsto_add_inv_mul_const (lam c : ℝ) :
    Tendsto (fun t : ℝ ↦ ((lam + t⁻¹ * c : ℝ) : EReal)) atTop (𝓝 (lam : EReal)) := by
  have hreal : Tendsto (fun t : ℝ ↦ lam + t⁻¹ * c) atTop (𝓝 (lam + 0 * c)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul_const c)
  rw [zero_mul, add_zero] at hreal
  exact EReal.tendsto_coe.mpr hreal

/-- An exponentially scaled nonzero trajectory $t \mapsto e^{\lambda t} x_0$ has sample Lyapunov
exponent exactly $\lambda$. -/
theorem sampleLyapunovExponent_exp_smul {Ω : Type*} {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ≠ 0) (lam : ℝ) (ω : Ω) :
    sampleLyapunovExponent
      (fun (t : ℝ≥0) (_ : Ω) ↦ Real.exp (lam * (t : ℝ)) • x₀) ω = (lam : EReal) := by
  rw [sampleLyapunovExponent_def]
  have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hev :
      (fun t : ℝ ↦
        if Real.exp (lam * (t.toNNReal : ℝ)) • x₀ = 0 then (⊥ : EReal)
        else ((t⁻¹ * Real.log ‖Real.exp (lam * (t.toNNReal : ℝ)) • x₀‖ : ℝ) : EReal)) =ᶠ[atTop]
      (fun t : ℝ ↦ ((lam + t⁻¹ * Real.log ‖x₀‖ : ℝ) : EReal)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hnn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
    have hne : Real.exp (lam * (t.toNNReal : ℝ)) • x₀ ≠ 0 :=
      smul_ne_zero (Real.exp_ne_zero _) hx₀
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hnn, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_ne_zero _) hnorm_pos.ne', Real.log_exp]
    congr 1
    field_simp [ht.ne']
  rw [Filter.limsup_congr hev]
  exact (tendsto_add_inv_mul_const lam (Real.log ‖x₀‖)).limsup_eq

/-- Upper bound on the sample Lyapunov exponent from an eventual exponential norm bound
$\|X(t, \omega)\| \le C e^{\lambda t}$ with $C > 0$. -/
theorem sampleLyapunovExponent_le_of_eventually_norm_le {Ω : Type*} {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω} {C lam : ℝ} (hC : 0 < C)
    (hbound : ∀ᶠ t : ℝ in atTop, ‖X t.toNNReal ω‖ ≤ C * Real.exp (lam * t)) :
    sampleLyapunovExponent X ω ≤ (lam : EReal) := by
  rw [sampleLyapunovExponent_def]
  have hle :
      (fun t : ℝ ↦
        if X t.toNNReal ω = 0 then (⊥ : EReal)
        else ((t⁻¹ * Real.log ‖X t.toNNReal ω‖ : ℝ) : EReal)) ≤ᶠ[atTop]
      (fun t : ℝ ↦ ((lam + t⁻¹ * Real.log C : ℝ) : EReal)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hbound] with t ht hbt
    split_ifs with h0
    · exact bot_le
    · rw [EReal.coe_le_coe_iff]
      have hpos : 0 < ‖X t.toNNReal ω‖ := norm_pos_iff.mpr h0
      have hlog : Real.log ‖X t.toNNReal ω‖ ≤ Real.log C + lam * t := by
        calc
          Real.log ‖X t.toNNReal ω‖
              ≤ Real.log (C * Real.exp (lam * t)) := Real.log_le_log hpos hbt
          _ = Real.log C + Real.log (Real.exp (lam * t)) :=
              Real.log_mul hC.ne' (Real.exp_ne_zero _)
          _ = Real.log C + lam * t := by rw [Real.log_exp]
      have hmul : t⁻¹ * Real.log ‖X t.toNNReal ω‖ ≤ t⁻¹ * (Real.log C + lam * t) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ht.le)
      have hsimp : t⁻¹ * (Real.log C + lam * t) = lam + t⁻¹ * Real.log C := by
        field_simp [ht.ne']
        ring
      linarith
  calc
    Filter.limsup
        (fun t : ℝ ↦
          if X t.toNNReal ω = 0 then (⊥ : EReal)
          else ((t⁻¹ * Real.log ‖X t.toNNReal ω‖ : ℝ) : EReal))
        atTop
        ≤ Filter.limsup (fun t : ℝ ↦ ((lam + t⁻¹ * Real.log C : ℝ) : EReal)) atTop :=
          Filter.limsup_le_limsup hle
    _ = (lam : EReal) := (tendsto_add_inv_mul_const lam (Real.log C)).limsup_eq

/-- A strictly negative sample Lyapunov exponent implies convergence of the trajectory to $0$ as
$t \to \infty$. -/
theorem tendsto_zero_of_sampleLyapunovExponent_lt_zero {Ω : Type*} {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (hneg : sampleLyapunovExponent X ω < 0) :
    Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 0) := by
  obtain ⟨c, hc_gt, hc_lt⟩ := EReal.exists_between_coe_real hneg
  have hc_neg : c < 0 := EReal.coe_lt_coe_iff.mp hc_lt
  rw [sampleLyapunovExponent_def] at hc_gt
  have hev : ∀ᶠ t : ℝ in atTop,
      (if X t.toNNReal ω = 0 then (⊥ : EReal)
        else ((t⁻¹ * Real.log ‖X t.toNNReal ω‖ : ℝ) : EReal)) < (c : EReal) :=
    Filter.eventually_lt_of_limsup_lt hc_gt
  have hnorm_ev : ∀ᶠ t : ℝ≥0 in atTop, ‖X t ω‖ ≤ Real.exp (c * (t : ℝ)) := by
    have hev_real : ∀ᶠ t : ℝ in atTop, ‖X t.toNNReal ω‖ ≤ Real.exp (c * t) := by
      filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with t hlt ht
      by_cases h0 : X t.toNNReal ω = 0
      · rw [h0, norm_zero]
        exact (Real.exp_pos _).le
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, EReal.coe_lt_coe_iff] at hlt
        have hlog : Real.log ‖X t.toNNReal ω‖ < c * t := by
          have := mul_lt_mul_of_pos_left hlt ht
          rw [mul_inv_cancel_left₀ ht.ne', mul_comm] at this
          exact this
        have hexp := (Real.exp_lt_exp.mpr hlog).le
        rwa [Real.exp_log (norm_pos_iff.mpr h0)] at hexp
    have hcomp := (NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually hev_real
    filter_upwards [hcomp] with t ht
    simpa [Real.toNNReal_coe] using ht
  have hexp_zero : Tendsto (fun t : ℝ≥0 ↦ Real.exp (c * (t : ℝ))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ≥0 ↦ c * (t : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hc_neg (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    exact Real.tendsto_exp_atBot.comp hmul
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_ev hexp_zero)

end SampleLyapunovExponent

/-! ### Stochastic stability predicates -/

section StabilityPredicates

/-- Stability in probability (stochastic stability): for every $\varepsilon \in (0, 1)$ and
$r > 0$, there exists $\delta > 0$ such that $\|x_0\| < \delta$ implies
$P(\forall t \ge 0,\; \|X^{x_0}(t)\| < r) \ge 1 - \varepsilon$. -/
def IsStochasticallyStable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧
    ∀ x₀ : EuclideanSpace ℝ (Fin d),
      ‖x₀‖ < δ → ENNReal.ofReal (1 - ε) ≤ P {ω | ∀ t : ℝ≥0, ‖X x₀ t ω‖ < r}

theorem isStochasticallyStable_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsStochasticallyStable P X =
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin d),
          ‖x₀‖ < δ → ENNReal.ofReal (1 - ε) ≤ P {ω | ∀ t : ℝ≥0, ‖X x₀ t ω‖ < r}) := rfl

@[simp]
theorem isStochasticallyStable_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsStochasticallyStable P X ↔
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin d),
          ‖x₀‖ < δ → ENNReal.ofReal (1 - ε) ≤ P {ω | ∀ t : ℝ≥0, ‖X x₀ t ω‖ < r} := Iff.rfl

/-- Stochastic asymptotic stability: stability in probability together with local attraction in
probability to $0$ as $t \to \infty$. -/
def IsStochasticallyAsymptoticallyStable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsStochasticallyStable P X ∧
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x₀ : EuclideanSpace ℝ (Fin d),
      ‖x₀‖ < δ₀ →
        ENNReal.ofReal (1 - ε) ≤ P {ω | Tendsto (fun t : ℝ≥0 ↦ X x₀ t ω) atTop (𝓝 0)}

theorem isStochasticallyAsymptoticallyStable_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsStochasticallyAsymptoticallyStable P X =
      (IsStochasticallyStable P X ∧
        ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x₀ : EuclideanSpace ℝ (Fin d),
          ‖x₀‖ < δ₀ →
            ENNReal.ofReal (1 - ε) ≤ P {ω | Tendsto (fun t : ℝ≥0 ↦ X x₀ t ω) atTop (𝓝 0)}) := rfl

@[simp]
theorem isStochasticallyAsymptoticallyStable_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsStochasticallyAsymptoticallyStable P X ↔
      IsStochasticallyStable P X ∧
        ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x₀ : EuclideanSpace ℝ (Fin d),
          ‖x₀‖ < δ₀ →
            ENNReal.ofReal (1 - ε) ≤ P {ω | Tendsto (fun t : ℝ≥0 ↦ X x₀ t ω) atTop (𝓝 0)} :=
  Iff.rfl

/-- Local almost sure exponential stability: there exists $\delta_1 > 0$ such that every initial
state with $\|x_0\| < \delta_1$ has strictly negative sample Lyapunov exponent almost surely. -/
def IsAlmostSurelyExponentiallyStable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ x₀ : EuclideanSpace ℝ (Fin d),
    ‖x₀‖ < δ₁ → ∀ᵐ ω ∂P, sampleLyapunovExponent (X x₀) ω < 0

theorem isAlmostSurelyExponentiallyStable_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsAlmostSurelyExponentiallyStable P X =
      (∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ x₀ : EuclideanSpace ℝ (Fin d),
        ‖x₀‖ < δ₁ → ∀ᵐ ω ∂P, sampleLyapunovExponent (X x₀) ω < 0) := rfl

@[simp]
theorem isAlmostSurelyExponentiallyStable_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsAlmostSurelyExponentiallyStable P X ↔
      ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ x₀ : EuclideanSpace ℝ (Fin d),
        ‖x₀‖ < δ₁ → ∀ᵐ ω ∂P, sampleLyapunovExponent (X x₀) ω < 0 := Iff.rfl

/-- Global almost sure exponential stability: every initial state $x_0 \in \mathbb{R}^d$ has
strictly negative sample Lyapunov exponent almost surely. -/
def IsAlmostSurelyGloballyExponentiallyStable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, sampleLyapunovExponent (X x₀) ω < 0

theorem isAlmostSurelyGloballyExponentiallyStable_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsAlmostSurelyGloballyExponentiallyStable P X =
      (∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, sampleLyapunovExponent (X x₀) ω < 0) := rfl

@[simp]
theorem isAlmostSurelyGloballyExponentiallyStable_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsAlmostSurelyGloballyExponentiallyStable P X ↔
      ∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, sampleLyapunovExponent (X x₀) ω < 0 := Iff.rfl

/-- $p$-th moment exponential stability: $p > 0$ and there exist $C > 0$ and $\lambda > 0$ such
that for all $x_0 \in \mathbb{R}^d$ and $t \ge 0$, the $p$-th moment $\|X^{x_0}(t)\|^p$ is
$P$-integrable and satisfies $\mathbb{E}[\|X^{x_0}(t)\|^p] \le C \|x_0\|^p e^{-\lambda t}$. -/
def IsPthMomentExponentiallyStable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (p : ℝ) : Prop :=
  0 < p ∧ ∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ, 0 < lam ∧ ∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ t : ℝ≥0,
    Integrable (fun ω ↦ ‖X x₀ t ω‖ ^ p) P ∧
      ∫ ω, ‖X x₀ t ω‖ ^ p ∂P ≤ C * ‖x₀‖ ^ p * Real.exp (-lam * (t : ℝ))

theorem isPthMomentExponentiallyStable_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (p : ℝ) :
    IsPthMomentExponentiallyStable P X p =
      (0 < p ∧ ∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ, 0 < lam ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ t : ℝ≥0,
          Integrable (fun ω ↦ ‖X x₀ t ω‖ ^ p) P ∧
            ∫ ω, ‖X x₀ t ω‖ ^ p ∂P ≤ C * ‖x₀‖ ^ p * Real.exp (-lam * (t : ℝ))) := rfl

@[simp]
theorem isPthMomentExponentiallyStable_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {p : ℝ} :
    IsPthMomentExponentiallyStable P X p ↔
      0 < p ∧ ∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ, 0 < lam ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ t : ℝ≥0,
          Integrable (fun ω ↦ ‖X x₀ t ω‖ ^ p) P ∧
            ∫ ω, ‖X x₀ t ω‖ ^ p ∂P ≤ C * ‖x₀‖ ^ p * Real.exp (-lam * (t : ℝ)) := Iff.rfl

/-- Global almost sure exponential stability implies local almost sure exponential stability. -/
theorem IsAlmostSurelyGloballyExponentiallyStable.isAlmostSurelyExponentiallyStable
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsAlmostSurelyGloballyExponentiallyStable P X) :
    IsAlmostSurelyExponentiallyStable P X :=
  ⟨1, one_pos, fun x₀ _ ↦ h x₀⟩

/-- Stochastic asymptotic stability implies stability in probability. -/
theorem IsStochasticallyAsymptoticallyStable.isStochasticallyStable
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsStochasticallyAsymptoticallyStable P X) :
    IsStochasticallyStable P X :=
  h.1

end StabilityPredicates

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma ofReal_one_sub_le_prob_univ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (1 - ε) ≤ P Set.univ := by
  rw [measure_univ, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [hε.1])

/-- Deterministic exponential decay $X^{x_0}(t) = e^{-\lambda t} x_0$ ($\lambda > 0$) is
stochastically stable on every probability space. -/
theorem isStochasticallyStable_exp_neg_smul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    IsStochasticallyStable P
      (fun (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (_ : Ω) ↦
        Real.exp (-lam * (t : ℝ)) • x₀) := by
  intro ε hε r hr
  refine ⟨r, hr, fun x₀ hx₀ ↦ ?_⟩
  have huniv : {ω : Ω | ∀ t : ℝ≥0, ‖Real.exp (-lam * (t : ℝ)) • x₀‖ < r} = Set.univ := by
    ext ω
    simp only [Set.mem_univ, iff_true]
    intro t
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : Real.exp (-lam * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) t.2)
    calc
      Real.exp (-lam * (t : ℝ)) * ‖x₀‖ ≤ 1 * ‖x₀‖ :=
        mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ < r := by simpa using hx₀
  rw [huniv]
  exact ofReal_one_sub_le_prob_univ P hε

/-- Deterministic exponential decay $X^{x_0}(t) = e^{-\lambda t} x_0$ ($\lambda > 0$) is
stochastically asymptotically stable on every probability space. -/
theorem isStochasticallyAsymptoticallyStable_exp_neg_smul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    IsStochasticallyAsymptoticallyStable P
      (fun (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (_ : Ω) ↦
        Real.exp (-lam * (t : ℝ)) • x₀) := by
  refine ⟨isStochasticallyStable_exp_neg_smul P hlam, fun ε hε ↦ ⟨1, one_pos, fun x₀ _ ↦ ?_⟩⟩
  have htend :
      Tendsto (fun t : ℝ≥0 ↦ Real.exp (-lam * (t : ℝ)) • x₀) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ≥0 ↦ -lam * (t : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
        (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    have hexp : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-lam * (t : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa using hexp.smul_const x₀
  have huniv :
      {ω : Ω | Tendsto (fun t : ℝ≥0 ↦ Real.exp (-lam * (t : ℝ)) • x₀) atTop (𝓝 0)} = Set.univ := by
    ext ω
    simp only [Set.mem_univ, iff_true]
    exact htend
  rw [huniv]
  exact ofReal_one_sub_le_prob_univ P hε

/-- Deterministic exponential decay $X^{x_0}(t) = e^{-\lambda t} x_0$ ($\lambda > 0$) is almost
surely globally exponentially stable on every probability space. -/
theorem isAlmostSurelyGloballyExponentiallyStable_exp_neg_smul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    IsAlmostSurelyGloballyExponentiallyStable P
      (fun (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (_ : Ω) ↦
        Real.exp (-lam * (t : ℝ)) • x₀) := by
  intro x₀
  refine Eventually.of_forall fun ω ↦ ?_
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    simp only [smul_zero]
    rw [sampleLyapunovExponent_zero]
    exact EReal.bot_lt_coe 0
  · rw [sampleLyapunovExponent_exp_smul hx₀ (-lam) ω]
    exact EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr hlam)

/-- Deterministic exponential decay $X^{x_0}(t) = e^{-\lambda t} x_0$ ($\lambda > 0$) is almost
surely exponentially stable on every probability space. -/
theorem isAlmostSurelyExponentiallyStable_exp_neg_smul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    IsAlmostSurelyExponentiallyStable P
      (fun (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (_ : Ω) ↦
        Real.exp (-lam * (t : ℝ)) • x₀) :=
  (isAlmostSurelyGloballyExponentiallyStable_exp_neg_smul P hlam).isAlmostSurelyExponentiallyStable

/-- Deterministic exponential decay $X^{x_0}(t) = e^{-\lambda t} x_0$ ($\lambda > 0$) is $p$-th
moment exponentially stable for every $p > 0$ on every probability space. -/
theorem isPthMomentExponentiallyStable_exp_neg_smul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) :
    IsPthMomentExponentiallyStable P
      (fun (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (_ : Ω) ↦
        Real.exp (-lam * (t : ℝ)) • x₀) p := by
  refine ⟨hp, 1, one_pos, p * lam, mul_pos hp hlam, fun x₀ t ↦ ⟨integrable_const _, ?_⟩⟩
  rw [MeasureTheory.integral_const, probReal_univ, one_smul, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul]
  have harg : -lam * (t : ℝ) * p = -(p * lam) * (t : ℝ) := by ring
  rw [harg, one_mul, mul_comm]

/-- Deterministic exponential growth $X^{x_0}(t) = e^{\lambda t} x_0$ ($\lambda > 0$) in positive
dimension $d \ge 1$ is not almost surely globally exponentially stable on any probability space. -/
theorem not_isAlmostSurelyGloballyExponentiallyStable_exp_pos_smul {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} [NeZero d]
    {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsAlmostSurelyGloballyExponentiallyStable P
      (fun (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (_ : Ω) ↦
        Real.exp (lam * (t : ℝ)) • x₀) := by
  intro hstab
  let u : EuclideanSpace ℝ (Fin d) := EuclideanGeometry.stdBasisVec 0
  have hu : u ≠ 0 := by
    intro h0
    have h1 := EuclideanGeometry.norm_stdBasisVec (0 : Fin d)
    rw [show EuclideanGeometry.stdBasisVec (0 : Fin d) = u from rfl, h0, norm_zero] at h1
    norm_num at h1
  have hlt : ∀ᵐ ω ∂P, sampleLyapunovExponent
      (fun (t : ℝ≥0) (_ : Ω) ↦ Real.exp (lam * (t : ℝ)) • u) ω < 0 := hstab u
  have hfalse : ∀ᵐ (_ : Ω) ∂P, False := by
    filter_upwards [hlt] with ω hω
    rw [sampleLyapunovExponent_exp_smul hu lam ω, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hω
    linarith
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at hfalse
  exact one_ne_zero hfalse

/-- Deterministic exponential growth $X^{x_0}(t) = e^{\lambda t} x_0$ ($\lambda > 0$) in positive
dimension $d \ge 1$ is not stochastically stable on any measure space. -/
theorem not_isStochasticallyStable_exp_pos_smul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} [NeZero d] {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsStochasticallyStable P
      (fun (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (_ : Ω) ↦
        Real.exp (lam * (t : ℝ)) • x₀) := by
  intro hstab
  obtain ⟨δ, hδ, hball⟩ :=
    hstab (1 / 2) ⟨by norm_num, by norm_num⟩ 1 one_pos
  let u : EuclideanSpace ℝ (Fin d) := EuclideanGeometry.stdBasisVec 0
  have hu_norm : ‖u‖ = 1 := EuclideanGeometry.norm_stdBasisVec (0 : Fin d)
  let x₀ : EuclideanSpace ℝ (Fin d) := (δ / 2) • u
  have hx₀_norm : ‖x₀‖ = δ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
  have hx₀_lt : ‖x₀‖ < δ := by linarith
  have hprob := hball x₀ hx₀_lt
  have hempty :
      {ω : Ω | ∀ t : ℝ≥0, ‖Real.exp (lam * (t : ℝ)) • x₀‖ < 1} = ∅ := by
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_forall, not_lt]
    let t₀ : ℝ≥0 := ⟨max 0 (Real.log (2 / δ) / lam), le_max_left _ _⟩
    refine ⟨t₀, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hx₀_norm]
    have hlog_le : Real.log (2 / δ) ≤ lam * (t₀ : ℝ) := by
      have hmax : Real.log (2 / δ) / lam ≤ (t₀ : ℝ) := le_max_right _ _
      have := mul_le_mul_of_nonneg_left hmax hlam.le
      rwa [mul_div_cancel₀ _ hlam.ne'] at this
    have hexp_ge : 2 / δ ≤ Real.exp (lam * (t₀ : ℝ)) := by
      have h1 := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (by positivity)] at h1
    have hprod : (2 / δ) * (δ / 2) ≤ Real.exp (lam * (t₀ : ℝ)) * (δ / 2) :=
      mul_le_mul_of_nonneg_right hexp_ge (by positivity)
    have hcancel : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
    linarith
  rw [hempty, measure_empty] at hprob
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - 1 / 2) :=
    ENNReal.ofReal_pos.mpr (by norm_num)
  exact not_lt_of_ge hprob hpos

/-- Deterministic exponential growth $X^{x_0}(t) = e^{\lambda t} x_0$ ($\lambda > 0$) in positive
dimension $d \ge 1$ is not $p$-th moment exponentially stable on any probability space. -/
theorem not_isPthMomentExponentiallyStable_exp_pos_smul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} [NeZero d] {lam p : ℝ} (hlam : 0 < lam) :
    ¬ IsPthMomentExponentiallyStable P
      (fun (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (_ : Ω) ↦
        Real.exp (lam * (t : ℝ)) • x₀) p := by
  rintro ⟨hp, C, hC, mu, hmu, hbound⟩
  let u : EuclideanSpace ℝ (Fin d) := EuclideanGeometry.stdBasisVec 0
  have hu_norm : ‖u‖ = 1 := EuclideanGeometry.norm_stdBasisVec (0 : Fin d)
  let t₀ : ℝ≥0 := ⟨max 0 ((Real.log C + 1) / (p * lam)), le_max_left _ _⟩
  have hle := (hbound u t₀).2
  rw [MeasureTheory.integral_const, probReal_univ, one_smul, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, hu_norm, mul_one,
    Real.one_rpow, mul_one, ← Real.exp_mul] at hle
  have hplam : 0 < p * lam := mul_pos hp hlam
  have harg : Real.log C + 1 ≤ lam * (t₀ : ℝ) * p := by
    have hmax : (Real.log C + 1) / (p * lam) ≤ (t₀ : ℝ) := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hmax hplam.le
    rw [mul_div_cancel₀ _ hplam.ne'] at hmul
    linarith
  have hexp_ge : C * Real.exp 1 ≤ Real.exp (lam * (t₀ : ℝ) * p) := by
    calc
      C * Real.exp 1 = Real.exp (Real.log C + 1) := by
        rw [Real.exp_add, Real.exp_log hC]
      _ ≤ Real.exp (lam * (t₀ : ℝ) * p) := Real.exp_le_exp.mpr harg
  have hexp_le : Real.exp (-mu * (t₀ : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmu.le) t₀.2)
  have hC_ge : C * Real.exp 1 ≤ C := by
    calc
      C * Real.exp 1 ≤ Real.exp (lam * (t₀ : ℝ) * p) := hexp_ge
      _ ≤ C * Real.exp (-mu * (t₀ : ℝ)) := hle
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hexp_le hC.le
      _ = C := mul_one C
  have h1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  nlinarith

/-- Concrete non-vacuity witness: on `Fin 1` with the Dirac probability measure on `Unit`, the
decaying process $X^{x_0}(t) = e^{-t} x_0$ satisfies all five stochastic stability predicates
(with $p = 2$ for moment stability). -/
theorem exp_neg_smul_dirac_stability_witness :
    let P : Measure Unit := Measure.dirac ()
    let X : EuclideanSpace ℝ (Fin 1) → ℝ≥0 → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun x₀ t _ ↦ Real.exp (-(t : ℝ)) • x₀
    IsStochasticallyStable P X ∧
      IsStochasticallyAsymptoticallyStable P X ∧
      IsAlmostSurelyExponentiallyStable P X ∧
      IsAlmostSurelyGloballyExponentiallyStable P X ∧
      IsPthMomentExponentiallyStable P X 2 := by
  have hfun :
      (fun (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) (_ : Unit) ↦
        Real.exp (-(t : ℝ)) • x₀) =
      (fun (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) (_ : Unit) ↦
        Real.exp (-(1 : ℝ) * (t : ℝ)) • x₀) := by
    ext x₀ t _ i
    simp
  dsimp only
  rw [hfun]
  exact ⟨isStochasticallyStable_exp_neg_smul (Measure.dirac ()) one_pos,
    isStochasticallyAsymptoticallyStable_exp_neg_smul (Measure.dirac ()) one_pos,
    isAlmostSurelyExponentiallyStable_exp_neg_smul (Measure.dirac ()) one_pos,
    isAlmostSurelyGloballyExponentiallyStable_exp_neg_smul (Measure.dirac ()) one_pos,
    isPthMomentExponentiallyStable_exp_neg_smul (Measure.dirac ()) one_pos (by norm_num)⟩

/-- Concrete sharpness witness: on `Fin 1` with the Dirac probability measure on `Unit`, the
growing process $X^{x_0}(t) = e^{t} x_0$ is not almost surely globally exponentially stable,
not stochastically stable, and not $2$-nd moment exponentially stable. -/
theorem exp_pos_smul_dirac_instability_witness :
    let P : Measure Unit := Measure.dirac ()
    let X : EuclideanSpace ℝ (Fin 1) → ℝ≥0 → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun x₀ t _ ↦ Real.exp (t : ℝ) • x₀
    ¬ IsAlmostSurelyGloballyExponentiallyStable P X ∧ ¬ IsStochasticallyStable P X ∧
      ¬ IsPthMomentExponentiallyStable P X 2 := by
  have hfun :
      (fun (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) (_ : Unit) ↦
        Real.exp (t : ℝ) • x₀) =
      (fun (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) (_ : Unit) ↦
        Real.exp ((1 : ℝ) * (t : ℝ)) • x₀) := by
    ext x₀ t _ i
    simp
  dsimp only
  rw [hfun]
  exact ⟨not_isAlmostSurelyGloballyExponentiallyStable_exp_pos_smul (Measure.dirac ()) one_pos,
    not_isStochasticallyStable_exp_pos_smul (Measure.dirac ()) one_pos,
    not_isPthMomentExponentiallyStable_exp_pos_smul (Measure.dirac ()) one_pos⟩

end Witnesses

end ProbabilityTheory
