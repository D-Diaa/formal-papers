module

public import PaperLib.Probability.StochasticDifferentialEquation.MultidimLipschitz
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import TauCeti.Analysis.ODE.Gronwall

/-!
# Time-Dependent Lipschitz Itô SDEs: Spatial $C^2$ Regularity, Uniqueness, and Perturbations

Strong $L^2$ uniqueness and quantitative stability for time-inhomogeneous multivariate Itô
stochastic differential equations driven by continuous filtered pre-Brownian motions
$W = (W^{(1)}, \dots, W^{(d)})$ on a raw filtered probability space
$(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, P)$:
$$dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dW_t, \qquad X_0 = \xi_0,$$
where $b : \mathbb{R} \times \mathbb{R}^m \to \mathbb{R}^m$ and
$\sigma : \mathbb{R} \times \mathbb{R}^m \to \mathbb{R}^{m \times d}$ satisfy local-in-time
spatial Lipschitz bounds (measured in the Frobenius norm on $\mathbb{R}^{m \times d}$).

## Main declarations

- Time-dependent SDE carrier, projections, and bridges:
  `ProbabilityTheory.IsTimeDependentItoSDESolution` (`_def`, `_iff`),
  `ProbabilityTheory.IsTimeDependentItoSDESolution.isVectorMultiItoProcess`,
  `stronglyMeasurable_init`, `memLp_init`, `isStronglyPredictable`, `ae_continuous`, `memLp`,
  `zero_ae_eq`, `brownianIntegrable_drift`, `brownianIntegrable_diff`,
  `isVectorMultiItoProcess_sub_init`, `of_isMultidimItoSDESolution`, `of_isLinearItoSDESolution`.
- Bounded spatial $C^2$ regularity: `ProbabilityTheory.IsBoundedSpatialC2On` (`_def`, `_iff`),
  `contDiff`, `norm_fderiv_le`, `norm_fderiv_fderiv_le`, `lipschitz_spatial`,
  `lipschitz_fderiv_spatial`, `norm_le_of_zero`.
- Synchronous coupling, pathwise uniqueness, and perturbation Grönwall bounds:
  `ProbabilityTheory.IsTimeDependentItoSDESolution.integral_norm_sq_sub_le_exp_on`,
  `ae_eq_on_Icc_of_ae_eq_init`, `indist_of_ae_eq_init`, `perturbation_integral_norm_sq_le_on`,
  `perturbation_integral_sq_sSup_norm_le_on`.
- Positive and sharpness witnesses:
  `ProbabilityTheory.exists_timeDependentItoSDESolution_perturbation_fin_two`,
  `ProbabilityTheory.exists_timeDependentItoSDESolution_peano_nonuniqueness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Time-Dependent Multivariate Itô SDE Carrier, Projections, and Bridges -/

section TimeDependentSDECarrier

variable {Ω : Type*} {m d : ℕ} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P}
  {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {σ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X₀ : Ω → EuclideanSpace ℝ (Fin m)}

/-- `IsTimeDependentItoSDESolution ℱ W P hW b σ X X₀` states that
`X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)` is a strong $L^2$ solution of the time-inhomogeneous
Itô stochastic differential equation
$$dX_t = b(t, X_t)\,dt + \sigma(t, X_t)\,dW_t, \qquad X_0 = X_0,$$
interpreted columnwise as an `IsVectorMultiItoProcess`. -/
@[expose] def IsTimeDependentItoSDESolution (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (X₀ : Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW X X₀ (fun s ω ↦ b (s : ℝ) (X s ω))
    (fun j s ω ↦ matrixColVec (σ (s : ℝ) (X s ω)) j)

/-- Definitional unfolding of `ProbabilityTheory.IsTimeDependentItoSDESolution`. -/
theorem isTimeDependentItoSDESolution_def (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (X₀ : Ω → EuclideanSpace ℝ (Fin m)) :
    IsTimeDependentItoSDESolution ℱ W P hW b σ X X₀ =
      IsVectorMultiItoProcess ℱ W P hW X X₀ (fun s ω ↦ b (s : ℝ) (X s ω))
        (fun j s ω ↦ matrixColVec (σ (s : ℝ) (X s ω)) j) := rfl

/-- Characterization of `ProbabilityTheory.IsTimeDependentItoSDESolution` as a vector
multi-Brownian Itô process. -/
@[simp, grind =] theorem isTimeDependentItoSDESolution_iff :
    IsTimeDependentItoSDESolution ℱ W P hW b σ X X₀ ↔
      IsVectorMultiItoProcess ℱ W P hW X X₀ (fun s ω ↦ b (s : ℝ) (X s ω))
        (fun j s ω ↦ matrixColVec (σ (s : ℝ) (X s ω)) j) := Iff.rfl

section Projections

variable (hX : IsTimeDependentItoSDESolution ℱ W P hW b σ X X₀)
include hX

/-- Extract the underlying `IsVectorMultiItoProcess` from `IsTimeDependentItoSDESolution`. -/
theorem IsTimeDependentItoSDESolution.isVectorMultiItoProcess :
    IsVectorMultiItoProcess ℱ W P hW X X₀ (fun s ω ↦ b (s : ℝ) (X s ω))
      (fun j s ω ↦ matrixColVec (σ (s : ℝ) (X s ω)) j) := hX

/-- Initial condition `X₀` of a time-dependent Itô SDE solution is `ℱ 0`-strongly measurable. -/
theorem IsTimeDependentItoSDESolution.stronglyMeasurable_init : StronglyMeasurable[ℱ 0] X₀ :=
  hX.isVectorMultiItoProcess.stronglyMeasurable_init

/-- Initial condition `X₀` of a time-dependent Itô SDE solution belongs to `L²(P)`. -/
theorem IsTimeDependentItoSDESolution.memLp_init : MemLp X₀ 2 P :=
  hX.isVectorMultiItoProcess.memLp_init

/-- Solution process `X` of a time-dependent Itô SDE is strongly predictable. -/
theorem IsTimeDependentItoSDESolution.isStronglyPredictable : IsStronglyPredictable ℱ X :=
  hX.isVectorMultiItoProcess.isStronglyPredictable

/-- Almost every sample path `t ↦ X t ω` of a time-dependent Itô SDE solution is continuous. -/
theorem IsTimeDependentItoSDESolution.ae_continuous :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
  hX.isVectorMultiItoProcess.ae_continuous

/-- At every time `t : ℝ≥0`, `X t` belongs to `L²(P; EuclideanSpace ℝ (Fin m))`. -/
theorem IsTimeDependentItoSDESolution.memLp (t : ℝ≥0) : MemLp (X t) 2 P :=
  hX.isVectorMultiItoProcess.memLp t

/-- At `t = 0`, `X 0 =ᵐ[P] X₀` in `EuclideanSpace ℝ (Fin m)`. -/
theorem IsTimeDependentItoSDESolution.zero_ae_eq
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) : X 0 =ᵐ[P] X₀ :=
  hX.isVectorMultiItoProcess.zero_ae_eq hW_cont

/-- Every coordinate of the drift `s, ω ↦ b (s : ℝ) (X s ω)` is `BrownianIntegrable ℱ P`. -/
theorem IsTimeDependentItoSDESolution.brownianIntegrable_drift (i : Fin m) :
    BrownianIntegrable ℱ P (fun s ω ↦ (b (s : ℝ) (X s ω)).ofLp i) :=
  (hX.isVectorMultiItoProcess i).brownianIntegrable_drift

/-- Every entry `(i, j)` of the diffusion matrix `s, ω ↦ σ (s : ℝ) (X s ω)` is
`BrownianIntegrable ℱ P`. -/
theorem IsTimeDependentItoSDESolution.brownianIntegrable_diff (j : Fin d) (i : Fin m) :
    BrownianIntegrable ℱ P (fun s ω ↦ σ (s : ℝ) (X s ω) i j) :=
  (hX.isVectorMultiItoProcess i).brownianIntegrable_diff j

/-- The shifted process `t, ω ↦ X t ω - X₀ ω` is a vector $L^2$ multi-Brownian Itô process
with zero initial condition and the same drift and column-vector dispersion. -/
theorem IsTimeDependentItoSDESolution.isVectorMultiItoProcess_sub_init :
    IsVectorMultiItoProcess ℱ W P hW (fun t ω ↦ X t ω - X₀ ω) 0
      (fun s ω ↦ b (s : ℝ) (X s ω))
      (fun j s ω ↦ matrixColVec (σ (s : ℝ) (X s ω)) j) := by
  intro i; rw [isMultiItoProcess_iff]
  have hi := hX.isVectorMultiItoProcess i
  refine ⟨stronglyMeasurable_const,
    (hi.memLp_init.sub hi.memLp_init).ae_eq (.of_forall fun _ ↦ sub_self _),
    hi.isStronglyPredictable_X.sub (StronglyAdapted.isStronglyPredictable_of_continuous
      (ℱ := ℱ) (fun t ↦ hi.stronglyMeasurable_init.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t)))
      (fun _ ↦ continuous_const)),
    hi.ae_continuous_X.mono fun _ hω ↦ hω.sub continuous_const,
    fun t ↦ (hi.memLp_X t).sub hi.memLp_init,
    hi.brownianIntegrable_drift, hi.brownianIntegrable_diff,
    fun t ↦ (hi.ae_eq t).mono fun ω hω ↦ by
      simp only [Pi.zero_apply, WithLp.ofLp_zero, WithLp.ofLp_sub, Pi.sub_apply, zero_add]
      have hω' := hω; dsimp only at hω'; rw [hω']; ring⟩

end Projections

section Bridges

/-- Lift an autonomous `IsMultidimItoSDESolution` to a `IsTimeDependentItoSDESolution` by
assembling the dispersion vectors `σ j` into the columns of an `m × d` matrix. -/
theorem IsTimeDependentItoSDESolution.of_isMultidimItoSDESolution
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : Fin d → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hX : IsMultidimItoSDESolution ℱ W P hW b σ X X₀) :
    IsTimeDependentItoSDESolution ℱ W P hW (fun _ x ↦ b x)
      (fun _ x ↦ Matrix.of fun i j ↦ (σ j x).ofLp i) X X₀ := by
  have hd : (fun j s ω ↦ matrixColVec (Matrix.of fun i k ↦ (σ k (X s ω)).ofLp i) j) =
      fun j s ω ↦ σ j (X s ω) := by
    ext j s ω i; rfl
  rw [isTimeDependentItoSDESolution_iff, hd]
  exact hX.isVectorMultiItoProcess

/-- Lift a time-inhomogeneous deterministic-coefficient `IsLinearItoSDESolution` to a
`IsTimeDependentItoSDESolution`. -/
theorem IsTimeDependentItoSDESolution.of_isLinearItoSDESolution
    {A : ℝ≥0 → Matrix (Fin m) (Fin m) ℝ} {b : ℝ≥0 → EuclideanSpace ℝ (Fin m)}
    {C : Fin d → ℝ≥0 → Matrix (Fin m) (Fin m) ℝ} {σ : Fin d → ℝ≥0 → EuclideanSpace ℝ (Fin m)}
    (hX : IsLinearItoSDESolution ℱ W P hW A (fun s _ ↦ b s) C (fun j s _ ↦ σ j s) X₀ X) :
    IsTimeDependentItoSDESolution ℱ W P hW
      (fun t x ↦ WithLp.toLp 2 (A t.toNNReal *ᵥ x.ofLp) + b t.toNNReal)
      (fun t x ↦ Matrix.of fun i j ↦ (C j t.toNNReal *ᵥ x.ofLp) i + (σ j t.toNNReal).ofLp i)
      X X₀ := by
  have ha : (fun (s : ℝ≥0) ω ↦ WithLp.toLp 2 (A (s : ℝ).toNNReal *ᵥ (X s ω).ofLp) +
        b (s : ℝ).toNNReal) =
      fun (s : ℝ≥0) ω ↦ WithLp.toLp 2 (A s *ᵥ (X s ω).ofLp) + b s := by
    ext s ω i; simp [Real.toNNReal_coe]
  have hd : (fun j (s : ℝ≥0) ω ↦ matrixColVec (Matrix.of fun i k ↦
        (C k (s : ℝ).toNNReal *ᵥ (X s ω).ofLp) i + (σ k (s : ℝ).toNNReal).ofLp i) j) =
      fun j (s : ℝ≥0) ω ↦ WithLp.toLp 2 (C j s *ᵥ (X s ω).ofLp) + σ j s := by
    ext j s ω i; simp [Real.toNNReal_coe]
  rw [isTimeDependentItoSDESolution_iff, ha, hd]
  exact hX.isVectorMultiItoProcess

end Bridges

end TimeDependentSDECarrier

/-! ### 2. Bounded Spatial $C^2$ Regularity -/

section BoundedSpatialC2

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `IsBoundedSpatialC2On T f C₁ C₂` states that for every $t \in [0, T]$, $x \mapsto f(t, x)$
is $C^2$ on $E$ with globally bounded first and second Fréchet derivatives
$\|D_x f(t, x)\| \le C_1$ and $\|D_x^2 f(t, x)\| \le C_2$. -/
@[expose] def IsBoundedSpatialC2On (T : ℝ) (f : ℝ → E → F) (C₁ C₂ : ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T, ContDiff ℝ 2 (f t)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : E, ‖fderiv ℝ (f t) x‖ ≤ C₁) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : E, ‖fderiv ℝ (fun y ↦ fderiv ℝ (f t) y) x‖ ≤ C₂)

/-- Definitional unfolding of `ProbabilityTheory.IsBoundedSpatialC2On`. -/
theorem isBoundedSpatialC2On_def (T : ℝ) (f : ℝ → E → F) (C₁ C₂ : ℝ) :
    IsBoundedSpatialC2On T f C₁ C₂ =
      ((∀ t ∈ Set.Icc (0 : ℝ) T, ContDiff ℝ 2 (f t)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : E, ‖fderiv ℝ (f t) x‖ ≤ C₁) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : E, ‖fderiv ℝ (fun y ↦ fderiv ℝ (f t) y) x‖ ≤ C₂)) := rfl

/-- Characterization of `ProbabilityTheory.IsBoundedSpatialC2On`. -/
@[simp, grind =] theorem isBoundedSpatialC2On_iff (T : ℝ) (f : ℝ → E → F) (C₁ C₂ : ℝ) :
    IsBoundedSpatialC2On T f C₁ C₂ ↔
      (∀ t ∈ Set.Icc (0 : ℝ) T, ContDiff ℝ 2 (f t)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : E, ‖fderiv ℝ (f t) x‖ ≤ C₁) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : E, ‖fderiv ℝ (fun y ↦ fderiv ℝ (f t) y) x‖ ≤ C₂) :=
  Iff.rfl

section SpatialC2API

variable {T : ℝ} {f : ℝ → E → F} {C₁ C₂ : ℝ} (hf : IsBoundedSpatialC2On T f C₁ C₂)
include hf

/-- Spatial $C^2$ regularity at any time `t ∈ Set.Icc 0 T`. -/
theorem IsBoundedSpatialC2On.contDiff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ContDiff ℝ 2 (f t) := hf.1 t ht

/-- Uniform bound on the first spatial Fréchet derivative for `t ∈ Set.Icc 0 T`. -/
theorem IsBoundedSpatialC2On.norm_fderiv_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : E) :
    ‖fderiv ℝ (f t) x‖ ≤ C₁ := hf.2.1 t ht x

/-- Uniform bound on the second spatial Fréchet derivative for `t ∈ Set.Icc 0 T`. -/
theorem IsBoundedSpatialC2On.norm_fderiv_fderiv_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : E) :
    ‖fderiv ℝ (fun y ↦ fderiv ℝ (f t) y) x‖ ≤ C₂ := hf.2.2 t ht x

/-- **Global spatial Lipschitz continuity** on `Set.Icc 0 T` from bounded first spatial
derivative: `‖f t x - f t y‖ ≤ C₁ * ‖x - y‖`. -/
theorem IsBoundedSpatialC2On.lipschitz_spatial {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x y : E) :
    ‖f t x - f t y‖ ≤ C₁ * ‖x - y‖ := by
  have hdiff : Differentiable ℝ (f t) := (hf.contDiff ht).differentiable (by norm_num)
  simpa only [norm_sub_rev] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff z) (fun z _ ↦ hf.norm_fderiv_le ht z) (Set.mem_univ y) (Set.mem_univ x)

/-- **Global spatial Lipschitz continuity of the Fréchet derivative** on `Set.Icc 0 T`:
`‖fderiv ℝ (f t) x - fderiv ℝ (f t) y‖ ≤ C₂ * ‖x - y‖`. -/
theorem IsBoundedSpatialC2On.lipschitz_fderiv_spatial {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (x y : E) : ‖fderiv ℝ (f t) x - fderiv ℝ (f t) y‖ ≤ C₂ * ‖x - y‖ := by
  have hdiff : Differentiable ℝ (fun z ↦ fderiv ℝ (f t) z) :=
    ((hf.contDiff ht).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  simpa only [norm_sub_rev] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff z) (fun z _ ↦ hf.norm_fderiv_fderiv_le ht z) (Set.mem_univ y) (Set.mem_univ x)

/-- **Linear spatial growth bound** on `Set.Icc 0 T`: `‖f t x‖ ≤ C₁ * ‖x‖ + ‖f t 0‖`. -/
theorem IsBoundedSpatialC2On.norm_le_of_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : E) :
    ‖f t x‖ ≤ C₁ * ‖x‖ + ‖f t 0‖ :=
  (norm_le_norm_sub_add (f t x) (f t 0)).trans
    (add_le_add_left ((hf.lipschitz_spatial ht x 0).trans_eq (by rw [sub_zero])) ‖f t 0‖)

end SpatialC2API

end BoundedSpatialC2

/-! ### 3. Synchronous Coupling, Pathwise Uniqueness, and Perturbation Grönwall Bounds -/

section CouplingHelpers

open scoped Matrix.Norms.Frobenius

private lemma le_mul_exp_of_continuousOn_integral_sub_le_real {D : ℝ → ℝ} {α t : ℝ}
    (ht : 0 ≤ t) (hD_cont : ContinuousOn D (Set.Icc 0 t))
    (hineq : ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ t → D u₂ - D u₁ ≤ α * ∫ s in u₁..u₂, D s) :
    D t ≤ Real.exp (α * t) * D 0 := by
  have hint_all : IntegrableOn D (Set.Icc 0 t) volume := hD_cont.integrableOn_Icc
  let Ψ (z : ℝ) : ℝ := α * ∫ s in (0 : ℝ)..z, D s
  have hΨ_deriv (x : ℝ) (hx : x ∈ Set.Ico 0 t) : HasDerivWithinAt Ψ (α * D x) (Set.Ici x) x := by
    have hmem : Set.Icc 0 t ∈ 𝓝[>] x := Icc_mem_nhdsGT_of_mem hx
    simpa only [Ψ] using (intervalIntegral.integral_hasDerivWithinAt_right
      (hint_all.mono_set (Set.uIcc_of_le hx.1 ▸
        Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable
      ((hD_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x).filter_mono
        (nhdsWithin_le_of_mem hmem))
      ((hD_cont x (Set.Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin hmem)).const_mul α
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (δ := D 0) (K := α) (ε := 0) hD_cont
    (fun x hx r hr ↦ by
      refine ((by simpa only [slope_def_field, div_eq_inv_mul] using
        (hΨ_deriv x hx).Ioi_of_Ici.limsup_slope_le' (lt_irrefl x) hr :
          ∀ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (Ψ z - Ψ x) < r).and
        (Ioc_mem_nhdsGT hx.2)).frequently.mono fun z ⟨hz_lt, hz_mem⟩ ↦ ?_
      have hsub_int : ∫ s in x..z, D s = (∫ s in (0 : ℝ)..z, D s) - ∫ s in (0 : ℝ)..x, D s := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint_all.mono_set (by
            rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable
          (hint_all.mono_set (by
            rw [Set.uIcc_of_le hz_mem.1.le]
            exact Set.Icc_subset_Icc hx.1 hz_mem.2)).intervalIntegrable]
      exact (mul_le_mul_of_nonneg_left ((hineq x z hx.1 hz_mem.1.le hz_mem.2).trans_eq
        (by dsimp only [Ψ]; rw [hsub_int]; ring))
        (inv_nonneg.mpr (sub_pos.mpr hz_mem.1).le)).trans_lt hz_lt)
    le_rfl (fun _ _ ↦ by simp) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero, mul_comm] at hgr; exact hgr

private lemma setIntegral_Ioc_sub_nnvolume {f : ℝ≥0 → ℝ} {s₁ s₂ : ℝ≥0} (hs : s₁ ≤ s₂)
    (hf : IntegrableOn f (Set.Ioc 0 s₂) nnvolume) :
    (∫ s in Set.Ioc 0 s₂, f s ∂nnvolume) - (∫ s in Set.Ioc 0 s₁, f s ∂nnvolume) =
      ∫ s in Set.Ioc s₁ s₂, f s ∂nnvolume := by
  have hsplit : ∫ s in Set.Ioc 0 s₂, f s ∂nnvolume =
      (∫ s in Set.Ioc 0 s₁, f s ∂nnvolume) + ∫ s in Set.Ioc s₁ s₂, f s ∂nnvolume := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le hs,
      setIntegral_union (Set.disjoint_left.mpr fun _ (hx1 : _ ∈ Set.Ioc 0 s₁)
        (hx2 : _ ∈ Set.Ioc s₁ s₂) ↦ not_lt.mpr hx1.2 hx2.1)
        measurableSet_Ioc (hf.mono_set (Set.Ioc_subset_Ioc_right hs))
        (hf.mono_set (Set.Ioc_subset_Ioc_left zero_le))]
  linarith

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s in Set.Ioc 0 T, f s ∂nnvolume = ∫ r in (0 : ℝ)..(T : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← show ((↑) : ℝ≥0 → ℝ) ⁻¹'
      Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T by ext s; simp [Set.mem_Ioc],
    show (fun s : ℝ≥0 ↦ f s) = fun s : ℝ≥0 ↦ f (s : ℝ).toNNReal by ext s; simp,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
      (fun r : ℝ ↦ f r.toNNReal) (Set.Ioc 0 (T : ℝ)), map_coe_nnvolume,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]

private lemma integrable_inner_euclidean {Ω : Type*} {m : ℕ} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → EuclideanSpace ℝ (Fin m)} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  rw [show (fun ω ↦ ⟪f ω, g ω⟫_ℝ) = fun ω ↦ ∑ i : Fin m, (g ω).ofLp i * (f ω).ofLp i by
    ext ω; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    ((memLp_two_euclidean_iff.mp hg) i).integrable_mul ((memLp_two_euclidean_iff.mp hf) i)

private lemma norm_sq_euclidean_eq_sum {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ^ 2 = ∑ i : Fin m, (v.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma abs_matrix_entry_le_frobenius {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (i : Fin m) (j : Fin d) : |A i j| ≤ ‖A‖ := by
  have hsq : (A i j) ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_norm_matrixColVec_sq, sum_norm_matrixColVec_sq]
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg A)] using Real.sqrt_le_sqrt hsq

private lemma ae_fst_le_timeMeasure_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ≥0) : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ≤ T := by
  have hs_ae : ∀ᵐ u ∂(timeMeasure T), u ≤ T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hu.2
  exact Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae

private lemma aestronglyMeasurable_caratheodory_real {Ω : Type*} {m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω)
    {F : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {T : ℝ≥0} {L : ℝ}
    (hF_meas : ∀ x, Measurable (fun t ↦ F t x))
    (hF_lip : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, |F t x - F t y| ≤ L * ‖x - y‖)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hY_pred : IsStronglyPredictable ℱ Y) :
    AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ F (p.1 : ℝ) (Y p.1 p.2)) ((timeMeasure T).prod P) := by
  have hY_sm : StronglyMeasurable (Function.uncurry Y) := hY_pred.mono ℱ.predictable_le_prod
  let u : ℕ → SimpleFunc (ℝ≥0 × Ω) (EuclideanSpace ℝ (Fin m)) := hY_sm.approx
  let g (n : ℕ) (p : ℝ≥0 × Ω) : ℝ := F (p.1 : ℝ) (u n p)
  have hg_meas (n : ℕ) : Measurable (g n) := by
    have hrew : g n = fun p ↦ ∑ x ∈ (u n).range,
        Set.indicator ((u n) ⁻¹' {x}) (fun q ↦ F (q.1 : ℝ) x) p := by
      ext p; dsimp only [g]; symm
      rw [Finset.sum_eq_single_of_mem (u n p) ((u n).mem_range_self p) (fun x _ hx ↦
          Set.indicator_of_notMem (by simpa [Set.mem_preimage, Set.mem_singleton_iff] using hx.symm)
            _),
        Set.indicator_of_mem (by simp)]
    rw [hrew]
    refine Finset.measurable_sum _ fun x _ ↦ Measurable.indicator ?_ ((u n).measurableSet_fiber x)
    exact (hF_meas x).comp (NNReal.continuous_coe.measurable.comp measurable_fst)
  have hae_lim : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      Tendsto (fun n ↦ g n p) atTop (𝓝 (F (p.1 : ℝ) (Y p.1 p.2))) := by
    filter_upwards [ae_fst_le_timeMeasure_prod P T] with p hp
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle (n : ℕ) : ‖g n p - F (p.1 : ℝ) (Y p.1 p.2)‖ ≤ L * ‖u n p - Y p.1 p.2‖ :=
      (Real.norm_eq_abs _).trans_le
        (hF_lip (p.1 : ℝ) ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr hp⟩ (u n p) (Y p.1 p.2))
    have htend : Tendsto (fun n ↦ L * ‖u n p - Y p.1 p.2‖) atTop (𝓝 0) := by
      change Tendsto (fun n ↦ L * ‖hY_sm.approx n p - Function.uncurry Y p‖) atTop (𝓝 0)
      simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp (hY_sm.tendsto_approx p)).const_mul L
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle htend
  exact (aemeasurable_of_tendsto_metrizable_ae'
    (fun n ↦ (hg_meas n).aemeasurable) hae_lim).aestronglyMeasurable

private lemma memLp_sub_caratheodory_real {Ω : Type*} {m : ℕ} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    (f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hXY_lp : MemLp (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 - Y p.1 p.2) 2 ((timeMeasure T).prod P))
    (hY_pred : IsStronglyPredictable ℱ Y)
    (hf₁X : MemLp (fun p : ℝ≥0 × Ω ↦ f₁ (p.1 : ℝ) (X p.1 p.2)) 2 ((timeMeasure T).prod P))
    (hf₂Y : MemLp (fun p : ℝ≥0 × Ω ↦ f₂ (p.1 : ℝ) (Y p.1 p.2)) 2 ((timeMeasure T).prod P))
    (hf₁_meas : ∀ x, Measurable (fun t ↦ f₁ t x))
    {L : ℝ} (hf₁_lip : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, |f₁ t x - f₁ t y| ≤ L * ‖x - y‖) :
    MemLp (fun p : ℝ≥0 × Ω ↦ f₁ (p.1 : ℝ) (Y p.1 p.2) - f₂ (p.1 : ℝ) (Y p.1 p.2)) 2
      ((timeMeasure T).prod P) := by
  have hf₁Y_aesm := aestronglyMeasurable_caratheodory_real P hf₁_meas hf₁_lip hY_pred
  refine ((hXY_lp.norm.const_mul |L|).add (hf₁X.sub hf₂Y).norm).mono
    (hf₁Y_aesm.sub hf₂Y.aestronglyMeasurable) ?_
  filter_upwards [ae_fst_le_timeMeasure_prod P T] with p hp
  have hp_Icc : (p.1 : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr hp⟩
  rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (norm_nonneg _)), Real.norm_eq_abs]
  calc |f₁ (p.1 : ℝ) (Y p.1 p.2) - f₂ (p.1 : ℝ) (Y p.1 p.2)|
      ≤ |f₁ (p.1 : ℝ) (Y p.1 p.2) - f₁ (p.1 : ℝ) (X p.1 p.2)| +
          |f₁ (p.1 : ℝ) (X p.1 p.2) - f₂ (p.1 : ℝ) (Y p.1 p.2)| := abs_sub_le _ _ _
    _ ≤ L * ‖Y p.1 p.2 - X p.1 p.2‖ +
          |f₁ (p.1 : ℝ) (X p.1 p.2) - f₂ (p.1 : ℝ) (Y p.1 p.2)| :=
        add_le_add_left (hf₁_lip (p.1 : ℝ) hp_Icc _ _) _
    _ ≤ |L| * ‖X p.1 p.2 - Y p.1 p.2‖ +
          |f₁ (p.1 : ℝ) (X p.1 p.2) - f₂ (p.1 : ℝ) (Y p.1 p.2)| := by
        rw [norm_sub_rev (Y p.1 p.2) (X p.1 p.2)]
        exact add_le_add_left (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)) _

private lemma memLp_matrix_of_entries {α : Type*} {m d : ℕ} [MeasurableSpace α] {μ : Measure α}
    {A : α → Matrix (Fin m) (Fin d) ℝ} (hA : ∀ i j, MemLp (fun p ↦ A p i j) 2 μ) :
    MemLp A 2 μ := by
  have haesm : AEStronglyMeasurable A μ :=
    (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦
      (hA i j).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
  rw [show (fun p ↦ ‖A p‖ ^ 2) = fun p ↦ ∑ i : Fin m, ∑ j : Fin d, (A p i j) ^ 2 by
    ext p; rw [frobenius_norm_sq_eq_sum_norm_matrixColVec_sq, sum_norm_matrixColVec_sq]]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hA i j).integrable_sq

private lemma integral_sub_sq_le_two_lip_add_err {Ω : Type*} {m : ℕ} {G : Type*}
    [NormedAddCommGroup G] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin m) → G}
    {T s : ℝ≥0} (hs : s ≤ T) {L : ℝ}
    (hg₁_lip : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, ‖g₁ t x - g₁ t y‖ ≤ L * ‖x - y‖)
    (hZ_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖(X - Y) p.1 p.2‖ ^ 2) ((timeMeasure s).prod P))
    (hdiff_int : Integrable
      (fun p : ℝ≥0 × Ω ↦ ‖g₁ (p.1 : ℝ) (X p.1 p.2) - g₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2)
      ((timeMeasure s).prod P))
    (herr_int_T : Integrable
      (fun p : ℝ≥0 × Ω ↦ ‖g₁ (p.1 : ℝ) (Y p.1 p.2) - g₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2)
      ((timeMeasure T).prod P)) :
    ∫ p, ‖g₁ (p.1 : ℝ) (X p.1 p.2) - g₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2 ∂((timeMeasure s).prod P) ≤
      (2 * L ^ 2) * ∫ p, ‖(X - Y) p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) +
        2 * ∫ p, ‖g₁ (p.1 : ℝ) (Y p.1 p.2) - g₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
          ∂((timeMeasure T).prod P) := by
  have hle_ms : (timeMeasure s).prod P ≤ (timeMeasure T).prod P := by
    rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
    exact Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs) le_rfl) le_rfl
  have herr_int_s := herr_int_T.mono_measure hle_ms
  have h1 :
      ∫ p, ‖g₁ (p.1 : ℝ) (X p.1 p.2) - g₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2 ∂((timeMeasure s).prod P) ≤
      ∫ p, (2 * L ^ 2 * ‖(X - Y) p.1 p.2‖ ^ 2 +
        2 * ‖g₁ (p.1 : ℝ) (Y p.1 p.2) - g₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2)
        ∂((timeMeasure s).prod P) := by
    refine integral_mono_ae hdiff_int ((hZ_int.const_mul _).add (herr_int_s.const_mul 2)) ?_
    filter_upwards [ae_fst_le_timeMeasure_prod P s] with p hp
    have hp_Icc : (p.1 : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
      ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr (hp.trans hs)⟩
    have htri : ‖g₁ (p.1 : ℝ) (X p.1 p.2) - g₂ (p.1 : ℝ) (Y p.1 p.2)‖ ≤
        |L| * ‖(X - Y) p.1 p.2‖ + ‖g₁ (p.1 : ℝ) (Y p.1 p.2) - g₂ (p.1 : ℝ) (Y p.1 p.2)‖ := by
      calc ‖g₁ (p.1 : ℝ) (X p.1 p.2) - g₂ (p.1 : ℝ) (Y p.1 p.2)‖
          ≤ ‖g₁ (p.1 : ℝ) (X p.1 p.2) - g₁ (p.1 : ℝ) (Y p.1 p.2)‖ +
              ‖g₁ (p.1 : ℝ) (Y p.1 p.2) - g₂ (p.1 : ℝ) (Y p.1 p.2)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ L * ‖X p.1 p.2 - Y p.1 p.2‖ +
              ‖g₁ (p.1 : ℝ) (Y p.1 p.2) - g₂ (p.1 : ℝ) (Y p.1 p.2)‖ :=
            add_le_add_left (hg₁_lip (p.1 : ℝ) hp_Icc _ _) _
        _ ≤ |L| * ‖(X - Y) p.1 p.2‖ +
              ‖g₁ (p.1 : ℝ) (Y p.1 p.2) - g₂ (p.1 : ℝ) (Y p.1 p.2)‖ :=
            add_le_add_left (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)) _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have habs : |L| ^ 2 = L ^ 2 := sq_abs L
    nlinarith [sq_nonneg (|L| * ‖(X - Y) p.1 p.2‖ -
      ‖g₁ (p.1 : ℝ) (Y p.1 p.2) - g₂ (p.1 : ℝ) (Y p.1 p.2)‖)]
  rw [integral_add (hZ_int.const_mul _) (herr_int_s.const_mul 2),
    integral_const_mul, integral_const_mul] at h1
  have hmono := integral_mono_measure hle_ms (.of_forall fun _ ↦ sq_nonneg _) herr_int_T
  linarith

end CouplingHelpers

section SynchronousCoupling

open scoped Matrix.Norms.Frobenius

variable {Ω : Type*} {m d : ℕ} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P}

private lemma vector_ito_prod_l2_bounds
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {Z₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {a_diff : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {d_diff : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hZ : IsVectorMultiItoProcess ℱ W P hW Z Z₀ a_diff d_diff)
    {T : ℝ≥0} {M_b M_σ err_b err_σ : ℝ}
    (ha_le : ∀ s ≤ T, ∫ p, ‖a_diff p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ≤
      M_b * (∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) + err_b)
    (hd_le : ∀ s ≤ T, ∑ j : Fin d, ∫ p, ‖d_diff j p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ≤
      M_σ * (∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) + err_σ) :
    (∀ s ≤ T, ∫ ω, ‖Z s ω‖ ^ 2 ∂P ≤
      3 * (∫ ω, ‖Z₀ ω‖ ^ 2 ∂P) + 3 * (T : ℝ) * err_b + 3 * (d : ℝ) * err_σ +
        (3 * (T : ℝ) * M_b + 3 * (d : ℝ) * M_σ) *
          ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) ∧
      ∫ ω, (sSup ((fun u ↦ ‖Z u ω‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
        3 * (∫ ω, ‖Z₀ ω‖ ^ 2 ∂P) + 3 * (T : ℝ) * err_b + 12 * (d : ℝ) * err_σ +
          (3 * (T : ℝ) * M_b + 12 * (d : ℝ) * M_σ) *
            ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
  have ha_sum (s : ℝ≥0) : (∑ i : Fin m, ∫ p, ((a_diff p.1 p.2).ofLp i) ^ 2
      ∂((timeMeasure s).prod P)) = ∫ p, ‖a_diff p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) :=
    (integral_finsetSum Finset.univ (f := fun i (p : ℝ≥0 × Ω) ↦ ((a_diff p.1 p.2).ofLp i) ^ 2)
      fun i _ ↦ ((hZ i).brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq).symm.trans
      (integral_congr_ae (.of_forall fun p ↦ (norm_sq_euclidean_eq_sum _).symm))
  have hd_sum (s : ℝ≥0) : (∑ i : Fin m, ∑ j : Fin d, ∫ p, ((d_diff j p.1 p.2).ofLp i) ^ 2
      ∂((timeMeasure s).prod P)) =
      ∑ j : Fin d, ∫ p, ‖d_diff j p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (integral_finsetSum Finset.univ
        (f := fun i (p : ℝ≥0 × Ω) ↦ ((d_diff j p.1 p.2).ofLp i) ^ 2)
        fun i _ ↦ (((hZ i).brownianIntegrable_diff j).memLp_timeMeasure s).integrable_sq
      ).symm.trans (integral_congr_ae (.of_forall fun p ↦ (norm_sq_euclidean_eq_sum _).symm))
  refine ⟨fun s hsT ↦ ?_, ?_⟩
  · rw [integral_norm_sq_euclidean_eq (hZ.memLp s), integral_norm_sq_euclidean_eq hZ.memLp_init]
    have h1 : ∑ i : Fin m, ∫ ω, ((Z s ω).ofLp i) ^ 2 ∂P ≤
        3 * (∑ i : Fin m, ∫ ω, ((Z₀ ω).ofLp i) ^ 2 ∂P) +
          3 * (s : ℝ) * (∑ i : Fin m, ∫ p, ((a_diff p.1 p.2).ofLp i) ^ 2
            ∂((timeMeasure s).prod P)) +
          3 * (d : ℝ) * (∑ i : Fin m, ∑ j : Fin d, ∫ p, ((d_diff j p.1 p.2).ofLp i) ^ 2
            ∂((timeMeasure s).prod P)) := by
      calc ∑ i : Fin m, ∫ ω, ((Z s ω).ofLp i) ^ 2 ∂P
          ≤ ∑ i : Fin m, (3 * (∫ ω, ((Z₀ ω).ofLp i) ^ 2 ∂P) +
              3 * (s : ℝ) * (∫ p, ((a_diff p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure s).prod P)) +
              3 * (d : ℝ) * ∑ j : Fin d, ∫ p, ((d_diff j p.1 p.2).ofLp i) ^ 2
                ∂((timeMeasure s).prod P)) :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa only [Fintype.card_fin] using (hZ i).integral_sq_le_of_le hW_cont le_rfl
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ha_sum s, hd_sum s] at h1
    have ha_s := ha_le s hsT; have hd_s := hd_le s hsT
    have hs_le : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
    have ha_nn : 0 ≤ ∫ p, ‖a_diff p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith [T.coe_nonneg]
  · let S_vec (ω : Ω) : ℝ := sSup ((fun u ↦ ‖Z u ω‖) '' Set.Icc 0 T)
    let S_coord (i : Fin m) (ω : Ω) : ℝ := sSup ((fun u ↦ |(Z u ω).ofLp i|) '' Set.Icc 0 T)
    have hpw_le : ∀ᵐ ω ∂P, (S_vec ω) ^ 2 ≤ ∑ i : Fin m, (S_coord i ω) ^ 2 := by
      filter_upwards [hZ.ae_continuous, ae_all_iff.mpr fun i : Fin m ↦ (hZ i).ae_continuous_X]
        with ω hω hωi
      have hnn : 0 ≤ ∑ i : Fin m, (S_coord i ω) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsup_le : S_vec ω ≤ Real.sqrt (∑ i : Fin m, (S_coord i ω) ^ 2) := by
        refine csSup_le ⟨‖Z 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        change ‖Z u ω‖ ≤ _
        rw [← Real.sqrt_sq (norm_nonneg (Z u ω)), EuclideanSpace.norm_sq_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (le_csSup (isCompact_Icc.image (hωi i).abs).bddAbove ⟨u, hu, rfl⟩) 2
      have hnn_vec : 0 ≤ S_vec ω := (norm_nonneg (Z 0 ω)).trans
        (le_csSup (isCompact_Icc.image hω.norm).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
      exact (pow_le_pow_left₀ hnn_vec hsup_le 2).trans_eq (Real.sq_sqrt hnn)
    have h1 : ∫ ω, (S_vec ω) ^ 2 ∂P ≤ ∑ i : Fin m, ∫ ω, (S_coord i ω) ^ 2 ∂P :=
      (integral_mono_ae (hZ.memLp_sSup_norm_Icc hW_cont T).integrable_sq
        (integrable_finsetSum Finset.univ fun i _ ↦
          ((hZ i).memLp_sSup_abs_Icc hW_cont T).integrable_sq) hpw_le).trans_eq
        (integral_finsetSum Finset.univ fun i _ ↦
          ((hZ i).memLp_sSup_abs_Icc hW_cont T).integrable_sq)
    have h2 : ∑ i : Fin m, ∫ ω, (S_coord i ω) ^ 2 ∂P ≤
        3 * (∫ ω, ‖Z₀ ω‖ ^ 2 ∂P) +
          3 * (T : ℝ) * ∫ p, ‖a_diff p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) +
          12 * (d : ℝ) * ∑ j : Fin d, ∫ p, ‖d_diff j p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
      rw [integral_norm_sq_euclidean_eq hZ.memLp_init, ← ha_sum T, ← hd_sum T]
      calc ∑ i : Fin m, ∫ ω, (S_coord i ω) ^ 2 ∂P
          ≤ ∑ i : Fin m, (3 * (∫ ω, ((Z₀ ω).ofLp i) ^ 2 ∂P) +
              3 * (T : ℝ) * (∫ p, ((a_diff p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure T).prod P)) +
              12 * (d : ℝ) * ∑ j : Fin d, ∫ p, ((d_diff j p.1 p.2).ofLp i) ^ 2
                ∂((timeMeasure T).prod P)) :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa only [Fintype.card_fin] using (hZ i).integral_sq_sSup_abs_le hW_cont T
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have ha_T := ha_le T le_rfl; have hd_T := hd_le T le_rfl
    nlinarith [T.coe_nonneg]

private lemma vector_ito_gronwall_of_prod_bound
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {Z₀ : Ω → EuclideanSpace ℝ (Fin m)}
    {a_diff : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {d_diff : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hZ : IsVectorMultiItoProcess ℱ W P hW Z Z₀ a_diff d_diff)
    {T : ℝ≥0} (c₀ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s ≤ T, ∫ ω, ‖Z s ω‖ ^ 2 ∂P ≤
      c₀ + K * ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P))
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖Z t ω‖ ^ 2 ∂P ≤ c₀ * Real.exp (K * (t : ℝ)) := by
  let φ (r : ℝ) : ℝ := ∫ ω, ‖Z r.toNNReal ω‖ ^ 2 ∂P
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral (c := c₀)
    (hZ.continuous_integral_norm_sq hW_cont).continuousOn hK
    (fun r hr ↦ by
      let s : ℝ≥0 := r.toNNReal
      have hs_coe : (s : ℝ) = r := Real.coe_toNNReal r hr.1
      have hsT : s ≤ T := by rw [← NNReal.coe_le_coe, hs_coe]; exact hr.2
      have hZ_tm : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Z p.1 p.2‖ ^ 2) ((timeMeasure s).prod P) :=
        (memLp_two_iff_integrable_sq_norm (hZ.memLp_timeMeasure hW_cont s).aestronglyMeasurable).mp
          (hZ.memLp_timeMeasure hW_cont s)
      have hZ_fub : ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) = ∫ u in (0 : ℝ)..r, φ u := by
        rw [integral_prod (fun p : ℝ≥0 × Ω ↦ ‖Z p.1 p.2‖ ^ 2) hZ_tm,
          timeMeasure_eq_nnvolume_restrict, setIntegral_Ioc_nnvolume_eq_intervalIntegral
            (f := fun x : ℝ≥0 ↦ ∫ y, ‖Z x y‖ ^ 2 ∂P) s, hs_coe]
      simpa only [φ, hZ_fub] using hbound s hsT)
    (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  simpa only [φ, Real.toNNReal_coe, sub_zero] using hgr

/-- **Synchronous-coupling exponential $L^2$ Grönwall stability** on `[0, T]` for time-dependent
Itô SDEs driven by pairwise cross-orthogonal continuous filtered Brownian motions: if
`‖b t x - b t y‖ ≤ L_b * ‖x - y‖` and `‖σ t x - σ t y‖ ≤ L_σ * ‖x - y‖` for all `t ∈ [0, T]`,
then for every `t ≤ T`,
$$\mathbb{E}[\|X_t - Y_t\|^2] \le e^{(2 L_b + L_\sigma^2) t}\,\mathbb{E}[\|X_0 - Y_0\|^2].$$ -/
theorem IsTimeDependentItoSDESolution.integral_norm_sq_sub_le_exp_on
    {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X₀ Y₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : IsTimeDependentItoSDESolution ℱ W P hW b σ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY : IsTimeDependentItoSDESolution ℱ W P hW b σ Y Y₀)
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {L_b L_σ : ℝ}
    (hb_lip : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, ‖b t x - b t y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, ‖σ t x - σ t y‖ ≤ L_σ * ‖x - y‖)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂P ≤
      Real.exp ((2 * L_b + L_σ ^ 2) * (t : ℝ)) * ∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P := by
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := X - Y
  let a : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := fun s ω ↦ b (s : ℝ) (X s ω) - b (s : ℝ) (Y s ω)
  let d_diff : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) :=
    fun j s ω ↦ matrixColVec (σ (s : ℝ) (X s ω)) j - matrixColVec (σ (s : ℝ) (Y s ω)) j
  have hZ : IsVectorMultiItoProcess ℱ W P hW Z (X₀ - Y₀) a d_diff :=
    hX.isVectorMultiItoProcess.sub hW_cont hY.isVectorMultiItoProcess
  let D (r : ℝ) : ℝ := ∫ ω, ‖Z r.toNNReal ω‖ ^ 2 ∂P
  let g (s : ℝ≥0) : ℝ := 2 * ∫ ω, ⟪Z s ω, a s ω⟫_ℝ ∂P + ∑ j : Fin d, ∫ ω, ‖d_diff j s ω‖ ^ 2 ∂P
  have hD_cont : ContinuousOn D (Set.Icc 0 (t : ℝ)) :=
    (hZ.continuous_integral_norm_sq hW_cont).continuousOn
  have hD_int_t : IntegrableOn D (Set.Icc 0 (t : ℝ)) volume := hD_cont.integrableOn_Icc
  have hineq : ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ (t : ℝ) →
      D u₂ - D u₁ ≤ (2 * L_b + L_σ ^ 2) * ∫ r in u₁..u₂, D r := by
    intro u₁ u₂ hu₁ hu₁₂ hu₂
    let s₁ : ℝ≥0 := u₁.toNNReal; let s₂ : ℝ≥0 := u₂.toNNReal
    have hs₁_coe : (s₁ : ℝ) = u₁ := Real.coe_toNNReal u₁ hu₁
    have hs₂_coe : (s₂ : ℝ) = u₂ := Real.coe_toNNReal u₂ (hu₁.trans hu₁₂)
    have hs₁₂ : s₁ ≤ s₂ := by rw [← NNReal.coe_le_coe, hs₁_coe, hs₂_coe]; exact hu₁₂
    have hs₂T : s₂ ≤ T := by
      rw [← NNReal.coe_le_coe, hs₂_coe]; exact hu₂.trans (NNReal.coe_le_coe.mpr ht)
    have ha_mem := ((forall_brownianIntegrable_ofLp_iff.mp
      fun i ↦ (hZ i).brownianIntegrable_drift).2 s₂).ae_memLp_prod_right
    have hd_mem (j : Fin d) := ((forall_brownianIntegrable_ofLp_iff.mp
      fun i ↦ (hZ i).brownianIntegrable_diff j).2 s₂).ae_memLp_prod_right
    have hg_congr : ∀ᵐ s ∂(timeMeasure s₂),
        (∫ ω, (2 * ⟪Z s ω, a s ω⟫_ℝ + ∑ j : Fin d, ‖d_diff j s ω‖ ^ 2) ∂P) = g s := by
      filter_upwards [ha_mem, ae_all_iff.mpr hd_mem] with s has hds
      have has' : MemLp (a s) 2 P := has
      have hds' (j : Fin d) : MemLp (d_diff j s) 2 P := hds j
      have hd_int (j : Fin d) :=
        (memLp_two_iff_integrable_sq_norm (hds' j).aestronglyMeasurable).mp (hds' j)
      dsimp only [g]
      rw [integral_add ((integrable_inner_euclidean (hZ.memLp s) has').const_mul 2)
          (integrable_finsetSum Finset.univ fun j _ ↦ hd_int j),
        integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hd_int j]
    have hg_int : IntegrableOn g (Set.Ioc 0 s₂) nnvolume := by
      rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      refine (integrable_finsetSum Finset.univ fun i _ ↦
        ((hZ i).integrable_ibp_integrand hW_cont (hZ i) s₂).integral_prod_left).congr ?_
      filter_upwards [ha_mem, ae_all_iff.mpr hd_mem, hg_congr] with s has hds hcs
      have has' : MemLp (a s) 2 P := has
      have hds' (j : Fin d) : MemLp (d_diff j s) 2 P := hds j
      have hZ_i (i : Fin m) := (memLp_two_euclidean_iff.mp (hZ.memLp s)) i
      have ha_i (i : Fin m) := (memLp_two_euclidean_iff.mp has') i
      have hd_ji (j : Fin d) (i : Fin m) := (memLp_two_euclidean_iff.mp (hds' j)) i
      rw [← hcs, ← integral_finsetSum Finset.univ
          (f := fun i ω ↦ (Z s ω).ofLp i * (a s ω).ofLp i + (Z s ω).ofLp i * (a s ω).ofLp i +
            ∑ j : Fin d, (d_diff j s ω).ofLp i * (d_diff j s ω).ofLp i)
          (fun i _ ↦ (((hZ_i i).integrable_mul (ha_i i)).add
            ((hZ_i i).integrable_mul (ha_i i))).add
            (integrable_finsetSum Finset.univ fun j _ ↦ (hd_ji j i).integrable_mul (hd_ji j i)))]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      have hinner : ⟪Z s ω, a s ω⟫_ℝ = ∑ i : Fin m, (Z s ω).ofLp i * (a s ω).ofLp i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hd_sq : (∑ j : Fin d, ‖d_diff j s ω‖ ^ 2) =
          ∑ i : Fin m, ∑ j : Fin d, (d_diff j s ω).ofLp i * (d_diff j s ω).ofLp i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
      simp only [Finset.sum_add_distrib]; rw [hinner, hd_sq]; ring
    have hD_int_s₂ : IntegrableOn (fun s : ℝ≥0 ↦ D (s : ℝ)) (Set.Ioc 0 s₂) nnvolume :=
      (((hZ.continuous_integral_norm_sq hW_cont).comp
        NNReal.continuous_coe).continuousOn (s := Set.Icc 0 s₂)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hae_le : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc s₁ s₂)),
        g s ≤ (2 * L_b + L_σ ^ 2) * D (s : ℝ) := by
      have hsub_m : nnvolume.restrict (Set.Ioc s₁ s₂) ≤ timeMeasure s₂ := by
        rw [timeMeasure_eq_nnvolume_restrict]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_left zero_le) le_rfl
      filter_upwards [Measure.absolutelyContinuous_of_le hsub_m ha_mem,
        Measure.absolutelyContinuous_of_le hsub_m (ae_all_iff.mpr hd_mem),
        ae_restrict_mem measurableSet_Ioc] with s has hds hs_mem
      have has' : MemLp (a s) 2 P := has
      have hds' (j : Fin d) : MemLp (d_diff j s) 2 P := hds j
      have hza_int := integrable_inner_euclidean (hZ.memLp s) has'
      have hd_int (j : Fin d) :=
        (memLp_two_iff_integrable_sq_norm (hds' j).aestronglyMeasurable).mp (hds' j)
      have hZ_int :=
        (memLp_two_iff_integrable_sq_norm (hZ.memLp s).aestronglyMeasurable).mp (hZ.memLp s)
      have hs_Icc : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
        ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr (hs_mem.2.trans hs₂T)⟩
      dsimp only [g, D]
      rw [Real.toNNReal_coe, ← integral_finsetSum Finset.univ fun j _ ↦ hd_int j,
        ← integral_const_mul, ← integral_add (hza_int.const_mul 2)
          (integrable_finsetSum Finset.univ fun j _ ↦ hd_int j), ← integral_const_mul]
      refine integral_mono_ae
        ((hza_int.const_mul 2).add (integrable_finsetSum Finset.univ fun j _ ↦ hd_int j))
        (hZ_int.const_mul (2 * L_b + L_σ ^ 2)) (.of_forall fun ω ↦ ?_)
      have hcs : ⟪Z s ω, a s ω⟫_ℝ ≤ L_b * ‖Z s ω‖ ^ 2 := by
        rw [real_inner_comm]
        exact (real_inner_le_norm (a s ω) (Z s ω)).trans
          ((mul_le_mul_of_nonneg_right (hb_lip (s : ℝ) hs_Icc (X s ω) (Y s ω))
            (norm_nonneg (Z s ω))).trans_eq (by dsimp only [Z, Pi.sub_apply]; ring))
      have hd_pw : ∑ j : Fin d, ‖d_diff j s ω‖ ^ 2 ≤ L_σ ^ 2 * ‖Z s ω‖ ^ 2 :=
        sum_norm_matrixColVec_sub_sq_le_of_frobenius_lip (hσ_lip (s : ℝ) hs_Icc) (X s ω) (Y s ω)
      linarith
    have hZ_sub (s : ℝ≥0) :
        (∫ ω, ‖Z s ω‖ ^ 2 ∂P) - (∫ ω, ‖(X₀ - Y₀) ω‖ ^ 2 ∂P) =
          ∫ u in Set.Ioc 0 s, g u ∂nnvolume := hZ.integral_norm_sq_sub_eq hW_cont hW_orth s
    rw [show D u₂ - D u₁ = ∫ s in Set.Ioc s₁ s₂, g s ∂nnvolume by
        change (∫ ω, ‖Z s₂ ω‖ ^ 2 ∂P) - (∫ ω, ‖Z s₁ ω‖ ^ 2 ∂P) = _
        linarith [hZ_sub s₁, hZ_sub s₂, setIntegral_Ioc_sub_nnvolume hs₁₂ hg_int],
      ← show ∫ s in Set.Ioc s₁ s₂, D (s : ℝ) ∂nnvolume = ∫ r in u₁..u₂, D r by
        have hD_idem (r : ℝ) : D (r.toNNReal : ℝ) = D r := by simp only [D, Real.toNNReal_coe]
        linarith [setIntegral_Ioc_sub_nnvolume hs₁₂ hD_int_s₂,
          (setIntegral_Ioc_nnvolume_eq_intervalIntegral (f := fun s : ℝ≥0 ↦ D (s : ℝ)) s₁).trans
            (by simp_rw [hD_idem]; rw [hs₁_coe]),
          (setIntegral_Ioc_nnvolume_eq_intervalIntegral (f := fun s : ℝ≥0 ↦ D (s : ℝ)) s₂).trans
            (by simp_rw [hD_idem]; rw [hs₂_coe]),
          intervalIntegral.integral_add_adjacent_intervals
            (hD_int_t.mono_set (by
              rw [Set.uIcc_of_le hu₁]
              exact Set.Icc_subset_Icc_right (hu₁₂.trans hu₂))).intervalIntegrable
            (hD_int_t.mono_set (by
              rw [Set.uIcc_of_le hu₁₂]; exact Set.Icc_subset_Icc hu₁ hu₂)).intervalIntegrable],
      ← integral_const_mul]
    exact setIntegral_mono_ae_restrict (hg_int.mono_set (Set.Ioc_subset_Ioc_left zero_le))
      ((hD_int_s₂.mono_set (Set.Ioc_subset_Ioc_left zero_le)).const_mul (2 * L_b + L_σ ^ 2))
      hae_le
  have hgr := le_mul_exp_of_continuousOn_integral_sub_le_real t.coe_nonneg hD_cont hineq
  have hD0 : D 0 = ∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P := by
    dsimp only [D, Z]; rw [Real.toNNReal_zero]
    exact integral_congr_ae (by
      filter_upwards [hX.zero_ae_eq hW_cont, hY.zero_ae_eq hW_cont] with ω hx hy
      simp only [Pi.sub_apply, hx, hy])
  simpa only [D, Z, Pi.sub_apply, Real.toNNReal_coe] using
    hgr.trans_eq (congrArg (Real.exp ((2 * L_b + L_σ ^ 2) * (t : ℝ)) * ·)
      (by simpa only [D, Z, Pi.sub_apply, Real.toNNReal_zero] using hD0))

/-- **Horizon pathwise uniqueness** for time-dependent Lipschitz Itô SDEs (without requiring
cross-orthogonality of the driving Brownian motions): if `b` and `σ` are spatially Lipschitz on
`[0, T]` and `X₀ =ᵐ[P] Y₀`, then `∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = Y t ω`. -/
theorem IsTimeDependentItoSDESolution.ae_eq_on_Icc_of_ae_eq_init
    {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X₀ Y₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : IsTimeDependentItoSDESolution ℱ W P hW b σ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY : IsTimeDependentItoSDESolution ℱ W P hW b σ Y Y₀)
    {T : ℝ≥0} {L_b L_σ : ℝ}
    (hb_lip : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, ‖b t x - b t y‖ ≤ L_b * ‖x - y‖)
    (hσ_lip : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, ‖σ t x - σ t y‖ ≤ L_σ * ‖x - y‖)
    (hX₀ : X₀ =ᵐ[P] Y₀) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = Y t ω := by
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := X - Y
  let a_diff : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) :=
    fun s ω ↦ b (s : ℝ) (X s ω) - b (s : ℝ) (Y s ω)
  let d_diff : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) :=
    fun j s ω ↦ matrixColVec (σ (s : ℝ) (X s ω)) j - matrixColVec (σ (s : ℝ) (Y s ω)) j
  have hZ : IsVectorMultiItoProcess ℱ W P hW Z (X₀ - Y₀) a_diff d_diff :=
    hX.isVectorMultiItoProcess.sub hW_cont hY.isVectorMultiItoProcess
  let L_b' : ℝ := max 0 L_b
  have ha_le (s : ℝ≥0) (hs : s ≤ T) :
      ∫ p, ‖a_diff p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ≤
        L_b' ^ 2 * (∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) + 0 := by
    rw [add_zero, ← integral_const_mul]
    have ha_lp := (forall_brownianIntegrable_ofLp_iff.mp
      fun i ↦ (hZ i).brownianIntegrable_drift).2 s
    have hZ_lp := hZ.memLp_timeMeasure hW_cont s
    refine integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm ha_lp.aestronglyMeasurable).mp ha_lp)
      (((memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).mp hZ_lp).const_mul _) ?_
    filter_upwards [ae_fst_le_timeMeasure_prod P s] with p hp
    have hp_Icc : (p.1 : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
      ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr (hp.trans hs)⟩
    have hlip := (hb_lip (p.1 : ℝ) hp_Icc (X p.1 p.2) (Y p.1 p.2)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 L_b) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq (mul_pow _ _ _)
  have hd_le (s : ℝ≥0) (hs : s ≤ T) :
      ∑ j : Fin d, ∫ p, ‖d_diff j p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ≤
        L_σ ^ 2 * (∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) + 0 := by
    rw [add_zero]
    have hd_int (j : Fin d) :
        Integrable (fun p : ℝ≥0 × Ω ↦ ‖d_diff j p.1 p.2‖ ^ 2) ((timeMeasure s).prod P) := by
      have hj := (forall_brownianIntegrable_ofLp_iff.mp
        fun i ↦ (hZ i).brownianIntegrable_diff j).2 s
      exact (memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).mp hj
    have hZ_lp := hZ.memLp_timeMeasure hW_cont s
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hd_int j, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum Finset.univ fun j _ ↦ hd_int j)
      (((memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).mp hZ_lp).const_mul _) ?_
    filter_upwards [ae_fst_le_timeMeasure_prod P s] with p hp
    have hp_Icc : (p.1 : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
      ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr (hp.trans hs)⟩
    exact sum_norm_matrixColVec_sub_sq_le_of_frobenius_lip (hσ_lip (p.1 : ℝ) hp_Icc)
      (X p.1 p.2) (Y p.1 p.2)
  have hbound := (vector_ito_prod_l2_bounds hW_cont hZ ha_le hd_le).1
  let K : ℝ := 3 * (T : ℝ) * L_b' ^ 2 + 3 * (d : ℝ) * L_σ ^ 2
  have hinit0 : ∫ ω, ‖(X₀ - Y₀) ω‖ ^ 2 ∂P = 0 := by
    rw [integral_congr_ae (hX₀.mono fun _ hω ↦ by simp [Pi.sub_apply, hω] :
        (fun ω ↦ ‖(X₀ - Y₀) ω‖ ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ)), integral_zero]
  have hpt (t : ℝ≥0) (ht : t ≤ T) : X t =ᵐ[P] Y t := by
    have hgr_t := vector_ito_gronwall_of_prod_bound hW_cont hZ 0 (by positivity : 0 ≤ K)
      (fun s hsT ↦ by have h1 := hbound s hsT; rw [hinit0] at h1; dsimp only [K]; linarith) ht
    rw [zero_mul] at hgr_t
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm (hZ.memLp t).aestronglyMeasurable).mp
        (hZ.memLp t))).mp (le_antisymm hgr_t (integral_nonneg fun _ ↦ sq_nonneg _))] with ω hω
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
  filter_upwards [hX.ae_continuous, hY.ae_continuous,
    (ae_ball_iff hDc).mpr fun t _ ↦ hpt t.1 t.2.2] with ω hcX hcY hDeq t ht
  have heq : (fun s : Set.Icc (0 : ℝ≥0) T ↦ X s.1 ω) =
      fun s : Set.Icc (0 : ℝ≥0) T ↦ Y s.1 ω :=
    Continuous.ext_on hDd (hcX.comp continuous_subtype_val) (hcY.comp continuous_subtype_val) hDeq
  exact congrFun heq ⟨t, zero_le, ht⟩

/-- **Global pathwise uniqueness up to indistinguishability** for time-dependent locally
Lipschitz Itô SDEs (without requiring cross-orthogonality of the driving Brownian motions): if
on every compact horizon `[0, T]` both `b` and `σ` are spatially Lipschitz and `X₀ =ᵐ[P] Y₀`, then
`X ≡ᵐ[P] Y`. -/
theorem IsTimeDependentItoSDESolution.indist_of_ae_eq_init
    {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X₀ Y₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : IsTimeDependentItoSDESolution ℱ W P hW b σ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY : IsTimeDependentItoSDESolution ℱ W P hW b σ Y Y₀)
    (h_lip : ∀ T : ℝ≥0, ∃ L_b L_σ : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, ‖b t x - b t y‖ ≤ L_b * ‖x - y‖) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, ‖σ t x - σ t y‖ ≤ L_σ * ‖x - y‖))
    (hX₀ : X₀ =ᵐ[P] Y₀) :
    X ≡ᵐ[P] Y := by
  refine (indist_iff_forall_ae_eq hX.ae_continuous hY.ae_continuous).mpr fun T ↦ ?_
  obtain ⟨L_b, L_σ, hb_lip, hσ_lip⟩ := h_lip T
  filter_upwards [hX.ae_eq_on_Icc_of_ae_eq_init hW_cont hY hb_lip hσ_lip hX₀] with ω hω
  exact hω T le_rfl

private lemma perturbation_prod_integrability_and_bounds
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ₁ σ₂ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X₀ Y₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : IsTimeDependentItoSDESolution ℱ W P hW b₁ σ₁ X X₀)
    (hY : IsTimeDependentItoSDESolution ℱ W P hW b₂ σ₂ Y Y₀)
    {T : ℝ≥0} {L_b L_σ : ℝ}
    (hb₁_lip : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, ‖b₁ t x - b₁ t y‖ ≤ L_b * ‖x - y‖)
    (hσ₁_lip : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, ‖σ₁ t x - σ₁ t y‖ ≤ L_σ * ‖x - y‖)
    (hb₁_meas : ∀ x, Measurable (fun t ↦ b₁ t x))
    (hσ₁_meas : ∀ x, Measurable (fun t ↦ σ₁ t x)) :
    let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := X - Y
    let a_diff : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) :=
      fun s ω ↦ b₁ (s : ℝ) (X s ω) - b₂ (s : ℝ) (Y s ω)
    let d_diff : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) :=
      fun j s ω ↦ matrixColVec (σ₁ (s : ℝ) (X s ω)) j - matrixColVec (σ₂ (s : ℝ) (Y s ω)) j
    (∀ s ≤ T, ∫ p, ‖a_diff p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ≤
      (2 * L_b ^ 2) * (∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) +
        2 * ∫ p, ‖b₁ (p.1 : ℝ) (Y p.1 p.2) - b₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
          ∂((timeMeasure T).prod P)) ∧
      (∀ s ≤ T, ∑ j : Fin d, ∫ p, ‖d_diff j p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ≤
        (2 * L_σ ^ 2) * (∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) +
          2 * ∫ p, ‖σ₁ (p.1 : ℝ) (Y p.1 p.2) - σ₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
            ∂((timeMeasure T).prod P)) := by
  intro Z a_diff d_diff
  have hZ : IsVectorMultiItoProcess ℱ W P hW Z (X₀ - Y₀) a_diff d_diff :=
    hX.isVectorMultiItoProcess.sub hW_cont hY.isVectorMultiItoProcess
  have hXY_lp : MemLp (fun p : ℝ≥0 × Ω ↦ X p.1 p.2 - Y p.1 p.2) 2 ((timeMeasure T).prod P) :=
    (hX.isVectorMultiItoProcess.memLp_timeMeasure hW_cont T).sub
      (hY.isVectorMultiItoProcess.memLp_timeMeasure hW_cont T)
  have hb_err_lp : MemLp (fun p : ℝ≥0 × Ω ↦ b₁ (p.1 : ℝ) (Y p.1 p.2) - b₂ (p.1 : ℝ) (Y p.1 p.2))
      2 ((timeMeasure T).prod P) := by
    refine memLp_two_euclidean_iff.mpr fun i ↦ ?_
    simpa only [WithLp.ofLp_sub, Pi.sub_apply] using
      memLp_sub_caratheodory_real (fun t x ↦ (b₁ t x).ofLp i) (fun t x ↦ (b₂ t x).ofLp i) hXY_lp
        hY.isStronglyPredictable ((hX.brownianIntegrable_drift i).memLp_timeMeasure T)
        ((hY.brownianIntegrable_drift i).memLp_timeMeasure T)
        (fun x ↦ ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable).comp (hb₁_meas x))
        fun t ht x y ↦ (PiLp.norm_apply_le (b₁ t x - b₁ t y) i).trans (hb₁_lip t ht x y)
  have hb_err_int_T : Integrable (fun p : ℝ≥0 × Ω ↦
      ‖b₁ (p.1 : ℝ) (Y p.1 p.2) - b₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2) ((timeMeasure T).prod P) :=
    (memLp_two_iff_integrable_sq_norm hb_err_lp.aestronglyMeasurable).mp hb_err_lp
  have hσ_err_lp : MemLp (fun p : ℝ≥0 × Ω ↦ σ₁ (p.1 : ℝ) (Y p.1 p.2) - σ₂ (p.1 : ℝ) (Y p.1 p.2))
      2 ((timeMeasure T).prod P) := by
    refine memLp_matrix_of_entries fun i j ↦ ?_
    simpa only [Matrix.sub_apply] using
      memLp_sub_caratheodory_real (fun t x ↦ σ₁ t x i j) (fun t x ↦ σ₂ t x i j) hXY_lp
        hY.isStronglyPredictable ((hX.brownianIntegrable_diff j i).memLp_timeMeasure T)
        ((hY.brownianIntegrable_diff j i).memLp_timeMeasure T)
        (fun x ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hσ₁_meas x)))
        fun t ht x y ↦ (abs_matrix_entry_le_frobenius (σ₁ t x - σ₁ t y) i j).trans
          (hσ₁_lip t ht x y)
  have hσ_err_int_T : Integrable (fun p : ℝ≥0 × Ω ↦
      ‖σ₁ (p.1 : ℝ) (Y p.1 p.2) - σ₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2) ((timeMeasure T).prod P) :=
    (memLp_two_iff_integrable_sq_norm hσ_err_lp.aestronglyMeasurable).mp hσ_err_lp
  have hZ_int (s : ℝ≥0) : Integrable (fun p : ℝ≥0 × Ω ↦ ‖(X - Y) p.1 p.2‖ ^ 2)
      ((timeMeasure s).prod P) :=
    (memLp_two_iff_integrable_sq_norm (hZ.memLp_timeMeasure hW_cont s).aestronglyMeasurable).mp
      (hZ.memLp_timeMeasure hW_cont s)
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have ha_lp := (forall_brownianIntegrable_ofLp_iff.mp
      fun i ↦ (hZ i).brownianIntegrable_drift).2 s
    have ha_int : Integrable
        (fun p : ℝ≥0 × Ω ↦ ‖b₁ (p.1 : ℝ) (X p.1 p.2) - b₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2)
        ((timeMeasure s).prod P) :=
      (memLp_two_iff_integrable_sq_norm ha_lp.aestronglyMeasurable).mp ha_lp
    exact integral_sub_sq_le_two_lip_add_err hs hb₁_lip (hZ_int s) ha_int hb_err_int_T
  · have hd_int (j : Fin d) :
        Integrable (fun p : ℝ≥0 × Ω ↦ ‖d_diff j p.1 p.2‖ ^ 2) ((timeMeasure s).prod P) := by
      have hj := (forall_brownianIntegrable_ofLp_iff.mp
        fun i ↦ (hZ i).brownianIntegrable_diff j).2 s
      exact (memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).mp hj
    have hσ_int : Integrable
        (fun p : ℝ≥0 × Ω ↦ ‖σ₁ (p.1 : ℝ) (X p.1 p.2) - σ₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2)
        ((timeMeasure s).prod P) :=
      (integrable_finsetSum Finset.univ fun j _ ↦ hd_int j).congr (.of_forall fun p ↦
        (frobenius_norm_sub_sq_eq_sum_norm_matrixColVec_sub_sq _ _).symm)
    have hσ_eq : (∑ j : Fin d, ∫ p, ‖d_diff j p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) =
        ∫ p, ‖σ₁ (p.1 : ℝ) (X p.1 p.2) - σ₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
          ∂((timeMeasure s).prod P) := by
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hd_int j]
      exact integral_congr_ae (.of_forall fun p ↦
        (frobenius_norm_sub_sq_eq_sum_norm_matrixColVec_sub_sq _ _).symm)
    rw [hσ_eq]; exact integral_sub_sq_le_two_lip_add_err hs hσ₁_lip (hZ_int s) hσ_int hσ_err_int_T

/-- **Pointwise $L^2$ perturbation Grönwall bound** comparing solutions `X` of `(b₁, σ₁, X₀)` and
`Y` of `(b₂, σ₂, Y₀)` when `(b₁, σ₁)` is spatially Lipschitz and time-measurable on `[0, T]`
(without requiring cross-orthogonality of the driving Brownian motions). -/
theorem IsTimeDependentItoSDESolution.perturbation_integral_norm_sq_le_on
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ₁ σ₂ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X₀ Y₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : IsTimeDependentItoSDESolution ℱ W P hW b₁ σ₁ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY : IsTimeDependentItoSDESolution ℱ W P hW b₂ σ₂ Y Y₀)
    {T : ℝ≥0} {L_b L_σ : ℝ}
    (hb₁_lip : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, ‖b₁ t x - b₁ t y‖ ≤ L_b * ‖x - y‖)
    (hσ₁_lip : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, ‖σ₁ t x - σ₁ t y‖ ≤ L_σ * ‖x - y‖)
    (hb₁_meas : ∀ x, Measurable (fun t ↦ b₁ t x))
    (hσ₁_meas : ∀ x, Measurable (fun t ↦ σ₁ t x))
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂P ≤
      (3 * (∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P) +
        6 * (T : ℝ) * (∫ p, ‖b₁ (p.1 : ℝ) (Y p.1 p.2) - b₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
          ∂((timeMeasure T).prod P)) +
        6 * (d : ℝ) * (∫ p, ‖σ₁ (p.1 : ℝ) (Y p.1 p.2) - σ₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
          ∂((timeMeasure T).prod P))) *
        Real.exp ((6 * (T : ℝ) * L_b ^ 2 + 6 * (d : ℝ) * L_σ ^ 2) * (t : ℝ)) := by
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := X - Y
  let a_diff : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) :=
    fun s ω ↦ b₁ (s : ℝ) (X s ω) - b₂ (s : ℝ) (Y s ω)
  let d_diff : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) :=
    fun j s ω ↦ matrixColVec (σ₁ (s : ℝ) (X s ω)) j - matrixColVec (σ₂ (s : ℝ) (Y s ω)) j
  have hZ : IsVectorMultiItoProcess ℱ W P hW Z (X₀ - Y₀) a_diff d_diff :=
    hX.isVectorMultiItoProcess.sub hW_cont hY.isVectorMultiItoProcess
  obtain ⟨ha_le, hd_le⟩ := perturbation_prod_integrability_and_bounds hW_cont hX hY
    hb₁_lip hσ₁_lip hb₁_meas hσ₁_meas
  have hbound := (vector_ito_prod_l2_bounds hW_cont hZ ha_le hd_le).1
  let K : ℝ := 6 * (T : ℝ) * L_b ^ 2 + 6 * (d : ℝ) * L_σ ^ 2
  let c₀ : ℝ := 3 * (∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P) +
    6 * (T : ℝ) * (∫ p, ‖b₁ (p.1 : ℝ) (Y p.1 p.2) - b₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
      ∂((timeMeasure T).prod P)) +
    6 * (d : ℝ) * (∫ p, ‖σ₁ (p.1 : ℝ) (Y p.1 p.2) - σ₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
      ∂((timeMeasure T).prod P))
  exact vector_ito_gronwall_of_prod_bound hW_cont hZ c₀ (by positivity : 0 ≤ K)
    (fun s hsT ↦ (hbound s hsT).trans_eq (by dsimp only [c₀, K, Pi.sub_apply]; ring)) ht

/-- **Maximal $L^2$ perturbation Grönwall bound** on `[0, T]` comparing solutions `X` of
`(b₁, σ₁, X₀)` and `Y` of `(b₂, σ₂, Y₀)` in running supremum norm. -/
theorem IsTimeDependentItoSDESolution.perturbation_integral_sq_sSup_norm_le_on
    {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ₁ σ₂ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {X₀ Y₀ : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : IsTimeDependentItoSDESolution ℱ W P hW b₁ σ₁ X X₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hY : IsTimeDependentItoSDESolution ℱ W P hW b₂ σ₂ Y Y₀)
    {T : ℝ≥0} {L_b L_σ : ℝ}
    (hb₁_lip : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, ‖b₁ t x - b₁ t y‖ ≤ L_b * ‖x - y‖)
    (hσ₁_lip : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x y, ‖σ₁ t x - σ₁ t y‖ ≤ L_σ * ‖x - y‖)
    (hb₁_meas : ∀ x, Measurable (fun t ↦ b₁ t x))
    (hσ₁_meas : ∀ x, Measurable (fun t ↦ σ₁ t x)) :
    let K : ℝ := 6 * (T : ℝ) * L_b ^ 2 + 6 * (d : ℝ) * L_σ ^ 2
    let M : ℝ := 6 * (T : ℝ) * L_b ^ 2 + 24 * (d : ℝ) * L_σ ^ 2
    ∫ ω, (sSup ((fun s ↦ ‖X s ω - Y s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
      (3 * (∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P) +
        6 * (T : ℝ) * (∫ p, ‖b₁ (p.1 : ℝ) (Y p.1 p.2) - b₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
          ∂((timeMeasure T).prod P)) +
        24 * (d : ℝ) * (∫ p, ‖σ₁ (p.1 : ℝ) (Y p.1 p.2) - σ₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
          ∂((timeMeasure T).prod P))) *
        (1 + M * (T : ℝ) * Real.exp (K * (T : ℝ))) := by
  intro K M
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := X - Y
  let a_diff : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) :=
    fun s ω ↦ b₁ (s : ℝ) (X s ω) - b₂ (s : ℝ) (Y s ω)
  let d_diff : Fin d → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) :=
    fun j s ω ↦ matrixColVec (σ₁ (s : ℝ) (X s ω)) j - matrixColVec (σ₂ (s : ℝ) (Y s ω)) j
  have hZ : IsVectorMultiItoProcess ℱ W P hW Z (X₀ - Y₀) a_diff d_diff :=
    hX.isVectorMultiItoProcess.sub hW_cont hY.isVectorMultiItoProcess
  obtain ⟨ha_le, hd_le⟩ := perturbation_prod_integrability_and_bounds hW_cont hX hY
    hb₁_lip hσ₁_lip hb₁_meas hσ₁_meas
  have hsup := (vector_ito_prod_l2_bounds hW_cont hZ ha_le hd_le).2
  let E_sup : ℝ := 3 * (∫ ω, ‖X₀ ω - Y₀ ω‖ ^ 2 ∂P) +
    6 * (T : ℝ) * (∫ p, ‖b₁ (p.1 : ℝ) (Y p.1 p.2) - b₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
      ∂((timeMeasure T).prod P)) +
    24 * (d : ℝ) * (∫ p, ‖σ₁ (p.1 : ℝ) (Y p.1 p.2) - σ₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
      ∂((timeMeasure T).prod P))
  have hK_nn : 0 ≤ K := by positivity
  have hM_nn : 0 ≤ M := by positivity
  have hσ0 : 0 ≤ ∫ p, ‖σ₁ (p.1 : ℝ) (Y p.1 p.2) - σ₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
      ∂((timeMeasure T).prod P) := integral_nonneg fun _ ↦ sq_nonneg _
  have hEsup_nn : 0 ≤ E_sup := add_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)))
    (mul_nonneg (by positivity) hσ0)
  have hZ_tm : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Z p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) :=
    (memLp_two_iff_integrable_sq_norm
      (hZ.memLp_timeMeasure hW_cont T).aestronglyMeasurable).mp (hZ.memLp_timeMeasure hW_cont T)
  have hZ_prod_le : ∫ p, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
      E_sup * Real.exp (K * (T : ℝ)) * (T : ℝ) := by
    rw [integral_prod _ hZ_tm]
    calc ∫ s, (∫ ω, ‖Z s ω‖ ^ 2 ∂P) ∂(timeMeasure T)
        ≤ ∫ _s, E_sup * Real.exp (K * (T : ℝ)) ∂(timeMeasure T) := by
          refine integral_mono_ae hZ_tm.integral_prod_left (integrable_const _) ?_
          rw [timeMeasure_eq_nnvolume_restrict]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hgr := hX.perturbation_integral_norm_sq_le_on hW_cont hY
            hb₁_lip hσ₁_lip hb₁_meas hσ₁_meas hs.2
          have hexp : Real.exp (K * (s : ℝ)) ≤ Real.exp (K * (T : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2) hK_nn)
          exact hgr.trans (mul_le_mul (by dsimp only [E_sup]; nlinarith) hexp
            (Real.exp_pos _).le hEsup_nn)
      _ = E_sup * Real.exp (K * (T : ℝ)) * (T : ℝ) := by
          rw [integral_const, smul_eq_mul, Measure.real, timeMeasure_univ,
            ENNReal.coe_toReal, mul_comm]
  have hmul := mul_le_mul_of_nonneg_left hZ_prod_le hM_nn
  dsimp only [Z, Pi.sub_apply, E_sup, M] at hsup hmul ⊢; nlinarith

end SynchronousCoupling

/-! ### 4. Domain-Authentic Positive and Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

private lemma isBoundedSpatialC2On_sin_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (v : F) (hv : ‖v‖ ≤ 1) {c : ℝ → ℝ} (hc : ∀ t ∈ Set.Icc (0 : ℝ) T, |c t| ≤ 1) (w : ℝ → F) :
    IsBoundedSpatialC2On T (fun t x ↦ (c t * Real.sin (L x)) • v + w t) 1 1 := by
  let Φ : ℝ →L[ℝ] (E →L[ℝ] F) := LinearMap.mkContinuous
    { toFun := fun r ↦ (r • L).smulRight v
      map_add' := fun r s ↦ by ext u; simp [add_smul]
      map_smul' := fun a r ↦ by ext u; simp [smul_smul, mul_assoc] } 1 fun r ↦ by
    rw [one_mul, Real.norm_eq_abs]
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg r) fun u ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul]
    calc |r| * |L u| * ‖v‖ ≤ |r| * (1 * ‖u‖) * 1 := by
          gcongr; exact (L.le_opNorm u).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg u))
      _ = |r| * ‖u‖ := by ring
  have hΦ_norm : ‖Φ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hfderiv (t : ℝ) : fderiv ℝ (fun x ↦ (c t * Real.sin (L x)) • v + w t) =
      fun x ↦ Φ (c t * Real.cos (L x)) := by
    ext x u
    have hd : HasFDerivAt (fun y ↦ (c t * Real.sin (L y)) • v + w t)
        (Φ (c t * Real.cos (L x))) x := by
      have h1 := ((Real.hasDerivAt_sin (L x)).comp_hasFDerivAt x L.hasFDerivAt).const_mul (c t)
      refine ((h1.smul_const v).add_const (w t)).congr_fderiv ?_
      ext y; simp [Φ, ContinuousLinearMap.smulRight_apply, mul_assoc]
    rw [hd.fderiv]
  refine ⟨fun t _ ↦ ((contDiff_const.mul (Real.contDiff_sin.comp L.contDiff)).smul
    contDiff_const).add contDiff_const, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · rw [hfderiv]; refine (Φ.le_opNorm _).trans ?_
    have h1 := hc t ht; have h2 := Real.abs_cos_le_one (L x)
    rw [Real.norm_eq_abs, abs_mul]
    calc ‖Φ‖ * (|c t| * |Real.cos (L x)|) ≤ 1 * (1 * 1) := by gcongr
      _ = 1 := by norm_num
  · have h1 := hc t ht; have h2 := Real.abs_sin_le_one (L x)
    rw [hfderiv]
    have hd2 : HasFDerivAt (fun y ↦ Φ (c t * Real.cos (L y)))
        (Φ.comp ((c t * (-Real.sin (L x))) • L)) x := by
      have h := ((Real.hasDerivAt_cos (L x)).comp_hasFDerivAt x L.hasFDerivAt).const_mul (c t)
      rw [smul_smul] at h; exact Φ.hasFDerivAt.comp x h
    rw [hd2.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
    calc ‖Φ‖ * (|c t| * |Real.sin (L x)| * ‖L‖) ≤ 1 * (1 * 1 * 1) := by gcongr
      _ = 1 := by norm_num

private lemma brownianIntegrable_deterministic_of_bound (κ : Type*) [Fintype κ]
    {f : ℝ≥0 → ℝ} (hf_cont : Continuous f) {K : ℝ} (hf_bdd : ∀ t, |f t| ≤ K) :
    BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (fun t _ ↦ f t) :=
  brownianIntegrable_of_bound
    (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ hf_cont)
    (fun t _ ↦ hf_bdd t)

private lemma isMultiItoProcess_det_ito_sum {κ : Type*} [Fintype κ]
    {a_det : ℝ≥0 → ℝ} (ha_cont : Continuous a_det) {Ka : ℝ} (ha_bdd : ∀ t, |a_det t| ≤ Ka)
    {b_det : κ → ℝ≥0 → ℝ} (hb_cont : ∀ j, Continuous (b_det j))
    {Kb : ℝ} (hb_bdd : ∀ j t, |b_det j t| ≤ Kb) :
    let ℱ := multiWienerFiltration κ
    let W := multiWienerCoord (κ := κ)
    let P := multiWienerMeasure κ
    let hW := fun k : κ ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
    let X : ℝ≥0 → MultiWienerSpace κ → ℝ := fun t ω ↦
      (∫ s in Set.Ioc 0 t, a_det s ∂nnvolume) +
        ∑ j : κ, (hW j).itoIntegral (fun s _ ↦ b_det j s) t ω
    IsMultiItoProcess ℱ W P hW X 0 (fun s _ ↦ a_det s) (fun j s _ ↦ b_det j s) := by
  intro ℱ W P hW X
  have hW_cont : ∀ j : κ, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  have ha_bi := brownianIntegrable_deterministic_of_bound κ ha_cont ha_bdd
  have hb_bi (j : κ) := brownianIntegrable_deterministic_of_bound κ (hb_cont j) (hb_bdd j)
  have ha_int_cont : Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, a_det s ∂nnvolume) :=
    continuous_integral_Ioc_of_forall_integrable fun _ ↦
      ha_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have ha_pred : IsStronglyPredictable ℱ (fun t _ ↦ ∫ s in Set.Ioc 0 t, a_det s ∂nnvolume) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ ha_int_cont
  have hX_pred : IsStronglyPredictable ℱ X := by
    let _ : MeasurableSpace (ℝ≥0 × MultiWienerSpace κ) := ℱ.predictable
    refine ha_pred.add ?_
    rw [IsStronglyPredictable, show (Function.uncurry fun t ω ↦
        ∑ j : κ, (hW j).itoIntegral (fun s _ ↦ b_det j s) t ω) =
        ∑ j : κ, Function.uncurry ((hW j).itoIntegral (fun s _ ↦ b_det j s)) by ext ⟨t, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
      (hW j).isStronglyPredictable_itoIntegral (hW_cont j) (hb_bi j)
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    filter_upwards [ae_all_iff.mpr fun j : κ ↦
      (hW j).ae_continuous_itoIntegral (hW_cont j) (hb_bi j)] with ω hω
    exact ha_int_cont.add (continuous_finsetSum Finset.univ fun j _ ↦ hω j)
  rw [isMultiItoProcess_iff]
  exact ⟨stronglyMeasurable_zero, memLp_const 0, hX_pred, hX_cont,
    fun t ↦ (memLp_const _).add (memLp_finsetSum Finset.univ fun j _ ↦
      (hW j).memLp_itoIntegral (hW_cont j) (hb_bi j) t),
    ha_bi, hb_bi, fun t ↦ .of_forall fun ω ↦ by simp only [X, Pi.zero_apply, zero_add]⟩

/-- **Nonlinear time-dependent 2D positive witness**: on `MultiWienerSpace (Fin 2)` with
state space `EuclideanSpace ℝ (Fin 2)`, the time-dependent nonlinear SDE
$dX^{(0)}_t = \cos(t)\sin(X^{(1)}_t)\,dt + \cos(t)\,dW^{(0)}_t + \sin(X^{(1)}_t)\,dW^{(1)}_t$,
$dX^{(1)}_t = 1\,dt$, $X_0 = 0$, and its drift-perturbed counterpart with shift $(\varepsilon, 0)$
both admit explicit strong $L^2$ solutions `X, Y`, satisfy `IsBoundedSpatialC2On T · 1 1`, have
exact separation $\mathbb{E}[\|X_t - Y_t\|^2] = \varepsilon^2 t^2$, and obey the perturbation
Grönwall bound for all $t \le T$. -/
theorem exists_timeDependentItoSDESolution_perturbation_fin_two
    (T : ℝ≥0) (ε : ℝ) :
    let ℱ := multiWienerFiltration (Fin 2)
    let W := multiWienerCoord (κ := Fin 2)
    let P := multiWienerMeasure (Fin 2)
    let hW := fun k : Fin 2 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) k
    let b₁ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t x ↦ WithLp.toLp 2 ![Real.cos t * Real.sin (x.ofLp 1), 1]
    let σ₁ : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t x ↦ !![Real.cos t, Real.sin (x.ofLp 1); 0, 0]
    let b₂ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t x ↦ WithLp.toLp 2 ![Real.cos t * Real.sin (x.ofLp 1) + ε, 1]
    ∃ X Y : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsTimeDependentItoSDESolution ℱ W P hW b₁ σ₁ X 0 ∧
      IsTimeDependentItoSDESolution ℱ W P hW b₂ σ₁ Y 0 ∧
      IsBoundedSpatialC2On (T : ℝ) b₁ 1 1 ∧
      IsBoundedSpatialC2On (T : ℝ) σ₁ 1 1 ∧
      (∀ t ≤ T, ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂P = ε ^ 2 * (t : ℝ) ^ 2 ∧
        ∫ ω, ‖X t ω - Y t ω‖ ^ 2 ∂P ≤
          6 * (T : ℝ) ^ 2 * ε ^ 2 * Real.exp ((6 * (T : ℝ) + 12) * (t : ℝ))) := by
  intro ℱ W P hW b₁ σ₁ b₂
  have hW_cont : ∀ k : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  let σ_det : Fin 2 → ℝ≥0 → ℝ :=
    Fin.cons (fun s ↦ Real.cos (s : ℝ)) (Fin.cons (fun s ↦ Real.sin (s : ℝ)) finZeroElim)
  let X₀_c (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
    (∫ s in Set.Ioc 0 t, Real.cos (s : ℝ) * Real.sin (s : ℝ) ∂nnvolume) +
      ∑ j : Fin 2, (hW j).itoIntegral (fun s _ ↦ σ_det j s) t ω
  let X : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t ω ↦ WithLp.toLp 2 ![X₀_c t ω, (t : ℝ)]
  let Y : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t ω ↦ WithLp.toLp 2 ![X₀_c t ω + ε * (t : ℝ), (t : ℝ)]
  have hcont_cs : Continuous (fun s : ℝ≥0 ↦ Real.cos (s : ℝ) * Real.sin (s : ℝ)) := by fun_prop
  have hbdd_cs (s : ℝ≥0) : |Real.cos (s : ℝ) * Real.sin (s : ℝ)| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans
      (by simpa only [one_mul] using Real.abs_sin_le_one (s : ℝ))
  have hσ_cont : ∀ j : Fin 2, Continuous (σ_det j) := fun j ↦ by
    fin_cases j <;> [exact Real.continuous_cos.comp NNReal.continuous_coe;
      exact Real.continuous_sin.comp NNReal.continuous_coe]
  have hσ_bdd : ∀ j (s : ℝ≥0), |σ_det j s| ≤ 1 := fun j s ↦ by
    fin_cases j <;> [exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _]
  have hcoord1 :
      IsMultiItoProcess ℱ W P hW (fun t _ ↦ (t : ℝ)) 0 (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ 0) := by
    have hp := isMultiItoProcess_det_ito_sum (κ := Fin 2) continuous_const
      (fun _ ↦ by norm_num : ∀ s : ℝ≥0, |(1 : ℝ)| ≤ 1)
      (fun _ ↦ continuous_const) (fun _ _ ↦ by norm_num : ∀ j (s : ℝ≥0), |(0 : ℝ)| ≤ 0)
    have hcongr (t : ℝ≥0) :
        (fun ω ↦ (∫ _ in Set.Ioc 0 t, (1 : ℝ) ∂nnvolume) +
          ∑ j : Fin 2, (hW j).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω) =ᵐ[P] fun _ ↦ (t : ℝ) := by
      filter_upwards [ae_all_iff.mpr fun j : Fin 2 ↦
        ((hW j).itoIntegral_zero_indist (hW_cont j)).ae_eq_eval t] with ω hω
      rw [show (fun (_ : ℝ≥0) (_ : MultiWienerSpace (Fin 2)) ↦ (0 : ℝ)) = 0 from rfl,
        show ∫ _ in Set.Ioc 0 t, (1 : ℝ) ∂nnvolume = (t : ℝ) by
          simpa using setIntegral_Ioc_coe_pow_nnvolume t 0,
        Finset.sum_eq_zero fun j _ ↦ by simpa using hω j, add_zero]
    rw [isMultiItoProcess_iff] at hp ⊢
    refine ⟨hp.1, hp.2.1, StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ NNReal.continuous_coe),
      .of_forall (fun _ ↦ NNReal.continuous_coe), fun t ↦ memLp_const _,
      hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, fun t ↦ (hcongr t).symm.trans (hp.2.2.2.2.2.2.2 t)⟩
  have hz0 : (fun ω : MultiWienerSpace (Fin 2) ↦
      ((0 : MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2)) ω).ofLp 0) = 0 := rfl
  have hz1 : (fun ω : MultiWienerSpace (Fin 2) ↦
      ((0 : MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2)) ω).ofLp 1) = 0 := rfl
  have hsol1 {Z : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2)}
      (hZ1 : ∀ t ω, (Z t ω).ofLp 1 = (t : ℝ))
      {b : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
      (hb1 : ∀ (s : ℝ≥0) ω, (b (s : ℝ) (Z s ω)).ofLp 1 = 1) :
      IsMultiItoProcess ℱ W P hW (fun t ω ↦ (Z t ω).ofLp 1)
        (fun ω ↦ ((0 : MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2)) ω).ofLp 1)
        (fun s ω ↦ (b (s : ℝ) (Z s ω)).ofLp 1)
        (fun j s ω ↦ (matrixColVec (σ₁ (s : ℝ) (Z s ω)) j).ofLp 1) := by
    rw [show (fun t ω ↦ (Z t ω).ofLp 1) = fun (t : ℝ≥0) _ ↦ (t : ℝ) from funext₂ hZ1, hz1,
      show (fun (s : ℝ≥0) ω ↦ (b (s : ℝ) (Z s ω)).ofLp 1) = fun _ _ ↦ 1 from funext₂ hb1,
      show (fun j (s : ℝ≥0) ω ↦ (matrixColVec (σ₁ (s : ℝ) (Z s ω)) j).ofLp 1) =
        fun _ _ _ ↦ 0 by ext j s ω; fin_cases j <;> simp [σ₁]]
    exact hcoord1
  have hX_sol : IsTimeDependentItoSDESolution ℱ W P hW b₁ σ₁ X 0 := by
    intro i; fin_cases i
    · have hp := isMultiItoProcess_det_ito_sum (κ := Fin 2) hcont_cs hbdd_cs hσ_cont hσ_bdd
      dsimp only [Fin.zero_eta, Fin.isValue]
      rw [show (fun (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) ↦ (X t ω).ofLp 0) = X₀_c by ext; rfl,
        hz0, show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) ↦ (b₁ (s : ℝ) (X s ω)).ofLp 0) =
          fun (s : ℝ≥0) _ ↦ Real.cos (s : ℝ) * Real.sin (s : ℝ) by ext s ω; simp [b₁, X],
        show (fun j (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) ↦
          (matrixColVec (σ₁ (s : ℝ) (X s ω)) j).ofLp 0) = fun j s _ ↦ σ_det j s by
          ext j s ω; fin_cases j <;> simp [σ₁, σ_det, X]]
      exact hp
    · exact hsol1 (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [b₁])
  have hY_sol : IsTimeDependentItoSDESolution ℱ W P hW b₂ σ₁ Y 0 := by
    intro i; fin_cases i
    · have hp := isMultiItoProcess_det_ito_sum (κ := Fin 2)
        (a_det := fun s ↦ Real.cos (s : ℝ) * Real.sin (s : ℝ) + ε)
        (hcont_cs.add continuous_const) (Ka := 1 + |ε|)
        (fun s ↦ (abs_add_le _ _).trans (add_le_add_left (hbdd_cs s) _)) hσ_cont hσ_bdd
      have hY_eq : (fun t ω ↦ (Y t ω).ofLp 0) = fun t ω ↦
          (∫ s in Set.Ioc 0 t, (Real.cos (s : ℝ) * Real.sin (s : ℝ) + ε) ∂nnvolume) +
            ∑ j : Fin 2, (hW j).itoIntegral (fun s _ ↦ σ_det j s) t ω := by
        ext t ω
        have hIeps : ∫ _ in Set.Ioc 0 t, ε ∂nnvolume = ε * (t : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, mul_comm]
        simp only [Y, Matrix.cons_val_zero, X₀_c]
        rw [integral_add (hcont_cs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)), hIeps]
        ring
      dsimp only [Fin.zero_eta, Fin.isValue]
      rw [hY_eq, hz0,
        show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) ↦ (b₂ (s : ℝ) (Y s ω)).ofLp 0) =
          fun (s : ℝ≥0) _ ↦ Real.cos (s : ℝ) * Real.sin (s : ℝ) + ε by ext s ω; simp [b₂, Y],
        show (fun j (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) ↦
          (matrixColVec (σ₁ (s : ℝ) (Y s ω)) j).ofLp 0) = fun j s _ ↦ σ_det j s by
          ext j s ω; fin_cases j <;> simp [σ₁, σ_det, Y]]
      exact hp
    · exact hsol1 (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [b₂])
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact PiLp.norm_apply_le x 1
  have hb₁_c2 : IsBoundedSpatialC2On (T : ℝ) b₁ 1 1 := by
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hv : ‖v‖ ≤ 1 := by
      rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.norm_sq_eq]; simp [v, Fin.sum_univ_two]
    rw [show b₁ = fun t x ↦ (Real.cos t * Real.sin (L x)) • v + WithLp.toLp 2 ![0, 1] by
      ext t x i; fin_cases i <;> simp [b₁, v, L]]
    exact isBoundedSpatialC2On_sin_smul L hL v hv (fun t _ ↦ Real.abs_cos_le_one t) _
  have hσ₁_c2 : IsBoundedSpatialC2On (T : ℝ) σ₁ 1 1 := by
    let E₀₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    have hE : ‖E₀₁‖ ≤ 1 := by
      rw [← Real.sqrt_sq (norm_nonneg E₀₁), frobenius_norm_sq_eq_sum_norm_matrixColVec_sq,
        sum_norm_matrixColVec_sq]; simp [E₀₁, Fin.sum_univ_two]
    rw [show σ₁ = fun t x ↦ (1 * Real.sin (L x)) • E₀₁ + !![Real.cos t, 0; 0, 0] by
      ext t x i j; fin_cases i <;> fin_cases j <;> simp [σ₁, E₀₁, L]]
    exact isBoundedSpatialC2On_sin_smul L hL E₀₁ hE (fun _ _ ↦ by norm_num) _
  refine ⟨X, Y, hX_sol, hY_sol, hb₁_c2, hσ₁_c2, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hnorm_sq (ω : MultiWienerSpace (Fin 2)) : ‖X t ω - Y t ω‖ ^ 2 = ε ^ 2 * (t : ℝ) ^ 2 := by
      rw [norm_sq_euclidean_eq_sum, Fin.sum_univ_two]
      simp only [X, Y, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp_rw [hnorm_sq]
    rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  · have hgr := hX_sol.perturbation_integral_norm_sq_le_on hW_cont hY_sol
      (fun _ hs x y ↦ hb₁_c2.lipschitz_spatial hs x y)
      (fun _ hs x y ↦ hσ₁_c2.lipschitz_spatial hs x y)
      (fun x ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr
        fun i ↦ by fin_cases i <;> [exact Real.continuous_cos.measurable.mul_const _;
          exact measurable_const]))
      (fun x ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
        fin_cases i <;> fin_cases j <;>
          first | exact Real.continuous_cos.measurable | exact measurable_const) ht
    have hb_err : ∫ p, ‖b₁ (p.1 : ℝ) (Y p.1 p.2) - b₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
        ∂((timeMeasure T).prod P) = ε ^ 2 * (T : ℝ) := by
      simp_rw [show ∀ p : ℝ≥0 × MultiWienerSpace (Fin 2),
          ‖b₁ (p.1 : ℝ) (Y p.1 p.2) - b₂ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2 = ε ^ 2 from fun p ↦ by
        rw [norm_sq_euclidean_eq_sum, Fin.sum_univ_two]; simp [b₁, b₂]]
      rw [integral_const, smul_eq_mul, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
        timeMeasure_univ, measure_univ, mul_one, ENNReal.coe_toReal, mul_comm]
    have hσ_err : ∫ p, ‖σ₁ (p.1 : ℝ) (Y p.1 p.2) - σ₁ (p.1 : ℝ) (Y p.1 p.2)‖ ^ 2
        ∂((timeMeasure T).prod P) = 0 := by simp
    have h0 : ∫ ω, ‖(0 : MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2)) ω -
        (0 : MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2)) ω‖ ^ 2 ∂P = 0 := by simp
    rw [h0, hb_err, hσ_err] at hgr; refine hgr.trans_eq ?_; norm_num; ring_nf

/-- **Sharpness witness (Peano non-uniqueness)**: when the spatial Lipschitz hypothesis is
dropped, pathwise uniqueness fails on `MultiWienerSpace (Fin 1)`. With drift
$b(t, x) = 3 \max(0, x_0)^{2/3}$ and $\sigma \equiv 0$, both $X_t \equiv 0$ and $Y_t = (t^3)$
are strong $L^2$ solutions starting at $0$, yet `¬ (X ≡ᵐ[P] Y)` and $b$ is not spatially
Lipschitz on $[0, 1]$. -/
theorem exists_timeDependentItoSDESolution_peano_nonuniqueness :
    let ℱ := multiWienerFiltration (Fin 1)
    let W := multiWienerCoord (κ := Fin 1)
    let P := multiWienerMeasure (Fin 1)
    let hW := fun k : Fin 1 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) k
    let b : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 ![3 * Real.rpow (max 0 (x.ofLp 0)) (2 / 3 : ℝ)]
    let σ : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
    ∃ X Y : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1),
      IsTimeDependentItoSDESolution ℱ W P hW b σ X 0 ∧
      IsTimeDependentItoSDESolution ℱ W P hW b σ Y 0 ∧
      ¬ (X ≡ᵐ[P] Y) ∧
      ¬ ∃ L_b : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x y, ‖b t x - b t y‖ ≤ L_b * ‖x - y‖ := by
  intro ℱ W P hW b σ
  let X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let Y : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun t _ ↦ WithLp.toLp 2 ![(t : ℝ) ^ 3]
  have hI0 : (hW 0).itoIntegral (fun _ _ ↦ (0 : ℝ)) ≡ᵐ[P] 0 :=
    (hW 0).itoIntegral_zero_indist (.of_forall (continuous_multiWienerCoord 0))
  have hb0 : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, memLp_const 0⟩
  have hX_sol : IsTimeDependentItoSDESolution ℱ W P hW b σ X 0 := by
    intro i; fin_cases i; rw [isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_zero, memLp_const 0,
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const),
      .of_forall (fun _ ↦ continuous_const), fun _ ↦ memLp_const 0,
      (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦ (b (s : ℝ) (X s ω)).ofLp 0) = 0 by
        ext s ω; simp [b, X]) ▸ hb0,
      fun j ↦ by fin_cases j; exact (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
        (matrixColVec (σ (s : ℝ) (X s ω)) 0).ofLp 0) = 0 by ext s ω; simp [σ]) ▸ hb0,
      fun t ↦ (hI0.ae_eq_eval t).mono fun ω hω ↦ by simp [X, b, σ, hω]⟩
  have hY_sol : IsTimeDependentItoSDESolution ℱ W P hW b σ Y 0 := by
    intro i; fin_cases i; rw [isMultiItoProcess_iff]
    have hpow (s : ℝ≥0) : (b (s : ℝ) (Y s default)).ofLp 0 = 3 * (s : ℝ) ^ 2 := by
      simp only [b, Y, Matrix.cons_val_fin_one, max_eq_right (pow_nonneg s.coe_nonneg 3)]
      change 3 * ((s : ℝ) ^ 3) ^ (2 / 3 : ℝ) = 3 * (s : ℝ) ^ 2
      rw [← Real.rpow_natCast_mul s.coe_nonneg 3 (2 / 3 : ℝ)]; norm_num [Real.rpow_two]
    have hbi_y : BrownianIntegrable ℱ P (fun (s : ℝ≥0) _ ↦ 3 * (s : ℝ) ^ 2) :=
      brownianIntegrable_of_local_bound
        (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
          fun _ ↦ continuous_const.mul (NNReal.continuous_coe.pow 2))
        fun T ↦ ⟨3 * (T : ℝ) ^ 2, fun t ht _ ↦ by rw [abs_of_nonneg (by positivity)]; gcongr⟩
    refine ⟨stronglyMeasurable_zero, memLp_const 0,
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ NNReal.continuous_coe.pow 3),
      .of_forall (fun _ ↦ NNReal.continuous_coe.pow 3), fun _ ↦ memLp_const _,
      (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦ (b (s : ℝ) (Y s ω)).ofLp 0) =
        fun (s : ℝ≥0) _ ↦ 3 * (s : ℝ) ^ 2 by ext s ω; exact hpow s) ▸ hbi_y,
      fun j ↦ by fin_cases j; exact (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
        (matrixColVec (σ (s : ℝ) (Y s ω)) 0).ofLp 0) = 0 by ext s ω; simp [σ]) ▸ hb0,
      fun t ↦ (hI0.ae_eq_eval t).mono fun ω hω ↦ ?_⟩
    have hI : ∫ s in Set.Ioc 0 t, (b (s : ℝ) (Y s ω)).ofLp 0 ∂nnvolume = (t : ℝ) ^ 3 := by
      rw [show (fun s : ℝ≥0 ↦ (b (s : ℝ) (Y s ω)).ofLp 0) = fun s : ℝ≥0 ↦ 3 * (s : ℝ) ^ 2 by
        ext s; exact hpow s, integral_const_mul, setIntegral_Ioc_coe_pow_nnvolume t 2]; ring
    have hsum : ∑ j : Fin 1, (hW j).itoIntegral
        (fun s ω' ↦ (matrixColVec (σ (s : ℝ) (Y s ω')) j).ofLp 0) t ω = 0 := by
      rw [Fin.sum_univ_one]; simpa only [σ, Pi.zero_apply, matrixColVec_zero, WithLp.ofLp_zero]
        using hω
    change (Y t ω).ofLp 0 = (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 +
      (∫ s in Set.Ioc 0 t, (b (s : ℝ) (Y s ω)).ofLp 0 ∂nnvolume) + ∑ j : Fin 1,
      (hW j).itoIntegral (fun s ω' ↦ (matrixColVec (σ (s : ℝ) (Y s ω')) j).ofLp 0) t ω
    rw [WithLp.ofLp_zero, Pi.zero_apply, zero_add, hI, hsum, add_zero]; rfl
  refine ⟨X, Y, hX_sol, hY_sol, fun hind ↦ ?_, fun ⟨L_b, hL⟩ ↦ ?_⟩
  · obtain ⟨ω, hω⟩ := (hind.ae_eq_eval 1).exists
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hω; simp [X, Y] at h0
  · obtain ⟨N, hN⟩ := exists_nat_gt (L_b / 3)
    let r : ℝ := 1 / (N + 1 : ℝ); have hr_pos : 0 < r := by positivity
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![r ^ 3]
    have hlip := hL 0 ⟨le_rfl, zero_le_one⟩ x 0
    have hnx : ‖x - 0‖ = r ^ 3 := by
      rw [sub_zero, ← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq]
      simp [x, Real.norm_eq_abs, abs_of_pos hr_pos, Real.sqrt_sq (pow_nonneg hr_pos.le 3)]
    have hnb : ‖b 0 x - b 0 0‖ = 3 * r ^ 2 := by
      have hpow : Real.rpow (r ^ 3) (2 / 3 : ℝ) = r ^ 2 := by
        change (r ^ 3) ^ (2 / 3 : ℝ) = r ^ 2
        rw [← Real.rpow_natCast_mul hr_pos.le 3 (2 / 3 : ℝ)]; norm_num [Real.rpow_two]
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_one, Fin.isValue, b, x, WithLp.ofLp_sub, WithLp.ofLp_zero,
        Pi.zero_apply, Pi.sub_apply, Matrix.cons_val_fin_one,
        max_eq_right (pow_nonneg hr_pos.le 3), max_self, Real.norm_eq_abs]
      rw [show Real.rpow 0 (2 / 3 : ℝ) = 0 from Real.zero_rpow (by norm_num),
        mul_zero, sub_zero, hpow, abs_of_nonneg (by positivity), Real.sqrt_sq (by positivity)]
    rw [hnx, hnb] at hlip
    have hmul := mul_le_mul_of_nonneg_right hlip (by positivity : 0 ≤ (N + 1 : ℝ) ^ 3)
    have h1 : 3 * r ^ 2 * (N + 1 : ℝ) ^ 3 = 3 * (N + 1 : ℝ) := by dsimp only [r]; field_simp
    have h2 : L_b * r ^ 3 * (N + 1 : ℝ) ^ 3 = L_b := by dsimp only [r]; field_simp
    linarith

end Witnesses

end ProbabilityTheory

end
end
