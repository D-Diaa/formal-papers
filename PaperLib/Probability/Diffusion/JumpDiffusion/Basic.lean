module

public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Jump-Diffusion Generators, Smooth Radial Potentials, and Càdlàg Left-Limit Calculus

Foundational analytical infrastructure for Euclidean jump-diffusion equations driven by Lévy noise:

1. **Nonlocal jump-diffusion generator and coefficient regularity predicates**:
   `jumpDiffusionGenerator`, `IsDissipativeDrift`, `IsLipschitzJumpSDECoeff`,
   `IsBoundedDispersion`, and `IsUniformlyEllipticDispersion`, together with continuity, Borel
   measurability, linear growth, scaling, operator-norm boundedness, and non-degeneracy properties.
2. **Smoothed radial norm** $V_\eta(z) = \sqrt{\|z\|^2 + \eta^2}$ (`smoothedNorm`,
   `smoothedNormGrad`): global $1$-Lipschitz regularity, $C^2$ smoothness for $\eta \neq 0$,
   gradient and Hessian operator-norm bounds, quadratic-form upper bound, and the symmetric
   second-order difference bound for small relative increments $\|u\| \le \|z\| / 2$.
3. **Japanese-bracket fractional Lyapunov potential** $U_m(y) = (\|y\|^2 + 1)^{m/2}$
   (`japaneseBracketPow`): two-sided fractional-moment comparison, global $C^2$ regularity,
   explicit Fréchet derivative, sublinear gradient growth, mean-value increment estimate, uniform
   Hessian and quadratic Taylor remainder bounds for $1 \le m \le 2$, Young-type sub-degree power
   absorption, and dissipative-drift Lyapunov inequality.
4. **Càdlàg left-limit countability and Lebesgue integral invariance**:
   countability of `{t ≥ 0 | pathLeftLim g t ≠ g t}` on second-countable normed spaces, almost
   everywhere equality with respect to Lebesgue measure on $[0, \infty)$, and invariance of Bochner
   set integrals over $[a, b] \subseteq [0, \infty)$.

## Main declarations

- `PaperLib.ProbabilityTheory.jumpDiffusionGenerator`,
  `PaperLib.ProbabilityTheory.IsDissipativeDrift`,
  `PaperLib.ProbabilityTheory.IsLipschitzJumpSDECoeff`,
  `PaperLib.ProbabilityTheory.IsBoundedDispersion`,
  `PaperLib.ProbabilityTheory.IsUniformlyEllipticDispersion`,
  `PaperLib.ProbabilityTheory.IsUniformlyEllipticDispersion.isBoundedDispersion`,
  `PaperLib.ProbabilityTheory.isUniformlyEllipticDispersion_iff_ne_zero`,
  `PaperLib.ProbabilityTheory.not_isUniformlyEllipticDispersion_zero`.
- `PaperLib.ProbabilityTheory.smoothedNorm`, `PaperLib.ProbabilityTheory.smoothedNormGrad`,
  `PaperLib.ProbabilityTheory.abs_smoothedNorm_sub_le`,
  `PaperLib.ProbabilityTheory.div_smoothedNorm_ge`,
  `PaperLib.ProbabilityTheory.contDiff_smoothedNorm`,
  `PaperLib.ProbabilityTheory.hasFDerivAt_smoothedNorm`,
  `PaperLib.ProbabilityTheory.norm_fderiv_smoothedNorm_le_one`,
  `PaperLib.ProbabilityTheory.norm_fderiv_fderiv_smoothedNorm_le`,
  `PaperLib.ProbabilityTheory.fderiv_fderiv_smoothedNorm_apply_self_le`,
  `PaperLib.ProbabilityTheory.smoothedNorm_add_add_sub_two_le`.
- `PaperLib.ProbabilityTheory.japaneseBracketPow`,
  `PaperLib.ProbabilityTheory.norm_rpow_le_japaneseBracketPow`,
  `PaperLib.ProbabilityTheory.japaneseBracketPow_le_mul_one_add_norm_rpow`,
  `PaperLib.ProbabilityTheory.contDiff_japaneseBracketPow`,
  `PaperLib.ProbabilityTheory.fderiv_japaneseBracketPow_apply`,
  `PaperLib.ProbabilityTheory.norm_fderiv_japaneseBracketPow_le`,
  `PaperLib.ProbabilityTheory.abs_japaneseBracketPow_add_sub_le`,
  `PaperLib.ProbabilityTheory.norm_fderiv_fderiv_japaneseBracketPow_le`,
  `PaperLib.ProbabilityTheory.abs_japaneseBracketPow_taylor_le`,
  `PaperLib.ProbabilityTheory.rpow_sub_one_le_mul_japaneseBracketPow_add`,
  `PaperLib.ProbabilityTheory.fderiv_japaneseBracketPow_drift_le`.
- `PaperLib.ProbabilityTheory.countable_pathLeftLim_ne_of_isCadlag`,
  `PaperLib.ProbabilityTheory.ae_restrict_Ici_pathLeftLim_eq_of_isCadlag`,
  `PaperLib.ProbabilityTheory.setIntegral_Icc_comp_pathLeftLim_eq_of_isCadlag`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Jump-diffusion generator and coefficient predicates -/

section GeneratorAndCoeffs

variable {d : ℕ}

/-- Nonlocal jump-diffusion generator acting on `u : EuclideanSpace ℝ (Fin d) → ℝ` at `y`,
combining drift `f`, multiplicative jump dispersion `δ`, and Lévy jump measure `ν` with closed
unit-ball compensator truncation. -/
def jumpDiffusionGenerator
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ z in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
    (u (y + δ y z) - u y -
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
        (fun z' ↦ fderiv ℝ u y (δ y z')) z) ∂ν) +
    fderiv ℝ u y (f y)

theorem jumpDiffusionGenerator_def
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    jumpDiffusionGenerator f δ ν u y =
      (∫ z in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        (u (y + δ y z) - u y -
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator
            (fun z' ↦ fderiv ℝ u y (δ y z')) z) ∂ν) +
        fderiv ℝ u y (f y) := by rfl

@[simp]
theorem jumpDiffusionGenerator_zero_measure
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    jumpDiffusionGenerator f δ 0 u y = fderiv ℝ u y (f y) := by
  simp [jumpDiffusionGenerator_def]

@[simp]
theorem jumpDiffusionGenerator_const
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (c : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    jumpDiffusionGenerator f δ ν (fun _ ↦ c) y = 0 := by
  simp [jumpDiffusionGenerator_def]

/-- One-sided monotonicity (dissipativity) of a drift field `f` on `EuclideanSpace ℝ (Fin d)` with
strictly positive rate `lam > 0`. -/
def IsDissipativeDrift (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < lam ∧ ∀ y₁ y₂ : EuclideanSpace ℝ (Fin d),
    ⟪f y₁ - f y₂, y₁ - y₂⟫_ℝ ≤ -lam * ‖y₁ - y₂‖ ^ 2

theorem isDissipativeDrift_def (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsDissipativeDrift lam f =
      (0 < lam ∧ ∀ y₁ y₂ : EuclideanSpace ℝ (Fin d),
        ⟪f y₁ - f y₂, y₁ - y₂⟫_ℝ ≤ -lam * ‖y₁ - y₂‖ ^ 2) := by rfl

@[grind =]
theorem isDissipativeDrift_iff {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsDissipativeDrift lam f ↔
      0 < lam ∧ ∀ y₁ y₂ : EuclideanSpace ℝ (Fin d),
        ⟪f y₁ - f y₂, y₁ - y₂⟫_ℝ ≤ -lam * ‖y₁ - y₂‖ ^ 2 := Iff.rfl

/-- Positivity of the dissipativity rate `lam`. -/
theorem IsDissipativeDrift.pos {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsDissipativeDrift lam f) : 0 < lam := h.1

/-- Pairwise dissipative inner-product inequality for `f`. -/
theorem IsDissipativeDrift.inner_sub_le {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsDissipativeDrift lam f) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪f y₁ - f y₂, y₁ - y₂⟫_ℝ ≤ -lam * ‖y₁ - y₂‖ ^ 2 := h.2 y₁ y₂

/-- Global Lipschitz regularity of jump-diffusion drift `f` and multiplicative dispersion `δ` with
constants `L_f ≥ 0` and `L_δ ≥ 0`. -/
def IsLipschitzJumpSDECoeff (L_f L_δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    Prop :=
  0 ≤ L_f ∧ 0 ≤ L_δ ∧
    (∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L_f * ‖y₁ - y₂‖) ∧
    (∀ y₁ y₂, ‖δ y₁ - δ y₂‖ ≤ L_δ * ‖y₁ - y₂‖)

theorem isLipschitzJumpSDECoeff_def (L_f L_δ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    IsLipschitzJumpSDECoeff L_f L_δ f δ =
      (0 ≤ L_f ∧ 0 ≤ L_δ ∧
        (∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L_f * ‖y₁ - y₂‖) ∧
        (∀ y₁ y₂, ‖δ y₁ - δ y₂‖ ≤ L_δ * ‖y₁ - y₂‖)) := by rfl

@[grind =]
theorem isLipschitzJumpSDECoeff_iff {L_f L_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))} :
    IsLipschitzJumpSDECoeff L_f L_δ f δ ↔
      0 ≤ L_f ∧ 0 ≤ L_δ ∧
        (∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L_f * ‖y₁ - y₂‖) ∧
        (∀ y₁ y₂, ‖δ y₁ - δ y₂‖ ≤ L_δ * ‖y₁ - y₂‖) := Iff.rfl

/-- Nonnegativity of the drift Lipschitz constant `L_f`. -/
theorem IsLipschitzJumpSDECoeff.drift_lip_nonneg {L_f L_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsLipschitzJumpSDECoeff L_f L_δ f δ) : 0 ≤ L_f := h.1

/-- Nonnegativity of the dispersion Lipschitz constant `L_δ`. -/
theorem IsLipschitzJumpSDECoeff.dispersion_lip_nonneg {L_f L_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsLipschitzJumpSDECoeff L_f L_δ f δ) : 0 ≤ L_δ := h.2.1

/-- Global Lipschitz bound on the drift `f`. -/
theorem IsLipschitzJumpSDECoeff.norm_drift_sub_le {L_f L_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsLipschitzJumpSDECoeff L_f L_δ f δ) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖f y₁ - f y₂‖ ≤ L_f * ‖y₁ - y₂‖ := h.2.2.1 y₁ y₂

/-- Global operator-norm Lipschitz bound on the dispersion `δ`. -/
theorem IsLipschitzJumpSDECoeff.norm_dispersion_sub_le {L_f L_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsLipschitzJumpSDECoeff L_f L_δ f δ) (y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖δ y₁ - δ y₂‖ ≤ L_δ * ‖y₁ - y₂‖ := h.2.2.2 y₁ y₂

/-- A Lipschitz jump-SDE drift is continuous. -/
theorem IsLipschitzJumpSDECoeff.continuous_drift {L_f L_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsLipschitzJumpSDECoeff L_f L_δ f δ) : Continuous f :=
  ((lipschitzWith_iff_norm_sub_le (C := Real.toNNReal L_f)).mpr fun y₁ y₂ ↦ by
    rw [Real.coe_toNNReal L_f h.1]; exact h.2.2.1 y₁ y₂).continuous

/-- A Lipschitz jump-SDE dispersion is continuous in operator norm. -/
theorem IsLipschitzJumpSDECoeff.continuous_dispersion {L_f L_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsLipschitzJumpSDECoeff L_f L_δ f δ) : Continuous δ :=
  ((lipschitzWith_iff_norm_sub_le (C := Real.toNNReal L_δ)).mpr fun y₁ y₂ ↦ by
    rw [Real.coe_toNNReal L_δ h.2.1]; exact h.2.2.2 y₁ y₂).continuous

/-- A Lipschitz jump-SDE drift is Borel measurable. -/
theorem IsLipschitzJumpSDECoeff.measurable_drift {L_f L_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsLipschitzJumpSDECoeff L_f L_δ f δ) : Measurable f :=
  h.continuous_drift.measurable

/-- A Lipschitz jump-SDE dispersion is Borel measurable with respect to the operator-norm Borel
$\sigma$-algebra. -/
theorem IsLipschitzJumpSDECoeff.measurable_dispersion {L_f L_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsLipschitzJumpSDECoeff L_f L_δ f δ) : Measurable δ :=
  h.continuous_dispersion.measurable

/-- Linear growth bound `‖f y‖ ≤ (‖f 0‖ + L_f) * (1 + ‖y‖)` deduced from Lipschitz regularity. -/
theorem IsLipschitzJumpSDECoeff.linear_growth_drift {L_f L_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsLipschitzJumpSDECoeff L_f L_δ f δ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖f y‖ ≤ (‖f 0‖ + L_f) * (1 + ‖y‖) := by
  have hsub : ‖f y‖ ≤ ‖f 0‖ + L_f * ‖y‖ := by
    calc ‖f y‖ = ‖f 0 + (f y - f 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖f 0‖ + ‖f y - f 0‖ := norm_add_le _ _
      _ ≤ ‖f 0‖ + L_f * ‖y‖ := by simpa using add_le_add_left (h.2.2.1 y 0) ‖f 0‖
  have hprod : 0 ≤ ‖f 0‖ * ‖y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  linarith [h.1]

/-- Nonnegative scalar rescaling `(a • f, b • δ)` preserves `IsLipschitzJumpSDECoeff` with constants
`(a * L_f, b * L_δ)`. -/
theorem IsLipschitzJumpSDECoeff.smul {L_f L_δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsLipschitzJumpSDECoeff L_f L_δ f δ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsLipschitzJumpSDECoeff (a * L_f) (b * L_δ) (a • f) (b • δ) := by
  refine ⟨mul_nonneg ha h.1, mul_nonneg hb h.2.1, fun y₁ y₂ ↦ ?_, fun y₁ y₂ ↦ ?_⟩
  · calc ‖(a • f) y₁ - (a • f) y₂‖ = ‖a • (f y₁ - f y₂)‖ := by simp [smul_sub]
      _ = a * ‖f y₁ - f y₂‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      _ ≤ a * (L_f * ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left (h.2.2.1 y₁ y₂) ha
      _ = a * L_f * ‖y₁ - y₂‖ := (mul_assoc a L_f _).symm
  · calc ‖(b • δ) y₁ - (b • δ) y₂‖ = ‖b • (δ y₁ - δ y₂)‖ := by simp [smul_sub]
      _ = b * ‖δ y₁ - δ y₂‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      _ ≤ b * (L_δ * ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left (h.2.2.2 y₁ y₂) hb
      _ = b * L_δ * ‖y₁ - y₂‖ := (mul_assoc b L_δ _).symm

/-- Uniform operator-norm boundedness of a dispersion field `δ` by `C_δ ≥ 0`. -/
def IsBoundedDispersion (C_δ : ℝ)
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    Prop :=
  0 ≤ C_δ ∧ ∀ y, ‖δ y‖ ≤ C_δ

theorem isBoundedDispersion_def (C_δ : ℝ)
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    IsBoundedDispersion C_δ δ = (0 ≤ C_δ ∧ ∀ y, ‖δ y‖ ≤ C_δ) := by rfl

@[grind =]
theorem isBoundedDispersion_iff {C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))} :
    IsBoundedDispersion C_δ δ ↔ 0 ≤ C_δ ∧ ∀ y, ‖δ y‖ ≤ C_δ := Iff.rfl

/-- Nonnegativity of the dispersion bound `C_δ`. -/
theorem IsBoundedDispersion.nonneg {C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsBoundedDispersion C_δ δ) : 0 ≤ C_δ := h.1

/-- Pointwise operator-norm bound `‖δ y‖ ≤ C_δ`. -/
theorem IsBoundedDispersion.norm_le {C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsBoundedDispersion C_δ δ) (y : EuclideanSpace ℝ (Fin d)) : ‖δ y‖ ≤ C_δ := h.2 y

/-- Pointwise vector bound `‖δ y z‖ ≤ C_δ * ‖z‖` from `IsBoundedDispersion`. -/
theorem IsBoundedDispersion.norm_apply_le {C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsBoundedDispersion C_δ δ) (y z : EuclideanSpace ℝ (Fin d)) :
    ‖δ y z‖ ≤ C_δ * ‖z‖ :=
  ((δ y).le_opNorm z).trans (mul_le_mul_of_nonneg_right (h.2 y) (norm_nonneg z))

/-- Nonnegative scalar rescaling `b • δ` preserves `IsBoundedDispersion` with constant `b * C_δ`. -/
theorem IsBoundedDispersion.smul {C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsBoundedDispersion C_δ δ) {b : ℝ} (hb : 0 ≤ b) :
    IsBoundedDispersion (b * C_δ) (b • δ) :=
  ⟨mul_nonneg hb h.1, fun y ↦ by
    calc ‖(b • δ) y‖ = b * ‖δ y‖ := by simp [norm_smul, abs_of_nonneg hb]
      _ ≤ b * C_δ := mul_le_mul_of_nonneg_left (h.2 y) hb⟩

/-- Uniform non-degeneracy and boundedness of a dispersion field `δ` on unit vectors with lower
constant `0 < c_δ` and upper constant `c_δ ≤ C_δ`. -/
def IsUniformlyEllipticDispersion (c_δ C_δ : ℝ)
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    Prop :=
  0 < c_δ ∧ c_δ ≤ C_δ ∧ ∀ (y u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
    c_δ ≤ ‖δ y u‖ ∧ ‖δ y u‖ ≤ C_δ

theorem isUniformlyEllipticDispersion_def (c_δ C_δ : ℝ)
    (δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    IsUniformlyEllipticDispersion c_δ C_δ δ =
      (0 < c_δ ∧ c_δ ≤ C_δ ∧ ∀ (y u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
        c_δ ≤ ‖δ y u‖ ∧ ‖δ y u‖ ≤ C_δ) := by rfl

@[grind =]
theorem isUniformlyEllipticDispersion_iff {c_δ C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))} :
    IsUniformlyEllipticDispersion c_δ C_δ δ ↔
      0 < c_δ ∧ c_δ ≤ C_δ ∧ ∀ (y u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 →
        c_δ ≤ ‖δ y u‖ ∧ ‖δ y u‖ ≤ C_δ := Iff.rfl

/-- Positivity of the lower ellipticity constant `c_δ`. -/
theorem IsUniformlyEllipticDispersion.lower_pos {c_δ C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsUniformlyEllipticDispersion c_δ C_δ δ) : 0 < c_δ := h.1

/-- Ordering `c_δ ≤ C_δ` between the lower and upper ellipticity constants. -/
theorem IsUniformlyEllipticDispersion.lower_le_upper {c_δ C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsUniformlyEllipticDispersion c_δ C_δ δ) : c_δ ≤ C_δ := h.2.1

/-- Positivity of the upper ellipticity constant `C_δ`. -/
theorem IsUniformlyEllipticDispersion.upper_pos {c_δ C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsUniformlyEllipticDispersion c_δ C_δ δ) : 0 < C_δ := h.1.trans_le h.2.1

/-- Lower unit-sphere bound `c_δ ≤ ‖δ y u‖` for `‖u‖ = 1`. -/
theorem IsUniformlyEllipticDispersion.lower_le_norm_apply {c_δ C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsUniformlyEllipticDispersion c_δ C_δ δ) (y : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) : c_δ ≤ ‖δ y u‖ := (h.2.2 y u hu).1

/-- Upper unit-sphere bound `‖δ y u‖ ≤ C_δ` for `‖u‖ = 1`. -/
theorem IsUniformlyEllipticDispersion.norm_apply_le_upper {c_δ C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsUniformlyEllipticDispersion c_δ C_δ δ) (y : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) : ‖δ y u‖ ≤ C_δ := (h.2.2 y u hu).2

/-- Every uniformly elliptic dispersion field is operator-norm bounded by `C_δ` in all dimensions
`d : ℕ`. -/
theorem IsUniformlyEllipticDispersion.isBoundedDispersion {c_δ C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsUniformlyEllipticDispersion c_δ C_δ δ) : IsBoundedDispersion C_δ δ := by
  have hC : 0 ≤ C_δ := h.upper_pos.le
  refine ⟨hC, fun y ↦ ContinuousLinearMap.opNorm_le_bound (δ y) hC fun z ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hu : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnz), inv_mul_cancel₀ hnz.ne']
    calc ‖δ y z‖ = ‖‖z‖ • δ y (‖z‖⁻¹ • z)‖ := by rw [← map_smul, smul_inv_smul₀ hnz.ne']
      _ = ‖z‖ * ‖δ y (‖z‖⁻¹ • z)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hnz]
      _ ≤ C_δ * ‖z‖ := by
          rw [mul_comm C_δ]
          exact mul_le_mul_of_nonneg_left (h.norm_apply_le_upper y hu) hnz.le

/-- Equivalence between the unit-sphere formulation of `IsUniformlyEllipticDispersion` and radial
normalization `‖z‖⁻¹ • z` over nonzero vectors `z ≠ 0`. -/
theorem isUniformlyEllipticDispersion_iff_ne_zero {c_δ C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))} :
    IsUniformlyEllipticDispersion c_δ C_δ δ ↔
      0 < c_δ ∧ c_δ ≤ C_δ ∧ ∀ (y z : EuclideanSpace ℝ (Fin d)), z ≠ 0 →
        c_δ ≤ ‖δ y (‖z‖⁻¹ • z)‖ ∧ ‖δ y (‖z‖⁻¹ • z)‖ ≤ C_δ := by
  refine ⟨fun ⟨hc, hle, h⟩ ↦ ⟨hc, hle, fun y z hz ↦ ?_⟩,
    fun ⟨hc, hle, h⟩ ↦ ⟨hc, hle, fun y u hu ↦ ?_⟩⟩
  · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine h y (‖z‖⁻¹ • z) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnz), inv_mul_cancel₀ hnz.ne']
  · have hu_ne : u ≠ 0 := by rintro rfl; norm_num at hu
    simpa [hu] using h y u hu_ne

/-- Lower coercive bound `c_δ * ‖z‖ ≤ ‖δ y z‖` for every vector `z` under uniform ellipticity. -/
theorem IsUniformlyEllipticDispersion.mul_norm_le_norm_apply {c_δ C_δ : ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (h : IsUniformlyEllipticDispersion c_δ C_δ δ) (y z : EuclideanSpace ℝ (Fin d)) :
    c_δ * ‖z‖ ≤ ‖δ y z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hlow := ((isUniformlyEllipticDispersion_iff_ne_zero.mp h).2.2 y z hz).1
    calc c_δ * ‖z‖ ≤ ‖δ y (‖z‖⁻¹ • z)‖ * ‖z‖ := mul_le_mul_of_nonneg_right hlow hnz.le
      _ = ‖‖z‖ • δ y (‖z‖⁻¹ • z)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hnz, mul_comm]
      _ = ‖δ y z‖ := by rw [← map_smul, smul_inv_smul₀ hnz.ne']

/-- Non-vacuity / sharpness check: in positive dimension `1 ≤ d`, the identically zero dispersion
field cannot satisfy `IsUniformlyEllipticDispersion`. -/
theorem not_isUniformlyEllipticDispersion_zero (hd : 1 ≤ d) (c_δ C_δ : ℝ) :
    ¬ IsUniformlyEllipticDispersion c_δ C_δ
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hle := h.lower_le_norm_apply 0 he₀
  simp only [zero_apply, norm_zero] at hle
  exact h.lower_pos.not_ge hle

end GeneratorAndCoeffs

/-! ### 2. Smoothed radial norm $V_\eta(z) = \sqrt{\|z\|^2 + \eta^2}$ -/

section SmoothedNorm

variable {d : ℕ}

/-- Smoothed Euclidean norm $V_\eta(z) = \sqrt{\|z\|^2 + \eta^2}$ on `EuclideanSpace ℝ (Fin d)`. -/
def smoothedNorm (η : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (‖z‖ ^ 2 + η ^ 2)

theorem smoothedNorm_def (η : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    smoothedNorm η z = Real.sqrt (‖z‖ ^ 2 + η ^ 2) := by rfl

/-- Gradient vector $(V_\eta(z))^{-1} z$ of `smoothedNorm η` at `z`. -/
def smoothedNormGrad (η : ℝ) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (smoothedNorm η z)⁻¹ • z

theorem smoothedNormGrad_def (η : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    smoothedNormGrad η z = (smoothedNorm η z)⁻¹ • z := by rfl

@[simp]
theorem smoothedNorm_zero_param (z : EuclideanSpace ℝ (Fin d)) :
    smoothedNorm 0 z = ‖z‖ := by
  simp [smoothedNorm_def, Real.sqrt_sq (norm_nonneg z)]

@[simp]
theorem smoothedNorm_zero_arg (η : ℝ) :
    smoothedNorm η (0 : EuclideanSpace ℝ (Fin d)) = |η| := by
  simp [smoothedNorm_def, Real.sqrt_sq_eq_abs]

@[simp]
theorem smoothedNorm_neg (η : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    smoothedNorm η (-z) = smoothedNorm η z := by
  simp [smoothedNorm_def]

/-- Nonnegativity of `smoothedNorm η z`. -/
theorem smoothedNorm_nonneg (η : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ smoothedNorm η z :=
  Real.sqrt_nonneg _

/-- Algebraic square identity `(smoothedNorm η z) ^ 2 = ‖z‖ ^ 2 + η ^ 2`. -/
theorem smoothedNorm_sq (η : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    smoothedNorm η z ^ 2 = ‖z‖ ^ 2 + η ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Strict positivity of `smoothedNorm η z` whenever `η ≠ 0`. -/
theorem smoothedNorm_pos {η : ℝ} (hη : η ≠ 0) (z : EuclideanSpace ℝ (Fin d)) :
    0 < smoothedNorm η z :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hη))

/-- Lower bound `‖z‖ ≤ smoothedNorm η z`. -/
theorem norm_le_smoothedNorm (η : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ≤ smoothedNorm η z := by
  calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ ≤ smoothedNorm η z := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg η))

/-- Lower bound `|η| ≤ smoothedNorm η z`. -/
theorem abs_le_smoothedNorm (η : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    |η| ≤ smoothedNorm η z := by
  calc |η| = Real.sqrt (η ^ 2) := (Real.sqrt_sq_eq_abs η).symm
    _ ≤ smoothedNorm η z := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖z‖))

/-- Subadditivity bound `smoothedNorm η z ≤ ‖z‖ + |η|`. -/
theorem smoothedNorm_le_norm_add_abs (η : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    smoothedNorm η z ≤ ‖z‖ + |η| := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hprod : 0 ≤ ‖z‖ * |η| := mul_nonneg (norm_nonneg z) (abs_nonneg η)
  nlinarith [sq_abs η]

/-- Global $1$-Lipschitz continuity `|smoothedNorm η y - smoothedNorm η z| ≤ ‖y - z‖` for every
parameter `η : ℝ`. -/
theorem abs_smoothedNorm_sub_le (η : ℝ) (y z : EuclideanSpace ℝ (Fin d)) :
    |smoothedNorm η y - smoothedNorm η z| ≤ ‖y - z‖ := by
  have one_side (a b : EuclideanSpace ℝ (Fin d)) :
      smoothedNorm η a - smoothedNorm η b ≤ ‖a - b‖ := by
    suffices smoothedNorm η a ≤ smoothedNorm η b + ‖a - b‖ by linarith
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (smoothedNorm_nonneg η b) (norm_nonneg (a - b)), ?_⟩
    have htri_sq : ‖a‖ ^ 2 ≤ (‖b‖ + ‖a - b‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg a) (norm_le_insert' a b) 2
    have hbnorm : ‖b‖ ≤ smoothedNorm η b := norm_le_smoothedNorm η b
    have hb_sq : smoothedNorm η b ^ 2 = ‖b‖ ^ 2 + η ^ 2 := smoothedNorm_sq η b
    nlinarith [norm_nonneg (a - b)]
  exact abs_sub_le_iff.mpr ⟨one_side y z, by simpa [norm_sub_rev] using one_side z y⟩

/-- Lower bound `smoothedNorm η z - |η| ≤ ‖z‖ ^ 2 / smoothedNorm η z` for `η ≠ 0`, controlling the
dissipative inner-product quotient in Itô–Gronwall arguments. -/
theorem div_smoothedNorm_ge {η : ℝ} (hη : η ≠ 0) (z : EuclideanSpace ℝ (Fin d)) :
    smoothedNorm η z - |η| ≤ ‖z‖ ^ 2 / smoothedNorm η z := by
  rw [le_div_iff₀ (smoothedNorm_pos hη z)]
  have hsq : smoothedNorm η z ^ 2 = ‖z‖ ^ 2 + |η| ^ 2 := by rw [smoothedNorm_sq, sq_abs]
  have hle : |η| ≤ smoothedNorm η z := abs_le_smoothedNorm η z
  have habs : 0 ≤ |η| := abs_nonneg η
  nlinarith

/-- Pointwise convergence `smoothedNorm η z → ‖z‖` as `η → 0`. -/
theorem tendsto_smoothedNorm_nhds_zero (z : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun η : ℝ ↦ smoothedNorm η z) (𝓝 0) (𝓝 ‖z‖) := by
  have hc : Continuous (fun η : ℝ ↦ smoothedNorm η z) :=
    (continuous_const.add (continuous_pow 2)).sqrt
  simpa using hc.tendsto 0

/-- Smoothness ($C^2$) of `smoothedNorm η` on `EuclideanSpace ℝ (Fin d)` for `η ≠ 0`. -/
theorem contDiff_smoothedNorm {η : ℝ} (hη : η ≠ 0) :
    ContDiff ℝ 2 (smoothedNorm (d := d) η) :=
  ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun _ ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hη)).ne'

/-- Explicit Fréchet derivative of `smoothedNorm η` at `z` for `η ≠ 0`, represented via `innerSL ℝ`
against `smoothedNormGrad η z`. -/
theorem hasFDerivAt_smoothedNorm {η : ℝ} (hη : η ≠ 0) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (smoothedNorm η) (innerSL ℝ (smoothedNormGrad η z)) z := by
  have hpos : 0 < ‖z‖ ^ 2 + η ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hη)
  have h1 := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (η ^ 2)).sqrt hpos.ne'
  refine h1.congr_fderiv ?_
  ext u
  simp only [smul_apply, innerSL_apply_apply, smoothedNormGrad_def, smoothedNorm_def,
    real_inner_smul_left, smul_eq_mul]
  ring

/-- Evaluation of `fderiv ℝ (smoothedNorm η) z` on a direction `u` for `η ≠ 0`. -/
theorem fderiv_smoothedNorm_apply {η : ℝ} (hη : η ≠ 0) (z u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (smoothedNorm η) z u = ⟪smoothedNormGrad η z, u⟫_ℝ := by
  rw [(hasFDerivAt_smoothedNorm hη z).fderiv, innerSL_apply_apply]

/-- Global unit bound `‖smoothedNormGrad η z‖ ≤ 1` for every `η` and `z`. -/
theorem norm_smoothedNormGrad_le_one (η : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖smoothedNormGrad η z‖ ≤ 1 := by
  rw [smoothedNormGrad_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (smoothedNorm_nonneg η z))]
  rcases (smoothedNorm_nonneg η z).eq_or_lt with h0 | hpos
  · simp [← h0]
  · rw [inv_mul_le_iff₀ hpos, mul_one]
    exact norm_le_smoothedNorm η z

/-- Global unit operator-norm bound `‖fderiv ℝ (smoothedNorm η) z‖ ≤ 1` for `η ≠ 0`. -/
theorem norm_fderiv_smoothedNorm_le_one {η : ℝ} (hη : η ≠ 0) (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (smoothedNorm η) z‖ ≤ 1 := by
  rw [(hasFDerivAt_smoothedNorm hη z).fderiv, innerSL_apply_norm]
  exact norm_smoothedNormGrad_le_one η z

private def smoothedNormHessianVec (η : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (smoothedNorm η z)⁻¹ •
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
      (innerSL ℝ (smoothedNormGrad η z)).smulRight (smoothedNormGrad η z))

private theorem hasFDerivAt_fderiv_smoothedNorm {η : ℝ} (hη : η ≠ 0)
    (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fderiv ℝ (smoothedNorm η))
      ((innerSL ℝ).comp (smoothedNormHessianVec η z)) z := by
  have hVz : smoothedNorm η z ≠ 0 := (smoothedNorm_pos hη z).ne'
  have hinv : HasFDerivAt (fun y ↦ (smoothedNorm η y)⁻¹)
      (-(smoothedNorm η z ^ 2)⁻¹ • innerSL ℝ (smoothedNormGrad η z)) z := by
    refine ((hasDerivAt_inv hVz).comp_hasFDerivAt z
      (hasFDerivAt_smoothedNorm hη z)).congr_fderiv ?_
    ext u
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hgrad : HasFDerivAt (smoothedNormGrad η) (smoothedNormHessianVec η z) z := by
    refine (hinv.smul (hasFDerivAt_id z)).congr_fderiv ?_
    ext u i
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, sub_apply,
      innerSL_apply_apply, smoothedNormHessianVec, smoothedNormGrad_def, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, id_eq]
    field_simp [hVz]
    ring
  have heq : fderiv ℝ (smoothedNorm (d := d) η) = innerSL ℝ ∘ smoothedNormGrad (d := d) η := by
    ext y u
    exact fderiv_smoothedNorm_apply hη y u
  rw [heq]
  exact (innerSL ℝ).hasFDerivAt.comp z hgrad

private theorem norm_smoothedNormHessianVec_apply_le {η : ℝ} (hη : η ≠ 0)
    (z u : EuclideanSpace ℝ (Fin d)) :
    ‖smoothedNormHessianVec η z u‖ ≤ (smoothedNorm η z)⁻¹ * ‖u‖ := by
  let w := smoothedNormGrad η z
  have hw : ‖w‖ ≤ 1 := norm_smoothedNormGrad_le_one η z
  have hw_sq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have hproj : ‖u - ⟪w, u⟫_ℝ • w‖ ≤ ‖u‖ := by
    have hsq : ‖u - ⟪w, u⟫_ℝ • w‖ * ‖u - ⟪w, u⟫_ℝ • w‖ ≤ ‖u‖ * ‖u‖ := by
      have hsq' : ‖u - ⟪w, u⟫_ℝ • w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
          real_inner_comm u w, mul_pow, sq_abs]
        nlinarith [sq_nonneg ⟪w, u⟫_ℝ]
      simpa only [sq] using hsq'
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg u) hsq
  have hpos : 0 ≤ (smoothedNorm η z)⁻¹ := inv_nonneg.mpr (smoothedNorm_pos hη z).le
  calc ‖smoothedNormHessianVec η z u‖
      = ‖(smoothedNorm η z)⁻¹ • (u - ⟪w, u⟫_ℝ • w)‖ := by rfl
    _ = (smoothedNorm η z)⁻¹ * ‖u - ⟪w, u⟫_ℝ • w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
    _ ≤ (smoothedNorm η z)⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left hproj hpos

/-- Operator-norm bound `‖fderiv ℝ (fderiv ℝ (smoothedNorm η)) z‖ ≤ (smoothedNorm η z)⁻¹` on the
second Fréchet derivative for `η ≠ 0`. -/
theorem norm_fderiv_fderiv_smoothedNorm_le {η : ℝ} (hη : η ≠ 0)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ (smoothedNorm η)) z‖ ≤ (smoothedNorm η z)⁻¹ := by
  rw [(hasFDerivAt_fderiv_smoothedNorm hη z).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (smoothedNorm_pos hη z).le)
    fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_norm]
  exact norm_smoothedNormHessianVec_apply_le hη z u

/-- Quadratic-form upper bound
`fderiv ℝ (fderiv ℝ (smoothedNorm η)) z u u ≤ ‖u‖ ^ 2 / smoothedNorm η z` for `η ≠ 0`. -/
theorem fderiv_fderiv_smoothedNorm_apply_self_le {η : ℝ} (hη : η ≠ 0)
    (z u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (smoothedNorm η)) z u u ≤ ‖u‖ ^ 2 / smoothedNorm η z := by
  rw [(hasFDerivAt_fderiv_smoothedNorm hη z).fderiv]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smoothedNormHessianVec,
    smul_apply, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (smoothedNorm_pos hη z).le)
  nlinarith [sq_nonneg ⟪smoothedNormGrad η z, u⟫_ℝ]

/-- **Symmetric second-order Taylor inequality for `smoothedNorm`**: whenever `η ≠ 0`, `z ≠ 0`,
and `‖u‖ ≤ ‖z‖ / 2`, the symmetric second difference satisfies
`smoothedNorm η (z + u) + smoothedNorm η (z - u) - 2 * smoothedNorm η z ≤ 2 * ‖u‖ ^ 2 / ‖z‖`. -/
theorem smoothedNorm_add_add_sub_two_le {η : ℝ} (hη : η ≠ 0)
    {z u : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) (hu : ‖u‖ ≤ ‖z‖ / 2) :
    smoothedNorm η (z + u) + smoothedNorm η (z - u) - 2 * smoothedNorm η z ≤
      2 * ‖u‖ ^ 2 / ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let C : ℝ := 2 * ‖u‖ ^ 2 / ‖z‖
  let Φ (t : ℝ) : ℝ :=
    smoothedNorm η (z + t • u) + smoothedNorm η (z - t • u) - 2 * smoothedNorm η z
  let Φ' (t : ℝ) : ℝ :=
    fderiv ℝ (smoothedNorm η) (z + t • u) u - fderiv ℝ (smoothedNorm η) (z - t • u) u
  let Φ'' (t : ℝ) : ℝ :=
    fderiv ℝ (fderiv ℝ (smoothedNorm η)) (z + t • u) u u +
      fderiv ℝ (fderiv ℝ (smoothedNorm η)) (z - t • u) u u
  have hseg_pos : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ z + s • u) u t := fun t ↦
    (((hasDerivAt_id t).smul_const u).const_add z).congr_deriv (one_smul ℝ u)
  have hseg_neg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ z - s • u) (-u) t := fun t ↦ by
    refine ((hasDerivAt_const t z).sub ((hasDerivAt_id t).smul_const u)).congr_deriv ?_
    simp
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (Φ' t) t := fun t ↦ by
    have hp := (hasFDerivAt_smoothedNorm hη (z + t • u)).comp_hasDerivAt t (hseg_pos t)
    have hm := (hasFDerivAt_smoothedNorm hη (z - t • u)).comp_hasDerivAt t (hseg_neg t)
    rw [← (hasFDerivAt_smoothedNorm hη (z + t • u)).fderiv] at hp
    rw [← (hasFDerivAt_smoothedNorm hη (z - t • u)).fderiv, map_neg] at hm
    exact ((hp.add hm).sub_const (2 * smoothedNorm η z)).congr_deriv (by ring)
  have hΦ'_deriv : ∀ t : ℝ, HasDerivAt Φ' (Φ'' t) t := fun t ↦ by
    have eval_fderiv (y : EuclideanSpace ℝ (Fin d)) :
        HasFDerivAt (fun x ↦ fderiv ℝ (smoothedNorm η) x u)
          ((ContinuousLinearMap.apply ℝ ℝ u).comp
            (fderiv ℝ (fderiv ℝ (smoothedNorm η)) y)) y :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp y
        (hasFDerivAt_fderiv_smoothedNorm hη y).differentiableAt.hasFDerivAt
    have hp := (eval_fderiv (z + t • u)).comp_hasDerivAt t (hseg_pos t)
    have hm := (eval_fderiv (z - t • u)).comp_hasDerivAt t (hseg_neg t)
    refine (hp.sub hm).congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, map_neg, Φ'']
    ring
  have hΦ''_le : ∀ t ∈ Ico (0 : ℝ) 1, Φ'' t ≤ 2 * C := by
    intro t ht
    have htu : ‖t • u‖ ≤ ‖z‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg u]
    have hnorm_pos : ‖z‖ / 2 ≤ smoothedNorm η (z + t • u) := by
      have htri : ‖z‖ - ‖t • u‖ ≤ ‖z + t • u‖ := by
        simpa using norm_sub_norm_le z (-(t • u))
      exact (by linarith : ‖z‖ / 2 ≤ ‖z + t • u‖).trans (norm_le_smoothedNorm η _)
    have hnorm_neg : ‖z‖ / 2 ≤ smoothedNorm η (z - t • u) := by
      have htri : ‖z‖ - ‖t • u‖ ≤ ‖z - t • u‖ := norm_sub_norm_le z (t • u)
      exact (by linarith : ‖z‖ / 2 ≤ ‖z - t • u‖).trans (norm_le_smoothedNorm η _)
    have hb1 : fderiv ℝ (fderiv ℝ (smoothedNorm η)) (z + t • u) u u ≤ C := by
      calc fderiv ℝ (fderiv ℝ (smoothedNorm η)) (z + t • u) u u
          ≤ ‖u‖ ^ 2 / smoothedNorm η (z + t • u) :=
            fderiv_fderiv_smoothedNorm_apply_self_le hη (z + t • u) u
        _ ≤ ‖u‖ ^ 2 / (‖z‖ / 2) :=
            div_le_div_of_nonneg_left (sq_nonneg ‖u‖) (half_pos hz_pos) hnorm_pos
        _ = C := by dsimp [C]; ring
    have hb2 : fderiv ℝ (fderiv ℝ (smoothedNorm η)) (z - t • u) u u ≤ C := by
      calc fderiv ℝ (fderiv ℝ (smoothedNorm η)) (z - t • u) u u
          ≤ ‖u‖ ^ 2 / smoothedNorm η (z - t • u) :=
            fderiv_fderiv_smoothedNorm_apply_self_le hη (z - t • u) u
        _ ≤ ‖u‖ ^ 2 / (‖z‖ / 2) :=
            div_le_div_of_nonneg_left (sq_nonneg ‖u‖) (half_pos hz_pos) hnorm_neg
        _ = C := by dsimp [C]; ring
    linarith
  have hΦ'_le : ∀ t ∈ Icc (0 : ℝ) 1, Φ' t ≤ 2 * C * t :=
    image_le_of_deriv_right_le_deriv_boundary
      (fun t _ ↦ (hΦ'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hΦ'_deriv t).hasDerivWithinAt)
      (by simp [Φ'])
      (continuous_const.mul continuous_id).continuousOn
      (fun t _ ↦ (((hasDerivAt_id t).const_mul (2 * C)).congr_deriv (mul_one _)).hasDerivWithinAt)
      hΦ''_le
  have hΦ_le : ∀ t ∈ Icc (0 : ℝ) 1, Φ t ≤ C * t ^ 2 :=
    image_le_of_deriv_right_le_deriv_boundary
      (fun t _ ↦ (hΦ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hΦ_deriv t).hasDerivWithinAt)
      (by dsimp [Φ]; simp only [zero_smul, add_zero, sub_zero, sq, mul_zero]; linarith)
      (continuous_const.mul (continuous_pow 2)).continuousOn
      (fun t _ ↦ by
        refine (((hasDerivAt_pow 2 t).const_mul C).congr_deriv ?_).hasDerivWithinAt
        ring)
      (fun t ht ↦ hΦ'_le t (Ico_subset_Icc_self ht))
  simpa [Φ, C] using hΦ_le 1 (right_mem_Icc.mpr zero_le_one)

end SmoothedNorm

/-! ### 3. Japanese-bracket fractional Lyapunov potential $U_m(y) = (\|y\|^2 + 1)^{m/2}$ -/

section JapaneseBracketPow

variable {d : ℕ}

/-- Japanese-bracket fractional power potential $U_m(y) = (\|y\|^2 + 1)^{m / 2}$. -/
def japaneseBracketPow (m : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖y‖ ^ 2 + 1) ^ (m / 2)

theorem japaneseBracketPow_def (m : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    japaneseBracketPow m y = (‖y‖ ^ 2 + 1) ^ (m / 2) := by rfl

@[simp]
theorem japaneseBracketPow_zero_arg (m : ℝ) :
    japaneseBracketPow m (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [japaneseBracketPow_def]

/-- Strict positivity of `japaneseBracketPow m y` for every exponent `m : ℝ`. -/
theorem japaneseBracketPow_pos (m : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 < japaneseBracketPow m y :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Lower bound `1 ≤ japaneseBracketPow m y` for `0 ≤ m`. -/
theorem one_le_japaneseBracketPow {m : ℝ} (hm : 0 ≤ m) (y : EuclideanSpace ℝ (Fin d)) :
    1 ≤ japaneseBracketPow m y :=
  Real.one_le_rpow (by linarith [sq_nonneg ‖y‖]) (div_nonneg hm zero_le_two)

/-- Fractional-moment lower bound `‖y‖ ^ m ≤ japaneseBracketPow m y` for `0 ≤ m`. -/
theorem norm_rpow_le_japaneseBracketPow {m : ℝ} (hm : 0 ≤ m) (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ ^ m ≤ japaneseBracketPow m y := by
  have hpow : ‖y‖ ^ m = (‖y‖ ^ 2) ^ (m / 2) := by
    rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
    ring_nf
  rw [hpow, japaneseBracketPow_def]
  exact Real.rpow_le_rpow (sq_nonneg ‖y‖) (by linarith) (div_nonneg hm zero_le_two)

/-- Fractional-moment upper bound `japaneseBracketPow m y ≤ 2 ^ (m / 2) * (1 + ‖y‖ ^ m)` for
`0 ≤ m`. -/
theorem japaneseBracketPow_le_mul_one_add_norm_rpow {m : ℝ} (hm : 0 ≤ m)
    (y : EuclideanSpace ℝ (Fin d)) :
    japaneseBracketPow m y ≤ (2 : ℝ) ^ (m / 2) * (1 + ‖y‖ ^ m) := by
  have hm2 : 0 ≤ m / 2 := div_nonneg hm zero_le_two
  rw [japaneseBracketPow_def]
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · have hsq : ‖y‖ ^ 2 + 1 ≤ 2 := by nlinarith [norm_nonneg y]
    calc (‖y‖ ^ 2 + 1) ^ (m / 2)
        ≤ (2 : ℝ) ^ (m / 2) := Real.rpow_le_rpow (by positivity) hsq hm2
      _ ≤ (2 : ℝ) ^ (m / 2) * (1 + ‖y‖ ^ m) :=
          le_mul_of_one_le_right (by positivity)
            (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg y) m))
  · have hsq : ‖y‖ ^ 2 + 1 ≤ 2 * ‖y‖ ^ 2 := by nlinarith
    have hpow : (‖y‖ ^ 2) ^ (m / 2) = ‖y‖ ^ m := by
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
      ring_nf
    calc (‖y‖ ^ 2 + 1) ^ (m / 2)
        ≤ (2 * ‖y‖ ^ 2) ^ (m / 2) := Real.rpow_le_rpow (by positivity) hsq hm2
      _ = (2 : ℝ) ^ (m / 2) * ‖y‖ ^ m := by
          rw [Real.mul_rpow zero_le_two (sq_nonneg ‖y‖), hpow]
      _ ≤ (2 : ℝ) ^ (m / 2) * (1 + ‖y‖ ^ m) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Global $C^2$ smoothness of `japaneseBracketPow m` for every exponent `m : ℝ`. -/
theorem contDiff_japaneseBracketPow (m : ℝ) :
    ContDiff ℝ 2 (japaneseBracketPow (d := d) m) :=
  ((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne fun _ ↦ by positivity

/-- Explicit Fréchet derivative of `japaneseBracketPow m` at `y`. -/
theorem hasFDerivAt_japaneseBracketPow (m : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (japaneseBracketPow m)
      ((m * (‖y‖ ^ 2 + 1) ^ (m / 2 - 1)) • innerSL ℝ y) y := by
  have h1 := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const (1 : ℝ)).rpow_const
    (p := m / 2) (Or.inl (by positivity))
  refine h1.congr_fderiv ?_
  ext u
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- Directional evaluation `fderiv ℝ (japaneseBracketPow m) y u = m * (‖y‖^2 + 1)^(m/2 - 1) ⟪y, u⟫`
for every `m : ℝ`. -/
theorem fderiv_japaneseBracketPow_apply (m : ℝ) (y u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (japaneseBracketPow m) y u =
      m * (‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * ⟪y, u⟫_ℝ := by
  rw [(hasFDerivAt_japaneseBracketPow m y).fderiv, smul_apply, innerSL_apply_apply, smul_eq_mul]

private theorem rpow_japaneseBracket_factor_mul_norm_le {m : ℝ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2) (y : EuclideanSpace ℝ (Fin d)) :
    (‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * ‖y‖ ≤ ‖y‖ ^ (m - 1) := by
  have hpos : 0 < (‖y‖ ^ 2 + 1) ^ (1 - m / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [← mul_le_mul_iff_left₀ hpos, mul_right_comm ((‖y‖ ^ 2 + 1) ^ (m / 2 - 1)) ‖y‖ _,
    ← Real.rpow_add (by positivity : 0 < ‖y‖ ^ 2 + 1)]
  have hexp : m / 2 - 1 + (1 - m / 2) = 0 := by ring
  rw [hexp, Real.rpow_zero, one_mul]
  have hsplit : ‖y‖ = ‖y‖ ^ (m - 1) * ‖y‖ ^ (2 - m) := by
    conv_lhs => rw [← Real.rpow_one ‖y‖, show (1 : ℝ) = (m - 1) + (2 - m) by ring]
    exact Real.rpow_add_of_nonneg (norm_nonneg y) (sub_nonneg.mpr hm1) (sub_nonneg.mpr hm2)
  have h2 : ‖y‖ ^ (2 - m) ≤ (‖y‖ ^ 2 + 1) ^ (1 - m / 2) := by
    have hpow : ‖y‖ ^ (2 - m) = (‖y‖ ^ 2) ^ (1 - m / 2) := by
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
      ring_nf
    rw [hpow]
    exact Real.rpow_le_rpow (sq_nonneg ‖y‖) (by linarith) (by linarith)
  calc ‖y‖ = ‖y‖ ^ (m - 1) * ‖y‖ ^ (2 - m) := hsplit
    _ ≤ ‖y‖ ^ (m - 1) * (‖y‖ ^ 2 + 1) ^ (1 - m / 2) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (norm_nonneg y) _)

/-- Sublinear gradient growth `‖fderiv ℝ (japaneseBracketPow m) y‖ ≤ m * ‖y‖ ^ (m - 1)` for
`1 ≤ m ≤ 2`. -/
theorem norm_fderiv_japaneseBracketPow_le {m : ℝ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (japaneseBracketPow m) y‖ ≤ m * ‖y‖ ^ (m - 1) := by
  have hm0 : 0 ≤ m := zero_le_one.trans hm1
  have hfac_pos : 0 ≤ (‖y‖ ^ 2 + 1) ^ (m / 2 - 1) := Real.rpow_nonneg (by positivity) _
  rw [(hasFDerivAt_japaneseBracketPow m y).fderiv, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm0 hfac_pos), mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_japaneseBracket_factor_mul_norm_le hm1 hm2 y) hm0

/-- Mean-value increment bound
`|japaneseBracketPow m (y + w) - japaneseBracketPow m y| ≤ m * (‖y‖ ^ (m - 1) * ‖w‖ + ‖w‖ ^ m)`
for `1 ≤ m ≤ 2`. -/
theorem abs_japaneseBracketPow_add_sub_le {m : ℝ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    (y w : EuclideanSpace ℝ (Fin d)) :
    |japaneseBracketPow m (y + w) - japaneseBracketPow m y| ≤
      m * (‖y‖ ^ (m - 1) * ‖w‖ + ‖w‖ ^ m) := by
  have hm0 : 0 ≤ m := zero_le_one.trans hm1
  have hp0 : 0 ≤ m - 1 := sub_nonneg.mpr hm1
  have hp1 : m - 1 ≤ 1 := by linarith
  have hseg : ∀ x ∈ segment ℝ y (y + w),
      ‖fderiv ℝ (japaneseBracketPow m) x‖ ≤ m * (‖y‖ ^ (m - 1) + ‖w‖ ^ (m - 1)) := by
    rintro x ⟨a, b, _, hb, hab, rfl⟩
    have hx_norm : ‖a • y + b • (y + w)‖ ≤ ‖y‖ + ‖w‖ := by
      have heq : a • y + b • (y + w) = (a + b) • y + b • w := by
        rw [add_smul, smul_add, add_assoc]
      rw [heq, hab, one_smul]
      refine (norm_add_le y (b • w)).trans (add_le_add_right ?_ ‖y‖)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      have _hb1 : b ≤ 1 := by linarith
      nlinarith [norm_nonneg w]
    calc ‖fderiv ℝ (japaneseBracketPow m) (a • y + b • (y + w))‖
        ≤ m * ‖a • y + b • (y + w)‖ ^ (m - 1) :=
          norm_fderiv_japaneseBracketPow_le hm1 hm2 _
      _ ≤ m * (‖y‖ + ‖w‖) ^ (m - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx_norm hp0) hm0
      _ ≤ m * (‖y‖ ^ (m - 1) + ‖w‖ ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_add_le_add_rpow (norm_nonneg y) (norm_nonneg w) hp0 hp1) hm0
  have hmvt := (convex_segment y (y + w)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (hasFDerivAt_japaneseBracketPow m x).differentiableAt)
    hseg (left_mem_segment ℝ y (y + w)) (right_mem_segment ℝ y (y + w))
  have hwm : ‖w‖ ^ (m - 1) * ‖w‖ = ‖w‖ ^ m := by
    conv_rhs => rw [show m = (m - 1) + 1 by ring]
    rw [Real.rpow_add_of_nonneg (norm_nonneg w) hp0 zero_le_one, Real.rpow_one]
  simpa only [Real.norm_eq_abs, add_sub_cancel_left, mul_add, add_mul, mul_assoc, hwm] using hmvt

private def japaneseBracketHessianVec (m : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (m * (‖y‖ ^ 2 + 1) ^ (m / 2 - 1)) •
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
    (m * (m - 2) * (‖y‖ ^ 2 + 1) ^ (m / 2 - 2)) • (innerSL ℝ y).smulRight y

private theorem hasFDerivAt_fderiv_japaneseBracketPow (m : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fderiv ℝ (japaneseBracketPow m))
      ((innerSL ℝ).comp (japaneseBracketHessianVec m y)) y := by
  have hscal : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ m * (‖x‖ ^ 2 + 1) ^ (m / 2 - 1))
      ((m * (m - 2) * (‖y‖ ^ 2 + 1) ^ (m / 2 - 2)) • innerSL ℝ y) y := by
    have hr := (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const (1 : ℝ)).rpow_const
      (p := m / 2 - 1) (Or.inl (by positivity))).const_mul m
    refine hr.congr_fderiv ?_
    ext u
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring_nf
  have hvec : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (m * (‖x‖ ^ 2 + 1) ^ (m / 2 - 1)) • x)
      (japaneseBracketHessianVec m y) y := by
    refine (hscal.smul (hasFDerivAt_id y)).congr_fderiv ?_
    ext u i
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, japaneseBracketHessianVec,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, id_eq]
    ring
  have heq : fderiv ℝ (japaneseBracketPow (d := d) m) =
      innerSL ℝ ∘ fun x : EuclideanSpace ℝ (Fin d) ↦ (m * (‖x‖ ^ 2 + 1) ^ (m / 2 - 1)) • x := by
    ext x u
    simp only [comp_apply, innerSL_apply_apply, fderiv_japaneseBracketPow_apply,
      real_inner_smul_left, mul_assoc]
  rw [heq]
  exact (innerSL ℝ).hasFDerivAt.comp y hvec

/-- Uniform global operator-norm bound
`‖fderiv ℝ (fderiv ℝ (japaneseBracketPow m)) y‖ ≤ m * (1 + |m - 2|)` for `1 ≤ m ≤ 2`. -/
theorem norm_fderiv_fderiv_japaneseBracketPow_le {m : ℝ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ (japaneseBracketPow m)) y‖ ≤ m * (1 + |m - 2|) := by
  have hm0 : 0 ≤ m := zero_le_one.trans hm1
  rw [(hasFDerivAt_fderiv_japaneseBracketPow m y).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_norm]
  have hpow1 : (‖y‖ ^ 2 + 1) ^ (m / 2 - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖y‖]) (by linarith)
  have hpow2 : (‖y‖ ^ 2 + 1) ^ (m / 2 - 2) * ‖y‖ ^ 2 ≤ 1 := by
    have hsplit : (‖y‖ ^ 2 + 1) ^ (m / 2 - 2) =
        (‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * (‖y‖ ^ 2 + 1)⁻¹ := by
      rw [← Real.rpow_neg_one (‖y‖ ^ 2 + 1), ← Real.rpow_add (by positivity)]
      ring_nf
    have hquot : (‖y‖ ^ 2 + 1)⁻¹ * ‖y‖ ^ 2 ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    rw [hsplit, mul_assoc]
    exact (mul_le_mul hpow1 hquot (by positivity) zero_le_one).trans_eq (mul_one 1)
  have h1 : ‖(m * (‖y‖ ^ 2 + 1) ^ (m / 2 - 1)) • u‖ ≤ m * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm0 (by positivity)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg u) hpow1) hm0
  have h2 : ‖(m * (m - 2) * (‖y‖ ^ 2 + 1) ^ (m / 2 - 2)) • (⟪y, u⟫_ℝ • y)‖ ≤
      m * |m - 2| * ‖u‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hm0, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    have hcs : |⟪y, u⟫_ℝ| * ‖y‖ ≤ ‖y‖ ^ 2 * ‖u‖ := by
      calc |⟪y, u⟫_ℝ| * ‖y‖ ≤ (‖y‖ * ‖u‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm y u) (norm_nonneg y)
        _ = ‖y‖ ^ 2 * ‖u‖ := by ring
    have hc_pos : 0 ≤ m * |m - 2| := by positivity
    have hr_pos : 0 ≤ (‖y‖ ^ 2 + 1) ^ (m / 2 - 2) := by positivity
    calc m * |m - 2| * (‖y‖ ^ 2 + 1) ^ (m / 2 - 2) * (|⟪y, u⟫_ℝ| * ‖y‖)
        ≤ m * |m - 2| * (‖y‖ ^ 2 + 1) ^ (m / 2 - 2) * (‖y‖ ^ 2 * ‖u‖) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg hc_pos hr_pos)
      _ = m * |m - 2| * ((‖y‖ ^ 2 + 1) ^ (m / 2 - 2) * ‖y‖ ^ 2) * ‖u‖ := by ring
      _ ≤ m * |m - 2| * 1 * ‖u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hc_pos) (norm_nonneg u)
      _ = m * |m - 2| * ‖u‖ := by ring
  have happ : japaneseBracketHessianVec m y u =
      (m * (‖y‖ ^ 2 + 1) ^ (m / 2 - 1)) • u +
        (m * (m - 2) * (‖y‖ ^ 2 + 1) ^ (m / 2 - 2)) • (⟪y, u⟫_ℝ • y) := by rfl
  calc ‖japaneseBracketHessianVec m y u‖
      ≤ ‖(m * (‖y‖ ^ 2 + 1) ^ (m / 2 - 1)) • u‖ +
          ‖(m * (m - 2) * (‖y‖ ^ 2 + 1) ^ (m / 2 - 2)) • (⟪y, u⟫_ℝ • y)‖ := by
        rw [happ]; exact norm_add_le _ _
    _ ≤ m * ‖u‖ + m * |m - 2| * ‖u‖ := add_le_add h1 h2
    _ = m * (1 + |m - 2|) * ‖u‖ := by ring

/-- Quadratic Taylor remainder bound
`|japaneseBracketPow m (y + w) - japaneseBracketPow m y - fderiv ℝ (japaneseBracketPow m) y w| ≤
  m * (1 + |m - 2|) * ‖w‖ ^ 2` for `1 ≤ m ≤ 2`. -/
theorem abs_japaneseBracketPow_taylor_le {m : ℝ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    (y w : EuclideanSpace ℝ (Fin d)) :
    |japaneseBracketPow m (y + w) - japaneseBracketPow m y -
      fderiv ℝ (japaneseBracketPow m) y w| ≤ m * (1 + |m - 2|) * ‖w‖ ^ 2 := by
  let M : ℝ := m * (1 + |m - 2|)
  have hM : 0 ≤ M := by have := zero_le_one.trans hm1; positivity
  have hseg_diff : ∀ x ∈ segment ℝ y (y + w),
      ‖fderiv ℝ (japaneseBracketPow m) x - fderiv ℝ (japaneseBracketPow m) y‖ ≤ M * ‖w‖ := by
    rintro x hx
    have hxy : ‖x - y‖ ≤ ‖w‖ := by
      rcases hx with ⟨a, b, _, hb, hab, rfl⟩
      have heq : a • y + b • (y + w) - y = b • w := by
        rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      have _hb1 : b ≤ 1 := by linarith
      nlinarith [norm_nonneg w]
    have hmvt1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hasFDerivAt_fderiv_japaneseBracketPow m z).differentiableAt)
      (fun z _ ↦ norm_fderiv_fderiv_japaneseBracketPow_le hm1 hm2 z)
      (mem_univ y) (mem_univ x)
    exact hmvt1.trans (mul_le_mul_of_nonneg_left hxy hM)
  have hmvt2 := (convex_segment y (y + w)).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ ↦ (hasFDerivAt_japaneseBracketPow m x).differentiableAt)
    hseg_diff (left_mem_segment ℝ y (y + w)) (right_mem_segment ℝ y (y + w))
  simpa only [Real.norm_eq_abs, add_sub_cancel_left, M, mul_assoc, ← sq] using hmvt2

/-- Sub-degree power absorption: for `1 ≤ m` and any `δ₀ > 0`, there exists `C > 0` such that
`‖y‖ ^ (m - 1) ≤ δ₀ * japaneseBracketPow m y + C` for all `y : EuclideanSpace ℝ (Fin d)`. -/
theorem rpow_sub_one_le_mul_japaneseBracketPow_add {m : ℝ} (hm : 1 ≤ m)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ C > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      ‖y‖ ^ (m - 1) ≤ δ₀ * japaneseBracketPow m y + C := by
  refine ⟨(δ₀⁻¹) ^ (m - 1), Real.rpow_pos_of_pos (inv_pos.mpr hδ₀) _, fun y ↦ ?_⟩
  rcases le_or_gt ‖y‖ δ₀⁻¹ with hy | hy
  · have hle : ‖y‖ ^ (m - 1) ≤ (δ₀⁻¹) ^ (m - 1) :=
      Real.rpow_le_rpow (norm_nonneg y) hy (sub_nonneg.mpr hm)
    have hpos : 0 ≤ δ₀ * japaneseBracketPow m y :=
      mul_nonneg hδ₀.le (japaneseBracketPow_pos m y).le
    linarith
  · have hy_pos : 0 < ‖y‖ := (inv_pos.mpr hδ₀).trans hy
    have hinv : ‖y‖⁻¹ ≤ δ₀ := inv_le_of_inv_le₀ hδ₀ hy.le
    have hsplit : ‖y‖ ^ (m - 1) = ‖y‖⁻¹ * ‖y‖ ^ m := by
      rw [Real.rpow_sub_one hy_pos.ne' m, div_eq_mul_inv, mul_comm]
    have hdom : ‖y‖ ^ (m - 1) ≤ δ₀ * japaneseBracketPow m y := by
      rw [hsplit]
      calc ‖y‖⁻¹ * ‖y‖ ^ m ≤ δ₀ * ‖y‖ ^ m :=
            mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hy_pos.le m)
        _ ≤ δ₀ * japaneseBracketPow m y :=
            mul_le_mul_of_nonneg_left
              (norm_rpow_le_japaneseBracketPow (zero_le_one.trans hm) y) hδ₀.le
    have hCpos : 0 < (δ₀⁻¹) ^ (m - 1) := Real.rpow_pos_of_pos (inv_pos.mpr hδ₀) _
    linarith

/-- Dissipative Lyapunov drift inequality for `japaneseBracketPow m`: if `IsDissipativeDrift lam f`
and `1 ≤ m ≤ 2`, there exists `C > 0` such that
`fderiv ℝ (japaneseBracketPow m) y (f y) ≤ C - (m * lam / 2) * japaneseBracketPow m y` for all
`y`. -/
theorem fderiv_japaneseBracketPow_drift_le {lam m : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hdiss : IsDissipativeDrift lam f) (hm1 : 1 ≤ m) (hm2 : m ≤ 2) :
    ∃ C > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (japaneseBracketPow m) y (f y) ≤
        C - (m * lam / 2) * japaneseBracketPow m y := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm1
  have hlam_pos : 0 < lam := hdiss.pos
  let K : ℝ := ‖f 0‖ + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    rpow_sub_one_le_mul_japaneseBracketPow_add (d := d) hm1
      (div_pos (half_pos hlam_pos) hK_pos)
  refine ⟨m * lam + m * K * C₁, by positivity, fun y ↦ ?_⟩
  rw [fderiv_japaneseBracketPow_apply]
  have hinner : ⟪y, f y⟫_ℝ ≤ -lam * ‖y‖ ^ 2 + K * ‖y‖ := by
    have hd := hdiss.inner_sub_le y 0
    simp only [sub_zero] at hd
    have hdecomp : ⟪f y - f 0, y⟫_ℝ = ⟪y, f y⟫_ℝ - ⟪y, f 0⟫_ℝ := by
      rw [inner_sub_left, real_inner_comm (f y) y, real_inner_comm (f 0) y]
    have hcs : ⟪y, f 0⟫_ℝ ≤ K * ‖y‖ := by
      calc ⟪y, f 0⟫_ℝ ≤ ‖y‖ * ‖f 0‖ := real_inner_le_norm y (f 0)
        _ ≤ ‖y‖ * K := mul_le_mul_of_nonneg_left (by simp [K]) (norm_nonneg y)
        _ = K * ‖y‖ := mul_comm _ _
    linarith
  have hfac_pos : 0 ≤ m * (‖y‖ ^ 2 + 1) ^ (m / 2 - 1) := by positivity
  have hstep1 : m * (‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * ⟪y, f y⟫_ℝ ≤
      -m * lam * ((‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * ‖y‖ ^ 2) +
        m * K * ((‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * ‖y‖) := by
    calc m * (‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * ⟪y, f y⟫_ℝ
        ≤ m * (‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * (-lam * ‖y‖ ^ 2 + K * ‖y‖) :=
          mul_le_mul_of_nonneg_left hinner hfac_pos
      _ = -m * lam * ((‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * ‖y‖ ^ 2) +
            m * K * ((‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * ‖y‖) := by ring
  have hquad : japaneseBracketPow m y - 1 ≤ (‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * ‖y‖ ^ 2 := by
    have hpow1 : (‖y‖ ^ 2 + 1) ^ (m / 2 - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖y‖]) (by linarith)
    have hid : (‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * (‖y‖ ^ 2 + 1) = japaneseBracketPow m y := by
      rw [japaneseBracketPow_def, ← Real.rpow_add_one (by positivity : ‖y‖ ^ 2 + 1 ≠ 0)]
      ring_nf
    linarith
  have hlin : m * K * ((‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * ‖y‖) ≤
      (m * lam / 2) * japaneseBracketPow m y + m * K * C₁ := by
    calc m * K * ((‖y‖ ^ 2 + 1) ^ (m / 2 - 1) * ‖y‖)
        ≤ m * K * ‖y‖ ^ (m - 1) :=
          mul_le_mul_of_nonneg_left (rpow_japaneseBracket_factor_mul_norm_le hm1 hm2 y)
            (by positivity)
      _ ≤ m * K * ((lam / 2 / K) * japaneseBracketPow m y + C₁) :=
          mul_le_mul_of_nonneg_left (hC₁ y) (by positivity)
      _ = (m * lam / 2) * japaneseBracketPow m y + m * K * C₁ := by
          field_simp [hK_pos.ne']
  have hmlam_pos : 0 < m * lam := mul_pos hm_pos hlam_pos
  nlinarith

end JapaneseBracketPow

/-! ### 4. Càdlàg left-limit jump countability and Lebesgue integral invariance -/

section CadlagLeftLim

/-- For any path `g : ℝ → E` into a second-countable normed additive group whose restriction to
`ℝ≥0` is càdlàg, the set of nonnegative jump times `{t ≥ 0 | pathLeftLim g t ≠ g t}` is
countable. -/
theorem countable_pathLeftLim_ne_of_isCadlag {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {g : ℝ → E} (hg : IsCadlag (fun t : ℝ≥0 ↦ g (t : ℝ))) :
    {t : ℝ | 0 ≤ t ∧ pathLeftLim g t ≠ g t}.Countable := by
  let B : Set (Set E) := countableBasis E
  have hB_cnt : B.Countable := countable_countableBasis E
  have hB_bas : IsTopologicalBasis B := isBasis_countableBasis E
  let S (U : Set E) (n : ℕ) : Set ℝ :=
    {t : ℝ | g t ∉ U ∧ ∀ s ∈ Ioo (t - ((n : ℝ) + 1)⁻¹) t, g s ∈ U}
  have hS_cnt (U : Set E) (n : ℕ) : (S U n).Countable := by
    have hinj : Function.Injective (fun t : S U n ↦ ⌊((n : ℝ) + 1) * t.1⌋) := by
      intro t₁ t₂ hfl
      by_contra hne
      wlog hlt : t₁.1 < t₂.1 generalizing t₁ t₂
      · exact this hfl.symm (Ne.symm hne)
          (lt_of_le_of_ne (not_lt.mp hlt) (Subtype.coe_ne_coe.mpr (Ne.symm hne)))
      have hgap : t₁.1 ≤ t₂.1 - ((n : ℝ) + 1)⁻¹ := by
        by_contra hgt
        push Not at hgt
        exact t₁.2.1 (t₂.2.2 t₁.1 ⟨hgt, hlt⟩)
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have hmul : ((n : ℝ) + 1) * t₁.1 + 1 ≤ ((n : ℝ) + 1) * t₂.1 := by
        have h := mul_le_mul_of_nonneg_left hgap hn.le
        rw [mul_sub, mul_inv_cancel₀ hn.ne'] at h
        linarith
      have h1 : ((⌊((n : ℝ) + 1) * t₁.1⌋ + 1 : ℤ) : ℝ) ≤ ((n : ℝ) + 1) * t₂.1 := by
        push_cast
        linarith [Int.floor_le (((n : ℝ) + 1) * t₁.1)]
      have hfl_lt : ⌊((n : ℝ) + 1) * t₁.1⌋ < ⌊((n : ℝ) + 1) * t₂.1⌋ :=
        (Int.lt_succ _).trans_le (Int.le_floor.mpr h1)
      exact hfl_lt.ne hfl
    exact hinj.countable
  refine (hB_cnt.biUnion fun U _ ↦ countable_iUnion fun n ↦ hS_cnt U n).mono ?_
  rintro t ⟨ht0, hne⟩
  have ht : 0 < t := lt_of_le_of_ne ht0 fun h0 ↦ hne (by simp [← h0])
  have hopen : IsOpen ({g t}ᶜ : Set E) := isClosed_singleton.isOpen_compl
  obtain ⟨U, hUB, hlU, hUsub⟩ :=
    hB_bas.mem_nhds_iff.mp (hopen.mem_nhds (mem_compl_singleton_iff.mpr hne))
  have hev : ∀ᶠ s in 𝓝[<] t, g s ∈ U :=
    (tendsto_pathLeftLim hg ht).eventually ((hB_bas.isOpen hUB).mem_nhds hlU)
  obtain ⟨a, hat, haU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hat)
  refine mem_biUnion hUB
    (mem_iUnion.mpr ⟨n, fun hgt ↦ hUsub hgt rfl, fun s hs ↦ haU ⟨?_, hs.2⟩⟩)
  have hn' : ((n : ℝ) + 1)⁻¹ < t - a := by simpa [one_div] using hn
  linarith [hs.1]

/-- A càdlàg path on `[0, ∞)` into a second-countable normed additive group agrees almost
everywhere with `pathLeftLim g` under Lebesgue measure restricted to `[0, ∞)`. -/
theorem ae_restrict_Ici_pathLeftLim_eq_of_isCadlag {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {g : ℝ → E} (hg : IsCadlag (fun t : ℝ≥0 ↦ g (t : ℝ))) :
    pathLeftLim g =ᵐ[volume.restrict (Set.Ici (0 : ℝ))] g := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ici, ae_iff]
  have heq : {t : ℝ | ¬ (t ∈ Ici (0 : ℝ) → pathLeftLim g t = g t)} =
      {t : ℝ | 0 ≤ t ∧ pathLeftLim g t ≠ g t} := by
    ext t
    simp [not_imp]
  rw [heq]
  exact (countable_pathLeftLim_ne_of_isCadlag hg).measure_zero volume

/-- Replacing a càdlàg path `g` by its left-limit process `pathLeftLim g` inside any post-composed
integrand `φ` leaves the Bochner set integral over `[a, b]` unchanged whenever `0 ≤ a`. -/
theorem setIntegral_Icc_comp_pathLeftLim_eq_of_isCadlag {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → E} (hg : IsCadlag (fun t : ℝ≥0 ↦ g (t : ℝ))) (φ : E → F)
    {a b : ℝ} (ha : 0 ≤ a) :
    ∫ s in Set.Icc a b, φ (pathLeftLim g s) = ∫ s in Set.Icc a b, φ (g s) := by
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp
    (ae_restrict_Ici_pathLeftLim_eq_of_isCadlag hg)] with s hs hsab
  exact congrArg φ (hs (ha.trans hsab.1))

end CadlagLeftLim

end PaperLib.ProbabilityTheory
