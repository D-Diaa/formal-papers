module

public import PaperLib.Analysis.RotationalWaterWaves.StreamFormulation
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Dubreil-Jacotin Transformation and Quasilinear Elliptic Height Equation

This module formalizes the semi-hodograph transformation introduced by Dubreil-Jacotin for
two-dimensional steady rotational water waves without stagnation points ($\partial_y \psi < 0$),
flattening the free-boundary fluid domain $\Omega_{\mathrm{fluid}}(d, \eta)$ onto the fixed
horizontal strip $R_{\mathrm{DJ}}(p_0) = \mathbb{R} \times (p_0, 0)$ and transforming the
free-boundary stream-function vorticity problem into a quasilinear uniformly elliptic
boundary-value problem for the streamline height function $h(q, p) = y + d$:

We establish: (1) open and closed strips (`WaterWave.djStrip`, `WaterWave.closedDJStrip`),
the symmetric coefficient matrix `WaterWave.djMatrix`, interior operator `WaterWave.djOperator`,
and boundary-value problem `WaterWave.SatisfiesDJHeightProblem`; (2) determinant, trace, quadratic
form, positive definiteness, quantitative ellipticity constants (`WaterWave.djLowerEllipticity`,
`WaterWave.djUpperEllipticity`), the `TauCeti.PDE.UniformlyEllipticOn` bridge, and the divergence
identity; (3) `WaterWave.IsSemiHodographPair`, domain bijections, the chain-rule derivative
dictionary up to the boundary, the two-way `iff` equivalence with `SatisfiesStreamWaterWave`, and
nontrivial positive and negative witnesses.

## Main declarations

* `WaterWave.djStrip`, `WaterWave.closedDJStrip`, `WaterWave.closure_djStrip_eq_closedDJStrip`:
  open and closed Dubreil-Jacotin strips and their closure.
* `WaterWave.djMatrix`, `WaterWave.det_djMatrix`, `WaterWave.trace_djMatrix`,
  `WaterWave.toQuadraticForm_djMatrix`, `WaterWave.posDef_djMatrix`: principal coefficient matrix,
  determinant, trace, quadratic form, and positive definiteness.
* `WaterWave.djLowerEllipticity`, `WaterWave.djUpperEllipticity`,
  `WaterWave.uniformlyEllipticOn_djMatrix`: quantitative ellipticity constants and
  `TauCeti.PDE.UniformlyEllipticOn` bridge.
* `WaterWave.djOperator`, `WaterWave.SatisfiesDJHeightProblem`,
  `WaterWave.djOperator_div_eq_divergence`: quasilinear operator, height problem, and divergence
  identity.
* `WaterWave.IsSemiHodographPair`, `WaterWave.IsSemiHodographPair.bijOn_fluidDomain`,
  `WaterWave.satisfiesStreamWaterWave_iff_satisfiesDJHeightProblem`: semi-hodograph domain
  bijections, chain-rule dictionary, and two-way stream/height equivalence.
-/

@[expose] public section
noncomputable section

namespace WaterWave

open Matrix Set
open scoped ContDiff Topology

/-! ### Dubreil-Jacotin strip, coefficient matrix, operator, and height problem -/

section Definitions

/-- Open Dubreil-Jacotin strip
$R_{\mathrm{DJ}}(p_0) = \{(q, p) \in \mathbb{R}^2 : p_0 < p < 0\}$. -/
def djStrip (p₀ : ℝ) : Set (ℝ × ℝ) := {qp | p₀ < qp.2 ∧ qp.2 < 0}

/-- Definitional set formula for `djStrip`. -/
lemma djStrip_def (p₀ : ℝ) : djStrip p₀ = {qp | p₀ < qp.2 ∧ qp.2 < 0} := rfl

/-- Membership characterization of `djStrip`. -/
@[simp, grind =] lemma mem_djStrip {p₀ : ℝ} {qp : ℝ × ℝ} :
    qp ∈ djStrip p₀ ↔ p₀ < qp.2 ∧ qp.2 < 0 := Iff.rfl

/-- The open Dubreil-Jacotin strip $R_{\mathrm{DJ}}(p_0)$ is open in $\mathbb{R}^2$. -/
theorem isOpen_djStrip (p₀ : ℝ) : IsOpen (djStrip p₀) :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)

/-- Closed Dubreil-Jacotin strip
$\overline{R}_{\mathrm{DJ}}(p_0) = \{(q, p) \in \mathbb{R}^2 : p_0 \le p \le 0\}$. -/
def closedDJStrip (p₀ : ℝ) : Set (ℝ × ℝ) := {qp | p₀ ≤ qp.2 ∧ qp.2 ≤ 0}

/-- Definitional set formula for `closedDJStrip`. -/
lemma closedDJStrip_def (p₀ : ℝ) : closedDJStrip p₀ = {qp | p₀ ≤ qp.2 ∧ qp.2 ≤ 0} := rfl

/-- Membership characterization of `closedDJStrip`. -/
@[simp, grind =] lemma mem_closedDJStrip {p₀ : ℝ} {qp : ℝ × ℝ} :
    qp ∈ closedDJStrip p₀ ↔ p₀ ≤ qp.2 ∧ qp.2 ≤ 0 := Iff.rfl

/-- Every point of the open Dubreil-Jacotin strip lies in the closed Dubreil-Jacotin strip. -/
theorem djStrip_subset_closedDJStrip (p₀ : ℝ) : djStrip p₀ ⊆ closedDJStrip p₀ :=
  fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁.le, h₂.le⟩

/-- The closed Dubreil-Jacotin strip $\overline{R}_{\mathrm{DJ}}(p_0)$ is closed in
$\mathbb{R}^2$. -/
theorem isClosed_closedDJStrip (p₀ : ℝ) : IsClosed (closedDJStrip p₀) :=
  (isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_const)

/-- For $p_0 < 0$, the closure of $R_{\mathrm{DJ}}(p_0)$ equals
$\overline{R}_{\mathrm{DJ}}(p_0)$. -/
theorem closure_djStrip_eq_closedDJStrip {p₀ : ℝ} (hp₀ : p₀ < 0) :
    closure (djStrip p₀) = closedDJStrip p₀ := by
  refine Subset.antisymm ((isClosed_closedDJStrip p₀).closure_subset_iff.mpr
    (djStrip_subset_closedDJStrip p₀)) ?_
  rintro ⟨q, p⟩ ⟨hp₁, hp₂⟩
  have hp_cl : p ∈ closure (Ioo p₀ 0) := by rw [closure_Ioo hp₀.ne]; exact ⟨hp₁, hp₂⟩
  rw [mem_closure_iff] at hp_cl ⊢
  intro U hU hqpU
  obtain ⟨p', hp'U, hp'Ioo⟩ := hp_cl _ (hU.preimage (by fun_prop)) hqpU
  exact ⟨(q, p'), hp'U, hp'Ioo⟩

/-- Symmetric $2 \times 2$ principal coefficient matrix
$A_{\mathrm{DJ}}(r, s) = \begin{pmatrix} 1 & -r/s \\ -r/s & (1 + r^2)/s^2 \end{pmatrix}$ of the
quasilinear Dubreil-Jacotin operator at slope $(r, s) = (\partial_q h, \partial_p h)$. -/
def djMatrix (r s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -(r / s) | 1, 0 => -(r / s) | 1, 1 => (1 + r ^ 2) / s ^ 2

/-- Definitional matrix formula for `djMatrix`. -/
lemma djMatrix_def (r s : ℝ) :
    djMatrix r s = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => -(r / s) | 1, 0 => -(r / s) | 1, 1 => (1 + r ^ 2) / s ^ 2 := rfl

/-- $(0, 0)$ entry of `djMatrix`. -/
@[simp, grind =] lemma djMatrix_zero_zero (r s : ℝ) : djMatrix r s 0 0 = 1 := rfl

/-- $(0, 1)$ entry of `djMatrix`. -/
@[simp, grind =] lemma djMatrix_zero_one (r s : ℝ) : djMatrix r s 0 1 = -(r / s) := rfl

/-- $(1, 0)$ entry of `djMatrix`. -/
@[simp, grind =] lemma djMatrix_one_zero (r s : ℝ) : djMatrix r s 1 0 = -(r / s) := rfl

/-- $(1, 1)$ entry of `djMatrix`. -/
@[simp, grind =] lemma djMatrix_one_one (r s : ℝ) : djMatrix r s 1 1 = (1 + r ^ 2) / s ^ 2 := rfl

/-- The Dubreil-Jacotin principal coefficient matrix $A_{\mathrm{DJ}}(r, s)$ is symmetric. -/
theorem isSymm_djMatrix (r s : ℝ) : (djMatrix r s).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Quasilinear Dubreil-Jacotin interior differential operator
$\mathcal{N}_{\mathrm{DJ}}(h, q, p) = \frac{1 + (\partial_q h)^2}{(\partial_p h)^2}\partial_{pp} h
- 2\frac{\partial_q h}{\partial_p h}\partial_{qp} h + \partial_{qq} h$. -/
def djOperator (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  (1 + curriedPartialX h q p ^ 2) / curriedPartialY h q p ^ 2 * curriedPartialYY h q p -
    2 * (curriedPartialX h q p / curriedPartialY h q p) * curriedPartialXY h q p +
    curriedPartialXX h q p

/-- Definitional function formula for `djOperator`. -/
lemma djOperator_def (h : ℝ → ℝ → ℝ) : djOperator h = fun q p ↦
    (1 + curriedPartialX h q p ^ 2) / curriedPartialY h q p ^ 2 * curriedPartialYY h q p -
      2 * (curriedPartialX h q p / curriedPartialY h q p) * curriedPartialXY h q p +
      curriedPartialXX h q p := rfl

/-- Pointwise evaluation of `djOperator`. -/
@[simp, grind =] lemma djOperator_apply (h : ℝ → ℝ → ℝ) (q p : ℝ) : djOperator h q p =
    (1 + curriedPartialX h q p ^ 2) / curriedPartialY h q p ^ 2 * curriedPartialYY h q p -
      2 * (curriedPartialX h q p / curriedPartialY h q p) * curriedPartialXY h q p +
      curriedPartialXX h q p := rfl

/-- Quasilinear elliptic Dubreil-Jacotin height boundary-value problem on
$\overline{R}_{\mathrm{DJ}}(p_0)$ with relative mass flux $p_0 < 0$, gravity $g$, Bernoulli
constant $Q$, and vorticity function $\gamma : \mathbb{R} \to \mathbb{R}$: strict vertical
monotonicity $\partial_p h > 0$ on $\overline{R}_{\mathrm{DJ}}(p_0)$, interior equation
$\mathcal{N}_{\mathrm{DJ}}(h, q, p) + \gamma(-p)\partial_p h(q, p) = 0$ on $R_{\mathrm{DJ}}(p_0)$,
flat-bed condition $h(q, p_0) = 0$, and oblique quadratic Bernoulli boundary condition
$1 + (\partial_q h(q, 0))^2 + (2 g h(q, 0) - Q)(\partial_p h(q, 0))^2 = 0$ on $p = 0$. -/
def SatisfiesDJHeightProblem (p₀ g Q : ℝ) (γ : ℝ → ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  p₀ < 0 ∧ (∀ qp ∈ closedDJStrip p₀, 0 < curriedPartialY h qp.1 qp.2) ∧
    (∀ qp ∈ djStrip p₀, djOperator h qp.1 qp.2 + γ (-qp.2) * curriedPartialY h qp.1 qp.2 = 0) ∧
    (∀ q : ℝ, h q p₀ = 0) ∧
    (∀ q : ℝ, 1 + curriedPartialX h q 0 ^ 2 + (2 * g * h q 0 - Q) * curriedPartialY h q 0 ^ 2 = 0)

/-- Definitional unfolding of `SatisfiesDJHeightProblem`. -/
@[simp, grind =] lemma satisfiesDJHeightProblem_iff {p₀ g Q : ℝ} {γ : ℝ → ℝ} {h : ℝ → ℝ → ℝ} :
    SatisfiesDJHeightProblem p₀ g Q γ h ↔ p₀ < 0 ∧
      (∀ qp ∈ closedDJStrip p₀, 0 < curriedPartialY h qp.1 qp.2) ∧
      (∀ qp ∈ djStrip p₀, djOperator h qp.1 qp.2 + γ (-qp.2) * curriedPartialY h qp.1 qp.2 = 0) ∧
      (∀ q : ℝ, h q p₀ = 0) ∧
      (∀ q : ℝ,
        1 + curriedPartialX h q 0 ^ 2 + (2 * g * h q 0 - Q) * curriedPartialY h q 0 ^ 2 = 0) :=
  Iff.rfl

section DJAccessors
variable {p₀ g Q : ℝ} {γ : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
/-- Strict negativity of the relative mass flux $p_0 < 0$. -/
theorem SatisfiesDJHeightProblem.flux_neg (hh : SatisfiesDJHeightProblem p₀ g Q γ h) : p₀ < 0 :=
  hh.1

/-- Strict positivity $\partial_p h(q, p) > 0$ throughout $\overline{R}_{\mathrm{DJ}}(p_0)$. -/
theorem SatisfiesDJHeightProblem.partialY_pos (hh : SatisfiesDJHeightProblem p₀ g Q γ h)
    {qp : ℝ × ℝ} (hqp : qp ∈ closedDJStrip p₀) : 0 < curriedPartialY h qp.1 qp.2 := hh.2.1 qp hqp

/-- Interior quasilinear Dubreil-Jacotin vorticity equation on $R_{\mathrm{DJ}}(p_0)$. -/
theorem SatisfiesDJHeightProblem.interior_eq (hh : SatisfiesDJHeightProblem p₀ g Q γ h)
    {qp : ℝ × ℝ} (hqp : qp ∈ djStrip p₀) :
    djOperator h qp.1 qp.2 + γ (-qp.2) * curriedPartialY h qp.1 qp.2 = 0 := hh.2.2.1 qp hqp

/-- Flat-bed homogeneous Dirichlet boundary condition $h(q, p_0) = 0$. -/
theorem SatisfiesDJHeightProblem.bed_eq (hh : SatisfiesDJHeightProblem p₀ g Q γ h) (q : ℝ) :
    h q p₀ = 0 := hh.2.2.2.1 q

/-- Free-surface quadratic oblique boundary condition along $p = 0$. -/
theorem SatisfiesDJHeightProblem.bernoulli_surface (hh : SatisfiesDJHeightProblem p₀ g Q γ h)
    (q : ℝ) :
    1 + curriedPartialX h q 0 ^ 2 + (2 * g * h q 0 - Q) * curriedPartialY h q 0 ^ 2 = 0 :=
  hh.2.2.2.2 q
end DJAccessors

end Definitions

/-! ### Uniform ellipticity, `TauCeti` bridge, and divergence-form identity -/

section EllipticityAndDivergence

/-- Determinant of the Dubreil-Jacotin coefficient matrix: $\det A_{\mathrm{DJ}}(r, s) = 1 / s^2$
for every $r, s \in \mathbb{R}$. -/
theorem det_djMatrix (r s : ℝ) : (djMatrix r s).det = 1 / s ^ 2 := by
  rw [Matrix.det_fin_two, djMatrix_zero_zero, djMatrix_zero_one, djMatrix_one_zero,
    djMatrix_one_one]
  by_cases hs : s = 0; · simp [hs]
  field_simp [hs]; ring

/-- Strict positivity $\det A_{\mathrm{DJ}}(r, s) > 0$ whenever $s \neq 0$. -/
theorem det_djMatrix_pos {r s : ℝ} (hs : s ≠ 0) : 0 < (djMatrix r s).det := by
  rw [det_djMatrix]; positivity

/-- Additive form of the trace: $\mathrm{tr}\,A_{\mathrm{DJ}}(r, s) = 1 + (1 + r^2) / s^2$. -/
theorem trace_djMatrix_eq_add (r s : ℝ) : (djMatrix r s).trace = 1 + (1 + r ^ 2) / s ^ 2 := by
  rw [Matrix.trace_fin_two, djMatrix_zero_zero, djMatrix_one_one]

/-- Single-fraction form of the trace: $\mathrm{tr}\,A_{\mathrm{DJ}}(r, s) = (1 + r^2 + s^2) / s^2$
whenever $s \neq 0$. -/
theorem trace_djMatrix {r s : ℝ} (hs : s ≠ 0) :
    (djMatrix r s).trace = (1 + r ^ 2 + s ^ 2) / s ^ 2 := by
  rw [trace_djMatrix_eq_add]; field_simp [hs]; ring

/-- Strict positivity of $\mathrm{tr}\,A_{\mathrm{DJ}}(r, s)$ for all $r, s \in \mathbb{R}$. -/
theorem trace_djMatrix_pos (r s : ℝ) : 0 < (djMatrix r s).trace := by
  rw [trace_djMatrix_eq_add]; positivity

/-- Completed-square formula for the Euclidean quadratic form of $A_{\mathrm{DJ}}(r, s)$:
$\langle \xi, A_{\mathrm{DJ}}(r, s)\xi \rangle =
(\xi_0 - \frac{r}{s}\xi_1)^2 + \frac{\xi_1^2}{s^2}$. -/
theorem toQuadraticForm_djMatrix (r s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (djMatrix r s).toQuadraticForm' ξ = (ξ 0 - r / s * ξ 1) ^ 2 + ξ 1 ^ 2 / s ^ 2 := by
  rw [Matrix.toQuadraticForm'_apply]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, djMatrix_zero_zero, djMatrix_zero_one,
    djMatrix_one_zero, djMatrix_one_one]
  ring

/-- Pointwise nonnegativity of the quadratic form of $A_{\mathrm{DJ}}(r, s)$. -/
theorem toQuadraticForm_djMatrix_nonneg (r s : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ (djMatrix r s).toQuadraticForm' ξ := by
  rw [toQuadraticForm_djMatrix]; positivity

/-- When $s \neq 0$, the quadratic form $\langle \xi, A_{\mathrm{DJ}}(r, s)\xi \rangle$ vanishes if
and only if $\xi = 0$. -/
theorem toQuadraticForm_djMatrix_eq_zero_iff {r s : ℝ} (hs : s ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    (djMatrix r s).toQuadraticForm' ξ = 0 ↔ ξ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp⟩
  rw [toQuadraticForm_djMatrix] at h
  have h1 : ξ 1 ^ 2 / s ^ 2 = 0 := by
    nlinarith [sq_nonneg (ξ 0 - r / s * ξ 1), div_nonneg (sq_nonneg (ξ 1)) (sq_nonneg s)]
  have hξ1 : ξ 1 = 0 := by
    rcases div_eq_zero_iff.mp h1 with hsq | hbad
    · exact sq_eq_zero_iff.mp hsq
    · exact absurd hbad (pow_ne_zero 2 hs)
  have hξ0 : ξ 0 = 0 := by
    rw [hξ1] at h
    exact sq_eq_zero_iff.mp
      (by linarith [show (ξ 0 - r / s * 0) ^ 2 + (0 : ℝ) ^ 2 / s ^ 2 = ξ 0 ^ 2 by ring])
  ext i; fin_cases i <;> assumption

/-- Whenever $s \neq 0$, the symmetric matrix $A_{\mathrm{DJ}}(r, s)$ is positive definite. -/
theorem posDef_djMatrix {r s : ℝ} (hs : s ≠ 0) : (djMatrix r s).PosDef := by
  refine Matrix.PosDef.of_toQuadraticForm' (isSymm_djMatrix r s) fun ξ hξ ↦ ?_
  let ζ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ξ
  have hζ : ζ ≠ 0 := by simpa [ζ] using hξ
  exact lt_of_le_of_ne (toQuadraticForm_djMatrix_nonneg r s ζ)
    (Ne.symm (mt (toQuadraticForm_djMatrix_eq_zero_iff hs ζ).mp hζ))

/-- Explicit lower uniform ellipticity constant
$\lambda_{\mathrm{DJ}}(M_1, M_2) = \frac{1}{1 + M_1^2 + M_2^2}$ on bounded-slope regimes
$|r| \le M_1$, $|s| \le M_2$. -/
def djLowerEllipticity (M₁ M₂ : ℝ) : ℝ := 1 / (1 + M₁ ^ 2 + M₂ ^ 2)

/-- Definitional function formula for `djLowerEllipticity`. -/
lemma djLowerEllipticity_def (M₁ : ℝ) :
    djLowerEllipticity M₁ = fun M₂ ↦ 1 / (1 + M₁ ^ 2 + M₂ ^ 2) := rfl

/-- Pointwise evaluation of `djLowerEllipticity`. -/
@[simp, grind =] lemma djLowerEllipticity_apply (M₁ M₂ : ℝ) :
    djLowerEllipticity M₁ M₂ = 1 / (1 + M₁ ^ 2 + M₂ ^ 2) := rfl

/-- Strict positivity of `djLowerEllipticity` for all $M_1, M_2 \in \mathbb{R}$. -/
theorem djLowerEllipticity_pos (M₁ M₂ : ℝ) : 0 < djLowerEllipticity M₁ M₂ := by
  rw [djLowerEllipticity_apply]; positivity

/-- Explicit upper uniform ellipticity constant
$\Lambda_{\mathrm{DJ}}(M_1, m_2) = 1 + \frac{1 + M_1^2}{m_2^2}$ on bounded-slope regimes
$|r| \le M_1$, $s \ge m_2 > 0$. -/
def djUpperEllipticity (M₁ m₂ : ℝ) : ℝ := 1 + (1 + M₁ ^ 2) / m₂ ^ 2

/-- Definitional function formula for `djUpperEllipticity`. -/
lemma djUpperEllipticity_def (M₁ : ℝ) :
    djUpperEllipticity M₁ = fun m₂ ↦ 1 + (1 + M₁ ^ 2) / m₂ ^ 2 := rfl

/-- Pointwise evaluation of `djUpperEllipticity`. -/
@[simp, grind =] lemma djUpperEllipticity_apply (M₁ m₂ : ℝ) :
    djUpperEllipticity M₁ m₂ = 1 + (1 + M₁ ^ 2) / m₂ ^ 2 := rfl

/-- Strict positivity of `djUpperEllipticity` for all $M_1, m_2 \in \mathbb{R}$. -/
theorem djUpperEllipticity_pos (M₁ m₂ : ℝ) : 0 < djUpperEllipticity M₁ m₂ := by
  rw [djUpperEllipticity_apply]; positivity

private lemma euclideanSpace_fin_two_norm_sq (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

/-- Lower quantitative ellipticity bound: whenever $|r| \le M_1$, $s \neq 0$, and $|s| \le M_2$,
one has $\lambda_{\mathrm{DJ}}(M_1, M_2)\|\xi\|^2 \le \langle \xi, A_{\mathrm{DJ}}(r, s)\xi \rangle$
for every $\xi \in \mathbb{R}^2$. -/
theorem djLowerEllipticity_mul_norm_sq_le_toQuadraticForm {r s M₁ M₂ : ℝ}
    (hr : |r| ≤ M₁) (hs_ne : s ≠ 0) (hs_le : |s| ≤ M₂) (ξ : EuclideanSpace ℝ (Fin 2)) :
    djLowerEllipticity M₁ M₂ * ‖ξ‖ ^ 2 ≤ (djMatrix r s).toQuadraticForm' ξ := by
  rw [djLowerEllipticity_apply, toQuadraticForm_djMatrix, euclideanSpace_fin_two_norm_sq]
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs_ne
  have hden_r : 0 < 1 + r ^ 2 + s ^ 2 := by positivity
  have hr2 : r ^ 2 ≤ M₁ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg ((abs_nonneg r).trans hr)])
  have hs2_le : s ^ 2 ≤ M₂ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg ((abs_nonneg s).trans hs_le)])
  have hstep1 : (ξ 0 ^ 2 + ξ 1 ^ 2) / (1 + M₁ ^ 2 + M₂ ^ 2) ≤
      (ξ 0 ^ 2 + ξ 1 ^ 2) / (1 + r ^ 2 + s ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hden_r (by linarith)
  have hstep2 : (ξ 0 ^ 2 + ξ 1 ^ 2) / (1 + r ^ 2 + s ^ 2) ≤
      (ξ 0 - r / s * ξ 1) ^ 2 + ξ 1 ^ 2 / s ^ 2 := by
    rw [div_le_iff₀ hden_r]
    have hkey : (((ξ 0 - r / s * ξ 1) ^ 2 + ξ 1 ^ 2 / s ^ 2) * (1 + r ^ 2 + s ^ 2) -
        (ξ 0 ^ 2 + ξ 1 ^ 2)) * s ^ 2 =
        (r * s * ξ 0 - (1 + r ^ 2) * ξ 1) ^ 2 + (s ^ 2 * ξ 0 - r * s * ξ 1) ^ 2 := by
      field_simp [hs_ne]; ring
    have hnonneg : 0 ≤ (((ξ 0 - r / s * ξ 1) ^ 2 + ξ 1 ^ 2 / s ^ 2) * (1 + r ^ 2 + s ^ 2) -
        (ξ 0 ^ 2 + ξ 1 ^ 2)) * s ^ 2 := by rw [hkey]; positivity
    linarith [nonneg_of_mul_nonneg_left hnonneg hs2]
  linarith [show 1 / (1 + M₁ ^ 2 + M₂ ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2) =
      (ξ 0 ^ 2 + ξ 1 ^ 2) / (1 + M₁ ^ 2 + M₂ ^ 2) by ring]

/-- Upper quantitative ellipticity bound: whenever $|r| \le M_1$ and $0 < m_2 \le |s|$, one has
$\langle \xi, A_{\mathrm{DJ}}(r, s)\xi \rangle \le \Lambda_{\mathrm{DJ}}(M_1, m_2)\|\xi\|^2$ for
every $\xi \in \mathbb{R}^2$. -/
theorem toQuadraticForm_djMatrix_le_djUpperEllipticity {r s M₁ m₂ : ℝ}
    (hr : |r| ≤ M₁) (hm₂ : 0 < m₂) (hs : m₂ ≤ |s|) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (djMatrix r s).toQuadraticForm' ξ ≤ djUpperEllipticity M₁ m₂ * ‖ξ‖ ^ 2 := by
  have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs; linarith
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs_ne
  rw [djUpperEllipticity_apply, toQuadraticForm_djMatrix, euclideanSpace_fin_two_norm_sq]
  have hdiff : (1 + (1 + r ^ 2) / s ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2) -
      ((ξ 0 - r / s * ξ 1) ^ 2 + ξ 1 ^ 2 / s ^ 2) =
      ξ 0 ^ 2 / s ^ 2 + (r / s * ξ 0 + ξ 1) ^ 2 := by field_simp [hs_ne]; ring
  have hstep1 : (ξ 0 - r / s * ξ 1) ^ 2 + ξ 1 ^ 2 / s ^ 2 ≤
      (1 + (1 + r ^ 2) / s ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
    nlinarith [sq_nonneg (r / s * ξ 0 + ξ 1), div_nonneg (sq_nonneg (ξ 0)) hs2.le]
  have hr2 : r ^ 2 ≤ M₁ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg ((abs_nonneg r).trans hr)])
  have hm2_sq : m₂ ^ 2 ≤ s ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hm₂])
  have hcoef : (1 + r ^ 2) / s ^ 2 ≤ (1 + M₁ ^ 2) / m₂ ^ 2 :=
    div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hm₂) hm2_sq
  nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]

private lemma abs_dotProduct_mulVec_le_of_symm_quad_bounds {A : Matrix (Fin 2) (Fin 2) ℝ} {Λ : ℝ}
    (hsymm : A.IsSymm)
    (hnonneg : ∀ ζ : EuclideanSpace ℝ (Fin 2), 0 ≤ A.toQuadraticForm' ζ)
    (hupper : ∀ ζ : EuclideanSpace ℝ (Fin 2), A.toQuadraticForm' ζ ≤ Λ * ‖ζ‖ ^ 2)
    (η ξ : EuclideanSpace ℝ (Fin 2)) :
    |η ⬝ᵥ (A *ᵥ ξ)| ≤ Λ * ‖η‖ * ‖ξ‖ := by
  by_cases hη0 : ‖η‖ = 0; · rw [norm_eq_zero.mp hη0]; simp
  by_cases hξ0 : ‖ξ‖ = 0; · rw [norm_eq_zero.mp hξ0]; simp
  have hη_pos : 0 < ‖η‖ := lt_of_le_of_ne (norm_nonneg η) (Ne.symm hη0)
  have hξ_pos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hξ0)
  let u : EuclideanSpace ℝ (Fin 2) := (‖η‖⁻¹ : ℝ) • η
  let v : EuclideanSpace ℝ (Fin 2) := (‖ξ‖⁻¹ : ℝ) • ξ
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη_pos), inv_mul_cancel₀ hη0]
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ0]
  have hvu : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by rw [← dotProduct_transpose_mulVec, hsymm.eq]
  have hpol_sub : 0 ≤ A.toQuadraticForm' u + A.toQuadraticForm' v - 2 * (u ⬝ᵥ (A *ᵥ v)) := by
    have h0 := hnonneg (u - v)
    simp only [Matrix.toQuadraticForm'_apply] at h0 ⊢
    change 0 ≤ (u.ofLp - v.ofLp) ⬝ᵥ (A *ᵥ (u.ofLp - v.ofLp)) at h0
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hvu] at h0; linarith
  have hpol_add : 0 ≤ A.toQuadraticForm' u + A.toQuadraticForm' v + 2 * (u ⬝ᵥ (A *ᵥ v)) := by
    have h0 := hnonneg (u + v)
    simp only [Matrix.toQuadraticForm'_apply] at h0 ⊢
    change 0 ≤ (u.ofLp + v.ofLp) ⬝ᵥ (A *ᵥ (u.ofLp + v.ofLp)) at h0
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hvu] at h0; linarith
  have hu_le : A.toQuadraticForm' u ≤ Λ := by simpa only [hu_norm, one_pow, mul_one] using hupper u
  have hv_le : A.toQuadraticForm' v ≤ Λ := by simpa only [hv_norm, one_pow, mul_one] using hupper v
  have habs_uv : |u ⬝ᵥ (A *ᵥ v)| ≤ Λ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hscale : η ⬝ᵥ (A *ᵥ ξ) = (u ⬝ᵥ (A *ᵥ v)) * (‖η‖ * ‖ξ‖) := by
    have hη_eq : η.ofLp = ‖η‖ • u.ofLp := by
      change η.ofLp = ‖η‖ • (‖η‖⁻¹ • η.ofLp); rw [smul_smul, mul_inv_cancel₀ hη0, one_smul]
    have hξ_eq : ξ.ofLp = ‖ξ‖ • v.ofLp := by
      change ξ.ofLp = ‖ξ‖ • (‖ξ‖⁻¹ • ξ.ofLp); rw [smul_smul, mul_inv_cancel₀ hξ0, one_smul]
    rw [hη_eq, hξ_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]; ring
  rw [hscale, abs_mul, abs_of_pos (mul_pos hη_pos hξ_pos), mul_assoc]
  exact mul_le_mul_of_nonneg_right habs_uv (by positivity)

/-- Direct bridge to `TauCeti.PDE.UniformlyEllipticOn`: on any Euclidean domain $\Omega$ where a
height function $h$ satisfies $|\partial_q h| \le M_1$ and $0 < m_2 \le \partial_p h \le M_2$, the
Dubreil-Jacotin principal coefficient field $z \mapsto A_{\mathrm{DJ}}(\partial_q h(z_0, z_1),
\partial_p h(z_0, z_1))$ is uniformly elliptic with explicit constants
`djLowerEllipticity M₁ M₂` and `djUpperEllipticity M₁ m₂`. -/
theorem uniformlyEllipticOn_djMatrix {Ω : Set (EuclideanSpace ℝ (Fin 2))} {h : ℝ → ℝ → ℝ}
    {M₁ m₂ M₂ : ℝ} (hm₂ : 0 < m₂) (hm₂M₂ : m₂ ≤ M₂)
    (hslopeX : ∀ z ∈ Ω, |curriedPartialX h (z 0) (z 1)| ≤ M₁)
    (hslopeY_low : ∀ z ∈ Ω, m₂ ≤ curriedPartialY h (z 0) (z 1))
    (hslopeY_high : ∀ z ∈ Ω, curriedPartialY h (z 0) (z 1) ≤ M₂) :
    TauCeti.PDE.UniformlyEllipticOn Ω
      (fun z ↦ djMatrix (curriedPartialX h (z 0) (z 1)) (curriedPartialY h (z 0) (z 1)))
      (djLowerEllipticity M₁ M₂) (djUpperEllipticity M₁ m₂) := by
  have hM₂_pos : 0 < M₂ := hm₂.trans_le hm₂M₂
  have hlam_le_one : djLowerEllipticity M₁ M₂ ≤ 1 := by
    rw [djLowerEllipticity_apply]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg M₁, sq_nonneg M₂]) (by positivity)
  have hone_le_Lam : 1 ≤ djUpperEllipticity M₁ m₂ := by
    rw [djUpperEllipticity_apply]; linarith [show 0 ≤ (1 + M₁ ^ 2) / m₂ ^ 2 by positivity]
  refine TauCeti.PDE.UniformlyEllipticOn.of_bounds (djLowerEllipticity_pos M₁ M₂)
    (hlam_le_one.trans hone_le_Lam) (fun {z} hz ξ ↦ ?_) (fun {z} hz η ξ ↦ ?_)
  · have hs_pos := hm₂.trans_le (hslopeY_low z hz)
    exact djLowerEllipticity_mul_norm_sq_le_toQuadraticForm (hslopeX z hz) hs_pos.ne'
      (by rw [abs_of_pos hs_pos]; exact hslopeY_high z hz) ξ
  · have hs_pos := hm₂.trans_le (hslopeY_low z hz)
    exact abs_dotProduct_mulVec_le_of_symm_quad_bounds (isSymm_djMatrix _ _)
      (toQuadraticForm_djMatrix_nonneg _ _) (toQuadraticForm_djMatrix_le_djUpperEllipticity
        (hslopeX z hz) hm₂ (by rw [abs_of_pos hs_pos]; exact hslopeY_low z hz)) η ξ

/-- Pointwise divergence-form identity for the Dubreil-Jacotin operator: whenever the first partial
derivatives of $h$ are slicewise differentiable at $(q, p)$, $\partial_{pq} h(q, p) =
\partial_{qp} h(q, p)$, and $\partial_p h(q, p) \neq 0$, one has
$\partial_q\!\left(\frac{\partial_q h}{\partial_p h}\right)(q, p) -
\partial_p\!\left(\frac{1 + (\partial_q h)^2}{2(\partial_p h)^2}\right)(q, p) =
\frac{\mathcal{N}_{\mathrm{DJ}}(h, q, p)}{\partial_p h(q, p)}$. -/
theorem djOperator_div_eq_divergence {h : ℝ → ℝ → ℝ} {q p : ℝ}
    (hqX : DifferentiableAt ℝ (fun q' ↦ curriedPartialX h q' p) q)
    (hqY : DifferentiableAt ℝ (fun q' ↦ curriedPartialY h q' p) q)
    (hpX : DifferentiableAt ℝ (fun p' ↦ curriedPartialX h q p') p)
    (hpY : DifferentiableAt ℝ (fun p' ↦ curriedPartialY h q p') p)
    (hcomm : curriedPartialYX h q p = curriedPartialXY h q p)
    (hp_ne : curriedPartialY h q p ≠ 0) :
    curriedPartialX (fun q' p' ↦ curriedPartialX h q' p' / curriedPartialY h q' p') q p -
      curriedPartialY
        (fun q' p' ↦ (1 + curriedPartialX h q' p' ^ 2) / (2 * curriedPartialY h q' p' ^ 2)) q p =
      djOperator h q p / curriedPartialY h q p := by
  have hd1 := hqX.hasDerivAt.div hqY.hasDerivAt hp_ne
  have hnum := (hasDerivAt_const p (1 : ℝ)).add (hpX.hasDerivAt.pow 2)
  have hden := (hpY.hasDerivAt.pow 2).const_mul 2
  have hd2 := hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp_ne))
  rw [curriedPartialX_eq_of_hasDerivAt (f := fun q' p' ↦
        curriedPartialX h q' p' / curriedPartialY h q' p') hd1,
    curriedPartialY_eq_of_hasDerivAt (f := fun q' p' ↦
        (1 + curriedPartialX h q' p' ^ 2) / (2 * curriedPartialY h q' p' ^ 2)) hd2,
    ← curriedPartialXX_apply, ← curriedPartialXY_apply, ← curriedPartialYX_apply,
    ← curriedPartialYY_apply, hcomm, djOperator_apply]
  norm_num; field_simp [hp_ne]; ring

/-- Equivalence between the non-divergence quasilinear interior equation
$\mathcal{N}_{\mathrm{DJ}}(h, q, p) + \gamma(-p)\partial_p h(q, p) = 0$ and the divergence-form
conservation law under $\partial_p h(q, p) > 0$. -/
theorem djOperator_add_vorticity_eq_zero_iff {h : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {q p : ℝ}
    (hqX : DifferentiableAt ℝ (fun q' ↦ curriedPartialX h q' p) q)
    (hqY : DifferentiableAt ℝ (fun q' ↦ curriedPartialY h q' p) q)
    (hpX : DifferentiableAt ℝ (fun p' ↦ curriedPartialX h q p') p)
    (hpY : DifferentiableAt ℝ (fun p' ↦ curriedPartialY h q p') p)
    (hcomm : curriedPartialYX h q p = curriedPartialXY h q p)
    (hp_pos : 0 < curriedPartialY h q p) :
    djOperator h q p + γ (-p) * curriedPartialY h q p = 0 ↔
      curriedPartialX (fun q' p' ↦ curriedPartialX h q' p' / curriedPartialY h q' p') q p -
        curriedPartialY
          (fun q' p' ↦ (1 + curriedPartialX h q' p' ^ 2) / (2 * curriedPartialY h q' p' ^ 2)) q p +
        γ (-p) = 0 := by
  have hp_ne : curriedPartialY h q p ≠ 0 := hp_pos.ne'
  rw [djOperator_div_eq_divergence hqX hqY hpX hpY hcomm hp_ne]
  refine ⟨fun heq ↦ by field_simp [hp_ne]; linarith, fun heq ↦ ?_⟩
  have hm := congr_arg (· * curriedPartialY h q p) heq
  field_simp [hp_ne] at hm; linarith

end EllipticityAndDivergence

/-! ### Semi-hodograph transformation and two-way equivalence -/

section SemiHodographEquivalence

/-- Forward Dubreil-Jacotin semi-hodograph map $(x, y) \mapsto (x, -\psi(x, y))$. -/
def semiHodographForward (ψ : ℝ → ℝ → ℝ) (xy : ℝ × ℝ) : ℝ × ℝ := (xy.1, -ψ xy.1 xy.2)

/-- Definitional function formula for `semiHodographForward`. -/
lemma semiHodographForward_def (ψ : ℝ → ℝ → ℝ) :
    semiHodographForward ψ = fun xy ↦ (xy.1, -ψ xy.1 xy.2) := rfl

/-- Pointwise evaluation of `semiHodographForward`. -/
@[simp, grind =] lemma semiHodographForward_apply (ψ : ℝ → ℝ → ℝ) (xy : ℝ × ℝ) :
    semiHodographForward ψ xy = (xy.1, -ψ xy.1 xy.2) := rfl

/-- Inverse Dubreil-Jacotin semi-hodograph map $(q, p) \mapsto (q, h(q, p) - d)$. -/
def semiHodographInverse (d : ℝ) (h : ℝ → ℝ → ℝ) (qp : ℝ × ℝ) : ℝ × ℝ := (qp.1, h qp.1 qp.2 - d)

/-- Definitional function formula for `semiHodographInverse`. -/
lemma semiHodographInverse_def (d : ℝ) (h : ℝ → ℝ → ℝ) :
    semiHodographInverse d h = fun qp ↦ (qp.1, h qp.1 qp.2 - d) := rfl

/-- Pointwise evaluation of `semiHodographInverse`. -/
@[simp, grind =] lemma semiHodographInverse_apply (d : ℝ) (h : ℝ → ℝ → ℝ) (qp : ℝ × ℝ) :
    semiHodographInverse d h qp = (qp.1, h qp.1 qp.2 - d) := rfl

/-- Semi-hodograph inverse relation linking a free-surface profile $\eta$, relative stream function
$\psi$, and streamline height function $h$ over bed depth $d$ and relative mass flux $p_0 < 0$:
(i) absence of stagnation $\partial_y \psi < 0$ on $\overline{\Omega}_{\mathrm{fluid}}(d, \eta)$ and
$\partial_p h > 0$ on $\overline{R}_{\mathrm{DJ}}(p_0)$;
(ii) for $(x, y) \in \overline{\Omega}_{\mathrm{fluid}}(d, \eta)$, $-\psi(x, y) \in [p_0, 0]$ and
$h(x, -\psi(x, y)) = y + d$;
(iii) for $(q, p) \in \overline{R}_{\mathrm{DJ}}(p_0)$, $h(q, p) - d \in [-d, \eta(q)]$,
$-\psi(q, h(q, p) - d) = p$, and $\eta(q) = h(q, 0) - d$. -/
def IsSemiHodographPair (d p₀ : ℝ) (η : ℝ → ℝ) (ψ h : ℝ → ℝ → ℝ) : Prop :=
  p₀ < 0 ∧ (∀ x : ℝ, -d < η x) ∧
    (∀ q ∈ closedFluidDomain d η, curriedPartialY ψ q.1 q.2 < 0) ∧
    (∀ qp ∈ closedDJStrip p₀, 0 < curriedPartialY h qp.1 qp.2) ∧
    (∀ q ∈ closedFluidDomain d η, (-ψ q.1 q.2) ∈ Icc p₀ 0 ∧ h q.1 (-ψ q.1 q.2) = q.2 + d) ∧
    (∀ qp ∈ closedDJStrip p₀, (h qp.1 qp.2 - d) ∈ Icc (-d) (η qp.1) ∧
      -ψ qp.1 (h qp.1 qp.2 - d) = qp.2) ∧
    (∀ q : ℝ, η q = h q 0 - d)

/-- Definitional unfolding of `IsSemiHodographPair`. -/
@[simp, grind =] lemma isSemiHodographPair_iff {d p₀ : ℝ} {η : ℝ → ℝ} {ψ h : ℝ → ℝ → ℝ} :
    IsSemiHodographPair d p₀ η ψ h ↔ p₀ < 0 ∧ (∀ x : ℝ, -d < η x) ∧
      (∀ q ∈ closedFluidDomain d η, curriedPartialY ψ q.1 q.2 < 0) ∧
      (∀ qp ∈ closedDJStrip p₀, 0 < curriedPartialY h qp.1 qp.2) ∧
      (∀ q ∈ closedFluidDomain d η, (-ψ q.1 q.2) ∈ Icc p₀ 0 ∧ h q.1 (-ψ q.1 q.2) = q.2 + d) ∧
      (∀ qp ∈ closedDJStrip p₀, (h qp.1 qp.2 - d) ∈ Icc (-d) (η qp.1) ∧
        -ψ qp.1 (h qp.1 qp.2 - d) = qp.2) ∧ (∀ q : ℝ, η q = h q 0 - d) := Iff.rfl

section PairProperties
variable {d p₀ : ℝ} {η : ℝ → ℝ} {ψ h : ℝ → ℝ → ℝ}
/-- Strict negativity of the relative mass flux $p_0 < 0$ for a semi-hodograph pair. -/
theorem IsSemiHodographPair.flux_neg (hp : IsSemiHodographPair d p₀ η ψ h) : p₀ < 0 := hp.1

/-- Strict positivity of fluid depth $\eta(x) > -d$ for a semi-hodograph pair. -/
theorem IsSemiHodographPair.bed_lt_surface (hp : IsSemiHodographPair d p₀ η ψ h) (x : ℝ) :
    -d < η x := hp.2.1 x

/-- Absence of stagnation $\partial_y \psi < 0$ on $\overline{\Omega}_{\mathrm{fluid}}(d, \eta)$. -/
theorem IsSemiHodographPair.partialY_psi_neg (hp : IsSemiHodographPair d p₀ η ψ h) {q : ℝ × ℝ}
    (hq : q ∈ closedFluidDomain d η) : curriedPartialY ψ q.1 q.2 < 0 := hp.2.2.1 q hq

/-- Strict vertical monotonicity $\partial_p h > 0$ on $\overline{R}_{\mathrm{DJ}}(p_0)$. -/
theorem IsSemiHodographPair.partialY_height_pos (hp : IsSemiHodographPair d p₀ η ψ h)
    {qp : ℝ × ℝ} (hqp : qp ∈ closedDJStrip p₀) :
    0 < curriedPartialY h qp.1 qp.2 := hp.2.2.2.1 qp hqp

/-- Stream-to-height range and left-inverse identity on
$\overline{\Omega}_{\mathrm{fluid}}(d, \eta)$. -/
theorem IsSemiHodographPair.height_comp_stream (hp : IsSemiHodographPair d p₀ η ψ h) {q : ℝ × ℝ}
    (hq : q ∈ closedFluidDomain d η) :
    (-ψ q.1 q.2) ∈ Icc p₀ 0 ∧ h q.1 (-ψ q.1 q.2) = q.2 + d := hp.2.2.2.2.1 q hq

/-- Height-to-stream range and right-inverse identity on $\overline{R}_{\mathrm{DJ}}(p_0)$. -/
theorem IsSemiHodographPair.stream_comp_height (hp : IsSemiHodographPair d p₀ η ψ h)
    {qp : ℝ × ℝ} (hqp : qp ∈ closedDJStrip p₀) :
    (h qp.1 qp.2 - d) ∈ Icc (-d) (η qp.1) ∧ -ψ qp.1 (h qp.1 qp.2 - d) = qp.2 :=
  hp.2.2.2.2.2.1 qp hqp

/-- Surface elevation recovery $\eta(q) = h(q, 0) - d$. -/
theorem IsSemiHodographPair.surface_eq (hp : IsSemiHodographPair d p₀ η ψ h) (q : ℝ) :
    η q = h q 0 - d := hp.2.2.2.2.2.2 q

/-- Free-surface Dirichlet normalization $\psi(q, \eta(q)) = 0$ forced by a semi-hodograph pair. -/
theorem IsSemiHodographPair.stream_surface (hp : IsSemiHodographPair d p₀ η ψ h) (q : ℝ) :
    ψ q (η q) = 0 := by
  have hinv := (hp.stream_comp_height (qp := (q, 0)) ⟨hp.flux_neg.le, le_rfl⟩).2
  rw [← hp.surface_eq q] at hinv; linarith

/-- Strict monotonicity of $p \mapsto h(q, p)$ on $[p_0, 0]$ for any $C^1$ height function in a
semi-hodograph pair. -/
theorem IsSemiHodographPair.strictMonoOn_height (hp : IsSemiHodographPair d p₀ η ψ h)
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (q : ℝ) :
    StrictMonoOn (fun p ↦ h q p) (Icc p₀ 0) := by
  have hcont : ContinuousOn (fun p ↦ h q p) (Icc p₀ 0) :=
    (hh.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Icc p₀ 0) hcont fun p hp_int ↦ ?_
  rw [interior_Icc] at hp_int; rw [← curriedPartialY_apply]
  exact hp.partialY_height_pos (qp := (q, p)) ⟨hp_int.1.le, hp_int.2.le⟩

/-- Flat-bed height condition $h(q, p_0) = 0$ forced by any $C^1$ semi-hodograph pair. -/
theorem IsSemiHodographPair.height_bed (hp : IsSemiHodographPair d p₀ η ψ h)
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (q : ℝ) :
    h q p₀ = 0 := by
  obtain ⟨hψ_mem, hh_bed⟩ := hp.height_comp_stream (q := (q, -d)) ⟨le_rfl, (hp.bed_lt_surface q).le⟩
  have hh_p₀_ge : 0 ≤ h q p₀ := by
    linarith [(hp.stream_comp_height (qp := (q, p₀)) ⟨le_rfl, hp.flux_neg.le⟩).1.1]
  have hh_le : h q p₀ ≤ h q (-ψ q (-d)) :=
    (hp.strictMonoOn_height hh q).monotoneOn ⟨le_rfl, hp.flux_neg.le⟩ hψ_mem hψ_mem.1
  linarith

/-- Flat-bed Dirichlet stream value $\psi(q, -d) = -p_0$ forced by any $C^1$ semi-hodograph pair. -/
theorem IsSemiHodographPair.stream_bed (hp : IsSemiHodographPair d p₀ η ψ h)
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (q : ℝ) :
    ψ q (-d) = -p₀ := by
  have hinv := (hp.stream_comp_height (qp := (q, p₀)) ⟨le_rfl, hp.flux_neg.le⟩).2
  rw [hp.height_bed hh q, zero_sub] at hinv; linarith

/-- The forward Dubreil-Jacotin map $(x, y) \mapsto (x, -\psi(x, y))$ is a bijection from
$\overline{\Omega}_{\mathrm{fluid}}(d, \eta)$ onto $\overline{R}_{\mathrm{DJ}}(p_0)$, with inverse
$(q, p) \mapsto (q, h(q, p) - d)$. -/
theorem IsSemiHodographPair.bijOn_closedFluidDomain (hp : IsSemiHodographPair d p₀ η ψ h) :
    BijOn (semiHodographForward ψ) (closedFluidDomain d η) (closedDJStrip p₀) := by
  refine BijOn.mk ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    exact ⟨(hp.height_comp_stream hxy).1.1, (hp.height_comp_stream hxy).1.2⟩
  · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    simp only [semiHodographForward_apply, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hψeq⟩
    have hy₁ := (hp.height_comp_stream h₁).2
    have hy₂ := (hp.height_comp_stream h₂).2
    dsimp only at hy₁ hy₂; rw [hψeq] at hy₁
    exact Prod.ext rfl (by linarith)
  · rintro ⟨q, p⟩ hqp
    obtain ⟨hy_mem, hψ_inv⟩ := hp.stream_comp_height hqp
    exact ⟨semiHodographInverse d h (q, p), ⟨hy_mem.1, hy_mem.2⟩, Prod.ext rfl hψ_inv⟩

/-- For any $C^1$ height function in a semi-hodograph pair, $(x, y) \mapsto (x, -\psi(x, y))$
restricts to a bijection from $\Omega_{\mathrm{fluid}}(d, \eta)$ onto $R_{\mathrm{DJ}}(p_0)$. -/
theorem IsSemiHodographPair.bijOn_fluidDomain (hp : IsSemiHodographPair d p₀ η ψ h)
    (hh : ContDiff ℝ 1 (Function.uncurry h)) :
    BijOn (semiHodographForward ψ) (fluidDomain d η) (djStrip p₀) := by
  refine BijOn.mk ?_ ?_ ?_
  · rintro ⟨x, y⟩ ⟨hy₁, hy₂⟩
    dsimp only at hy₁ hy₂
    obtain ⟨⟨hp₁, hp₂⟩, hhy⟩ := hp.height_comp_stream (q := (x, y)) ⟨hy₁.le, hy₂.le⟩
    dsimp only at hp₁ hp₂ hhy
    refine ⟨lt_of_le_of_ne hp₁ ?_, lt_of_le_of_ne hp₂ ?_⟩
    · intro heq; change p₀ = -ψ x y at heq; rw [← heq, hp.height_bed hh x] at hhy; linarith
    · intro heq; change -ψ x y = 0 at heq; rw [heq] at hhy; linarith [hp.surface_eq x]
  · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    exact hp.bijOn_closedFluidDomain.injOn (fluidDomain_subset_closedFluidDomain d η h₁)
      (fluidDomain_subset_closedFluidDomain d η h₂) heq
  · rintro ⟨q, p⟩ ⟨hp₁, hp₂⟩
    dsimp only at hp₁ hp₂
    have hcl : (q, p) ∈ closedDJStrip p₀ := ⟨hp₁.le, hp₂.le⟩
    obtain ⟨_, hψ_inv⟩ := hp.stream_comp_height hcl
    have hmono := hp.strictMonoOn_height hh q
    have hlt_low : h q p₀ < h q p := hmono ⟨le_rfl, hp.flux_neg.le⟩ hcl hp₁
    have hlt_high : h q p < h q 0 := hmono hcl ⟨hp.flux_neg.le, le_rfl⟩ hp₂
    rw [hp.height_bed hh q] at hlt_low
    exact ⟨semiHodographInverse d h (q, p),
      ⟨by dsimp only [semiHodographInverse_apply]; linarith,
       by dsimp only [semiHodographInverse_apply]; linarith [hp.surface_eq q]⟩,
      Prod.ext rfl hψ_inv⟩

end PairProperties

private lemma continuous_curriedPartial_pair {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (Function.uncurry (curriedPartialX f)) ∧
      Continuous (Function.uncurry (curriedPartialY f)) := by
  have hfd := hf.continuous_fderiv one_ne_zero
  have hx : Function.uncurry (curriedPartialX f) = fun r ↦ fderiv ℝ (Function.uncurry f) r (1, 0) :=
    funext fun ⟨_, _⟩ ↦ (fderiv_uncurry_inl (hf.contDiffAt.differentiableAt one_ne_zero)).symm
  have hy : Function.uncurry (curriedPartialY f) = fun r ↦ fderiv ℝ (Function.uncurry f) r (0, 1) :=
    funext fun ⟨_, _⟩ ↦ (fderiv_uncurry_inr (hf.contDiffAt.differentiableAt one_ne_zero)).symm
  exact ⟨hx ▸ (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp hfd,
    hy ▸ (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp hfd⟩

private lemma slice_djStrip_mem_nhds {p₀ q p : ℝ} (hqp : (q, p) ∈ djStrip p₀) :
    ((fun q' : ℝ ↦ (q', p)) ⁻¹' djStrip p₀ ∈ 𝓝 q) ∧
      ((fun p' : ℝ ↦ (q, p')) ⁻¹' djStrip p₀ ∈ 𝓝 p) :=
  ⟨((Continuous.tendsto (by fun_prop) q)).eventually ((isOpen_djStrip p₀).mem_nhds hqp),
   ((Continuous.tendsto (by fun_prop) p)).eventually ((isOpen_djStrip p₀).mem_nhds hqp)⟩

private lemma curriedPartialY_psi_eq_neg_inv_of_djStrip
    {d p₀ : ℝ} {η : ℝ → ℝ} {ψ h : ℝ → ℝ → ℝ} (hpair : IsSemiHodographPair d p₀ η ψ h)
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (hh : ContDiff ℝ 1 (Function.uncurry h))
    {q p : ℝ} (hqp : (q, p) ∈ djStrip p₀) :
    curriedPartialY ψ q (h q p - d) = -1 / curriedPartialY h q p := by
  have hev : (fun p' ↦ ψ q (h q p' - d)) =ᶠ[𝓝 p] fun p' ↦ -p' := by
    filter_upwards [(slice_djStrip_mem_nhds hqp).2] with p' hp'
    linarith [(hpair.stream_comp_height (qp := (q, p')) ⟨hp'.1.le, hp'.2.le⟩).2]
  have hd_lhs := hasDerivAt_curried_comp (a := fun _ ↦ q) (b := fun p' ↦ h q p' - d)
    (hψ.contDiffAt.differentiableAt one_ne_zero) (hasDerivAt_const p q)
    (by simpa only [sub_zero] using
      (hasDerivAt_curriedPartialY (hh.contDiffAt.differentiableAt one_ne_zero)).sub_const d)
  have hrel := (hev.hasDerivAt_iff.mp hd_lhs).unique (hasDerivAt_id p).neg
  have hp_pos := hpair.partialY_height_pos (djStrip_subset_closedDJStrip p₀ hqp)
  rw [eq_div_iff hp_pos.ne']; linarith

private lemma curriedPartialX_psi_eq_div_of_djStrip
    {d p₀ : ℝ} {η : ℝ → ℝ} {ψ h : ℝ → ℝ → ℝ} (hpair : IsSemiHodographPair d p₀ η ψ h)
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (hh : ContDiff ℝ 1 (Function.uncurry h))
    {q p : ℝ} (hqp : (q, p) ∈ djStrip p₀) :
    curriedPartialX ψ q (h q p - d) = curriedPartialX h q p / curriedPartialY h q p := by
  have hev : (fun q' ↦ ψ q' (h q' p - d)) =ᶠ[𝓝 q] fun _ ↦ -p := by
    filter_upwards [(slice_djStrip_mem_nhds hqp).1] with q' hq'
    linarith [(hpair.stream_comp_height (qp := (q', p)) ⟨hq'.1.le, hq'.2.le⟩).2]
  have hd_lhs := hasDerivAt_curried_comp (a := fun q' ↦ q') (b := fun q' ↦ h q' p - d)
    (hψ.contDiffAt.differentiableAt one_ne_zero) (hasDerivAt_id q)
    (by simpa only [sub_zero] using
      (hasDerivAt_curriedPartialX (hh.contDiffAt.differentiableAt one_ne_zero)).sub_const d)
  have hrel := (hev.hasDerivAt_iff.mp hd_lhs).unique (hasDerivAt_const q (-p))
  rw [curriedPartialY_psi_eq_neg_inv_of_djStrip hpair hψ hh hqp] at hrel
  have hp_pos := hpair.partialY_height_pos (djStrip_subset_closedDJStrip p₀ hqp)
  rw [eq_div_iff hp_pos.ne']
  have hmul := congr_arg (· * curriedPartialY h q p) hrel
  field_simp [hp_pos.ne'] at hmul; linarith

private lemma eq_on_closedDJStrip_of_djStrip {p₀ : ℝ} (hp₀ : p₀ < 0) {F G : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (closedDJStrip p₀)) (hG : ContinuousOn G (closedDJStrip p₀))
    (heq : EqOn F G (djStrip p₀)) {qp : ℝ × ℝ} (hqp : qp ∈ closedDJStrip p₀) : F qp = G qp :=
  heq.of_subset_closure hF hG (djStrip_subset_closedDJStrip p₀)
    (closure_djStrip_eq_closedDJStrip hp₀).symm.subset hqp

/-- First-order vertical chain-rule dictionary up to the boundary of the Dubreil-Jacotin strip:
for $(q, p) \in \overline{R}_{\mathrm{DJ}}(p_0)$, $\partial_y \psi(q, h(q, p) - d) =
-1 / \partial_p h(q, p)$. -/
theorem curriedPartialY_psi_eq_neg_inv_curriedPartialY_height
    {d p₀ : ℝ} {η : ℝ → ℝ} {ψ h : ℝ → ℝ → ℝ} (hpair : IsSemiHodographPair d p₀ η ψ h)
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (hh : ContDiff ℝ 1 (Function.uncurry h))
    {q p : ℝ} (hqp : (q, p) ∈ closedDJStrip p₀) :
    curriedPartialY ψ q (h q p - d) = -1 / curriedPartialY h q p :=
  eq_on_closedDJStrip_of_djStrip hpair.flux_neg
    ((continuous_curriedPartial_pair hψ).2.comp
      (continuous_fst.prodMk (hh.continuous.sub continuous_const))).continuousOn
    (continuousOn_const.div (continuous_curriedPartial_pair hh).2.continuousOn
      fun _ hr ↦ (hpair.partialY_height_pos hr).ne')
    (fun ⟨_, _⟩ hr ↦ curriedPartialY_psi_eq_neg_inv_of_djStrip hpair hψ hh hr) hqp

/-- First-order horizontal chain-rule dictionary up to the boundary of the Dubreil-Jacotin strip:
for $(q, p) \in \overline{R}_{\mathrm{DJ}}(p_0)$, $\partial_x \psi(q, h(q, p) - d) =
\partial_q h(q, p) / \partial_p h(q, p)$. -/
theorem curriedPartialX_psi_eq_div_curriedPartialY_height
    {d p₀ : ℝ} {η : ℝ → ℝ} {ψ h : ℝ → ℝ → ℝ} (hpair : IsSemiHodographPair d p₀ η ψ h)
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (hh : ContDiff ℝ 1 (Function.uncurry h))
    {q p : ℝ} (hqp : (q, p) ∈ closedDJStrip p₀) :
    curriedPartialX ψ q (h q p - d) = curriedPartialX h q p / curriedPartialY h q p :=
  eq_on_closedDJStrip_of_djStrip hpair.flux_neg
    ((continuous_curriedPartial_pair hψ).1.comp
      (continuous_fst.prodMk (hh.continuous.sub continuous_const))).continuousOn
    ((continuous_curriedPartial_pair hh).1.continuousOn.div
      (continuous_curriedPartial_pair hh).2.continuousOn
      fun _ hr ↦ (hpair.partialY_height_pos hr).ne')
    (fun ⟨_, _⟩ hr ↦ curriedPartialX_psi_eq_div_of_djStrip hpair hψ hh hr) hqp

/-- Second-order Laplacian chain-rule identity on the open Dubreil-Jacotin strip: for
$\psi, h \in C^2(\mathbb{R}^2)$ linked by `IsSemiHodographPair` and
$(q, p) \in R_{\mathrm{DJ}}(p_0)$,
$\Delta \psi(q, h(q, p) - d) = \mathcal{N}_{\mathrm{DJ}}(h, q, p) / \partial_p h(q, p)$. -/
theorem curriedLaplacian2D_psi_eq_djOperator_div
    {d p₀ : ℝ} {η : ℝ → ℝ} {ψ h : ℝ → ℝ → ℝ} (hpair : IsSemiHodographPair d p₀ η ψ h)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hh : ContDiff ℝ 2 (Function.uncurry h))
    {q p : ℝ} (hqp : (q, p) ∈ djStrip p₀) :
    curriedLaplacian2D ψ q (h q p - d) = djOperator h q p / curriedPartialY h q p := by
  have hψ1 : ContDiff ℝ 1 (Function.uncurry ψ) := hψ.of_le one_le_two
  have hh1 : ContDiff ℝ 1 (Function.uncurry h) := hh.of_le one_le_two
  let y := h q p - d
  have hp_ne : curriedPartialY h q p ≠ 0 :=
    (hpair.partialY_height_pos (djStrip_subset_closedDJStrip p₀ hqp)).ne'
  obtain ⟨hq_nhds, hp_nhds⟩ := slice_djStrip_mem_nhds hqp
  have hbh_p : HasDerivAt (fun p' ↦ h q p' - d) (curriedPartialY h q p) p := by
    simpa only [sub_zero] using
      (hasDerivAt_curriedPartialY (hh1.contDiffAt.differentiableAt one_ne_zero)).sub_const d
  have hbh_q : HasDerivAt (fun q' ↦ h q' p - d) (curriedPartialX h q p) q := by
    simpa only [sub_zero] using
      (hasDerivAt_curriedPartialX (hh1.contDiffAt.differentiableAt one_ne_zero)).sub_const d
  have hh_qX : DifferentiableAt ℝ (fun q' ↦ curriedPartialX h q' p) q :=
    differentiableAt_slice_left (differentiableAt_uncurry_curriedPartialX hh.contDiffAt)
  have hh_qY : DifferentiableAt ℝ (fun q' ↦ curriedPartialY h q' p) q :=
    differentiableAt_slice_left (differentiableAt_uncurry_curriedPartialY hh.contDiffAt)
  have hh_pY : DifferentiableAt ℝ (fun p' ↦ curriedPartialY h q p') p :=
    differentiableAt_slice_right (differentiableAt_uncurry_curriedPartialY hh.contDiffAt)
  have hev_yp : (fun p' ↦ curriedPartialY ψ q (h q p' - d)) =ᶠ[𝓝 p]
      fun p' ↦ -1 / curriedPartialY h q p' :=
    Filter.eventually_of_mem hp_nhds fun _ ↦
      curriedPartialY_psi_eq_neg_inv_of_djStrip hpair hψ1 hh1
  have hd_yp_lhs := hasDerivAt_curried_comp (ψ := curriedPartialY ψ) (a := fun _ ↦ q)
    (b := fun p' ↦ h q p' - d) (differentiableAt_uncurry_curriedPartialY hψ.contDiffAt)
    (hasDerivAt_const p q) hbh_p
  have rel_yy := (hev_yp.hasDerivAt_iff.mp hd_yp_lhs).unique
    ((hasDerivAt_const p (-1 : ℝ)).div hh_pY.hasDerivAt hp_ne)
  have hev_yq : (fun q' ↦ curriedPartialY ψ q' (h q' p - d)) =ᶠ[𝓝 q]
      fun q' ↦ -1 / curriedPartialY h q' p :=
    Filter.eventually_of_mem hq_nhds fun _ ↦
      curriedPartialY_psi_eq_neg_inv_of_djStrip hpair hψ1 hh1
  have hd_yq_lhs := hasDerivAt_curried_comp (ψ := curriedPartialY ψ) (a := fun q' ↦ q')
    (b := fun q' ↦ h q' p - d) (differentiableAt_uncurry_curriedPartialY hψ.contDiffAt)
    (hasDerivAt_id q) hbh_q
  have rel_xy := (hev_yq.hasDerivAt_iff.mp hd_yq_lhs).unique
    ((hasDerivAt_const q (-1 : ℝ)).div hh_qY.hasDerivAt hp_ne)
  have hev_xq : (fun q' ↦ curriedPartialX ψ q' (h q' p - d)) =ᶠ[𝓝 q]
      fun q' ↦ curriedPartialX h q' p / curriedPartialY h q' p :=
    Filter.eventually_of_mem hq_nhds fun _ ↦
      curriedPartialX_psi_eq_div_of_djStrip hpair hψ1 hh1
  have hd_xq_lhs := hasDerivAt_curried_comp (ψ := curriedPartialX ψ) (a := fun q' ↦ q')
    (b := fun q' ↦ h q' p - d) (differentiableAt_uncurry_curriedPartialX hψ.contDiffAt)
    (hasDerivAt_id q) hbh_q
  have rel_xx := (hev_xq.hasDerivAt_iff.mp hd_xq_lhs).unique
    (hh_qX.hasDerivAt.div hh_qY.hasDerivAt hp_ne)
  simp only [← curriedPartialXX_apply, ← curriedPartialXY_apply,
    ← curriedPartialYY_apply, curriedPartialX_curriedPartialY,
    curriedPartialY_curriedPartialY, curriedPartialX_curriedPartialX,
    curriedPartialY_curriedPartialX] at rel_yy rel_xy rel_xx
  rw [(curriedPartialXY_eq_curriedPartialYX_of_contDiff hψ q y).symm] at rel_xx
  rw [curriedLaplacian2D_apply, djOperator_apply]
  have hyy : curriedPartialYY ψ q y = curriedPartialYY h q p / curriedPartialY h q p ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hp_ne)]
    have hm := congr_arg (· * curriedPartialY h q p ^ 2) rel_yy
    field_simp [hp_ne] at hm; linarith
  have hxy : curriedPartialXY ψ q y =
      curriedPartialXY h q p / curriedPartialY h q p ^ 2 -
        curriedPartialX h q p * curriedPartialYY h q p / curriedPartialY h q p ^ 3 := by
    rw [hyy] at rel_xy
    linarith [show (0 * curriedPartialY h q p - -1 * curriedPartialXY h q p) /
        curriedPartialY h q p ^ 2 = curriedPartialXY h q p / curriedPartialY h q p ^ 2 by ring,
      show curriedPartialYY h q p / curriedPartialY h q p ^ 3 * curriedPartialX h q p =
        curriedPartialX h q p * curriedPartialYY h q p / curriedPartialY h q p ^ 3 by ring]
  have hxx : curriedPartialXX ψ q y =
      (curriedPartialXX h q p * curriedPartialY h q p -
          curriedPartialX h q p * curriedPartialXY h q p) / curriedPartialY h q p ^ 2 -
        curriedPartialXY ψ q y * curriedPartialX h q p := by linarith
  rw [hxx, hxy, hyy]; field_simp [hp_ne]; ring

private lemma bernoulli_surface_iff_dj {d g p₀ Q : ℝ} {η : ℝ → ℝ} {ψ h : ℝ → ℝ → ℝ}
    (hpair : IsSemiHodographPair d p₀ η ψ h)
    (hψ1 : ContDiff ℝ 1 (Function.uncurry ψ)) (hh1 : ContDiff ℝ 1 (Function.uncurry h)) (q : ℝ) :
    curriedPartialX ψ q (η q) ^ 2 + curriedPartialY ψ q (η q) ^ 2 + 2 * g * (η q + d) = Q ↔
      1 + curriedPartialX h q 0 ^ 2 + (2 * g * h q 0 - Q) * curriedPartialY h q 0 ^ 2 = 0 := by
  have h0_mem : (q, (0 : ℝ)) ∈ closedDJStrip p₀ := ⟨hpair.flux_neg.le, le_rfl⟩
  have hp0_ne : curriedPartialY h q 0 ≠ 0 := (hpair.partialY_height_pos h0_mem).ne'
  have hX := curriedPartialX_psi_eq_div_curriedPartialY_height hpair hψ1 hh1 h0_mem
  have hY := curriedPartialY_psi_eq_neg_inv_curriedPartialY_height hpair hψ1 hh1 h0_mem
  rw [← hpair.surface_eq q] at hX hY
  have hηd : η q + d = h q 0 := by linarith [hpair.surface_eq q]
  rw [hX, hY, hηd]
  refine ⟨fun hb ↦ ?_, fun hb ↦ by field_simp [hp0_ne]; linarith⟩
  have hm := congr_arg (fun t ↦ (t - Q) * curriedPartialY h q 0 ^ 2) hb
  field_simp [hp0_ne] at hm; linarith

/-- Exact two-way equivalence between the free-boundary stream-function water-wave system and the
fixed-strip quasilinear Dubreil-Jacotin height problem for $\psi, h \in C^2(\mathbb{R}^2)$ linked
by `IsSemiHodographPair`. -/
theorem satisfiesStreamWaterWave_iff_satisfiesDJHeightProblem
    {d g p₀ Q : ℝ} {γ : ℝ → ℝ} {η : ℝ → ℝ} {ψ h : ℝ → ℝ → ℝ}
    (hpair : IsSemiHodographPair d p₀ η ψ h)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (hh : ContDiff ℝ 2 (Function.uncurry h)) :
    SatisfiesStreamWaterWave d g p₀ Q γ η ψ ↔ SatisfiesDJHeightProblem p₀ g Q γ h := by
  have hψ1 : ContDiff ℝ 1 (Function.uncurry ψ) := hψ.of_le one_le_two
  have hh1 : ContDiff ℝ 1 (Function.uncurry h) := hh.of_le one_le_two
  have hbij := hpair.bijOn_fluidDomain hh1
  rw [satisfiesStreamWaterWave_iff, satisfiesDJHeightProblem_iff]
  constructor
  · rintro ⟨hp₀, _, hlap, _, _, hbern⟩
    refine ⟨hp₀, fun qp hqp ↦ hpair.partialY_height_pos hqp, ?_, hpair.height_bed hh1,
      fun q ↦ (bernoulli_surface_iff_dj hpair hψ1 hh1 q).mp (hbern q)⟩
    rintro ⟨q, p⟩ hqp
    obtain ⟨⟨x, y⟩, hxy_mem, hxy_eq⟩ := hbij.surjOn hqp
    simp only [semiHodographForward_apply, Prod.mk.injEq] at hxy_eq
    rcases hxy_eq with ⟨rfl, hψ_eq⟩
    have hh_val := (hpair.height_comp_stream
      (fluidDomain_subset_closedFluidDomain d η hxy_mem)).2
    dsimp only at hh_val; rw [hψ_eq] at hh_val
    have hlap_pt := curriedLaplacian2D_psi_eq_djOperator_div hpair hψ hh hqp
    rw [show h x p - d = y by linarith, hlap (x, y) hxy_mem] at hlap_pt
    dsimp only at hlap_pt; rw [show ψ x y = -p by linarith] at hlap_pt
    have hp_ne := (hpair.partialY_height_pos (djStrip_subset_closedDJStrip p₀ hqp)).ne'
    have hm := congr_arg (· * curriedPartialY h x p) hlap_pt
    field_simp [hp_ne] at hm; linarith
  · rintro ⟨hp₀, _, hint, _, hbern⟩
    refine ⟨hp₀, hpair.bed_lt_surface, ?_, hpair.stream_surface, hpair.stream_bed hh1,
      fun q ↦ (bernoulli_surface_iff_dj hpair hψ1 hh1 q).mpr (hbern q)⟩
    rintro ⟨x, y⟩ hxy; dsimp only
    have hqp : (x, -ψ x y) ∈ djStrip p₀ := hbij.mapsTo hxy
    have hh_val := (hpair.height_comp_stream (fluidDomain_subset_closedFluidDomain d η hxy)).2
    dsimp only at hh_val
    have hlap_pt := curriedLaplacian2D_psi_eq_djOperator_div hpair hψ hh hqp
    rw [show h x (-ψ x y) - d = y by linarith] at hlap_pt
    have hint_pt := hint (x, -ψ x y) hqp; dsimp only at hint_pt; rw [neg_neg] at hint_pt
    have hp_ne := (hpair.partialY_height_pos (djStrip_subset_closedDJStrip p₀ hqp)).ne'
    rw [hlap_pt, div_eq_iff hp_ne]; linarith

end SemiHodographEquivalence

/-! ### Non-vacuity and separating witnesses -/

section Witnesses

/-- Uniform irrotational relative stream function $\psi_{\mathrm{unif}}(x, y) = -y$ (unit relative
speed, flat free surface $\eta \equiv 0$, unit depth $d = 1$, relative mass flux $p_0 = -1$). -/
def uniformStream : ℝ → ℝ → ℝ := fun _ y ↦ -y

/-- Definitional function formula for `uniformStream`. -/
lemma uniformStream_def : uniformStream = fun _ y ↦ -y := rfl

/-- Pointwise evaluation of `uniformStream`. -/
@[simp, grind =] lemma uniformStream_apply (x y : ℝ) : uniformStream x y = -y := rfl

/-- Streamline height function $h_{\mathrm{unif}}(q, p) = p + 1$ dual to `uniformStream` over unit
depth $d = 1$ with $p_0 = -1$. -/
def uniformHeight : ℝ → ℝ → ℝ := fun _ p ↦ p + 1

/-- Definitional function formula for `uniformHeight`. -/
lemma uniformHeight_def : uniformHeight = fun _ p ↦ p + 1 := rfl

/-- Pointwise evaluation of `uniformHeight`. -/
@[simp, grind =] lemma uniformHeight_apply (q p : ℝ) : uniformHeight q p = p + 1 := rfl

/-- Horizontal partial derivative of `uniformStream` vanishes identically. -/
@[simp] lemma curriedPartialX_uniformStream (x y : ℝ) : curriedPartialX uniformStream x y = 0 := by
  rw [curriedPartialX_apply, uniformStream_def, deriv_const]

/-- Vertical partial derivative of `uniformStream` equals $-1$. -/
@[simp] lemma curriedPartialY_uniformStream (x y : ℝ) : curriedPartialY uniformStream x y = -1 :=
  curriedPartialY_eq_of_hasDerivAt (hasDerivAt_id y).neg

/-- Horizontal partial derivative of `uniformHeight` vanishes identically. -/
@[simp] lemma curriedPartialX_uniformHeight (q p : ℝ) : curriedPartialX uniformHeight q p = 0 := by
  rw [curriedPartialX_apply, uniformHeight_def, deriv_const]

/-- Vertical partial derivative of `uniformHeight` equals $1$. -/
@[simp] lemma curriedPartialY_uniformHeight (q p : ℝ) : curriedPartialY uniformHeight q p = 1 :=
  curriedPartialY_eq_of_hasDerivAt ((hasDerivAt_id p).add_const 1)

/-- The Dubreil-Jacotin differential operator vanishes identically on `uniformHeight`. -/
lemma djOperator_uniformHeight (q p : ℝ) : djOperator uniformHeight q p = 0 := by
  rw [djOperator_apply, curriedPartialX_uniformHeight, curriedPartialY_uniformHeight,
    curriedPartialXX_apply, curriedPartialYY_apply, curriedPartialXY_apply]
  simp only [curriedPartialX_uniformHeight, curriedPartialY_uniformHeight, deriv_const]; ring

/-- Positive non-vacuity witness: `uniformStream` and `uniformHeight` form an exact
`IsSemiHodographPair` with $d = 1$, $p_0 = -1$, and $\eta \equiv 0$. -/
theorem isSemiHodographPair_uniformFlow :
    IsSemiHodographPair 1 (-1) (fun _ ↦ 0) uniformStream uniformHeight := by
  rw [isSemiHodographPair_iff]
  refine ⟨by norm_num, fun _ ↦ by norm_num, ?_, ?_, ?_, ?_, fun _ ↦ by simp⟩
  · intro q _; rw [curriedPartialY_uniformStream]; norm_num
  · intro qp _; rw [curriedPartialY_uniformHeight]; norm_num
  · rintro ⟨x, y⟩ hxy; rw [mem_closedFluidDomain] at hxy; dsimp only
    rw [uniformStream_apply, neg_neg, uniformHeight_apply]; exact ⟨⟨hxy.1, hxy.2⟩, rfl⟩
  · rintro ⟨q, p⟩ hqp; rw [mem_closedDJStrip] at hqp; dsimp only
    rw [uniformHeight_apply, add_sub_cancel_right, uniformStream_apply, neg_neg]
    exact ⟨⟨hqp.1, hqp.2⟩, rfl⟩

/-- Separating negative witness: `IsSemiHodographPair` fails for positive flux $p_0 = 1$. -/
theorem not_isSemiHodographPair_pos_flux :
    ¬ IsSemiHodographPair 1 1 (fun _ ↦ 0) uniformStream uniformHeight := fun h ↦
  by linarith [h.flux_neg]

/-- Positive non-vacuity witness: for any $g \in \mathbb{R}$, `uniformHeight` solves
`SatisfiesDJHeightProblem` with $p_0 = -1$, $Q = 1 + 2 g$, and $\gamma = 0$. -/
theorem satisfiesDJHeightProblem_uniformHeight (g : ℝ) :
    SatisfiesDJHeightProblem (-1) g (1 + 2 * g) (fun _ ↦ 0) uniformHeight := by
  rw [satisfiesDJHeightProblem_iff]
  refine ⟨by norm_num, ?_, ?_, fun _ ↦ by simp, fun q ↦ ?_⟩
  · intro qp _; rw [curriedPartialY_uniformHeight]; norm_num
  · intro qp _; rw [djOperator_uniformHeight]; ring
  · rw [curriedPartialX_uniformHeight, curriedPartialY_uniformHeight, uniformHeight_apply]; ring

/-- Separating negative witness: `uniformHeight` does not satisfy `SatisfiesDJHeightProblem` when
the Bernoulli constant $Q = 2 g$ mismatches $1 + 2 g$. -/
theorem not_satisfiesDJHeightProblem_wrong_bernoulli (g : ℝ) :
    ¬ SatisfiesDJHeightProblem (-1) g (2 * g) (fun _ ↦ 0) uniformHeight := by
  intro h; have hb := h.bernoulli_surface 0
  rw [curriedPartialX_uniformHeight, curriedPartialY_uniformHeight, uniformHeight_apply] at hb
  linarith

end Witnesses

end WaterWave
end
