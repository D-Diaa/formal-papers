module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.TruncatedNormal.Measurability
import TauCeti.Probability.HasLaw

/-!
# Polyhedral Selective Inference

Finite-sample conditional inference for linear contrasts of multivariate Gaussian vectors
conditioned on polyhedral selection events $\{x \in \mathbb{R}^\iota : A x \le b\}$, following
the polyhedral lemma and truncated-normal pivot theorem under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.polyhedralScoreCoef`, `ProbabilityTheory.polyhedralResidualVec`,
  `ProbabilityTheory.polyhedralResidual`: score direction
  $c = \Sigma \eta / \langle \eta, \Sigma \eta \rangle$ and orthogonalized residual vector
  $Z(x) = x - \langle \eta, x \rangle c$.
- `ProbabilityTheory.polyhedralLowerBound`, `ProbabilityTheory.polyhedralUpperBound`,
  `ProbabilityTheory.polyhedralOrthBound`, `ProbabilityTheory.mem_polyhedron_iff_polyhedralBounds`:
  extended-real truncation bounds $V^-(z), V^+(z), V^0(z)$ and the polyhedral lemma
  characterizing $A x \le b$ by $V^-(Z(x)) \le \langle \eta, x \rangle \le V^+(Z(x))$ and
  $0 \le V^0(Z(x))$.
- `ProbabilityTheory.indepFun_polyhedralResidual_inner_multivariateGaussian`,
  `ProbabilityTheory.cov_polyhedralResidual_inner_eq_zero`,
  `ProbabilityTheory.indepFun_polyhedralBounds_inner_multivariateGaussian`: independence of
  the residual $Z(X)$ and bound triple $(V^-(Z(X)), V^+(Z(X)), V^0(Z(X)))$ from the target
  contrast $\langle \eta, X \rangle$ for any positive-semidefinite covariance matrix.
- `ProbabilityTheory.cond_polyhedralLowerBound_eq_upperBound_eq_zero`,
  `ProbabilityTheory.ae_polyhedralLowerBound_lt_upperBound_cond`: conditional non-degeneracy
  $V^-(Z(X)) < V^+(Z(X))$ almost surely given the polyhedral selection event when $\Sigma$ is
  positive definite.
- `ProbabilityTheory.polyhedralPivotStat`, `ProbabilityTheory.polyhedralTwoSidedPValue`,
  `ProbabilityTheory.polyhedralPivotStat_hasLaw_uniformMeasure`,
  `ProbabilityTheory.polyhedralTwoSidedPValue_hasLaw_uniformMeasure`,
  `ProbabilityTheory.cond_real_polyhedralTwoSidedPValue_le`: truncated-normal pivot statistic,
  exact conditional $\mathrm{Uniform}(0, 1)$ calibration, and two-sided selective p-value
  uniformity.
- `ProbabilityTheory.polyhedralSelection_fin_two_witness`,
  `ProbabilityTheory.polyhedralSelection_eta_zero_sharpness`,
  `ProbabilityTheory.polyhedralSelection_degenerate_slab_sharpness`: concrete
  `EuclideanSpace ℝ (Fin 2)` non-vacuity and sharpness witnesses.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### Score Direction and Residual Decomposition -/

section ScoreCoef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Score coefficient vector $c = (\langle \eta, \Sigma \eta \rangle)^{-1} \Sigma \eta$ used to
decompose a Gaussian vector along a target linear contrast $\eta$. -/
def polyhedralScoreCoef (S : Matrix ι ι ℝ) (η : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (⟪η, S.toEuclideanLin η⟫_ℝ)⁻¹ • S.toEuclideanLin η

/-- Definitional unfolding of `polyhedralScoreCoef`. -/
lemma polyhedralScoreCoef_def (S : Matrix ι ι ℝ) (η : EuclideanSpace ℝ ι) :
    polyhedralScoreCoef S η = (⟪η, S.toEuclideanLin η⟫_ℝ)⁻¹ • S.toEuclideanLin η := by
  rw [polyhedralScoreCoef]

/-- Coordinate evaluation of `polyhedralScoreCoef`. -/
@[simp]
lemma polyhedralScoreCoef_apply (S : Matrix ι ι ℝ) (η : EuclideanSpace ℝ ι) (i : ι) :
    polyhedralScoreCoef S η i = (⟪η, S.toEuclideanLin η⟫_ℝ)⁻¹ * (S.toEuclideanLin η) i := by
  simp [polyhedralScoreCoef_def]

/-- Positive semidefiniteness of `S` gives nonnegativity of `⟪η, S.toEuclideanLin η⟫_ℝ`. -/
lemma inner_self_toEuclideanLin_nonneg {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (η : EuclideanSpace ℝ ι) :
    0 ≤ ⟪η, S.toEuclideanLin η⟫_ℝ := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, dotProduct_comm] using hS.dotProduct_mulVec_nonneg η.ofLp

/-- Positive definiteness of `S` and `η ≠ 0` imply positivity of `⟪η, S.toEuclideanLin η⟫_ℝ`. -/
lemma inner_self_toEuclideanLin_pos {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {η : EuclideanSpace ℝ ι} (hη : η ≠ 0) :
    0 < ⟪η, S.toEuclideanLin η⟫_ℝ := by
  have hne : η.ofLp ≠ 0 := fun h ↦ hη (WithLp.ofLp_injective 2 h)
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, dotProduct_comm] using hS.dotProduct_mulVec_pos hne

/-- The inner product `⟪η, polyhedralScoreCoef S η⟫_ℝ` equals `1` whenever
`⟪η, S.toEuclideanLin η⟫_ℝ ≠ 0`. -/
lemma inner_polyhedralScoreCoef {S : Matrix ι ι ℝ} {η : EuclideanSpace ℝ ι}
    (hη : ⟪η, S.toEuclideanLin η⟫_ℝ ≠ 0) :
    ⟪η, polyhedralScoreCoef S η⟫_ℝ = 1 := by
  rw [polyhedralScoreCoef_def, real_inner_smul_right, inv_mul_cancel₀ hη]

/-- When `S` is positive definite and `η ≠ 0`, `⟪η, polyhedralScoreCoef S η⟫_ℝ = 1`. -/
lemma inner_polyhedralScoreCoef_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {η : EuclideanSpace ℝ ι} (hη : η ≠ 0) :
    ⟪η, polyhedralScoreCoef S η⟫_ℝ = 1 :=
  inner_polyhedralScoreCoef (inner_self_toEuclideanLin_pos hS hη).ne'

end ScoreCoef

section ResidualVec

variable {ι : Type*} [Fintype ι]

/-- General residual decomposition $x - \langle \eta, x \rangle c$ with respect to a contrast
$\eta$ and direction vector $c$. -/
def polyhedralResidualVec (c η x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x - ⟪η, x⟫_ℝ • c

/-- Definitional unfolding of `polyhedralResidualVec`. -/
lemma polyhedralResidualVec_def (c η : EuclideanSpace ℝ ι) :
    polyhedralResidualVec c η = fun x ↦ x - ⟪η, x⟫_ℝ • c := by
  ext x i
  rw [polyhedralResidualVec]

/-- Coordinate evaluation of `polyhedralResidualVec`. -/
@[simp]
lemma polyhedralResidualVec_apply (c η x : EuclideanSpace ℝ ι) (i : ι) :
    polyhedralResidualVec c η x i = x i - ⟪η, x⟫_ℝ * c i := by
  simp [polyhedralResidualVec_def]

/-- Reconstruction identity $Z(x) + \langle \eta, x \rangle c = x$ for `polyhedralResidualVec`. -/
lemma polyhedralResidualVec_add_smul (c η x : EuclideanSpace ℝ ι) :
    polyhedralResidualVec c η x + ⟪η, x⟫_ℝ • c = x := by
  rw [polyhedralResidualVec_def, sub_add_cancel]

/-- When `⟪η, c⟫_ℝ = 1`, the residual `polyhedralResidualVec c η x` is orthogonal to `η`. -/
lemma inner_polyhedralResidualVec {c η : EuclideanSpace ℝ ι} (hc : ⟪η, c⟫_ℝ = 1)
    (x : EuclideanSpace ℝ ι) :
    ⟪η, polyhedralResidualVec c η x⟫_ℝ = 0 := by
  rw [polyhedralResidualVec_def, inner_sub_right, real_inner_smul_right, hc, mul_one, sub_self]

/-- `polyhedralResidualVec c η` is continuous. -/
@[fun_prop]
lemma continuous_polyhedralResidualVec (c η : EuclideanSpace ℝ ι) :
    Continuous (polyhedralResidualVec c η) := by
  rw [polyhedralResidualVec_def]
  fun_prop

/-- `polyhedralResidualVec c η` is measurable. -/
@[fun_prop]
lemma measurable_polyhedralResidualVec (c η : EuclideanSpace ℝ ι) :
    Measurable (polyhedralResidualVec c η) :=
  (continuous_polyhedralResidualVec c η).measurable

end ResidualVec

section Residual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gaussian score-orthogonalized residual $Z(x) = x - \langle \eta, x \rangle c$ where
$c = \text{polyhedralScoreCoef } S\ \eta$. -/
def polyhedralResidual (S : Matrix ι ι ℝ) (η x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  polyhedralResidualVec (polyhedralScoreCoef S η) η x

/-- Definitional unfolding of `polyhedralResidual`. -/
lemma polyhedralResidual_def (S : Matrix ι ι ℝ) (η : EuclideanSpace ℝ ι) :
    polyhedralResidual S η = fun x ↦ polyhedralResidualVec (polyhedralScoreCoef S η) η x := by
  ext x i
  rw [polyhedralResidual]

/-- Coordinate evaluation of `polyhedralResidual`. -/
@[simp]
lemma polyhedralResidual_apply (S : Matrix ι ι ℝ) (η x : EuclideanSpace ℝ ι) (i : ι) :
    polyhedralResidual S η x i = x i - ⟪η, x⟫_ℝ * polyhedralScoreCoef S η i := by
  simp [polyhedralResidual_def]

/-- Reconstruction identity for `polyhedralResidual`. -/
lemma polyhedralResidual_add_smul (S : Matrix ι ι ℝ) (η x : EuclideanSpace ℝ ι) :
    polyhedralResidual S η x + ⟪η, x⟫_ℝ • polyhedralScoreCoef S η = x :=
  polyhedralResidualVec_add_smul _ η x

/-- Orthogonality of `polyhedralResidual S η x` to `η` whenever
`⟪η, S.toEuclideanLin η⟫_ℝ ≠ 0`. -/
lemma inner_polyhedralResidual {S : Matrix ι ι ℝ} {η : EuclideanSpace ℝ ι}
    (hη : ⟪η, S.toEuclideanLin η⟫_ℝ ≠ 0) (x : EuclideanSpace ℝ ι) :
    ⟪η, polyhedralResidual S η x⟫_ℝ = 0 :=
  inner_polyhedralResidualVec (inner_polyhedralScoreCoef hη) x

/-- `polyhedralResidual S η` is continuous. -/
@[fun_prop]
lemma continuous_polyhedralResidual (S : Matrix ι ι ℝ) (η : EuclideanSpace ℝ ι) :
    Continuous (polyhedralResidual S η) := by
  rw [polyhedralResidual_def]
  exact continuous_polyhedralResidualVec _ η

/-- `polyhedralResidual S η` is measurable. -/
@[fun_prop]
lemma measurable_polyhedralResidual (S : Matrix ι ι ℝ) (η : EuclideanSpace ℝ ι) :
    Measurable (polyhedralResidual S η) :=
  (continuous_polyhedralResidual S η).measurable

end Residual

/-! ### Polyhedral Bounds and Lee--Sun--Sun--Taylor Lemma 5.1 -/

section Bounds

variable {ι m : Type*} [Fintype ι]

private lemma measurable_mulVec_coord (A : Matrix m ι ℝ) (i : m) :
    Measurable fun z : EuclideanSpace ℝ ι ↦ (A *ᵥ z.ofLp) i := by
  have h : (fun z : EuclideanSpace ℝ ι ↦ (A *ᵥ z.ofLp) i) = fun z ↦ ∑ j, A i j * z j := by
    ext z; simp [Matrix.mulVec, dotProduct]
  rw [h]
  fun_prop

/-- Lower truncation bound $V^-(z) = \max_{i : (Ac)_i < 0} (b_i - (Az)_i)/(Ac)_i$ in `EReal`
(taking value `⊥` when no coordinate satisfies `(Ac)_i < 0`). -/
def polyhedralLowerBound (A : Matrix m ι ℝ) (b : m → ℝ)
    (c z : EuclideanSpace ℝ ι) : EReal :=
  ⨆ (i : m) (_ : (A *ᵥ c.ofLp) i < 0),
    (((b i - (A *ᵥ z.ofLp) i) / (A *ᵥ c.ofLp) i : ℝ) : EReal)

/-- Definitional unfolding of `polyhedralLowerBound`. -/
lemma polyhedralLowerBound_def (A : Matrix m ι ℝ) (b : m → ℝ)
    (c z : EuclideanSpace ℝ ι) :
    polyhedralLowerBound A b c z =
      ⨆ (i : m) (_ : (A *ᵥ c.ofLp) i < 0),
        (((b i - (A *ᵥ z.ofLp) i) / (A *ᵥ c.ofLp) i : ℝ) : EReal) := by
  rw [polyhedralLowerBound]

/-- Upper truncation bound $V^+(z) = \min_{i : (Ac)_i > 0} (b_i - (Az)_i)/(Ac)_i$ in `EReal`
(taking value `⊤` when no coordinate satisfies `0 < (Ac)_i`). -/
def polyhedralUpperBound (A : Matrix m ι ℝ) (b : m → ℝ)
    (c z : EuclideanSpace ℝ ι) : EReal :=
  ⨅ (i : m) (_ : 0 < (A *ᵥ c.ofLp) i),
    (((b i - (A *ᵥ z.ofLp) i) / (A *ᵥ c.ofLp) i : ℝ) : EReal)

/-- Definitional unfolding of `polyhedralUpperBound`. -/
lemma polyhedralUpperBound_def (A : Matrix m ι ℝ) (b : m → ℝ)
    (c z : EuclideanSpace ℝ ι) :
    polyhedralUpperBound A b c z =
      ⨅ (i : m) (_ : 0 < (A *ᵥ c.ofLp) i),
        (((b i - (A *ᵥ z.ofLp) i) / (A *ᵥ c.ofLp) i : ℝ) : EReal) := by
  rw [polyhedralUpperBound]

/-- Orthogonal constraint bound $V^0(z) = \min_{i : (Ac)_i = 0} (b_i - (Az)_i)$ in `EReal`
(taking value `⊤` when no coordinate satisfies `(Ac)_i = 0`). -/
def polyhedralOrthBound (A : Matrix m ι ℝ) (b : m → ℝ)
    (c z : EuclideanSpace ℝ ι) : EReal :=
  ⨅ (i : m) (_ : (A *ᵥ c.ofLp) i = 0), ((b i - (A *ᵥ z.ofLp) i : ℝ) : EReal)

/-- Definitional unfolding of `polyhedralOrthBound`. -/
lemma polyhedralOrthBound_def (A : Matrix m ι ℝ) (b : m → ℝ)
    (c z : EuclideanSpace ℝ ι) :
    polyhedralOrthBound A b c z =
      ⨅ (i : m) (_ : (A *ᵥ c.ofLp) i = 0), ((b i - (A *ᵥ z.ofLp) i : ℝ) : EReal) := by
  rw [polyhedralOrthBound]

/-- Equivalence between `polyhedralLowerBound A b c z ≤ (u : EReal)` and all negative-slope
linear inequalities `(A z)_i + u * (A c)_i ≤ b_i`. -/
lemma polyhedralLowerBound_le_iff (A : Matrix m ι ℝ) (b : m → ℝ)
    (c z : EuclideanSpace ℝ ι) (u : ℝ) :
    polyhedralLowerBound A b c z ≤ (u : EReal) ↔
      ∀ i : m, (A *ᵥ c.ofLp) i < 0 → (A *ᵥ z.ofLp) i + u * (A *ᵥ c.ofLp) i ≤ b i := by
  rw [polyhedralLowerBound_def]
  simp only [iSup_le_iff, EReal.coe_le_coe_iff]
  refine forall₂_congr fun i hi ↦ ?_
  rw [div_le_iff_of_neg hi]
  constructor <;> intro h <;> linarith

/-- Equivalence between `(u : EReal) ≤ polyhedralUpperBound A b c z` and all positive-slope
linear inequalities `(A z)_i + u * (A c)_i ≤ b_i`. -/
lemma le_polyhedralUpperBound_iff (A : Matrix m ι ℝ) (b : m → ℝ)
    (c z : EuclideanSpace ℝ ι) (u : ℝ) :
    (u : EReal) ≤ polyhedralUpperBound A b c z ↔
      ∀ i : m, 0 < (A *ᵥ c.ofLp) i → (A *ᵥ z.ofLp) i + u * (A *ᵥ c.ofLp) i ≤ b i := by
  rw [polyhedralUpperBound_def]
  simp only [le_iInf_iff, EReal.coe_le_coe_iff]
  refine forall₂_congr fun i hi ↦ ?_
  rw [le_div_iff₀ hi]
  constructor <;> intro h <;> linarith

/-- Equivalence between `0 ≤ polyhedralOrthBound A b c z` and all zero-slope linear
inequalities `(A z)_i ≤ b_i`. -/
lemma zero_le_polyhedralOrthBound_iff (A : Matrix m ι ℝ) (b : m → ℝ)
    (c z : EuclideanSpace ℝ ι) :
    (0 : EReal) ≤ polyhedralOrthBound A b c z ↔
      ∀ i : m, (A *ᵥ c.ofLp) i = 0 → (A *ᵥ z.ofLp) i ≤ b i := by
  rw [polyhedralOrthBound_def]
  change ((0 : ℝ) : EReal) ≤ _ ↔ _
  simp only [le_iInf_iff, EReal.coe_le_coe_iff, sub_nonneg]

/-- `polyhedralLowerBound A b c` is measurable when `m` is countable. -/
@[fun_prop]
lemma measurable_polyhedralLowerBound [Countable m] (A : Matrix m ι ℝ) (b : m → ℝ)
    (c : EuclideanSpace ℝ ι) :
    Measurable (polyhedralLowerBound A b c) := by
  rw [funext (polyhedralLowerBound_def A b c)]
  refine Measurable.iSup fun i ↦ Measurable.iSup_Prop _ ?_
  exact EReal.measurableEmbedding_coe.measurable.comp
    ((measurable_const.sub (measurable_mulVec_coord A i)).div_const _)

/-- `polyhedralUpperBound A b c` is measurable when `m` is countable. -/
@[fun_prop]
lemma measurable_polyhedralUpperBound [Countable m] (A : Matrix m ι ℝ) (b : m → ℝ)
    (c : EuclideanSpace ℝ ι) :
    Measurable (polyhedralUpperBound A b c) := by
  rw [funext (polyhedralUpperBound_def A b c)]
  refine Measurable.iInf fun i ↦ Measurable.iInf_Prop _ ?_
  exact EReal.measurableEmbedding_coe.measurable.comp
    ((measurable_const.sub (measurable_mulVec_coord A i)).div_const _)

/-- `polyhedralOrthBound A b c` is measurable when `m` is countable. -/
@[fun_prop]
lemma measurable_polyhedralOrthBound [Countable m] (A : Matrix m ι ℝ) (b : m → ℝ)
    (c : EuclideanSpace ℝ ι) :
    Measurable (polyhedralOrthBound A b c) := by
  rw [funext (polyhedralOrthBound_def A b c)]
  refine Measurable.iInf fun i ↦ Measurable.iInf_Prop _ ?_
  exact EReal.measurableEmbedding_coe.measurable.comp
    (measurable_const.sub (measurable_mulVec_coord A i))

/-- **Polyhedral lemma** (Lee--Sun--Sun--Taylor Lemma 5.1): whenever $x = z + u c$, the
polyhedral event $A x \le b$ holds if and only if $V^-(z) \le u \le V^+(z)$ and
$0 \le V^0(z)$. -/
theorem mem_polyhedron_iff_polyhedralBounds (A : Matrix m ι ℝ) (b : m → ℝ)
    (c z x : EuclideanSpace ℝ ι) (u : ℝ) (hx : x = z + u • c) :
    (∀ i : m, (A *ᵥ x.ofLp) i ≤ b i) ↔
      polyhedralLowerBound A b c z ≤ (u : EReal) ∧
        (u : EReal) ≤ polyhedralUpperBound A b c z ∧
        (0 : EReal) ≤ polyhedralOrthBound A b c z := by
  have hlin : ∀ i : m, (A *ᵥ x.ofLp) i = (A *ᵥ z.ofLp) i + u * (A *ᵥ c.ofLp) i := fun i ↦ by
    have hxof : x.ofLp = z.ofLp + u • c.ofLp := by rw [hx]; rfl
    rw [hxof, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [hlin, polyhedralLowerBound_le_iff, le_polyhedralUpperBound_iff,
    zero_le_polyhedralOrthBound_iff]
  constructor
  · intro h
    refine ⟨fun i _ ↦ h i, fun i _ ↦ h i, fun i hi ↦ ?_⟩
    simpa [hi] using h i
  · rintro ⟨hneg, hpos, hzero⟩ i
    rcases lt_trichotomy ((A *ᵥ c.ofLp) i) 0 with hlt | heq | hgt
    · exact hneg i hlt
    · simpa [heq] using hzero i heq
    · exact hpos i hgt

/-- Polyhedral lemma specialized at $z = \text{polyhedralResidualVec } c\ \eta\ x$ and
$u = \langle \eta, x \rangle$, without requiring any normalization assumption on $c$. -/
theorem mem_polyhedron_iff_polyhedralBounds_residualVec (A : Matrix m ι ℝ) (b : m → ℝ)
    (c η x : EuclideanSpace ℝ ι) :
    (∀ i : m, (A *ᵥ x.ofLp) i ≤ b i) ↔
      polyhedralLowerBound A b c (polyhedralResidualVec c η x) ≤ (⟪η, x⟫_ℝ : EReal) ∧
        (⟪η, x⟫_ℝ : EReal) ≤ polyhedralUpperBound A b c (polyhedralResidualVec c η x) ∧
        (0 : EReal) ≤ polyhedralOrthBound A b c (polyhedralResidualVec c η x) :=
  mem_polyhedron_iff_polyhedralBounds A b c _ x _ (polyhedralResidualVec_add_smul c η x).symm

/-- Polyhedral lemma specialized at $c = \text{polyhedralScoreCoef } S\ \eta$ and
$z = \text{polyhedralResidual } S\ \eta\ x$. -/
theorem mem_polyhedron_iff_polyhedralBounds_residual [DecidableEq ι] (S : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (η x : EuclideanSpace ℝ ι) :
    (∀ i : m, (A *ᵥ x.ofLp) i ≤ b i) ↔
      polyhedralLowerBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) ≤
          (⟪η, x⟫_ℝ : EReal) ∧
        (⟪η, x⟫_ℝ : EReal) ≤
          polyhedralUpperBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) ∧
        (0 : EReal) ≤
          polyhedralOrthBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) :=
  mem_polyhedron_iff_polyhedralBounds_residualVec A b _ η x

end Bounds

/-! ### Gaussian Independence and Uncorrelation -/

section GaussianIndependence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix representing `polyhedralResidual S η`. -/
private def residualMatrix (S : Matrix ι ι ℝ) (η : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  1 - Matrix.vecMulVec (polyhedralScoreCoef S η).ofLp η.ofLp

/-- Row matrix representing the inner product `⟪η, ·⟫_ℝ`. -/
private def contrastMatrix (η : EuclideanSpace ℝ ι) : Matrix Unit ι ℝ :=
  Matrix.of fun _ j ↦ η j

private lemma toEuclideanLin_residualMatrix (S : Matrix ι ι ℝ) (η x : EuclideanSpace ℝ ι) :
    (residualMatrix S η).toEuclideanLin x = polyhedralResidual S η x := by
  ext i
  simp [residualMatrix, polyhedralResidual, polyhedralResidualVec, Matrix.toLpLin_apply,
    Matrix.vecMulVec_mulVec, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private lemma toEuclideanLin_contrastMatrix (η x : EuclideanSpace ℝ ι) :
    (contrastMatrix η).toEuclideanLin x () = ⟪η, x⟫_ℝ := by
  simp [contrastMatrix, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, mul_comm]

/-- For a positive-semidefinite matrix `S`, `⟪η, S.toEuclideanLin η⟫_ℝ = 0` implies
`S.toEuclideanLin η = 0`. -/
private lemma toEuclideanLin_eq_zero_of_inner_eq_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {η : EuclideanSpace ℝ ι} (h0 : ⟪η, S.toEuclideanLin η⟫_ℝ = 0) :
    S.toEuclideanLin η = 0 := by
  set v := S.toEuclideanLin η
  have hsym : S.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  by_contra hv
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  set a : ℝ := ⟪v, S.toEuclideanLin v⟫_ℝ
  set t : ℝ := -(a + 1) / (2 * ‖v‖ ^ 2)
  have hnonneg := inner_self_toEuclideanLin_nonneg hS (v + t • η)
  have hexp : ⟪v + t • η, S.toEuclideanLin (v + t • η)⟫_ℝ = a + 2 * t * ‖v‖ ^ 2 := by
    have hcross : ⟪η, S.toEuclideanLin v⟫_ℝ = ⟪v, v⟫_ℝ := by rw [← hsym]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, h0, hcross, real_inner_self_eq_norm_sq]
    ring
  rw [hexp] at hnonneg
  have hval : a + 2 * t * ‖v‖ ^ 2 = -1 := by
    dsimp [t]
    field_simp [hvpos.ne']
    ring
  linarith

private lemma residualMatrix_mul_cov_mul_contrastMatrix {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (η : EuclideanSpace ℝ ι) :
    residualMatrix S η * S * (contrastMatrix η).transpose = 0 := by
  ext i u
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, residualMatrix,
    contrastMatrix, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.of_apply]
  have hsum : ∀ x : ι,
      (∑ x_1 : ι,
        ((if i = x_1 then (1 : ℝ) else 0) -
          (polyhedralScoreCoef S η).ofLp i * η.ofLp x_1) * S x_1 x) =
      S i x - (polyhedralScoreCoef S η).ofLp i * (∑ x_1 : ι, η.ofLp x_1 * S x_1 x) := fun x ↦ by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
  simp_rw [hsum]
  have hS_sym : ∀ j k : ι, S j k = S k j := fun j k ↦ by
    simpa [Matrix.conjTranspose_apply] using hS.isHermitian.apply k j
  have hmulVec : (S.toEuclideanLin η).ofLp i = ∑ x : ι, S i x * η.ofLp x := by
    simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hquad : ⟪η, S.toEuclideanLin η⟫_ℝ =
      ∑ x : ι, (∑ x_1 : ι, η.ofLp x_1 * S x_1 x) * η.ofLp x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply]
    dsimp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun x _ ↦ congrArg (· * η.ofLp x)
      (Finset.sum_congr rfl fun x_1 _ ↦ by rw [hS_sym x x_1, mul_comm])
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← hmulVec, ← hquad]
  by_cases h0 : ⟪η, S.toEuclideanLin η⟫_ℝ = 0
  · have hlin0 := toEuclideanLin_eq_zero_of_inner_eq_zero hS h0
    have hi0 : (S.toEuclideanLin η).ofLp i = 0 := by rw [hlin0]; rfl
    rw [hi0, h0, mul_zero, sub_self]
  · change (S.toEuclideanLin η).ofLp i -
        polyhedralScoreCoef S η i * ⟪η, S.toEuclideanLin η⟫_ℝ = 0
    rw [polyhedralScoreCoef_apply]
    have hval : (S.toEuclideanLin η) i = (S.toEuclideanLin η).ofLp i := rfl
    rw [hval]
    field_simp [h0]
    ring

/-- Under a multivariate Gaussian law with positive-semidefinite covariance `S`, the residual
vector `polyhedralResidual S η x` and the contrast `⟪η, x⟫_ℝ` are independent. -/
theorem indepFun_polyhedralResidual_inner_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (η : EuclideanSpace ℝ ι) :
    IndepFun (polyhedralResidual S η) (fun x ↦ ⟪η, x⟫_ℝ) (multivariateGaussian μ S) := by
  have hind := (indepFun_matrix_multivariateGaussian_iff μ hS
    (residualMatrix S η) (contrastMatrix η)).mpr
      (residualMatrix_mul_cov_mul_contrastMatrix hS η)
  have heq₁ : (fun x ↦ (residualMatrix S η).toEuclideanLin x) = polyhedralResidual S η :=
    funext (toEuclideanLin_residualMatrix S η)
  have heq₂ : (fun x ↦ ⟪η, x⟫_ℝ) =
      (fun u : EuclideanSpace ℝ Unit ↦ u ()) ∘ fun x ↦ (contrastMatrix η).toEuclideanLin x :=
    funext fun x ↦ (toEuclideanLin_contrastMatrix η x).symm
  rw [← heq₁, heq₂]
  exact hind.comp measurable_id (by fun_prop)

/-- For a random vector `X` distributed as `multivariateGaussian μ S` with `S.PosSemidef`, the
residual `polyhedralResidual S η (X ω)` and the contrast `⟪η, X ω⟫_ℝ` are independent. -/
theorem indepFun_polyhedralResidual_inner_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian μ S) P)
    (η : EuclideanSpace ℝ ι) :
    IndepFun (fun ω ↦ polyhedralResidual S η (X ω)) (fun ω ↦ ⟪η, X ω⟫_ℝ) P := by
  have hind := (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS hX
    (residualMatrix S η) (contrastMatrix η)).mpr
      (residualMatrix_mul_cov_mul_contrastMatrix hS η)
  have heq₁ : (fun ω ↦ (residualMatrix S η).toEuclideanLin (X ω)) =
      fun ω ↦ polyhedralResidual S η (X ω) :=
    funext fun ω ↦ toEuclideanLin_residualMatrix S η (X ω)
  have heq₂ : (fun ω ↦ ⟪η, X ω⟫_ℝ) =
      (fun u : EuclideanSpace ℝ Unit ↦ u ()) ∘ fun ω ↦ (contrastMatrix η).toEuclideanLin (X ω) :=
    funext fun ω ↦ (toEuclideanLin_contrastMatrix η (X ω)).symm
  rw [← heq₁, heq₂]
  exact hind.comp measurable_id (by fun_prop)

/-- Every coordinate of `polyhedralResidual S η` has covariance `0` with `⟪η, ·⟫_ℝ` under
`multivariateGaussian μ S` when `S.PosSemidef`. -/
theorem cov_polyhedralResidual_inner_eq_zero (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (η : EuclideanSpace ℝ ι) (i : ι) :
    cov[fun x ↦ polyhedralResidual S η x i, fun x ↦ ⟪η, x⟫_ℝ; multivariateGaussian μ S] = 0 := by
  have hind : IndepFun (fun x ↦ polyhedralResidual S η x i) (fun x ↦ ⟪η, x⟫_ℝ)
      (multivariateGaussian μ S) :=
    (indepFun_polyhedralResidual_inner_multivariateGaussian μ hS η).comp
      (show Measurable fun z : EuclideanSpace ℝ ι ↦ z i by fun_prop) measurable_id
  have hres_gauss : HasGaussianLaw (polyhedralResidual S η) (multivariateGaussian μ S) := by
    have hL : polyhedralResidual S η =
        ⇑(residualMatrix S η).toEuclideanLin.toContinuousLinearMap :=
      funext fun x ↦ (toEuclideanLin_residualMatrix S η x).symm
    rw [hL]
    exact IsGaussian.hasGaussianLaw_id.map_fun _
  have hmem₁ : MemLp (fun x ↦ polyhedralResidual S η x i) 2 (multivariateGaussian μ S) := by
    simpa using (hres_gauss.map_fun (EuclideanSpace.proj (𝕜 := ℝ) i)).memLp_two
  have hmem₂ : MemLp (fun x ↦ ⟪η, x⟫_ℝ) 2 (multivariateGaussian μ S) := by
    simpa [coe_innerSL_apply] using
      (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian μ S)).map_fun
        (innerSL ℝ η) |>.memLp_two
  exact hind.covariance_eq_zero hmem₁ hmem₂

/-- The triple of polyhedral bounds `(V⁻(Z), V⁺(Z), V⁰(Z))` is independent of `⟪η, ·⟫_ℝ` under
`multivariateGaussian μ S` when `S.PosSemidef`. -/
theorem indepFun_polyhedralBounds_inner_multivariateGaussian {m : Type*} [Countable m]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (A : Matrix m ι ℝ) (b : m → ℝ) (η : EuclideanSpace ℝ ι) :
    IndepFun
      (fun x ↦ (polyhedralLowerBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x),
        polyhedralUpperBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x),
        polyhedralOrthBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x)))
      (fun x ↦ ⟪η, x⟫_ℝ) (multivariateGaussian μ S) := by
  have hmeas : Measurable (fun z : EuclideanSpace ℝ ι ↦
      (polyhedralLowerBound A b (polyhedralScoreCoef S η) z,
        polyhedralUpperBound A b (polyhedralScoreCoef S η) z,
        polyhedralOrthBound A b (polyhedralScoreCoef S η) z)) :=
    (measurable_polyhedralLowerBound A b _).prodMk
      ((measurable_polyhedralUpperBound A b _).prodMk (measurable_polyhedralOrthBound A b _))
  exact (indepFun_polyhedralResidual_inner_multivariateGaussian μ hS η).comp hmeas measurable_id

/-- For a random vector `X` distributed as `multivariateGaussian μ S` with `S.PosSemidef`, the
triple of polyhedral bounds `(V⁻(Z(X)), V⁺(Z(X)), V⁰(Z(X)))` is independent of `⟪η, X⟫_ℝ`. -/
theorem indepFun_polyhedralBounds_inner_of_hasLaw {Ω m : Type*} [MeasurableSpace Ω] [Countable m]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hX : HasLaw X (multivariateGaussian μ S) P)
    (A : Matrix m ι ℝ) (b : m → ℝ) (η : EuclideanSpace ℝ ι) :
    IndepFun
      (fun ω ↦
        (polyhedralLowerBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η (X ω)),
          polyhedralUpperBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η (X ω)),
          polyhedralOrthBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η (X ω))))
      (fun ω ↦ ⟪η, X ω⟫_ℝ) P := by
  have hmeas : Measurable (fun z : EuclideanSpace ℝ ι ↦
      (polyhedralLowerBound A b (polyhedralScoreCoef S η) z,
        polyhedralUpperBound A b (polyhedralScoreCoef S η) z,
        polyhedralOrthBound A b (polyhedralScoreCoef S η) z)) :=
    (measurable_polyhedralLowerBound A b _).prodMk
      ((measurable_polyhedralUpperBound A b _).prodMk (measurable_polyhedralOrthBound A b _))
  exact (indepFun_polyhedralResidual_inner_of_hasLaw hS hX η).comp hmeas measurable_id

end GaussianIndependence

/-! ### Conditional Non-Degeneracy, Pivot Statistic, and Lee--Sun--Sun--Taylor Theorem 5.2 -/

section PivotDefs

variable {ι m : Type*} [Fintype ι] [DecidableEq ι]

/-- Polyhedral truncated-normal pivot statistic
$F_{\nu, \sigma^2}^{[V^-(Z(x)), V^+(Z(x))]}(\langle \eta, x \rangle)$, where
$\sigma^2 = \langle \eta, \Sigma \eta \rangle$. -/
def polyhedralPivotStat (ν : ℝ) (S : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ)
    (η x : EuclideanSpace ℝ ι) : ℝ :=
  cdf (truncatedNormalMeasure ν (⟪η, S.toEuclideanLin η⟫_ℝ).toNNReal
    (Real.toEReal ⁻¹' Set.Icc
      (polyhedralLowerBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x))
      (polyhedralUpperBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x))))
    ⟪η, x⟫_ℝ

/-- Definitional unfolding of `polyhedralPivotStat`. -/
lemma polyhedralPivotStat_def (ν : ℝ) (S : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ)
    (η : EuclideanSpace ℝ ι) :
    polyhedralPivotStat ν S A b η = fun x ↦
      cdf (truncatedNormalMeasure ν (⟪η, S.toEuclideanLin η⟫_ℝ).toNNReal
        (Real.toEReal ⁻¹' Set.Icc
          (polyhedralLowerBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x))
          (polyhedralUpperBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x))))
        ⟪η, x⟫_ℝ := by
  ext x
  rw [polyhedralPivotStat]

/-- Evaluation of `polyhedralPivotStat`. -/
@[simp]
lemma polyhedralPivotStat_apply (ν : ℝ) (S : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ)
    (η x : EuclideanSpace ℝ ι) :
    polyhedralPivotStat ν S A b η x =
      cdf (truncatedNormalMeasure ν (⟪η, S.toEuclideanLin η⟫_ℝ).toNNReal
        (Real.toEReal ⁻¹' Set.Icc
          (polyhedralLowerBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x))
          (polyhedralUpperBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x))))
        ⟪η, x⟫_ℝ := by
  rw [polyhedralPivotStat]

/-- Two-sided equal-tailed selective p-value
$p(x) = 2 \min(F(x), 1 - F(x))$ associated with `polyhedralPivotStat`. -/
def polyhedralTwoSidedPValue (ν : ℝ) (S : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ)
    (η x : EuclideanSpace ℝ ι) : ℝ :=
  2 * min (polyhedralPivotStat ν S A b η x) (1 - polyhedralPivotStat ν S A b η x)

/-- Definitional unfolding of `polyhedralTwoSidedPValue`. -/
lemma polyhedralTwoSidedPValue_def (ν : ℝ) (S : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ)
    (η : EuclideanSpace ℝ ι) :
    polyhedralTwoSidedPValue ν S A b η = fun x ↦
      2 * min (polyhedralPivotStat ν S A b η x) (1 - polyhedralPivotStat ν S A b η x) := by
  ext x
  rw [polyhedralTwoSidedPValue]

/-- Evaluation of `polyhedralTwoSidedPValue`. -/
@[simp]
lemma polyhedralTwoSidedPValue_apply (ν : ℝ) (S : Matrix ι ι ℝ) (A : Matrix m ι ℝ) (b : m → ℝ)
    (η x : EuclideanSpace ℝ ι) :
    polyhedralTwoSidedPValue ν S A b η x =
      2 * min (polyhedralPivotStat ν S A b η x) (1 - polyhedralPivotStat ν S A b η x) := by
  rw [polyhedralTwoSidedPValue]

end PivotDefs

section ConditionalSelection

variable {ι m : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma measurableSet_polyhedron (A : Matrix m ι ℝ) (b : m → ℝ) [Countable m] :
    MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i} := by
  have hset : {x : EuclideanSpace ℝ ι | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i} =
      ⋂ i : m, {x : EuclideanSpace ℝ ι | (A *ᵥ x.ofLp) i ≤ b i} := by
    ext x; simp
  rw [hset]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_mulVec_coord A i) measurable_const

private lemma measure_polyhedralLowerBound_eq_upperBound_inter_eq_zero [Finite m]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (A : Matrix m ι ℝ) (b : m → ℝ) (η : EuclideanSpace ℝ ι) :
    multivariateGaussian μ S
      ({x : EuclideanSpace ℝ ι | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i} ∩
        {x : EuclideanSpace ℝ ι |
          polyhedralLowerBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) =
            polyhedralUpperBound A b (polyhedralScoreCoef S η)
              (polyhedralResidual S η x)}) = 0 := by
  let _ := Fintype.ofFinite m
  set c := polyhedralScoreCoef S η
  have hsub :
      {x : EuclideanSpace ℝ ι | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i} ∩
        {x : EuclideanSpace ℝ ι |
          polyhedralLowerBound A b c (polyhedralResidual S η x) =
            polyhedralUpperBound A b c (polyhedralResidual S η x)} ⊆
      ⋃ i ∈ Finset.univ.filter (fun i : m ↦ (A *ᵥ c.ofLp) i < 0),
        {x : EuclideanSpace ℝ ι | (A *ᵥ x.ofLp) i = b i} := by
    rintro x ⟨hx_poly, heq⟩
    have hbounds := (mem_polyhedron_iff_polyhedralBounds_residual S A b η x).mp hx_poly
    have hlo : polyhedralLowerBound A b c (polyhedralResidual S η x) = (⟪η, x⟫_ℝ : EReal) :=
      le_antisymm hbounds.1 (by rw [heq]; exact hbounds.2.1)
    let I : Finset m := Finset.univ.filter fun i : m ↦ (A *ᵥ c.ofLp) i < 0
    have hIne : I.Nonempty := by
      by_contra hI
      rw [Finset.not_nonempty_iff_eq_empty] at hI
      have hbot : polyhedralLowerBound A b c (polyhedralResidual S η x) = ⊥ := by
        rw [polyhedralLowerBound_def]
        refine iSup_eq_bot.mpr fun i ↦ iSup_eq_bot.mpr fun hi ↦ ?_
        exfalso
        have : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hI] at this
        exact Finset.notMem_empty i this
      rw [hbot] at hlo
      exact EReal.bot_ne_coe _ hlo
    let f : m → EReal := fun i ↦
      (((b i - (A *ᵥ (polyhedralResidual S η x).ofLp) i) / (A *ᵥ c.ofLp) i : ℝ) : EReal)
    have hsup : polyhedralLowerBound A b c (polyhedralResidual S η x) = I.sup' hIne f := by
      rw [polyhedralLowerBound_def, Finset.sup'_eq_sup, Finset.sup_eq_iSup]
      refine le_antisymm ?_ ?_
      · exact iSup₂_le fun i hi ↦ le_iSup₂ (f := fun i (_ : i ∈ I) ↦ f i) i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      · exact iSup₂_le fun i hi ↦ le_iSup₂ (f := fun i (_ : (A *ᵥ c.ofLp) i < 0) ↦ f i) i
          (Finset.mem_filter.mp hi).2
    obtain ⟨i, hiI, hfi⟩ := Finset.exists_mem_eq_sup' hIne f
    have hci : (A *ᵥ c.ofLp) i < 0 := (Finset.mem_filter.mp hiI).2
    have hval : f i = (⟪η, x⟫_ℝ : EReal) := by rw [← hfi, ← hsup, hlo]
    have hreal : (b i - (A *ᵥ (polyhedralResidual S η x).ofLp) i) / (A *ᵥ c.ofLp) i = ⟪η, x⟫_ℝ :=
      EReal.coe_eq_coe_iff.mp hval
    have hrec : x.ofLp = (polyhedralResidual S η x).ofLp + ⟪η, x⟫_ℝ • c.ofLp :=
      congrArg WithLp.ofLp (polyhedralResidual_add_smul S η x).symm
    have hAx : (A *ᵥ x.ofLp) i = b i := by
      rw [hrec, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hmul : ⟪η, x⟫_ℝ * (A *ᵥ c.ofLp) i = b i - (A *ᵥ (polyhedralResidual S η x).ofLp) i :=
        (eq_div_iff hci.ne).mp hreal.symm
      linarith
    exact Set.mem_iUnion₂.mpr ⟨i, hiI, hAx⟩
  refine measure_mono_null hsub ?_
  refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun i hiI ↦ ?_
  have hci : (A *ᵥ c.ofLp) i < 0 := (Finset.mem_filter.mp hiI).2
  let a : EuclideanSpace ℝ ι := WithLp.toLp 2 (A i)
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hzero : (A *ᵥ c.ofLp) i = 0 := by
      have : ⟪a, c⟫_ℝ = (A *ᵥ c.ofLp) i := by
        simp [a, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mulVec, dotProduct_comm]
      rw [← this, ha0, inner_zero_left]
    exact hci.ne hzero
  have hvpos : 0 < ⟪a, S.toEuclideanLin a⟫_ℝ := inner_self_toEuclideanLin_pos hS ha_ne
  have hvne : (⟪a, S.toEuclideanLin a⟫_ℝ).toNNReal ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr hvpos)
  have hmap := map_inner_multivariateGaussian μ a hS.posSemidef
  have hsing : gaussianReal ⟪a, μ⟫_ℝ (⟪a, S.toEuclideanLin a⟫_ℝ).toNNReal {b i} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := ⟪a, μ⟫_ℝ) hvne
    exact measure_singleton (b i)
  have hpre : {x : EuclideanSpace ℝ ι | (A *ᵥ x.ofLp) i = b i} = (fun x ↦ ⟪a, x⟫_ℝ) ⁻¹' {b i} := by
    ext x
    simp [a, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mulVec, dotProduct_comm]
  rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _), hmap]
  exact hsing

/-- Under `S.PosDef`, the conditional measure given the polyhedron
`{x | ∀ i, (A *ᵥ x.ofLp) i ≤ b i}` assigns `0` measure to the degenerate event
`V⁻(Z(x)) = V⁺(Z(x))`. -/
theorem cond_measure_polyhedralLowerBound_eq_upperBound_eq_zero [Finite m]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (A : Matrix m ι ℝ) (b : m → ℝ)
    (η : EuclideanSpace ℝ ι) :
    (multivariateGaussian μ S)[|{x : EuclideanSpace ℝ ι | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i}]
      {x : EuclideanSpace ℝ ι |
        polyhedralLowerBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) =
          polyhedralUpperBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x)} = 0 := by
  rw [ProbabilityTheory.cond_apply (measurableSet_polyhedron A b),
    measure_polyhedralLowerBound_eq_upperBound_inter_eq_zero μ hS A b η, mul_zero]

/-- Real-measure version of conditional non-degeneracy: `V⁻(Z(x)) = V⁺(Z(x))` has conditional
probability `0`. -/
theorem cond_polyhedralLowerBound_eq_upperBound_eq_zero [Finite m]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (A : Matrix m ι ℝ) (b : m → ℝ)
    (η : EuclideanSpace ℝ ι) :
    ((multivariateGaussian μ S)[|{x : EuclideanSpace ℝ ι | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i}]).real
      {x : EuclideanSpace ℝ ι |
        polyhedralLowerBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) =
          polyhedralUpperBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x)} = 0 := by
  rw [measureReal_def, cond_measure_polyhedralLowerBound_eq_upperBound_eq_zero μ hS A b η,
    ENNReal.toReal_zero]

/-- Almost surely under the conditional multivariate Gaussian law on the polyhedron
`{x | ∀ i, (A *ᵥ x.ofLp) i ≤ b i}`, the lower bound is strictly below the upper bound:
`V⁻(Z(x)) < V⁺(Z(x))`. -/
theorem ae_polyhedralLowerBound_lt_upperBound_cond [Finite m]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (A : Matrix m ι ℝ) (b : m → ℝ)
    (η : EuclideanSpace ℝ ι) :
    ∀ᵐ x ∂((multivariateGaussian μ S)[|{x : EuclideanSpace ℝ ι | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i}]),
      polyhedralLowerBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) <
        polyhedralUpperBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) := by
  have hae_mem : ∀ᵐ x ∂((multivariateGaussian μ S)[|{x | ∀ i, (A *ᵥ x.ofLp) i ≤ b i}]),
      x ∈ {x : EuclideanSpace ℝ ι | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i} :=
    ae_cond_mem (measurableSet_polyhedron A b)
  have hae_ne : ∀ᵐ x ∂((multivariateGaussian μ S)[|{x | ∀ i, (A *ᵥ x.ofLp) i ≤ b i}]),
      polyhedralLowerBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) ≠
        polyhedralUpperBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) :=
    measure_eq_zero_iff_ae_notMem.mp
      (cond_measure_polyhedralLowerBound_eq_upperBound_eq_zero μ hS A b η)
  filter_upwards [hae_mem, hae_ne] with x hx hne
  have hb := (mem_polyhedron_iff_polyhedralBounds_residual S A b η x).mp hx
  exact lt_of_le_of_ne (hb.1.trans hb.2.1) hne

private lemma measurable_truncCdf_pair [Countable m] (ν : ℝ) (S : Matrix ι ι ℝ) (A : Matrix m ι ℝ)
    (b : m → ℝ) (η : EuclideanSpace ℝ ι) :
    Measurable fun p : EuclideanSpace ℝ ι × ℝ ↦
      cdf (truncatedNormalMeasure ν (⟪η, S.toEuclideanLin η⟫_ℝ).toNNReal
        (Real.toEReal ⁻¹' Set.Icc
          (polyhedralLowerBound A b (polyhedralScoreCoef S η) p.1)
          (polyhedralUpperBound A b (polyhedralScoreCoef S η) p.1)))
        p.2 := by
  let v : ℝ≥0 := (⟪η, S.toEuclideanLin η⟫_ℝ).toNNReal
  let c := polyhedralScoreCoef S η
  let ρ : EuclideanSpace ℝ ι × ℝ → Measure ℝ := fun p ↦
    truncatedNormalMeasure ν v
      (Real.toEReal ⁻¹' Set.Icc (polyhedralLowerBound A b c p.1) (polyhedralUpperBound A b c p.1))
  have hρ : Measurable ρ := by
    refine Measurable.truncatedNormalMeasure measurable_const measurable_const ?_
    change MeasurableSet {q : (EuclideanSpace ℝ ι × ℝ) × ℝ |
      polyhedralLowerBound A b c q.1.1 ≤ (q.2 : EReal) ∧
        (q.2 : EReal) ≤ polyhedralUpperBound A b c q.1.1}
    have h1 : MeasurableSet {q : (EuclideanSpace ℝ ι × ℝ) × ℝ |
        polyhedralLowerBound A b c q.1.1 ≤ (q.2 : EReal)} :=
      measurableSet_le
        ((measurable_polyhedralLowerBound A b c).comp (measurable_fst.comp measurable_fst))
        (EReal.measurableEmbedding_coe.measurable.comp measurable_snd)
    have h2 : MeasurableSet {q : (EuclideanSpace ℝ ι × ℝ) × ℝ |
        (q.2 : EReal) ≤ polyhedralUpperBound A b c q.1.1} :=
      measurableSet_le
        (EReal.measurableEmbedding_coe.measurable.comp measurable_snd)
        ((measurable_polyhedralUpperBound A b c).comp (measurable_fst.comp measurable_fst))
    simpa only [Set.inter_def, Set.mem_ofPred_eq] using h1.inter h2
  have hfin : ∀ p, IsFiniteMeasure (ρ p) := fun p ↦ by
    dsimp only [ρ]; rw [truncatedNormalMeasure_def]; infer_instance
  let κ : Kernel (EuclideanSpace ℝ ι × ℝ) ℝ := ⟨ρ, hρ⟩
  have hS_meas : MeasurableSet {q : (EuclideanSpace ℝ ι × ℝ) × ℝ | q.2 ≤ q.1.2} :=
    measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)
  have hmass : Measurable fun p ↦ (ρ p) (Set.Iic p.2) := by
    have h := Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hS_meas hfin
    simpa only [κ, Kernel.coe_mk, Set.preimage_ofPred_eq, Set.Iic_def] using h
  have hreal : Measurable fun p ↦ (ρ p).real (Set.Iic p.2) := hmass.ennreal_toReal
  have hzero_meas : MeasurableSet {p : EuclideanSpace ℝ ι × ℝ | ρ p Set.univ = 0} :=
    (measurableSet_singleton 0).preimage ((Measure.measurable_coe MeasurableSet.univ).comp hρ)
  have hzero_cdf : Measurable fun p : EuclideanSpace ℝ ι × ℝ ↦ cdf (0 : Measure ℝ) p.2 := by
    simp_rw [cdf_zero]
    exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
      measurable_const measurable_const
  have heq : (fun p ↦ cdf (ρ p) p.2) =
      fun p ↦ if ρ p Set.univ = 0 then cdf (0 : Measure ℝ) p.2 else (ρ p).real (Set.Iic p.2) := by
    funext p
    split_ifs with h0
    · rw [Measure.measure_univ_eq_zero.mp h0]
    · have hprob : IsProbabilityMeasure (ρ p) := by
        refine isProbabilityMeasure_truncatedNormalMeasure fun hzero ↦ h0 ?_
        dsimp only [ρ]
        rw [truncatedNormalMeasure_eq_zero_iff.mpr hzero, FunLike.coe_zero, Pi.zero_apply]
      exact cdf_eq_real (ρ p) p.2
  rw [heq]
  exact Measurable.ite hzero_meas hzero_cdf hreal

/-- `polyhedralPivotStat ν S A b η` is measurable when `m` is countable. -/
@[fun_prop]
lemma measurable_polyhedralPivotStat [Countable m] (ν : ℝ) (S : Matrix ι ι ℝ) (A : Matrix m ι ℝ)
    (b : m → ℝ) (η : EuclideanSpace ℝ ι) :
    Measurable (polyhedralPivotStat ν S A b η) := by
  have h : polyhedralPivotStat ν S A b η = (fun p : EuclideanSpace ℝ ι × ℝ ↦
      cdf (truncatedNormalMeasure ν (⟪η, S.toEuclideanLin η⟫_ℝ).toNNReal
        (Real.toEReal ⁻¹' Set.Icc
          (polyhedralLowerBound A b (polyhedralScoreCoef S η) p.1)
          (polyhedralUpperBound A b (polyhedralScoreCoef S η) p.1)))
        p.2) ∘ fun x ↦ (polyhedralResidual S η x, ⟪η, x⟫_ℝ) := by
    ext x; simp [polyhedralPivotStat_apply]
  rw [h]
  exact (measurable_truncCdf_pair ν S A b η).comp
    ((measurable_polyhedralResidual S η).prodMk (by fun_prop))

/-- `polyhedralTwoSidedPValue ν S A b η` is measurable when `m` is countable. -/
@[fun_prop]
lemma measurable_polyhedralTwoSidedPValue [Countable m] (ν : ℝ) (S : Matrix ι ι ℝ)
    (A : Matrix m ι ℝ) (b : m → ℝ) (η : EuclideanSpace ℝ ι) :
    Measurable (polyhedralTwoSidedPValue ν S A b η) := by
  rw [polyhedralTwoSidedPValue_def]
  exact measurable_const.mul
    ((measurable_polyhedralPivotStat ν S A b η).min
      (measurable_const.sub (measurable_polyhedralPivotStat ν S A b η)))

private lemma uniformMeasure_zero_one_eq_restrict_Icc :
    uniformMeasure 0 1 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- **Lee--Sun--Sun--Taylor Theorem 5.2 (Pivot uniformity)**: conditioned on the polyhedral event
`{x | ∀ i, (A *ᵥ x.ofLp) i ≤ b i}` of positive Gaussian mass, the truncated-normal pivot
statistic `polyhedralPivotStat ν S A b η` has law `uniformMeasure 0 1` whenever `S.PosDef`,
`η ≠ 0`, and `⟪η, μ⟫_ℝ = ν`. -/
theorem polyhedralPivotStat_hasLaw_uniformMeasure [Countable m] (μ : EuclideanSpace ℝ ι) {ν : ℝ}
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (A : Matrix m ι ℝ) (b : m → ℝ)
    {η : EuclideanSpace ℝ ι} (hη : η ≠ 0) (hν : ⟪η, μ⟫_ℝ = ν)
    (hpos : 0 < (multivariateGaussian μ S)
      {x : EuclideanSpace ℝ ι | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i}) :
    HasLaw (polyhedralPivotStat ν S A b η) (uniformMeasure 0 1)
      ((multivariateGaussian μ S)[|{x : EuclideanSpace ℝ ι | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i}]) := by
  let μX := multivariateGaussian μ S
  let P_Ax : Set (EuclideanSpace ℝ ι) := {x | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i}
  let c := polyhedralScoreCoef S η
  let Z := polyhedralResidual S η
  let U : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪η, x⟫_ℝ
  let v : ℝ≥0 := (⟪η, S.toEuclideanLin η⟫_ℝ).toNNReal
  have hvpos : 0 < ⟪η, S.toEuclideanLin η⟫_ℝ := inner_self_toEuclideanLin_pos hS hη
  have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hvpos)
  have hind : IndepFun Z U μX :=
    indepFun_polyhedralResidual_inner_multivariateGaussian μ hS.posSemidef η
  have hprod : μX.map (fun x ↦ (Z x, U x)) = (μX.map Z).prod (gaussianReal ν v) := by
    rw [hind.map_prod_eq_prod_map_map (measurable_polyhedralResidual S η).aemeasurable
      (by fun_prop : Measurable U).aemeasurable,
      map_inner_multivariateGaussian μ η hS.posSemidef, hν]
  let f : EuclideanSpace ℝ ι × ℝ → ℝ := fun p ↦
    cdf (truncatedNormalMeasure ν v
      (Real.toEReal ⁻¹' Set.Icc (polyhedralLowerBound A b c p.1) (polyhedralUpperBound A b c p.1)))
      p.2
  have hf : Measurable f := measurable_truncCdf_pair ν S A b η
  let Asel : Set (EuclideanSpace ℝ ι × ℝ) :=
    {p | polyhedralLowerBound A b c p.1 ≤ (p.2 : EReal) ∧
      (p.2 : EReal) ≤ polyhedralUpperBound A b c p.1 ∧
      (0 : EReal) ≤ polyhedralOrthBound A b c p.1}
  have hAsel_meas : MeasurableSet Asel := by
    have h1 : MeasurableSet {p : EuclideanSpace ℝ ι × ℝ |
        polyhedralLowerBound A b c p.1 ≤ (p.2 : EReal)} :=
      measurableSet_le ((measurable_polyhedralLowerBound A b c).comp measurable_fst)
        (EReal.measurableEmbedding_coe.measurable.comp measurable_snd)
    have h2 : MeasurableSet {p : EuclideanSpace ℝ ι × ℝ |
        (p.2 : EReal) ≤ polyhedralUpperBound A b c p.1} :=
      measurableSet_le (EReal.measurableEmbedding_coe.measurable.comp measurable_snd)
        ((measurable_polyhedralUpperBound A b c).comp measurable_fst)
    have h3 : MeasurableSet {p : EuclideanSpace ℝ ι × ℝ |
        (0 : EReal) ≤ polyhedralOrthBound A b c p.1} :=
      measurableSet_le measurable_const
        ((measurable_polyhedralOrthBound A b c).comp measurable_fst)
    simpa only [Asel, Set.inter_def, Set.mem_ofPred_eq] using h1.inter (h2.inter h3)
  have hP_pre : P_Ax = (fun x ↦ (Z x, U x)) ⁻¹' Asel := by
    ext x
    exact mem_polyhedron_iff_polyhedralBounds_residual S A b η x
  have hZU_meas : Measurable (fun x ↦ (Z x, U x)) :=
    (measurable_polyhedralResidual S η).prodMk (by fun_prop)
  have hT_eq : polyhedralPivotStat ν S A b η = f ∘ fun x ↦ (Z x, U x) := by
    ext x
    simp [f, Z, U, v, c]
  refine ⟨(measurable_polyhedralPivotStat ν S A b η).aemeasurable, ?_⟩
  ext B hB
  have hSB_meas : MeasurableSet (Asel ∩ f ⁻¹' B) := hAsel_meas.inter (hf hB)
  have hfiber : ∀ z : EuclideanSpace ℝ ι,
      gaussianReal ν v (Prod.mk z ⁻¹' (Asel ∩ f ⁻¹' B)) =
        gaussianReal ν v (Prod.mk z ⁻¹' Asel) * uniformMeasure 0 1 B := by
    intro z
    by_cases h0 : ¬ (0 : EReal) ≤ polyhedralOrthBound A b c z
    · have hempty₁ : Prod.mk z ⁻¹' Asel = ∅ := by
        ext u; simp [Asel, h0]
      have hempty₂ : Prod.mk z ⁻¹' (Asel ∩ f ⁻¹' B) = ∅ := by
        rw [Set.preimage_inter, hempty₁, Set.empty_inter]
      simp [hempty₁, hempty₂]
    push Not at h0
    let l := polyhedralLowerBound A b c z
    let r := polyhedralUpperBound A b c z
    rcases lt_trichotomy l r with hlt | heq | hgt
    · let I := Real.toEReal ⁻¹' Set.Icc l r
      let τ := truncatedNormalMeasure ν v I
      let _ : IsProbabilityMeasure τ :=
        isProbabilityMeasure_truncatedNormalMeasure_of_lt hv hlt
          (Set.preimage_mono Set.Ioo_subset_Icc_self)
      let _ : NullSingletonClass τ := by
        refine ⟨fun t ↦ ?_⟩
        dsimp only [τ]
        rw [truncatedNormalMeasure_def]
        exact cond_absolutelyContinuous
          (gaussianReal_absolutelyContinuous ν hv (measure_singleton t))
      have hpreA : Prod.mk z ⁻¹' Asel = I := by
        ext u
        simp [Asel, I, l, r, h0]
      have hpreB : Prod.mk z ⁻¹' (Asel ∩ f ⁻¹' B) = I ∩ (cdf τ) ⁻¹' B := by
        ext u
        simp [Asel, I, τ, f, l, r, h0]
      have hI_meas : MeasurableSet I :=
        measurableSet_Icc.preimage EReal.measurableEmbedding_coe.measurable
      have hI_pos : 0 < gaussianReal ν v I :=
        (gaussianReal_preimage_Ioo_pos ν hv hlt).trans_le
          (measure_mono (preimage_mono Ioo_subset_Icc_self))
      have hcond : τ ((cdf τ) ⁻¹' B) =
          (gaussianReal ν v I)⁻¹ * gaussianReal ν v (I ∩ (cdf τ) ⁻¹' B) := by
        dsimp only [τ]
        rw [truncatedNormalMeasure_def, ProbabilityTheory.cond_apply hI_meas]
      have hmul := congrArg (fun x ↦ gaussianReal ν v I * x) hcond
      rw [← mul_assoc, ENNReal.mul_inv_cancel hI_pos.ne' (measure_ne_top _ _), one_mul] at hmul
      rw [hpreB, ← hmul, hpreA]
      congr 1
      rw [← Measure.map_apply (monotone_cdf τ).measurable hB,
        Measure.cdf_map_eq_volume_restrict τ, ← uniformMeasure_zero_one_eq_restrict_Icc]
    · have hsub : Prod.mk z ⁻¹' Asel ⊆ Real.toEReal ⁻¹' {l} := by
        intro u hu
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        have hu' : l ≤ (u : EReal) ∧ (u : EReal) ≤ r := ⟨hu.1, hu.2.1⟩
        rw [← heq] at hu'
        exact le_antisymm hu'.2 hu'.1
      have hsing : gaussianReal ν v (Real.toEReal ⁻¹' {l}) = 0 := by
        have := nullSingletonClass_gaussianReal (μ := ν) hv
        induction l with
        | bot =>
          have he : Real.toEReal ⁻¹' {(⊥ : EReal)} = ∅ := by ext x; simp
          simp [he]
        | top =>
          have he : Real.toEReal ⁻¹' {(⊤ : EReal)} = ∅ := by ext x; simp
          simp [he]
        | coe a =>
          have he : Real.toEReal ⁻¹' {(a : EReal)} = {a} := by ext x; simp
          rw [he]
          exact measure_singleton a
      have hnullA : gaussianReal ν v (Prod.mk z ⁻¹' Asel) = 0 := measure_mono_null hsub hsing
      have hnullB : gaussianReal ν v (Prod.mk z ⁻¹' (Asel ∩ f ⁻¹' B)) = 0 :=
        measure_mono_null (Set.preimage_mono Set.inter_subset_left) hnullA
      rw [hnullA, hnullB, zero_mul]
    · have hempty₁ : Prod.mk z ⁻¹' Asel = ∅ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Asel]
        intro hu
        exact hgt.not_ge (hu.1.trans hu.2.1)
      have hempty₂ : Prod.mk z ⁻¹' (Asel ∩ f ⁻¹' B) = ∅ := by
        rw [Set.preimage_inter, hempty₁, Set.empty_inter]
      simp [hempty₁, hempty₂]
  have hmass_prod : μX (P_Ax ∩ (polyhedralPivotStat ν S A b η) ⁻¹' B) =
      μX P_Ax * uniformMeasure 0 1 B := by
    have hpre_inter : P_Ax ∩ (polyhedralPivotStat ν S A b η) ⁻¹' B =
        (fun x ↦ (Z x, U x)) ⁻¹' (Asel ∩ f ⁻¹' B) := by
      rw [hP_pre, hT_eq, Set.preimage_comp, Set.preimage_inter]
    rw [hpre_inter, hP_pre, ← Measure.map_apply hZU_meas hSB_meas,
      ← Measure.map_apply hZU_meas hAsel_meas, hprod,
      Measure.prod_apply hSB_meas, Measure.prod_apply hAsel_meas]
    simp_rw [hfiber]
    exact lintegral_mul_const _ (measurable_measure_prodMk_left hAsel_meas)
  rw [Measure.map_apply (measurable_polyhedralPivotStat ν S A b η) hB,
    ProbabilityTheory.cond_apply (measurableSet_polyhedron A b), hmass_prod,
    ← mul_assoc, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _), one_mul]

/-- Variant of `polyhedralPivotStat_hasLaw_uniformMeasure` for any selection event `E'` almost
everywhere equal to the polyhedron `{x | ∀ i, (A *ᵥ x.ofLp) i ≤ b i}`. -/
theorem polyhedralPivotStat_hasLaw_uniformMeasure_ae_eq [Countable m] (μ : EuclideanSpace ℝ ι)
    {ν : ℝ} {S : Matrix ι ι ℝ} (hS : S.PosDef) (A : Matrix m ι ℝ) (b : m → ℝ)
    {η : EuclideanSpace ℝ ι} (hη : η ≠ 0) (hν : ⟪η, μ⟫_ℝ = ν)
    {E' : Set (EuclideanSpace ℝ ι)}
    (hE' : E' =ᵐ[multivariateGaussian μ S] {x | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i})
    (hpos : 0 < (multivariateGaussian μ S) E') :
    HasLaw (polyhedralPivotStat ν S A b η) (uniformMeasure 0 1)
      ((multivariateGaussian μ S)[|E']) := by
  rw [cond_congr_ae hE']
  rw [measure_congr hE'] at hpos
  exact polyhedralPivotStat_hasLaw_uniformMeasure μ hS A b hη hν hpos

/-- Random-variable version of `polyhedralPivotStat_hasLaw_uniformMeasure` for any random vector
`X` with law `multivariateGaussian μ S`. -/
theorem polyhedralPivotStat_hasLaw_uniformMeasure_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    [Countable m] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {ν : ℝ}
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hX : HasLaw X (multivariateGaussian μ S) P)
    (A : Matrix m ι ℝ) (b : m → ℝ) {η : EuclideanSpace ℝ ι} (hη : η ≠ 0)
    (hν : ⟪η, μ⟫_ℝ = ν)
    (hpos : 0 < P {ω : Ω | ∀ i : m, (A *ᵥ (X ω).ofLp) i ≤ b i}) :
    HasLaw (fun ω ↦ polyhedralPivotStat ν S A b η (X ω)) (uniformMeasure 0 1)
      (P[|{ω : Ω | ∀ i : m, (A *ᵥ (X ω).ofLp) i ≤ b i}]) := by
  let P_Ax : Set (EuclideanSpace ℝ ι) := {x | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i}
  have hpos' : 0 < (multivariateGaussian μ S) P_Ax := by
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable
      (measurableSet_polyhedron A b)]
    exact hpos
  have hXcond : HasLaw X ((multivariateGaussian μ S)[|P_Ax])
      (P[|{ω : Ω | ∀ i : m, (A *ᵥ (X ω).ofLp) i ≤ b i}]) :=
    hX.cond (measurableSet_polyhedron A b)
  exact (polyhedralPivotStat_hasLaw_uniformMeasure μ hS A b hη hν hpos').comp hXcond

private lemma map_two_mul_min_one_sub_uniformMeasure :
    (uniformMeasure 0 1).map (fun u : ℝ ↦ 2 * min u (1 - u)) = uniformMeasure 0 1 := by
  let g : ℝ → ℝ := fun u ↦ 2 * min u (1 - u)
  have hg : Measurable g := by fun_prop
  have : IsProbabilityMeasure ((uniformMeasure 0 1).map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [cdf_eq_real, map_measureReal_apply hg measurableSet_Iic,
    cdf_uniformMeasure zero_lt_one]
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h]
    have hsub : g ⁻¹' Set.Iic t ∩ Set.Ioc 0 1 ⊆ {(1 : ℝ)} := by
      rintro u ⟨hu, hu0, hu1⟩
      have hgu : g u ≤ t := hu
      have h0le : 0 ≤ min u (1 - u) := le_min hu0.le (sub_nonneg.mpr hu1)
      have hmin : min u (1 - u) = 0 := by linarith
      rcases min_eq_iff.mp hmin with ⟨hu0', _⟩ | ⟨hu1', _⟩
      · exact absurd hu0' hu0.ne'
      · simp only [Set.mem_singleton_iff]
        linarith
    rw [measureReal_def, uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
      ENNReal.toReal_eq_zero_iff]
    left
    exact measure_mono_null hsub (measure_singleton 1)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht0)]
    rcases le_or_gt 1 t with ht1 | ht1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht1 h]
      have hfull : Set.Ioc (0 : ℝ) 1 ⊆ g ⁻¹' Set.Iic t := by
        intro u hu
        have hmin : min u (1 - u) ≤ 1 / 2 := by
          rcases le_total u (1 / 2) with h | h
          · exact (min_le_left _ _).trans h
          · exact (min_le_right _ _).trans (by linarith)
        have hgu : g u ≤ 1 := by dsimp [g]; linarith
        exact hgu.trans ht1
      rw [measureReal_def, uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
        Set.inter_eq_right.mpr hfull, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
        ENNReal.toReal_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1), sub_zero, sub_zero, div_one]
      have hsplit : g ⁻¹' Set.Iic t ∩ Set.Ioc 0 1 =
          Set.Ioc 0 (t / 2) ∪ Set.Icc (1 - t / 2) 1 := by
        ext u
        simp only [g, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
          Set.mem_union, Set.mem_Icc]
        constructor
        · rintro ⟨hgu, hu0, hu1⟩
          rcases min_le_iff.mp (by linarith : min u (1 - u) ≤ t / 2) with h | h
          · left; exact ⟨hu0, h⟩
          · right; exact ⟨by linarith, hu1⟩
        · rintro (⟨hu0, hut⟩ | ⟨hut, hu1⟩)
          · exact ⟨by linarith [min_le_left u (1 - u)], hu0, hut.trans (by linarith)⟩
          · exact ⟨by linarith [min_le_right u (1 - u)], by linarith, hu1⟩
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (t / 2)) (Set.Icc (1 - t / 2) 1) := by
        rw [Set.disjoint_left]; intro u hu1 hu2; linarith [hu1.2, hu2.1]
      rw [measureReal_def, uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
        hsplit, measure_union hdisj measurableSet_Icc, Real.volume_Ioc, Real.volume_Icc, sub_zero,
        show 1 - (1 - t / 2) = t / 2 by ring, ← ENNReal.ofReal_add (by linarith) (by linarith),
        add_halves, ENNReal.toReal_ofReal ht0.le]

/-- **Lee--Sun--Sun--Taylor Theorem 5.2 (Two-sided p-value uniformity)**: conditioned on the
polyhedral event `{x | ∀ i, (A *ᵥ x.ofLp) i ≤ b i}` of positive Gaussian mass,
`polyhedralTwoSidedPValue ν S A b η` has law `uniformMeasure 0 1`. -/
theorem polyhedralTwoSidedPValue_hasLaw_uniformMeasure [Countable m] (μ : EuclideanSpace ℝ ι)
    {ν : ℝ} {S : Matrix ι ι ℝ} (hS : S.PosDef) (A : Matrix m ι ℝ) (b : m → ℝ)
    {η : EuclideanSpace ℝ ι} (hη : η ≠ 0) (hν : ⟪η, μ⟫_ℝ = ν)
    (hpos : 0 < (multivariateGaussian μ S)
      {x : EuclideanSpace ℝ ι | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i}) :
    HasLaw (polyhedralTwoSidedPValue ν S A b η) (uniformMeasure 0 1)
      ((multivariateGaussian μ S)[|{x : EuclideanSpace ℝ ι | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i}]) := by
  have hpivot := polyhedralPivotStat_hasLaw_uniformMeasure μ hS A b hη hν hpos
  have hg : HasLaw (fun u : ℝ ↦ 2 * min u (1 - u)) (uniformMeasure 0 1) (uniformMeasure 0 1) :=
    ⟨by fun_prop, map_two_mul_min_one_sub_uniformMeasure⟩
  exact hg.comp hpivot

/-- Variant of `polyhedralTwoSidedPValue_hasLaw_uniformMeasure` for any selection event `E'` almost
everywhere equal to the polyhedron `{x | ∀ i, (A *ᵥ x.ofLp) i ≤ b i}`. -/
theorem polyhedralTwoSidedPValue_hasLaw_uniformMeasure_ae_eq [Countable m]
    (μ : EuclideanSpace ℝ ι) {ν : ℝ} {S : Matrix ι ι ℝ} (hS : S.PosDef) (A : Matrix m ι ℝ)
    (b : m → ℝ) {η : EuclideanSpace ℝ ι} (hη : η ≠ 0) (hν : ⟪η, μ⟫_ℝ = ν)
    {E' : Set (EuclideanSpace ℝ ι)}
    (hE' : E' =ᵐ[multivariateGaussian μ S] {x | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i})
    (hpos : 0 < (multivariateGaussian μ S) E') :
    HasLaw (polyhedralTwoSidedPValue ν S A b η) (uniformMeasure 0 1)
      ((multivariateGaussian μ S)[|E']) := by
  rw [cond_congr_ae hE']
  rw [measure_congr hE'] at hpos
  exact polyhedralTwoSidedPValue_hasLaw_uniformMeasure μ hS A b hη hν hpos

/-- Random-variable version of `polyhedralTwoSidedPValue_hasLaw_uniformMeasure` for any random
vector `X` with law `multivariateGaussian μ S`. -/
theorem polyhedralTwoSidedPValue_hasLaw_uniformMeasure_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    [Countable m] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {ν : ℝ}
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hX : HasLaw X (multivariateGaussian μ S) P)
    (A : Matrix m ι ℝ) (b : m → ℝ) {η : EuclideanSpace ℝ ι} (hη : η ≠ 0)
    (hν : ⟪η, μ⟫_ℝ = ν)
    (hpos : 0 < P {ω : Ω | ∀ i : m, (A *ᵥ (X ω).ofLp) i ≤ b i}) :
    HasLaw (fun ω ↦ polyhedralTwoSidedPValue ν S A b η (X ω)) (uniformMeasure 0 1)
      (P[|{ω : Ω | ∀ i : m, (A *ᵥ (X ω).ofLp) i ≤ b i}]) := by
  have hpivot := polyhedralPivotStat_hasLaw_uniformMeasure_of_hasLaw hS hX A b hη hν hpos
  have hg : HasLaw (fun u : ℝ ↦ 2 * min u (1 - u)) (uniformMeasure 0 1) (uniformMeasure 0 1) :=
    ⟨by fun_prop, map_two_mul_min_one_sub_uniformMeasure⟩
  exact hg.comp hpivot

private lemma uniformMeasure_real_Iic_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (uniformMeasure 0 1).real (Set.Iic t) = t := by
  rw [← cdf_eq_real, cdf_uniformMeasure zero_lt_one]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht0)]
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1)]
      ring

/-- Exact conditional Type I error calibration of `polyhedralTwoSidedPValue` at every level
`t ∈ [0, 1]`. -/
theorem cond_real_polyhedralTwoSidedPValue_le [Countable m] (μ : EuclideanSpace ℝ ι) {ν : ℝ}
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (A : Matrix m ι ℝ) (b : m → ℝ)
    {η : EuclideanSpace ℝ ι} (hη : η ≠ 0) (hν : ⟪η, μ⟫_ℝ = ν)
    {E' : Set (EuclideanSpace ℝ ι)}
    (hE' : E' =ᵐ[multivariateGaussian μ S] {x | ∀ i : m, (A *ᵥ x.ofLp) i ≤ b i})
    (hpos : 0 < (multivariateGaussian μ S) E') :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((multivariateGaussian μ S)[|E']).real
        {x | polyhedralTwoSidedPValue ν S A b η x ≤ t} = t := by
  intro t ht
  have hlaw := polyhedralTwoSidedPValue_hasLaw_uniformMeasure_ae_eq μ hS A b hη hν hE' hpos
  rw [hlaw.measureReal_eq (p := fun y ↦ y ≤ t) measurableSet_Iic, Set.Iic_def]
  exact uniformMeasure_real_Iic_of_mem_Icc ht

/-- Random-variable version of `cond_real_polyhedralTwoSidedPValue_le` for `X` with law
`multivariateGaussian μ S`. -/
theorem cond_real_polyhedralTwoSidedPValue_le_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    [Countable m] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {ν : ℝ}
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hX : HasLaw X (multivariateGaussian μ S) P)
    (A : Matrix m ι ℝ) (b : m → ℝ) {η : EuclideanSpace ℝ ι} (hη : η ≠ 0)
    (hν : ⟪η, μ⟫_ℝ = ν)
    (hpos : 0 < P {ω : Ω | ∀ i : m, (A *ᵥ (X ω).ofLp) i ≤ b i}) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (P[|{ω : Ω | ∀ i : m, (A *ᵥ (X ω).ofLp) i ≤ b i}]).real
        {ω | polyhedralTwoSidedPValue ν S A b η (X ω) ≤ t} = t := by
  intro t ht
  have hlaw := polyhedralTwoSidedPValue_hasLaw_uniformMeasure_of_hasLaw hS hX A b hη hν hpos
  rw [hlaw.measureReal_eq (p := fun y ↦ y ≤ t) measurableSet_Iic, Set.Iic_def]
  exact uniformMeasure_real_Iic_of_mem_Icc ht

end ConditionalSelection

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Examples

private lemma fin_two_halfspace_pos :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μ : EuclideanSpace ℝ (Fin 2) := 0
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -1 else 0
    let b : Fin 1 → ℝ := fun _ ↦ 0
    0 < (multivariateGaussian μ S)
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 1, (A *ᵥ x.ofLp) i ≤ b i} := by
  intro S μ A b
  have hS : S.PosDef := Matrix.PosDef.one
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : e₀ ≠ 0 := by
    intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e₀] at h0
  have hmap := map_inner_multivariateGaussian μ e₀ hS.posSemidef
  have hv₀ : (⟪e₀, S.toEuclideanLin e₀⟫_ℝ).toNNReal ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (inner_self_toEuclideanLin_pos hS he₀))
  have hE_eq : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 1, (A *ᵥ x.ofLp) i ≤ b i} =
      (fun x ↦ ⟪e₀, x⟫_ℝ) ⁻¹' Set.Ici (0 : ℝ) := by
    ext x; simp [A, b, e₀, Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  rw [hE_eq, ← Measure.map_apply (by fun_prop) measurableSet_Ici, hmap]
  refine (gaussianReal_preimage_Ioo_pos ⟪e₀, μ⟫_ℝ hv₀ EReal.zero_lt_top).trans_le
    (measure_mono fun t ht ↦ ?_)
  simp only [Set.mem_preimage, Set.mem_Ioo] at ht
  exact Set.mem_Ici.mpr (EReal.coe_pos.mp ht.1).le

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with identity covariance, contrast
`η = (1, 1)`, and the positive-probability halfspace `{x | -x₀ ≤ 0}`. -/
theorem polyhedralSelection_fin_two_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μ : EuclideanSpace ℝ (Fin 2) := 0
    let η : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -1 else 0
    let b : Fin 1 → ℝ := fun _ ↦ 0
    let E : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 1, (A *ᵥ x.ofLp) i ≤ b i}
    0 < (multivariateGaussian μ S) E ∧
      HasLaw (polyhedralPivotStat 0 S A b η) (uniformMeasure 0 1)
        ((multivariateGaussian μ S)[|E]) ∧
      HasLaw (polyhedralTwoSidedPValue 0 S A b η) (uniformMeasure 0 1)
        ((multivariateGaussian μ S)[|E]) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((multivariateGaussian μ S)[|E]).real
          {x | polyhedralTwoSidedPValue 0 S A b η x ≤ t} = t := by
  intro S μ η A b E
  have hS : S.PosDef := Matrix.PosDef.one
  have hη : η ≠ 0 := by
    intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [η] at h0
  have hν : ⟪η, μ⟫_ℝ = 0 := by simp [μ]
  have hpos : 0 < (multivariateGaussian μ S) E := fin_two_halfspace_pos
  exact ⟨hpos,
    polyhedralPivotStat_hasLaw_uniformMeasure μ hS A b hη hν hpos,
    polyhedralTwoSidedPValue_hasLaw_uniformMeasure μ hS A b hη hν hpos,
    cond_real_polyhedralTwoSidedPValue_le μ hS A b hη hν Filter.EventuallyEqSet.rfl hpos⟩

/-- Sharpness witness for `η ≠ 0`: at `η = 0`, `polyhedralPivotStat` is identically `1` and
`polyhedralTwoSidedPValue` is identically `0`, so neither has law `uniformMeasure 0 1` even on a
halfspace of positive Gaussian measure. -/
theorem polyhedralSelection_eta_zero_sharpness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μ : EuclideanSpace ℝ (Fin 2) := 0
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -1 else 0
    let b : Fin 1 → ℝ := fun _ ↦ 0
    let E : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 1, (A *ᵥ x.ofLp) i ≤ b i}
    0 < (multivariateGaussian μ S) E ∧
      ¬ HasLaw (polyhedralPivotStat 0 S A b 0) (uniformMeasure 0 1)
        ((multivariateGaussian μ S)[|E]) ∧
      ¬ HasLaw (polyhedralTwoSidedPValue 0 S A b 0) (uniformMeasure 0 1)
        ((multivariateGaussian μ S)[|E]) := by
  intro S μ A b E
  have hpos : 0 < (multivariateGaussian μ S) E := fin_two_halfspace_pos
  have : IsProbabilityMeasure ((multivariateGaussian μ S)[|E]) :=
    cond_isProbabilityMeasure hpos.ne'
  have hpivot : ∀ x, polyhedralPivotStat 0 S A b 0 x = 1 := by
    intro x
    have hscore : polyhedralScoreCoef S (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
      simp [polyhedralScoreCoef_def]
    have hlo : polyhedralLowerBound A b 0 (polyhedralResidual S 0 x) = ⊥ := by
      rw [polyhedralLowerBound_def]
      refine iSup_eq_bot.mpr fun i ↦ iSup_eq_bot.mpr fun hi ↦ by simp at hi
    have hhi : polyhedralUpperBound A b 0 (polyhedralResidual S 0 x) = ⊤ := by
      rw [polyhedralUpperBound_def]
      refine iInf_eq_top.mpr fun i ↦ iInf_eq_top.mpr fun hi ↦ by simp at hi
    have huniv : Real.toEReal ⁻¹' Set.Icc (⊥ : EReal) ⊤ = Set.univ := by ext r; simp
    rw [polyhedralPivotStat_apply, hscore, hlo, hhi, huniv, inner_zero_left,
      Real.toNNReal_zero, truncatedNormalMeasure_univ, gaussianReal_zero_var, cdf_eq_real,
      measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    simp
  have hpval : ∀ x, polyhedralTwoSidedPValue 0 S A b 0 x = 0 := fun x ↦ by
    rw [polyhedralTwoSidedPValue_apply, hpivot x]; simp
  refine ⟨hpos, ?_, ?_⟩
  · intro hlaw
    have h1 := hlaw.measureReal_eq (p := fun y : ℝ ↦ y ≤ 1 / 2) measurableSet_Iic
    have hzero : ((multivariateGaussian μ S)[|E]).real
        {x | polyhedralPivotStat 0 S A b 0 x ≤ 1 / 2} = 0 := by
      simp only [hpivot]; norm_num
    rw [hzero, Set.Iic_def, ← cdf_eq_real, cdf_uniformMeasure zero_lt_one] at h1
    norm_num at h1
  · intro hlaw
    have h0 := hlaw.measureReal_eq (p := fun y : ℝ ↦ y ≤ 0) measurableSet_Iic
    have hone : ((multivariateGaussian μ S)[|E]).real
        {x | polyhedralTwoSidedPValue 0 S A b 0 x ≤ 0} = 1 := by
      simp only [hpval, le_refl, Set.ofPred_true, probReal_univ]
    rw [hone, Set.Iic_def, ← cdf_eq_real, cdf_uniformMeasure zero_lt_one] at h0
    norm_num at h0

/-- Sharpness witness for positive selection mass: on the degenerate slab `{x | x₀ ≤ 0 ∧ -x₀ ≤ 0}`,
`V⁻(Z(x)) = V⁺(Z(x))` everywhere and `(multivariateGaussian μ S) E = 0`, so the conditional
measure vanishes and cannot carry a uniform law. -/
theorem polyhedralSelection_degenerate_slab_sharpness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let μ : EuclideanSpace ℝ (Fin 2) := 0
    let η : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else -1) else 0
    let b : Fin 2 → ℝ := fun _ ↦ 0
    let E : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, (A *ᵥ x.ofLp) i ≤ b i}
    (multivariateGaussian μ S) E = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        polyhedralLowerBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) =
          polyhedralUpperBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x)) ∧
      ¬ HasLaw (polyhedralPivotStat 0 S A b η) (uniformMeasure 0 1)
        ((multivariateGaussian μ S)[|E]) := by
  intro S μ η A b E
  have hS : S.PosDef := Matrix.PosDef.one
  have hη : η ≠ 0 := by
    intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [η] at h0
  have hinner_x : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪η, x⟫_ℝ = x.ofLp 0 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [η, dotProduct, Fin.sum_univ_two]
  have hAx0 : ∀ y : Fin 2 → ℝ, (A *ᵥ y) 0 = y 0 := fun y ↦ by
    simp [A, Matrix.mulVec, dotProduct]
  have hAx1 : ∀ y : Fin 2 → ℝ, (A *ᵥ y) 1 = -y 0 := fun y ↦ by
    simp [A, Matrix.mulVec, dotProduct]
  have hE_eq : E = (fun x ↦ ⟪η, x⟫_ℝ) ⁻¹' {(0 : ℝ)} := by
    ext x
    simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Fin.forall_fin_two,
      hAx0, hAx1, hinner_x, b]
    exact ⟨fun ⟨h0, h1⟩ ↦ by linarith, fun hx ↦ ⟨hx.le, by linarith⟩⟩
  have hmap := map_inner_multivariateGaussian μ η hS.posSemidef
  have hvpos : (⟪η, S.toEuclideanLin η⟫_ℝ).toNNReal ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (inner_self_toEuclideanLin_pos hS hη))
  have hE0 : (multivariateGaussian μ S) E = 0 := by
    rw [hE_eq, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _), hmap]
    have := nullSingletonClass_gaussianReal (μ := ⟪η, μ⟫_ℝ) hvpos
    exact measure_singleton 0
  have hbounds : ∀ x,
      polyhedralLowerBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) =
        polyhedralUpperBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) := by
    intro x
    have hlin_η : S.toEuclideanLin η = η := by simp [S]
    have hinner_self : ⟪η, S.toEuclideanLin η⟫_ℝ = 1 := by rw [hlin_η, hinner_x η]; rfl
    have hscore : polyhedralScoreCoef S η = η := by
      rw [polyhedralScoreCoef_def, hinner_self, inv_one, one_smul, hlin_η]
    have hres0 : (polyhedralResidual S η x).ofLp 0 = 0 := by
      rw [polyhedralResidual_apply, hscore, hinner_x x]
      change x.ofLp 0 - x.ofLp 0 * 1 = 0; ring
    have hAη0 : (A *ᵥ η.ofLp) 0 = 1 := hAx0 η.ofLp
    have hAη1 : (A *ᵥ η.ofLp) 1 = -1 := hAx1 η.ofLp
    have hAz : ∀ i : Fin 2, (A *ᵥ (polyhedralResidual S η x).ofLp) i = 0 := fun i ↦ by
      fin_cases i
      · exact (hAx0 _).trans hres0
      · exact (hAx1 _).trans (by rw [hres0, neg_zero])
    have hlo : polyhedralLowerBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) =
        (0 : EReal) := by
      rw [polyhedralLowerBound_def, hscore]
      refine le_antisymm (iSup₂_le fun i hi ↦ ?_) ?_
      · fin_cases i <;> dsimp at hi ⊢
        · exfalso; rw [hAη0] at hi; linarith
        · rw [hAz 1, hAη1]; simp [b]
      · refine le_iSup₂_of_le (1 : Fin 2) (by rw [hAη1]; norm_num) ?_
        rw [hAz 1, hAη1]; simp [b]
    have hhi : polyhedralUpperBound A b (polyhedralScoreCoef S η) (polyhedralResidual S η x) =
        (0 : EReal) := by
      rw [polyhedralUpperBound_def, hscore]
      refine le_antisymm ?_ (le_iInf₂ fun i hi ↦ ?_)
      · refine iInf₂_le_of_le (0 : Fin 2) (by rw [hAη0]; norm_num) ?_
        rw [hAz 0, hAη0]; simp [b]
      · fin_cases i <;> dsimp at hi ⊢
        · rw [hAz 0, hAη0]; simp [b]
        · exfalso; rw [hAη1] at hi; linarith
    rw [hlo, hhi]
  refine ⟨hE0, hbounds, fun hlaw ↦ ?_⟩
  have hcond0 : (multivariateGaussian μ S)[|E] = 0 := cond_eq_zero_of_meas_eq_zero hE0
  have huniv := congrArg (fun ρ : Measure ℝ ↦ ρ Set.univ) hlaw.map_eq
  rw [hcond0, Measure.map_zero, FunLike.coe_zero, Pi.zero_apply,
    measure_univ (μ := uniformMeasure 0 1)] at huniv
  exact zero_ne_one huniv

end Examples

end ProbabilityTheory

end
