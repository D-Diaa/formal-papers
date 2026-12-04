module

public import PaperLib.Statistics.Bayesian.MeanSquareError
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Projective Sign-Invariant Risk, Conditional-Expectation Degeneracy, and Separation

This module develops pointwise sign-invariant quadratic loss on seminormed and inner-product spaces,
pullback fiber constancy and antipodal symmetry degeneracy of conditional expectation on real
Hilbert spaces, and per-coordinate projective sign-invariant mean-square error (`pmse`) and
projective minimum mean-square error (`pmmse` and `pmmseGiven`) on `EuclideanSpace ℝ (Fin d)`:

1. **Pointwise sign-invariant quadratic loss (`ProbabilityTheory.projectiveSignLoss`)**: symmetry,
   sign invariance, scalar quadratic homogeneity, normed-group zero characterization (`x = y ∨
   x = -y`), inner-product polarization `‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * |⟪x, y⟫_ℝ|`, the factor-`1 / 2`
   quasi-triangle inequality on general seminormed additive groups, joint continuity, preservation
   of measurability, $L^1$ integrability for $L^2$ pairs, and almost-everywhere vanishing.
2. **Pullback fiber constancy and antipodal conditional-expectation degeneracy**: constancy along
   observation fibers for `MeasurableSpace.comap Y mF` (both on $T_1$ Borel spaces and for strongly
   measurable maps into $T_2$ spaces), and almost-everywhere vanishing `μ[X | σ(Y)] =ᵐ[μ] 0` (hence
   `bayesOverlapGiven μ X Y = 0` and `mmseGiven μ X Y = euclideanSecondMoment μ X`) under
   measure-preserving sign-reversing symmetries preserving $Y$.
3. **Projective risk and projective MMSE (`ProbabilityTheory.pmse`, `ProbabilityTheory.pmmse`,
   `ProbabilityTheory.pmmseGiven`)**: variational admissibility, nonnegativity, comparison
   `pmmse m μ X ≤ mmse m μ X`, orthogonal/linear-isometry invariance, $\sigma$-algebra
   antitonicity, and deterministic data-processing inequalities (including coordinatewise modulus).
4. **Coupling lower bound, sign-definite collapse, and symmetric Gaussian separation**:
   observation-preserving coupling lower bound `(1 / 4) * pmse μ₁ (X ∘ p) (X ∘ p ∘ σ) ≤
   pmmseGiven μ X Y`, equality `pmmse m μ X = mmse m μ X` for coordinatewise sign-definite signals,
   zero projective MMSE from magnitude observations on `EuclideanSpace ℝ (Fin 1)`, and strict
   separation `0 = pmmseGiven (gaussianReal 0 v) X Y < mmseGiven (gaussianReal 0 v) X Y = v` for
   `0 < v`.

## Main declarations

- `ProbabilityTheory.projectiveSignLoss`,
  `ProbabilityTheory.projectiveSignLoss_eq_sub_two_abs_inner`,
  `ProbabilityTheory.half_mul_projectiveSignLoss_le_add`,
  `ProbabilityTheory.integrable_projectiveSignLoss`,
  `ProbabilityTheory.integral_projectiveSignLoss_eq_zero_iff`: pointwise sign-invariant quadratic
  loss, inner-product polarization, quasi-triangle inequality, $L^2$ integrability, and integral
  vanishing characterization.
- `ProbabilityTheory.eq_of_measurable_comap`,
  `ProbabilityTheory.eq_of_stronglyMeasurable_comap`,
  `ProbabilityTheory.condExp_comap_ae_eq_zero_of_antipodal`,
  `ProbabilityTheory.bayesOverlapGiven_eq_zero_of_antipodal`,
  `ProbabilityTheory.mmseGiven_eq_euclideanSecondMoment_of_antipodal`: pullback fiber constancy and
  antipodal conditional-expectation degeneracy.
- `ProbabilityTheory.pmse`, `ProbabilityTheory.pmmse`, `ProbabilityTheory.pmmseGiven`,
  `ProbabilityTheory.pmmse_le_mmse`, `ProbabilityTheory.pmmse_anti_measurableSpace`,
  `ProbabilityTheory.pmmseGiven_le_comp`, `ProbabilityTheory.pmmseGiven_eq_comp_measurableEquiv`,
  `ProbabilityTheory.pmmseGiven_le_abs`: projective risk and projective MMSE variational calculus
  and data processing.
- `ProbabilityTheory.quarter_mul_pmse_comp_le_pmmseGiven`,
  `ProbabilityTheory.quarter_mul_pmse_self_coupling_le_pmmseGiven`,
  `ProbabilityTheory.pmmse_eq_mmse_of_ae_nonneg_or_nonpos`,
  `ProbabilityTheory.pmmseGiven_abs_fin_one_eq_zero`,
  `ProbabilityTheory.mmseGiven_gaussianReal_abs_eq`,
  `ProbabilityTheory.pmmseGiven_lt_mmseGiven_gaussianReal_abs`: coupling lower bounds, sign-definite
  collapse, and strict Gaussian magnitude separation.
-/

@[expose] public section

open MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

private lemma integral_comp_measurePreserving {α β G : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {μ : Measure[mα] α} {ν : Measure[mβ] β}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → G} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

/-! ### Pointwise geometry and integrability of sign-invariant quadratic loss -/

section PointwiseProjectiveSignLoss

variable {E : Type*}

section Seminormed

variable [SeminormedAddCommGroup E]

/-- Pointwise sign-invariant quadratic loss
$\ell_{\mathrm{proj}}(x, y) = \min(\|x - y\|^2, \|x + y\|^2)$ on a seminormed additive commutative
group $E$. -/
noncomputable def projectiveSignLoss (x y : E) : ℝ :=
  min (‖x - y‖ ^ 2) (‖x + y‖ ^ 2)

/-- Unfolding equation for `ProbabilityTheory.projectiveSignLoss`. -/
@[grind =] lemma projectiveSignLoss_def (x y : E) :
    projectiveSignLoss x y = min (‖x - y‖ ^ 2) (‖x + y‖ ^ 2) := rfl

/-- Pointwise sign-invariant quadratic loss is nonnegative. -/
theorem projectiveSignLoss_nonneg (x y : E) : 0 ≤ projectiveSignLoss x y :=
  le_min (sq_nonneg _) (sq_nonneg _)

/-- Pointwise sign-invariant quadratic loss is symmetric in its two arguments. -/
theorem projectiveSignLoss_comm (x y : E) :
    projectiveSignLoss x y = projectiveSignLoss y x := by
  rw [projectiveSignLoss_def, projectiveSignLoss_def, norm_sub_rev, add_comm]

/-- Pointwise sign-invariant quadratic loss never exceeds $\|x - y\|^2$. -/
theorem projectiveSignLoss_le_sub (x y : E) :
    projectiveSignLoss x y ≤ ‖x - y‖ ^ 2 := min_le_left _ _

/-- Pointwise sign-invariant quadratic loss never exceeds $\|x + y\|^2$. -/
theorem projectiveSignLoss_le_add (x y : E) :
    projectiveSignLoss x y ≤ ‖x + y‖ ^ 2 := min_le_right _ _

/-- Left negation invariance of `ProbabilityTheory.projectiveSignLoss`. -/
@[simp, grind =] lemma projectiveSignLoss_neg_left (x y : E) :
    projectiveSignLoss (-x) y = projectiveSignLoss x y := by
  rw [projectiveSignLoss_def, projectiveSignLoss_def,
    show -x - y = -(x + y) by abel, show -x + y = -(x - y) by abel, norm_neg, norm_neg, min_comm]

/-- Right negation invariance of `ProbabilityTheory.projectiveSignLoss`. -/
@[simp, grind =] lemma projectiveSignLoss_neg_right (x y : E) :
    projectiveSignLoss x (-y) = projectiveSignLoss x y := by
  rw [projectiveSignLoss_comm, projectiveSignLoss_neg_left, projectiveSignLoss_comm]

/-- Evaluation of `ProbabilityTheory.projectiveSignLoss` with zero on the left. -/
@[simp, grind =] lemma projectiveSignLoss_zero_left (y : E) :
    projectiveSignLoss 0 y = ‖y‖ ^ 2 := by simp [projectiveSignLoss_def]

/-- Evaluation of `ProbabilityTheory.projectiveSignLoss` with zero on the right. -/
@[simp, grind =] lemma projectiveSignLoss_zero_right (x : E) :
    projectiveSignLoss x 0 = ‖x‖ ^ 2 := by simp [projectiveSignLoss_def]

/-- Pointwise sign-invariant quadratic loss vanishes on identical inputs. -/
@[simp, grind =] lemma projectiveSignLoss_self (x : E) :
    projectiveSignLoss x x = 0 := by simp [projectiveSignLoss_def]

/-- Pointwise sign-invariant quadratic loss vanishes at antipodal pairs $(x, -x)$. -/
@[grind =] lemma projectiveSignLoss_self_neg (x : E) :
    projectiveSignLoss x (-x) = 0 := by simp

/-- Quasi-triangle inequality with factor $1 / 2$ for pointwise sign-invariant quadratic loss on any
seminormed additive commutative group:
$\frac{1}{2} \ell_{\mathrm{proj}}(x_1, x_2) \le
\ell_{\mathrm{proj}}(w, x_1) + \ell_{\mathrm{proj}}(w, x_2)$. -/
theorem half_mul_projectiveSignLoss_le_add (w x₁ x₂ : E) :
    (1 / 2 : ℝ) * projectiveSignLoss x₁ x₂ ≤
      projectiveSignLoss w x₁ + projectiveSignLoss w x₂ := by
  have hquad (u v : E) : ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have hsq : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  rcases min_cases (‖w - x₁‖ ^ 2) (‖w + x₁‖ ^ 2) with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;>
    rcases min_cases (‖w - x₂‖ ^ 2) (‖w + x₂‖ ^ 2) with ⟨h₂, _⟩ | ⟨h₂, _⟩
  · rw [projectiveSignLoss_def w x₁, projectiveSignLoss_def w x₂, h₁, h₂]
    have hle := projectiveSignLoss_le_sub x₁ x₂
    rw [show x₁ - x₂ = (w - x₂) - (w - x₁) by abel] at hle
    linarith [hquad (w - x₂) (w - x₁)]
  · rw [projectiveSignLoss_def w x₁, projectiveSignLoss_def w x₂, h₁, h₂]
    have hle := projectiveSignLoss_le_add x₁ x₂
    rw [show x₁ + x₂ = (w + x₂) - (w - x₁) by abel] at hle
    linarith [hquad (w + x₂) (w - x₁)]
  · rw [projectiveSignLoss_def w x₁, projectiveSignLoss_def w x₂, h₁, h₂]
    have hle := projectiveSignLoss_le_add x₁ x₂
    rw [show x₁ + x₂ = (w + x₁) - (w - x₂) by abel] at hle
    linarith [hquad (w + x₁) (w - x₂)]
  · rw [projectiveSignLoss_def w x₁, projectiveSignLoss_def w x₂, h₁, h₂]
    have hle := projectiveSignLoss_le_sub x₁ x₂
    rw [show x₁ - x₂ = (w + x₁) - (w + x₂) by abel] at hle
    linarith [hquad (w + x₁) (w + x₂)]

/-- Joint continuity of `projectiveSignLoss` on $E \times E$. -/
@[fun_prop] theorem continuous_projectiveSignLoss :
    Continuous (fun p : E × E ↦ projectiveSignLoss p.1 p.2) := by
  simp only [projectiveSignLoss_def]; fun_prop

/-- Strong measurability is preserved by `projectiveSignLoss`. -/
theorem _root_.MeasureTheory.StronglyMeasurable.projectiveSignLoss {Ω : Type*}
    {m : MeasurableSpace Ω} {X Z : Ω → E}
    (hX : StronglyMeasurable[m] X) (hZ : StronglyMeasurable[m] Z) :
    StronglyMeasurable[m] (fun ω ↦ ProbabilityTheory.projectiveSignLoss (X ω) (Z ω)) :=
  continuous_projectiveSignLoss.comp_stronglyMeasurable (hX.prodMk hZ)

/-- Borel measurability is preserved by `projectiveSignLoss` on second-countable spaces with open
sets measurable. -/
theorem _root_.Measurable.projectiveSignLoss {Ω : Type*} {m : MeasurableSpace Ω}
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X Z : Ω → E} (hX : Measurable[m] X) (hZ : Measurable[m] Z) :
    Measurable[m] (fun ω ↦ ProbabilityTheory.projectiveSignLoss (X ω) (Z ω)) :=
  let _ : MeasurableSpace Ω := m
  continuous_projectiveSignLoss.measurable.comp (hX.prodMk hZ)

/-- Almost-everywhere strong measurability is preserved by `projectiveSignLoss`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.projectiveSignLoss {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {X Z : Ω → E}
    (hX : AEStronglyMeasurable[m] X μ) (hZ : AEStronglyMeasurable[m] Z μ) :
    AEStronglyMeasurable[m] (fun ω ↦ ProbabilityTheory.projectiveSignLoss (X ω) (Z ω)) μ :=
  continuous_projectiveSignLoss.comp_aestronglyMeasurable (hX.prodMk hZ)

end Seminormed

section SeminormedSpace

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quadratic scalar homogeneity of `projectiveSignLoss` on a real seminormed space:
$\ell_{\mathrm{proj}}(c x, c y) = c^2 \ell_{\mathrm{proj}}(x, y)$. -/
theorem projectiveSignLoss_smul (c : ℝ) (x y : E) :
    projectiveSignLoss (c • x) (c • y) = c ^ 2 * projectiveSignLoss x y := by
  rw [projectiveSignLoss_def, projectiveSignLoss_def, ← smul_sub, ← smul_add,
    norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    ← mul_min_of_nonneg _ _ (sq_nonneg c)]

/-- Invariance of `projectiveSignLoss` under any real linear isometry
$U : E \toₗᵢ[\mathbb{R}] F$. -/
theorem projectiveSignLoss_linearIsometry {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (U : E →ₗᵢ[ℝ] F) (x y : E) :
    projectiveSignLoss (U x) (U y) = projectiveSignLoss x y := by
  rw [projectiveSignLoss_def, projectiveSignLoss_def, ← map_sub, ← map_add, U.norm_map, U.norm_map]

end SeminormedSpace

section NormedGroup

variable [NormedAddCommGroup E]

/-- On a normed additive commutative group, $\ell_{\mathrm{proj}}(x, y) = 0$ if and only if
$x = y$ or $x = -y$. -/
@[simp, grind =] theorem projectiveSignLoss_eq_zero_iff {x y : E} :
    projectiveSignLoss x y = 0 ↔ x = y ∨ x = -y := by
  rw [projectiveSignLoss_def, min_eq_iff, sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero,
    norm_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  refine ⟨?_, ?_⟩
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, by simp⟩
    · exact Or.inr ⟨by abel, by simp⟩

/-- For $X, Z \in L^2(\Omega, \mu; E)$ taking values in a normed additive commutative group,
$\omega \mapsto \ell_{\mathrm{proj}}(X(\omega), Z(\omega))$ is $\mu$-integrable. -/
theorem integrable_projectiveSignLoss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Z : Ω → E} (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) :
    Integrable (fun ω ↦ projectiveSignLoss (X ω) (Z ω)) μ := by
  refine ((hX.sub hZ).integrable_norm_pow two_ne_zero).mono'
    (hX.aestronglyMeasurable.projectiveSignLoss hZ.aestronglyMeasurable)
    (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (projectiveSignLoss_nonneg (X ω) (Z ω))]
  exact projectiveSignLoss_le_sub (X ω) (Z ω)

/-- For $X, Z \in L^2(\Omega, \mu; E)$ taking values in a normed additive commutative group,
$\int \ell_{\mathrm{proj}}(X(\omega), Z(\omega))\,\mathrm{d}\mu(\omega) = 0$ if and only if
$X(\omega) = Z(\omega)$ or $X(\omega) = -Z(\omega)$ for $\mu$-almost every $\omega$. -/
theorem integral_projectiveSignLoss_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Z : Ω → E} (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) :
    ∫ ω, projectiveSignLoss (X ω) (Z ω) ∂μ = 0 ↔ ∀ᵐ ω ∂μ, X ω = Z ω ∨ X ω = -Z ω := by
  rw [integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all μ fun ω ↦ projectiveSignLoss_nonneg (X ω) (Z ω))
    (integrable_projectiveSignLoss hX hZ)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with ω hω using projectiveSignLoss_eq_zero_iff.mp hω
  · filter_upwards [h] with ω hω using projectiveSignLoss_eq_zero_iff.mpr hω

end NormedGroup

section InnerProduct

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product polarization of sign-invariant quadratic loss on a real inner-product space:
$\min(\|x - y\|^2, \|x + y\|^2) = \|x\|^2 + \|y\|^2 - 2 |\langle x, y \rangle_{\mathbb{R}}|$. -/
theorem projectiveSignLoss_eq_sub_two_abs_inner (x y : E) :
    projectiveSignLoss x y = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * |inner ℝ x y| := by
  rw [projectiveSignLoss_def, norm_sub_sq_real, norm_add_sq_real]
  rcases le_total 0 (inner ℝ x y) with h | h
  · rw [abs_of_nonneg h, min_eq_left (by linarith)]; ring
  · rw [abs_of_nonpos h, min_eq_right (by linarith)]; ring

/-- Upper bound $\ell_{\mathrm{proj}}(x, y) \le \|x\|^2 + \|y\|^2$ on a real inner-product space. -/
theorem projectiveSignLoss_le_add_norm_sq (x y : E) :
    projectiveSignLoss x y ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [projectiveSignLoss_eq_sub_two_abs_inner]; linarith [abs_nonneg (inner ℝ x y)]

end InnerProduct

end PointwiseProjectiveSignLoss

/-! ### Pullback fiber constancy and antipodal conditional-expectation degeneracy -/

section PullbackFiberAndAntipodal

/-- Pullback fiber constancy on a $T_1$ Borel space: if $Z : \Omega \to E$ is measurable with
respect to `MeasurableSpace.comap Y mF`, then $Y(\omega_1) = Y(\omega_2)$ implies
$Z(\omega_1) = Z(\omega_2)$. -/
theorem eq_of_measurable_comap {Ω F E : Type*} [mF : MeasurableSpace F]
    [TopologicalSpace E] [T1Space E] [MeasurableSpace E] [BorelSpace E]
    {Y : Ω → F} {Z : Ω → E} (hZ : Measurable[mF.comap Y] Z)
    {ω₁ ω₂ : Ω} (hY : Y ω₁ = Y ω₂) : Z ω₁ = Z ω₂ := by
  obtain ⟨B, -, hB⟩ := hZ (isClosed_singleton (x := Z ω₂)).measurableSet
  have h₂ : ω₂ ∈ Z ⁻¹' {Z ω₂} := rfl
  rw [← hB] at h₂
  have h₁ : ω₁ ∈ Y ⁻¹' B := by simpa [Set.mem_preimage, hY] using h₂
  rw [hB] at h₁
  exact Set.mem_singleton_iff.mp h₁

/-- Pullback fiber constancy for strongly measurable maps into a Hausdorff space: if
$Z : \Omega \to E$ is `StronglyMeasurable` with respect to `MeasurableSpace.comap Y mF`, then
$Y(\omega_1) = Y(\omega_2)$ implies $Z(\omega_1) = Z(\omega_2)$. -/
theorem eq_of_stronglyMeasurable_comap {Ω F E : Type*} [mF : MeasurableSpace F]
    [TopologicalSpace E] [T2Space E] {Y : Ω → F} {Z : Ω → E}
    (hZ : StronglyMeasurable[mF.comap Y] Z) {ω₁ ω₂ : Ω} (hY : Y ω₁ = Y ω₂) :
    Z ω₁ = Z ω₂ := by
  let _ : MeasurableSpace Ω := mF.comap Y
  have happ (n : ℕ) : hZ.approx n ω₁ = hZ.approx n ω₂ := by
    obtain ⟨B, -, hB⟩ := (hZ.approx n).measurableSet_fiber (hZ.approx n ω₂)
    have h₂ : ω₂ ∈ (hZ.approx n) ⁻¹' {hZ.approx n ω₂} := rfl
    rw [← hB] at h₂
    have h₁ : ω₁ ∈ Y ⁻¹' B := by simpa [Set.mem_preimage, hY] using h₂
    rw [hB] at h₁
    exact Set.mem_singleton_iff.mp h₁
  exact tendsto_nhds_unique (hZ.tendsto_approx ω₁)
    (by simpa only [happ] using hZ.tendsto_approx ω₂)

/-- Antipodal conditional-expectation degeneracy on a real Hilbert space: on a finite measure space,
if $X \in L^2(\mu; E)$, $Y : \Omega \to F$ is measurable, and $\tau : \Omega \to \Omega$ is
$\mu$-measure-preserving with $X \circ \tau =^{\mathrm{a.e.}}_\mu -X$ and
$Y(\tau(\omega)) = Y(\omega)$ for all $\omega$, then $\mu[X \mid \sigma(Y)] = 0$ $\mu$-almost
everywhere. -/
theorem condExp_comap_ae_eq_zero_of_antipodal {Ω F E : Type*} {m₀ : MeasurableSpace Ω}
    [mF : MeasurableSpace F] {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Ω → E} (hX : MemLp X 2 μ) {Y : Ω → F} (hY : Measurable Y)
    {τ : Ω → Ω} (hτ : MeasurePreserving τ μ μ)
    (hXτ : (X ∘ τ) =ᵐ[μ] -X) (hYτ : ∀ ω, Y (τ ω) = Y ω) :
    μ[X | mF.comap Y] =ᵐ[μ] 0 := by
  set Z : Ω → E := μ[X | mF.comap Y]
  have hZm : StronglyMeasurable[mF.comap Y] Z := stronglyMeasurable_condExp
  have hZ : MemLp Z 2 μ := hX.condExp one_le_two
  have hZτ : ∀ ω, Z (τ ω) = Z ω := fun ω ↦ eq_of_stronglyMeasurable_comap hZm (hYτ ω)
  have hint : Integrable (fun ω ↦ inner ℝ (X ω) (Z ω)) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hX.toLp X) (hZ.toLp Z)).congr ?_
    filter_upwards [hX.coeFn_toLp, hZ.coeFn_toLp] with ω h₁ h₂
    rw [h₁, h₂]
  have hcomp : ∫ ω, inner ℝ (X (τ ω)) (Z (τ ω)) ∂μ = ∫ ω, inner ℝ (X ω) (Z ω) ∂μ :=
    integral_comp_measurePreserving hτ (g := fun ω ↦ inner ℝ (X ω) (Z ω)) hint.aestronglyMeasurable
  have hanti : (fun ω ↦ inner ℝ (X (τ ω)) (Z (τ ω))) =ᵐ[μ] fun ω ↦ -inner ℝ (X ω) (Z ω) := by
    filter_upwards [hXτ] with ω hω
    rw [Function.comp_apply] at hω
    rw [hω, Pi.neg_apply, hZτ ω, inner_neg_left]
  rw [integral_congr_ae hanti, integral_neg] at hcomp
  have hcross_zero : ∫ ω, inner ℝ (X ω) (Z ω) ∂μ = 0 := by linarith
  have hnorm_zero : ∫ ω, ‖Z ω‖ ^ 2 ∂μ = 0 := by
    rw [← integral_inner_condExp_self_eq_norm_sq hY.comap_le hX]; exact hcross_zero
  rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ fun ω ↦ sq_nonneg ‖Z ω‖)
    (hZ.integrable_norm_pow two_ne_zero)] at hnorm_zero
  filter_upwards [hnorm_zero] with ω hω using norm_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- Under a measure-preserving antipodal symmetry preserving $Y$, the per-coordinate Bayesian
overlap $q_X(Y)$ on `EuclideanSpace ℝ (Fin d)` vanishes. -/
theorem bayesOverlapGiven_eq_zero_of_antipodal {Ω F : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace F] {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) {Y : Ω → F} (hY : Measurable Y)
    {τ : Ω → Ω} (hτ : MeasurePreserving τ μ μ)
    (hXτ : (X ∘ τ) =ᵐ[μ] -X) (hYτ : ∀ ω, Y (τ ω) = Y ω) :
    bayesOverlapGiven μ X Y = 0 := by
  rw [bayesOverlapGiven_def, bayesOverlap_eq_zero_iff hX]
  exact condExp_comap_ae_eq_zero_of_antipodal hX hY hτ hXτ hYτ

/-- Under a measure-preserving antipodal symmetry preserving $Y$, the per-coordinate minimum
mean-square error $\mathrm{mmse}(X \mid Y)$ equals the prior second moment $\rho_X$. -/
theorem mmseGiven_eq_euclideanSecondMoment_of_antipodal {Ω F : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace F] {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) {Y : Ω → F} (hY : Measurable Y)
    {τ : Ω → Ω} (hτ : MeasurePreserving τ μ μ)
    (hXτ : (X ∘ τ) =ᵐ[μ] -X) (hYτ : ∀ ω, Y (τ ω) = Y ω) :
    mmseGiven μ X Y = euclideanSecondMoment μ X := by
  rw [mmseGiven_def, mmse_eq_euclideanSecondMoment_iff hY.comap_le hX]
  exact condExp_comap_ae_eq_zero_of_antipodal hX hY hτ hXτ hYτ

end PullbackFiberAndAntipodal

/-! ### Projective sign-invariant risk and projective minimum mean-square error -/

section ProjectiveRiskAndMMSE

variable {Ω : Type*} {m m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {d : ℕ}

/-- Per-coordinate projective sign-invariant mean-square error
$\mathrm{pmse}_\mu(X, Z) = \frac{1}{d} \int_\Omega
\min(\|X(\omega) - Z(\omega)\|_2^2, \|X(\omega) + Z(\omega)\|_2^2)\,\mathrm{d}\mu(\omega)$ on
`EuclideanSpace ℝ (Fin d)` (with $1 / 0 = 0$ at $d = 0$). -/
noncomputable def pmse (μ : Measure[m₀] Ω) {d : ℕ}
    (X Z : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (d : ℝ)) * ∫ ω, projectiveSignLoss (X ω) (Z ω) ∂μ

/-- Unfolding equation for `ProbabilityTheory.pmse`. -/
@[grind =] lemma pmse_def (μ : Measure[m₀] Ω) (X Z : Ω → EuclideanSpace ℝ (Fin d)) :
    pmse μ X Z = (1 / (d : ℝ)) * ∫ ω, projectiveSignLoss (X ω) (Z ω) ∂μ := rfl

/-- Per-coordinate projective risk vanishes in dimension $d = 0$. -/
@[simp, grind =] lemma pmse_zero_dim (μ : Measure[m₀] Ω)
    (X Z : Ω → EuclideanSpace ℝ (Fin 0)) : pmse μ X Z = 0 := by simp [pmse_def]

/-- Per-coordinate projective risk vanishes under the zero measure. -/
@[simp, grind =] lemma pmse_zero_measure (X Z : Ω → EuclideanSpace ℝ (Fin d)) :
    pmse (0 : Measure[m₀] Ω) X Z = 0 := by simp [pmse_def]

/-- Per-coordinate projective minimum mean-square error
$\mathrm{pmmse}_\mu(X \mid m) = \inf\{\mathrm{pmse}_\mu(X, W) : W \in L^2(\mu; \mathbb{R}^d)
\text{ is $m$-almost everywhere strongly measurable}\}$. -/
noncomputable def pmmse (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    {d : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ W : Ω → EuclideanSpace ℝ (Fin d),
    MemLp W 2 μ ∧ AEStronglyMeasurable[m] W μ ∧ r = pmse μ X W}

/-- Unfolding equation for `ProbabilityTheory.pmmse`. -/
@[grind =] lemma pmmse_def (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    pmmse m μ X = sInf {r : ℝ | ∃ W : Ω → EuclideanSpace ℝ (Fin d),
      MemLp W 2 μ ∧ AEStronglyMeasurable[m] W μ ∧ r = pmse μ X W} := rfl

/-- Per-coordinate projective minimum mean-square error
$\mathrm{pmmse}_\mu(X \mid Y) := \mathrm{pmmse}_\mu(X \mid \sigma(Y))$ given an observation map
$Y : \Omega \to F$. -/
noncomputable def pmmseGiven {F : Type*} [mF : MeasurableSpace F] (μ : Measure[m₀] Ω) {d : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) : ℝ :=
  pmmse (mF.comap Y) μ X

/-- Unfolding equation for `ProbabilityTheory.pmmseGiven`. -/
@[grind =] lemma pmmseGiven_def {F : Type*} [mF : MeasurableSpace F] (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) :
    pmmseGiven μ X Y = pmmse (mF.comap Y) μ X := rfl

/-- Unconditionally, the per-coordinate projective risk $\mathrm{pmse}_\mu(X, Z)$ is nonnegative. -/
theorem pmse_nonneg (μ : Measure[m₀] Ω) (X Z : Ω → EuclideanSpace ℝ (Fin d)) :
    0 ≤ pmse μ X Z :=
  mul_nonneg (by positivity) (integral_nonneg fun ω ↦ projectiveSignLoss_nonneg (X ω) (Z ω))

/-- Symmetry of per-coordinate projective risk:
$\mathrm{pmse}_\mu(X, Z) = \mathrm{pmse}_\mu(Z, X)$. -/
theorem pmse_comm (μ : Measure[m₀] Ω) (X Z : Ω → EuclideanSpace ℝ (Fin d)) :
    pmse μ X Z = pmse μ Z X := by simp_rw [pmse_def, projectiveSignLoss_comm]

/-- Left negation invariance of `ProbabilityTheory.pmse`. -/
@[simp, grind =] lemma pmse_neg_left (μ : Measure[m₀] Ω) (X Z : Ω → EuclideanSpace ℝ (Fin d)) :
    pmse μ (-X) Z = pmse μ X Z := by simp [pmse_def]

/-- Right negation invariance of `ProbabilityTheory.pmse`. -/
@[simp, grind =] lemma pmse_neg_right (μ : Measure[m₀] Ω) (X Z : Ω → EuclideanSpace ℝ (Fin d)) :
    pmse μ X (-Z) = pmse μ X Z := by simp [pmse_def]

/-- Simultaneous negation invariance of `ProbabilityTheory.pmse`. -/
lemma pmse_neg_neg (μ : Measure[m₀] Ω) (X Z : Ω → EuclideanSpace ℝ (Fin d)) :
    pmse μ (-X) (-Z) = pmse μ X Z := by simp

/-- Per-coordinate projective risk against the zero estimator equals the second moment of $X$. -/
@[simp, grind =] lemma pmse_zero_right (μ : Measure[m₀] Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) :
    pmse μ X 0 = euclideanSecondMoment μ X := by simp [pmse_def, euclideanSecondMoment_def]

/-- Per-coordinate projective risk of the zero signal against $Z$ equals the second moment of
$Z$. -/
@[simp, grind =] lemma pmse_zero_left (μ : Measure[m₀] Ω) (Z : Ω → EuclideanSpace ℝ (Fin d)) :
    pmse μ 0 Z = euclideanSecondMoment μ Z := by rw [pmse_comm, pmse_zero_right]

/-- Per-coordinate projective risk vanishes on identical random vectors. -/
@[simp, grind =] lemma pmse_self (μ : Measure[m₀] Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) :
    pmse μ X X = 0 := by simp [pmse_def]

/-- Per-coordinate projective risk vanishes between $X$ and $-X$. -/
@[grind =] lemma pmse_self_neg (μ : Measure[m₀] Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) :
    pmse μ X (-X) = 0 := by simp

/-- Quadratic scalar homogeneity of `pmse`:
$\mathrm{pmse}_\mu(c X, c Z) = c^2 \mathrm{pmse}_\mu(X, Z)$. -/
theorem pmse_smul (μ : Measure[m₀] Ω) (c : ℝ) (X Z : Ω → EuclideanSpace ℝ (Fin d)) :
    pmse μ (c • X) (c • Z) = c ^ 2 * pmse μ X Z := by
  simp only [pmse_def, Pi.smul_apply, projectiveSignLoss_smul, integral_const_mul]; ring

/-- Orthogonal / linear-isometry invariance of `pmse` under any
$U : \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d) \simeqₗᵢ[\mathbb{R}]
\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$. -/
theorem pmse_linearIsometryEquiv (μ : Measure[m₀] Ω)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (X Z : Ω → EuclideanSpace ℝ (Fin d)) :
    pmse μ (U ∘ X) (U ∘ Z) = pmse μ X Z := by
  rw [pmse_def, pmse_def]
  congr 1
  exact integral_congr_ae (ae_of_all μ fun ω ↦
    projectiveSignLoss_linearIsometry U.toLinearIsometry (X ω) (Z ω))

/-- Almost-everywhere congruence of `ProbabilityTheory.pmse`. -/
lemma pmse_congr_ae {X₁ X₂ Z₁ Z₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : X₁ =ᵐ[μ] X₂) (hZ : Z₁ =ᵐ[μ] Z₂) :
    pmse μ X₁ Z₁ = pmse μ X₂ Z₂ := by
  rw [pmse_def, pmse_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hX, hZ] with ω hXω hZω
  rw [hXω, hZω]

/-- For $X, Z \in L^2(\mu; \mathbb{R}^d)$, $\mathrm{pmse}_\mu(X, Z) = 0$ if and only if
$X(\omega) = Z(\omega)$ or $X(\omega) = -Z(\omega)$ for $\mu$-almost every $\omega$. -/
theorem pmse_eq_zero_iff {X Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) :
    pmse μ X Z = 0 ↔ ∀ᵐ ω ∂μ, X ω = Z ω ∨ X ω = -Z ω := by
  by_cases hd : d = 0
  · subst hd
    simp only [pmse_zero_dim, true_iff]
    exact ae_of_all μ fun _ ↦ Or.inl (Subsingleton.elim _ _)
  · have hd_ne : (1 : ℝ) / d ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hd)
    rw [pmse_def, mul_eq_zero_iff_left hd_ne, integral_projectiveSignLoss_eq_zero_iff hX hZ]

/-- The admissible risk set defining `pmmse m μ X` is nonempty, witnessed by the zero estimator
$W = 0$. -/
theorem pmmseRiskSet_nonempty (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    {r : ℝ | ∃ W : Ω → EuclideanSpace ℝ (Fin d),
      MemLp W 2 μ ∧ AEStronglyMeasurable[m] W μ ∧ r = pmse μ X W}.Nonempty :=
  ⟨pmse μ X 0, 0, MemLp.zero, aestronglyMeasurable_const, rfl⟩

/-- The admissible risk set defining `pmmse m μ X` is bounded below by $0$. -/
theorem pmmseRiskSet_bddBelow (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    BddBelow {r : ℝ | ∃ W : Ω → EuclideanSpace ℝ (Fin d),
      MemLp W 2 μ ∧ AEStronglyMeasurable[m] W μ ∧ r = pmse μ X W} := by
  refine ⟨0, ?_⟩
  rintro r ⟨W, -, -, rfl⟩
  exact pmse_nonneg μ X W

/-- Variational upper bound: for any $m$-almost everywhere strongly measurable
$W \in L^2(\mu; \mathbb{R}^d)$, $\mathrm{pmmse}_\mu(X \mid m) \le \mathrm{pmse}_\mu(X, W)$. -/
theorem pmmse_le_pmse {X W : Ω → EuclideanSpace ℝ (Fin d)}
    (hW : MemLp W 2 μ) (hWm : AEStronglyMeasurable[m] W μ) :
    pmmse m μ X ≤ pmse μ X W :=
  csInf_le (pmmseRiskSet_bddBelow m μ X) ⟨W, hW, hWm, rfl⟩

private lemma le_pmmse_iff {c : ℝ} {X : Ω → EuclideanSpace ℝ (Fin d)} :
    c ≤ pmmse m μ X ↔ ∀ W : Ω → EuclideanSpace ℝ (Fin d),
      MemLp W 2 μ → AEStronglyMeasurable[m] W μ → c ≤ pmse μ X W := by
  rw [pmmse_def, le_csInf_iff (pmmseRiskSet_bddBelow m μ X) (pmmseRiskSet_nonempty m μ X)]
  refine ⟨fun h W hW hWm ↦ h (pmse μ X W) ⟨W, hW, hWm, rfl⟩, ?_⟩
  rintro h r ⟨W, hW, hWm, rfl⟩
  exact h W hW hWm

/-- Nonnegativity of projective minimum mean-square error: $0 \le \mathrm{pmmse}_\mu(X \mid m)$. -/
theorem pmmse_nonneg (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) : 0 ≤ pmmse m μ X :=
  le_pmmse_iff.mpr fun W _ _ ↦ pmse_nonneg μ X W

/-- Prior second-moment upper bound: $\mathrm{pmmse}_\mu(X \mid m) \le \rho_X$. -/
theorem pmmse_le_euclideanSecondMoment (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    pmmse m μ X ≤ euclideanSecondMoment μ X := by
  simpa only [pmse_zero_right] using
    pmmse_le_pmse (m := m) (μ := μ) (X := X) (W := 0) MemLp.zero aestronglyMeasurable_const

/-- Projective MMSE of the zero random vector is zero. -/
@[simp, grind =] lemma pmmse_zero (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) :
    pmmse m μ (0 : Ω → EuclideanSpace ℝ (Fin d)) = 0 :=
  le_antisymm (by simpa using pmmse_le_euclideanSecondMoment m μ 0) (pmmse_nonneg m μ 0)

/-- Projective MMSE vanishes in dimension $d = 0$. -/
@[simp, grind =] lemma pmmse_zero_dim (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin 0)) : pmmse m μ X = 0 :=
  le_antisymm (by simpa using pmmse_le_euclideanSecondMoment m μ X) (pmmse_nonneg m μ X)

/-- Projective MMSE vanishes under the zero measure. -/
@[simp, grind =] lemma pmmse_zero_measure (m : MeasurableSpace Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) : pmmse m (0 : Measure[m₀] Ω) X = 0 :=
  le_antisymm (by simpa using pmmse_le_euclideanSecondMoment m 0 X) (pmmse_nonneg m 0 X)

/-- Conditional projective MMSE of the zero random vector is zero. -/
@[simp, grind =] lemma pmmseGiven_zero {F : Type*} [MeasurableSpace F] (μ : Measure[m₀] Ω)
    (Y : Ω → F) : pmmseGiven μ (0 : Ω → EuclideanSpace ℝ (Fin d)) Y = 0 := pmmse_zero _ μ

/-- Conditional projective MMSE vanishes in dimension $d = 0$. -/
@[simp, grind =] lemma pmmseGiven_zero_dim {F : Type*} [MeasurableSpace F] (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin 0)) (Y : Ω → F) : pmmseGiven μ X Y = 0 := pmmse_zero_dim _ μ X

/-- Conditional projective MMSE vanishes under the zero measure. -/
@[simp, grind =] lemma pmmseGiven_zero_measure {F : Type*} [MeasurableSpace F]
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) :
    pmmseGiven (0 : Measure[m₀] Ω) X Y = 0 := pmmse_zero_measure _ X

/-- For $X \in L^2(\mu; \mathbb{R}^d)$, projective MMSE never exceeds standard MMSE:
$\mathrm{pmmse}_\mu(X \mid m) \le \mathrm{mmse}(X \mid m)$. -/
theorem pmmse_le_mmse {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) :
    pmmse m μ X ≤ mmse m μ X := by
  have hcond : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
  refine (pmmse_le_pmse hcond stronglyMeasurable_condExp.aestronglyMeasurable).trans ?_
  rw [pmse_def, mmse_def]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (ae_of_all μ fun ω ↦ projectiveSignLoss_nonneg (X ω) (μ[X | m] ω))
    ((hX.sub hcond).integrable_norm_pow two_ne_zero)
    (ae_of_all μ fun ω ↦ projectiveSignLoss_le_sub (X ω) (μ[X | m] ω))) (by positivity)

/-- Pullback form of `pmmse_le_mmse`: for $X \in L^2(\mu; \mathbb{R}^d)$,
$\mathrm{pmmse}_\mu(X \mid Y) \le \mathrm{mmse}(X \mid Y)$. -/
theorem pmmseGiven_le_mmseGiven {F : Type*} [MeasurableSpace F]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) (Y : Ω → F) :
    pmmseGiven μ X Y ≤ mmseGiven μ X Y := pmmse_le_mmse hX

/-- Negation invariance of `ProbabilityTheory.pmmse`. -/
@[simp, grind =] theorem pmmse_neg (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) : pmmse m μ (-X) = pmmse m μ X := by
  simp_rw [pmmse_def, pmse_neg_left]

/-- Negation invariance of `ProbabilityTheory.pmmseGiven`. -/
@[simp, grind =] lemma pmmseGiven_neg {F : Type*} [MeasurableSpace F] (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) :
    pmmseGiven μ (-X) Y = pmmseGiven μ X Y := pmmse_neg _ μ X

private lemma pmmse_smul_le (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (c : ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    pmmse m μ (c • X) ≤ c ^ 2 * pmmse m μ X := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    rw [← div_le_iff₀' hc2, le_pmmse_iff]
    intro W hW hWm
    rw [div_le_iff₀' hc2, ← pmse_smul]
    exact pmmse_le_pmse (hW.const_smul c) (hWm.const_smul c)

/-- Quadratic scalar homogeneity of projective MMSE:
$\mathrm{pmmse}_\mu(c X \mid m) = c^2 \mathrm{pmmse}_\mu(X \mid m)$. -/
theorem pmmse_smul (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (c : ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    pmmse m μ (c • X) = c ^ 2 * pmmse m μ X := by
  by_cases hc : c = 0
  · subst hc; simp
  · refine le_antisymm (pmmse_smul_le m μ c X) ?_
    have hinv := pmmse_smul_le m μ c⁻¹ (c • X)
    rw [inv_smul_smul₀ hc, inv_pow] at hinv
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hmul := mul_le_mul_of_nonneg_left hinv hc2.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc2.ne', one_mul] at hmul

/-- Quadratic scalar homogeneity of `ProbabilityTheory.pmmseGiven`. -/
lemma pmmseGiven_smul {F : Type*} [MeasurableSpace F] (μ : Measure[m₀] Ω) (c : ℝ)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) :
    pmmseGiven μ (c • X) Y = c ^ 2 * pmmseGiven μ X Y := pmmse_smul _ μ c X

private lemma pmmse_linearIsometryEquiv_le (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    pmmse m μ (U ∘ X) ≤ pmmse m μ X := by
  refine le_pmmse_iff.mpr fun W hW hWm ↦ ?_
  rw [← pmse_linearIsometryEquiv μ U X W]
  exact pmmse_le_pmse (U.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hW)
    (U.continuous.comp_aestronglyMeasurable hWm)

/-- Orthogonal / linear-isometry invariance of projective MMSE under any
$U : \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d) \simeqₗᵢ[\mathbb{R}]
\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$. -/
theorem pmmse_linearIsometryEquiv (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (X : Ω → EuclideanSpace ℝ (Fin d)) :
    pmmse m μ (U ∘ X) = pmmse m μ X := by
  refine le_antisymm (pmmse_linearIsometryEquiv_le m μ U X) ?_
  have hsymm := pmmse_linearIsometryEquiv_le m μ U.symm (U ∘ X)
  have hcomp : U.symm ∘ (U ∘ X) = X := funext fun ω ↦ U.symm_apply_apply (X ω)
  rwa [hcomp] at hsymm

/-- Information antitonicity of projective MMSE: if $m_1 \le m_2$, then conditioning on the finer
$\sigma$-algebra $m_2$ yields smaller or equal projective MMSE. -/
theorem pmmse_anti_measurableSpace (hm : m₁ ≤ m₂) (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) : pmmse m₂ μ X ≤ pmmse m₁ μ X :=
  le_pmmse_iff.mpr fun _ hW hWm ↦ pmmse_le_pmse hW (hWm.mono hm)

/-- Deterministic data-processing inequality for projective MMSE: post-processing an observation
$Y : \Omega \to F$ by any measurable map $\psi : F \to G$ cannot decrease projective MMSE. -/
theorem pmmseGiven_le_comp {F G : Type*} [MeasurableSpace F] [MeasurableSpace G]
    (μ : Measure[m₀] Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F)
    {ψ : F → G} (hψ : Measurable ψ) :
    pmmseGiven μ X Y ≤ pmmseGiven μ X (ψ ∘ Y) := by
  refine pmmse_anti_measurableSpace ?_ μ X
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hψ.comap_le

/-- Invariance of `pmmseGiven` under post-processing by a measurable equivalence
$\psi : F \simeqᵐ G$. -/
theorem pmmseGiven_eq_comp_measurableEquiv {F G : Type*} [MeasurableSpace F] [MeasurableSpace G]
    (μ : Measure[m₀] Ω) (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → F) (ψ : F ≃ᵐ G) :
    pmmseGiven μ X (ψ ∘ Y) = pmmseGiven μ X Y := by
  refine le_antisymm ?_ (pmmseGiven_le_comp μ X Y ψ.measurable)
  have h := pmmseGiven_le_comp μ X (ψ ∘ Y) ψ.symm.measurable
  have hcomp : ψ.symm ∘ (ψ ∘ Y) = Y := funext fun ω ↦ ψ.symm_apply_apply (Y ω)
  rwa [hcomp] at h

/-- Coordinatewise-modulus data-processing inequality for projective MMSE: observing coordinatewise
magnitudes $|Y(\omega)_i|$ of $Y : \Omega \to \iota \to \mathbb{R}$ yields projective MMSE at least
as large as observing $Y$. -/
theorem pmmseGiven_le_abs {ι : Type*} (μ : Measure[m₀] Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ι → ℝ) :
    pmmseGiven μ X Y ≤ pmmseGiven μ X (fun ω i ↦ |Y ω i|) :=
  pmmseGiven_le_comp (ψ := fun y i ↦ |y i|) μ X Y
    (Measurable.of_eval fun i ↦ (measurable_pi_apply i).norm)

end ProjectiveRiskAndMMSE

/-! ### Coupling lower bound, sign-definite collapse, and symmetric Gaussian separation -/

section CouplingCollapseAndSeparation

/-- Observation-preserving coupling lower bound for projective MMSE: for
$X \in L^2(\mu; \mathbb{R}^d)$, if $p : \Omega_1 \to \Omega$ is measure-preserving from $\mu_1$ to
$\mu$ and $\sigma : \Omega_1 \to \Omega_1$ is $\mu_1$-measure-preserving with
$Y(p(\sigma(q))) = Y(p(q))$ for all $q \in \Omega_1$, then
$\frac{1}{4}\,\mathrm{pmse}_{\mu_1}(X \circ p, X \circ p \circ \sigma) \le
\mathrm{pmmse}_\mu(X \mid Y)$. -/
theorem quarter_mul_pmse_comp_le_pmmseGiven
    {Ω Ω₁ F : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Ω₁] [mF : MeasurableSpace F]
    {μ : Measure[m₀] Ω} {μ₁ : Measure Ω₁} {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) {Y : Ω → F}
    {p : Ω₁ → Ω} (hp : MeasurePreserving p μ₁ μ)
    {σ : Ω₁ → Ω₁} (hσ : MeasurePreserving σ μ₁ μ₁)
    (hY : ∀ q, Y (p (σ q)) = Y (p q)) :
    (1 / 4 : ℝ) * pmse μ₁ (X ∘ p) (X ∘ p ∘ σ) ≤ pmmseGiven μ X Y := by
  rw [pmmseGiven_def, le_pmmse_iff]
  intro W hW hWm
  set W₀ : Ω → EuclideanSpace ℝ (Fin d) := hWm.mk W
  have hW₀_ae : W =ᵐ[μ] W₀ := hWm.ae_eq_mk
  have hW₀_const : ∀ q, W₀ (p (σ q)) = W₀ (p q) :=
    fun q ↦ eq_of_stronglyMeasurable_comap hWm.stronglyMeasurable_mk (hY q)
  have hXp : MemLp (X ∘ p) 2 μ₁ := hX.comp_measurePreserving hp
  have hint_lhs : Integrable (fun q ↦ projectiveSignLoss (X (p q)) (X (p (σ q)))) μ₁ :=
    integrable_projectiveSignLoss hXp (hXp.comp_measurePreserving hσ)
  have hint_base : Integrable (fun ω ↦ projectiveSignLoss (X ω) (W₀ ω)) μ :=
    integrable_projectiveSignLoss hX (hW.ae_eq hW₀_ae)
  have hint₁ : Integrable (fun q ↦ projectiveSignLoss (X (p q)) (W₀ (p q))) μ₁ :=
    hp.integrable_comp_of_integrable (g := fun ω ↦ projectiveSignLoss (X ω) (W₀ ω)) hint_base
  have hint₂ : Integrable (fun q ↦ projectiveSignLoss (X (p (σ q))) (W₀ (p (σ q)))) μ₁ :=
    (hp.comp hσ).integrable_comp_of_integrable
      (g := fun ω ↦ projectiveSignLoss (X ω) (W₀ ω)) hint_base
  have hpt : ∀ q, (1 / 2 : ℝ) * projectiveSignLoss (X (p q)) (X (p (σ q))) ≤
      projectiveSignLoss (X (p q)) (W₀ (p q)) +
        projectiveSignLoss (X (p (σ q))) (W₀ (p (σ q))) := by
    intro q
    have htri := half_mul_projectiveSignLoss_le_add (W₀ (p q)) (X (p q)) (X (p (σ q)))
    rw [projectiveSignLoss_comm (W₀ (p q)) (X (p q)),
      projectiveSignLoss_comm (W₀ (p q)) (X (p (σ q)))] at htri
    simpa only [hW₀_const q] using htri
  have hint_le : ∫ q, (1 / 2 : ℝ) * projectiveSignLoss (X (p q)) (X (p (σ q))) ∂μ₁ ≤
      ∫ q, (projectiveSignLoss (X (p q)) (W₀ (p q)) +
        projectiveSignLoss (X (p (σ q))) (W₀ (p (σ q)))) ∂μ₁ :=
    integral_mono (hint_lhs.const_mul (1 / 2)) (hint₁.add hint₂) hpt
  have hcomp₁ := integral_comp_measurePreserving hp
    (g := fun ω ↦ projectiveSignLoss (X ω) (W₀ ω)) hint_base.aestronglyMeasurable
  have hcomp₂ := integral_comp_measurePreserving (hp.comp hσ)
    (g := fun ω ↦ projectiveSignLoss (X ω) (W₀ ω)) hint_base.aestronglyMeasurable
  simp only [Function.comp_apply] at hcomp₁ hcomp₂
  rw [integral_const_mul, integral_add hint₁ hint₂, hcomp₁, hcomp₂] at hint_le
  rw [pmse_congr_ae Filter.EventuallyEq.rfl hW₀_ae, pmse_def, pmse_def]
  simp only [Function.comp_apply]
  linarith [mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))]

/-- Self-coupling specialization of `quarter_mul_pmse_comp_le_pmmseGiven`: if
$\sigma : \Omega \to \Omega$ is $\mu$-measure-preserving with $Y(\sigma(\omega)) = Y(\omega)$ for
all $\omega$, then
$\frac{1}{4}\,\mathrm{pmse}_\mu(X, X \circ \sigma) \le \mathrm{pmmse}_\mu(X \mid Y)$. -/
theorem quarter_mul_pmse_self_coupling_le_pmmseGiven
    {Ω F : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace F] {μ : Measure[m₀] Ω} {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) {Y : Ω → F}
    {σ : Ω → Ω} (hσ : MeasurePreserving σ μ μ) (hY : ∀ ω, Y (σ ω) = Y ω) :
    (1 / 4 : ℝ) * pmse μ X (X ∘ σ) ≤ pmmseGiven μ X Y :=
  quarter_mul_pmse_comp_le_pmmseGiven hX (MeasurePreserving.id μ) hσ hY

private lemma norm_sub_abs_coord_le_projectiveSignLoss {d : ℕ}
    {x z : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, 0 ≤ x i) :
    ‖x - WithLp.toLp 2 (fun i ↦ |z i|)‖ ^ 2 ≤ projectiveSignLoss x z := by
  have hcoord (a : ℝ) (ha : 0 ≤ a) (b : ℝ) :
      (a - |b|) ^ 2 ≤ (a - b) ^ 2 ∧ (a - |b|) ^ 2 ≤ (a + b) ^ 2 := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]; exact ⟨le_rfl, by nlinarith⟩
    · rw [abs_of_nonpos hb]; exact ⟨by nlinarith, by ring_nf; exact le_rfl⟩
  have hsq_sum (u v : EuclideanSpace ℝ (Fin d)) :
      ‖u - v‖ ^ 2 = ∑ i : Fin d, (u i - v i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [projectiveSignLoss_def, le_min_iff, hsq_sum, hsq_sum,
    show x + z = x - -z by abel, hsq_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ (hcoord (x i) (hx i) (z i)).1,
    Finset.sum_le_sum fun i _ ↦ ?_⟩
  rw [WithLp.ofLp_neg, Pi.neg_apply, sub_neg_eq_add]
  exact (hcoord (x i) (hx i) (z i)).2

/-- Sign-definite collapse for coordinatewise nonnegative signals: on a finite measure space with
$m \le m_0$ and $X \in L^2(\mu; \mathbb{R}^d)$, if $X(\omega)_i \ge 0$ for all $i$ $\mu$-almost
everywhere, then $\mathrm{pmmse}_\mu(X \mid m) = \mathrm{mmse}(X \mid m)$. -/
theorem pmmse_eq_mmse_of_ae_nonneg {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ)
    (hX_nn : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X ω i) :
    pmmse m μ X = mmse m μ X := by
  refine le_antisymm (pmmse_le_mmse hX) (le_pmmse_iff.mpr fun W hW hWm ↦ ?_)
  let absMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun v ↦ WithLp.toLp 2 (fun i ↦ |v i|)
  have habs_cont : Continuous absMap :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      continuous_abs.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))
  have habs_norm : ∀ v : EuclideanSpace ℝ (Fin d), ‖absMap v‖ = ‖v‖ := by
    intro v
    have hsq : ‖absMap v‖ ^ 2 = ‖v‖ ^ 2 := by simp [absMap, PiLp.norm_sq_eq_of_L2]
    nlinarith [norm_nonneg (absMap v), norm_nonneg v]
  set WAbs : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ absMap (W ω)
  have hWAbs_m : AEStronglyMeasurable[m] WAbs μ := habs_cont.comp_aestronglyMeasurable hWm
  have hWAbs : MemLp WAbs 2 μ := by
    refine MemLp.of_le_mul hW (hWAbs_m.mono hm) (c := 1) (ae_of_all μ fun ω ↦ ?_)
    rw [one_mul, habs_norm]
  have hmmse_le : mmse m μ X ≤ (1 / (d : ℝ)) * ∫ ω, ‖X ω - WAbs ω‖ ^ 2 ∂μ := by
    rw [mmse_def]
    exact mul_le_mul_of_nonneg_left
      (integral_norm_sub_condExp_sq_le hm hX hWAbs_m hWAbs) (by positivity)
  refine hmmse_le.trans ?_
  rw [pmse_def]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae
    ((hX.sub hWAbs).integrable_norm_pow two_ne_zero)
    (integrable_projectiveSignLoss hX hW) ?_) (by positivity)
  filter_upwards [hX_nn] with ω hω using norm_sub_abs_coord_le_projectiveSignLoss hω

/-- Sign-definite collapse for coordinatewise nonpositive signals: on a finite measure space with
$m \le m_0$ and $X \in L^2(\mu; \mathbb{R}^d)$, if $X(\omega)_i \le 0$ for all $i$ $\mu$-almost
everywhere, then $\mathrm{pmmse}_\mu(X \mid m) = \mathrm{mmse}(X \mid m)$. -/
theorem pmmse_eq_mmse_of_ae_nonpos {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ)
    (hX_np : ∀ᵐ ω ∂μ, ∀ i, X ω i ≤ 0) :
    pmmse m μ X = mmse m μ X := by
  rw [← pmmse_neg, ← mmse_neg]
  refine pmmse_eq_mmse_of_ae_nonneg hm hX.neg ?_
  filter_upwards [hX_np] with ω hω i
  simpa using neg_nonneg.mpr (hω i)

/-- Sign-definite collapse of projective MMSE to standard MMSE whenever $X$ is coordinatewise
almost-everywhere nonnegative or coordinatewise almost-everywhere nonpositive. -/
theorem pmmse_eq_mmse_of_ae_nonneg_or_nonpos {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ)
    (hsign : (∀ᵐ ω ∂μ, ∀ i, 0 ≤ X ω i) ∨ (∀ᵐ ω ∂μ, ∀ i, X ω i ≤ 0)) :
    pmmse m μ X = mmse m μ X := by
  rcases hsign with h | h
  · exact pmmse_eq_mmse_of_ae_nonneg hm hX h
  · exact pmmse_eq_mmse_of_ae_nonpos hm hX h

/-- On `EuclideanSpace ℝ (Fin 1)`, observing the scalar magnitude $Y(\omega) = |X(\omega)_0|$
achieves zero projective minimum mean-square error whenever $X \in L^2(\mu; \mathbb{R}^1)$. -/
theorem pmmseGiven_abs_fin_one_eq_zero {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} {X : Ω → EuclideanSpace ℝ (Fin 1)} (hX : MemLp X 2 μ) :
    pmmseGiven μ X (fun ω ↦ |X ω 0|) = 0 := by
  let Y : Ω → ℝ := fun ω ↦ |X ω 0|
  let g : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  have hg_cont : Continuous g :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] (g ∘ Y) := by
    let _ : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance
    exact hg_cont.comp_stronglyMeasurable (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hgY_norm : ∀ ω, ‖(g ∘ Y) ω‖ = ‖X ω‖ := by
    intro ω
    have hsq : ‖(g ∘ Y) ω‖ ^ 2 = ‖X ω‖ ^ 2 := by simp [g, Y, PiLp.norm_sq_eq_of_L2]
    nlinarith [norm_nonneg ((g ∘ Y) ω), norm_nonneg (X ω)]
  have hgY_lp : MemLp (g ∘ Y) 2 μ := by
    have hX0 : AEStronglyMeasurable (fun ω ↦ X ω 0) μ :=
      ((continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)).comp_aestronglyMeasurable
        hX.aestronglyMeasurable
    have h_ae : AEStronglyMeasurable (g ∘ Y) μ :=
      hg_cont.comp_aestronglyMeasurable (continuous_abs.comp_aestronglyMeasurable hX0)
    refine MemLp.of_le_mul hX h_ae (c := 1) (ae_of_all μ fun ω ↦ ?_)
    rw [one_mul, hgY_norm]
  have hpmse_zero : pmse μ X (g ∘ Y) = 0 := by
    rw [pmse_eq_zero_iff hX hgY_lp]
    refine ae_of_all μ fun ω ↦ ?_
    rcases le_total 0 (X ω 0) with h0 | h0
    · left; ext i; fin_cases i; simp [g, Y, abs_of_nonneg h0]
    · right; ext i; fin_cases i; simp [g, Y, abs_of_nonpos h0]
  exact le_antisymm ((pmmse_le_pmse hgY_lp hg_meas.aestronglyMeasurable).trans_eq hpmse_zero)
    (pmmse_nonneg _ μ X)

private lemma memLp_toLp_fin_one_gaussianReal (v : ℝ≥0) :
    MemLp (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) 2 (gaussianReal 0 v) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  exact L.comp_memLp' (memLp_id_gaussianReal 2)

/-- Under $\mathcal{N}(0, v)$ ($v \ge 0$), the 1-dimensional Gaussian vector
$X(x) = (x) \in \mathbb{R}^1$ and magnitude observation $Y(x) = |x|$ have zero projective MMSE:
$\mathrm{pmmse}_{\mathcal{N}(0, v)}(X \mid Y) = 0$. -/
theorem pmmseGiven_gaussianReal_abs_eq_zero (v : ℝ≥0) :
    pmmseGiven (gaussianReal 0 v) (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x))
      (fun x : ℝ ↦ |x|) = 0 :=
  pmmseGiven_abs_fin_one_eq_zero (memLp_toLp_fin_one_gaussianReal v)

/-- Under $\mathcal{N}(0, v)$ ($v \ge 0$), the 1-dimensional Gaussian vector
$X(x) = (x) \in \mathbb{R}^1$ and magnitude observation $Y(x) = |x|$ have standard MMSE equal to
the prior variance $v$: $\mathrm{mmse}_{\mathcal{N}(0, v)}(X \mid Y) = v$. -/
theorem mmseGiven_gaussianReal_abs_eq (v : ℝ≥0) :
    mmseGiven (gaussianReal 0 v) (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x))
      (fun x : ℝ ↦ |x|) = v := by
  set X : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  have hX : MemLp X 2 (gaussianReal 0 v) := memLp_toLp_fin_one_gaussianReal v
  have hτ : MeasurePreserving (fun x : ℝ ↦ -x) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := v)⟩
  have hXτ : (X ∘ fun x : ℝ ↦ -x) =ᵐ[gaussianReal 0 v] -X :=
    ae_of_all _ fun x ↦ by ext i; simp [X]
  rw [mmseGiven_eq_euclideanSecondMoment_of_antipodal hX continuous_abs.measurable
    hτ hXτ (fun x ↦ abs_neg x), euclideanSecondMoment_def]
  have hnorm : (fun x : ℝ ↦ ‖X x‖ ^ 2) = fun x : ℝ ↦ x ^ 2 := by
    ext x; simp [X, PiLp.norm_sq_eq_of_L2]
  rw [hnorm, integral_sq_gaussianReal]
  ring

/-- Strict separation between projective MMSE and standard MMSE under magnitude observations of a
nondegenerate centered Gaussian prior ($v > 0$):
$\mathrm{pmmse}_{\mathcal{N}(0, v)}(X \mid Y) < \mathrm{mmse}_{\mathcal{N}(0, v)}(X \mid Y)$. -/
theorem pmmseGiven_lt_mmseGiven_gaussianReal_abs {v : ℝ≥0} (hv : 0 < v) :
    pmmseGiven (gaussianReal 0 v) (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x))
      (fun x : ℝ ↦ |x|) <
    mmseGiven (gaussianReal 0 v) (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x))
      (fun x : ℝ ↦ |x|) := by
  rw [pmmseGiven_gaussianReal_abs_eq_zero, mmseGiven_gaussianReal_abs_eq]
  exact NNReal.coe_pos.mpr hv

end CouplingCollapseAndSeparation

end ProbabilityTheory
