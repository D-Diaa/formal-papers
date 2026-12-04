module

public import PaperLib.InformationTheory.Entropy.MatrixPhiEntropy.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# General-Probability-Space Pushforward Bridges for Matrix $\Phi$-Entropy

This module lifts the finite-space matrix expectation, conditional matrix expectation, and matrix
$\Phi$-entropy functionals of `PaperLib.InformationTheory.Entropy.MatrixPhiEntropy.Basic` to
arbitrary measurable spaces `(Ω, P)` (without `[Fintype Ω]`) via entrywise Bochner integration and
finite-alphabet pushforward measures:

1. **General-space matrix expectation and $\Phi$-entropy**:
   `expectMatrixRV`, `condExpMatrixRV`, `matrixPhiEntropyRV`, and `condMatrixPhiEntropyRV`, with
   definitional unfoldings, `@[simp, grind =]` entrywise evaluation lemmas, and constant/zero
   simplifications.
2. **Finite-space agreement**: when `[Fintype Ω] [MeasurableSingletonClass Ω]`,
   `expectMatrixRV_eq_expectMatrix`, `condExpMatrixRV_eq_condExpMatrix`,
   `matrixPhiEntropyRV_eq_matrixPhiEntropy`, and `condMatrixPhiEntropyRV_eq_condMatrixPhiEntropy`
   identify the general-space functionals with their finite-sum counterparts.
3. **Pushforward reduction (`P.map`)**: for almost-everywhere measurable maps into finite
   measurable-singleton alphabets, `expectMatrixRV_comp_eq_expectMatrix_map`,
   `matrixPhiEntropyRV_comp_eq_matrixPhiEntropy_map`,
   `condExpMatrixRV_comp_eq_condExpMatrix_map`, and
   `condMatrixPhiEntropyRV_comp_eq_condMatrixPhiEntropy_map` (together with 2-variable and
   3-variable joint-law specializations) reduce any general-space statement to a finite-alphabet
   pushforward measure.
4. **General-space chain rule, nonnegativity, and coarse-graining**:
   `matrixPhiEntropyRV_comp_nonneg`, `condMatrixPhiEntropyRV_comp_nonneg`,
   `matrixPhiEntropyRV_comp_eq_condExp_add_condMatrixPhiEntropyRV`, and
   `matrixPhiEntropyRV_condExpRV_comp_le`.

## Main definitions

- `PaperLib.InformationTheory.expectMatrixRV`, `PaperLib.InformationTheory.condExpMatrixRV`,
  `PaperLib.InformationTheory.matrixPhiEntropyRV`,
  `PaperLib.InformationTheory.condMatrixPhiEntropyRV`.

## Main results

- `PaperLib.InformationTheory.expectMatrixRV_def`,
  `PaperLib.InformationTheory.expectMatrixRV_apply`,
  `PaperLib.InformationTheory.expectMatrixRV_zero`,
  `PaperLib.InformationTheory.expectMatrixRV_const`.
- `PaperLib.InformationTheory.condExpMatrixRV_def`,
  `PaperLib.InformationTheory.condExpMatrixRV_eq`,
  `PaperLib.InformationTheory.condExpMatrixRV_apply`,
  `PaperLib.InformationTheory.condExpMatrixRV_zero`.
- `PaperLib.InformationTheory.matrixPhiEntropyRV_def`,
  `PaperLib.InformationTheory.matrixPhiEntropyRV_zero`,
  `PaperLib.InformationTheory.matrixPhiEntropyRV_const`.
- `PaperLib.InformationTheory.condMatrixPhiEntropyRV_def`,
  `PaperLib.InformationTheory.condMatrixPhiEntropyRV_zero`,
  `PaperLib.InformationTheory.condMatrixPhiEntropyRV_const`.
- `PaperLib.InformationTheory.expectMatrixRV_eq_expectMatrix`,
  `PaperLib.InformationTheory.condExpMatrixRV_eq_condExpMatrix`,
  `PaperLib.InformationTheory.matrixPhiEntropyRV_eq_matrixPhiEntropy`,
  `PaperLib.InformationTheory.condMatrixPhiEntropyRV_eq_condMatrixPhiEntropy`.
- `PaperLib.InformationTheory.expectMatrixRV_comp_eq_expectMatrix_map`,
  `PaperLib.InformationTheory.matrixPhiEntropyRV_comp_eq_matrixPhiEntropy_map`,
  `PaperLib.InformationTheory.condExpMatrixRV_comp_eq_condExpMatrix_map`,
  `PaperLib.InformationTheory.condExpMatrixRV_pair_fst_eq_condExpMatrix_map`,
  `PaperLib.InformationTheory.condExpMatrixRV_pair_snd_eq_condExpMatrix_map`,
  `PaperLib.InformationTheory.condExpMatrixRV_triple_xz_eq_condExpMatrix_map`,
  `PaperLib.InformationTheory.condExpMatrixRV_triple_yz_eq_condExpMatrix_map`,
  `PaperLib.InformationTheory.condExpMatrixRV_triple_z_eq_condExpMatrix_map`,
  `PaperLib.InformationTheory.condMatrixPhiEntropyRV_comp_eq_condMatrixPhiEntropy_map`,
  `PaperLib.InformationTheory.condMatrixPhiEntropyRV_pair_fst_eq_condMatrixPhiEntropy_map`,
  `PaperLib.InformationTheory.condMatrixPhiEntropyRV_pair_snd_eq_condMatrixPhiEntropy_map`,
  `PaperLib.InformationTheory.condMatrixPhiEntropyRV_triple_xz_eq_condMatrixPhiEntropy_map`,
  `PaperLib.InformationTheory.condMatrixPhiEntropyRV_triple_yz_eq_condMatrixPhiEntropy_map`,
  `PaperLib.InformationTheory.condMatrixPhiEntropyRV_triple_z_eq_condMatrixPhiEntropy_map`,
  `PaperLib.InformationTheory.condMatrixPhiEntropyRV_condExpRV_triple_yz_z_eq`.
- `PaperLib.InformationTheory.matrixPhiEntropyRV_comp_nonneg`,
  `PaperLib.InformationTheory.condMatrixPhiEntropyRV_comp_nonneg`,
  `PaperLib.InformationTheory.matrixPhiEntropyRV_comp_eq_condExp_add_condMatrixPhiEntropyRV`,
  `PaperLib.InformationTheory.matrixPhiEntropyRV_pair_eq_condExp_add_condMatrixPhiEntropyRV`,
  `PaperLib.InformationTheory.matrixPhiEntropyRV_condExpRV_comp_le`,
  `PaperLib.InformationTheory.matrixPhiEntropyRV_condExpRV_pair_le`.

## References

- R. Y. Chen and J. A. Tropp, *Subadditivity of matrix $\varphi$-entropy and concentration of
  random matrices*, Electronic Journal of Probability 19 (2014), no. 27, 1–30,
  DOI: 10.1214/EJP.v19-2964.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI: 10.1007/978-3-030-61871-1.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder MatrixOrder

namespace PaperLib.InformationTheory

section RVDefinitions

/-- Entrywise Bochner expectation $\mathbb{E}_P[F]$ of a matrix-valued map
`F : Ω → Matrix ι ι 𝕜` on a general measurable space `(Ω, P)`, with `(i, j)` entry
`∫ ω, F ω i j ∂P`. -/
def expectMatrixRV {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (F : Ω → Matrix ι ι 𝕜) (P : Measure Ω) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j ↦ ∫ ω, F ω i j ∂P

/-- Definitional unfolding of `expectMatrixRV`. -/
theorem expectMatrixRV_def {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (F : Ω → Matrix ι ι 𝕜) (P : Measure Ω) :
    expectMatrixRV F P = Matrix.of fun i j ↦ ∫ ω, F ω i j ∂P := by
  rfl

/-- Entrywise evaluation of `expectMatrixRV`. -/
@[simp, grind =]
theorem expectMatrixRV_apply {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (F : Ω → Matrix ι ι 𝕜) (P : Measure Ω) (i j : ι) :
    expectMatrixRV F P i j = ∫ ω, F ω i j ∂P := by
  rfl

/-- The matrix expectation of the zero random matrix vanishes. -/
@[simp, grind =]
theorem expectMatrixRV_zero {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (P : Measure Ω) :
    expectMatrixRV (0 : Ω → Matrix ι ι 𝕜) P = 0 := by
  ext i j
  simp

/-- Under a probability measure, the matrix expectation of a constant matrix `A` equals `A`. -/
@[simp]
theorem expectMatrixRV_const {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) (P : Measure Ω) [IsProbabilityMeasure P] :
    expectMatrixRV (fun _ ↦ A) P = A := by
  ext i j
  simp

/-- Fiberwise conditional expectation matrix
$\mathbb{E}_P[F \mid X = a] = P(X^{-1}\{a\})^{-1} \mathbb{E}_{P|_{X^{-1}\{a\}}}[F]$,
returning `0` on null fibers `P.real (X ⁻¹' {a}) = 0`. -/
def condExpMatrixRV {Ω α 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (F : Ω → Matrix ι ι 𝕜) (X : Ω → α) (P : Measure Ω) : α → Matrix ι ι 𝕜 :=
  fun a ↦ (P.real (X ⁻¹' {a}))⁻¹ • expectMatrixRV F (P.restrict (X ⁻¹' {a}))

/-- Unapplied definitional unfolding of `condExpMatrixRV`. -/
theorem condExpMatrixRV_def {Ω α 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (F : Ω → Matrix ι ι 𝕜) (X : Ω → α) (P : Measure Ω) :
    condExpMatrixRV F X P =
      fun a ↦ (P.real (X ⁻¹' {a}))⁻¹ • expectMatrixRV F (P.restrict (X ⁻¹' {a})) := by
  rfl

/-- Fiberwise matrix unfolding of `condExpMatrixRV` at `a : α`. -/
theorem condExpMatrixRV_eq {Ω α 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (F : Ω → Matrix ι ι 𝕜) (X : Ω → α) (P : Measure Ω) (a : α) :
    condExpMatrixRV F X P a =
      (P.real (X ⁻¹' {a}))⁻¹ • expectMatrixRV F (P.restrict (X ⁻¹' {a})) := by
  rfl

/-- Entrywise evaluation of `condExpMatrixRV`. -/
@[simp, grind =]
theorem condExpMatrixRV_apply {Ω α 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (F : Ω → Matrix ι ι 𝕜) (X : Ω → α) (P : Measure Ω) (a : α) (i j : ι) :
    condExpMatrixRV F X P a i j =
      (P.real (X ⁻¹' {a}))⁻¹ • ∫ ω in X ⁻¹' {a}, F ω i j ∂P := by
  rfl

/-- Conditioning the zero random matrix yields zero on every fiber. -/
@[simp, grind =]
theorem condExpMatrixRV_zero {Ω α 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (X : Ω → α) (P : Measure Ω) :
    condExpMatrixRV (0 : Ω → Matrix ι ι 𝕜) X P = 0 := by
  ext a i j
  simp

/-- Matrix $\Phi$-entropy $H_\Phi(F; P)$ on a general measurable space `(Ω, P)`, defined as
`normTrace (expectMatrixRV (fun ω ↦ cfc Φ (F ω)) P) - normTrace (cfc Φ (expectMatrixRV F P))`. -/
def matrixPhiEntropyRV (Φ : ℝ → ℝ) {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (F : Ω → Matrix ι ι 𝕜) (P : Measure Ω) : ℝ :=
  normTrace (expectMatrixRV (fun ω ↦ cfc Φ (F ω)) P) - normTrace (cfc Φ (expectMatrixRV F P))

/-- Definitional unfolding of `matrixPhiEntropyRV`. -/
theorem matrixPhiEntropyRV_def (Φ : ℝ → ℝ) {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (F : Ω → Matrix ι ι 𝕜) (P : Measure Ω) :
    matrixPhiEntropyRV Φ F P =
      normTrace (expectMatrixRV (fun ω ↦ cfc Φ (F ω)) P) -
        normTrace (cfc Φ (expectMatrixRV F P)) := by
  rfl

/-- The matrix $\Phi$-entropy for the zero generator `Φ = 0` vanishes identically. -/
@[simp, grind =]
theorem matrixPhiEntropyRV_zero {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (F : Ω → Matrix ι ι 𝕜) (P : Measure Ω) :
    matrixPhiEntropyRV 0 F P = 0 := by
  have hexp : expectMatrixRV (fun _ : Ω ↦ (0 : Matrix ι ι 𝕜)) P = 0 := expectMatrixRV_zero P
  simp [matrixPhiEntropyRV_def, hexp]

/-- Under a probability measure, the matrix $\Phi$-entropy of a constant matrix vanishes. -/
@[simp]
theorem matrixPhiEntropyRV_const (Φ : ℝ → ℝ) {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜) (P : Measure Ω) [IsProbabilityMeasure P] :
    matrixPhiEntropyRV Φ (fun _ ↦ A) P = 0 := by
  simp [matrixPhiEntropyRV_def]

/-- Conditional matrix $\Phi$-entropy
$H_\Phi(F \mid X; P) = \sum_a P(X = a)\,
\bigl(\overline{\mathrm{tr}}(\mathbb{E}_P[\Phi(F) \mid X = a]) -
\overline{\mathrm{tr}}(\Phi(\mathbb{E}_P[F \mid X = a]))\bigr)$
for a finite-alphabet random variable `X : Ω → α` on a general measurable space `(Ω, P)`. -/
def condMatrixPhiEntropyRV (Φ : ℝ → ℝ) {Ω α 𝕜 ι : Type*} [MeasurableSpace Ω] [Fintype α]
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (F : Ω → Matrix ι ι 𝕜) (X : Ω → α)
    (P : Measure Ω) : ℝ :=
  ∑ a : α, P.real (X ⁻¹' {a}) *
    (normTrace (condExpMatrixRV (fun ω ↦ cfc Φ (F ω)) X P a) -
      normTrace (cfc Φ (condExpMatrixRV F X P a)))

/-- Definitional unfolding of `condMatrixPhiEntropyRV`. -/
theorem condMatrixPhiEntropyRV_def (Φ : ℝ → ℝ) {Ω α 𝕜 ι : Type*} [MeasurableSpace Ω]
    [Fintype α] [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (F : Ω → Matrix ι ι 𝕜) (X : Ω → α)
    (P : Measure Ω) :
    condMatrixPhiEntropyRV Φ F X P =
      ∑ a : α, P.real (X ⁻¹' {a}) *
        (normTrace (condExpMatrixRV (fun ω ↦ cfc Φ (F ω)) X P a) -
          normTrace (cfc Φ (condExpMatrixRV F X P a))) := by
  rfl

/-- The conditional matrix $\Phi$-entropy for the zero generator `Φ = 0` vanishes identically. -/
@[simp, grind =]
theorem condMatrixPhiEntropyRV_zero {Ω α 𝕜 ι : Type*} [MeasurableSpace Ω] [Fintype α]
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (F : Ω → Matrix ι ι 𝕜) (X : Ω → α)
    (P : Measure Ω) :
    condMatrixPhiEntropyRV 0 F X P = 0 := by
  have hce : condExpMatrixRV (fun _ : Ω ↦ (0 : Matrix ι ι 𝕜)) X P = 0 :=
    condExpMatrixRV_zero X P
  simp [condMatrixPhiEntropyRV_def, hce]

/-- The conditional matrix $\Phi$-entropy of a constant matrix vanishes unconditionally. -/
@[simp]
theorem condMatrixPhiEntropyRV_const (Φ : ℝ → ℝ) {Ω α 𝕜 ι : Type*} [MeasurableSpace Ω]
    [Fintype α] [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜) (X : Ω → α)
    (P : Measure Ω) :
    condMatrixPhiEntropyRV Φ (fun _ ↦ A) X P = 0 := by
  rw [condMatrixPhiEntropyRV_def]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : P.real (X ⁻¹' {a}) = 0
  · simp [ha]
  · have hce : ∀ M : Matrix ι ι 𝕜, condExpMatrixRV (fun _ ↦ M) X P a = M := by
      intro M
      ext i j
      rw [condExpMatrixRV_apply, setIntegral_const, smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [hce (cfc Φ A), hce A, sub_self, mul_zero]

end RVDefinitions

section FiniteSpaceBridges

/-- On finite measurable singleton spaces, `expectMatrixRV` coincides with `expectMatrix`. -/
theorem expectMatrixRV_eq_expectMatrix {Ω 𝕜 ι : Type*} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [RCLike 𝕜]
    (F : Ω → Matrix ι ι 𝕜) (P : Measure Ω) [IsFiniteMeasure P] :
    expectMatrixRV F P = expectMatrix F P := by
  ext i j
  rw [expectMatrixRV_apply, integral_fintype Integrable.of_finite, expectMatrix_def,
    Matrix.sum_apply]
  rfl

/-- On finite measurable singleton spaces, `condExpMatrixRV` coincides with `condExpMatrix`. -/
theorem condExpMatrixRV_eq_condExpMatrix {Ω α 𝕜 ι : Type*} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [DecidableEq α] [RCLike 𝕜]
    (F : Ω → Matrix ι ι 𝕜) (X : Ω → α) (P : Measure Ω) [IsFiniteMeasure P] :
    condExpMatrixRV F X P = condExpMatrix F X P := by
  ext a i j
  rw [condExpMatrixRV_apply, condExpMatrix_def, Matrix.smul_apply, Matrix.sum_apply]
  congr 1
  rw [integral_fintype Integrable.of_finite]
  calc ∑ ω : Ω, (P.restrict (X ⁻¹' {a})).real {ω} • F ω i j
      = ∑ ω : Ω, if X ω = a then (P.real {ω} • F ω) i j else 0 := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hω : X ω = a <;>
          simp [Measure.real_def, Measure.restrict_apply (measurableSet_singleton ω), hω]
    _ = ∑ ω ∈ Finset.univ.filter (fun ω ↦ X ω = a), (P.real {ω} • F ω) i j := by
        rw [Finset.sum_filter]

/-- On finite measurable singleton spaces, `matrixPhiEntropyRV` coincides with
`matrixPhiEntropy`. -/
theorem matrixPhiEntropyRV_eq_matrixPhiEntropy (Φ : ℝ → ℝ) {Ω 𝕜 ι : Type*} [MeasurableSpace Ω]
    [Fintype Ω] [MeasurableSingletonClass Ω] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (F : Ω → Matrix ι ι 𝕜) (P : Measure Ω) [IsFiniteMeasure P] :
    matrixPhiEntropyRV Φ F P = matrixPhiEntropy Φ F P := by
  rw [matrixPhiEntropyRV_def, matrixPhiEntropy_def, expectMatrixRV_eq_expectMatrix,
    expectMatrixRV_eq_expectMatrix]

/-- On finite measurable singleton spaces, `condMatrixPhiEntropyRV` coincides with
`condMatrixPhiEntropy`. -/
theorem condMatrixPhiEntropyRV_eq_condMatrixPhiEntropy (Φ : ℝ → ℝ) {Ω α 𝕜 ι : Type*}
    [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω] [Fintype α] [DecidableEq α]
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (F : Ω → Matrix ι ι 𝕜) (X : Ω → α)
    (P : Measure Ω) [IsFiniteMeasure P] :
    condMatrixPhiEntropyRV Φ F X P = condMatrixPhiEntropy Φ F X P := by
  simp only [condMatrixPhiEntropyRV_def, condMatrixPhiEntropy_def,
    condExpMatrixRV_eq_condExpMatrix]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← condExpMatrix_def (fun ω ↦ cfc Φ (F ω)) X P a]

end FiniteSpaceBridges

section PushforwardIdentities

private lemma integral_comp_eq_sum_map {Ω α 𝕜 : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [RCLike 𝕜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} (hX : AEMeasurable X P) (h : α → 𝕜) :
    ∫ ω, h (X ω) ∂P = ∑ a : α, (P.map X).real {a} • h a := by
  have hint : Integrable h (P.map X) := Integrable.of_finite
  rw [← integral_map hX hint.aestronglyMeasurable, integral_fintype hint]

/-- Expectation of `H ∘ X` under `P` equals `expectMatrix H (P.map X)`. -/
theorem expectMatrixRV_comp_eq_expectMatrix_map {Ω α 𝕜 ι : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [RCLike 𝕜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} (hX : AEMeasurable X P)
    (H : α → Matrix ι ι 𝕜) :
    expectMatrixRV (H ∘ X) P = expectMatrix H (P.map X) := by
  ext i j
  rw [expectMatrixRV_apply, Function.comp_def,
    integral_comp_eq_sum_map hX (fun a ↦ H a i j), expectMatrix_def, Matrix.sum_apply]
  rfl

/-- Matrix $\Phi$-entropy of `H ∘ X` under `P` equals `matrixPhiEntropy Φ H (P.map X)`. -/
theorem matrixPhiEntropyRV_comp_eq_matrixPhiEntropy_map (Φ : ℝ → ℝ) {Ω α 𝕜 ι : Type*}
    [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} (hX : AEMeasurable X P) (H : α → Matrix ι ι 𝕜) :
    matrixPhiEntropyRV Φ (H ∘ X) P = matrixPhiEntropy Φ H (P.map X) := by
  rw [matrixPhiEntropyRV_def, matrixPhiEntropy_def,
    show (fun ω ↦ cfc Φ ((H ∘ X) ω)) = (fun a ↦ cfc Φ (H a)) ∘ X from rfl,
    expectMatrixRV_comp_eq_expectMatrix_map hX (fun a ↦ cfc Φ (H a)),
    expectMatrixRV_comp_eq_expectMatrix_map hX H]

/-- Master pushforward identity for conditional matrix expectation: for any `AEMeasurable` map
`W : Ω → α` into a finite measurable singleton space, `G : α → Matrix ι ι 𝕜`, and `g : α → β`,
`condExpMatrixRV (G ∘ W) (g ∘ W) P = condExpMatrix G g (P.map W)`. -/
theorem condExpMatrixRV_comp_eq_condExpMatrix_map {Ω α β 𝕜 ι : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq β] [RCLike 𝕜]
    {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → α} (hW : AEMeasurable W P)
    (G : α → Matrix ι ι 𝕜) (g : α → β) :
    condExpMatrixRV (G ∘ W) (g ∘ W) P = condExpMatrix G g (P.map W) := by
  ext b i j
  have hgb : MeasurableSet (g ⁻¹' {b}) := (Set.toFinite (g ⁻¹' {b})).measurableSet
  have hpre : (P.map W).real (g ⁻¹' {b}) = P.real ((g ∘ W) ⁻¹' {b}) := by
    simp only [Measure.real_def, Measure.map_apply_of_aemeasurable hW hgb, Set.preimage_comp]
  rw [condExpMatrixRV_apply, condExpMatrix_def, ← hpre, Matrix.smul_apply, Matrix.sum_apply]
  congr 1
  have hind : ∫ ω in (g ∘ W) ⁻¹' {b}, (G ∘ W) ω i j ∂P =
      ∫ ω, (g ⁻¹' {b}).indicator (fun a ↦ G a i j) (W ω) ∂P := by
    rw [Set.preimage_comp, ← integral_indicator₀ (hW.nullMeasurableSet_preimage hgb)]
    rfl
  rw [hind, integral_comp_eq_sum_map hW (fun a ↦ (g ⁻¹' {b}).indicator (fun a' ↦ G a' i j) a)]
  calc ∑ a : α, (P.map W).real {a} • (g ⁻¹' {b}).indicator (fun a' ↦ G a' i j) a
      = ∑ a : α, if g a = b then ((P.map W).real {a} • G a) i j else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hab : g a = b <;> simp [Set.indicator, hab]
    _ = ∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), ((P.map W).real {a} • G a) i j := by
        rw [Finset.sum_filter]

/-- Conditional expectation of `G (X, Y)` given `X` under `P` equals
`condExpMatrix G Prod.fst (P.map fun ω ↦ (X ω, Y ω))`. -/
theorem condExpMatrixRV_pair_fst_eq_condExpMatrix_map {Ω α β 𝕜 ι : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [DecidableEq α] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [RCLike 𝕜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (G : α × β → Matrix ι ι 𝕜) :
    condExpMatrixRV (fun ω ↦ G (X ω, Y ω)) X P =
      condExpMatrix G Prod.fst (P.map fun ω ↦ (X ω, Y ω)) :=
  condExpMatrixRV_comp_eq_condExpMatrix_map (hX.prodMk hY) G Prod.fst

/-- Conditional expectation of `G (X, Y)` given `Y` under `P` equals
`condExpMatrix G Prod.snd (P.map fun ω ↦ (X ω, Y ω))`. -/
theorem condExpMatrixRV_pair_snd_eq_condExpMatrix_map {Ω α β 𝕜 ι : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [DecidableEq β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [RCLike 𝕜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (G : α × β → Matrix ι ι 𝕜) :
    condExpMatrixRV (fun ω ↦ G (X ω, Y ω)) Y P =
      condExpMatrix G Prod.snd (P.map fun ω ↦ (X ω, Y ω)) :=
  condExpMatrixRV_comp_eq_condExpMatrix_map (hX.prodMk hY) G Prod.snd

/-- Conditional expectation of `G (X, Y, Z)` given `(X, Z)` under `P` equals
`condExpMatrix G (fun p ↦ (p.1, p.2.2)) (P.map fun ω ↦ (X ω, Y ω, Z ω))`. -/
theorem condExpMatrixRV_triple_xz_eq_condExpMatrix_map {Ω α β γ 𝕜 ι : Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    [RCLike 𝕜] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (G : α × β × γ → Matrix ι ι 𝕜) :
    condExpMatrixRV (fun ω ↦ G (X ω, Y ω, Z ω)) (fun ω ↦ (X ω, Z ω)) P =
      condExpMatrix G (fun p : α × β × γ ↦ (p.1, p.2.2))
        (P.map fun ω ↦ (X ω, Y ω, Z ω)) :=
  condExpMatrixRV_comp_eq_condExpMatrix_map (hX.prodMk (hY.prodMk hZ)) G
    (fun p ↦ (p.1, p.2.2))

/-- Conditional expectation of `G (X, Y, Z)` given `(Y, Z)` under `P` equals
`condExpMatrix G Prod.snd (P.map fun ω ↦ (X ω, Y ω, Z ω))`. -/
theorem condExpMatrixRV_triple_yz_eq_condExpMatrix_map {Ω α β γ 𝕜 ι : Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    [RCLike 𝕜] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (G : α × β × γ → Matrix ι ι 𝕜) :
    condExpMatrixRV (fun ω ↦ G (X ω, Y ω, Z ω)) (fun ω ↦ (Y ω, Z ω)) P =
      condExpMatrix G Prod.snd (P.map fun ω ↦ (X ω, Y ω, Z ω)) :=
  condExpMatrixRV_comp_eq_condExpMatrix_map (hX.prodMk (hY.prodMk hZ)) G Prod.snd

/-- Conditional expectation of `G (X, Y, Z)` given `Z` under `P` equals
`condExpMatrix G (fun p ↦ p.2.2) (P.map fun ω ↦ (X ω, Y ω, Z ω))`. -/
theorem condExpMatrixRV_triple_z_eq_condExpMatrix_map {Ω α β γ 𝕜 ι : Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    [RCLike 𝕜] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (G : α × β × γ → Matrix ι ι 𝕜) :
    condExpMatrixRV (fun ω ↦ G (X ω, Y ω, Z ω)) Z P =
      condExpMatrix G (fun p : α × β × γ ↦ p.2.2) (P.map fun ω ↦ (X ω, Y ω, Z ω)) :=
  condExpMatrixRV_comp_eq_condExpMatrix_map (hX.prodMk (hY.prodMk hZ)) G (fun p ↦ p.2.2)

/-- Master pushforward identity for conditional matrix $\Phi$-entropy: for any `AEMeasurable`
map `W : Ω → α` into a finite measurable singleton space, `G : α → Matrix ι ι 𝕜`, and
`g : α → β` into a finite type `β`,
`condMatrixPhiEntropyRV Φ (G ∘ W) (g ∘ W) P = condMatrixPhiEntropy Φ G g (P.map W)`. -/
theorem condMatrixPhiEntropyRV_comp_eq_condMatrixPhiEntropy_map (Φ : ℝ → ℝ)
    {Ω α β 𝕜 ι : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype β] [DecidableEq β] [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → α}
    (hW : AEMeasurable W P) (G : α → Matrix ι ι 𝕜) (g : α → β) :
    condMatrixPhiEntropyRV Φ (G ∘ W) (g ∘ W) P = condMatrixPhiEntropy Φ G g (P.map W) := by
  rw [condMatrixPhiEntropyRV_def, condMatrixPhiEntropy_def,
    show (fun ω ↦ cfc Φ ((G ∘ W) ω)) = (fun a ↦ cfc Φ (G a)) ∘ W from rfl,
    condExpMatrixRV_comp_eq_condExpMatrix_map hW (fun a ↦ cfc Φ (G a)) g,
    condExpMatrixRV_comp_eq_condExpMatrix_map hW G g]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hgb : MeasurableSet (g ⁻¹' {b}) := (Set.toFinite (g ⁻¹' {b})).measurableSet
  have hpre : P.real ((g ∘ W) ⁻¹' {b}) = (P.map W).real (g ⁻¹' {b}) := by
    simp only [Measure.real_def, Measure.map_apply_of_aemeasurable hW hgb, Set.preimage_comp]
  rw [hpre, ← condExpMatrix_def (fun a ↦ cfc Φ (G a)) g (P.map W) b]

/-- Conditional matrix $\Phi$-entropy of `G (X, Y)` given `X` under `P` equals
`condMatrixPhiEntropy Φ G Prod.fst (P.map fun ω ↦ (X ω, Y ω))`. -/
theorem condMatrixPhiEntropyRV_pair_fst_eq_condMatrixPhiEntropy_map (Φ : ℝ → ℝ)
    {Ω α β 𝕜 ι : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (G : α × β → Matrix ι ι 𝕜) :
    condMatrixPhiEntropyRV Φ (fun ω ↦ G (X ω, Y ω)) X P =
      condMatrixPhiEntropy Φ G Prod.fst (P.map fun ω ↦ (X ω, Y ω)) :=
  condMatrixPhiEntropyRV_comp_eq_condMatrixPhiEntropy_map Φ (hX.prodMk hY) G Prod.fst

/-- Conditional matrix $\Phi$-entropy of `G (X, Y)` given `Y` under `P` equals
`condMatrixPhiEntropy Φ G Prod.snd (P.map fun ω ↦ (X ω, Y ω))`. -/
theorem condMatrixPhiEntropyRV_pair_snd_eq_condMatrixPhiEntropy_map (Φ : ℝ → ℝ)
    {Ω α β 𝕜 ι : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [DecidableEq β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (G : α × β → Matrix ι ι 𝕜) :
    condMatrixPhiEntropyRV Φ (fun ω ↦ G (X ω, Y ω)) Y P =
      condMatrixPhiEntropy Φ G Prod.snd (P.map fun ω ↦ (X ω, Y ω)) :=
  condMatrixPhiEntropyRV_comp_eq_condMatrixPhiEntropy_map Φ (hX.prodMk hY) G Prod.snd

/-- Conditional matrix $\Phi$-entropy of `G (X, Y, Z)` given `(X, Z)` under `P` equals
`condMatrixPhiEntropy Φ G (fun p ↦ (p.1, p.2.2)) (P.map fun ω ↦ (X ω, Y ω, Z ω))`. -/
theorem condMatrixPhiEntropyRV_triple_xz_eq_condMatrixPhiEntropy_map (Φ : ℝ → ℝ)
    {Ω α β γ 𝕜 ι : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (G : α × β × γ → Matrix ι ι 𝕜) :
    condMatrixPhiEntropyRV Φ (fun ω ↦ G (X ω, Y ω, Z ω)) (fun ω ↦ (X ω, Z ω)) P =
      condMatrixPhiEntropy Φ G (fun p : α × β × γ ↦ (p.1, p.2.2))
        (P.map fun ω ↦ (X ω, Y ω, Z ω)) :=
  condMatrixPhiEntropyRV_comp_eq_condMatrixPhiEntropy_map Φ
    (hX.prodMk (hY.prodMk hZ)) G (fun p ↦ (p.1, p.2.2))

/-- Conditional matrix $\Phi$-entropy of `G (X, Y, Z)` given `(Y, Z)` under `P` equals
`condMatrixPhiEntropy Φ G Prod.snd (P.map fun ω ↦ (X ω, Y ω, Z ω))`. -/
theorem condMatrixPhiEntropyRV_triple_yz_eq_condMatrixPhiEntropy_map (Φ : ℝ → ℝ)
    {Ω α β γ 𝕜 ι : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (G : α × β × γ → Matrix ι ι 𝕜) :
    condMatrixPhiEntropyRV Φ (fun ω ↦ G (X ω, Y ω, Z ω)) (fun ω ↦ (Y ω, Z ω)) P =
      condMatrixPhiEntropy Φ G Prod.snd (P.map fun ω ↦ (X ω, Y ω, Z ω)) :=
  condMatrixPhiEntropyRV_comp_eq_condMatrixPhiEntropy_map Φ
    (hX.prodMk (hY.prodMk hZ)) G Prod.snd

/-- Conditional matrix $\Phi$-entropy of `G (X, Y, Z)` given `Z` under `P` equals
`condMatrixPhiEntropy Φ G (fun p ↦ p.2.2) (P.map fun ω ↦ (X ω, Y ω, Z ω))`. -/
theorem condMatrixPhiEntropyRV_triple_z_eq_condMatrixPhiEntropy_map (Φ : ℝ → ℝ)
    {Ω α β γ 𝕜 ι : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (G : α × β × γ → Matrix ι ι 𝕜) :
    condMatrixPhiEntropyRV Φ (fun ω ↦ G (X ω, Y ω, Z ω)) Z P =
      condMatrixPhiEntropy Φ G (fun p : α × β × γ ↦ p.2.2)
        (P.map fun ω ↦ (X ω, Y ω, Z ω)) :=
  condMatrixPhiEntropyRV_comp_eq_condMatrixPhiEntropy_map Φ
    (hX.prodMk (hY.prodMk hZ)) G (fun p ↦ p.2.2)

/-- Nested 3-variable pushforward identity reducing
`condMatrixPhiEntropyRV Φ (condExpMatrixRV (G(X,Y,Z)) (Y,Z) P ∘ (Y,Z)) Z P`
directly to the joint pushforward law `P.map fun ω ↦ (X ω, Y ω, Z ω)`. -/
theorem condMatrixPhiEntropyRV_condExpRV_triple_yz_z_eq (Φ : ℝ → ℝ)
    {Ω α β γ 𝕜 ι : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (G : α × β × γ → Matrix ι ι 𝕜) :
    condMatrixPhiEntropyRV Φ
        (condExpMatrixRV (fun ω ↦ G (X ω, Y ω, Z ω)) (fun ω ↦ (Y ω, Z ω)) P ∘
          fun ω ↦ (Y ω, Z ω))
        Z P =
      condMatrixPhiEntropy Φ
        (condExpMatrix G Prod.snd (P.map fun ω ↦ (X ω, Y ω, Z ω)))
        Prod.snd ((P.map fun ω ↦ (X ω, Y ω, Z ω)).map Prod.snd) := by
  have hXYZ : AEMeasurable (fun ω ↦ (X ω, Y ω, Z ω)) P := hX.prodMk (hY.prodMk hZ)
  have hmap : ((P.map fun ω ↦ (X ω, Y ω, Z ω)).map Prod.snd) =
      P.map fun ω ↦ (Y ω, Z ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXYZ]
    rfl
  rw [condExpMatrixRV_triple_yz_eq_condExpMatrix_map hX hY hZ G, hmap]
  exact condMatrixPhiEntropyRV_pair_snd_eq_condMatrixPhiEntropy_map Φ hY hZ _

end PushforwardIdentities

section RVCorollaries

/-- Nonnegativity of `matrixPhiEntropyRV` for positive semidefinite matrix functions of a
finite-alphabet random variable on a general probability space. -/
theorem matrixPhiEntropyRV_comp_nonneg {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ)
    {Ω α 𝕜 ι : Type*} [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} (hX : AEMeasurable X P)
    {H : α → Matrix ι ι 𝕜} (hH : ∀ a, (H a).PosSemidef) :
    0 ≤ matrixPhiEntropyRV Φ (H ∘ X) P := by
  let _ := Fintype.ofFinite α
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 ‹_›
  rw [matrixPhiEntropyRV_comp_eq_matrixPhiEntropy_map Φ hX H]
  exact matrixPhiEntropy_nonneg hΦ hH (P.map X)

/-- Nonnegativity of `condMatrixPhiEntropyRV` for positive semidefinite matrix functions of a
finite-alphabet random variable under a finite measure on a general measurable space. -/
theorem condMatrixPhiEntropyRV_comp_nonneg {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ)
    {Ω α β 𝕜 ι : Type*} [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype β] [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → α}
    (hW : AEMeasurable W P) {G : α → Matrix ι ι 𝕜} (hG : ∀ a, (G a).PosSemidef)
    (g : α → β) :
    0 ≤ condMatrixPhiEntropyRV Φ (G ∘ W) (g ∘ W) P := by
  classical
  let _ := Fintype.ofFinite α
  rw [condMatrixPhiEntropyRV_comp_eq_condMatrixPhiEntropy_map Φ hW G g]
  exact condMatrixPhiEntropy_nonneg hΦ hG g (P.map W)

/-- **Additive chain rule for `matrixPhiEntropyRV`** along a factorized conditioning map `g ∘ W`
on a general finite-measure space. -/
theorem matrixPhiEntropyRV_comp_eq_condExp_add_condMatrixPhiEntropyRV (Φ : ℝ → ℝ)
    {Ω α β 𝕜 ι : Type*} [MeasurableSpace Ω] [Finite α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → α} (hW : AEMeasurable W P)
    (G : α → Matrix ι ι 𝕜) (g : α → β) :
    matrixPhiEntropyRV Φ (G ∘ W) P =
      matrixPhiEntropyRV Φ (condExpMatrixRV (G ∘ W) (g ∘ W) P ∘ (g ∘ W)) P +
        condMatrixPhiEntropyRV Φ (G ∘ W) (g ∘ W) P := by
  classical
  let _ := Fintype.ofFinite α
  have hg : Measurable g := fun s _ ↦ (Set.toFinite (g ⁻¹' s)).measurableSet
  have hgW : AEMeasurable (g ∘ W) P := hg.comp_aemeasurable hW
  have hmap : P.map (g ∘ W) = (P.map W).map g :=
    (AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hW).symm
  rw [matrixPhiEntropyRV_comp_eq_matrixPhiEntropy_map Φ hW G,
    condExpMatrixRV_comp_eq_condExpMatrix_map hW G g,
    matrixPhiEntropyRV_comp_eq_matrixPhiEntropy_map Φ hgW (condExpMatrix G g (P.map W)),
    hmap, condMatrixPhiEntropyRV_comp_eq_condMatrixPhiEntropy_map Φ hW G g]
  exact matrixPhiEntropy_eq_condExp_add_condMatrixPhiEntropy Φ G g (P.map W)

/-- Two-variable specialization of the additive chain rule on a general finite-measure space:
`H_Φ(G(X, Y); P) = H_Φ(𝔼_P[G(X, Y) | Y] ∘ Y; P) + H_Φ(G(X, Y) | Y; P)`. -/
theorem matrixPhiEntropyRV_pair_eq_condExp_add_condMatrixPhiEntropyRV (Φ : ℝ → ℝ)
    {Ω α β 𝕜 ι : Type*} [MeasurableSpace Ω] [Finite α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (G : α × β → Matrix ι ι 𝕜) :
    matrixPhiEntropyRV Φ (fun ω ↦ G (X ω, Y ω)) P =
      matrixPhiEntropyRV Φ (condExpMatrixRV (fun ω ↦ G (X ω, Y ω)) Y P ∘ Y) P +
        condMatrixPhiEntropyRV Φ (fun ω ↦ G (X ω, Y ω)) Y P :=
  matrixPhiEntropyRV_comp_eq_condExp_add_condMatrixPhiEntropyRV Φ (hX.prodMk hY) G Prod.snd

/-- **Coarse-graining (data-processing) inequality for `matrixPhiEntropyRV`** on a general
finite-measure space: conditioning `G ∘ W` further along `h ∘ g ∘ W` reduces matrix
$\Phi$-entropy. -/
theorem matrixPhiEntropyRV_condExpRV_comp_le {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ)
    {Ω α β γ 𝕜 ι : Type*} [MeasurableSpace Ω] [Finite α] [Finite β] [Finite γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → α} (hW : AEMeasurable W P)
    {G : α → Matrix ι ι 𝕜} (hG : ∀ a, (G a).PosSemidef) (g : α → β) (h : β → γ) :
    matrixPhiEntropyRV Φ (condExpMatrixRV (G ∘ W) ((h ∘ g) ∘ W) P ∘ ((h ∘ g) ∘ W)) P ≤
      matrixPhiEntropyRV Φ (condExpMatrixRV (G ∘ W) (g ∘ W) P ∘ (g ∘ W)) P := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let _ := Fintype.ofFinite γ
  have hg : Measurable g := fun s _ ↦ (Set.toFinite (g ⁻¹' s)).measurableSet
  have hhg : Measurable (h ∘ g) := fun s _ ↦ (Set.toFinite ((h ∘ g) ⁻¹' s)).measurableSet
  have hgW : AEMeasurable (g ∘ W) P := hg.comp_aemeasurable hW
  have hhgW : AEMeasurable ((h ∘ g) ∘ W) P := hhg.comp_aemeasurable hW
  have hmap_g : P.map (g ∘ W) = (P.map W).map g :=
    (AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hW).symm
  have hmap_hg : P.map ((h ∘ g) ∘ W) = (P.map W).map (h ∘ g) :=
    (AEMeasurable.map_map_of_aemeasurable hhg.aemeasurable hW).symm
  rw [condExpMatrixRV_comp_eq_condExpMatrix_map hW G (h ∘ g),
    condExpMatrixRV_comp_eq_condExpMatrix_map hW G g,
    matrixPhiEntropyRV_comp_eq_matrixPhiEntropy_map Φ hhgW (condExpMatrix G (h ∘ g) (P.map W)),
    matrixPhiEntropyRV_comp_eq_matrixPhiEntropy_map Φ hgW (condExpMatrix G g (P.map W)),
    hmap_hg, hmap_g]
  exact matrixPhiEntropy_condExp_comp_le hΦ hG g h (P.map W)

/-- Conditioning reduces matrix $\Phi$-entropy for two finite-alphabet random variables on a
general finite-measure space:
`H_Φ(𝔼_P[G(X, Y) | Y] ∘ Y; P) ≤ H_Φ(G(X, Y); P)`. -/
theorem matrixPhiEntropyRV_condExpRV_pair_le {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ)
    {Ω α β 𝕜 ι : Type*} [MeasurableSpace Ω] [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {G : α × β → Matrix ι ι 𝕜} (hG : ∀ a b, (G (a, b)).PosSemidef) :
    matrixPhiEntropyRV Φ (condExpMatrixRV (fun ω ↦ G (X ω, Y ω)) Y P ∘ Y) P ≤
      matrixPhiEntropyRV Φ (fun ω ↦ G (X ω, Y ω)) P := by
  let _ := Fintype.ofFinite β
  have hchain := matrixPhiEntropyRV_pair_eq_condExp_add_condMatrixPhiEntropyRV Φ hX hY G
  have hnonneg : 0 ≤ condMatrixPhiEntropyRV Φ (fun ω ↦ G (X ω, Y ω)) Y P :=
    condMatrixPhiEntropyRV_comp_nonneg hΦ (hX.prodMk hY) (fun ⟨a, b⟩ ↦ hG a b) Prod.snd
  linarith

end RVCorollaries

end PaperLib.InformationTheory
