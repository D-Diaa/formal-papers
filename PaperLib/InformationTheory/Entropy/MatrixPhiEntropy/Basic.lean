module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.Convex.Jensen
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Matrix $\Phi$-Entropy, Peierls–Bogoliubov Trace Inequality, Chain Rule, and CQ Ensembles

For finite-dimensional matrix algebras `Matrix ι ι 𝕜` over an `RCLike` scalar field `𝕜` (`ℝ` or
`ℂ`) and a real convex function $\Phi : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$, this module
develops the matrix $\Phi$-entropy functional
$$H_\Phi(F; P) := \mathrm{tr}_{\mathrm{norm}}\!\left(\mathbb{E}_P[\Phi(F)]\right)
  - \mathrm{tr}_{\mathrm{norm}}\!\left(\Phi(\mathbb{E}_P[F])\right),$$
where $\mathrm{tr}_{\mathrm{norm}}(A) := \mathrm{Re}\,\mathrm{Tr}(A) / |\iota|$ is the
normalized trace:

1. **Normalized trace and matrix expectation**: `normTrace`, `expectMatrix`, `condExpMatrix`, and
   `condMatrixPhiEntropy`, with Hermiticity, positive semidefiniteness, positive definiteness,
   tower laws (`expectMatrix_condExpMatrix`), and iterated conditioning (`condExpMatrix_comp_eq`).
2. **Additive matrix $\Phi$-entropy chain rule**: for arbitrary $\Phi : \mathbb{R} \to \mathbb{R}$,
   random matrices $F$, and measurable maps $Y$,
   `matrixPhiEntropy_eq_condExp_add_condMatrixPhiEntropy` decomposes $H_\Phi(F; P)$ into the sum of
   the coarse-grained $\Phi$-entropy $H_\Phi(\mathbb{E}[F \mid Y]; Y_\# P)$ and the conditional
   $\Phi$-entropy $H_\Phi(F \mid Y; P)$.
3. **Peierls–Bogoliubov trace Jensen inequality and data processing**: for $\Phi$ convex on
   $[0, \infty)$ and positive semidefinite random matrices, `trace_cfc_expectMatrix_le` establishes
   $\mathrm{Re}\,\mathrm{Tr}\,\Phi(\mathbb{E}_P[F]) \le
   \mathrm{Re}\,\mathrm{Tr}\,\mathbb{E}_P[\Phi(F)]$, yielding nonnegativity of
   $H_\Phi(F; P)$ and $H_\Phi(F \mid Y; P)$ (`matrixPhiEntropy_nonneg`,
   `condMatrixPhiEntropy_nonneg`) as well as monotonicity under coarse-graining
   (`matrixPhiEntropy_condExp_comp_le`).
4. **Classical-quantum (cq) ensemble bridge**: specializing to $\Phi(t) = t \log t$ on density
   matrices recovers the Holevo information divided by $|\iota|$
   (`matrixPhiEntropy_mulLog_eq_holevo`) and, via the block-diagonal cq joint density matrix
   `cqDensityMatrix F P` with entropy `vonNeumannEntropy_cqDensityMatrix`, the quantum mutual
   information formula `matrixPhiEntropy_mulLog_eq_quantumMutualInfo_div`, accompanied by a
   non-commuting two-level qubit witness (`exists_fin_two_matrixPhiEntropy_pos_and_zero`).

## Main definitions

- `PaperLib.InformationTheory.normTrace`: normalized real trace of a square matrix.
- `PaperLib.InformationTheory.expectMatrix`, `PaperLib.InformationTheory.condExpMatrix`:
  finite-space matrix expectation and conditional matrix expectation.
- `PaperLib.InformationTheory.matrixPhiEntropy`,
  `PaperLib.InformationTheory.condMatrixPhiEntropy`: matrix $\Phi$-entropy and conditional
  matrix $\Phi$-entropy.
- `PaperLib.InformationTheory.cqDensityMatrix`: block-diagonal classical-quantum joint density
  matrix.

## Main results

- `PaperLib.InformationTheory.normTrace_def`, `PaperLib.InformationTheory.normTrace_zero`,
  `PaperLib.InformationTheory.normTrace_one`, `PaperLib.InformationTheory.normTrace_add`,
  `PaperLib.InformationTheory.normTrace_smul`, `PaperLib.InformationTheory.normTrace_nonneg`.
- `PaperLib.InformationTheory.expectMatrix_def`,
  `PaperLib.InformationTheory.expectMatrix_isHermitian`,
  `PaperLib.InformationTheory.expectMatrix_posSemidef`,
  `PaperLib.InformationTheory.expectMatrix_posDef`,
  `PaperLib.InformationTheory.trace_expectMatrix`.
- `PaperLib.InformationTheory.matrixPhiEntropy_def`,
  `PaperLib.InformationTheory.condExpMatrix_def`,
  `PaperLib.InformationTheory.condExpMatrix_posSemidef`,
  `PaperLib.InformationTheory.condExpMatrix_posDef`,
  `PaperLib.InformationTheory.expectMatrix_condExpMatrix`,
  `PaperLib.InformationTheory.condExpMatrix_comp_eq`.
- `PaperLib.InformationTheory.condMatrixPhiEntropy_def`,
  `PaperLib.InformationTheory.condMatrixPhiEntropy_eq_sum_comap`,
  `PaperLib.InformationTheory.matrixPhiEntropy_eq_condExp_add_condMatrixPhiEntropy`.
- `PaperLib.InformationTheory.trace_cfc_expectMatrix_le`,
  `PaperLib.InformationTheory.matrixPhiEntropy_nonneg`,
  `PaperLib.InformationTheory.condMatrixPhiEntropy_nonneg`,
  `PaperLib.InformationTheory.matrixPhiEntropy_condExp_comp_le`.
- `PaperLib.InformationTheory.cqDensityMatrix_def`,
  `PaperLib.InformationTheory.cqDensityMatrix_apply`,
  `PaperLib.InformationTheory.cqDensityMatrix_isHermitian`,
  `PaperLib.InformationTheory.cqDensityMatrix_posSemidef`,
  `PaperLib.InformationTheory.trace_cqDensityMatrix_eq_one`,
  `PaperLib.InformationTheory.vonNeumannEntropy_cqDensityMatrix`,
  `PaperLib.InformationTheory.matrixPhiEntropy_mulLog_eq_holevo`,
  `PaperLib.InformationTheory.matrixPhiEntropy_mulLog_eq_quantumMutualInfo_div`,
  `PaperLib.InformationTheory.exists_fin_two_matrixPhiEntropy_pos_and_zero`.

## References

- R. Y. Chen and J. A. Tropp, *Subadditivity of matrix $\varphi$-entropy and concentration of
  random matrices*, Electronic Journal of Probability 19 (2014), no. 27, 1–30,
  DOI: 10.1214/EJP.v19-2964.
- R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997,
  DOI: 10.1007/978-1-4612-0653-8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix InformationTheory
open scoped BigOperators ComplexOrder InnerProductSpace Kronecker MatrixOrder

namespace PaperLib.InformationTheory

section NormTrace

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- The normalized real trace `RCLike.re A.trace / Fintype.card ι` of a square matrix `A` over an
`RCLike` scalar field (totalized to `0` when `ι` is empty). -/
def normTrace (A : Matrix ι ι 𝕜) : ℝ :=
  RCLike.re A.trace / Fintype.card ι

/-- Definitional unfolding of `normTrace`. -/
theorem normTrace_def (A : Matrix ι ι 𝕜) :
    normTrace A = RCLike.re A.trace / Fintype.card ι :=
  (rfl)

/-- The normalized trace of the zero matrix vanishes. -/
@[simp, grind =]
theorem normTrace_zero : normTrace (0 : Matrix ι ι 𝕜) = 0 := by
  simp [normTrace_def]

/-- The normalized trace of the identity matrix on a nonempty index type equals `1`. -/
@[simp]
theorem normTrace_one [DecidableEq ι] [Nonempty ι] : normTrace (1 : Matrix ι ι 𝕜) = 1 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [normTrace_def, trace_one, RCLike.natCast_re, div_self hcard]

/-- Additivity of the normalized trace. -/
theorem normTrace_add (A B : Matrix ι ι 𝕜) :
    normTrace (A + B) = normTrace A + normTrace B := by
  simp [normTrace_def, trace_add, add_div]

/-- Real scalar homogeneity of the normalized trace. -/
theorem normTrace_smul (c : ℝ) (A : Matrix ι ι 𝕜) :
    normTrace (c • A) = c * normTrace A := by
  rw [normTrace_def, trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, mul_div_assoc,
    normTrace_def]

private lemma normTrace_sum {γ : Type*} (s : Finset γ) (f : γ → Matrix ι ι 𝕜) :
    normTrace (∑ x ∈ s, f x) = ∑ x ∈ s, normTrace (f x) := by
  simp [normTrace_def, trace_sum, Finset.sum_div]

/-- The normalized trace of a positive semidefinite matrix is nonnegative. -/
theorem normTrace_nonneg {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    0 ≤ normTrace A := by
  classical
  rw [normTrace_def]
  have htr : 0 ≤ RCLike.re A.trace := by
    rw [hA.1.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using hA.eigenvalues_nonneg i
  exact div_nonneg htr (Nat.cast_nonneg _)

end NormTrace

section ExpectMatrix

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- The matrix expectation `∑ x : α, P.real {x} • F x` of a matrix-valued function `F` on a
finite measurable space `α` with respect to a measure `P`. -/
def expectMatrix {α : Type*} [Fintype α] [MeasurableSpace α]
    (F : α → Matrix ι ι 𝕜) (P : Measure α) : Matrix ι ι 𝕜 :=
  ∑ x : α, P.real {x} • F x

/-- Definitional unfolding of `expectMatrix`. -/
theorem expectMatrix_def {α : Type*} [Fintype α] [MeasurableSpace α]
    (F : α → Matrix ι ι 𝕜) (P : Measure α) :
    expectMatrix F P = ∑ x : α, P.real {x} • F x :=
  (rfl)

/-- The expectation of a family of Hermitian matrices is Hermitian. -/
theorem expectMatrix_isHermitian {α : Type*} [Fintype α] [MeasurableSpace α]
    {F : α → Matrix ι ι 𝕜} (hF : ∀ x, (F x).IsHermitian) (P : Measure α) :
    (expectMatrix F P).IsHermitian := by
  rw [expectMatrix_def, IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [conjTranspose_smul, star_trivial, (hF x).eq]

/-- The expectation of a family of positive semidefinite matrices is positive semidefinite. -/
theorem expectMatrix_posSemidef {α : Type*} [Fintype α] [MeasurableSpace α]
    {F : α → Matrix ι ι 𝕜} (hF : ∀ x, (F x).PosSemidef) (P : Measure α) :
    (expectMatrix F P).PosSemidef :=
  posSemidef_sum Finset.univ fun x _ ↦ (hF x).smul measureReal_nonneg

private lemma measureReal_univ_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] :
    P.real Set.univ = ∑ x : α, P.real {x} := by
  rw [← Finset.coe_univ, Measure.real, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
  rfl

/-- The expectation of a family of positive definite matrices under a probability measure on a
measurable singleton space is positive definite. -/
theorem expectMatrix_posDef {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {F : α → Matrix ι ι 𝕜} (hF : ∀ x, (F x).PosDef)
    (P : Measure α) [IsProbabilityMeasure P] :
    (expectMatrix F P).PosDef := by
  classical
  have hsum : ∑ x : α, P.real {x} = 1 := by
    rw [← measureReal_univ_eq_sum, probReal_univ]
  obtain ⟨x₀, -, hx₀⟩ : ∃ x₀ ∈ (Finset.univ : Finset α), P.real {x₀} ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ x : α, P.real {x} = 0 := Finset.sum_eq_zero hall
    exact one_ne_zero (hsum.symm.trans h0)
  have hx₀_pos : 0 < P.real {x₀} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hx₀)
  rw [expectMatrix_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
  exact ((hF x₀).smul hx₀_pos).add_posSemidef
    (posSemidef_sum _ fun x _ ↦ (hF x).posSemidef.smul measureReal_nonneg)

/-- The trace of `expectMatrix F P` equals `∑ x : α, (P.real {x} : 𝕜) * (F x).trace`. -/
theorem trace_expectMatrix [Fintype ι] {α : Type*} [Fintype α] [MeasurableSpace α]
    (F : α → Matrix ι ι 𝕜) (P : Measure α) :
    (expectMatrix F P).trace = ∑ x : α, (P.real {x} : 𝕜) * (F x).trace := by
  simp only [expectMatrix_def, trace_sum, trace_smul, RCLike.real_smul_eq_coe_mul]

private lemma normTrace_expectMatrix [Fintype ι] {α : Type*} [Fintype α] [MeasurableSpace α]
    (F : α → Matrix ι ι 𝕜) (P : Measure α) :
    normTrace (expectMatrix F P) = ∑ x : α, P.real {x} * normTrace (F x) := by
  rw [expectMatrix_def, normTrace_sum]
  exact Finset.sum_congr rfl fun x _ ↦ normTrace_smul _ _

end ExpectMatrix

section CondExpMatrix

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- The conditional matrix expectation `𝔼[F | Y = y]` of `F : α → Matrix ι ι 𝕜` given `Y : α → β`
under a measure `P` (with totalized `0⁻¹ = 0` on null fibers). -/
def condExpMatrix {α β : Type*} [Fintype α] [DecidableEq β] [MeasurableSpace α]
    (F : α → Matrix ι ι 𝕜) (Y : α → β) (P : Measure α) (y : β) : Matrix ι ι 𝕜 :=
  (P.real (Y ⁻¹' {y}))⁻¹ •
    ∑ x ∈ Finset.univ.filter (fun x ↦ Y x = y), P.real {x} • F x

/-- Definitional unfolding of `condExpMatrix`. -/
theorem condExpMatrix_def {α β : Type*} [Fintype α] [DecidableEq β] [MeasurableSpace α]
    (F : α → Matrix ι ι 𝕜) (Y : α → β) (P : Measure α) (y : β) :
    condExpMatrix F Y P y =
      (P.real (Y ⁻¹' {y}))⁻¹ •
        ∑ x ∈ Finset.univ.filter (fun x ↦ Y x = y), P.real {x} • F x :=
  (rfl)

/-- Conditioning preserves positive semidefiniteness fiberwise. -/
theorem condExpMatrix_posSemidef {α β : Type*} [Fintype α] [DecidableEq β] [MeasurableSpace α]
    {F : α → Matrix ι ι 𝕜} (hF : ∀ x, (F x).PosSemidef) (Y : α → β) (P : Measure α) (y : β) :
    (condExpMatrix F Y P y).PosSemidef := by
  rw [condExpMatrix_def]
  exact (posSemidef_sum _ fun x _ ↦ (hF x).smul measureReal_nonneg).smul
    (inv_nonneg.2 measureReal_nonneg)

/-- On any non-null fiber of a finite measure, conditioning preserves positive definiteness. -/
theorem condExpMatrix_posDef {α β : Type*} [Fintype α] [DecidableEq β] [MeasurableSpace α]
    [MeasurableSingletonClass α] {F : α → Matrix ι ι 𝕜} (hF : ∀ x, (F x).PosDef)
    (Y : α → β) {P : Measure α} [IsFiniteMeasure P] {y : β} (hy : P (Y ⁻¹' {y}) ≠ 0) :
    (condExpMatrix F Y P y).PosDef := by
  classical
  have hpre_eq : Y ⁻¹' {y} = ↑(Finset.univ.filter (fun x ↦ Y x = y)) := by
    ext x; simp
  have hpos_pre : 0 < P.real (Y ⁻¹' {y}) := ENNReal.toReal_pos hy (measure_ne_top P _)
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ :
      ∃ x₀ ∈ Finset.univ.filter (fun x ↦ Y x = y), P.real {x₀} ≠ 0 := by
    by_contra hall
    push Not at hall
    have hP0 : P (Y ⁻¹' {y}) = 0 := by
      rw [hpre_eq, ← sum_measure_singleton]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx0 := hall x hx
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hx0
      exact hx0.resolve_right (measure_ne_top P _)
    exact hy hP0
  have hx₀_pos : 0 < P.real {x₀} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hx₀_ne)
  rw [condExpMatrix_def, ← Finset.add_sum_erase _ _ hx₀_mem]
  exact (((hF x₀).smul hx₀_pos).add_posSemidef
    (posSemidef_sum _ fun x _ ↦ (hF x).posSemidef.smul measureReal_nonneg)).smul
    (inv_pos.2 hpos_pre)

private lemma measurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma measureReal_preimage_smul_condExpMatrix {α β : Type*} [Fintype α] [DecidableEq β]
    [MeasurableSpace α] (F : α → Matrix ι ι 𝕜) (Y : α → β)
    (P : Measure α) [IsFiniteMeasure P] (y : β) :
    P.real (Y ⁻¹' {y}) • condExpMatrix F Y P y =
      ∑ x ∈ Finset.univ.filter (fun x ↦ Y x = y), P.real {x} • F x := by
  rw [condExpMatrix_def, smul_smul]
  by_cases hy : P.real (Y ⁻¹' {y}) = 0
  · rw [hy, zero_mul, zero_smul]
    have hP0 : P (Y ⁻¹' {y}) = 0 := by
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hy
      exact hy.resolve_right (measure_ne_top P _)
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxy : Y x = y := (Finset.mem_filter.1 hx).2
    have hsub : ({x} : Set α) ⊆ Y ⁻¹' {y} := fun z hz ↦ by
      rw [Set.mem_singleton_iff] at hz; subst hz; simp [hxy]
    have hx0 : P.real {x} = 0 := by
      rw [Measure.real, measure_mono_null hsub hP0, ENNReal.toReal_zero]
    rw [hx0, zero_smul]
  · rw [mul_inv_cancel₀ hy, one_smul]

/-- **Tower law for conditional matrix expectation**: `𝔼[𝔼[F | Y]] = 𝔼[F]`. -/
theorem expectMatrix_condExpMatrix {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (F : α → Matrix ι ι 𝕜) (Y : α → β) (P : Measure α)
    [IsFiniteMeasure P] :
    expectMatrix (condExpMatrix F Y P) (P.map Y) = expectMatrix F P := by
  have hY : Measurable Y := measurable_of_finite Y
  rw [expectMatrix_def, expectMatrix_def]
  have hterm : ∀ y : β, (P.map Y).real {y} • condExpMatrix F Y P y =
      ∑ x ∈ Finset.univ.filter (fun x ↦ Y x = y), P.real {x} • F x := fun y ↦ by
    rw [Measure.real, Measure.map_apply hY (measurableSet_singleton y), ← Measure.real,
      measureReal_preimage_smul_condExpMatrix]
  simp_rw [hterm]
  exact Finset.sum_fiberwise Finset.univ Y fun x ↦ P.real {x} • F x

/-- **Iterated conditioning (tower property on fibers)**: conditioning `𝔼[F | Y]` further on `g`
under `Y_# P` coincides with conditioning `F` directly on `g ∘ Y` under `P`. -/
theorem condExpMatrix_comp_eq {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [DecidableEq γ] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (F : α → Matrix ι ι 𝕜) (Y : α → β) (g : β → γ)
    (P : Measure α) [IsFiniteMeasure P] :
    condExpMatrix (condExpMatrix F Y P) g (P.map Y) = condExpMatrix F (g ∘ Y) P := by
  have hY : Measurable Y := measurable_of_finite Y
  ext1 z
  rw [condExpMatrix_def, condExpMatrix_def]
  have hpre : (P.map Y).real (g ⁻¹' {z}) = P.real ((g ∘ Y) ⁻¹' {z}) := by
    rw [Measure.real, Measure.map_apply hY (Set.toFinite (g ⁻¹' {z})).measurableSet,
      Set.preimage_comp, Measure.real]
  have hinner :
      (∑ y ∈ Finset.univ.filter (fun y ↦ g y = z),
        (P.map Y).real {y} • condExpMatrix F Y P y) =
      ∑ x ∈ Finset.univ.filter (fun x ↦ (g ∘ Y) x = z), P.real {x} • F x := by
    have hterm : ∀ y : β, (P.map Y).real {y} • condExpMatrix F Y P y =
        ∑ x ∈ Finset.univ.filter (fun x ↦ Y x = y), P.real {x} • F x := fun y ↦ by
      rw [Measure.real, Measure.map_apply hY (measurableSet_singleton y), ← Measure.real,
        measureReal_preimage_smul_condExpMatrix]
    simp_rw [hterm]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun x ↦ (g ∘ Y) x = z))
      (t := Finset.univ.filter (fun y ↦ g y = z)) (g := Y)
      (fun x hx ↦ by simpa using hx) (fun x ↦ P.real {x} • F x)
    rw [← hfib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyz : g y = z := (Finset.mem_filter.1 hy).2
    have hfilt :
        (Finset.univ.filter (fun x ↦ (g ∘ Y) x = z)).filter (fun x ↦ Y x = y) =
          Finset.univ.filter (fun x ↦ Y x = y) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, true_and]
      exact ⟨fun ⟨_, hxy⟩ ↦ hxy, fun hxy ↦ ⟨hxy ▸ hyz, hxy⟩⟩
    rw [hfilt]
  rw [hpre, hinner]

end CondExpMatrix

section MatrixPhiEntropyAndConditioning

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The matrix $\Phi$-entropy of a matrix-valued random variable
$F : \alpha \to M_\iota(\mathbb{k})$ under a measure $P$, defined via the normalized trace and
Hermitian functional calculus as
`normTrace (expectMatrix (fun x ↦ cfc Φ (F x)) P) - normTrace (cfc Φ (expectMatrix F P))`. -/
def matrixPhiEntropy (Φ : ℝ → ℝ) {α : Type*} [Fintype α] [MeasurableSpace α]
    (F : α → Matrix ι ι 𝕜) (P : Measure α) : ℝ :=
  normTrace (expectMatrix (fun x ↦ cfc Φ (F x)) P) - normTrace (cfc Φ (expectMatrix F P))

/-- Definitional unfolding of `matrixPhiEntropy`. -/
theorem matrixPhiEntropy_def (Φ : ℝ → ℝ) {α : Type*} [Fintype α] [MeasurableSpace α]
    (F : α → Matrix ι ι 𝕜) (P : Measure α) :
    matrixPhiEntropy Φ F P =
      normTrace (expectMatrix (fun x ↦ cfc Φ (F x)) P) -
        normTrace (cfc Φ (expectMatrix F P)) :=
  (rfl)

/-- The conditional matrix $\Phi$-entropy $H_\Phi(F \mid Y; P)$ of `F` given `Y` under `P`. -/
def condMatrixPhiEntropy (Φ : ℝ → ℝ) {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [MeasurableSpace α] (F : α → Matrix ι ι 𝕜) (Y : α → β) (P : Measure α) : ℝ :=
  ∑ y : β, P.real (Y ⁻¹' {y}) *
    (normTrace ((P.real (Y ⁻¹' {y}))⁻¹ •
      ∑ x ∈ Finset.univ.filter (fun x ↦ Y x = y), P.real {x} • cfc Φ (F x)) -
      normTrace (cfc Φ (condExpMatrix F Y P y)))

/-- Definitional unfolding of `condMatrixPhiEntropy`. -/
theorem condMatrixPhiEntropy_def (Φ : ℝ → ℝ) {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [MeasurableSpace α] (F : α → Matrix ι ι 𝕜) (Y : α → β) (P : Measure α) :
    condMatrixPhiEntropy Φ F Y P =
      ∑ y : β, P.real (Y ⁻¹' {y}) *
        (normTrace ((P.real (Y ⁻¹' {y}))⁻¹ •
          ∑ x ∈ Finset.univ.filter (fun x ↦ Y x = y), P.real {x} • cfc Φ (F x)) -
          normTrace (cfc Φ (condExpMatrix F Y P y))) :=
  (rfl)

/-- Equivalence of `condMatrixPhiEntropy` with the fiber-comap probability-weighted average of
`matrixPhiEntropy` over the fibers `{x : α // Y x = y}`. -/
theorem condMatrixPhiEntropy_eq_sum_comap (Φ : ℝ → ℝ) {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [MeasurableSpace α] [MeasurableSingletonClass α] (F : α → Matrix ι ι 𝕜)
    (Y : α → β) (P : Measure α) :
    condMatrixPhiEntropy Φ F Y P =
      ∑ y : β, P.real (Y ⁻¹' {y}) *
        matrixPhiEntropy Φ (fun x : {x : α // Y x = y} ↦ F x.1)
          (ENNReal.ofReal (P.real (Y ⁻¹' {y}))⁻¹ • (P.comap Subtype.val)) := by
  rw [condMatrixPhiEntropy_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : P.real (Y ⁻¹' {y}) = 0
  · simp [hy]
  have hy_pos : 0 < P.real (Y ⁻¹' {y}) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy)
  have hexp : ∀ G : α → Matrix ι ι 𝕜,
      expectMatrix (fun x : {x : α // Y x = y} ↦ G x.1)
        (ENNReal.ofReal (P.real (Y ⁻¹' {y}))⁻¹ • (P.comap Subtype.val)) =
      condExpMatrix G Y P y := by
    intro G
    rw [expectMatrix_def, condExpMatrix_def, Finset.smul_sum]
    have hsub :
        (∑ x : {x : α // Y x = y},
          (ENNReal.ofReal (P.real (Y ⁻¹' {y}))⁻¹ • (P.comap Subtype.val)).real {x} • G x.1) =
        ∑ x : {x : α // Y x = y}, (P.real (Y ⁻¹' {y}))⁻¹ • (P.real {x.1} • G x.1) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hcomap : (P.comap (Subtype.val : {a : α // Y a = y} → α)) {x} = P {x.1} := by
        rw [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun s _ ↦ (Set.toFinite _).measurableSet) _ (measurableSet_singleton x),
          Set.image_singleton]
      rw [Measure.real, smul_apply, smul_eq_mul, hcomap, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.2 hy_pos.le), ← Measure.real, smul_smul]
    exact hsub.trans (Finset.sum_subtype (Finset.univ.filter (fun x ↦ Y x = y))
      (fun x ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun x ↦ (P.real (Y ⁻¹' {y}))⁻¹ • (P.real {x} • G x))).symm
  congr 1
  rw [matrixPhiEntropy_def, ← condExpMatrix_def (fun x ↦ cfc Φ (F x)) Y P y,
    ← hexp (fun x ↦ cfc Φ (F x)), ← hexp F]

/-- **Additive chain rule for matrix $\Phi$-entropy**: for any $\Phi : \mathbb{R} \to \mathbb{R}$,
random matrices $F$, and measurable map $Y$,
`matrixPhiEntropy Φ F P = matrixPhiEntropy Φ (condExpMatrix F Y P) (P.map Y) +
condMatrixPhiEntropy Φ F Y P`. -/
theorem matrixPhiEntropy_eq_condExp_add_condMatrixPhiEntropy (Φ : ℝ → ℝ) {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (F : α → Matrix ι ι 𝕜)
    (Y : α → β) (P : Measure α) [IsFiniteMeasure P] :
    matrixPhiEntropy Φ F P =
      matrixPhiEntropy Φ (condExpMatrix F Y P) (P.map Y) + condMatrixPhiEntropy Φ F Y P := by
  have hY : Measurable Y := measurable_of_finite Y
  have htower_F : expectMatrix (condExpMatrix F Y P) (P.map Y) = expectMatrix F P :=
    expectMatrix_condExpMatrix F Y P
  have htower_cfc :
      expectMatrix (condExpMatrix (fun x ↦ cfc Φ (F x)) Y P) (P.map Y) =
        expectMatrix (fun x ↦ cfc Φ (F x)) P :=
    expectMatrix_condExpMatrix (fun x ↦ cfc Φ (F x)) Y P
  have hmap_real : ∀ y : β, (P.map Y).real {y} = P.real (Y ⁻¹' {y}) := fun y ↦ by
    rw [Measure.real, Measure.map_apply hY (measurableSet_singleton y), Measure.real]
  rw [matrixPhiEntropy_def, matrixPhiEntropy_def, condMatrixPhiEntropy_def, htower_F]
  have hsum1 :
      normTrace (expectMatrix (fun y ↦ cfc Φ (condExpMatrix F Y P y)) (P.map Y)) =
        ∑ y : β, P.real (Y ⁻¹' {y}) * normTrace (cfc Φ (condExpMatrix F Y P y)) := by
    rw [normTrace_expectMatrix]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hmap_real y]
  have hsum2 :
      normTrace (expectMatrix (fun x ↦ cfc Φ (F x)) P) =
        ∑ y : β, P.real (Y ⁻¹' {y}) *
          normTrace ((P.real (Y ⁻¹' {y}))⁻¹ •
            ∑ x ∈ Finset.univ.filter (fun x ↦ Y x = y), P.real {x} • cfc Φ (F x)) := by
    rw [← htower_cfc, normTrace_expectMatrix]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hmap_real y, condExpMatrix_def]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsum1, hsum2]
  ring

end MatrixPhiEntropyAndConditioning

section PeierlsBogoliubovAndDataProcessing

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Peierls–Bogoliubov trace Jensen inequality**: for any $\Phi : \mathbb{R} \to \mathbb{R}$
convex on $[0, \infty)$ and any positive semidefinite random matrix $F$ under a probability measure
$P$, $\mathrm{Re}\,\mathrm{Tr}\,\Phi(\mathbb{E}_P[F]) \le
\mathrm{Re}\,\mathrm{Tr}\,\mathbb{E}_P[\Phi(F)]$. -/
theorem trace_cfc_expectMatrix_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ)
    {F : α → Matrix ι ι 𝕜} (hF : ∀ x, (F x).PosSemidef)
    (P : Measure α) [IsProbabilityMeasure P] :
    RCLike.re (cfc Φ (expectMatrix F P)).trace ≤
      RCLike.re (expectMatrix (fun x ↦ cfc Φ (F x)) P).trace := by
  set A : Matrix ι ι 𝕜 := expectMatrix F P
  have hA : A.PosSemidef := expectMatrix_posSemidef hF P
  set u := hA.1.eigenvectorBasis
  set lam := hA.1.eigenvalues
  have hP_sum : ∑ x : α, P.real {x} = 1 := by
    rw [← measureReal_univ_eq_sum, probReal_univ]
  have htoLin_A : A.toEuclideanLin =
      ∑ x : α, (P.real {x} : 𝕜) • (F x).toEuclideanLin := by
    ext v j
    simp only [A, expectMatrix_def, LinearMap.sum_apply, LinearMap.smul_apply, toLpLin_apply,
      sum_mulVec, smul_mulVec, RCLike.real_smul_eq_coe_mul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hlam_eq : ∀ i : ι,
      lam i = ∑ p : α × ι,
        (P.real {p.1} * ‖⟪u i, (hF p.1).1.eigenvectorBasis p.2⟫_𝕜‖ ^ 2) *
          (hF p.1).1.eigenvalues p.2 := by
    intro i
    have heig_inner : (lam i : 𝕜) = ⟪u i, A.toEuclideanLin (u i)⟫_𝕜 := by
      rw [hA.1.toEuclideanLin_eigenvectorBasis i, inner_smul_right, u.inner_eq_one i, mul_one]
    have hre_eig : lam i = RCLike.re ⟪u i, A.toEuclideanLin (u i)⟫_𝕜 := by
      rw [← heig_inner, RCLike.ofReal_re]
    rw [hre_eig, htoLin_A, LinearMap.sum_apply, inner_sum, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [LinearMap.smul_apply, inner_smul_right, RCLike.re_ofReal_mul]
    have hrepr : u i =
        ∑ j : ι, ⟪(hF x).1.eigenvectorBasis j, u i⟫_𝕜 • (hF x).1.eigenvectorBasis j :=
      ((hF x).1.eigenvectorBasis.sum_repr' (u i)).symm
    have hquad : ⟪u i, (F x).toEuclideanLin (u i)⟫_𝕜 =
        ∑ j : ι, ((hF x).1.eigenvalues j : 𝕜) *
          (‖⟪(hF x).1.eigenvectorBasis j, u i⟫_𝕜‖ : 𝕜) ^ 2 := by
      conv_lhs => rw [hrepr]
      exact (hF x).1.inner_toEuclideanLin_sum_smul_eigenvectorBasis _
    rw [hquad, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    rw [norm_inner_symm]
    ring
  have hjensen : ∀ i : ι,
      Φ (lam i) ≤ ∑ p : α × ι,
        (P.real {p.1} * ‖⟪u i, (hF p.1).1.eigenvectorBasis p.2⟫_𝕜‖ ^ 2) *
          Φ ((hF p.1).1.eigenvalues p.2) := by
    intro i
    rw [hlam_eq i]
    refine ConvexOn.map_sum_le hΦ (s := Set.Ici (0 : ℝ)) (t := Finset.univ)
      (w := fun p : α × ι ↦ P.real {p.1} * ‖⟪u i, (hF p.1).1.eigenvectorBasis p.2⟫_𝕜‖ ^ 2)
      (p := fun p : α × ι ↦ (hF p.1).1.eigenvalues p.2)
      (fun p _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)) ?_
      (fun p _ ↦ Set.mem_Ici.2 ((hF p.1).eigenvalues_nonneg p.2))
    rw [Fintype.sum_prod_type]
    have hinner1 : ∀ x : α, ∑ j : ι, ‖⟪u i, (hF x).1.eigenvectorBasis j⟫_𝕜‖ ^ 2 = 1 := by
      intro x
      rw [(hF x).1.eigenvectorBasis.sum_sq_norm_inner_left (u i), u.norm_eq_one i, one_pow]
    simp_rw [← Finset.mul_sum, hinner1, mul_one, hP_sum]
  rw [hA.1.trace_cfc Φ, map_sum]
  simp only [RCLike.ofReal_re]
  calc ∑ i : ι, Φ (lam i)
      ≤ ∑ i : ι, ∑ p : α × ι,
          (P.real {p.1} * ‖⟪u i, (hF p.1).1.eigenvectorBasis p.2⟫_𝕜‖ ^ 2) *
            Φ ((hF p.1).1.eigenvalues p.2) := Finset.sum_le_sum fun i _ ↦ hjensen i
    _ = ∑ p : α × ι,
          (P.real {p.1} * Φ ((hF p.1).1.eigenvalues p.2)) *
            ∑ i : ι, ‖⟪u i, (hF p.1).1.eigenvectorBasis p.2⟫_𝕜‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ x : α, P.real {x} * ∑ j : ι, Φ ((hF x).1.eigenvalues j) := by
        have hinner2 : ∀ (x : α) (j : ι),
            ∑ i : ι, ‖⟪u i, (hF x).1.eigenvectorBasis j⟫_𝕜‖ ^ 2 = 1 := fun x j ↦ by
          rw [u.sum_sq_norm_inner_right ((hF x).1.eigenvectorBasis j),
            (hF x).1.eigenvectorBasis.norm_eq_one j, one_pow]
        simp_rw [hinner2, mul_one, Fintype.sum_prod_type, ← Finset.mul_sum]
    _ = RCLike.re (expectMatrix (fun x ↦ cfc Φ (F x)) P).trace := by
        rw [trace_expectMatrix, map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [RCLike.re_ofReal_mul, (hF x).1.trace_cfc Φ, map_sum]
        simp only [RCLike.ofReal_re]

/-- **Nonnegativity of matrix $\Phi$-entropy**: for any $\Phi : \mathbb{R} \to \mathbb{R}$ convex on
$[0, \infty)$ and any positive semidefinite random matrix $F$ under a probability measure $P$,
`0 ≤ matrixPhiEntropy Φ F P`. -/
theorem matrixPhiEntropy_nonneg {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ)
    {F : α → Matrix ι ι 𝕜} (hF : ∀ x, (F x).PosSemidef)
    (P : Measure α) [IsProbabilityMeasure P] :
    0 ≤ matrixPhiEntropy Φ F P := by
  rw [matrixPhiEntropy_def, normTrace_def, normTrace_def, ← sub_div]
  exact div_nonneg (sub_nonneg.2 (trace_cfc_expectMatrix_le hΦ hF P)) (Nat.cast_nonneg _)

/-- **Nonnegativity of conditional matrix $\Phi$-entropy**: for any
$\Phi : \mathbb{R} \to \mathbb{R}$ convex on $[0, \infty)$ and any positive semidefinite random
matrix $F$ under a finite measure $P$, `0 ≤ condMatrixPhiEntropy Φ F Y P`. -/
theorem condMatrixPhiEntropy_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [MeasurableSpace α] [MeasurableSingletonClass α] {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ)
    {F : α → Matrix ι ι 𝕜} (hF : ∀ x, (F x).PosSemidef) (Y : α → β)
    (P : Measure α) [IsFiniteMeasure P] :
    0 ≤ condMatrixPhiEntropy Φ F Y P := by
  rw [condMatrixPhiEntropy_def]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  by_cases hy : P (Y ⁻¹' {y}) = 0
  · simp [Measure.real, hy]
  have hs : MeasurableSet (Y ⁻¹' {y}) := (Set.toFinite _).measurableSet
  let Py : Measure α := (P (Y ⁻¹' {y}))⁻¹ • P.restrict (Y ⁻¹' {y})
  have hPy : IsProbabilityMeasure Py := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hy (measure_ne_top P _)]⟩
  have hPy_real : ∀ x : α, Py.real {x} =
      if Y x = y then (P.real (Y ⁻¹' {y}))⁻¹ * P.real {x} else 0 := by
    intro x
    rw [Measure.real, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hxy : Y x = y
    · have hinter : ({x} : Set α) ∩ Y ⁻¹' {y} = {x} :=
        Set.inter_eq_left.2 fun z hz ↦ by rw [Set.mem_singleton_iff] at hz; subst hz; simp [hxy]
      simp only [hxy, ↓reduceIte, hinter, ENNReal.toReal_mul, ENNReal.toReal_inv]
      rw [← Measure.real, ← Measure.real]
    · have hinter : ({x} : Set α) ∩ Y ⁻¹' {y} = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl; exact hxy
      simp only [hxy, ↓reduceIte, hinter, measure_empty, mul_zero, ENNReal.toReal_zero]
  have hexp_Py : ∀ G : α → Matrix ι ι 𝕜, expectMatrix G Py = condExpMatrix G Y P y := by
    intro G
    rw [expectMatrix_def, condExpMatrix_def, Finset.smul_sum]
    simp_rw [hPy_real, ite_smul, zero_smul, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_smul]
  have hnonneg := matrixPhiEntropy_nonneg hΦ hF Py
  rw [matrixPhiEntropy_def, hexp_Py (fun x ↦ cfc Φ (F x)), hexp_Py F, condExpMatrix_def] at hnonneg
  exact mul_nonneg measureReal_nonneg hnonneg

/-- **Data-processing inequality for conditional matrix expectation**: for $\Phi$ convex on
$[0, \infty)$ and positive semidefinite random matrices $F$, coarse-graining $Y$ to $g \circ Y$
decreases matrix $\Phi$-entropy:
`matrixPhiEntropy Φ (condExpMatrix F (g ∘ Y) P) (P.map (g ∘ Y)) ≤
matrixPhiEntropy Φ (condExpMatrix F Y P) (P.map Y)`. -/
theorem matrixPhiEntropy_condExp_comp_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ (Set.Ici 0) Φ) {F : α → Matrix ι ι 𝕜}
    (hF : ∀ x, (F x).PosSemidef) (Y : α → β) (g : β → γ)
    (P : Measure α) [IsFiniteMeasure P] :
    matrixPhiEntropy Φ (condExpMatrix F (g ∘ Y) P) (P.map (g ∘ Y)) ≤
      matrixPhiEntropy Φ (condExpMatrix F Y P) (P.map Y) := by
  have hY : Measurable Y := measurable_of_finite Y
  have hg : Measurable g := measurable_of_finite g
  have hchain := matrixPhiEntropy_eq_condExp_add_condMatrixPhiEntropy Φ
    (condExpMatrix F Y P) g (P.map Y)
  have hnonneg : 0 ≤ condMatrixPhiEntropy Φ (condExpMatrix F Y P) g (P.map Y) :=
    condMatrixPhiEntropy_nonneg hΦ (fun y ↦ condExpMatrix_posSemidef hF Y P y) g (P.map Y)
  rw [condExpMatrix_comp_eq F Y g P, Measure.map_map hg hY] at hchain
  linarith

end PeierlsBogoliubovAndDataProcessing

section ClassicalQuantumBridge

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma re_trace_cfc_mulLog (A : Matrix ι ι 𝕜) :
    RCLike.re (cfc (fun t : ℝ ↦ t * Real.log t) A).trace = -A.vonNeumannEntropy := by
  have hfun : (fun t : ℝ ↦ t * Real.log t) = fun t : ℝ ↦ -Real.negMulLog t := by
    ext t; simp [Real.negMulLog]
  rw [hfun, cfc_neg, trace_neg, map_neg, vonNeumannEntropy_def]

/-- **Holevo information identity**: for $\Phi(t) = t \log t$, the matrix $\Phi$-entropy equals
the Holevo information $\chi(P, F) = S(\mathbb{E}_P[F]) - \sum_x P(\{x\}) S(F(x))$ divided by
`Fintype.card ι`. -/
theorem matrixPhiEntropy_mulLog_eq_holevo {α : Type*} [Fintype α] [MeasurableSpace α]
    (F : α → Matrix ι ι 𝕜) (P : Measure α) :
    matrixPhiEntropy (fun t : ℝ ↦ t * Real.log t) F P =
      ((expectMatrix F P).vonNeumannEntropy - ∑ x : α, P.real {x} * (F x).vonNeumannEntropy) /
        Fintype.card ι := by
  rw [matrixPhiEntropy_def, normTrace_expectMatrix, normTrace_def, re_trace_cfc_mulLog]
  have hterm : ∀ x : α, P.real {x} * normTrace (cfc (fun t : ℝ ↦ t * Real.log t) (F x)) =
      -(P.real {x} * (F x).vonNeumannEntropy) / Fintype.card ι := fun x ↦ by
    rw [normTrace_def, re_trace_cfc_mulLog]
    ring
  have hsum : (∑ x : α, -(P.real {x} * (F x).vonNeumannEntropy) / (Fintype.card ι : ℝ)) =
      -(∑ x : α, P.real {x} * (F x).vonNeumannEntropy) / Fintype.card ι := by
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  simp_rw [hterm]
  rw [hsum]
  ring

end ClassicalQuantumBridge

section ClassicalQuantumMatrix

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- The block-diagonal classical-quantum (cq) joint matrix
`ρ_{XU} = ∑ x, P.real {x} • (|x⟩⟨x| ⊗ F x)` on `(α × ι) × (α × ι)`. -/
def cqDensityMatrix {α : Type*} [DecidableEq α] [MeasurableSpace α]
    (F : α → Matrix ι ι 𝕜) (P : Measure α) : Matrix (α × ι) (α × ι) 𝕜 :=
  Matrix.of fun p q : α × ι ↦ if p.1 = q.1 then P.real {p.1} • F p.1 p.2 q.2 else 0

/-- Definitional unfolding of `cqDensityMatrix`. -/
theorem cqDensityMatrix_def {α : Type*} [DecidableEq α] [MeasurableSpace α]
    (F : α → Matrix ι ι 𝕜) (P : Measure α) :
    cqDensityMatrix F P =
      Matrix.of fun p q : α × ι ↦ if p.1 = q.1 then P.real {p.1} • F p.1 p.2 q.2 else 0 :=
  (rfl)

/-- Entrywise evaluation of `cqDensityMatrix`. -/
@[simp, grind =]
theorem cqDensityMatrix_apply {α : Type*} [DecidableEq α] [MeasurableSpace α]
    (F : α → Matrix ι ι 𝕜) (P : Measure α) (p q : α × ι) :
    cqDensityMatrix F P p q = if p.1 = q.1 then P.real {p.1} • F p.1 p.2 q.2 else 0 :=
  (rfl)

/-- The classical-quantum matrix `cqDensityMatrix F P` is Hermitian whenever each `F x` is
Hermitian. -/
theorem cqDensityMatrix_isHermitian {α : Type*} [DecidableEq α] [MeasurableSpace α]
    {F : α → Matrix ι ι 𝕜} (hF : ∀ x, (F x).IsHermitian) (P : Measure α) :
    (cqDensityMatrix F P).IsHermitian := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [conjTranspose_apply, cqDensityMatrix_apply, RCLike.real_smul_eq_coe_mul]
  by_cases hxy : x = y
  · subst hxy
    have hFx : star (F x j i) = F x i j := by
      simpa [conjTranspose_apply] using congr_fun₂ (hF x).eq i j
    simp only [↓reduceIte, star_mul, RCLike.star_def, RCLike.conj_ofReal, hFx, mul_comm]
  · simp [hxy, Ne.symm hxy]

end ClassicalQuantumMatrix

section ClassicalQuantumState

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- The classical-quantum matrix `cqDensityMatrix F P` is positive semidefinite whenever each `F x`
is positive semidefinite. -/
theorem cqDensityMatrix_posSemidef {α : Type*} [Finite ι] [Finite α] [DecidableEq α]
    [MeasurableSpace α] {F : α → Matrix ι ι 𝕜} (hF : ∀ x, (F x).PosSemidef) (P : Measure α) :
    (cqDensityMatrix F P).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite α
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (cqDensityMatrix_isHermitian (fun x ↦ (hF x).1) P) fun v ↦ ?_
  have hcollapse : ∀ (x : α) (i : ι),
      (∑ y : α, ∑ j : ι,
        star (v (x, i)) * (if x = y then (P.real {x} : 𝕜) * F x i j else 0) * v (y, j)) =
      ∑ j : ι, (P.real {x} : 𝕜) * (star (v (x, i)) * F x i j * v (x, j)) := by
    intro x i
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · intro y _ hyx
      simp [Ne.symm hyx]
    · simp
  have hquad : star v ⬝ᵥ (cqDensityMatrix F P) *ᵥ v =
      ∑ x : α, (P.real {x} : 𝕜) *
        (star (fun i ↦ v (x, i)) ⬝ᵥ (F x) *ᵥ (fun i ↦ v (x, i))) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, cqDensityMatrix_apply,
      Pi.star_apply, RCLike.real_smul_eq_coe_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hi : ∀ i : ι,
        star (v (x, i)) * (∑ y : α, ∑ j : ι,
          (if x = y then (P.real {x} : 𝕜) * F x i j else 0) * v (y, j)) =
        (P.real {x} : 𝕜) * (star (v (x, i)) * ∑ j : ι, F x i j * v (x, j)) := by
      intro i
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · intro y _ hyx
        simp [Ne.symm hyx]
      · simp
    simp_rw [hi, ← Finset.mul_sum]
  rw [hquad]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  exact mul_nonneg (RCLike.ofReal_nonneg.2 measureReal_nonneg)
    ((hF x).dotProduct_mulVec_nonneg (fun i ↦ v (x, i)))

/-- When each `F x` has unit trace and `P` is a probability measure on a measurable singleton space,
`cqDensityMatrix F P` has unit trace. -/
theorem trace_cqDensityMatrix_eq_one [Fintype ι] {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {F : α → Matrix ι ι 𝕜}
    (htr : ∀ x, (F x).trace = 1) (P : Measure α) [IsProbabilityMeasure P] :
    (cqDensityMatrix F P).trace = 1 := by
  simp only [trace, diag_apply, Fintype.sum_prod_type, cqDensityMatrix_apply, ↓reduceIte,
    RCLike.real_smul_eq_coe_mul, ← Finset.mul_sum]
  have htr' : ∀ x : α, ∑ i : ι, F x i i = 1 := fun x ↦ htr x
  simp_rw [htr', mul_one, ← RCLike.ofReal_sum, ← measureReal_univ_eq_sum, probReal_univ,
    RCLike.ofReal_one]

end ClassicalQuantumState

section ClassicalQuantumEntropy

private def blockIso (𝕜 ι : Type*) [RCLike 𝕜] [DecidableEq ι] {α : Type*} [DecidableEq α]
    (x : α) : Matrix (α × ι) ι 𝕜 :=
  Matrix.of fun p j ↦ if p.1 = x then (1 : Matrix ι ι 𝕜) p.2 j else 0

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma blockIso_conjTranspose_mul_self {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    (blockIso 𝕜 ι x)ᴴ * blockIso 𝕜 ι x = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, blockIso, Matrix.of_apply,
    Fintype.sum_prod_type, RCLike.star_def]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · intro y _ hyx
    simp [hyx]
  · exact fun h ↦ absurd (Finset.mem_univ x) h

private lemma blockIso_conjTranspose_mul_of_ne {α : Type*} [Fintype α] [DecidableEq α]
    {x y : α} (hxy : x ≠ y) :
    (blockIso 𝕜 ι x)ᴴ * blockIso 𝕜 ι y = 0 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, blockIso, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hzx : z = x
  · subst hzx; simp [hxy]
  · simp [hzx]

private lemma cqDensityMatrix_eq_sum_blockIso {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] (F : α → Matrix ι ι 𝕜) (P : Measure α) :
    cqDensityMatrix F P =
      ∑ x : α, blockIso 𝕜 ι x * (P.real {x} • F x) * (blockIso 𝕜 ι x)ᴴ := by
  ext ⟨y₁, i₁⟩ ⟨y₂, i₂⟩
  simp only [cqDensityMatrix_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply,
    conjTranspose_apply, blockIso, Matrix.of_apply, RCLike.real_smul_eq_coe_mul, RCLike.star_def]
  have hterm : ∀ x : α,
      (∑ k₂ : ι,
        (∑ k₁ : ι,
          (if y₁ = x then (1 : Matrix ι ι 𝕜) i₁ k₁ else 0) *
            ((P.real {x} : 𝕜) * F x k₁ k₂)) *
        (starRingEnd 𝕜) (if y₂ = x then (1 : Matrix ι ι 𝕜) i₂ k₂ else 0)) =
      if y₁ = x ∧ y₂ = x then (P.real {x} : 𝕜) * F x i₁ i₂ else 0 := by
    intro x
    by_cases hy₁ : y₁ = x <;> by_cases hy₂ : y₂ = x
    · rw [← hy₁, hy₂.trans hy₁.symm]
      simp only [↓reduceIte, Matrix.one_apply, and_self]
      have hinner : ∀ k₂ : ι,
          (∑ k₁ : ι, (if i₁ = k₁ then (1 : 𝕜) else 0) * ((P.real {y₁} : 𝕜) * F y₁ k₁ k₂)) =
          (P.real {y₁} : 𝕜) * F y₁ i₁ k₂ := fun k₂ ↦ by
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro k₁ _ hk₁
          simp [Ne.symm hk₁]
        · exact fun h ↦ absurd (Finset.mem_univ i₁) h
      simp_rw [hinner]
      rw [Finset.sum_eq_single i₂]
      · simp
      · intro k₂ _ hk₂
        simp [Ne.symm hk₂]
      · exact fun h ↦ absurd (Finset.mem_univ i₂) h
    · simp [hy₁, hy₂]
    · simp [hy₁, hy₂]
    · simp [hy₁, hy₂]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
  by_cases hy : y₁ = y₂
  · rcases hy with rfl
    rw [Finset.sum_eq_single y₁]
    · simp
    · intro x _ hxy
      simp [Ne.symm hxy]
    · exact fun h ↦ absurd (Finset.mem_univ y₁) h
  · simp only [hy, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hnot : ¬(y₁ = x ∧ y₂ = x) := by rintro ⟨rfl, rfl⟩; exact hy rfl
    simp [hnot]

private lemma aeval_sum_blockIso {α : Type*} [Fintype α] [DecidableEq α]
    (B : α → Matrix ι ι 𝕜) (q : Polynomial ℝ) (hq0 : q.eval 0 = 0) :
    Polynomial.aeval (∑ x : α, blockIso 𝕜 ι x * B x * (blockIso 𝕜 ι x)ᴴ)
        (q.map (algebraMap ℝ 𝕜)) =
      ∑ x : α, blockIso 𝕜 ι x * Polynomial.aeval (B x) (q.map (algebraMap ℝ 𝕜)) *
        (blockIso 𝕜 ι x)ᴴ := by
  have hpow : ∀ k : ℕ, 1 ≤ k →
      (∑ x : α, blockIso 𝕜 ι x * B x * (blockIso 𝕜 ι x)ᴴ) ^ k =
        ∑ x : α, blockIso 𝕜 ι x * (B x) ^ k * (blockIso 𝕜 ι x)ᴴ := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ n =>
        rw [pow_succ, ih (by omega), Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single x]
        · have h1 : (blockIso 𝕜 ι x)ᴴ * blockIso 𝕜 ι x = 1 :=
            blockIso_conjTranspose_mul_self x
          calc (blockIso 𝕜 ι x * B x ^ (n + 1) * (blockIso 𝕜 ι x)ᴴ) *
                (blockIso 𝕜 ι x * B x * (blockIso 𝕜 ι x)ᴴ)
              = blockIso 𝕜 ι x * (B x ^ (n + 1) *
                  (((blockIso 𝕜 ι x)ᴴ * blockIso 𝕜 ι x) * (B x * (blockIso 𝕜 ι x)ᴴ))) := by
                    simp only [Matrix.mul_assoc]
            _ = blockIso 𝕜 ι x * (B x ^ (n + 1) * (B x * (blockIso 𝕜 ι x)ᴴ)) := by
                  rw [h1, Matrix.one_mul]
            _ = blockIso 𝕜 ι x * B x ^ (n + 2) * (blockIso 𝕜 ι x)ᴴ := by
                  simp only [← Matrix.mul_assoc, ← pow_succ]
        · intro y _ hyx
          have h0 : (blockIso 𝕜 ι x)ᴴ * blockIso 𝕜 ι y = 0 :=
            blockIso_conjTranspose_mul_of_ne hyx.symm
          calc (blockIso 𝕜 ι x * B x ^ (n + 1) * (blockIso 𝕜 ι x)ᴴ) *
                (blockIso 𝕜 ι y * B y * (blockIso 𝕜 ι y)ᴴ)
              = blockIso 𝕜 ι x * (B x ^ (n + 1) *
                  (((blockIso 𝕜 ι x)ᴴ * blockIso 𝕜 ι y) * (B y * (blockIso 𝕜 ι y)ᴴ))) := by
                    simp only [Matrix.mul_assoc]
            _ = 0 := by rw [h0, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ x) h
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = 0
  · subst hk
    have hc0 : q.coeff 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero q).trans hq0
    simp [hc0]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    rw [hpow k hk1, Finset.smul_sum]

private lemma cfc_cqDensityMatrix {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    {F : α → Matrix ι ι 𝕜} (hF : ∀ x, (F x).IsHermitian) (P : Measure α)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    cfc f (cqDensityMatrix F P) =
      ∑ x : α, blockIso 𝕜 ι x * cfc f (P.real {x} • F x) * (blockIso 𝕜 ι x)ᴴ := by
  classical
  set B : α → Matrix ι ι 𝕜 := fun x ↦ P.real {x} • F x
  have hB : ∀ x, (B x).IsHermitian := fun x ↦ by
    rw [IsHermitian, conjTranspose_smul, star_trivial, (hF x).eq]
  set M : Matrix (α × ι) (α × ι) 𝕜 := cqDensityMatrix F P
  have hM : M.IsHermitian := cqDensityMatrix_isHermitian hF P
  set s : Finset ℝ :=
    insert 0 (M.finite_real_spectrum.toFinset ∪
      Finset.univ.biUnion fun x ↦ (B x).finite_real_spectrum.toFinset)
  set q : Polynomial ℝ := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hq0 : q.eval 0 = 0 := (hq 0 (Finset.mem_insert_self 0 _)).trans hf0
  have hM_eq : cfc f M = Polynomial.aeval M (q.map (algebraMap ℝ 𝕜)) := by
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial q M hM.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have hB_eq : ∀ x : α, cfc f (B x) = Polynomial.aeval (B x) (q.map (algebraMap ℝ 𝕜)) := by
    intro x
    rw [Polynomial.aeval_map_algebraMap, ← cfc_polynomial q (B x) (hB x).isSelfAdjoint]
    refine cfc_congr fun t ht ↦ (hq t ?_).symm
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨x, Finset.mem_univ x,
        (B x).finite_real_spectrum.mem_toFinset.2 ht⟩))
  rw [hM_eq, show M = cqDensityMatrix F P from rfl, cqDensityMatrix_eq_sum_blockIso F P,
    aeval_sum_blockIso B q hq0]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hB_eq x]

/-- **Entropy of a classical-quantum ensemble state**: for density matrices `F x`
(`(F x).PosSemidef` and `(F x).trace = 1`),
`S(ρ_{XU}) = H_P(X) + ∑ x, P.real {x} * S(F x)`. -/
theorem vonNeumannEntropy_cqDensityMatrix {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] {F : α → Matrix ι ι 𝕜} (hF : ∀ x, (F x).PosSemidef)
    (htr : ∀ x, (F x).trace = 1) (P : Measure α) :
    (cqDensityMatrix F P).vonNeumannEntropy =
      shannonEntropyRVReal id P + ∑ x : α, P.real {x} * (F x).vonNeumannEntropy := by
  rw [vonNeumannEntropy_def, cfc_cqDensityMatrix (fun x ↦ (hF x).1) P Real.negMulLog_zero,
    trace_sum, map_sum]
  have hterm : ∀ x : α,
      RCLike.re (blockIso 𝕜 ι x * cfc Real.negMulLog (P.real {x} • F x) *
          (blockIso 𝕜 ι x)ᴴ).trace =
        Real.negMulLog (P.real {x}) + P.real {x} * (F x).vonNeumannEntropy := by
    intro x
    rw [trace_conj_of_conjTranspose_mul_self (blockIso_conjTranspose_mul_self x),
      ← vonNeumannEntropy_def, (hF x).1.vonNeumannEntropy_smul (P.real {x}), htr x, RCLike.one_re,
      mul_one, add_comm]
  simp_rw [hterm, Finset.sum_add_distrib, shannonEntropyRVReal_def, Measure.map_id,
    shannonEntropyReal_def]

/-- **Quantum mutual information bridge**: for density matrices `F x` (`(F x).PosSemidef` and
`(F x).trace = 1`),
`matrixPhiEntropy (fun t ↦ t * Real.log t) F P =
(shannonEntropyRVReal id P + (expectMatrix F P).vonNeumannEntropy -
(cqDensityMatrix F P).vonNeumannEntropy) / Fintype.card ι`. -/
theorem matrixPhiEntropy_mulLog_eq_quantumMutualInfo_div {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] {F : α → Matrix ι ι 𝕜} (hF : ∀ x, (F x).PosSemidef)
    (htr : ∀ x, (F x).trace = 1) (P : Measure α) :
    matrixPhiEntropy (fun t : ℝ ↦ t * Real.log t) F P =
      (shannonEntropyRVReal id P + (expectMatrix F P).vonNeumannEntropy -
        (cqDensityMatrix F P).vonNeumannEntropy) / Fintype.card ι := by
  rw [matrixPhiEntropy_mulLog_eq_holevo F P, vonNeumannEntropy_cqDensityMatrix hF htr P]
  ring

private lemma isDensityMatrix_vonNeumannEntropy_eq_zero_iff {ρ : Matrix ι ι 𝕜}
    (hρ : ρ.IsDensityMatrix) : ρ.vonNeumannEntropy = 0 ↔ ρ * ρ = ρ := by
  have hle1 : ∀ i : ι, hρ.isHermitian.eigenvalues i ≤ 1 := fun i ↦ by
    have hsum : ∑ j, hρ.isHermitian.eigenvalues j = 1 := by
      simpa [hρ.isHermitian.trace_eq_sum_eigenvalues] using hρ.re_trace
    exact (Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j)
      (Finset.mem_univ i)).trans_eq hsum
  have heig_iff :
      (∀ i : ι, hρ.isHermitian.eigenvalues i = 0 ∨ hρ.isHermitian.eigenvalues i = 1) ↔
        ρ * ρ = ρ := by
    let U : Matrix ι ι 𝕜 := hρ.isHermitian.eigenvectorUnitary
    have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
    have hspec : ρ = U * diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * Uᴴ :=
      hρ.isHermitian.spectral_theorem
    constructor
    · intro h01
      have hdiag :
          diagonal (RCLike.ofReal (K := 𝕜) ∘ hρ.isHermitian.eigenvalues) *
            diagonal (RCLike.ofReal (K := 𝕜) ∘ hρ.isHermitian.eigenvalues) =
          diagonal (RCLike.ofReal (K := 𝕜) ∘ hρ.isHermitian.eigenvalues) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [diagonal_mul_diagonal, Function.comp_apply, diagonal_apply_eq]
          rcases h01 i with hi | hi <;> simp [hi]
        · simp [hij]
      conv_lhs => rw [hspec]
      calc (U * diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * Uᴴ) *
            (U * diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * Uᴴ)
          = U * (diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * (Uᴴ * U) *
              diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * Uᴴ := by
            rw [hUU, mul_one, hdiag]
        _ = ρ := hspec.symm
    · intro hsq i
      have hD : Uᴴ * ρ * U = diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) := by
        have hst := hρ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
        simpa [U, Unitary.conjStarAlgAut_star_apply, Unitary.coe_star,
          star_eq_conjTranspose] using hst
      have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
      have hmul : (Uᴴ * ρ * U) * (Uᴴ * ρ * U) = Uᴴ * ρ * U := by
        calc (Uᴴ * ρ * U) * (Uᴴ * ρ * U)
            = Uᴴ * ρ * (U * Uᴴ) * ρ * U := by simp only [Matrix.mul_assoc]
          _ = Uᴴ * (ρ * ρ) * U := by simp only [hU1, Matrix.mul_one, Matrix.mul_assoc]
          _ = Uᴴ * ρ * U := by rw [hsq]
      rw [hD, diagonal_mul_diagonal] at hmul
      have hk := congrArg RCLike.re (congr_fun₂ hmul i i)
      simp only [Function.comp_apply, diagonal_apply_eq, ← RCLike.ofReal_mul,
        RCLike.ofReal_re] at hk
      have hfac : hρ.isHermitian.eigenvalues i * (hρ.isHermitian.eigenvalues i - 1) = 0 := by
        linarith
      rcases mul_eq_zero.1 hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.1 h1)
  rw [hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog, ← heig_iff,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Real.negMulLog_nonneg (hρ.posSemidef.eigenvalues_nonneg i) (hle1 i)]
  refine forall_congr' fun i ↦ ?_
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    have hlt0 : 0 < hρ.isHermitian.eigenvalues i :=
      lt_of_le_of_ne (hρ.posSemidef.eigenvalues_nonneg i) (Ne.symm hne.1)
    have hlt1 : hρ.isHermitian.eigenvalues i < 1 := lt_of_le_of_ne (hle1 i) hne.2
    have hpos : 0 < Real.negMulLog (hρ.isHermitian.eigenvalues i) := by
      rw [Real.negMulLog_eq_neg, neg_pos]
      exact Real.mul_log_neg hlt0 hlt1
    exact hpos.ne' (h0 (Finset.mem_univ i))
  · rintro (h | h) _ <;> simp [h]

/-- **Concrete non-commuting qubit witness**: on `Fin 2` over `ℂ` with `uniformBoolMeasure`,
the non-commuting pure states $|0\rangle\langle 0|$ and $|+\rangle\langle +|$ have strictly
positive matrix $\Phi$-entropy for $\Phi(t) = t \log t$, while a constant pure-state ensemble has
zero matrix $\Phi$-entropy. -/
theorem exists_fin_two_matrixPhiEntropy_pos_and_zero :
    (∃ F : Bool → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ b, (F b).PosSemidef ∧ (F b).trace = 1) ∧
      F false * F true ≠ F true * F false ∧
      0 < matrixPhiEntropy (fun t : ℝ ↦ t * Real.log t) F uniformBoolMeasure) ∧
    (∃ G : Bool → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ b, (G b).PosSemidef ∧ (G b).trace = 1) ∧
      matrixPhiEntropy (fun t : ℝ ↦ t * Real.log t) G uniformBoolMeasure = 0) := by
  let F : Bool → Matrix (Fin 2) (Fin 2) ℂ := fun b ↦
    if b then Matrix.of (fun _ _ : Fin 2 ↦ (2⁻¹ : ℂ))
    else Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0)
  let v₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let v₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((Real.sqrt 2)⁻¹ : ℂ)
  have hF0_eq : F false = v₀ * v₀ᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, v₀, Matrix.mul_apply]
  have hsqrt : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hF1_eq : F true = v₁ * v₁ᴴ := by
    ext i j
    simp [F, v₁, Matrix.mul_apply, hsqrt]
  have hF_dm : ∀ b, (F b).IsDensityMatrix := by
    intro b
    cases b
    · refine isDensityMatrix_iff.2 ⟨hF0_eq ▸ posSemidef_self_mul_conjTranspose v₀, ?_⟩
      simp [F, trace]
    · refine isDensityMatrix_iff.2 ⟨hF1_eq ▸ posSemidef_self_mul_conjTranspose v₁, ?_⟩
      simp [F, trace]
  have hF_noncomm : F false * F true ≠ F true * F false := by
    intro heq
    have h01 := congr_fun₂ heq 0 1
    simp [F, Matrix.mul_apply] at h01
  have hF_ent0 : ∀ b, (F b).vonNeumannEntropy = 0 := by
    intro b
    rw [isDensityMatrix_vonNeumannEntropy_eq_zero_iff (hF_dm b)]
    cases b
    · ext i j; fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply]
  let ρbar : Matrix (Fin 2) (Fin 2) ℂ := expectMatrix F uniformBoolMeasure
  have hρbar_dm : ρbar.IsDensityMatrix := by
    refine isDensityMatrix_iff.2
      ⟨expectMatrix_posSemidef (fun b ↦ (hF_dm b).posSemidef) uniformBoolMeasure, ?_⟩
    rw [trace_expectMatrix]
    simp only [Fintype.sum_bool, (hF_dm false).trace, (hF_dm true).trace, mul_one,
      uniformBoolMeasure_singleton, Measure.real, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hρbar_pos : 0 < ρbar.vonNeumannEntropy := by
    refine lt_of_le_of_ne hρbar_dm.vonNeumannEntropy_nonneg (Ne.symm fun h0 ↦ ?_)
    have hsq := (isDensityMatrix_vonNeumannEntropy_eq_zero_iff hρbar_dm).1 h0
    have h00 := congr_fun₂ hsq 0 0
    simp only [ρbar, expectMatrix_def, Fintype.sum_bool, uniformBoolMeasure_singleton,
      Measure.real, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Matrix.add_apply, Matrix.smul_apply,
      F, ↓reduceIte, Matrix.of_apply, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv,
      RCLike.ofReal_ofNat, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue] at h00
    norm_num at h00
  have hpos : 0 < matrixPhiEntropy (fun t : ℝ ↦ t * Real.log t) F uniformBoolMeasure := by
    rw [matrixPhiEntropy_mulLog_eq_holevo]
    simp only [hF_ent0, mul_zero, Finset.sum_const_zero, sub_zero, Fintype.card_fin,
      Nat.cast_ofNat]
    exact div_pos hρbar_pos zero_lt_two
  let G : Bool → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ F false
  have hzero : matrixPhiEntropy (fun t : ℝ ↦ t * Real.log t) G uniformBoolMeasure = 0 := by
    rw [matrixPhiEntropy_mulLog_eq_holevo]
    have hG_exp : expectMatrix G uniformBoolMeasure = F false := by
      rw [expectMatrix_def, Fintype.sum_bool]
      simp only [G, uniformBoolMeasure_singleton, Measure.real, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat]
      rw [← add_smul]
      norm_num
    rw [hG_exp]
    simp [G, hF_ent0 false]
  exact ⟨⟨F, fun b ↦ ⟨(hF_dm b).posSemidef, (hF_dm b).trace⟩, hF_noncomm, hpos⟩,
    ⟨G, fun _ ↦ ⟨(hF_dm false).posSemidef, (hF_dm false).trace⟩, hzero⟩⟩

end ClassicalQuantumEntropy

end PaperLib.InformationTheory
