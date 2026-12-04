module

public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support

import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.MeasureTheory.Measure.Support

/-!
# Flat Moment Truncation, Uniqueness of Representing Measures, and Support Localization

This module develops general, reusable finite-atomic representing-measure and uniqueness theory
on top of `PaperLib.Optimization.SumOfSquares.FlatTruncation` in namespace
`PaperLib.Optimization.SparseMoments`:

1. **Finite weighted Dirac measures (`atomicMeasure`)**: weighted finite sums
   `∑ i, ENNReal.ofReal (w i) • Measure.dirac (pts i)` with evaluation, finiteness, range
   concentration, Bochner integrability and integration, pushforward along measurable maps, and
   topological support characterization.
2. **Truncated and full moment representations (`RepresentsMomentsUpTo`, `RepresentsFullMoments`)**:
   finite-measure polynomial moment representation predicates, degree monotonicity, monomial-basis
   equivalence (deriving finite mass from the degree-`0` monomial), atomic representation,
   pushforward functoriality along coordinate reindexing `MvPolynomial.rename`, and positive
   semidefiniteness of moment and localizing matrices.
3. **Uniqueness under Curto–Fialkow flatness**: proving via Lagrange interpolants and vanishing
   polynomial squares that under `(momentMatrix d L).PosSemidef` and `IsFlatMomentMatrix d k L`,
   every order-`d` representing measure coincides with the extracted finite atomic measure
   (`measure_eq_atomicMeasure_of_isFlatMomentMatrix`, `existsUnique_measure_of_isFlatMomentMatrix`,
   `measure_eq_of_isFlatMomentMatrix`), together with semialgebraic support localization
   (`exists_atomic_rep_with_support_of_isFlatMomentMatrix`).
4. **Concrete `Fin 2` witnesses**: a unique two-atom flat order-`2` witness via
   `isFlatMomentMatrix_two_atoms_fin2` and an order-`1` non-flat non-uniqueness witness with two
   distinct atomic measures sharing all moments up to degree `2`.

## Main definitions

- `PaperLib.Optimization.SparseMoments.atomicMeasure`: finite weighted sum of Dirac measures.
- `PaperLib.Optimization.SparseMoments.RepresentsMomentsUpTo`: finite-measure truncated polynomial
  moment representation up to order `d` (total degree `2 * d`).
- `PaperLib.Optimization.SparseMoments.RepresentsFullMoments`: finite-measure full polynomial
  moment representation.

## Main results

- `PaperLib.Optimization.SparseMoments.atomicMeasure_apply_singleton`,
  `PaperLib.Optimization.SparseMoments.isFiniteMeasure_atomicMeasure`,
  `PaperLib.Optimization.SparseMoments.atomicMeasure_univ`,
  `PaperLib.Optimization.SparseMoments.atomicMeasure_compl_range_eq_zero`,
  `PaperLib.Optimization.SparseMoments.integrable_atomicMeasure`,
  `PaperLib.Optimization.SparseMoments.integral_atomicMeasure`,
  `PaperLib.Optimization.SparseMoments.atomicMeasure_map`,
  `PaperLib.Optimization.SparseMoments.support_atomicMeasure`,
  `PaperLib.Optimization.SparseMoments.ae_mem_range_atomicMeasure`.
- `PaperLib.Optimization.SparseMoments.representsMomentsUpTo_iff_monomial`,
  `PaperLib.Optimization.SparseMoments.representsMomentsUpTo_atomicMeasure`,
  `PaperLib.Optimization.SparseMoments.RepresentsMomentsUpTo.map_comp`,
  `PaperLib.Optimization.SparseMoments.RepresentsFullMoments.map_comp`,
  `PaperLib.Optimization.SparseMoments.RepresentsMomentsUpTo.posSemidef_momentMatrix`,
  `PaperLib.Optimization.SparseMoments.RepresentsMomentsUpTo.posSemidef_localizingMatrix`.
- `PaperLib.Optimization.SparseMoments.measure_eq_atomicMeasure_of_isFlatMomentMatrix`,
  `PaperLib.Optimization.SparseMoments.existsUnique_measure_of_isFlatMomentMatrix`,
  `PaperLib.Optimization.SparseMoments.measure_eq_of_isFlatMomentMatrix`,
  `PaperLib.Optimization.SparseMoments.exists_atomic_rep_with_support_of_isFlatMomentMatrix`.
- `PaperLib.Optimization.SparseMoments.existsUnique_representsMomentsUpTo_two_atoms_fin2`,
  `PaperLib.Optimization.SparseMoments.exists_ne_representsMomentsUpTo_order_one_fin2`.

## References

- R. E. Curto and L. A. Fialkow, *Solution of the truncated complex moment problem for flat data*,
  Memoirs of the American Mathematical Society 119 (1996), no. 568,
  DOI `10.1090/memo/0568`.
- M. Laurent, *Sums of Squares, Moment Matrices and Optimization Over Polynomials*, in *Emerging
  Applications of Algebraic Geometry*, IMA Volumes in Mathematics and its Applications 149,
  Springer, 2008, DOI `10.1007/978-0-387-09686-5_7`.
- J. B. Lasserre, *Moments, Positive Polynomials and Their Applications*, World Scientific, 2009,
  DOI `10.1142/p665`.
- M. Marshall, *Positive Polynomials and Sums of Squares*, Mathematical Surveys and Monographs
  146, American Mathematical Society, 2008, DOI `10.1090/surv/146`.
-/

public section

open MeasureTheory MvPolynomial Optimization.SumOfSquares
open scoped ENNReal Matrix

namespace PaperLib.Optimization.SparseMoments

/-! ### Finite weighted Dirac measures -/

section AtomicMeasure

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]

/-- Finite weighted Dirac measure `∑ i, ENNReal.ofReal (w i) • Measure.dirac (pts i)` supported
on the finite family of points `pts : ι → α`. -/
noncomputable def atomicMeasure (w : ι → ℝ) (pts : ι → α) : Measure α :=
  ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (pts i)

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.atomicMeasure`. -/
theorem atomicMeasure_def (w : ι → ℝ) (pts : ι → α) :
    atomicMeasure w pts = ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (pts i) := by rfl

/-- Evaluation of `PaperLib.Optimization.SparseMoments.atomicMeasure` on a measurable set `s`. -/
theorem atomicMeasure_apply (w : ι → ℝ) (pts : ι → α) {s : Set α} (hs : MeasurableSet s) :
    atomicMeasure w pts s = ∑ i : ι, ENNReal.ofReal (w i) * s.indicator 1 (pts i) := by
  rw [atomicMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]

/-- Singleton mass of `PaperLib.Optimization.SparseMoments.atomicMeasure` at an atom `pts i`
when `pts` is injective and singletons are measurable. -/
@[simp] theorem atomicMeasure_apply_singleton [MeasurableSingletonClass α]
    {w : ι → ℝ} {pts : ι → α} (hpts : Function.Injective pts) (i : ι) :
    atomicMeasure w pts {pts i} = ENNReal.ofReal (w i) := by
  rw [atomicMeasure_apply w pts (measurableSet_singleton (pts i)), Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Set.indicator_of_notMem (fun h ↦ hji (hpts (Set.mem_singleton_iff.mp h))), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Total mass of `PaperLib.Optimization.SparseMoments.atomicMeasure w pts` on `Set.univ`. -/
@[simp] theorem atomicMeasure_univ (w : ι → ℝ) (pts : ι → α) :
    atomicMeasure w pts Set.univ = ∑ i : ι, ENNReal.ofReal (w i) := by
  rw [atomicMeasure_apply w pts MeasurableSet.univ]
  simp

/-- Every finite weighted Dirac measure `PaperLib.Optimization.SparseMoments.atomicMeasure` is a
finite measure. -/
instance isFiniteMeasure_atomicMeasure (w : ι → ℝ) (pts : ι → α) :
    IsFiniteMeasure (atomicMeasure w pts) :=
  ⟨by rw [atomicMeasure_univ]; exact ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.ofReal_lt_top⟩

/-- Real-valued singleton mass of `PaperLib.Optimization.SparseMoments.atomicMeasure` at `pts i`
when `pts` is injective and `0 ≤ w i`. -/
theorem atomicMeasure_real_apply_singleton [MeasurableSingletonClass α]
    {w : ι → ℝ} {pts : ι → α} (hpts : Function.Injective pts) {i : ι} (hw : 0 ≤ w i) :
    (atomicMeasure w pts).real {pts i} = w i := by
  rw [measureReal_def, atomicMeasure_apply_singleton hpts i, ENNReal.toReal_ofReal hw]

/-- `PaperLib.Optimization.SparseMoments.atomicMeasure w pts` gives zero measure to the complement
of `Set.range pts`. -/
theorem atomicMeasure_compl_range_eq_zero [MeasurableSingletonClass α]
    (w : ι → ℝ) (pts : ι → α) :
    atomicMeasure w pts (Set.range pts)ᶜ = 0 := by
  rw [atomicMeasure_apply w pts (Set.finite_range pts).measurableSet.compl]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [Set.indicator_of_notMem (by simp), mul_zero]

/-- Almost every point with respect to `PaperLib.Optimization.SparseMoments.atomicMeasure w pts`
lies in `Set.range pts`. -/
theorem ae_mem_range_atomicMeasure [MeasurableSingletonClass α]
    (w : ι → ℝ) (pts : ι → α) :
    ∀ᵐ x ∂(atomicMeasure w pts), x ∈ Set.range pts :=
  ae_iff.mpr (atomicMeasure_compl_range_eq_zero w pts)

/-- Every function into a normed additive group is integrable against
`PaperLib.Optimization.SparseMoments.atomicMeasure` when singletons are measurable. -/
theorem integrable_atomicMeasure {E : Type*} [MeasurableSingletonClass α]
    [NormedAddCommGroup E] (w : ι → ℝ) (pts : ι → α) (f : α → E) :
    Integrable f (atomicMeasure w pts) := by
  rw [atomicMeasure_def]
  exact integrable_finsetSum_measure.mpr fun i _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- Every strongly measurable function into a normed additive group is integrable against
`PaperLib.Optimization.SparseMoments.atomicMeasure`. -/
theorem integrable_atomicMeasure' {E : Type*} [NormedAddCommGroup E]
    (w : ι → ℝ) (pts : ι → α) {f : α → E} (hf : StronglyMeasurable f) :
    Integrable f (atomicMeasure w pts) := by
  rw [atomicMeasure_def]
  exact integrable_finsetSum_measure.mpr fun i _ ↦
    (integrable_dirac' hf eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- Integration against `PaperLib.Optimization.SparseMoments.atomicMeasure w pts` with nonnegative
weights and measurable singletons evaluates to `∑ i, w i * f (pts i)`. -/
theorem integral_atomicMeasure [MeasurableSingletonClass α] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (pts : ι → α) (f : α → ℝ) :
    ∫ x, f x ∂(atomicMeasure w pts) = ∑ i : ι, w i * f (pts i) := by
  rw [atomicMeasure_def, integral_finsetSum_measure fun i _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw i)]

/-- Integration of a strongly measurable real-valued function against
`PaperLib.Optimization.SparseMoments.atomicMeasure w pts` with nonnegative weights equals
`∑ i, w i * f (pts i)`. -/
theorem integral_atomicMeasure' {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (pts : ι → α)
    {f : α → ℝ} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂(atomicMeasure w pts) = ∑ i : ι, w i * f (pts i) := by
  rw [atomicMeasure_def, integral_finsetSum_measure fun i _ ↦
    (integrable_dirac' hf eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' f (pts i) hf, smul_eq_mul,
    ENNReal.toReal_ofReal (hw i)]

/-- Pushforward of `PaperLib.Optimization.SparseMoments.atomicMeasure w pts` along a measurable
map `f` equals `atomicMeasure w (f ∘ pts)`. -/
theorem atomicMeasure_map {β : Type*} [MeasurableSpace β] (w : ι → ℝ) (pts : ι → α)
    {f : α → β} (hf : Measurable f) :
    (atomicMeasure w pts).map f = atomicMeasure w (f ∘ pts) := by
  rw [atomicMeasure_def, atomicMeasure_def, Measure.map_finset_sum' hf.aemeasurable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, Function.comp_apply]

end AtomicMeasure

section AtomicMeasureSupport

private lemma support_finset_sum {ι α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) :
    (∑ i ∈ s, μ i).support = ⋃ i ∈ s, (μ i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.support_add, ih, Finset.set_biUnion_insert]

/-- When `α` is a `T1Space` with measurable open sets and all weights `w i` are strictly positive,
the topological support of `PaperLib.Optimization.SparseMoments.atomicMeasure w pts` equals
`Set.range pts`. -/
theorem support_atomicMeasure {ι α : Type*} [Fintype ι] [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [T1Space α] {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (pts : ι → α) :
    (atomicMeasure w pts).support = Set.range pts := by
  rw [atomicMeasure_def, support_finset_sum]
  have hterm : ∀ i : ι, (ENNReal.ofReal (w i) • Measure.dirac (pts i)).support = {pts i} :=
    fun i ↦ by
      rw [Measure.support_smul_measure _ _ (ENNReal.ofReal_pos.mpr (hw i)).ne',
        Measure.support_dirac, isClosed_singleton.closure_eq]
  simp_rw [hterm]
  ext x
  simp [eq_comm]

end AtomicMeasureSupport

/-! ### Truncated and full moment representations -/

section MomentRepresentation

variable {σ : Type*}

/-- A measure `μ` on `σ → ℝ` *represents the moments of `L` up to order `d`* (total polynomial
degree `2 * d`) if `μ` is finite and every polynomial `p` of total degree at most `2 * d` is
`μ`-integrable with `L p = ∫ x, eval x p ∂μ`. -/
def RepresentsMomentsUpTo (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (μ : Measure (σ → ℝ)) : Prop :=
  IsFiniteMeasure μ ∧
    ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * d →
      Integrable (fun x : σ → ℝ ↦ eval x p) μ ∧ L p = ∫ x : σ → ℝ, eval x p ∂μ

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.RepresentsMomentsUpTo`. -/
theorem representsMomentsUpTo_def (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (μ : Measure (σ → ℝ)) :
    RepresentsMomentsUpTo d L μ =
      (IsFiniteMeasure μ ∧
        ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * d →
          Integrable (fun x : σ → ℝ ↦ eval x p) μ ∧ L p = ∫ x : σ → ℝ, eval x p ∂μ) := by
  rfl

/-- Characterization of `PaperLib.Optimization.SparseMoments.RepresentsMomentsUpTo`. -/
@[grind =] theorem representsMomentsUpTo_iff {d : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {μ : Measure (σ → ℝ)} :
    RepresentsMomentsUpTo d L μ ↔
      IsFiniteMeasure μ ∧
        ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * d →
          Integrable (fun x : σ → ℝ ↦ eval x p) μ ∧ L p = ∫ x : σ → ℝ, eval x p ∂μ := Iff.rfl

/-- Any measure satisfying `PaperLib.Optimization.SparseMoments.RepresentsMomentsUpTo` is finite. -/
theorem RepresentsMomentsUpTo.isFiniteMeasure {d : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : Measure (σ → ℝ)} (h : RepresentsMomentsUpTo d L μ) : IsFiniteMeasure μ := h.1

/-- Under `RepresentsMomentsUpTo d L μ`, every polynomial `p` of total degree at most `2 * d` is
`μ`-integrable. -/
theorem RepresentsMomentsUpTo.integrable {d : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : Measure (σ → ℝ)} (h : RepresentsMomentsUpTo d L μ) {p : MvPolynomial σ ℝ}
    (hp : p.totalDegree ≤ 2 * d) : Integrable (fun x : σ → ℝ ↦ eval x p) μ :=
  (h.2 p hp).1

/-- Under `RepresentsMomentsUpTo d L μ`, integrating `eval x p` against `μ` recovers `L p` for
every polynomial `p` of total degree at most `2 * d`. -/
theorem RepresentsMomentsUpTo.integral_eq {d : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : Measure (σ → ℝ)} (h : RepresentsMomentsUpTo d L μ) {p : MvPolynomial σ ℝ}
    (hp : p.totalDegree ≤ 2 * d) : ∫ x : σ → ℝ, eval x p ∂μ = L p :=
  (h.2 p hp).2.symm

/-- A measure `μ` on `σ → ℝ` *represents the full moments of `L`* if `μ` is finite and every
multivariate polynomial `p : MvPolynomial σ ℝ` is `μ`-integrable with `L p = ∫ x, eval x p ∂μ`. -/
def RepresentsFullMoments (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (μ : Measure (σ → ℝ)) : Prop :=
  IsFiniteMeasure μ ∧
    ∀ p : MvPolynomial σ ℝ,
      Integrable (fun x : σ → ℝ ↦ eval x p) μ ∧ L p = ∫ x : σ → ℝ, eval x p ∂μ

/-- Definitional formula for `PaperLib.Optimization.SparseMoments.RepresentsFullMoments`. -/
theorem representsFullMoments_def (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (μ : Measure (σ → ℝ)) :
    RepresentsFullMoments L μ =
      (IsFiniteMeasure μ ∧
        ∀ p : MvPolynomial σ ℝ,
          Integrable (fun x : σ → ℝ ↦ eval x p) μ ∧ L p = ∫ x : σ → ℝ, eval x p ∂μ) := by
  rfl

/-- Characterization of `PaperLib.Optimization.SparseMoments.RepresentsFullMoments`. -/
@[grind =] theorem representsFullMoments_iff {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : Measure (σ → ℝ)} :
    RepresentsFullMoments L μ ↔
      IsFiniteMeasure μ ∧
        ∀ p : MvPolynomial σ ℝ,
          Integrable (fun x : σ → ℝ ↦ eval x p) μ ∧ L p = ∫ x : σ → ℝ, eval x p ∂μ := Iff.rfl

/-- Any measure satisfying `PaperLib.Optimization.SparseMoments.RepresentsFullMoments` is finite. -/
theorem RepresentsFullMoments.isFiniteMeasure {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : Measure (σ → ℝ)} (h : RepresentsFullMoments L μ) : IsFiniteMeasure μ := h.1

/-- Under `RepresentsFullMoments L μ`, every polynomial `p` is `μ`-integrable. -/
theorem RepresentsFullMoments.integrable {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : Measure (σ → ℝ)} (h : RepresentsFullMoments L μ) (p : MvPolynomial σ ℝ) :
    Integrable (fun x : σ → ℝ ↦ eval x p) μ :=
  (h.2 p).1

/-- Under `RepresentsFullMoments L μ`, integrating `eval x p` against `μ` recovers `L p` for every
polynomial `p`. -/
theorem RepresentsFullMoments.integral_eq {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : Measure (σ → ℝ)} (h : RepresentsFullMoments L μ) (p : MvPolynomial σ ℝ) :
    ∫ x : σ → ℝ, eval x p ∂μ = L p :=
  (h.2 p).2.symm

/-- A full moment representing measure represents moments up to every truncation order `d`. -/
theorem RepresentsFullMoments.representsMomentsUpTo {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : Measure (σ → ℝ)} (h : RepresentsFullMoments L μ) (d : ℕ) :
    RepresentsMomentsUpTo d L μ :=
  ⟨h.1, fun p _ ↦ h.2 p⟩

/-- Truncated moment representation is antitone in the truncation order `d`. -/
theorem RepresentsMomentsUpTo.mono {d₁ d₂ : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : Measure (σ → ℝ)} (hd : d₁ ≤ d₂) (h : RepresentsMomentsUpTo d₂ L μ) :
    RepresentsMomentsUpTo d₁ L μ :=
  ⟨h.1, fun p hp ↦ h.2 p (hp.trans (Nat.mul_le_mul_left 2 hd))⟩

private lemma mvPolynomial_eq_sum_coeff_smul_monomial (p : MvPolynomial σ ℝ) :
    p = ∑ α ∈ p.support, p.coeff α • monomial α (1 : ℝ) := by
  conv_lhs => rw [p.as_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [smul_monomial, smul_eq_mul, mul_one]

private lemma represents_poly_of_monomial {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {μ : Measure (σ → ℝ)}
    (p : MvPolynomial σ ℝ)
    (hmon : ∀ α ∈ p.support,
      Integrable (fun x : σ → ℝ ↦ eval x (monomial α 1)) μ ∧
        L (monomial α 1) = ∫ x : σ → ℝ, eval x (monomial α 1) ∂μ) :
    Integrable (fun x : σ → ℝ ↦ eval x p) μ ∧ L p = ∫ x : σ → ℝ, eval x p ∂μ := by
  have hp_sum : p = ∑ α ∈ p.support, p.coeff α • monomial α (1 : ℝ) :=
    mvPolynomial_eq_sum_coeff_smul_monomial p
  have hint_term : ∀ α ∈ p.support,
      Integrable (fun x : σ → ℝ ↦ p.coeff α * eval x (monomial α 1)) μ := fun α hα ↦
    (hmon α hα).1.const_mul (p.coeff α)
  have heval : (fun x : σ → ℝ ↦ eval x p) =
      fun x : σ → ℝ ↦ ∑ α ∈ p.support, p.coeff α * eval x (monomial α 1) := by
    ext x
    conv_lhs => rw [hp_sum, map_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [smul_eq_C_mul, map_mul, eval_C]
  refine ⟨heval ▸ integrable_finsetSum p.support hint_term, ?_⟩
  rw [heval, integral_finsetSum p.support hint_term]
  conv_lhs => rw [hp_sum, map_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [map_smul, smul_eq_mul, integral_const_mul, (hmon α hα).2]

private lemma eq_sum_eval_of_monomial {ι : Type*} [Fintype ι] {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {w : ι → ℝ} {pts : ι → σ → ℝ} (p : MvPolynomial σ ℝ)
    (hmon : ∀ α ∈ p.support, L (monomial α 1) = ∑ i : ι, w i * eval (pts i) (monomial α 1)) :
    L p = ∑ i : ι, w i * eval (pts i) p := by
  have hp_sum : p = ∑ α ∈ p.support, p.coeff α • monomial α (1 : ℝ) :=
    mvPolynomial_eq_sum_coeff_smul_monomial p
  conv_lhs => rw [hp_sum, map_sum]
  calc ∑ α ∈ p.support, L (p.coeff α • monomial α 1)
      = ∑ α ∈ p.support, ∑ i : ι, p.coeff α * (w i * eval (pts i) (monomial α 1)) :=
        Finset.sum_congr rfl fun α hα ↦ by
          rw [map_smul, smul_eq_mul, hmon α hα, Finset.mul_sum]
    _ = ∑ i : ι, ∑ α ∈ p.support, w i * (p.coeff α * eval (pts i) (monomial α 1)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : ι, w i * eval (pts i) p := Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.mul_sum]; congr 1
        conv_rhs => rw [hp_sum, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_C_mul, map_mul, eval_C]

/-- Truncated moment representation up to order `d` is equivalent to integrability and moment
matching on all monomials `X^α` of degree at most `2 * d`, with `IsFiniteMeasure μ` deduced from
`α = 0`. -/
theorem representsMomentsUpTo_iff_monomial {d : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : Measure (σ → ℝ)} :
    RepresentsMomentsUpTo d L μ ↔
      ∀ α : σ →₀ ℕ, α.degree ≤ 2 * d →
        Integrable (fun x : σ → ℝ ↦ eval x (monomial α 1)) μ ∧
          L (monomial α 1) = ∫ x : σ → ℝ, eval x (monomial α 1) ∂μ := by
  refine ⟨fun h α hα ↦ h.2 (monomial α 1) ((totalDegree_monomial_le α 1).trans hα), fun hmon ↦ ?_⟩
  have h0 : Integrable (fun _ : σ → ℝ ↦ (1 : ℝ)) μ := by
    simpa using (hmon 0 (by simp)).1
  refine ⟨(integrable_const_iff_isFiniteMeasure one_ne_zero).mp h0, fun p hp ↦ ?_⟩
  exact represents_poly_of_monomial p fun α hα ↦
    hmon α ((MvPolynomial.le_totalDegree hα).trans hp)

/-- Full moment representation is equivalent to integrability and moment matching on all
monomials `X^α`. -/
theorem representsFullMoments_iff_monomial {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : Measure (σ → ℝ)} :
    RepresentsFullMoments L μ ↔
      ∀ α : σ →₀ ℕ,
        Integrable (fun x : σ → ℝ ↦ eval x (monomial α 1)) μ ∧
          L (monomial α 1) = ∫ x : σ → ℝ, eval x (monomial α 1) ∂μ := by
  refine ⟨fun h α ↦ h.2 (monomial α 1), fun hmon ↦ ?_⟩
  have h0 : Integrable (fun _ : σ → ℝ ↦ (1 : ℝ)) μ := by
    simpa using (hmon 0).1
  refine ⟨(integrable_const_iff_isFiniteMeasure one_ne_zero).mp h0, fun p ↦ ?_⟩
  exact represents_poly_of_monomial p fun α _ ↦ hmon α

/-- If `w` has nonnegative weights and `L` agrees with `∑ i, w i * eval (pts i)` up to total
degree `2 * d`, then `atomicMeasure w pts` represents the moments of `L` up to order `d`. -/
theorem representsMomentsUpTo_atomicMeasure {ι : Type*} [Fintype ι] {d : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {w : ι → ℝ} {pts : ι → σ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hrep : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * d → L p = ∑ i, w i * eval (pts i) p) :
    RepresentsMomentsUpTo d L (atomicMeasure w pts) := by
  refine ⟨isFiniteMeasure_atomicMeasure w pts, fun p hp ↦ ?_⟩
  have hsm : StronglyMeasurable (fun x : σ → ℝ ↦ eval x p) :=
    (MvPolynomial.measurable_eval p).stronglyMeasurable
  exact ⟨integrable_atomicMeasure' w pts hsm,
    (hrep p hp).trans (integral_atomicMeasure' hw pts hsm).symm⟩

/-- If `w` has nonnegative weights and `L` agrees with `∑ i, w i * eval (pts i)` on all
polynomials, then `atomicMeasure w pts` represents the full moments of `L`. -/
theorem representsFullMoments_atomicMeasure {ι : Type*} [Fintype ι]
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {w : ι → ℝ} {pts : ι → σ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hrep : ∀ p : MvPolynomial σ ℝ, L p = ∑ i, w i * eval (pts i) p) :
    RepresentsFullMoments L (atomicMeasure w pts) := by
  refine ⟨isFiniteMeasure_atomicMeasure w pts, fun p ↦ ?_⟩
  have hsm : StronglyMeasurable (fun x : σ → ℝ ↦ eval x p) :=
    (MvPolynomial.measurable_eval p).stronglyMeasurable
  exact ⟨integrable_atomicMeasure' w pts hsm,
    (hrep p).trans (integral_atomicMeasure' hw pts hsm).symm⟩

/-- Coordinate pullback / pushforward functoriality for `RepresentsMomentsUpTo`: pushing `μ`
forward along `x ↦ x ∘ f` preserves truncated moment representation for `L.comp (rename f)`. -/
theorem RepresentsMomentsUpTo.map_comp {τ : Type*} {d : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : Measure (σ → ℝ)} (h : RepresentsMomentsUpTo d L μ) (f : τ → σ) :
    RepresentsMomentsUpTo d (L.comp (MvPolynomial.rename f).toLinearMap)
      (μ.map fun x : σ → ℝ ↦ x ∘ f) := by
  have := h.1
  have hmap_meas : Measurable (fun x : σ → ℝ ↦ x ∘ f) :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (f t)
  refine ⟨Measure.isFiniteMeasure_map _ _, fun q hq ↦ ?_⟩
  have hdeg : (MvPolynomial.rename f q).totalDegree ≤ 2 * d :=
    (MvPolynomial.totalDegree_rename_le f q).trans hq
  have hsm : StronglyMeasurable (fun y : τ → ℝ ↦ eval y q) :=
    (MvPolynomial.measurable_eval q).stronglyMeasurable
  have hcomp_eq : (fun x : σ → ℝ ↦ eval (x ∘ f) q) = fun x : σ → ℝ ↦ eval x (rename f q) := by
    ext x
    exact (MvPolynomial.eval_rename f x q).symm
  have hint_comp : Integrable (fun x : σ → ℝ ↦ eval (x ∘ f) q) μ :=
    hcomp_eq ▸ (h.2 (rename f q) hdeg).1
  refine ⟨(integrable_map_measure hsm.aestronglyMeasurable
    hmap_meas.aemeasurable).mpr hint_comp, ?_⟩
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    integral_map hmap_meas.aemeasurable hsm.aestronglyMeasurable, hcomp_eq]
  exact (h.2 (rename f q) hdeg).2

/-- Coordinate pullback / pushforward functoriality for `RepresentsFullMoments`: pushing `μ`
forward along `x ↦ x ∘ f` preserves full moment representation for `L.comp (rename f)`. -/
theorem RepresentsFullMoments.map_comp {τ : Type*} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : Measure (σ → ℝ)} (h : RepresentsFullMoments L μ) (f : τ → σ) :
    RepresentsFullMoments (L.comp (MvPolynomial.rename f).toLinearMap)
      (μ.map fun x : σ → ℝ ↦ x ∘ f) := by
  have := h.1
  have hmap_meas : Measurable (fun x : σ → ℝ ↦ x ∘ f) :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (f t)
  refine ⟨Measure.isFiniteMeasure_map _ _, fun q ↦ ?_⟩
  have hsm : StronglyMeasurable (fun y : τ → ℝ ↦ eval y q) :=
    (MvPolynomial.measurable_eval q).stronglyMeasurable
  have hcomp_eq : (fun x : σ → ℝ ↦ eval (x ∘ f) q) = fun x : σ → ℝ ↦ eval x (rename f q) := by
    ext x
    exact (MvPolynomial.eval_rename f x q).symm
  have hint_comp : Integrable (fun x : σ → ℝ ↦ eval (x ∘ f) q) μ :=
    hcomp_eq ▸ (h.2 (rename f q)).1
  refine ⟨(integrable_map_measure hsm.aestronglyMeasurable
    hmap_meas.aemeasurable).mpr hint_comp, ?_⟩
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    integral_map hmap_meas.aemeasurable hsm.aestronglyMeasurable, hcomp_eq]
  exact (h.2 (rename f q)).2

/-- Any linear functional represented up to order `d` by a measure `μ` has a positive semidefinite
order-`d` moment matrix. -/
theorem RepresentsMomentsUpTo.posSemidef_momentMatrix [Finite σ] {d : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {μ : Measure (σ → ℝ)} (h : RepresentsMomentsUpTo d L μ) :
    (momentMatrix d L).PosSemidef := by
  refine posSemidef_momentMatrix_iff.mpr fun p hp ↦ ?_
  rw [(h.2 p hp.totalDegree_le).2]
  exact integral_nonneg fun x ↦ hp.eval_nonneg x

/-- Any linear functional represented by a full-moment measure `μ` has a positive semidefinite
order-`d` moment matrix for every `d : ℕ`. -/
theorem RepresentsFullMoments.posSemidef_momentMatrix [Finite σ] {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {μ : Measure (σ → ℝ)} (h : RepresentsFullMoments L μ) (d : ℕ) :
    (momentMatrix d L).PosSemidef :=
  (h.representsMomentsUpTo d).posSemidef_momentMatrix

/-- If `μ` represents `L` up to order `d` and is concentrated on `{x | 0 ≤ eval x g}` for a
polynomial `g` with `g.totalDegree ≤ 2 * dg` and `dg ≤ d`, then `localizingMatrix (d - dg) g L`
is positive semidefinite. -/
theorem RepresentsMomentsUpTo.posSemidef_localizingMatrix [Finite σ] {d dg : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {μ : Measure (σ → ℝ)} (h : RepresentsMomentsUpTo d L μ)
    {g : MvPolynomial σ ℝ} (hg_deg : g.totalDegree ≤ 2 * dg) (hdg : dg ≤ d)
    (hsupp : μ {x : σ → ℝ | 0 ≤ eval x g}ᶜ = 0) :
    (localizingMatrix (d - dg) g L).PosSemidef := by
  refine posSemidef_localizingMatrix_iff.mpr fun p hp ↦ ?_
  have hgp_deg : (g * p).totalDegree ≤ 2 * d := (MvPolynomial.totalDegree_mul g p).trans <|
    (Nat.add_le_add hg_deg hp.totalDegree_le).trans (by omega)
  rw [(h.2 (g * p) hgp_deg).2]
  have hae : ∀ᵐ x ∂μ, 0 ≤ eval x g := ae_iff.mpr hsupp
  refine integral_nonneg_of_ae (hae.mono fun x hx ↦ ?_)
  change 0 ≤ eval x (g * p)
  rw [map_mul]
  exact mul_nonneg hx (hp.eval_nonneg x)

end MomentRepresentation

/-! ### Uniqueness of representing measures under flatness -/

section FlatUniqueness

private lemma totalDegree_sub_le {σ : Type*} {p q : MvPolynomial σ ℝ} :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  have hneg : (-q).totalDegree ≤ q.totalDegree := by
    have hq : -q = (-1 : ℝ) • q := by simp
    rw [hq]
    exact MvPolynomial.totalDegree_smul_le (-1 : ℝ) q
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max_left p.totalDegree hneg)

private lemma totalDegree_finset_sum_le {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {n : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans <|
      max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any finite measure `μ` matching the moments up to order `d ≥ 1` of a finite atomic functional
`∑ i, w i * eval (pts i)` that admits degree-`(d - 1)` Lagrange interpolants `interp` must equal
`atomicMeasure w pts`. -/
theorem measure_eq_atomicMeasure_of_interp {σ : Type*} [Finite σ] {d r : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {pts : Fin r → σ → ℝ} {w : Fin r → ℝ}
    {interp : Fin r → MvPolynomial σ ℝ} (hd : 1 ≤ d) (hpts_inj : Function.Injective pts)
    (hrep : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * d → L p = ∑ i, w i * eval (pts i) p)
    (hinterp_deg : ∀ i, (interp i).totalDegree ≤ d - 1)
    (hinterp_eval : ∀ i j, eval (pts j) (interp i) = if j = i then 1 else 0)
    {μ : Measure (σ → ℝ)} (hμ : RepresentsMomentsUpTo d L μ) :
    μ = atomicMeasure w pts := by
  cases nonempty_fintype σ
  have := hμ.1
  by_cases hr0 : r = 0
  · subst hr0
    have hL1 : L 1 = 0 := by simpa using hrep 1 (by simp)
    have hμ_univ : μ.real Set.univ = 0 := by
      have h1 := (hμ.2 1 (by simp)).2
      rw [hL1] at h1
      simpa [measureReal_def] using h1.symm
    have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp <|
      (measureReal_eq_zero_iff (measure_ne_top μ Set.univ)).mp hμ_univ
    rw [hμ0, atomicMeasure_def]
    simp
  have hsum_interp_deg : (∑ j : Fin r, interp j).totalDegree ≤ d :=
    totalDegree_finset_sum_le Finset.univ interp fun j _ ↦
      (hinterp_deg j).trans (Nat.sub_le d 1)
  let q₀ : MvPolynomial σ ℝ := (1 - ∑ j : Fin r, interp j) ^ 2
  have hq₀_deg : q₀.totalDegree ≤ 2 * d :=
    (MvPolynomial.totalDegree_pow _ 2).trans <| Nat.mul_le_mul_left 2 <|
      totalDegree_sub_le.trans (max_le (by simp) hsum_interp_deg)
  have hLq₀ : L q₀ = 0 := by
    rw [hrep q₀ hq₀_deg]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsum1 : ∑ j : Fin r, eval (pts i) (interp j) = 1 := by
      simp_rw [hinterp_eval]
      simp
    simp [q₀, hsum1]
  have hae_sum : ∀ᵐ x ∂μ, ∑ j : Fin r, eval x (interp j) = 1 := by
    have h0 := (hμ.2 q₀ hq₀_deg).2
    rw [hLq₀] at h0
    have hae0 : (fun x : σ → ℝ ↦ eval x q₀) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ by simp [q₀, sq_nonneg])
        (hμ.2 q₀ hq₀_deg).1).mp h0.symm
    refine hae0.mono fun x hx ↦ ?_
    have hsq0 : (1 - ∑ j : Fin r, eval x (interp j)) ^ 2 = 0 := by
      simpa [q₀] using hx
    linarith [sq_eq_zero_iff.mp hsq0]
  have hae_coord : ∀ (j : Fin r) (s : σ),
      ∀ᵐ x ∂μ, x s = pts j s ∨ eval x (interp j) = 0 := fun j s ↦ by
    let p : MvPolynomial σ ℝ := ((X s - C (pts j s)) * interp j) ^ 2
    have hlin_deg : (X s - C (pts j s) : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
      totalDegree_sub_le.trans (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp))
    have hp_deg : p.totalDegree ≤ 2 * d :=
      (MvPolynomial.totalDegree_pow _ 2).trans <| Nat.mul_le_mul_left 2 <|
        (MvPolynomial.totalDegree_mul _ _).trans <|
          (Nat.add_le_add hlin_deg (hinterp_deg j)).trans (by omega)
    have hLp : L p = 0 := by
      rw [hrep p hp_deg]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [p]
      · simp [p, hinterp_eval j i, hij]
    have h0 := (hμ.2 p hp_deg).2
    rw [hLp] at h0
    have hae0 : (fun x : σ → ℝ ↦ eval x p) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ by simp [p, sq_nonneg])
        (hμ.2 p hp_deg).1).mp h0.symm
    refine hae0.mono fun x hx ↦ ?_
    have hmul0 : ((x s - pts j s) * eval x (interp j)) ^ 2 = 0 := by
      simpa [p] using hx
    rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hmul0) with hxs | hint
    · exact Or.inl (sub_eq_zero.mp hxs)
    · exact Or.inr hint
  have hae_range : ∀ᵐ x ∂μ, x ∈ Set.range pts := by
    have hae_all : ∀ᵐ x ∂μ, ∀ (j : Fin r) (s : σ), x s = pts j s ∨ eval x (interp j) = 0 :=
      ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun s ↦ hae_coord j s
    refine (hae_sum.and hae_all).mono fun x ⟨hsum, hcoord⟩ ↦ ?_
    obtain ⟨j, hj⟩ : ∃ j : Fin r, eval x (interp j) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ j : Fin r, eval x (interp j) = 0 := Finset.sum_eq_zero fun j _ ↦ hnone j
      linarith [hsum]
    refine ⟨j, funext fun s ↦ ?_⟩
    exact ((hcoord j s).resolve_right hj).symm
  have hfin_mem : ∀ᵐ x ∂μ, x ∈ Finset.univ.image pts :=
    hae_range.mono fun x hx ↦ by simpa using hx
  have hμ_sum : μ = ∑ i : Fin r, μ {pts i} • Measure.dirac (pts i) := by
    have h1 := Measure.ae_mem_finset_iff.mp hfin_mem
    rw [Finset.sum_image (fun a _ b _ hab ↦ hpts_inj hab)] at h1
    exact h1
  let u : Fin r → ℝ := fun i ↦ (μ {pts i}).toReal
  have hu_nonneg : ∀ i, 0 ≤ u i := fun _ ↦ ENNReal.toReal_nonneg
  have hμ_eq_u : μ = atomicMeasure u pts := by
    rw [atomicMeasure_def]
    nth_rw 1 [hμ_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_toReal (measure_ne_top μ {pts i})]
  have hu_eq_w : ∀ i : Fin r, u i = w i := fun i ↦ by
    have hi_deg : (interp i).totalDegree ≤ 2 * d :=
      (hinterp_deg i).trans (by omega)
    have hL_int : L (interp i) = ∫ x : σ → ℝ, eval x (interp i) ∂μ := (hμ.2 (interp i) hi_deg).2
    have hL_w : L (interp i) = w i := by
      rw [hrep (interp i) hi_deg, Finset.sum_eq_single i]
      · simp [hinterp_eval i i]
      · intro j _ hji
        simp [hinterp_eval i j, hji]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have hμ_u : ∫ x : σ → ℝ, eval x (interp i) ∂μ = u i := by
      rw [hμ_eq_u, integral_atomicMeasure hu_nonneg pts (fun x ↦ eval x (interp i)),
        Finset.sum_eq_single i]
      · simp [hinterp_eval i i]
      · intro j _ hji
        simp [hinterp_eval i j, hji]
      · intro h
        exact absurd (Finset.mem_univ i) h
    linarith
  rw [hμ_eq_u, show u = w from funext hu_eq_w]

/-- **Uniqueness under step-one flatness**: if `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` over `[Fintype σ]`
satisfies `(momentMatrix d L).PosSemidef` and `IsFlatMomentMatrix d 1 L`, then there exist
`r = (momentMatrix d L).rank` pairwise distinct atoms `pts` and strictly positive weights `w`
such that `atomicMeasure w pts` represents `L` up to order `d`, and every measure `μ` satisfying
`RepresentsMomentsUpTo d L μ` equals `atomicMeasure w pts`. -/
theorem measure_eq_atomicMeasure_of_isFlatMomentMatrix {σ : Type*} [Fintype σ] {d : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hPSD : (momentMatrix d L).PosSemidef)
    (hflat : IsFlatMomentMatrix d 1 L) :
    let r := (momentMatrix d L).rank
    ∃ (pts : Fin r → σ → ℝ) (w : Fin r → ℝ),
      Function.Injective pts ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = L 1 ∧
      RepresentsMomentsUpTo d L (atomicMeasure w pts) ∧
      ∀ μ : Measure (σ → ℝ), RepresentsMomentsUpTo d L μ → μ = atomicMeasure w pts := by
  intro r
  obtain ⟨pts, w, interp, hpts_inj, hw_pos, hw_sum, -, hrep, hinterp_deg, hinterp_eval⟩ :=
    exists_atomic_rep_of_isFlatMomentMatrix hPSD hflat
  have hd : 1 ≤ d := (isFlatMomentMatrix_iff.mp hflat).2.1
  refine ⟨pts, w, hpts_inj, hw_pos, hw_sum,
    representsMomentsUpTo_atomicMeasure (fun i ↦ (hw_pos i).le) hrep, fun μ hμ ↦ ?_⟩
  exact measure_eq_atomicMeasure_of_interp hd hpts_inj hrep hinterp_deg hinterp_eval hμ

/-- **Existence and uniqueness of representing measure under flatness**: if
`L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` over `[Fintype σ]` satisfies `(momentMatrix d L).PosSemidef` and
`IsFlatMomentMatrix d k L`, then there exists a unique finite measure `μ` on `σ → ℝ`
representing the moments of `L` up to order `d`. -/
theorem existsUnique_measure_of_isFlatMomentMatrix {σ : Type*} [Fintype σ] {d k : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hPSD : (momentMatrix d L).PosSemidef)
    (hflat : IsFlatMomentMatrix d k L) :
    ∃! μ : Measure (σ → ℝ), RepresentsMomentsUpTo d L μ := by
  obtain ⟨pts, w, -, -, -, hrep, huniq⟩ :=
    measure_eq_atomicMeasure_of_isFlatMomentMatrix hPSD hflat.one
  exact ⟨atomicMeasure w pts, hrep, huniq⟩

/-- Any two finite measures representing the moments of `L` up to order `d` under
`(momentMatrix d L).PosSemidef` and `IsFlatMomentMatrix d k L` are equal. -/
theorem measure_eq_of_isFlatMomentMatrix {σ : Type*} [Fintype σ] {d k : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hPSD : (momentMatrix d L).PosSemidef)
    (hflat : IsFlatMomentMatrix d k L) {μ₁ μ₂ : Measure (σ → ℝ)}
    (h₁ : RepresentsMomentsUpTo d L μ₁) (h₂ : RepresentsMomentsUpTo d L μ₂) :
    μ₁ = μ₂ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_measure_of_isFlatMomentMatrix hPSD hflat
  exact (huniq μ₁ h₁).trans (huniq μ₂ h₂).symm

/-- **Curto–Fialkow Flat Truncation with Uniqueness and Semialgebraic Support Localization**:
under `(momentMatrix d L).PosSemidef` and `IsFlatMomentMatrix d k L`, there exist
`r = (momentMatrix d L).rank` pairwise distinct atoms `pts` and strictly positive weights `w`
with linearly independent `monomialVec (d - k) (pts i)` such that `atomicMeasure w pts` is the
unique measure satisfying `RepresentsMomentsUpTo d L μ`, and every localizing constraint `g j`
with `polyHalfDegree (g j) ≤ k` and
`(localizingMatrix (d - polyHalfDegree (g j)) (g j) L).PosSemidef` evaluates nonnegatively at
every atom `pts i`. -/
theorem exists_atomic_rep_with_support_of_isFlatMomentMatrix {σ : Type*} [Fintype σ] {d k : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hPSD : (momentMatrix d L).PosSemidef)
    (hflat : IsFlatMomentMatrix d k L) {ι : Type*} (g : ι → MvPolynomial σ ℝ)
    (hg_deg : ∀ j, polyHalfDegree (g j) ≤ k)
    (hloc : ∀ j, (localizingMatrix (d - polyHalfDegree (g j)) (g j) L).PosSemidef) :
    let r := (momentMatrix d L).rank
    ∃ (pts : Fin r → σ → ℝ) (w : Fin r → ℝ),
      Function.Injective pts ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = L 1 ∧
      LinearIndependent ℝ (fun i ↦ monomialVec (d - k) (pts i)) ∧
      RepresentsMomentsUpTo d L (atomicMeasure w pts) ∧
      (∀ μ : Measure (σ → ℝ), RepresentsMomentsUpTo d L μ → μ = atomicMeasure w pts) ∧
      (∀ i j, 0 ≤ eval (pts i) (g j)) := by
  intro r
  obtain ⟨pts, w, interp, hpts_inj, hw_pos, hw_sum, hlin, hrep, hinterp_deg, hinterp_eval⟩ :=
    exists_atomic_rep_of_isFlatMomentMatrix hPSD hflat
  have hrep_meas : RepresentsMomentsUpTo d L (atomicMeasure w pts) :=
    representsMomentsUpTo_atomicMeasure (fun i ↦ (hw_pos i).le) hrep
  refine ⟨pts, w, hpts_inj, hw_pos, hw_sum, hlin, hrep_meas,
    fun μ hμ ↦ measure_eq_of_isFlatMomentMatrix hPSD hflat hμ hrep_meas, fun i j ↦ ?_⟩
  exact eval_nonneg_of_posSemidef_localizingMatrix (isFlatMomentMatrix_iff.mp hflat).2.1
    (hg_deg j) (totalDegree_le_two_mul_polyHalfDegree (g j)) hw_pos hrep hinterp_deg
    hinterp_eval (hloc j) i

end FlatUniqueness

/-! ### Concrete `Fin 2` positive and negative witnesses -/

section Witnesses

private lemma rank_eq_of_transpose_mul_self_submatrix_det_ne_zero {m : ℕ} {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (A : Matrix (Fin m) n ℝ) (hM : M = Aᵀ * A) (cols : Fin m → n)
    (hdet : (A.submatrix id cols).det ≠ 0) : M.rank = m := by
  rw [hM, Matrix.rank_transpose_mul_self]
  have hle1 : A.rank ≤ m := A.rank_le_card_height.trans (by simp)
  have hr : (A.submatrix id cols).rank = m := by
    simpa using Matrix.rank_of_isUnit (A.submatrix id cols)
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hsub_le := Matrix.rank_submatrix_le A id cols
  omega

/-- Positive uniqueness witness on `Fin 2`: for the rank-2 flat order-`2` functional
`L = (1/2) ev_{(0,0)} + (1/2) ev_{(1,0)}`, the measure `(1/2) δ_{(0,0)} + (1/2) δ_{(1,0)}` is
the unique measure satisfying `RepresentsMomentsUpTo 2 L μ`. -/
theorem existsUnique_representsMomentsUpTo_two_atoms_fin2 :
    let L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      (1 / 2 : ℝ) • (aeval (![0, 0] : Fin 2 → ℝ)).toLinearMap +
        (1 / 2 : ℝ) • (aeval (![1, 0] : Fin 2 → ℝ)).toLinearMap
    let μ₀ : Measure (Fin 2 → ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac ![0, 0] + (1 / 2 : ℝ≥0∞) • Measure.dirac ![1, 0]
    RepresentsMomentsUpTo 2 L μ₀ ∧
      (∀ μ : Measure (Fin 2 → ℝ), RepresentsMomentsUpTo 2 L μ → μ = μ₀) := by
  intro L μ₀
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let pts : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1, 0]]
  have hμ₀ : μ₀ = atomicMeasure w pts := by
    rw [atomicMeasure_def, Fin.sum_univ_two]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    simp only [w, pts, Matrix.cons_val_zero, Matrix.cons_val_one, hhalf]
    rfl
  have hrep : RepresentsMomentsUpTo 2 L μ₀ := by
    rw [hμ₀]
    refine representsMomentsUpTo_atomicMeasure (fun i ↦ by fin_cases i <;> norm_num [w])
      fun p _ ↦ ?_
    simp [L, w, pts, Fin.sum_univ_two]
  have hPSD : (momentMatrix 2 L).PosSemidef := hrep.posSemidef_momentMatrix
  have hflat : IsFlatMomentMatrix 2 1 L := isFlatMomentMatrix_two_atoms_fin2.1
  exact ⟨hrep, fun μ hμ ↦ measure_eq_of_isFlatMomentMatrix hPSD hflat hμ hrep⟩

/-- Negative non-uniqueness witness on `Fin 2` at order `1`: the functional
`L = (1/2) ev_{(-1,0)} + (1/2) ev_{(1,0)}` has `(momentMatrix 1 L).PosSemidef`,
`(momentMatrix 1 L).rank = 2`, `(momentMatrix 0 L).rank = 1`, and `¬ IsFlatMomentMatrix 1 1 L`,
and admits two distinct atomic measures
`μ₁ = (1/2) δ_{(-1,0)} + (1/2) δ_{(1,0)}` and
`μ₂ = (1/8) δ_{(-2,0)} + (1/8) δ_{(2,0)} + (3/4) δ_{(0,0)}`
both satisfying `RepresentsMomentsUpTo 1 L μᵢ`. -/
theorem exists_ne_representsMomentsUpTo_order_one_fin2 :
    let L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      (1 / 2 : ℝ) • (aeval (![-1, 0] : Fin 2 → ℝ)).toLinearMap +
        (1 / 2 : ℝ) • (aeval (![1, 0] : Fin 2 → ℝ)).toLinearMap
    let μ₁ : Measure (Fin 2 → ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac ![-1, 0] + (1 / 2 : ℝ≥0∞) • Measure.dirac ![1, 0]
    let μ₂ : Measure (Fin 2 → ℝ) :=
      (1 / 8 : ℝ≥0∞) • Measure.dirac ![-2, 0] + (1 / 8 : ℝ≥0∞) • Measure.dirac ![2, 0] +
        (3 / 4 : ℝ≥0∞) • Measure.dirac ![0, 0]
    RepresentsMomentsUpTo 1 L μ₁ ∧ RepresentsMomentsUpTo 1 L μ₂ ∧ μ₁ ≠ μ₂ ∧
      (momentMatrix 1 L).PosSemidef ∧ (momentMatrix 1 L).rank = 2 ∧
      (momentMatrix 0 L).rank = 1 ∧ ¬ IsFlatMomentMatrix 1 1 L := by
  intro L μ₁ μ₂
  let w₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let pts₁ : Fin 2 → Fin 2 → ℝ := ![![-1, 0], ![1, 0]]
  have hμ₁ : μ₁ = atomicMeasure w₁ pts₁ := by
    rw [atomicMeasure_def, Fin.sum_univ_two]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    simp only [w₁, pts₁, Matrix.cons_val_zero, Matrix.cons_val_one, hhalf]
    rfl
  have hrep₁ : RepresentsMomentsUpTo 1 L μ₁ := by
    rw [hμ₁]
    refine representsMomentsUpTo_atomicMeasure (fun i ↦ by fin_cases i <;> norm_num [w₁])
      fun p _ ↦ ?_
    simp [L, w₁, pts₁, Fin.sum_univ_two]
  let w₂ : Fin 3 → ℝ := ![1 / 8, 1 / 8, 3 / 4]
  let pts₂ : Fin 3 → Fin 2 → ℝ := ![![-2, 0], ![2, 0], ![0, 0]]
  have hμ₂ : μ₂ = atomicMeasure w₂ pts₂ := by
    rw [atomicMeasure_def, Fin.sum_univ_three]
    have h18 : ENNReal.ofReal (1 / 8 : ℝ) = (1 / 8 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    have h34 : ENNReal.ofReal (3 / 4 : ℝ) = (3 / 4 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    have h0 : w₂ 0 = 1 / 8 := rfl
    have h1 : w₂ 1 = 1 / 8 := rfl
    have h2 : w₂ 2 = 3 / 4 := rfl
    have hp0 : pts₂ 0 = ![-2, 0] := rfl
    have hp1 : pts₂ 1 = ![2, 0] := rfl
    have hp2 : pts₂ 2 = ![0, 0] := rfl
    rw [h0, h1, h2, hp0, hp1, hp2, h18, h34]
  have hrep₂ : RepresentsMomentsUpTo 1 L μ₂ := by
    rw [hμ₂]
    refine representsMomentsUpTo_atomicMeasure (fun i ↦ by fin_cases i <;> norm_num [w₂]) ?_
    have hmon : ∀ α : Fin 2 →₀ ℕ, α.degree ≤ 2 * 1 →
        L (monomial α 1) = ∑ i : Fin 3, w₂ i * eval (pts₂ i) (monomial α 1) := by
      intro α hα
      have hdeg : α 0 + α 1 ≤ 2 := by
        have h : (α.sum fun _ e ↦ e) ≤ 2 := hα
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
      have heval_pt : ∀ a : ℝ,
          eval ![a, 0] (monomial α (1 : ℝ)) = a ^ (α 0) * (0 : ℝ) ^ (α 1) := fun a ↦ by
        rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two]
        simp
      simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        AlgHom.toLinearMap_apply, aeval_eq_eval, Fin.sum_univ_three, w₂, pts₂,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      change (1 / 2 : ℝ) * eval ![-1, 0] (monomial α 1) +
          (1 / 2 : ℝ) * eval ![1, 0] (monomial α 1) =
        (1 / 8 : ℝ) * eval ![-2, 0] (monomial α 1) +
          (1 / 8 : ℝ) * eval ![2, 0] (monomial α 1) +
          (3 / 4 : ℝ) * eval ![0, 0] (monomial α 1)
      rw [heval_pt (-1), heval_pt 1, heval_pt (-2), heval_pt 2, heval_pt 0]
      by_cases h1 : α 1 = 0
      · have h0 : α 0 ≤ 2 := by omega
        interval_cases α 0 <;> simp [h1] <;> norm_num
      · simp [zero_pow h1]
    intro p hp
    exact eq_sum_eval_of_monomial p fun α hα ↦
      hmon α ((MvPolynomial.le_totalDegree hα).trans hp)
  have hne : μ₁ ≠ μ₂ := fun hEq ↦ by
    have hpt := congrArg (fun μ : Measure (Fin 2 → ℝ) ↦ μ {![2, 0]}) hEq
    have hne1 : (![-1, 0] : Fin 2 → ℝ) ≠ ![2, 0] := fun h ↦ by
      have h0 := congrFun h 0; norm_num at h0
    have hne2 : (![1, 0] : Fin 2 → ℝ) ≠ ![2, 0] := fun h ↦ by
      have h0 := congrFun h 0; norm_num at h0
    have hne3 : (![-2, 0] : Fin 2 → ℝ) ≠ ![2, 0] := fun h ↦ by
      have h0 := congrFun h 0; norm_num at h0
    have hne4 : (![0, 0] : Fin 2 → ℝ) ≠ ![2, 0] := fun h ↦ by
      have h0 := congrFun h 0; norm_num at h0
    simp only [μ₁, μ₂, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply,
      Set.mem_singleton_iff, hne1, hne2, hne3, hne4, Set.indicator_of_notMem,
      not_false_eq_true, Set.indicator_of_mem, Pi.one_apply, mul_zero, mul_one,
      add_zero, zero_add] at hpt
    exact absurd hpt.symm (by simp)
  have hPSD : (momentMatrix 1 L).PosSemidef := hrep₁.posSemidef_momentMatrix
  let v₀ := monomialVec 1 (![-1, 0] : Fin 2 → ℝ)
  let v₁ := monomialVec 1 (![1, 0] : Fin 2 → ℝ)
  let A : Matrix (Fin 2) (BoundedDegreeIndex (Fin 2) 1) ℝ :=
    Matrix.of fun j α ↦ (1 / Real.sqrt 2) * (if j = 0 then v₀ α else v₁ α)
  have hM : momentMatrix 1 L = Aᵀ * A := by
    ext α β
    simp only [L, momentMatrix_add, momentMatrix_smul, momentMatrix_eval_eq_vecMulVec,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue]
    change (1 / 2 : ℝ) * (v₀ α * v₀ β) + (1 / 2 : ℝ) * (v₁ α * v₁ β) =
      (1 / Real.sqrt 2 * v₀ α) * (1 / Real.sqrt 2 * v₀ β) +
      (1 / Real.sqrt 2 * v₁ α) * (1 / Real.sqrt 2 * v₁ β)
    rw [show (1 / 2 : ℝ) = (1 / Real.sqrt 2) * (1 / Real.sqrt 2) by
      rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]]; ring
  let α₀ : BoundedDegreeIndex (Fin 2) 1 := ⟨0, by simp⟩
  let α₁ : BoundedDegreeIndex (Fin 2) 1 := ⟨Finsupp.single 0 1, by simp⟩
  have hr1 : (momentMatrix 1 L).rank = 2 := by
    refine rank_eq_of_transpose_mul_self_submatrix_det_ne_zero A hM ![α₀, α₁] ?_
    rw [Matrix.det_fin_two]
    simp only [A, v₀, v₁, α₀, α₁, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte,
      one_ne_zero, monomialVec_apply, Fin.prod_univ_two, Finsupp.coe_zero, Pi.zero_apply,
      pow_zero, mul_one, Finsupp.single_eq_same, pow_one,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    nlinarith [mul_self_pos.mpr (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0)]
  have hL1 : L 1 = 1 := by simp [L]; norm_num
  have hr0 : (momentMatrix 0 L).rank = 1 := by
    have hle : (momentMatrix 0 L).rank ≤ 1 := by
      have hcard : Fintype.card (BoundedDegreeIndex (Fin 2) 0) = 1 := by
        rw [card_boundedDegreeIndex]
        norm_num
      exact (momentMatrix 0 L).rank_le_card_height.trans_eq hcard
    have hge : 1 ≤ (momentMatrix 0 L).rank := one_le_rank_momentMatrix_of_map_one hL1
    omega
  refine ⟨hrep₁, hrep₂, hne, hPSD, hr1, hr0, fun hflat ↦ ?_⟩
  have hEq := (isFlatMomentMatrix_iff.mp hflat).2.2
  rw [hr1, hr0] at hEq
  omega

end Witnesses

end PaperLib.Optimization.SparseMoments
