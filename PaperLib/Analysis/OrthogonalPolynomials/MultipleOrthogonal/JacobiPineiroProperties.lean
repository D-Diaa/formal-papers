module

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.JacobiPineiro
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.Angelesco
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Polynomial

/-!
# Jacobi–Piñeiro Multiple Orthogonal Polynomials: Properties and Hermite–Padé

Establishes existence, uniqueness, perfection, measure-scaling invariance, real-root simplicity in
`(0, 1)`, stepline pairing nonvanishing, repeated-exponent sharpness counterexamples, and
univariate Stieltjes–transform Hermite–Padé approximation for Jacobi–Piñeiro multiple orthogonal
polynomials on `[0, 1]`, together with general univariate Stieltjes–transform and Padé numerator
identities for compactly supported finite Borel measures on `ℝ`.

## Main definitions

* `PaperLib.Polynomial.stieltjesTransformMeasure`: real univariate Stieltjes transform
  `z ↦ ∫ x, (z - x)⁻¹ ∂μ`.
* `PaperLib.Polynomial.stieltjesPadeNumeratorMeasure`: Type II Hermite–Padé numerator polynomial
  associated with a Borel measure `μ` and denominator polynomial `P : ℝ[X]`.

## Main results

* `PaperLib.Polynomial.existsUnique_isMonicTypeIIOn_jacobiPineiro`,
  `PaperLib.Polynomial.existsUnique_isTypeIIMultipleOrthogonal_jacobiPineiro`,
  `PaperLib.MeasureTheory.isPerfectMultipleSystem_jacobiPineiro`,
  `PaperLib.Polynomial.existsUnique_isNormalTypeIOn_jacobiPineiro`:
  AT existence, uniqueness, and perfection for Jacobi–Piñeiro systems.
* `PaperLib.Polynomial.isTypeIIMultipleOrthogonal_smul_measure`,
  `PaperLib.Polynomial.isTypeIIMultipleOrthogonal_smul_iff`,
  `PaperLib.MeasureTheory.isPerfectMultipleSystem_smul_iff`,
  `PaperLib.MeasureTheory.isPerfectMultipleSystem_smul_measure`,
  `PaperLib.MeasureTheory.multipleOrthogonalPoly_smul`:
  measure-scaling invariance for Type II multiple orthogonality and perfection.
* `PaperLib.Polynomial.card_roots_Ioo_eq_sum_of_isTypeIIMultipleOrthogonal_jacobiPineiro`,
  `PaperLib.Polynomial.splits_of_isTypeIIMultipleOrthogonal_jacobiPineiro`,
  `PaperLib.Polynomial.nodup_roots_of_isTypeIIMultipleOrthogonal_jacobiPineiro`,
  `PaperLib.Polynomial.separable_of_isTypeIIMultipleOrthogonal_jacobiPineiro`,
  `PaperLib.Polynomial.roots_subset_Ioo_of_isTypeIIMultipleOrthogonal_jacobiPineiro`,
  `PaperLib.Polynomial.jacobiPineiro_stepline_pairing_ne_zero`:
  simple zeros in `(0, 1)` and stepline pairing nonvanishing for Jacobi–Piñeiro polynomials.
* `PaperLib.Polynomial.not_existsUnique_isTypeIIMultipleOrthogonal_jacobiPineiro_eq`,
  `PaperLib.MeasureTheory.not_isPerfectMultipleSystem_jacobiPineiro_eq`:
  sharpness counterexamples showing failure of uniqueness and perfection for repeated exponents.
* `PaperLib.Polynomial.integrable_pow_of_measure_compl_Icc_eq_zero`,
  `PaperLib.Polynomial.jacobiPineiroMeasure_compl_Icc_eq_zero`,
  `PaperLib.Polynomial.isFiniteMeasure_jacobiPineiroMeasure`:
  measure support and moment integrability bridges.
* `PaperLib.Polynomial.natDegree_stieltjesPadeNumeratorMeasure_le`,
  `PaperLib.Polynomial.eval_stieltjesPadeNumeratorMeasure_of_integrable_pow`,
  `PaperLib.Polynomial.eval_stieltjesPadeNumeratorMeasure`,
  `PaperLib.Polynomial.stieltjesTransformMeasure_mul_sub_padeNumerator_eq`,
  `PaperLib.Polynomial.stieltjesTransformMeasure_mul_isBigO`,
  `PaperLib.Polynomial.jacobiPineiro_hermitePade_isBigO`:
  degree bound, integral representation, remainder identity, and `O(z ^ (-n j - 1))`
  Type II Hermite–Padé approximation.

## References

* L. R. Piñeiro, *On simultaneous approximations for a collection of Markov functions*,
  Vestnik Moskov. Univ. Ser. I Mat. Mekh. (1987), no. 2, 67–70.
* E. M. Nikishin and V. N. Sorokin, *Rational Approximations and Orthogonality*,
  Translations of Mathematical Monographs, vol. 92, Amer. Math. Soc., 1991, Chapter 4.
  DOI: `10.1090/mmono/092`.
* A. I. Aptekarev, *Multiple orthogonal polynomials*,
  J. Comput. Appl. Math. **99** (1998), 423–447. DOI: `10.1016/s0377-0427(98)00175-7`.
* W. Van Assche and E. Coussement, *Some classical multiple orthogonal polynomials*,
  J. Comput. Appl. Math. **127** (2001), 317–347. DOI: `10.1016/s0377-0427(00)00503-3`.
* A. I. Aptekarev, A. Branquinho, and W. Van Assche, *Multiple orthogonal polynomials for
  classical weights*, Trans. Amer. Math. Soc. **355** (2003), 3887–3914.
  DOI: `10.1090/s0002-9947-03-03330-0`.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*,
  Cambridge University Press, 2005, Chapter 23. DOI: `10.1017/cbo9781107325982`.
* M. Haneczok and W. Van Assche, *Interlacing properties of zeros of multiple orthogonal
  polynomials*, J. Math. Anal. Appl. **389** (2012), 429–438.
  DOI: `10.1016/j.jmaa.2011.11.077`.
-/

public section

noncomputable section

open Asymptotics Finset Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal Nat Polynomial Topology

namespace PaperLib.Polynomial

/-! ### 1. AT existence, uniqueness, and perfection for Jacobi–Piñeiro weights -/

private lemma integrableOn_pow_mul_jacobiPineiroWeight {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hβ : -1 < β) (n : Fin r → ℕ) :
    ∀ j : Fin r, ∀ k < multiIndexNorm n + n j,
      IntegrableOn (fun x : ℝ ↦ x ^ k * jacobiPineiroWeight (α j) β x) (Set.Icc 0 1) := by
  intro j k _
  simpa using integrableOn_poly_mul_jacobiPineiroWeight (hα j) hβ 1 k

/-- **Existence and uniqueness of monic Type II Jacobi–Piñeiro polynomials**: under the AT
conditions `-1 < α j`, `-1 < β`, and `α i - α j ∉ ℤ` for `i ≠ j`, there exists a unique monic
Type II multiple orthogonal polynomial on `[0, 1]` for every multi-index `n : Fin r → ℕ`. -/
theorem existsUnique_isMonicTypeIIOn_jacobiPineiro {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) (n : Fin r → ℕ) :
    ∃! P : ℝ[X], IsMonicTypeIIOn (Set.Icc 0 1) (fun j ↦ jacobiPineiroWeight (α j) β) n P := by
  rw [existsUnique_isMonicTypeIIOn_iff (integrableOn_pow_mul_jacobiPineiroWeight hα hβ n)]
  intro Q hQ hortho
  by_cases hQ0 : Q = 0
  · exact hQ0
  · exact eq_zero_of_ortho_jacobiPineiro hα hα_diff hβ
      (by simpa [multiIndexNorm_def] using hQ hQ0) hortho

/-- **Existence and uniqueness of Type II Jacobi–Piñeiro polynomials (measure form)**: under the AT
conditions `-1 < α j`, `-1 < β`, and `α i - α j ∉ ℤ` for `i ≠ j`, every multi-index
`n : Fin r → ℕ` admits a unique `P : ℝ[X]` satisfying
`IsTypeIIMultipleOrthogonal (fun j ↦ jacobiPineiroMeasure (α j) β) n P`. -/
theorem existsUnique_isTypeIIMultipleOrthogonal_jacobiPineiro {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) (n : Fin r → ℕ) :
    ∃! P : ℝ[X], IsTypeIIMultipleOrthogonal (fun j ↦ jacobiPineiroMeasure (α j) β) n P := by
  simpa only [isTypeIIMultipleOrthogonal_jacobiPineiroMeasure_iff hα hβ] using
    existsUnique_isMonicTypeIIOn_jacobiPineiro hα hα_diff hβ n

end PaperLib.Polynomial

namespace PaperLib.MeasureTheory

open PaperLib.Polynomial

/-- **Perfection of the Jacobi–Piñeiro system**: under the AT conditions `-1 < α j`, `-1 < β`, and
`α i - α j ∉ ℤ` for `i ≠ j`, the tuple `fun j ↦ jacobiPineiroMeasure (α j) β` is a perfect multiple
system. -/
theorem isPerfectMultipleSystem_jacobiPineiro {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) :
    IsPerfectMultipleSystem (fun j ↦ jacobiPineiroMeasure (α j) β) := by
  rw [isPerfectMultipleSystem_iff]
  exact fun n ↦ existsUnique_isTypeIIMultipleOrthogonal_jacobiPineiro hα hα_diff hβ n

end PaperLib.MeasureTheory

namespace PaperLib.Polynomial

/-- **Existence and uniqueness of normal Type I Jacobi–Piñeiro vectors**: under the AT conditions
`-1 < α j`, `-1 < β`, and `α i - α j ∉ ℤ` for `i ≠ j`, every positive-norm multi-index
`1 ≤ multiIndexNorm n` admits a unique normalized Type I vector on `[0, 1]`. -/
theorem existsUnique_isNormalTypeIOn_jacobiPineiro {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) {n : Fin r → ℕ} (hn : 1 ≤ multiIndexNorm n) :
    ∃! A : Fin r → ℝ[X],
      IsNormalTypeIOn (Set.Icc 0 1) (fun j ↦ jacobiPineiroWeight (α j) β) n A :=
  (existsUnique_isNormalTypeIOn_iff_existsUnique_isMonicTypeIIOn hn
    (integrableOn_pow_mul_jacobiPineiroWeight hα hβ n)).mpr
    (existsUnique_isMonicTypeIIOn_jacobiPineiro hα hα_diff hβ n)

/-! ### 2. Measure-scaling invariance for Type II multiple orthogonality -/

/-- Type II multiple orthogonality is preserved under scaling each measure `μ j` by a nonnegative
constant `(c j : ℝ≥0∞)`. -/
theorem isTypeIIMultipleOrthogonal_smul_measure {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ}
    {P : ℝ[X]} (hP : IsTypeIIMultipleOrthogonal μ n P) (c : Fin r → ℝ≥0) :
    IsTypeIIMultipleOrthogonal (fun j ↦ (c j : ℝ≥0∞) • μ j) n P := by
  rw [isTypeIIMultipleOrthogonal_iff]
  refine ⟨hP.monic, hP.natDegree, fun j k hk ↦ ?_⟩
  rw [integral_smul_measure, hP.integral_pow_mul_eval_eq_zero hk, smul_zero]

/-- For strictly positive scale factors `c : Fin r → ℝ≥0`, Type II multiple orthogonality is
invariant under replacing `μ j` with `(c j : ℝ≥0∞) • μ j`. -/
theorem isTypeIIMultipleOrthogonal_smul_iff {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ}
    {P : ℝ[X]} {c : Fin r → ℝ≥0} (hc : ∀ j, 0 < c j) :
    IsTypeIIMultipleOrthogonal (fun j ↦ (c j : ℝ≥0∞) • μ j) n P ↔
      IsTypeIIMultipleOrthogonal μ n P := by
  refine ⟨fun hP ↦ ?_, fun hP ↦ isTypeIIMultipleOrthogonal_smul_measure hP c⟩
  rw [isTypeIIMultipleOrthogonal_iff]
  refine ⟨hP.monic, hP.natDegree, fun j k hk ↦ ?_⟩
  have h0 := hP.integral_pow_mul_eval_eq_zero hk
  rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (NNReal.coe_pos.mpr (hc j)).ne'

end PaperLib.Polynomial

namespace PaperLib.MeasureTheory

open PaperLib.Polynomial

/-- Perfection of a multiple measure system is invariant under strictly positive componentwise
scaling `μ j ↦ (c j : ℝ≥0∞) • μ j`. -/
theorem isPerfectMultipleSystem_smul_iff {r : ℕ} {μ : Fin r → Measure ℝ} {c : Fin r → ℝ≥0}
    (hc : ∀ j, 0 < c j) :
    IsPerfectMultipleSystem (fun j ↦ (c j : ℝ≥0∞) • μ j) ↔ IsPerfectMultipleSystem μ := by
  simp only [isPerfectMultipleSystem_iff, isTypeIIMultipleOrthogonal_smul_iff hc]

/-- Scaling a perfect multiple system componentwise by strictly positive constants preserves
perfection. -/
theorem isPerfectMultipleSystem_smul_measure {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : IsPerfectMultipleSystem μ) {c : Fin r → ℝ≥0} (hc : ∀ j, 0 < c j) :
    IsPerfectMultipleSystem (fun j ↦ (c j : ℝ≥0∞) • μ j) :=
  (isPerfectMultipleSystem_smul_iff hc).mpr hμ

/-- Canonical Type II multiple orthogonal polynomials are invariant under strictly positive
componentwise scaling `μ j ↦ (c j : ℝ≥0∞) • μ j`. -/
theorem multipleOrthogonalPoly_smul {r : ℕ} {μ : Fin r → Measure ℝ} {c : Fin r → ℝ≥0}
    (hc : ∀ j, 0 < c j) (n : Fin r → ℕ) :
    multipleOrthogonalPoly (fun j ↦ (c j : ℝ≥0∞) • μ j) n = multipleOrthogonalPoly μ n := by
  classical
  have hiff :
      (∃! P : ℝ[X], IsTypeIIMultipleOrthogonal (fun j ↦ (c j : ℝ≥0∞) • μ j) n P) ↔
        ∃! P : ℝ[X], IsTypeIIMultipleOrthogonal μ n P := by
    simp only [isTypeIIMultipleOrthogonal_smul_iff hc]
  by_cases h : ∃! P : ℝ[X], IsTypeIIMultipleOrthogonal μ n P
  · have h' : ∃! P : ℝ[X], IsTypeIIMultipleOrthogonal (fun j ↦ (c j : ℝ≥0∞) • μ j) n P :=
      hiff.mpr h
    have hspec :
        IsTypeIIMultipleOrthogonal (fun j ↦ (c j : ℝ≥0∞) • μ j) n
          (multipleOrthogonalPoly μ n) :=
      isTypeIIMultipleOrthogonal_smul_measure (multipleOrthogonalPoly_spec h) c
    exact (eq_multipleOrthogonalPoly h' hspec).symm
  · have h' : ¬ ∃! P : ℝ[X], IsTypeIIMultipleOrthogonal (fun j ↦ (c j : ℝ≥0∞) • μ j) n P :=
      fun h0 ↦ h (hiff.mp h0)
    simp only [multipleOrthogonalPoly_def, h, h', ↓reduceDIte]

end PaperLib.MeasureTheory

namespace PaperLib.Polynomial

/-! ### 3. Simple zeros in `(0, 1)` and stepline pairing nonvanishing -/

private lemma jacobiPineiro_root_cards {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) {n : Fin r → ℕ} {P : ℝ[X]}
    (hP : IsTypeIIMultipleOrthogonal (fun j ↦ jacobiPineiroMeasure (α j) β) n P) :
    (P.roots.toFinset.filter (· ∈ Set.Ioo (0 : ℝ) 1)).card = ∑ j, n j ∧
      P.roots.toFinset.card = ∑ j, n j ∧
      P.roots.card = ∑ j, n j := by
  have hPm := (isTypeIIMultipleOrthogonal_jacobiPineiroMeasure_iff hα hβ).mp hP
  have hge : ∑ j, n j ≤ (P.roots.toFinset.filter (· ∈ Set.Ioo (0 : ℝ) 1)).card :=
    le_card_roots_Ioo_of_ortho_jacobiPineiro hα hα_diff hβ hP.ne_zero
      fun j k hk ↦ (hPm.ortho j k hk).2
  have hle1 : (P.roots.toFinset.filter (· ∈ Set.Ioo (0 : ℝ) 1)).card ≤ P.roots.toFinset.card :=
    Finset.card_filter_le _ _
  have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hle3 : P.roots.card ≤ ∑ j, n j := by
    simpa [hP.natDegree] using card_roots' P
  exact ⟨by omega, by omega, by omega⟩

/-- **Exact root count in `(0, 1)`**: under the AT conditions, any Type II multiple orthogonal
polynomial `P` for `jacobiPineiroMeasure` at `n` has exactly `∑ j, n j` distinct roots in
`Set.Ioo (0 : ℝ) 1`. -/
theorem card_roots_Ioo_eq_sum_of_isTypeIIMultipleOrthogonal_jacobiPineiro
    {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) {n : Fin r → ℕ} {P : ℝ[X]}
    (hP : IsTypeIIMultipleOrthogonal (fun j ↦ jacobiPineiroMeasure (α j) β) n P) :
    (P.roots.toFinset.filter (· ∈ Set.Ioo (0 : ℝ) 1)).card = ∑ j, n j :=
  (jacobiPineiro_root_cards hα hα_diff hβ hP).1

/-- **Real splitting**: under the AT conditions, every Type II Jacobi–Piñeiro multiple orthogonal
polynomial splits over `ℝ`. -/
theorem splits_of_isTypeIIMultipleOrthogonal_jacobiPineiro
    {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) {n : Fin r → ℕ} {P : ℝ[X]}
    (hP : IsTypeIIMultipleOrthogonal (fun j ↦ jacobiPineiroMeasure (α j) β) n P) :
    P.Splits := by
  rw [Polynomial.splits_iff_card_roots, (jacobiPineiro_root_cards hα hα_diff hβ hP).2.2,
    hP.natDegree]

/-- **Root simplicity**: under the AT conditions, every Type II Jacobi–Piñeiro multiple orthogonal
polynomial has nodup roots in `ℝ`. -/
theorem nodup_roots_of_isTypeIIMultipleOrthogonal_jacobiPineiro
    {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) {n : Fin r → ℕ} {P : ℝ[X]}
    (hP : IsTypeIIMultipleOrthogonal (fun j ↦ jacobiPineiroMeasure (α j) β) n P) :
    P.roots.Nodup := by
  have hc := jacobiPineiro_root_cards hα hα_diff hβ hP
  rw [← Multiset.toFinset_card_eq_card_iff_nodup, hc.2.1, hc.2.2]

/-- **Separability**: under the AT conditions, every Type II Jacobi–Piñeiro multiple orthogonal
polynomial is separable over `ℝ`. -/
theorem separable_of_isTypeIIMultipleOrthogonal_jacobiPineiro
    {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) {n : Fin r → ℕ} {P : ℝ[X]}
    (hP : IsTypeIIMultipleOrthogonal (fun j ↦ jacobiPineiroMeasure (α j) β) n P) :
    P.Separable :=
  (Polynomial.nodup_roots_iff_of_splits hP.ne_zero
    (splits_of_isTypeIIMultipleOrthogonal_jacobiPineiro hα hα_diff hβ hP)).mp
    (nodup_roots_of_isTypeIIMultipleOrthogonal_jacobiPineiro hα hα_diff hβ hP)

/-- **Localization of roots to `(0, 1)`**: under the AT conditions, every real root of a Type II
Jacobi–Piñeiro multiple orthogonal polynomial lies strictly in `Set.Ioo (0 : ℝ) 1`. -/
theorem roots_subset_Ioo_of_isTypeIIMultipleOrthogonal_jacobiPineiro
    {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) {n : Fin r → ℕ} {P : ℝ[X]}
    (hP : IsTypeIIMultipleOrthogonal (fun j ↦ jacobiPineiroMeasure (α j) β) n P) :
    ∀ x ∈ P.roots, x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hc := jacobiPineiro_root_cards hα hα_diff hβ hP
  have hfilt : P.roots.toFinset.filter (· ∈ Set.Ioo (0 : ℝ) 1) = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  intro x hx
  have hx' : x ∈ P.roots.toFinset.filter (· ∈ Set.Ioo (0 : ℝ) 1) := by
    rw [hfilt]
    exact Multiset.mem_toFinset.mpr hx
  exact (Finset.mem_filter.mp hx').2

/-- **Stepline pairing nonvanishing for Jacobi–Piñeiro systems**: under the AT conditions, if `P`
is a Type II multiple orthogonal polynomial at the stepline multi-index
`fun i ↦ if i < j then q + 1 else q` and `Q : ℝ[X]` is monic of degree `q`, then
`∫ x, P.eval x * Q.eval x ∂(jacobiPineiroMeasure (α j) β) ≠ 0`. -/
theorem jacobiPineiro_stepline_pairing_ne_zero
    {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hα_diff : ∀ i j, i ≠ j → ∀ k : ℤ, α i - α j ≠ k)
    (hβ : -1 < β) {j : Fin r} {q : ℕ} {P Q : ℝ[X]}
    (hP : IsTypeIIMultipleOrthogonal (fun i ↦ jacobiPineiroMeasure (α i) β)
      (fun i ↦ if i < j then q + 1 else q) P)
    (hQ_monic : Q.Monic) (hQ_deg : Q.natDegree = q) :
    ∫ x, P.eval x * Q.eval x ∂(jacobiPineiroMeasure (α j) β) ≠ 0 := by
  intro hzero
  set n : Fin r → ℕ := fun i ↦ if i < j then q + 1 else q
  set n' : Fin r → ℕ := Function.update n j (q + 1)
  have hnj : n j = q := by simp [n]
  have hsum_n' : ∑ i, n' i = (∑ i, n i) + 1 := by
    have hdiff : ∀ i : Fin r, n' i = n i + if i = j then 1 else 0 := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp [n', hnj]
      · simp [n', hij]
    simp_rw [hdiff]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hPq : ∫ x, P.eval x * x ^ q ∂(jacobiPineiroMeasure (α j) β) = 0 := by
    let R : ℝ[X] := Q - X ^ q
    have hPR : ∫ x, P.eval x * R.eval x ∂(jacobiPineiroMeasure (α j) β) = 0 := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hdeg_eq : Q.degree = (X ^ q : ℝ[X]).degree := by
          rw [degree_eq_natDegree hQ_monic.ne_zero, hQ_deg, degree_X_pow]
        have hlt : R.degree < Q.degree :=
          degree_sub_lt_left hdeg_eq hQ_monic.ne_zero
            (by rw [hQ_monic.leadingCoeff, (monic_X_pow q).leadingCoeff])
        rw [degree_eq_natDegree hR0, degree_eq_natDegree hQ_monic.ne_zero, hQ_deg] at hlt
        have hR_lt : R.natDegree < n j := by
          rw [hnj]
          exact_mod_cast hlt
        exact hP.integral_mul_eval_eq_zero (integrable_pow_jacobiPineiroMeasure (hα j) hβ) hR_lt
    have hfun : (fun x : ℝ ↦ P.eval x * x ^ q) =
        fun x ↦ P.eval x * Q.eval x - P.eval x * R.eval x := by
      ext x; simp [R, mul_sub]
    have hint_mul (S : ℝ[X]) :
        Integrable (fun x : ℝ ↦ P.eval x * S.eval x) (jacobiPineiroMeasure (α j) β) := by
      have heq : (fun x : ℝ ↦ P.eval x * S.eval x) =
          fun x ↦ ∑ k ∈ Finset.range ((P * S).natDegree + 1), (P * S).coeff k * x ^ k := by
        ext x; rw [← eval_mul, (P * S).eval_eq_sum_range x]
      rw [heq]
      exact integrable_finsetSum _ fun k _ ↦
        (integrable_pow_jacobiPineiroMeasure (hα j) hβ k).const_mul _
    rw [hfun, integral_sub (hint_mul Q) (hint_mul R), hzero, hPR, sub_self]
  have hortho' : ∀ i : Fin r, ∀ k < n' i,
      ∫ x in Set.Icc (0 : ℝ) 1, P.eval x * x ^ k * jacobiPineiroWeight (α i) β x = 0 := by
    intro i k hk
    rw [← integral_jacobiPineiroMeasure]
    by_cases hij : i = j
    · subst hij
      simp only [n', Function.update_self] at hk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · simpa only [mul_comm] using hP.integral_pow_mul_eval_eq_zero (j := i) (hnj.symm ▸ hlt)
      · exact hPq
    · simp only [n', Function.update_of_ne hij] at hk
      simpa only [mul_comm] using hP.integral_pow_mul_eval_eq_zero hk
  have hP0 : P = 0 := eq_zero_of_ortho_jacobiPineiro hα hα_diff hβ
    (by rw [hP.natDegree, hsum_n']; omega) hortho'
  exact hP.ne_zero hP0

/-! ### 4. Sharpness counterexamples and non-vacuity witness -/

private lemma jacobiPineiroMeasure_eq (α β : ℝ) :
    jacobiPineiroMeasure α β =
      (volume.restrict (Set.Icc 0 1)).withDensity
        (fun x ↦ ENNReal.ofReal (jacobiPineiroWeight α β x)) := rfl

private lemma jacobiPineiroMeasure_zero_zero :
    jacobiPineiroMeasure 0 0 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  have hw : (fun x : ℝ ↦ ENNReal.ofReal (jacobiPineiroWeight 0 0 x)) = 1 := by
    ext x
    simp [jacobiPineiroWeight_apply]
  rw [jacobiPineiroMeasure_eq, hw, withDensity_one, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]

/-- **Sharpness counterexample (non-uniqueness for repeated exponents)**: when `α = ![0, 0]` and
`β = 0`, uniqueness of Type II multiple orthogonal polynomials fails at multi-index `![1, 1]`. -/
theorem not_existsUnique_isTypeIIMultipleOrthogonal_jacobiPineiro_eq :
    ¬ ∃! P : ℝ[X],
      IsTypeIIMultipleOrthogonal
        (fun j ↦ jacobiPineiroMeasure ((![0, 0] : Fin 2 → ℝ) j) 0) ![1, 1] P := by
  have hμ : (fun j : Fin 2 ↦ jacobiPineiroMeasure ((![0, 0] : Fin 2 → ℝ) j) 0) =
      fun _ : Fin 2 ↦ volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    ext j
    fin_cases j <;> simp [jacobiPineiroMeasure_zero_zero]
  rw [hμ]
  exact PaperLib.MeasureTheory.not_existsUnique_isTypeIIMultipleOrthogonal_const_Ioo_one_one

end PaperLib.Polynomial

namespace PaperLib.MeasureTheory

open PaperLib.Polynomial

/-- **Sharpness counterexample (failure of perfection for repeated exponents)**: when `α = ![0, 0]`
and `β = 0`, the Jacobi–Piñeiro measure tuple is not a perfect multiple system, showing that the
pairwise non-integer separation hypothesis `α i - α j ∉ ℤ` cannot be omitted. -/
theorem not_isPerfectMultipleSystem_jacobiPineiro_eq :
    ¬ IsPerfectMultipleSystem
      (fun j ↦ jacobiPineiroMeasure ((![0, 0] : Fin 2 → ℝ) j) 0) :=
  fun hperf ↦ not_existsUnique_isTypeIIMultipleOrthogonal_jacobiPineiro_eq
    (isPerfectMultipleSystem_iff.mp hperf ![1, 1])

end PaperLib.MeasureTheory

namespace PaperLib.Polynomial

example : IsJacobiPineiroParam (![0, 1 / 2] : Fin 2 → ℝ) 0 := by
  rw [isJacobiPineiroParam_iff]
  refine ⟨by norm_num, fun j ↦ by fin_cases j <;> norm_num, fun i j hij z hz ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · change (0 : ℝ) - 1 / 2 = z at hz
    have h2 : (2 * z : ℤ) = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * (z : ℝ) = -1)
    omega
  · change (1 / 2 : ℝ) - 0 = z at hz
    have h2 : (2 * z : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (z : ℝ) = 1)
    omega
  · exact hij rfl

/-! ### 5. Compact-support measure bridges and Jacobi–Piñeiro finiteness -/

private lemma ae_mem_Icc_of_compl_eq_zero {μ : Measure ℝ} {a b : ℝ}
    (hsupp : μ (Set.Icc a b)ᶜ = 0) : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by
  rw [ae_iff]
  exact hsupp

private lemma integrable_of_continuousOn_Icc_of_compl_eq_zero {μ : Measure ℝ}
    [IsFiniteMeasure μ] {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hf_cont : ContinuousOn f (Set.Icc a b)) :
    Integrable f μ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  refine Integrable.of_bound hf_meas M ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with x hx
  exact hM x hx

/-- Any finite Borel measure supported on `[a, b]` integrates every monomial `x ↦ x ^ k`. -/
theorem integrable_pow_of_measure_compl_Icc_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) μ :=
  integrable_of_continuousOn_Icc_of_compl_eq_zero hsupp (continuous_pow k).aestronglyMeasurable
    (continuous_pow k).continuousOn

/-- Every Jacobi–Piñeiro measure `jacobiPineiroMeasure α β` vanishes outside `Set.Icc 0 1`. -/
theorem jacobiPineiroMeasure_compl_Icc_eq_zero (α β : ℝ) :
    jacobiPineiroMeasure α β (Set.Icc 0 1)ᶜ = 0 := by
  rw [jacobiPineiroMeasure_eq]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply isClosed_Icc.isOpen_compl.measurableSet,
    Set.compl_inter_self, measure_empty]

/-- For `-1 < α` and `-1 < β`, `jacobiPineiroMeasure α β` is a finite Borel measure on `ℝ`. -/
theorem isFiniteMeasure_jacobiPineiroMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsFiniteMeasure (jacobiPineiroMeasure α β) := by
  refine ⟨?_⟩
  rw [jacobiPineiroMeasure_eq, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have heq : ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (jacobiPineiroWeight α β x) =
      ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖jacobiPineiroWeight α β x‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (jacobiPineiroWeight_nonneg hx.1 hx.2)]
  rw [heq]
  exact (integrableOn_jacobiPineiroWeight hα hβ).hasFiniteIntegral

/-! ### 6. Univariate Stieltjes transform and Type II Hermite–Padé approximation -/

/-- The real univariate Stieltjes (Cauchy–Markov) transform of a Borel measure `μ` at `z : ℝ`,
defined by `∫ x, (z - x)⁻¹ ∂μ`. -/
@[expose]
def stieltjesTransformMeasure (μ : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ x, (z - x)⁻¹ ∂μ

/-- Pointwise evaluation of `stieltjesTransformMeasure`. -/
theorem stieltjesTransformMeasure_apply (μ : Measure ℝ) (z : ℝ) :
    stieltjesTransformMeasure μ z = ∫ x, (z - x)⁻¹ ∂μ := rfl

/-- The Stieltjes transform of the zero measure vanishes identically. -/
@[simp]
theorem stieltjesTransformMeasure_zero (z : ℝ) :
    stieltjesTransformMeasure 0 z = 0 := by
  simp [stieltjesTransformMeasure_apply]

/-- The Type II Hermite–Padé numerator polynomial associated with a Borel measure `μ` and
denominator polynomial `P : ℝ[X]`, defined by
`∑ j ∈ range (P.natDegree + 1), ∑ h ∈ range j, C (P.coeff j * ∫ x, x ^ h ∂μ) * X ^ (j - 1 - h)`. -/
@[expose]
def stieltjesPadeNumeratorMeasure (μ : Measure ℝ) (P : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (P.natDegree + 1),
    ∑ h ∈ Finset.range j, C (P.coeff j * ∫ x, x ^ h ∂μ) * X ^ (j - 1 - h)

/-- The Padé numerator polynomial associated with the zero polynomial is zero. -/
@[simp]
theorem stieltjesPadeNumeratorMeasure_zero_right (μ : Measure ℝ) :
    stieltjesPadeNumeratorMeasure μ 0 = 0 := by
  simp [stieltjesPadeNumeratorMeasure]

/-- Degree bound for the Type II Hermite–Padé numerator polynomial:
`(stieltjesPadeNumeratorMeasure μ P).natDegree ≤ P.natDegree - 1`. -/
theorem natDegree_stieltjesPadeNumeratorMeasure_le (μ : Measure ℝ) (P : ℝ[X]) :
    (stieltjesPadeNumeratorMeasure μ P).natDegree ≤ P.natDegree - 1 := by
  rw [stieltjesPadeNumeratorMeasure]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjle : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine natDegree_sum_le_of_forall_le _ _ fun h hh ↦ ?_
  have hhj : h < j := Finset.mem_range.mp hh
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

private lemma sub_mul_geom_sum_two (z x : ℝ) (j : ℕ) :
    (z - x) * ∑ h ∈ Finset.range j, x ^ h * z ^ (j - 1 - h) = z ^ j - x ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Nat.succ_sub_one]
    have hsplit : ∑ h ∈ Finset.range j, x ^ h * z ^ (j - h) =
        z * ∑ h ∈ Finset.range j, x ^ h * z ^ (j - 1 - h) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hhj : h < j := Finset.mem_range.mp hh
      have hpow : z ^ (j - h) = z * z ^ (j - 1 - h) := by
        rw [show j - h = (j - 1 - h) + 1 by omega, pow_succ']
      rw [hpow]
      ring
    rw [hsplit, Nat.sub_self, pow_zero, mul_one, mul_add, ← mul_assoc, mul_comm (z - x) z,
      mul_assoc, ih]
    ring

private lemma poly_eval_sub_eq_mul_sum (P : ℝ[X]) (z x : ℝ) :
    (z - x) * ∑ j ∈ Finset.range (P.natDegree + 1),
        ∑ h ∈ Finset.range j, P.coeff j * x ^ h * z ^ (j - 1 - h) =
      P.eval z - P.eval x := by
  rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (P.natDegree + 1),
      (z - x) * ∑ h ∈ Finset.range j, P.coeff j * x ^ h * z ^ (j - 1 - h) =
        P.coeff j * z ^ j - P.coeff j * x ^ j := by
    intro j _
    have hpull : ∑ h ∈ Finset.range j, P.coeff j * x ^ h * z ^ (j - 1 - h) =
        P.coeff j * ∑ h ∈ Finset.range j, x ^ h * z ^ (j - 1 - h) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ ↦ by ring
    rw [hpull, ← mul_assoc, mul_comm (z - x) (P.coeff j), mul_assoc, sub_mul_geom_sum_two]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← P.eval_eq_sum_range,
    ← P.eval_eq_sum_range]

/-- **Integral representation of the Padé numerator polynomial (finite-moment form)**: if all
monomials are `μ`-integrable and `μ {z} = 0`, then
`(stieltjesPadeNumeratorMeasure μ P).eval z = ∫ x, (P.eval z - P.eval x) / (z - x) ∂μ`. -/
theorem eval_stieltjesPadeNumeratorMeasure_of_integrable_pow {μ : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (P : ℝ[X]) {z : ℝ} (hz : μ {z} = 0) :
    (stieltjesPadeNumeratorMeasure μ P).eval z = ∫ x, (P.eval z - P.eval x) / (z - x) ∂μ := by
  rw [stieltjesPadeNumeratorMeasure, eval_finsetSum]
  have hsum : ∑ j ∈ Finset.range (P.natDegree + 1),
        (∑ h ∈ Finset.range j, C (P.coeff j * ∫ x, x ^ h ∂μ) * X ^ (j - 1 - h)).eval z =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        ∑ h ∈ Finset.range j, ∫ x, P.coeff j * x ^ h * z ^ (j - 1 - h) ∂μ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [show P.coeff j * (∫ x, x ^ h ∂μ) * z ^ (j - 1 - h) =
        (P.coeff j * z ^ (j - 1 - h)) * ∫ x, x ^ h ∂μ by ring, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hsum]
  have hint_inner : ∀ j ∈ Finset.range (P.natDegree + 1),
      Integrable (fun x : ℝ ↦ ∑ h ∈ Finset.range j, P.coeff j * x ^ h * z ^ (j - 1 - h)) μ := by
    intro j _
    refine integrable_finsetSum _ fun h _ ↦ ?_
    have heq : (fun x : ℝ ↦ P.coeff j * x ^ h * z ^ (j - 1 - h)) =
        fun x ↦ (P.coeff j * z ^ (j - 1 - h)) * x ^ h := by
      ext x; ring
    rw [heq]
    exact (hmom h).const_mul _
  have hinner : ∀ j ∈ Finset.range (P.natDegree + 1),
      (∑ h ∈ Finset.range j, ∫ x, P.coeff j * x ^ h * z ^ (j - 1 - h) ∂μ) =
        ∫ x, ∑ h ∈ Finset.range j, P.coeff j * x ^ h * z ^ (j - 1 - h) ∂μ := by
    intro j _
    rw [integral_finsetSum _ fun h _ ↦ ?_]
    have heq : (fun x : ℝ ↦ P.coeff j * x ^ h * z ^ (j - 1 - h)) =
        fun x ↦ (P.coeff j * z ^ (j - 1 - h)) * x ^ h := by
      ext x; ring
    rw [heq]
    exact (hmom h).const_mul _
  rw [Finset.sum_congr rfl hinner, ← integral_finsetSum _ hint_inner]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂μ, x ≠ z := ae_iff.mpr (by simpa using hz)
  filter_upwards [hae] with x hxz
  have hzx : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
  exact (eq_div_iff hzx).mpr (by rw [mul_comm]; exact poly_eval_sub_eq_mul_sum P z x)

/-- **Integral representation of the Padé numerator polynomial on `[a, b]`**: for a finite Borel
measure `μ` supported on `[a, b]` and any `z ∉ Set.Icc a b`,
`(stieltjesPadeNumeratorMeasure μ P).eval z = ∫ x, (P.eval z - P.eval x) / (z - x) ∂μ`. -/
theorem eval_stieltjesPadeNumeratorMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) (P : ℝ[X]) {z : ℝ} (hz : z ∉ Set.Icc a b) :
    (stieltjesPadeNumeratorMeasure μ P).eval z = ∫ x, (P.eval z - P.eval x) / (z - x) ∂μ :=
  eval_stieltjesPadeNumeratorMeasure_of_integrable_pow
    (integrable_pow_of_measure_compl_Icc_eq_zero hsupp) P
    (measure_mono_null (Set.singleton_subset_iff.mpr hz) hsupp)

private lemma inv_sub_eq_sum_add_rem {z x : ℝ} (hzx : z - x ≠ 0) (hz0 : z ≠ 0) (m : ℕ) :
    (z - x)⁻¹ = (∑ k ∈ Finset.range m, z ^ (-(k + 1 : ℤ)) * x ^ k) +
      z ^ (-(m : ℤ)) * (x ^ m / (z - x)) := by
  induction m with
  | zero =>
    simp [div_eq_mul_inv]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep : z ^ (-(m : ℤ)) * (x ^ m / (z - x)) =
        z ^ (-((m + 1 : ℕ) : ℤ)) * x ^ m + z ^ (-((m + 1 : ℕ) : ℤ)) * (x ^ (m + 1) / (z - x)) := by
      have hz1 : z ^ (-((m + 1 : ℕ) : ℤ)) = (z ^ (m + 1))⁻¹ := by
        rw [zpow_neg, zpow_natCast]
      have hz0' : z ^ (-(m : ℤ)) = (z ^ m)⁻¹ := by
        rw [zpow_neg, zpow_natCast]
      rw [hz1, hz0']
      field_simp [hz0, hzx]
      ring
    rw [ih, add_assoc]
    refine congrArg ((∑ k ∈ Finset.range m, z ^ (-(k + 1 : ℤ)) * x ^ k) + ·) ?_
    simpa [Nat.cast_add, Nat.cast_one] using hstep

private lemma integrable_pow_mul_eval_div_sub {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b z : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) (hz : z ∉ Set.Icc a b)
    (m : ℕ) (P : ℝ[X]) :
    Integrable (fun x : ℝ ↦ x ^ m * P.eval x / (z - x)) μ := by
  refine integrable_of_continuousOn_Icc_of_compl_eq_zero hsupp
    (((measurable_id.pow_const m).mul P.continuous.measurable).div
      (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
  exact ((continuous_pow m).mul P.continuous).continuousOn.div
    (continuous_const.sub continuous_id).continuousOn fun x hx ↦
    sub_ne_zero.mpr fun (heq : z = x) ↦ hz (heq ▸ hx)

/-- **Type II Hermite–Padé remainder identity**: if `μ` is a finite Borel measure supported on
`[a, b]`, `z ∉ Set.Icc a b`, `z ≠ 0`, and `P : ℝ[X]` is orthogonal to `x ^ k` for all `k < m`, then
`stieltjesTransformMeasure μ z * P.eval z - (stieltjesPadeNumeratorMeasure μ P).eval z =
  z ^ (-(m : ℤ)) * ∫ x, x ^ m * P.eval x / (z - x) ∂μ`. -/
theorem stieltjesTransformMeasure_mul_sub_padeNumerator_eq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b z : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) (hz : z ∉ Set.Icc a b) (hz0 : z ≠ 0)
    {m : ℕ} {P : ℝ[X]} (horth : ∀ k < m, ∫ x, x ^ k * P.eval x ∂μ = 0) :
    stieltjesTransformMeasure μ z * P.eval z - (stieltjesPadeNumeratorMeasure μ P).eval z =
      z ^ (-(m : ℤ)) * ∫ x, x ^ m * P.eval x / (z - x) ∂μ := by
  have hint_st : Integrable (fun x : ℝ ↦ (z - x)⁻¹) μ := by
    refine integrable_of_continuousOn_Icc_of_compl_eq_zero hsupp
      (measurable_const.sub measurable_id).inv.aestronglyMeasurable ?_
    exact (continuous_const.sub continuous_id).continuousOn.inv₀ fun x hx ↦
      sub_ne_zero.mpr fun (heq : z = x) ↦ hz (heq ▸ hx)
  have hint_quot : Integrable (fun x : ℝ ↦ (P.eval z - P.eval x) / (z - x)) μ := by
    refine integrable_of_continuousOn_Icc_of_compl_eq_zero hsupp
      (((measurable_const.sub P.continuous.measurable).div
        (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
    exact (continuous_const.sub P.continuous).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn fun x hx ↦
      sub_ne_zero.mpr fun (heq : z = x) ↦ hz (heq ▸ hx)
  have hint_rem : Integrable (fun x : ℝ ↦ x ^ m * P.eval x / (z - x)) μ :=
    integrable_pow_mul_eval_div_sub hsupp hz m P
  have hint_poly (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k * P.eval x) μ := by
    have heq : (fun x : ℝ ↦ x ^ k * P.eval x) = fun x ↦ (X ^ k * P).eval x := by ext x; simp
    rw [heq]
    exact integrable_of_continuousOn_Icc_of_compl_eq_zero hsupp
      (X ^ k * P).continuous.measurable.aestronglyMeasurable
      (X ^ k * P).continuous.continuousOn
  rw [stieltjesTransformMeasure_apply, eval_stieltjesPadeNumeratorMeasure hsupp P hz,
    ← integral_mul_const, ← integral_sub (hint_st.mul_const _) hint_quot]
  have hsub_eq : (fun x : ℝ ↦ (z - x)⁻¹ * P.eval z - (P.eval z - P.eval x) / (z - x)) =
      fun x ↦ P.eval x / (z - x) := by
    ext x
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hsub_eq]
  have hint_sum : Integrable
      (fun x : ℝ ↦ ∑ k ∈ Finset.range m, z ^ (-(k + 1 : ℤ)) * (x ^ k * P.eval x)) μ :=
    integrable_finsetSum _ fun k _ ↦ (hint_poly k).const_mul _
  have hae : ∀ᵐ x ∂μ,
      P.eval x / (z - x) =
        (∑ k ∈ Finset.range m, z ^ (-(k + 1 : ℤ)) * (x ^ k * P.eval x)) +
          z ^ (-(m : ℤ)) * (x ^ m * P.eval x / (z - x)) := by
    filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with x hx
    have hzx : z - x ≠ 0 := sub_ne_zero.mpr fun heq ↦ hz (heq ▸ hx)
    calc
      P.eval x / (z - x)
        = (z - x)⁻¹ * P.eval x := by rw [div_eq_mul_inv, mul_comm]
      _ = ((∑ k ∈ Finset.range m, z ^ (-(k + 1 : ℤ)) * x ^ k) +
            z ^ (-(m : ℤ)) * (x ^ m / (z - x))) * P.eval x := by
          rw [inv_sub_eq_sum_add_rem hzx hz0 m]
      _ = (∑ k ∈ Finset.range m, z ^ (-(k + 1 : ℤ)) * (x ^ k * P.eval x)) +
            z ^ (-(m : ℤ)) * (x ^ m * P.eval x / (z - x)) := by
          rw [add_mul, Finset.sum_mul]
          congr 1
          · exact Finset.sum_congr rfl fun k _ ↦ by ring
          · ring
  rw [integral_congr_ae hae, integral_add hint_sum (hint_rem.const_mul _),
    integral_finsetSum _ fun k _ ↦ (hint_poly k).const_mul _]
  have hzero : ∑ k ∈ Finset.range m, ∫ x, z ^ (-(k + 1 : ℤ)) * (x ^ k * P.eval x) ∂μ = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [integral_const_mul, horth k (Finset.mem_range.mp hk), mul_zero]
  rw [hzero, zero_add, integral_const_mul]

/-- **Type II Hermite–Padé asymptotic order `O(z ^ (-(m : ℤ) - 1))` at `+∞`**: if `μ` is a finite
Borel measure supported on `[a, b]` and `P : ℝ[X]` is orthogonal to `x ^ k` for all `k < m`, then
`stieltjesTransformMeasure μ z * P.eval z - (stieltjesPadeNumeratorMeasure μ P).eval z =O[atTop]
  (fun z ↦ z ^ (-(m : ℤ) - 1))`. -/
theorem stieltjesTransformMeasure_mul_isBigO {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) {m : ℕ} {P : ℝ[X]}
    (horth : ∀ k < m, ∫ x, x ^ k * P.eval x ∂μ = 0) :
    (fun z : ℝ ↦ stieltjesTransformMeasure μ z * P.eval z -
        (stieltjesPadeNumeratorMeasure μ P).eval z) =O[Filter.atTop]
      (fun z : ℝ ↦ z ^ (-(m : ℤ) - 1)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_pow m).continuousOn.mul P.continuous.continuousOn)
  set M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  set R : ℝ := max |a| |b|
  set Z : ℝ := max 1 (2 * R + 1)
  refine IsBigO.of_bound (2 * M₀ * μ.real Set.univ) ?_
  filter_upwards [Filter.eventually_ge_atTop Z] with z hz
  have hz1 : 1 ≤ z := (le_max_left 1 (2 * R + 1)).trans hz
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  have hz2R : 2 * R + 1 ≤ z := (le_max_right 1 (2 * R + 1)).trans hz
  have hRx : ∀ x ∈ Set.Icc a b, x ≤ R := fun x hx ↦
    le_trans hx.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))
  have hz_notMem : z ∉ Set.Icc a b := fun hx ↦ by
    have := hRx z hx
    linarith
  have heq := stieltjesTransformMeasure_mul_sub_padeNumerator_eq hsupp hz_notMem hz_pos.ne' horth
  have hzx_lb : ∀ x ∈ Set.Icc a b, z / 2 ≤ z - x := fun x hx ↦ by
    have := hRx x hx
    linarith
  have hint_rem : Integrable (fun x : ℝ ↦ x ^ m * P.eval x / (z - x)) μ :=
    integrable_pow_mul_eval_div_sub hsupp hz_notMem m P
  have hint_bound : ‖∫ x, x ^ m * P.eval x / (z - x) ∂μ‖ ≤ (2 * M₀ / z) * μ.real Set.univ := by
    have hae_le : ∀ᵐ x ∂μ, ‖x ^ m * P.eval x / (z - x)‖ ≤ 2 * M₀ / z := by
      filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with x hx
      have hzx_pos : 0 < z - x := lt_of_lt_of_le (half_pos hz_pos) (hzx_lb x hx)
      rw [norm_div, Real.norm_of_nonneg hzx_pos.le]
      have hnum : ‖x ^ m * P.eval x‖ ≤ M₀ := (hM x hx).trans (le_max_left M 0)
      calc
        ‖x ^ m * P.eval x‖ / (z - x)
          ≤ M₀ / (z / 2) := div_le_div₀ hM₀_nonneg hnum (half_pos hz_pos) (hzx_lb x hx)
        _ = 2 * M₀ / z := by ring
    calc
      ‖∫ x, x ^ m * P.eval x / (z - x) ∂μ‖
        ≤ ∫ x, ‖x ^ m * P.eval x / (z - x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, (2 * M₀ / z) ∂μ :=
          integral_mono_ae hint_rem.norm (integrable_const _) hae_le
      _ = (2 * M₀ / z) * μ.real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  rw [heq, norm_mul, Real.norm_of_nonneg (zpow_nonneg hz_pos.le _)]
  have hpow_eq : z ^ (-(m : ℤ) - 1) = z ^ (-(m : ℤ)) * z⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hz_pos.ne', zpow_neg_one]
  rw [Real.norm_of_nonneg (zpow_nonneg hz_pos.le _), hpow_eq]
  calc
    z ^ (-(m : ℤ)) * ‖∫ x, x ^ m * P.eval x / (z - x) ∂μ‖
      ≤ z ^ (-(m : ℤ)) * ((2 * M₀ / z) * μ.real Set.univ) :=
        mul_le_mul_of_nonneg_left hint_bound (zpow_nonneg hz_pos.le _)
    _ = (2 * M₀ * μ.real Set.univ) * (z ^ (-(m : ℤ)) * z⁻¹) := by
        rw [div_eq_mul_inv]
        ring

/-- **Type II Hermite–Padé approximation for Jacobi–Piñeiro polynomials**: if `-1 < α j`,
`-1 < β`, and `P` is a Type II multiple orthogonal polynomial for `jacobiPineiroMeasure` at `n`,
then for every `j : Fin r`,
`stieltjesTransformMeasure (jacobiPineiroMeasure (α j) β) z * P.eval z -
  (stieltjesPadeNumeratorMeasure (jacobiPineiroMeasure (α j) β) P).eval z =O[atTop]
  (fun z ↦ z ^ (-(n j : ℤ) - 1))`. -/
theorem jacobiPineiro_hermitePade_isBigO {r : ℕ} {α : Fin r → ℝ} {β : ℝ}
    (hα : ∀ j, -1 < α j) (hβ : -1 < β) {n : Fin r → ℕ} {P : ℝ[X]}
    (hP : IsTypeIIMultipleOrthogonal (fun j ↦ jacobiPineiroMeasure (α j) β) n P) (j : Fin r) :
    (fun z : ℝ ↦ stieltjesTransformMeasure (jacobiPineiroMeasure (α j) β) z * P.eval z -
        (stieltjesPadeNumeratorMeasure (jacobiPineiroMeasure (α j) β) P).eval z)
      =O[Filter.atTop] (fun z : ℝ ↦ z ^ (-(n j : ℤ) - 1)) := by
  have : IsFiniteMeasure (jacobiPineiroMeasure (α j) β) :=
    isFiniteMeasure_jacobiPineiroMeasure (hα j) hβ
  exact stieltjesTransformMeasure_mul_isBigO (jacobiPineiroMeasure_compl_Icc_eq_zero (α j) β)
    fun _ hk ↦ hP.integral_pow_mul_eval_eq_zero hk

end PaperLib.Polynomial

end
