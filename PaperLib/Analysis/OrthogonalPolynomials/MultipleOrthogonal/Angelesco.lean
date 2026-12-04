module

public import Mathlib.FieldTheory.Separable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Topology.Algebra.Polynomial

/-!
# Type II Multiple Orthogonal Polynomials and Angelesco Systems

Develops the theory of Type II multiple (Hermite–Padé) orthogonal polynomials with respect to an
`r`-tuple of Borel measures on `ℝ`, perfect multiple orthogonal systems, and Angelesco systems
supported on closures of pairwise disjoint nonempty open order-connected real intervals.

For an Angelesco system `(μ, I)`, we establish the Sturm–Chebyshev sign-change lower bound on
odd-multiplicity roots in an open order-connected set, deduce Angelesco's theorem (uniqueness,
perfection for all multi-indices `n : Fin r → ℕ`, and localization of `∑ j, n j` simple real zeros
with exact count `n j` in each open interval `I j`), provide a Lebesgue weight-density constructor
with set-integral bridge, prove coefficient and evaluation convergence under moment convergence via
Cramer's rule on the flattened moment matrix, and verify both a two-interval positive Angelesco
system and an overlapping counterexample failing perfection at `![1, 1]`.

## Main definitions

* `PaperLib.Polynomial.IsTypeIIMultipleOrthogonal`: monic Type II multiple orthogonality of a
  polynomial `P : ℝ[X]` of degree `∑ j, n j` against an `r`-tuple of Borel measures `μ`.
* `PaperLib.MeasureTheory.IsPerfectMultipleSystem`: perfection of a measure tuple `μ` (existence
  and uniqueness of a Type II multiple orthogonal polynomial for every multi-index `n`).
* `PaperLib.MeasureTheory.multipleOrthogonalPoly`: canonical Type II multiple orthogonal polynomial
  for `(μ, n)`.
* `PaperLib.MeasureTheory.IsAngelescoSystem`: Angelesco system `(μ, I)` on pairwise disjoint
  nonempty open order-connected intervals `I : Fin r → Set ℝ`.

## Main results

* `PaperLib.Polynomial.IsTypeIIMultipleOrthogonal.integral_eval_mul_eq_zero`,
  `PaperLib.Polynomial.isTypeIIMultipleOrthogonal_zero_iff`: polynomial test orthogonality and
  degree-zero characterization.
* `PaperLib.MeasureTheory.multipleOrthogonalPoly_spec`,
  `PaperLib.MeasureTheory.eq_multipleOrthogonalPoly`: canonical Type II polynomial uniqueness API.
* `PaperLib.Polynomial.le_card_roots_filter_odd_rootMultiplicity`: Sturm–Chebyshev sign-change
  lower bound on odd-multiplicity roots in an open order-connected set.
* `PaperLib.MeasureTheory.IsAngelescoSystem.eq_zero_of_ortho`,
  `PaperLib.MeasureTheory.IsAngelescoSystem.eq_of_isTypeIIMultipleOrthogonal`,
  `PaperLib.MeasureTheory.IsAngelescoSystem.existsUnique_isTypeIIMultipleOrthogonal`,
  `PaperLib.MeasureTheory.IsAngelescoSystem.isPerfectMultipleSystem`,
  `PaperLib.MeasureTheory.IsAngelescoSystem.splits`,
  `PaperLib.MeasureTheory.IsAngelescoSystem.nodup_roots`,
  `PaperLib.MeasureTheory.IsAngelescoSystem.separable`,
  `PaperLib.MeasureTheory.IsAngelescoSystem.card_roots`,
  `PaperLib.MeasureTheory.IsAngelescoSystem.card_roots_toFinset`,
  `PaperLib.MeasureTheory.IsAngelescoSystem.card_roots_filter_mem`,
  `PaperLib.MeasureTheory.IsAngelescoSystem.mem_iUnion_of_mem_roots`,
  `PaperLib.MeasureTheory.IsAngelescoSystem.eval_ne_zero_of_notMem_iUnion`: Angelesco's theorem
  on perfection, uniqueness, splitting, simplicity, and interval zero localization.
* `PaperLib.MeasureTheory.integral_withDensity_restrict_eq_setIntegral`,
  `PaperLib.MeasureTheory.isAngelescoSystem_withDensity`: Lebesgue weight-density constructor and
  set-integral bridge.
* `PaperLib.MeasureTheory.IsAngelescoSystem.tendsto_coeff_multipleOrthogonalPoly`,
  `PaperLib.MeasureTheory.IsAngelescoSystem.tendsto_eval_multipleOrthogonalPoly`: moment-limit
  convergence of coefficients and evaluations.
* `PaperLib.MeasureTheory.isAngelescoSystem_two_Ioo_const_one`,
  `PaperLib.MeasureTheory.not_existsUnique_isTypeIIMultipleOrthogonal_const_Ioo_one_one`,
  `PaperLib.MeasureTheory.not_isPerfectMultipleSystem_const_Ioo`: two-interval Angelesco system
  instantiation and overlapping-support counterexample.

## References

* E. M. Nikishin and V. N. Sorokin, *Rational Approximations and Orthogonality*,
  Translations of Mathematical Monographs **92**, American Mathematical Society, 1991,
  DOI `10.1090/mmono/092`.
* A. I. Aptekarev, *Multiple orthogonal polynomials*,
  J. Comput. Appl. Math. **99** (1998), 423–447, DOI `10.1016/s0377-0427(98)00175-7`.
* W. Van Assche and E. Coussement, *Some classical multiple orthogonal polynomials*,
  J. Comput. Appl. Math. **127** (2001), 317–347, DOI `10.1016/s0377-0427(00)00503-3`.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*,
  Cambridge University Press, 2005, DOI `10.1017/cbo9781107325982`.

## Tags

multiple orthogonal polynomials, Angelesco system, Hermite–Padé approximation, Sturm–Chebyshev,
zero localization
-/

public section

open Finset Filter Function MeasureTheory Set
open scoped Matrix Polynomial Topology

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Type II multiple orthogonal polynomials -/

section TypeII

/-- A polynomial `P : ℝ[X]` is a *Type II multiple orthogonal polynomial* for
`μ : Fin r → Measure ℝ` and `n : Fin r → ℕ` if `P` is monic of degree `∑ j, n j` and satisfies
`∫ x, x ^ k * P.eval x ∂(μ j) = 0` for all `j : Fin r` and `k < n j`. -/
def IsTypeIIMultipleOrthogonal {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) (P : ℝ[X]) : Prop :=
  P.Monic ∧ P.natDegree = ∑ j, n j ∧
    ∀ (j : Fin r) (k : ℕ), k < n j → ∫ x, x ^ k * P.eval x ∂(μ j) = 0

/-- Definitional unfolding of `PaperLib.Polynomial.IsTypeIIMultipleOrthogonal`. -/
theorem isTypeIIMultipleOrthogonal_def {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ)
    (P : ℝ[X]) :
    IsTypeIIMultipleOrthogonal μ n P = (P.Monic ∧ P.natDegree = ∑ j, n j ∧
      ∀ (j : Fin r) (k : ℕ), k < n j → ∫ x, x ^ k * P.eval x ∂(μ j) = 0) := (rfl)

variable {r : ℕ} {μ : Fin r → Measure ℝ} {n : Fin r → ℕ} {P : ℝ[X]}

/-- Logical characterization of `PaperLib.Polynomial.IsTypeIIMultipleOrthogonal`. -/
@[grind =]
theorem isTypeIIMultipleOrthogonal_iff :
    IsTypeIIMultipleOrthogonal μ n P ↔ P.Monic ∧ P.natDegree = ∑ j, n j ∧
      ∀ (j : Fin r) (k : ℕ), k < n j → ∫ x, x ^ k * P.eval x ∂(μ j) = 0 := Iff.rfl

/-- Every Type II multiple orthogonal polynomial is monic. -/
theorem IsTypeIIMultipleOrthogonal.monic (hP : IsTypeIIMultipleOrthogonal μ n P) : P.Monic := hP.1

/-- Every Type II multiple orthogonal polynomial for `n` has natural degree `∑ j, n j`. -/
theorem IsTypeIIMultipleOrthogonal.natDegree (hP : IsTypeIIMultipleOrthogonal μ n P) :
    P.natDegree = ∑ j, n j := hP.2.1

/-- Every Type II multiple orthogonal polynomial is nonzero. -/
theorem IsTypeIIMultipleOrthogonal.ne_zero (hP : IsTypeIIMultipleOrthogonal μ n P) : P ≠ 0 :=
  hP.monic.ne_zero

/-- Monomial orthogonality relation of a Type II multiple orthogonal polynomial. -/
theorem IsTypeIIMultipleOrthogonal.integral_pow_mul_eval_eq_zero
    (hP : IsTypeIIMultipleOrthogonal μ n P) {j : Fin r} {k : ℕ} (hk : k < n j) :
    ∫ x, x ^ k * P.eval x ∂(μ j) = 0 := hP.2.2 j k hk

private lemma integrable_eval_of_integrable_pow {ν : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν) (R : ℝ[X]) :
    Integrable (fun x : ℝ ↦ R.eval x) ν := by
  have heq : (fun x : ℝ ↦ R.eval x) =
      fun x : ℝ ↦ ∑ k ∈ range (R.natDegree + 1), R.coeff k * x ^ k := by
    ext x; exact R.eval_eq_sum_range x
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦ (hmom k).const_mul (R.coeff k)

private lemma integral_eval_mul_eq_zero_of_pow_ortho {ν : Measure ℝ}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν) {R : ℝ[X]} {m : ℕ}
    (horth : ∀ k < m, ∫ x, x ^ k * R.eval x ∂ν = 0) {Q : ℝ[X]} (hQ : Q.natDegree < m) :
    ∫ x, Q.eval x * R.eval x ∂ν = 0 := by
  have heq : (fun x : ℝ ↦ Q.eval x * R.eval x) =
      fun x : ℝ ↦ ∑ k ∈ range (Q.natDegree + 1), Q.coeff k * (x ^ k * R.eval x) := by
    ext x; rw [Q.eval_eq_sum_range x, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [heq, integral_finsetSum]
  · refine sum_eq_zero fun k hk ↦ ?_
    rw [integral_const_mul, horth k (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hk)) hQ),
      mul_zero]
  · intro k _
    have hpowR : (fun x : ℝ ↦ Q.coeff k * (x ^ k * R.eval x)) =
        fun x : ℝ ↦ Q.coeff k * (X ^ k * R).eval x := by ext x; simp
    rw [hpowR]
    exact (integrable_eval_of_integrable_pow hmom (X ^ k * R)).const_mul (Q.coeff k)

/-- When `μ j` has finite moments of all orders, a Type II multiple orthogonal polynomial `P` for
`n` is orthogonal in `L²(μ j)` to every polynomial `Q : ℝ[X]` with `Q.natDegree < n j`. -/
theorem IsTypeIIMultipleOrthogonal.integral_eval_mul_eq_zero
    (hP : IsTypeIIMultipleOrthogonal μ n P) {j : Fin r}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ j)) {Q : ℝ[X]} (hQ : Q.natDegree < n j) :
    ∫ x, Q.eval x * P.eval x ∂(μ j) = 0 :=
  integral_eval_mul_eq_zero_of_pow_ortho hmom (fun _ hk ↦ hP.integral_pow_mul_eval_eq_zero hk) hQ

/-- Commuted polynomial orthogonality `∫ x, P.eval x * Q.eval x ∂(μ j) = 0` for `Q.natDegree < n j`
when `μ j` has finite moments of all orders. -/
theorem IsTypeIIMultipleOrthogonal.integral_mul_eval_eq_zero
    (hP : IsTypeIIMultipleOrthogonal μ n P) {j : Fin r}
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ j)) {Q : ℝ[X]} (hQ : Q.natDegree < n j) :
    ∫ x, P.eval x * Q.eval x ∂(μ j) = 0 := by
  simpa [mul_comm] using hP.integral_eval_mul_eq_zero hmom hQ

/-- If `∑ j, n j = 0`, the only Type II multiple orthogonal polynomial is `1`. -/
theorem IsTypeIIMultipleOrthogonal.eq_one_of_sum_eq_zero
    (hP : IsTypeIIMultipleOrthogonal μ n P) (hn : ∑ j, n j = 0) : P = 1 :=
  hP.monic.natDegree_eq_zero.mp (hP.natDegree.trans hn)

/-- At the zero multi-index `n = 0`, any Type II multiple orthogonal polynomial equals `1`. -/
theorem IsTypeIIMultipleOrthogonal.eq_one_of_eq_zero
    (hP : IsTypeIIMultipleOrthogonal μ n P) (hn : n = 0) : P = 1 := by
  subst hn; exact hP.eq_one_of_sum_eq_zero (by simp)

/-- The constant polynomial `1` is a Type II multiple orthogonal polynomial for `n = 0`. -/
theorem isTypeIIMultipleOrthogonal_one_zero (μ : Fin r → Measure ℝ) :
    IsTypeIIMultipleOrthogonal μ 0 (1 : ℝ[X]) :=
  ⟨monic_one, by simp, fun _ _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩

/-- For `n = 0`, `IsTypeIIMultipleOrthogonal μ 0 P` holds if and only if `P = 1`. -/
@[grind =]
theorem isTypeIIMultipleOrthogonal_zero_iff : IsTypeIIMultipleOrthogonal μ 0 P ↔ P = 1 :=
  ⟨fun hP ↦ hP.eq_one_of_eq_zero rfl, fun hP ↦ hP ▸ isTypeIIMultipleOrthogonal_one_zero μ⟩

end TypeII

/-! ### Sturm–Chebyshev sign-change theorem on open order-connected sets -/

private lemma eval_constant_sign_of_no_roots_on_ordConnected {s : Set ℝ}
    (hs_ne : s.Nonempty) (hs_conn : s.OrdConnected) {R : ℝ[X]} (hR : ∀ x ∈ s, R.eval x ≠ 0) :
    (∀ x ∈ s, 0 < R.eval x) ∨ (∀ x ∈ s, R.eval x < 0) := by
  rcases hs_ne with ⟨x₀, hx₀⟩
  rcases lt_or_gt_of_ne (hR x₀ hx₀) with hneg | hpos
  · right; intro x hx; by_contra hge; push Not at hge
    have hlt : 0 < R.eval x := lt_of_le_of_ne hge (hR x hx).symm
    have hmem : (0 : ℝ) ∈ uIcc (R.eval x₀) (R.eval x) :=
      uIcc_of_le (hneg.trans hlt).le ▸ ⟨hneg.le, hlt.le⟩
    obtain ⟨c, hc, hce⟩ := intermediate_value_uIcc R.continuous.continuousOn hmem
    exact hR c (ordConnected_iff_uIcc_subset.mp hs_conn hx₀ hx hc) hce
  · left; intro x hx; by_contra hle; push Not at hle
    have hlt : R.eval x < 0 := lt_of_le_of_ne hle (hR x hx)
    have hmem : (0 : ℝ) ∈ uIcc (R.eval x) (R.eval x₀) :=
      uIcc_of_le (hlt.trans hpos).le ▸ ⟨hlt.le, hpos.le⟩
    obtain ⟨c, hc, hce⟩ := intermediate_value_uIcc R.continuous.continuousOn hmem
    exact hR c (ordConnected_iff_uIcc_subset.mp hs_conn hx hx₀ hc) hce

private lemma integral_pos_of_nonneg_on_open_support {ν : Measure ℝ} {s : Set ℝ}
    (hsupp : ν (closure s)ᶜ = 0)
    (hpos : ∀ U : Set ℝ, IsOpen U → (U ∩ s).Nonempty → 0 < ν U)
    {f : ℝ → ℝ} (hfcont : Continuous f) (hfint : Integrable f ν)
    (hfnonneg : ∀ x ∈ s, 0 ≤ f x) (hfpos : ∃ c ∈ s, 0 < f c) :
    0 < ∫ x, f x ∂ν := by
  have hcl : closure s ⊆ {x : ℝ | 0 ≤ f x} :=
    closure_minimal hfnonneg (isClosed_le continuous_const hfcont)
  have hae : 0 ≤ᵐ[ν] f := by
    rw [EventuallyLE, ae_iff]
    exact measure_mono_null (t := (closure s)ᶜ) (fun x hx hxcl ↦ hx (hcl hxcl)) hsupp
  rw [integral_pos_iff_support_of_nonneg_ae hae hfint]
  rcases hfpos with ⟨c, hcs, hfc⟩
  exact (hpos (f ⁻¹' Ioi 0) (isOpen_Ioi.preimage hfcont) ⟨c, hfc, hcs⟩).trans_le
    (measure_mono fun _ hx ↦ ne_of_gt hx)

/-- **Sturm–Chebyshev sign-change root bound**: if `ν` is supported on `closure s` for a nonempty
open order-connected set `s ⊆ ℝ`, charges every open set meeting `s`, and integrates all monomials,
then any nonzero polynomial `R : ℝ[X]` orthogonal in `L²(ν)` to `1, x, …, x ^ (m - 1)` has at least
`m` distinct odd-multiplicity real roots strictly inside `s`. -/
theorem le_card_roots_filter_odd_rootMultiplicity {ν : Measure ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_ne : s.Nonempty) (hs_conn : s.OrdConnected)
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν) (hsupp : ν (closure s)ᶜ = 0)
    (hpos : ∀ U : Set ℝ, IsOpen U → (U ∩ s).Nonempty → 0 < ν U) {R : ℝ[X]} (hR : R ≠ 0) {m : ℕ}
    (horth : ∀ k < m, ∫ x, x ^ k * R.eval x ∂ν = 0)
    [DecidablePred fun x ↦ x ∈ s ∧ Odd (R.rootMultiplicity x)] :
    m ≤ (R.roots.toFinset.filter (fun x ↦ x ∈ s ∧ Odd (R.rootMultiplicity x))).card := by
  rename_i hdec
  let _ : DecidablePred (· ∈ s) := Classical.decPred _
  let _ : DecidablePred (fun x ↦ x ∈ s ∧ Odd (R.rootMultiplicity x)) := Classical.decPred _
  rw [@Finset.filter_congr_decidable ℝ R.roots.toFinset
    (fun x ↦ x ∈ s ∧ Odd (R.rootMultiplicity x)) hdec (Classical.decPred _)]
  clear hdec
  set S : Finset ℝ := R.roots.toFinset.filter (fun x ↦ x ∈ s ∧ Odd (R.rootMultiplicity x))
  by_contra hlt; push Not at hlt
  let Q : ℝ[X] := ∏ r ∈ S, (X - C r)
  have hQdeg : Q.natDegree < m := by
    rw [natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r]; simpa using hlt
  have hQR_orth : ∫ x, Q.eval x * R.eval x ∂ν = 0 :=
    integral_eval_mul_eq_zero_of_pow_ortho hmom horth hQdeg
  have hQR_int : Integrable (fun x : ℝ ↦ Q.eval x * R.eval x) ν := by
    have heq : (fun x : ℝ ↦ Q.eval x * R.eval x) = fun x : ℝ ↦ (Q * R).eval x := by ext x; simp
    rw [heq]; exact integrable_eval_of_integrable_pow hmom (Q * R)
  obtain ⟨q, hqp, _, hqroots⟩ := R.exists_prod_multiset_X_sub_C_mul
  have hRfac : R = (∏ r ∈ R.roots.toFinset, (X - C r) ^ R.rootMultiplicity r) * q := by
    rw [← prod_multiset_root_eq_finset_root, hqp]
  have hqne : q ≠ 0 := fun hq0 ↦ hR (by rw [hRfac, hq0, mul_zero])
  set A : Finset ℝ := R.roots.toFinset.filter (· ∈ s)
  set B : Finset ℝ := R.roots.toFinset.filter (· ∉ s)
  have hsplit : R.roots.toFinset = A ∪ B := (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  have hSA : S ⊆ A := fun r hr ↦ by simp only [S, A, mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.1⟩
  let R₀ : ℝ[X] := (∏ r ∈ B, (X - C r) ^ R.rootMultiplicity r) * q
  have hR₀_no_roots : ∀ x ∈ s, R₀.eval x ≠ 0 := by
    intro x hx hR₀x
    rw [eval_mul, eval_prod] at hR₀x
    rcases mul_eq_zero.mp hR₀x with hB0 | hq0
    · obtain ⟨r, hrB, hr0⟩ := Finset.prod_eq_zero_iff.mp hB0
      rw [eval_pow, eval_sub, eval_X, eval_C] at hr0
      have hxr : x = r := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr0)
      subst hxr; exact (mem_filter.mp hrB).2 hx
    · have hmem : x ∈ q.roots := (mem_roots hqne).mpr hq0
      rw [hqroots] at hmem; exact Multiset.notMem_zero x hmem
  have hQReval : ∀ x : ℝ, Q.eval x * R.eval x =
      (∏ r ∈ A, (x - r) ^ (R.rootMultiplicity r + if r ∈ S then 1 else 0)) * R₀.eval x := by
    intro x
    have hRev : R.eval x = (∏ r ∈ A, (x - r) ^ R.rootMultiplicity r) * R₀.eval x := by
      conv_lhs => rw [hRfac, hsplit, Finset.prod_union hdisj, mul_assoc]
      simp only [R₀, eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    have hQev : Q.eval x = ∏ r ∈ A, (x - r) ^ (if r ∈ S then 1 else 0) := by
      rw [← Finset.prod_subset hSA (fun r _ hrS ↦ by simp [hrS])]
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_congr rfl fun r hr ↦ by simp [hr]
    rw [hQev, hRev, ← mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg (· * R₀.eval x) (Finset.prod_congr rfl fun r _ ↦ by rw [← pow_add, add_comm])
  have heven_exp : ∀ r ∈ A, Even (R.rootMultiplicity r + if r ∈ S then 1 else 0) := by
    intro r hr
    by_cases hodd : Odd (R.rootMultiplicity r)
    · have hrS : r ∈ S := by simp only [S, A, mem_filter] at hr ⊢; exact ⟨hr.1, hr.2, hodd⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrS h]; exact hodd.add_odd odd_one
    · have hrS : r ∉ S := fun h ↦ hodd (mem_filter.mp h).2.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrS, add_zero]
      exact Nat.not_odd_iff_even.mp hodd
  have hprod_nonneg : ∀ x : ℝ,
      0 ≤ ∏ r ∈ A, (x - r) ^ (R.rootMultiplicity r + if r ∈ S then 1 else 0) :=
    fun x ↦ Finset.prod_nonneg fun r hr ↦ (heven_exp r hr).pow_nonneg (x - r)
  have hs_inf : s.Infinite := by
    rcases hs_ne with ⟨x₀, hx₀⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs_open x₀ hx₀
    rw [Real.ball_eq_Ioo] at hball
    exact (Set.Ioo_infinite (by linarith)).mono hball
  have hex : ∃ c ∈ s,
      0 < ∏ r ∈ A, (c - r) ^ (R.rootMultiplicity r + if r ∈ S then 1 else 0) := by
    obtain ⟨c, hcs, hcnot⟩ := (hs_inf.sdiff A.finite_toSet).nonempty
    refine ⟨c, hcs, Finset.prod_pos fun r hr ↦ ?_⟩
    have hcr : c - r ≠ 0 := sub_ne_zero.mpr fun h ↦ hcnot (h ▸ hr)
    exact lt_of_le_of_ne ((heven_exp r hr).pow_nonneg (c - r)) (pow_ne_zero _ hcr).symm
  rcases eval_constant_sign_of_no_roots_on_ordConnected hs_ne hs_conn hR₀_no_roots with
    hR₀_pos | hR₀_neg
  · have hpos_int := integral_pos_of_nonneg_on_open_support hsupp hpos
      (f := fun x ↦ Q.eval x * R.eval x) (Q.continuous.mul R.continuous) hQR_int
      (fun x hx ↦ by rw [hQReval x]; exact mul_nonneg (hprod_nonneg x) (hR₀_pos x hx).le)
      (by rcases hex with ⟨c, hc, hcp⟩
          exact ⟨c, hc, by rw [hQReval c]; exact mul_pos hcp (hR₀_pos c hc)⟩)
    linarith
  · have hpos_int := integral_pos_of_nonneg_on_open_support hsupp hpos
      (f := fun x ↦ -(Q.eval x * R.eval x)) (Q.continuous.mul R.continuous).neg hQR_int.neg
      (fun x hx ↦ by
        rw [hQReval x]
        linarith [mul_nonpos_of_nonneg_of_nonpos (hprod_nonneg x) (hR₀_neg x hx).le])
      (by rcases hex with ⟨c, hc, hcp⟩
          exact ⟨c, hc, by rw [hQReval c]; linarith [mul_neg_of_pos_of_neg hcp (hR₀_neg c hc)]⟩)
    rw [integral_neg, hQR_orth, neg_zero] at hpos_int
    exact lt_irrefl 0 hpos_int

end PaperLib.Polynomial

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory
open PaperLib.Polynomial

/-! ### Perfect multiple orthogonal systems and canonical polynomial selection -/

section Perfect

/-- A tuple of Borel measures `μ : Fin r → Measure ℝ` is a *perfect multiple system* if every
multi-index `n : Fin r → ℕ` admits a unique Type II multiple orthogonal polynomial. -/
def IsPerfectMultipleSystem {r : ℕ} (μ : Fin r → Measure ℝ) : Prop :=
  ∀ n : Fin r → ℕ, ∃! P : ℝ[X], IsTypeIIMultipleOrthogonal μ n P

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsPerfectMultipleSystem`. -/
theorem isPerfectMultipleSystem_def {r : ℕ} (μ : Fin r → Measure ℝ) :
    IsPerfectMultipleSystem μ = ∀ n : Fin r → ℕ, ∃! P : ℝ[X], IsTypeIIMultipleOrthogonal μ n P :=
  (rfl)

/-- Logical characterization of `PaperLib.MeasureTheory.IsPerfectMultipleSystem`. -/
@[grind =]
theorem isPerfectMultipleSystem_iff {r : ℕ} {μ : Fin r → Measure ℝ} :
    IsPerfectMultipleSystem μ ↔ ∀ n : Fin r → ℕ, ∃! P : ℝ[X], IsTypeIIMultipleOrthogonal μ n P :=
  Iff.rfl

/-- Canonical Type II multiple orthogonal polynomial for `μ` and `n`, returning the unique monic
Type II multiple orthogonal polynomial when `∃! P, IsTypeIIMultipleOrthogonal μ n P` holds, and
`X ^ (∑ j, n j)` otherwise. -/
noncomputable def multipleOrthogonalPoly {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) :
    ℝ[X] := by
  classical
  exact if h : ∃! P : ℝ[X], IsTypeIIMultipleOrthogonal μ n P then h.choose
    else Polynomial.X ^ (∑ j, n j)

/-- Definitional characterization of `PaperLib.MeasureTheory.multipleOrthogonalPoly`. -/
theorem multipleOrthogonalPoly_def {r : ℕ} (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) :
    multipleOrthogonalPoly μ n = by
      classical
      exact if h : ∃! P : ℝ[X], IsTypeIIMultipleOrthogonal μ n P then h.choose
        else Polynomial.X ^ (∑ j, n j) := (rfl)

variable {r : ℕ} {μ : Fin r → Measure ℝ}

/-- Whenever `μ` admits a unique Type II multiple orthogonal polynomial at `n`,
`multipleOrthogonalPoly μ n` satisfies `IsTypeIIMultipleOrthogonal μ n`. -/
theorem multipleOrthogonalPoly_spec {n : Fin r → ℕ}
    (h : ∃! P : ℝ[X], IsTypeIIMultipleOrthogonal μ n P) :
    IsTypeIIMultipleOrthogonal μ n (multipleOrthogonalPoly μ n) := by
  classical simp only [multipleOrthogonalPoly_def, h, ↓reduceDIte]; exact h.choose_spec.1

/-- Whenever `μ` admits a unique Type II multiple orthogonal polynomial at `n`, any `P` satisfying
`IsTypeIIMultipleOrthogonal μ n P` equals `multipleOrthogonalPoly μ n`. -/
theorem eq_multipleOrthogonalPoly {n : Fin r → ℕ} {P : ℝ[X]}
    (h : ∃! Q : ℝ[X], IsTypeIIMultipleOrthogonal μ n Q)
    (hP : IsTypeIIMultipleOrthogonal μ n P) : P = multipleOrthogonalPoly μ n := by
  classical simp only [multipleOrthogonalPoly_def, h, ↓reduceDIte]; exact h.choose_spec.2 P hP

/-- For a perfect multiple system `μ`, `multipleOrthogonalPoly μ n` satisfies
`IsTypeIIMultipleOrthogonal μ n`. -/
theorem IsPerfectMultipleSystem.multipleOrthogonalPoly_spec (hμ : IsPerfectMultipleSystem μ)
    (n : Fin r → ℕ) : IsTypeIIMultipleOrthogonal μ n (multipleOrthogonalPoly μ n) :=
  PaperLib.MeasureTheory.multipleOrthogonalPoly_spec (hμ n)

/-- For a perfect multiple system `μ`, any Type II multiple orthogonal polynomial for `n` equals
`multipleOrthogonalPoly μ n`. -/
theorem IsPerfectMultipleSystem.eq_multipleOrthogonalPoly (hμ : IsPerfectMultipleSystem μ)
    {n : Fin r → ℕ} {P : ℝ[X]} (hP : IsTypeIIMultipleOrthogonal μ n P) :
    P = multipleOrthogonalPoly μ n := PaperLib.MeasureTheory.eq_multipleOrthogonalPoly (hμ n) hP

@[simp] theorem multipleOrthogonalPoly_monic (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) :
    (multipleOrthogonalPoly μ n).Monic := by
  classical rw [multipleOrthogonalPoly_def]; split_ifs with h
  · exact h.choose_spec.1.monic
  · exact Polynomial.monic_X_pow _

@[simp] theorem natDegree_multipleOrthogonalPoly (μ : Fin r → Measure ℝ) (n : Fin r → ℕ) :
    (multipleOrthogonalPoly μ n).natDegree = ∑ j, n j := by
  classical rw [multipleOrthogonalPoly_def]; split_ifs with h
  · exact h.choose_spec.1.natDegree
  · exact Polynomial.natDegree_X_pow _

@[simp] theorem multipleOrthogonalPoly_zero (μ : Fin r → Measure ℝ) :
    multipleOrthogonalPoly μ 0 = 1 := by
  have hex : ∃! P : ℝ[X], IsTypeIIMultipleOrthogonal μ 0 P :=
    ⟨1, isTypeIIMultipleOrthogonal_one_zero μ, fun _ hP ↦
      isTypeIIMultipleOrthogonal_zero_iff.mp hP⟩
  exact (eq_multipleOrthogonalPoly hex (isTypeIIMultipleOrthogonal_one_zero μ)).symm

end Perfect

/-! ### Angelesco systems and Angelesco's theorem -/

section Angelesco

/-- A pair `(μ, I)` of Borel measures `μ : Fin r → Measure ℝ` and sets `I : Fin r → Set ℝ` is an
*Angelesco system* if each `I j` is open, nonempty, and order-connected, the sets `I j` are
pairwise disjoint, all monomials are `μ j`-integrable, each `μ j` vanishes outside `closure (I j)`,
and each `μ j` charges every open set meeting `I j`. -/
def IsAngelescoSystem {r : ℕ} (μ : Fin r → Measure ℝ) (I : Fin r → Set ℝ) : Prop :=
  (∀ j : Fin r, IsOpen (I j) ∧ (I j).Nonempty ∧ (I j).OrdConnected) ∧
    Pairwise (Disjoint on I) ∧
    (∀ (j : Fin r) (k : ℕ), Integrable (fun x : ℝ ↦ x ^ k) (μ j)) ∧
    (∀ j : Fin r, μ j (closure (I j))ᶜ = 0) ∧
    (∀ (j : Fin r) (U : Set ℝ), IsOpen U → (U ∩ I j).Nonempty → 0 < μ j U)

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsAngelescoSystem`. -/
theorem isAngelescoSystem_def {r : ℕ} (μ : Fin r → Measure ℝ) (I : Fin r → Set ℝ) :
    IsAngelescoSystem μ I = ((∀ j : Fin r, IsOpen (I j) ∧ (I j).Nonempty ∧ (I j).OrdConnected) ∧
      Pairwise (Disjoint on I) ∧ (∀ (j : Fin r) (k : ℕ), Integrable (fun x : ℝ ↦ x ^ k) (μ j)) ∧
      (∀ j : Fin r, μ j (closure (I j))ᶜ = 0) ∧
      (∀ (j : Fin r) (U : Set ℝ), IsOpen U → (U ∩ I j).Nonempty → 0 < μ j U)) := (rfl)

variable {r : ℕ} {μ : Fin r → Measure ℝ} {I : Fin r → Set ℝ}

/-- Logical characterization of `PaperLib.MeasureTheory.IsAngelescoSystem`. -/
@[grind =]
theorem isAngelescoSystem_iff :
    IsAngelescoSystem μ I ↔ (∀ j : Fin r, IsOpen (I j) ∧ (I j).Nonempty ∧ (I j).OrdConnected) ∧
      Pairwise (Disjoint on I) ∧ (∀ (j : Fin r) (k : ℕ), Integrable (fun x : ℝ ↦ x ^ k) (μ j)) ∧
      (∀ j : Fin r, μ j (closure (I j))ᶜ = 0) ∧
      (∀ (j : Fin r) (U : Set ℝ), IsOpen U → (U ∩ I j).Nonempty → 0 < μ j U) := Iff.rfl

/-- Each interval `I j` of an Angelesco system is open. -/
theorem IsAngelescoSystem.isOpen (hA : IsAngelescoSystem μ I) (j : Fin r) : IsOpen (I j) :=
  (hA.1 j).1

/-- Each interval `I j` of an Angelesco system is nonempty. -/
theorem IsAngelescoSystem.nonempty (hA : IsAngelescoSystem μ I) (j : Fin r) : (I j).Nonempty :=
  (hA.1 j).2.1

/-- Each interval `I j` of an Angelesco system is order-connected. -/
theorem IsAngelescoSystem.ordConnected (hA : IsAngelescoSystem μ I) (j : Fin r) :
    (I j).OrdConnected := (hA.1 j).2.2

/-- The open intervals `I` of an Angelesco system are pairwise disjoint. -/
theorem IsAngelescoSystem.pairwise_disjoint (hA : IsAngelescoSystem μ I) :
    Pairwise (Disjoint on I) := hA.2.1

/-- Distinct intervals `I i` and `I j` (`i ≠ j`) of an Angelesco system are disjoint. -/
theorem IsAngelescoSystem.disjoint (hA : IsAngelescoSystem μ I) {i j : Fin r} (hij : i ≠ j) :
    Disjoint (I i) (I j) := hA.pairwise_disjoint hij

/-- Every monomial `x ↦ x ^ k` is `μ j`-integrable in an Angelesco system. -/
theorem IsAngelescoSystem.integrable_pow (hA : IsAngelescoSystem μ I) (j : Fin r) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (μ j) := hA.2.2.1 j k

/-- Each measure `μ j` in an Angelesco system vanishes outside `closure (I j)`. -/
theorem IsAngelescoSystem.measure_compl_closure_eq_zero (hA : IsAngelescoSystem μ I) (j : Fin r) :
    μ j (closure (I j))ᶜ = 0 := hA.2.2.2.1 j

/-- Each measure `μ j` in an Angelesco system charges every open set intersecting `I j`. -/
theorem IsAngelescoSystem.measure_pos (hA : IsAngelescoSystem μ I) (j : Fin r) {U : Set ℝ}
    (hU : IsOpen U) (hUI : (U ∩ I j).Nonempty) : 0 < μ j U := hA.2.2.2.2 j U hU hUI

/-- Every polynomial `R : ℝ[X]` is integrable with respect to each `μ j` in an Angelesco system. -/
theorem IsAngelescoSystem.integrable_eval (hA : IsAngelescoSystem μ I) (j : Fin r) (R : ℝ[X]) :
    Integrable (fun x : ℝ ↦ R.eval x) (μ j) := by
  have heq : (fun x : ℝ ↦ R.eval x) =
      fun x : ℝ ↦ ∑ k ∈ range (R.natDegree + 1), R.coeff k * x ^ k := by
    ext x; exact R.eval_eq_sum_range x
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦ (hA.integrable_pow j k).const_mul (R.coeff k)

private lemma le_card_roots_filter_mem_of_angelesco (hA : IsAngelescoSystem μ I) {R : ℝ[X]}
    (hR : R ≠ 0) (j : Fin r) {m : ℕ} (horth : ∀ k < m, ∫ x, x ^ k * R.eval x ∂(μ j) = 0)
    [DecidablePred (· ∈ I j)] : m ≤ (R.roots.toFinset.filter (· ∈ I j)).card := by
  let _ : DecidablePred (fun x ↦ x ∈ I j ∧ Odd (R.rootMultiplicity x)) := Classical.decPred _
  have hodd := le_card_roots_filter_odd_rootMultiplicity
    (hA.isOpen j) (hA.nonempty j) (hA.ordConnected j) (hA.integrable_pow j)
    (hA.measure_compl_closure_eq_zero j) (fun _ hU hUI ↦ hA.measure_pos j hU hUI) hR horth
  exact hodd.trans (Finset.card_le_card fun x hx ↦ by
    simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩)

private lemma pairwiseDisjoint_roots_filter (hdisj : Pairwise (Disjoint on I)) (R : ℝ[X])
    [∀ j, DecidablePred (· ∈ I j)] :
    (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun j ↦ R.roots.toFinset.filter (· ∈ I j)) := by
  intro i _ j _ hij
  rw [Function.onFun_apply, Finset.disjoint_left]
  exact fun x hxi hxj ↦ Set.disjoint_left.mp (hdisj hij) (mem_filter.mp hxi).2 (mem_filter.mp hxj).2

/-- **Angelesco kernel triviality**: in an Angelesco system `(μ, I)`, any polynomial `R : ℝ[X]`
with `R = 0` or `R.natDegree < ∑ j, n j` satisfying `∫ x, x ^ k * R.eval x ∂(μ j) = 0` for all
`j : Fin r` and `k < n j` must vanish identically. -/
theorem IsAngelescoSystem.eq_zero_of_ortho (hA : IsAngelescoSystem μ I) {n : Fin r → ℕ} {R : ℝ[X]}
    (hdeg : R = 0 ∨ R.natDegree < ∑ j, n j)
    (horth : ∀ (j : Fin r) (k : ℕ), k < n j → ∫ x, x ^ k * R.eval x ∂(μ j) = 0) : R = 0 := by
  rcases hdeg with rfl | hlt
  · rfl
  · by_contra hR
    let _ : ∀ j, DecidablePred (· ∈ I j) := fun _ ↦ Classical.decPred _
    let T (j : Fin r) : Finset ℝ := R.roots.toFinset.filter (· ∈ I j)
    have hcard_ge : ∑ j, n j ≤ ∑ j, (T j).card :=
      Finset.sum_le_sum fun j _ ↦ le_card_roots_filter_mem_of_angelesco hA hR j (horth j)
    have hbiUnion_card : (univ.biUnion T).card = ∑ j, (T j).card :=
      Finset.card_biUnion (pairwiseDisjoint_roots_filter hA.pairwise_disjoint R)
    have hsub : univ.biUnion T ⊆ R.roots.toFinset := fun x hx ↦ by
      rcases mem_biUnion.mp hx with ⟨j, _, hxj⟩; exact (mem_filter.mp hxj).1
    have hle1 : (univ.biUnion T).card ≤ R.roots.toFinset.card := Finset.card_le_card hsub
    have hle2 : R.roots.toFinset.card ≤ R.roots.card := Multiset.toFinset_card_le _
    have hle3 : R.roots.card ≤ R.natDegree := Polynomial.card_roots' R
    omega

/-- **Uniqueness of Type II multiple orthogonal polynomials** for an Angelesco system. -/
theorem IsAngelescoSystem.eq_of_isTypeIIMultipleOrthogonal (hA : IsAngelescoSystem μ I)
    {n : Fin r → ℕ} {P Q : ℝ[X]}
    (hP : IsTypeIIMultipleOrthogonal μ n P) (hQ : IsTypeIIMultipleOrthogonal μ n Q) : P = Q := by
  have hdeg : P - Q = 0 ∨ (P - Q).natDegree < ∑ j, n j := by
    by_cases h0 : P - Q = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hd_eq : P.degree = Q.degree := by
        rw [Polynomial.degree_eq_natDegree hP.ne_zero, Polynomial.degree_eq_natDegree hQ.ne_zero,
          hP.natDegree, hQ.natDegree]
      have hlt : (P - Q).degree < P.degree :=
        Polynomial.degree_sub_lt_left hd_eq hP.ne_zero
          (by rw [hP.monic.leadingCoeff, hQ.monic.leadingCoeff])
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hP.ne_zero,
        hP.natDegree] at hlt
      exact_mod_cast hlt
  have horth : ∀ (j : Fin r) (k : ℕ), k < n j → ∫ x, x ^ k * (P - Q).eval x ∂(μ j) = 0 := by
    intro j k hk
    have hsub_eq : (fun x : ℝ ↦ x ^ k * (P - Q).eval x) =
        fun x : ℝ ↦ (Polynomial.X ^ k * P).eval x - (Polynomial.X ^ k * Q).eval x := by
      ext x; simp [mul_sub]
    rw [hsub_eq, integral_sub (hA.integrable_eval j _) (hA.integrable_eval j _)]
    simpa using sub_eq_zero.mpr
      ((hP.integral_pow_mul_eval_eq_zero hk).trans (hQ.integral_pow_mul_eval_eq_zero hk).symm)
  exact sub_eq_zero.mp (hA.eq_zero_of_ortho hdeg horth)

private noncomputable def momentMap (hA : IsAngelescoSystem μ I) (n : Fin r → ℕ) :
    Polynomial.degreeLT ℝ (∑ j, n j) →ₗ[ℝ] ((j : Fin r) → Fin (n j) → ℝ) where
  toFun R j k := ∫ x, x ^ (k : ℕ) * R.1.eval x ∂(μ j)
  map_add' R S := by
    ext j k
    have hint (T : ℝ[X]) : Integrable (fun x : ℝ ↦ x ^ (k : ℕ) * T.eval x) (μ j) := by
      have heq : (fun x : ℝ ↦ x ^ (k : ℕ) * T.eval x) =
          fun x : ℝ ↦ (Polynomial.X ^ (k : ℕ) * T).eval x := by ext x; simp
      rw [heq]; exact hA.integrable_eval j _
    have hadd : (fun x : ℝ ↦ x ^ (k : ℕ) * (R.1 + S.1).eval x) =
        fun x : ℝ ↦ x ^ (k : ℕ) * R.1.eval x + x ^ (k : ℕ) * S.1.eval x := by ext x; simp [mul_add]
    change ∫ x, x ^ (k : ℕ) * (R.1 + S.1).eval x ∂(μ j) = _
    rw [hadd, integral_add (hint R.1) (hint S.1)]; rfl
  map_smul' c R := by
    ext j k
    have hsmul : (fun x : ℝ ↦ x ^ (k : ℕ) * (c • R.1).eval x) =
        fun x : ℝ ↦ c * (x ^ (k : ℕ) * R.1.eval x) := by ext x; simp [mul_left_comm]
    change ∫ x, x ^ (k : ℕ) * (c • R.1).eval x ∂(μ j) = c * _
    rw [hsmul, integral_const_mul]

private lemma injective_momentMap_of_angelesco (hA : IsAngelescoSystem μ I) (n : Fin r → ℕ) :
    Function.Injective (momentMap hA n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro R hR
  rw [LinearMap.mem_ker] at hR
  have hdeg : R.1 = 0 ∨ R.1.natDegree < ∑ j, n j := by
    by_cases h0 : R.1 = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hd : R.1.degree < ↑(∑ j, n j) := Polynomial.mem_degreeLT.mp R.2
      rw [Polynomial.degree_eq_natDegree h0] at hd; exact_mod_cast hd
  ext1
  exact hA.eq_zero_of_ortho hdeg fun j k hk ↦ congr_fun (congr_fun hR j) ⟨k, hk⟩

/-- **Angelesco existence and uniqueness**: for an Angelesco system `(μ, I)` and any multi-index
`n : Fin r → ℕ`, there exists a unique Type II multiple orthogonal polynomial. -/
theorem IsAngelescoSystem.existsUnique_isTypeIIMultipleOrthogonal (hA : IsAngelescoSystem μ I)
    (n : Fin r → ℕ) : ∃! P : ℝ[X], IsTypeIIMultipleOrthogonal μ n P := by
  set N : ℕ := ∑ j, n j
  have hinj := injective_momentMap_of_angelesco hA n
  have hfr : Module.finrank ℝ (Polynomial.degreeLT ℝ N) =
      Module.finrank ℝ ((j : Fin r) → Fin (n j) → ℝ) := by
    have h1 : Module.finrank ℝ (Polynomial.degreeLT ℝ N) = N := by
      rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ N), Module.finrank_fin_fun]
    have h2 : Module.finrank ℝ ((j : Fin r) → Fin (n j) → ℝ) = N := by
      rw [Module.finrank_pi_fintype]; simp [N]
    exact h1.trans h2.symm
  obtain ⟨R, hR⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj
    (fun j k ↦ -∫ x, x ^ ((k : ℕ) + N) ∂(μ j))
  let P : ℝ[X] := Polynomial.X ^ N + R.1
  have hRdeg : R.1.degree < ↑N := Polynomial.mem_degreeLT.mp R.2
  have hPdeg : P.natDegree = N := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt]
    · exact Polynomial.natDegree_X_pow N
    · simpa using hRdeg
  have hPorth : ∀ (j : Fin r) (k : ℕ), k < n j → ∫ x, x ^ k * P.eval x ∂(μ j) = 0 := by
    intro j k hk
    have heq : (fun x : ℝ ↦ x ^ k * P.eval x) =
        fun x : ℝ ↦ x ^ (k + N) + (Polynomial.X ^ k * R.1).eval x := by
      ext x; simp [P, mul_add, pow_add]
    rw [heq, integral_add (hA.integrable_pow j (k + N)) (hA.integrable_eval j _)]
    have hRk : ∫ x, (Polynomial.X ^ k * R.1).eval x ∂(μ j) = -∫ x, x ^ (k + N) ∂(μ j) := by
      simpa [momentMap] using congr_fun (congr_fun hR j) ⟨k, hk⟩
    rw [hRk]; ring
  have hP : IsTypeIIMultipleOrthogonal μ n P := ⟨Polynomial.monic_X_pow_add hRdeg, hPdeg, hPorth⟩
  exact ⟨P, hP, fun Q hQ ↦ hA.eq_of_isTypeIIMultipleOrthogonal hQ hP⟩

/-- **Angelesco perfection theorem**: every Angelesco system `(μ, I)` is a perfect multiple
system. -/
theorem IsAngelescoSystem.isPerfectMultipleSystem (hA : IsAngelescoSystem μ I) :
    IsPerfectMultipleSystem μ := fun n ↦ hA.existsUnique_isTypeIIMultipleOrthogonal n

/-- For an Angelesco system `(μ, I)`, `multipleOrthogonalPoly μ n` satisfies
`IsTypeIIMultipleOrthogonal μ n` for every multi-index `n`. -/
theorem IsAngelescoSystem.multipleOrthogonalPoly_isTypeIIMultipleOrthogonal
    (hA : IsAngelescoSystem μ I) (n : Fin r → ℕ) :
    IsTypeIIMultipleOrthogonal μ n (multipleOrthogonalPoly μ n) :=
  hA.isPerfectMultipleSystem.multipleOrthogonalPoly_spec n

/-- For an Angelesco system `(μ, I)`, any `P` satisfying `IsTypeIIMultipleOrthogonal μ n P` equals
`multipleOrthogonalPoly μ n`. -/
theorem IsAngelescoSystem.eq_multipleOrthogonalPoly (hA : IsAngelescoSystem μ I)
    {n : Fin r → ℕ} {P : ℝ[X]} (hP : IsTypeIIMultipleOrthogonal μ n P) :
    P = multipleOrthogonalPoly μ n := hA.isPerfectMultipleSystem.eq_multipleOrthogonalPoly hP

section Zeros

variable {n : Fin r → ℕ} {P : ℝ[X]}

private lemma roots_biUnion_and_cards_of_angelesco (hA : IsAngelescoSystem μ I)
    (hP : IsTypeIIMultipleOrthogonal μ n P) [∀ j, DecidablePred (· ∈ I j)] :
    P.roots.card = ∑ j, n j ∧ P.roots.toFinset.card = ∑ j, n j ∧
      (∀ j : Fin r, (P.roots.toFinset.filter (· ∈ I j)).card = n j) ∧
      univ.biUnion (fun j ↦ P.roots.toFinset.filter (· ∈ I j)) = P.roots.toFinset := by
  let T (j : Fin r) : Finset ℝ := P.roots.toFinset.filter (· ∈ I j)
  have hge_each : ∀ j : Fin r, n j ≤ (T j).card := fun j ↦
    le_card_roots_filter_mem_of_angelesco hA hP.ne_zero j fun _ hk ↦
      hP.integral_pow_mul_eval_eq_zero hk
  have hge : ∑ j, n j ≤ ∑ j, (T j).card := Finset.sum_le_sum fun j _ ↦ hge_each j
  have hbi : (univ.biUnion T).card = ∑ j, (T j).card :=
    Finset.card_biUnion (pairwiseDisjoint_roots_filter hA.pairwise_disjoint P)
  have hsub : univ.biUnion T ⊆ P.roots.toFinset := fun x hx ↦ by
    rcases mem_biUnion.mp hx with ⟨j, _, hxj⟩; exact (mem_filter.mp hxj).1
  have hle1 : (univ.biUnion T).card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hle3 : P.roots.card ≤ ∑ j, n j := by simpa [hP.natDegree] using Polynomial.card_roots' P
  have hrc : P.roots.card = ∑ j, n j := by omega
  have htfc : P.roots.toFinset.card = ∑ j, n j := by omega
  have hsum_eq : ∑ j, n j = ∑ j, (T j).card := by omega
  have heach : ∀ j : Fin r, (T j).card = n j := fun j ↦
    ((Finset.sum_eq_sum_iff_of_le fun i _ ↦ hge_each i).mp hsum_eq j (mem_univ j)).symm
  exact ⟨hrc, htfc, heach, Finset.eq_of_subset_of_card_le hsub (by rw [hbi, htfc, hsum_eq])⟩

/-- **Angelesco zero count (with multiplicity)**: `P.roots.card = ∑ j, n j`. -/
theorem IsAngelescoSystem.card_roots (hA : IsAngelescoSystem μ I)
    (hP : IsTypeIIMultipleOrthogonal μ n P) : P.roots.card = ∑ j, n j := by
  let _ : ∀ j, DecidablePred (· ∈ I j) := fun _ ↦ Classical.decPred _
  exact (roots_biUnion_and_cards_of_angelesco hA hP).1

/-- **Angelesco distinct zero count**: `P.roots.toFinset.card = ∑ j, n j`. -/
theorem IsAngelescoSystem.card_roots_toFinset (hA : IsAngelescoSystem μ I)
    (hP : IsTypeIIMultipleOrthogonal μ n P) : P.roots.toFinset.card = ∑ j, n j := by
  let _ : ∀ j, DecidablePred (· ∈ I j) := fun _ ↦ Classical.decPred _
  exact (roots_biUnion_and_cards_of_angelesco hA hP).2.1

/-- **Angelesco splitting**: every Type II multiple orthogonal polynomial for an Angelesco system
splits into linear factors over `ℝ`. -/
theorem IsAngelescoSystem.splits (hA : IsAngelescoSystem μ I)
    (hP : IsTypeIIMultipleOrthogonal μ n P) : P.Splits := by
  rw [Polynomial.splits_iff_card_roots, hA.card_roots hP, hP.natDegree]

/-- **Angelesco simplicity of roots**: every Type II multiple orthogonal polynomial for an
Angelesco system has nodup real roots. -/
theorem IsAngelescoSystem.nodup_roots (hA : IsAngelescoSystem μ I)
    (hP : IsTypeIIMultipleOrthogonal μ n P) : P.roots.Nodup := by
  rw [← Multiset.toFinset_card_eq_card_iff_nodup, hA.card_roots_toFinset hP, hA.card_roots hP]

/-- **Angelesco separability**: every Type II multiple orthogonal polynomial for an Angelesco
system is separable over `ℝ`. -/
theorem IsAngelescoSystem.separable (hA : IsAngelescoSystem μ I)
    (hP : IsTypeIIMultipleOrthogonal μ n P) : P.Separable :=
  (Polynomial.nodup_roots_iff_of_splits hP.ne_zero (hA.splits hP)).mp (hA.nodup_roots hP)

/-- **Angelesco interval zero count**: each open interval `I j` contains `n j` roots of `P`. -/
theorem IsAngelescoSystem.card_roots_filter_mem (hA : IsAngelescoSystem μ I)
    (hP : IsTypeIIMultipleOrthogonal μ n P) (j : Fin r) [DecidablePred (· ∈ I j)] :
    (P.roots.toFinset.filter (· ∈ I j)).card = n j := by
  let _ : ∀ i, DecidablePred (· ∈ I i) := fun _ ↦ Classical.decPred _
  rw [@Finset.filter_congr_decidable ℝ P.roots.toFinset (· ∈ I j) _ (Classical.decPred _)]
  exact (roots_biUnion_and_cards_of_angelesco hA hP).2.2.1 j

/-- **Angelesco root localization**: every root of `P` lies in `⋃ j, I j`. -/
theorem IsAngelescoSystem.mem_iUnion_of_mem_roots (hA : IsAngelescoSystem μ I)
    (hP : IsTypeIIMultipleOrthogonal μ n P) {x : ℝ} (hx : x ∈ P.roots) : x ∈ ⋃ j, I j := by
  let _ : ∀ j, DecidablePred (· ∈ I j) := fun _ ↦ Classical.decPred _
  have hxbi : x ∈ univ.biUnion (fun j ↦ P.roots.toFinset.filter (· ∈ I j)) := by
    rw [(roots_biUnion_and_cards_of_angelesco hA hP).2.2.2]; exact Multiset.mem_toFinset.mpr hx
  rcases mem_biUnion.mp hxbi with ⟨j, _, hxj⟩
  exact Set.mem_iUnion.mpr ⟨j, (mem_filter.mp hxj).2⟩

/-- Any Type II multiple orthogonal polynomial `P` for `(μ, I)` is nonzero outside `⋃ j, I j`. -/
theorem IsAngelescoSystem.eval_ne_zero_of_notMem_iUnion (hA : IsAngelescoSystem μ I)
    (hP : IsTypeIIMultipleOrthogonal μ n P) {x : ℝ} (hx : x ∉ ⋃ j, I j) : P.eval x ≠ 0 :=
  fun hev ↦ hx (hA.mem_iUnion_of_mem_roots hP ((Polynomial.mem_roots hP.ne_zero).mpr hev))

end Zeros

end Angelesco

/-! ### Lebesgue weight-density constructor and integral bridge -/

/-- Bochner integral bridge for Lebesgue measures with a continuous nonnegative weight density on a
measurable set `s ⊆ ℝ`. -/
theorem integral_withDensity_restrict_eq_setIntegral {s : Set ℝ} (hs : MeasurableSet s)
    {w : ℝ → ℝ} (hw_cont : ContinuousOn w s) (hw_nonneg : ∀ x ∈ s, 0 ≤ w x) (f : ℝ → ℝ) :
    ∫ x, f x ∂((volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (w x))) =
      ∫ x in s, f x * w x := by
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (w x)) (volume.restrict s) :=
    (hw_cont.aemeasurable hs).ennreal_ofReal
  have htop : ∀ᵐ x ∂volume.restrict s, ENNReal.ofReal (w x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas htop]
  refine setIntegral_congr_fun hs fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (hw_nonneg x hx), smul_eq_mul, mul_comm]

/-- **Lebesgue weight-density constructor for Angelesco systems**: if `I : Fin r → Set ℝ` consists
of pairwise disjoint nonempty open order-connected sets and `w : Fin r → ℝ → ℝ` is continuous and
strictly positive on each `I j` with integrable polynomial moments `x ^ k * w j x` on `I j`, then
`μ j = (volume.restrict (I j)).withDensity (fun x ↦ ENNReal.ofReal (w j x))` forms an Angelesco
system `(μ, I)`. -/
theorem isAngelescoSystem_withDensity {r : ℕ} {μ : Fin r → Measure ℝ} {I : Fin r → Set ℝ}
    {w : Fin r → ℝ → ℝ} (hI_open : ∀ j : Fin r, IsOpen (I j))
    (hI_ne : ∀ j : Fin r, (I j).Nonempty) (hI_conn : ∀ j : Fin r, (I j).OrdConnected)
    (hI_disj : Pairwise (Disjoint on I)) (hw_cont : ∀ j : Fin r, ContinuousOn (w j) (I j))
    (hw_pos : ∀ (j : Fin r) (x : ℝ), x ∈ I j → 0 < w j x)
    (hw_int : ∀ (j : Fin r) (k : ℕ), IntegrableOn (fun x ↦ x ^ k * w j x) (I j) volume)
    (hμ : ∀ j : Fin r,
      μ j = (volume.restrict (I j)).withDensity (fun x ↦ ENNReal.ofReal (w j x))) :
    IsAngelescoSystem μ I := by
  refine ⟨fun j ↦ ⟨hI_open j, hI_ne j, hI_conn j⟩, hI_disj, ?_, ?_, ?_⟩
  · intro j k; rw [hμ j]
    have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (w j x)) (volume.restrict (I j)) :=
      ((hw_cont j).aemeasurable (hI_open j).measurableSet).ennreal_ofReal
    have htop : ∀ᵐ x ∂volume.restrict (I j), ENNReal.ofReal (w j x) < ⊤ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff_integrable_smul₀' hmeas htop]
    refine (hw_int j k).congr_fun (fun x hx ↦ ?_) (hI_open j).measurableSet
    rw [ENNReal.toReal_ofReal (hw_pos j x hx).le, smul_eq_mul, mul_comm]
  · intro j; rw [hμ j]; apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply isClosed_closure.isOpen_compl.measurableSet,
      Set.disjoint_iff_inter_eq_empty.mp (disjoint_compl_left.mono_right subset_closure),
      measure_empty]
  · intro j U hU ⟨c, hcU, hcI⟩; rw [hμ j]
    let δ : ℝ := w j c / 2
    have hδ : 0 < δ := half_pos (hw_pos j c hcI)
    let W : Set ℝ := U ∩ (I j ∩ w j ⁻¹' Ioi δ)
    have hW_open : IsOpen W := hU.inter ((hw_cont j).isOpen_inter_preimage (hI_open j) isOpen_Ioi)
    have hW_ne : W.Nonempty := ⟨c, hcU, hcI, half_lt_self (hw_pos j c hcI)⟩
    have hW_sub_I : W ⊆ I j := fun _ hx ↦ hx.2.1
    have hpos_W : 0 < ((volume.restrict (I j)).withDensity (fun x ↦ ENNReal.ofReal (w j x))) W := by
      rw [withDensity_apply _ hW_open.measurableSet, Measure.restrict_restrict_of_subset hW_sub_I]
      have hle : ∫⁻ _ in W, ENNReal.ofReal δ ∂volume ≤
          ∫⁻ x in W, ENNReal.ofReal (w j x) ∂volume :=
        setLIntegral_mono' hW_open.measurableSet fun x hx ↦ ENNReal.ofReal_le_ofReal hx.2.2.le
      rw [setLIntegral_const] at hle
      exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne'
        (hW_open.measure_pos volume hW_ne).ne').trans_le hle
    exact hpos_W.trans_le (measure_mono inter_subset_left)

/-! ### Moment-limit convergence of Type II multiple orthogonal polynomials -/

section MomentLimit

private lemma tendsto_det_of_tendsto_entries {N : ℕ} {ι : Type*} {l : Filter ι}
    {A : ι → Matrix (Fin N) (Fin N) ℝ} {A₀ : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i m : Fin N, Tendsto (fun t ↦ A t i m) l (𝓝 (A₀ i m))) :
    Tendsto (fun t ↦ (A t).det) l (𝓝 A₀.det) := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact tendsto_finsetSum _ fun σ _ ↦ (tendsto_finsetProd _ fun i _ ↦ hA (σ i) i).const_mul _

private lemma cramer_mulVec_eq_det_smul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ) :
    A.cramer (A *ᵥ c) = A.det • c := by
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma det_flattenedMomentMatrix_ne_zero {r N : ℕ} {μ : Fin r → Measure ℝ}
    {I : Fin r → Set ℝ} (hA : IsAngelescoSystem μ I) {n : Fin r → ℕ} (hN : N = ∑ j, n j)
    (e : ((j : Fin r) × Fin (n j)) ≃ Fin N) :
    (Matrix.of fun i q : Fin N ↦
      ∫ x, x ^ (((e.symm i).2 : ℕ) + (q : ℕ)) ∂(μ (e.symm i).1)).det ≠ 0 := by
  subst hN
  let A₀ : Matrix (Fin (∑ j, n j)) (Fin (∑ j, n j)) ℝ :=
    Matrix.of fun i q ↦ ∫ x, x ^ (((e.symm i).2 : ℕ) + (q : ℕ)) ∂(μ (e.symm i).1)
  have hA₀_mulVec : ∀ (c : Fin (∑ j, n j) → ℝ) (i : Fin (∑ j, n j)),
      (A₀ *ᵥ c) i = ∫ x, x ^ ((e.symm i).2 : ℕ) *
        ((Polynomial.degreeLTEquiv ℝ (∑ j, n j)).symm c).1.eval x ∂(μ (e.symm i).1) := by
    intro c i
    set R := (Polynomial.degreeLTEquiv ℝ (∑ j, n j)).symm c
    have hev : ∀ x : ℝ, x ^ ((e.symm i).2 : ℕ) * R.1.eval x =
        ∑ q : Fin (∑ j, n j), c q * x ^ (((e.symm i).2 : ℕ) + (q : ℕ)) := fun x ↦ by
      rw [Polynomial.eval_eq_sum_degreeLTEquiv R.2 x, LinearEquiv.apply_symm_apply, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
    simp_rw [hev]
    rw [integral_finsetSum _ fun q _ ↦ (hA.integrable_pow _ _).const_mul (c q)]
    change ∑ q : Fin (∑ j, n j),
      (∫ x, x ^ (((e.symm i).2 : ℕ) + (q : ℕ)) ∂(μ (e.symm i).1)) * c q = _
    exact sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, mul_comm]
  have hinj : Function.Injective A₀.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc; rw [LinearMap.mem_ker] at hc
    have hR : (Polynomial.degreeLTEquiv ℝ (∑ j, n j)).symm c = 0 := by
      apply injective_momentMap_of_angelesco hA n; ext j k
      rw [map_zero, Pi.zero_apply, Pi.zero_apply]
      have hi := congr_fun hc (e ⟨j, k⟩)
      rwa [Matrix.mulVecLin_apply, hA₀_mulVec, Equiv.symm_apply_apply] at hi
    simpa using congrArg (Polynomial.degreeLTEquiv ℝ (∑ j, n j)) hR
  choose col hcol using fun q ↦
    (LinearMap.injective_iff_surjective.mp hinj) (Pi.single q (1 : ℝ))
  refine Matrix.det_ne_zero_of_right_inverse (B := Matrix.of fun i q ↦ col q i) ?_
  ext i q
  have hcol' : (A₀ *ᵥ col q) i = (Pi.single q 1 : Fin (∑ j, n j) → ℝ) i := by
    simpa only [Matrix.mulVecLin_apply] using congr_fun (hcol q) i
  exact hcol'.trans (by rw [Matrix.one_apply, Pi.single_apply, eq_comm])

private lemma coeff_eq_cramer_div_det_of_moment_ortho {r N : ℕ} {n : Fin r → ℕ}
    (e : ((j : Fin r) × Fin (n j)) ≃ Fin N) {Q : ℝ[X]} (hmon : Q.Monic) (hnd : Q.natDegree = N)
    {L : Fin r → ℕ → ℝ}
    (horth : ∀ (j : Fin r) (k : ℕ), k < n j → ∑ m ∈ range (N + 1), Q.coeff m * L j (k + m) = 0)
    (hdet : (Matrix.of fun i q : Fin N ↦ L (e.symm i).1 (((e.symm i).2 : ℕ) + (q : ℕ))).det ≠ 0)
    (m : Fin N) :
    Q.coeff m =
      (Matrix.of fun i q : Fin N ↦ L (e.symm i).1 (((e.symm i).2 : ℕ) + (q : ℕ))).cramer
        (fun i ↦ -L (e.symm i).1 (((e.symm i).2 : ℕ) + N)) m /
      (Matrix.of fun i q : Fin N ↦ L (e.symm i).1 (((e.symm i).2 : ℕ) + (q : ℕ))).det := by
  let A : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i q ↦ L (e.symm i).1 (((e.symm i).2 : ℕ) + (q : ℕ))
  let b : Fin N → ℝ := fun i ↦ -L (e.symm i).1 (((e.symm i).2 : ℕ) + N)
  let c : Fin N → ℝ := fun q ↦ Q.coeff q
  have hcN : Q.coeff N = 1 := by rw [← hnd]; exact hmon.coeff_natDegree
  have hc_eq : A *ᵥ c = b := by
    ext i
    have heq := horth (e.symm i).1 (e.symm i).2 (e.symm i).2.isLt
    rw [sum_range_succ, hcN, one_mul, ← Fin.sum_univ_eq_sum_range
      (fun q ↦ Q.coeff q * L (e.symm i).1 (((e.symm i).2 : ℕ) + q)) N] at heq
    have hsum : (A *ᵥ c) i = ∑ q : Fin N, Q.coeff q * L (e.symm i).1 (((e.symm i).2 : ℕ) + q) := by
      simp [A, c, Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum]; simp only [b]; linarith
  have hcr := congr_fun (cramer_mulVec_eq_det_smul A c) m
  rw [hc_eq, Pi.smul_apply, smul_eq_mul] at hcr
  exact (eq_div_iff hdet).mpr (by linarith)

/-- **Moment-limit convergence of Type II multiple orthogonal polynomial coefficients**: suppose
`(μ, I)` is an Angelesco system, `n : Fin r → ℕ`, `N := ∑ j, n j`, `P : ι → ℝ[X]` is eventually
monic of degree `N` satisfying the moment orthogonality equations against approximate moments
`M t j (k + m)`, and `M t j s → ∫ x, x ^ s ∂(μ j)` along `l` for all `j : Fin r` and
`s < N + n j`. Then `(P t).coeff m → (multipleOrthogonalPoly μ n).coeff m` along `l`. -/
theorem IsAngelescoSystem.tendsto_coeff_multipleOrthogonalPoly {r : ℕ}
    {μ : Fin r → Measure ℝ} {I : Fin r → Set ℝ} (hA : IsAngelescoSystem μ I)
    (n : Fin r → ℕ) {ι : Type*} {l : Filter ι} {P : ι → ℝ[X]} {M : ι → Fin r → ℕ → ℝ}
    (hP_deg : ∀ᶠ t in l, (P t).Monic ∧ (P t).natDegree = ∑ j, n j)
    (hP_orth : ∀ᶠ t in l, ∀ (j : Fin r) (k : ℕ), k < n j →
      ∑ m ∈ range ((∑ j, n j) + 1), (P t).coeff m * M t j (k + m) = 0)
    (hM : ∀ (j : Fin r) (s : ℕ), s < (∑ j, n j) + n j →
      Tendsto (fun t ↦ M t j s) l (𝓝 (∫ x, x ^ s ∂(μ j)))) (m : ℕ) :
    Tendsto (fun t ↦ (P t).coeff m) l (𝓝 ((multipleOrthogonalPoly μ n).coeff m)) := by
  classical
  set N : ℕ := ∑ j, n j
  have hP_lim := hA.multipleOrthogonalPoly_isTypeIIMultipleOrthogonal n
  rcases lt_trichotomy m N with hm_lt | hmeq | hm_gt
  · let e : ((j : Fin r) × Fin (n j)) ≃ Fin N := Fintype.equivFinOfCardEq (by simp [N])
    let L₀ (j : Fin r) (s : ℕ) : ℝ := ∫ x, x ^ s ∂(μ j)
    let Aₜ (t : ι) : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i q ↦ M t (e.symm i).1 (((e.symm i).2 : ℕ) + (q : ℕ))
    let bₜ (t : ι) : Fin N → ℝ := fun i ↦ -M t (e.symm i).1 (((e.symm i).2 : ℕ) + N)
    let A₀ : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i q ↦ L₀ (e.symm i).1 (((e.symm i).2 : ℕ) + (q : ℕ))
    let b₀ : Fin N → ℝ := fun i ↦ -L₀ (e.symm i).1 (((e.symm i).2 : ℕ) + N)
    have hdet_A₀ : A₀.det ≠ 0 := det_flattenedMomentMatrix_ne_zero hA rfl e
    have horth_L₀ : ∀ (j : Fin r) (k : ℕ), k < n j →
        ∑ q ∈ range (N + 1), (multipleOrthogonalPoly μ n).coeff q * L₀ j (k + q) = 0 := by
      intro j k hk
      have hev : (fun x : ℝ ↦ x ^ k * (multipleOrthogonalPoly μ n).eval x) =
          fun x : ℝ ↦ ∑ q ∈ range (N + 1), (multipleOrthogonalPoly μ n).coeff q * x ^ (k + q) := by
        ext x
        rw [(multipleOrthogonalPoly μ n).eval_eq_sum_range' (n := N + 1) (by simp; omega) x,
          mul_sum]
        exact sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
      have h0 := hP_lim.integral_pow_mul_eval_eq_zero hk
      rw [hev, integral_finsetSum _ fun q _ ↦ (hA.integrable_pow j _).const_mul _] at h0
      simpa [L₀, integral_const_mul] using h0
    let mFin : Fin N := ⟨m, hm_lt⟩
    have hc₀ := coeff_eq_cramer_div_det_of_moment_ortho e hP_lim.monic hP_lim.natDegree
      horth_L₀ hdet_A₀ mFin
    have hA_lim : ∀ i q : Fin N, Tendsto (fun t ↦ Aₜ t i q) l (𝓝 (A₀ i q)) := fun i q ↦
      hM (e.symm i).1 (((e.symm i).2 : ℕ) + (q : ℕ)) (by have := (e.symm i).2.isLt; omega)
    have hb_lim : ∀ i : Fin N, Tendsto (fun t ↦ bₜ t i) l (𝓝 (b₀ i)) := fun i ↦
      (hM (e.symm i).1 (((e.symm i).2 : ℕ) + N) (by have := (e.symm i).2.isLt; omega)).neg
    have hdet_lim : Tendsto (fun t ↦ (Aₜ t).det) l (𝓝 A₀.det) :=
      tendsto_det_of_tendsto_entries hA_lim
    have hcr_lim : Tendsto (fun t ↦ (Aₜ t).cramer (bₜ t) mFin) l (𝓝 (A₀.cramer b₀ mFin)) := by
      simp_rw [Matrix.cramer_apply]
      refine tendsto_det_of_tendsto_entries fun i q ↦ ?_
      by_cases hqm : q = mFin
      · subst hqm; simpa using hb_lim i
      · simpa [hqm] using hA_lim i q
    have hquot := hcr_lim.div hdet_lim hdet_A₀
    rw [← hc₀] at hquot
    refine hquot.congr' ?_
    filter_upwards [hP_deg, hP_orth, hdet_lim.eventually_ne hdet_A₀] with
      t ⟨hmon, hnd⟩ horth_t hdet_t
    exact (coeff_eq_cramer_div_det_of_moment_ortho e hmon hnd horth_t hdet_t mFin).symm
  · rw [hmeq, show (multipleOrthogonalPoly μ n).coeff N = 1 by
      rw [show N = (multipleOrthogonalPoly μ n).natDegree by simp [N]]
      exact (multipleOrthogonalPoly_monic μ n).coeff_natDegree]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hP_deg] with t ⟨hmon, hnd⟩
    rw [← hnd]; exact hmon.coeff_natDegree.symm
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_lim.natDegree ▸ hm_gt)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hP_deg] with t ⟨_, hnd⟩
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hnd ▸ hm_gt)).symm

/-- **Moment-limit convergence of Type II multiple orthogonal polynomial evaluations**: under the
hypotheses of `IsAngelescoSystem.tendsto_coeff_multipleOrthogonalPoly`, if `x t → y` along `l`,
then `(P t).eval (x t) → (multipleOrthogonalPoly μ n).eval y` along `l`. -/
theorem IsAngelescoSystem.tendsto_eval_multipleOrthogonalPoly {r : ℕ}
    {μ : Fin r → Measure ℝ} {I : Fin r → Set ℝ} (hA : IsAngelescoSystem μ I)
    (n : Fin r → ℕ) {ι : Type*} {l : Filter ι} {P : ι → ℝ[X]} {M : ι → Fin r → ℕ → ℝ}
    (hP_deg : ∀ᶠ t in l, (P t).Monic ∧ (P t).natDegree = ∑ j, n j)
    (hP_orth : ∀ᶠ t in l, ∀ (j : Fin r) (k : ℕ), k < n j →
      ∑ m ∈ range ((∑ j, n j) + 1), (P t).coeff m * M t j (k + m) = 0)
    (hM : ∀ (j : Fin r) (s : ℕ), s < (∑ j, n j) + n j →
      Tendsto (fun t ↦ M t j s) l (𝓝 (∫ x, x ^ s ∂(μ j))))
    {x : ι → ℝ} {y : ℝ} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun t ↦ (P t).eval (x t)) l (𝓝 ((multipleOrthogonalPoly μ n).eval y)) := by
  set N : ℕ := ∑ j, n j
  have hsum : Tendsto (fun t ↦ ∑ m ∈ range (N + 1), (P t).coeff m * (x t) ^ m) l
      (𝓝 (∑ m ∈ range (N + 1), (multipleOrthogonalPoly μ n).coeff m * y ^ m)) :=
    tendsto_finsetSum _ fun m _ ↦
      (hA.tendsto_coeff_multipleOrthogonalPoly n hP_deg hP_orth hM m).mul (hx.pow m)
  rw [(multipleOrthogonalPoly μ n).eval_eq_sum_range' (n := N + 1) (by simp; omega) y]
  refine hsum.congr' ?_
  filter_upwards [hP_deg] with t ⟨_, hnd⟩
  exact ((P t).eval_eq_sum_range' (n := N + 1) (by omega) (x t)).symm

end MomentLimit

/-! ### Non-vacuity instantiation and overlapping counterexample -/

/-- **Two-interval Angelesco system instantiation**: the uniform Lebesgue weight `1` on the
disjoint open intervals `I₀ = (-1, 0)` and `I₁ = (0, 1)` forms a genuine Angelesco system. -/
theorem isAngelescoSystem_two_Ioo_const_one :
    IsAngelescoSystem
      (fun j : Fin 2 ↦ (volume.restrict (![Set.Ioo (-1 : ℝ) 0, Set.Ioo 0 1] j)).withDensity
        (fun _ ↦ ENNReal.ofReal 1)) ![Set.Ioo (-1 : ℝ) 0, Set.Ioo 0 1] := by
  refine isAngelescoSystem_withDensity (w := fun _ _ ↦ 1)
    (Fin.forall_fin_two.mpr ⟨isOpen_Ioo, isOpen_Ioo⟩)
    (Fin.forall_fin_two.mpr ⟨⟨-1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩⟩)
    (Fin.forall_fin_two.mpr ⟨Set.ordConnected_Ioo, Set.ordConnected_Ioo⟩) ?_
    (fun _ ↦ continuousOn_const) (fun _ _ _ ↦ zero_lt_one) ?_ (fun _ ↦ rfl)
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ lt_asymm hx1.2 hx2.1
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ lt_asymm hx2.2 hx1.1
    · exact absurd rfl hij
  · intro j k
    have hcont : Continuous (fun x : ℝ ↦ x ^ k * (1 : ℝ)) := (continuous_pow k).mul continuous_const
    fin_cases j <;> exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

/-- **Overlapping-support failure at `![1, 1]`**: when `μ 0 = μ 1 = volume.restrict (0, 1)`, Type II
multiple orthogonality at multi-index `![1, 1]` fails uniqueness (`X ^ 2 - 1/3` and
`X ^ 2 - (2/3) X` are distinct monic Type II multiple orthogonal polynomials). -/
theorem not_existsUnique_isTypeIIMultipleOrthogonal_const_Ioo_one_one :
    ¬ ∃! P : ℝ[X], IsTypeIIMultipleOrthogonal
      (fun _ : Fin 2 ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)) ![1, 1] P := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let P₁ : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C (1 / 3 : ℝ)
  let P₂ : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C (-2 / 3 : ℝ) * Polynomial.X
  have hint_pow (k : ℕ) : ∫ x in Set.Ioo (0 : ℝ) 1, x ^ k = 1 / ((k : ℝ) + 1) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_pow]; simp
  have hlin_deg : (Polynomial.C (-2 / 3 : ℝ) * Polynomial.X).degree < ((2 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num)
  have hP₁ : IsTypeIIMultipleOrthogonal (fun _ : Fin 2 ↦ ν) ![1, 1] P₁ := by
    refine ⟨Polynomial.monic_X_pow_sub_C (1 / 3) (by norm_num), by simp [P₁], fun j k hk ↦ ?_⟩
    have hk0 : k = 0 := by fin_cases j <;> simp at hk <;> omega
    subst hk0; dsimp only
    have heq : (fun x : ℝ ↦ x ^ 0 * P₁.eval x) = fun x : ℝ ↦ x ^ 2 - (1 / 3 : ℝ) * x ^ 0 := by
      ext x; simp [P₁]
    rw [heq, integral_sub
      ((continuous_pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (((continuous_pow 0).const_mul _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self),
      integral_const_mul, hint_pow 2, hint_pow 0]; norm_num
  have hP₂ : IsTypeIIMultipleOrthogonal (fun _ : Fin 2 ↦ ν) ![1, 1] P₂ := by
    refine ⟨Polynomial.monic_X_pow_add hlin_deg, ?_, fun j k hk ↦ ?_⟩
    · simp only [P₂, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · simp
    · have hk0 : k = 0 := by fin_cases j <;> simp at hk <;> omega
      subst hk0; dsimp only
      have heq : (fun x : ℝ ↦ x ^ 0 * P₂.eval x) = fun x : ℝ ↦ x ^ 2 + (-2 / 3 : ℝ) * x ^ 1 := by
        ext x; simp [P₂]
      rw [heq, integral_add
        ((continuous_pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (((continuous_pow 1).const_mul _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self),
        integral_const_mul, hint_pow 2, hint_pow 1]; norm_num
  intro ⟨P, _, huniq⟩
  have h0 := congrArg (Polynomial.eval 0) ((huniq P₁ hP₁).trans (huniq P₂ hP₂).symm)
  simp only [P₁, P₂, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h0
  norm_num at h0

/-- **Overlapping-support failure of perfection**: the repeated Lebesgue measure on `(0, 1)` is not
a perfect multiple system, demonstrating that disjointness in `IsAngelescoSystem` cannot be
dropped. -/
theorem not_isPerfectMultipleSystem_const_Ioo :
    ¬ IsPerfectMultipleSystem (fun _ : Fin 2 ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  fun hperf ↦ not_existsUnique_isTypeIIMultipleOrthogonal_const_Ioo_one_one (hperf ![1, 1])

end PaperLib.MeasureTheory
