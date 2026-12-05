module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.Contour.Residue.Cycle

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Multiple Orthogonal Polynomials: Type I/II Predicates, Biorthogonality, and Residue Calculus

Foundational definitions and domain-agnostic infrastructure for multiple orthogonal polynomials
(Type II and Type I) in measure-based, weighted continuous, and finite discrete settings, together
with biorthogonality, triangular polynomial basis-change equivalences, and Pochhammer-denominator
contour-residue calculus (simple-pole residues, contour evaluation, Lagrange-residue interpolation,
the polynomial constancy criterion, and exact normalization integrals).

## Main declarations

* `Polynomial.existsUnique_eq_sum_C_mul_of_degree_lt`,
  `Polynomial.forall_lt_map_X_pow_eq_zero_iff`, `Polynomial.forall_lt_map_X_pow_eq_ite_iff`.
* `Polynomial.IsMultipleOrthogonalTypeII`, `Polynomial.IsMultipleOrthogonalTypeI`,
  `Polynomial.biorthogonality_of_le`, `Polynomial.biorthogonality_of_eq_succ`,
  `Polynomial.biorthogonality_of_succ_lt`, `Polynomial.isMultipleOrthogonalTypeII_iff_basis`,
  `Polynomial.isMultipleOrthogonalTypeI_iff_basis`.
* `Polynomial.IsContinuousMultipleOrthogonalTypeII`,
  `Polynomial.IsContinuousMultipleOrthogonalTypeI`,
  `Polynomial.isContinuousMultipleOrthogonalTypeII_iff_measure`,
  `Polynomial.isContinuousMultipleOrthogonalTypeI_iff_measure`,
  `Polynomial.biorthogonality_continuous_of_le`,
  `Polynomial.biorthogonality_continuous_of_eq_succ`,
  `Polynomial.biorthogonality_continuous_of_succ_lt`,
  `Polynomial.isContinuousMultipleOrthogonalTypeII_iff_basis`,
  `Polynomial.isContinuousMultipleOrthogonalTypeI_iff_basis`.
* `Polynomial.IsDiscreteMultipleOrthogonalTypeII`, `Polynomial.IsDiscreteMultipleOrthogonalTypeI`,
  `Polynomial.biorthogonality_discrete_of_le`, `Polynomial.biorthogonality_discrete_of_eq_succ`,
  `Polynomial.biorthogonality_discrete_of_succ_lt`,
  `Polynomial.isDiscreteMultipleOrthogonalTypeII_iff_basis`,
  `Polynomial.isDiscreteMultipleOrthogonalTypeI_iff_basis`.
* `Polynomial.pochhammerProd`, `Polynomial.pochhammerProd_residue_denom_ne_zero`,
  `Polynomial.residue_div_pochhammerProd`, `Polynomial.contourIntegral_div_pochhammerProd`,
  `Polynomial.existsUnique_poly_residue_div_pochhammerProd_eq`,
  `Polynomial.contourIntegral_mul_div_pochhammerProd_eq_sum`,
  `Polynomial.exists_eq_C_of_sum_residue_mul_div_pochhammerProd_eq_zero`,
  `Polynomial.exists_eq_C_of_contourIntegral_mul_div_pochhammerProd_eq_zero`,
  `Polynomial.sum_residue_eval_div_pochhammerProd`,
  `Polynomial.contourIntegral_eval_div_pochhammerProd`,
  `Polynomial.contourIntegral_monic_div_pochhammerProd`,
  `Polynomial.sum_residue_eval_div_sub_mul_pochhammerProd`,
  `Polynomial.contourIntegral_eval_div_sub_mul_pochhammerProd`.
* Positive and negative `[Nontrivial]` witnesses for discrete, continuous, and measure-based
  Type I/II multiple orthogonal polynomials over `Fin 2`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Set Topology
open scoped Nat

namespace Polynomial

/-! ### Section 1: Polynomial Basis-Change and Degree-`< N` Expansion -/

section BasisChange

private lemma as_sum_range_of_degree_lt {R : Type*} [Semiring R] {Q : R[X]} {N : ℕ}
    (hQ : Q.degree < (N : WithBot ℕ)) : Q = ∑ j ∈ Finset.range N, C (Q.coeff j) * X ^ j := by
  by_cases hQ0 : Q = 0
  · subst hQ0; simp
  · rw [degree_eq_natDegree hQ0] at hQ; exact Q.as_sum_range_C_mul_X_pow' (WithBot.coe_lt_coe.mp hQ)

private lemma eq_leadingCoeff_mul_X_pow_add_sum {R : Type*} [Semiring R] {p : R[X]} {j : ℕ}
    (hdeg : p.natDegree = j) :
    p = C p.leadingCoeff * X ^ j + ∑ k ∈ Finset.range j, C (p.coeff k) * X ^ k := by
  have h := p.as_sum_range_C_mul_X_pow
  rw [hdeg, sum_range_succ, add_comm] at h; simpa [leadingCoeff, hdeg] using h

/-- If a linear map on `R[X]` annihilates `X ^ j` for all `j < N`, it annihilates every
polynomial of degree `< N`. -/
theorem map_eq_zero_of_degree_lt_of_forall_map_X_pow {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {L : R[X] →ₗ[R] M} {N : ℕ}
    (hL : ∀ j < N, L (X ^ j) = 0) {Q : R[X]} (hQ : Q.degree < (N : WithBot ℕ)) : L Q = 0 := by
  rw [as_sum_range_of_degree_lt hQ, map_sum]
  exact sum_eq_zero fun j hj ↦ by
    rw [← smul_eq_C_mul, map_smul, hL j (Finset.mem_range.mp hj), smul_zero]

/-- **Triangular basis-change equivalence for vanishing** over an integral domain `K`. -/
theorem forall_lt_map_X_pow_eq_zero_iff {K : Type*} [CommRing K] [IsDomain K]
    (L : K[X] →ₗ[K] K) {N : ℕ} {P : ℕ → K[X]}
    (hdeg : ∀ j < N, (P j).natDegree = j) (hlc : ∀ j < N, (P j).leadingCoeff ≠ 0) :
    (∀ j < N, L (X ^ j) = 0) ↔ (∀ j < N, L (P j) = 0) := by
  refine ⟨fun hL j hj ↦ map_eq_zero_of_degree_lt_of_forall_map_X_pow hL
    (by rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp (hlc j hj)), hdeg j hj]
        exact WithBot.coe_lt_coe.mpr hj), fun hP j hj ↦ ?_⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hPj := congrArg L (eq_leadingCoeff_mul_X_pow_add_sum (hdeg j hj))
    rw [hP j hj, map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul, map_sum,
      sum_eq_zero fun k hk ↦ by
        rw [← smul_eq_C_mul, map_smul, smul_eq_mul,
          ih k (Finset.mem_range.mp hk) ((Finset.mem_range.mp hk).trans hj), mul_zero],
      add_zero] at hPj
    exact (mul_eq_zero.mp hPj.symm).resolve_left (hlc j hj)

/-- **Triangular basis-change equivalence for Type I normalization** over an integral domain `K`. -/
theorem forall_lt_map_X_pow_eq_ite_iff {K : Type*} [CommRing K] [IsDomain K]
    (L : K[X] →ₗ[K] K) {N : ℕ} {P : ℕ → K[X]}
    (hdeg : ∀ j < N, (P j).natDegree = j) (hlc : ∀ j < N, (P j).leadingCoeff ≠ 0) :
    (∀ j < N, L (X ^ j) = if j + 1 = N then 1 else 0) ↔
      (∀ j < N, L (P j) = if j + 1 = N then (P j).leadingCoeff else 0) := by
  constructor
  · intro hL j hj
    have hPj := congrArg L (eq_leadingCoeff_mul_X_pow_add_sum (hdeg j hj))
    rw [map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul, map_sum,
      sum_eq_zero fun k hk ↦ by
        rw [← smul_eq_C_mul, map_smul, smul_eq_mul, hL k ((Finset.mem_range.mp hk).trans hj),
          ite_eq_right (by have := Finset.mem_range.mp hk; omega), mul_zero],
      add_zero, hL j hj] at hPj
    rw [hPj]; split_ifs <;> simp
  · intro hP j hj; induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hPj := congrArg L (eq_leadingCoeff_mul_X_pow_add_sum (hdeg j hj))
      rw [hP j hj, map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul, map_sum,
        sum_eq_zero fun k hk ↦ by
          rw [← smul_eq_C_mul, map_smul, smul_eq_mul,
            ih k (Finset.mem_range.mp hk) ((Finset.mem_range.mp hk).trans hj),
            ite_eq_right (by have := Finset.mem_range.mp hk; omega), mul_zero],
        add_zero] at hPj
      split_ifs with htop
      · rw [ite_eq_left htop] at hPj; exact mul_left_cancel₀ (hlc j hj) (by rw [← hPj, mul_one])
      · rw [ite_eq_right htop] at hPj; exact (mul_eq_zero.mp hPj.symm).resolve_left (hlc j hj)

/-- **Unique expansion in a degree-graded polynomial basis** over a field `K`. -/
theorem existsUnique_eq_sum_C_mul_of_degree_lt {K : Type*} [Field K] {N : ℕ} {P : ℕ → K[X]}
    (hdeg : ∀ j < N, (P j).natDegree = j) (hlc : ∀ j < N, (P j).leadingCoeff ≠ 0)
    {f : K[X]} (hf : f.degree < (N : WithBot ℕ)) :
    ∃! a : Fin N → K, f = ∑ j : Fin N, C (a j) * P j := by
  have hex : ∀ m ≤ N, ∀ g : K[X], g.degree < (m : WithBot ℕ) →
      ∃ b : ℕ → K, g = ∑ j ∈ Finset.range m, C (b j) * P j := by
    intro m hm; induction m with
    | zero =>
      intro g hg; refine ⟨fun _ ↦ 0, ?_⟩; rw [sum_range_zero]; by_contra hg0
      rw [degree_eq_natDegree hg0] at hg; exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hg)
    | succ m ih =>
      intro g hg; set c : K := g.coeff m / (P m).leadingCoeff; set r : K[X] := g - C c * P m
      have hr : r.degree < (m : WithBot ℕ) := by
        by_contra hge; push Not at hge
        have hr0 : r ≠ 0 := degree_ne_bot.mp (ne_of_gt ((WithBot.bot_lt_coe m).trans_le hge))
        have hkm : m ≤ r.natDegree := by
          rw [degree_eq_natDegree hr0] at hge; exact WithBot.coe_le_coe.mp hge
        refine leadingCoeff_ne_zero.mpr hr0 ?_; rw [leadingCoeff]
        rcases eq_or_lt_of_le hkm with heq | hgt
        · rw [← heq]; dsimp only [r, c]
          rw [coeff_sub, coeff_C_mul, show (P m).coeff m = (P m).leadingCoeff by
              rw [leadingCoeff, hdeg m hm], div_mul_cancel₀ _ (hlc m hm), sub_self]
        · have hg0 : g.coeff r.natDegree = 0 :=
            coeff_eq_zero_of_degree_lt (hg.trans_le (WithBot.coe_le_coe.mpr hgt))
          have hPm0 : (P m).coeff r.natDegree = 0 :=
            coeff_eq_zero_of_natDegree_lt (by rw [hdeg m hm]; exact hgt)
          change (g - C c * P m).coeff r.natDegree = 0
          rw [coeff_sub, coeff_C_mul, hg0, hPm0, mul_zero, sub_zero]
      obtain ⟨b, hb⟩ := ih (Nat.le_of_succ_le hm) r hr
      refine ⟨fun j ↦ if j < m then b j else c, ?_⟩
      rw [sum_range_succ]; dsimp only; rw [ite_eq_right (lt_irrefl m),
        show ∑ j ∈ Finset.range m, C (if j < m then b j else c) * P j = r by
          rw [hb]; exact sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_range.mp hj)]]
      exact (sub_add_cancel g (C c * P m)).symm
  obtain ⟨b, hb⟩ := hex N le_rfl f hf
  refine ⟨fun j ↦ b j.1, by rw [hb, ← Fin.sum_univ_eq_sum_range], fun a ha ↦ ?_⟩
  have hdiff : ∑ j : Fin N, C (a j - b j.1) * P j = 0 := by
    have hb' : f = ∑ j : Fin N, C (b j.1) * P j := by rw [hb, ← Fin.sum_univ_eq_sum_range]
    rw [← show ∑ j : Fin N, C (a j) * P j - ∑ j : Fin N, C (b j.1) * P j = 0 by
      rw [← ha, ← hb', sub_self], ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [map_sub, sub_mul]
  have hzero : ∀ k < N, ∀ j : Fin N, j.1 = N - 1 - k → a j - b j.1 = 0 := by
    intro k hk; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j hj; have hcoeff := congrArg (fun q : K[X] ↦ q.coeff j.1) hdiff
      rw [coeff_zero, finsetSum_coeff, sum_eq_single j (fun l _ hlj ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_univ j) hnot), coeff_C_mul,
        show (P j.1).coeff j.1 = (P j.1).leadingCoeff by rw [leadingCoeff, hdeg j.1 j.2]] at hcoeff
      · exact (mul_eq_zero.mp hcoeff).resolve_right (hlc j.1 j.2)
      · rw [coeff_C_mul]; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hlj) with hlt | hgt
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg l.1 l.2]; exact hlt), mul_zero]
        · rw [ih (N - 1 - l.1) (by omega) (by omega) l (by omega), zero_mul]
  ext j; exact sub_eq_zero.mp (hzero (N - 1 - j.1) (by omega) j (by omega))

end BasisChange

/-! ### Section 2: Measure-Based Multiple Orthogonal Polynomials -/

section MeasureMultipleOrthogonal

variable {ι : Type*} [Fintype ι]

/-- **Measure-based Type II multiple orthogonal polynomial** for `(μ, n)`. -/
def IsMultipleOrthogonalTypeII (μ : ι → Measure ℝ) (n : ι → ℕ) (B : ℝ[X]) : Prop :=
  B.Monic ∧ B.natDegree = ∑ i, n i ∧ ∀ i, ∀ j < n i,
    Integrable (fun x ↦ x ^ j * B.eval x) (μ i) ∧ ∫ x, x ^ j * B.eval x ∂(μ i) = 0

@[grind =] theorem isMultipleOrthogonalTypeII_iff {μ : ι → Measure ℝ} {n : ι → ℕ} {B : ℝ[X]} :
    IsMultipleOrthogonalTypeII μ n B ↔ B.Monic ∧ B.natDegree = ∑ i, n i ∧ ∀ i, ∀ j < n i,
      Integrable (fun x ↦ x ^ j * B.eval x) (μ i) ∧ ∫ x, x ^ j * B.eval x ∂(μ i) = 0 := Iff.rfl

/-- **Measure-based Type I multiple orthogonal polynomial vector** for `(μ, n)`. -/
def IsMultipleOrthogonalTypeI (μ : ι → Measure ℝ) (n : ι → ℕ) (A : ι → ℝ[X]) : Prop :=
  (∀ i, (A i).degree < (n i : WithBot ℕ)) ∧ ∀ j < ∑ i, n i,
    (∀ i, Integrable (fun x ↦ x ^ j * (A i).eval x) (μ i)) ∧
      ∑ i, ∫ x, x ^ j * (A i).eval x ∂(μ i) = if j + 1 = ∑ i, n i then 1 else 0

@[grind =] theorem isMultipleOrthogonalTypeI_iff {μ : ι → Measure ℝ} {n : ι → ℕ} {A : ι → ℝ[X]} :
    IsMultipleOrthogonalTypeI μ n A ↔ (∀ i, (A i).degree < (n i : WithBot ℕ)) ∧ ∀ j < ∑ i, n i,
      (∀ i, Integrable (fun x ↦ x ^ j * (A i).eval x) (μ i)) ∧
        ∑ i, ∫ x, x ^ j * (A i).eval x ∂(μ i) = if j + 1 = ∑ i, n i then 1 else 0 := Iff.rfl

private lemma eval_mul_eq_sum_range {f : ℝ → ℝ} {Q : ℝ[X]} {N : ℕ}
    (hQ : Q.degree < (N : WithBot ℕ)) :
    (fun x ↦ Q.eval x * f x) = fun x ↦ ∑ j ∈ Finset.range N, Q.coeff j * (x ^ j * f x) := by
  ext x; conv_lhs => rw [as_sum_range_of_degree_lt hQ, eval_finsetSum, sum_mul]
  exact sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C, eval_pow, eval_X, mul_assoc]

private lemma integrable_eval_mul_of_forall_pow {ν : Measure ℝ} {f : ℝ → ℝ} {N : ℕ}
    (hf : ∀ j < N, Integrable (fun x ↦ x ^ j * f x) ν) {Q : ℝ[X]}
    (hQ : Q.degree < (N : WithBot ℕ)) : Integrable (fun x ↦ Q.eval x * f x) ν := by
  rw [eval_mul_eq_sum_range hQ]
  exact integrable_finsetSum _ fun j hj ↦ (hf j (Finset.mem_range.mp hj)).const_mul (Q.coeff j)

private lemma integral_eval_mul_eq_sum {ν : Measure ℝ} {f : ℝ → ℝ} {N : ℕ}
    (hf : ∀ j < N, Integrable (fun x ↦ x ^ j * f x) ν) {Q : ℝ[X]}
    (hQ : Q.degree < (N : WithBot ℕ)) :
    ∫ x, Q.eval x * f x ∂ν = ∑ j ∈ Finset.range N, Q.coeff j * ∫ x, x ^ j * f x ∂ν := by
  rw [eval_mul_eq_sum_range hQ,
    integral_finsetSum _ fun j hj ↦ (hf j (Finset.mem_range.mp hj)).const_mul (Q.coeff j)]
  exact sum_congr rfl fun j _ ↦ integral_const_mul _ _

private lemma forall_integrable_pow_iff_basis {ν : Measure ℝ} {f : ℝ → ℝ} {N : ℕ}
    {P : ℕ → ℝ[X]} (hdeg : ∀ j < N, (P j).natDegree = j)
    (hlc : ∀ j < N, (P j).leadingCoeff ≠ 0) :
    (∀ j < N, Integrable (fun x ↦ x ^ j * f x) ν) ↔
      (∀ j < N, Integrable (fun x ↦ (P j).eval x * f x) ν) := by
  refine ⟨fun hpow j hj ↦ integrable_eval_mul_of_forall_pow hpow
    (by rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp (hlc j hj)), hdeg j hj]
        exact WithBot.coe_lt_coe.mpr hj), fun hP j hj ↦ ?_⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hterm : Integrable (fun x ↦ (P j).leadingCoeff * (x ^ j * f x)) ν := by
      rw [show (fun x ↦ (P j).leadingCoeff * (x ^ j * f x)) = fun x ↦ (P j).eval x * f x -
          ∑ k ∈ Finset.range j, (P j).coeff k * (x ^ k * f x) by
        ext x; have h := congrArg (fun q : ℝ[X] ↦ q.eval x * f x)
          (eq_leadingCoeff_mul_X_pow_add_sum (hdeg j hj))
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum, add_mul,
          sum_mul] at h
        rw [show ∑ k ∈ Finset.range j, (P j).coeff k * x ^ k * f x =
            ∑ k ∈ Finset.range j, (P j).coeff k * (x ^ k * f x) from
            sum_congr rfl fun k _ ↦ mul_assoc _ _ _] at h; linarith]
      exact (hP j hj).sub (integrable_finsetSum _ fun k hk ↦
        (ih k (Finset.mem_range.mp hk) ((Finset.mem_range.mp hk).trans hj)).const_mul _)
    refine (hterm.const_mul ((P j).leadingCoeff)⁻¹).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (hlc j hj), one_mul]

private lemma forall_integral_pow_eq_zero_iff_basis {ν : Measure ℝ} {f : ℝ → ℝ} {N : ℕ}
    {P : ℕ → ℝ[X]} (hdeg : ∀ j < N, (P j).natDegree = j)
    (hlc : ∀ j < N, (P j).leadingCoeff ≠ 0) :
    (∀ j < N, Integrable (fun x ↦ x ^ j * f x) ν ∧ ∫ x, x ^ j * f x ∂ν = 0) ↔
      (∀ j < N, Integrable (fun x ↦ (P j).eval x * f x) ν ∧ ∫ x, (P j).eval x * f x ∂ν = 0) := by
  have hint_iff := forall_integrable_pow_iff_basis (ν := ν) (f := f) hdeg hlc
  constructor
  · intro h; have hint := hint_iff.mp fun j hj ↦ (h j hj).1; intro j hj; refine ⟨hint j hj, ?_⟩
    rw [integral_eval_mul_eq_sum (fun k hk ↦ (h k hk).1)
      (by rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp (hlc j hj)), hdeg j hj]
          exact WithBot.coe_lt_coe.mpr hj)]
    exact sum_eq_zero fun k hk ↦ by rw [(h k (Finset.mem_range.mp hk)).2, mul_zero]
  · intro h; have hint := hint_iff.mpr fun j hj ↦ (h j hj).1; intro j hj; refine ⟨hint j hj, ?_⟩
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hPj := integral_eval_mul_eq_sum hint
        (by rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp (hlc j hj)), hdeg j hj]
            exact WithBot.coe_lt_coe.mpr hj)
      rw [(h j hj).2, show ∑ k ∈ Finset.range N, (P j).coeff k * ∫ x, x ^ k * f x ∂ν =
          (P j).leadingCoeff * ∫ x, x ^ j * f x ∂ν by
        rw [sum_eq_single j (fun k _ hkj ↦ ?_) (fun hnot ↦ absurd (Finset.mem_range.mpr hj) hnot),
          leadingCoeff, hdeg j hj]
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · rw [ih k hlt (hlt.trans hj), mul_zero]
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg j hj]; exact hgt), zero_mul]] at hPj
      exact (mul_eq_zero.mp hPj.symm).resolve_left (hlc j hj)

private lemma forall_sum_integral_pow_eq_ite_iff_basis {ν : ι → Measure ℝ} {f : ι → ℝ → ℝ}
    {N : ℕ} {P : ℕ → ℝ[X]} (hdeg : ∀ j < N, (P j).natDegree = j)
    (hlc : ∀ j < N, (P j).leadingCoeff ≠ 0) :
    (∀ j < N, (∀ i, Integrable (fun x ↦ x ^ j * f i x) (ν i)) ∧
        ∑ i, ∫ x, x ^ j * f i x ∂(ν i) = if j + 1 = N then 1 else 0) ↔
      (∀ j < N, (∀ i, Integrable (fun x ↦ (P j).eval x * f i x) (ν i)) ∧
        ∑ i, ∫ x, (P j).eval x * f i x ∂(ν i) = if j + 1 = N then (P j).leadingCoeff else 0) := by
  have hint_iff := fun i ↦ forall_integrable_pow_iff_basis (ν := ν i) (f := f i) hdeg hlc
  have hPdeg : ∀ j < N, (P j).degree < (N : WithBot ℕ) := fun j hj ↦ by
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp (hlc j hj)), hdeg j hj]
    exact WithBot.coe_lt_coe.mpr hj
  have hlin : ∀ (hint : ∀ i, ∀ k < N, Integrable (fun x ↦ x ^ k * f i x) (ν i)) (j : ℕ)
      (hj : j < N), ∑ i, ∫ x, (P j).eval x * f i x ∂(ν i) =
      ∑ k ∈ Finset.range N, (P j).coeff k * ∑ i, ∫ x, x ^ k * f i x ∂(ν i) := fun hint j hj ↦ by
    rw [sum_congr rfl fun i _ ↦ integral_eval_mul_eq_sum (hint i) (hPdeg j hj), sum_comm]
    exact sum_congr rfl fun k _ ↦ (mul_sum _ _ _).symm
  constructor
  · intro h; have hint := fun i ↦ (hint_iff i).mp fun j hj ↦ (h j hj).1 i; intro j hj
    refine ⟨fun i ↦ hint i j hj, ?_⟩
    rw [hlin (fun i k hk ↦ (h k hk).1 i) j hj,
      sum_congr rfl fun k hk ↦ by rw [(h k (Finset.mem_range.mp hk)).2]]
    split_ifs with htop
    · rw [sum_eq_single j (fun k _ hkj ↦ by rw [ite_eq_right (by omega), mul_zero])
        (fun hnot ↦ absurd (Finset.mem_range.mpr hj) hnot),
        ite_eq_left htop, mul_one, leadingCoeff, hdeg j hj]
    · refine sum_eq_zero fun k _ ↦ ?_; split_ifs with hktop
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg j hj]; omega), zero_mul]
      · rw [mul_zero]
  · intro h; have hint := fun i ↦ (hint_iff i).mpr fun j hj ↦ (h j hj).1 i; intro j hj
    refine ⟨fun i ↦ hint i j hj, ?_⟩; induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hPj := hlin hint j hj
      rw [(h j hj).2, show ∑ k ∈ Finset.range N, (P j).coeff k * ∑ i, ∫ x, x ^ k * f i x ∂(ν i) =
          (P j).leadingCoeff * ∑ i, ∫ x, x ^ j * f i x ∂(ν i) by
        rw [sum_eq_single j (fun k _ hkj ↦ ?_) (fun hnot ↦ absurd (Finset.mem_range.mpr hj) hnot),
          leadingCoeff, hdeg j hj]
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · rw [ih k hlt (hlt.trans hj), ite_eq_right (by omega), mul_zero]
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg j hj]; exact hgt), zero_mul]] at hPj
      split_ifs with htop
      · rw [ite_eq_left htop] at hPj; exact mul_left_cancel₀ (hlc j hj) (by rw [← hPj, mul_one])
      · rw [ite_eq_right htop] at hPj; exact (mul_eq_zero.mp hPj.symm).resolve_left (hlc j hj)

/-- A Type II multiple orthogonal polynomial `B` is integrable against every `Q` of degree `< n i`
with respect to `μ i`. -/
theorem IsMultipleOrthogonalTypeII.integrable_eval_mul {μ : ι → Measure ℝ} {n : ι → ℕ}
    {B : ℝ[X]} (hB : IsMultipleOrthogonalTypeII μ n B) (i : ι) {Q : ℝ[X]}
    (hQ : Q.degree < (n i : WithBot ℕ)) : Integrable (fun x ↦ Q.eval x * B.eval x) (μ i) :=
  integrable_eval_mul_of_forall_pow (fun j hj ↦ (hB.2.2 i j hj).1) hQ

/-- A Type II multiple orthogonal polynomial `B` is orthogonal in `L¹(μ i)` to every `Q` of degree
`< n i`. -/
theorem IsMultipleOrthogonalTypeII.integral_eval_mul_eq_zero {μ : ι → Measure ℝ} {n : ι → ℕ}
    {B : ℝ[X]} (hB : IsMultipleOrthogonalTypeII μ n B) (i : ι) {Q : ℝ[X]}
    (hQ : Q.degree < (n i : WithBot ℕ)) : ∫ x, Q.eval x * B.eval x ∂(μ i) = 0 := by
  rw [integral_eval_mul_eq_sum (fun j hj ↦ (hB.2.2 i j hj).1) hQ]
  exact sum_eq_zero fun j hj ↦ by rw [(hB.2.2 i j (Finset.mem_range.mp hj)).2, mul_zero]

private lemma sum_integral_eval_mul_eq_ite {ν : ι → Measure ℝ} {f : ι → ℝ → ℝ} {N M : ℕ}
    {B : ℝ[X]} (hBm : B.Monic) (hBdeg : B.natDegree = N) (hMN : N + 1 ≤ M)
    (hA : ∀ j < M, (∀ i, Integrable (fun x ↦ x ^ j * f i x) (ν i)) ∧
      ∑ i, ∫ x, x ^ j * f i x ∂(ν i) = if j + 1 = M then 1 else 0) :
    ∑ i, ∫ x, B.eval x * f i x ∂(ν i) = if M = N + 1 then 1 else 0 := by
  have hBlt : B.degree < ((N + 1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hBm.ne_zero, hBdeg]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  rw [sum_congr rfl fun i _ ↦ integral_eval_mul_eq_sum (fun j hj ↦ (hA j (hj.trans_le hMN)).1 i)
      hBlt, sum_comm, sum_congr rfl fun j _ ↦ (mul_sum _ _ _).symm,
    sum_congr rfl fun j hj ↦ by rw [(hA j ((Finset.mem_range.mp hj).trans_le hMN)).2]]
  split_ifs with heq
  · rw [sum_eq_single N (fun j _ hjn ↦ by rw [ite_eq_right (by omega), mul_zero])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hnot),
      ite_eq_left heq.symm, mul_one, ← hBdeg, ← leadingCoeff, hBm.leadingCoeff]
  · exact sum_eq_zero fun j hj ↦ by
      rw [ite_eq_right (by have := Finset.mem_range.mp hj; omega), mul_zero]

/-- **Measure-based biorthogonality (sub-diagonal case)**. -/
theorem biorthogonality_of_le {μ : ι → Measure ℝ} {n m : ι → ℕ} {B : ℝ[X]} {A : ι → ℝ[X]}
    (hB : IsMultipleOrthogonalTypeII μ n B) (hA : IsMultipleOrthogonalTypeI μ m A)
    (hmn : ∀ i, m i ≤ n i) : ∑ i, ∫ x, B.eval x * (A i).eval x ∂(μ i) = 0 :=
  sum_eq_zero fun i _ ↦ by
    rw [show (fun x ↦ B.eval x * (A i).eval x) = fun x ↦ (A i).eval x * B.eval x by
      ext x; exact mul_comm _ _]
    exact hB.integral_eval_mul_eq_zero i ((hA.1 i).trans_le (WithBot.coe_le_coe.mpr (hmn i)))

/-- **Measure-based biorthogonality (normalization case)**. -/
theorem biorthogonality_of_eq_succ {μ : ι → Measure ℝ} {n m : ι → ℕ} {B : ℝ[X]} {A : ι → ℝ[X]}
    (hB : IsMultipleOrthogonalTypeII μ n B) (hA : IsMultipleOrthogonalTypeI μ m A)
    (hmn : ∑ i, m i = (∑ i, n i) + 1) : ∑ i, ∫ x, B.eval x * (A i).eval x ∂(μ i) = 1 := by
  simpa [hmn] using sum_integral_eval_mul_eq_ite hB.1 hB.2.1 hmn.ge hA.2

/-- **Measure-based biorthogonality (super-diagonal case)**. -/
theorem biorthogonality_of_succ_lt {μ : ι → Measure ℝ} {n m : ι → ℕ} {B : ℝ[X]} {A : ι → ℝ[X]}
    (hB : IsMultipleOrthogonalTypeII μ n B) (hA : IsMultipleOrthogonalTypeI μ m A)
    (hmn : (∑ i, n i) + 1 < ∑ i, m i) : ∑ i, ∫ x, B.eval x * (A i).eval x ∂(μ i) = 0 := by
  simpa [hmn.ne'] using sum_integral_eval_mul_eq_ite hB.1 hB.2.1 hmn.le hA.2

/-- **Measure-based Type II basis-change characterization**. -/
theorem isMultipleOrthogonalTypeII_iff_basis {μ : ι → Measure ℝ} {n : ι → ℕ} {B : ℝ[X]}
    {P : ℕ → ℝ[X]} (hdeg : ∀ i, ∀ j < n i, (P j).natDegree = j)
    (hlc : ∀ i, ∀ j < n i, (P j).leadingCoeff ≠ 0) :
    IsMultipleOrthogonalTypeII μ n B ↔ B.Monic ∧ B.natDegree = ∑ i, n i ∧ ∀ i, ∀ j < n i,
      Integrable (fun x ↦ (P j).eval x * B.eval x) (μ i) ∧
        ∫ x, (P j).eval x * B.eval x ∂(μ i) = 0 := by
  rw [isMultipleOrthogonalTypeII_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ forall_integral_pow_eq_zero_iff_basis (hdeg i) (hlc i)

/-- **Measure-based Type I basis-change characterization**. -/
theorem isMultipleOrthogonalTypeI_iff_basis {μ : ι → Measure ℝ} {n : ι → ℕ} {A : ι → ℝ[X]}
    {P : ℕ → ℝ[X]} (hdeg : ∀ j < ∑ i, n i, (P j).natDegree = j)
    (hlc : ∀ j < ∑ i, n i, (P j).leadingCoeff ≠ 0) :
    IsMultipleOrthogonalTypeI μ n A ↔ (∀ i, (A i).degree < (n i : WithBot ℕ)) ∧ ∀ j < ∑ i, n i,
      (∀ i, Integrable (fun x ↦ (P j).eval x * (A i).eval x) (μ i)) ∧
        ∑ i, ∫ x, (P j).eval x * (A i).eval x ∂(μ i) =
          if j + 1 = ∑ i, n i then (P j).leadingCoeff else 0 := by
  rw [isMultipleOrthogonalTypeI_iff]
  exact and_congr_right fun _ ↦ forall_sum_integral_pow_eq_ite_iff_basis hdeg hlc

end MeasureMultipleOrthogonal

/-! ### Section 3: Weighted Continuous Multiple Orthogonal Polynomials -/

section ContinuousMultipleOrthogonal

variable {ι : Type*} [Fintype ι]

/-- **Weighted continuous Type II multiple orthogonal polynomial** on `Δ ⊆ ℝ`. -/
def IsContinuousMultipleOrthogonalTypeII (Δ : Set ℝ) (w : ι → ℝ → ℝ) (n : ι → ℕ)
    (B : ℝ[X]) : Prop :=
  B.Monic ∧ B.natDegree = ∑ i, n i ∧ ∀ i, ∀ j < n i,
    IntegrableOn (fun x ↦ x ^ j * B.eval x * w i x) Δ ∧ ∫ x in Δ, x ^ j * B.eval x * w i x = 0

@[grind =] theorem isContinuousMultipleOrthogonalTypeII_iff {Δ : Set ℝ} {w : ι → ℝ → ℝ}
    {n : ι → ℕ} {B : ℝ[X]} :
    IsContinuousMultipleOrthogonalTypeII Δ w n B ↔ B.Monic ∧ B.natDegree = ∑ i, n i ∧
      ∀ i, ∀ j < n i, IntegrableOn (fun x ↦ x ^ j * B.eval x * w i x) Δ ∧
        ∫ x in Δ, x ^ j * B.eval x * w i x = 0 := Iff.rfl

/-- **Weighted continuous Type I multiple orthogonal polynomial vector** on `Δ ⊆ ℝ`. -/
def IsContinuousMultipleOrthogonalTypeI (Δ : Set ℝ) (w : ι → ℝ → ℝ) (n : ι → ℕ)
    (A : ι → ℝ[X]) : Prop :=
  (∀ i, (A i).degree < (n i : WithBot ℕ)) ∧ ∀ j < ∑ i, n i,
    (∀ i, IntegrableOn (fun x ↦ x ^ j * (A i).eval x * w i x) Δ) ∧
      ∑ i, ∫ x in Δ, x ^ j * (A i).eval x * w i x = if j + 1 = ∑ i, n i then 1 else 0

@[grind =] theorem isContinuousMultipleOrthogonalTypeI_iff {Δ : Set ℝ} {w : ι → ℝ → ℝ}
    {n : ι → ℕ} {A : ι → ℝ[X]} :
    IsContinuousMultipleOrthogonalTypeI Δ w n A ↔ (∀ i, (A i).degree < (n i : WithBot ℕ)) ∧
      ∀ j < ∑ i, n i, (∀ i, IntegrableOn (fun x ↦ x ^ j * (A i).eval x * w i x) Δ) ∧
        ∑ i, ∫ x in Δ, x ^ j * (A i).eval x * w i x = if j + 1 = ∑ i, n i then 1 else 0 := Iff.rfl

private lemma withDensity_integrable_and_integral {Δ : Set ℝ} {wi g : ℝ → ℝ}
    (hmeas : AEMeasurable wi (volume.restrict Δ))
    (hnn : ∀ᵐ x ∂(volume.restrict Δ), 0 ≤ wi x) :
    (Integrable g ((volume.restrict Δ).withDensity fun x ↦ ENNReal.ofReal (wi x)) ↔
      IntegrableOn (fun x ↦ g x * wi x) Δ) ∧
    ∫ x, g x ∂((volume.restrict Δ).withDensity fun x ↦ ENNReal.ofReal (wi x)) =
      ∫ x in Δ, g x * wi x := by
  have hf_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (wi x)) (volume.restrict Δ) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hmeas
  have hf_lt : ∀ᵐ x ∂(volume.restrict Δ), ENNReal.ofReal (wi x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hae : (fun x ↦ (ENNReal.ofReal (wi x)).toReal • g x) =ᵐ[volume.restrict Δ]
      fun x ↦ g x * wi x := by
    filter_upwards [hnn] with x hx; rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
  exact ⟨by rw [integrable_withDensity_iff_integrable_smul₀' hf_meas hf_lt, integrable_congr hae]
            rfl,
    by rw [integral_withDensity_eq_integral_toReal_smul₀ hf_meas hf_lt, integral_congr_ae hae]⟩

/-- **Bridge between weighted continuous and measure-based Type II orthogonality**. -/
theorem isContinuousMultipleOrthogonalTypeII_iff_measure {Δ : Set ℝ} {w : ι → ℝ → ℝ}
    (hmeas : ∀ i, AEMeasurable (w i) (volume.restrict Δ))
    (hnn : ∀ i, ∀ᵐ x ∂(volume.restrict Δ), 0 ≤ w i x) {n : ι → ℕ} {B : ℝ[X]} :
    IsContinuousMultipleOrthogonalTypeII Δ w n B ↔
      IsMultipleOrthogonalTypeII
        (fun i ↦ (volume.restrict Δ).withDensity fun x ↦ ENNReal.ofReal (w i x)) n B := by
  rw [isContinuousMultipleOrthogonalTypeII_iff, isMultipleOrthogonalTypeII_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  have h := withDensity_integrable_and_integral (g := fun x ↦ x ^ j * B.eval x) (hmeas i) (hnn i)
  rw [h.1, h.2]

/-- **Bridge between weighted continuous and measure-based Type I orthogonality**. -/
theorem isContinuousMultipleOrthogonalTypeI_iff_measure {Δ : Set ℝ} {w : ι → ℝ → ℝ}
    (hmeas : ∀ i, AEMeasurable (w i) (volume.restrict Δ))
    (hnn : ∀ i, ∀ᵐ x ∂(volume.restrict Δ), 0 ≤ w i x) {n : ι → ℕ} {A : ι → ℝ[X]} :
    IsContinuousMultipleOrthogonalTypeI Δ w n A ↔
      IsMultipleOrthogonalTypeI
        (fun i ↦ (volume.restrict Δ).withDensity fun x ↦ ENNReal.ofReal (w i x)) n A := by
  rw [isContinuousMultipleOrthogonalTypeI_iff, isMultipleOrthogonalTypeI_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  have h := fun i ↦ withDensity_integrable_and_integral (g := fun x ↦ x ^ j * (A i).eval x)
    (hmeas i) (hnn i)
  exact and_congr (forall_congr' fun i ↦ (h i).1.symm) (by rw [sum_congr rfl fun i _ ↦ (h i).2])

/-- **Continuous biorthogonality (sub-diagonal case)**. -/
theorem biorthogonality_continuous_of_le {Δ : Set ℝ} {w : ι → ℝ → ℝ} {n m : ι → ℕ}
    {B : ℝ[X]} {A : ι → ℝ[X]}
    (hB : IsContinuousMultipleOrthogonalTypeII Δ w n B)
    (hA : IsContinuousMultipleOrthogonalTypeI Δ w m A) (hmn : ∀ i, m i ≤ n i) :
    ∑ i, ∫ x in Δ, B.eval x * (A i).eval x * w i x = 0 := by
  refine sum_eq_zero fun i _ ↦ ?_
  have hpow : ∀ j < n i, Integrable (fun x ↦ x ^ j * (B.eval x * w i x)) (volume.restrict Δ) :=
    fun j hj ↦ (hB.2.2 i j hj).1.congr (Eventually.of_forall fun x ↦ mul_assoc _ _ _)
  rw [show (fun x ↦ B.eval x * (A i).eval x * w i x) = fun x ↦ (A i).eval x * (B.eval x * w i x) by
      ext x; ring,
    integral_eval_mul_eq_sum hpow ((hA.1 i).trans_le (WithBot.coe_le_coe.mpr (hmn i)))]
  exact sum_eq_zero fun j hj ↦ by
    rw [show (fun x ↦ x ^ j * (B.eval x * w i x)) = fun x ↦ x ^ j * B.eval x * w i x by
        ext x; ring, (hB.2.2 i j (Finset.mem_range.mp hj)).2, mul_zero]

/-- **Continuous biorthogonality (normalization case)**. -/
theorem biorthogonality_continuous_of_eq_succ {Δ : Set ℝ} {w : ι → ℝ → ℝ} {n m : ι → ℕ}
    {B : ℝ[X]} {A : ι → ℝ[X]}
    (hB : IsContinuousMultipleOrthogonalTypeII Δ w n B)
    (hA : IsContinuousMultipleOrthogonalTypeI Δ w m A) (hmn : ∑ i, m i = (∑ i, n i) + 1) :
    ∑ i, ∫ x in Δ, B.eval x * (A i).eval x * w i x = 1 := by
  have hA' : ∀ j < ∑ i, m i,
      (∀ i, Integrable (fun x ↦ x ^ j * ((A i).eval x * w i x)) (volume.restrict Δ)) ∧
        ∑ i, ∫ x in Δ, x ^ j * ((A i).eval x * w i x) = if j + 1 = ∑ i, m i then 1 else 0 :=
    fun j hj ↦ ⟨fun i ↦ ((hA.2 j hj).1 i).congr (Eventually.of_forall fun x ↦ mul_assoc _ _ _),
      by simpa only [mul_assoc] using (hA.2 j hj).2⟩
  simpa only [mul_assoc, hmn, ↓reduceIte] using
    sum_integral_eval_mul_eq_ite (ν := fun _ ↦ volume.restrict Δ) hB.1 hB.2.1 hmn.ge hA'

/-- **Continuous biorthogonality (super-diagonal case)**. -/
theorem biorthogonality_continuous_of_succ_lt {Δ : Set ℝ} {w : ι → ℝ → ℝ} {n m : ι → ℕ}
    {B : ℝ[X]} {A : ι → ℝ[X]}
    (hB : IsContinuousMultipleOrthogonalTypeII Δ w n B)
    (hA : IsContinuousMultipleOrthogonalTypeI Δ w m A) (hmn : (∑ i, n i) + 1 < ∑ i, m i) :
    ∑ i, ∫ x in Δ, B.eval x * (A i).eval x * w i x = 0 := by
  have hA' : ∀ j < ∑ i, m i,
      (∀ i, Integrable (fun x ↦ x ^ j * ((A i).eval x * w i x)) (volume.restrict Δ)) ∧
        ∑ i, ∫ x in Δ, x ^ j * ((A i).eval x * w i x) = if j + 1 = ∑ i, m i then 1 else 0 :=
    fun j hj ↦ ⟨fun i ↦ ((hA.2 j hj).1 i).congr (Eventually.of_forall fun x ↦ mul_assoc _ _ _),
      by simpa only [mul_assoc] using (hA.2 j hj).2⟩
  simpa only [mul_assoc, hmn.ne', ↓reduceIte] using
    sum_integral_eval_mul_eq_ite (ν := fun _ ↦ volume.restrict Δ) hB.1 hB.2.1 hmn.le hA'

/-- **Continuous Type II basis-change characterization**. -/
theorem isContinuousMultipleOrthogonalTypeII_iff_basis {Δ : Set ℝ} {w : ι → ℝ → ℝ} {n : ι → ℕ}
    {B : ℝ[X]} {P : ℕ → ℝ[X]} (hdeg : ∀ i, ∀ j < n i, (P j).natDegree = j)
    (hlc : ∀ i, ∀ j < n i, (P j).leadingCoeff ≠ 0) :
    IsContinuousMultipleOrthogonalTypeII Δ w n B ↔ B.Monic ∧ B.natDegree = ∑ i, n i ∧
      ∀ i, ∀ j < n i, IntegrableOn (fun x ↦ (P j).eval x * B.eval x * w i x) Δ ∧
        ∫ x in Δ, (P j).eval x * B.eval x * w i x = 0 := by
  rw [isContinuousMultipleOrthogonalTypeII_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  simpa only [IntegrableOn, mul_assoc] using
    forall_integral_pow_eq_zero_iff_basis (ν := volume.restrict Δ)
      (f := fun x ↦ B.eval x * w i x) (hdeg i) (hlc i)

/-- **Continuous Type I basis-change characterization**. -/
theorem isContinuousMultipleOrthogonalTypeI_iff_basis {Δ : Set ℝ} {w : ι → ℝ → ℝ} {n : ι → ℕ}
    {A : ι → ℝ[X]} {P : ℕ → ℝ[X]} (hdeg : ∀ j < ∑ i, n i, (P j).natDegree = j)
    (hlc : ∀ j < ∑ i, n i, (P j).leadingCoeff ≠ 0) :
    IsContinuousMultipleOrthogonalTypeI Δ w n A ↔ (∀ i, (A i).degree < (n i : WithBot ℕ)) ∧
      ∀ j < ∑ i, n i, (∀ i, IntegrableOn (fun x ↦ (P j).eval x * (A i).eval x * w i x) Δ) ∧
        ∑ i, ∫ x in Δ, (P j).eval x * (A i).eval x * w i x =
          if j + 1 = ∑ i, n i then (P j).leadingCoeff else 0 := by
  rw [isContinuousMultipleOrthogonalTypeI_iff]
  refine and_congr_right fun _ ↦ ?_
  simpa only [IntegrableOn, mul_assoc] using
    forall_sum_integral_pow_eq_ite_iff_basis (ν := fun _ ↦ volume.restrict Δ)
      (f := fun i x ↦ (A i).eval x * w i x) hdeg hlc

end ContinuousMultipleOrthogonal

/-! ### Section 4: Finite Discrete Multiple Orthogonal Polynomials -/

section DiscreteMultipleOrthogonal

variable {ι : Type*} [Fintype ι]

section Semiring

variable {R : Type*} [CommSemiring R]

/-- **Finite discrete Type II multiple orthogonal polynomial** over a commutative semiring `R`. -/
def IsDiscreteMultipleOrthogonalTypeII (Δ : Finset R) (w : ι → R → R) (n : ι → ℕ)
    (B : R[X]) : Prop :=
  B.Monic ∧ B.natDegree = ∑ i, n i ∧ ∀ i, ∀ j < n i, ∑ x ∈ Δ, x ^ j * B.eval x * w i x = 0

@[grind =] theorem isDiscreteMultipleOrthogonalTypeII_iff {Δ : Finset R} {w : ι → R → R}
    {n : ι → ℕ} {B : R[X]} :
    IsDiscreteMultipleOrthogonalTypeII Δ w n B ↔
      B.Monic ∧ B.natDegree = ∑ i, n i ∧ ∀ i, ∀ j < n i, ∑ x ∈ Δ, x ^ j * B.eval x * w i x = 0 :=
  Iff.rfl

/-- **Finite discrete Type I multiple orthogonal polynomial vector** over `R`. -/
def IsDiscreteMultipleOrthogonalTypeI (Δ : Finset R) (w : ι → R → R) (n : ι → ℕ)
    (A : ι → R[X]) : Prop :=
  (∀ i, (A i).degree < (n i : WithBot ℕ)) ∧ ∀ j < ∑ i, n i,
    ∑ i, ∑ x ∈ Δ, x ^ j * (A i).eval x * w i x = if j + 1 = ∑ i, n i then 1 else 0

@[grind =] theorem isDiscreteMultipleOrthogonalTypeI_iff {Δ : Finset R} {w : ι → R → R}
    {n : ι → ℕ} {A : ι → R[X]} :
    IsDiscreteMultipleOrthogonalTypeI Δ w n A ↔ (∀ i, (A i).degree < (n i : WithBot ℕ)) ∧
      ∀ j < ∑ i, n i,
        ∑ i, ∑ x ∈ Δ, x ^ j * (A i).eval x * w i x = if j + 1 = ∑ i, n i then 1 else 0 := Iff.rfl

private lemma discrete_eval_sum_eq {Δ : Finset R} {f : R → R} {Q : R[X]} {N : ℕ}
    (hQ : Q.degree < (N : WithBot ℕ)) :
    ∑ x ∈ Δ, Q.eval x * f x = ∑ j ∈ Finset.range N, Q.coeff j * ∑ x ∈ Δ, x ^ j * f x := by
  calc ∑ x ∈ Δ, Q.eval x * f x
      = ∑ x ∈ Δ, ∑ j ∈ Finset.range N, Q.coeff j * (x ^ j * f x) :=
        sum_congr rfl fun x _ ↦ by
          conv_lhs => rw [as_sum_range_of_degree_lt hQ, eval_finsetSum, sum_mul]
          exact sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C, eval_pow, eval_X, mul_assoc]
    _ = ∑ j ∈ Finset.range N, Q.coeff j * ∑ x ∈ Δ, x ^ j * f x := by
        rw [sum_comm]; exact sum_congr rfl fun j _ ↦ (mul_sum _ _ _).symm

/-- **Discrete biorthogonality (sub-diagonal case)**. -/
theorem biorthogonality_discrete_of_le {Δ : Finset R} {w : ι → R → R} {n m : ι → ℕ}
    {B : R[X]} {A : ι → R[X]}
    (hB : IsDiscreteMultipleOrthogonalTypeII Δ w n B)
    (hA : IsDiscreteMultipleOrthogonalTypeI Δ w m A) (hmn : ∀ i, m i ≤ n i) :
    ∑ i, ∑ x ∈ Δ, B.eval x * (A i).eval x * w i x = 0 := by
  refine sum_eq_zero fun i _ ↦ ?_
  calc ∑ x ∈ Δ, B.eval x * (A i).eval x * w i x
      = ∑ x ∈ Δ, (A i).eval x * (B.eval x * w i x) := sum_congr rfl fun x _ ↦ by ring
    _ = ∑ j ∈ Finset.range (n i), (A i).coeff j * ∑ x ∈ Δ, x ^ j * (B.eval x * w i x) :=
        discrete_eval_sum_eq ((hA.1 i).trans_le (WithBot.coe_le_coe.mpr (hmn i)))
    _ = 0 := sum_eq_zero fun j hj ↦ by
        rw [show ∑ x ∈ Δ, x ^ j * (B.eval x * w i x) = ∑ x ∈ Δ, x ^ j * B.eval x * w i x from
            sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm,
          hB.2.2 i j (Finset.mem_range.mp hj), mul_zero]

private lemma discrete_biorthogonality_ge {Δ : Finset R} {w : ι → R → R} {n m : ι → ℕ}
    {B : R[X]} {A : ι → R[X]} (hB : IsDiscreteMultipleOrthogonalTypeII Δ w n B)
    (hA : IsDiscreteMultipleOrthogonalTypeI Δ w m A) (hmn : (∑ i, n i) + 1 ≤ ∑ i, m i) :
    ∑ i, ∑ x ∈ Δ, B.eval x * (A i).eval x * w i x = if ∑ i, m i = (∑ i, n i) + 1 then 1 else 0 := by
  have hBdeg : B.degree < (((∑ i, n i) + 1 : ℕ) : WithBot ℕ) := by
    by_cases hB0 : B = 0
    · rw [hB0, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hB0, hB.2.1]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  have hsum : ∑ i, ∑ x ∈ Δ, B.eval x * (A i).eval x * w i x =
      ∑ j ∈ Finset.range ((∑ k, n k) + 1), B.coeff j *
        ∑ i, ∑ x ∈ Δ, x ^ j * (A i).eval x * w i x := by
    calc ∑ i, ∑ x ∈ Δ, B.eval x * (A i).eval x * w i x
        = ∑ i, ∑ j ∈ Finset.range ((∑ k, n k) + 1),
            B.coeff j * ∑ x ∈ Δ, x ^ j * (A i).eval x * w i x :=
          sum_congr rfl fun i _ ↦ by
            rw [show ∑ x ∈ Δ, B.eval x * (A i).eval x * w i x =
                ∑ x ∈ Δ, B.eval x * ((A i).eval x * w i x) from
                sum_congr rfl fun _ _ ↦ mul_assoc _ _ _, discrete_eval_sum_eq hBdeg]
            exact sum_congr rfl fun j _ ↦
              congrArg _ (sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm)
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun j _ ↦ (mul_sum _ _ _).symm
  rw [hsum, sum_congr rfl fun j hj ↦ by rw [hA.2 j ((Finset.mem_range.mp hj).trans_le hmn)]]
  split_ifs with heq
  · rw [sum_eq_single (∑ k, n k) (fun j _ hjn ↦ by rw [ite_eq_right (by omega), mul_zero])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot),
      ite_eq_left heq.symm, mul_one, ← hB.2.1, ← leadingCoeff, hB.1.leadingCoeff]
  · exact sum_eq_zero fun j hj ↦ by
      rw [ite_eq_right (by have := Finset.mem_range.mp hj; omega), mul_zero]

/-- **Discrete biorthogonality (normalization case)**. -/
theorem biorthogonality_discrete_of_eq_succ {Δ : Finset R} {w : ι → R → R} {n m : ι → ℕ}
    {B : R[X]} {A : ι → R[X]} (hB : IsDiscreteMultipleOrthogonalTypeII Δ w n B)
    (hA : IsDiscreteMultipleOrthogonalTypeI Δ w m A) (hmn : ∑ i, m i = (∑ i, n i) + 1) :
    ∑ i, ∑ x ∈ Δ, B.eval x * (A i).eval x * w i x = 1 := by
  simpa [hmn] using discrete_biorthogonality_ge hB hA hmn.ge

/-- **Discrete biorthogonality (super-diagonal case)**. -/
theorem biorthogonality_discrete_of_succ_lt {Δ : Finset R} {w : ι → R → R} {n m : ι → ℕ}
    {B : R[X]} {A : ι → R[X]} (hB : IsDiscreteMultipleOrthogonalTypeII Δ w n B)
    (hA : IsDiscreteMultipleOrthogonalTypeI Δ w m A) (hmn : (∑ i, n i) + 1 < ∑ i, m i) :
    ∑ i, ∑ x ∈ Δ, B.eval x * (A i).eval x * w i x = 0 := by
  simpa [hmn.ne'] using discrete_biorthogonality_ge hB hA hmn.le

end Semiring

section Domain

variable {K : Type*} [CommRing K] [IsDomain K]

/-- **Discrete Type II basis-change characterization** over an integral domain `K`. -/
theorem isDiscreteMultipleOrthogonalTypeII_iff_basis {Δ : Finset K} {w : ι → K → K} {n : ι → ℕ}
    {B : K[X]} {P : ℕ → K[X]} (hdeg : ∀ i, ∀ j < n i, (P j).natDegree = j)
    (hlc : ∀ i, ∀ j < n i, (P j).leadingCoeff ≠ 0) :
    IsDiscreteMultipleOrthogonalTypeII Δ w n B ↔ B.Monic ∧ B.natDegree = ∑ i, n i ∧
      ∀ i, ∀ j < n i, ∑ x ∈ Δ, (P j).eval x * B.eval x * w i x = 0 := by
  rw [isDiscreteMultipleOrthogonalTypeII_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  let L : K[X] →ₗ[K] K :=
    { toFun := fun Q ↦ ∑ x ∈ Δ, Q.eval x * B.eval x * w i x
      map_add' := fun _ _ ↦ by simp only [eval_add, add_mul, sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc, mul_sum] }
  simpa [L] using forall_lt_map_X_pow_eq_zero_iff L (hdeg i) (hlc i)

/-- **Discrete Type I basis-change characterization** over an integral domain `K`. -/
theorem isDiscreteMultipleOrthogonalTypeI_iff_basis {Δ : Finset K} {w : ι → K → K} {n : ι → ℕ}
    {A : ι → K[X]} {P : ℕ → K[X]} (hdeg : ∀ j < ∑ i, n i, (P j).natDegree = j)
    (hlc : ∀ j < ∑ i, n i, (P j).leadingCoeff ≠ 0) :
    IsDiscreteMultipleOrthogonalTypeI Δ w n A ↔ (∀ i, (A i).degree < (n i : WithBot ℕ)) ∧
      ∀ j < ∑ i, n i, ∑ i, ∑ x ∈ Δ, (P j).eval x * (A i).eval x * w i x =
        if j + 1 = ∑ i, n i then (P j).leadingCoeff else 0 := by
  rw [isDiscreteMultipleOrthogonalTypeI_iff]; refine and_congr_right fun _ ↦ ?_
  let L : K[X] →ₗ[K] K :=
    { toFun := fun Q ↦ ∑ i, ∑ x ∈ Δ, Q.eval x * (A i).eval x * w i x
      map_add' := fun _ _ ↦ by simp only [eval_add, add_mul, sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc, mul_sum] }
  simpa [L] using forall_lt_map_X_pow_eq_ite_iff L hdeg hlc

end Domain

end DiscreteMultipleOrthogonal

/-! ### Section 5: Pochhammer-Denominator Contour-Residue Calculus -/

section PochhammerContourCalculus

variable {ι : Type*} [Fintype ι]

/-- The Pochhammer product denominator `∏ i, (α i - t)_{n i}`. -/
def pochhammerProd (α : ι → ℂ) (n : ι → ℕ) (t : ℂ) : ℂ :=
  ∏ i, (ascPochhammer ℂ (n i)).eval (α i - t)

@[grind =] theorem pochhammerProd_def (α : ι → ℂ) (n : ι → ℕ) (t : ℂ) :
    pochhammerProd α n t = ∏ i, (ascPochhammer ℂ (n i)).eval (α i - t) := rfl

private lemma ascPochhammer_eval_eq_prod {R : Type*} [CommSemiring R] (m : ℕ) (x : R) :
    (ascPochhammer R m).eval x = ∏ k ∈ Finset.range m, (x + k) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

/-- Product-of-linear-factors expansion of `pochhammerProd α n t`. -/
theorem pochhammerProd_eq_prod_prod (α : ι → ℂ) (n : ι → ℕ) (t : ℂ) :
    pochhammerProd α n t = ∏ i, ∏ k ∈ Finset.range (n i), (α i + k - t) := by
  rw [pochhammerProd_def]; refine prod_congr rfl fun i _ ↦ ?_
  rw [ascPochhammer_eval_eq_prod]; exact prod_congr rfl fun k _ ↦ by ring

@[simp, grind =] theorem pochhammerProd_zero (α : ι → ℂ) (t : ℂ) :
    pochhammerProd α 0 t = 1 := by simp [pochhammerProd_def]

/-- Exact zero locus of `pochhammerProd α n`. -/
@[simp] theorem pochhammerProd_eq_zero_iff (α : ι → ℂ) (n : ι → ℕ) (t : ℂ) :
    pochhammerProd α n t = 0 ↔ ∃ i, ∃ k < n i, t = α i + k := by
  rw [pochhammerProd_eq_prod_prod, prod_eq_zero_iff]
  constructor
  · rintro ⟨i, -, hi⟩; obtain ⟨k, hk, hzero⟩ := prod_eq_zero_iff.mp hi
    exact ⟨i, k, Finset.mem_range.mp hk, (sub_eq_zero.mp hzero).symm⟩
  · rintro ⟨i, k, hk, rfl⟩
    exact ⟨i, Finset.mem_univ i, prod_eq_zero (Finset.mem_range.mpr hk) (sub_self _)⟩

/-- `pochhammerProd α n` is analytic at every `t : ℂ`. -/
theorem analyticAt_pochhammerProd (α : ι → ℂ) (n : ι → ℕ) (t : ℂ) :
    AnalyticAt ℂ (pochhammerProd α n) t := by
  rw [show pochhammerProd α n = fun z ↦ ∏ i, ∏ k ∈ Finset.range (n i), (α i + k - z) by
    ext z; exact pochhammerProd_eq_prod_prod α n z]
  exact Finset.analyticAt_fun_prod _ fun i _ ↦
    Finset.analyticAt_fun_prod _ fun k _ ↦ analyticAt_const.sub analyticAt_id

/-- `pochhammerProd α n` is differentiable on `ℂ`. -/
theorem differentiable_pochhammerProd (α : ι → ℂ) (n : ι → ℕ) :
    Differentiable ℂ (pochhammerProd α n) :=
  fun t ↦ (analyticAt_pochhammerProd α n t).differentiableAt

private lemma prod_erase_range_sub (m k : ℕ) (hk : k < m) :
    ∏ r ∈ (Finset.range m).erase k, ((r : ℂ) - (k : ℂ)) =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((m - 1 - k).factorial : ℂ) := by
  have hlow : ∀ j : ℕ, ∏ r ∈ Finset.range j, ((r : ℂ) - (j : ℂ)) =
      (-1 : ℂ) ^ j * (j.factorial : ℂ) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [prod_range_succ', Nat.cast_zero, zero_sub,
        show ∏ r ∈ Finset.range j, (((r + 1 : ℕ) : ℂ) - ((j + 1 : ℕ) : ℂ)) =
            ∏ r ∈ Finset.range j, ((r : ℂ) - (j : ℂ)) from
          prod_congr rfl fun r _ ↦ by push_cast; ring,
        ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]; push_cast; ring
  have hhi : ∀ d : ℕ, ∏ r ∈ Finset.Ico (k + 1) (k + 1 + d), ((r : ℂ) - (k : ℂ)) =
      (d.factorial : ℂ) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega,
        Nat.Ico_succ_right_eq_insert_Ico (by omega), prod_insert (by simp), ih,
        Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hunion : (Finset.range m).erase k = Finset.range k ∪ Finset.Ico (k + 1) m := by
    ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico (k + 1) m) := by
    rw [Finset.disjoint_left]; intro r hr hrc
    simp only [Finset.mem_range, Finset.mem_Ico] at hr hrc; omega
  rw [hunion, prod_union hdisj, hlow k,
    show Finset.Ico (k + 1) m = Finset.Ico (k + 1) (k + 1 + (m - 1 - k)) by congr 1; omega, hhi]

private lemma prod_sigma_erase_eq [DecidableEq ι] (α : ι → ℂ) (n : ι → ℕ) (i : ι)
    {k : ℕ} (hk : k < n i) :
    ∏ p ∈ (Finset.univ.sigma (fun j ↦ Finset.range (n j))).erase (⟨i, k⟩ : Σ _ : ι, ℕ),
        (α p.1 + p.2 - (α i + k)) =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
        ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k) := by
  set S : Finset (Σ _ : ι, ℕ) := Finset.univ.sigma fun j ↦ Finset.range (n j)
  set S₁ : Finset (Σ _ : ι, ℕ) := ((Finset.range (n i)).erase k).map
    ⟨fun r ↦ ⟨i, r⟩, fun _ _ h ↦ by simpa using h⟩
  set S₂ : Finset (Σ _ : ι, ℕ) := (Finset.univ.erase i).sigma fun j ↦ Finset.range (n j)
  have hS : S.erase ⟨i, k⟩ = S₁ ∪ S₂ := by
    ext ⟨j, r⟩; simp only [S, S₁, S₂, Finset.mem_erase, Finset.mem_sigma, Finset.mem_univ,
      Finset.mem_range, true_and, Finset.mem_union, Finset.mem_map]
    by_cases hji : j = i
    · subst hji; constructor
      · rintro ⟨hneq, hr⟩; exact Or.inl ⟨r, ⟨fun heq ↦ hneq (by subst heq; rfl), hr⟩, rfl⟩
      · rintro (⟨m, ⟨hmk, hm⟩, hmr⟩ | ⟨⟨hii, _⟩, _⟩)
        · cases hmr; exact ⟨fun h ↦ hmk (by cases h; rfl), hm⟩
        · exact absurd rfl hii
    · constructor
      · rintro ⟨_, hr⟩; exact Or.inr ⟨⟨hji, trivial⟩, hr⟩
      · rintro (⟨_, _, h⟩ | ⟨_, hr⟩)
        · exact absurd (congrArg Sigma.fst h).symm hji
        · exact ⟨fun h ↦ hji (congrArg Sigma.fst h), hr⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; rintro ⟨j, r⟩ h1 h2
    simp only [S₁, S₂, Finset.mem_map, Finset.mem_sigma, Finset.mem_erase] at h1 h2
    obtain ⟨_, _, h⟩ := h1; exact h2.1.1 (congrArg Sigma.fst h).symm
  rw [hS, prod_union hdisj, prod_map, prod_sigma]; congr 1
  · calc ∏ r ∈ (Finset.range (n i)).erase k, (α i + (r : ℂ) - (α i + (k : ℂ)))
        = ∏ r ∈ (Finset.range (n i)).erase k, ((r : ℂ) - (k : ℂ)) :=
          prod_congr rfl fun _ _ ↦ by ring
      _ = (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) :=
          prod_erase_range_sub (n i) k hk
  · refine prod_congr rfl fun j _ ↦ ?_
    rw [ascPochhammer_eval_eq_prod]; exact prod_congr rfl fun r _ ↦ by ring

private lemma injOn_sigma_poles {α : ι → ℂ} {n : ι → ℕ}
    (hdist : ∀ i j, ∀ k₁ < n i, ∀ k₂ < n j, α i + k₁ = α j + k₂ → i = j ∧ k₁ = k₂) :
    Set.InjOn (fun p : Σ _ : ι, ℕ ↦ α p.1 + p.2)
      (Finset.univ.sigma fun i ↦ Finset.range (n i) : Set (Σ _ : ι, ℕ)) := by
  rintro ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ heq
  simp only [mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at h₁ h₂
  obtain ⟨rfl, rfl⟩ := hdist i₁ i₂ k₁ h₁ k₂ h₂ heq; rfl

/-- Under pole distinctness, the explicit residue denominator is nonzero. -/
theorem pochhammerProd_residue_denom_ne_zero [DecidableEq ι] {α : ι → ℂ} {n : ι → ℕ}
    (hdist : ∀ i j, ∀ k₁ < n i, ∀ k₂ < n j, α i + k₁ = α j + k₂ → i = j ∧ k₁ = k₂)
    (i : ι) {k : ℕ} (hk : k < n i) :
    (k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
      ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k) ≠ 0 := by
  have hprod : ∏ p ∈ (Finset.univ.sigma fun j ↦ Finset.range (n j)).erase (⟨i, k⟩ : Σ _ : ι, ℕ),
      (α p.1 + p.2 - (α i + k)) ≠ 0 := by
    rw [prod_ne_zero_iff]; rintro ⟨j, r⟩ hp hzero
    simp only [Finset.mem_erase, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range,
      true_and] at hp
    obtain ⟨rfl, rfl⟩ := hdist j i r hp.2 k hk (sub_eq_zero.mp hzero); exact hp.1 rfl
  rw [prod_sigma_erase_eq α n i hk] at hprod
  exact fun h0 ↦ hprod (by rw [mul_assoc, mul_assoc, ← mul_assoc (k.factorial : ℂ), h0, mul_zero])

/-- **Simple-pole residue for Pochhammer-product denominators**. -/
theorem residue_div_pochhammerProd [DecidableEq ι] {α : ι → ℂ} {n : ι → ℕ}
    (hdist : ∀ i j, ∀ k₁ < n i, ∀ k₂ < n j, α i + k₁ = α j + k₂ → i = j ∧ k₁ = k₂)
    {h : ℂ → ℂ} {i : ι} {k : ℕ} (hk : k < n i) (hh : AnalyticAt ℂ h (α i + k)) :
    TauCeti.Contour.residue (fun t ↦ h t / pochhammerProd α n t) (α i + k) =
      ((-1 : ℂ) ^ (k + 1) * h (α i + k)) /
        ((k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
          ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k)) := by
  set S : Finset (Σ _ : ι, ℕ) := Finset.univ.sigma fun j ↦ Finset.range (n j)
  set z₀ : ℂ := α i + k; set g : ℂ → ℂ := fun t ↦ ∏ p ∈ S.erase ⟨i, k⟩, (α p.1 + p.2 - t)
  have hmem : (⟨i, k⟩ : Σ _ : ι, ℕ) ∈ S := by simp [S, hk]
  have hpoch : ∀ t, pochhammerProd α n t = (z₀ - t) * g t := fun t ↦ by
    rw [pochhammerProd_eq_prod_prod,
      ← Finset.prod_sigma (s := Finset.univ) (t := fun j ↦ Finset.range (n j))
        (f := fun p : Σ _ : ι, ℕ ↦ α p.1 + p.2 - t)]
    exact (mul_prod_erase S (fun p ↦ α p.1 + p.2 - t) hmem).symm
  have hgz₀ := prod_sigma_erase_eq α n i hk
  have hDne := pochhammerProd_residue_denom_ne_zero hdist i hk
  have hgz₀_ne : g z₀ ≠ 0 := by
    dsimp only [g, z₀]; rw [hgz₀, mul_assoc, mul_assoc, ← mul_assoc (k.factorial : ℂ)]
    exact mul_ne_zero (pow_ne_zero k (by norm_num)) hDne
  have hg_cont : ContinuousAt g z₀ :=
    (continuous_finsetProd _ fun _ _ ↦ continuous_const.sub continuous_id).continuousAt
  have hlim : Tendsto (fun t ↦ (t - z₀) * (h t / pochhammerProd α n t)) (𝓝[≠] z₀)
      (𝓝 (-h z₀ / g z₀)) := by
    have ht : ContinuousAt (fun t ↦ -h t / g t) z₀ := hh.continuousAt.neg.div hg_cont hgz₀_ne
    refine (ht.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [hpoch t, show z₀ - t = -(t - z₀) by ring]; field_simp [sub_ne_zero.mpr ht']
  have hmero : MeromorphicAt (fun t ↦ h t / pochhammerProd α n t) z₀ :=
    hh.meromorphicAt.fun_div (analyticAt_pochhammerProd α n z₀).meromorphicAt
  rw [TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero hlim]; dsimp only [g, z₀]; rw [hgz₀]
  set D : ℂ := (k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
    ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k)
  rw [show (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
      ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k) =
      (-1 : ℂ) ^ k * D by dsimp only [D]; ring,
    show (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) by rw [pow_succ]; ring]
  field_simp [hDne, pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0)]
  linear_combination h z₀ * (by rw [← pow_add, ← two_mul, pow_mul]; norm_num :
    (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1)

private lemma differentiableOn_analyticAt {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) {z : ℂ} (hz : z ∈ U) : AnalyticAt ℂ h z :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (Filter.eventually_of_mem (hU.mem_nhds hz) fun _ hw ↦ hh.differentiableAt (hU.mem_nhds hw))

/-- **Contour-integral residue evaluation for Pochhammer-product denominators**. -/
theorem contourIntegral_div_pochhammerProd [DecidableEq ι] {α : ι → ℂ} {n : ι → ℕ}
    (hdist : ∀ i j, ∀ k₁ < n i, ∀ k₂ < n j, α i + k₁ = α j + k₂ → i = j ∧ k₁ = k₂)
    {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ uIcc a b, ∀ i, ∀ k < n i, γ t ≠ α i + k)
    (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    (hwind : ∀ i, ∀ k < n i, TauCeti.Contour.windingNumber γ a b (α i + k) = 1) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t * (h (γ t) / pochhammerProd α n (γ t)) =
      ∑ i, ∑ k ∈ Finset.range (n i),
        ((-1 : ℂ) ^ (k + 1) * h (α i + k)) /
          ((k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
            ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k)) := by
  classical
  set Idx : Finset (Σ _ : ι, ℕ) := Finset.univ.sigma fun i ↦ Finset.range (n i)
  set node : (Σ _ : ι, ℕ) → ℂ := fun p ↦ α p.1 + p.2; set S : Finset ℂ := Idx.image node
  have hmemS : ∀ z : ℂ, z ∈ S ↔ ∃ i, ∃ k < n i, z = α i + k := fun z ↦ by
    simp only [S, Idx, node, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ,
      Finset.mem_range, true_and, Sigma.exists]
    exact ⟨fun ⟨i, k, hk, hz⟩ ↦ ⟨i, k, hk, hz.symm⟩, fun ⟨i, k, hk, hz⟩ ↦ ⟨i, k, hk, hz.symm⟩⟩
  have hf_diff : DifferentiableOn ℂ (fun t ↦ h t / pochhammerProd α n t) (U \ (S : Set ℂ)) :=
    (hh.mono Set.sdiff_subset).div (differentiable_pochhammerProd α n).differentiableOn
      fun z hz h0 ↦ hz.2 (mem_coe.mpr ((hmemS z).mpr ((pochhammerProd_eq_zero_iff α n z).mp h0)))
  have hf_mero : ∀ s ∈ S, s ∈ U → MeromorphicAt (fun t ↦ h t / pochhammerProd α n t) s :=
    fun s _ hsU ↦ (differentiableOn_analyticAt hU hh hsU).meromorphicAt.fun_div
      (analyticAt_pochhammerProd α n s).meromorphicAt
  have hoffS : ∀ t ∈ uIcc a b, γ t ∉ (S : Set ℂ) := fun t ht htS ↦ by
    obtain ⟨i, k, hk, heq⟩ := (hmemS (γ t)).mp (mem_coe.mp htS); exact hoff t ht i k hk heq
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    hU hf_diff hf_mero hγ hγU hclosed hoffS hnull
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ t in a..b, deriv γ t • (h (γ t) / pochhammerProd α n (γ t)) = _
  rw [hres, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul,
    sum_image (injOn_sigma_poles hdist), sum_sigma]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k hk ↦ ?_
  have hk' : k < n i := Finset.mem_range.mp hk
  have hsU : α i + k ∈ U := by
    by_contra hnot
    have h0 := TauCeti.Contour.isNullHomologous_iff.mp hnull (α i + k) hnot
    rw [hwind i k hk'] at h0; exact one_ne_zero h0
  rw [hwind i k hk', one_mul]
  exact residue_div_pochhammerProd hdist hk' (differentiableOn_analyticAt hU hh hsU)

private lemma sum_pochhammerProd_residue_eq_lagrange_sum [DecidableEq ι]
    (α : ι → ℂ) (n : ι → ℕ) (g : ℂ → ℂ) :
    ∑ i, ∑ k ∈ Finset.range (n i),
        ((-1 : ℂ) ^ (k + 1) * g (α i + k)) /
          ((k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
            ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k)) =
      (-1 : ℂ) ^ (∑ i, n i) *
        ∑ p ∈ Finset.univ.sigma (fun i ↦ Finset.range (n i)),
          g (α p.1 + p.2) /
            ∏ q ∈ (Finset.univ.sigma fun i ↦ Finset.range (n i)).erase p,
              ((α p.1 + p.2) - (α q.1 + q.2)) := by
  set S : Finset (Σ _ : ι, ℕ) := Finset.univ.sigma fun i ↦ Finset.range (n i)
  have hcard : S.card = ∑ i, n i := by simp [S]
  rw [← Finset.sum_sigma (s := Finset.univ) (t := fun i ↦ Finset.range (n i))
      (f := fun p : Σ _ : ι, ℕ ↦ ((-1 : ℂ) ^ (p.2 + 1) * g (α p.1 + p.2)) /
        ((p.2.factorial : ℂ) * ((n p.1 - 1 - p.2).factorial : ℂ) *
          ∏ j ∈ Finset.univ.erase p.1, (ascPochhammer ℂ (n j)).eval (α j - α p.1 - p.2))),
    mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_; rcases p with ⟨i, k⟩
  have hk : k < n i := by simpa [S] using hp
  have h1le : 1 ≤ S.card := card_pos.mpr ⟨⟨i, k⟩, hp⟩
  have hflip : ∏ q ∈ S.erase ⟨i, k⟩, ((α i + k) - (α q.1 + q.2)) =
      (-1 : ℂ) ^ (S.card - 1) * ∏ q ∈ S.erase ⟨i, k⟩, (α q.1 + q.2 - (α i + k)) := by
    rw [← card_erase_of_mem hp, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun q _ ↦ by ring
  rw [hflip, prod_sigma_erase_eq α n i hk, ← hcard]
  set D : ℂ := (k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
    ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k)
  rw [show (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
      ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k) =
      (-1 : ℂ) ^ k * D by dsimp only [D]; ring]
  have hpowS : (-1 : ℂ) ^ S.card = -((-1 : ℂ) ^ (S.card - 1)) := by
    nth_rw 1 [show S.card = (S.card - 1) + 1 by omega]; rw [pow_succ]; ring
  have hpowk : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by rw [pow_succ]; ring
  have hsqk : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  by_cases hD0 : D = 0
  · simp [hD0]
  · rw [hpowS, hpowk]; field_simp [hD0, pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)]
    rw [hsqk, one_mul]

/-- **Unique Lagrange-residue polynomial interpolation**. -/
theorem existsUnique_poly_residue_div_pochhammerProd_eq [DecidableEq ι] {α : ι → ℂ} {n : ι → ℕ}
    (hdist : ∀ i j, ∀ k₁ < n i, ∀ k₂ < n j, α i + k₁ = α j + k₂ → i = j ∧ k₁ = k₂)
    {ψ : ℂ → ℂ} (hψ : ∀ i, ∀ k < n i, ψ (α i + k) ≠ 0) (c : ι → ℕ → ℂ) :
    ∃! p : ℂ[X], p.degree < ((∑ i, n i : ℕ) : WithBot ℕ) ∧
      ∀ i, ∀ k < n i,
        ((-1 : ℂ) ^ (k + 1) * p.eval (α i + k) * ψ (α i + k)) /
          ((k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
            ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k)) = c i k := by
  set S : Finset (Σ _ : ι, ℕ) := Finset.univ.sigma fun i ↦ Finset.range (n i)
  set node : (Σ _ : ι, ℕ) → ℂ := fun q ↦ α q.1 + q.2
  let D : ι → ℕ → ℂ := fun i k ↦ (k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
    ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k)
  let r : (Σ _ : ι, ℕ) → ℂ := fun q ↦ (-1 : ℂ) ^ (q.2 + 1) * c q.1 q.2 * D q.1 q.2 / ψ (node q)
  have hcard : S.card = ∑ i, n i := by simp [S]
  have hinj : Set.InjOn node S := injOn_sigma_poles hdist
  have hsq : ∀ k : ℕ, ((-1 : ℂ) ^ (k + 1)) ^ 2 = 1 :=
    fun k ↦ by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine ⟨Lagrange.interpolate S node r, ?_, ?_⟩
  · refine ⟨by simpa [hcard] using Lagrange.degree_interpolate_lt r hinj, fun i k hk ↦ ?_⟩
    rw [show α i + k = node ⟨i, k⟩ from rfl,
      Lagrange.eval_interpolate_at_node r hinj (by simp [S, hk])]
    change ((-1 : ℂ) ^ (k + 1) * ((-1 : ℂ) ^ (k + 1) * c i k * D i k / ψ (α i + k)) *
      ψ (α i + k)) / D i k = c i k
    calc _ = ((-1 : ℂ) ^ (k + 1)) ^ 2 * c i k * (D i k / D i k) *
              (ψ (α i + k) / ψ (α i + k)) := by ring
      _ = c i k := by
        rw [hsq, div_self (pochhammerProd_residue_denom_ne_zero hdist i hk),
          div_self (hψ i k hk), one_mul, mul_one, mul_one]
  · rintro p ⟨hpdeg, hpeq⟩
    refine (Lagrange.eq_interpolate_iff r hinj).mp ⟨by simpa [hcard] using hpdeg, ?_⟩
    rintro ⟨i, k⟩ hmem; have hk : k < n i := by simpa [S] using hmem
    have h := hpeq i k hk
    change ((-1 : ℂ) ^ (k + 1) * p.eval (α i + k) * ψ (α i + k)) / D i k = c i k at h
    change p.eval (α i + k) = (-1 : ℂ) ^ (k + 1) * c i k * D i k / ψ (α i + k); rw [← h]
    calc p.eval (α i + k) = ((-1 : ℂ) ^ (k + 1)) ^ 2 * p.eval (α i + k) * (D i k / D i k) *
            (ψ (α i + k) / ψ (α i + k)) := by
          rw [hsq, div_self (pochhammerProd_residue_denom_ne_zero hdist i hk),
            div_self (hψ i k hk), one_mul, mul_one, mul_one]
      _ = _ := by ring

/-- **Contour evaluation of an interpolated Pochhammer representation**. -/
theorem contourIntegral_mul_div_pochhammerProd_eq_sum [DecidableEq ι] {α : ι → ℂ} {n : ι → ℕ}
    (hdist : ∀ i j, ∀ k₁ < n i, ∀ k₂ < n j, α i + k₁ = α j + k₂ → i = j ∧ k₁ = k₂)
    {U : Set ℂ} (hU : IsOpen U) {ψ K : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ U)
    (hK : DifferentiableOn ℂ K U) {p : ℂ[X]} {c : ι → ℕ → ℂ}
    (hc : ∀ i, ∀ k < n i,
      ((-1 : ℂ) ^ (k + 1) * p.eval (α i + k) * ψ (α i + k)) /
        ((k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
          ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k)) = c i k)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ uIcc a b, ∀ i, ∀ k < n i, γ t ≠ α i + k)
    (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    (hwind : ∀ i, ∀ k < n i, TauCeti.Contour.windingNumber γ a b (α i + k) = 1) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t * (p.eval (γ t) * ψ (γ t) * K (γ t) / pochhammerProd α n (γ t)) =
      ∑ i, ∑ k ∈ Finset.range (n i), c i k * K (α i + k) := by
  have hh : DifferentiableOn ℂ (fun t ↦ p.eval t * ψ t * K t) U :=
    (p.differentiableOn.mul hψ).mul hK
  rw [contourIntegral_div_pochhammerProd hdist hU hh hγ hγU hclosed hoff hnull hwind]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun k hk ↦ by
    rw [← hc i k (Finset.mem_range.mp hk)]; ring

/-- **Algebraic polynomial constancy criterion**. -/
theorem exists_eq_C_of_sum_residue_mul_div_pochhammerProd_eq_zero [DecidableEq ι]
    {α : ι → ℂ} {n : ι → ℕ}
    (hdist : ∀ i j, ∀ k₁ < n i, ∀ k₂ < n j, α i + k₁ = α j + k₂ → i = j ∧ k₁ = k₂)
    {p : ℂ[X]} (hp : p.degree < ((∑ i, n i : ℕ) : WithBot ℕ))
    (horth : ∀ q : ℂ[X], q.degree + 1 < ((∑ i, n i : ℕ) : WithBot ℕ) →
      ∑ i, ∑ k ∈ Finset.range (n i),
        ((-1 : ℂ) ^ (k + 1) * (p.eval (α i + k) * q.eval (α i + k))) /
          ((k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
            ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k)) = 0) :
    ∃ c : ℂ, p = C c := by
  set S : Finset (Σ _ : ι, ℕ) := Finset.univ.sigma fun i ↦ Finset.range (n i)
  set node : (Σ _ : ι, ℕ) → ℂ := fun q ↦ α q.1 + q.2
  have hcard : S.card = ∑ i, n i := by simp [S]
  by_cases hle1 : S.card ≤ 1
  · refine ⟨p.coeff 0, eq_C_of_degree_le_zero ?_⟩
    rw [← hcard] at hp; by_cases hp0 : p = 0
    · rw [hp0, degree_zero]; exact bot_le
    · rw [degree_eq_natDegree hp0] at hp ⊢
      exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ ((WithBot.coe_lt_coe.mp hp).trans_le hle1))
  · push Not at hle1; obtain ⟨x₀, hx₀⟩ : S.Nonempty := card_pos.mp (by omega)
    have hconst : ∀ x₁ ∈ S, p.eval (node x₁) = p.eval (node x₀) := by
      intro x₁ hx₁; by_cases hx : x₁ = x₀
      · rw [hx]
      · set T : Finset (Σ _ : ι, ℕ) := (S.erase x₀).erase x₁
        set q : ℂ[X] := ∏ y ∈ T, (X - C (node y))
        have hTcard : T.card = S.card - 2 := by
          rw [card_erase_of_mem (Finset.mem_erase.mpr ⟨hx, hx₁⟩), card_erase_of_mem hx₀,
            Nat.sub_sub]
        have hqdeg : q.degree + 1 < ((∑ i, n i : ℕ) : WithBot ℕ) := by
          have hmon : q.Monic := monic_prod_of_monic _ _ fun y _ ↦ monic_X_sub_C (node y)
          rw [degree_eq_natDegree hmon.ne_zero, show q.natDegree = T.card by simp [q], hTcard,
            ← hcard]
          exact_mod_cast (by omega : S.card - 2 + 1 < S.card)
        have hsum0 := horth q hqdeg
        rw [sum_pochhammerProd_residue_eq_lagrange_sum α n (fun z ↦ p.eval z * q.eval z)] at hsum0
        have hlsum : ∑ x ∈ S, (p.eval (node x) * q.eval (node x)) /
            ∏ y ∈ S.erase x, (node x - node y) = 0 :=
          (mul_eq_zero.mp hsum0).resolve_left (pow_ne_zero _ (by norm_num))
        have hsplit : ∑ x ∈ S, (p.eval (node x) * q.eval (node x)) /
              ∏ y ∈ S.erase x, (node x - node y) =
            (p.eval (node x₀) * q.eval (node x₀)) / ∏ y ∈ S.erase x₀, (node x₀ - node y) +
            (p.eval (node x₁) * q.eval (node x₁)) / ∏ y ∈ S.erase x₁, (node x₁ - node y) := by
          rw [← add_sum_erase _ _ hx₀, ← add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx, hx₁⟩),
            sum_eq_zero fun x hxT ↦ by
              rw [show q.eval (node x) = 0 by rw [eval_prod]; exact prod_eq_zero hxT (by simp),
                mul_zero, zero_div], add_zero]
        have hprod0 : ∏ y ∈ S.erase x₀, (node x₀ - node y) =
            (node x₀ - node x₁) * q.eval (node x₀) := by
          rw [← mul_prod_erase (S.erase x₀) (fun y ↦ node x₀ - node y)
              (Finset.mem_erase.mpr ⟨hx, hx₁⟩), eval_prod]
          exact congrArg _ (prod_congr rfl fun y _ ↦ by simp)
        have hprod1 : ∏ y ∈ S.erase x₁, (node x₁ - node y) =
            (node x₁ - node x₀) * q.eval (node x₁) := by
          rw [← mul_prod_erase (S.erase x₁) (fun y ↦ node x₁ - node y)
              (Finset.mem_erase.mpr ⟨Ne.symm hx, hx₀⟩), erase_right_comm, eval_prod]
          exact congrArg _ (prod_congr rfl fun y _ ↦ by simp)
        have hinj := injOn_sigma_poles hdist
        have hq0ne : q.eval (node x₀) ≠ 0 := by
          rw [eval_prod, prod_ne_zero_iff]; intro y hy hsub
          exact (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
            (hinj (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2 hx₀
              (sub_eq_zero.mp (by simpa using hsub)).symm)
        have hq1ne : q.eval (node x₁) ≠ 0 := by
          rw [eval_prod, prod_ne_zero_iff]; intro y hy hsub
          exact (Finset.mem_erase.mp hy).1
            (hinj (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2 hx₁
              (sub_eq_zero.mp (by simpa using hsub)).symm)
        have hne01 : node x₀ - node x₁ ≠ 0 :=
          sub_ne_zero.mpr fun heq ↦ hx (hinj hx₁ hx₀ heq.symm)
        have hne10 : node x₁ - node x₀ ≠ 0 := fun h ↦ hne01 (by linear_combination -h)
        rw [hsplit, hprod0, hprod1,
          show p.eval (node x₀) * q.eval (node x₀) / ((node x₀ - node x₁) * q.eval (node x₀)) =
            p.eval (node x₀) / (node x₀ - node x₁) by field_simp [hq0ne, hne01],
          show p.eval (node x₁) * q.eval (node x₁) / ((node x₁ - node x₀) * q.eval (node x₁)) =
            -(p.eval (node x₁) / (node x₀ - node x₁)) by field_simp [hq1ne, hne01, hne10]; ring,
          ← sub_eq_add_neg, ← sub_div] at hlsum
        exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hlsum).resolve_right hne01)).symm
    refine ⟨p.eval (node x₀), sub_eq_zero.mp ?_⟩
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero S (injOn_sigma_poles hdist) ?_ fun x hx ↦ ?_
    · have hpos : (0 : WithBot ℕ) < ((∑ i, n i : ℕ) : WithBot ℕ) :=
        WithBot.coe_lt_coe.mpr (hcard ▸ (by omega : 0 < S.card))
      rw [hcard]; exact (degree_sub_le _ _).trans_lt (max_lt hp (degree_C_le.trans_lt hpos))
    · rw [eval_sub, eval_C, hconst x hx, sub_self]

/-- **Contour-integral polynomial constancy criterion**. -/
theorem exists_eq_C_of_contourIntegral_mul_div_pochhammerProd_eq_zero
    {α : ι → ℂ} {n : ι → ℕ}
    (hdist : ∀ i j, ∀ k₁ < n i, ∀ k₂ < n j, α i + k₁ = α j + k₂ → i = j ∧ k₁ = k₂)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ uIcc a b, ∀ i, ∀ k < n i, γ t ≠ α i + k)
    (hwind : ∀ i, ∀ k < n i, TauCeti.Contour.windingNumber γ a b (α i + k) = 1)
    {p : ℂ[X]} (hp : p.degree < ((∑ i, n i : ℕ) : WithBot ℕ))
    (horth : ∀ q : ℂ[X], q.degree + 1 < ((∑ i, n i : ℕ) : WithBot ℕ) →
      ∫ t in a..b, deriv γ t * (p.eval (γ t) * q.eval (γ t) / pochhammerProd α n (γ t)) = 0) :
    ∃ c : ℂ, p = C c := by
  classical
  refine exists_eq_C_of_sum_residue_mul_div_pochhammerProd_eq_zero hdist hp fun q hq ↦ ?_
  have hnull : TauCeti.Contour.IsNullHomologous γ a b Set.univ :=
    TauCeti.Contour.isNullHomologous_iff.mpr fun _ hw ↦ absurd (Set.mem_univ _) hw
  have hdiff : DifferentiableOn ℂ (fun t ↦ p.eval t * q.eval t) Set.univ :=
    p.differentiableOn.mul q.differentiableOn
  rw [← contourIntegral_div_pochhammerProd hdist isOpen_univ hdiff hγ (fun _ _ ↦ Set.mem_univ _)
    hclosed hoff hnull hwind, horth q hq, mul_zero]

/-- **Algebraic top-coefficient residue sum**. -/
theorem sum_residue_eval_div_pochhammerProd [DecidableEq ι] {α : ι → ℂ} {n : ι → ℕ}
    (hdist : ∀ i j, ∀ k₁ < n i, ∀ k₂ < n j, α i + k₁ = α j + k₂ → i = j ∧ k₁ = k₂)
    {q : ℂ[X]} (hq : q.degree < ((∑ i, n i : ℕ) : WithBot ℕ)) :
    ∑ i, ∑ k ∈ Finset.range (n i),
        ((-1 : ℂ) ^ (k + 1) * q.eval (α i + k)) /
          ((k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
            ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k)) =
      (-1 : ℂ) ^ (∑ i, n i) * q.coeff ((∑ i, n i) - 1) := by
  set S : Finset (Σ _ : ι, ℕ) := Finset.univ.sigma fun i ↦ Finset.range (n i)
  have hcard : S.card = ∑ i, n i := by simp [S]
  rw [sum_pochhammerProd_residue_eq_lagrange_sum α n q.eval, ← hcard,
    Lagrange.coeff_eq_sum (injOn_sigma_poles hdist) (by simpa [hcard] using hq)]

/-- **Contour integral of `q(t) / pochhammerProd α n t`** for `q.degree < ∑ i, n i`. -/
theorem contourIntegral_eval_div_pochhammerProd {α : ι → ℂ} {n : ι → ℕ}
    (hdist : ∀ i j, ∀ k₁ < n i, ∀ k₂ < n j, α i + k₁ = α j + k₂ → i = j ∧ k₁ = k₂)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ uIcc a b, ∀ i, ∀ k < n i, γ t ≠ α i + k)
    (hwind : ∀ i, ∀ k < n i, TauCeti.Contour.windingNumber γ a b (α i + k) = 1)
    {q : ℂ[X]} (hq : q.degree < ((∑ i, n i : ℕ) : WithBot ℕ)) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t * (q.eval (γ t) / pochhammerProd α n (γ t)) =
      (-1 : ℂ) ^ (∑ i, n i) * q.coeff ((∑ i, n i) - 1) := by
  classical
  have hnull : TauCeti.Contour.IsNullHomologous γ a b Set.univ :=
    TauCeti.Contour.isNullHomologous_iff.mpr fun _ hw ↦ absurd (Set.mem_univ _) hw
  rw [contourIntegral_div_pochhammerProd hdist isOpen_univ q.differentiableOn
    hγ (fun _ _ ↦ Set.mem_univ _) hclosed hoff hnull hwind]
  exact sum_residue_eval_div_pochhammerProd hdist hq

/-- **Monic normalization contour integral**. -/
theorem contourIntegral_monic_div_pochhammerProd {α : ι → ℂ} {n : ι → ℕ}
    (hdist : ∀ i j, ∀ k₁ < n i, ∀ k₂ < n j, α i + k₁ = α j + k₂ → i = j ∧ k₁ = k₂)
    (hn : 1 ≤ ∑ i, n i) {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hclosed : γ a = γ b) (hoff : ∀ t ∈ uIcc a b, ∀ i, ∀ k < n i, γ t ≠ α i + k)
    (hwind : ∀ i, ∀ k < n i, TauCeti.Contour.windingNumber γ a b (α i + k) = 1)
    {q : ℂ[X]} (hqm : q.Monic) (hqdeg : q.natDegree = (∑ i, n i) - 1) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t * (q.eval (γ t) / pochhammerProd α n (γ t)) =
      (-1 : ℂ) ^ (∑ i, n i) := by
  have hqlt : q.degree < ((∑ i, n i : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hqm.ne_zero, hqdeg]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (by omega) Nat.one_pos)
  rw [contourIntegral_eval_div_pochhammerProd hdist hγ hclosed hoff hwind hqlt,
    ← hqdeg, ← leadingCoeff, hqm.leadingCoeff, mul_one]

/-- **Algebraic exterior simple-pole residue sum**. -/
theorem sum_residue_eval_div_sub_mul_pochhammerProd [DecidableEq ι] {α : ι → ℂ} {n : ι → ℕ}
    (hdist : ∀ i j, ∀ k₁ < n i, ∀ k₂ < n j, α i + k₁ = α j + k₂ → i = j ∧ k₁ = k₂)
    {z₀ : ℂ} (hz₀ : ∀ i, ∀ k < n i, z₀ ≠ α i + k)
    {q : ℂ[X]} (hq : q.degree < ((∑ i, n i : ℕ) : WithBot ℕ)) :
    ∑ i, ∑ k ∈ Finset.range (n i),
        ((-1 : ℂ) ^ (k + 1) * (q.eval (α i + k) / (α i + k - z₀))) /
          ((k.factorial : ℂ) * ((n i - 1 - k).factorial : ℂ) *
            ∏ j ∈ Finset.univ.erase i, (ascPochhammer ℂ (n j)).eval (α j - α i - k)) =
      -q.eval z₀ / pochhammerProd α n z₀ := by
  set S : Finset (Σ _ : ι, ℕ) := Finset.univ.sigma fun i ↦ Finset.range (n i)
  set node : (Σ _ : ι, ℕ) → ℂ := fun p ↦ α p.1 + p.2
  set S' : Finset (Option (Σ _ : ι, ℕ)) := insert none (S.map ⟨some, Option.some_injective _⟩)
  set node' : Option (Σ _ : ι, ℕ) → ℂ := Option.elim' z₀ node
  have hcard : S.card = ∑ i, n i := by simp [S]
  have hnone_notMem : (none : Option (Σ _ : ι, ℕ)) ∉ S.map ⟨some, Option.some_injective _⟩ := by
    simp
  have hcard' : S'.card = (∑ i, n i) + 1 := by
    rw [card_insert_of_notMem hnone_notMem, card_map, hcard]
  have hinj' : Set.InjOn node' S' := by
    rintro a ha b hb heq; rcases a with _ | p <;> rcases b with _ | r
    · rfl
    · exact absurd heq (hz₀ r.1 r.2 (by simpa [S, S'] using hb))
    · exact absurd heq.symm (hz₀ p.1 p.2 (by simpa [S, S'] using ha))
    · have hpS : p ∈ (S : Set (Σ _ : ι, ℕ)) := by
        simpa [S', Finset.mem_coe, Finset.mem_insert, Finset.mem_map] using ha
      have hrS : r ∈ (S : Set (Σ _ : ι, ℕ)) := by
        simpa [S', Finset.mem_coe, Finset.mem_insert, Finset.mem_map] using hb
      exact congrArg some (injOn_sigma_poles hdist hpS hrS heq)
  have hqlt' : q.degree < (S'.card : WithBot ℕ) := by
    rw [hcard']; exact hq.trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  have hlag := Lagrange.coeff_eq_sum hinj' hqlt'
  rw [show q.coeff (S'.card - 1) = 0 by
    rw [hcard', Nat.add_sub_cancel]; exact coeff_eq_zero_of_degree_lt hq] at hlag
  have hsplit : ∑ x ∈ S', q.eval (node' x) / ∏ y ∈ S'.erase x, (node' x - node' y) =
      q.eval z₀ / ∏ p ∈ S, (z₀ - node p) +
        ∑ p ∈ S, (q.eval (node p) / (node p - z₀)) / ∏ r ∈ S.erase p, (node p - node r) := by
    rw [sum_insert hnone_notMem, sum_map]; congr 1
    · rw [erase_insert hnone_notMem, prod_map]; rfl
    · refine sum_congr rfl fun p _ ↦ ?_
      change q.eval (node' (some p)) / ∏ y ∈ S'.erase (some p), (node' (some p) - node' y) = _
      have hnerase : S'.erase (some p) =
          insert none ((S.erase p).map ⟨some, Option.some_injective _⟩) := by
        ext x; rcases x with _ | r <;> simp [S', eq_comm]
      have hnone' : (none : Option (Σ _ : ι, ℕ)) ∉
          (S.erase p).map ⟨some, Option.some_injective _⟩ := by simp
      rw [hnerase, prod_insert hnone', prod_map]
      change q.eval (node p) / ((node p - z₀) * ∏ r ∈ S.erase p, (node p - node r)) = _
      rw [div_div]
  rw [hsplit] at hlag
  have hmul := congrArg (fun x : ℂ ↦ (-1 : ℂ) ^ (∑ i, n i) * x) hlag.symm
  rw [mul_zero, mul_add] at hmul
  have hpoch_flip : ∏ p ∈ S, (z₀ - node p) = (-1 : ℂ) ^ (∑ i, n i) * pochhammerProd α n z₀ := by
    rw [pochhammerProd_eq_prod_prod,
      ← Finset.prod_sigma (s := Finset.univ) (t := fun i ↦ Finset.range (n i))
        (f := fun p : Σ _ : ι, ℕ ↦ α p.1 + p.2 - z₀), ← hcard, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ ↦ by dsimp only [node]; ring
  rw [show (-1 : ℂ) ^ (∑ i, n i) * (q.eval z₀ / ∏ p ∈ S, (z₀ - node p)) =
        q.eval z₀ / pochhammerProd α n z₀ by
      rw [hpoch_flip, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))],
    ← sum_pochhammerProd_residue_eq_lagrange_sum α n (fun t ↦ q.eval t / (t - z₀))] at hmul
  linear_combination (norm := ring) hmul

/-- **Exterior simple-pole normalization contour integral**. -/
theorem contourIntegral_eval_div_sub_mul_pochhammerProd {α : ι → ℂ} {n : ι → ℕ}
    (hdist : ∀ i j, ∀ k₁ < n i, ∀ k₂ < n j, α i + k₁ = α j + k₂ → i = j ∧ k₁ = k₂)
    {z₀ : ℂ} (hz₀ : ∀ i, ∀ k < n i, z₀ ≠ α i + k)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hoff : ∀ t ∈ uIcc a b, ∀ i, ∀ k < n i, γ t ≠ α i + k)
    (hoff₀ : ∀ t ∈ uIcc a b, γ t ≠ z₀)
    (hwind : ∀ i, ∀ k < n i, TauCeti.Contour.windingNumber γ a b (α i + k) = 1)
    (hwind₀ : TauCeti.Contour.windingNumber γ a b z₀ = 0)
    {q : ℂ[X]} (hq : q.degree < ((∑ i, n i : ℕ) : WithBot ℕ)) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t * (q.eval (γ t) / ((γ t - z₀) * pochhammerProd α n (γ t))) =
      -q.eval z₀ / pochhammerProd α n z₀ := by
  classical
  have hh : DifferentiableOn ℂ (fun t ↦ q.eval t / (t - z₀)) {z₀}ᶜ :=
    q.differentiableOn.div (differentiableOn_id.sub (differentiableOn_const z₀))
      fun t ht ↦ sub_ne_zero.mpr ht
  have hnull : TauCeti.Contour.IsNullHomologous γ a b {z₀}ᶜ :=
    TauCeti.Contour.isNullHomologous_iff.mpr fun w hw ↦ by
      simp only [mem_compl_iff, mem_singleton_iff, not_not] at hw; exact hw ▸ hwind₀
  rw [show (∫ t in a..b, deriv γ t * (q.eval (γ t) / ((γ t - z₀) * pochhammerProd α n (γ t)))) =
        ∫ t in a..b, deriv γ t * ((q.eval (γ t) / (γ t - z₀)) / pochhammerProd α n (γ t)) from
      intervalIntegral.integral_congr fun t _ ↦ by rw [div_div],
    contourIntegral_div_pochhammerProd hdist isOpen_compl_singleton hh hγ hoff₀ hclosed hoff hnull
      hwind]
  exact sum_residue_eval_div_sub_mul_pochhammerProd hdist hz₀ hq

end PochhammerContourCalculus

/-! ### Section 6: Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private def witnessWeightsQ : Fin 2 → ℚ → ℚ := ![fun _ ↦ 1, fun x ↦ x + 1]

private def witnessWeightsR : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x]

private lemma monic_and_natDegree_quad {K : Type*} [Field K] (b c : K) :
    (X ^ 2 + C b * X + C c).Monic ∧ (X ^ 2 + C b * X + C c).natDegree = 2 := by
  have hlt : (C b * X + C c).degree < (2 : WithBot ℕ) :=
    (degree_add_le _ _).trans_lt (max_lt
      ((degree_C_mul_X_le b).trans_lt (by norm_num)) (degree_C_le.trans_lt (by norm_num)))
  exact ⟨by rw [add_assoc]; exact (monic_X_pow 2).add_of_left (by simpa [degree_X_pow] using hlt),
    natDegree_eq_of_degree_eq_some (by
      rw [add_assoc, degree_add_eq_left_of_degree_lt (by simpa [degree_X_pow] using hlt),
        degree_X_pow])⟩

private lemma integral_Icc_zero_one_pow (k : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, x ^ k = ((k : ℝ) + 1)⁻¹ := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), integral_pow]
  norm_num [div_eq_mul_inv]

/-- Positive `[Nontrivial]` witness for `IsDiscreteMultipleOrthogonalTypeII` over `ℚ`, `Fin 2`. -/
theorem exists_isDiscreteMultipleOrthogonalTypeII :
    ∃ (Δ : Finset ℚ) (w : Fin 2 → ℚ → ℚ) (n : Fin 2 → ℕ) (B : ℚ[X]),
      IsDiscreteMultipleOrthogonalTypeII Δ w n B := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_quad (-2 : ℚ) (1 / 3 : ℚ)
  refine ⟨{0, 1, 2}, witnessWeightsQ, ![1, 1], X ^ 2 + C (-2) * X + C (1 / 3),
    hmon, by simpa [Fin.sum_univ_two] using hdeg, fun i j hj ↦ ?_⟩
  fin_cases i <;> · have hj0 : j = 0 := by simpa using hj
                    subst hj0; simp [witnessWeightsQ]; norm_num

/-- Negative `[Nontrivial]` witness for `IsDiscreteMultipleOrthogonalTypeII` over `ℚ`, `Fin 2`. -/
theorem exists_not_isDiscreteMultipleOrthogonalTypeII :
    ∃ (Δ : Finset ℚ) (w : Fin 2 → ℚ → ℚ) (n : Fin 2 → ℕ) (B : ℚ[X]),
      ¬ IsDiscreteMultipleOrthogonalTypeII Δ w n B := by
  refine ⟨{0, 1, 2}, witnessWeightsQ, ![1, 1], X ^ 2, fun h ↦ ?_⟩
  have h0 := h.2.2 0 0 (by simp); simp [witnessWeightsQ] at h0; norm_num at h0

/-- Positive `[Nontrivial]` witness for `IsDiscreteMultipleOrthogonalTypeI` over `ℚ`, `Fin 2`. -/
theorem exists_isDiscreteMultipleOrthogonalTypeI :
    ∃ (Δ : Finset ℚ) (w : Fin 2 → ℚ → ℚ) (n : Fin 2 → ℕ) (A : Fin 2 → ℚ[X]),
      IsDiscreteMultipleOrthogonalTypeI Δ w n A := by
  refine ⟨{0, 1, 2}, witnessWeightsQ, ![1, 1], ![C (-1), C (1 / 2)],
    fun i ↦ by fin_cases i <;> exact degree_C_le.trans_lt (by norm_num), fun j hj ↦ ?_⟩
  have hsum : ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i = 2 := by simp [Fin.sum_univ_two]
  rw [hsum] at hj ⊢; interval_cases j <;> (simp [Fin.sum_univ_two, witnessWeightsQ]; norm_num)

/-- Negative `[Nontrivial]` witness for `IsDiscreteMultipleOrthogonalTypeI` over `ℚ`, `Fin 2`. -/
theorem exists_not_isDiscreteMultipleOrthogonalTypeI :
    ∃ (Δ : Finset ℚ) (w : Fin 2 → ℚ → ℚ) (n : Fin 2 → ℕ) (A : Fin 2 → ℚ[X]),
      ¬ IsDiscreteMultipleOrthogonalTypeI Δ w n A := by
  refine ⟨{0, 1, 2}, witnessWeightsQ, ![1, 1], ![0, 0], fun h ↦ ?_⟩
  have h1 := h.2 1 (by simp [Fin.sum_univ_two]); simp [Fin.sum_univ_two] at h1

private lemma witness_continuous_typeII_int (k : ℕ) (hk : k = 0 ∨ k = 1) :
    IntegrableOn (fun x : ℝ ↦ x ^ (k + 2) - x ^ (k + 1) + (1 / 6 : ℝ) * x ^ k) (Icc 0 1) ∧
      ∫ x in Icc (0 : ℝ) 1, (x ^ (k + 2) - x ^ (k + 1) + (1 / 6 : ℝ) * x ^ k) = 0 := by
  have hi2 : Integrable (fun x : ℝ ↦ x ^ (k + 2)) (volume.restrict (Icc 0 1)) :=
    (continuous_pow (k + 2)).continuousOn.integrableOn_Icc
  have hi1 : Integrable (fun x : ℝ ↦ x ^ (k + 1)) (volume.restrict (Icc 0 1)) :=
    (continuous_pow (k + 1)).continuousOn.integrableOn_Icc
  have hi0 : Integrable (fun x : ℝ ↦ (1 / 6 : ℝ) * x ^ k) (volume.restrict (Icc 0 1)) :=
    (continuous_const.mul (continuous_pow k)).continuousOn.integrableOn_Icc
  have hsub : Integrable (fun x : ℝ ↦ x ^ (k + 2) - x ^ (k + 1)) (volume.restrict (Icc 0 1)) :=
    hi2.sub hi1
  refine ⟨hsub.add hi0, ?_⟩
  rw [integral_add hsub hi0, integral_sub hi2 hi1, integral_const_mul,
    integral_Icc_zero_one_pow, integral_Icc_zero_one_pow, integral_Icc_zero_one_pow]
  rcases hk with rfl | rfl <;> norm_num

private lemma witness_continuous_typeII :
    IsContinuousMultipleOrthogonalTypeII (Icc (0 : ℝ) 1) witnessWeightsR ![1, 1]
      (X ^ 2 + C (-1) * X + C (1 / 6)) := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_quad (-1 : ℝ) (1 / 6 : ℝ)
  refine ⟨hmon, by simpa [Fin.sum_univ_two] using hdeg, fun i j hj ↦ ?_⟩
  fin_cases i
  · have hj0 : j = 0 := by simpa using hj
    subst hj0
    simpa only [show (fun x : ℝ ↦ x ^ 0 * (X ^ 2 + C (-1 : ℝ) * X + C (1 / 6)).eval x *
        witnessWeightsR ⟨0, by decide⟩ x) =
        fun x : ℝ ↦ x ^ (0 + 2) - x ^ (0 + 1) + (1 / 6 : ℝ) * x ^ 0 by
      ext x; simp [witnessWeightsR]; ring] using witness_continuous_typeII_int 0 (Or.inl rfl)
  · have hj0 : j = 0 := by simpa using hj
    subst hj0
    simpa only [show (fun x : ℝ ↦ x ^ 0 * (X ^ 2 + C (-1 : ℝ) * X + C (1 / 6)).eval x *
        witnessWeightsR ⟨1, by decide⟩ x) =
        fun x : ℝ ↦ x ^ (1 + 2) - x ^ (1 + 1) + (1 / 6 : ℝ) * x ^ 1 by
      ext x; simp [witnessWeightsR]; ring] using witness_continuous_typeII_int 1 (Or.inr rfl)

private lemma witness_continuous_typeI :
    IsContinuousMultipleOrthogonalTypeI (Icc (0 : ℝ) 1) witnessWeightsR ![1, 1]
      ![C (-6), C 12] := by
  refine ⟨fun i ↦ by fin_cases i <;> exact degree_C_le.trans_lt (by norm_num), fun j hj ↦ ?_⟩
  have hsum : ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i = 2 := by simp [Fin.sum_univ_two]
  rw [hsum] at hj ⊢; refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · rw [show (fun x : ℝ ↦ x ^ j * (![C (-6 : ℝ), C 12] ⟨0, by decide⟩).eval x *
          witnessWeightsR ⟨0, by decide⟩ x) = fun x : ℝ ↦ (-6 : ℝ) * x ^ j by
        ext x; simp [witnessWeightsR]; ring]
      exact (continuous_const.mul (continuous_pow j)).continuousOn.integrableOn_Icc
    · rw [show (fun x : ℝ ↦ x ^ j * (![C (-6 : ℝ), C 12] ⟨1, by decide⟩).eval x *
          witnessWeightsR ⟨1, by decide⟩ x) = fun x : ℝ ↦ (12 : ℝ) * x ^ (j + 1) by
        ext x; simp [witnessWeightsR]; ring]
      exact (continuous_const.mul (continuous_pow (j + 1))).continuousOn.integrableOn_Icc
  · have hI : ∀ k : ℕ, (∫ x in Icc (0 : ℝ) 1, x ^ k * (C (-6 : ℝ)).eval x * witnessWeightsR 0 x) =
        -6 * ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      rw [show (fun x : ℝ ↦ x ^ k * (C (-6 : ℝ)).eval x * witnessWeightsR 0 x) =
          fun x ↦ (-6 : ℝ) * x ^ k by ext x; simp [witnessWeightsR]; ring,
        integral_const_mul, integral_Icc_zero_one_pow]
    have hJ : ∀ k : ℕ, (∫ x in Icc (0 : ℝ) 1, x ^ k * (C (12 : ℝ)).eval x * witnessWeightsR 1 x) =
        12 * ((k + 1 : ℕ) + 1 : ℝ)⁻¹ := fun k ↦ by
      rw [show (fun x : ℝ ↦ x ^ k * (C (12 : ℝ)).eval x * witnessWeightsR 1 x) =
          fun x ↦ (12 : ℝ) * x ^ (k + 1) by ext x; simp [witnessWeightsR]; ring,
        integral_const_mul, integral_Icc_zero_one_pow]
    interval_cases j <;>
      · rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hI, hJ]
        norm_num

/-- Positive `[Nontrivial]` witness for `IsContinuousMultipleOrthogonalTypeII` (`Fin 2`). -/
theorem exists_isContinuousMultipleOrthogonalTypeII :
    ∃ (Δ : Set ℝ) (w : Fin 2 → ℝ → ℝ) (n : Fin 2 → ℕ) (B : ℝ[X]),
      IsContinuousMultipleOrthogonalTypeII Δ w n B :=
  ⟨Icc 0 1, witnessWeightsR, ![1, 1], X ^ 2 + C (-1) * X + C (1 / 6), witness_continuous_typeII⟩

/-- Negative `[Nontrivial]` witness for `IsContinuousMultipleOrthogonalTypeII` (`Fin 2`). -/
theorem exists_not_isContinuousMultipleOrthogonalTypeII :
    ∃ (Δ : Set ℝ) (w : Fin 2 → ℝ → ℝ) (n : Fin 2 → ℕ) (B : ℝ[X]),
      ¬ IsContinuousMultipleOrthogonalTypeII Δ w n B := by
  refine ⟨Icc 0 1, witnessWeightsR, ![1, 1], X ^ 2, fun h ↦ ?_⟩
  have h0 := (h.2.2 0 0 (by simp)).2
  rw [show (fun x : ℝ ↦ x ^ 0 * (X ^ 2 : ℝ[X]).eval x * witnessWeightsR 0 x) = fun x : ℝ ↦ x ^ 2 by
    ext x; simp [witnessWeightsR], integral_Icc_zero_one_pow 2] at h0; norm_num at h0

/-- Positive `[Nontrivial]` witness for `IsContinuousMultipleOrthogonalTypeI` (`Fin 2`). -/
theorem exists_isContinuousMultipleOrthogonalTypeI :
    ∃ (Δ : Set ℝ) (w : Fin 2 → ℝ → ℝ) (n : Fin 2 → ℕ) (A : Fin 2 → ℝ[X]),
      IsContinuousMultipleOrthogonalTypeI Δ w n A :=
  ⟨Icc 0 1, witnessWeightsR, ![1, 1], ![C (-6), C 12], witness_continuous_typeI⟩

/-- Negative `[Nontrivial]` witness for `IsContinuousMultipleOrthogonalTypeI` (`Fin 2`). -/
theorem exists_not_isContinuousMultipleOrthogonalTypeI :
    ∃ (Δ : Set ℝ) (w : Fin 2 → ℝ → ℝ) (n : Fin 2 → ℕ) (A : Fin 2 → ℝ[X]),
      ¬ IsContinuousMultipleOrthogonalTypeI Δ w n A := by
  refine ⟨Icc 0 1, witnessWeightsR, ![1, 1], ![0, 0], fun h ↦ ?_⟩
  have h1 := (h.2 1 (by simp [Fin.sum_univ_two])).2; simp [Fin.sum_univ_two] at h1

private lemma witnessWeightsR_aemeasurable (i : Fin 2) :
    AEMeasurable (witnessWeightsR i) (volume.restrict (Icc (0 : ℝ) 1)) := by
  fin_cases i <;> [exact measurable_const.aemeasurable; exact measurable_id.aemeasurable]

private lemma witnessWeightsR_nonneg (i : Fin 2) :
    ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), 0 ≤ witnessWeightsR i x := by
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun x hx ↦ ?_
  fin_cases i <;> [norm_num [witnessWeightsR]; exact hx.1]

/-- Positive `[Nontrivial]` witness for `IsMultipleOrthogonalTypeII` (`Fin 2`). -/
theorem exists_isMultipleOrthogonalTypeII :
    ∃ (μ : Fin 2 → Measure ℝ) (n : Fin 2 → ℕ) (B : ℝ[X]), IsMultipleOrthogonalTypeII μ n B :=
  ⟨fun i ↦ (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      fun x ↦ ENNReal.ofReal (witnessWeightsR i x), ![1, 1], X ^ 2 + C (-1) * X + C (1 / 6),
    (isContinuousMultipleOrthogonalTypeII_iff_measure witnessWeightsR_aemeasurable
      witnessWeightsR_nonneg).mp witness_continuous_typeII⟩

/-- Negative `[Nontrivial]` witness for `IsMultipleOrthogonalTypeII` (`Fin 2`). -/
theorem exists_not_isMultipleOrthogonalTypeII :
    ∃ (μ : Fin 2 → Measure ℝ) (n : Fin 2 → ℕ) (B : ℝ[X]), ¬ IsMultipleOrthogonalTypeII μ n B := by
  refine ⟨fun i ↦ (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      fun x ↦ ENNReal.ofReal (witnessWeightsR i x), ![1, 1], X ^ 2, fun h ↦ ?_⟩
  have h0 := ((isContinuousMultipleOrthogonalTypeII_iff_measure witnessWeightsR_aemeasurable
    witnessWeightsR_nonneg).mpr h |>.2.2 0 0 (by simp)).2
  rw [show (fun x : ℝ ↦ x ^ 0 * (X ^ 2 : ℝ[X]).eval x * witnessWeightsR 0 x) = fun x : ℝ ↦ x ^ 2 by
    ext x; simp [witnessWeightsR], integral_Icc_zero_one_pow 2] at h0; norm_num at h0

/-- Positive `[Nontrivial]` witness for `IsMultipleOrthogonalTypeI` (`Fin 2`). -/
theorem exists_isMultipleOrthogonalTypeI :
    ∃ (μ : Fin 2 → Measure ℝ) (n : Fin 2 → ℕ) (A : Fin 2 → ℝ[X]), IsMultipleOrthogonalTypeI μ n A :=
  ⟨fun i ↦ (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      fun x ↦ ENNReal.ofReal (witnessWeightsR i x), ![1, 1], ![C (-6), C 12],
    (isContinuousMultipleOrthogonalTypeI_iff_measure witnessWeightsR_aemeasurable
      witnessWeightsR_nonneg).mp witness_continuous_typeI⟩

/-- Negative `[Nontrivial]` witness for `IsMultipleOrthogonalTypeI` (`Fin 2`). -/
theorem exists_not_isMultipleOrthogonalTypeI :
    ∃ (μ : Fin 2 → Measure ℝ) (n : Fin 2 → ℕ) (A : Fin 2 → ℝ[X]),
      ¬ IsMultipleOrthogonalTypeI μ n A := by
  refine ⟨fun i ↦ (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      fun x ↦ ENNReal.ofReal (witnessWeightsR i x), ![1, 1], ![0, 0], fun h ↦ ?_⟩
  have h1 := ((isContinuousMultipleOrthogonalTypeI_iff_measure witnessWeightsR_aemeasurable
    witnessWeightsR_nonneg).mpr h |>.2 1 (by simp [Fin.sum_univ_two])).2
  simp [Fin.sum_univ_two] at h1

end Witnesses

end Polynomial
