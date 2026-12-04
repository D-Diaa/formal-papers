/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.VirtualDimension
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Genus-Zero K-Theoretic Correlators and Formal Lagrange Inversion

This module formalizes genus-zero ordinary K-theoretic correlators of a point on
$\overline{\mathcal{M}}_{0, n}$, the genus-zero K-theoretic descendant potential and its exact
string PDE, and formal Lagrange--Bürmann inversion over nilpotent ideals in commutative
$\mathbb{Q}$-algebras. All declarations are proved under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.genusZeroKCorrelator`: the genus-zero K-theoretic multinomial
  correlator $\langle (L_1 - 1)^{k_1}, \dots, (L_n - 1)^{k_n} \rangle_{0, n} \in \mathbb{N}$.
* `PaperLib.AlgebraicGeometry.genusZeroKPotential`: the multivariate formal power series
  descendant potential $\mathcal{F}_0^K \in \mathbb{Q}[\![t_0, t_1, \dots]\!]$.
* `PaperLib.AlgebraicGeometry.borelSeries`: the Borel transform of a formal power series over a
  commutative $\mathbb{Q}$-algebra, dividing the $k$-th coefficient by $k!$.
* `PaperLib.AlgebraicGeometry.evalNilp`: truncated evaluation of a formal power series at a
  nilpotent element.
* `PaperLib.AlgebraicGeometry.lagrangeFixedPoint`: the $N$-fold Picard iterate solving
  $\tau = h|_N(\tau)$ over a nilpotent ideal $J$ with $J^N = \bot$.

## Main results

* `PaperLib.AlgebraicGeometry.genusZeroKCorrelator_pos_iff`,
  `PaperLib.AlgebraicGeometry.genusZeroKCorrelator_comp_equiv`,
  `PaperLib.AlgebraicGeometry.genusZeroKCorrelator_eq_psi_of_sum_eq`: selection rule,
  $S_n$-invariance, three-point normalization, and boundary agreement with
  `PaperLib.AlgebraicGeometry.genusZeroPsiCorrelator`.
* `PaperLib.AlgebraicGeometry.genusZeroKCorrelator_string`,
  `PaperLib.AlgebraicGeometry.eq_cast_genusZeroKCorrelator_of_string`: exact K-theoretic string
  equation and recursive uniqueness in any commutative semiring.
* `PaperLib.AlgebraicGeometry.coeff_genusZeroKPotential_eq_correlator_div`,
  `PaperLib.AlgebraicGeometry.coeff_pderiv_zero_genusZeroKPotential`: bridge between the
  descendant potential and correlators, and the exact K-theoretic genus-zero string PDE.
* `PaperLib.AlgebraicGeometry.lagrangeFixedPoint_eq`,
  `PaperLib.AlgebraicGeometry.lagrangeFixedPoint_unique`,
  `PaperLib.AlgebraicGeometry.lagrange_inversion_nilp`: fixed-point existence/uniqueness and the
  formal Lagrange--Bürmann inversion formula over nilpotent ideals via algebraic Laurent residues.

## References

* Y.-P. Lee, *Quantum K-theory, I: Foundations*, Duke Math. J. 121 (2004), 389–424.
  DOI: 10.1215/s0012-7094-04-12131-1.
* A. Givental, *On the WDVV equation in quantum K-theory*, Michigan Math. J. 48 (2000), 295–304.
  DOI: 10.1307/mmj/1030132720.
* I. M. Gessel, *A combinatorial proof of the multivariable Lagrange inversion formula*,
  J. Combin. Theory Ser. A 45 (1987), 178–195. DOI: 10.1016/0097-3165(87)90013-6.
* D. A. Cox and S. Katz, *Mirror Symmetry and Algebraic Geometry*, Mathematical Surveys and
  Monographs 68, AMS, 1999. DOI: 10.1090/surv/068.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Cambridge University Press, 1999.
  DOI: 10.1017/cbo9780511609589.

## Tags

quantum K-theory, genus-zero correlator, string equation, Lagrange inversion, formal power series
-/

public section

open Finset

namespace PaperLib.AlgebraicGeometry

/-! ### Genus-zero K-theoretic multinomial correlators -/

section GenusZeroKCorrelator

/-- The **genus-zero K-theoretic multinomial correlator**
`⟨(L_1 - 1)^{k_1}, ..., (L_n - 1)^{k_n}⟩_{0, n} ∈ ℕ` on `\overline{\mathcal{M}}_{0, n}`,
equal to `(n - 3)! / ((n - 3 - ∑ k_i)! * ∏ (k_i)!)` when `3 ≤ n` and `∑ k_i ≤ n - 3`,
and `0` otherwise. -/
@[expose]
def genusZeroKCorrelator {I : Type*} [Fintype I] (k : I → ℕ) : ℕ :=
  if 3 ≤ Fintype.card I ∧ ∑ i, k i ≤ Fintype.card I - 3 then
    Nat.multinomial Finset.univ (Option.elim' (Fintype.card I - 3 - ∑ i, k i) k)
  else 0

/-- Definitional unfolding of `genusZeroKCorrelator`. -/
lemma genusZeroKCorrelator_def {I : Type*} [Fintype I] (k : I → ℕ) :
    genusZeroKCorrelator k =
      if 3 ≤ Fintype.card I ∧ ∑ i, k i ≤ Fintype.card I - 3 then
        Nat.multinomial Finset.univ (Option.elim' (Fintype.card I - 3 - ∑ i, k i) k)
      else 0 := rfl

@[simp, grind =]
theorem genusZeroKCorrelator_eq_zero_of_lt_three {I : Type*} [Fintype I]
    (hI : Fintype.card I < 3) (k : I → ℕ) : genusZeroKCorrelator k = 0 := by
  rw [genusZeroKCorrelator_def, ite_eq_right]; intro h; omega

@[simp, grind =]
theorem genusZeroKCorrelator_eq_zero_of_sum_gt {I : Type*} [Fintype I] {k : I → ℕ}
    (hsum : Fintype.card I - 3 < ∑ i, k i) : genusZeroKCorrelator k = 0 := by
  rw [genusZeroKCorrelator_def, ite_eq_right]; intro h; omega

/-- Multinomial evaluation of `genusZeroKCorrelator` in the active range. -/
theorem genusZeroKCorrelator_of_le {I : Type*} [Fintype I] {k : I → ℕ}
    (hI : 3 ≤ Fintype.card I) (hsum : ∑ i, k i ≤ Fintype.card I - 3) :
    genusZeroKCorrelator k =
      Nat.multinomial Finset.univ (Option.elim' (Fintype.card I - 3 - ∑ i, k i) k) := by
  rw [genusZeroKCorrelator_def, ite_eq_left ⟨hI, hsum⟩]

/-- Strict positivity characterization of `genusZeroKCorrelator`. -/
@[simp, grind =]
theorem genusZeroKCorrelator_pos_iff {I : Type*} [Fintype I] {k : I → ℕ} :
    0 < genusZeroKCorrelator k ↔ 3 ≤ Fintype.card I ∧ ∑ i, k i ≤ Fintype.card I - 3 := by
  rw [genusZeroKCorrelator_def]; split_ifs with h
  · exact iff_of_true (Nat.multinomial_pos Finset.univ _) h
  · exact iff_of_false (Nat.lt_irrefl 0) h

/-- Vanishing characterization of `genusZeroKCorrelator`. -/
theorem genusZeroKCorrelator_eq_zero_iff {I : Type*} [Fintype I] {k : I → ℕ} :
    genusZeroKCorrelator k = 0 ↔ Fintype.card I < 3 ∨ Fintype.card I - 3 < ∑ i, k i := by
  constructor
  · intro h
    by_cases hI : Fintype.card I < 3
    · exact Or.inl hI
    · refine Or.inr ?_
      by_contra hle
      have hpos : 0 < genusZeroKCorrelator k :=
        genusZeroKCorrelator_pos_iff.mpr ⟨by omega, by omega⟩
      omega
  · rintro (hI | hsum)
    · exact genusZeroKCorrelator_eq_zero_of_lt_three hI k
    · exact genusZeroKCorrelator_eq_zero_of_sum_gt hsum

/-- Clearing factorial denominators:
`(n - 3 - ∑ k_i)! * (∏ (k_i)!) * genusZeroKCorrelator k = (n - 3)!`. -/
theorem prod_factorial_mul_genusZeroKCorrelator {I : Type*} [Fintype I] {k : I → ℕ}
    (hI : 3 ≤ Fintype.card I) (hsum : ∑ i, k i ≤ Fintype.card I - 3) :
    (Fintype.card I - 3 - ∑ i, k i).factorial * (∏ i : I, (k i).factorial) *
      genusZeroKCorrelator k = (Fintype.card I - 3).factorial := by
  rw [genusZeroKCorrelator_of_le hI hsum]
  have hspec := Nat.multinomial_spec Finset.univ (Option.elim' (Fintype.card I - 3 - ∑ i, k i) k)
  rw [show ∏ x : Option I, (Option.elim' (Fintype.card I - 3 - ∑ i, k i) k x).factorial =
        (Fintype.card I - 3 - ∑ i, k i).factorial * ∏ i : I, (k i).factorial by
      simp [Fintype.prod_option],
    show ∑ x : Option I, Option.elim' (Fintype.card I - 3 - ∑ i, k i) k x =
        Fintype.card I - 3 by
      simp [Fintype.sum_option]; omega] at hspec
  exact hspec

/-- Bridge to Gromov--Witten $\psi$-correlators when `∑ i, k i = Fintype.card I - 3`. -/
theorem genusZeroKCorrelator_eq_psi_of_sum_eq {I : Type*} [Fintype I] {k : I → ℕ}
    (hsum : ∑ i, k i = Fintype.card I - 3) :
    genusZeroKCorrelator k = genusZeroPsiCorrelator k := by
  by_cases hI : 3 ≤ Fintype.card I
  · have hpos : 0 < ∏ i : I, (k i).factorial :=
      Finset.prod_pos fun i _ ↦ Nat.factorial_pos (k i)
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    have hk := prod_factorial_mul_genusZeroKCorrelator hI (le_of_eq hsum)
    rw [hsum, Nat.sub_self, Nat.factorial_zero, one_mul] at hk
    rw [hk, prod_factorial_mul_genusZeroPsiCorrelator (k := k) (by omega), hsum]
  · rw [genusZeroKCorrelator_eq_zero_of_lt_three (by omega),
      genusZeroPsiCorrelator_of_card_lt_three (by omega)]

/-- $S_n$-invariance: reindexing along `e : J ≃ I` preserves `genusZeroKCorrelator`. -/
@[simp, grind =]
theorem genusZeroKCorrelator_comp_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : J ≃ I) (k : I → ℕ) : genusZeroKCorrelator (k ∘ e) = genusZeroKCorrelator k := by
  have hcard : Fintype.card J = Fintype.card I := Fintype.card_congr e
  have hsum : ∑ j : J, (k ∘ e) j = ∑ i : I, k i := e.sum_comp k
  by_cases h : 3 ≤ Fintype.card I ∧ ∑ i, k i ≤ Fintype.card I - 3
  · have hpos : 0 < (Fintype.card I - 3 - ∑ i, k i).factorial * ∏ i : I, (k i).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (k i))
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    have hprod : ∏ j : J, ((k ∘ e) j).factorial = ∏ i : I, (k i).factorial :=
      e.prod_comp fun i ↦ (k i).factorial
    have hL := prod_factorial_mul_genusZeroKCorrelator (k := k ∘ e) (by omega) (by omega)
    rw [hcard, hsum, hprod, ← prod_factorial_mul_genusZeroKCorrelator h.1 h.2] at hL
    exact hL
  · rw [genusZeroKCorrelator_def, ite_eq_right, genusZeroKCorrelator_def, ite_eq_right h]
    rwa [hcard, hsum]

/-- Three-point normalization: when `Fintype.card I = 3`, equals `1` if `∀ i, k i = 0`,
else `0`. -/
theorem genusZeroKCorrelator_of_card_eq_three {I : Type*} [Fintype I]
    (hI : Fintype.card I = 3) (k : I → ℕ) :
    genusZeroKCorrelator k = if ∀ i, k i = 0 then 1 else 0 := by
  by_cases hk : ∀ i, k i = 0
  · rw [ite_eq_left hk]
    have h := prod_factorial_mul_genusZeroKCorrelator (k := k) (by omega) (by simp [hk])
    simpa [hI, hk] using h
  · rw [ite_eq_right hk]; push Not at hk; obtain ⟨i₀, hi₀⟩ := hk
    have hle : k i₀ ≤ ∑ i : I, k i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀)
    exact genusZeroKCorrelator_eq_zero_of_sum_gt (by omega)

/-- For `3 ≤ Fintype.card I`, the all-zero correlator equals `1` (`χ(M_{0,n}, O) = 1`). -/
@[simp, grind =]
theorem genusZeroKCorrelator_zero_of_le {I : Type*} [Fintype I] (hI : 3 ≤ Fintype.card I) :
    genusZeroKCorrelator (fun _ : I ↦ 0) = 1 := by
  have h := prod_factorial_mul_genusZeroKCorrelator (k := fun _ : I ↦ 0) hI (by simp)
  simp only [sum_const_zero, Nat.sub_zero, Nat.factorial_zero, prod_const_one, mul_one] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) (h.trans (mul_one _).symm)

theorem genusZeroKCorrelator_zero {n : ℕ} (hn : 3 ≤ n) :
    genusZeroKCorrelator (fun _ : Fin n ↦ 0) = 1 := genusZeroKCorrelator_zero_of_le (by simp [hn])

private lemma sum_update_pred {I : Type*} [Fintype I] [DecidableEq I] {k : I → ℕ} {i : I}
    (hi : 0 < k i) : ∑ j : I, Function.update k i (k i - 1) j = ∑ j : I, k j - 1 := by
  rw [← add_sum_erase univ (Function.update k i (k i - 1)) (mem_univ i),
    ← add_sum_erase univ k (mem_univ i), Function.update_self,
    sum_congr rfl fun j hj ↦ Function.update_of_ne (ne_of_mem_erase hj) _ _]
  omega

private lemma prod_factorial_eq_mul_update {I : Type*} [Fintype I] [DecidableEq I]
    {k : I → ℕ} {i : I} (hi : 0 < k i) :
    ∏ j : I, (k j).factorial = k i * ∏ j : I, (Function.update k i (k i - 1) j).factorial := by
  rw [← mul_prod_erase univ (fun j ↦ (k j).factorial) (mem_univ i),
    ← mul_prod_erase univ (fun j ↦ (Function.update k i (k i - 1) j).factorial) (mem_univ i),
    Function.update_self, show (k i).factorial = k i * (k i - 1).factorial by
      cases hki : k i with | zero => omega | succ m => simp [Nat.factorial_succ], mul_assoc]
  congr 2; exact prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- **Exact K-theoretic string equation** on `Option I` for `3 ≤ Fintype.card I`. -/
theorem genusZeroKCorrelator_string {I : Type*} [Fintype I] [DecidableEq I]
    (hI : 3 ≤ Fintype.card I) (k : I → ℕ) :
    genusZeroKCorrelator (Option.elim' 0 k) =
      genusZeroKCorrelator k +
        ∑ i : I, if 0 < k i then genusZeroKCorrelator (Function.update k i (k i - 1)) else 0 := by
  have hcard : Fintype.card (Option I) = Fintype.card I + 1 := Fintype.card_option
  have hsum : ∑ x : Option I, Option.elim' 0 k x = ∑ i : I, k i := by simp [Fintype.sum_option]
  have hprod : ∏ x : Option I, (Option.elim' 0 k x).factorial = ∏ i : I, (k i).factorial := by
    simp [Fintype.prod_option]
  set n := Fintype.card I; set S := ∑ i : I, k i
  by_cases hS : S ≤ n - 2
  · have hpos : 0 < (n - 2 - S).factorial * ∏ i : I, (k i).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (prod_pos fun i _ ↦ Nat.factorial_pos (k i))
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    have hL := prod_factorial_mul_genusZeroKCorrelator (k := Option.elim' 0 k)
      (by omega) (by rw [hcard, hsum]; omega)
    rw [show Fintype.card (Option I) - 3 = n - 2 by omega, hsum, hprod] at hL
    rw [hL, mul_add, mul_sum]
    have hterm : ∀ i : I, ((n - 2 - S).factorial * ∏ j : I, (k j).factorial) *
        (if 0 < k i then genusZeroKCorrelator (Function.update k i (k i - 1)) else 0) =
        k i * (n - 3).factorial := fun i ↦ by
      by_cases hi : 0 < k i
      · rw [ite_eq_left hi, prod_factorial_eq_mul_update hi]
        have hsum' := sum_update_pred hi
        have hspec := prod_factorial_mul_genusZeroKCorrelator (k := Function.update k i (k i - 1))
          hI (by omega)
        have hle : k i ≤ S := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
        have hsub : n - 3 - ∑ j : I, Function.update k i (k i - 1) j = n - 2 - S := by omega
        calc _ = k i * ((n - 3 - ∑ j : I, Function.update k i (k i - 1) j).factorial *
                (∏ j : I, (Function.update k i (k i - 1) j).factorial) *
                genusZeroKCorrelator (Function.update k i (k i - 1))) := by rw [hsub]; ring
          _ = k i * (n - 3).factorial := by rw [hspec]
      · rw [ite_eq_right hi, show k i = 0 by omega, mul_zero, zero_mul]
    rw [sum_congr rfl fun i _ ↦ hterm i, ← sum_mul]
    have hfirst : ((n - 2 - S).factorial * ∏ j : I, (k j).factorial) * genusZeroKCorrelator k =
        (n - 2 - S) * (n - 3).factorial := by
      by_cases hS3 : S ≤ n - 3
      · rw [show (n - 2 - S).factorial = (n - 2 - S) * (n - 3 - S).factorial by
          rw [show n - 2 - S = (n - 3 - S) + 1 by omega, Nat.factorial_succ]]
        calc _ = (n - 2 - S) * ((n - 3 - S).factorial * (∏ j : I, (k j).factorial) *
              genusZeroKCorrelator k) := by ring
          _ = (n - 2 - S) * (n - 3).factorial := by
            rw [prod_factorial_mul_genusZeroKCorrelator hI hS3]
      · rw [genusZeroKCorrelator_eq_zero_of_sum_gt (by omega), show n - 2 - S = 0 by omega,
          mul_zero, zero_mul]
    rw [hfirst, ← add_mul, show (n - 2 - S) + S = n - 2 by omega,
      show n - 2 = (n - 3) + 1 by omega, Nat.factorial_succ]
  · rw [genusZeroKCorrelator_eq_zero_of_sum_gt (by rw [hcard, hsum]; omega),
      genusZeroKCorrelator_eq_zero_of_sum_gt (by omega), zero_add]
    symm; refine sum_eq_zero fun i _ ↦ ?_; split_ifs with hi
    · have := sum_update_pred hi; exact genusZeroKCorrelator_eq_zero_of_sum_gt (by omega)
    · rfl

/-- `Fin (n + 1)` formulation of the K-theoretic string equation via `Fin.cons 0 k`. -/
theorem genusZeroKCorrelator_fin_cons_zero {n : ℕ} (hn : 3 ≤ n) (k : Fin n → ℕ) :
    genusZeroKCorrelator (Fin.cons 0 k) =
      genusZeroKCorrelator k +
        ∑ i : Fin n,
          if 0 < k i then genusZeroKCorrelator (Function.update k i (k i - 1)) else 0 := by
  have hcomp : (Fin.cons 0 k) ∘ (finSuccEquiv n).symm = Option.elim' 0 k := by
    ext x; cases x <;> simp
  rw [← genusZeroKCorrelator_comp_equiv (finSuccEquiv n).symm (Fin.cons 0 k), hcomp,
    genusZeroKCorrelator_string (by simp [hn]) k]

/-- **Uniqueness from the K-theoretic string equation** in any commutative semiring `R`. -/
theorem eq_cast_genusZeroKCorrelator_of_string {R : Type*} [CommSemiring R]
    (C : ∀ n : ℕ, (Fin n → ℕ) → R)
    (hlt : ∀ n < 3, ∀ k : Fin n → ℕ, C n k = 0) (hbase : C 3 (fun _ ↦ 0) = 1)
    (hgt : ∀ (n : ℕ) (k : Fin n → ℕ), 3 ≤ n → n - 3 < ∑ i, k i → C n k = 0)
    (hperm : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Fin n → ℕ),
      3 ≤ n → C n (k ∘ σ) = C n k)
    (hstring : ∀ (n : ℕ) (k : Fin n → ℕ), 3 ≤ n →
      C (n + 1) (Fin.cons 0 k) =
        C n k + ∑ i : Fin n, if 0 < k i then C n (Function.update k i (k i - 1)) else 0)
    (n : ℕ) (k : Fin n → ℕ) : C n k = (genusZeroKCorrelator k : R) := by
  by_cases hn : n < 3
  · rw [hlt n hn k, genusZeroKCorrelator_eq_zero_of_lt_three (by simp [hn]), Nat.cast_zero]
  · have hn3 : 3 ≤ n := by omega
    clear hn; induction n, hn3 using Nat.le_induction with
    | base =>
      by_cases hk0 : ∀ i, k i = 0
      · rw [funext hk0, hbase, genusZeroKCorrelator_zero (le_refl 3), Nat.cast_one]
      · push Not at hk0; obtain ⟨i₀, hi₀⟩ := hk0
        have hle : k i₀ ≤ ∑ i : Fin 3, k i :=
          single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀)
        rw [hgt 3 k (le_refl 3) (by omega),
          genusZeroKCorrelator_of_card_eq_three (Fintype.card_fin 3),
          ite_eq_right (fun h ↦ hi₀ (h i₀)), Nat.cast_zero]
    | succ m hm ih =>
      by_cases hsum : ∑ i : Fin (m + 1), k i ≤ (m + 1) - 3
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (m + 1), k i₀ = 0 := by
          by_contra hno; push Not at hno
          have hge : ∑ _ : Fin (m + 1), 1 ≤ ∑ i : Fin (m + 1), k i :=
            sum_le_sum fun i _ ↦ Nat.pos_of_ne_zero (hno i)
          simp at hge; omega
        let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
        have hk_cons : k ∘ σ = Fin.cons 0 (Fin.tail (k ∘ σ)) := by
          have hk0 : (k ∘ σ) 0 = 0 := by simp [σ, hi₀]
          rw [← hk0]; exact (Fin.cons_self_tail (k ∘ σ)).symm
        rw [← hperm (m + 1) σ k (by omega), ← genusZeroKCorrelator_comp_equiv σ k, hk_cons,
          hstring m _ hm, genusZeroKCorrelator_fin_cons_zero hm _, Nat.cast_add, Nat.cast_sum, ih]
        congr 1; refine sum_congr rfl fun i _ ↦ ?_
        split_ifs
        · exact ih _
        · simp
      · rw [hgt (m + 1) k (by omega) (by omega),
          genusZeroKCorrelator_eq_zero_of_sum_gt (by simp; omega), Nat.cast_zero]

@[simp] theorem genusZeroKCorrelator_fin4_zero :
    genusZeroKCorrelator (fun _ : Fin 4 ↦ 0) = 1 := genusZeroKCorrelator_zero (by omega)

@[simp] theorem genusZeroKCorrelator_fin5_one_zero :
    genusZeroKCorrelator (![1, 0, 0, 0, 0] : Fin 5 → ℕ) = 2 := by decide

@[simp] theorem genusZeroKCorrelator_fin4_two_zero :
    genusZeroKCorrelator (![2, 0, 0, 0] : Fin 4 → ℕ) = 0 := by decide

/-- Separation witness: `genusZeroKCorrelator` differs from `genusZeroPsiCorrelator` on `Fin 4`. -/
theorem exists_genusZeroKCorrelator_ne_psi :
    ∃ k : Fin 4 → ℕ, genusZeroKCorrelator k ≠ genusZeroPsiCorrelator k :=
  ⟨fun _ ↦ 0, by simp [genusZeroPsiCorrelator_of_sum_add_three_ne]⟩

end GenusZeroKCorrelator

/-! ### Genus-zero K-theoretic descendant potential and exact string PDE -/

section GenusZeroKPotential

/-- The **genus-zero K-theoretic descendant potential**
`\mathcal{F}_0(t) = \sum_{n \ge 3} \frac{1}{n!} \langle t(L), \dots, t(L) \rangle_{0, n}`
in `MvPowerSeries ℕ ℚ`. -/
@[expose]
noncomputable def genusZeroKPotential : MvPowerSeries ℕ ℚ :=
  fun m ↦
    let n := m.sum fun _ v ↦ v; let s := m.sum fun k v ↦ k * v
    if 3 ≤ n ∧ s ≤ n - 3 then
      ((n - 3).factorial : ℚ) /
        (((n - 3 - s).factorial : ℚ) * (m.prod fun k v ↦ ((k.factorial : ℚ) ^ v)) *
          (m.prod fun _ v ↦ (v.factorial : ℚ)))
    else 0

/-- Definitional formula for the `m`-th coefficient of `genusZeroKPotential`. -/
lemma coeff_genusZeroKPotential_def (m : ℕ →₀ ℕ) :
    MvPowerSeries.coeff m genusZeroKPotential =
      if 3 ≤ m.sum (fun _ v ↦ v) ∧
          m.sum (fun k v ↦ k * v) ≤ m.sum (fun _ v ↦ v) - 3 then
        ((m.sum (fun _ v ↦ v) - 3).factorial : ℚ) /
          (((m.sum (fun _ v ↦ v) - 3 - m.sum (fun k v ↦ k * v)).factorial : ℚ) *
            (m.prod fun k v ↦ ((k.factorial : ℚ) ^ v)) *
            (m.prod fun _ v ↦ (v.factorial : ℚ)))
      else 0 := rfl

private lemma finsupp_sum_add_single_val (m : ℕ →₀ ℕ) (a : ℕ) :
    (m + Finsupp.single a 1).sum (fun _ v ↦ v) = m.sum (fun _ v ↦ v) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]

private lemma finsupp_sum_add_single_wt (m : ℕ →₀ ℕ) (a : ℕ) :
    (m + Finsupp.single a 1).sum (fun k v ↦ k * v) = m.sum (fun k v ↦ k * v) + a := by
  rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
    Finsupp.sum_single_index (mul_zero _), mul_one]

private lemma finsupp_prod_pow_add_single (m : ℕ →₀ ℕ) (a : ℕ) :
    (m + Finsupp.single a 1).prod (fun k v ↦ ((k.factorial : ℚ) ^ v)) =
      (m.prod fun k v ↦ ((k.factorial : ℚ) ^ v)) * (a.factorial : ℚ) := by
  rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  simp [Finsupp.prod_single_index]

private lemma finsupp_prod_fact_add_single (m : ℕ →₀ ℕ) (a : ℕ) :
    (m + Finsupp.single a 1).prod (fun _ v ↦ (v.factorial : ℚ)) =
      ((m a + 1 : ℕ) : ℚ) * (m.prod fun _ v ↦ (v.factorial : ℚ)) := by
  set m1 := m + Finsupp.single a 1; let S := insert a m.support
  have hsub1 : m1.support ⊆ S := fun b hb ↦ by
    by_cases hba : b = a
    · exact hba ▸ mem_insert_self a m.support
    · refine mem_insert_of_mem (Finsupp.mem_support_iff.mpr ?_)
      have hb' : m b + Finsupp.single a 1 b ≠ 0 := Finsupp.mem_support_iff.mp hb
      simpa [Finsupp.single_apply, Ne.symm hba] using hb'
  have h1 : m1.prod (fun _ v ↦ (v.factorial : ℚ)) = ∏ b ∈ S, ((m1 b).factorial : ℚ) :=
    prod_subset hsub1 fun b _ hb ↦ by simp [Finsupp.notMem_support_iff.mp hb]
  have h2 : m.prod (fun _ v ↦ (v.factorial : ℚ)) = ∏ b ∈ S, ((m b).factorial : ℚ) :=
    prod_subset (subset_insert a m.support) fun b _ hb ↦ by
      simp [Finsupp.notMem_support_iff.mp hb]
  rw [h1, h2, ← mul_prod_erase S _ (mem_insert_self a m.support),
    ← mul_prod_erase S _ (mem_insert_self a m.support),
    prod_congr rfl fun b hb ↦ show ((m1 b).factorial : ℚ) = ((m b).factorial : ℚ) by
      simp [m1, Ne.symm (ne_of_mem_erase hb)],
    show m1 a = m a + 1 by simp [m1], Nat.factorial_succ, Nat.cast_mul, mul_assoc]

private lemma finsupp_prod_pow_ne_zero (m : ℕ →₀ ℕ) :
    (m.prod fun k v ↦ ((k.factorial : ℚ) ^ v)) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma finsupp_prod_fact_ne_zero (m : ℕ →₀ ℕ) :
    (m.prod fun _ v ↦ (v.factorial : ℚ)) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- **Bridge between `genusZeroKPotential` and `genusZeroKCorrelator`**: for `k : Fin n → ℕ`
with multiplicity histogram `m = ∑ i, Finsupp.single (k i) 1`,
`[t^m] \mathcal{F}_0 = genusZeroKCorrelator k / ∏_a (m a)!`. -/
theorem coeff_genusZeroKPotential_eq_correlator_div {n : ℕ} (k : Fin n → ℕ) :
    let m : ℕ →₀ ℕ := ∑ i : Fin n, Finsupp.single (k i) 1
    MvPowerSeries.coeff m genusZeroKPotential =
      (genusZeroKCorrelator k : ℚ) / (m.prod fun _ v ↦ (v.factorial : ℚ)) := by
  intro m
  have hm_apply : ∀ a : ℕ, m a = (univ.filter fun i : Fin n ↦ k i = a).card := fun a ↦ by
    rw [show m a = ∑ i : Fin n, Finsupp.single (k i) 1 a from by
        change (∑ i : Fin n, Finsupp.single (k i) 1) a = _
        induction (univ : Finset (Fin n)) using cons_induction with
        | empty => simp | cons _ _ _ _ => simp, card_filter]
    exact sum_congr rfl fun i _ ↦ by simp [Finsupp.single_apply]
  have hpart : ∀ i : Fin n, k i ∈ m.support := fun i ↦ by
    rw [Finsupp.mem_support_iff, hm_apply]
    exact ne_of_gt (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩)
  have hm_sum : m.sum (fun _ v ↦ v) = n := by
    rw [Finsupp.sum, sum_congr rfl fun a _ ↦ hm_apply a]
    have := card_eq_sum_card_fiberwise (f := k) (s := univ) (t := m.support) fun i _ ↦ hpart i
    rw [card_univ, Fintype.card_fin] at this; exact this.symm
  have hm_wt : m.sum (fun a v ↦ a * v) = ∑ i : Fin n, k i := by
    rw [← sum_fiberwise_of_maps_to (g := k) (s := univ) (t := m.support) (fun i _ ↦ hpart i),
      Finsupp.sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [hm_apply, sum_congr rfl fun i hi ↦ (mem_filter.mp hi).2, sum_const, smul_eq_mul, mul_comm]
  have hm_prod : (m.prod fun a v ↦ ((a.factorial : ℚ) ^ v)) =
      ∏ i : Fin n, ((k i).factorial : ℚ) := by
    rw [← prod_fiberwise_of_maps_to (g := k) (s := univ) (t := m.support) (fun i _ ↦ hpart i),
      Finsupp.prod]
    refine prod_congr rfl fun a _ ↦ ?_
    rw [hm_apply, prod_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2], prod_const]
  rw [coeff_genusZeroKPotential_def, hm_sum, hm_wt, hm_prod]
  split_ifs with h
  · have hspec := prod_factorial_mul_genusZeroKCorrelator (k := k) (by simp [h.1]) (by simp [h.2])
    simp only [Fintype.card_fin] at hspec
    have hq : (((n - 3 - ∑ i, k i).factorial : ℚ) * ∏ i : Fin n, ((k i).factorial : ℚ)) *
        (genusZeroKCorrelator k : ℚ) = ((n - 3).factorial : ℚ) := by exact_mod_cast hspec
    have : ((n - 3 - ∑ i, k i).factorial : ℚ) ≠ 0 := by positivity
    have : (∏ i : Fin n, ((k i).factorial : ℚ)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
    have := finsupp_prod_fact_ne_zero m
    rw [← hq]; field_simp
  · rw [genusZeroKCorrelator_def, Fintype.card_fin, ite_eq_right h, Nat.cast_zero, zero_div]

private lemma single_one_le_of_mem_support {m : ℕ →₀ ℕ} {k : ℕ} (hk : k ∈ m.support) :
    Finsupp.single k 1 ≤ m := fun a ↦ by
  simp only [Finsupp.single_apply]; split_ifs with h
  · subst h; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  · exact Nat.zero_le _

private lemma coeff_X_mul_pderiv_eq (f : MvPowerSeries ℕ ℚ) (m : ℕ →₀ ℕ) {k : ℕ}
    (hk0 : 0 < k) (hkm : k ∈ m.support) :
    MvPowerSeries.coeff m (MvPowerSeries.X k * MvPowerSeries.pderiv (k - 1) f) =
      MvPowerSeries.coeff (m - Finsupp.single k 1 + Finsupp.single (k - 1) 1) f *
        ((m (k - 1) + 1 : ℕ) : ℚ) := by
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul,
    ite_eq_left (single_one_le_of_mem_support hkm), one_mul, MvPowerSeries.coeff_pderiv,
    Finsupp.tsub_apply, show Finsupp.single k 1 (k - 1) = 0 by simp [show k ≠ k - 1 by omega],
    Nat.sub_zero]; push_cast; rfl

private lemma coeff_pderiv_zero_eq_two_of_sum {m : ℕ →₀ ℕ} (hn : m.sum (fun _ v ↦ v) = 2)
    (hS : m.sum (fun k v ↦ k * v) = 0) : m = Finsupp.single 0 2 := by
  have hsupp : ∀ b ∈ m.support, b = 0 := fun b hb ↦ by
    have := single_le_sum (f := fun c ↦ c * m c) (fun _ _ ↦ Nat.zero_le _) hb
    have : 0 < m b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb)
    have : ∑ c ∈ m.support, c * m c = 0 := hS; nlinarith
  ext a; by_cases ha : a = 0
  · subst ha; rw [Finsupp.single_eq_same]
    have hsum_m0 : m.sum (fun _ v ↦ v) = m 0 := by
      rw [Finsupp.sum]; by_cases h0 : (0 : ℕ) ∈ m.support
      · rw [show m.support = {0} from Subset.antisymm (fun b hb ↦ by simp [hsupp b hb])
            (singleton_subset_iff.mpr h0), sum_singleton]
      · rw [eq_empty_of_forall_notMem fun b hb ↦ h0 (hsupp b hb ▸ hb), sum_empty,
          Finsupp.notMem_support_iff.mp h0]
    omega
  · simp only [Finsupp.single_apply, show (0 : ℕ) ≠ a from Ne.symm ha, ↓reduceIte]
    by_contra hne; exact ha (hsupp a (Finsupp.mem_support_iff.mpr hne))

private lemma coeff_X_mul_pderiv_potential_term (m : ℕ →₀ ℕ) {k : ℕ}
    (hk0 : 0 < k) (hkm : k ∈ m.support) :
    MvPowerSeries.coeff m (MvPowerSeries.X k * MvPowerSeries.pderiv (k - 1) genusZeroKPotential) =
      if 3 ≤ m.sum (fun _ v ↦ v) ∧
          m.sum (fun a v ↦ a * v) - 1 ≤ m.sum (fun _ v ↦ v) - 3 then
        (k * m k : ℚ) * ((m.sum (fun _ v ↦ v) - 3).factorial : ℚ) /
          (((m.sum (fun _ v ↦ v) - 2 - m.sum (fun a v ↦ a * v)).factorial : ℚ) *
            (m.prod fun a v ↦ ((a.factorial : ℚ) ^ v)) *
            (m.prod fun _ v ↦ (v.factorial : ℚ)))
      else 0 := by
  set n := m.sum fun _ v ↦ v; set S := m.sum fun a v ↦ a * v; set m0 := m - Finsupp.single k 1
  have hm_eq : m0 + Finsupp.single k 1 = m :=
    tsub_add_cancel_of_le (single_one_le_of_mem_support hkm)
  have hm0_val : m0.sum (fun _ v ↦ v) + 1 = n := by
    rw [← finsupp_sum_add_single_val m0 k, hm_eq]
  have hm0_wt : m0.sum (fun a v ↦ a * v) + k = S := by
    rw [← finsupp_sum_add_single_wt m0 k, hm_eq]
  have hmk1_eq : m0 (k - 1) = m (k - 1) := by simp [m0, show k ≠ k - 1 by omega]
  have hmk_eq : m0 k + 1 = m k := by simpa using congrArg (fun f : ℕ →₀ ℕ ↦ f k) hm_eq
  have hmk_pos : 0 < m k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hkm)
  have hsum1 : (m - Finsupp.single k 1 + Finsupp.single (k - 1) 1).sum (fun _ v ↦ v) = n := by
    change (m0 + Finsupp.single (k - 1) 1).sum (fun _ v ↦ v) = n
    rw [finsupp_sum_add_single_val]; exact hm0_val
  have hsum2 : (m - Finsupp.single k 1 + Finsupp.single (k - 1) 1).sum (fun a v ↦ a * v) =
      S - 1 := by
    change (m0 + Finsupp.single (k - 1) 1).sum (fun a v ↦ a * v) = S - 1
    rw [finsupp_sum_add_single_wt]; omega
  rw [coeff_X_mul_pderiv_eq genusZeroKPotential m hk0 hkm, coeff_genusZeroKPotential_def,
    hsum1, hsum2]
  by_cases h : 3 ≤ n ∧ S - 1 ≤ n - 3
  · rw [ite_eq_left h, ite_eq_left h, finsupp_prod_pow_add_single, finsupp_prod_fact_add_single,
      hmk1_eq, show n - 3 - (S - 1) = n - 2 - S by omega,
      show (m.prod fun a v ↦ ((a.factorial : ℚ) ^ v)) =
        (m0.prod fun a v ↦ ((a.factorial : ℚ) ^ v)) * (k.factorial : ℚ) by
        rw [← finsupp_prod_pow_add_single m0 k, hm_eq],
      show (m.prod fun _ v ↦ (v.factorial : ℚ)) =
        (m k : ℚ) * (m0.prod fun _ v ↦ (v.factorial : ℚ)) by
        have := finsupp_prod_fact_add_single m0 k; rwa [hm_eq, hmk_eq] at this,
      show (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) by
        cases hk' : k with | zero => omega | succ r => simp [Nat.factorial_succ]]
    have hm0_def : m - Finsupp.single k 1 = m0 := rfl
    rw [hm0_def] at *
    have := finsupp_prod_pow_ne_zero m0; have := finsupp_prod_fact_ne_zero m0
    have : (m k : ℚ) ≠ 0 := by positivity
    have : (k : ℚ) ≠ 0 := by positivity
    field_simp
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- **Exact K-theoretic genus-zero string PDE**: for every monomial exponent `m : ℕ →₀ ℕ`,
`[t^m] ∂_{t_0} F₀ = [t^m] F₀ + ∑_{k ≥ 1} [t^m] (t_k ∂_{t_{k-1}} F₀)` plus `1/2`
at `m = Finsupp.single 0 2`. -/
theorem coeff_pderiv_zero_genusZeroKPotential (m : ℕ →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.pderiv 0 genusZeroKPotential) =
      MvPowerSeries.coeff m genusZeroKPotential +
        (∑ k ∈ m.support.filter (0 < ·),
          MvPowerSeries.coeff m
            (MvPowerSeries.X k * MvPowerSeries.pderiv (k - 1) genusZeroKPotential)) +
        if m = Finsupp.single 0 2 then (1 / 2 : ℚ) else 0 := by
  set n := m.sum fun _ v ↦ v; set S := m.sum fun k v ↦ k * v
  set P1 : ℚ := m.prod fun k v ↦ ((k.factorial : ℚ) ^ v)
  set P2 : ℚ := m.prod fun _ v ↦ (v.factorial : ℚ)
  have hP1 : P1 ≠ 0 := finsupp_prod_pow_ne_zero m
  have hP2 : P2 ≠ 0 := finsupp_prod_fact_ne_zero m
  have hlhs : MvPowerSeries.coeff m (MvPowerSeries.pderiv 0 genusZeroKPotential) =
      if 2 ≤ n ∧ S ≤ n - 2 then
        ((n - 2).factorial : ℚ) / (((n - 2 - S).factorial : ℚ) * P1 * P2) else 0 := by
    rw [MvPowerSeries.coeff_pderiv, coeff_genusZeroKPotential_def, finsupp_sum_add_single_val,
      finsupp_sum_add_single_wt, add_zero, finsupp_prod_pow_add_single,
      finsupp_prod_fact_add_single, Nat.factorial_zero, Nat.cast_one, mul_one]
    have hcond : (3 ≤ n + 1 ∧ S ≤ n + 1 - 3) ↔ (2 ≤ n ∧ S ≤ n - 2) := by omega
    by_cases h : 2 ≤ n ∧ S ≤ n - 2
    · rw [ite_eq_left (hcond.mpr h), ite_eq_left h, show n + 1 - 3 = n - 2 by omega]
      change ((n - 2).factorial : ℚ) / (((n - 2 - S).factorial : ℚ) * P1 *
        (((m 0 + 1 : ℕ) : ℚ) * P2)) * (↑(m 0) + 1) = _
      push_cast; field_simp
    · rw [ite_eq_right (fun hc ↦ h (hcond.mp hc)), ite_eq_right h, zero_mul]
  rw [hlhs, sum_congr rfl fun k hk ↦ coeff_X_mul_pderiv_potential_term m
    (mem_filter.mp hk).2 (mem_filter.mp hk).1]
  by_cases hn2 : n < 2
  · have hne2 : m ≠ Finsupp.single 0 2 := fun hm ↦ by subst hm; simp [n] at hn2
    rw [ite_eq_right (by omega), coeff_genusZeroKPotential_def,
      ite_eq_right (show ¬(3 ≤ n ∧ S ≤ n - 3) by omega),
      ite_eq_right hne2, add_zero, zero_add]
    symm; exact sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)
  · by_cases hn_eq : n = 2
    · rw [coeff_genusZeroKPotential_def, ite_eq_right (show ¬(3 ≤ n ∧ S ≤ n - 3) by omega),
        sum_eq_zero (fun _ _ ↦ ite_eq_right (by omega)), add_zero, zero_add]
      by_cases hS0 : S = 0
      · have hm_eq := coeff_pderiv_zero_eq_two_of_sum hn_eq hS0
        rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hm_eq,
          show P1 = 1 by simp [P1, hm_eq, Finsupp.prod_single_index],
          show P2 = 2 by simp [P2, hm_eq, Finsupp.prod_single_index], hn_eq, hS0]; norm_num
      · rw [ite_eq_right (by omega), ite_eq_right fun hm ↦ hS0 (by simp [S, hm])]
    · have hn3 : 3 ≤ n := by omega
      have hne2 : m ≠ Finsupp.single 0 2 := fun hm ↦ by
        have : n = 2 := by simp [n, hm]
        omega
      rw [ite_eq_right hne2, add_zero]
      have hsum_S : ∑ k ∈ m.support.filter (0 < ·), (k * m k : ℚ) = (S : ℚ) := by
        exact_mod_cast (sum_subset (filter_subset _ _) fun k hk hkf ↦ by
          have : k = 0 := by simp [mem_filter, hk] at hkf; omega
          simp [this])
      by_cases hS2 : S ≤ n - 2
      · rw [ite_eq_left ⟨by omega, hS2⟩,
          sum_congr rfl fun _ _ ↦ ite_eq_left ⟨hn3, by omega⟩]
        simp_rw [mul_div_assoc, ← sum_mul, hsum_S]; rw [coeff_genusZeroKPotential_def]
        have hfact_n : ((n - 2).factorial : ℚ) =
            ((n - 2 : ℕ) : ℚ) * ((n - 3).factorial : ℚ) := by
          exact_mod_cast (show (n - 2).factorial = (n - 2) * (n - 3).factorial by
            rw [show n - 2 = (n - 3) + 1 by omega, Nat.factorial_succ])
        by_cases hS3 : S ≤ n - 3
        · rw [ite_eq_left (show 3 ≤ n ∧ S ≤ n - 3 from ⟨hn3, hS3⟩)]
          have hfact_sub : ((n - 2 - S).factorial : ℚ) =
              ((n - 2 - S : ℕ) : ℚ) * ((n - 3 - S).factorial : ℚ) := by
            exact_mod_cast (show (n - 2 - S).factorial = (n - 2 - S) * (n - 3 - S).factorial by
              rw [show n - 2 - S = (n - 3 - S) + 1 by omega, Nat.factorial_succ])
          have hadd_n : ((n - 2 - S : ℕ) : ℚ) + (S : ℚ) = ((n - 2 : ℕ) : ℚ) := by
            exact_mod_cast (show (n - 2 - S) + S = n - 2 by omega)
          have : ((n - 2 - S : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          change ((n - 2).factorial : ℚ) / (((n - 2 - S).factorial : ℚ) * P1 * P2) =
            ((n - 3).factorial : ℚ) / (((n - 3 - S).factorial : ℚ) * P1 * P2) +
              (S : ℚ) * (((n - 3).factorial : ℚ) / (((n - 2 - S).factorial : ℚ) * P1 * P2))
          rw [hfact_n, hfact_sub, ← hadd_n]; field_simp
        · rw [ite_eq_right (show ¬(3 ≤ n ∧ S ≤ n - 3) by omega), zero_add]
          change ((n - 2).factorial : ℚ) / (((n - 2 - S).factorial : ℚ) * P1 * P2) =
            (S : ℚ) * (((n - 3).factorial : ℚ) / (((n - 2 - S).factorial : ℚ) * P1 * P2))
          rw [hfact_n, show S = n - 2 by omega]; ring
      · rw [ite_eq_right (by omega), coeff_genusZeroKPotential_def,
          ite_eq_right (show ¬(3 ≤ n ∧ S ≤ n - 3) by omega), zero_add]
        symm; exact sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)

/-- Concrete coefficient witness: `[t_0^3] \mathcal{F}_0 = 1/6`. -/
@[simp] theorem coeff_single_zero_three_genusZeroKPotential :
    MvPowerSeries.coeff (Finsupp.single 0 3) genusZeroKPotential = 1 / 6 := by
  rw [coeff_genusZeroKPotential_def]; simp [Finsupp.prod_single_index, Nat.factorial]

/-- Concrete coefficient witness: `[t_0^4] \mathcal{F}_0 = 1/24`. -/
@[simp] theorem coeff_single_zero_four_genusZeroKPotential :
    MvPowerSeries.coeff (Finsupp.single 0 4) genusZeroKPotential = 1 / 24 := by
  rw [coeff_genusZeroKPotential_def]; simp [Finsupp.prod_single_index, Nat.factorial]

/-- Concrete coefficient witness: `[t_0^2] \partial_{t_0} \mathcal{F}_0 = 1/2`. -/
@[simp] theorem coeff_single_zero_two_pderiv_zero_genusZeroKPotential :
    MvPowerSeries.coeff (Finsupp.single 0 2)
      (MvPowerSeries.pderiv 0 genusZeroKPotential) = 1 / 2 := by
  rw [MvPowerSeries.coeff_pderiv, show Finsupp.single 0 2 + Finsupp.single 0 1 =
    Finsupp.single 0 3 by rw [← Finsupp.single_add], coeff_single_zero_three_genusZeroKPotential]
  norm_num

/-- Concrete coefficient witness: `[t_0^3] ∂_{t_0} F₀ = 1/6 ≠ 0`, exhibiting the nonzero
`+ F₀` contribution in the K-theoretic string PDE. -/
@[simp] theorem coeff_single_zero_three_pderiv_zero_genusZeroKPotential :
    MvPowerSeries.coeff (Finsupp.single 0 3)
      (MvPowerSeries.pderiv 0 genusZeroKPotential) = 1 / 6 := by
  rw [MvPowerSeries.coeff_pderiv, show Finsupp.single 0 3 + Finsupp.single 0 1 =
    Finsupp.single 0 4 by rw [← Finsupp.single_add], coeff_single_zero_four_genusZeroKPotential]
  norm_num

/-- Non-vanishing witness showing `[t_0^3] ∂_{t_0} F₀ ≠ 0`. -/
theorem coeff_single_zero_three_pderiv_zero_ne_zero :
    MvPowerSeries.coeff (Finsupp.single 0 3)
      (MvPowerSeries.pderiv 0 genusZeroKPotential) ≠ 0 := by
  rw [coeff_single_zero_three_pderiv_zero_genusZeroKPotential]; norm_num

end GenusZeroKPotential

/-! ### Shared truncated-sum and Laurent-series helpers -/

section SharedHelpers

/-- Truncated Cauchy double-sum reindexing when terms with `N ≤ a + b` vanish. -/
lemma sum_range_mul_sum_range_trunc {M : Type*} [AddCommMonoid M] (N : ℕ)
    (f : ℕ → ℕ → M) (h0 : ∀ a < N, ∀ b < N, N ≤ a + b → f a b = 0) :
    ∑ a ∈ range N, ∑ b ∈ range N, f a b =
      ∑ m ∈ range N, ∑ p ∈ HasAntidiagonal.antidiagonal m, f p.1 p.2 := by
  rw [← sum_product']
  have hsub :
      ∑ p ∈ (range N ×ˢ range N).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < N), f p.1 p.2 =
      ∑ p ∈ range N ×ˢ range N, f p.1 p.2 :=
    sum_subset (filter_subset _ _) fun ⟨a, b⟩ hp hnot ↦ by
      simp only [mem_product, mem_range] at hp
      simp only [mem_filter, mem_product, mem_range, hp, and_self, true_and, not_lt] at hnot
      exact h0 a hp.1 b hp.2 hnot
  rw [← hsub]; symm; rw [sum_sigma']
  refine sum_nbij' (fun x ↦ x.2) (fun p ↦ ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨m, a, b⟩ hm
    have h1 : m < N := mem_range.mp (mem_sigma.mp hm).1
    have h2 : a + b = m := HasAntidiagonal.mem_antidiagonal.mp (mem_sigma.mp hm).2
    simp only [mem_filter, mem_product, mem_range]; omega
  · rintro ⟨a, b⟩ hp; simp only [mem_filter, mem_product, mem_range] at hp
    exact mem_sigma.mpr ⟨mem_range.mpr hp.2, HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
  · rintro ⟨m, a, b⟩ hm
    have h2 : a + b = m := HasAntidiagonal.mem_antidiagonal.mp (mem_sigma.mp hm).2
    exact Sigma.ext h2 (by cases h2; rfl)
  · intro _ _; rfl

/-- Negative-degree Laurent coefficients of an embedded `PowerSeries` vanish. -/
lemma coeff_coe_powerSeries_neg {A : Type*} [CommRing A] (p : PowerSeries A) {z : ℤ}
    (hz : z < 0) : ((p : LaurentSeries A)).coeff z = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨k, hk⟩; simp only [Nat.castOrderEmbedding_apply] at hk; omega

/-- Cancellation `(1 / n) * n = 1` in any commutative `ℚ`-algebra for `n ≠ 0`. -/
lemma algebraMap_rat_inv_mul_nat {A : Type*} [CommRing A] [Algebra ℚ A] {n : ℕ}
    (hn : n ≠ 0) : algebraMap ℚ A (1 / (n : ℚ)) * (n : A) = 1 := by
  have h1 : (1 / (n : ℚ)) * (n : ℚ) = 1 := one_div_mul_cancel (Nat.cast_ne_zero.mpr hn)
  have := congrArg (algebraMap ℚ A) h1
  rwa [map_mul, map_natCast, map_one] at this

/-- Factorial binomial identity `(1 / i!) * (1 / (m - i)!) = (1 / m!) * (m.choose i)` in a
commutative `ℚ`-algebra for `i ≤ m`. -/
lemma algebraMap_inv_fact_mul_inv_fact {A : Type*} [CommRing A] [Algebra ℚ A]
    {m i : ℕ} (hi : i ≤ m) :
    algebraMap ℚ A (1 / (i.factorial : ℚ)) * algebraMap ℚ A (1 / ((m - i).factorial : ℚ)) =
      algebraMap ℚ A (1 / (m.factorial : ℚ)) * (m.choose i : A) := by
  have hrat : (1 / (i.factorial : ℚ)) * (1 / ((m - i).factorial : ℚ)) =
      (1 / (m.factorial : ℚ)) * (m.choose i : ℚ) := by
    have hch : (m.choose i : ℚ) * (i.factorial : ℚ) * ((m - i).factorial : ℚ) =
        (m.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
    have h1 : (i.factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((m - i).factorial : ℚ) ≠ 0 := by positivity
    have h3 : (m.factorial : ℚ) ≠ 0 := by positivity
    rw [div_mul_div_comm, one_mul, one_div_mul_eq_div, div_eq_div_iff (mul_ne_zero h1 h2) h3]
    linear_combination -hch
  have := congrArg (algebraMap ℚ A) hrat; rwa [map_mul, map_mul, map_natCast] at this

/-- If `J ^ N = ⊥` and `x ∈ J`, then `x ^ N = 0`. -/
lemma ideal_pow_elem_eq_zero {A : Type*} [CommRing A] {J : Ideal A} {N : ℕ}
    (hN : J ^ N = ⊥) {x : A} (hx : x ∈ J) : x ^ N = 0 := by
  have hm : x ^ N ∈ J ^ N := Ideal.pow_mem_pow hx N; rwa [hN, Ideal.mem_bot] at hm

/-- If `J ^ 0 = ⊥`, then `A` is a subsingleton. -/
lemma subsingleton_of_pow_zero_eq_bot {A : Type*} [CommRing A] {J : Ideal A}
    (h0 : J ^ 0 = ⊥) : Subsingleton A := by
  have htop : (⊤ : Ideal A) = ⊥ := by simpa using h0
  refine ⟨fun a b ↦ ?_⟩
  have ha : a ∈ (⊥ : Ideal A) := htop ▸ Submodule.mem_top
  have hb : b ∈ (⊥ : Ideal A) := htop ▸ Submodule.mem_top
  exact (Ideal.mem_bot.mp ha).trans (Ideal.mem_bot.mp hb).symm

/-- Splitting `∑ k ∈ range N, f k = f 0 + ∑ k ∈ Ico 1 N, f k` when `1 ≤ N`. -/
lemma sum_range_eq_zero_add_Ico {M : Type*} [AddCommMonoid M] {N : ℕ} (hN : 1 ≤ N)
    (f : ℕ → M) : ∑ k ∈ range N, f k = f 0 + ∑ k ∈ Ico 1 N, f k := by
  rw [← add_sum_erase _ _ (mem_range.mpr hN)]
  congr 1; refine sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [mem_erase, mem_range, mem_Ico]; omega

/-- Index shift `∑ n ∈ Ico 1 N, f (n - 1) = ∑ m ∈ range (N - 1), f m`. -/
lemma sum_Ico_shift {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ n ∈ Ico 1 N, f (n - 1) = ∑ m ∈ range (N - 1), f m :=
  sum_nbij (fun n ↦ n - 1) (fun n hn ↦ mem_range.mpr (by have := mem_Ico.mp hn; omega))
    (fun a ha b hb hab ↦ by
      have := mem_Ico.mp ha; have := mem_Ico.mp hb; dsimp at hab; omega)
    (fun m hm ↦ ⟨m + 1, mem_Ico.mpr ⟨by omega, by have := mem_range.mp hm; omega⟩, rfl⟩)
    (fun _ _ ↦ rfl)

end SharedHelpers

/-! ### Formal Lagrange–Bürmann inversion over nilpotent ideals -/

section LagrangeInversion

section BorelSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The **Borel transform** of `t : PowerSeries A`, dividing the `k`-th coefficient by `k!`. -/
@[expose]
noncomputable def borelSeries (t : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun k ↦ algebraMap ℚ A (1 / (k.factorial : ℚ)) * PowerSeries.coeff k t

/-- Definitional unfolding of `borelSeries`. -/
lemma borelSeries_def (t : PowerSeries A) :
    borelSeries t =
      PowerSeries.mk fun k ↦
        algebraMap ℚ A (1 / (k.factorial : ℚ)) * PowerSeries.coeff k t := rfl

@[simp, grind =] theorem coeff_borelSeries (t : PowerSeries A) (k : ℕ) :
    PowerSeries.coeff k (borelSeries t) =
      algebraMap ℚ A (1 / (k.factorial : ℚ)) * PowerSeries.coeff k t := PowerSeries.coeff_mk k _

@[simp, grind =] theorem borelSeries_zero : borelSeries (0 : PowerSeries A) = 0 := by ext; simp

@[simp, grind =] theorem borelSeries_add (t₁ t₂ : PowerSeries A) :
    borelSeries (t₁ + t₂) = borelSeries t₁ + borelSeries t₂ := by ext; simp [mul_add]

@[simp, grind =] theorem borelSeries_sub (t₁ t₂ : PowerSeries A) :
    borelSeries (t₁ - t₂) = borelSeries t₁ - borelSeries t₂ := by ext; simp [mul_sub]

@[simp, grind =] theorem borelSeries_smul (a : A) (t : PowerSeries A) :
    borelSeries (a • t) = a • borelSeries t := by ext; simp [mul_left_comm]

@[simp, grind =] theorem borelSeries_C (a : A) :
    borelSeries (PowerSeries.C a) = PowerSeries.C a := by ext k; cases k <;> simp

/-- If all coefficients of `t` lie in `J`, so do all coefficients of `borelSeries t`. -/
theorem coeff_borelSeries_mem {J : Ideal A} {t : PowerSeries A}
    (ht : ∀ k, PowerSeries.coeff k t ∈ J) (k : ℕ) :
    PowerSeries.coeff k (borelSeries t) ∈ J := by
  rw [coeff_borelSeries]; exact J.mul_mem_left _ (ht k)

@[simp, grind =]
theorem map_borelSeries {B : Type*} [CommRing B] [Algebra ℚ B] (f : A →+* B)
    (t : PowerSeries A) :
    PowerSeries.map f (borelSeries t) = borelSeries (PowerSeries.map f t) := by
  ext k; simp [PowerSeries.coeff_map, map_mul]

end BorelSeries

section EvalNilp

variable {A : Type*} [CommRing A]

/-- Truncated evaluation `∑_{k < N} (coeff k f) * x^k` of `f : PowerSeries A` at `x : A`. -/
@[expose]
noncomputable def evalNilp (N : ℕ) (f : PowerSeries A) (x : A) : A :=
  ∑ k ∈ range N, PowerSeries.coeff k f * x ^ k

/-- Definitional unfolding of `evalNilp`. -/
lemma evalNilp_def (N : ℕ) (f : PowerSeries A) (x : A) :
    evalNilp N f x = ∑ k ∈ range N, PowerSeries.coeff k f * x ^ k := rfl

@[simp, grind =] theorem evalNilp_zero_series (N : ℕ) (x : A) : evalNilp N 0 x = 0 := by
  simp [evalNilp_def]

@[simp, grind =] theorem evalNilp_add (N : ℕ) (f g : PowerSeries A) (x : A) :
    evalNilp N (f + g) x = evalNilp N f x + evalNilp N g x := by
  simp only [evalNilp_def, map_add, add_mul, sum_add_distrib]

@[simp, grind =] theorem evalNilp_sub (N : ℕ) (f g : PowerSeries A) (x : A) :
    evalNilp N (f - g) x = evalNilp N f x - evalNilp N g x := by
  simp only [evalNilp_def, map_sub, sub_mul, sum_sub_distrib]

@[simp, grind =] theorem evalNilp_smul (N : ℕ) (a : A) (f : PowerSeries A) (x : A) :
    evalNilp N (a • f) x = a * evalNilp N f x := by
  simp only [evalNilp_def, PowerSeries.coeff_smul, smul_eq_mul, mul_assoc, mul_sum]

@[simp, grind =] theorem evalNilp_C {N : ℕ} (hN : 1 ≤ N) (a x : A) :
    evalNilp N (PowerSeries.C a) x = a := by
  rw [evalNilp_def, sum_eq_single 0]
  · simp
  · intro k _ hk; simp [PowerSeries.coeff_C, hk]
  · intro h; simp only [mem_range] at h; omega

@[simp, grind =] theorem evalNilp_one {N : ℕ} (hN : 1 ≤ N) (x : A) : evalNilp N 1 x = 1 := by
  rw [← map_one PowerSeries.C, evalNilp_C hN]

@[simp, grind =] theorem evalNilp_at_zero {N : ℕ} (hN : 1 ≤ N) (f : PowerSeries A) :
    evalNilp N f 0 = PowerSeries.coeff 0 f := by
  rw [evalNilp_def, sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h; simp only [mem_range] at h; omega

/-- Stability of `evalNilp` above the nilpotency index: `x ^ N = 0` and `N ≤ M`. -/
theorem evalNilp_eq_of_le {N M : ℕ} {x : A} (hx : x ^ N = 0) (hNM : N ≤ M) (f : PowerSeries A) :
    evalNilp M f x = evalNilp N f x := by
  rw [evalNilp_def, evalNilp_def]; symm
  refine sum_subset (range_mono hNM) fun k _ hk ↦ ?_
  have hge : N ≤ k := by simp only [mem_range, not_lt] at hk; exact hk
  rw [show x ^ k = x ^ N * x ^ (k - N) by rw [← pow_add, Nat.add_sub_of_le hge], hx, zero_mul,
    mul_zero]

/-- Multiplicativity of `evalNilp` at a nilpotent element `x ^ N = 0`. -/
theorem evalNilp_mul {N : ℕ} {x : A} (hx : x ^ N = 0) (f g : PowerSeries A) :
    evalNilp N (f * g) x = evalNilp N f x * evalNilp N g x := by
  rw [evalNilp_def, evalNilp_def, evalNilp_def, sum_mul_sum,
    sum_range_mul_sum_range_trunc N _ fun a _ b _ hge ↦ by
      have hpow : x ^ a * x ^ b = 0 := by
        rw [← pow_add, show a + b = N + (a + b - N) by omega, pow_add, hx, zero_mul]
      calc PowerSeries.coeff a f * x ^ a * (PowerSeries.coeff b g * x ^ b)
          = PowerSeries.coeff a f * PowerSeries.coeff b g * (x ^ a * x ^ b) := by ring
        _ = 0 := by rw [hpow, mul_zero]]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_mul, sum_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]; ring

/-- If all coefficients of `f` lie in an ideal `J`, then `evalNilp N f x ∈ J`. -/
theorem evalNilp_mem_of_coeff_mem {J : Ideal A} {N : ℕ} {f : PowerSeries A}
    (hf : ∀ k, PowerSeries.coeff k f ∈ J) (x : A) : evalNilp N f x ∈ J :=
  J.sum_mem fun k _ ↦ J.mul_mem_right _ (hf k)

/-- `evalNilp N h` is a strict `J`-adic contraction whenever all coefficients of `h` lie in `J`. -/
theorem evalNilp_sub_mem_pow_succ {J : Ideal A} {N m : ℕ} {h : PowerSeries A}
    (hh : ∀ k, PowerSeries.coeff k h ∈ J) {x y : A} (hxy : x - y ∈ J ^ m) :
    evalNilp N h x - evalNilp N h y ∈ J ^ (m + 1) := by
  rw [evalNilp_def, evalNilp_def, ← sum_sub_distrib, pow_succ']
  refine (J * J ^ m).sum_mem fun k _ ↦ ?_
  rw [← mul_sub]
  exact Ideal.mul_mem_mul (hh k)
    (by rw [← geom_sum₂_mul x y k]; exact (J ^ m).mul_mem_left _ hxy)

@[simp, grind =]
theorem map_evalNilp {B : Type*} [CommRing B] (g : A →+* B) (N : ℕ) (f : PowerSeries A)
    (x : A) : g (evalNilp N f x) = evalNilp N (PowerSeries.map g f) (g x) := by
  simp [evalNilp_def, map_sum, map_mul, map_pow, PowerSeries.coeff_map]

/-- The **Lagrange fixed point** `(evalNilp N h)^[N] 0` solving `τ = evalNilp N h τ`. -/
@[expose]
noncomputable def lagrangeFixedPoint (N : ℕ) (h : PowerSeries A) : A := (evalNilp N h)^[N] 0

/-- Definitional unfolding of `lagrangeFixedPoint`. -/
lemma lagrangeFixedPoint_def (N : ℕ) (h : PowerSeries A) :
    lagrangeFixedPoint N h = (evalNilp N h)^[N] 0 := rfl

/-- When all coefficients of `h` lie in `J`, `lagrangeFixedPoint N h ∈ J`. -/
theorem lagrangeFixedPoint_mem {J : Ideal A} (N : ℕ) {h : PowerSeries A}
    (hh : ∀ k, PowerSeries.coeff k h ∈ J) : lagrangeFixedPoint N h ∈ J := by
  cases N with
  | zero => exact J.zero_mem
  | succ m =>
    rw [lagrangeFixedPoint_def, Function.iterate_succ_apply']
    exact evalNilp_mem_of_coeff_mem hh _

/-- **Existence**: when `J ^ N = ⊥` and all coefficients of `h` lie in `J`,
`lagrangeFixedPoint N h` satisfies `τ = evalNilp N h τ`. -/
theorem lagrangeFixedPoint_eq {J : Ideal A} {N : ℕ} (hN : J ^ N = ⊥) {h : PowerSeries A}
    (hh : ∀ k, PowerSeries.coeff k h ∈ J) :
    lagrangeFixedPoint N h = evalNilp N h (lagrangeFixedPoint N h) := by
  have hstep : ∀ m : ℕ, (evalNilp N h)^[m + 1] 0 - (evalNilp N h)^[m] 0 ∈ J ^ (m + 1) := by
    intro m; induction m with
    | zero => simpa using evalNilp_mem_of_coeff_mem hh 0
    | succ m ih =>
      have hsub := evalNilp_sub_mem_pow_succ (N := N) hh ih
      rwa [← Function.iterate_succ_apply' (evalNilp N h) (m + 1) 0,
        ← Function.iterate_succ_apply' (evalNilp N h) m 0] at hsub
  have hmem := hstep N
  rw [pow_succ, hN, Submodule.bot_mul, Ideal.mem_bot, sub_eq_zero,
    Function.iterate_succ_apply'] at hmem
  exact hmem.symm

/-- **Uniqueness**: any `τ : A` with `τ = evalNilp N h τ` equals `lagrangeFixedPoint N h`. -/
theorem lagrangeFixedPoint_unique {J : Ideal A} {N : ℕ} (hN : J ^ N = ⊥) {h : PowerSeries A}
    (hh : ∀ k, PowerSeries.coeff k h ∈ J) {τ : A} (hτ : τ = evalNilp N h τ) :
    τ = lagrangeFixedPoint N h := by
  have hdiff : ∀ m : ℕ, τ - lagrangeFixedPoint N h ∈ J ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [hτ, lagrangeFixedPoint_eq hN hh]; exact evalNilp_sub_mem_pow_succ hh ih
  have hmem := hdiff N; rwa [hN, Ideal.mem_bot, sub_eq_zero] at hmem

@[simp, grind =] theorem lagrangeFixedPoint_C {N : ℕ} (hN : 1 ≤ N) (a : A) :
    lagrangeFixedPoint N (PowerSeries.C a) = a := by
  cases N with
  | zero => omega
  | succ m => rw [lagrangeFixedPoint_def, Function.iterate_succ_apply', evalNilp_C hN]

@[simp, grind =]
theorem map_lagrangeFixedPoint {B : Type*} [CommRing B] (g : A →+* B) (N : ℕ)
    (h : PowerSeries A) :
    g (lagrangeFixedPoint N h) = lagrangeFixedPoint N (PowerSeries.map g h) := by
  rw [lagrangeFixedPoint_def, lagrangeFixedPoint_def]
  have hiter :
      ∀ m : ℕ, g ((evalNilp N h)^[m] 0) = (evalNilp N (PowerSeries.map g h))^[m] 0 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_evalNilp, ih]
  exact hiter N

end EvalNilp

private lemma pow_coeff_mem_pow {A : Type*} [CommRing A] {J : Ideal A} {f : PowerSeries A}
    (hf : ∀ k, PowerSeries.coeff k f ∈ J) :
    ∀ n k : ℕ, PowerSeries.coeff k (f ^ n) ∈ J ^ n := by
  intro n; induction n with
  | zero => intro k; simp
  | succ n ih =>
    intro k; rw [pow_succ, pow_succ, PowerSeries.coeff_mul]
    exact (J ^ n * J).sum_mem fun p _ ↦ Ideal.mul_mem_mul (ih p.1) (hf p.2)

private lemma powerSeries_pow_eq_zero {A : Type*} [CommRing A] {J : Ideal A} {N : ℕ}
    (hN : J ^ N = ⊥) {f : PowerSeries A} (hf : ∀ k, PowerSeries.coeff k f ∈ J) :
    f ^ N = 0 := by
  ext k; have hm := pow_coeff_mem_pow hf N k; rwa [hN, Ideal.mem_bot] at hm

/-- If `J ^ N = ⊥` with `1 ≤ N` and all coefficients of `h` lie in `J`, then
`derivative h * h ^ (N - 1) = 0`. -/
lemma powerSeries_deriv_mul_pow_eq_zero {A : Type*} [CommRing A] {J : Ideal A} {N : ℕ}
    (hN : J ^ N = ⊥) {h : PowerSeries A} (hh : ∀ k, PowerSeries.coeff k h ∈ J)
    (hN1 : 1 ≤ N) : PowerSeries.derivative h * h ^ (N - 1) = 0 := by
  ext k; rw [PowerSeries.coeff_mul]
  have hm : ∑ p ∈ HasAntidiagonal.antidiagonal k,
      PowerSeries.coeff p.1 (PowerSeries.derivative h) * PowerSeries.coeff p.2 (h ^ (N - 1)) ∈
        J * J ^ (N - 1) :=
    (J * J ^ (N - 1)).sum_mem fun p _ ↦ Ideal.mul_mem_mul
      (by rw [PowerSeries.coeff_derivative]; exact J.mul_mem_right _ (hh _))
      (pow_coeff_mem_pow hh (N - 1) _)
  rwa [← pow_succ', Nat.sub_add_cancel hN1, hN, Ideal.mem_bot] at hm

private lemma laurent_geom_inv {A : Type*} [CommRing A] {N : ℕ} (f : PowerSeries A)
    (hf : f ^ N = 0) :
    ((PowerSeries.X - f : PowerSeries A) : LaurentSeries A) *
      (∑ n ∈ range N,
        (f : LaurentSeries A) ^ n * HahnSeries.single (-((n + 1 : ℕ) : ℤ)) 1) = 1 := by
  rw [map_sub, HahnSeries.ofPowerSeries_X, sub_mul, mul_sum, mul_sum]
  have h1 : ∀ n, HahnSeries.single (1 : ℤ) (1 : A) *
      ((f : LaurentSeries A) ^ n * HahnSeries.single (-((n + 1 : ℕ) : ℤ)) 1) =
      (f : LaurentSeries A) ^ n * HahnSeries.single (-(n : ℤ)) 1 := fun n ↦ by
    rw [mul_left_comm, HahnSeries.single_mul_single, one_mul,
      show (1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -(n : ℤ) by push_cast; ring]
  have h2 : ∀ n, (f : LaurentSeries A) *
      ((f : LaurentSeries A) ^ n * HahnSeries.single (-((n + 1 : ℕ) : ℤ)) 1) =
      (f : LaurentSeries A) ^ (n + 1) * HahnSeries.single (-((n + 1 : ℕ) : ℤ)) 1 := fun n ↦ by
    rw [← mul_assoc, pow_succ']
  simp_rw [h1, h2]
  rw [← sum_sub_distrib, sum_range_sub'
    (fun n ↦ (f : LaurentSeries A) ^ n * HahnSeries.single (-(n : ℤ)) 1) N,
    show (f : LaurentSeries A) ^ N = 0 by rw [← map_pow, hf, map_zero],
    pow_zero, one_mul, Nat.cast_zero, neg_zero, zero_mul, sub_zero]; rfl

private lemma lagrange_factor_quotient {A : Type*} [CommRing A] {J : Ideal A} {N : ℕ}
    (hN1 : 1 ≤ N) (hN : J ^ N = ⊥) {h : PowerSeries A}
    (hh : ∀ k, PowerSeries.coeff k h ∈ J) :
    let τ := lagrangeFixedPoint N h
    ∃ Q : PowerSeries A, (∀ j, PowerSeries.coeff j Q ∈ J) ∧
      (PowerSeries.X - PowerSeries.C τ) * Q = h - PowerSeries.C τ := by
  intro τ
  have hτ_pow : τ ^ N = 0 := ideal_pow_elem_eq_zero hN (lagrangeFixedPoint_mem N hh)
  refine ⟨PowerSeries.mk fun j ↦ ∑ m ∈ range N, PowerSeries.coeff (j + 1 + m) h * τ ^ m,
    fun j ↦ by
      rw [PowerSeries.coeff_mk]
      exact J.sum_mem fun _ _ ↦ J.mul_mem_right _ (hh _), ?_⟩
  ext j; cases j with
  | zero =>
    simp only [sub_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul, map_sub,
      PowerSeries.coeff_zero_C, zero_sub, PowerSeries.coeff_mk, mul_sum]
    have h1 : ∑ m ∈ range N, τ * (PowerSeries.coeff (0 + 1 + m) h * τ ^ m) =
        ∑ m ∈ range N, PowerSeries.coeff (m + 1) h * τ ^ (m + 1) :=
      sum_congr rfl fun m _ ↦ by rw [zero_add, add_comm 1 m, pow_succ]; ring
    rw [h1, show range N = insert (N - 1) (range (N - 1)) by
        ext k; simp only [mem_range, mem_insert]; omega,
      sum_insert notMem_range_self, Nat.sub_add_cancel hN1, hτ_pow, mul_zero, zero_add,
      ← sum_Ico_shift N (fun m ↦ PowerSeries.coeff (m + 1) h * τ ^ (m + 1)),
      sum_congr rfl fun n hn ↦ by rw [Nat.sub_add_cancel (mem_Ico.mp hn).1]]
    have heval : evalNilp N h τ =
        PowerSeries.coeff 0 h + ∑ k ∈ Ico 1 N, PowerSeries.coeff k h * τ ^ k := by
      rw [evalNilp_def, sum_range_eq_zero_add_Ico hN1, pow_zero, mul_one]
    linear_combination (lagrangeFixedPoint_eq hN hh).trans heval
  | succ j =>
    simp only [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_zero, PowerSeries.coeff_mk, mul_sum]
    rw [sum_congr rfl (fun m _ ↦ show τ * (PowerSeries.coeff (j + 1 + 1 + m) h * τ ^ m) =
        PowerSeries.coeff (j + 1 + (m + 1)) h * τ ^ (m + 1) by
          rw [show j + 1 + 1 + m = j + 1 + (m + 1) by omega, pow_succ]; ring),
      ← sum_sub_distrib, sum_range_sub' (fun m ↦ PowerSeries.coeff (j + 1 + m) h * τ ^ m) N,
      pow_zero, mul_one, hτ_pow, mul_zero, sub_zero]

/-- **Formal Lagrange--Bürmann Inversion Theorem over Nilpotent Ideals**:
for any commutative `ℚ`-algebra `A`, ideal `J` with `J ^ N = ⊥`, and `F h : PowerSeries A`
with all coefficients of `h` in `J`, letting `τ = lagrangeFixedPoint N h`, we have
`evalNilp N F τ = coeff 0 F + ∑_{1 ≤ n < N} (1 / n) * coeff (n - 1) (derivative F * h ^ n)`. -/
theorem lagrange_inversion_nilp {A : Type*} [CommRing A] [Algebra ℚ A] {J : Ideal A} {N : ℕ}
    (hN : J ^ N = ⊥) (F h : PowerSeries A) (hh : ∀ k, PowerSeries.coeff k h ∈ J) :
    evalNilp N F (lagrangeFixedPoint N h) =
      PowerSeries.coeff 0 F +
        ∑ n ∈ Ico 1 N,
          algebraMap ℚ A (1 / (n : ℚ)) *
            PowerSeries.coeff (n - 1) (PowerSeries.derivative F * h ^ n) := by
  by_cases hN0 : N = 0
  · subst hN0; have := subsingleton_of_pow_zero_eq_bot hN; exact Subsingleton.elim _ _
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  set τ : A := lagrangeFixedPoint N h
  have hτ_pow : τ ^ N = 0 := ideal_pow_elem_eq_zero hN (lagrangeFixedPoint_mem N hh)
  have hterm : ∀ n ∈ Ico 1 N, algebraMap ℚ A (1 / (n : ℚ)) *
        PowerSeries.coeff (n - 1) (PowerSeries.derivative F * h ^ n) =
      PowerSeries.coeff n (F * h ^ n) -
        PowerSeries.coeff (n - 1) (F * PowerSeries.derivative h * h ^ (n - 1)) := fun n hn ↦ by
    have hn1 : 1 ≤ n := (mem_Ico.mp hn).1
    have hcoeff := congrArg (PowerSeries.coeff (n - 1))
      (show PowerSeries.derivative (F * h ^ n) = PowerSeries.derivative F * h ^ n +
        (n : PowerSeries A) * (F * PowerSeries.derivative h * h ^ (n - 1)) by
        rw [Derivation.leibniz, PowerSeries.derivative_pow, smul_eq_mul, smul_eq_mul]; ring)
    rw [PowerSeries.coeff_derivative, Nat.sub_add_cancel hn1, map_add,
      show PowerSeries.coeff (n - 1) ((n : PowerSeries A) * (F * PowerSeries.derivative h *
        h ^ (n - 1))) = (n : A) * PowerSeries.coeff (n - 1) (F * PowerSeries.derivative h *
          h ^ (n - 1)) by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul],
      show ((n - 1 : ℕ) : A) + 1 = (n : A) by
        simpa [Nat.cast_add, Nat.cast_one] using
          congrArg (Nat.cast : ℕ → A) (Nat.sub_add_cancel hn1)] at hcoeff
    have hmul : PowerSeries.coeff (n - 1) (PowerSeries.derivative F * h ^ n) =
        (n : A) * (PowerSeries.coeff n (F * h ^ n) -
          PowerSeries.coeff (n - 1) (F * PowerSeries.derivative h * h ^ (n - 1))) := by
      linear_combination -hcoeff
    rw [hmul, ← mul_assoc, algebraMap_rat_inv_mul_nat (by omega), one_mul]
  have hsum_eq : PowerSeries.coeff 0 F + ∑ n ∈ Ico 1 N, algebraMap ℚ A (1 / (n : ℚ)) *
        PowerSeries.coeff (n - 1) (PowerSeries.derivative F * h ^ n) =
      ∑ n ∈ range N, PowerSeries.coeff n (F * (1 - PowerSeries.derivative h) * h ^ n) := by
    rw [sum_congr rfl hterm, sum_sub_distrib, ← add_sub_assoc]
    have h1 : PowerSeries.coeff 0 F + ∑ n ∈ Ico 1 N, PowerSeries.coeff n (F * h ^ n) =
        ∑ n ∈ range N, PowerSeries.coeff n (F * h ^ n) := by
      rw [sum_range_eq_zero_add_Ico hN1]; simp
    have h2 : ∑ n ∈ Ico 1 N,
          PowerSeries.coeff (n - 1) (F * PowerSeries.derivative h * h ^ (n - 1)) =
        ∑ m ∈ range N, PowerSeries.coeff m (F * PowerSeries.derivative h * h ^ m) := by
      rw [sum_Ico_shift N (fun m ↦ PowerSeries.coeff m (F * PowerSeries.derivative h * h ^ m)),
        show range N = insert (N - 1) (range (N - 1)) by
          ext k; simp only [mem_range, mem_insert]; omega,
        sum_insert notMem_range_self, mul_assoc F, powerSeries_deriv_mul_pow_eq_zero hN hh hN1,
        mul_zero, map_zero, zero_add]
    rw [h1, h2, ← sum_sub_distrib]
    exact sum_congr rfl fun n _ ↦ by rw [← map_sub]; congr 1; ring
  rw [hsum_eq]
  obtain ⟨Q, hQ_mem, hQ_eq⟩ := lagrange_factor_quotient hN1 hN hh
  let U : PowerSeries A := 1 - Q
  have hfac : PowerSeries.X - h = (PowerSeries.X - PowerSeries.C τ) * U := by
    calc PowerSeries.X - h = (PowerSeries.X - PowerSeries.C τ) - (h - PowerSeries.C τ) := by ring
      _ = (PowerSeries.X - PowerSeries.C τ) * U := by rw [← hQ_eq]; ring
  have hderiv_fac : 1 - PowerSeries.derivative h =
      U + (PowerSeries.X - PowerSeries.C τ) * PowerSeries.derivative U := by
    have hd := congrArg PowerSeries.derivative hfac
    simp only [map_sub, PowerSeries.derivative_X, Derivation.leibniz, PowerSeries.derivative_C,
      sub_zero, smul_eq_mul, mul_one] at hd; rw [hd, add_comm]
  let Uinv : PowerSeries A := ∑ m ∈ range N, Q ^ m
  have hU_coe : (U : LaurentSeries A) * (Uinv : LaurentSeries A) = 1 := by
    rw [← map_mul, show U * Uinv = 1 by
      have : (1 - Q) * ∑ m ∈ range N, Q ^ m = 1 - Q ^ N := by
        linear_combination -(geom_sum_mul Q N)
      rw [show U * Uinv = _ from rfl, this, powerSeries_pow_eq_zero hN hQ_mem, sub_zero], map_one]
  let S : LaurentSeries A :=
    ∑ n ∈ range N, (h : LaurentSeries A) ^ n * HahnSeries.single (-((n + 1 : ℕ) : ℤ)) 1
  let T : LaurentSeries A :=
    ∑ m ∈ range N, ((PowerSeries.C τ : PowerSeries A) : LaurentSeries A) ^ m *
      HahnSeries.single (-((m + 1 : ℕ) : ℤ)) 1
  have hS_inv : ((PowerSeries.X - h : PowerSeries A) : LaurentSeries A) * S = 1 :=
    laurent_geom_inv h (powerSeries_pow_eq_zero hN hh)
  have hT_inv : ((PowerSeries.X - PowerSeries.C τ : PowerSeries A) : LaurentSeries A) * T = 1 :=
    laurent_geom_inv (PowerSeries.C τ) (by rw [← map_pow, hτ_pow, map_zero])
  have hS_eq : S = T * (Uinv : LaurentSeries A) := by
    have hmul : ((PowerSeries.X - h : PowerSeries A) : LaurentSeries A) *
        (T * (Uinv : LaurentSeries A)) = 1 := by
      rw [hfac, map_mul]
      calc _ = (((PowerSeries.X - PowerSeries.C τ : PowerSeries A) : LaurentSeries A) * T) *
            ((U : LaurentSeries A) * (Uinv : LaurentSeries A)) := by ring
        _ = 1 := by rw [hT_inv, hU_coe, one_mul]
    calc S = S * (((PowerSeries.X - h : PowerSeries A) : LaurentSeries A) *
            (T * (Uinv : LaurentSeries A))) := by rw [hmul, mul_one]
      _ = (((PowerSeries.X - h : PowerSeries A) : LaurentSeries A) * S) *
            (T * (Uinv : LaurentSeries A)) := by ring
      _ = T * (Uinv : LaurentSeries A) := by rw [hS_inv, one_mul]
  have hkey : ((1 - PowerSeries.derivative h : PowerSeries A) : LaurentSeries A) * S =
      T + ((PowerSeries.derivative U * Uinv : PowerSeries A) : LaurentSeries A) := by
    rw [hderiv_fac, hS_eq, map_add, map_mul, add_mul, map_mul,
      show (U : LaurentSeries A) * (T * (Uinv : LaurentSeries A)) = T by
        calc _ = T * ((U : LaurentSeries A) * (Uinv : LaurentSeries A)) := by ring
          _ = T := by rw [hU_coe, mul_one],
      show ((PowerSeries.X - PowerSeries.C τ : PowerSeries A) : LaurentSeries A) *
          (PowerSeries.derivative U : LaurentSeries A) * (T * (Uinv : LaurentSeries A)) =
        (PowerSeries.derivative U : LaurentSeries A) * (Uinv : LaurentSeries A) by
        calc _ = (((PowerSeries.X - PowerSeries.C τ : PowerSeries A) : LaurentSeries A) * T) *
              ((PowerSeries.derivative U : LaurentSeries A) * (Uinv : LaurentSeries A)) := by ring
          _ = _ := by rw [hT_inv, one_mul]]
  have hlhs_res : ((F : LaurentSeries A) *
      (((1 - PowerSeries.derivative h : PowerSeries A) : LaurentSeries A) * S)).coeff (-1) =
      ∑ n ∈ range N, PowerSeries.coeff n (F * (1 - PowerSeries.derivative h) * h ^ n) := by
    rw [← mul_assoc, ← map_mul, mul_sum, HahnSeries.coeff_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [← mul_assoc, ← map_pow, ← map_mul, mul_comm _ (HahnSeries.single _ _),
      HahnSeries.coeff_single_mul, one_mul,
      show (-1 : ℤ) - (-((n + 1 : ℕ) : ℤ)) = (n : ℤ) by push_cast; omega,
      LaurentSeries.coeff_coe_powerSeries]
  have hrhs_res : ((F : LaurentSeries A) *
      (T + ((PowerSeries.derivative U * Uinv : PowerSeries A) : LaurentSeries A))).coeff (-1) =
      evalNilp N F τ := by
    rw [mul_add, ← map_mul, HahnSeries.coeff_add,
      coeff_coe_powerSeries_neg _ (by omega), add_zero,
      mul_sum, HahnSeries.coeff_sum, evalNilp_def]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [HahnSeries.ofPowerSeries_C, ← map_pow HahnSeries.C, HahnSeries.C_apply,
      HahnSeries.single_mul_single, mul_one, zero_add, mul_comm, HahnSeries.coeff_single_mul,
      show (-1 : ℤ) - (-((m + 1 : ℕ) : ℤ)) = (m : ℤ) by push_cast; omega,
      LaurentSeries.coeff_coe_powerSeries, mul_comm]
  rw [← hrhs_res, ← hkey, hlhs_res]

end LagrangeInversion

end PaperLib.AlgebraicGeometry
