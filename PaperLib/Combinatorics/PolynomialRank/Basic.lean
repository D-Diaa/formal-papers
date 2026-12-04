/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Combinatorics.Nullstellensatz

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Polynomial Ranks, Restricted-Alphabet Vanishing, and Fiber Equidistribution

This module provides the foundational definitions and elementary theory of Green–Tao degree-$d$
polynomial ranks, relative ranks on product alphabets `S ^ σ`, coordinate determination, and
Fourier-analytic fiber-probability bounds on product boxes `S ^ n ⊆ (ZMod p) ^ n`.

## Main declarations

* `MvPolynomial.HasPolyProductRank`: predicate that `P` factors as a finite product of
  polynomials of total degree at most `d`.
* `MvPolynomial.HasDegreeRankLe`: predicate that `P` is a sum of `k` terms of product rank at
  most `1` in degree `d` whose total degrees do not exceed `P.totalDegree`.
* `MvPolynomial.HasDegreeZeroRankLe`: predicate that `P` is a sum of `k` monomials, equivalent
  to `#P.support ≤ k`.
* `MvPolynomial.HasPolyRankLe`, `MvPolynomial.polyRank`: unified degree-`d` polynomial rank
  (`HasDegreeZeroRankLe` for `d = 0`, `HasDegreeRankLe` for `d ≥ 1`).
* `MvPolynomial.VanishesOnPi`: vanishing on all `x : σ → R` with `∀ i, x i ∈ S`, with the
  combinatorial Nullstellensatz bridges `MvPolynomial.eq_zero_of_vanishesOnPi_finset` and
  `MvPolynomial.vanishesOnPi_univ_zmod_iff`.
* `MvPolynomial.HasRelPolyRankLe`, `MvPolynomial.relPolyRank`: degree-`d` polynomial rank
  modulo polynomials of degree at most `P.totalDegree` vanishing on `S ^ σ`.
* `MvPolynomial.relPolyRank_sum_sq_sub_X_eq_zero`, `MvPolynomial.polyRank_one_sum_sq_sub_X_le`,
  `MvPolynomial.ceil_half_le_polyRank_one_sum_sq_sub_X`,
  `MvPolynomial.polyRank_one_sum_sq_sub_X_eq_of_ordered`: rank dichotomy for
  `∑ i, (X i ^ 2 - X i)` on `{0, 1} ^ n` versus globally.
* `MvPolynomial.IsDeterminedBy`: `k`-determination (`#P.vars ≤ k`).
* `ZMod.polyBoxAvg`, `ZMod.piFiberProb`, `ZMod.abs_piFiberProb_cons_sub_div_le`: box-averaged
  Fourier biases, product-box fiber probabilities, and the multidimensional Fourier
  equidistribution bound.
-/

@[expose] public section

open Finset

namespace MvPolynomial

section ProductRank

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- A multivariate polynomial `P` has degree-`d` product rank at most `1` if it can be written as
a finite product of polynomials each of total degree at most `d`. -/
def HasPolyProductRank (d : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∃ (m : ℕ) (f : Fin m → MvPolynomial σ R), (∀ i, (f i).totalDegree ≤ d) ∧ P = ∏ i, f i

/-- Definitional unfolding of `MvPolynomial.HasPolyProductRank`. -/
theorem hasPolyProductRank_def (d : ℕ) (P : MvPolynomial σ R) :
    HasPolyProductRank d P =
      (∃ (m : ℕ) (f : Fin m → MvPolynomial σ R), (∀ i, (f i).totalDegree ≤ d) ∧ P = ∏ i, f i) :=
  rfl

/-- Every polynomial of total degree at most `d` has degree-`d` product rank at most `1`. -/
theorem HasPolyProductRank.of_totalDegree_le {d : ℕ} {P : MvPolynomial σ R}
    (hP : P.totalDegree ≤ d) : HasPolyProductRank d P :=
  ⟨1, fun _ ↦ P, fun _ ↦ hP, by simp⟩

/-- The zero polynomial has degree-`d` product rank at most `1`. -/
theorem hasPolyProductRank_zero (d : ℕ) : HasPolyProductRank d (0 : MvPolynomial σ R) :=
  .of_totalDegree_le (by simp)

/-- The unit polynomial `1` has degree-`d` product rank at most `1`. -/
theorem hasPolyProductRank_one (d : ℕ) : HasPolyProductRank d (1 : MvPolynomial σ R) :=
  .of_totalDegree_le (by simp)

/-- Every constant polynomial `C r` has degree-`d` product rank at most `1`. -/
theorem hasPolyProductRank_C (d : ℕ) (r : R) : HasPolyProductRank d (C r : MvPolynomial σ R) :=
  .of_totalDegree_le (by simp)

/-- For `1 ≤ d`, every variable `X x` has degree-`d` product rank at most `1`. -/
theorem hasPolyProductRank_X {d : ℕ} (hd : 1 ≤ d) (x : σ) :
    HasPolyProductRank d (X x : MvPolynomial σ R) := by
  refine .of_totalDegree_le ((totalDegree_monomial_le (Finsupp.single x 1) (1 : R)).trans ?_)
  simpa using hd

/-- A polynomial has degree-`0` product rank at most `1` if and only if its total degree is `0`. -/
theorem hasPolyProductRank_zero_iff {P : MvPolynomial σ R} :
    HasPolyProductRank 0 P ↔ P.totalDegree = 0 := by
  refine ⟨fun ⟨m, f, hf, hP⟩ ↦ ?_, fun hP ↦ .of_totalDegree_le hP.le⟩
  rw [hP]
  exact Nat.eq_zero_of_le_zero
    ((totalDegree_finsetProd _ _).trans (by simp [Nat.eq_zero_of_le_zero (hf _)]))

/-- `HasPolyProductRank d` is monotone in the degree bound `d`. -/
theorem HasPolyProductRank.mono {d d' : ℕ} {P : MvPolynomial σ R}
    (hP : HasPolyProductRank d P) (hdd' : d ≤ d') : HasPolyProductRank d' P := by
  rcases hP with ⟨m, f, hf, rfl⟩
  exact ⟨m, f, fun i ↦ (hf i).trans hdd', rfl⟩

/-- `HasPolyProductRank d` is closed under multiplication. -/
theorem HasPolyProductRank.mul {d : ℕ} {P Q : MvPolynomial σ R}
    (hP : HasPolyProductRank d P) (hQ : HasPolyProductRank d Q) :
    HasPolyProductRank d (P * Q) := by
  rcases hP with ⟨m₁, f₁, hf₁, rfl⟩
  rcases hQ with ⟨m₂, f₂, hf₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.append f₁ f₂, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa using hf₁ i₁
    · simpa using hf₂ i₂
  · rw [Fin.prod_univ_add]
    simp

/-- `HasPolyProductRank d` is closed under finite products. -/
theorem HasPolyProductRank.finsetProd {ι : Type*} {d : ℕ} (s : Finset ι)
    (g : ι → MvPolynomial σ R) (hg : ∀ i ∈ s, HasPolyProductRank d (g i)) :
    HasPolyProductRank d (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPolyProductRank_one d
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- `HasPolyProductRank d` is closed under natural-number powers. -/
theorem HasPolyProductRank.pow {d : ℕ} {P : MvPolynomial σ R}
    (hP : HasPolyProductRank d P) (k : ℕ) : HasPolyProductRank d (P ^ k) := by
  induction k with
  | zero => simpa using hasPolyProductRank_one d
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hP

private lemma hasPolyProductRank_one_monomial (m : σ →₀ ℕ) (c : R) :
    HasPolyProductRank 1 (monomial m c) := by
  rw [monomial_eq]
  refine (hasPolyProductRank_C 1 c).mul ?_
  refine HasPolyProductRank.finsetProd _ _ fun x _ ↦ ?_
  exact (hasPolyProductRank_X le_rfl x).pow (m x)

end CommSemiring

section CommRing

variable {σ R : Type*} [CommRing R]

/-- `HasPolyProductRank d` is closed under negation. -/
theorem HasPolyProductRank.neg {d : ℕ} {P : MvPolynomial σ R}
    (hP : HasPolyProductRank d P) : HasPolyProductRank d (-P) := by
  rw [show -P = C (-1 : R) * P by simp]
  exact (hasPolyProductRank_C d (-1)).mul hP

end CommRing

end ProductRank

section DegreeRank

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- A polynomial `P` has degree-`d` rank at most `k` (`HasDegreeRankLe d k P`) if it can be
written as a sum of `k` polynomials of degree-`d` product rank at most `1`, each with total degree
at most `P.totalDegree`. -/
def HasDegreeRankLe (d k : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∃ Q : Fin k → MvPolynomial σ R,
    (∀ i, HasPolyProductRank d (Q i) ∧ (Q i).totalDegree ≤ P.totalDegree) ∧ P = ∑ i, Q i

/-- Definitional unfolding of `MvPolynomial.HasDegreeRankLe`. -/
theorem hasDegreeRankLe_def (d k : ℕ) (P : MvPolynomial σ R) :
    HasDegreeRankLe d k P =
      (∃ Q : Fin k → MvPolynomial σ R,
        (∀ i, HasPolyProductRank d (Q i) ∧ (Q i).totalDegree ≤ P.totalDegree) ∧ P = ∑ i, Q i) :=
  rfl

/-- The zero polynomial has degree-`d` rank at most `k` for all `d` and `k`. -/
theorem hasDegreeRankLe_zero (d k : ℕ) : HasDegreeRankLe d k (0 : MvPolynomial σ R) :=
  ⟨fun _ ↦ 0, fun _ ↦ ⟨hasPolyProductRank_zero d, le_rfl⟩, by simp⟩

/-- A polynomial has degree-`d` rank `0` if and only if it is the zero polynomial. -/
theorem hasDegreeRankLe_zero_right {d : ℕ} {P : MvPolynomial σ R} :
    HasDegreeRankLe d 0 P ↔ P = 0 := by
  refine ⟨fun ⟨Q, _, hP⟩ ↦ ?_, fun hP ↦ hP ▸ hasDegreeRankLe_zero d 0⟩
  simpa using hP

/-- Every constant polynomial `C r` has degree-`d` rank at most `1`. -/
theorem hasDegreeRankLe_C (d : ℕ) (r : R) : HasDegreeRankLe d 1 (C r : MvPolynomial σ R) :=
  ⟨fun _ ↦ C r, fun _ ↦ ⟨hasPolyProductRank_C d r, le_rfl⟩, by simp⟩

/-- `HasDegreeRankLe` is monotone in the degree bound `d`. -/
theorem HasDegreeRankLe.mono_deg {d d' k : ℕ} {P : MvPolynomial σ R}
    (hP : HasDegreeRankLe d k P) (hdd' : d ≤ d') : HasDegreeRankLe d' k P := by
  rcases hP with ⟨Q, hQ, rfl⟩
  exact ⟨Q, fun i ↦ ⟨(hQ i).1.mono hdd', (hQ i).2⟩, rfl⟩

/-- `HasDegreeRankLe` is monotone in the rank bound `k`. -/
theorem HasDegreeRankLe.mono_rank {d k k' : ℕ} {P : MvPolynomial σ R}
    (hP : HasDegreeRankLe d k P) (hkk' : k ≤ k') : HasDegreeRankLe d k' P := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  rcases hP with ⟨Q, hQ, rfl⟩
  refine ⟨Fin.append Q (fun _ : Fin r ↦ 0), fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa using hQ i₁
    · simp only [Fin.append_right]
      exact ⟨hasPolyProductRank_zero d, Nat.zero_le _⟩
  · rw [Fin.sum_univ_add]
    simp

/-- Every polynomial of total degree at most `d` has degree-`d` rank at most `1`. -/
theorem HasDegreeRankLe.of_totalDegree_le {d : ℕ} {P : MvPolynomial σ R}
    (hP : P.totalDegree ≤ d) : HasDegreeRankLe d 1 P :=
  ⟨fun _ ↦ P, fun _ ↦ ⟨.of_totalDegree_le hP, le_rfl⟩, by simp⟩

end CommSemiring

section CommRing

variable {σ R : Type*} [CommRing R]

/-- `HasDegreeRankLe` is closed under negation. -/
theorem HasDegreeRankLe.neg {d k : ℕ} {P : MvPolynomial σ R}
    (hP : HasDegreeRankLe d k P) : HasDegreeRankLe d k (-P) := by
  rcases hP with ⟨Q, hQ, rfl⟩
  refine ⟨fun i ↦ -Q i, fun i ↦ ⟨(hQ i).1.neg, ?_⟩, ?_⟩
  · simpa [totalDegree_neg] using (hQ i).2
  · simp

end CommRing

end DegreeRank

section DegreeZeroRank

variable {σ R : Type*} [CommSemiring R]

/-- A polynomial `P` has degree-`0` rank at most `k` (`HasDegreeZeroRankLe k P`) if it can be
written as a sum of `k` monomials. -/
def HasDegreeZeroRankLe (k : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∃ (c : Fin k → R) (m : Fin k → (σ →₀ ℕ)), P = ∑ i, monomial (m i) (c i)

/-- Definitional unfolding of `MvPolynomial.HasDegreeZeroRankLe`. -/
theorem hasDegreeZeroRankLe_def (k : ℕ) (P : MvPolynomial σ R) :
    HasDegreeZeroRankLe k P =
      (∃ (c : Fin k → R) (m : Fin k → (σ →₀ ℕ)), P = ∑ i, monomial (m i) (c i)) :=
  rfl

private lemma sum_equivFin_support_monomial (P : MvPolynomial σ R) :
    (∑ i : Fin #P.support, monomial (P.support.equivFin.symm i).1
      (P.coeff (P.support.equivFin.symm i).1)) = P := by
  calc
    _ = ∑ s : P.support, monomial s.1 (P.coeff s.1) :=
      Equiv.sum_comp P.support.equivFin.symm (fun s : P.support ↦ monomial s.1 (P.coeff s.1))
    _ = ∑ s ∈ P.support, monomial s (P.coeff s) :=
      Finset.sum_coe_sort P.support (fun s ↦ monomial s (P.coeff s))
    _ = P := P.as_sum.symm

/-- `P` has degree-`0` rank at most `k` if and only if its monomial support has size at most `k`. -/
theorem hasDegreeZeroRankLe_iff_card_support {k : ℕ} {P : MvPolynomial σ R} :
    HasDegreeZeroRankLe k P ↔ #P.support ≤ k := by
  classical
  constructor
  · rintro ⟨c, m, rfl⟩
    have hsub : (∑ i : Fin k, monomial (m i) (c i)).support ⊆ Finset.univ.image m := by
      intro s hs
      rw [mem_support_iff] at hs
      simp only [coeff_sum] at hs
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
      rw [coeff_monomial] at hi
      split_ifs at hi with him
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, him⟩
      · exact absurd rfl hi
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · intro hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    let e : Fin #P.support ≃ P.support := P.support.equivFin.symm
    refine ⟨Fin.append (fun i ↦ P.coeff (e i).1) (fun _ : Fin r ↦ 0),
      Fin.append (fun i ↦ (e i).1) (fun _ : Fin r ↦ 0), ?_⟩
    rw [Fin.sum_univ_add]
    simpa [e] using (sum_equivFin_support_monomial P).symm

/-- A polynomial has degree-`0` rank `0` if and only if it is the zero polynomial. -/
theorem hasDegreeZeroRankLe_zero_iff {P : MvPolynomial σ R} :
    HasDegreeZeroRankLe 0 P ↔ P = 0 := by
  rw [hasDegreeZeroRankLe_iff_card_support, Nat.le_zero, Finset.card_eq_zero, support_eq_empty]

/-- Every constant polynomial `C r` has degree-`0` rank at most `1`. -/
theorem hasDegreeZeroRankLe_C (r : R) : HasDegreeZeroRankLe 1 (C r : MvPolynomial σ R) :=
  ⟨fun _ ↦ r, fun _ ↦ 0, by rw [C_apply]; simp⟩

/-- `HasDegreeZeroRankLe` is monotone in the rank bound `k`. -/
theorem HasDegreeZeroRankLe.mono {k k' : ℕ} {P : MvPolynomial σ R}
    (hP : HasDegreeZeroRankLe k P) (hkk' : k ≤ k') : HasDegreeZeroRankLe k' P :=
  hasDegreeZeroRankLe_iff_card_support.mpr
    ((hasDegreeZeroRankLe_iff_card_support.mp hP).trans hkk')

/-- A polynomial of degree-`0` rank at most `k` has degree-`1` rank at most `k`. -/
theorem HasDegreeZeroRankLe.hasDegreeRankLe_one {k : ℕ} {P : MvPolynomial σ R}
    (hP : HasDegreeZeroRankLe k P) : HasDegreeRankLe 1 k P := by
  have hk : #P.support ≤ k := hasDegreeZeroRankLe_iff_card_support.mp hP
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  let e : Fin #P.support ≃ P.support := P.support.equivFin.symm
  refine ⟨Fin.append (fun i ↦ monomial (e i).1 (P.coeff (e i).1)) (fun _ : Fin r ↦ 0),
    fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simp only [Fin.append_left]
      exact ⟨hasPolyProductRank_one_monomial _ _,
        (totalDegree_monomial_le _ _).trans (le_totalDegree (e i₁).2)⟩
    · simp only [Fin.append_right]
      exact ⟨hasPolyProductRank_zero 1, Nat.zero_le _⟩
  · rw [Fin.sum_univ_add]
    simpa [e] using (sum_equivFin_support_monomial P).symm

end DegreeZeroRank

section PolyRank

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- Unified predicate that `P` has degree-`d` polynomial rank at most `k`: for `d = 0` this is
`HasDegreeZeroRankLe k P`, and for `d ≥ 1` this is `HasDegreeRankLe d k P`. -/
def HasPolyRankLe (d k : ℕ) (P : MvPolynomial σ R) : Prop :=
  if d = 0 then HasDegreeZeroRankLe k P else HasDegreeRankLe d k P

/-- Definitional unfolding of `MvPolynomial.HasPolyRankLe`. -/
theorem hasPolyRankLe_def (d k : ℕ) (P : MvPolynomial σ R) :
    HasPolyRankLe d k P = if d = 0 then HasDegreeZeroRankLe k P else HasDegreeRankLe d k P :=
  rfl

/-- At degree `0`, `HasPolyRankLe 0` reduces to `HasDegreeZeroRankLe`. -/
@[simp, grind =]
theorem hasPolyRankLe_zero_eq (k : ℕ) (P : MvPolynomial σ R) :
    HasPolyRankLe 0 k P = HasDegreeZeroRankLe k P := by
  simp [HasPolyRankLe]

/-- For nonzero `d`, `HasPolyRankLe d` reduces to `HasDegreeRankLe d`. -/
@[simp, grind =]
theorem hasPolyRankLe_of_ne_zero {d : ℕ} (hd : d ≠ 0) (k : ℕ) (P : MvPolynomial σ R) :
    HasPolyRankLe d k P = HasDegreeRankLe d k P := by
  simp [HasPolyRankLe, hd]

/-- Every polynomial has finite degree-`d` rank. -/
theorem exists_hasPolyRankLe (d : ℕ) (P : MvPolynomial σ R) : ∃ k, HasPolyRankLe d k P := by
  refine ⟨#P.support, ?_⟩
  by_cases hd : d = 0
  · subst hd
    rw [hasPolyRankLe_zero_eq, hasDegreeZeroRankLe_iff_card_support]
  · rw [hasPolyRankLe_of_ne_zero hd]
    have h1 : HasDegreeRankLe 1 (#P.support) P :=
      (hasDegreeZeroRankLe_iff_card_support.mpr le_rfl).hasDegreeRankLe_one
    exact h1.mono_deg (Nat.pos_of_ne_zero hd)

/-- `HasPolyRankLe` is monotone in the degree bound `d`. -/
theorem HasPolyRankLe.mono_deg {d d' k : ℕ} {P : MvPolynomial σ R}
    (hP : HasPolyRankLe d k P) (hdd' : d ≤ d') : HasPolyRankLe d' k P := by
  by_cases hd : d = 0
  · subst hd
    rw [hasPolyRankLe_zero_eq] at hP
    by_cases hd' : d' = 0
    · subst hd'
      simpa using hP
    · rw [hasPolyRankLe_of_ne_zero hd']
      exact hP.hasDegreeRankLe_one.mono_deg (Nat.pos_of_ne_zero hd')
  · have hd' : d' ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hd) hdd')
    rw [hasPolyRankLe_of_ne_zero hd] at hP
    rw [hasPolyRankLe_of_ne_zero hd']
    exact hP.mono_deg hdd'

/-- `HasPolyRankLe` is monotone in the rank bound `k`. -/
theorem HasPolyRankLe.mono_rank {d k k' : ℕ} {P : MvPolynomial σ R}
    (hP : HasPolyRankLe d k P) (hkk' : k ≤ k') : HasPolyRankLe d k' P := by
  by_cases hd : d = 0
  · subst hd
    rw [hasPolyRankLe_zero_eq] at hP ⊢
    exact hP.mono hkk'
  · rw [hasPolyRankLe_of_ne_zero hd] at hP ⊢
    exact hP.mono_rank hkk'

/-- A polynomial has degree-`d` rank `0` if and only if it is the zero polynomial. -/
theorem hasPolyRankLe_zero_right_iff {d : ℕ} {P : MvPolynomial σ R} :
    HasPolyRankLe d 0 P ↔ P = 0 := by
  by_cases hd : d = 0
  · subst hd
    simpa using hasDegreeZeroRankLe_zero_iff
  · simpa [hd] using hasDegreeRankLe_zero_right

/-- Every constant polynomial `C r` has degree-`d` rank at most `1`. -/
theorem hasPolyRankLe_C (d : ℕ) (r : R) : HasPolyRankLe d 1 (C r : MvPolynomial σ R) := by
  by_cases hd : d = 0
  · subst hd
    simpa using hasDegreeZeroRankLe_C r
  · simpa [hd] using hasDegreeRankLe_C d r

/-- Every polynomial of total degree at most `d` has degree-`d` rank at most `1`. -/
theorem hasPolyRankLe_one_of_totalDegree_le {d : ℕ} {P : MvPolynomial σ R}
    (hP : P.totalDegree ≤ d) : HasPolyRankLe d 1 P := by
  by_cases hd : d = 0
  · subst hd
    rw [hasPolyRankLe_zero_eq]
    rw [Nat.le_zero, totalDegree_eq_zero_iff_eq_C] at hP
    rw [hP]
    exact hasDegreeZeroRankLe_C _
  · rw [hasPolyRankLe_of_ne_zero hd]
    exact .of_totalDegree_le hP

/-- Subadditivity of `HasPolyRankLe` over a finite tuple of summands whose degrees do not exceed
the total degree of their sum. -/
theorem hasPolyRankLe_sum_of_degree_le {d r : ℕ} {Q : Fin r → MvPolynomial σ R} {k : Fin r → ℕ}
    (hk : ∀ j, HasPolyRankLe d (k j) (Q j))
    (hdeg : ∀ j, (Q j).totalDegree ≤ (∑ j', Q j').totalDegree) :
    HasPolyRankLe d (∑ j, k j) (∑ j, Q j) := by
  classical
  by_cases hd : d = 0
  · subst hd
    rw [hasPolyRankLe_zero_eq, hasDegreeZeroRankLe_iff_card_support]
    have hsub : (∑ j : Fin r, Q j).support ⊆ Finset.univ.biUnion fun j ↦ (Q j).support := by
      intro s hs
      rw [mem_support_iff, coeff_sum] at hs
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, mem_support_iff.mpr hj⟩
    calc
      #(∑ j : Fin r, Q j).support ≤ #(Finset.univ.biUnion fun j ↦ (Q j).support) :=
        Finset.card_le_card hsub
      _ ≤ ∑ j : Fin r, #(Q j).support := Finset.card_biUnion_le
      _ ≤ ∑ j : Fin r, k j := Finset.sum_le_sum fun j _ ↦
        hasDegreeZeroRankLe_iff_card_support.mp (by simpa using hk j)
  · rw [hasPolyRankLe_of_ne_zero hd]
    have hk' : ∀ j, HasDegreeRankLe d (k j) (Q j) := fun j ↦ by
      simpa [hd] using hk j
    choose T hT hQsum using hk'
    refine ⟨fun idx ↦ T (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2,
      fun idx ↦ ?_, ?_⟩
    · refine ⟨(hT _ _).1, (hT _ _).2.trans (hdeg _)⟩
    · calc
        (∑ j : Fin r, Q j) = ∑ j : Fin r, ∑ i : Fin (k j), T j i :=
          Finset.sum_congr rfl fun j _ ↦ hQsum j
        _ = ∑ p : (j : Fin r) × Fin (k j), T p.1 p.2 :=
          (Fintype.sum_sigma (fun p : (j : Fin r) × Fin (k j) ↦ T p.1 p.2)).symm
        _ = ∑ idx : Fin (∑ j, k j),
            T (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2 :=
          (Equiv.sum_comp finSigmaFinEquiv.symm (fun p : (j : Fin r) × Fin (k j) ↦ T p.1 p.2)).symm

/-- The degree-`d` polynomial rank of `P`, defined as the smallest `k` such that
`HasPolyRankLe d k P`. -/
noncomputable def polyRank (d : ℕ) (P : MvPolynomial σ R) : ℕ :=
  @Nat.find (fun k ↦ HasPolyRankLe d k P) (Classical.decPred _) (exists_hasPolyRankLe d P)

/-- Definitional unfolding of `MvPolynomial.polyRank`. -/
theorem polyRank_def (d : ℕ) (P : MvPolynomial σ R) :
    polyRank d P =
      @Nat.find (fun k ↦ HasPolyRankLe d k P) (Classical.decPred _) (exists_hasPolyRankLe d P) :=
  rfl

/-- `polyRank d P ≤ k` holds if and only if `HasPolyRankLe d k P`. -/
theorem polyRank_le_iff {d k : ℕ} {P : MvPolynomial σ R} :
    polyRank d P ≤ k ↔ HasPolyRankLe d k P := by
  classical
  exact ⟨fun hk ↦ (Nat.find_spec (exists_hasPolyRankLe d P)).mono_rank hk,
    fun h ↦ Nat.find_min' (exists_hasPolyRankLe d P) h⟩

/-- Every polynomial satisfies `HasPolyRankLe` at its own `polyRank`. -/
theorem hasPolyRankLe_polyRank (d : ℕ) (P : MvPolynomial σ R) :
    HasPolyRankLe d (polyRank d P) P := by
  classical
  exact Nat.find_spec (exists_hasPolyRankLe d P)

/-- The zero polynomial has `polyRank d 0 = 0`. -/
@[simp, grind =]
theorem polyRank_zero (d : ℕ) : polyRank d (0 : MvPolynomial σ R) = 0 :=
  Nat.eq_zero_of_le_zero (polyRank_le_iff.mpr (hasPolyRankLe_zero_right_iff.mpr rfl))

/-- Every constant polynomial has degree-`d` rank at most `1`. -/
theorem polyRank_C_le (d : ℕ) (r : R) : polyRank d (C r : MvPolynomial σ R) ≤ 1 :=
  polyRank_le_iff.mpr (hasPolyRankLe_C d r)

/-- `polyRank d P` is antitone in the degree parameter `d`. -/
theorem polyRank_le_polyRank_of_le (P : MvPolynomial σ R) {d d' : ℕ} (hdd' : d ≤ d') :
    polyRank d' P ≤ polyRank d P :=
  polyRank_le_iff.mpr ((hasPolyRankLe_polyRank d P).mono_deg hdd')

/-- At degree `0`, `polyRank 0 P` equals the cardinality of `P.support`. -/
theorem polyRank_eq_card_support (P : MvPolynomial σ R) : polyRank 0 P = #P.support := by
  refine le_antisymm ?_ ?_
  · exact polyRank_le_iff.mpr (by simp [hasDegreeZeroRankLe_iff_card_support])
  · exact hasDegreeZeroRankLe_iff_card_support.mp (by simpa using hasPolyRankLe_polyRank 0 P)

/-- Every polynomial of total degree at most `d` has `polyRank d P ≤ 1`. -/
theorem polyRank_le_one_of_totalDegree_le {d : ℕ} {P : MvPolynomial σ R}
    (hP : P.totalDegree ≤ d) : polyRank d P ≤ 1 :=
  polyRank_le_iff.mpr (hasPolyRankLe_one_of_totalDegree_le hP)

end CommSemiring

section CommRing

variable {σ R : Type*} [CommRing R]

/-- `HasPolyRankLe` is closed under negation. -/
theorem HasPolyRankLe.neg {d k : ℕ} {P : MvPolynomial σ R}
    (hP : HasPolyRankLe d k P) : HasPolyRankLe d k (-P) := by
  by_cases hd : d = 0
  · subst hd
    rw [hasPolyRankLe_zero_eq, hasDegreeZeroRankLe_iff_card_support] at hP ⊢
    simpa using hP
  · rw [hasPolyRankLe_of_ne_zero hd] at hP ⊢
    exact hP.neg

end CommRing

end PolyRank

section Vanishing

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- A polynomial `P` vanishes on the product box `S ^ σ` if `eval x P = 0` for all `x : σ → R`
taking values in `S`. -/
def VanishesOnPi (S : Set R) (P : MvPolynomial σ R) : Prop :=
  ∀ x : σ → R, (∀ i, x i ∈ S) → eval x P = 0

/-- Definitional unfolding of `MvPolynomial.VanishesOnPi`. -/
theorem vanishesOnPi_def (S : Set R) (P : MvPolynomial σ R) :
    VanishesOnPi S P = (∀ x : σ → R, (∀ i, x i ∈ S) → eval x P = 0) :=
  rfl

/-- The zero polynomial vanishes on every product box `S ^ σ`. -/
@[simp]
theorem vanishesOnPi_zero (S : Set R) : VanishesOnPi S (0 : MvPolynomial σ R) :=
  fun _ _ ↦ by simp

/-- Sums of polynomials vanishing on `S ^ σ` vanish on `S ^ σ`. -/
theorem VanishesOnPi.add {S : Set R} {P Q : MvPolynomial σ R}
    (hP : VanishesOnPi S P) (hQ : VanishesOnPi S Q) : VanishesOnPi S (P + Q) :=
  fun x hx ↦ by simp [hP x hx, hQ x hx]

/-- Left multiples of polynomials vanishing on `S ^ σ` vanish on `S ^ σ`. -/
theorem VanishesOnPi.mul_left {S : Set R} (P : MvPolynomial σ R) {Q : MvPolynomial σ R}
    (hQ : VanishesOnPi S Q) : VanishesOnPi S (P * Q) :=
  fun x hx ↦ by simp [hQ x hx]

/-- Right multiples of polynomials vanishing on `S ^ σ` vanish on `S ^ σ`. -/
theorem VanishesOnPi.mul_right {S : Set R} {P : MvPolynomial σ R} (hP : VanishesOnPi S P)
    (Q : MvPolynomial σ R) : VanishesOnPi S (P * Q) :=
  fun x hx ↦ by simp [hP x hx]

/-- Finite sums of polynomials vanishing on `S ^ σ` vanish on `S ^ σ`. -/
theorem VanishesOnPi.finsetSum {ι : Type*} {S : Set R} (s : Finset ι)
    (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, VanishesOnPi S (f i)) :
    VanishesOnPi S (∑ i ∈ s, f i) := fun x hx ↦ by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi ↦ hf i hi x hx

end CommSemiring

section CommRing

variable {σ R : Type*} [CommRing R]

/-- Negations of polynomials vanishing on `S ^ σ` vanish on `S ^ σ`. -/
theorem VanishesOnPi.neg {S : Set R} {P : MvPolynomial σ R}
    (hP : VanishesOnPi S P) : VanishesOnPi S (-P) :=
  fun x hx ↦ by simp [hP x hx]

/-- Differences of polynomials vanishing on `S ^ σ` vanish on `S ^ σ`. -/
theorem VanishesOnPi.sub {S : Set R} {P Q : MvPolynomial σ R}
    (hP : VanishesOnPi S P) (hQ : VanishesOnPi S Q) : VanishesOnPi S (P - Q) :=
  fun x hx ↦ by simp [hP x hx, hQ x hx]

/-- Combinatorial Nullstellensatz over a finite product box `S ^ σ`: a polynomial over a domain
with partial degree `< #S` in each variable that vanishes on `S ^ σ` must be `0`. -/
theorem eq_zero_of_vanishesOnPi_finset [IsDomain R] [Finite σ]
    {S : Finset R} {P : MvPolynomial σ R} (hdeg : ∀ i, P.degreeOf i < #S)
    (hvan : VanishesOnPi (S : Set R) P) : P = 0 :=
  eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ S) hdeg fun x hx ↦ hvan x hx

/-- Over `ZMod p` for prime `p`, a polynomial with partial degree `< p` in each variable vanishes
everywhere on `(ZMod p) ^ σ` if and only if it is the zero polynomial. -/
theorem vanishesOnPi_univ_zmod_iff {p : ℕ} [Fact p.Prime] {σ : Type*} [Finite σ]
    {P : MvPolynomial σ (ZMod p)} (hdeg : ∀ i, P.degreeOf i < p) :
    VanishesOnPi (Set.univ : Set (ZMod p)) P ↔ P = 0 := by
  refine ⟨fun hvan ↦ ?_, fun h0 ↦ by simp [h0]⟩
  exact eq_zero_of_vanishesOnPi_finset (S := Finset.univ)
    (by simpa [ZMod.card] using hdeg) (by simpa using hvan)

end CommRing

end Vanishing

section RelPolyRank

variable {σ R : Type*} [CommRing R]

/-- A polynomial `P` has degree-`d` relative rank at most `k` with respect to `S` if there
exists `P₀` of total degree at most `P.totalDegree` vanishing on `S ^ σ` such that
`HasPolyRankLe d k (P - P₀)`. -/
def HasRelPolyRankLe (d : ℕ) (S : Set R) (k : ℕ) (P : MvPolynomial σ R) : Prop :=
  ∃ P₀ : MvPolynomial σ R,
    P₀.totalDegree ≤ P.totalDegree ∧ VanishesOnPi S P₀ ∧ HasPolyRankLe d k (P - P₀)

/-- Definitional unfolding of `MvPolynomial.HasRelPolyRankLe`. -/
theorem hasRelPolyRankLe_def (d : ℕ) (S : Set R) (k : ℕ) (P : MvPolynomial σ R) :
    HasRelPolyRankLe d S k P =
      (∃ P₀ : MvPolynomial σ R,
        P₀.totalDegree ≤ P.totalDegree ∧ VanishesOnPi S P₀ ∧ HasPolyRankLe d k (P - P₀)) :=
  rfl

/-- An absolute rank bound implies the same relative rank bound on every `S ^ σ`. -/
theorem HasRelPolyRankLe.of_hasPolyRankLe {d k : ℕ} {P : MvPolynomial σ R}
    (hP : HasPolyRankLe d k P) (S : Set R) : HasRelPolyRankLe d S k P :=
  ⟨0, by simp, vanishesOnPi_zero S, by simpa using hP⟩

/-- Every polynomial has finite relative degree-`d` rank on `S ^ σ`. -/
theorem exists_hasRelPolyRankLe (d : ℕ) (S : Set R) (P : MvPolynomial σ R) :
    ∃ k, HasRelPolyRankLe d S k P :=
  let ⟨k, hk⟩ := exists_hasPolyRankLe d P
  ⟨k, HasRelPolyRankLe.of_hasPolyRankLe hk S⟩

/-- Relative rank at most `k` on `S ^ σ` is equivalent to agreement on `S ^ σ` with a polynomial
`Q` of total degree at most `P.totalDegree` and absolute rank at most `k`. -/
theorem hasRelPolyRankLe_iff_exists_eqOn {d : ℕ} {S : Set R} {k : ℕ} {P : MvPolynomial σ R} :
    HasRelPolyRankLe d S k P ↔
      ∃ Q : MvPolynomial σ R,
        Q.totalDegree ≤ P.totalDegree ∧
          (∀ x : σ → R, (∀ i, x i ∈ S) → eval x P = eval x Q) ∧ HasPolyRankLe d k Q := by
  constructor
  · rintro ⟨P₀, hdeg, hvan, hrk⟩
    refine ⟨P - P₀, (totalDegree_sub P P₀).trans (max_le le_rfl hdeg), fun x hx ↦ ?_, hrk⟩
    simp [hvan x hx]
  · rintro ⟨Q, hdeg, heq, hrk⟩
    refine ⟨P - Q, (totalDegree_sub P Q).trans (max_le le_rfl hdeg), fun x hx ↦ ?_, ?_⟩
    · simp [heq x hx]
    · simpa using hrk

/-- `HasRelPolyRankLe` is monotone in the degree bound `d`. -/
theorem HasRelPolyRankLe.mono_deg {d d' : ℕ} {S : Set R} {k : ℕ} {P : MvPolynomial σ R}
    (hP : HasRelPolyRankLe d S k P) (hdd' : d ≤ d') : HasRelPolyRankLe d' S k P := by
  rcases hP with ⟨P₀, hdeg, hvan, hrk⟩
  exact ⟨P₀, hdeg, hvan, hrk.mono_deg hdd'⟩

/-- `HasRelPolyRankLe` is monotone in the rank bound `k`. -/
theorem HasRelPolyRankLe.mono_rank {d : ℕ} {S : Set R} {k k' : ℕ} {P : MvPolynomial σ R}
    (hP : HasRelPolyRankLe d S k P) (hkk' : k ≤ k') : HasRelPolyRankLe d S k' P := by
  rcases hP with ⟨P₀, hdeg, hvan, hrk⟩
  exact ⟨P₀, hdeg, hvan, hrk.mono_rank hkk'⟩

/-- `HasRelPolyRankLe` is antitone in the alphabet set `S`. -/
theorem HasRelPolyRankLe.mono_set {d : ℕ} {S T : Set R} {k : ℕ} {P : MvPolynomial σ R}
    (hP : HasRelPolyRankLe d T k P) (hST : S ⊆ T) : HasRelPolyRankLe d S k P := by
  rcases hP with ⟨P₀, hdeg, hvan, hrk⟩
  exact ⟨P₀, hdeg, fun x hx ↦ hvan x fun i ↦ hST (hx i), hrk⟩

/-- If `S` is a subsingleton (including `S = ∅`), then every polynomial coincides on `S ^ σ`
with a constant polynomial (namely `C (constantCoeff P)` when `S = ∅`), so it has relative rank
at most `1`. -/
theorem hasRelPolyRankLe_one_of_subsingleton {d : ℕ} {S : Set R} (hS : S.Subsingleton)
    (P : MvPolynomial σ R) : HasRelPolyRankLe d S 1 P := by
  refine hasRelPolyRankLe_iff_exists_eqOn.mpr ?_
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    refine ⟨C (eval (fun _ ↦ a) P), by simp, fun x hx ↦ ?_, hasPolyRankLe_C d _⟩
    have hxa : x = fun _ ↦ a := funext fun i ↦ hS (hx i) ha
    simp [hxa]
  · refine ⟨C (constantCoeff P), by simp, fun x hx ↦ ?_, hasPolyRankLe_C d _⟩
    by_cases hσ : Nonempty σ
    · obtain ⟨i⟩ := hσ
      exact absurd ⟨x i, hx i⟩ hne
    · have : IsEmpty σ := not_nonempty_iff.mp hσ
      nth_rw 1 [P.eq_C_of_isEmpty]
      rw [constantCoeff_eq]

/-- The degree-`d` polynomial rank of `P` relative to `S`, defined as the smallest `k` such that
`HasRelPolyRankLe d S k P`. -/
noncomputable def relPolyRank (d : ℕ) (S : Set R) (P : MvPolynomial σ R) : ℕ :=
  @Nat.find (fun k ↦ HasRelPolyRankLe d S k P) (Classical.decPred _)
    (exists_hasRelPolyRankLe d S P)

/-- Definitional unfolding of `MvPolynomial.relPolyRank`. -/
theorem relPolyRank_def (d : ℕ) (S : Set R) (P : MvPolynomial σ R) :
    relPolyRank d S P =
      @Nat.find (fun k ↦ HasRelPolyRankLe d S k P) (Classical.decPred _)
        (exists_hasRelPolyRankLe d S P) :=
  rfl

/-- `relPolyRank d S P ≤ k` holds if and only if `HasRelPolyRankLe d S k P`. -/
theorem relPolyRank_le_iff {d : ℕ} {S : Set R} {k : ℕ} {P : MvPolynomial σ R} :
    relPolyRank d S P ≤ k ↔ HasRelPolyRankLe d S k P := by
  classical
  exact ⟨fun hk ↦ (Nat.find_spec (exists_hasRelPolyRankLe d S P)).mono_rank hk,
    fun h ↦ Nat.find_min' (exists_hasRelPolyRankLe d S P) h⟩

/-- Every polynomial satisfies `HasRelPolyRankLe` at its own `relPolyRank`. -/
theorem hasRelPolyRankLe_relPolyRank (d : ℕ) (S : Set R) (P : MvPolynomial σ R) :
    HasRelPolyRankLe d S (relPolyRank d S P) P := by
  classical
  exact Nat.find_spec (exists_hasRelPolyRankLe d S P)

/-- The zero polynomial has `relPolyRank d S 0 = 0`. -/
@[simp, grind =]
theorem relPolyRank_zero (d : ℕ) (S : Set R) :
    relPolyRank d S (0 : MvPolynomial σ R) = 0 :=
  Nat.eq_zero_of_le_zero
    (relPolyRank_le_iff.mpr
      (HasRelPolyRankLe.of_hasPolyRankLe (hasPolyRankLe_zero_right_iff.mpr rfl) S))

/-- The relative rank never exceeds the absolute rank. -/
theorem relPolyRank_le_polyRank (d : ℕ) (S : Set R) (P : MvPolynomial σ R) :
    relPolyRank d S P ≤ polyRank d P :=
  relPolyRank_le_iff.mpr (HasRelPolyRankLe.of_hasPolyRankLe (hasPolyRankLe_polyRank d P) S)

/-- `relPolyRank d S P` is antitone in the degree parameter `d`. -/
theorem relPolyRank_le_relPolyRank_of_le (S : Set R) (P : MvPolynomial σ R)
    {d d' : ℕ} (hdd' : d ≤ d') : relPolyRank d' S P ≤ relPolyRank d S P :=
  relPolyRank_le_iff.mpr ((hasRelPolyRankLe_relPolyRank d S P).mono_deg hdd')

/-- If `Q` has total degree at most `P.totalDegree` and agrees with `P` on `S ^ σ`, then the
relative rank of `P` on `S ^ σ` is at most that of `Q`. -/
theorem relPolyRank_le_relPolyRank_of_eqOn {d : ℕ} {S : Set R} {P Q : MvPolynomial σ R}
    (hdeg : Q.totalDegree ≤ P.totalDegree)
    (heq : ∀ x : σ → R, (∀ i, x i ∈ S) → eval x P = eval x Q) :
    relPolyRank d S P ≤ relPolyRank d S Q := by
  refine relPolyRank_le_iff.mpr (hasRelPolyRankLe_iff_exists_eqOn.mpr ?_)
  obtain ⟨R', hR'deg, hR'eq, hR'rk⟩ :=
    hasRelPolyRankLe_iff_exists_eqOn.mp (hasRelPolyRankLe_relPolyRank d S Q)
  exact ⟨R', hR'deg.trans hdeg, fun x hx ↦ (heq x hx).trans (hR'eq x hx), hR'rk⟩

/-- If `Q` has total degree at most `P.totalDegree` and agrees with `P` on `S ^ σ`, then the
relative rank of `P` on `S ^ σ` is at most the absolute rank of `Q`. -/
theorem relPolyRank_le_polyRank_of_eqOn {d : ℕ} {S : Set R} {P Q : MvPolynomial σ R}
    (hdeg : Q.totalDegree ≤ P.totalDegree)
    (heq : ∀ x : σ → R, (∀ i, x i ∈ S) → eval x P = eval x Q) :
    relPolyRank d S P ≤ polyRank d Q :=
  (relPolyRank_le_relPolyRank_of_eqOn hdeg heq).trans (relPolyRank_le_polyRank d S Q)

/-- On a subsingleton alphabet `S`, every polynomial has relative rank at most `1`. -/
theorem relPolyRank_le_one_of_subsingleton {d : ℕ} {S : Set R} (hS : S.Subsingleton)
    (P : MvPolynomial σ R) : relPolyRank d S P ≤ 1 :=
  relPolyRank_le_iff.mpr (hasRelPolyRankLe_one_of_subsingleton hS P)

/-- Over `ZMod p` for prime `p`, relative rank on the full space `(ZMod p) ^ σ` coincides with
absolute rank whenever `P.totalDegree < p`. -/
theorem relPolyRank_univ_zmod_eq {p : ℕ} [Fact p.Prime] {σ : Type*} [Finite σ] (d : ℕ)
    {P : MvPolynomial σ (ZMod p)} (hdeg : P.totalDegree < p) :
    relPolyRank d (Set.univ : Set (ZMod p)) P = polyRank d P := by
  refine le_antisymm (relPolyRank_le_polyRank d Set.univ P) ?_
  obtain ⟨P₀, hP₀deg, hP₀van, hP₀rk⟩ := hasRelPolyRankLe_relPolyRank d Set.univ P
  have hP₀_zero : P₀ = 0 := (vanishesOnPi_univ_zmod_iff fun i ↦
    (degreeOf_le_totalDegree P₀ i).trans_lt (hP₀deg.trans_lt hdeg)).mp hP₀van
  rw [hP₀_zero, sub_zero] at hP₀rk
  exact polyRank_le_iff.mpr hP₀rk

/-- If `P` vanishes on `S ^ σ`, then its relative degree-`d` rank on `S ^ σ` is `0`. -/
theorem relPolyRank_zero_of_vanishesOnPi {d : ℕ} {S : Set R} {P : MvPolynomial σ R}
    (hP : VanishesOnPi S P) : relPolyRank d S P = 0 := by
  refine Nat.eq_zero_of_le_zero (relPolyRank_le_iff.mpr ?_)
  exact ⟨P, le_rfl, hP, by rw [sub_self, hasPolyRankLe_zero_right_iff]⟩

end RelPolyRank

section SumSqSubX

/-- `∑ i, (X i ^ 2 - X i)` vanishes on `{0, 1} ^ n`, so its relative degree-`1` rank on
`{0, 1}` is `0`. -/
theorem relPolyRank_sum_sq_sub_X_eq_zero {n : ℕ} {R : Type*} [CommRing R] :
    relPolyRank 1 ({0, 1} : Set R) (∑ i : Fin n, (X i ^ 2 - X i : MvPolynomial (Fin n) R)) = 0 :=
  relPolyRank_zero_of_vanishesOnPi (VanishesOnPi.finsetSum Finset.univ _ fun i _ _ hx ↦ by
    have hi := hx i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h0 | h0 <;> simp [h0])

/-- `∑ i, (X i ^ 2 - X i)` has degree-`1` polynomial rank at most `n`. -/
theorem polyRank_one_sum_sq_sub_X_le {n : ℕ} {R : Type*} [CommRing R] :
    polyRank 1 (∑ i : Fin n, (X i ^ 2 - X i : MvPolynomial (Fin n) R)) ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp [Subsingleton.elim (∑ i : Fin n, (X i ^ 2 - X i : MvPolynomial (Fin n) R)) 0]
  let Q : Fin n → MvPolynomial (Fin n) R := fun i ↦ X i * (X i - 1)
  have hPQ : (∑ i : Fin n, (X i ^ 2 - X i : MvPolynomial (Fin n) R)) = ∑ i : Fin n, Q i :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp [Q]; ring
  have hQ_rk : ∀ i : Fin n, HasPolyRankLe 1 1 (Q i) := fun i ↦ by
    rw [hasPolyRankLe_of_ne_zero one_ne_zero]
    exact ⟨fun _ ↦ Q i, fun _ ↦ ⟨(hasPolyProductRank_X le_rfl i).mul (.of_totalDegree_le
      ((totalDegree_sub _ _).trans (max_le (totalDegree_X i).le (by simp)))), le_rfl⟩, by simp⟩
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let s : Fin n →₀ ℕ := Finsupp.single i₀ 2
  have hcoeff : (∑ i : Fin n, Q i).coeff s = 1 := by
    rw [← hPQ, coeff_sum]
    have hterm (i : Fin n) :
        (X i ^ 2 - X i : MvPolynomial (Fin n) R).coeff s = if i = i₀ then 1 else 0 := by
      have h1ne : Finsupp.single i 1 ≠ s := fun h ↦ by simpa [s] using congrArg Finsupp.degree h
      have h2iff : Finsupp.single i 2 = s ↔ i = i₀ :=
        ⟨fun h ↦ (Finsupp.single_left_inj (by decide : (2 : ℕ) ≠ 0)).mp h, fun h ↦ by rw [h]⟩
      rw [coeff_sub, X_pow_eq_monomial, X, coeff_monomial, coeff_monomial]; simp [h1ne, h2iff]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]; simp
  have hsum_deg : 2 ≤ (∑ i : Fin n, Q i).totalDegree := by
    have hle := le_totalDegree (mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))
    rwa [Finsupp.sum_single_index rfl] at hle
  have hQ_deg : ∀ i : Fin n, (Q i).totalDegree ≤ (∑ j : Fin n, Q j).totalDegree := fun i ↦
    (show (Q i).totalDegree ≤ 2 by
      rw [show Q i = X i ^ 2 - X i by dsimp [Q]; ring]
      exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))).trans hsum_deg
  rw [hPQ]; simpa using polyRank_le_iff.mpr (hasPolyRankLe_sum_of_degree_le hQ_rk hQ_deg)

private lemma eq_C_add_sum_X_of_totalDegree_le_one {n : ℕ} {R : Type*} [CommSemiring R]
    {g : MvPolynomial (Fin n) R} (hg : g.totalDegree ≤ 1) :
    g = C (g.coeff 0) + ∑ i : Fin n, C (g.coeff (Finsupp.single i 1)) * X i := by
  ext d
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_sum, coeff_C_mul,
    coeff_X]
  by_cases hd0 : d = 0
  · subst hd0
    have hne (i : Fin n) : Finsupp.single i 1 ≠ (0 : Fin n →₀ ℕ) :=
      fun h ↦ Nat.one_ne_zero (by simpa using congrArg (fun f ↦ f i) h)
    simp [hne]
  · simp only [ite_eq_right (Ne.symm hd0), zero_add]
    by_cases hdeg1 : d.degree = 1
    · obtain ⟨i, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one d).mpr hdeg1
      simp [Finsupp.single_left_inj Nat.one_ne_zero]
    · have hpos : 0 < d.degree := Nat.pos_of_ne_zero fun h ↦ hd0 (by
        ext i; exact Nat.eq_zero_of_le_zero ((d.le_degree i).trans_eq h))
      rw [coeff_eq_zero_of_totalDegree_lt (show g.totalDegree < ∑ i ∈ d.support, d i by
        change g.totalDegree < d.degree; omega)]
      exact (Finset.sum_eq_zero fun i _ ↦ by
        simp [show Finsupp.single i 1 ≠ d from fun h ↦ hdeg1 (by rw [← h]; simp)]).symm

private lemma prod_totalDegree_le_two_cases {σ F : Type*} [Field F] :
    ∀ (m : ℕ) (f : Fin m → MvPolynomial σ F),
      (∀ i, (f i).totalDegree ≤ 1) → (∏ i, f i).totalDegree ≤ 2 →
      (∏ i, f i).totalDegree ≤ 1 ∨
        ∃ g₁ g₂ : MvPolynomial σ F, g₁.totalDegree ≤ 1 ∧ g₂.totalDegree ≤ 1 ∧
          ∏ i, f i = g₁ * g₂
  | 0, _, _, _ => Or.inl (by simp)
  | m + 1, f, hf, hdeg => by
    rw [Fin.prod_univ_succ] at hdeg ⊢
    by_cases hf0 : f 0 = 0
    · left; simp [hf0]
    by_cases hP' : (∏ i : Fin m, f i.succ) = 0
    · left; simp [hP']
    have hmul := totalDegree_mul_of_isDomain hf0 hP'
    by_cases hle1 : (∏ i : Fin m, f i.succ).totalDegree ≤ 1
    · exact Or.inr ⟨f 0, ∏ i : Fin m, f i.succ, hf 0, hle1, rfl⟩
    have hf0_zero : (f 0).totalDegree = 0 := by omega
    rcases prod_totalDegree_le_two_cases m (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
        (by omega) with hle1' | ⟨g₁, g₂, hg₁, hg₂, heq⟩
    · exact absurd hle1' hle1
    · refine Or.inr ⟨C ((f 0).coeff 0) * g₁, g₂,
        (totalDegree_mul _ _).trans (by simpa using hg₁), hg₂, ?_⟩
      rw [← totalDegree_eq_zero_iff_eq_C.mp hf0_zero, heq, mul_assoc]

private lemma exists_dotProduct_eq_eval_homogeneousComponent_two {n : ℕ} {F : Type*} [Field F]
    {Q : MvPolynomial (Fin n) F} (hQ : HasPolyProductRank 1 Q) (hdeg : Q.totalDegree ≤ 2) :
    ∃ u v : Fin n → F, ∀ x : Fin n → F,
      eval x (homogeneousComponent 2 Q) = (∑ i, u i * x i) * (∑ i, v i * x i) := by
  rcases hQ with ⟨m, f, hf, rfl⟩
  rcases prod_totalDegree_le_two_cases m f hf hdeg with hle1 | ⟨g₁, g₂, hg₁, hg₂, heq⟩
  · exact ⟨0, 0, fun x ↦ by simp [homogeneousComponent_eq_zero 2 (∏ i, f i) (by omega)]⟩
  let L (g : MvPolynomial (Fin n) F) := ∑ i : Fin n, C (g.coeff (Finsupp.single i 1)) * X i
  have hL (g : MvPolynomial (Fin n) F) : (L g).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ _
  have hc2 : homogeneousComponent 2 (∏ i, f i) = L g₁ * L g₂ := by
    rw [heq]
    nth_rw 1 [eq_C_add_sum_X_of_totalDegree_le_one hg₁, eq_C_add_sum_X_of_totalDegree_le_one hg₂]
    have hsplit : (C (g₁.coeff 0) + L g₁) * (C (g₂.coeff 0) + L g₂) =
        C (g₁.coeff 0 * g₂.coeff 0) + (C (g₁.coeff 0) * L g₂ + C (g₂.coeff 0) * L g₁) +
          L g₁ * L g₂ := by simp only [map_mul]; ring
    rw [hsplit, map_add, map_add,
      homogeneousComponent_of_mem (isHomogeneous_C (Fin n) _),
      homogeneousComponent_of_mem (((hL g₂).C_mul _).add ((hL g₁).C_mul _)),
      homogeneousComponent_eq_self ((hL g₁).mul (hL g₂))]
    simp
  refine ⟨fun i ↦ g₁.coeff (Finsupp.single i 1), fun i ↦ g₂.coeff (Finsupp.single i 1), fun x ↦ ?_⟩
  rw [hc2]; simp [L]

private lemma exists_bilinear_decomp_sum_sq {n : ℕ} {F : Type*} [Field F] :
    ∃ u v : Fin (polyRank 1 (∑ i : Fin n, (X i ^ 2 - X i : MvPolynomial (Fin n) F))) →
        Fin n → F,
      ∀ x : Fin n → F,
        ∑ i : Fin n, x i ^ 2 =
          ∑ j, (∑ i : Fin n, u j i * x i) * (∑ i : Fin n, v j i * x i) := by
  set P : MvPolynomial (Fin n) F := ∑ i : Fin n, (X i ^ 2 - X i)
  have hP_deg : P.totalDegree ≤ 2 :=
    totalDegree_finsetSum_le fun i _ ↦ (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  rcases (by simpa [hasPolyRankLe_of_ne_zero one_ne_zero] using
      hasPolyRankLe_polyRank 1 P : HasDegreeRankLe 1 (polyRank 1 P) P) with ⟨Q, hQ, hPsum⟩
  have hc2 : (∑ i : Fin n, X i ^ 2 : MvPolynomial (Fin n) F) =
      ∑ j, homogeneousComponent 2 (Q j) := by
    have hL : homogeneousComponent 2 P = ∑ i : Fin n, (X i ^ 2 : MvPolynomial (Fin n) F) := by
      simp only [P, map_sum, map_sub]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [homogeneousComponent_eq_self (isHomogeneous_X_pow i 2),
          homogeneousComponent_eq_zero 2 (X i : MvPolynomial (Fin n) F) (by simp), sub_zero]
    rw [← hL]
    conv_lhs => rw [hPsum]
    rw [map_sum]
  choose u v huv using fun j ↦
    exists_dotProduct_eq_eval_homogeneousComponent_two (hQ j).1 ((hQ j).2.trans hP_deg)
  exact ⟨u, v, fun x ↦ by simpa [fun j ↦ huv j x] using congrArg (eval x) hc2⟩

/-- Over any field of characteristic `≠ 2`, `∑ i, (X i ^ 2 - X i)` has degree-`1` polynomial
rank at least `(n + 1) / 2`. -/
theorem ceil_half_le_polyRank_one_sum_sq_sub_X {n : ℕ} {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) :
    (n + 1) / 2 ≤ polyRank 1 (∑ i : Fin n, (X i ^ 2 - X i : MvPolynomial (Fin n) F)) := by
  set P : MvPolynomial (Fin n) F := ∑ i : Fin n, (X i ^ 2 - X i)
  set k := polyRank 1 P
  obtain ⟨u, v, huv⟩ := exists_bilinear_decomp_sum_sq (n := n) (F := F)
  let Φ : (Fin n → F) →ₗ[F] (Fin k → F × F) :=
    { toFun := fun x j ↦ (∑ i, u j i * x i, ∑ i, v j i * x i)
      map_add' := fun x y ↦ by ext j <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext j <;> simp [mul_left_comm, Finset.mul_sum] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hxu : ∀ j, ∑ i, u j i * x i = 0 := fun j ↦ congrArg (fun f ↦ (f j).1) hx
    have hxv : ∀ j, ∑ i, v j i * x i = 0 := fun j ↦ congrArg (fun f ↦ (f j).2) hx
    ext i
    let y : Fin n → F := Pi.single i 1
    have hdiff : 2 * x i = 0 := calc
      2 * x i = ∑ r : Fin n, ((x r + y r) ^ 2 - x r ^ 2 - y r ^ 2) := by
        have hterm (r : Fin n) : (x r + y r) ^ 2 - x r ^ 2 - y r ^ 2 = 2 * (x r * y r) := by ring
        simp_rw [hterm, ← Finset.mul_sum, y, mul_comm (x _), Pi.single_apply]; simp
      _ = ∑ r, (x r + y r) ^ 2 - ∑ r, x r ^ 2 - ∑ r, y r ^ 2 := by
        simp [Finset.sum_sub_distrib]
      _ = (∑ j : Fin k, (∑ r, u j r * (x r + y r)) * (∑ r, v j r * (x r + y r))) -
            (∑ j : Fin k, (∑ r, u j r * x r) * (∑ r, v j r * x r)) -
            (∑ j : Fin k, (∑ r, u j r * y r) * (∑ r, v j r * y r)) := by
        simpa [Pi.add_apply] using congrArg₂ (· - ·) (congrArg₂ (· - ·) (huv (x + y)) (huv x))
          (huv y)
      _ = 0 := by
        simp only [← Finset.sum_sub_distrib]
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp only [mul_add, Finset.sum_add_distrib, hxu j, hxv j, zero_add, zero_mul,
            sub_zero, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left h2
  have hle : n ≤ 2 * k := by
    simpa [Module.finrank_fin_fun, Module.finrank_pi_fintype, Module.finrank_prod,
      Module.finrank_self, mul_comm] using LinearMap.finrank_le_finrank_of_injective hinj
  omega

/-- Over any ordered field, `∑ i, (X i ^ 2 - X i)` has degree-`1` polynomial rank `n`. -/
theorem polyRank_one_sum_sq_sub_X_eq_of_ordered {n : ℕ} {F : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    polyRank 1 (∑ i : Fin n, (X i ^ 2 - X i : MvPolynomial (Fin n) F)) = n := by
  refine le_antisymm polyRank_one_sum_sq_sub_X_le ?_
  set P : MvPolynomial (Fin n) F := ∑ i : Fin n, (X i ^ 2 - X i)
  set k := polyRank 1 P
  obtain ⟨u, v, huv⟩ := exists_bilinear_decomp_sum_sq (n := n) (F := F)
  let Ψ : (Fin n → F) →ₗ[F] (Fin k → F) :=
    { toFun := fun x j ↦ ∑ i, u j i * x i
      map_add' := fun x y ↦ by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext j; simp [mul_left_comm, Finset.mul_sum] }
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsum : ∑ i : Fin n, x i ^ 2 = 0 := by
      rw [huv x]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hj : ∑ i, u j i * x i = 0 := congrArg (fun f ↦ f j) hx
        rw [hj, zero_mul]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (x i)] at hsum
    ext i
    exact sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i))
  simpa [Module.finrank_fin_fun, Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective hinj

end SumSqSubX

section DeterminedBy

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- A polynomial `P` is `k`-determined (`IsDeterminedBy k P`) if it depends on at most `k`
variables (`#P.vars ≤ k`). -/
def IsDeterminedBy (k : ℕ) (P : MvPolynomial σ R) : Prop :=
  #P.vars ≤ k

/-- Definitional unfolding of `MvPolynomial.IsDeterminedBy`. -/
theorem isDeterminedBy_def (k : ℕ) (P : MvPolynomial σ R) :
    IsDeterminedBy k P = (#P.vars ≤ k) :=
  rfl

/-- Characterization of `MvPolynomial.IsDeterminedBy`. -/
@[simp, grind =]
theorem isDeterminedBy_iff {k : ℕ} {P : MvPolynomial σ R} :
    IsDeterminedBy k P ↔ #P.vars ≤ k :=
  Iff.rfl

/-- Every constant polynomial `C r` is `k`-determined for all `k`. -/
theorem isDeterminedBy_C (k : ℕ) (r : R) : IsDeterminedBy k (C r : MvPolynomial σ R) := by
  simp

/-- The zero polynomial is `k`-determined for all `k`. -/
theorem isDeterminedBy_zero (k : ℕ) : IsDeterminedBy k (0 : MvPolynomial σ R) := by
  simp

/-- For `1 ≤ k`, every variable `X x` is `k`-determined. -/
theorem isDeterminedBy_X {k : ℕ} (hk : 1 ≤ k) (x : σ) :
    IsDeterminedBy k (X x : MvPolynomial σ R) := by
  classical
  have hsub : (X x : MvPolynomial σ R).vars ⊆ {x} := fun y hy ↦ by
    rw [vars_def, Multiset.mem_toFinset] at hy
    simpa using Multiset.mem_of_le (degrees_X' x) hy
  exact (Finset.card_le_card hsub).trans (by simpa using hk)

/-- Every polynomial of total degree `0` is `k`-determined for all `k`. -/
theorem isDeterminedBy_of_totalDegree_zero (k : ℕ) {P : MvPolynomial σ R}
    (hP : P.totalDegree = 0) : IsDeterminedBy k P := by
  rw [totalDegree_eq_zero_iff_eq_C.mp hP]
  exact isDeterminedBy_C k _

/-- `IsDeterminedBy` is monotone in the coordinate bound `k`. -/
theorem IsDeterminedBy.mono {k k' : ℕ} {P : MvPolynomial σ R}
    (hP : IsDeterminedBy k P) (hkk' : k ≤ k') : IsDeterminedBy k' P :=
  hP.trans hkk'

/-- Left multiplication by a constant polynomial preserves `k`-determination. -/
theorem IsDeterminedBy.C_mul {k : ℕ} {P : MvPolynomial σ R}
    (hP : IsDeterminedBy k P) (r : R) : IsDeterminedBy k (C r * P) := by
  classical
  exact (Finset.card_le_card (vars_mul (C r) P)).trans (by simpa [isDeterminedBy_iff] using hP)

/-- Sums of `k₁`-determined and `k₂`-determined polynomials are `(k₁ + k₂)`-determined. -/
theorem IsDeterminedBy.add {k₁ k₂ : ℕ} {P Q : MvPolynomial σ R}
    (hP : IsDeterminedBy k₁ P) (hQ : IsDeterminedBy k₂ Q) : IsDeterminedBy (k₁ + k₂) (P + Q) := by
  classical
  exact (Finset.card_le_card (vars_add_subset P Q)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hP hQ))

/-- Products of `k₁`-determined and `k₂`-determined polynomials are `(k₁ + k₂)`-determined. -/
theorem IsDeterminedBy.mul {k₁ k₂ : ℕ} {P Q : MvPolynomial σ R}
    (hP : IsDeterminedBy k₁ P) (hQ : IsDeterminedBy k₂ Q) : IsDeterminedBy (k₁ + k₂) (P * Q) := by
  classical
  exact (Finset.card_le_card (vars_mul P Q)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hP hQ))

/-- Finite sums of `k i`-determined polynomials are `(∑ i ∈ s, k i)`-determined. -/
theorem IsDeterminedBy.sum {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, IsDeterminedBy (k i) (f i)) :
    IsDeterminedBy (∑ i ∈ s, k i) (∑ i ∈ s, f i) := by
  classical
  exact (Finset.card_le_card (vars_sum_subset s f)).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i hi ↦ hf i hi))

/-- Finite products of `k i`-determined polynomials are `(∑ i ∈ s, k i)`-determined. -/
theorem IsDeterminedBy.finsetProd {ι : Type*} {k : ι → ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ R) (hf : ∀ i ∈ s, IsDeterminedBy (k i) (f i)) :
    IsDeterminedBy (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  exact (Finset.card_le_card (vars_prod f)).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i hi ↦ hf i hi))

end CommSemiring

section CommRing

variable {σ R : Type*} [CommRing R]

/-- Negation preserves `k`-determination. -/
theorem IsDeterminedBy.neg {k : ℕ} {P : MvPolynomial σ R}
    (hP : IsDeterminedBy k P) : IsDeterminedBy k (-P) := by
  simpa [isDeterminedBy_iff, vars_neg] using hP

/-- Differences of `k₁`-determined and `k₂`-determined polynomials are
`(k₁ + k₂)`-determined. -/
theorem IsDeterminedBy.sub {k₁ k₂ : ℕ} {P Q : MvPolynomial σ R}
    (hP : IsDeterminedBy k₁ P) (hQ : IsDeterminedBy k₂ Q) :
    IsDeterminedBy (k₁ + k₂) (P - Q) := by
  classical
  exact (Finset.card_le_card (vars_sub_subset (p := P) (q := Q))).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hP hQ))

end CommRing

end DeterminedBy

end MvPolynomial

namespace ZMod

open MvPolynomial

section BoxFourier

/-- Normalized Fourier bias of a multivariate polynomial `P` with frequency `s` on the product
box `S ^ n ⊆ (ZMod p) ^ n`. Returns `0` if `S = ∅` and `1 ≤ n`. -/
noncomputable def polyBoxAvg {p n : ℕ} [NeZero p] (S : Finset (ZMod p)) (s : ZMod p)
    (P : MvPolynomial (Fin n) (ZMod p)) : ℂ :=
  (#S : ℂ)⁻¹ ^ n *
    ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), (stdAddChar (N := p) (s * eval x P) : ℂ)

/-- Definitional unfolding of `ZMod.polyBoxAvg`. -/
theorem polyBoxAvg_def {p n : ℕ} [NeZero p] (S : Finset (ZMod p)) (s : ZMod p)
    (P : MvPolynomial (Fin n) (ZMod p)) :
    polyBoxAvg S s P =
      (#S : ℂ)⁻¹ ^ n *
        ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), (stdAddChar (N := p) (s * eval x P) : ℂ) :=
  rfl

/-- At frequency `s = 0` and on a nonempty box `S ^ n`, `polyBoxAvg S 0 P = 1`. -/
theorem polyBoxAvg_zero_mul {p n : ℕ} [NeZero p] {S : Finset (ZMod p)} (hS : S.Nonempty)
    (P : MvPolynomial (Fin n) (ZMod p)) : polyBoxAvg S 0 P = 1 := by
  have hS_ne : (#S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [polyBoxAvg_def]
  simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Fintype.card_piFinset_const,
    nsmul_eq_mul, mul_one, Nat.cast_pow]
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero n hS_ne)]

private lemma norm_stdAddChar_eq_one {p : ℕ} [NeZero p] (x : ZMod p) :
    ‖(stdAddChar (N := p) x : ℂ)‖ = 1 := by
  rw [stdAddChar_apply]
  exact Circle.norm_coe _

private lemma inv_card_pow_mul_card_pow_le_one {α : Type*} (S : Finset α) (n : ℕ) :
    (#S : ℝ)⁻¹ ^ n * (#S : ℝ) ^ n ≤ 1 := by
  by_cases hS : S = ∅
  · subst hS
    cases n <;> simp
  · have hS_ne : (#S : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS).card_pos.ne'
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero n hS_ne)]

/-- Every box-averaged Fourier bias has norm at most `1`. -/
theorem norm_polyBoxAvg_le_one {p n : ℕ} [NeZero p] (S : Finset (ZMod p)) (s : ZMod p)
    (P : MvPolynomial (Fin n) (ZMod p)) : ‖polyBoxAvg S s P‖ ≤ 1 := by
  rw [polyBoxAvg_def, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  have hsum :
      ‖∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
          (stdAddChar (N := p) (s * eval x P) : ℂ)‖ ≤ (#S : ℝ) ^ n :=
    (norm_sum_le _ _).trans (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
    (inv_card_pow_mul_card_pow_le_one S n)

/-- If `P` and `Q` agree on `S ^ n`, then their box-averaged Fourier biases coincide. -/
theorem polyBoxAvg_eq_of_eqOn {p n : ℕ} [NeZero p] {S : Finset (ZMod p)} (s : ZMod p)
    {P Q : MvPolynomial (Fin n) (ZMod p)}
    (hPQ : ∀ x : Fin n → ZMod p, (∀ i, x i ∈ S) → eval x P = eval x Q) :
    polyBoxAvg S s P = polyBoxAvg S s Q := by
  rw [polyBoxAvg_def, polyBoxAvg_def]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [hPQ x (Fintype.mem_piFinset.mp hx)]

/-- Probability that a uniform random point `x ∈ S ^ n` satisfies `∀ i, eval x (F i) = v i`.
Returns `0` if `S = ∅` and `1 ≤ n`. -/
noncomputable def piFiberProb {p n k : ℕ} (S : Finset (ZMod p))
    (F : Fin k → MvPolynomial (Fin n) (ZMod p)) (v : Fin k → ZMod p) : ℝ :=
  (#S : ℝ)⁻¹ ^ n *
    #{x ∈ Fintype.piFinset (fun _ : Fin n ↦ S) | ∀ i, eval x (F i) = v i}

/-- Definitional unfolding of `ZMod.piFiberProb`. -/
theorem piFiberProb_def {p n k : ℕ} (S : Finset (ZMod p))
    (F : Fin k → MvPolynomial (Fin n) (ZMod p)) (v : Fin k → ZMod p) :
    piFiberProb S F v =
      (#S : ℝ)⁻¹ ^ n *
        #{x ∈ Fintype.piFinset (fun _ : Fin n ↦ S) | ∀ i, eval x (F i) = v i} :=
  rfl

/-- Every fiber probability is nonnegative. -/
theorem piFiberProb_nonneg {p n k : ℕ} (S : Finset (ZMod p))
    (F : Fin k → MvPolynomial (Fin n) (ZMod p)) (v : Fin k → ZMod p) :
    0 ≤ piFiberProb S F v := by
  rw [piFiberProb_def]
  positivity

/-- Every fiber probability is at most `1`. -/
theorem piFiberProb_le_one {p n k : ℕ} (S : Finset (ZMod p))
    (F : Fin k → MvPolynomial (Fin n) (ZMod p)) (v : Fin k → ZMod p) :
    piFiberProb S F v ≤ 1 := by
  rw [piFiberProb_def]
  have hcard :
      (#{x ∈ Fintype.piFinset (fun _ : Fin n ↦ S) | ∀ i, eval x (F i) = v i} : ℝ) ≤
        (#S : ℝ) ^ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_piFinset_const S n)
  exact (mul_le_mul_of_nonneg_left hcard (by positivity)).trans
    (inv_card_pow_mul_card_pow_le_one S n)

/-- A fiber probability on `S ^ n` is positive if and only if the fiber intersects `S ^ n`. -/
theorem piFiberProb_pos_iff {p n k : ℕ} (S : Finset (ZMod p))
    (F : Fin k → MvPolynomial (Fin n) (ZMod p)) (v : Fin k → ZMod p) :
    0 < piFiberProb S F v ↔
      ∃ x : Fin n → ZMod p, (∀ j, x j ∈ S) ∧ ∀ i, eval x (F i) = v i := by
  rw [piFiberProb_def, mul_pos_iff]
  constructor
  · rintro (⟨_, hpos⟩ | ⟨hneg, _⟩)
    · have hflt : (#{x ∈ Fintype.piFinset (fun _ : Fin n ↦ S) | ∀ i, eval x (F i) = v i}) ≠ 0 :=
        by exact_mod_cast hpos.ne'
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hflt)
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
      exact ⟨x, hx.1, hx.2⟩
    · exact absurd hneg (not_lt_of_ge (by positivity))
  · rintro ⟨x, hxS, hxF⟩
    have hcard_pos : 0 < (#{x ∈ Fintype.piFinset (fun _ : Fin n ↦ S) |
        ∀ i, eval x (F i) = v i} : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr hxS, hxF⟩⟩)
    refine Or.inl ⟨?_, hcard_pos⟩
    by_cases hS : S = ∅
    · subst hS
      cases n with
      | zero => simp
      | succ n => exact absurd (hxS 0) (Finset.notMem_empty _)
    · have : 0 < (#S : ℝ) := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS).card_pos
      positivity

private lemma indicator_eq_inv_sum_stdAddChar {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    (if y = 0 then (1 : ℂ) else 0) =
      (p : ℂ)⁻¹ * ∑ s : ZMod p, (stdAddChar (N := p) (s * y) : ℂ) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [AddChar.sum_mulShift y (isPrimitive_stdAddChar p), ZMod.card p]
  split_ifs <;> simp [hp_ne]

private lemma stdAddChar_sum {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    (stdAddChar (N := p) (∑ i ∈ s, f i) : ℂ) =
      ∏ i ∈ s, (stdAddChar (N := p) (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma point_fourier_eq {p n k : ℕ} [Fact p.Prime] (P : MvPolynomial (Fin n) (ZMod p))
    (F : Fin k → MvPolynomial (Fin n) (ZMod p)) (u : ZMod p) (v : Fin k → ZMod p)
    (x : Fin n → ZMod p) :
    (if ∀ i : Fin k, eval x (F i) = v i then
        (if eval x P = u then (1 : ℂ) else 0) - (p : ℂ)⁻¹ else 0) =
      (p : ℂ)⁻¹ ^ (k + 1) *
        ∑ s ∈ Finset.univ.erase (0 : ZMod p), ∑ b : Fin k → ZMod p,
          (stdAddChar (N := p) (-(s * u + ∑ i, b i * v i)) : ℂ) *
            (stdAddChar (N := p) (s * eval x (P + ∑ i, C (s⁻¹ * b i) * F i)) : ℂ) := by
  classical
  have hP_ind :
      (if eval x P = u then (1 : ℂ) else 0) - (p : ℂ)⁻¹ =
        (p : ℂ)⁻¹ * ∑ s ∈ Finset.univ.erase (0 : ZMod p),
          (stdAddChar (N := p) (s * (eval x P - u)) : ℂ) := by
    have h1 := indicator_eq_inv_sum_stdAddChar (p := p) (eval x P - u)
    simp only [sub_eq_zero] at h1
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_mul,
      AddChar.map_zero_eq_one]
    ring
  have hF_ind :
      (if ∀ i : Fin k, eval x (F i) = v i then (1 : ℂ) else 0) =
        (p : ℂ)⁻¹ ^ k * ∑ b : Fin k → ZMod p,
          (stdAddChar (N := p) (∑ i : Fin k, b i * (eval x (F i) - v i)) : ℂ) := by
    have hprod :
        (if ∀ i : Fin k, eval x (F i) = v i then (1 : ℂ) else 0) =
          ∏ i : Fin k, (if eval x (F i) = v i then (1 : ℂ) else 0) := by
      split_ifs with h
      · exact (Finset.prod_eq_one fun i _ ↦ by simp [h i]).symm
      · push Not at h; obtain ⟨i₀, hi₀⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
    have hfac (i : Fin k) :
        (if eval x (F i) = v i then (1 : ℂ) else 0) =
          (p : ℂ)⁻¹ * ∑ b : ZMod p, (stdAddChar (N := p) (b * (eval x (F i) - v i)) : ℂ) := by
      simpa [sub_eq_zero] using indicator_eq_inv_sum_stdAddChar (eval x (F i) - v i)
    rw [hprod]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun b _ ↦ (stdAddChar_sum _ _).symm
  rw [show (if ∀ i : Fin k, eval x (F i) = v i then
        (if eval x P = u then (1 : ℂ) else 0) - (p : ℂ)⁻¹ else 0) =
      (if ∀ i : Fin k, eval x (F i) = v i then (1 : ℂ) else 0) *
        ((if eval x P = u then (1 : ℂ) else 0) - (p : ℂ)⁻¹) by split_ifs <;> simp,
    hF_ind, hP_ind,
    show ((p : ℂ)⁻¹ ^ k * ∑ b : Fin k → ZMod p,
        (stdAddChar (N := p) (∑ i, b i * (eval x (F i) - v i)) : ℂ)) *
        ((p : ℂ)⁻¹ * ∑ s ∈ Finset.univ.erase 0,
          (stdAddChar (N := p) (s * (eval x P - u)) : ℂ)) =
      (p : ℂ)⁻¹ ^ (k + 1) * ((∑ s ∈ Finset.univ.erase 0,
        (stdAddChar (N := p) (s * (eval x P - u)) : ℂ)) *
        (∑ b : Fin k → ZMod p,
          (stdAddChar (N := p) (∑ i, b i * (eval x (F i) - v i)) : ℂ))) by rw [pow_succ]; ring]
  congr 1; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_ne : s ≠ 0 := (Finset.mem_erase.mp hs).1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1
  simp only [map_add, map_sum, map_mul, eval_C, mul_add, Finset.mul_sum]
  have hsum_eq : ∑ i : Fin k, s * (s⁻¹ * b i * eval x (F i)) = ∑ i : Fin k, b i * eval x (F i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
  rw [hsum_eq]; simp only [mul_sub, Finset.sum_sub_distrib]; ring

/-- Multidimensional Fourier equidistribution on restricted alphabets: if every linear combination
`P + ∑ i, a i • F i` has small box-averaged Fourier bias on `S ^ n` at every nonzero frequency
`s`, then the conditional distribution of `P` on each fiber of `F` is close to uniform. -/
theorem abs_piFiberProb_cons_sub_div_le {p n k : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    {P : MvPolynomial (Fin n) (ZMod p)} {F : Fin k → MvPolynomial (Fin n) (ZMod p)}
    {u : ZMod p} {v : Fin k → ZMod p} {ε : ℝ}
    (hbias : ∀ (s : ZMod p), s ≠ 0 → ∀ (a : Fin k → ZMod p),
      ‖polyBoxAvg S s (P + ∑ i, C (a i) * F i)‖ ≤ ε) :
    |piFiberProb S (Fin.cons P F) (Fin.cons u v) - (p : ℝ)⁻¹ * piFiberProb S F v| ≤ ε := by
  classical
  have hp_neR : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Fact.out : p.Prime).pos).ne'
  have hε_nonneg : 0 ≤ ε :=
    (norm_nonneg (polyBoxAvg S 1 (P + ∑ i, C (0 : ZMod p) * F i))).trans (hbias 1 one_ne_zero 0)
  let B : Finset (Fin n → ZMod p) := Fintype.piFinset (fun _ : Fin n ↦ S)
  let diffC : ℂ :=
    ((piFiberProb S (Fin.cons P F) (Fin.cons u v) - (p : ℝ)⁻¹ * piFiberProb S F v : ℝ) : ℂ)
  rw [show |piFiberProb S (Fin.cons P F) (Fin.cons u v) - (p : ℝ)⁻¹ * piFiberProb S F v| =
      ‖diffC‖ by rw [Complex.norm_real, Real.norm_eq_abs]]
  have hcons_card :
      (#{x ∈ B | ∀ i : Fin (k + 1),
          eval x ((Fin.cons P F : Fin (k + 1) → MvPolynomial (Fin n) (ZMod p)) i) =
            (Fin.cons u v : Fin (k + 1) → ZMod p) i} : ℂ) =
        ∑ x ∈ B, (if ∀ i : Fin k, eval x (F i) = v i then
          if eval x P = u then (1 : ℂ) else 0 else 0) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    split_ifs <;> simp_all
  have hF_card :
      (#{x ∈ B | ∀ i : Fin k, eval x (F i) = v i} : ℂ) =
        ∑ x ∈ B, (if ∀ i : Fin k, eval x (F i) = v i then (1 : ℂ) else 0) := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
  have hdiffC :
      diffC = (p : ℂ)⁻¹ ^ (k + 1) *
        ∑ s ∈ Finset.univ.erase (0 : ZMod p), ∑ b : Fin k → ZMod p,
          (stdAddChar (N := p) (-(s * u + ∑ i, b i * v i)) : ℂ) *
            polyBoxAvg S s (P + ∑ i, C (s⁻¹ * b i) * F i) := by
    have hdiff_sum :
        diffC = (#S : ℂ)⁻¹ ^ n *
          ∑ x ∈ B, (if ∀ i : Fin k, eval x (F i) = v i then
            (if eval x P = u then (1 : ℂ) else 0) - (p : ℂ)⁻¹ else 0) := by
      simp only [diffC, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast, piFiberProb_def, Complex.ofReal_pow]
      rw [hcons_card, hF_card, ← mul_assoc, mul_comm (p : ℂ)⁻¹ ((#S : ℂ)⁻¹ ^ n), mul_assoc,
        ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact congrArg ((#S : ℂ)⁻¹ ^ n * ·) (Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring)
    rw [hdiff_sum]
    simp_rw [point_fourier_eq]
    rw [← Finset.mul_sum, mul_left_comm ((#S : ℂ)⁻¹ ^ n), Finset.sum_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.mul_sum, polyBoxAvg_def]; ring
  rw [hdiffC, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  have hbound :
      ‖∑ s ∈ Finset.univ.erase (0 : ZMod p), ∑ b : Fin k → ZMod p,
          (stdAddChar (N := p) (-(s * u + ∑ i, b i * v i)) : ℂ) *
            polyBoxAvg S s (P + ∑ i, C (s⁻¹ * b i) * F i)‖ ≤ (p : ℝ) ^ (k + 1) * ε := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ ↦ norm_sum_le _ _).trans ?_)
    have hterm :
        ∑ s ∈ Finset.univ.erase (0 : ZMod p), ∑ b : Fin k → ZMod p,
            ‖(stdAddChar (N := p) (-(s * u + ∑ i, b i * v i)) : ℂ) *
              polyBoxAvg S s (P + ∑ i, C (s⁻¹ * b i) * F i)‖ ≤
          ∑ _s ∈ Finset.univ.erase (0 : ZMod p), ∑ _b : Fin k → ZMod p, ε := by
      refine Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun b _ ↦ ?_
      rw [norm_mul, norm_stdAddChar_eq_one, one_mul]
      exact hbias s (Finset.mem_erase.mp hs).1 (fun i ↦ s⁻¹ * b i)
    refine hterm.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card, nsmul_eq_mul]
    have hle : (#(Finset.univ.erase (0 : ZMod p)) : ℝ) ≤ p := by
      exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (by simp [ZMod.card])
    simpa [pow_succ', mul_assoc] using
      mul_le_mul_of_nonneg_right hle (mul_nonneg (by positivity) hε_nonneg)
  calc
    (p : ℝ)⁻¹ ^ (k + 1) * _ ≤ (p : ℝ)⁻¹ ^ (k + 1) * ((p : ℝ) ^ (k + 1) * ε) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ε := by rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero (k + 1) hp_neR), one_mul]

end BoxFourier

section Witnesses

/-- Concrete witness on `ZMod 5`: the linear polynomial `X 0 + X 1` in two variables has
degree-`0` rank `2`. -/
theorem polyRank_zero_X_add_X_zmod5 :
    polyRank 0 (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 5)) = 2 := by
  classical
  have hne : (Finsupp.single (0 : Fin 2) 1) ≠ Finsupp.single 1 1 := fun h ↦ by
    simpa using congrArg (fun f ↦ f 0) h
  have hsupp :
      (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod 5)).support =
        {Finsupp.single 0 1, Finsupp.single 1 1} := by
    ext m
    simp only [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
      Finset.mem_insert, Finset.mem_singleton]
    have h1 : (1 : ZMod 5) ≠ 0 := by decide
    by_cases hm0 : m = Finsupp.single 0 1
    · subst hm0; simp [hne.symm, h1]
    · by_cases hm1 : m = Finsupp.single 1 1
      · subst hm1; simp [hne, h1]
      · simp [hm0, hm1, Ne.symm]
  rw [polyRank_eq_card_support, hsupp, Finset.card_pair hne]

/-- Concrete witness on `ZMod 3`: `X 0 ^ 2 - X 0` vanishes on `{0, 1} ^ 2`, so its relative
degree-`1` rank on `{0, 1}` is `0`. -/
theorem relPolyRank_X_sq_sub_X_zmod3 :
    relPolyRank 1 ({0, 1} : Set (ZMod 3)) (X 0 ^ 2 - X 0 : MvPolynomial (Fin 2) (ZMod 3)) = 0 :=
  relPolyRank_zero_of_vanishesOnPi fun x hx ↦ by
    have h0 := hx 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h | h <;> simp [h]

/-- Concrete witness on `ZMod 3`: `X 0 ^ 2 - X 0` has absolute degree-`1` rank `1`. -/
theorem polyRank_X_sq_sub_X_zmod3 :
    polyRank 1 (X 0 ^ 2 - X 0 : MvPolynomial (Fin 2) (ZMod 3)) = 1 := by
  have hle : polyRank 1 (X 0 ^ 2 - X 0 : MvPolynomial (Fin 2) (ZMod 3)) ≤ 1 := by
    rw [polyRank_le_iff, hasPolyRankLe_of_ne_zero one_ne_zero]
    have hprod : HasPolyProductRank 1 (X 0 ^ 2 - X 0 : MvPolynomial (Fin 2) (ZMod 3)) := by
      rw [show (X 0 ^ 2 - X 0 : MvPolynomial (Fin 2) (ZMod 3)) = X 0 * (X 0 - 1) by ring]
      exact (hasPolyProductRank_X le_rfl 0).mul (.of_totalDegree_le
        ((totalDegree_sub _ _).trans (max_le (totalDegree_X 0).le (by simp))))
    exact ⟨fun _ ↦ X 0 ^ 2 - X 0, fun _ ↦ ⟨hprod, le_rfl⟩, by simp⟩
  have hne : polyRank 1 (X 0 ^ 2 - X 0 : MvPolynomial (Fin 2) (ZMod 3)) ≠ 0 := by
    intro h0
    have hz := hasPolyRankLe_polyRank 1 (X 0 ^ 2 - X 0 : MvPolynomial (Fin 2) (ZMod 3))
    rw [h0, hasPolyRankLe_zero_right_iff] at hz
    have hev := congrArg (eval (fun _ : Fin 2 ↦ (2 : ZMod 3))) hz
    norm_num at hev
    exact absurd hev (by decide)
  omega

/-- Strict separation witness between relative and absolute degree-`1` polynomial rank:
`relPolyRank 1 {0, 1} (X 0 ^ 2 - X 0) = 0 < 1 = polyRank 1 (X 0 ^ 2 - X 0)` over `ZMod 3`. -/
theorem relPolyRank_lt_polyRank_witness :
    relPolyRank 1 ({0, 1} : Set (ZMod 3)) (X 0 ^ 2 - X 0 : MvPolynomial (Fin 2) (ZMod 3)) <
      polyRank 1 (X 0 ^ 2 - X 0 : MvPolynomial (Fin 2) (ZMod 3)) := by
  rw [relPolyRank_X_sq_sub_X_zmod3, polyRank_X_sq_sub_X_zmod3]
  omega

end Witnesses

end ZMod
