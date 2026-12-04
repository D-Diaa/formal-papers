/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Shifted Polynomial Independence, Rational-Function Divisors, and Biquadratic Radicands

Establishes general polynomial and rational-function-field results over an arbitrary field `k`
under standard Lean axioms, together with their specialization to consecutive-root biquadratic
triples:

1. **Linear independence of three distinct translates**
   (`PaperLib.AlgebraicGeometry.linearIndependent_comp_X_sub_C_three`): for any monic polynomial
   `Q : k[X]` of degree `n ≥ 2` with `(n : k) ≠ 0` and `(n.choose 2 : k) ≠ 0` and any injective
   shift triple `a : Fin 3 → k`, the three translates `j ↦ Q.comp (X - C (a j))` are
   `k`-linearly independent.
2. **Zero divisors and quadratic Kummer irreducibility for squarefree coprime polynomials**
   (`PaperLib.AlgebraicGeometry.polyZeroDiv`, `PaperLib.AlgebraicGeometry.polyZeroDiv_degree`,
   `PaperLib.AlgebraicGeometry.polyZeroDiv_coeff_of_mem`,
   `PaperLib.AlgebraicGeometry.polyZeroDiv_disjoint`,
   `PaperLib.AlgebraicGeometry.polyRat_ord`,
   `PaperLib.AlgebraicGeometry.polyRad_poly_irreducible`): over any field `k`, computes the degree,
   support coefficients, support disjointness, place valuations of equal-degree quotients `P / Q`,
   and irreducibility of `X ^ 2 - C (P / Q)` (for `0 < P.natDegree`) over `RatFunc k`.
3. **Consecutive-root biquadratic polynomials and radicands**
   (`PaperLib.AlgebraicGeometry.biquadPoly`,
   `PaperLib.AlgebraicGeometry.biquadPoly_linearIndependent`,
   `PaperLib.AlgebraicGeometry.biquadRat`, `PaperLib.AlgebraicGeometry.biquadRad1`,
   `PaperLib.AlgebraicGeometry.biquadRad2`, `PaperLib.AlgebraicGeometry.biquadZeroDiv`,
   `PaperLib.AlgebraicGeometry.biquadZeroDiv_degree`,
   `PaperLib.AlgebraicGeometry.biquadZeroDiv_coeff_of_mem`,
   `PaperLib.AlgebraicGeometry.biquadZeroDiv_disjoint`,
   `PaperLib.AlgebraicGeometry.biquadRad_ord`, `PaperLib.AlgebraicGeometry.biquadRad1_ord`,
   `PaperLib.AlgebraicGeometry.biquadRad2_ord`, `PaperLib.AlgebraicGeometry.biquadRad_ord_root`,
   `PaperLib.AlgebraicGeometry.biquadPoly1`, `PaperLib.AlgebraicGeometry.biquadPoly1_irreducible`):
   specializes the general theory to `P_j(X) = ∏_{i=0}^s (X - (j (s + 1) + i))` (`j ∈ Fin 3`).

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer, 2009, DOI `10.1007/978-3-540-76878-4`.
* S. Lang, *Algebra*, rev. 3rd ed., Graduate Texts in Mathematics **211**, Springer, 2002,
  DOI `10.1007/978-1-4613-0041-0`.
* E. Arbarello, M. Cornalba, P. A. Griffiths, and J. Harris, *Geometry of Algebraic Curves*,
  Vol. I, Grundlehren der mathematischen Wissenschaften **267**, Springer, 1985,
  DOI `10.1007/978-1-4757-5323-3`.
-/

public section

open Polynomial

universe u

namespace PaperLib.AlgebraicGeometry

section ShiftedPolynomials

variable {k : Type u} [Field k]

private lemma coeff_X_sub_C_pow (m : k) (l d : ℕ) :
    ((X - C m : k[X]) ^ l).coeff d =
      if d ≤ l then (-m) ^ (l - d) * (l.choose d : k) else 0 := by
  rw [sub_eq_add_neg, add_pow]
  change (Polynomial.lcoeff k d) _ = _
  rw [map_sum]
  have hterm : ∀ i ∈ Finset.range (l + 1),
      (Polynomial.lcoeff k d) (X ^ i * (-C m) ^ (l - i) * (l.choose i : k[X])) =
        if d = i then (-m) ^ (l - d) * (l.choose d : k) else 0 := by
    intro i _
    change (X ^ i * (-C m) ^ (l - i) * (l.choose i : k[X])).coeff d = _
    rw [← map_neg, ← map_pow, ← C_eq_natCast, mul_assoc, ← C_mul, mul_comm (X ^ i),
      coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  have hmem : d ∈ Finset.range (l + 1) ↔ d ≤ l := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
  simp only [hmem]

private lemma coeff_comp_X_sub_C_top3 (Q : k[X]) {n : ℕ} (hn : 2 ≤ n) (hQmon : Q.Monic)
    (hQdeg : Q.natDegree = n) (m : k) :
    (Q.comp (X - C m)).coeff n = 1 ∧
    (Q.comp (X - C m)).coeff (n - 1) = Q.coeff (n - 1) - (n : k) * m ∧
    (Q.comp (X - C m)).coeff (n - 2) =
      Q.coeff (n - 2) - ((n - 1 : ℕ) : k) * Q.coeff (n - 1) * m +
        ((n.choose 2 : ℕ) : k) * m ^ 2 := by
  have hQsum : Q = ∑ l ∈ Finset.range (n + 1), C (Q.coeff l) * X ^ l := by
    rw [← hQdeg]; exact Q.as_sum_range_C_mul_X_pow
  have hcomp : Q.comp (X - C m) =
      ∑ l ∈ Finset.range (n + 1), C (Q.coeff l) * (X - C m) ^ l := by
    conv_lhs => rw [hQsum]
    rw [sum_comp]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [mul_comp, C_comp, pow_comp]
  have hQn : Q.coeff n = 1 := by rw [← hQdeg]; exact hQmon.leadingCoeff
  have hcoeff_at : ∀ d : ℕ, (Q.comp (X - C m)).coeff d =
      ∑ l ∈ Finset.range (n + 1),
        Q.coeff l * (if d ≤ l then (-m) ^ (l - d) * (l.choose d : k) else 0) := by
    intro d
    change (Polynomial.lcoeff k d) (Q.comp (X - C m)) = _
    rw [hcomp, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change (C (Q.coeff l) * (X - C m) ^ l).coeff d = _
    rw [coeff_C_mul, coeff_X_sub_C_pow]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff_at n, Finset.sum_eq_single n]
    · simp [hQn]
    · intro l hl hne
      have hlt : l < n := by have := Finset.mem_range.mp hl; omega
      simp [not_le.mpr hlt]
    · intro hn'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn'
  · rw [hcoeff_at (n - 1)]
    have hsplit : Finset.range (n + 1) = insert n (insert (n - 1) (Finset.range (n - 1))) := by
      ext l; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    have htail : ∑ l ∈ Finset.range (n - 1),
        Q.coeff l * (if n - 1 ≤ l then (-m) ^ (l - (n - 1)) * (l.choose (n - 1) : k) else 0) =
        0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      simp [not_le.mpr (Finset.mem_range.mp hl)]
    rw [htail, add_zero]
    have hsub1 : n - (n - 1) = 1 := by omega
    have hch1 : n.choose (n - 1) = n := by
      rw [← Nat.choose_symm (by omega : n - 1 ≤ n), hsub1, Nat.choose_one_right]
    simp only [show n - 1 ≤ n by omega, le_refl, ↓reduceIte, hQn, one_mul, hsub1, hch1,
      Nat.sub_self, pow_zero, pow_one, Nat.choose_self, Nat.cast_one, mul_one]
    ring
  · rw [hcoeff_at (n - 2)]
    have hsplit : Finset.range (n + 1) =
        insert n (insert (n - 1) (insert (n - 2) (Finset.range (n - 2)))) := by
      ext l; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp)]
    have htail : ∑ l ∈ Finset.range (n - 2),
        Q.coeff l * (if n - 2 ≤ l then (-m) ^ (l - (n - 2)) * (l.choose (n - 2) : k) else 0) =
        0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      simp [not_le.mpr (Finset.mem_range.mp hl)]
    rw [htail, add_zero]
    have hsub2 : n - (n - 2) = 2 := by omega
    have hsub12 : (n - 1) - (n - 2) = 1 := by omega
    have hch2 : n.choose (n - 2) = n.choose 2 := by
      rw [← Nat.choose_symm (by omega : n - 2 ≤ n), hsub2]
    have hch12 : (n - 1).choose (n - 2) = n - 1 := by
      rw [← Nat.choose_symm (by omega : n - 2 ≤ n - 1), hsub12, Nat.choose_one_right]
    simp only [show n - 2 ≤ n by omega, show n - 2 ≤ n - 1 by omega, le_refl, ↓reduceIte,
      hQn, one_mul, hsub2, hsub12, hch2, hch12, Nat.sub_self, pow_zero, pow_one,
      Nat.choose_self, Nat.cast_one, mul_one]
    ring

/-- **Linear independence of three distinct translates of a monic polynomial**: over any field `k`,
if `Q : k[X]` is monic of degree `n ≥ 2` with `(n : k) ≠ 0` and `(n.choose 2 : k) ≠ 0`, and
`a : Fin 3 → k` is injective, then the three shifted polynomials `j ↦ Q.comp (X - C (a j))` are
`k`-linearly independent. -/
theorem linearIndependent_comp_X_sub_C_three {Q : k[X]} {n : ℕ} (hn : 2 ≤ n)
    (hQmon : Q.Monic) (hQdeg : Q.natDegree = n)
    (hn_ne : (n : k) ≠ 0) (hch_ne : ((n.choose 2 : ℕ) : k) ≠ 0)
    {a : Fin 3 → k} (ha : Function.Injective a) :
    LinearIndependent k (fun j : Fin 3 ↦ Q.comp (X - C (a j))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := coeff_comp_X_sub_C_top3 Q hn hQmon hQdeg (a 0)
  have h1 := coeff_comp_X_sub_C_top3 Q hn hQmon hQdeg (a 1)
  have h2 := coeff_comp_X_sub_C_top3 Q hn hQmon hQdeg (a 2)
  have hsum :
      c 0 • Q.comp (X - C (a 0)) + c 1 • Q.comp (X - C (a 1)) +
        c 2 • Q.comp (X - C (a 2)) = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hc
  have hcn := congrArg (fun p : k[X] ↦ p.coeff n) hsum
  have hcn1 := congrArg (fun p : k[X] ↦ p.coeff (n - 1)) hsum
  have hcn2 := congrArg (fun p : k[X] ↦ p.coeff (n - 2)) hsum
  simp only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_zero] at hcn hcn1 hcn2
  rw [h0.1, h1.1, h2.1] at hcn
  rw [h0.2.1, h1.2.1, h2.2.1] at hcn1
  rw [h0.2.2, h1.2.2, h2.2.2] at hcn2
  have hs0 : c 0 + c 1 + c 2 = 0 := by linear_combination hcn
  have hlin1 : (n : k) * (c 0 * a 0 + c 1 * a 1 + c 2 * a 2) = 0 := by
    linear_combination -hcn1 + Q.coeff (n - 1) * hs0
  have hs1 : c 0 * a 0 + c 1 * a 1 + c 2 * a 2 = 0 :=
    (mul_eq_zero.mp hlin1).resolve_left hn_ne
  have hlin2 : ((n.choose 2 : ℕ) : k) * (c 0 * a 0 ^ 2 + c 1 * a 1 ^ 2 + c 2 * a 2 ^ 2) = 0 := by
    linear_combination hcn2 - Q.coeff (n - 2) * hs0 +
      ((n - 1 : ℕ) : k) * Q.coeff (n - 1) * hs1
  have hs2 : c 0 * a 0 ^ 2 + c 1 * a 1 ^ 2 + c 2 * a 2 ^ 2 = 0 :=
    (mul_eq_zero.mp hlin2).resolve_left hch_ne
  have ha10 : a 1 - a 0 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by cases ha h)
  have ha20 : a 2 - a 0 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by cases ha h)
  have ha21 : a 2 - a 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by cases ha h)
  have hv1 : c 1 * (a 1 - a 0) + c 2 * (a 2 - a 0) = 0 := by
    linear_combination hs1 - a 0 * hs0
  have hv2 : c 2 * ((a 2 - a 0) * (a 2 - a 1)) = 0 := by
    linear_combination hs2 - (a 0 + a 1) * hs1 + a 0 * a 1 * hs0
  have hc2 : c 2 = 0 := (mul_eq_zero.mp hv2).resolve_right (mul_ne_zero ha20 ha21)
  have hc1 : c 1 = 0 := by
    have : c 1 * (a 1 - a 0) = 0 := by linear_combination hv1 - (a 2 - a 0) * hc2
    exact (mul_eq_zero.mp this).resolve_right ha10
  have hc0 : c 0 = 0 := by linear_combination hs0 - hc1 - hc2
  intro j
  fin_cases j <;> assumption

end ShiftedPolynomials

section SquarefreeRatFuncDivisors

variable {k : Type u} [Field k]

/-- The zero divisor of a nonzero polynomial `P : k[X]` viewed in `RatFunc k`. -/
noncomputable def polyZeroDiv {P : k[X]} (hP : P ≠ 0) : TauCeti.Divisor k (RatFunc k) :=
  TauCeti.Divisor.zeros (TauCeti.IsFunctionField.ratFunc k)
    (Units.mk0 (algebraMap k[X] (RatFunc k) P) (RatFunc.algebraMap_ne_zero hP))

private theorem polyRat_ord_infty (P : k[X]) :
    (TauCeti.Place.infty k).ord (algebraMap k[X] (RatFunc k) P) = -(P.natDegree : ℤ) := by
  rw [TauCeti.Place.ord_infty, RatFunc.intDegree_polynomial]

/-- The zero divisor `polyZeroDiv hP` of a nonzero polynomial `P : k[X]` has degree
`P.natDegree`. -/
@[simp]
theorem polyZeroDiv_degree {P : k[X]} (hP : P ≠ 0) :
    TauCeti.Divisor.degree (polyZeroDiv hP) = (P.natDegree : ℤ) :=
  TauCeti.Divisor.degree_zeros_algebraMap hP

private theorem polyZeroDiv_coeff_infty {P : k[X]} (hP : P ≠ 0) :
    (polyZeroDiv hP).coeff (TauCeti.Place.infty k) = 0 := by
  rw [polyZeroDiv, TauCeti.Divisor.coeff_zeros, Units.val_mk0, polyRat_ord_infty]
  omega

private theorem polyRat_ord_finite_eq_coeff {P : k[X]} (hP : P ≠ 0) (hsq : Squarefree P)
    {q : k[X]} (hq : Irreducible q) :
    (TauCeti.Place.adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) P) =
      (polyZeroDiv hP).coeff (TauCeti.Place.adicOfIrreducible hq) := by
  rw [polyZeroDiv, TauCeti.Divisor.coeff_zeros, Units.val_mk0,
    TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hsq]
  split_ifs <;> norm_num

private theorem polyZeroDiv_mem_support_iff {P : k[X]} (hP : P ≠ 0) (hsq : Squarefree P)
    {v : TauCeti.Place k (RatFunc k)} :
    v ∈ (polyZeroDiv hP).support ↔ v.ord (algebraMap k[X] (RatFunc k) P) = 1 := by
  rw [polyZeroDiv, TauCeti.Divisor.mem_support_zeros_iff, Units.val_mk0]
  rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible v with rfl | ⟨q, hq, rfl⟩
  · rw [polyRat_ord_infty]; omega
  · rw [TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hsq]
    split_ifs <;> omega

/-- For a squarefree polynomial `P : k[X]`, every place in the support of `polyZeroDiv hP` has
coefficient `1`. -/
theorem polyZeroDiv_coeff_of_mem {P : k[X]} (hP : P ≠ 0) (hsq : Squarefree P)
    {v : TauCeti.Place k (RatFunc k)} (hv : v ∈ (polyZeroDiv hP).support) :
    (polyZeroDiv hP).coeff v = 1 := by
  rw [polyZeroDiv, TauCeti.Divisor.coeff_zeros, Units.val_mk0,
    (polyZeroDiv_mem_support_iff hP hsq).mp hv]
  norm_num

/-- Two coprime squarefree polynomials `P, Q : k[X]` have disjoint zero-divisor supports on
`RatFunc k`. -/
theorem polyZeroDiv_disjoint {P Q : k[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPsq : Squarefree P) (hQsq : Squarefree Q) (hcop : IsCoprime P Q) :
    Disjoint (polyZeroDiv hP).support (polyZeroDiv hQ).support := by
  rw [Finset.disjoint_left]
  intro v h₁ h₂
  rw [polyZeroDiv_mem_support_iff hP hPsq] at h₁
  rw [polyZeroDiv_mem_support_iff hQ hQsq] at h₂
  rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible v with rfl | ⟨q, hq, rfl⟩
  · rw [polyRat_ord_infty] at h₁; omega
  · rw [TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hPsq] at h₁
    rw [TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hQsq] at h₂
    have hd₁ : q ∣ P := by by_contra h; simp [h] at h₁
    have hd₂ : q ∣ Q := by by_contra h; simp [h] at h₂
    exact hq.not_isUnit (hcop.isUnit_of_dvd' hd₁ hd₂)

/-- For squarefree polynomials `P, Q : k[X]` of equal degree, the order of `P / Q` at any place
`v` of `RatFunc k` equals `(polyZeroDiv hP).coeff v - (polyZeroDiv hQ).coeff v`. -/
theorem polyRat_ord {P Q : k[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPsq : Squarefree P) (hQsq : Squarefree Q) (hdeg : P.natDegree = Q.natDegree)
    (v : TauCeti.Place k (RatFunc k)) :
    v.ord (algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) =
      (polyZeroDiv hP).coeff v - (polyZeroDiv hQ).coeff v := by
  rw [v.ord_div (RatFunc.algebraMap_ne_zero hP) (RatFunc.algebraMap_ne_zero hQ)]
  rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible v with rfl | ⟨q, hq, rfl⟩
  · rw [polyRat_ord_infty, polyRat_ord_infty, hdeg, polyZeroDiv_coeff_infty hP,
      polyZeroDiv_coeff_infty hQ, sub_self, sub_self]
  · rw [polyRat_ord_finite_eq_coeff hP hPsq hq, polyRat_ord_finite_eq_coeff hQ hQsq hq]

/-- Over any field `k`, if `P, Q : k[X]` are nonzero squarefree coprime polynomials with
`0 < P.natDegree`, then `X ^ 2 - C (P / Q)` is irreducible over `RatFunc k`. -/
theorem polyRad_poly_irreducible {P Q : k[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPsq : Squarefree P) (hQsq : Squarefree Q) (hcop : IsCoprime P Q)
    (hpos : 0 < P.natDegree) :
    Irreducible (X ^ 2 - C (algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q)) := by
  obtain ⟨q, hq, hqP⟩ :=
    WfDvdMonoid.exists_irreducible_factor (Polynomial.not_isUnit_of_natDegree_pos P hpos) hP
  have hqQ : ¬(q ∣ Q) := fun h ↦ hq.not_isUnit (hcop.isUnit_of_dvd' hqP h)
  let v := TauCeti.Place.adicOfIrreducible hq
  have hord : v.ord (algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) = 1 := by
    rw [v.ord_div (RatFunc.algebraMap_ne_zero hP) (RatFunc.algebraMap_ne_zero hQ),
      TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hPsq,
      TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hQsq]
    simp [hqP, hqQ]
  refine v.valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one two_ne_zero ?_
  rw [TauCeti.Place.ord_valuation, hord]
  rfl

end SquarefreeRatFuncDivisors

section BiquadPolynomials

variable (k : Type u) [Field k]

/-- The three monic degree-`s + 1` consecutive-root polynomials
`P_j(X) = ∏_{i=0}^s (X - (j (s + 1) + i))` for `j ∈ Fin 3`. They are squarefree and pairwise
coprime whenever `[CharZero k]` (or more generally when `char k > 3 (s + 1)`). -/
@[expose] noncomputable def biquadPoly (s : ℕ) (j : Fin 3) : k[X] :=
  ∏ i : Fin (s + 1), (X - C (((j.val * (s + 1) + i.val : ℕ) : k)))

private theorem biquadPoly_monic (s : ℕ) (j : Fin 3) : (biquadPoly k s j).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

private theorem biquadPoly_natDegree (s : ℕ) (j : Fin 3) :
    (biquadPoly k s j).natDegree = s + 1 := by
  rw [biquadPoly, natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

private theorem biquadPoly_ne_zero (s : ℕ) (j : Fin 3) : biquadPoly k s j ≠ 0 :=
  (biquadPoly_monic k s j).ne_zero

private theorem biquadPoly_comp_shift (s : ℕ) (j : Fin 3) :
    biquadPoly k s j =
      (biquadPoly k s 0).comp (X - C (((j.val * (s + 1) : ℕ) : k))) := by
  rw [biquadPoly, biquadPoly, prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h0 : ((0 : Fin 3).val * (s + 1) + i.val : ℕ) = i.val := by simp
  rw [h0, sub_comp, X_comp, C_comp, Nat.cast_add, map_add, sub_sub]

private theorem biquadPoly_squarefree [CharZero k] (s : ℕ) (j : Fin 3) :
    Squarefree (biquadPoly k s j) := by
  rw [biquadPoly]
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun i _ ↦
    (irreducible_X_sub_C _).squarefree
  intro i₁ _ i₂ _ hne
  refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_).isRelPrime
  refine IsUnit.mk0 _ (sub_ne_zero.mpr fun h ↦ hne ?_)
  have hnat : j.val * (s + 1) + i₁.val = j.val * (s + 1) + i₂.val := Nat.cast_injective h
  exact Fin.ext (by omega)

private theorem biquadPoly_isCoprime [CharZero k] {s : ℕ} {j₁ j₂ : Fin 3} (hj : j₁ ≠ j₂) :
    IsCoprime (biquadPoly k s j₁) (biquadPoly k s j₂) := by
  rw [biquadPoly, biquadPoly]
  refine IsCoprime.prod_left fun i₁ _ ↦ IsCoprime.prod_right fun i₂ _ ↦ ?_
  refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr fun h ↦ ?_))
  have hnat : j₁.val * (s + 1) + i₁.val = j₂.val * (s + 1) + i₂.val := Nat.cast_injective h
  have hi₁ := i₁.isLt; have hi₂ := i₂.isLt
  exact hj (Fin.ext (by nlinarith))

/-- Over a field of characteristic zero, the three polynomials `biquadPoly k s 0`,
`biquadPoly k s 1`, and `biquadPoly k s 2` are `k`-linearly independent for every `s ≥ 1`. -/
theorem biquadPoly_linearIndependent [CharZero k] {s : ℕ} (hs : 1 ≤ s) :
    LinearIndependent k (biquadPoly k s) := by
  set n : ℕ := s + 1
  have hn : 2 ≤ n := by omega
  have hfun : biquadPoly k s =
      fun j : Fin 3 ↦ (biquadPoly k s 0).comp (X - C (((j.val * n : ℕ) : k))) :=
    funext (biquadPoly_comp_shift k s)
  rw [hfun]
  refine linearIndependent_comp_X_sub_C_three hn (biquadPoly_monic k s 0)
    (biquadPoly_natDegree k s 0) (Nat.cast_ne_zero.mpr (by omega))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne') ?_
  intro j₁ j₂ heq
  have hnat : j₁.val * n = j₂.val * n := Nat.cast_injective heq
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) hnat)

end BiquadPolynomials

section BiquadRatFunc

variable (k : Type u) [Field k]

/-- Image of `biquadPoly k s j` in the rational function field `RatFunc k`. -/
@[expose] noncomputable def biquadRat (s : ℕ) (j : Fin 3) : RatFunc k :=
  algebraMap k[X] (RatFunc k) (biquadPoly k s j)

/-- Definitional expansion of `biquadRat k s j`. -/
theorem biquadRat_def (s : ℕ) (j : Fin 3) :
    biquadRat k s j = algebraMap k[X] (RatFunc k) (biquadPoly k s j) :=
  rfl

/-- Each `biquadRat k s j` is a nonzero rational function. -/
@[simp]
theorem biquadRat_ne_zero (s : ℕ) (j : Fin 3) : biquadRat k s j ≠ 0 :=
  RatFunc.algebraMap_ne_zero (biquadPoly_ne_zero k s j)

/-- The first Kummer radicand `P_1 / P_0` in `RatFunc k`. -/
@[expose] noncomputable def biquadRad1 (s : ℕ) : RatFunc k :=
  biquadRat k s 1 / biquadRat k s 0

/-- Definitional expansion of `biquadRad1 k s`. -/
theorem biquadRad1_def (s : ℕ) :
    biquadRad1 k s = biquadRat k s 1 / biquadRat k s 0 :=
  rfl

/-- The second Kummer radicand `P_2 / P_0` in `RatFunc k`. -/
@[expose] noncomputable def biquadRad2 (s : ℕ) : RatFunc k :=
  biquadRat k s 2 / biquadRat k s 0

/-- Definitional expansion of `biquadRad2 k s`. -/
theorem biquadRad2_def (s : ℕ) :
    biquadRad2 k s = biquadRat k s 2 / biquadRat k s 0 :=
  rfl

/-- The first Kummer radicand `biquadRad1 k s` is nonzero. -/
@[simp]
theorem biquadRad1_ne_zero (s : ℕ) : biquadRad1 k s ≠ 0 :=
  div_ne_zero (biquadRat_ne_zero k s 1) (biquadRat_ne_zero k s 0)

/-- The second Kummer radicand `biquadRad2 k s` is nonzero. -/
@[simp]
theorem biquadRad2_ne_zero (s : ℕ) : biquadRad2 k s ≠ 0 :=
  div_ne_zero (biquadRat_ne_zero k s 2) (biquadRat_ne_zero k s 0)

/-- The zero divisor of `biquadRat k s j` on `RatFunc k`. -/
noncomputable def biquadZeroDiv (s : ℕ) (j : Fin 3) : TauCeti.Divisor k (RatFunc k) :=
  polyZeroDiv (biquadPoly_ne_zero k s j)

/-- The zero divisor `biquadZeroDiv k s j` has degree `s + 1`. -/
@[simp]
theorem biquadZeroDiv_degree (s : ℕ) (j : Fin 3) :
    TauCeti.Divisor.degree (biquadZeroDiv k s j) = ((s + 1 : ℕ) : ℤ) := by
  rw [biquadZeroDiv, polyZeroDiv_degree, biquadPoly_natDegree]

/-- Every place in the support of `biquadZeroDiv k s j` has coefficient `1`. -/
theorem biquadZeroDiv_coeff_of_mem [CharZero k] {s : ℕ} {j : Fin 3}
    {P : TauCeti.Place k (RatFunc k)} (hP : P ∈ (biquadZeroDiv k s j).support) :
    (biquadZeroDiv k s j).coeff P = 1 :=
  polyZeroDiv_coeff_of_mem (biquadPoly_ne_zero k s j) (biquadPoly_squarefree k s j) hP

/-- Distinct indices `j₁ ≠ j₂` yield disjoint zero-divisor supports. -/
theorem biquadZeroDiv_disjoint [CharZero k] {s : ℕ} {j₁ j₂ : Fin 3}
    (hj : j₁ ≠ j₂) :
    Disjoint (biquadZeroDiv k s j₁).support (biquadZeroDiv k s j₂).support :=
  polyZeroDiv_disjoint (biquadPoly_ne_zero k s j₁) (biquadPoly_ne_zero k s j₂)
    (biquadPoly_squarefree k s j₁) (biquadPoly_squarefree k s j₂)
    (biquadPoly_isCoprime k hj)

/-- Order of `P_j / P_0` at any place `P` of `RatFunc k`. -/
theorem biquadRad_ord [CharZero k] (s : ℕ) (j : Fin 3)
    (P : TauCeti.Place k (RatFunc k)) :
    P.ord (biquadRat k s j / biquadRat k s 0) =
      (biquadZeroDiv k s j).coeff P - (biquadZeroDiv k s 0).coeff P :=
  polyRat_ord (biquadPoly_ne_zero k s j) (biquadPoly_ne_zero k s 0)
    (biquadPoly_squarefree k s j) (biquadPoly_squarefree k s 0)
    ((biquadPoly_natDegree k s j).trans (biquadPoly_natDegree k s 0).symm) P

/-- Order of `biquadRad1 k s` at any place `P` of `RatFunc k`. -/
theorem biquadRad1_ord [CharZero k] (s : ℕ) (P : TauCeti.Place k (RatFunc k)) :
    P.ord (biquadRad1 k s) =
      (biquadZeroDiv k s 1).coeff P - (biquadZeroDiv k s 0).coeff P :=
  biquadRad_ord k s 1 P

/-- Order of `biquadRad2 k s` at any place `P` of `RatFunc k`. -/
theorem biquadRad2_ord [CharZero k] (s : ℕ) (P : TauCeti.Place k (RatFunc k)) :
    P.ord (biquadRad2 k s) =
      (biquadZeroDiv k s 2).coeff P - (biquadZeroDiv k s 0).coeff P :=
  biquadRad_ord k s 2 P

/-- For `j ≠ 0`, the place at the root `j(s + 1)` of `P_j` gives `P_j / P_0` order `1` and lies
outside the zero supports of `P_l` for all `l ≠ j`. -/
theorem biquadRad_ord_root [CharZero k] (s : ℕ) (j : Fin 3) (hj : j ≠ 0) :
    let P := TauCeti.Place.adicOfIrreducible
      (irreducible_X_sub_C (((j.val * (s + 1) : ℕ) : k)))
    P.ord (biquadRat k s j / biquadRat k s 0) = 1 ∧
      (∀ l : Fin 3, l ≠ j → P ∉ (biquadZeroDiv k s l).support) := by
  intro P
  have hq : Irreducible (X - C (((j.val * (s + 1) : ℕ) : k))) := irreducible_X_sub_C _
  have hdvd : (X - C (((j.val * (s + 1) : ℕ) : k))) ∣ biquadPoly k s j := by
    rw [biquadPoly]
    have hmem : (⟨0, Nat.succ_pos s⟩ : Fin (s + 1)) ∈ Finset.univ := Finset.mem_univ _
    simpa using Finset.dvd_prod_of_mem
      (fun i : Fin (s + 1) ↦ X - C (((j.val * (s + 1) + i.val : ℕ) : k))) hmem
  have hmem : P ∈ (biquadZeroDiv k s j).support := by
    rw [biquadZeroDiv, polyZeroDiv_mem_support_iff (biquadPoly_ne_zero k s j)
      (biquadPoly_squarefree k s j),
      TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq
        (biquadPoly_squarefree k s j)]
    simp only [hdvd, ↓reduceIte]
  have hnot : ∀ l : Fin 3, l ≠ j → P ∉ (biquadZeroDiv k s l).support := fun l hlj ↦
    Finset.disjoint_left.mp (biquadZeroDiv_disjoint k hlj.symm) hmem
  refine ⟨?_, hnot⟩
  have hnot0 : (biquadZeroDiv k s 0).coeff P = 0 :=
    Finsupp.notMem_support_iff.mp (hnot 0 hj.symm)
  rw [biquadRad_ord, biquadZeroDiv_coeff_of_mem k hmem, hnot0, sub_zero]

/-- The defining binomial `X ^ 2 - C (biquadRad1 k s)` of the first quadratic layer. -/
@[expose] noncomputable def biquadPoly1 (s : ℕ) : (RatFunc k)[X] :=
  X ^ 2 - C (biquadRad1 k s)

/-- Definitional expansion of `biquadPoly1 k s`. -/
theorem biquadPoly1_def (s : ℕ) :
    biquadPoly1 k s = X ^ 2 - C (biquadRad1 k s) :=
  rfl

/-- Over a field of characteristic zero, `biquadPoly1 k s` is irreducible over `RatFunc k`. -/
theorem biquadPoly1_irreducible [CharZero k] (s : ℕ) :
    Irreducible (biquadPoly1 k s) :=
  polyRad_poly_irreducible (biquadPoly_ne_zero k s 1) (biquadPoly_ne_zero k s 0)
    (biquadPoly_squarefree k s 1) (biquadPoly_squarefree k s 0)
    (biquadPoly_isCoprime k (by decide : (1 : Fin 3) ≠ 0))
    (by rw [biquadPoly_natDegree]; omega)

end BiquadRatFunc

end PaperLib.AlgebraicGeometry
