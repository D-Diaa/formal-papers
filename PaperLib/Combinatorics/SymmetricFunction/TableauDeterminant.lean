/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

/-!
# Scaled-Row Tableau Enumeration, Binomial Determinants, and Leading Asymptotics

This module develops general $n$-row enumerative and asymptotic theory for bounded semistandard
Young tableaux over scaled-row shapes, proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Combinatorics.scaledRowShape`: the Young diagram with `n` rows of lengths `m * a i`.
- `PaperLib.Combinatorics.antitoneSumFinset`: the finset of antitone tuples `a : Fin n → ℕ` with
  total sum `k`.
- `PaperLib.Combinatorics.scaledSSYTCount`: the total count of bounded semistandard Young tableaux
  in `Fin (r + n)` across all `m`-scaled shapes indexed by `antitoneSumFinset n k`.

## Main results

- `PaperLib.Combinatorics.rowLen_scaledRowShape`,
  `PaperLib.Combinatorics.rowLen_scaledRowShape_eq_zero`,
  `PaperLib.Combinatorics.colLen_zero_scaledRowShape_le`,
  `PaperLib.Combinatorics.card_scaledRowShape`: basic shape properties of `scaledRowShape`.
- `PaperLib.Combinatorics.mem_antitoneSumFinset`,
  `PaperLib.Combinatorics.card_antitoneSumFinset_le`: membership characterization and polynomial
  cardinality bound `(k + 1) ^ (n - 1)` for `antitoneSumFinset n k`.
- `PaperLib.Combinatorics.card_boundedSSYT_ofRowLensFin`,
  `PaperLib.Combinatorics.card_boundedSSYT_scaledRowShape`: general $n$-row binomial determinant
  evaluation of bounded semistandard Young tableaux via Jacobi–Trudi and Vandermonde convolution.
- `PaperLib.Combinatorics.abs_det_scaled_sub_pow_det_le`: leading-power asymptotic bound comparing
  the $m$-scaled binomial determinant against `m ^ (n * r + n * (n - 1) / 2)` times the unscaled
  binomial determinant.

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press
  (1995), `doi:10.1093/oso/9780198534891.001.0001`.
- W. Fulton, *Young Tableaux*, London Mathematical Society Student Texts 35, Cambridge University
  Press (1997), `doi:10.1017/CBO9780511626241`.
- R. P. Stanley (with an appendix by S. Fomin), *Enumerative Combinatorics*, Vol. 2, Cambridge
  University Press (1999), `doi:10.1017/CBO9780511609589`.
- I. Gessel and G. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv. Math.
  58 (1985), no. 3, 300–321, `doi:10.1016/0001-8708(85)90121-5`.
-/

public section

namespace PaperLib.Combinatorics

/-! ### 1. Scaled-row Young diagrams and antitone bounded-sum tuples -/

section ScaledShapes

/-- The Young diagram of at most `n` rows whose `i`-th row has length `m * a i` for `i : Fin n`,
for an antitone tuple `a : Fin n → ℕ`. -/
@[expose] def scaledRowShape (n m : ℕ) (a : Fin n → ℕ) (ha : Antitone a) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i ↦ m * a i) (fun _ _ h ↦ Nat.mul_le_mul_left m (ha h))

/-- Row lengths of `scaledRowShape` inside `Fin n`. -/
@[simp] theorem rowLen_scaledRowShape {n m : ℕ} (a : Fin n → ℕ) (ha : Antitone a) (i : Fin n) :
    (scaledRowShape n m a ha).rowLen i.1 = m * a i :=
  YoungDiagram.rowLen_ofRowLensFin (fun i ↦ m * a i) _ i

/-- Row lengths of `scaledRowShape` vanish at indices `i ≥ n`. -/
@[simp] theorem rowLen_scaledRowShape_eq_zero {n m : ℕ} (a : Fin n → ℕ) (ha : Antitone a)
    {i : ℕ} (hi : n ≤ i) : (scaledRowShape n m a ha).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le (fun i ↦ m * a i) _ hi

/-- The zeroth column length of `scaledRowShape` is at most `n`. -/
theorem colLen_zero_scaledRowShape_le (n m : ℕ) (a : Fin n → ℕ) (ha : Antitone a) :
    (scaledRowShape n m a ha).colLen 0 ≤ n :=
  YoungDiagram.colLen_zero_ofRowLensFin_le (fun i ↦ m * a i) _

/-- Total cell count of `scaledRowShape`. -/
@[simp] theorem card_scaledRowShape (n m : ℕ) (a : Fin n → ℕ) (ha : Antitone a) :
    (scaledRowShape n m a ha).card = ∑ i : Fin n, m * a i :=
  YoungDiagram.card_ofRowLensFin (fun i ↦ m * a i) _

/-- The finite set of all antitone tuples `a : Fin n → ℕ` summing to `k`. -/
@[expose] def antitoneSumFinset (n k : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k + 1)).filter
    (fun a ↦ Antitone a ∧ ∑ i : Fin n, a i = k)

/-- Membership in `antitoneSumFinset n k` characterizes antitone tuples summing to `k`. -/
@[simp] theorem mem_antitoneSumFinset {n k : ℕ} {a : Fin n → ℕ} :
    a ∈ antitoneSumFinset n k ↔ Antitone a ∧ ∑ i : Fin n, a i = k := by
  simp only [antitoneSumFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro ⟨_, hsum⟩ i
  have hle : a i ≤ ∑ j : Fin n, a j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j)) (Finset.mem_univ i)
  omega

/-- Upper bound `(k + 1) ^ (n - 1)` on the cardinality of `antitoneSumFinset n k`. -/
theorem card_antitoneSumFinset_le (n k : ℕ) :
    (antitoneSumFinset n k).card ≤ (k + 1) ^ (n - 1) := by
  cases n with
  | zero =>
    calc (antitoneSumFinset 0 k).card
        ≤ Fintype.card (Fin 0 → ℕ) := Finset.card_le_univ _
      _ = 1 := by simp
      _ = (k + 1) ^ (0 - 1) := by simp
  | succ p =>
    let proj : (Fin (p + 1) → ℕ) → (Fin p → ℕ) := fun a i ↦ a i.castSucc
    let target : Finset (Fin p → ℕ) := Fintype.piFinset fun _ : Fin p ↦ Finset.range (k + 1)
    have hinj : Set.InjOn proj ↑(antitoneSumFinset (p + 1) k) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, mem_antitoneSumFinset] at ha hb
      have hcoord : ∀ i : Fin p, a i.castSucc = b i.castSucc := fun i ↦ congrFun hab i
      have hsum_eq : ∑ i : Fin p, a i.castSucc = ∑ i : Fin p, b i.castSucc :=
        Finset.sum_congr rfl fun i _ ↦ hcoord i
      have ha_split : ∑ i : Fin (p + 1), a i = (∑ i : Fin p, a i.castSucc) + a (Fin.last p) :=
        Fin.sum_univ_castSucc a
      have hb_split : ∑ i : Fin (p + 1), b i = (∑ i : Fin p, b i.castSucc) + b (Fin.last p) :=
        Fin.sum_univ_castSucc b
      have hlast : a (Fin.last p) = b (Fin.last p) := by
        have := ha.2.trans hb.2.symm
        rw [ha_split, hb_split, hsum_eq] at this
        omega
      ext j
      exact Fin.lastCases hlast hcoord j
    have hmaps : Set.MapsTo proj ↑(antitoneSumFinset (p + 1) k) ↑target := by
      intro a ha
      rw [Finset.mem_coe, mem_antitoneSumFinset] at ha
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have hle : a i.castSucc ≤ ∑ j : Fin (p + 1), a j :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j)) (Finset.mem_univ _)
      change a i.castSucc < k + 1
      omega
    calc (antitoneSumFinset (p + 1) k).card
        ≤ target.card := Finset.card_le_card_of_injOn proj hmaps hinj
      _ = (k + 1) ^ p := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.card_range]
      _ = (k + 1) ^ (p + 1 - 1) := by simp

/-- Total number of semistandard Young tableaux with entries in `Fin (r + n)` summed over all
`m`-scaled shapes indexed by `antitoneSumFinset n k`. -/
@[expose] noncomputable def scaledSSYTCount (n m r k : ℕ) : ℕ :=
  ∑ a ∈ (antitoneSumFinset n k).attach,
    Nat.card (TauCeti.BoundedSSYT (r + n) (scaledRowShape n m a.1 (mem_antitoneSumFinset.mp a.2).1))

end ScaledShapes

/-! ### 2. General `n`-row Jacobi–Trudi and Vandermonde binomial determinant evaluation -/

section BinomialDeterminant

private lemma eval_one_hsymm_fin {R : Type*} [CommRing R] {N : ℕ} (hN : 1 ≤ N) (d : ℕ) :
    MvPolynomial.eval (fun _ : Fin N ↦ (1 : R)) (MvPolynomial.hsymm (Fin N) R d) =
      (Nat.choose (d + (N - 1)) (N - 1) : R) := by
  have hsum : MvPolynomial.eval (fun _ : Fin N ↦ (1 : R)) (MvPolynomial.hsymm (Fin N) R d) =
      (Fintype.card (Sym (Fin N) d) : R) := by
    rw [MvPolynomial.hsymm, map_sum]
    have hterm : ∀ s : Sym (Fin N) d,
        (MvPolynomial.eval fun _ : Fin N ↦ (1 : R))
          (Multiset.map MvPolynomial.X s.val).prod = 1 := fun s ↦ by
      simp [map_multiset_prod]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsum, Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
  congr 1
  rw [show N + d - 1 = d + (N - 1) by omega, Nat.choose_symm_add]

private lemma eval_one_hsymmInt_entry {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (f : Fin n → ℕ) (i j : Fin n) :
    MvPolynomial.eval (fun _ : Fin (r + n) ↦ (1 : R))
        (TauCeti.hsymmInt (Fin (r + n)) R ((f i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ))) =
      (Nat.choose (f i + r + (n - 1) - i.1 + j.1) (r + (n - 1)) : R) := by
  by_cases hneg : (f i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ) < 0
  · rw [TauCeti.hsymmInt_of_neg hneg, map_zero]
    have hlt : f i + r + (n - 1) - i.1 + j.1 < r + (n - 1) := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  · have hnonneg : 0 ≤ (f i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ) := le_of_not_gt hneg
    rw [TauCeti.hsymmInt_of_nonneg hnonneg, eval_one_hsymm_fin (by omega : 1 ≤ r + n)]
    congr 2 <;> omega

/-- **Binomial determinant evaluation for `YoungDiagram.ofRowLensFin`**: for any commutative ring
`R`, `r : ℕ`, and antitone `f : Fin n → ℕ`, the number of bounded semistandard Young tableaux of
shape `ofRowLensFin f hf` in `Fin (r + n)` equals the `n × n` binomial determinant
`\det \binom{f_i + r + n - 1 - i}{r + n - 1 - j}`. -/
theorem card_boundedSSYT_ofRowLensFin {R : Type*} [CommRing R] {n : ℕ} (r : ℕ)
    (f : Fin n → ℕ) (hf : Antitone f) :
    (Nat.card (TauCeti.BoundedSSYT (r + n) (YoungDiagram.ofRowLensFin f hf)) : R) =
      (Matrix.of fun i j : Fin n ↦
        (Nat.choose (f i + r + (n - 1) - i.1) (r + (n - 1) - j.1) : R)).det := by
  have heval : (Nat.card (TauCeti.BoundedSSYT (r + n) (YoungDiagram.ofRowLensFin f hf)) : R) =
      MvPolynomial.eval (fun _ : Fin (r + n) ↦ (1 : R))
        (TauCeti.diagramSchurPoly (r + n) R (YoungDiagram.ofRowLensFin f hf)) :=
    (TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT (r + n)
      (YoungDiagram.ofRowLensFin f hf)).symm
  rw [heval, TauCeti.diagramSchurPoly_eq_det_hsymmInt (r + n) (YoungDiagram.ofRowLensFin f hf)
    (YoungDiagram.colLen_zero_ofRowLensFin_le f hf), RingHom.map_det]
  cases n with
  | zero =>
    rw [Matrix.det_fin_zero, Matrix.det_fin_zero]
  | succ p =>
    let M₁ : Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
      Matrix.of fun i c : Fin (p + 1) ↦
        (Nat.choose (f i + r + p - i.1) (r + p - c.1) : R)
    let U : Matrix (Fin (p + 1)) (Fin (p + 1)) R :=
      Matrix.of fun c j : Fin (p + 1) ↦ (Nat.choose j.1 c.1 : R)
    have hU_tri : U.IsUpperTriangular := by
      intro c j hj
      change (Nat.choose j.1 c.1 : R) = 0
      rw [Nat.choose_eq_zero_of_lt (show j.1 < c.1 from hj), Nat.cast_zero]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_tri]
      refine Finset.prod_eq_one fun c _ ↦ ?_
      change (Nat.choose c.1 c.1 : R) = 1
      rw [Nat.choose_self, Nat.cast_one]
    have hmat : (MvPolynomial.eval (fun _ : Fin (r + (p + 1)) ↦ (1 : R))).mapMatrix
        (Matrix.of fun i j : Fin (p + 1) ↦ TauCeti.hsymmInt (Fin (r + (p + 1))) R
          (((YoungDiagram.ofRowLensFin f hf).rowLen i.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ))) =
        M₁ * U := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        YoungDiagram.rowLen_ofRowLensFin, Matrix.mul_apply]
      rw [eval_one_hsymmInt_entry (Nat.succ_pos p) r f i j]
      simp only [Nat.succ_sub_one, M₁, U, Matrix.of_apply]
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ Nat.choose (f i + r + p - i.1) a * Nat.choose j.1 b) (r + p),
        ← Finset.sum_range_reflect]
      push_cast
      have hrefl : ∑ x ∈ Finset.range (r + p + 1),
          (Nat.choose (f i + r + p - i.1) (r + p - x) : R) *
            (Nat.choose j.1 (r + p - (r + p - x)) : R) =
          ∑ c ∈ Finset.range (r + p + 1),
            (Nat.choose (f i + r + p - i.1) (r + p - c) : R) * (Nat.choose j.1 c : R) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hcle : c ≤ r + p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
        rw [Nat.sub_sub_self hcle]
      rw [Fin.sum_univ_eq_sum_range (fun c ↦
        (Nat.choose (f i + r + p - i.1) (r + p - c) : R) * (Nat.choose j.1 c : R)) (p + 1),
        Nat.succ_eq_add_one, hrefl, show r + p + 1 = (p + 1) + r by omega, Finset.sum_range_add]
      have hzero : ∑ c ∈ Finset.range r,
          (Nat.choose (f i + r + p - i.1) (r + p - (p + 1 + c)) : R) *
            (Nat.choose j.1 (p + 1 + c) : R) = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [Nat.choose_eq_zero_of_lt (by omega : j.1 < p + 1 + c), Nat.cast_zero, mul_zero]
      rw [hzero, add_zero]
    rw [hmat, Matrix.det_mul, hU_det, mul_one]
    simp only [Nat.succ_sub_one, M₁]

/-- **Binomial determinant evaluation for `scaledRowShape`**: for any commutative ring `R`,
`m, r : ℕ`, and antitone `a : Fin n → ℕ`, the number of bounded semistandard Young tableaux of
shape `scaledRowShape n m a ha` in `Fin (r + n)` equals
`\det \binom{m a_i + r + n - 1 - i}{r + n - 1 - j}`. -/
theorem card_boundedSSYT_scaledRowShape {R : Type*} [CommRing R] {n : ℕ} (m r : ℕ)
    (a : Fin n → ℕ) (ha : Antitone a) :
    (Nat.card (TauCeti.BoundedSSYT (r + n) (scaledRowShape n m a ha)) : R) =
      (Matrix.of fun i j : Fin n ↦
        (Nat.choose (m * a i + r + (n - 1) - i.1) (r + (n - 1) - j.1) : R)).det :=
  card_boundedSSYT_ofRowLensFin r (fun i ↦ m * a i)
    (fun _ _ h ↦ Nat.mul_le_mul_left m (ha h))

end BinomialDeterminant

/-! ### 3. General `n`-row, `m`-scaled leading-determinant asymptotic bound -/

section LeadingAsymptotic

private lemma abs_prod_sub_prod_le {d : ℕ} {f g : Fin d → ℚ} {A B : ℚ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfg : ∀ t, |f t - g t| ≤ A) (hf : ∀ t, |f t| ≤ B) (hg : ∀ t, |g t| ≤ B) :
    |∏ t : Fin d, f t - ∏ t : Fin d, g t| ≤ (d : ℚ) * A * B ^ (d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit : f 0 * ∏ t : Fin d, f t.succ - g 0 * ∏ t : Fin d, g t.succ =
        (f 0 - g 0) * ∏ t : Fin d, f t.succ +
          g 0 * (∏ t : Fin d, f t.succ - ∏ t : Fin d, g t.succ) := by ring
    rw [hsplit]
    have hprod_f : |∏ t : Fin d, f t.succ| ≤ B ^ d := by
      calc |∏ t : Fin d, f t.succ|
          = ∏ t : Fin d, |f t.succ| := Finset.abs_prod _ _
        _ ≤ ∏ _t : Fin d, B :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun t _ ↦ hf t.succ)
        _ = B ^ d := by simp
    have htail := ih (fun t ↦ hfg t.succ) (fun t ↦ hf t.succ) (fun t ↦ hg t.succ)
    have h1 : |(f 0 - g 0) * ∏ t : Fin d, f t.succ| ≤ A * B ^ d := by
      rw [abs_mul]
      exact mul_le_mul (hfg 0) hprod_f (abs_nonneg _) hA
    have h2 : |g 0 * (∏ t : Fin d, f t.succ - ∏ t : Fin d, g t.succ)| ≤
        B * ((d : ℚ) * A * B ^ (d - 1)) := by
      rw [abs_mul]
      exact mul_le_mul (hg 0) htail (abs_nonneg _) hB
    have hcomb : B * ((d : ℚ) * A * B ^ (d - 1)) = (d : ℚ) * A * B ^ d := by
      cases d with
      | zero => simp
      | succ d' =>
        simp only [Nat.succ_sub_one]
        rw [pow_succ']
        ring
    calc |(f 0 - g 0) * ∏ t : Fin d, f t.succ +
            g 0 * (∏ t : Fin d, f t.succ - ∏ t : Fin d, g t.succ)|
        ≤ |(f 0 - g 0) * ∏ t : Fin d, f t.succ| +
            |g 0 * (∏ t : Fin d, f t.succ - ∏ t : Fin d, g t.succ)| := abs_add_le _ _
      _ ≤ A * B ^ d + B * ((d : ℚ) * A * B ^ (d - 1)) := add_le_add h1 h2
      _ = ((d + 1 : ℕ) : ℚ) * A * B ^ ((d + 1) - 1) := by
          rw [hcomb, Nat.add_sub_cancel]; push_cast; ring

private lemma choose_mul_factorial_rat (y d : ℕ) :
    (Nat.choose y d : ℚ) * (d.factorial : ℚ) = ∏ t : Fin d, ((y : ℚ) - (t : ℚ)) := by
  by_cases hdy : d ≤ y
  · have hnat : Nat.choose y d * d.factorial = ∏ t ∈ Finset.range d, (y - t) := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range]
    have hq := congrArg (Nat.cast : ℕ → ℚ) hnat
    push_cast at hq
    rw [hq, Fin.prod_univ_eq_prod_range (fun t ↦ (y : ℚ) - (t : ℚ)) d]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have hty : t ≤ y := (Finset.mem_range.mp ht).le.trans hdy
    rw [Nat.cast_sub hty]
  · have hyd : y < d := lt_of_not_ge hdy
    rw [Nat.choose_eq_zero_of_lt hyd, Nat.cast_zero, zero_mul]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨y, hyd⟩ : Fin d)) ?_
    exact sub_self (y : ℚ)

private lemma abs_choose_sub_pow_div_factorial_le (d : ℕ) (α M : ℚ) (hα : 0 ≤ α)
    (hM : 0 ≤ M) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ (x y : ℕ), |(y : ℚ) - α * (x : ℚ)| ≤ M →
      |(Nat.choose y d : ℚ) - (α * (x : ℚ)) ^ d / (d.factorial : ℚ)| ≤
        C * ((x : ℚ) + 1) ^ (d - 1) := by
  cases d with
  | zero =>
    refine ⟨0, le_rfl, fun x y _ ↦ ?_⟩
    simp
  | succ d' =>
    set d := d' + 1
    have hfact_pos : (0 : ℚ) < (d.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    refine ⟨(d : ℚ) * (M + (d : ℚ)) * (M + α + (d : ℚ)) ^ (d - 1) / (d.factorial : ℚ),
      by positivity, fun x y hxy ↦ ?_⟩
    let f : Fin d → ℚ := fun t ↦ (y : ℚ) - (t : ℚ)
    let g : Fin d → ℚ := fun _ ↦ α * (x : ℚ)
    have hA : 0 ≤ M + (d : ℚ) := by positivity
    have hx1 : (1 : ℚ) ≤ (x : ℚ) + 1 := by
      have : (0 : ℚ) ≤ (x : ℚ) := Nat.cast_nonneg x
      linarith
    have hB : 0 ≤ (M + α + (d : ℚ)) * ((x : ℚ) + 1) := by positivity
    have hfg : ∀ t : Fin d, |f t - g t| ≤ M + (d : ℚ) := fun t ↦ by
      have ht_le : (t : ℚ) ≤ (d : ℚ) := by exact_mod_cast t.isLt.le
      have ht_nonneg : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t.1
      calc |((y : ℚ) - (t : ℚ)) - α * (x : ℚ)|
          = |((y : ℚ) - α * (x : ℚ)) - (t : ℚ)| := by ring_nf
        _ ≤ |(y : ℚ) - α * (x : ℚ)| + |(t : ℚ)| := abs_sub _ _
        _ = |(y : ℚ) - α * (x : ℚ)| + (t : ℚ) := by rw [abs_of_nonneg ht_nonneg]
        _ ≤ M + (d : ℚ) := add_le_add hxy ht_le
    have hg : ∀ t : Fin d, |g t| ≤ (M + α + (d : ℚ)) * ((x : ℚ) + 1) := fun t ↦ by
      have hgx : 0 ≤ α * (x : ℚ) := mul_nonneg hα (Nat.cast_nonneg x)
      rw [show |g t| = α * (x : ℚ) from abs_of_nonneg hgx]
      nlinarith
    have hf : ∀ t : Fin d, |f t| ≤ (M + α + (d : ℚ)) * ((x : ℚ) + 1) := fun t ↦ by
      calc |f t| = |(f t - g t) + g t| := by ring_nf
        _ ≤ |f t - g t| + |g t| := abs_add_le _ _
        _ ≤ (M + (d : ℚ)) + α * ((x : ℚ) + 1) := by
            refine add_le_add (hfg t) ?_
            have hgx : 0 ≤ α * (x : ℚ) := mul_nonneg hα (Nat.cast_nonneg x)
            rw [show |g t| = α * (x : ℚ) from abs_of_nonneg hgx]
            nlinarith
        _ ≤ (M + (d : ℚ)) * ((x : ℚ) + 1) + α * ((x : ℚ) + 1) := by nlinarith
        _ = (M + α + (d : ℚ)) * ((x : ℚ) + 1) := by ring
    have hprod := abs_prod_sub_prod_le hA hB hfg hf hg
    have hprod_f : ∏ t : Fin d, f t = (Nat.choose y d : ℚ) * (d.factorial : ℚ) :=
      (choose_mul_factorial_rat y d).symm
    have hprod_g : ∏ t : Fin d, g t = (α * (x : ℚ)) ^ d := by
      simp [g]
    rw [hprod_f, hprod_g] at hprod
    have hdiv : |(Nat.choose y d : ℚ) - (α * (x : ℚ)) ^ d / (d.factorial : ℚ)| =
        |(Nat.choose y d : ℚ) * (d.factorial : ℚ) - (α * (x : ℚ)) ^ d| / (d.factorial : ℚ) := by
      rw [show (Nat.choose y d : ℚ) - (α * (x : ℚ)) ^ d / (d.factorial : ℚ) =
          ((Nat.choose y d : ℚ) * (d.factorial : ℚ) - (α * (x : ℚ)) ^ d) / (d.factorial : ℚ) by
        field_simp [hfact_pos.ne']]
      rw [abs_div, abs_of_pos hfact_pos]
    rw [hdiv]
    calc |(Nat.choose y d : ℚ) * (d.factorial : ℚ) - (α * (x : ℚ)) ^ d| / (d.factorial : ℚ)
        ≤ ((d : ℚ) * (M + (d : ℚ)) * ((M + α + (d : ℚ)) * ((x : ℚ) + 1)) ^ (d - 1)) /
            (d.factorial : ℚ) :=
          div_le_div_of_nonneg_right hprod hfact_pos.le
      _ = ((d : ℚ) * (M + (d : ℚ)) * (M + α + (d : ℚ)) ^ (d - 1) / (d.factorial : ℚ)) *
            ((x : ℚ) + 1) ^ (d - 1) := by rw [mul_pow]; ring

private lemma sum_col_deg_eq (n r : ℕ) :
    ∑ j : Fin n, (r + (n - 1) - j.1) = n * r + n * (n - 1) / 2 := by
  cases n with
  | zero => simp
  | succ p =>
    have hsplit : ∑ j : Fin (p + 1), (r + (p + 1 - 1) - j.1) =
        ∑ j : Fin (p + 1), (r + (p - j.1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      omega
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    have htri : ∑ j : Fin (p + 1), (p - j.1) = (p + 1) * p / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ p - j) (p + 1),
        ← Finset.sum_range_reflect (fun j ↦ p - j) (p + 1)]
      have hsub : ∀ x ∈ Finset.range (p + 1), p - (p + 1 - 1 - x) = x := fun x hx ↦ by
        have hx' : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        omega
      rw [Finset.sum_congr rfl hsub, Finset.sum_range_id]
      simp only [Nat.add_sub_cancel]
    rw [htri]
    simp only [Nat.succ_sub_one]

/-- **General `n`-row, `m`-scaled leading-determinant asymptotic bound**: for all `n, m, r : ℕ`,
there exists a rational constant `C ≥ 0` such that for any `k : ℕ` and any tuple `a : Fin n → ℕ`
bounded by `a i ≤ k`, the binomial determinant at row lengths `m * a i` approximates `m ^ E` times
the binomial determinant at `a i` (where `E = n * r + n * (n - 1) / 2`) up to an error bounded
by `C * ((k : ℚ) + 1) ^ (E - 1)`. -/
theorem abs_det_scaled_sub_pow_det_le (n m r : ℕ) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ (k : ℕ) (a : Fin n → ℕ), (∀ i, a i ≤ k) →
      |(Matrix.of fun i j : Fin n ↦
          (Nat.choose (m * a i + r + (n - 1) - i.1) (r + (n - 1) - j.1) : ℚ)).det -
        (m : ℚ) ^ (n * r + n * (n - 1) / 2) *
          (Matrix.of fun i j : Fin n ↦
            (Nat.choose (a i) (r + (n - 1) - j.1) : ℚ)).det| ≤
        C * ((k : ℚ) + 1) ^ (n * r + n * (n - 1) / 2 - 1) := by
  by_cases hE0 : n * r + n * (n - 1) / 2 = 0
  · refine ⟨0, le_rfl, fun k a _ ↦ ?_⟩
    rw [hE0, pow_zero, one_mul, zero_mul]
    have hcase : n = 0 ∨ (n = 1 ∧ r = 0) := by
      rcases n with _ | _ | n'
      · exact Or.inl rfl
      · right; exact ⟨rfl, by simpa using hE0⟩
      · exfalso
        have hpos : 0 < (n' + 1 + 1) * (n' + 1) / 2 :=
          Nat.div_pos (by nlinarith) (by decide)
        have h1 : (n' + 1 + 1) - 1 = n' + 1 := rfl
        rw [h1] at hE0
        omega
    rcases hcase with rfl | ⟨rfl, rfl⟩
    · rw [Matrix.det_fin_zero, Matrix.det_fin_zero, sub_self, abs_zero]
    · have h1 : (Matrix.of fun i j : Fin 1 ↦
          (Nat.choose (m * a i + 0 + (1 - 1) - i.1) (0 + (1 - 1) - j.1) : ℚ)).det = 1 := by
        rw [Matrix.det_fin_one]; simp
      have h2 : (Matrix.of fun i j : Fin 1 ↦
          (Nat.choose (a i) (0 + (1 - 1) - j.1) : ℚ)).det = 1 := by
        rw [Matrix.det_fin_one]; simp
      rw [h1, h2, sub_self, abs_zero]
  · have hE_pos : 1 ≤ n * r + n * (n - 1) / 2 := Nat.pos_of_ne_zero hE0
    have hn_pos : 1 ≤ n := by
      by_contra h
      have hn0 : n = 0 := by omega
      subst hn0; simp at hE0
    let deg : Fin n → ℕ := fun j ↦ r + (n - 1) - j.1
    have hdeg_sum : ∑ j : Fin n, deg j = n * r + n * (n - 1) / 2 := sum_col_deg_eq n r
    have happrox1 : ∀ j : Fin n, ∃ C₁ : ℚ, 0 ≤ C₁ ∧ ∀ (x y : ℕ),
        |(y : ℚ) - (m : ℚ) * (x : ℚ)| ≤ ((r + n - 1 : ℕ) : ℚ) →
          |(Nat.choose y (deg j) : ℚ) - ((m : ℚ) * (x : ℚ)) ^ (deg j) /
            ((deg j).factorial : ℚ)| ≤ C₁ * ((x : ℚ) + 1) ^ (deg j - 1) :=
      fun j ↦ abs_choose_sub_pow_div_factorial_le (deg j) (m : ℚ) ((r + n - 1 : ℕ) : ℚ)
        (Nat.cast_nonneg m) (Nat.cast_nonneg _)
    have happrox2 : ∀ j : Fin n, ∃ C₂ : ℚ, 0 ≤ C₂ ∧ ∀ (x y : ℕ),
        |(y : ℚ) - 1 * (x : ℚ)| ≤ 0 →
          |(Nat.choose y (deg j) : ℚ) - (1 * (x : ℚ)) ^ (deg j) /
            ((deg j).factorial : ℚ)| ≤ C₂ * ((x : ℚ) + 1) ^ (deg j - 1) :=
      fun j ↦ abs_choose_sub_pow_div_factorial_le (deg j) 1 0 zero_le_one le_rfl
    choose C₁ hC₁_nonneg hC₁_bound using happrox1
    choose C₂ hC₂_nonneg hC₂_bound using happrox2
    let A₀ : ℚ := ∑ j : Fin n, (C₁ j + (m : ℚ) ^ (deg j) * C₂ j)
    let B₀ : ℚ := ∑ j : Fin n, ((m : ℚ) ^ (deg j) + C₁ j + (m : ℚ) ^ (deg j) * C₂ j)
    have hA₀_nonneg : 0 ≤ A₀ :=
      Finset.sum_nonneg fun j _ ↦ add_nonneg (hC₁_nonneg j)
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) _) (hC₂_nonneg j))
    have hB₀_nonneg : 0 ≤ B₀ :=
      Finset.sum_nonneg fun j _ ↦ add_nonneg
        (add_nonneg (pow_nonneg (Nat.cast_nonneg m) _) (hC₁_nonneg j))
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) _) (hC₂_nonneg j))
    refine ⟨(n.factorial : ℚ) * (n : ℚ) * A₀ * B₀ ^ (n - 1), by positivity, fun k a hak ↦ ?_⟩
    let L : ℚ := (k : ℚ) + 1
    have hL_ge_one : 1 ≤ L := by
      have : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      linarith
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
    have hcol_diff : ∀ (i j : Fin n),
        |(Nat.choose (m * a i + r + (n - 1) - i.1) (deg j) : ℚ) -
            (m : ℚ) ^ (deg j) * (Nat.choose (a i) (deg j) : ℚ)| * L ≤
          A₀ * L ^ (deg j) := by
      intro i j
      have hCA : C₁ j + (m : ℚ) ^ (deg j) * C₂ j ≤ A₀ :=
        Finset.single_le_sum (f := fun j' : Fin n ↦ C₁ j' + (m : ℚ) ^ (deg j') * C₂ j')
          (fun j' _ ↦ add_nonneg (hC₁_nonneg j')
            (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) _) (hC₂_nonneg j')))
          (Finset.mem_univ j)
      by_cases hdj : deg j = 0
      · simp only [hdj, Nat.choose_zero_right, Nat.cast_one, pow_zero, sub_self,
          abs_zero, zero_mul, mul_one]
        exact hA₀_nonneg
      · have hdj_pos : 1 ≤ deg j := Nat.pos_of_ne_zero hdj
        have hdiff_m : |((m * a i + r + (n - 1) - i.1 : ℕ) : ℚ) - (m : ℚ) * (a i : ℚ)| ≤
            ((r + n - 1 : ℕ) : ℚ) := by
          have hi_le : i.1 ≤ r + (n - 1) := by omega
          have hsub_eq : ((m * a i + r + (n - 1) - i.1 : ℕ) : ℚ) - (m : ℚ) * (a i : ℚ) =
              ((r + (n - 1) - i.1 : ℕ) : ℚ) := by
            rw [Nat.cast_sub (by omega : i.1 ≤ m * a i + r + (n - 1)), Nat.cast_sub hi_le]
            push_cast
            ring
          rw [hsub_eq, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (by omega : r + (n - 1) - i.1 ≤ r + n - 1)
        have hb1 := hC₁_bound j (a i) (m * a i + r + (n - 1) - i.1) hdiff_m
        have hb2 := hC₂_bound j (a i) (a i) (by simp)
        have hb2' : |(m : ℚ) ^ (deg j) * (Nat.choose (a i) (deg j) : ℚ) -
            ((m : ℚ) * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ)| ≤
            (m : ℚ) ^ (deg j) * C₂ j * ((a i : ℚ) + 1) ^ (deg j - 1) := by
          have hm_pow_nonneg : (0 : ℚ) ≤ (m : ℚ) ^ (deg j) := pow_nonneg (Nat.cast_nonneg m) _
          have hmul := mul_le_mul_of_nonneg_left hb2 hm_pow_nonneg
          rw [← abs_of_nonneg hm_pow_nonneg, ← abs_mul] at hmul
          have hrew : (m : ℚ) ^ (deg j) * ((Nat.choose (a i) (deg j) : ℚ) -
              (1 * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ)) =
              (m : ℚ) ^ (deg j) * (Nat.choose (a i) (deg j) : ℚ) -
              ((m : ℚ) * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ) := by
            rw [one_mul, mul_sub, mul_pow, mul_div_assoc']
          rw [hrew, abs_of_nonneg hm_pow_nonneg] at hmul
          exact hmul.trans_eq (by ring)
        have htri : |(Nat.choose (m * a i + r + (n - 1) - i.1) (deg j) : ℚ) -
            (m : ℚ) ^ (deg j) * (Nat.choose (a i) (deg j) : ℚ)| ≤
            (C₁ j + (m : ℚ) ^ (deg j) * C₂ j) * ((a i : ℚ) + 1) ^ (deg j - 1) := by
          have hsub : |(Nat.choose (m * a i + r + (n - 1) - i.1) (deg j) : ℚ) -
                (m : ℚ) ^ (deg j) * (Nat.choose (a i) (deg j) : ℚ)| ≤
              |(Nat.choose (m * a i + r + (n - 1) - i.1) (deg j) : ℚ) -
                  ((m : ℚ) * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ)| +
                |(m : ℚ) ^ (deg j) * (Nat.choose (a i) (deg j) : ℚ) -
                  ((m : ℚ) * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ)| := by
            simpa [abs_sub_comm] using abs_sub_le
              (Nat.choose (m * a i + r + (n - 1) - i.1) (deg j) : ℚ)
              (((m : ℚ) * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ))
              ((m : ℚ) ^ (deg j) * (Nat.choose (a i) (deg j) : ℚ))
          calc |(Nat.choose (m * a i + r + (n - 1) - i.1) (deg j) : ℚ) -
                (m : ℚ) ^ (deg j) * (Nat.choose (a i) (deg j) : ℚ)|
              ≤ |(Nat.choose (m * a i + r + (n - 1) - i.1) (deg j) : ℚ) -
                  ((m : ℚ) * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ)| +
                |(m : ℚ) ^ (deg j) * (Nat.choose (a i) (deg j) : ℚ) -
                  ((m : ℚ) * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ)| := hsub
            _ ≤ C₁ j * ((a i : ℚ) + 1) ^ (deg j - 1) +
                  (m : ℚ) ^ (deg j) * C₂ j * ((a i : ℚ) + 1) ^ (deg j - 1) :=
                add_le_add hb1 hb2'
            _ = (C₁ j + (m : ℚ) ^ (deg j) * C₂ j) * ((a i : ℚ) + 1) ^ (deg j - 1) := by ring
        have hpow_le : ((a i : ℚ) + 1) ^ (deg j - 1) ≤ L ^ (deg j - 1) := by
          have ha_le : (a i : ℚ) + 1 ≤ L := by
            change (a i : ℚ) + 1 ≤ (k : ℚ) + 1
            gcongr
            exact_mod_cast hak i
          exact pow_le_pow_left₀ (by positivity) ha_le _
        have h1 : |(Nat.choose (m * a i + r + (n - 1) - i.1) (deg j) : ℚ) -
            (m : ℚ) ^ (deg j) * (Nat.choose (a i) (deg j) : ℚ)| ≤ A₀ * L ^ (deg j - 1) :=
          htri.trans (mul_le_mul hCA hpow_le (pow_nonneg (by positivity) _) hA₀_nonneg)
        have hmulL := mul_le_mul_of_nonneg_right h1 hL_pos.le
        rwa [mul_assoc, ← pow_succ, Nat.sub_add_cancel hdj_pos] at hmulL
    have hcol_entry : ∀ (i j : Fin n),
        |(Nat.choose (m * a i + r + (n - 1) - i.1) (deg j) : ℚ)| ≤ B₀ * L ^ (deg j) ∧
        |(m : ℚ) ^ (deg j) * (Nat.choose (a i) (deg j) : ℚ)| ≤ B₀ * L ^ (deg j) := by
      intro i j
      have hCB_sum : (m : ℚ) ^ (deg j) + C₁ j + (m : ℚ) ^ (deg j) * C₂ j ≤ B₀ :=
        Finset.single_le_sum
          (f := fun j' : Fin n ↦ (m : ℚ) ^ (deg j') + C₁ j' + (m : ℚ) ^ (deg j') * C₂ j')
          (fun j' _ ↦ add_nonneg
            (add_nonneg (pow_nonneg (Nat.cast_nonneg m) _) (hC₁_nonneg j'))
            (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) _) (hC₂_nonneg j')))
          (Finset.mem_univ j)
      have hCB1 : (m : ℚ) ^ (deg j) + C₁ j ≤ B₀ :=
        le_trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) _)
          (hC₂_nonneg j))) hCB_sum
      have hCB2 : (m : ℚ) ^ (deg j) + (m : ℚ) ^ (deg j) * C₂ j ≤ B₀ :=
        le_trans (by linarith [hC₁_nonneg j]) hCB_sum
      have ha1_le_L : (a i : ℚ) + 1 ≤ L := by
        change (a i : ℚ) + 1 ≤ (k : ℚ) + 1
        gcongr
        exact_mod_cast hak i
      have hpow_le1 : ((a i : ℚ) + 1) ^ (deg j - 1) ≤ L ^ (deg j) :=
        (pow_le_pow_right₀ (by have : (0 : ℚ) ≤ (a i : ℚ) := Nat.cast_nonneg _; linarith)
          (Nat.sub_le (deg j) 1)).trans (pow_le_pow_left₀ (by positivity) ha1_le_L (deg j))
      have hpow_main : ((m : ℚ) * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ) ≤
          (m : ℚ) ^ (deg j) * L ^ (deg j) := by
        have hfact_ge : (1 : ℚ) ≤ ((deg j).factorial : ℚ) := by
          exact_mod_cast Nat.factorial_pos (deg j)
        have ha_le_L : (a i : ℚ) ≤ L := le_trans (by linarith) ha1_le_L
        calc ((m : ℚ) * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ)
            ≤ ((m : ℚ) * (a i : ℚ)) ^ (deg j) :=
              div_le_self (pow_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg _)) _)
                hfact_ge
          _ = (m : ℚ) ^ (deg j) * (a i : ℚ) ^ (deg j) := mul_pow _ _ _
          _ ≤ (m : ℚ) ^ (deg j) * L ^ (deg j) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg _) ha_le_L (deg j))
                (pow_nonneg (Nat.cast_nonneg m) _)
      have hb1 := hC₁_bound j (a i) (m * a i + r + (n - 1) - i.1) (by
        have hi_le : i.1 ≤ r + (n - 1) := by omega
        have hsub_eq : ((m * a i + r + (n - 1) - i.1 : ℕ) : ℚ) - (m : ℚ) * (a i : ℚ) =
            ((r + (n - 1) - i.1 : ℕ) : ℚ) := by
          rw [Nat.cast_sub (by omega : i.1 ≤ m * a i + r + (n - 1)), Nat.cast_sub hi_le]
          push_cast; ring
        rw [hsub_eq, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (by omega : r + (n - 1) - i.1 ≤ r + n - 1))
      have hb2 := hC₂_bound j (a i) (a i) (by simp)
      refine ⟨?_, ?_⟩
      · have h1 : |(Nat.choose (m * a i + r + (n - 1) - i.1) (deg j) : ℚ)| ≤
            ((m : ℚ) ^ (deg j) * L ^ (deg j)) + C₁ j * L ^ (deg j) := by
          have ht := abs_sub_abs_le_abs_sub (Nat.choose (m * a i + r + (n - 1) - i.1) (deg j) : ℚ)
            (((m : ℚ) * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ))
          have hnn : 0 ≤ ((m : ℚ) * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ) := by positivity
          rw [abs_of_nonneg hnn] at ht
          have := hb1.trans (mul_le_mul_of_nonneg_left hpow_le1 (hC₁_nonneg j))
          linarith
        exact h1.trans (by
          rw [show (m : ℚ) ^ (deg j) * L ^ (deg j) + C₁ j * L ^ (deg j) =
            ((m : ℚ) ^ (deg j) + C₁ j) * L ^ (deg j) by ring]
          exact mul_le_mul_of_nonneg_right hCB1 (pow_nonneg hL_pos.le _))
      · have h2 : |(m : ℚ) ^ (deg j) * (Nat.choose (a i) (deg j) : ℚ)| ≤
            ((m : ℚ) ^ (deg j) * L ^ (deg j)) + (m : ℚ) ^ (deg j) * C₂ j * L ^ (deg j) := by
          have hm_pow_nonneg : (0 : ℚ) ≤ (m : ℚ) ^ (deg j) := pow_nonneg (Nat.cast_nonneg m) _
          have hmul := mul_le_mul_of_nonneg_left hb2 hm_pow_nonneg
          rw [← abs_of_nonneg hm_pow_nonneg, ← abs_mul] at hmul
          have hrew : (m : ℚ) ^ (deg j) * ((Nat.choose (a i) (deg j) : ℚ) -
              (1 * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ)) =
              (m : ℚ) ^ (deg j) * (Nat.choose (a i) (deg j) : ℚ) -
              ((m : ℚ) * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ) := by
            rw [one_mul, mul_sub, mul_pow, mul_div_assoc']
          rw [hrew, abs_of_nonneg hm_pow_nonneg] at hmul
          have ht := abs_sub_abs_le_abs_sub
            ((m : ℚ) ^ (deg j) * (Nat.choose (a i) (deg j) : ℚ))
            (((m : ℚ) * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ))
          have hnn : 0 ≤ ((m : ℚ) * (a i : ℚ)) ^ (deg j) / ((deg j).factorial : ℚ) := by positivity
          rw [abs_of_nonneg hnn] at ht
          have hmul2 : (m : ℚ) ^ (deg j) * (C₂ j * ((a i : ℚ) + 1) ^ (deg j - 1)) ≤
              (m : ℚ) ^ (deg j) * C₂ j * L ^ (deg j) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le1 (hC₂_nonneg j)) hm_pow_nonneg
          linarith
        exact h2.trans (by
          rw [show (m : ℚ) ^ (deg j) * L ^ (deg j) + (m : ℚ) ^ (deg j) * C₂ j * L ^ (deg j) =
            ((m : ℚ) ^ (deg j) + (m : ℚ) ^ (deg j) * C₂ j) * L ^ (deg j) by ring]
          exact mul_le_mul_of_nonneg_right hCB2 (pow_nonneg hL_pos.le _))
    have hperm_bound : ∀ σ : Equiv.Perm (Fin n),
        |(∏ j : Fin n, (Nat.choose (m * a (σ j) + r + (n - 1) - (σ j).1) (deg j) : ℚ)) -
            (m : ℚ) ^ (n * r + n * (n - 1) / 2) *
              (∏ j : Fin n, (Nat.choose (a (σ j)) (deg j) : ℚ))| ≤
          (n : ℚ) * A₀ * B₀ ^ (n - 1) * L ^ (n * r + n * (n - 1) / 2 - 1) := by
      intro σ
      let u : Fin n → ℚ := fun j ↦
        (Nat.choose (m * a (σ j) + r + (n - 1) - (σ j).1) (deg j) : ℚ) / L ^ (deg j)
      let v : Fin n → ℚ := fun j ↦
        ((m : ℚ) ^ (deg j) * (Nat.choose (a (σ j)) (deg j) : ℚ)) / L ^ (deg j)
      have huv_diff : ∀ j : Fin n, |u j - v j| ≤ A₀ / L := fun j ↦ by
        have hLp : 0 < L ^ (deg j) := pow_pos hL_pos _
        rw [show u j - v j = ((Nat.choose (m * a (σ j) + r + (n - 1) - (σ j).1) (deg j) : ℚ) -
            (m : ℚ) ^ (deg j) * (Nat.choose (a (σ j)) (deg j) : ℚ)) / L ^ (deg j) by
          simp only [u, v, sub_div]]
        rw [abs_div, abs_of_pos hLp, div_le_div_iff₀ hLp hL_pos]
        exact hcol_diff (σ j) j
      have hu_bound : ∀ j : Fin n, |u j| ≤ B₀ := fun j ↦ by
        have hLp : 0 < L ^ (deg j) := pow_pos hL_pos _
        simp only [u, abs_div, abs_of_pos hLp]
        exact (div_le_iff₀ hLp).mpr (hcol_entry (σ j) j).1
      have hv_bound : ∀ j : Fin n, |v j| ≤ B₀ := fun j ↦ by
        have hLp : 0 < L ^ (deg j) := pow_pos hL_pos _
        simp only [v, abs_div, abs_of_pos hLp]
        exact (div_le_iff₀ hLp).mpr (hcol_entry (σ j) j).2
      have htel := abs_prod_sub_prod_le (div_nonneg hA₀_nonneg hL_pos.le) hB₀_nonneg
        huv_diff hu_bound hv_bound
      have hLE : ∏ j : Fin n, L ^ (deg j) = L ^ (n * r + n * (n - 1) / 2) := by
        rw [Finset.prod_pow_eq_pow_sum, hdeg_sum]
      have hmE : (m : ℚ) ^ (n * r + n * (n - 1) / 2) = ∏ j : Fin n, (m : ℚ) ^ (deg j) := by
        rw [Finset.prod_pow_eq_pow_sum, hdeg_sum]
      have hprod_u : (∏ j : Fin n, u j) * L ^ (n * r + n * (n - 1) / 2) =
          ∏ j : Fin n, (Nat.choose (m * a (σ j) + r + (n - 1) - (σ j).1) (deg j) : ℚ) := by
        rw [← hLE, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hLp : L ^ (deg j) ≠ 0 := (pow_pos hL_pos _).ne'
        simp only [u, div_mul_cancel₀ _ hLp]
      have hprod_v : (∏ j : Fin n, v j) * L ^ (n * r + n * (n - 1) / 2) =
          (m : ℚ) ^ (n * r + n * (n - 1) / 2) *
            ∏ j : Fin n, (Nat.choose (a (σ j)) (deg j) : ℚ) := by
        rw [← hLE, ← Finset.prod_mul_distrib, hmE, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hLp : L ^ (deg j) ≠ 0 := (pow_pos hL_pos _).ne'
        simp only [v, div_mul_cancel₀ _ hLp]
      have hmul_L := mul_le_mul_of_nonneg_right htel
        (pow_nonneg hL_pos.le (n * r + n * (n - 1) / 2))
      rw [← abs_of_nonneg (pow_nonneg hL_pos.le (n * r + n * (n - 1) / 2)), ← abs_mul,
        sub_mul, hprod_u, hprod_v] at hmul_L
      refine hmul_L.trans_eq ?_
      have hLpow : L ^ (n * r + n * (n - 1) / 2) / L =
          L ^ (n * r + n * (n - 1) / 2 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hE_pos, pow_succ]
        rw [mul_div_cancel_right₀ _ hL_pos.ne']
      rw [abs_of_nonneg (pow_nonneg hL_pos.le _)]
      calc (n : ℚ) * (A₀ / L) * B₀ ^ (n - 1) * L ^ (n * r + n * (n - 1) / 2)
          = (n : ℚ) * A₀ * B₀ ^ (n - 1) * (L ^ (n * r + n * (n - 1) / 2) / L) := by ring
        _ = (n : ℚ) * A₀ * B₀ ^ (n - 1) * L ^ (n * r + n * (n - 1) / 2 - 1) := by rw [hLpow]
    rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ σ : Equiv.Perm (Fin n),
            (((Equiv.Perm.sign σ : ℤ) : ℚ) *
                ∏ j : Fin n, (Nat.choose (m * a (σ j) + r + (n - 1) - (σ j).1) (deg j) : ℚ) -
              (m : ℚ) ^ (n * r + n * (n - 1) / 2) *
                (((Equiv.Perm.sign σ : ℤ) : ℚ) *
                  ∏ j : Fin n, (Nat.choose (a (σ j)) (deg j) : ℚ)))|
        ≤ ∑ σ : Equiv.Perm (Fin n),
            |((Equiv.Perm.sign σ : ℤ) : ℚ) *
                ∏ j : Fin n, (Nat.choose (m * a (σ j) + r + (n - 1) - (σ j).1) (deg j) : ℚ) -
              (m : ℚ) ^ (n * r + n * (n - 1) / 2) *
                (((Equiv.Perm.sign σ : ℤ) : ℚ) *
                  ∏ j : Fin n, (Nat.choose (a (σ j)) (deg j) : ℚ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n),
            (n : ℚ) * A₀ * B₀ ^ (n - 1) * L ^ (n * r + n * (n - 1) / 2 - 1) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have hfac : ((Equiv.Perm.sign σ : ℤ) : ℚ) *
                ∏ j : Fin n, (Nat.choose (m * a (σ j) + r + (n - 1) - (σ j).1) (deg j) : ℚ) -
              (m : ℚ) ^ (n * r + n * (n - 1) / 2) *
                (((Equiv.Perm.sign σ : ℤ) : ℚ) *
                  ∏ j : Fin n, (Nat.choose (a (σ j)) (deg j) : ℚ)) =
              ((Equiv.Perm.sign σ : ℤ) : ℚ) *
                ((∏ j : Fin n, (Nat.choose (m * a (σ j) + r + (n - 1) - (σ j).1) (deg j) : ℚ)) -
                  (m : ℚ) ^ (n * r + n * (n - 1) / 2) *
                    (∏ j : Fin n, (Nat.choose (a (σ j)) (deg j) : ℚ))) := by ring
          rw [hfac, abs_mul]
          have hsgn : |((Equiv.Perm.sign σ : ℤ) : ℚ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsgn, one_mul]
          exact hperm_bound σ
      _ = ((n.factorial : ℚ) * (n : ℚ) * A₀ * B₀ ^ (n - 1)) *
            ((k : ℚ) + 1) ^ (n * r + n * (n - 1) / 2 - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          ring

end LeadingAsymptotic

end PaperLib.Combinatorics
