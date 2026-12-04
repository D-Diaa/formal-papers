module

public import PaperLib.NumberTheory.Automorphic.RankinCohen.IteratedDeriv
public import PaperLib.NumberTheory.ModularForms.BolIdentity
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.RingTheory.Binomial

import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.RamanujanFormula

/-!
# Rankin–Cohen Differential Brackets and Slash Equivariance

On the upper half-plane $\mathbb{H} = \{\tau \in \mathbb{C} : \mathrm{Im}\,\tau > 0\}$, the
general integer-weight Rankin–Cohen differential brackets (`rankinCohenBracket`) combine iterated
normalized derivatives $D^r F$ and $D^{n - r} G$ with alternating generalized binomial
coefficients—equivalently rising-Pochhammer Rankin–Cohen coefficients (`rankinCohenCoeff`) scaled
from the integral coefficients `intRankinCohenCoeff`—so that all quasi-modular connection terms
cancel. This module develops their coefficient identities and Chu–Vandermonde orthogonality against
`Derivative.slashDerivCoeff`, holomorphicity, bilinearity, low-degree evaluations (including the
Ramanujan–Serre comparison), graded skew-symmetry, odd self-vanishing, Zagier's degree-one graded
Jacobi identity, Cohen's all-order $\mathrm{GL}_2^+(\mathbb{R})$ slash equivariance theorem
(`rankinCohenBracket_slash`) together with its determinant-$1$, $\mathrm{SL}_2(\mathbb{Z})$, and
invariant specializations, and the level-one Eisenstein evaluation
`rankinCohenBracket_E₄_E₆`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.NumberTheory.Automorphic.RankinCohen.intRankinCohenCoeff`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenCoeff`: integral factorial-scaled and
  classical rising-Pochhammer Rankin–Cohen coefficients $\widetilde{C}_{k_1, k_2, n, r} \in
  \mathbb{Z}$ and $C_{k_1, k_2, n, r} \in \mathbb{C}$.
- `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket`: the $n$-th Rankin–Cohen
  differential bracket $[F, G]_n^{(k_1, k_2)} : \mathbb{H} \to \mathbb{C}$.

## Main results

- `PaperLib.NumberTheory.Automorphic.RankinCohen.intRankinCohenCoeff_swap`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenCoeff_swap`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenCoeff_natCast_of_pos`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenCoeff_eq_ringChoose`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.sum_rankinCohenCoeff_mul_slashDerivCoeff`:
  coefficient symmetries, binomial equivalence, and Chu–Vandermonde orthogonality against
  `Derivative.slashDerivCoeff`.
- `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket_mdifferentiable`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket_zero`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket_one`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket_one_eq_serreDerivative`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket_comm`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket_self_of_odd`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket_jacobi_one`: holomorphy,
  bilinearity, low-degree evaluations, graded skew-symmetry, and Zagier's Jacobi identity.
- `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket_slash`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket_slash_of_det_eq_one`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket_SL_slash`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket_slash_invariant`: Cohen's
  $\mathrm{GL}_2^+(\mathbb{R})$ and $\mathrm{SL}_2(\mathbb{Z})$ slash equivariance and invariance
  transfer.
- `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket_E₄_E₆`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket_E₄_E₆_ne_zero`,
  `PaperLib.NumberTheory.Automorphic.RankinCohen.rankinCohenBracket_E₄_E₄`: level-one Eisenstein
  and discriminant evaluations.

## References

- R. A. Rankin, *The construction of automorphic forms from the derivatives of given forms* (1957),
  Michigan Math. J. 4, 181–186, doi:10.1307/mmj/1028989013.
- H. Cohen, *Sums involving the values at negative integers of L-functions of quadratic
  characters* (1975), Math. Ann. 217, 271–285, doi:10.1007/bf01436180.
- D. Zagier, *Modular forms and differential operators* (1994), Proc. Indian Acad. Sci. Math. Sci.
  104, 57–75, doi:10.1007/bf02830874.
- J. H. Bruinier, G. van der Geer, G. Harder, D. Zagier, *The 1-2-3 of Modular Forms* (2008),
  Springer, doi:10.1007/978-3-540-74119-0, ISBN 978-3-540-74117-6.
- H. Cohen, F. Strömberg, *Modular Forms: A Classical Approach* (2017), AMS Graduate Studies in
  Mathematics 179, doi:10.1090/gsm/179, ISBN 978-1-4704-4081-7.

## Tags

modular form, rankin-cohen bracket, differential operator, slash equivariance, jacobi identity
-/

public noncomputable section

open UpperHalfPlane hiding I
open Real Complex Polynomial OnePoint Derivative ModularForm
open scoped Manifold MatrixGroups ModularForm Topology

namespace PaperLib.NumberTheory.Automorphic.RankinCohen

/-! ### 1. Rankin–Cohen Coefficients and Chu–Vandermonde Orthogonality -/

private lemma ascPochhammer_eval_add (z : ℂ) (p q : ℕ) :
    (ascPochhammer ℂ p).eval z * (ascPochhammer ℂ q).eval (z + p) =
      (ascPochhammer ℂ (p + q)).eval z := by
  have h := congrArg (Polynomial.eval z) (ascPochhammer_mul ℂ p q)
  rw [eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at h; exact h

private lemma ring_choose_eq_ascPochhammer (z : ℂ) (m : ℕ) :
    Ring.choose z m = (m.factorial : ℂ)⁻¹ * (ascPochhammer ℂ m).eval (z - m + 1) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_smeval_eq_ascPochhammer,
    ascPochhammer_smeval_eq_eval]

private lemma ascPochhammer_int_eval_cast (m : ℕ) (x : ℤ) :
    (((ascPochhammer ℤ m).eval x : ℤ) : ℂ) = (ascPochhammer ℂ m).eval (x : ℂ) := by
  rw [ascPochhammer_eval₂ (Int.castRingHom ℂ), eval₂_at_intCast, eq_intCast, Int.cast_id]

private lemma ascPochhammer_int_eval_add (a b : ℕ) (x : ℤ) :
    (ascPochhammer ℤ a).eval x * (ascPochhammer ℤ b).eval (x + a) =
      (ascPochhammer ℤ (a + b)).eval x := by
  simpa [Polynomial.eval_mul, Polynomial.eval_comp] using
    congrArg (Polynomial.eval x) (ascPochhammer_mul ℤ a b)

private lemma ascPochhammer_complex_eval_natCast_eq {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    (ascPochhammer ℂ m).eval (a : ℂ) = (m.factorial : ℂ) * ((a + m - 1).choose m : ℂ) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [show b + 1 + m - 1 = b + m by omega]
  have h1 := factorial_mul_ascPochhammer ℂ b m
  have h2 : ((b + m).choose m : ℂ) * (m.factorial : ℂ) * (b.factorial : ℂ) =
      ((b + m).factorial : ℂ) := by
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m b)
    rw [Nat.add_sub_cancel] at hc
    exact_mod_cast hc
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr b.factorial_ne_zero : (b.factorial : ℂ) ≠ 0)
  push_cast at h1 ⊢
  linear_combination h1 - h2

/-- The integral factorial-scaled Rankin–Cohen coefficient
$\widetilde{C}_{k_1, k_2, n, r} = (-1)^r \binom{n}{r} (k_1 + r)_{n - r} (k_2 + n - r)_r \in
\mathbb{Z}$ for $0 \le r \le n$, extended by $0$ for $r > n$. -/
def intRankinCohenCoeff (k₁ k₂ : ℤ) (n r : ℕ) : ℤ :=
  if r ≤ n then
    (-1) ^ r * (n.choose r : ℤ) * (ascPochhammer ℤ (n - r)).eval (k₁ + r) *
      (ascPochhammer ℤ r).eval (k₂ + (n - r : ℕ))
  else 0

/-- Defining formula for `intRankinCohenCoeff`. -/
theorem intRankinCohenCoeff_def (k₁ k₂ : ℤ) (n r : ℕ) :
    intRankinCohenCoeff k₁ k₂ n r =
      if r ≤ n then
        (-1) ^ r * (n.choose r : ℤ) * (ascPochhammer ℤ (n - r)).eval (k₁ + r) *
          (ascPochhammer ℤ r).eval (k₂ + (n - r : ℕ))
      else 0 := by rfl

/-- Vanishing of `intRankinCohenCoeff k₁ k₂ n r` above `n` (`n < r`). -/
@[simp, grind =]
theorem intRankinCohenCoeff_of_gt {k₁ k₂ : ℤ} {n r : ℕ} (h : n < r) :
    intRankinCohenCoeff k₁ k₂ n r = 0 := by
  simp [intRankinCohenCoeff, Nat.not_le.mpr h]

/-- Rising-Pochhammer formula for `intRankinCohenCoeff k₁ k₂ n r` when `r ≤ n`. -/
theorem intRankinCohenCoeff_of_le {k₁ k₂ : ℤ} {n r : ℕ} (h : r ≤ n) :
    intRankinCohenCoeff k₁ k₂ n r =
      (-1) ^ r * (n.choose r : ℤ) * (ascPochhammer ℤ (n - r)).eval (k₁ + r) *
        (ascPochhammer ℤ r).eval (k₂ + (n - r : ℕ)) := by
  simp [intRankinCohenCoeff, h]

/-- Reflection symmetry of the integral Rankin–Cohen coefficients: for $r \le n$,
$\widetilde{C}_{k_2, k_1, n, n - r} = (-1)^n \widetilde{C}_{k_1, k_2, n, r}$. -/
theorem intRankinCohenCoeff_swap {k₁ k₂ : ℤ} {n r : ℕ} (hr : r ≤ n) :
    intRankinCohenCoeff k₂ k₁ n (n - r) = (-1) ^ n * intRankinCohenCoeff k₁ k₂ n r := by
  rw [intRankinCohenCoeff_of_le (Nat.sub_le n r), intRankinCohenCoeff_of_le hr,
    Nat.sub_sub_self hr, Nat.choose_symm hr]
  have hsign : (-1 : ℤ) ^ (n - r) = (-1 : ℤ) ^ n * (-1 : ℤ) ^ r := by
    have hn : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n - r) * (-1 : ℤ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hr]
    have hrr : (-1 : ℤ) ^ r * (-1 : ℤ) ^ r = 1 := by rw [← mul_pow]; norm_num
    rw [hn, mul_assoc, hrr, mul_one]
  rw [hsign]
  ring

/-- The classical Rankin–Cohen coefficient
$C_{k_1, k_2, n, r} = (n!)^{-1} \widetilde{C}_{k_1, k_2, n, r} \in \mathbb{C}$. -/
def rankinCohenCoeff (k₁ k₂ : ℤ) (n r : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * (intRankinCohenCoeff k₁ k₂ n r : ℂ)

/-- Defining formula for `rankinCohenCoeff` in terms of `intRankinCohenCoeff`. -/
theorem rankinCohenCoeff_def (k₁ k₂ : ℤ) (n r : ℕ) :
    rankinCohenCoeff k₁ k₂ n r =
      (n.factorial : ℂ)⁻¹ * (intRankinCohenCoeff k₁ k₂ n r : ℂ) := by rfl

/-- Vanishing of `rankinCohenCoeff k₁ k₂ n r` above `n` (`n < r`). -/
@[simp, grind =]
theorem rankinCohenCoeff_of_gt {k₁ k₂ : ℤ} {n r : ℕ} (h : n < r) :
    rankinCohenCoeff k₁ k₂ n r = 0 := by
  simp [rankinCohenCoeff, intRankinCohenCoeff_of_gt h]

/-- Explicit factorial-denominator rising-Pochhammer formula
$C_{k_1, k_2, n, r} = \frac{(-1)^r}{r!\,(n - r)!} (k_1 + r)_{n - r} (k_2 + n - r)_r$ for
$r \le n$. -/
theorem rankinCohenCoeff_of_le {k₁ k₂ : ℤ} {n r : ℕ} (h : r ≤ n) :
    rankinCohenCoeff k₁ k₂ n r =
      (-1) ^ r / ((r.factorial : ℂ) * ((n - r).factorial : ℂ)) *
        (ascPochhammer ℂ (n - r)).eval ((k₁ : ℂ) + r) *
        (ascPochhammer ℂ r).eval ((k₂ : ℂ) + (n - r : ℕ)) := by
  rw [rankinCohenCoeff, intRankinCohenCoeff_of_le h]
  have hp1 : (((ascPochhammer ℤ (n - r)).eval (k₁ + r) : ℤ) : ℂ) =
      (ascPochhammer ℂ (n - r)).eval ((k₁ : ℂ) + r) := by
    simpa using ascPochhammer_int_eval_cast (n - r) (k₁ + r)
  have hp2 : (((ascPochhammer ℤ r).eval (k₂ + (n - r : ℕ)) : ℤ) : ℂ) =
      (ascPochhammer ℂ r).eval ((k₂ : ℂ) + (n - r : ℕ)) := by
    simpa using ascPochhammer_int_eval_cast r (k₂ + (n - r : ℕ))
  have hfac : (n.choose r : ℂ) * (r.factorial : ℂ) * ((n - r).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hnr0 : ((n - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - r).factorial_ne_zero
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, hp1, hp2]
  field_simp [hr0, hnr0, hn0]
  rw [← hfac]
  ring

/-- Reflection symmetry of the classical Rankin–Cohen coefficients: for $r \le n$,
$C_{k_2, k_1, n, n - r} = (-1)^n C_{k_1, k_2, n, r}$. -/
theorem rankinCohenCoeff_swap {k₁ k₂ : ℤ} {n r : ℕ} (hr : r ≤ n) :
    rankinCohenCoeff k₂ k₁ n (n - r) = (-1) ^ n * rankinCohenCoeff k₁ k₂ n r := by
  rw [rankinCohenCoeff_def, rankinCohenCoeff_def, intRankinCohenCoeff_swap hr]
  push_cast
  ring

/-- Positive-weight binomial formula: for positive natural weights $a_1, a_2 \ge 1$ and $r \le n$,
$C_{a_1, a_2, n, r} = (-1)^r \binom{a_1 + n - 1}{n - r} \binom{a_2 + n - 1}{r}$. -/
theorem rankinCohenCoeff_natCast_of_pos {a₁ a₂ n r : ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hr : r ≤ n) :
    rankinCohenCoeff a₁ a₂ n r =
      (-1) ^ r * ((a₁ + n - 1).choose (n - r) : ℂ) * ((a₂ + n - 1).choose r : ℂ) := by
  rw [rankinCohenCoeff_of_le hr]
  have hp1 : (ascPochhammer ℂ (n - r)).eval (((a₁ : ℤ) : ℂ) + r) =
      ((n - r).factorial : ℂ) * ((a₁ + n - 1).choose (n - r) : ℂ) := by
    rw [Int.cast_natCast, ← Nat.cast_add,
      ascPochhammer_complex_eval_natCast_eq (Nat.le_add_right_of_le ha₁) (n - r),
      show a₁ + r + (n - r) - 1 = a₁ + n - 1 by omega]
  have hp2 : (ascPochhammer ℂ r).eval (((a₂ : ℤ) : ℂ) + (n - r : ℕ)) =
      (r.factorial : ℂ) * ((a₂ + n - 1).choose r : ℂ) := by
    rw [Int.cast_natCast, ← Nat.cast_add,
      ascPochhammer_complex_eval_natCast_eq (Nat.le_add_right_of_le ha₂) r,
      show a₂ + (n - r) + r - 1 = a₂ + n - 1 by omega]
  have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hnr0 : ((n - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - r).factorial_ne_zero
  rw [hp1, hp2]
  field_simp [hr0, hnr0]

/-- Bridge identity equating the rising-Pochhammer Rankin–Cohen coefficient `rankinCohenCoeff`
with the generalized binomial product `Ring.choose` for all integer weights
$k_1, k_2 \in \mathbb{Z}$ and $r \le n$. -/
theorem rankinCohenCoeff_eq_ringChoose {k₁ k₂ : ℤ} {n r : ℕ} (h : r ≤ n) :
    rankinCohenCoeff k₁ k₂ n r =
      (-1 : ℂ) ^ r * Ring.choose ((k₁ : ℂ) + n - 1) (n - r) *
        Ring.choose ((k₂ : ℂ) + n - 1) r := by
  rw [rankinCohenCoeff_of_le h,
    ring_choose_eq_ascPochhammer ((k₁ : ℂ) + n - 1) (n - r),
    ring_choose_eq_ascPochhammer ((k₂ : ℂ) + n - 1) r,
    show (k₁ : ℂ) + (n : ℂ) - 1 - ((n - r : ℕ) : ℂ) + 1 = (k₁ : ℂ) + (r : ℂ) by
      rw [Nat.cast_sub h]; ring,
    show (k₂ : ℂ) + (n : ℂ) - 1 - (r : ℂ) + 1 = (k₂ : ℂ) + ((n - r : ℕ) : ℂ) by
      rw [Nat.cast_sub h]; ring]
  have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hnr0 : ((n - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - r).factorial_ne_zero
  field_simp [hr0, hnr0]

/-- Integral Chu–Vandermonde orthogonality of `intRankinCohenCoeff` against products of
slash-derivative coefficients `slashDerivCoeff` for $p + q \le n$. -/
theorem sum_intRankinCohenCoeff_mul_slashDerivCoeff {k₁ k₂ : ℤ} {p q n : ℕ} (hpq : p + q ≤ n) :
    ∑ r ∈ Finset.Icc p (n - q),
      intRankinCohenCoeff k₁ k₂ n r * slashDerivCoeff k₁ r p * slashDerivCoeff k₂ (n - r) q =
      if p + q = n then intRankinCohenCoeff k₁ k₂ n p else 0 := by
  split_ifs with heq
  · rw [show n - q = p by omega, Finset.Icc_self, Finset.sum_singleton,
      show n - p = q by omega, slashDerivCoeff_self, slashDerivCoeff_self, mul_one, mul_one]
  · have hlt : p + q < n := lt_of_le_of_ne hpq heq
    set m := n - p - q
    have hm : 1 ≤ m := by omega
    have hbij : ∑ r ∈ Finset.Icc p (n - q),
          intRankinCohenCoeff k₁ k₂ n r * slashDerivCoeff k₁ r p *
            slashDerivCoeff k₂ (n - r) q =
        ∑ s ∈ Finset.range (m + 1),
          intRankinCohenCoeff k₁ k₂ n (p + s) * slashDerivCoeff k₁ (p + s) p *
            slashDerivCoeff k₂ (n - (p + s)) q := by
      symm
      refine Finset.sum_bij (fun s _ ↦ p + s) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range_succ_iff] at hs; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc] at hr
        exact ⟨r - p, Finset.mem_range_succ_iff.mpr (by omega), by omega⟩
    rw [hbij]
    set pref : ℤ := (-1) ^ (p + m) * (n.choose p : ℤ) * ((q + m).choose q : ℤ) *
      (ascPochhammer ℤ (q + m)).eval (k₁ + p) * (ascPochhammer ℤ (p + m)).eval (k₂ + q)
    have hterm : ∀ s ∈ Finset.range (m + 1),
        intRankinCohenCoeff k₁ k₂ n (p + s) * slashDerivCoeff k₁ (p + s) p *
          slashDerivCoeff k₂ (n - (p + s)) q = pref * ((-1 : ℤ) ^ s * (m.choose s : ℤ)) := by
      intro s hs
      have hsm : s ≤ m := Finset.mem_range_succ_iff.mp hs
      have hps_le : p + s ≤ n := by omega
      rw [intRankinCohenCoeff_of_le hps_le, slashDerivCoeff_of_le (Nat.le_add_right p s),
        slashDerivCoeff_of_le (by omega : q ≤ n - (p + s))]
      have hsub1 : p + s - p = s := Nat.add_sub_cancel_left p s
      have hsub2 : n - (p + s) = q + (m - s) := by omega
      have hsub3 : q + (m - s) - q = m - s := Nat.add_sub_cancel_left q (m - s)
      rw [hsub1, hsub2, hsub3]
      have hchoose_z : (n.choose (p + s) : ℤ) * ((p + s).choose p : ℤ) *
          ((q + (m - s)).choose q : ℤ) =
          (n.choose p : ℤ) * ((q + m).choose q : ℤ) * (m.choose s : ℤ) := by
        have hc1 : n.choose (p + s) * (p + s).choose p = n.choose p * (q + m).choose s := by
          rw [Nat.choose_mul (n := n) (Nat.le_add_right p s), show n - p = q + m by omega, hsub1]
        have hc2 : (q + m).choose s * (q + (m - s)).choose q = (q + m).choose q * m.choose s := by
          rw [← Nat.choose_symm (by omega : s ≤ q + m), show q + m - s = q + (m - s) by omega,
            Nat.choose_mul (n := q + m) (Nat.le_add_right q (m - s)), Nat.add_sub_cancel_left,
            hsub3, Nat.choose_symm hsm]
        exact_mod_cast (by rw [hc1, mul_assoc, hc2, ← mul_assoc])
      have hp1 : (ascPochhammer ℤ s).eval (k₁ + p) *
          (ascPochhammer ℤ (q + (m - s))).eval (k₁ + (p + s : ℕ)) =
          (ascPochhammer ℤ (q + m)).eval (k₁ + p) := by
        rw [show (k₁ + (p + s : ℕ) : ℤ) = k₁ + p + s by push_cast; ring,
          ascPochhammer_int_eval_add, show s + (q + (m - s)) = q + m by omega]
      have hp2 : (ascPochhammer ℤ (m - s)).eval (k₂ + q) *
          (ascPochhammer ℤ (p + s)).eval (k₂ + (q + (m - s) : ℕ)) =
          (ascPochhammer ℤ (p + m)).eval (k₂ + q) := by
        rw [show (k₂ + (q + (m - s) : ℕ) : ℤ) = k₂ + q + (m - s : ℕ) by push_cast; ring,
          ascPochhammer_int_eval_add, show m - s + (p + s) = p + m by omega]
      have hsign : (-1 : ℤ) ^ (p + s) * (-1 : ℤ) ^ s * (-1 : ℤ) ^ (m - s) =
          (-1 : ℤ) ^ (p + m) * (-1 : ℤ) ^ s := by
        rw [← pow_add, ← pow_add, ← pow_add, show p + s + s + (m - s) = p + m + s by omega]
      dsimp only [pref]
      linear_combination
        ((-1 : ℤ) ^ (p + m) * (-1 : ℤ) ^ s * (ascPochhammer ℤ (q + m)).eval (k₁ + p) *
            (ascPochhammer ℤ (p + m)).eval (k₂ + q)) * hchoose_z +
        ((-1 : ℤ) ^ (p + m) * (-1 : ℤ) ^ s * (n.choose (p + s) : ℤ) * ((p + s).choose p : ℤ) *
            ((q + (m - s)).choose q : ℤ) * (ascPochhammer ℤ (p + m)).eval (k₂ + q)) * hp1 +
        ((-1 : ℤ) ^ (p + m) * (-1 : ℤ) ^ s * (n.choose (p + s) : ℤ) * ((p + s).choose p : ℤ) *
            ((q + (m - s)).choose q : ℤ) * (ascPochhammer ℤ s).eval (k₁ + p) *
            (ascPochhammer ℤ (q + (m - s))).eval (k₁ + (p + s : ℕ))) * hp2 +
        ((n.choose (p + s) : ℤ) * ((p + s).choose p : ℤ) * ((q + (m - s)).choose q : ℤ) *
            (ascPochhammer ℤ s).eval (k₁ + p) *
            (ascPochhammer ℤ (q + (m - s))).eval (k₁ + (p + s : ℕ)) *
            (ascPochhammer ℤ (m - s)).eval (k₂ + q) *
            (ascPochhammer ℤ (p + s)).eval (k₂ + (q + (m - s) : ℕ))) * hsign
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have halt : ∑ s ∈ Finset.range (m + 1), (-1 : ℤ) ^ s * (m.choose s : ℤ) = 0 := by
      have h0 : ((-1 : ℤ) + 1) ^ m = 0 := by simp [zero_pow (by omega : m ≠ 0)]
      rw [add_pow] at h0
      simpa using h0
    rw [halt, mul_zero]

/-- **Rankin–Cohen defect cancellation**: for $k_1, k_2 \in \mathbb{Z}$ and $p + q \le n$,
$\sum_{r = p}^{n - q} C_{k_1, k_2, n, r} B_{k_1, r, p} B_{k_2, n - r, q}$ equals
$C_{k_1, k_2, n, p}$ if $p + q = n$ and $0$ if $p + q < n$. -/
theorem sum_rankinCohenCoeff_mul_slashDerivCoeff {k₁ k₂ : ℤ} {p q n : ℕ} (hpq : p + q ≤ n) :
    ∑ r ∈ Finset.Icc p (n - q),
      rankinCohenCoeff k₁ k₂ n r * (slashDerivCoeff k₁ r p : ℂ) *
        (slashDerivCoeff k₂ (n - r) q : ℂ) =
      if p + q = n then rankinCohenCoeff k₁ k₂ n p else 0 := by
  have heq : ∑ r ∈ Finset.Icc p (n - q),
        rankinCohenCoeff k₁ k₂ n r * (slashDerivCoeff k₁ r p : ℂ) *
          (slashDerivCoeff k₂ (n - r) q : ℂ) =
      (n.factorial : ℂ)⁻¹ *
        ((∑ r ∈ Finset.Icc p (n - q),
          intRankinCohenCoeff k₁ k₂ n r * slashDerivCoeff k₁ r p *
            slashDerivCoeff k₂ (n - r) q : ℤ) : ℂ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [rankinCohenCoeff_def, Int.cast_mul, Int.cast_mul]
    ring
  rw [heq, sum_intRankinCohenCoeff_mul_slashDerivCoeff hpq]
  split_ifs <;> simp [rankinCohenCoeff_def]

/-- Diagonal case ($p + q = n$) of `sum_rankinCohenCoeff_mul_slashDerivCoeff`. -/
theorem sum_rankinCohenCoeff_mul_slashDerivCoeff_eq (k₁ k₂ : ℤ) {p q n : ℕ} (hpq : p + q = n) :
    ∑ r ∈ Finset.Icc p (n - q),
      rankinCohenCoeff k₁ k₂ n r * (slashDerivCoeff k₁ r p : ℂ) *
        (slashDerivCoeff k₂ (n - r) q : ℂ) =
      rankinCohenCoeff k₁ k₂ n p := by
  rw [sum_rankinCohenCoeff_mul_slashDerivCoeff hpq.le, ite_eq_left_iff.mpr (fun h ↦ absurd hpq h)]

/-- Off-diagonal vanishing ($p + q < n$) of `sum_rankinCohenCoeff_mul_slashDerivCoeff`. -/
theorem sum_rankinCohenCoeff_mul_slashDerivCoeff_of_lt (k₁ k₂ : ℤ) {p q n : ℕ} (hpq : p + q < n) :
    ∑ r ∈ Finset.Icc p (n - q),
      rankinCohenCoeff k₁ k₂ n r * (slashDerivCoeff k₁ r p : ℂ) *
        (slashDerivCoeff k₂ (n - r) q : ℂ) = 0 := by
  rw [sum_rankinCohenCoeff_mul_slashDerivCoeff hpq.le,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hpq.ne)]

/-! ### 2. Rankin–Cohen Differential Brackets and Algebraic Identities -/

/-- The $n$-th Rankin–Cohen differential bracket $[F, G]_n^{(k_1, k_2)} : \mathbb{H} \to \mathbb{C}$
of integer weights $(k_1, k_2)$, given by the alternating generalized-binomial sum of
$(D^r F)(D^{n - r} G)$ over $0 \le r \le n$. -/
def rankinCohenBracket (k₁ k₂ : ℤ) (n : ℕ) (F G : ℍ → ℂ) : ℍ → ℂ :=
  ∑ r ∈ Finset.range (n + 1),
    ((-1 : ℂ) ^ r * Ring.choose ((k₁ : ℂ) + n - 1) (n - r) *
      Ring.choose ((k₂ : ℂ) + n - 1) r) •
      (iteratedNormalizedDeriv r F * iteratedNormalizedDeriv (n - r) G)

/-- Function-level formula for `rankinCohenBracket`. -/
theorem rankinCohenBracket_def (k₁ k₂ : ℤ) (n : ℕ) (F G : ℍ → ℂ) :
    rankinCohenBracket k₁ k₂ n F G =
      ∑ r ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ r * Ring.choose ((k₁ : ℂ) + n - 1) (n - r) *
          Ring.choose ((k₂ : ℂ) + n - 1) r) •
          (iteratedNormalizedDeriv r F * iteratedNormalizedDeriv (n - r) G) := by rfl

/-- Pointwise evaluation formula for `rankinCohenBracket`. -/
@[simp, grind =]
theorem rankinCohenBracket_apply (k₁ k₂ : ℤ) (n : ℕ) (F G : ℍ → ℂ) (τ : ℍ) :
    rankinCohenBracket k₁ k₂ n F G τ =
      ∑ r ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ r * Ring.choose ((k₁ : ℂ) + n - 1) (n - r) *
          Ring.choose ((k₂ : ℂ) + n - 1) r *
          (iteratedNormalizedDeriv r F τ * iteratedNormalizedDeriv (n - r) G τ) := by
  simp [rankinCohenBracket_def, mul_assoc]

/-- Pointwise equivalence between `rankinCohenBracket` and the `rankinCohenCoeff`-weighted sum
of iterated normalized derivatives $D^r F \cdot D^{n - r} G$. -/
theorem rankinCohenBracket_eq_sum_rankinCohenCoeff (k₁ k₂ : ℤ) (n : ℕ) (F G : ℍ → ℂ) (τ : ℍ) :
    rankinCohenBracket k₁ k₂ n F G τ =
      ∑ r ∈ Finset.range (n + 1), rankinCohenCoeff k₁ k₂ n r * D^[r] F τ * D^[n - r] G τ := by
  rw [rankinCohenBracket_apply]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [rankinCohenCoeff_eq_ringChoose hrn, ← iteratedNormalizedDeriv_def r F,
    ← iteratedNormalizedDeriv_def (n - r) G]
  ring

/-- The Rankin–Cohen bracket of two holomorphic functions on $\mathbb{H}$ is holomorphic on
$\mathbb{H}$. -/
theorem rankinCohenBracket_mdifferentiable {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (k₁ k₂ : ℤ) (n : ℕ) :
    MDiff (rankinCohenBracket k₁ k₂ n F G) :=
  MDifferentiable.sum fun r _ ↦
    ((iteratedNormalizedDeriv_mdifferentiable hF r).mul
      (iteratedNormalizedDeriv_mdifferentiable hG (n - r))).const_smul _

/-- Left annihilation `[0, G]_n = 0` of `rankinCohenBracket`. -/
@[simp, grind =]
theorem rankinCohenBracket_zero_left (k₁ k₂ : ℤ) (n : ℕ) (G : ℍ → ℂ) :
    rankinCohenBracket k₁ k₂ n 0 G = 0 := by ext τ; simp [rankinCohenBracket_apply]

/-- Right annihilation `[F, 0]_n = 0` of `rankinCohenBracket`. -/
@[simp, grind =]
theorem rankinCohenBracket_zero_right (k₁ k₂ : ℤ) (n : ℕ) (F : ℍ → ℂ) :
    rankinCohenBracket k₁ k₂ n F 0 = 0 := by ext τ; simp [rankinCohenBracket_apply]

/-- Left additivity of `rankinCohenBracket` on holomorphic functions. -/
theorem rankinCohenBracket_add_left {F₁ F₂ : ℍ → ℂ} (hF₁ : MDiff F₁) (hF₂ : MDiff F₂)
    (G : ℍ → ℂ) (k₁ k₂ : ℤ) (n : ℕ) :
    rankinCohenBracket k₁ k₂ n (F₁ + F₂) G =
      rankinCohenBracket k₁ k₂ n F₁ G + rankinCohenBracket k₁ k₂ n F₂ G := by
  rw [rankinCohenBracket_def, rankinCohenBracket_def, rankinCohenBracket_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [iteratedNormalizedDeriv_add hF₁ hF₂ r, add_mul, smul_add]

/-- Right additivity of `rankinCohenBracket` on holomorphic functions. -/
theorem rankinCohenBracket_add_right (F : ℍ → ℂ) {G₁ G₂ : ℍ → ℂ} (hG₁ : MDiff G₁)
    (hG₂ : MDiff G₂) (k₁ k₂ : ℤ) (n : ℕ) :
    rankinCohenBracket k₁ k₂ n F (G₁ + G₂) =
      rankinCohenBracket k₁ k₂ n F G₁ + rankinCohenBracket k₁ k₂ n F G₂ := by
  rw [rankinCohenBracket_def, rankinCohenBracket_def, rankinCohenBracket_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [iteratedNormalizedDeriv_add hG₁ hG₂ (n - r), mul_add, smul_add]

/-- Left `ℂ`-linearity of `rankinCohenBracket` on holomorphic functions. -/
theorem rankinCohenBracket_smul_left (c : ℂ) {F : ℍ → ℂ} (hF : MDiff F) (G : ℍ → ℂ)
    (k₁ k₂ : ℤ) (n : ℕ) :
    rankinCohenBracket k₁ k₂ n (c • F) G = c • rankinCohenBracket k₁ k₂ n F G := by
  rw [rankinCohenBracket_def, rankinCohenBracket_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [iteratedNormalizedDeriv_smul c hF r]
  ext τ; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring

/-- Right `ℂ`-linearity of `rankinCohenBracket` on holomorphic functions. -/
theorem rankinCohenBracket_smul_right (c : ℂ) (F : ℍ → ℂ) {G : ℍ → ℂ} (hG : MDiff G)
    (k₁ k₂ : ℤ) (n : ℕ) :
    rankinCohenBracket k₁ k₂ n F (c • G) = c • rankinCohenBracket k₁ k₂ n F G := by
  rw [rankinCohenBracket_def, rankinCohenBracket_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [iteratedNormalizedDeriv_smul c hG (n - r)]
  ext τ; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring

/-- Left negation linearity of `rankinCohenBracket` on holomorphic functions. -/
theorem rankinCohenBracket_neg_left {F : ℍ → ℂ} (hF : MDiff F) (G : ℍ → ℂ)
    (k₁ k₂ : ℤ) (n : ℕ) :
    rankinCohenBracket k₁ k₂ n (-F) G = -rankinCohenBracket k₁ k₂ n F G := by
  rw [show -F = (-1 : ℂ) • F by ext; simp, rankinCohenBracket_smul_left (-1) hF, neg_one_smul]

/-- Right negation linearity of `rankinCohenBracket` on holomorphic functions. -/
theorem rankinCohenBracket_neg_right (F : ℍ → ℂ) {G : ℍ → ℂ} (hG : MDiff G)
    (k₁ k₂ : ℤ) (n : ℕ) :
    rankinCohenBracket k₁ k₂ n F (-G) = -rankinCohenBracket k₁ k₂ n F G := by
  rw [show -G = (-1 : ℂ) • G by ext; simp, rankinCohenBracket_smul_right (-1) F hG, neg_one_smul]

/-- Left subtraction linearity of `rankinCohenBracket` on holomorphic functions. -/
theorem rankinCohenBracket_sub_left {F₁ F₂ : ℍ → ℂ} (hF₁ : MDiff F₁) (hF₂ : MDiff F₂)
    (G : ℍ → ℂ) (k₁ k₂ : ℤ) (n : ℕ) :
    rankinCohenBracket k₁ k₂ n (F₁ - F₂) G =
      rankinCohenBracket k₁ k₂ n F₁ G - rankinCohenBracket k₁ k₂ n F₂ G := by
  rw [sub_eq_add_neg, rankinCohenBracket_add_left hF₁ hF₂.neg,
    rankinCohenBracket_neg_left hF₂, sub_eq_add_neg]

/-- Right subtraction linearity of `rankinCohenBracket` on holomorphic functions. -/
theorem rankinCohenBracket_sub_right (F : ℍ → ℂ) {G₁ G₂ : ℍ → ℂ} (hG₁ : MDiff G₁)
    (hG₂ : MDiff G₂) (k₁ k₂ : ℤ) (n : ℕ) :
    rankinCohenBracket k₁ k₂ n F (G₁ - G₂) =
      rankinCohenBracket k₁ k₂ n F G₁ - rankinCohenBracket k₁ k₂ n F G₂ := by
  rw [sub_eq_add_neg, rankinCohenBracket_add_right F hG₁ hG₂.neg,
    rankinCohenBracket_neg_right F hG₂, sub_eq_add_neg]

/-- At order $n = 0$, the Rankin–Cohen bracket is pointwise multiplication:
$[F, G]_0^{(k_1, k_2)} = F \cdot G$. -/
@[simp, grind =]
theorem rankinCohenBracket_zero (k₁ k₂ : ℤ) (F G : ℍ → ℂ) :
    rankinCohenBracket k₁ k₂ 0 F G = F * G := by ext τ; simp [rankinCohenBracket_apply]

/-- At order $n = 1$, the Rankin–Cohen bracket equals $k_1 F (D G) - k_2 (D F) G$. -/
@[simp, grind =]
theorem rankinCohenBracket_one (k₁ k₂ : ℤ) (F G : ℍ → ℂ) :
    rankinCohenBracket k₁ k₂ 1 F G = (k₁ : ℂ) • (F * D G) - (k₂ : ℂ) • (D F * G) := by
  ext τ
  simp only [rankinCohenBracket_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.cast_one, add_sub_cancel_right, Nat.sub_zero, pow_zero, one_mul,
    Ring.choose_one_right, Ring.choose_zero_right, mul_one, iteratedNormalizedDeriv_zero,
    iteratedNormalizedDeriv_one, pow_one, Nat.sub_self, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
    smul_eq_mul]; ring

/-- Comparison of the first Rankin–Cohen bracket with the Ramanujan–Serre derivative
$\partial_k F = D F - \frac{k}{12} E_2 F$: the quasi-modular $E_2$ defect cancels identically,
giving $[F, G]_1^{(k_1, k_2)} = k_1 F (\partial_{k_2} G) - k_2 (\partial_{k_1} F) G$. -/
theorem rankinCohenBracket_one_eq_serreDerivative (k₁ k₂ : ℤ) (F G : ℍ → ℂ) :
    rankinCohenBracket k₁ k₂ 1 F G =
      (k₁ : ℂ) • (F * serreDerivative k₂ G) - (k₂ : ℂ) • (serreDerivative k₁ F * G) := by
  rw [rankinCohenBracket_one]; ext τ
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, serreDerivative_apply]; ring

/-- Graded skew-symmetry of the Rankin–Cohen brackets:
$[G, F]_n^{(k_2, k_1)} = (-1)^n [F, G]_n^{(k_1, k_2)}$. -/
theorem rankinCohenBracket_comm (k₁ k₂ : ℤ) (n : ℕ) (F G : ℍ → ℂ) :
    rankinCohenBracket k₂ k₁ n G F = (-1 : ℂ) ^ n • rankinCohenBracket k₁ k₂ n F G := by
  ext τ
  simp only [rankinCohenBracket_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_flip]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsign : (-1 : ℂ) ^ (n - r) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ r := by
    conv_rhs => rw [← Nat.sub_add_cancel hrn, pow_add]
    rw [mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  rw [Nat.sub_sub_self hrn, hsign]; ring

/-- Vanishing of odd-degree equal-weight self-brackets $[F, F]_n^{(k, k)} = 0$ for any odd
order `n`. -/
theorem rankinCohenBracket_self_of_odd (k : ℤ) {n : ℕ} (hn : Odd n) (F : ℍ → ℂ) :
    rankinCohenBracket k k n F F = 0 := by
  have h := rankinCohenBracket_comm k k n F F
  rw [hn.neg_one_pow, neg_one_smul] at h
  ext τ
  have hτ := congrFun h τ
  simp only [Pi.neg_apply, Pi.zero_apply] at hτ ⊢
  exact (mul_eq_zero.mp (by linear_combination hτ : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero

/-- Vanishing of odd-degree self-brackets $[F, F]_{2m + 1}^{(k, k)} = 0$. -/
@[simp]
theorem rankinCohenBracket_self_odd (k : ℤ) (m : ℕ) (F : ℍ → ℂ) :
    rankinCohenBracket k k (2 * m + 1) F F = 0 :=
  rankinCohenBracket_self_of_odd k ⟨m, rfl⟩ F

/-- Degree-one self-bracket vanishing `[F, F]_1^{(k, k)} = 0`. -/
theorem rankinCohenBracket_self_one (k : ℤ) (F : ℍ → ℂ) :
    rankinCohenBracket k k 1 F F = 0 := rankinCohenBracket_self_odd k 0 F

private lemma normalizedDerivOfComplex_rankinCohenBracket_one {F G : ℍ → ℂ}
    (hF : MDiff F) (hG : MDiff G) (k₁ k₂ : ℤ) :
    D (rankinCohenBracket k₁ k₂ 1 F G) =
      (k₁ : ℂ) • (D F * D G + F * D (D G)) - (k₂ : ℂ) • (D (D F) * G + D F * D G) := by
  have hDF := normalizedDerivOfComplex_mdifferentiable hF
  have hDG := normalizedDerivOfComplex_mdifferentiable hG
  rw [rankinCohenBracket_one,
    normalizedDerivOfComplex_sub _ _ ((hF.mul hDG).const_smul _) ((hDF.mul hG).const_smul _),
    normalizedDerivOfComplex_smul _ _ (hF.mul hDG),
    normalizedDerivOfComplex_smul _ _ (hDF.mul hG),
    normalizedDerivOfComplex_mul _ _ hF hDG, normalizedDerivOfComplex_mul _ _ hDF hG]

/-- **Zagier's degree-one graded Jacobi identity** for holomorphic functions
$F, G, H : \mathbb{H} \to \mathbb{C}$ and integer weights $k_1, k_2, k_3 \in \mathbb{Z}$. -/
theorem rankinCohenBracket_jacobi_one {F G H : ℍ → ℂ}
    (hF : MDiff F) (hG : MDiff G) (hH : MDiff H) (k₁ k₂ k₃ : ℤ) :
    rankinCohenBracket (k₁ + k₂ + 2) k₃ 1 (rankinCohenBracket k₁ k₂ 1 F G) H +
      rankinCohenBracket (k₂ + k₃ + 2) k₁ 1 (rankinCohenBracket k₂ k₃ 1 G H) F +
      rankinCohenBracket (k₃ + k₁ + 2) k₂ 1 (rankinCohenBracket k₃ k₁ 1 H F) G = 0 := by
  rw [rankinCohenBracket_one (k₁ + k₂ + 2) k₃, rankinCohenBracket_one (k₂ + k₃ + 2) k₁,
    rankinCohenBracket_one (k₃ + k₁ + 2) k₂,
    normalizedDerivOfComplex_rankinCohenBracket_one hF hG k₁ k₂,
    normalizedDerivOfComplex_rankinCohenBracket_one hG hH k₂ k₃,
    normalizedDerivOfComplex_rankinCohenBracket_one hH hF k₃ k₁,
    rankinCohenBracket_one k₁ k₂, rankinCohenBracket_one k₂ k₃, rankinCohenBracket_one k₃ k₁]
  ext τ
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.zero_apply,
    smul_eq_mul, Int.cast_add, Int.cast_ofNat]; ring

/-! ### 3. Cohen's $\mathrm{GL}_2^+(\mathbb{R})$ Slash Equivariance and Level-One Evaluations -/

private lemma alternating_sum_choose_complex (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (m.choose j : ℂ) = if m = 0 then 1 else 0 := by
  have h := congrArg (Int.cast (R := ℂ)) (Int.alternating_sum_range_choose (n := m))
  simpa [apply_ite (Int.cast (R := ℂ))] using h

private lemma sum_range_triangle {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → ℕ → M) :
    (∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (r + 1), g r j) =
      ∑ a ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - a + 1), g (a + j) j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∀ a ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (m + 1 - a + 1), g (a + j) j =
          (∑ j ∈ Finset.range (m - a + 1), g (a + j) j) + g (m + 1) (m + 1 - a) := fun a ha ↦ by
      have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [show m + 1 - a = m - a + 1 by omega, Finset.sum_range_succ,
        show a + (m - a + 1) = m + 1 by omega]
    rw [Finset.sum_range_succ, ih]
    conv_rhs =>
      rw [Finset.sum_range_succ, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
        Nat.sub_self, zero_add, Finset.sum_range_one, add_zero, add_assoc]
    congr 1
    rw [Finset.sum_range_succ' _ (m + 1), ← Finset.sum_flip]
    congr 1
    exact Finset.sum_congr rfl fun a ha ↦ by
      have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [show m - a + 1 = m + 1 - a by omega]

private lemma sum_range_triangle_swap {M : Type*} [AddCommMonoid M] (m : ℕ) (h : ℕ → ℕ → M) :
    (∑ j ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m - j + 1), h j b) =
      ∑ b ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - b + 1), h j b := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hl : ∀ j ∈ Finset.range (m + 1),
        ∑ b ∈ Finset.range (m + 1 - j + 1), h j b =
          (∑ b ∈ Finset.range (m - j + 1), h j b) + h j (m + 1 - j) := fun j hj ↦ by
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 1 - j = m - j + 1 by omega, Finset.sum_range_succ]
    have hr : ∀ b ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (m + 1 - b + 1), h j b =
          (∑ j ∈ Finset.range (m - b + 1), h j b) + h (m + 1 - b) b := fun b hb ↦ by
      have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [show m + 1 - b = m - b + 1 by omega, Finset.sum_range_succ]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl hl, Finset.sum_add_distrib, ih]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_congr rfl hr, Finset.sum_add_distrib]
    simp only [Nat.sub_self, zero_add, Finset.sum_range_one, add_assoc]
    congr 1
    have hlast : h (m + 1) 0 = h (m + 1) (m + 1 - (m + 1)) := by simp
    rw [hlast, ← Finset.sum_range_succ (fun j ↦ h j (m + 1 - j)) (m + 1),
      ← Finset.sum_flip (fun j ↦ h j (m + 1 - j)),
      Finset.sum_range_succ (fun b ↦ h (m + 1 - b) (m + 1 - (m + 1 - b))) (m + 1)]
    simp only [Nat.sub_self, Nat.sub_zero]
    congr 1
    exact Finset.sum_congr rfl fun b hb ↦ by
      have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [show m + 1 - (m + 1 - b) = b by omega]

private lemma sum_triple_reindex (n : ℕ) (term : ℕ → ℕ → ℕ → ℂ) :
    (∑ r ∈ Finset.range (n + 1), ∑ j₁ ∈ Finset.range (r + 1),
      ∑ j₂ ∈ Finset.range (n - r + 1), term r j₁ j₂) =
    ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - a + 1),
      ∑ j₁ ∈ Finset.range (n - a - b + 1), term (a + j₁) j₁ (n - a - b - j₁) := by
  rw [sum_range_triangle n (fun r j₁ ↦ ∑ j₂ ∈ Finset.range (n - r + 1), term r j₁ j₂)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have _han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [← sum_range_triangle_swap (n - a) (fun j₁ b ↦ term (a + j₁) j₁ (n - a - b - j₁))]
  refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
  have _hj₁n : j₁ ≤ n - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
  rw [show n - (a + j₁) = n - a - j₁ by omega, ← Finset.sum_flip]
  exact Finset.sum_congr rfl fun b hb ↦ by
    have _hbn : b ≤ n - a - j₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [show n - a - j₁ - b = n - a - b - j₁ by omega]

private lemma cohen_scalar_identity (k₁ k₂ : ℤ) (n : ℕ) (A : ℕ → ℕ → ℕ → ℂ) :
    (∑ r ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ r * Ring.choose ((k₁ : ℂ) + n - 1) (n - r) * Ring.choose ((k₂ : ℂ) + n - 1) r *
        ∑ j₁ ∈ Finset.range (r + 1),
          (-1 : ℂ) ^ j₁ * (r.choose j₁ : ℂ) * (ascPochhammer ℂ j₁).eval ((k₁ : ℂ) + r - j₁) *
          ∑ j₂ ∈ Finset.range (n - r + 1),
            (-1 : ℂ) ^ j₂ * ((n - r).choose j₂ : ℂ) *
              (ascPochhammer ℂ j₂).eval ((k₂ : ℂ) + ↑(n - r) - j₂) *
              A (r - j₁) (n - r - j₂) (j₁ + j₂)) =
    ∑ a ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ a * Ring.choose ((k₁ : ℂ) + n - 1) (n - a) *
        Ring.choose ((k₂ : ℂ) + n - 1) a * A a (n - a) 0 := by
  let term (r j₁ j₂ : ℕ) : ℂ :=
    (-1 : ℂ) ^ (r + j₁ + j₂) * Ring.choose ((k₁ : ℂ) + n - 1) (n - r) *
      Ring.choose ((k₂ : ℂ) + n - 1) r * (r.choose j₁ : ℂ) *
      (ascPochhammer ℂ j₁).eval ((k₁ : ℂ) + r - j₁) * ((n - r).choose j₂ : ℂ) *
      (ascPochhammer ℂ j₂).eval ((k₂ : ℂ) + ↑(n - r) - j₂) * A (r - j₁) (n - r - j₂) (j₁ + j₂)
  have hlhs : (∑ r ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ r * Ring.choose ((k₁ : ℂ) + n - 1) (n - r) * Ring.choose ((k₂ : ℂ) + n - 1) r *
        ∑ j₁ ∈ Finset.range (r + 1),
          (-1 : ℂ) ^ j₁ * (r.choose j₁ : ℂ) * (ascPochhammer ℂ j₁).eval ((k₁ : ℂ) + r - j₁) *
          ∑ j₂ ∈ Finset.range (n - r + 1),
            (-1 : ℂ) ^ j₂ * ((n - r).choose j₂ : ℂ) *
              (ascPochhammer ℂ j₂).eval ((k₂ : ℂ) + ↑(n - r) - j₂) *
              A (r - j₁) (n - r - j₂) (j₁ + j₂)) =
      ∑ r ∈ Finset.range (n + 1), ∑ j₁ ∈ Finset.range (r + 1),
        ∑ j₂ ∈ Finset.range (n - r + 1), term r j₁ j₂ := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    dsimp only [term]; rw [pow_add, pow_add]; ring
  rw [hlhs, sum_triple_reindex n term]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hinner : ∀ b ∈ Finset.range (n - a + 1),
      ∑ j₁ ∈ Finset.range (n - a - b + 1), term (a + j₁) j₁ (n - a - b - j₁) =
        if b = n - a then
          (-1 : ℂ) ^ a * Ring.choose ((k₁ : ℂ) + n - 1) (n - a) *
            Ring.choose ((k₂ : ℂ) + n - 1) a * A a (n - a) 0
        else 0 := by
    intro b hb
    have hba : b ≤ n - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hterm_eq : ∀ j₁ ∈ Finset.range (n - a - b + 1),
        term (a + j₁) j₁ (n - a - b - j₁) =
          ((-1 : ℂ) ^ (a + (n - a - b)) *
            ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ * ((n - a - b).factorial : ℂ)⁻¹) *
            (ascPochhammer ℂ (b + (n - a - b))).eval ((k₁ : ℂ) + a) *
            (ascPochhammer ℂ (a + (n - a - b))).eval ((k₂ : ℂ) + b) * A a b (n - a - b)) *
          ((-1 : ℂ) ^ j₁ * ((n - a - b).choose j₁ : ℂ)) := by
      intro j₁ hj₁
      have hj₁m : j₁ ≤ n - a - b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
      set m := n - a - b
      set j₂ := m - j₁
      have hj12 : j₁ + j₂ = m := by omega
      have hnr : n - (a + j₁) = b + j₂ := by omega
      dsimp only [term]
      rw [hnr, Nat.add_sub_cancel, Nat.add_sub_cancel, hj12,
        show a + j₁ + j₁ + j₂ = (a + m) + j₁ by omega, pow_add,
        ring_choose_eq_ascPochhammer ((k₁ : ℂ) + n - 1) (b + j₂),
        ring_choose_eq_ascPochhammer ((k₂ : ℂ) + n - 1) (a + j₁)]
      have hn_eq : (n : ℂ) = (a : ℂ) + (b : ℂ) + (j₁ : ℂ) + (j₂ : ℂ) := by
        exact_mod_cast (by omega : n = a + b + j₁ + j₂)
      rw [show (k₁ : ℂ) + (n : ℂ) - 1 - ↑(b + j₂) + 1 = (k₁ : ℂ) + (a : ℂ) + (j₁ : ℂ) by
          rw [hn_eq]; push_cast; ring,
        show (k₂ : ℂ) + (n : ℂ) - 1 - ↑(a + j₁) + 1 = (k₂ : ℂ) + (b : ℂ) + (j₂ : ℂ) by
          rw [hn_eq]; push_cast; ring,
        show (k₁ : ℂ) + ↑(a + j₁) - (j₁ : ℂ) = (k₁ : ℂ) + (a : ℂ) by push_cast; ring,
        show (k₂ : ℂ) + ↑(b + j₂) - (j₂ : ℂ) = (k₂ : ℂ) + (b : ℂ) by push_cast; ring]
      have hp1 : (ascPochhammer ℂ j₁).eval ((k₁ : ℂ) + (a : ℂ)) *
          (ascPochhammer ℂ (b + j₂)).eval ((k₁ : ℂ) + (a : ℂ) + (j₁ : ℂ)) =
          (ascPochhammer ℂ (b + m)).eval ((k₁ : ℂ) + (a : ℂ)) := by
        rw [ascPochhammer_eval_add]; congr 2; omega
      have hp2 : (ascPochhammer ℂ j₂).eval ((k₂ : ℂ) + (b : ℂ)) *
          (ascPochhammer ℂ (a + j₁)).eval ((k₂ : ℂ) + (b : ℂ) + (j₂ : ℂ)) =
          (ascPochhammer ℂ (a + m)).eval ((k₂ : ℂ) + (b : ℂ)) := by
        rw [ascPochhammer_eval_add]; congr 2; omega
      have hfac : (((b + j₂).factorial : ℂ)⁻¹ * ((a + j₁).factorial : ℂ)⁻¹ *
          ((a + j₁).choose j₁ : ℂ) * ((b + j₂).choose j₂ : ℂ)) =
          (a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹ * (m.choose j₁ : ℂ) := by
        have hch1 : ((a + j₁).factorial : ℂ) =
            ((a + j₁).choose j₁ : ℂ) * (j₁.factorial : ℂ) * (a.factorial : ℂ) := by
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j₁ a)
          rw [Nat.add_sub_cancel] at this; exact_mod_cast this.symm
        have hch2 : ((b + j₂).factorial : ℂ) =
            ((b + j₂).choose j₂ : ℂ) * (j₂.factorial : ℂ) * (b.factorial : ℂ) := by
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j₂ b)
          rw [Nat.add_sub_cancel] at this; exact_mod_cast this.symm
        have hch3 : (m.factorial : ℂ) =
            (m.choose j₁ : ℂ) * (j₁.factorial : ℂ) * (j₂.factorial : ℂ) := by
          exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj₁m).symm
        have ha0 : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
        have hb0 : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.factorial_ne_zero
        have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        have haj0 : ((a + j₁).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (a + j₁).factorial_ne_zero
        have hbj0 : ((b + j₂).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (b + j₂).factorial_ne_zero
        field_simp [ha0, hb0, hm0, haj0, hbj0]; rw [hch1, hch2, hch3]; ring
      calc (-1 : ℂ) ^ (a + m) * (-1 : ℂ) ^ j₁ *
            (((b + j₂).factorial : ℂ)⁻¹ *
              (ascPochhammer ℂ (b + j₂)).eval ((k₁ : ℂ) + (a : ℂ) + (j₁ : ℂ))) *
            (((a + j₁).factorial : ℂ)⁻¹ *
              (ascPochhammer ℂ (a + j₁)).eval ((k₂ : ℂ) + (b : ℂ) + (j₂ : ℂ))) *
            ((a + j₁).choose j₁ : ℂ) * (ascPochhammer ℂ j₁).eval ((k₁ : ℂ) + (a : ℂ)) *
            ((b + j₂).choose j₂ : ℂ) * (ascPochhammer ℂ j₂).eval ((k₂ : ℂ) + (b : ℂ)) * A a b m
        _ = (-1 : ℂ) ^ (a + m) *
            (((b + j₂).factorial : ℂ)⁻¹ * ((a + j₁).factorial : ℂ)⁻¹ *
              ((a + j₁).choose j₁ : ℂ) * ((b + j₂).choose j₂ : ℂ)) *
            ((ascPochhammer ℂ j₁).eval ((k₁ : ℂ) + (a : ℂ)) *
              (ascPochhammer ℂ (b + j₂)).eval ((k₁ : ℂ) + (a : ℂ) + (j₁ : ℂ))) *
            ((ascPochhammer ℂ j₂).eval ((k₂ : ℂ) + (b : ℂ)) *
              (ascPochhammer ℂ (a + j₁)).eval ((k₂ : ℂ) + (b : ℂ) + (j₂ : ℂ))) *
            A a b m * ((-1 : ℂ) ^ j₁) := by ring
        _ = ((-1 : ℂ) ^ (a + m) *
              ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
              (ascPochhammer ℂ (b + m)).eval ((k₁ : ℂ) + (a : ℂ)) *
              (ascPochhammer ℂ (a + m)).eval ((k₂ : ℂ) + (b : ℂ)) * A a b m) *
            ((-1 : ℂ) ^ j₁ * (m.choose j₁ : ℂ)) := by rw [hfac, hp1, hp2]; ring
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, alternating_sum_choose_complex]
    by_cases hbn : b = n - a
    · subst hbn
      simp only [Nat.sub_self, ↓reduceIte, mul_one, add_zero, Nat.factorial_zero, Nat.cast_one,
        inv_one]
      rw [ring_choose_eq_ascPochhammer ((k₁ : ℂ) + n - 1) (n - a),
        ring_choose_eq_ascPochhammer ((k₂ : ℂ) + n - 1) a,
        show (k₁ : ℂ) + (n : ℂ) - 1 - ↑(n - a) + 1 = (k₁ : ℂ) + (a : ℂ) by
          rw [Nat.cast_sub han]; ring,
        show (k₂ : ℂ) + (n : ℂ) - 1 - (a : ℂ) + 1 = (k₂ : ℂ) + ↑(n - a) by
          rw [Nat.cast_sub han]; ring]; ring
    · have hm_ne : n - a - b ≠ 0 := by omega
      simp [hbn, hm_ne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']; simp

/-- **Cohen's $\mathrm{GL}_2^+(\mathbb{R})$ slash equivariance theorem**: for holomorphic
$F, G : \mathbb{H} \to \mathbb{C}$, weights $k_1, k_2 \in \mathbb{Z}$, order $n \in \mathbb{N}$, and
$g \in \mathrm{GL}_2^+(\mathbb{R})$, slashing commutes with $[\cdot, \cdot]_n^{(k_1, k_2)}$ up to
$(\det g)^{-(n + 1)}$ at shifted weight $k_1 + k_2 + 2n$. -/
theorem rankinCohenBracket_slash {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (k₁ k₂ : ℤ) (n : ℕ) {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) :
    rankinCohenBracket k₁ k₂ n (F ∣[k₁] g) (G ∣[k₂] g) =
      (g.val.det : ℂ) ^ (-((n : ℤ) + 1)) •
        (rankinCohenBracket k₁ k₂ n F G ∣[k₁ + k₂ + 2 * (n : ℤ)] g) := by
  have hdet : (g.val.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hg' : 0 < g.det.val := by rwa [Matrix.GeneralLinearGroup.val_det_apply]
  have hσ (x : ℂ) : σ g x = x := by rw [σ, ite_eq_left hg', ContinuousAlgEquiv.refl_apply]
  ext τ; rw [rankinCohenBracket_apply]
  let A (a b m : ℕ) : ℂ :=
    (g.val.det : ℂ) ^ (-((a : ℤ) + (b : ℤ))) * automorphyLogDeriv g τ ^ m *
      ((iteratedNormalizedDeriv a F ∣[k₁ + 2 * (a : ℤ)] g) τ *
        (iteratedNormalizedDeriv b G ∣[k₂ + 2 * (b : ℤ)] g) τ)
  have hexpand : ∀ r ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ r * Ring.choose ((k₁ : ℂ) + n - 1) (n - r) * Ring.choose ((k₂ : ℂ) + n - 1) r *
        (iteratedNormalizedDeriv r (F ∣[k₁] g) τ *
          iteratedNormalizedDeriv (n - r) (G ∣[k₂] g) τ) =
      (-1 : ℂ) ^ r * Ring.choose ((k₁ : ℂ) + n - 1) (n - r) * Ring.choose ((k₂ : ℂ) + n - 1) r *
        ∑ j₁ ∈ Finset.range (r + 1),
          (-1 : ℂ) ^ j₁ * (r.choose j₁ : ℂ) * (ascPochhammer ℂ j₁).eval ((k₁ : ℂ) + r - j₁) *
          ∑ j₂ ∈ Finset.range (n - r + 1),
            (-1 : ℂ) ^ j₂ * ((n - r).choose j₂ : ℂ) *
              (ascPochhammer ℂ j₂).eval ((k₂ : ℂ) + ↑(n - r) - j₂) *
              A (r - j₁) (n - r - j₂) (j₁ + j₂) := by
    intro r _
    rw [iteratedNormalizedDeriv_slash hF hg r, iteratedNormalizedDeriv_slash hG hg (n - r)]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
    congr 1; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    have hj₁r : j₁ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
    have hj₂nr : j₂ ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    have hdet_mul : (g.val.det : ℂ) ^ (-((r - j₁ : ℕ) : ℤ)) *
        (g.val.det : ℂ) ^ (-((n - r - j₂ : ℕ) : ℤ)) =
        (g.val.det : ℂ) ^ (-(((r - j₁ : ℕ) : ℤ) + ((n - r - j₂ : ℕ) : ℤ))) := by
      rw [neg_add, zpow_add₀ hdet]
    dsimp only [A]
    rw [(Int.ofNat_sub hj₁r).symm, (Int.ofNat_sub hj₂nr).symm, ← hdet_mul, pow_add]; ring
  rw [Finset.sum_congr rfl hexpand, cohen_scalar_identity k₁ k₂ n A,
    rankinCohenBracket_def, SlashAction.sum_slash]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [smul_slash, hσ]
  have hw : k₁ + k₂ + 2 * (n : ℤ) = (k₁ + 2 * (a : ℤ)) + (k₂ + 2 * ((n - a : ℕ) : ℤ)) := by omega
  have hmul_slash : ((iteratedNormalizedDeriv a F * iteratedNormalizedDeriv (n - a) G)
      ∣[k₁ + k₂ + 2 * (n : ℤ)] g) τ =
      (g.val.det : ℂ) * ((iteratedNormalizedDeriv a F ∣[k₁ + 2 * (a : ℤ)] g) τ *
        (iteratedNormalizedDeriv (n - a) G ∣[k₂ + 2 * ((n - a : ℕ) : ℤ)] g) τ) := by
    rw [hw, mul_slash]
    simp [Matrix.GeneralLinearGroup.val_det_apply, abs_of_pos hg, Complex.real_smul]
  dsimp only [A]
  simp only [Pi.smul_apply, smul_eq_mul, hmul_slash, pow_zero, mul_one]
  have hdet_pow : (g.val.det : ℂ) ^ (-((n : ℤ) + 1)) * (g.val.det : ℂ) =
      (g.val.det : ℂ) ^ (-(n : ℤ)) := by
    rw [show -((n : ℤ) + 1) = -(n : ℤ) + (-1 : ℤ) by ring, zpow_add₀ hdet, zpow_neg_one,
      inv_mul_cancel_right₀ hdet]
  rw [show (a : ℤ) + ((n - a : ℕ) : ℤ) = (n : ℤ) by omega]
  calc (-1 : ℂ) ^ a * Ring.choose ((k₁ : ℂ) + ↑n - 1) (n - a) *
        Ring.choose ((k₂ : ℂ) + ↑n - 1) a *
        ((g.val.det : ℂ) ^ (-(n : ℤ)) *
          ((iteratedNormalizedDeriv a F ∣[k₁ + 2 * (a : ℤ)] g) τ *
            (iteratedNormalizedDeriv (n - a) G ∣[k₂ + 2 * ((n - a : ℕ) : ℤ)] g) τ))
    _ = ((g.val.det : ℂ) ^ (-((n : ℤ) + 1)) * (g.val.det : ℂ)) *
        ((-1 : ℂ) ^ a * Ring.choose ((k₁ : ℂ) + ↑n - 1) (n - a) *
          Ring.choose ((k₂ : ℂ) + ↑n - 1) a *
          ((iteratedNormalizedDeriv a F ∣[k₁ + 2 * (a : ℤ)] g) τ *
            (iteratedNormalizedDeriv (n - a) G ∣[k₂ + 2 * ((n - a : ℕ) : ℤ)] g) τ)) := by
        rw [hdet_pow]; ring
    _ = (g.val.det : ℂ) ^ (-((n : ℤ) + 1)) *
        ((-1 : ℂ) ^ a * Ring.choose ((k₁ : ℂ) + ↑n - 1) (n - a) *
          Ring.choose ((k₂ : ℂ) + ↑n - 1) a *
          ((g.val.det : ℂ) *
            ((iteratedNormalizedDeriv a F ∣[k₁ + 2 * (a : ℤ)] g) τ *
              (iteratedNormalizedDeriv (n - a) G ∣[k₂ + 2 * ((n - a : ℕ) : ℤ)] g) τ))) := by ring

/-- Pointwise $\mathrm{GL}_2^+(\mathbb{R})$ slash equivariance of `rankinCohenBracket`. -/
theorem rankinCohenBracket_slash_apply {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (k₁ k₂ : ℤ) (n : ℕ) {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) (τ : ℍ) :
    rankinCohenBracket k₁ k₂ n (F ∣[k₁] g) (G ∣[k₂] g) τ =
      (g.val.det : ℂ) ^ (-((n : ℤ) + 1)) *
        (rankinCohenBracket k₁ k₂ n F G ∣[k₁ + k₂ + 2 * (n : ℤ)] g) τ := by
  rw [rankinCohenBracket_slash hF hG k₁ k₂ n hg, Pi.smul_apply, smul_eq_mul]

/-- Determinant-$1$ specialization of Cohen's slash equivariance theorem at weight
$k_1 + k_2 + 2n$. -/
theorem rankinCohenBracket_slash_of_det_eq_one {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (k₁ k₂ : ℤ) (n : ℕ) {g : GL (Fin 2) ℝ} (hg : g.val.det = 1) :
    rankinCohenBracket k₁ k₂ n (F ∣[k₁] g) (G ∣[k₂] g) =
      rankinCohenBracket k₁ k₂ n F G ∣[k₁ + k₂ + 2 * (n : ℤ)] g := by
  have hpos : 0 < g.val.det := by rw [hg]; exact one_pos
  rw [rankinCohenBracket_slash hF hG k₁ k₂ n hpos, hg, Complex.ofReal_one, one_zpow, one_smul]

/-- `SL(2, ℤ)` slash equivariance of the Rankin–Cohen brackets. -/
theorem rankinCohenBracket_SL_slash {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (k₁ k₂ : ℤ) (n : ℕ) (γ : SL(2, ℤ)) :
    rankinCohenBracket k₁ k₂ n (F ∣[k₁] γ) (G ∣[k₂] γ) =
      rankinCohenBracket k₁ k₂ n F G ∣[k₁ + k₂ + 2 * (n : ℤ)] γ := by
  have hdet : (γ : GL (Fin 2) ℝ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
  exact rankinCohenBracket_slash_of_det_eq_one hF hG k₁ k₂ n hdet

/-- Pointwise `SL(2, ℤ)` slash equivariance of `rankinCohenBracket`. -/
theorem rankinCohenBracket_SL_slash_apply {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (k₁ k₂ : ℤ) (n : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    rankinCohenBracket k₁ k₂ n (F ∣[k₁] γ) (G ∣[k₂] γ) τ =
      (rankinCohenBracket k₁ k₂ n F G ∣[k₁ + k₂ + 2 * (n : ℤ)] γ) τ :=
  congrFun (rankinCohenBracket_SL_slash hF hG k₁ k₂ n γ) τ

/-- Slash-invariance transfer on subgroups `Γ` with `Γ.HasDetOne`: if holomorphic functions `F`
and `G` are slash-invariant of weights `k₁` and `k₂` under `Γ`, then
`rankinCohenBracket k₁ k₂ n F G` is slash-invariant of weight `k₁ + k₂ + 2 * n` under `Γ`. -/
theorem rankinCohenBracket_slash_invariant {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (k₁ k₂ : ℤ) (n : ℕ) {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (hFinv : ∀ γ ∈ Γ, F ∣[k₁] γ = F) (hGinv : ∀ γ ∈ Γ, G ∣[k₂] γ = G)
    {γ : GL (Fin 2) ℝ} (hγ : γ ∈ Γ) :
    rankinCohenBracket k₁ k₂ n F G ∣[k₁ + k₂ + 2 * (n : ℤ)] γ =
      rankinCohenBracket k₁ k₂ n F G := by
  have hdet : γ.val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, Subgroup.HasDetOne.det_eq hγ, Units.val_one]
  rw [← rankinCohenBracket_slash_of_det_eq_one hF hG k₁ k₂ n hdet, hFinv γ hγ, hGinv γ hγ]

/-- Level-one evaluation $[E_4, E_6]_1^{(4, 6)} = -3456\,\Delta$. -/
theorem rankinCohenBracket_E₄_E₆ :
    rankinCohenBracket 4 6 1 ModularForm.E₄ ModularForm.E₆ =
      (-3456 : ℂ) • ModularForm.discriminant := by
  rw [rankinCohenBracket_one, normalizedDerivOfComplex_E₄, normalizedDerivOfComplex_E₆]
  ext z
  have hΔ := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, Int.cast_ofNat]
  linear_combination (-3456 : ℂ) * hΔ.symm

/-- Non-vanishing witness at level one: $[E_4, E_6]_1^{(4, 6)} \neq 0$. -/
theorem rankinCohenBracket_E₄_E₆_ne_zero :
    rankinCohenBracket 4 6 1 ModularForm.E₄ ModularForm.E₆ ≠ 0 := by
  rw [rankinCohenBracket_E₄_E₆]
  intro h0
  have hI := congrFun h0 UpperHalfPlane.I
  rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hI
  rcases hI with hc | hΔ
  · norm_num at hc
  · exact ModularForm.discriminant_ne_zero UpperHalfPlane.I hΔ

/-- Level-one antisymmetric self-vanishing $[E_4, E_4]_1^{(4, 4)} = 0$. -/
theorem rankinCohenBracket_E₄_E₄ :
    rankinCohenBracket 4 4 1 ModularForm.E₄ ModularForm.E₄ = 0 :=
  rankinCohenBracket_self_of_odd 4 odd_one ModularForm.E₄

end PaperLib.NumberTheory.Automorphic.RankinCohen

end
