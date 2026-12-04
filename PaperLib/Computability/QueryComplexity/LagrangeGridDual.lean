module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Univariate Lagrange Grid Dual Polynomials

This module constructs explicit univariate dual polynomials on sparse quadratic integer grids via
Lagrange interpolation and proves their orthogonality, $\ell_1$-normalization, one-sided error,
and exponential moment generating function (MGF) bounds:

1. **General Lagrange dual (`lagrangeDualOn`)**: supported on any finite `S : Finset ℕ`,
   orthogonal to all univariate polynomials of degree strictly less than `S.card - 1`.
2. **Quadratic grid identities (`sqGrid`)**: exact factorial ratios, Bernoulli perturbation
   estimates, and Gaussian decay $(d!)^2 / ((d-j)!(d+j)!) \le e^{-j^2 / (2d)}$.
3. **Family A (`familyADual`)** on $\{0, 1, B\} \cup \{c j^2 : 1 \le j \le d\}$ ($B \ge 20$,
   $c \ge 100 B$, $d \ge 1$): pure high degree $\ge d + 1$, exact one-sidedness on the negative
   distribution ($\omega_-(0) = 0$), positive-side tail error $\le 2 / B$, and MGF bound
   $\mathbb{E}_{\omega_\pm}[e^{\lambda t}] \le \exp(\frac{4}{3}\lambda)$ at
   $\lambda = 1 / (4 c d)$.

## Main definitions

* `PaperLib.QueryComplexity.lagrangeDualOn`: raw Lagrange weights on a finite set of naturals.
* `PaperLib.QueryComplexity.sqGrid`: the quadratic grid `{c * j^2 | 1 ≤ j ≤ d}`.
* `PaperLib.QueryComplexity.familyASupport`, `PaperLib.QueryComplexity.familyADual`: support and
  $\ell_1$-normalized Family A dual on $\mathbb{N}$.

## Main results

* `PaperLib.QueryComplexity.lagrangeDualOn_sum_eval_eq_zero`: orthogonality of `lagrangeDualOn`.
* `PaperLib.QueryComplexity.familyADual_spec`: orthogonality, normalization, one-sided error, and
  MGF bounds for Family A.

## References

* [M. Bun, R. Kothari, J. Thaler, *The polynomial method strikes back: tight quantum query bounds
  via dual polynomials*, Theory of Computing 16 (2020), pp. 1–71;
  DOI: 10.4086/toc.2020.v016a010]
* [N. S. Mande, J. Thaler, S. Zhu, *Improved approximate degree bounds for $k$-distinctness*,
  TQC 2020, LIPIcs 158, pp. 2:1–2:22; DOI: 10.4230/LIPIcs.TQC.2020.2]
* [A. A. Sherstov, *The approximate degree of DNF and CNF formulas*, SIAM J. Comput. 54(3) (2025),
  pp. 702–774; DOI: 10.1137/23M1614536]
-/

public section

open scoped BigOperators
open Finset Polynomial

namespace PaperLib.QueryComplexity

/-! ### Elementary analytic and combinatorial helpers -/

lemma sum_inv_sq_Icc_le_two (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, ((j : ℝ) ^ 2)⁻¹ ≤ 2 := by
  cases d with
  | zero => simp
  | succ d =>
    cases d with
    | zero => norm_num
    | succ d =>
      have htel : ∀ m : ℕ, ∑ j ∈ Finset.Icc 2 (m + 1), (((j - 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹) =
          1 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
        intro m
        induction m with
        | zero =>
          rw [Finset.Icc_eq_empty (by omega)]; simp
        | succ m ihm =>
          have hIcc : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), ihm]
          have hsub : m + 2 - 1 = m + 1 := by omega
          rw [hsub]; ring
      have hsplit : Finset.Icc 1 (d + 2) = insert 1 (Finset.Icc 2 (d + 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc])]
      have hle : ∑ j ∈ Finset.Icc 2 (d + 2), ((j : ℝ) ^ 2)⁻¹ ≤
          ∑ j ∈ Finset.Icc 2 (d + 2), (((j - 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjr : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        have hjm1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
        rw [hjm1, inv_sub_inv (by linarith) (by linarith), inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      have ht := htel (d + 1)
      have hnn : (0 : ℝ) ≤ ((d + 2 : ℕ) : ℝ)⁻¹ := by positivity
      have h1 : (((1 : ℕ) : ℝ) ^ 2)⁻¹ = 1 := by norm_num
      rw [h1]
      linarith

lemma prod_one_sub_ge_one_sub_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hf1 : ∀ a ∈ s, f a ≤ 1) :
    1 - ∑ a ∈ s, f a ≤ ∏ a ∈ s, (1 - f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hfa1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hih := ih (fun b hb => hf0 b (Finset.mem_insert_of_mem hb))
      (fun b hb => hf1 b (Finset.mem_insert_of_mem hb))
    have hsum_nn : 0 ≤ ∑ b ∈ s, f b :=
      Finset.sum_nonneg fun b hb => hf0 b (Finset.mem_insert_of_mem hb)
    calc 1 - (f a + ∑ b ∈ s, f b)
        ≤ (1 - f a) * (1 - ∑ b ∈ s, f b) := by nlinarith
      _ ≤ (1 - f a) * ∏ b ∈ s, (1 - f b) :=
          mul_le_mul_of_nonneg_left hih (by linarith)

lemma exp_sub_one_le_mul_exp {x : ℝ} : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

lemma exp_sub_one_le_div {x : ℝ} (hx1 : x < 1) : Real.exp x - 1 ≤ x / (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos x) hpos, ← Real.exp_neg]
    exact h1
  have h3 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [hpos.ne']; ring
  linarith

lemma prod_Icc_eq_factorial (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, (i : ℝ) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp [Finset.mem_Icc]), ih, Nat.factorial_succ]
    push_cast; ring

lemma prod_Icc_shift_factorial {a b : ℕ} (hab : a ≤ b) :
    (a.factorial : ℝ) * ∏ r ∈ Finset.Icc (a + 1) b, (r : ℝ) = (b.factorial : ℝ) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; rw [Finset.Icc_eq_empty (by omega)]; simp
    · have hab' : a ≤ b := by omega
      have hIcc : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp [Finset.mem_Icc]), ← mul_assoc,
        mul_comm (a.factorial : ℝ), mul_assoc, ih hab', Nat.factorial_succ]
      push_cast; ring

lemma prod_sq_diff_Icc (d j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    ∏ i ∈ (Finset.Icc 1 d).erase j, |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| =
      ((d - j).factorial : ℝ) * ((d + j).factorial : ℝ) / (2 * (j : ℝ) ^ 2) := by
  have hpart : (Finset.Icc 1 d).erase j = Finset.Icc 1 (j - 1) ∪ Finset.Icc (j + 1) d := by
    ext i; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
  rw [hpart, Finset.prod_union (Finset.disjoint_iff_ne.mpr fun a ha b hb => by
    simp only [Finset.mem_Icc] at ha hb; omega)]
  have hlow : ∏ i ∈ Finset.Icc 1 (j - 1), |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| =
      ((j - 1).factorial : ℝ) * (((2 * j - 1).factorial : ℝ) / (j.factorial : ℝ)) := by
    have hrew : ∀ i ∈ Finset.Icc 1 (j - 1),
        |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| = ((j - i : ℕ) : ℝ) * ((j + i : ℕ) : ℝ) := by
      intro i hi
      have hij : i < j := by have := (Finset.mem_Icc.mp hi).2; omega
      rw [abs_of_nonneg (by nlinarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij.le]),
        Nat.cast_sub hij.le, Nat.cast_add]; ring
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib]
    congr 1
    · have hbij : ∏ i ∈ Finset.Icc 1 (j - 1), ((j - i : ℕ) : ℝ) =
          ∏ r ∈ Finset.Icc 1 (j - 1), (r : ℝ) := by
        refine Finset.prod_bij (fun i _ => j - i)
          (fun i hi => by simp only [Finset.mem_Icc] at hi ⊢; omega)
          (fun a ha b hb hab => by simp only [Finset.mem_Icc] at ha hb; omega)
          (fun r hr => ⟨j - r, by simp only [Finset.mem_Icc] at hr ⊢; omega,
            by simp only [Finset.mem_Icc] at hr; omega⟩)
          (fun _ _ => rfl)
      rw [hbij, prod_Icc_eq_factorial (j - 1)]
    · have hbij : ∏ i ∈ Finset.Icc 1 (j - 1), ((j + i : ℕ) : ℝ) =
          ∏ r ∈ Finset.Icc (j + 1) (2 * j - 1), (r : ℝ) := by
        refine Finset.prod_bij (fun i _ => j + i)
          (fun i hi => by simp only [Finset.mem_Icc] at hi ⊢; omega)
          (fun a _ b _ hab => by omega)
          (fun r hr => ⟨r - j, by simp only [Finset.mem_Icc] at hr ⊢; omega,
            by simp only [Finset.mem_Icc] at hr; omega⟩)
          (fun _ _ => rfl)
      rw [hbij]
      have hne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [eq_div_iff hne, mul_comm]
      exact prod_Icc_shift_factorial (by omega)
  have hhigh : ∏ i ∈ Finset.Icc (j + 1) d, |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| =
      ((d - j).factorial : ℝ) * (((d + j).factorial : ℝ) / ((2 * j).factorial : ℝ)) := by
    have hrew : ∀ i ∈ Finset.Icc (j + 1) d,
        |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| = ((i - j : ℕ) : ℝ) * ((i + j : ℕ) : ℝ) := by
      intro i hi
      have hji : j < i := by have := (Finset.mem_Icc.mp hi).1; omega
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith [show (j : ℝ) ≤ i from Nat.cast_le.mpr hji.le]),
        Nat.cast_sub hji.le, Nat.cast_add]; ring
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib]
    congr 1
    · have hbij : ∏ i ∈ Finset.Icc (j + 1) d, ((i - j : ℕ) : ℝ) =
          ∏ r ∈ Finset.Icc 1 (d - j), (r : ℝ) := by
        refine Finset.prod_bij (fun i _ => i - j)
          (fun i hi => by simp only [Finset.mem_Icc] at hi ⊢; omega)
          (fun a ha b hb hab => by simp only [Finset.mem_Icc] at ha hb; omega)
          (fun r hr => ⟨j + r, by simp only [Finset.mem_Icc] at hr ⊢; omega, by omega⟩)
          (fun _ _ => rfl)
      rw [hbij, prod_Icc_eq_factorial (d - j)]
    · have hbij : ∏ i ∈ Finset.Icc (j + 1) d, ((i + j : ℕ) : ℝ) =
          ∏ r ∈ Finset.Icc (2 * j + 1) (d + j), (r : ℝ) := by
        refine Finset.prod_bij (fun i _ => i + j)
          (fun i hi => by simp only [Finset.mem_Icc] at hi ⊢; omega)
          (fun a _ b _ hab => by omega)
          (fun r hr => ⟨r - j, by simp only [Finset.mem_Icc] at hr ⊢; omega,
            by simp only [Finset.mem_Icc] at hr; omega⟩)
          (fun _ _ => rfl)
      rw [hbij]
      have hne : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [eq_div_iff hne, mul_comm]
      exact prod_Icc_shift_factorial (by omega)
  rw [hlow, hhigh]
  have hfj : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
    have h1 : j = (j - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hj1, Nat.cast_one]; ring
  have hf2j : ((2 * j).factorial : ℝ) = (2 * (j : ℝ)) * ((2 * j - 1).factorial : ℝ) := by
    have h1 : 2 * j = (2 * j - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]; ring
  have hne1 : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : ((2 * j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfj, hf2j]
  field_simp [hne1, hne2, hne3]

lemma factorial_sq_div_le_exp {d j : ℕ} (hd : 1 ≤ d) (hjd : j ≤ d) :
    ((d.factorial : ℝ) ^ 2) / (((d - j).factorial : ℝ) * ((d + j).factorial : ℝ)) ≤
      Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) := by
  have hd_pos : 0 < d := by omega
  have hprod_eq : ((d.factorial : ℝ) ^ 2) /
      (((d - j).factorial : ℝ) * ((d + j).factorial : ℝ)) =
      ∏ r ∈ Finset.Icc 1 j, (((d + 1 - r : ℕ) : ℝ) / ((d + r : ℕ) : ℝ)) := by
    have hnum : ((d - j).factorial : ℝ) * ∏ r ∈ Finset.Icc 1 j, ((d + 1 - r : ℕ) : ℝ) =
        (d.factorial : ℝ) := by
      have hbij : ∏ r ∈ Finset.Icc 1 j, ((d + 1 - r : ℕ) : ℝ) =
          ∏ m ∈ Finset.Icc (d - j + 1) d, (m : ℝ) := by
        refine Finset.prod_bij (fun r _ => d + 1 - r)
          (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
          (fun a ha b hb hab => by simp only [Finset.mem_Icc] at ha hb; omega)
          (fun m hm => ⟨d + 1 - m, by simp only [Finset.mem_Icc] at hm ⊢; omega,
            by simp only [Finset.mem_Icc] at hm; omega⟩)
          (fun _ _ => rfl)
      rw [hbij]
      exact prod_Icc_shift_factorial (by omega)
    have hden : (d.factorial : ℝ) * ∏ r ∈ Finset.Icc 1 j, ((d + r : ℕ) : ℝ) =
        ((d + j).factorial : ℝ) := by
      have hbij : ∏ r ∈ Finset.Icc 1 j, ((d + r : ℕ) : ℝ) =
          ∏ m ∈ Finset.Icc (d + 1) (d + j), (m : ℝ) := by
        refine Finset.prod_bij (fun r _ => d + r)
          (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
          (fun a _ b _ hab => by omega)
          (fun m hm => ⟨m - d, by simp only [Finset.mem_Icc] at hm ⊢; omega,
            by simp only [Finset.mem_Icc] at hm; omega⟩)
          (fun _ _ => rfl)
      rw [hbij]
      exact prod_Icc_shift_factorial (by omega)
    rw [Finset.prod_div_distrib]
    have hne1 : ((d - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((d + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne4 : ∏ r ∈ Finset.Icc 1 j, ((d + r : ℕ) : ℝ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => Nat.cast_ne_zero.mpr (by omega)
    rw [div_eq_div_iff (mul_ne_zero hne1 hne2) hne4]
    calc (d.factorial : ℝ) ^ 2 * ∏ r ∈ Finset.Icc 1 j, ((d + r : ℕ) : ℝ)
        = (d.factorial : ℝ) * ((d.factorial : ℝ) * ∏ r ∈ Finset.Icc 1 j, ((d + r : ℕ) : ℝ)) := by
          ring
      _ = (d.factorial : ℝ) * ((d + j).factorial : ℝ) := by rw [hden]
      _ = (((d - j).factorial : ℝ) * ∏ r ∈ Finset.Icc 1 j, ((d + 1 - r : ℕ) : ℝ)) *
            ((d + j).factorial : ℝ) := by rw [hnum]
      _ = (∏ r ∈ Finset.Icc 1 j, ((d + 1 - r : ℕ) : ℝ)) *
            (((d - j).factorial : ℝ) * ((d + j).factorial : ℝ)) := by ring
  rw [hprod_eq]
  have hterm : ∀ r ∈ Finset.Icc 1 j,
      ((d + 1 - r : ℕ) : ℝ) / ((d + r : ℕ) : ℝ) ≤
        Real.exp (-((2 * (r : ℝ) - 1) / (2 * (d : ℝ)))) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrj : r ≤ j := (Finset.mem_Icc.mp hr).2
    have hsub : ((d + 1 - r : ℕ) : ℝ) = (d : ℝ) + 1 - (r : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hadd : ((d + r : ℕ) : ℝ) = (d : ℝ) + (r : ℝ) := by push_cast; rfl
    rw [hsub, hadd]
    have hdr_pos : (0 : ℝ) < (d : ℝ) + (r : ℝ) := by positivity
    have hle1 : ((d : ℝ) + 1 - (r : ℝ)) / ((d : ℝ) + (r : ℝ)) =
        1 - (2 * (r : ℝ) - 1) / ((d : ℝ) + (r : ℝ)) := by field_simp [hdr_pos.ne']; ring
    have hle2 : (2 * (r : ℝ) - 1) / (2 * (d : ℝ)) ≤ (2 * (r : ℝ) - 1) / ((d : ℝ) + (r : ℝ)) := by
      refine div_le_div_of_nonneg_left ?_ hdr_pos ?_
      · have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
        linarith
      · have hrd : (r : ℝ) ≤ d := by exact_mod_cast (hrj.trans hjd)
        linarith
    have hexp := Real.add_one_le_exp (-((2 * (r : ℝ) - 1) / (2 * (d : ℝ))))
    linarith
  calc ∏ r ∈ Finset.Icc 1 j, (((d + 1 - r : ℕ) : ℝ) / ((d + r : ℕ) : ℝ))
      ≤ ∏ r ∈ Finset.Icc 1 j, Real.exp (-((2 * (r : ℝ) - 1) / (2 * (d : ℝ)))) :=
        Finset.prod_le_prod₀ (fun r _ => by positivity) hterm
    _ = Real.exp (∑ r ∈ Finset.Icc 1 j, -((2 * (r : ℝ) - 1) / (2 * (d : ℝ)))) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) := by
        congr 1
        rw [Finset.sum_neg_distrib]
        congr 1
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        congr 1
        have hsum_odd : ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, (2 * (r : ℝ) - 1) = (m : ℝ) ^ 2 := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), ihm]
            push_cast; ring
        exact hsum_odd j

lemma sum_abs_split_half {α : Type*} (s : Finset α) {f : α → ℝ}
    (hbal : ∑ a ∈ s, f a = 0) :
    ∑ a ∈ s with 0 < f a, f a = (∑ a ∈ s, |f a|) / 2 ∧
    ∑ a ∈ s with f a < 0, |f a| = (∑ a ∈ s, |f a|) / 2 := by
  have hpos_eq : ∑ a ∈ s with 0 < f a, |f a| = ∑ a ∈ s with 0 < f a, f a :=
    Finset.sum_congr rfl fun a ha => abs_of_pos (Finset.mem_filter.mp ha).2
  have hneg_eq : ∑ a ∈ s with f a < 0, |f a| = -(∑ a ∈ s with f a < 0, f a) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a ha => abs_of_neg (Finset.mem_filter.mp ha).2
  have hsplit_abs : ∑ a ∈ s, |f a| =
      (∑ a ∈ s with 0 < f a, |f a|) + (∑ a ∈ s with f a < 0, |f a|) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun a => 0 < f a)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun a => f a < 0)]
    have h0 : ∑ a ∈ (s.filter fun a => ¬ 0 < f a).filter (fun a => ¬ f a < 0), |f a| = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have h2 := (Finset.mem_filter.mp ha).2
        have : f a = 0 := by linarith
        simp [this]
    rw [h0, add_zero]
    congr 1; ext a; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨hs, _⟩, h⟩; exact ⟨hs, h⟩
    · rintro ⟨hs, h⟩; exact ⟨⟨hs, by linarith⟩, h⟩
  have hsplit_val : ∑ a ∈ s, f a =
      (∑ a ∈ s with 0 < f a, f a) + (∑ a ∈ s with f a < 0, f a) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun a => 0 < f a)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun a => f a < 0)]
    have h0 : ∑ a ∈ (s.filter fun a => ¬ 0 < f a).filter (fun a => ¬ f a < 0), f a = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have h2 := (Finset.mem_filter.mp ha).2; linarith
    rw [h0, add_zero]
    congr 1; ext a; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨hs, _⟩, h⟩; exact ⟨hs, h⟩
    · rintro ⟨hs, h⟩; exact ⟨⟨hs, by linarith⟩, h⟩
  constructor <;> linarith

/-! ### General Lagrange dual on a finite set of natural numbers -/

private lemma lagrange_fin_sum_eval_eq_zero {N : ℕ} (s : Fin (N + 1) → ℝ)
    (hs : Function.Injective s) (u : ℝ[X]) (hu : u.natDegree < N) :
    ∑ i : Fin (N + 1), u.eval (s i) * (∏ j ∈ Finset.univ.erase i, (s i - s j))⁻¹ = 0 := by
  let L : Fin (N + 1) → ℝ[X] := fun i =>
    C (∏ j ∈ Finset.univ.erase i, (s i - s j))⁻¹ * ∏ j ∈ Finset.univ.erase i, (X - C (s j))
  have hL_eval : ∀ i k, (L i).eval (s k) = if k = i then 1 else 0 := by
    intro i k
    simp only [L, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    by_cases hki : k = i
    · subst hki; simp only [↓reduceIte]
      rw [inv_mul_cancel₀]
      exact Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr (hs.ne (Finset.ne_of_mem_erase hj).symm)
    · simp only [hki, ↓reduceIte]
      have hzero : ∏ j ∈ Finset.univ.erase i, (s k - s j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) (sub_self (s k))
      rw [hzero, mul_zero]
  have hL_deg : ∀ i, (L i).natDegree ≤ N := fun i =>
    (natDegree_C_mul_le _ _).trans <| (natDegree_prod_le _ _).trans <| le_of_eq <| by
      calc ∑ j ∈ Finset.univ.erase i, (X - C (s j)).natDegree
          = ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_congr rfl fun j _ => natDegree_X_sub_C (s j)
        _ = N := by simp [Finset.card_erase_of_mem]
  have hL_coeff : ∀ i, (L i).coeff N = (∏ j ∈ Finset.univ.erase i, (s i - s j))⁻¹ := by
    intro i
    have hmonic : (∏ j ∈ Finset.univ.erase i, (X - C (s j))).Monic :=
      monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (s j)
    have hdeg : (∏ j ∈ Finset.univ.erase i, (X - C (s j))).natDegree = N := by
      rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (s j))]
      simp [Finset.card_erase_of_mem]
    simp only [L, coeff_C_mul]
    have h1 := hmonic.coeff_natDegree
    rw [hdeg] at h1
    rw [h1, mul_one]
  let R : ℝ[X] := u - ∑ i : Fin (N + 1), C (u.eval (s i)) * L i
  have hR_eval : ∀ k, R.eval (s k) = 0 := by
    intro k
    have hsum : (∑ i : Fin (N + 1), C (u.eval (s i)) * L i).eval (s k) =
        ∑ i : Fin (N + 1), (C (u.eval (s i)) * L i).eval (s k) := by
      simpa only [coe_evalRingHom] using
        map_sum (evalRingHom (s k)) (fun i => C (u.eval (s i)) * L i) Finset.univ
    simp only [R, eval_sub, hsum, eval_mul, eval_C, hL_eval, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  have hR_deg : R.natDegree ≤ N :=
    (natDegree_sub_le _ _).trans <| max_le (le_of_lt hu) <| (natDegree_sum_le _ _).trans <| by
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le N, fun i _ => (natDegree_C_mul_le _ _).trans (hL_deg i)⟩
  have hR_zero : R = 0 := by
    by_contra hne
    have hle1 : (Finset.univ.image s).card ≤ R.natDegree := by
      have hcard : (Finset.univ.image s).card ≤ R.roots.toFinset.card := by
        refine Finset.card_le_card fun r hr => ?_
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
        exact hR_eval k
      exact hcard.trans ((Multiset.toFinset_card_le R.roots).trans (Polynomial.card_roots' R))
    rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin] at hle1
    omega
  have hcoeff0 : R.coeff N = 0 := by rw [hR_zero, coeff_zero]
  have hsum_coeff : (∑ i : Fin (N + 1), C (u.eval (s i)) * L i).coeff N =
      ∑ i : Fin (N + 1), (C (u.eval (s i)) * L i).coeff N := by
    simpa only [lcoeff_apply] using
      map_sum (lcoeff ℝ N) (fun i => C (u.eval (s i)) * L i) Finset.univ
  simp only [R, coeff_sub, hsum_coeff, coeff_C_mul, hL_coeff] at hcoeff0
  have huN : u.coeff N = 0 := coeff_eq_zero_of_natDegree_lt hu
  linarith

/-- Raw Lagrange dual weights supported on a finite set `S : Finset ℕ`:
`lagrangeDualOn S t = (∏ u ∈ S.erase t, (t - u))⁻¹` for `t ∈ S`, and `0` otherwise. -/
noncomputable def lagrangeDualOn (S : Finset ℕ) (t : ℕ) : ℝ :=
  if t ∈ S then (∏ u ∈ S.erase t, ((t : ℝ) - (u : ℝ)))⁻¹ else 0

lemma lagrangeDualOn_of_mem {S : Finset ℕ} {t : ℕ} (ht : t ∈ S) :
    lagrangeDualOn S t = (∏ u ∈ S.erase t, ((t : ℝ) - (u : ℝ)))⁻¹ := by
  simp [lagrangeDualOn, ht]

lemma lagrangeDualOn_of_not_mem {S : Finset ℕ} {t : ℕ} (ht : t ∉ S) :
    lagrangeDualOn S t = 0 := by
  simp [lagrangeDualOn, ht]

/-- **Orthogonality of `lagrangeDualOn`**: if `S : Finset ℕ` has `S.card ≥ D + 2`, then
`lagrangeDualOn S` is orthogonal to every univariate polynomial `u : ℝ[X]` of degree `≤ D`. -/
theorem lagrangeDualOn_sum_eval_eq_zero {S : Finset ℕ} {D : ℕ} (hcard : D + 2 ≤ S.card)
    (u : ℝ[X]) (hu : u.natDegree ≤ D) :
    ∑ t ∈ S, lagrangeDualOn S t * u.eval (t : ℝ) = 0 := by
  set N := S.card - 1
  have hS : S.card = N + 1 := by omega
  let e : Fin (N + 1) ↪o ℕ := S.orderEmbOfFin hS
  let s : Fin (N + 1) → ℝ := fun i => (e i : ℝ)
  have hs : Function.Injective s := fun a b hab => e.injective (Nat.cast_injective hab)
  have hzero := lagrange_fin_sum_eval_eq_zero s hs u (by omega)
  have hsum_eq : ∑ t ∈ S, lagrangeDualOn S t * u.eval (t : ℝ) =
      ∑ i : Fin (N + 1), u.eval (s i) * (∏ j ∈ Finset.univ.erase i, (s i - s j))⁻¹ := by
    have hbij : ∑ t ∈ S, lagrangeDualOn S t * u.eval (t : ℝ) =
        ∑ i : Fin (N + 1), lagrangeDualOn S (e i) * u.eval (s i) := by
      symm
      refine Finset.sum_bij (fun i _ => e i)
        (fun i _ => Finset.orderEmbOfFin_mem S hS i)
        (fun a _ b _ hab => e.injective hab)
        (fun t ht => by
          have hmem : t ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin S hS]; exact ht
          obtain ⟨i, rfl⟩ := hmem
          exact ⟨i, Finset.mem_univ i, rfl⟩)
        (fun i _ => rfl)
    rw [hbij]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lagrangeDualOn_of_mem (Finset.orderEmbOfFin_mem S hS i), mul_comm]
    congr 2
    symm
    refine Finset.prod_bij (fun j _ => e j)
      (fun j hj => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (e.injective h),
        Finset.orderEmbOfFin_mem S hS j⟩)
      (fun a _ b _ hab => e.injective hab)
      (fun w hw => by
        have hwS : w ∈ S := (Finset.mem_erase.mp hw).2
        have hne : w ≠ e i := (Finset.mem_erase.mp hw).1
        have hmem : w ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin S hS]; exact hwS
        obtain ⟨j, rfl⟩ := hmem
        exact ⟨j, Finset.mem_erase.mpr ⟨fun h => hne (congrArg e h), Finset.mem_univ j⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_eq, hzero]

/-! ### Quadratic grid helper -/

/-- The quadratic grid `{c * j^2 | 1 ≤ j ≤ d}`. -/
def sqGrid (c d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 d).image (fun j => c * j ^ 2)

lemma sqGrid_inj {c : ℕ} (hc : 1 ≤ c) : Function.Injective (fun j : ℕ => c * j ^ 2) := by
  intro a b hab
  have hsq : a ^ 2 = b ^ 2 := Nat.eq_of_mul_eq_mul_left (by omega) hab
  nlinarith

lemma card_sqGrid {c d : ℕ} (hc : 1 ≤ c) : (sqGrid c d).card = d := by
  rw [sqGrid, Finset.card_image_of_injective _ (sqGrid_inj hc), Nat.card_Icc]
  omega

lemma mem_sqGrid_iff {c d u : ℕ} :
    u ∈ sqGrid c d ↔ ∃ j ∈ Finset.Icc 1 d, c * j ^ 2 = u := by
  simp [sqGrid]

lemma sum_sqGrid {α : Type*} [AddCommMonoid α] {c d : ℕ} (hc : 1 ≤ c) (f : ℕ → α) :
    ∑ u ∈ sqGrid c d, f u = ∑ j ∈ Finset.Icc 1 d, f (c * j ^ 2) := by
  rw [sqGrid, Finset.sum_image (fun _ _ _ _ h => sqGrid_inj hc h)]

lemma prod_sqGrid_sub_ratio {c d : ℕ} (hc : 1 ≤ c) {a : ℕ} (hac : a < c) :
    1 - 2 * (a : ℝ) / (c : ℝ) ≤
      ∏ u ∈ sqGrid c d, (((u : ℝ) - (a : ℝ)) / (u : ℝ)) ∧
    ∏ u ∈ sqGrid c d, (((u : ℝ) - (a : ℝ)) / (u : ℝ)) ≤ 1 := by
  have hc_pos : 0 < c := by omega
  rw [sqGrid, Finset.prod_image (fun x _ y _ h => sqGrid_inj hc h)]
  have heq : ∀ j ∈ Finset.Icc 1 d,
      (((c * j ^ 2 : ℕ) : ℝ) - (a : ℝ)) / ((c * j ^ 2 : ℕ) : ℝ) =
        1 - (a : ℝ) / ((c : ℝ) * (j : ℝ) ^ 2) := by
    intro j hj
    have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hpos : (0 : ℝ) < (c : ℝ) * (j : ℝ) ^ 2 := by positivity
    push_cast
    field_simp [hpos.ne']
  rw [Finset.prod_congr rfl heq]
  have hf0 : ∀ j ∈ Finset.Icc 1 d, 0 ≤ (a : ℝ) / ((c : ℝ) * (j : ℝ) ^ 2) := fun _ _ => by positivity
  have hf1 : ∀ j ∈ Finset.Icc 1 d, (a : ℝ) / ((c : ℝ) * (j : ℝ) ^ 2) ≤ 1 := by
    intro j hj
    have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hsq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    have hac_r : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast hac.le
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    rw [div_le_one (by positivity)]
    nlinarith
  constructor
  · have hbern := prod_one_sub_ge_one_sub_sum (Finset.Icc 1 d)
      (fun j => (a : ℝ) / ((c : ℝ) * (j : ℝ) ^ 2)) hf0 hf1
    have hsum : ∑ j ∈ Finset.Icc 1 d, (a : ℝ) / ((c : ℝ) * (j : ℝ) ^ 2) ≤
        2 * (a : ℝ) / (c : ℝ) := by
      have hrew : ∑ j ∈ Finset.Icc 1 d, (a : ℝ) / ((c : ℝ) * (j : ℝ) ^ 2) =
          ((a : ℝ) / (c : ℝ)) * ∑ j ∈ Finset.Icc 1 d, ((j : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]
      have h2 := sum_inv_sq_Icc_le_two d
      have hmul := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (a : ℝ) / (c : ℝ) by positivity)
      have h2eq : (a : ℝ) / (c : ℝ) * 2 = 2 * (a : ℝ) / (c : ℝ) := by ring
      linarith
    linarith
  · calc ∏ j ∈ Finset.Icc 1 d, (1 - (a : ℝ) / ((c : ℝ) * (j : ℝ) ^ 2))
        ≤ ∏ _j ∈ Finset.Icc 1 d, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun j hj => by linarith [hf1 j hj])
            (fun j hj => by linarith [hf0 j hj])
      _ = 1 := Finset.prod_const_one

lemma prod_sqGrid_over_erase {c d j : ℕ} (hc : 1 ≤ c) (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    (∏ u ∈ sqGrid c d, (u : ℝ)) /
      (((c * j ^ 2 : ℕ) : ℝ) * ∏ u ∈ (sqGrid c d).erase (c * j ^ 2),
        |((c * j ^ 2 : ℕ) : ℝ) - (u : ℝ)|) =
      2 * ((d.factorial : ℝ) ^ 2) / (((d - j).factorial : ℝ) * ((d + j).factorial : ℝ)) := by
  have hnum : ∏ u ∈ sqGrid c d, (u : ℝ) = (c : ℝ) ^ d * (d.factorial : ℝ) ^ 2 := by
    rw [sqGrid, Finset.prod_image (fun x _ y _ h => sqGrid_inj hc h)]
    have hrew : ∀ i ∈ Finset.Icc 1 d, ((c * i ^ 2 : ℕ) : ℝ) = (c : ℝ) * (i : ℝ) ^ 2 := by
      intro i _; push_cast; rfl
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      show d + 1 - 1 = d by omega, Finset.prod_pow, prod_Icc_eq_factorial]
  have hden : ∏ u ∈ (sqGrid c d).erase (c * j ^ 2), |((c * j ^ 2 : ℕ) : ℝ) - (u : ℝ)| =
      (c : ℝ) ^ (d - 1) *
        (((d - j).factorial : ℝ) * ((d + j).factorial : ℝ) / (2 * (j : ℝ) ^ 2)) := by
    have herase : (sqGrid c d).erase (c * j ^ 2) =
        ((Finset.Icc 1 d).erase j).image (fun i => c * i ^ 2) := by
      ext u
      simp only [sqGrid, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, ⟨i, hi, rfl⟩⟩
        exact ⟨i, ⟨fun hij => hne (by rw [hij]), hi⟩, rfl⟩
      · rintro ⟨i, ⟨hne, hi⟩, rfl⟩
        exact ⟨fun h => hne (sqGrid_inj hc h), ⟨i, hi, rfl⟩⟩
    rw [herase, Finset.prod_image (fun x _ y _ h => sqGrid_inj hc h)]
    have hrew : ∀ i ∈ (Finset.Icc 1 d).erase j,
        |((c * j ^ 2 : ℕ) : ℝ) - ((c * i ^ 2 : ℕ) : ℝ)| =
          (c : ℝ) * |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| := by
      intro i _
      have hfactor : ((c * j ^ 2 : ℕ) : ℝ) - ((c * i ^ 2 : ℕ) : ℝ) =
          (c : ℝ) * ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) := by push_cast; ring
      rw [hfactor, abs_mul, abs_of_nonneg (Nat.cast_nonneg c)]
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hj1, hjd⟩), Nat.card_Icc,
      show d + 1 - 1 = d by omega, prod_sq_diff_Icc d j hj1 hjd]
  rw [hnum, hden]
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_pos : 1 ≤ d := le_trans hj1 hjd
  have hcpow : (c : ℝ) ^ d = (c : ℝ) * (c : ℝ) ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  have hfac1 : ((d - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((d + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  rw [hcpow]
  field_simp [hc_ne, hj_ne, hfac1, hfac2]

/-! ### Family A: One-sided OR dual on `{0, 1, B} ∪ {c j^2 | 1 ≤ j ≤ d}` -/

/-- Support set `{0, 1, B} ∪ {c * j^2 | 1 ≤ j ≤ d}` for Family A. -/
def familyASupport (B c d : ℕ) : Finset ℕ :=
  {0, 1, B} ∪ sqGrid c d

@[simp]
lemma zero_mem_familyASupport (B c d : ℕ) : 0 ∈ familyASupport B c d :=
  Finset.mem_union_left _ (by simp)

lemma familyASupport_card {B c d : ℕ} (hB : 2 ≤ B) (hc : 10 * B ≤ c) :
    (familyASupport B c d).card = d + 3 := by
  have hdisj : Disjoint ({0, 1, B} : Finset ℕ) (sqGrid c d) := by
    rw [Finset.disjoint_left]
    intro a ha hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hge : c ≤ c * j ^ 2 := Nat.le_mul_of_pos_right c (by positivity)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  rw [familyASupport, Finset.card_union_of_disjoint hdisj, card_sqGrid (by omega)]
  have h3 : ({0, 1, B} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  omega

lemma familyASupport_subset_range {B c d : ℕ} (hB : 2 ≤ B) (hc : 10 * B ≤ c) (hd : 1 ≤ d) :
    familyASupport B c d ⊆ Finset.range (c * d ^ 2 + 1) := by
  have hd_pos : 0 < d := by omega
  intro t ht
  rw [Finset.mem_range]
  rcases Finset.mem_union.mp ht with ha | hq
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    have h1 : c ≤ c * d ^ 2 := Nat.le_mul_of_pos_right c (by positivity)
    omega
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
    have hmul : c * j ^ 2 ≤ c * d ^ 2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hjd 2)
    omega

/-- Unnormalized Family A weights rescaled so `familyARaw B c d 0 = 1`. -/
private noncomputable def familyARaw (B c d : ℕ) (t : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (d + 2) * (B : ℝ) * ∏ u ∈ sqGrid c d, (u : ℝ)) *
    lagrangeDualOn (familyASupport B c d) t

/-- Normalized Family A dual polynomial on `ℕ`, supported on `familyASupport B c d`, with
$\ell_1$ norm `1` and `familyADual B c d 0 > 0`. -/
noncomputable def familyADual (B c d : ℕ) (t : ℕ) : ℝ :=
  (∑ u ∈ familyASupport B c d, |familyARaw B c d u|)⁻¹ * familyARaw B c d t

@[simp]
lemma familyADual_eq_zero_of_not_mem (B c d t : ℕ) (ht : t ∉ familyASupport B c d) :
    familyADual B c d t = 0 := by
  simp [familyADual, familyARaw, lagrangeDualOn_of_not_mem ht]

private lemma familyA_disj {B c d : ℕ} (hB : 20 ≤ B) (hc : 100 * B ≤ c) :
    Disjoint ({0, 1, B} : Finset ℕ) (sqGrid c d) := by
  rw [Finset.disjoint_left]
  intro a ha hq
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
  have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
  have hge : c ≤ c * j ^ 2 := Nat.le_mul_of_pos_right c (by positivity)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha; omega

private lemma familyARaw_zero {B c d : ℕ} (hB : 20 ≤ B) (hc : 100 * B ≤ c) :
    familyARaw B c d 0 = 1 := by
  have hc_pos : 0 < c := by omega
  have hdisj := familyA_disj (d := d) hB hc
  have h0S : 0 ∈ familyASupport B c d := Finset.mem_union_left _ (by simp)
  rw [familyARaw, lagrangeDualOn_of_mem h0S]
  have herase : (familyASupport B c d).erase 0 = ({1, B} : Finset ℕ) ∪ sqGrid c d := by
    ext u; simp only [familyASupport, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hne, (rfl | rfl | rfl) | hq⟩
      · exact absurd rfl hne
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hq
    · rintro ((rfl | rfl) | hq)
      · exact ⟨by omega, Or.inl (Or.inr (Or.inl rfl))⟩
      · exact ⟨by omega, Or.inl (Or.inr (Or.inr rfl))⟩
      · exact ⟨fun h => Finset.disjoint_left.mp hdisj (by simp) (h ▸ hq), Or.inr hq⟩
  have hdisj1 : Disjoint ({1, B} : Finset ℕ) (sqGrid c d) :=
    Finset.disjoint_of_subset_left (by intro x hx; simp at hx ⊢; tauto) hdisj
  rw [herase, Finset.prod_union hdisj1, Finset.prod_pair (by omega : 1 ≠ B)]
  have hP_pos : 0 < ∏ u ∈ sqGrid c d, (u : ℝ) := Finset.prod_pos fun u hu => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
    positivity
  have hq_prod : ∏ u ∈ sqGrid c d, ((0 : ℝ) - (u : ℝ)) =
      (-1 : ℝ) ^ d * ∏ u ∈ sqGrid c d, (u : ℝ) := by
    have h1 : ∀ u ∈ sqGrid c d, ((0 : ℝ) - (u : ℝ)) = (-1 : ℝ) * (u : ℝ) := fun _ _ => by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
      card_sqGrid (by omega)]
  simp only [Nat.cast_zero, Nat.cast_one, hq_prod]
  have hden : (0 - 1) * (0 - (B : ℝ)) * ((-1 : ℝ) ^ d * ∏ u ∈ sqGrid c d, (u : ℝ)) =
      (-1 : ℝ) ^ (d + 2) * (B : ℝ) * ∏ u ∈ sqGrid c d, (u : ℝ) := by
    rw [pow_add]; norm_num; ring
  rw [hden, mul_inv_cancel₀]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (by omega))) hP_pos.ne'

private lemma familyARaw_one_neg {B c d : ℕ} (hB : 20 ≤ B) (hc : 100 * B ≤ c) :
    familyARaw B c d 1 < 0 := by
  have hc_pos : 0 < c := by omega
  have hdisj := familyA_disj (d := d) hB hc
  have h1S : 1 ∈ familyASupport B c d := Finset.mem_union_left _ (by simp)
  rw [familyARaw, lagrangeDualOn_of_mem h1S]
  have herase : (familyASupport B c d).erase 1 = ({0, B} : Finset ℕ) ∪ sqGrid c d := by
    ext u; simp only [familyASupport, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hne, (rfl | rfl | rfl) | hq⟩
      · exact Or.inl (Or.inl rfl)
      · exact absurd rfl hne
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hq
    · rintro ((rfl | rfl) | hq)
      · exact ⟨by omega, Or.inl (Or.inl rfl)⟩
      · exact ⟨by omega, Or.inl (Or.inr (Or.inr rfl))⟩
      · exact ⟨fun h => Finset.disjoint_left.mp hdisj (by simp) (h ▸ hq), Or.inr hq⟩
  have hdisj1 : Disjoint ({0, B} : Finset ℕ) (sqGrid c d) :=
    Finset.disjoint_of_subset_left (by intro x hx; simp at hx ⊢; tauto) hdisj
  rw [herase, Finset.prod_union hdisj1, Finset.prod_pair (by omega : 0 ≠ B)]
  simp only [Nat.cast_one, Nat.cast_zero, sub_zero, one_mul]
  have hq_prod : ∏ u ∈ sqGrid c d, ((1 : ℝ) - (u : ℝ)) =
      (-1 : ℝ) ^ d * ∏ u ∈ sqGrid c d, ((u : ℝ) - 1) := by
    have h1 : ∀ u ∈ sqGrid c d, ((1 : ℝ) - (u : ℝ)) = (-1 : ℝ) * ((u : ℝ) - 1) := fun _ _ => by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
      card_sqGrid (by omega)]
  rw [hq_prod]
  have hP_pos : 0 < ∏ u ∈ sqGrid c d, (u : ℝ) := Finset.prod_pos fun u hu => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
    positivity
  have hprod_pos : 0 < ∏ u ∈ sqGrid c d, ((u : ℝ) - 1) := Finset.prod_pos fun u hu => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hge : 2 ≤ c * j ^ 2 := by
      have : c ≤ c * j ^ 2 := Nat.le_mul_of_pos_right c (by positivity); omega
    have : (2 : ℝ) ≤ ((c * j ^ 2 : ℕ) : ℝ) := by exact_mod_cast hge
    linarith
  have hB20 : (20 : ℝ) ≤ B := by exact_mod_cast hB
  have hsign : (-1 : ℝ) ^ (d + 2) = (-1 : ℝ) ^ d := by rw [pow_add]; norm_num
  rw [hsign]
  have hneg1 : (-1 : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  have hrew : ((-1 : ℝ) ^ d * (B : ℝ) * ∏ u ∈ sqGrid c d, (u : ℝ)) *
      ((1 - (B : ℝ)) * ((-1 : ℝ) ^ d * ∏ u ∈ sqGrid c d, ((u : ℝ) - 1)))⁻¹ =
      -((B : ℝ) * (∏ u ∈ sqGrid c d, (u : ℝ)) /
        (((B : ℝ) - 1) * ∏ u ∈ sqGrid c d, ((u : ℝ) - 1))) := by
    field_simp [hneg1, (show 1 - (B : ℝ) ≠ 0 by linarith), (show (B : ℝ) - 1 ≠ 0 by linarith),
      hprod_pos.ne']
    ring
  rw [hrew]
  exact neg_lt_zero.mpr (div_pos (mul_pos (by linarith) hP_pos) (mul_pos (by linarith) hprod_pos))

private lemma familyARaw_B {B c d : ℕ} (hB : 20 ≤ B) (hc : 100 * B ≤ c) :
    0 < familyARaw B c d B ∧ familyARaw B c d B ≤ (11 / 10 : ℝ) / (B : ℝ) := by
  have hc_pos : 0 < c := by omega
  have hdisj := familyA_disj (d := d) hB hc
  have hBS : B ∈ familyASupport B c d := Finset.mem_union_left _ (by simp)
  rw [familyARaw, lagrangeDualOn_of_mem hBS]
  have herase : (familyASupport B c d).erase B = ({0, 1} : Finset ℕ) ∪ sqGrid c d := by
    ext u; simp only [familyASupport, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hne, (rfl | rfl | rfl) | hq⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact absurd rfl hne
      · exact Or.inr hq
    · rintro ((rfl | rfl) | hq)
      · exact ⟨by omega, Or.inl (Or.inl rfl)⟩
      · exact ⟨by omega, Or.inl (Or.inr (Or.inl rfl))⟩
      · exact ⟨fun h => Finset.disjoint_left.mp hdisj (by simp) (h ▸ hq), Or.inr hq⟩
  have hdisj1 : Disjoint ({0, 1} : Finset ℕ) (sqGrid c d) :=
    Finset.disjoint_of_subset_left (by intro x hx; simp at hx ⊢; tauto) hdisj
  rw [herase, Finset.prod_union hdisj1, Finset.prod_pair (by omega : 0 ≠ 1)]
  have hq_prod : ∏ u ∈ sqGrid c d, ((B : ℝ) - (u : ℝ)) =
      (-1 : ℝ) ^ d * ∏ u ∈ sqGrid c d, ((u : ℝ) - (B : ℝ)) := by
    have h1 : ∀ u ∈ sqGrid c d, ((B : ℝ) - (u : ℝ)) = (-1 : ℝ) * ((u : ℝ) - (B : ℝ)) :=
      fun _ _ => by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
      card_sqGrid (by omega)]
  rw [hq_prod]
  set P : ℝ := ∏ u ∈ sqGrid c d, (u : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun u hu => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
    positivity
  have hratio := prod_sqGrid_sub_ratio (d := d) (by omega : 1 ≤ c) (by omega : B < c)
  have hratio_ge : (49 / 50 : ℝ) ≤ ∏ u ∈ sqGrid c d, (((u : ℝ) - (B : ℝ)) / (u : ℝ)) := by
    have hBc : 2 * (B : ℝ) / (c : ℝ) ≤ 1 / 50 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 100 * (B : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    linarith [hratio.1]
  have hratio_eq : (∏ u ∈ sqGrid c d, ((u : ℝ) - (B : ℝ))) / P =
      ∏ u ∈ sqGrid c d, (((u : ℝ) - (B : ℝ)) / (u : ℝ)) := by
    simp only [P, Finset.prod_div_distrib]
  have hprod_pos : 0 < ∏ u ∈ sqGrid c d, ((u : ℝ) - (B : ℝ)) :=
    (div_pos_iff_of_pos_right hP_pos).mp (by rw [hratio_eq]; linarith)
  have hB20 : (20 : ℝ) ≤ B := by exact_mod_cast hB
  have hval : ((-1 : ℝ) ^ (d + 2) * (B : ℝ) * P) *
      (((B : ℝ) - ((0 : ℕ) : ℝ)) * ((B : ℝ) - ((1 : ℕ) : ℝ)) *
        ((-1 : ℝ) ^ d * ∏ u ∈ sqGrid c d, ((u : ℝ) - (B : ℝ))))⁻¹ =
      (((B : ℝ) - 1) * (∏ u ∈ sqGrid c d, (((u : ℝ) - (B : ℝ)) / (u : ℝ))))⁻¹ := by
    have hsign : (-1 : ℝ) ^ (d + 2) = (-1 : ℝ) ^ d := by rw [pow_add]; norm_num
    have hBne : (B : ℝ) ≠ 0 := by linarith
    have hBm1 : (B : ℝ) - 1 ≠ 0 := by linarith
    have hneg1 : (-1 : ℝ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hsign, ← hratio_eq]
    simp only [Nat.cast_zero, Nat.cast_one, sub_zero]
    field_simp [hBne, hBm1, hneg1, hP_pos.ne', hprod_pos.ne']
  rw [hval]
  constructor
  · exact inv_pos.mpr (mul_pos (by linarith) (by linarith))
  · rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
    nlinarith

private lemma familyARaw_grid_bound {B c d j : ℕ} (hB : 20 ≤ B) (hc : 100 * B ≤ c)
    (hd : 1 ≤ d) (hj : j ∈ Finset.Icc 1 d) :
    |familyARaw B c d (c * j ^ 2)| ≤
      3 * (B : ℝ) / ((c : ℝ) ^ 2 * (j : ℝ) ^ 4) * Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) := by
  have hc_pos : 0 < c := by omega
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
  have hj_pos : 0 < j := by omega
  have hdisj := familyA_disj (d := d) hB hc
  have hqS : c * j ^ 2 ∈ familyASupport B c d :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  set P : ℝ := ∏ u ∈ sqGrid c d, (u : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun u hu => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    have hi_pos : 0 < i := by have := (Finset.mem_Icc.mp hi).1; omega
    positivity
  rw [familyARaw, lagrangeDualOn_of_mem hqS, abs_mul, abs_mul, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg B), abs_of_pos hP_pos,
    abs_inv, Finset.abs_prod]
  have herase : (familyASupport B c d).erase (c * j ^ 2) =
      ({0, 1, B} : Finset ℕ) ∪ (sqGrid c d).erase (c * j ^ 2) := by
    ext u; simp only [familyASupport, Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hne, ha | hq⟩
      · exact Or.inl ha
      · exact Or.inr ⟨hne, hq⟩
    · rintro (ha | ⟨hne, hq⟩)
      · exact ⟨fun heq => Finset.disjoint_left.mp hdisj ha
          (heq ▸ Finset.mem_image.mpr ⟨j, hj, rfl⟩), Or.inl ha⟩
      · exact ⟨hne, Or.inr hq⟩
  have hdisj1 : Disjoint ({0, 1, B} : Finset ℕ) ((sqGrid c d).erase (c * j ^ 2)) :=
    Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdisj
  rw [herase, Finset.prod_union hdisj1]
  have h3 : ∏ u ∈ ({0, 1, B} : Finset ℕ), |((c * j ^ 2 : ℕ) : ℝ) - (u : ℝ)| =
      ((c * j ^ 2 : ℕ) : ℝ) * (((c * j ^ 2 : ℕ) : ℝ) - 1) * (((c * j ^ 2 : ℕ) : ℝ) - (B : ℝ)) := by
    rw [Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega : 1 ≠ B)]
    have hcj_ge : (B : ℝ) ≤ ((c * j ^ 2 : ℕ) : ℝ) := by
      have : c ≤ c * j ^ 2 := Nat.le_mul_of_pos_right c (by positivity)
      exact_mod_cast (show B ≤ c * j ^ 2 by omega)
    have hB20 : (20 : ℝ) ≤ B := by exact_mod_cast hB
    simp only [Nat.cast_zero, Nat.cast_one, sub_zero,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ ((c * j ^ 2 : ℕ) : ℝ)),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ ((c * j ^ 2 : ℕ) : ℝ) - 1),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ ((c * j ^ 2 : ℕ) : ℝ) - (B : ℝ))]
    ring
  rw [h3]
  have hcj_geB : (99 / 100 : ℝ) * ((c : ℝ) * (j : ℝ) ^ 2) ≤ ((c * j ^ 2 : ℕ) : ℝ) - (B : ℝ) := by
    have h1 : 100 * (B : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hsq : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    push_cast; nlinarith
  have hcj_ge1 : (99 / 100 : ℝ) * ((c : ℝ) * (j : ℝ) ^ 2) ≤ ((c * j ^ 2 : ℕ) : ℝ) - 1 := by
    have hB20 : (20 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hprod_ne : ∏ u ∈ (sqGrid c d).erase (c * j ^ 2),
      |((c * j ^ 2 : ℕ) : ℝ) - (u : ℝ)| ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu =>
      abs_ne_zero.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne (Finset.mem_erase.mp hu).1.symm))
  have hden_pos1 : 0 < ((c * j ^ 2 : ℕ) : ℝ) - 1 :=
    lt_of_lt_of_le (by positivity) hcj_ge1
  have hden_posB : 0 < ((c * j ^ 2 : ℕ) : ℝ) - (B : ℝ) :=
    lt_of_lt_of_le (by positivity) hcj_geB
  have hrew : (B : ℝ) * P *
      (((c * j ^ 2 : ℕ) : ℝ) * (((c * j ^ 2 : ℕ) : ℝ) - 1) * (((c * j ^ 2 : ℕ) : ℝ) - (B : ℝ)) *
        ∏ u ∈ (sqGrid c d).erase (c * j ^ 2), |((c * j ^ 2 : ℕ) : ℝ) - (u : ℝ)|)⁻¹ =
      (B : ℝ) / ((((c * j ^ 2 : ℕ) : ℝ) - 1) * (((c * j ^ 2 : ℕ) : ℝ) - (B : ℝ))) *
        (P / (((c * j ^ 2 : ℕ) : ℝ) *
          ∏ u ∈ (sqGrid c d).erase (c * j ^ 2), |((c * j ^ 2 : ℕ) : ℝ) - (u : ℝ)|)) := by
    have hcj_ne : ((c * j ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    field_simp [hden_pos1.ne', hden_posB.ne', hcj_ne, hprod_ne]
  rw [hrew, prod_sqGrid_over_erase (c := c) (d := d) (j := j) (by omega) hj1 hjd]
  have hpart1 : (B : ℝ) / ((((c * j ^ 2 : ℕ) : ℝ) - 1) * (((c * j ^ 2 : ℕ) : ℝ) - (B : ℝ))) ≤
      (3 / 2 : ℝ) * (B : ℝ) / ((c : ℝ) ^ 2 * (j : ℝ) ^ 4) := by
    have hden_le : (99 / 100 : ℝ) ^ 2 * ((c : ℝ) ^ 2 * (j : ℝ) ^ 4) ≤
        (((c * j ^ 2 : ℕ) : ℝ) - 1) * (((c * j ^ 2 : ℕ) : ℝ) - (B : ℝ)) := by
      have hmul := mul_le_mul hcj_ge1 hcj_geB (by positivity) hden_pos1.le
      linarith [show ((99 / 100 : ℝ) * ((c : ℝ) * (j : ℝ) ^ 2)) *
          ((99 / 100 : ℝ) * ((c : ℝ) * (j : ℝ) ^ 2)) =
          (99 / 100 : ℝ) ^ 2 * ((c : ℝ) ^ 2 * (j : ℝ) ^ 4) by ring]
    rw [div_le_div_iff₀ (mul_pos hden_pos1 hden_posB) (by positivity)]
    have hcoef : (1 : ℝ) ≤ (3 / 2 : ℝ) * (99 / 100 : ℝ) ^ 2 := by norm_num
    have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hcj_nn : (0 : ℝ) ≤ (c : ℝ) ^ 2 * (j : ℝ) ^ 4 := by positivity
    have h1 : (B : ℝ) * ((c : ℝ) ^ 2 * (j : ℝ) ^ 4) ≤
        ((3 / 2 : ℝ) * (99 / 100 : ℝ) ^ 2) * ((B : ℝ) * ((c : ℝ) ^ 2 * (j : ℝ) ^ 4)) := by
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left hden_le (show 0 ≤ (3 / 2 : ℝ) * (B : ℝ) by positivity)
    linarith
  have hpart2 : 2 * ((d.factorial : ℝ) ^ 2) /
      (((d - j).factorial : ℝ) * ((d + j).factorial : ℝ)) ≤
      2 * Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (factorial_sq_div_le_exp hd hjd) (by norm_num)
  calc (B : ℝ) / ((((c * j ^ 2 : ℕ) : ℝ) - 1) * (((c * j ^ 2 : ℕ) : ℝ) - (B : ℝ))) *
        (2 * ((d.factorial : ℝ) ^ 2) / (((d - j).factorial : ℝ) * ((d + j).factorial : ℝ)))
      ≤ ((3 / 2 : ℝ) * (B : ℝ) / ((c : ℝ) ^ 2 * (j : ℝ) ^ 4)) *
          (2 * Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ))))) :=
        mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
    _ = 3 * (B : ℝ) / ((c : ℝ) ^ 2 * (j : ℝ) ^ 4) * Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) := by
        ring

private lemma familyARaw_grid_sums {B c d : ℕ} (hB : 20 ≤ B) (hc : 100 * B ≤ c) (hd : 1 ≤ d) :
    let lam : ℝ := 1 / (4 * (c : ℝ) * (d : ℝ))
    (∑ u ∈ sqGrid c d, |familyARaw B c d u| ≤ 6 * (B : ℝ) / (c : ℝ) ^ 2) ∧
    (∑ u ∈ sqGrid c d, |familyARaw B c d u| * (Real.exp (lam * (u : ℝ)) - 1) ≤
      (6 * (B : ℝ) / (c : ℝ)) * lam) := by
  intro lam
  have hc_pos : 0 < c := by omega
  have hd_pos : 0 < d := by omega
  constructor
  · rw [sqGrid, Finset.sum_image (fun x _ y _ h => sqGrid_inj (by omega) h)]
    calc ∑ j ∈ Finset.Icc 1 d, |familyARaw B c d (c * j ^ 2)|
        ≤ ∑ j ∈ Finset.Icc 1 d, 3 * (B : ℝ) / (c : ℝ) ^ 2 * ((j : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hq := familyARaw_grid_bound hB hc hd hj
          have hexp1 : Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          have hj4 : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 4 := pow_le_pow_right₀ hj1 (by norm_num)
          have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
          have hinv : ((j : ℝ) ^ 4)⁻¹ ≤ ((j : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hj4
          have hrew : 3 * (B : ℝ) / ((c : ℝ) ^ 2 * (j : ℝ) ^ 4) =
              3 * (B : ℝ) / (c : ℝ) ^ 2 * ((j : ℝ) ^ 4)⁻¹ := by ring
          calc |familyARaw B c d (c * j ^ 2)|
              ≤ 3 * (B : ℝ) / ((c : ℝ) ^ 2 * (j : ℝ) ^ 4) * 1 :=
                hq.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
            _ = 3 * (B : ℝ) / (c : ℝ) ^ 2 * ((j : ℝ) ^ 4)⁻¹ := by rw [mul_one, hrew]
            _ ≤ 3 * (B : ℝ) / (c : ℝ) ^ 2 * ((j : ℝ) ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 3 * (B : ℝ) / (c : ℝ) ^ 2 * ∑ j ∈ Finset.Icc 1 d, ((j : ℝ) ^ 2)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * (B : ℝ) / (c : ℝ) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two d) (by positivity)
      _ = 6 * (B : ℝ) / (c : ℝ) ^ 2 := by ring
  · rw [sqGrid, Finset.sum_image (fun x _ y _ h => sqGrid_inj (by omega) h)]
    have hterm : ∀ j ∈ Finset.Icc 1 d,
        |familyARaw B c d (c * j ^ 2)| * (Real.exp (lam * ((c * j ^ 2 : ℕ) : ℝ)) - 1) ≤
          (3 * (B : ℝ) / (c : ℝ)) * lam * ((j : ℝ) ^ 2)⁻¹ := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hq := familyARaw_grid_bound hB hc hd hj
      have harg : lam * ((c * j ^ 2 : ℕ) : ℝ) = (j : ℝ) ^ 2 / (4 * (d : ℝ)) := by
        have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [lam]; push_cast; field_simp [hc_ne]
      have hexp_mul : Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) *
          (Real.exp (lam * ((c * j ^ 2 : ℕ) : ℝ)) - 1) ≤ (j : ℝ) ^ 2 / (4 * (d : ℝ)) := by
        rw [harg]
        have h1 := exp_sub_one_le_mul_exp (x := (j : ℝ) ^ 2 / (4 * (d : ℝ)))
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))))
        have h3 : Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) *
            ((j : ℝ) ^ 2 / (4 * (d : ℝ)) * Real.exp ((j : ℝ) ^ 2 / (4 * (d : ℝ)))) =
            ((j : ℝ) ^ 2 / (4 * (d : ℝ))) * Real.exp (-((j : ℝ) ^ 2 / (4 * (d : ℝ)))) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        have h4 : Real.exp (-((j : ℝ) ^ 2 / (4 * (d : ℝ)))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have h5 := mul_le_mul_of_nonneg_left h4
          (show 0 ≤ (j : ℝ) ^ 2 / (4 * (d : ℝ)) by positivity)
        linarith
      have hnn_e : 0 ≤ Real.exp (lam * ((c * j ^ 2 : ℕ) : ℝ)) - 1 := by
        linarith [Real.one_le_exp (show 0 ≤ lam * ((c * j ^ 2 : ℕ) : ℝ) by positivity)]
      calc |familyARaw B c d (c * j ^ 2)| * (Real.exp (lam * ((c * j ^ 2 : ℕ) : ℝ)) - 1)
          ≤ (3 * (B : ℝ) / ((c : ℝ) ^ 2 * (j : ℝ) ^ 4) *
              Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ))))) *
              (Real.exp (lam * ((c * j ^ 2 : ℕ) : ℝ)) - 1) :=
            mul_le_mul_of_nonneg_right hq hnn_e
        _ = 3 * (B : ℝ) / ((c : ℝ) ^ 2 * (j : ℝ) ^ 4) *
              (Real.exp (-((j : ℝ) ^ 2 / (2 * (d : ℝ)))) *
                (Real.exp (lam * ((c * j ^ 2 : ℕ) : ℝ)) - 1)) := by ring
        _ ≤ 3 * (B : ℝ) / ((c : ℝ) ^ 2 * (j : ℝ) ^ 4) * ((j : ℝ) ^ 2 / (4 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_mul (by positivity)
        _ = (3 * (B : ℝ) / (c : ℝ)) * lam * ((j : ℝ) ^ 2)⁻¹ := by
            have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            simp only [lam]; field_simp [hj_ne, hc_ne, hd_ne]
    calc ∑ j ∈ Finset.Icc 1 d,
          |familyARaw B c d (c * j ^ 2)| * (Real.exp (lam * ((c * j ^ 2 : ℕ) : ℝ)) - 1)
        ≤ ∑ j ∈ Finset.Icc 1 d, (3 * (B : ℝ) / (c : ℝ)) * lam * ((j : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = (3 * (B : ℝ) / (c : ℝ)) * lam * ∑ j ∈ Finset.Icc 1 d, ((j : ℝ) ^ 2)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (3 * (B : ℝ) / (c : ℝ)) * lam * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two d) (by positivity)
      _ = (6 * (B : ℝ) / (c : ℝ)) * lam := by ring

private lemma familyADual_mgf_pos {B c d : ℕ} (hB : 20 ≤ B) (hc : 100 * B ≤ c) (hd : 1 ≤ d)
    (hω_pos_sum : ∑ t ∈ familyASupport B c d with 0 < familyADual B c d t,
      familyADual B c d t = 1 / 2)
    (hL_pos : 0 < ∑ u ∈ familyASupport B c d, |familyARaw B c d u|)
    (h2L : 2 / (∑ u ∈ familyASupport B c d, |familyARaw B c d u|) ≤ 1)
    (hsub : (familyASupport B c d).filter (fun t => 1 ≤ t ∧ 0 < familyADual B c d t) ⊆
      insert B (sqGrid c d)) :
    let S := familyASupport B c d
    let ω := familyADual B c d
    let lam : ℝ := 1 / (4 * (c : ℝ) * (d : ℝ))
    2 * ∑ t ∈ S with 0 < ω t, ω t * Real.exp (lam * (t : ℝ)) ≤ Real.exp ((4 / 3 : ℝ) * lam) := by
  intro S ω lam
  have hB_pos : 0 < B := by omega
  have hc_pos : 0 < c := by omega
  have hd_pos : 0 < d := by omega
  have hdisj := familyA_disj (d := d) hB hc
  have hrawB := familyARaw_B (d := d) hB hc
  have hgrid_mgf := (familyARaw_grid_sums hB hc hd).2
  set L : ℝ := ∑ u ∈ S, |familyARaw B c d u|
  have hω_eq : ∀ t, ω t = L⁻¹ * familyARaw B c d t := fun _ => rfl
  have hBc_le : 6 * (B : ℝ) / (c : ℝ) ≤ 6 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 100 * (B : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  have hdiff : 2 * ∑ t ∈ S with 0 < ω t, ω t * Real.exp (lam * (t : ℝ)) - 1 =
      2 * ∑ t ∈ S with 0 < ω t, ω t * (Real.exp (lam * (t : ℝ)) - 1) := by
    have h1 : 2 * ∑ t ∈ S with 0 < ω t, ω t = 1 := by linarith
    calc 2 * ∑ t ∈ S with 0 < ω t, ω t * Real.exp (lam * (t : ℝ)) - 1
        = 2 * ∑ t ∈ S with 0 < ω t, ω t * Real.exp (lam * (t : ℝ)) -
            2 * ∑ t ∈ S with 0 < ω t, ω t := by rw [h1]
      _ = 2 * ∑ t ∈ S with 0 < ω t, ω t * (Real.exp (lam * (t : ℝ)) - 1) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun t _ => by ring
  have hdrop0 : ∑ t ∈ S with 0 < ω t, ω t * (Real.exp (lam * (t : ℝ)) - 1) =
      ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t, ω t * (Real.exp (lam * (t : ℝ)) - 1) := by
    symm
    refine Finset.sum_subset (fun t ht => by
      simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.2⟩) fun t ht hnot => ?_
    have ht0 : t = 0 := by
      simp only [Finset.mem_filter] at ht hnot
      have : ¬ 1 ≤ t := fun h1 => hnot ⟨ht.1, h1, ht.2⟩
      omega
    subst ht0; simp
  have hrew : 2 * ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t, ω t * (Real.exp (lam * (t : ℝ)) - 1) =
      (2 / L) * ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t,
        |familyARaw B c d t| * (Real.exp (lam * (t : ℝ)) - 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htpos : 0 < ω t := (Finset.mem_filter.mp ht).2.2
    rw [hω_eq t] at htpos ⊢
    have hraw_pos : 0 < familyARaw B c d t := (pos_iff_pos_of_mul_pos htpos).mp (inv_pos.mpr hL_pos)
    rw [abs_of_pos hraw_pos]; ring
  have hsum_le : ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t,
        |familyARaw B c d t| * (Real.exp (lam * (t : ℝ)) - 1) ≤
      familyARaw B c d B * (Real.exp (lam * (B : ℝ)) - 1) +
        ∑ u ∈ sqGrid c d, |familyARaw B c d u| * (Real.exp (lam * (u : ℝ)) - 1) := by
    calc ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t, |familyARaw B c d t| * (Real.exp (lam * (t : ℝ)) - 1)
        ≤ ∑ t ∈ insert B (sqGrid c d), |familyARaw B c d t| * (Real.exp (lam * (t : ℝ)) - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ =>
            mul_nonneg (abs_nonneg _) (by linarith [Real.one_le_exp (show 0 ≤ lam * (t : ℝ) by
              positivity)])
      _ = |familyARaw B c d B| * (Real.exp (lam * (B : ℝ)) - 1) +
            ∑ u ∈ sqGrid c d, |familyARaw B c d u| * (Real.exp (lam * (u : ℝ)) - 1) :=
          Finset.sum_insert (Finset.disjoint_left.mp hdisj (by simp))
      _ = _ := by rw [abs_of_pos hrawB.1]
  have hlamB_small : lam * (B : ℝ) ≤ 1 / 20 := by
    have h1 : 100 * (B : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simp only [lam]
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have htermB : familyARaw B c d B * (Real.exp (lam * (B : ℝ)) - 1) ≤ (6 / 5 : ℝ) * lam := by
    have hexpB : Real.exp (lam * (B : ℝ)) - 1 ≤ (20 / 19 : ℝ) * (lam * (B : ℝ)) := by
      have h1 := exp_sub_one_le_div (x := lam * (B : ℝ)) (by linarith)
      have h2 : lam * (B : ℝ) / (1 - lam * (B : ℝ)) ≤ (20 / 19 : ℝ) * (lam * (B : ℝ)) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [show 0 ≤ lam * (B : ℝ) by positivity]
      linarith
    have hnn : 0 ≤ Real.exp (lam * (B : ℝ)) - 1 := by
      linarith [Real.one_le_exp (show 0 ≤ lam * (B : ℝ) by positivity)]
    calc familyARaw B c d B * (Real.exp (lam * (B : ℝ)) - 1)
        ≤ ((11 / 10 : ℝ) / (B : ℝ)) * ((20 / 19 : ℝ) * (lam * (B : ℝ))) :=
          mul_le_mul hrawB.2 hexpB hnn (by positivity)
      _ = (22 / 19 : ℝ) * lam := by
          have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hBne]; ring
      _ ≤ (6 / 5 : ℝ) * lam := by linarith [show (0 : ℝ) ≤ lam by positivity]
  have hbound : 2 * ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t, ω t * (Real.exp (lam * (t : ℝ)) - 1) ≤
      (4 / 3 : ℝ) * lam := by
    rw [hrew]
    calc (2 / L) * ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t,
            |familyARaw B c d t| * (Real.exp (lam * (t : ℝ)) - 1)
        ≤ 1 * (familyARaw B c d B * (Real.exp (lam * (B : ℝ)) - 1) +
            ∑ u ∈ sqGrid c d, |familyARaw B c d u| * (Real.exp (lam * (u : ℝ)) - 1)) :=
          mul_le_mul h2L hsum_le (Finset.sum_nonneg fun t _ =>
            mul_nonneg (abs_nonneg _) (by linarith [Real.one_le_exp (show 0 ≤ lam * (t : ℝ) by
              positivity)])) zero_le_one
      _ ≤ (6 / 5 : ℝ) * lam + (6 / 100 : ℝ) * lam := by
          rw [one_mul]
          have h3 := mul_le_mul_of_nonneg_right hBc_le (show 0 ≤ lam by positivity)
          linarith [htermB, hgrid_mgf]
      _ ≤ (4 / 3 : ℝ) * lam := by linarith [show (0 : ℝ) ≤ lam by positivity]
  linarith [hdiff, hdrop0, hbound, Real.add_one_le_exp ((4 / 3 : ℝ) * lam)]

private lemma familyADual_mgf_neg {B c d : ℕ} (hB : 20 ≤ B) (hc : 100 * B ≤ c) (hd : 1 ≤ d)
    (hω_neg_sum : ∑ t ∈ familyASupport B c d with familyADual B c d t < 0,
      |familyADual B c d t| = 1 / 2)
    (hL_pos : 0 < ∑ u ∈ familyASupport B c d, |familyARaw B c d u|)
    (h2L : 2 / (∑ u ∈ familyASupport B c d, |familyARaw B c d u|) ≤ 1)
    (hω0 : 0 < familyADual B c d 0) (hω1_neg : familyADual B c d 1 < 0)
    (hωB_pos : 0 < familyADual B c d B) :
    let S := familyASupport B c d
    let ω := familyADual B c d
    let lam : ℝ := 1 / (4 * (c : ℝ) * (d : ℝ))
    2 * ∑ t ∈ S with ω t < 0, |ω t| * Real.exp (lam * (t : ℝ)) ≤ Real.exp ((4 / 3 : ℝ) * lam) := by
  intro S ω lam
  have hB_pos : 0 < B := by omega
  have hc_pos : 0 < c := by omega
  have hd_pos : 0 < d := by omega
  have hgrid_mgf := (familyARaw_grid_sums hB hc hd).2
  set L : ℝ := ∑ u ∈ S, |familyARaw B c d u|
  have hω_eq : ∀ t, ω t = L⁻¹ * familyARaw B c d t := fun _ => rfl
  have hBc_le : 6 * (B : ℝ) / (c : ℝ) ≤ 6 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 100 * (B : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  have hdiff : 2 * ∑ t ∈ S with ω t < 0, |ω t| * Real.exp (lam * (t : ℝ)) - 1 =
      2 * ∑ t ∈ S with ω t < 0, |ω t| * (Real.exp (lam * (t : ℝ)) - 1) := by
    have h1 : 2 * ∑ t ∈ S with ω t < 0, |ω t| = 1 := by linarith
    calc 2 * ∑ t ∈ S with ω t < 0, |ω t| * Real.exp (lam * (t : ℝ)) - 1
        = 2 * ∑ t ∈ S with ω t < 0, |ω t| * Real.exp (lam * (t : ℝ)) -
            2 * ∑ t ∈ S with ω t < 0, |ω t| := by rw [h1]
      _ = 2 * ∑ t ∈ S with ω t < 0, |ω t| * (Real.exp (lam * (t : ℝ)) - 1) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun t _ => by ring
  have h1_mem : 1 ∈ S.filter (fun t => ω t < 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), hω1_neg⟩
  have h2ω1 : 2 * |ω 1| ≤ 1 := by
    have hle : |ω 1| ≤ ∑ t ∈ S with ω t < 0, |ω t| :=
      Finset.single_le_sum (f := fun t => |ω t|) (fun _ _ => abs_nonneg _) h1_mem
    linarith
  have hlam_small : lam ≤ 1 / 20 := by
    have h1 : 100 * (B : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hB20 : (20 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simp only [lam]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hterm1 : 2 * (|ω 1| * (Real.exp (lam * ((1 : ℕ) : ℝ)) - 1)) ≤ (20 / 19 : ℝ) * lam := by
    have hexp1 : Real.exp lam - 1 ≤ (20 / 19 : ℝ) * lam := by
      have h1 := exp_sub_one_le_div (x := lam) (by linarith)
      have h2 : lam / (1 - lam) ≤ (20 / 19 : ℝ) * lam := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [show 0 ≤ lam by positivity]
      linarith
    have hnn : 0 ≤ Real.exp lam - 1 := by linarith [Real.one_le_exp (show 0 ≤ lam by positivity)]
    simp only [Nat.cast_one, mul_one]
    calc 2 * (|ω 1| * (Real.exp lam - 1))
        = (2 * |ω 1|) * (Real.exp lam - 1) := by ring
      _ ≤ 1 * ((20 / 19 : ℝ) * lam) := mul_le_mul h2ω1 hexp1 hnn zero_le_one
      _ = (20 / 19 : ℝ) * lam := one_mul _
  have hsub_rest : ((S.filter fun t => ω t < 0).erase 1) ⊆ sqGrid c d := by
    intro t ht
    have hne : t ≠ 1 := (Finset.mem_erase.mp ht).1
    have htS := (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).1
    have htneg := (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2
    rcases Finset.mem_union.mp htS with ha | hq
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with h0 | h1 | hBeq
      · exfalso; rw [h0] at htneg; linarith
      · exact absurd h1 hne
      · exfalso; rw [hBeq] at htneg; linarith
    · exact hq
  have hrest : 2 * ∑ t ∈ (S.filter fun t => ω t < 0).erase 1,
        |ω t| * (Real.exp (lam * (t : ℝ)) - 1) ≤ (6 / 100 : ℝ) * lam := by
    have hrew : 2 * ∑ t ∈ (S.filter fun t => ω t < 0).erase 1,
          |ω t| * (Real.exp (lam * (t : ℝ)) - 1) =
        (2 / L) * ∑ t ∈ (S.filter fun t => ω t < 0).erase 1,
          |familyARaw B c d t| * (Real.exp (lam * (t : ℝ)) - 1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hω_eq t, abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]; ring
    rw [hrew]
    have hsub_le := (Finset.sum_le_sum_of_subset_of_nonneg hsub_rest
      (f := fun t => |familyARaw B c d t| * (Real.exp (lam * (t : ℝ)) - 1))
      fun t _ _ => mul_nonneg (abs_nonneg _)
        (by linarith [Real.one_le_exp (show 0 ≤ lam * (t : ℝ) by positivity)])).trans hgrid_mgf
    calc (2 / L) * ∑ t ∈ (S.filter fun t => ω t < 0).erase 1,
            |familyARaw B c d t| * (Real.exp (lam * (t : ℝ)) - 1)
        ≤ 1 * ((6 * (B : ℝ) / (c : ℝ)) * lam) :=
          mul_le_mul h2L hsub_le (Finset.sum_nonneg fun t _ => mul_nonneg (abs_nonneg _)
            (by linarith [Real.one_le_exp (show 0 ≤ lam * (t : ℝ) by positivity)])) zero_le_one
      _ ≤ (6 / 100 : ℝ) * lam := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hBc_le (by positivity)
  have hbound : 2 * ∑ t ∈ S with ω t < 0, |ω t| * (Real.exp (lam * (t : ℝ)) - 1) ≤
      (4 / 3 : ℝ) * lam := by
    rw [← Finset.add_sum_erase _ _ h1_mem, mul_add]
    linarith [show (0 : ℝ) ≤ lam by positivity]
  linarith [hdiff, hbound, Real.add_one_le_exp ((4 / 3 : ℝ) * lam)]

/-- Complete specification of Family A (`B ≥ 20`, `c ≥ 100 * B`, `d ≥ 1`):
1. `∑ t ∈ familyASupport B c d, |familyADual B c d t| = 1`,
2. orthogonal to all univariate polynomials of degree `≤ d + 1`,
3. `familyADual B c d 0 > 0`,
4. exact one-sidedness on the negative part (`familyADual B c d t < 0 → 1 ≤ t`),
5. positive-side error `2 * ∑_{t ≥ 1, ω(t) > 0} ω(t) ≤ 2 / B`,
6. MGF bounds `2 * ∑_{ω > 0} ω(t) * exp(λ t) ≤ exp((4/3) λ)` and
   `2 * ∑_{ω < 0} |ω(t)| * exp(λ t) ≤ exp((4/3) λ)` at `λ = 1 / (4 * c * d)`. -/
theorem familyADual_spec {B c d : ℕ} (hB : 20 ≤ B) (hc : 100 * B ≤ c) (hd : 1 ≤ d) :
    let S := familyASupport B c d
    let ω := familyADual B c d
    let lam : ℝ := 1 / (4 * (c : ℝ) * (d : ℝ))
    (∑ t ∈ S, |ω t| = 1) ∧
    (∀ u : ℝ[X], u.natDegree ≤ d + 1 → ∑ t ∈ S, ω t * u.eval (t : ℝ) = 0) ∧
    (0 < ω 0) ∧
    (∀ t, ω t < 0 → 1 ≤ t) ∧
    (2 * ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t, ω t ≤ 2 / (B : ℝ)) ∧
    (2 * ∑ t ∈ S with 0 < ω t, ω t * Real.exp (lam * (t : ℝ)) ≤ Real.exp ((4 / 3 : ℝ) * lam)) ∧
    (2 * ∑ t ∈ S with ω t < 0, |ω t| * Real.exp (lam * (t : ℝ)) ≤
      Real.exp ((4 / 3 : ℝ) * lam)) := by
  intro S ω lam
  have hB_pos : 0 < B := by omega
  have hc_pos : 0 < c := by omega
  have hd_pos : 0 < d := by omega
  have hdisj := familyA_disj (d := d) hB hc
  have hraw0 := familyARaw_zero (d := d) hB hc
  have hraw1 := familyARaw_one_neg (d := d) hB hc
  have hrawB := familyARaw_B (d := d) hB hc
  have hgrid_abs_sum := (familyARaw_grid_sums hB hc hd).1
  have hraw_orth : ∀ u : ℝ[X], u.natDegree ≤ d + 1 →
      ∑ t ∈ S, familyARaw B c d t * u.eval (t : ℝ) = 0 := by
    intro u hu
    have hcard : (d + 1) + 2 ≤ S.card := by rw [familyASupport_card (by omega) (by omega)]
    have h := lagrangeDualOn_sum_eval_eq_zero hcard u hu
    have hrew : ∑ t ∈ S, familyARaw B c d t * u.eval (t : ℝ) =
        ((-1 : ℝ) ^ (d + 2) * (B : ℝ) * ∏ u ∈ sqGrid c d, (u : ℝ)) *
          ∑ t ∈ S, lagrangeDualOn S t * u.eval (t : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by simp only [familyARaw]; ring
    rw [hrew, h, mul_zero]
  have hraw_bal : ∑ t ∈ S, familyARaw B c d t = 0 := by simpa using hraw_orth 1 (by simp)
  set L : ℝ := ∑ u ∈ S, |familyARaw B c d u|
  have hsplit := sum_abs_split_half S hraw_bal
  have hL_ge2 : 2 ≤ L := by
    have h0_mem : 0 ∈ S.filter (fun t => 0 < familyARaw B c d t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), by rw [hraw0]; norm_num⟩
    have hge1 : 1 ≤ ∑ t ∈ S with 0 < familyARaw B c d t, familyARaw B c d t := by
      calc (1 : ℝ) = familyARaw B c d 0 := hraw0.symm
        _ ≤ ∑ t ∈ S with 0 < familyARaw B c d t, familyARaw B c d t :=
            Finset.single_le_sum (fun t ht => (Finset.mem_filter.mp ht).2.le) h0_mem
    linarith [hsplit.1]
  have hL_pos : 0 < L := by linarith
  have hω_eq : ∀ t, ω t = L⁻¹ * familyARaw B c d t := fun _ => rfl
  have h2L : 2 / L ≤ 1 := by rw [div_le_one hL_pos]; exact hL_ge2
  have hω_l1 : ∑ t ∈ S, |ω t| = 1 := by
    have hrew : ∑ t ∈ S, |ω t| = L⁻¹ * ∑ t ∈ S, |familyARaw B c d t| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by
        rw [hω_eq t, abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
    rw [hrew, inv_mul_cancel₀ hL_pos.ne']
  have hω_orth : ∀ u : ℝ[X], u.natDegree ≤ d + 1 → ∑ t ∈ S, ω t * u.eval (t : ℝ) = 0 := by
    intro u hu
    have hrew : ∑ t ∈ S, ω t * u.eval (t : ℝ) =
        L⁻¹ * ∑ t ∈ S, familyARaw B c d t * u.eval (t : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [hω_eq t]; ring
    rw [hrew, hraw_orth u hu, mul_zero]
  have hω_bal : ∑ t ∈ S, ω t = 0 := by simpa using hω_orth 1 (by simp)
  have hω_split := sum_abs_split_half S hω_bal
  rw [hω_l1] at hω_split
  have hω0 : 0 < ω 0 := by rw [hω_eq 0, hraw0, mul_one]; exact inv_pos.mpr hL_pos
  have hω_os : ∀ t, ω t < 0 → 1 ≤ t := fun t ht => by
    by_contra h0; have ht0 : t = 0 := by omega
    subst ht0; linarith
  have hω1_neg : ω 1 < 0 := by rw [hω_eq 1]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hL_pos) hraw1
  have hωB_pos : 0 < ω B := by rw [hω_eq B]; exact mul_pos (inv_pos.mpr hL_pos) hrawB.1
  have hsub_pos : (S.filter fun t => 1 ≤ t ∧ 0 < ω t) ⊆ insert B (sqGrid c d) := by
    intro t ht
    obtain ⟨htS, ht1, htpos⟩ := Finset.mem_filter.mp ht
    rcases Finset.mem_union.mp htS with ha | hq
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with h0 | h1 | hBeq
      · omega
      · exfalso; rw [h1] at htpos; linarith
      · rw [hBeq]; exact Finset.mem_insert_self B _
    · exact Finset.mem_insert_of_mem hq
  have hω_err : 2 * ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t, ω t ≤ 2 / (B : ℝ) := by
    have hsum_raw : ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t, |familyARaw B c d t| ≤
        familyARaw B c d B + ∑ u ∈ sqGrid c d, |familyARaw B c d u| := by
      calc ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t, |familyARaw B c d t|
          ≤ ∑ t ∈ insert B (sqGrid c d), |familyARaw B c d t| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_pos fun _ _ _ => abs_nonneg _
        _ = |familyARaw B c d B| + ∑ u ∈ sqGrid c d, |familyARaw B c d u| :=
            Finset.sum_insert (Finset.disjoint_left.mp hdisj (by simp))
        _ = familyARaw B c d B + ∑ u ∈ sqGrid c d, |familyARaw B c d u| := by
            rw [abs_of_pos hrawB.1]
    have hrew : 2 * ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t, ω t =
        (2 / L) * ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t, |familyARaw B c d t| := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htpos : 0 < ω t := (Finset.mem_filter.mp ht).2.2
      rw [hω_eq t] at htpos ⊢
      have hraw_pos : 0 < familyARaw B c d t :=
        (pos_iff_pos_of_mul_pos htpos).mp (inv_pos.mpr hL_pos)
      rw [abs_of_pos hraw_pos]; ring
    rw [hrew]
    have htail : 6 * (B : ℝ) / (c : ℝ) ^ 2 ≤ (9 / 10 : ℝ) / (B : ℝ) := by
      have h1 : 100 * (B : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      have hc2 : 10000 * (B : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (2 / L) * ∑ t ∈ S with 1 ≤ t ∧ 0 < ω t, |familyARaw B c d t|
        ≤ 1 * (familyARaw B c d B + ∑ u ∈ sqGrid c d, |familyARaw B c d u|) :=
          mul_le_mul h2L hsum_raw (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one
      _ ≤ (11 / 10 : ℝ) / (B : ℝ) + 6 * (B : ℝ) / (c : ℝ) ^ 2 := by
          rw [one_mul]; linarith [hrawB.2, hgrid_abs_sum]
      _ ≤ 2 / (B : ℝ) := by
          have : (11 / 10 : ℝ) / (B : ℝ) + (9 / 10 : ℝ) / (B : ℝ) = 2 / (B : ℝ) := by ring
          linarith
  have hmgf_pos := familyADual_mgf_pos hB hc hd hω_split.1 hL_pos h2L hsub_pos
  have hmgf_neg := familyADual_mgf_neg hB hc hd hω_split.2 hL_pos h2L hω0 hω1_neg hωB_pos
  exact ⟨hω_l1, hω_orth, hω0, hω_os, hω_err, hmgf_pos, hmgf_neg⟩

end PaperLib.QueryComplexity
