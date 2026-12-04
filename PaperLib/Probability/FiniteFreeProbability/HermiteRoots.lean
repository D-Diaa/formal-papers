module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Sort
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Real-Rootedness, Separation, Root Bounds, and Moments of Probabilists' Hermite Polynomials

This module develops the real-root structure and explicit spectral bounds for Mathlib's
probabilists' Hermite polynomials `Polynomial.hermite d : ℤ[X]` mapped to `ℝ[X]`:

1. **Explicit factorial sum formula** matching $H_d(x) = d! \sum_{i=0}^{\lfloor d/2 \rfloor}
   \frac{(-1)^i}{i!(d-2i)!} \frac{x^{d-2i}}{2^i}$ over any characteristic-zero field, plus parity
   and three-term recurrence.
2. **Real-rootedness and strict interlacing**: `Polynomial.hermiteReal d` has `d` strictly
   increasing simple real roots `Polynomial.hermiteRoot d : Fin d → ℝ`, symmetric about `0`,
   with positive minimum root gap `Polynomial.hermiteRootGap d` for `d ≥ 2`.
3. **Derivative-positivity root bounds**: if `He_k(R) > 0` for all `0 ≤ k ≤ d`, then `He_d(x) > 0`
   for all `x ≥ R` and every root satisfies `|x| < R`. In particular, for all `d ≥ 2`, every root
   of `He_d` lies in `(-2 √(d - 1), 2 √(d - 1))`, and sharp rational bounds hold for `15 ≤ d ≤ 23`.
4. **Low-order root power sums**: `∑ r_i = 0`, `∑ r_i² = d (d - 1)`, and `∑ r_i³ = 0`.

## Main declarations

* `Polynomial.hermiteReal`, `Polynomial.hermiteReal_def`, `Polynomial.hermite_map_eq_sum_range_div`,
  `Polynomial.hermiteReal_add_two`, `Polynomial.eval_hermiteReal_neg`.
* `Polynomial.hermiteRoot`, `Polynomial.strictMono_hermiteRoot`, `Polynomial.eval_hermiteRoot`,
  `Polynomial.hermiteReal_eq_prod_X_sub_C`, `Polynomial.roots_hermiteReal`,
  `Polynomial.card_roots_hermiteReal`, `Polynomial.nodup_roots_hermiteReal`,
  `Polynomial.hermiteRoot_rev`.
* `Polynomial.hermiteReal_pos_of_forall_pos`, `Polynomial.abs_lt_of_isRoot_hermiteReal`,
  `Polynomial.abs_hermiteRoot_lt_two_sqrt`, `Polynomial.abs_hermiteRoot_div_sqrt_lt_two`,
  `Polynomial.hermiteEvalPosRat`, `Polynomial.hermiteEvalPosRat_sound`.
* `Polynomial.sum_hermiteRoot_eq_zero`, `Polynomial.sum_hermiteRoot_sq`,
  `Polynomial.sum_hermiteRoot_cube_eq_zero`.
* `Polynomial.hermiteRootGap`, `Polynomial.hermiteRootGap_pos`,
  `Polynomial.two_mul_hermiteRootGap_le_abs_sub`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Nat

namespace Polynomial

/-! ### 1. Definition, explicit formula, parity, and recurrence -/

/-- The `d`-th probabilists' Hermite polynomial mapped to `ℝ[X]`. -/
def hermiteReal (d : ℕ) : ℝ[X] := (hermite d).map (Int.castRingHom ℝ)

/-- Definitional unfolding of `Polynomial.hermiteReal`. -/
theorem hermiteReal_def (d : ℕ) : hermiteReal d = (hermite d).map (Int.castRingHom ℝ) := rfl

@[simp, grind =]
theorem hermiteReal_zero : hermiteReal 0 = 1 := by simp [hermiteReal_def]

@[simp, grind =]
theorem hermiteReal_one : hermiteReal 1 = X := by simp [hermiteReal_def]

@[simp]
theorem hermiteReal_monic (d : ℕ) : (hermiteReal d).Monic :=
  (hermite_monic d).map (Int.castRingHom ℝ)

@[simp]
theorem natDegree_hermiteReal (d : ℕ) : (hermiteReal d).natDegree = d := by
  rw [hermiteReal_def, (hermite_monic d).natDegree_map, natDegree_hermite]

@[simp]
theorem hermiteReal_ne_zero (d : ℕ) : hermiteReal d ≠ 0 :=
  (hermiteReal_monic d).ne_zero

/-- Three-term recurrence for `hermiteReal`: `He_{n+2} = X · He_{n+1} - (n + 1) · He_n`. -/
theorem hermiteReal_add_two (n : ℕ) :
    hermiteReal (n + 2) = X * hermiteReal (n + 1) - C ((n : ℝ) + 1) * hermiteReal n := by
  rw [hermiteReal_def, hermite_add_two, nsmul_eq_mul, ← C_eq_natCast]
  simp [hermiteReal_def]

/-- Evaluated three-term recurrence for `hermiteReal`. -/
theorem eval_hermiteReal_add_two (n : ℕ) (x : ℝ) :
    (hermiteReal (n + 2)).eval x =
      x * (hermiteReal (n + 1)).eval x - ((n : ℝ) + 1) * (hermiteReal n).eval x := by
  rw [hermiteReal_add_two]; simp

/-- Derivative identity for `hermiteReal`: `He'_{n+1} = (n + 1) · He_n`. -/
theorem derivative_hermiteReal_succ (n : ℕ) :
    derivative (hermiteReal (n + 1)) = C ((n : ℝ) + 1) * hermiteReal n := by
  rw [hermiteReal_def, derivative_map, derivative_hermite_succ, nsmul_eq_mul, ← C_eq_natCast]
  simp [hermiteReal_def]

/-- Parity of `hermite` in `ℤ[X]`: `He_d(-X) = (-1)^d · He_d(X)`. -/
theorem hermite_comp_neg_X (d : ℕ) :
    (hermite d).comp (-X) = (-1 : ℤ[X]) ^ d * hermite d := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    rw [hermite_add_two, nsmul_eq_mul, ← C_eq_natCast, sub_comp, mul_comp, mul_comp,
      X_comp, C_comp, ih1, ih2]
    simp only [pow_add, pow_one, C_eq_natCast]
    ring

/-- Parity of `hermiteReal` under evaluation: `He_d(-x) = (-1)^d · He_d(x)`. -/
@[simp]
theorem eval_hermiteReal_neg (d : ℕ) (x : ℝ) :
    (hermiteReal d).eval (-x) = (-1 : ℝ) ^ d * (hermiteReal d).eval x := by
  have h := congrArg (fun p : ℤ[X] ↦ (p.map (Int.castRingHom ℝ)).eval x) (hermite_comp_neg_X d)
  rw [Polynomial.map_comp, Polynomial.map_neg, map_X, eval_comp, eval_neg, eval_X,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    eval_mul, eval_pow, eval_neg, eval_one] at h
  exact h

private lemma doubleFactorial_mul_choose_mul_fac {d i : ℕ} (hi : 2 * i ≤ d) :
    (2 * i - 1)‼ * d.choose (2 * i) * (i ! * (d - 2 * i)! * 2 ^ i) = d ! := by
  have h2if : (2 * i)! = (2 * i)‼ * (2 * i - 1)‼ := by
    cases i with
    | zero => simp
    | succ k => simpa [Nat.mul_add] using Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
  have hchoose := Nat.choose_mul_factorial_mul_factorial hi
  calc
    (2 * i - 1)‼ * d.choose (2 * i) * (i ! * (d - 2 * i)! * 2 ^ i)
      = d.choose (2 * i) * ((2 ^ i * i !) * (2 * i - 1)‼) * (d - 2 * i)! := by ring
    _ = d.choose (2 * i) * (2 * i)! * (d - 2 * i)! := by
        rw [← Nat.doubleFactorial_two_mul, ← h2if]
    _ = d ! := hchoose

/-- Explicit factorial sum formula for `hermite d` over any characteristic-zero field `K`:
`He_d(X) = ∑_{i=0}^{⌊d/2⌋} (d! · (-1)^i / (i! (d - 2i)! 2^i)) · X^{d - 2i}`. -/
theorem hermite_map_eq_sum_range_div {K : Type*} [Field K] [CharZero K] (d : ℕ) :
    (hermite d).map (Int.castRingHom K) =
      ∑ i ∈ range (d / 2 + 1),
        C ((d ! : K) * (-1 : K) ^ i / ((i ! : K) * ((d - 2 * i)! : K) * (2 : K) ^ i)) *
          X ^ (d - 2 * i) := by
  ext k
  rw [coeff_map, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hkd : k ≤ d
  · rcases Nat.even_or_odd (d + k) with hev | hodd
    · have hid : (d - k) / 2 ∈ range (d / 2 + 1) := by rw [mem_range]; omega
      have h2i : 2 * ((d - k) / 2) = d - k := by
        obtain ⟨t, ht⟩ := (Nat.even_sub hkd).mpr (Nat.even_add.mp hev)
        omega
      rw [Finset.sum_eq_single ((d - k) / 2)]
      · rw [ite_eq_left (by omega : k = d - 2 * ((d - k) / 2)),
          coeff_hermite_of_even_add hev]
        simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
          Int.cast_natCast]
        have hden :
            (((d - k) / 2)! : K) * ((d - 2 * ((d - k) / 2))! : K) *
              (2 : K) ^ ((d - k) / 2) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ two_ne_zero)
          · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [eq_div_iff hden]
        have hnat := congrArg (Nat.cast (R := K))
          (doubleFactorial_mul_choose_mul_fac (d := d) (i := (d - k) / 2) (by omega))
        push_cast at hnat
        rw [h2i, Nat.choose_symm hkd] at hnat
        calc
          (-1 : K) ^ ((d - k) / 2) * ((d - k - 1)‼ : K) * (d.choose k : K) *
              ((((d - k) / 2)! : K) * ((d - 2 * ((d - k) / 2))! : K) * (2 : K) ^ ((d - k) / 2))
            = (-1 : K) ^ ((d - k) / 2) *
                (((d - k - 1)‼ : K) * (d.choose k : K) *
                  ((((d - k) / 2)! : K) * ((d - (d - k))! : K) * (2 : K) ^ ((d - k) / 2))) := by
                rw [h2i]; ring
          _ = (-1 : K) ^ ((d - k) / 2) * (d ! : K) := by rw [hnat]
          _ = (d ! : K) * (-1 : K) ^ ((d - k) / 2) := mul_comm _ _
      · intro i hi hne
        rw [mem_range] at hi
        exact ite_eq_right (by omega)
      · intro hnot; exact absurd hid hnot
    · rw [coeff_hermite_of_odd_add hodd, map_zero, Finset.sum_eq_zero]
      intro i hi
      rw [mem_range] at hi
      exact ite_eq_right (fun hk ↦ Nat.not_even_iff_odd.mpr hodd ⟨d - i, by omega⟩)
  · rw [coeff_hermite_of_lt (Nat.lt_of_not_ge hkd), map_zero, Finset.sum_eq_zero]
    intro i _
    exact ite_eq_right (by omega)

/-! ### 2. Real-rootedness and strict interlacing -/

private lemma deriv_prod_X_sub_C_eval {d : ℕ} (r : Fin d → ℝ) (i : Fin d) :
    (derivative (∏ j : Fin d, (X - C (r j)))).eval (r i) =
      ∏ j ∈ univ.erase i, (r i - r j) := by
  rw [derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro j _ hji
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (mem_erase.mpr ⟨hji.symm, mem_univ i⟩) (by simp),
      zero_mul]
  · intro hnot; exact absurd (mem_univ i) hnot

private lemma sign_prod_sub_of_strictMono {d : ℕ} {r : Fin d → ℝ} (hr : StrictMono r) (i : Fin d) :
    0 < (-1 : ℝ) ^ (d - 1 - (i : ℕ)) * ∏ j ∈ univ.erase i, (r i - r j) := by
  have hsplit : univ.erase i = (univ.filter fun j : Fin d ↦ j < i) ∪
      (univ.filter fun j : Fin d ↦ i < j) := by
    ext j; simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (univ.filter fun j : Fin d ↦ j < i)
      (univ.filter fun j : Fin d ↦ i < j) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact lt_asymm (mem_filter.mp hj1).2 (mem_filter.mp hj2).2
  rw [hsplit, Finset.prod_union hdisj]
  have hpos_left : 0 < ∏ j ∈ univ.filter (fun j : Fin d ↦ j < i), (r i - r j) :=
    Finset.prod_pos fun j hj ↦ sub_pos.mpr (hr (mem_filter.mp hj).2)
  have hcard_right : (univ.filter fun j : Fin d ↦ i < j).card = d - 1 - (i : ℕ) := by
    have hbij : (univ.filter fun j : Fin d ↦ i < j) =
        (range (d - 1 - (i : ℕ))).attach.image
          (fun k ↦ ⟨(i : ℕ) + 1 + k.1, by have := mem_range.mp k.2; omega⟩) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
      constructor
      · intro hj
        refine ⟨(j : ℕ) - (i : ℕ) - 1, mem_range.mpr (by omega), ?_⟩
        ext; change (i : ℕ) + 1 + ((j : ℕ) - (i : ℕ) - 1) = (j : ℕ); omega
      · rintro ⟨k, hk, rfl⟩
        rw [Fin.lt_def]; simp; omega
    rw [hbij, card_image_of_injective, card_attach, card_range]
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp at hval
    exact Subtype.ext (by omega)
  have hneg_right :
      (-1 : ℝ) ^ (d - 1 - (i : ℕ)) * ∏ j ∈ univ.filter (fun j : Fin d ↦ i < j), (r i - r j) =
        ∏ j ∈ univ.filter (fun j : Fin d ↦ i < j), (r j - r i) := by
    rw [← hcard_right, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  have hpos_right : 0 < ∏ j ∈ univ.filter (fun j : Fin d ↦ i < j), (r j - r i) :=
    Finset.prod_pos fun j hj ↦ sub_pos.mpr (hr (mem_filter.mp hj).2)
  calc
    (-1 : ℝ) ^ (d - 1 - (i : ℕ)) *
        ((∏ j ∈ univ.filter (fun j : Fin d ↦ j < i), (r i - r j)) *
          ∏ j ∈ univ.filter (fun j : Fin d ↦ i < j), (r i - r j))
      = (∏ j ∈ univ.filter (fun j : Fin d ↦ j < i), (r i - r j)) *
          ((-1 : ℝ) ^ (d - 1 - (i : ℕ)) *
            ∏ j ∈ univ.filter (fun j : Fin d ↦ i < j), (r i - r j)) := by ring
    _ = (∏ j ∈ univ.filter (fun j : Fin d ↦ j < i), (r i - r j)) *
          ∏ j ∈ univ.filter (fun j : Fin d ↦ i < j), (r j - r i) := by rw [hneg_right]
    _ > 0 := mul_pos hpos_left hpos_right

private lemma hermiteReal_eq_prod_of_strictMono {d : ℕ} {r : Fin d → ℝ} (hr : StrictMono r)
    (hroot : ∀ i : Fin d, (hermiteReal d).eval (r i) = 0) :
    hermiteReal d = ∏ i : Fin d, (X - C (r i)) := by
  let s : Multiset ℝ := (univ : Finset (Fin d)).val.map r
  have hnodup : s.Nodup :=
    Multiset.Nodup.map hr.injective (univ : Finset (Fin d)).nodup
  have hsub : s ≤ (hermiteReal d).roots := by
    rw [Multiset.le_iff_subset hnodup]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (mem_roots (hermiteReal_ne_zero d)).mpr (hroot i)
  have hcard : (hermiteReal d).roots.card = d := by
    refine le_antisymm ?_ ?_
    · exact (card_roots' (hermiteReal d)).trans (natDegree_hermiteReal d).le
    · simpa [s] using Multiset.card_le_card hsub
  have heq : s = (hermiteReal d).roots :=
    Multiset.eq_of_le_of_card_le hsub (by simp [s, hcard])
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hermiteReal_monic d)
    (hcard.trans (natDegree_hermiteReal d).symm)
  rw [← heq] at hprod
  simpa [s, Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using hprod.symm

private lemma exists_root_between_of_mul_neg {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hsign : p.eval a * p.eval b < 0) : ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  have hcont : ContinuousOn (fun x ↦ p.eval x) (Set.Icc a b) :=
    p.differentiable.continuous.continuousOn
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hsign.ne) with ha | ha
  · have hb : 0 < p.eval b := by nlinarith
    have hmem : (0 : ℝ) ∈ Set.Ioo (p.eval a) (p.eval b) := ⟨ha, hb⟩
    have hsub : Set.Ioo (p.eval a) (p.eval b) ⊆ (fun x ↦ p.eval x) '' Set.Ioo a b :=
      intermediate_value_Ioo hab.le hcont
    exact hsub hmem
  · have hb : p.eval b < 0 := by nlinarith
    have hmem : (0 : ℝ) ∈ Set.Ioo (p.eval b) (p.eval a) := ⟨hb, ha⟩
    have hsub : Set.Ioo (p.eval b) (p.eval a) ⊆ (fun x ↦ p.eval x) '' Set.Ioo a b :=
      intermediate_value_Ioo' hab.le hcont
    exact hsub hmem

private lemma exists_large_pos_eval_hermiteReal (d : ℕ) (M : ℝ) :
    ∃ x > M, 0 < (hermiteReal d).eval x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨M + 1, by linarith, by simp⟩
  · have hdeg : 0 < (hermiteReal d).degree := by
      rw [degree_eq_natDegree (hermiteReal_ne_zero d), natDegree_hermiteReal]
      exact_mod_cast hd
    have hlc : 0 ≤ (hermiteReal d).leadingCoeff := by
      rw [(hermiteReal_monic d).leadingCoeff]; exact zero_le_one
    have hlim : Tendsto (fun x ↦ (hermiteReal d).eval x) atTop atTop :=
      (hermiteReal d).tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc
    have hev : ∀ᶠ x in atTop, M < x ∧ 0 < (hermiteReal d).eval x :=
      (eventually_gt_atTop M).and (hlim.eventually (eventually_gt_atTop 0))
    exact hev.exists

private lemma exists_strictMono_roots_hermiteReal (d : ℕ) :
    ∃ r : Fin d → ℝ, StrictMono r ∧ ∀ i : Fin d, (hermiteReal d).eval (r i) = 0 := by
  induction d with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ d ih =>
    cases d with
    | zero =>
      refine ⟨fun _ ↦ 0, fun i j hij ↦ absurd (Fin.ext (by omega)) hij.ne, fun _ ↦ by simp⟩
    | succ m =>
      obtain ⟨r, hr_mono, hr_root⟩ := ih
      have hprod : hermiteReal (m + 1) = ∏ i : Fin (m + 1), (X - C (r i)) :=
        hermiteReal_eq_prod_of_strictMono hr_mono hr_root
      have hsign : ∀ i : Fin (m + 1),
          0 < (-1 : ℝ) ^ (m + 1 - (i : ℕ)) * (hermiteReal (m + 2)).eval (r i) := by
        intro i
        have hrec := eval_hermiteReal_add_two m (r i)
        rw [hr_root i, mul_zero, zero_sub] at hrec
        have hder := congrArg (fun p : ℝ[X] ↦ p.eval (r i)) (derivative_hermiteReal_succ m)
        rw [hprod, deriv_prod_X_sub_C_eval, eval_mul, eval_C] at hder
        have hs := sign_prod_sub_of_strictMono hr_mono i
        rw [hder] at hs
        have hstep : (-1 : ℝ) ^ (m + 1 - (i : ℕ)) * (hermiteReal (m + 2)).eval (r i) =
            (-1 : ℝ) ^ (m + 1 - 1 - (i : ℕ)) * (((m : ℝ) + 1) * (hermiteReal m).eval (r i)) := by
          rw [hrec]
          have hexp : m + 1 - (i : ℕ) = (m + 1 - 1 - (i : ℕ)) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        rw [hstep]
        exact hs
      have htop : ∃ x > r ⟨m, by omega⟩, (hermiteReal (m + 2)).eval x = 0 := by
        have hrm : (hermiteReal (m + 2)).eval (r ⟨m, by omega⟩) < 0 := by
          have hs := hsign ⟨m, by omega⟩
          simp only [show m + 1 - m = 1 by omega, pow_one, neg_mul, one_mul] at hs
          linarith
        obtain ⟨B, hBgt, hBpos⟩ := exists_large_pos_eval_hermiteReal (m + 2) (r ⟨m, by omega⟩)
        obtain ⟨x, hx, hxr⟩ := exists_root_between_of_mul_neg hBgt (mul_neg_of_neg_of_pos hrm hBpos)
        exact ⟨x, hx.1, hxr⟩
      have hbot : ∃ x < r ⟨0, by omega⟩, (hermiteReal (m + 2)).eval x = 0 := by
        have hr0 : 0 < (-1 : ℝ) ^ (m + 1) * (hermiteReal (m + 2)).eval (r ⟨0, by omega⟩) := by
          simpa using hsign ⟨0, by omega⟩
        obtain ⟨B, hBgt, hBpos⟩ := exists_large_pos_eval_hermiteReal (m + 2) (-r ⟨0, by omega⟩)
        have hnegB : -B < r ⟨0, by omega⟩ := by linarith
        have hvalB : (hermiteReal (m + 2)).eval (-B) =
            (-1 : ℝ) ^ (m + 2) * (hermiteReal (m + 2)).eval B := eval_hermiteReal_neg (m + 2) B
        have hmul_neg : (hermiteReal (m + 2)).eval (-B) *
            (hermiteReal (m + 2)).eval (r ⟨0, by omega⟩) < 0 := by
          rw [hvalB, pow_succ]
          have h1 : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) * (hermiteReal (m + 2)).eval B *
              (hermiteReal (m + 2)).eval (r ⟨0, by omega⟩) =
              -((hermiteReal (m + 2)).eval B *
                ((-1 : ℝ) ^ (m + 1) * (hermiteReal (m + 2)).eval (r ⟨0, by omega⟩))) := by ring
          rw [h1]
          exact neg_lt_zero.mpr (mul_pos hBpos hr0)
        obtain ⟨x, hx, hxr⟩ := exists_root_between_of_mul_neg hnegB hmul_neg
        exact ⟨x, hx.2, hxr⟩
      have hmid : ∀ i : Fin m, ∃ x ∈ Set.Ioo (r ⟨i.1, by omega⟩) (r ⟨i.1 + 1, by omega⟩),
          (hermiteReal (m + 2)).eval x = 0 := by
        intro i
        have hs1 := hsign ⟨i.1, by omega⟩
        have hs2 := hsign ⟨i.1 + 1, by omega⟩
        have hprod_pos := mul_pos hs1 hs2
        have hneg : (hermiteReal (m + 2)).eval (r ⟨i.1, by omega⟩) *
            (hermiteReal (m + 2)).eval (r ⟨i.1 + 1, by omega⟩) < 0 := by
          have hexp : m + 1 - i.1 = (m + 1 - (i.1 + 1)) + 1 := by omega
          have hpow : (-1 : ℝ) ^ (m + 1 - i.1) * (-1 : ℝ) ^ (m + 1 - (i.1 + 1)) = -1 := by
            rw [hexp, pow_succ]
            calc
              (-1 : ℝ) ^ (m + 1 - (i.1 + 1)) * (-1) * (-1) ^ (m + 1 - (i.1 + 1))
                = ((-1 : ℝ) ^ (m + 1 - (i.1 + 1)) * (-1) ^ (m + 1 - (i.1 + 1))) * (-1) := by ring
              _ = (-1 : ℝ) ^ (2 * (m + 1 - (i.1 + 1))) * (-1) := by rw [← pow_add, ← two_mul]
              _ = -1 := by rw [pow_mul, neg_one_sq, one_pow, one_mul]
          have : ((-1 : ℝ) ^ (m + 1 - i.1) * (hermiteReal (m + 2)).eval (r ⟨i.1, by omega⟩)) *
              ((-1 : ℝ) ^ (m + 1 - (i.1 + 1)) *
                (hermiteReal (m + 2)).eval (r ⟨i.1 + 1, by omega⟩)) =
              -((hermiteReal (m + 2)).eval (r ⟨i.1, by omega⟩) *
                (hermiteReal (m + 2)).eval (r ⟨i.1 + 1, by omega⟩)) := by
            calc
              _ = ((-1 : ℝ) ^ (m + 1 - i.1) * (-1 : ℝ) ^ (m + 1 - (i.1 + 1))) *
                    ((hermiteReal (m + 2)).eval (r ⟨i.1, by omega⟩) *
                      (hermiteReal (m + 2)).eval (r ⟨i.1 + 1, by omega⟩)) := by ring
              _ = _ := by rw [hpow]; ring
          linarith
        exact exists_root_between_of_mul_neg (hr_mono (by simp [Fin.lt_def])) hneg
      choose xbot hxbot_lt hxbot_eq using hbot
      choose xtop hxtop_gt hxtop_eq using htop
      choose xmid hxmid_mem hxmid_eq using hmid
      let r' : Fin (m + 2) → ℝ := fun k ↦
        if hk0 : k.1 = 0 then xbot
        else if hkm : k.1 = m + 1 then xtop
        else xmid ⟨k.1 - 1, by omega⟩
      have hr'_root : ∀ k : Fin (m + 2), (hermiteReal (m + 2)).eval (r' k) = 0 := by
        intro k
        dsimp only [r']
        split_ifs
        · exact hxbot_eq
        · exact hxtop_eq
        · exact hxmid_eq _
      have hr'_step : ∀ (k : ℕ) (hk : k + 1 < m + 2),
          r' ⟨k, by omega⟩ < r' ⟨k + 1, hk⟩ := by
        intro k hk
        dsimp only [r']
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
          by_cases hm0 : m = 0
          · subst hm0
            simp only [Nat.zero_add, ↓reduceDIte]
            exact hxbot_lt.trans hxtop_gt
          · have hne : (1 : ℕ) ≠ m + 1 := by omega
            simp only [hne, ↓reduceDIte]
            exact hxbot_lt.trans (hxmid_mem ⟨0, by omega⟩).1
        · by_cases hkm : k + 1 = m + 1
          · have hne : k ≠ m + 1 := by omega
            simp only [hk0, hne, hkm, ↓reduceDIte, show m + 1 ≠ 0 by omega]
            have hlt1 := (hxmid_mem ⟨k - 1, by omega⟩).2
            have heq : (⟨k - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := by ext; simp; omega
            rw [heq] at hlt1
            exact hlt1.trans hxtop_gt
          · have hne1 : k ≠ m + 1 := by omega
            have hne2 : k + 1 ≠ 0 := by omega
            simp only [hk0, hne1, hne2, hkm, ↓reduceDIte]
            have hlt1 := (hxmid_mem ⟨k - 1, by omega⟩).2
            have hlt2 := (hxmid_mem ⟨k + 1 - 1, by omega⟩).1
            have heq : (⟨k - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨k + 1 - 1, by omega⟩ := by
              ext; simp; omega
            rw [heq] at hlt1
            exact hlt1.trans hlt2
      have hr'_mono : StrictMono r' := by
        intro a b hab
        have haux : ∀ (t : ℕ) (hb : a.1 + t + 1 < m + 2), r' a < r' ⟨a.1 + t + 1, hb⟩ := by
          intro t
          induction t with
          | zero =>
            intro hb
            exact hr'_step a.1 hb
          | succ t iht =>
            intro hb
            have h1 := iht (by omega)
            have h2 := hr'_step (a.1 + t + 1) (by omega)
            have heq : (⟨a.1 + t + 1 + 1, by omega⟩ : Fin (m + 2)) =
                ⟨a.1 + (t + 1) + 1, hb⟩ := by ext; dsimp; omega
            rw [heq] at h2
            exact h1.trans h2
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hab)
        have hlt := haux t (by omega)
        have hb_eq : (⟨a.1 + t + 1, by omega⟩ : Fin (m + 2)) = b := by ext; dsimp; omega
        rwa [hb_eq] at hlt
      exact ⟨r', hr'_mono, hr'_root⟩

private lemma roots_prod_X_sub_C_tuple {d : ℕ} (r : Fin d → ℝ) :
    (∏ i : Fin d, (X - C (r i))).roots = (univ : Finset (Fin d)).val.map r := by
  have hmap : (univ : Finset (Fin d)).val.map (fun i ↦ X - C (r i)) =
      ((univ : Finset (Fin d)).val.map r).map (fun t ↦ X - C t) := by
    rw [Multiset.map_map]; rfl
  rw [Finset.prod_eq_multiset_prod, hmap, roots_multiset_prod_X_sub_C]

private lemma exists_strictMono_roots_eq_hermiteReal (d : ℕ) :
    ∃ r : Fin d → ℝ, StrictMono r ∧ (hermiteReal d).roots = (univ : Finset (Fin d)).val.map r := by
  obtain ⟨r, hr_mono, hr_root⟩ := exists_strictMono_roots_hermiteReal d
  exact ⟨r, hr_mono, by
    rw [hermiteReal_eq_prod_of_strictMono hr_mono hr_root, roots_prod_X_sub_C_tuple]⟩

/-- `hermiteReal d` has `d` distinct real roots (`roots.toFinset.card = d`). -/
theorem card_roots_toFinset_hermiteReal (d : ℕ) : (hermiteReal d).roots.toFinset.card = d := by
  obtain ⟨r, hr_mono, hroots⟩ := exists_strictMono_roots_eq_hermiteReal d
  rw [hroots, Multiset.toFinset_card_of_nodup (Multiset.Nodup.map hr_mono.injective univ.nodup)]
  simp

/-- `hermiteReal d` has `d` real roots counted with multiplicity. -/
theorem card_roots_hermiteReal (d : ℕ) : (hermiteReal d).roots.card = d := by
  obtain ⟨r, _, hroots⟩ := exists_strictMono_roots_eq_hermiteReal d
  rw [hroots]
  simp

/-- All roots of `hermiteReal d` are simple (`Nodup`). -/
theorem nodup_roots_hermiteReal (d : ℕ) : (hermiteReal d).roots.Nodup := by
  obtain ⟨r, hr_mono, hroots⟩ := exists_strictMono_roots_eq_hermiteReal d
  rw [hroots]
  exact Multiset.Nodup.map hr_mono.injective univ.nodup

/-- Canonical strictly increasing enumeration `hermiteRoot d : Fin d → ℝ` of the `d` distinct
real roots of `hermiteReal d`. -/
def hermiteRoot (d : ℕ) (i : Fin d) : ℝ :=
  ((hermiteReal d).roots.toFinset.orderIsoOfFin (card_roots_toFinset_hermiteReal d) i).1

theorem hermiteRoot_def (d : ℕ) (i : Fin d) :
    hermiteRoot d i =
      ((hermiteReal d).roots.toFinset.orderIsoOfFin (card_roots_toFinset_hermiteReal d) i).1 := rfl

/-- `hermiteRoot d` is strictly increasing. -/
theorem strictMono_hermiteRoot (d : ℕ) : StrictMono (hermiteRoot d) := fun _ _ h ↦
  Subtype.coe_lt_coe.mpr
    (((hermiteReal d).roots.toFinset.orderIsoOfFin
      (card_roots_toFinset_hermiteReal d)).strictMono h)

/-- Every `hermiteRoot d i` is a root of `hermiteReal d`. -/
@[simp]
theorem eval_hermiteRoot (d : ℕ) (i : Fin d) : (hermiteReal d).eval (hermiteRoot d i) = 0 := by
  have hmem : hermiteRoot d i ∈ (hermiteReal d).roots.toFinset :=
    ((hermiteReal d).roots.toFinset.orderIsoOfFin (card_roots_toFinset_hermiteReal d) i).2
  exact (mem_roots (hermiteReal_ne_zero d)).mp (Multiset.mem_toFinset.mp hmem)

/-- Linear-factor decomposition of `hermiteReal d` over its canonical roots. -/
theorem hermiteReal_eq_prod_X_sub_C (d : ℕ) :
    hermiteReal d = ∏ i : Fin d, (X - C (hermiteRoot d i)) :=
  hermiteReal_eq_prod_of_strictMono (strictMono_hermiteRoot d) (eval_hermiteRoot d)

/-- The multiset of roots of `hermiteReal d` equals `univ.val.map (hermiteRoot d)`. -/
theorem roots_hermiteReal (d : ℕ) :
    (hermiteReal d).roots = (univ : Finset (Fin d)).val.map (hermiteRoot d) := by
  rw [hermiteReal_eq_prod_X_sub_C d, roots_prod_X_sub_C_tuple]

/-- Symmetry of Hermite roots about `0`: `hermiteRoot d (i.rev) = - hermiteRoot d i`. -/
theorem hermiteRoot_rev (d : ℕ) (i : Fin d) : hermiteRoot d i.rev = -hermiteRoot d i := by
  let negR : Fin d → ℝ := fun k ↦ -hermiteRoot d k.rev
  have hmono : StrictMono negR := fun a b hab ↦ by
    dsimp only [negR]
    exact neg_lt_neg (strictMono_hermiteRoot d (Fin.rev_lt_rev.mpr hab))
  have hroot : ∀ k : Fin d, (hermiteReal d).eval (negR k) = 0 := fun k ↦ by
    dsimp only [negR]
    rw [eval_hermiteReal_neg, eval_hermiteRoot, mul_zero]
  have hmem : ∀ k : Fin d, negR k ∈ (hermiteReal d).roots.toFinset := fun k ↦
    Multiset.mem_toFinset.mpr ((mem_roots (hermiteReal_ne_zero d)).mpr (hroot k))
  let f : Fin d → (hermiteReal d).roots.toFinset := fun k ↦ ⟨negR k, hmem k⟩
  have hf_mono : StrictMono f := fun _ _ h ↦ Subtype.mk_lt_mk.mpr (hmono h)
  have hcard_eq : Fintype.card (Fin d) = Fintype.card (hermiteReal d).roots.toFinset := by
    rw [Fintype.card_fin, Fintype.card_coe, card_roots_toFinset_hermiteReal]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_mono.injective, hcard_eq⟩
  let e : Fin d ≃o (hermiteReal d).roots.toFinset :=
    { toEquiv := Equiv.ofBijective f hf_bij, map_rel_iff' := hf_mono.le_iff_le }
  have heq : e = (hermiteReal d).roots.toFinset.orderIsoOfFin (card_roots_toFinset_hermiteReal d) :=
    Subsingleton.elim _ _
  have hval := congrArg (fun g : Fin d ≃o (hermiteReal d).roots.toFinset ↦ (g i.rev).1) heq
  simpa [e, f, negR, hermiteRoot_def] using hval.symm

/-! ### 3. Derivative-positivity root bounds -/

/-- If `He_k(R) > 0` for all `0 ≤ k ≤ d`, then `He_d(x) > 0` for all `x ≥ R`. -/
theorem hermiteReal_pos_of_forall_pos {d : ℕ} {R : ℝ}
    (h : ∀ k ≤ d, 0 < (hermiteReal k).eval R) {x : ℝ} (hx : R ≤ x) :
    0 < (hermiteReal d).eval x := by
  induction d generalizing x with
  | zero => simp
  | succ m ih =>
    have hprev : ∀ y ∈ Set.Ici R, 0 < (hermiteReal m).eval y := fun y hy ↦
      ih (fun k hk ↦ h k (hk.trans (Nat.le_succ m))) hy
    have hmono : StrictMonoOn (fun y ↦ (hermiteReal (m + 1)).eval y) (Set.Ici R) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici R)
        (hermiteReal (m + 1)).differentiable.continuous.continuousOn fun y hy ↦ ?_
      rw [Polynomial.deriv, derivative_hermiteReal_succ, eval_mul, eval_C]
      exact mul_pos (by positivity) (hprev y (interior_subset hy))
    rcases hx.eq_or_lt with rfl | hlt
    · exact h (m + 1) le_rfl
    · exact (h (m + 1) le_rfl).trans (hmono (Set.mem_Ici.mpr le_rfl) hx hlt)

/-- If `He_k(R) > 0` for all `0 ≤ k ≤ d`, then every root `x` of `He_d` satisfies `|x| < R`. -/
theorem abs_lt_of_isRoot_hermiteReal {d : ℕ} {R : ℝ}
    (h : ∀ k ≤ d, 0 < (hermiteReal k).eval R) {x : ℝ} (hx : (hermiteReal d).eval x = 0) :
    |x| < R := by
  rw [abs_lt]
  constructor
  · by_contra hle
    push Not at hle
    have hpos := hermiteReal_pos_of_forall_pos h (show R ≤ -x by linarith)
    rw [eval_hermiteReal_neg, hx, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · by_contra hle
    push Not at hle
    have hpos := hermiteReal_pos_of_forall_pos h hle
    linarith

/-- For `d ≥ 2`, `He_k(2 √(d - 1)) > 0` for all `k ≤ d`. -/
theorem hermiteReal_pos_two_sqrt {d : ℕ} (hd : 2 ≤ d) :
    ∀ k ≤ d, 0 < (hermiteReal k).eval (2 * Real.sqrt ((d : ℝ) - 1)) := by
  set R := 2 * Real.sqrt ((d : ℝ) - 1)
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  have hRpos : 0 < R := by dsimp only [R]; positivity
  have hRsq : R ^ 2 = 4 * ((d : ℝ) - 1) := by
    dsimp only [R]
    rw [mul_pow, Real.sq_sqrt hd1.le]
    ring
  suffices hmain : ∀ k ≤ d,
      0 < (hermiteReal k).eval R ∧
        (1 ≤ k → (R / 2) * (hermiteReal (k - 1)).eval R ≤ (hermiteReal k).eval R) from
    fun k hk ↦ (hmain k hk).1
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨by simp, fun h ↦ absurd h (by omega)⟩
  | succ m ih =>
    intro hm
    cases m with
    | zero =>
      refine ⟨by simpa using hRpos, fun _ ↦ ?_⟩
      simp; linarith
    | succ j =>
      obtain ⟨hj1_pos, hj1_ratio⟩ := ih (by omega)
      have hj1_le : (R / 2) * (hermiteReal j).eval R ≤ (hermiteReal (j + 1)).eval R :=
        hj1_ratio (by omega)
      have hj_le : ((j : ℝ) + 1) ≤ (d : ℝ) - 1 := by
        have : j + 2 ≤ d := hm
        have : (j : ℝ) + 2 ≤ d := by exact_mod_cast this
        linarith
      have hrec := eval_hermiteReal_add_two j R
      have hR2pos : 0 < R / 2 := half_pos hRpos
      have hR2sq : (R / 2) ^ 2 = (d : ℝ) - 1 := by linarith [hRsq]
      have hmul : ((j : ℝ) + 1) * (hermiteReal j).eval R ≤
          (R / 2) * (hermiteReal (j + 1)).eval R := by
        have h1 : ((j : ℝ) + 1) * ((R / 2) * (hermiteReal j).eval R) ≤
            ((j : ℝ) + 1) * (hermiteReal (j + 1)).eval R :=
          mul_le_mul_of_nonneg_left hj1_le (by positivity)
        have h2 : ((j : ℝ) + 1) * (hermiteReal (j + 1)).eval R ≤
            (R / 2) ^ 2 * (hermiteReal (j + 1)).eval R :=
          mul_le_mul_of_nonneg_right (by linarith [hR2sq]) hj1_pos.le
        have h3 : (R / 2) * (((j : ℝ) + 1) * (hermiteReal j).eval R) ≤
            (R / 2) * ((R / 2) * (hermiteReal (j + 1)).eval R) := by
          calc
            (R / 2) * (((j : ℝ) + 1) * (hermiteReal j).eval R)
              = ((j : ℝ) + 1) * ((R / 2) * (hermiteReal j).eval R) := by ring
            _ ≤ (R / 2) ^ 2 * (hermiteReal (j + 1)).eval R := h1.trans h2
            _ = (R / 2) * ((R / 2) * (hermiteReal (j + 1)).eval R) := by ring
        exact le_of_mul_le_mul_left h3 hR2pos
      have hratio : (R / 2) * (hermiteReal (j + 1)).eval R ≤ (hermiteReal (j + 2)).eval R := by
        rw [hrec]; linarith
      exact ⟨lt_of_lt_of_le (mul_pos hR2pos hj1_pos) hratio, fun _ ↦ by simpa using hratio⟩

/-- Universal root bound: for `d ≥ 2`, every root of `He_d` satisfies `|r_i| < 2 √(d - 1)`. -/
theorem abs_hermiteRoot_lt_two_sqrt {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    |hermiteRoot d i| < 2 * Real.sqrt ((d : ℝ) - 1) :=
  abs_lt_of_isRoot_hermiteReal (hermiteReal_pos_two_sqrt hd) (eval_hermiteRoot d i)

/-- Universal rescaled root bound: for `d ≥ 1`, every rescaled root `r_i / √d` of `D_{1/√d} He_d`
satisfies `|r_i / √d| < 2`. -/
theorem abs_hermiteRoot_div_sqrt_lt_two {d : ℕ} (hd : 1 ≤ d) (i : Fin d) :
    |hermiteRoot d i / Real.sqrt (d : ℝ)| < 2 := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · have hr0 : hermiteRoot 1 i = 0 := by
      have h := eval_hermiteRoot 1 i
      simpa using h
    rw [hr0, zero_div, abs_zero]
    norm_num
  · have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_div, abs_of_pos hsqrt_pos, div_lt_iff₀ hsqrt_pos]
    have hlt := abs_hermiteRoot_lt_two_sqrt hd2 i
    have hsq : Real.sqrt ((d : ℝ) - 1) < Real.sqrt (d : ℝ) :=
      Real.sqrt_lt_sqrt (by have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd2; linarith) (by linarith)
    linarith

/-- Computable rational evaluator for `He_k(R)` via the three-term recurrence. -/
def hermiteEvalRat (R : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => R
  | k + 2 => R * hermiteEvalRat R (k + 1) - ((k : ℚ) + 1) * hermiteEvalRat R k

theorem hermiteEvalRat_cast (R : ℚ) (k : ℕ) :
    (hermiteEvalRat R k : ℝ) = (hermiteReal k).eval (R : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [hermiteEvalRat]
  | one => simp [hermiteEvalRat]
  | more n ih1 ih2 =>
    rw [hermiteEvalRat, eval_hermiteReal_add_two]
    push_cast
    rw [ih1, ih2]

/-- Computable check that `He_k(R) > 0` for all `0 ≤ k ≤ d` using scaled integer arithmetic
`2^k · He_k(n / 2)` for half-integer `R = n / 2` (fast under kernel reduction). -/
def hermiteScaledInt (n : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => n
  | k + 2 => n * hermiteScaledInt n (k + 1) - 4 * ((k : ℤ) + 1) * hermiteScaledInt n k

private lemma hermiteScaledInt_cast (n : ℤ) (k : ℕ) :
    (hermiteScaledInt n k : ℝ) = (2 : ℝ) ^ k * (hermiteReal k).eval ((n : ℝ) / 2) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [hermiteScaledInt]
  | one => simp [hermiteScaledInt]; ring
  | more m ih1 ih2 =>
    rw [hermiteScaledInt, eval_hermiteReal_add_two]
    push_cast
    rw [ih1, ih2]
    ring

/-- Decidable check that `He_k(n / 2) > 0` for all `0 ≤ k ≤ d`. -/
def hermiteEvalPosHalfInt (d : ℕ) (n : ℤ) : Bool :=
  (List.range (d + 1)).all fun k ↦ decide (0 < hermiteScaledInt n k)

/-- Soundness of `hermiteEvalPosHalfInt`: if `hermiteEvalPosHalfInt d n = true`, then
`He_k(n / 2) > 0` for all `k ≤ d`. -/
theorem hermiteEvalPosHalfInt_sound {d : ℕ} {n : ℤ} (h : hermiteEvalPosHalfInt d n = true) :
    ∀ k ≤ d, 0 < (hermiteReal k).eval ((n : ℝ) / 2) := by
  intro k hk
  rw [hermiteEvalPosHalfInt, List.all_eq_true] at h
  have hk_mem : k ∈ List.range (d + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hpos : (0 : ℝ) < (hermiteScaledInt n k : ℝ) := by
    exact_mod_cast (of_decide_eq_true (h k hk_mem))
  rw [hermiteScaledInt_cast] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

/-- Decidable check that `He_k(R) > 0` for all `0 ≤ k ≤ d`. -/
def hermiteEvalPosRat (d : ℕ) (R : ℚ) : Bool :=
  (List.range (d + 1)).all fun k ↦ decide (0 < hermiteEvalRat R k)

/-- Soundness of `hermiteEvalPosRat`: if `hermiteEvalPosRat d R = true`, then `He_k(R) > 0`
for all `k ≤ d`. -/
theorem hermiteEvalPosRat_sound {d : ℕ} {R : ℚ} (h : hermiteEvalPosRat d R = true) :
    ∀ k ≤ d, 0 < (hermiteReal k).eval (R : ℝ) := by
  intro k hk
  rw [hermiteEvalPosRat, List.all_eq_true] at h
  have hk_mem : k ∈ List.range (d + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hpos : (0 : ℚ) < hermiteEvalRat R k := of_decide_eq_true (h k hk_mem)
  rw [← hermiteEvalRat_cast]
  exact_mod_cast hpos

/-- Sharp rational root bounds for `He_d` when `15 ≤ d ≤ 23`. -/
theorem abs_hermiteRoot_lt_of_mem_15_23 {d : ℕ} (hd1 : 15 ≤ d) (hd2 : d ≤ 23) (i : Fin d) :
    |hermiteRoot d i| <
      ((if d = 15 then (13 / 2 : ℚ)
       else if d ≤ 17 then (7 : ℚ)
       else if d ≤ 19 then (15 / 2 : ℚ)
       else if d ≤ 21 then (8 : ℚ)
       else (17 / 2 : ℚ) : ℚ) : ℝ) := by
  have hcheck : ∀ n : ℤ, hermiteEvalPosHalfInt d n = true → |hermiteRoot d i| < (n : ℝ) / 2 :=
    fun n hc ↦ abs_lt_of_isRoot_hermiteReal (hermiteEvalPosHalfInt_sound hc) (eval_hermiteRoot d i)
  interval_cases d
  · simpa using hcheck 13 (by decide)
  · convert hcheck 14 (by decide) using 1; norm_num
  · convert hcheck 14 (by decide) using 1; norm_num
  · simpa using hcheck 15 (by decide)
  · simpa using hcheck 15 (by decide)
  · convert hcheck 16 (by decide) using 1; norm_num
  · convert hcheck 16 (by decide) using 1; norm_num
  · simpa using hcheck 17 (by decide)
  · simpa using hcheck 17 (by decide)

/-! ### 4. Moments and root gap of `hermiteReal d` -/

/-- The sum of the roots of `He_d` vanishes. -/
theorem sum_hermiteRoot_eq_zero (d : ℕ) : ∑ i : Fin d, hermiteRoot d i = 0 := by
  have hrev : ∑ i : Fin d, hermiteRoot d i = ∑ i : Fin d, hermiteRoot d i.rev :=
    (Equiv.sum_comp Fin.revPerm (hermiteRoot d)).symm
  have hneg : ∑ i : Fin d, hermiteRoot d i.rev = -(∑ i : Fin d, hermiteRoot d i) := by
    simp_rw [hermiteRoot_rev, Finset.sum_neg_distrib]
  linarith

/-- The sum of cubes of the roots of `He_d` vanishes. -/
theorem sum_hermiteRoot_cube_eq_zero (d : ℕ) : ∑ i : Fin d, (hermiteRoot d i) ^ 3 = 0 := by
  have hrev : ∑ i : Fin d, (hermiteRoot d i) ^ 3 = ∑ i : Fin d, (hermiteRoot d i.rev) ^ 3 :=
    (Equiv.sum_comp Fin.revPerm (fun i ↦ (hermiteRoot d i) ^ 3)).symm
  have hneg : ∑ i : Fin d, (hermiteRoot d i.rev) ^ 3 = -(∑ i : Fin d, (hermiteRoot d i) ^ 3) := by
    have hpt : ∀ i : Fin d, (hermiteRoot d i.rev) ^ 3 = -((hermiteRoot d i) ^ 3) := fun i ↦ by
      rw [hermiteRoot_rev]; ring
    simp_rw [hpt, Finset.sum_neg_distrib]
  linarith

/-- The sum of squares of the roots of `He_d` equals `d (d - 1)`. -/
theorem sum_hermiteRoot_sq (d : ℕ) :
    ∑ i : Fin d, (hermiteRoot d i) ^ 2 = (d : ℝ) * ((d : ℝ) - 1) := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d
    · simp
    · have h0 : hermiteRoot 1 0 = 0 := by simpa using eval_hermiteRoot 1 0
      simp [h0]
  · have hprod : hermiteReal d = ∏ i : Fin d, (X - C (hermiteRoot d i)) :=
      hermiteReal_eq_prod_X_sub_C d
    have hcoeff2 := congrArg (fun p : ℝ[X] ↦ p.coeff (d - 2)) hprod
    rw [hermiteReal_def, coeff_map] at hcoeff2
    have hev : Even (d + (d - 2)) := ⟨d - 1, by omega⟩
    rw [coeff_hermite_of_even_add hev] at hcoeff2
    have hsub : d - (d - 2) = 2 := by omega
    rw [hsub] at hcoeff2
    have hdf1 : (1 : ℕ)‼ = 1 := rfl
    simp only [Nat.div_self zero_lt_two, pow_one, show (2 : ℕ) - 1 = 1 by rfl,
      hdf1, Int.coe_castRingHom, Int.cast_neg, Int.cast_natCast,
      Nat.cast_one, neg_mul, one_mul] at hcoeff2
    rw [Nat.choose_symm hd] at hcoeff2
    let s : Multiset ℝ := (univ : Finset (Fin d)).val.map (hermiteRoot d)
    have hscard : s.card = d := by simp [s]
    have hesymm : (∏ i : Fin d, (X - C (hermiteRoot d i))).coeff (d - 2) = s.esymm 2 := by
      have h1 : (∏ i : Fin d, (X - C (hermiteRoot d i))) =
          (s.map fun t ↦ X - C t).prod := by
        simp [s, Function.comp_def, Finset.prod_eq_multiset_prod]
      rw [h1, Multiset.prod_X_sub_X_eq_sum_esymm, hscard, finsetSum_coeff]
      rw [Finset.sum_eq_single 2]
      · rw [show (-1 : ℝ[X]) ^ 2 = 1 by norm_num, one_mul, coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro j hj hne
        rw [mem_range] at hj
        rw [show (-1 : ℝ[X]) ^ j = C ((-1 : ℝ) ^ j) by simp, ← mul_assoc, ← C_mul,
          coeff_C_mul_X_pow, ite_eq_right (by omega)]
      · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
    rw [hesymm] at hcoeff2
    have hsq_id : (∑ i : Fin d, hermiteRoot d i) ^ 2 =
        (∑ i : Fin d, (hermiteRoot d i) ^ 2) + 2 * s.esymm 2 := by
      have hes2 : s.esymm 2 =
          ∑ t ∈ (univ : Finset (Fin d)).powersetCard 2, ∏ i ∈ t, hermiteRoot d i := by
        rw [← Finset.esymm_map_val]
      rw [hes2, sq, Finset.sum_mul_sum]
      let U : Finset (Fin d × Fin d) := (univ : Finset (Fin d)) ×ˢ (univ : Finset (Fin d))
      let D : Finset (Fin d × Fin d) := (univ : Finset (Fin d)).image fun i ↦ (i, i)
      let L : Finset (Fin d × Fin d) := U.filter fun p ↦ p.1 < p.2
      let G : Finset (Fin d × Fin d) := U.filter fun p ↦ p.2 < p.1
      have hpart : U = D ∪ L ∪ G := by
        ext ⟨a, b⟩
        simp only [U, D, L, G, mem_product, mem_univ, and_self, mem_union, mem_image, Prod.mk.injEq,
          exists_eq_right, mem_filter, true_and, true_iff]
        rcases lt_trichotomy a b with h | rfl | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h
      have hd12 : Disjoint D L := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        rw [mem_image] at h1; obtain ⟨i, _, hi⟩ := h1
        have hlt : a < b := (mem_filter.mp h2).2
        simp only [Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact lt_irrefl _ hlt
      have hd123 : Disjoint (D ∪ L) G := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        have hgt : b < a := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with h1 | h1
        · rw [mem_image] at h1; obtain ⟨i, _, hi⟩ := h1
          simp only [Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact lt_irrefl _ hgt
        · exact lt_asymm (mem_filter.mp h1).2 hgt
      rw [← Finset.sum_product']
      change (∑ p ∈ U, hermiteRoot d p.1 * hermiteRoot d p.2) = _
      rw [hpart, Finset.sum_union hd123, Finset.sum_union hd12]
      have hdiag : ∑ p ∈ D, hermiteRoot d p.1 * hermiteRoot d p.2 =
          ∑ i : Fin d, (hermiteRoot d i) ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1)]
        refine Finset.sum_congr rfl fun i _ ↦ (sq _).symm
      have hsymm : ∑ p ∈ G, hermiteRoot d p.1 * hermiteRoot d p.2 =
          ∑ p ∈ L, hermiteRoot d p.1 * hermiteRoot d p.2 := by
        refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ by
            simp only [G, L, U, mem_filter, mem_product, mem_univ, true_and] at hp ⊢; exact hp)
          (fun p₁ _ p₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          (fun q hq ↦ ⟨(q.2, q.1), by
            simp only [G, L, U, mem_filter, mem_product, mem_univ, true_and] at hq ⊢
            exact hq, rfl⟩)
          (fun p _ ↦ mul_comm _ _)
      have hpow2 : ∑ p ∈ L, hermiteRoot d p.1 * hermiteRoot d p.2 =
          ∑ t ∈ (univ : Finset (Fin d)).powersetCard 2, ∏ i ∈ t, hermiteRoot d i := by
        refine Finset.sum_bij (fun (p : Fin d × Fin d) _ ↦ ({p.1, p.2} : Finset (Fin d)))
          (fun p hp ↦ by
            have hlt : p.1 < p.2 := (mem_filter.mp hp).2
            rw [mem_powersetCard]
            exact ⟨subset_univ _, card_pair hlt.ne⟩)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have h1 : p₁.1 < p₁.2 := (mem_filter.mp hp₁).2
            have h2 : p₂.1 < p₂.2 := (mem_filter.mp hp₂).2
            have ha : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := heq ▸ mem_insert_self _ _
            have hb : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) :=
              heq ▸ mem_insert_of_mem (mem_singleton_self _)
            simp only [mem_insert, mem_singleton] at ha hb
            rcases ha with ha | ha <;> rcases hb with hb | hb
            · exfalso; exact h1.ne (ha.trans hb.symm)
            · exact Prod.ext ha hb
            · exfalso; exact lt_asymm h1 (ha ▸ hb ▸ h2)
            · exfalso; exact h1.ne (ha.trans hb.symm))
          (fun t ht ↦ by
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp ht).2
            rcases lt_or_gt_of_ne hab with h | h
            · exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, h⟩, rfl⟩
            · exact ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, h⟩,
                Finset.pair_comm b a⟩)
          (fun p hp ↦ by
            have hlt : p.1 < p.2 := (mem_filter.mp hp).2
            rw [Finset.prod_pair hlt.ne])
      rw [hdiag, hsymm, hpow2]; ring
    rw [sum_hermiteRoot_eq_zero, zero_pow two_ne_zero, ← hcoeff2] at hsq_id
    have hch : (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
      have hnat := Nat.choose_two_right d
      have hd1 : 1 ≤ d := by omega
      have h2 : 2 * d.choose 2 = d * (d - 1) := by
        rw [hnat, Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd]
      have h2r : (2 : ℝ) * (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
        have := congrArg (Nat.cast (R := ℝ)) h2
        push_cast [Nat.cast_sub hd1] at this
        exact this
      linarith
    linarith

/-- Half the minimum distance between distinct roots of the rescaled Hermite polynomial
`D_{1/√d}(He_d)` (defined as `0` for `d < 2`, and `(1/2) min_{i < d - 1} (r_{i+1} - r_i) / √d`
for `d ≥ 2`). -/
def hermiteRootGap (d : ℕ) : ℝ :=
  if h : 2 ≤ d then
    (1 / 2 : ℝ) *
      ((univ : Finset (Fin (d - 1))).inf' (by
        have : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
        exact univ_nonempty)
        fun i ↦ (hermiteRoot d ⟨i.1 + 1, by omega⟩ - hermiteRoot d ⟨i.1, by omega⟩) /
          Real.sqrt (d : ℝ))
  else 0

theorem hermiteRootGap_pos {d : ℕ} (hd : 2 ≤ d) : 0 < hermiteRootGap d := by
  rw [hermiteRootGap, dite_eq_left hd]
  refine mul_pos (by norm_num) ?_
  rw [Finset.lt_inf'_iff]
  intro i _
  exact div_pos
    (sub_pos.mpr (strictMono_hermiteRoot d (by simp [Fin.lt_def])))
    (Real.sqrt_pos.mpr (by positivity))

/-- Any two distinct rescaled Hermite roots `r_i / √d` and `r_j / √d` are separated by at least
`2 * hermiteRootGap d`. -/
theorem two_mul_hermiteRootGap_le_abs_sub {d : ℕ} (hd : 2 ≤ d) {i j : Fin d} (hij : i ≠ j) :
    2 * hermiteRootGap d ≤
      |hermiteRoot d i / Real.sqrt (d : ℝ) - hermiteRoot d j / Real.sqrt (d : ℝ)| := by
  have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hstep : ∀ k : Fin (d - 1),
      2 * hermiteRootGap d ≤
        (hermiteRoot d ⟨k.1 + 1, by omega⟩ - hermiteRoot d ⟨k.1, by omega⟩) /
          Real.sqrt (d : ℝ) := by
    intro k
    rw [hermiteRootGap, dite_eq_left hd, ← mul_assoc,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    exact Finset.inf'_le _ (mem_univ k)
  wlog hlt : i < j generalizing i j
  · rw [abs_sub_comm]
    exact this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hk : i.1 < d - 1 := by omega
  have h1 := hstep ⟨i.1, hk⟩
  have h2 : hermiteRoot d ⟨i.1 + 1, by omega⟩ ≤ hermiteRoot d j :=
    (strictMono_hermiteRoot d).monotone (by simp [Fin.le_def]; omega)
  have h3 : 0 < hermiteRoot d j / Real.sqrt (d : ℝ) - hermiteRoot d i / Real.sqrt (d : ℝ) := by
    rw [← sub_div]
    exact div_pos (sub_pos.mpr (strictMono_hermiteRoot d hlt)) hsqrt
  rw [abs_sub_comm, abs_of_pos h3, ← sub_div]
  exact h1.trans (div_le_div_of_nonneg_right (by linarith) hsqrt.le)

end Polynomial

end
