module

public import PaperLib.NumberTheory.JensenPolynomial.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hermite--Poulain Linear and Benz Quadratic Differential Operators

This module proves real-rootedness preservation for first-order Hermite--Poulain operators
$(1 + r \frac{d}{dX}) P$ and second-order Benz--Chasse operators
$(1 + 2 r c \frac{d}{dX} + r^2 \frac{d^2}{dX^2}) P$ on univariate hyperbolic polynomials:

1. **First-order preservation (`Polynomial.IsHyperbolic.linDiffOp`)**:
   For every $r \in \mathbb{R}$, if $P \in \mathbb{R}[X]$ is hyperbolic, then
   $P + r P'$ is hyperbolic of the same degree.
2. **Benz's 1934 quadratic operator theorem (`Polynomial.IsHyperbolic.quadDiffOp`)**:
   If $P \in \mathbb{R}[X]$ is hyperbolic of degree at most $d$ and $c^2 \ge 1 - 1 / d$, then
   $P + 2 r c P' + r^2 P''$ is hyperbolic for every $r \in \mathbb{R}$.
3. **Sharpness of $c^2 \ge 1 - 1 / d$ (`Polynomial.not_isHyperbolic_quadDiffOp_X_pow`)**:
   For every $d \ge 2$ and $c^2 < 1 - 1 / d$, applying $1 + 2 c \frac{d}{dX} + \frac{d^2}{dX^2}$
   to $X^d$ produces a strictly non-real conjugate pair of roots.

## Main declarations

- `Polynomial.linDiffOp`, `Polynomial.linDiffOp_def`, `Polynomial.IsHyperbolic.linDiffOp`
- `Polynomial.quadDiffOp`, `Polynomial.quadDiffOp_def`, `Polynomial.IsHyperbolic.quadDiffOp`
- `Polynomial.not_isHyperbolic_quadDiffOp_X_pow`
-/

@[expose] public section

open Finset
open scoped Polynomial

namespace Polynomial

/-! ### 1. Hermite--Poulain Linear and Benz Quadratic Differential Operators -/

private lemma aeval_derivative_and_second_of_splits {P : ℝ[X]} (hP : P.IsHyperbolic)
    {z : ℂ} (hzim : z.im ≠ 0) :
    ∃ m : ℕ, m = P.natDegree ∧ ∃ y : Fin m → ℝ,
      aeval z (Polynomial.derivative P) = aeval z P * ∑ j : Fin m, (z - (y j : ℂ))⁻¹ ∧
      aeval z (Polynomial.derivative (Polynomial.derivative P)) = aeval z P *
        ((∑ j : Fin m, (z - (y j : ℂ))⁻¹) ^ 2 - ∑ j : Fin m, ((z - (y j : ℂ))⁻¹) ^ 2) := by
  have hsplits := (isHyperbolic_iff_ne_zero_and_splits.mp hP).2
  have hprod := hsplits.eq_prod_roots
  have hcard : P.roots.card = P.natDegree := splits_iff_card_roots.mp hsplits
  obtain ⟨L, hL⟩ := Quotient.exists_rep P.roots
  have hlen : L.length = P.natDegree := by
    rw [← hcard, ← hL]; rfl
  refine ⟨L.length, hlen, L.get, ?_⟩
  have hlist : ∀ (M : List ℝ),
      aeval z (Polynomial.derivative (M.map fun a : ℝ ↦ X - C a).prod) =
        aeval z (M.map fun a : ℝ ↦ X - C a).prod *
          ∑ j : Fin M.length, (z - (M.get j : ℂ))⁻¹ ∧
      aeval z (Polynomial.derivative (Polynomial.derivative (M.map fun a : ℝ ↦ X - C a).prod)) =
        aeval z (M.map fun a : ℝ ↦ X - C a).prod *
          ((∑ j : Fin M.length, (z - (M.get j : ℂ))⁻¹) ^ 2 -
            ∑ j : Fin M.length, ((z - (M.get j : ℂ))⁻¹) ^ 2) := by
    intro M
    induction M with
    | nil => simp
    | cons a tail ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hza : z - (a : ℂ) ≠ 0 := by
        intro h0; apply hzim
        have : z = (a : ℂ) := sub_eq_zero.mp h0
        rw [this, Complex.ofReal_im]
      set Q : ℝ[X] := (tail.map fun b : ℝ ↦ X - C b).prod
      set S : ℂ := ∑ j : Fin tail.length, (z - (tail.get j : ℂ))⁻¹
      set T : ℂ := ∑ j : Fin tail.length, ((z - (tail.get j : ℂ))⁻¹) ^ 2
      have hd1 : Polynomial.derivative ((X - C a) * Q) =
          Q + (X - C a) * Polynomial.derivative Q := by
        simp [derivative_mul]
      have hd2 : Polynomial.derivative (Polynomial.derivative ((X - C a) * Q)) =
          2 * Polynomial.derivative Q +
            (X - C a) * Polynomial.derivative (Polynomial.derivative Q) := by
        rw [hd1, derivative_add, derivative_mul]
        simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
        ring
      have hsum1 : ∑ j : Fin (a :: tail).length, (z - ((a :: tail).get j : ℂ))⁻¹ =
          (z - (a : ℂ))⁻¹ + S := Fin.sum_univ_succ _
      have hsum2 : ∑ j : Fin (a :: tail).length, ((z - ((a :: tail).get j : ℂ))⁻¹) ^ 2 =
          ((z - (a : ℂ))⁻¹) ^ 2 + T := Fin.sum_univ_succ _
      simp only [List.map_cons, List.prod_cons]
      change aeval z (Polynomial.derivative ((X - C a) * Q)) =
          aeval z ((X - C a) * Q) * ∑ j : Fin (a :: tail).length, (z - ((a :: tail).get j : ℂ))⁻¹ ∧
        aeval z (Polynomial.derivative (Polynomial.derivative ((X - C a) * Q))) =
          aeval z ((X - C a) * Q) *
            ((∑ j : Fin (a :: tail).length, (z - ((a :: tail).get j : ℂ))⁻¹) ^ 2 -
              ∑ j : Fin (a :: tail).length, ((z - ((a :: tail).get j : ℂ))⁻¹) ^ 2)
      rw [hsum1, hsum2, hd2, hd1]
      simp only [map_add, map_mul, map_sub, map_ofNat, aeval_X, aeval_C, Complex.coe_algebraMap]
      rw [ih1, ih2]
      set w : ℂ := (z - (a : ℂ))⁻¹
      have hw : (z - (a : ℂ)) * w = 1 := mul_inv_cancel₀ hza
      constructor
      · calc
          aeval z Q + (z - (a : ℂ)) * (aeval z Q * S)
            = aeval z Q * (1 + (z - (a : ℂ)) * S) := by ring
          _ = aeval z Q * ((z - (a : ℂ)) * w + (z - (a : ℂ)) * S) := by rw [hw]
          _ = (z - (a : ℂ)) * aeval z Q * (w + S) := by ring
      · calc
          2 * (aeval z Q * S) + (z - (a : ℂ)) * (aeval z Q * (S ^ 2 - T))
            = aeval z Q * (2 * ((z - (a : ℂ)) * w) * S + (z - (a : ℂ)) * (S ^ 2 - T)) := by
                rw [hw]; ring
          _ = (z - (a : ℂ)) * aeval z Q * ((w + S) ^ 2 - (w ^ 2 + T)) := by ring
  have hm_prod : (P.roots.map fun a : ℝ ↦ X - C a).prod =
      (L.map fun a : ℝ ↦ X - C a).prod := by
    rw [← hL]; rfl
  obtain ⟨h1, h2⟩ := hlist L
  constructor
  · conv_lhs => rw [hprod, derivative_C_mul, map_mul, aeval_C, hm_prod, h1]
    conv_rhs => rw [hprod, map_mul, aeval_C, hm_prod]
    ring
  · conv_lhs => rw [hprod, derivative_C_mul, derivative_C_mul, map_mul, aeval_C, hm_prod, h2]
    conv_rhs => rw [hprod, map_mul, aeval_C, hm_prod]
    ring

/-- First-order linear differential operator $(1 + r \frac{d}{dX}) P = P + r P'$. -/
noncomputable def linDiffOp (r : ℝ) (P : ℝ[X]) : ℝ[X] :=
  P + C r * Polynomial.derivative P

/-- Definitional unfolding of `Polynomial.linDiffOp`. -/
theorem linDiffOp_def (r : ℝ) (P : ℝ[X]) :
    linDiffOp r P = P + C r * Polynomial.derivative P :=
  rfl

@[simp]
theorem linDiffOp_zero_left (P : ℝ[X]) : linDiffOp 0 P = P := by
  simp [linDiffOp_def]

@[simp]
theorem linDiffOp_zero_right (r : ℝ) : linDiffOp r 0 = 0 := by
  simp [linDiffOp_def]

theorem natDegree_linDiffOp_eq (r : ℝ) (P : ℝ[X]) :
    (linDiffOp r P).natDegree = P.natDegree := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hdpos
  · rw [eq_C_of_natDegree_eq_zero hd0]
    simp [linDiffOp_def]
  · rw [linDiffOp_def]
    apply natDegree_add_eq_left_of_natDegree_lt
    have hmul := natDegree_mul_le (p := C r) (q := Polynomial.derivative P)
    have hc := natDegree_C r
    have hd := natDegree_derivative_le (p := P)
    omega

/-- **Hermite--Poulain First-Order Preservation**: for every $r \in \mathbb{R}$, if $P$ is
hyperbolic, then $(1 + r \frac{d}{dX}) P$ is hyperbolic. -/
theorem IsHyperbolic.linDiffOp {P : ℝ[X]} (hP : P.IsHyperbolic) (r : ℝ) :
    (Polynomial.linDiffOp r P).IsHyperbolic := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa using hP
  have hne : Polynomial.linDiffOp r P ≠ 0 := by
    intro h0
    rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hdpos
    · rw [eq_C_of_natDegree_eq_zero hd0] at h0 hP
      simp only [linDiffOp_def, derivative_C, mul_zero, add_zero] at h0
      exact hP.1 h0
    · have hnd := natDegree_linDiffOp_eq r P
      rw [h0, natDegree_zero] at hnd
      omega
  refine ⟨hne, fun z hz ↦ ?_⟩
  by_contra hzim
  have hPz_ne : aeval z P ≠ 0 := fun h0 ↦ hzim (hP.2 z h0)
  obtain ⟨m, hm_eq, y, hd1_eq, _⟩ := aeval_derivative_and_second_of_splits hP hzim
  rw [linDiffOp_def, map_add, map_mul, aeval_C, Complex.coe_algebraMap, hd1_eq] at hz
  have hsum_eq : (1 : ℂ) + (r : ℂ) * ∑ j : Fin m, (z - (y j : ℂ))⁻¹ = 0 := by
    apply mul_left_cancel₀ hPz_ne
    linear_combination hz
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp at hsum_eq
  · have him0 := congr_arg Complex.im hsum_eq
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum, Complex.zero_im, mul_eq_zero] at him0
    have hsum_im0 : ∑ j : Fin m, ((z - (y j : ℂ))⁻¹).im = 0 := him0.resolve_left hr
    have hstrict : ∀ j : Fin m, 0 < (-z.im) * ((z - (y j : ℂ))⁻¹).im := by
      intro j
      have hzy : z - (y j : ℂ) ≠ 0 := by
        intro h0; apply hzim
        have : z = (y j : ℂ) := sub_eq_zero.mp h0
        rw [this, Complex.ofReal_im]
      rw [Complex.inv_im]
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
      have hns : 0 < Complex.normSq (z - (y j : ℂ)) := Complex.normSq_pos.mpr hzy
      have hsq : 0 < z.im ^ 2 := sq_pos_of_ne_zero hzim
      calc
        0 < z.im ^ 2 / Complex.normSq (z - (y j : ℂ)) := div_pos hsq hns
        _ = (-z.im) * (-z.im / Complex.normSq (z - (y j : ℂ))) := by ring
    have hpos_sum : 0 < ∑ j : Fin m, (-z.im) * ((z - (y j : ℂ))⁻¹).im :=
      Finset.sum_pos (fun j _ ↦ hstrict j) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    rw [← Finset.mul_sum, hsum_im0, mul_zero] at hpos_sum
    exact lt_irrefl 0 hpos_sum

/-- Second-order Benz--Chasse differential operator
$(1 + 2 r c \frac{d}{dX} + r^2 \frac{d^2}{dX^2}) P = P + 2 r c P' + r^2 P''$. -/
noncomputable def quadDiffOp (r c : ℝ) (P : ℝ[X]) : ℝ[X] :=
  P + C (2 * r * c) * Polynomial.derivative P +
    C (r ^ 2) * Polynomial.derivative (Polynomial.derivative P)

/-- Definitional unfolding of `Polynomial.quadDiffOp`. -/
theorem quadDiffOp_def (r c : ℝ) (P : ℝ[X]) :
    quadDiffOp r c P =
      P + C (2 * r * c) * Polynomial.derivative P +
        C (r ^ 2) * Polynomial.derivative (Polynomial.derivative P) :=
  rfl

@[simp]
theorem quadDiffOp_zero_left (c : ℝ) (P : ℝ[X]) : quadDiffOp 0 c P = P := by
  simp [quadDiffOp_def]

@[simp]
theorem quadDiffOp_zero_right (r c : ℝ) : quadDiffOp r c 0 = 0 := by
  simp [quadDiffOp_def]

theorem natDegree_quadDiffOp_eq (r c : ℝ) (P : ℝ[X]) :
    (quadDiffOp r c P).natDegree = P.natDegree := by
  rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hdpos
  · rw [eq_C_of_natDegree_eq_zero hd0]
    simp [quadDiffOp_def]
  · rw [quadDiffOp_def, add_assoc]
    apply natDegree_add_eq_left_of_natDegree_lt
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · have hmul := natDegree_mul_le (p := C (2 * r * c)) (q := Polynomial.derivative P)
      have hc := natDegree_C (2 * r * c)
      have hd := natDegree_derivative_le (p := P)
      omega
    · have hmul := natDegree_mul_le (p := C (r ^ 2))
        (q := Polynomial.derivative (Polynomial.derivative P))
      have hc := natDegree_C (r ^ 2)
      have hd1 := natDegree_derivative_le (p := P)
      have hd2 := natDegree_derivative_le (p := Polynomial.derivative P)
      omega

private lemma benz_real_contradiction {m d : ℕ} (hm2 : 2 ≤ m) (hmd : m ≤ d)
    (u v : Fin m → ℝ) (hv_pos : ∀ j, 0 < v j) (c : ℝ) (hc : 1 - 1 / (d : ℝ) ≤ c ^ 2)
    (hcU : c + ∑ j : Fin m, u j = (∑ j : Fin m, u j * v j) / ∑ j : Fin m, v j)
    (hre_id : (1 - c ^ 2) + (c + ∑ j : Fin m, u j) ^ 2 - (∑ j : Fin m, v j) ^ 2 -
      (∑ j : Fin m, u j ^ 2) + (∑ j : Fin m, v j ^ 2) = 0) : False := by
  have hV_pos : 0 < ∑ j : Fin m, v j :=
    Finset.sum_pos (fun j _ ↦ hv_pos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hV_ne : ∑ j : Fin m, v j ≠ 0 := hV_pos.ne'
  set V : ℝ := ∑ j : Fin m, v j
  set U : ℝ := ∑ j : Fin m, u j
  let p : Fin m → ℝ := fun j ↦ v j / V
  have hp_pos : ∀ j : Fin m, 0 < p j := fun j ↦ div_pos (hv_pos j) hV_pos
  have hp_sum : ∑ j : Fin m, p j = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self hV_ne
  have hpu : ∑ j : Fin m, p j * u j = c + U := by
    rw [hcU]
    simp only [p, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
    linarith
  have hne_m1 : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
  let x : Fin m → ℝ := fun j ↦ u j + c / ((m : ℝ) - 1)
  have hpx : ∑ j : Fin m, p j * x j = (c + U) + c / ((m : ℝ) - 1) := by
    simp only [x, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul, hpu]
  have hx_sq : ∑ j : Fin m, x j ^ 2 =
      (∑ j : Fin m, u j ^ 2) + 2 * (c / ((m : ℝ) - 1)) * U +
        (m : ℝ) * (c / ((m : ℝ) - 1)) ^ 2 := by
    have : (∑ j : Fin m, (u j + c / ((m : ℝ) - 1)) ^ 2) =
        (∑ j : Fin m, u j ^ 2) + (∑ j : Fin m, 2 * (c / ((m : ℝ) - 1)) * u j) +
          ∑ _j : Fin m, (c / ((m : ℝ) - 1)) ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simpa [x, U, ← Finset.mul_sum] using this
  have halg : ((∑ j : Fin m, u j ^ 2) - (c + U) ^ 2) - c ^ 2 / ((m : ℝ) - 1) =
      (∑ j : Fin m, x j ^ 2) - (∑ j : Fin m, p j * x j) ^ 2 := by
    rw [hx_sq, hpx]
    field_simp [hne_m1]
    ring
  have hp_sq_lt_one : ∑ j : Fin m, p j ^ 2 < 1 := by
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h ↦ by
      have hv := congr_arg Fin.val h
      simp [i0, i1] at hv
    have hp_lt_one : ∀ j : Fin m, p j < 1 := by
      intro j
      rw [← hp_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hex : ∃ k ∈ Finset.univ.erase j, 0 < p k := by
        by_cases hji0 : j = i0
        · subst hji0
          exact ⟨i1, Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩, hp_pos i1⟩
        · exact ⟨i0, Finset.mem_erase.mpr ⟨Ne.symm hji0, Finset.mem_univ _⟩, hp_pos i0⟩
      obtain ⟨k, hk, hpk⟩ := hex
      have hpos_rest : 0 < ∑ l ∈ Finset.univ.erase j, p l :=
        Finset.sum_pos' (fun l _ ↦ (hp_pos l).le) ⟨k, hk, hpk⟩
      linarith
    calc
      ∑ j : Fin m, p j ^ 2 < ∑ j : Fin m, p j := by
        refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
        · nlinarith [hp_pos j, hp_lt_one j]
        · nlinarith [hp_pos i0, hp_lt_one i0]
      _ = 1 := hp_sum
  have hcs : (∑ j : Fin m, p j * x j) ^ 2 ≤ ∑ j : Fin m, x j ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p x
    have hx_nn : 0 ≤ ∑ j : Fin m, x j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hle1 : ∑ j : Fin m, p j ^ 2 ≤ 1 := hp_sq_lt_one.le
    calc
      (∑ j : Fin m, p j * x j) ^ 2 ≤ (∑ j : Fin m, p j ^ 2) * ∑ j : Fin m, x j ^ 2 := h1
      _ ≤ 1 * ∑ j : Fin m, x j ^ 2 := mul_le_mul_of_nonneg_right hle1 hx_nn
      _ = ∑ j : Fin m, x j ^ 2 := one_mul _
  have hu_ge : c ^ 2 / ((m : ℝ) - 1) ≤ (∑ j : Fin m, u j ^ 2) - (c + U) ^ 2 := by
    linarith [halg, hcs]
  have hv_lt : ∑ j : Fin m, v j ^ 2 < V ^ 2 := by
    have hv_eq : ∑ j : Fin m, v j ^ 2 = V ^ 2 * ∑ j : Fin m, p j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [p]
      field_simp [hV_ne]
    rw [hv_eq]
    exact (mul_lt_iff_lt_one_right (sq_pos_of_pos hV_pos)).mpr hp_sq_lt_one
  have hc_m : 1 - 1 / (m : ℝ) ≤ c ^ 2 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hle_cast : (m : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hmd
    have hinv_le : 1 / (d : ℝ) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm_pos hle_cast
    linarith
  have h1c_le : (1 - c ^ 2) - c ^ 2 / ((m : ℝ) - 1) ≤ 0 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hrew : (1 - c ^ 2) - c ^ 2 / ((m : ℝ) - 1) =
        ((m : ℝ) / ((m : ℝ) - 1)) * ((1 - 1 / (m : ℝ)) - c ^ 2) := by
      field_simp [hm_pos.ne', hne_m1]
      ring
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hm_pos.le hm1_pos.le) (by linarith)
  linarith [hre_id, hu_ge, hv_lt, h1c_le]

/-- **Benz's Quadratic Differential Operator Theorem (1934)**: if $P \in \mathbb{R}[X]$ is
hyperbolic of degree at most $d$, and $r, c \in \mathbb{R}$ satisfy
$1 - \frac{1}{d} \le c^2$, then $(1 + 2 r c \frac{d}{dX} + r^2 \frac{d^2}{dX^2}) P$ is hyperbolic
of the same degree as $P$. -/
theorem IsHyperbolic.quadDiffOp {P : ℝ[X]} (hP : P.IsHyperbolic) {d : ℕ}
    (hdeg : P.natDegree ≤ d) (r : ℝ) {c : ℝ}
    (hc : 1 - 1 / (d : ℝ) ≤ c ^ 2) :
    (Polynomial.quadDiffOp r c P).IsHyperbolic := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa using hP
  have hQ_ne : Polynomial.quadDiffOp r c P ≠ 0 := by
    intro h0
    rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hdpos
    · rw [eq_C_of_natDegree_eq_zero hd0] at h0 hP
      simp only [quadDiffOp_def, derivative_C, derivative_zero, mul_zero, add_zero] at h0
      exact hP.1 h0
    · have hnd := natDegree_quadDiffOp_eq r c P
      rw [h0, natDegree_zero] at hnd
      omega
  rcases le_or_gt P.natDegree 1 with hle1 | hge2
  · have hQdeg : (Polynomial.quadDiffOp r c P).natDegree ≤ 1 := by
      rw [natDegree_quadDiffOp_eq r c P]; exact hle1
    rcases Nat.eq_zero_or_pos (Polynomial.quadDiffOp r c P).natDegree with h0 | h1
    · rw [eq_C_of_natDegree_eq_zero h0] at hQ_ne ⊢
      exact isHyperbolic_C (C_ne_zero.mp hQ_ne)
    · have hdeg1 : (Polynomial.quadDiffOp r c P).natDegree = 1 := by omega
      have h1coeff : (Polynomial.quadDiffOp r c P).coeff 1 ≠ 0 := by
        rw [← hdeg1]; exact leadingCoeff_ne_zero.mpr hQ_ne
      rw [eq_X_add_C_of_natDegree_le_one hdeg1.le]
      exact isHyperbolic_C_mul_X_add_C h1coeff
  refine ⟨hQ_ne, fun z hz ↦ ?_⟩
  by_contra hzim
  have hPz_ne : aeval z P ≠ 0 := fun h0 ↦ hzim (hP.2 z h0)
  obtain ⟨m, hm_eq, y, hd1_eq, hd2_eq⟩ := aeval_derivative_and_second_of_splits hP hzim
  have hm2 : 2 ≤ m := by omega
  have hmd : m ≤ d := by omega
  let w : Fin m → ℂ := fun j ↦ (r : ℂ) * (z - (y j : ℂ))⁻¹
  have hw_sum : (r : ℂ) * ∑ j : Fin m, (z - (y j : ℂ))⁻¹ = ∑ j : Fin m, w j := by
    rw [Finset.mul_sum]
  have hw_sq_sum : ((r : ℂ) ^ 2) * ∑ j : Fin m, ((z - (y j : ℂ))⁻¹) ^ 2 =
      ∑ j : Fin m, (w j) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [w]; ring
  rw [quadDiffOp_def] at hz
  simp only [map_add, map_mul, aeval_C, Complex.coe_algebraMap, hd1_eq, hd2_eq] at hz
  have hdiv0 : (1 : ℂ) + ((2 * c : ℝ) : ℂ) * (∑ j : Fin m, w j) +
      ((∑ j : Fin m, w j) ^ 2 - ∑ j : Fin m, (w j) ^ 2) = 0 := by
    apply mul_left_cancel₀ hPz_ne
    push_cast at hz
    have hcalc : aeval z P * ((1 : ℂ) + ((2 * c : ℝ) : ℂ) * (∑ j : Fin m, w j) +
        ((∑ j : Fin m, w j) ^ 2 - ∑ j : Fin m, (w j) ^ 2)) =
        aeval z P + 2 * (r : ℂ) * (c : ℂ) * (aeval z P * ∑ j : Fin m, (z - (y j : ℂ))⁻¹) +
        (r : ℂ) ^ 2 * (aeval z P *
          ((∑ j : Fin m, (z - (y j : ℂ))⁻¹) ^ 2 - ∑ j : Fin m, ((z - (y j : ℂ))⁻¹) ^ 2)) := by
      push_cast
      rw [← hw_sum, ← hw_sq_sum]
      ring
    rw [hcalc, hz, mul_zero]
  let σ : ℝ := if 0 < -r * z.im then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_ne : σ ≠ 0 := by intro h0; rw [h0] at hσ_sq; norm_num at hσ_sq
  let u : Fin m → ℝ := fun j ↦ (w j).re
  let v : Fin m → ℝ := fun j ↦ σ * (w j).im
  have hv_pos : ∀ j : Fin m, 0 < v j := by
    intro j
    have hzy : z - (y j : ℂ) ≠ 0 := by
      intro h0; apply hzim
      have : z = (y j : ℂ) := sub_eq_zero.mp h0
      rw [this, Complex.ofReal_im]
    have him_wj : (w j).im = -r * z.im / Complex.normSq (z - (y j : ℂ)) := by
      simp only [w, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.inv_im, Complex.sub_im]
      ring
    have hns : 0 < Complex.normSq (z - (y j : ℂ)) := Complex.normSq_pos.mpr hzy
    have hrz_ne : -r * z.im ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hr) hzim
    dsimp [v, σ]
    rw [him_wj]
    split_ifs with hpos
    · rw [one_mul]; exact div_pos hpos hns
    · have hneg : -r * z.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) hrz_ne
      have : (-1 : ℝ) * (-r * z.im / Complex.normSq (z - (y j : ℂ))) =
          (r * z.im) / Complex.normSq (z - (y j : ℂ)) := by ring
      rw [this]
      exact div_pos (by linarith) hns
  have hw_im : ∀ j : Fin m, (w j).im = σ * v j := fun j ↦ by
    dsimp [v]; rw [← mul_assoc, ← sq, hσ_sq, one_mul]
  have hV_pos : 0 < ∑ j : Fin m, v j :=
    Finset.sum_pos (fun j _ ↦ hv_pos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_re : (∑ j : Fin m, w j).re = ∑ j : Fin m, u j := by simp [u]
  have hsum_im : (∑ j : Fin m, w j).im = σ * ∑ j : Fin m, v j := by
    simp [hw_im, Finset.mul_sum]
  have hsq_re : (∑ j : Fin m, (w j) ^ 2).re = ∑ j : Fin m, (u j ^ 2 - v j ^ 2) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq (w j), Complex.mul_re, hw_im j]
    calc
      u j * u j - σ * v j * (σ * v j) = u j ^ 2 - σ ^ 2 * v j ^ 2 := by ring
      _ = u j ^ 2 - v j ^ 2 := by rw [hσ_sq, one_mul]
  have hsq_im : (∑ j : Fin m, (w j) ^ 2).im = 2 * σ * ∑ j : Fin m, u j * v j := by
    simp only [Complex.im_sum, sq, Complex.mul_im, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw_im j]; ring
  have him0 := congr_arg Complex.im hdiv0
  rw [Complex.add_im, Complex.add_im, Complex.sub_im, hsq_im, sq (∑ j : Fin m, w j)] at him0
  simp only [Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, hsum_re, hsum_im, Complex.zero_im] at him0
  have hcU : c + ∑ j : Fin m, u j = (∑ j : Fin m, u j * v j) / ∑ j : Fin m, v j := by
    have hlin : 2 * σ * ((∑ j : Fin m, v j) * (c + ∑ j : Fin m, u j) -
        ∑ j : Fin m, u j * v j) = 0 := by linear_combination him0
    have hV0 := (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (two_ne_zero (α := ℝ)) hσ_ne)
    rw [eq_div_iff hV_pos.ne']
    linarith
  have hre0 := congr_arg Complex.re hdiv0
  rw [Complex.add_re, Complex.add_re, Complex.sub_re, hsq_re, sq (∑ j : Fin m, w j)] at hre0
  simp only [Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hsum_re, hsum_im, Complex.zero_re] at hre0
  have hre_id : (1 - c ^ 2) + (c + ∑ j : Fin m, u j) ^ 2 - (∑ j : Fin m, v j) ^ 2 -
      (∑ j : Fin m, u j ^ 2) + (∑ j : Fin m, v j ^ 2) = 0 := by
    have hσV : σ * (∑ j : Fin m, v j) * (σ * ∑ j : Fin m, v j) = (∑ j : Fin m, v j) ^ 2 := by
      calc σ * (∑ j : Fin m, v j) * (σ * ∑ j : Fin m, v j)
        = σ ^ 2 * (∑ j : Fin m, v j) ^ 2 := by ring
        _ = (∑ j : Fin m, v j) ^ 2 := by rw [hσ_sq, one_mul]
    rw [hσV, Finset.sum_sub_distrib] at hre0
    linear_combination hre0
  exact benz_real_contradiction hm2 hmd u v hv_pos c hc hcU hre_id

/-- **Sharpness of Benz's Bound $c^2 \ge 1 - 1 / d$**: for $d \ge 2$ and $c \in \mathbb{R}$
with $c^2 < 1 - 1 / d$, the polynomial `quadDiffOp 1 c (X ^ d)` is *not* hyperbolic. -/
theorem not_isHyperbolic_quadDiffOp_X_pow {d : ℕ} (hd : 2 ≤ d) {c : ℝ}
    (hc : c ^ 2 < 1 - 1 / (d : ℝ)) :
    ¬ (quadDiffOp 1 c ((X : ℝ[X]) ^ d)).IsHyperbolic := by
  intro hhyp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 2 m] at hc hhyp
  have hd_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hdisc_pos : 0 < ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) -
      ((m + 2 : ℕ) : ℝ) ^ 2 * c ^ 2 := by
    have h1 : ((m + 2 : ℕ) : ℝ) ^ 2 * c ^ 2 <
        ((m + 2 : ℕ) : ℝ) ^ 2 * (1 - 1 / ((m + 2 : ℕ) : ℝ)) :=
      mul_lt_mul_of_pos_left hc (sq_pos_of_pos hd_pos)
    have h2 : ((m + 2 : ℕ) : ℝ) ^ 2 * (1 - 1 / ((m + 2 : ℕ) : ℝ)) =
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) := by
      field_simp [hd_pos.ne']
    linarith
  let s : ℝ :=
    Real.sqrt (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) - ((m + 2 : ℕ) : ℝ) ^ 2 * c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : s ^ 2 =
      ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) - ((m + 2 : ℕ) : ℝ) ^ 2 * c ^ 2 :=
    Real.sq_sqrt hdisc_pos.le
  let z : ℂ := ((-((m + 2 : ℕ) : ℝ) * c : ℝ) : ℂ) + Complex.I * (s : ℂ)
  have hd1_X : Polynomial.derivative ((X : ℝ[X]) ^ (m + 2)) =
      C ((m + 2 : ℕ) : ℝ) * X ^ (m + 1) := by
    rw [derivative_X_pow, show m + 2 - 1 = m + 1 by omega]
  have hd2_X : Polynomial.derivative (Polynomial.derivative ((X : ℝ[X]) ^ (m + 2))) =
      C (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * X ^ m := by
    rw [hd1_X, derivative_C_mul, derivative_X_pow, show m + 1 - 1 = m by omega,
      ← mul_assoc, ← C_mul]
  have hz_zero : aeval z (quadDiffOp 1 c ((X : ℝ[X]) ^ (m + 2))) = 0 := by
    rw [quadDiffOp_def, hd2_X, hd1_X]
    simp only [one_pow, C_1, one_mul, mul_one, map_add, map_mul, map_pow, aeval_X, aeval_C,
      Complex.coe_algebraMap]
    have hquad : z ^ 2 + ((2 * c : ℝ) : ℂ) * ((m + 2 : ℕ) : ℂ) * z +
        ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) = 0 := by
      dsimp [z]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hsC : (s : ℂ) ^ 2 =
          ((((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) -
            ((m + 2 : ℕ) : ℝ) ^ 2 * c ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast hs_sq
      push_cast at hsC ⊢
      calc
        (-((m : ℂ) + 2) * (c : ℂ) + Complex.I * (s : ℂ)) ^ 2 +
            2 * (c : ℂ) * ((m : ℂ) + 2) * (-((m : ℂ) + 2) * (c : ℂ) + Complex.I * (s : ℂ)) +
            ((m : ℂ) + 2) * ((m : ℂ) + 1)
          = -((m : ℂ) + 2) ^ 2 * (c : ℂ) ^ 2 + Complex.I ^ 2 * (s : ℂ) ^ 2 +
              ((m : ℂ) + 2) * ((m : ℂ) + 1) := by ring
        _ = 0 := by rw [hI2, hsC]; ring
    have hsplit_pow1 : z ^ (m + 2) = z ^ m * z ^ 2 := pow_add z m 2
    have hsplit_pow2 : z ^ (m + 1) = z ^ m * z := pow_succ z m
    rw [hsplit_pow1, hsplit_pow2]
    push_cast at hquad ⊢
    linear_combination z ^ m * hquad
  have hzim := hhyp.2 z hz_zero
  simp [z, hs_pos.ne'] at hzim

end Polynomial
