/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lacunary Holomorphic Pairs with Prescribed Radial Boundary Growth

Constructs, for every exponent $\delta > 0$, a pair of holomorphic functions $f_1, f_2$ on the
open unit disc `Metric.ball (0 : ℂ) 1` whose modulus sum $|f_1(z)| + |f_2(z)|$ satisfies the
two-sided radial growth estimate
$$c (1 - |z|)^{-\delta} \le |f_1(z)| + |f_2(z)| \le C (1 - |z|)^{-\delta}$$
for all $z \in \mathbb{D}$, with constants $0 < c \le C$ depending only on $\delta$, following the
lacunary power series splitting of Gröhn, Peláez, and Rättyä, proved under standard Lean axioms.

The construction chooses a rapidly growing integer base $b \ge 4$ with $b^\delta \ge 4$ and
$b^{2\delta} e^{-(b - 1)} \le 1/8$, and splits the lacunary series
$\sum_{m \ge 1} b^{m\delta} z^{b^m}$ into even-index and odd-index subseries
$f_1(z) = 1 + \sum_{k \ge 0} b^{2(k+1)\delta} z^{b^{2(k+1)}}$ and
$f_2(z) = \sum_{k \ge 0} b^{(2k+1)\delta} z^{b^{2k+1}}$. On each dyadic radial shell
$b^M \le (-\log |z|)^{-1} < b^{M+1}$, the single dominant term
$b^{M\delta} |z|^{b^M} \ge e^{-1} b^{M\delta}$ lies in either $f_1$ (for $M$ even) or $f_2$
(for $M$ odd) and dominates the remaining tail and head of that subseries.

## Main declarations

* `Complex.exists_holomorphic_pair_norm_add_asymp`:
  existence of holomorphic functions $f_1, f_2$ on `Metric.ball (0 : ℂ) 1` and constants
  $0 < c \le C$ such that
  $c (1 - \|z\|)^{-\delta} \le \|f_1(z)\| + \|f_2(z)\| \le C (1 - \|z\|)^{-\delta}$ for all
  $z \in \mathrm{ball}(0, 1)$.
* `Complex.not_exists_holomorphic_rpow_lower_bound`:
  sharpness witness showing that no single holomorphic function $f$ on `Metric.ball (0 : ℂ) 1` can
  satisfy $c (1 - \|z\|)^{-\delta} \le \|f(z)\|$ everywhere on the open unit disc for $\delta > 0$
  and $c > 0$.
* `Complex.norm_add_asymp_unbounded`:
  unboundedness and nonvanishing at the origin for any function pair satisfying the two-sided
  $(1 - \|z\|)^{-\delta}$ growth estimate on `Metric.ball (0 : ℂ) 1`.
-/

public section

namespace Complex

open Metric Filter Topology

section LacunaryHolomorphicPair

private lemma sq_succ_add_one_le_four_pow_succ (k : ℕ) : (k + 1) ^ 2 + 1 ≤ 4 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc (k + 1 + 1) ^ 2 + 1 = (k + 1) ^ 2 + 2 * k + 4 := by ring
      _ ≤ 4 * ((k + 1) ^ 2 + 1) := by nlinarith
      _ ≤ 4 * 4 ^ (k + 1) := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (k + 1 + 1) := (pow_succ' 4 (k + 1)).symm

private lemma mul_sub_one_le_pow_succ {b : ℕ} (hb : 4 ≤ b) (j : ℕ) :
    (j + 1) * (b - 1) ≤ b ^ (j + 1) := by
  induction j with
  | zero => simp only [zero_add, one_mul, pow_one]; omega
  | succ j ih =>
    have hb_le : b - 1 ≤ b ^ (j + 1) := by
      have h1 : b ≤ b ^ (j + 1) := le_self_pow₀ (by omega) (Nat.succ_ne_zero j); omega
    calc (j + 2) * (b - 1) = (j + 1) * (b - 1) + (b - 1) := by ring
      _ ≤ 2 * b ^ (j + 1) := by omega
      _ ≤ b * b ^ (j + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = b ^ (j + 2) := (pow_succ' b (j + 1)).symm

private lemma exists_lacunary_base {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℕ, 4 ≤ b ∧ 4 ≤ (b : ℝ) ^ δ ∧
      (b : ℝ) ^ (2 * δ) * Real.exp (-(b : ℝ) + 1) ≤ 1 / 8 := by
  let K : ℕ := ⌈2 * δ⌉₊
  let b : ℕ := max 4 (max (⌈(4 : ℝ) ^ (1 / δ)⌉₊ + 1)
    (⌈8 * (2 : ℝ) ^ K * ((K + 1).factorial : ℝ)⌉₊ + 2))
  have hb4 : 4 ≤ b := le_max_left _ _
  have hb_real : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb4
  refine ⟨b, hb4, ?_, ?_⟩
  · have h1 : (⌈(4 : ℝ) ^ (1 / δ)⌉₊ : ℝ) + 1 ≤ (b : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    have hrpow := Real.rpow_le_rpow (by positivity)
      (by linarith [Nat.le_ceil ((4 : ℝ) ^ (1 / δ))] : (4 : ℝ) ^ (1 / δ) ≤ (b : ℝ)) hδ.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at hrpow
  · have hrpow_K : (b : ℝ) ^ (2 * δ) ≤ (b : ℝ) ^ K := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil (2 * δ))
    have hpow_le : (b : ℝ) ^ K ≤ 2 ^ K * ((b : ℝ) - 1) ^ K := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) K
    have h1 : (⌈8 * (2 : ℝ) ^ K * ((K + 1).factorial : ℝ)⌉₊ : ℝ) + 2 ≤ (b : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _) :
        ⌈8 * (2 : ℝ) ^ K * ((K + 1).factorial : ℝ)⌉₊ + 2 ≤ b)
    have hlarge : 8 * (2 : ℝ) ^ K * ((K + 1).factorial : ℝ) ≤ (b : ℝ) - 1 := by
      linarith [Nat.le_ceil (8 * (2 : ℝ) ^ K * ((K + 1).factorial : ℝ))]
    have hfac_pos : (0 : ℝ) < ((K + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hexp_ge : 8 * (b : ℝ) ^ (2 * δ) ≤ Real.exp ((b : ℝ) - 1) := by
      have hstep : 8 * (2 ^ K * ((b : ℝ) - 1) ^ K) ≤
          ((b : ℝ) - 1) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
        rw [le_div_iff₀ hfac_pos, pow_succ]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (b : ℝ) - 1) K]
      linarith [Real.pow_div_factorial_le_exp ((b : ℝ) - 1) (by linarith) (K + 1)]
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos (-(b : ℝ) + 1)).le
    rw [← Real.exp_add, show ((b : ℝ) - 1) + (-(b : ℝ) + 1) = 0 by ring, Real.exp_zero] at hmul
    linarith

private noncomputable def lacTerm (b : ℕ) (δ : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  (((b : ℝ) ^ ((m : ℝ) * δ) : ℝ) : ℂ) * z ^ (b ^ m)

private lemma norm_lacTerm (b : ℕ) (δ : ℝ) (m : ℕ) (z : ℂ) :
    ‖lacTerm b δ m z‖ = (b : ℝ) ^ ((m : ℝ) * δ) * ‖z‖ ^ (b ^ m) := by
  dsimp [lacTerm]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg b) _),
    norm_pow]

private lemma summable_lacunary_deriv_subseq {b : ℕ} (hb : 4 ≤ b) {δ : ℝ} (hδ : 0 < δ)
    {φ : ℕ → ℕ} (hφ_lo : ∀ k, k + 1 ≤ φ k) (hφ_hi : ∀ k, φ k ≤ 2 * k + 2)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable fun k : ℕ ↦
      (b : ℝ) ^ ((φ k : ℝ) * δ) * ((b ^ φ k : ℕ) : ℝ) * R ^ (b ^ φ k - 1) := by
  let C₀ : ℝ := (b : ℝ) ^ (δ + 1)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (by positivity [hb]) _
  have hC₀_ge : 1 ≤ C₀ := Real.one_le_rpow hb1 (by linarith)
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by positivity : 0 < 2 * C₀ ^ 2)) hR1
  have hbound : ∀ j : ℕ,
      (b : ℝ) ^ ((φ (j + K₀) : ℝ) * δ) * ((b ^ φ (j + K₀) : ℕ) : ℝ) *
          R ^ (b ^ φ (j + K₀) - 1) ≤ (1 / 2 : ℝ) ^ (j + K₀ + 1) := by
    intro j
    let k : ℕ := j + K₀
    have hk_pow : (k + 1) ^ 2 ≤ b ^ φ k - 1 := by
      have h4 := sq_succ_add_one_le_four_pow_succ k
      have hb_k : 4 ^ (k + 1) ≤ b ^ (k + 1) := Nat.pow_le_pow_left hb (k + 1)
      have hb_φ : b ^ (k + 1) ≤ b ^ φ k := Nat.pow_le_pow_right (by omega) (hφ_lo k)
      omega
    have hcoeff : (b : ℝ) ^ ((φ k : ℝ) * δ) * ((b ^ φ k : ℕ) : ℝ) ≤ C₀ ^ (2 * (k + 1)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (b : ℝ) (φ k), ← Real.rpow_add (by positivity [hb])]
      have hexp : (φ k : ℝ) * δ + (φ k : ℝ) = (δ + 1) * (φ k : ℝ) := by ring
      rw [hexp, Real.rpow_mul (Nat.cast_nonneg b), Real.rpow_natCast]
      exact pow_le_pow_right₀ hC₀_ge (by have := hφ_hi k; omega)
    have hR_pow : R ^ (b ^ φ k - 1) ≤ (R ^ (k + 1)) ^ (k + 1) := by
      rw [← pow_mul, ← sq]; exact pow_le_pow_of_le_one hR0 hR1.le hk_pow
    have hRK : R ^ (k + 1) ≤ (2 * C₀ ^ 2)⁻¹ :=
      (pow_le_pow_of_le_one hR0 hR1.le (by dsimp [k]; omega)).trans hK₀.le
    calc (b : ℝ) ^ ((φ k : ℝ) * δ) * ((b ^ φ k : ℕ) : ℝ) * R ^ (b ^ φ k - 1)
        ≤ C₀ ^ (2 * (k + 1)) * (R ^ (k + 1)) ^ (k + 1) :=
          mul_le_mul hcoeff hR_pow (by positivity) (by positivity)
      _ = (C₀ ^ 2 * R ^ (k + 1)) ^ (k + 1) := by rw [mul_pow, ← pow_mul C₀ 2 (k + 1)]
      _ ≤ (C₀ ^ 2 * (2 * C₀ ^ 2)⁻¹) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hRK (by positivity)) _
      _ = (1 / 2 : ℝ) ^ (k + 1) := by congr 1; field_simp [hC₀_pos.ne']
  rw [← summable_nat_add_iff K₀]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound
    (summable_geometric_two.comp_injective fun _ _ h ↦ by omega)

private lemma summable_lacTerm_subseq {b : ℕ} (hb : 4 ≤ b) {δ : ℝ} (hδ : 0 < δ)
    {φ : ℕ → ℕ} (hφ_lo : ∀ k, k + 1 ≤ φ k) (hφ_hi : ∀ k, φ k ≤ 2 * k + 2)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Summable fun k : ℕ ↦ lacTerm b δ (φ k) z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_lacunary_deriv_subseq hb hδ hφ_lo hφ_hi (norm_nonneg z) hz1).mul_right ‖z‖)
  rw [norm_lacTerm]
  have hpos : 1 ≤ b ^ φ k := Nat.one_le_pow _ _ (by omega)
  have hpow_eq : ‖z‖ ^ (b ^ φ k) = ‖z‖ ^ (b ^ φ k - 1) * ‖z‖ := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
  rw [hpow_eq]
  have hge1 : (1 : ℝ) ≤ ((b ^ φ k : ℕ) : ℝ) := by exact_mod_cast hpos
  calc (b : ℝ) ^ ((φ k : ℝ) * δ) * (‖z‖ ^ (b ^ φ k - 1) * ‖z‖)
      = (b : ℝ) ^ ((φ k : ℝ) * δ) * 1 * ‖z‖ ^ (b ^ φ k - 1) * ‖z‖ := by ring
    _ ≤ (b : ℝ) ^ ((φ k : ℝ) * δ) * ((b ^ φ k : ℕ) : ℝ) * ‖z‖ ^ (b ^ φ k - 1) * ‖z‖ := by gcongr

private lemma differentiableOn_lacTerm_subseq {b : ℕ} (hb : 4 ≤ b) {δ : ℝ} (hδ : 0 < δ)
    {φ : ℕ → ℕ} (hφ_lo : ∀ k, k + 1 ≤ φ k) (hφ_hi : ∀ k, φ k ≤ 2 * k + 2) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑' k : ℕ, lacTerm b δ (φ k) z) (ball (0 : ℂ) 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let R : ℝ := (‖z‖ + 1) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg z]
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have hzR : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; dsimp [R]; linarith
  have hderiv : HasDerivAt (fun w : ℂ ↦ ∑' k : ℕ, lacTerm b δ (φ k) w)
      (∑' k : ℕ, (((b : ℝ) ^ ((φ k : ℝ) * δ) : ℝ) : ℂ) *
        (((b ^ φ k : ℕ) : ℂ) * z ^ (b ^ φ k - 1))) z := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun k (w : ℂ) ↦ lacTerm b δ (φ k) w)
      (g' := fun k (w : ℂ) ↦ (((b : ℝ) ^ ((φ k : ℝ) * δ) : ℝ) : ℂ) *
        (((b ^ φ k : ℕ) : ℂ) * w ^ (b ^ φ k - 1)))
      (summable_lacunary_deriv_subseq hb hδ hφ_lo hφ_hi hR_pos.le hR_lt)
      isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
      (fun k w _ ↦ (hasDerivAt_pow (b ^ φ k) w).const_mul _)
      (fun k w hw ↦ ?_) hzR (summable_lacTerm_subseq hb hδ hφ_lo hφ_hi hz) hzR
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg b) _),
      Complex.norm_natCast, norm_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le _) (by positivity)
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma summable_mul_one_eighth_succ (c : ℝ) :
    Summable fun j : ℕ ↦ c * (1 / 8 : ℝ) ^ (j + 1) := by
  simpa only [pow_succ', ← mul_assoc] using
    (summable_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (c * (1 / 8 : ℝ))

private lemma tsum_one_eighth_succ : ∑' j : ℕ, (1 / 8 : ℝ) ^ (j + 1) = 1 / 7 := by
  simp_rw [pow_succ', tsum_mul_left]
  rw [tsum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)]; norm_num

private lemma tsum_one_sixteenth_succ : ∑' j : ℕ, (1 / 16 : ℝ) ^ (j + 1) = 1 / 15 := by
  simp_rw [pow_succ', tsum_mul_left]
  rw [tsum_geometric_of_lt_one (r := (1 / 16 : ℝ)) (by norm_num) (by norm_num)]; norm_num

private lemma tsum_comp_le_tsum {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ n, 0 ≤ f n)
    {φ : ℕ → ℕ} (hφ : Function.Injective φ) :
    ∑' k : ℕ, f (φ k) ≤ ∑' m : ℕ, f m :=
  (hf.comp_injective hφ).tsum_le_tsum_of_inj φ hφ (fun _ _ ↦ hf0 _) (fun _ ↦ le_rfl) hf

private lemma tail_term_le_one_eighth_pow {b : ℕ} (hb4 : 4 ≤ b) {δ : ℝ}
    (hbtail : (b : ℝ) ^ (2 * δ) * Real.exp (-(b : ℝ) + 1) ≤ 1 / 8)
    {r : ℝ} (hr0 : 0 ≤ r) {M : ℕ}
    (hr_exp : r ^ (b ^ (M + 1)) ≤ Real.exp (-1)) (j : ℕ) :
    (b : ℝ) ^ (((M + 2 * (j + 1) : ℕ) : ℝ) * δ) * r ^ (b ^ (M + 2 * (j + 1))) ≤
      (b : ℝ) ^ ((M : ℝ) * δ) * (1 / 8 : ℝ) ^ (j + 1) := by
  have hpow_eq : b ^ (M + 2 * (j + 1)) = b ^ (M + 1) * b ^ (2 * j + 1) := by
    rw [← pow_add]; congr 1; omega
  have hr_pow : r ^ (b ^ (M + 2 * (j + 1))) ≤ Real.exp (-((j + 1 : ℝ) * ((b : ℝ) - 1))) := by
    rw [hpow_eq, pow_mul]
    calc (r ^ (b ^ (M + 1))) ^ (b ^ (2 * j + 1))
        ≤ (Real.exp (-1)) ^ (b ^ (2 * j + 1)) := pow_le_pow_left₀ (pow_nonneg hr0 _) hr_exp _
      _ = Real.exp (-((b ^ (2 * j + 1) : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-((j + 1 : ℝ) * ((b : ℝ) - 1))) := by
          refine Real.exp_le_exp.mpr (neg_le_neg ?_)
          have h12 : (((j + 1) * (b - 1) : ℕ) : ℝ) ≤ ((b ^ (2 * j + 1) : ℕ) : ℝ) := by
            exact_mod_cast (mul_sub_one_le_pow_succ hb4 j).trans
              (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
            Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at h12
          exact h12
  have hcoeff_eq : (b : ℝ) ^ (((M + 2 * (j + 1) : ℕ) : ℝ) * δ) =
      (b : ℝ) ^ ((M : ℝ) * δ) * ((b : ℝ) ^ (2 * δ)) ^ (j + 1) := by
    rw [← Real.rpow_natCast ((b : ℝ) ^ (2 * δ)), ← Real.rpow_mul (Nat.cast_nonneg b),
      ← Real.rpow_add (by positivity [hb4])]
    congr 1; push_cast; ring
  rw [hcoeff_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg b) _)
  calc ((b : ℝ) ^ (2 * δ)) ^ (j + 1) * r ^ (b ^ (M + 2 * (j + 1)))
      ≤ ((b : ℝ) ^ (2 * δ)) ^ (j + 1) * Real.exp (-((j + 1 : ℝ) * ((b : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hr_pow (by positivity)
    _ = ((b : ℝ) ^ (2 * δ) * Real.exp (-(b : ℝ) + 1)) ^ (j + 1) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 3; push_cast; ring
    _ ≤ (1 / 8 : ℝ) ^ (j + 1) := pow_le_pow_left₀ (by positivity) hbtail (j + 1)

private noncomputable def lacEven (b : ℕ) (δ : ℝ) (z : ℂ) : ℂ :=
  1 + ∑' k : ℕ, lacTerm b δ (2 * (k + 1)) z

private noncomputable def lacOdd (b : ℕ) (δ : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, lacTerm b δ (2 * k + 1) z

private lemma differentiableOn_lacEven {b : ℕ} (hb4 : 4 ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    DifferentiableOn ℂ (lacEven b δ) (ball (0 : ℂ) 1) :=
  (differentiableOn_const (1 : ℂ)).add
    (differentiableOn_lacTerm_subseq hb4 hδ (fun _ ↦ by omega) (fun _ ↦ by omega))

private lemma differentiableOn_lacOdd {b : ℕ} (hb4 : 4 ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    DifferentiableOn ℂ (lacOdd b δ) (ball (0 : ℂ) 1) :=
  differentiableOn_lacTerm_subseq hb4 hδ (fun _ ↦ by omega) (fun _ ↦ by omega)

private lemma lacPair_small_norm_bound {b : ℕ} (hb4 : 4 ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hbtail : (b : ℝ) ^ (2 * δ) * Real.exp (-(b : ℝ) + 1) ≤ 1 / 8)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hsmall : ‖z‖ ≤ Real.exp (-1 / (b : ℝ))) :
    6 / 7 * (1 - Real.exp (-1 / (b : ℝ))) ^ δ * (1 - ‖z‖) ^ (-δ) ≤
        ‖lacEven b δ z‖ + ‖lacOdd b δ z‖ ∧
      ‖lacEven b δ z‖ + ‖lacOdd b δ z‖ ≤
        (1 + (b : ℝ) ^ δ) * (8 / 7) * (1 - ‖z‖) ^ (-δ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hexp_lt_one : Real.exp (-1 / (b : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos one_pos hb_pos))
  have hsum₁_norm : Summable fun k : ℕ ↦ ‖lacTerm b δ (2 * (k + 1)) z‖ :=
    (summable_lacTerm_subseq hb4 hδ (φ := fun k ↦ 2 * (k + 1))
      (fun _ ↦ by omega) (fun _ ↦ by omega) hz).norm
  have hsum₂_norm : Summable fun k : ℕ ↦ ‖lacTerm b δ (2 * k + 1) z‖ :=
    (summable_lacTerm_subseq hb4 hδ (φ := fun k ↦ 2 * k + 1)
      (fun _ ↦ by omega) (fun _ ↦ by omega) hz).norm
  have hpow_b : ‖z‖ ^ b ≤ Real.exp (-1) := by
    calc ‖z‖ ^ b ≤ (Real.exp (-1 / (b : ℝ))) ^ b := pow_le_pow_left₀ hz0 hsmall b
      _ = Real.exp (-((b : ℝ) * (1 / (b : ℝ)))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = Real.exp (-1) := by congr 1; field_simp [hb_pos.ne']
  have htail₁ : ∑' k : ℕ, ‖lacTerm b δ (2 * (k + 1)) z‖ ≤ 1 / 7 := by
    have hterm : ∀ k : ℕ, ‖lacTerm b δ (2 * (k + 1)) z‖ ≤ 1 * (1 / 8 : ℝ) ^ (k + 1) := fun k ↦ by
      rw [norm_lacTerm, one_mul]
      simpa only [zero_add, Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul, pow_one] using
        tail_term_le_one_eighth_pow hb4 hbtail hz0 (M := 0) (by simpa using hpow_b) k
    calc ∑' k : ℕ, ‖lacTerm b δ (2 * (k + 1)) z‖
        ≤ ∑' k : ℕ, 1 * (1 / 8 : ℝ) ^ (k + 1) :=
          hsum₁_norm.tsum_le_tsum hterm (summable_mul_one_eighth_succ 1)
      _ = 1 / 7 := by simp only [one_mul, tsum_one_eighth_succ]
  have htail₂ : ∑' k : ℕ, ‖lacTerm b δ (2 * k + 1) z‖ ≤ (b : ℝ) ^ δ * (8 / 7) := by
    rw [← hsum₂_norm.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    have h0 : ‖lacTerm b δ (2 * 0 + 1) z‖ ≤ (b : ℝ) ^ δ := by
      rw [norm_lacTerm]; simp only [mul_zero, zero_add, Nat.cast_one, one_mul]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz0 hz1.le)
    have hrest : ∑' j : ℕ, ‖lacTerm b δ (2 * (j + 1) + 1) z‖ ≤ (b : ℝ) ^ δ * (1 / 7) := by
      have hterm : ∀ j : ℕ, ‖lacTerm b δ (2 * (j + 1) + 1) z‖ ≤
          (b : ℝ) ^ δ * (1 / 8 : ℝ) ^ (j + 1) := fun j ↦ by
        rw [norm_lacTerm]
        have hr_b2 : ‖z‖ ^ (b ^ 2) ≤ Real.exp (-1) :=
          (pow_le_pow_of_le_one hz0 hz1.le (le_self_pow₀ (by omega) two_ne_zero)).trans hpow_b
        have h := tail_term_le_one_eighth_pow hb4 hbtail hz0 (M := 1) hr_b2 j
        have heq : 1 + 2 * (j + 1) = 2 * (j + 1) + 1 := by omega
        rwa [heq, Nat.cast_one, one_mul] at h
      calc ∑' j : ℕ, ‖lacTerm b δ (2 * (j + 1) + 1) z‖
          ≤ ∑' j : ℕ, (b : ℝ) ^ δ * (1 / 8 : ℝ) ^ (j + 1) :=
            (hsum₂_norm.comp_injective fun _ _ h ↦ by omega).tsum_le_tsum hterm
              (summable_mul_one_eighth_succ _)
        _ = (b : ℝ) ^ δ * ∑' j : ℕ, (1 / 8 : ℝ) ^ (j + 1) := tsum_mul_left
        _ = (b : ℝ) ^ δ * (1 / 7) := by rw [tsum_one_eighth_succ]
    linarith
  have hf₁_lo : 6 / 7 ≤ ‖lacEven b δ z‖ := by
    have h1 : 1 - ‖∑' k : ℕ, lacTerm b δ (2 * (k + 1)) z‖ ≤ ‖lacEven b δ z‖ := by
      dsimp [lacEven]
      simpa only [norm_one, norm_neg, sub_neg_eq_add] using
        norm_sub_norm_le (1 : ℂ) (-(∑' k : ℕ, lacTerm b δ (2 * (k + 1)) z))
    linarith [norm_tsum_le_tsum_norm hsum₁_norm]
  have hf₁_hi : ‖lacEven b δ z‖ ≤ 8 / 7 := by
    dsimp [lacEven]
    calc ‖(1 : ℂ) + ∑' k : ℕ, lacTerm b δ (2 * (k + 1)) z‖
        ≤ 1 + ‖∑' k : ℕ, lacTerm b δ (2 * (k + 1)) z‖ := by simpa using norm_add_le (1 : ℂ) _
      _ ≤ 1 + ∑' k : ℕ, ‖lacTerm b δ (2 * (k + 1)) z‖ :=
          add_le_add_right (norm_tsum_le_tsum_norm hsum₁_norm) 1
      _ ≤ 8 / 7 := by linarith
  have hf₂_hi : ‖lacOdd b δ z‖ ≤ (b : ℝ) ^ δ * (8 / 7) :=
    (norm_tsum_le_tsum_norm hsum₂_norm).trans htail₂
  refine ⟨?_, ?_⟩
  · have hrpow_le : (1 - ‖z‖) ^ (-δ) ≤ (1 - Real.exp (-1 / (b : ℝ))) ^ (-δ) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (sub_pos.mpr hexp_lt_one).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (sub_pos.mpr hexp_lt_one) δ)
        (Real.rpow_le_rpow (sub_pos.mpr hexp_lt_one).le (by linarith) hδ.le)
    calc 6 / 7 * (1 - Real.exp (-1 / (b : ℝ))) ^ δ * (1 - ‖z‖) ^ (-δ)
        ≤ 6 / 7 * ((1 - Real.exp (-1 / (b : ℝ))) ^ δ * (1 - Real.exp (-1 / (b : ℝ))) ^ (-δ)) := by
          nlinarith [Real.rpow_pos_of_pos (sub_pos.mpr hexp_lt_one) δ]
      _ = 6 / 7 := by
          rw [← Real.rpow_add (sub_pos.mpr hexp_lt_one), add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ ‖lacEven b δ z‖ + ‖lacOdd b δ z‖ := by linarith [norm_nonneg (lacOdd b δ z)]
  · have h1_le_rpow : 1 ≤ (1 - ‖z‖) ^ (-δ) := by
      rw [Real.rpow_neg (by linarith)]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos (by linarith) δ)).mpr
        (Real.rpow_le_one (by linarith) (by linarith) hδ.le)
    calc ‖lacEven b δ z‖ + ‖lacOdd b δ z‖
        ≤ (1 + (b : ℝ) ^ δ) * (8 / 7) * 1 := by linarith
      _ ≤ (1 + (b : ℝ) ^ δ) * (8 / 7) * (1 - ‖z‖) ^ (-δ) := by gcongr

private lemma lacFull_tsum_le {b : ℕ} (hb4 : 4 ≤ b) {δ : ℝ} (hδ : 0 < δ) (hbδ : 4 ≤ (b : ℝ) ^ δ)
    (hbtail : (b : ℝ) ^ (2 * δ) * Real.exp (-(b : ℝ) + 1) ≤ 1 / 8)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {M : ℕ}
    (hz_pow_M1 : ‖z‖ ^ (b ^ (M + 1)) ≤ Real.exp (-1)) :
    ∑' m : ℕ, ‖lacTerm b δ m z‖ ≤ (4 / 3 + (b : ℝ) ^ δ * (8 / 7)) * (b : ℝ) ^ ((M : ℝ) * δ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  let BM : ℝ := (b : ℝ) ^ ((M : ℝ) * δ)
  have hBM_pos : 0 < BM := Real.rpow_pos_of_pos hb_pos _
  have hfull_sum : Summable fun m : ℕ ↦ ‖lacTerm b δ m z‖ := by
    rw [← summable_nat_add_iff 1]
    exact (summable_lacTerm_subseq hb4 hδ (φ := fun m ↦ m + 1)
      (fun _ ↦ le_rfl) (fun m ↦ by omega) hz).norm
  rw [← hfull_sum.sum_add_tsum_nat_add (M + 1)]
  have hhead : ∑ m ∈ Finset.range (M + 1), ‖lacTerm b δ m z‖ ≤ 4 / 3 * BM := by
    have hterm : ∀ m ∈ Finset.range (M + 1), ‖lacTerm b δ m z‖ ≤ BM * (1 / 4 : ℝ) ^ (M - m) := by
      intro m hm
      have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [norm_lacTerm]
      have hq : ((b : ℝ) ^ δ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hbδ
      have hcoeff : (b : ℝ) ^ ((m : ℝ) * δ) = BM * (((b : ℝ) ^ δ)⁻¹) ^ (M - m) := by
        dsimp [BM]
        rw [inv_pow, ← Real.rpow_natCast ((b : ℝ) ^ δ), ← Real.rpow_mul hb_pos.le,
          ← Real.rpow_neg hb_pos.le, ← Real.rpow_add hb_pos]
        congr 1; rw [Nat.cast_sub hm_le]; ring
      calc (b : ℝ) ^ ((m : ℝ) * δ) * ‖z‖ ^ (b ^ m)
          ≤ (b : ℝ) ^ ((m : ℝ) * δ) * 1 :=
            (mul_le_of_le_one_right (Real.rpow_nonneg hb_pos.le ((m : ℝ) * δ))
              (pow_le_one₀ (n := b ^ m) hz0 hz1.le)).trans_eq (mul_one _).symm
        _ = BM * (((b : ℝ) ^ δ)⁻¹) ^ (M - m) := by rw [mul_one, hcoeff]
        _ ≤ BM * (1 / 4 : ℝ) ^ (M - m) := by gcongr
    calc ∑ m ∈ Finset.range (M + 1), ‖lacTerm b δ m z‖
        ≤ BM * ∑ m ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ (M - m) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ = BM * ∑ j ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ j := by
          congr 1; simpa only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] using
            Finset.sum_range_reflect (fun j ↦ (1 / 4 : ℝ) ^ j) (M + 1)
      _ ≤ BM * ∑' j : ℕ, (1 / 4 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left
            ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
              (by norm_num)).sum_le_tsum _ fun _ _ ↦ by positivity) hBM_pos.le
      _ = 4 / 3 * BM := by
          rw [tsum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)]; ring
  have htail : ∑' j : ℕ, ‖lacTerm b δ (j + (M + 1)) z‖ ≤ (b : ℝ) ^ δ * (8 / 7) * BM := by
    have hterm : ∀ j : ℕ, ‖lacTerm b δ (j + (M + 1)) z‖ ≤
        (b : ℝ) ^ δ * BM * (if j = 0 then 1 else (1 / 8 : ℝ) ^ j) := by
      intro j
      rcases j with _ | j
      · simp only [zero_add, ↓reduceIte, mul_one, norm_lacTerm]
        have h2 : (b : ℝ) ^ (((M + 1 : ℕ) : ℝ) * δ) = (b : ℝ) ^ δ * BM := by
          dsimp [BM]; push_cast; rw [add_mul, one_mul, Real.rpow_add hb_pos, mul_comm]
        rw [h2]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz0 hz1.le)
      · simp only [Nat.succ_ne_zero, ↓reduceIte, norm_lacTerm]
        have hr_pow : ‖z‖ ^ (b ^ (j + 1 + (M + 1))) ≤
            Real.exp (-((j + 1 : ℝ) * ((b : ℝ) - 1))) := by
          calc ‖z‖ ^ (b ^ (j + 1 + (M + 1)))
              ≤ (‖z‖ ^ (b ^ (M + 1))) ^ (b ^ (j + 1)) := by
                rw [← pow_mul]; exact le_of_eq (by rw [← pow_add]; congr 2; omega)
            _ ≤ (Real.exp (-1)) ^ (b ^ (j + 1)) := pow_le_pow_left₀ (by positivity) hz_pow_M1 _
            _ = Real.exp (-((b ^ (j + 1) : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ Real.exp (-((j + 1 : ℝ) * ((b : ℝ) - 1))) := by
                refine Real.exp_le_exp.mpr (neg_le_neg ?_)
                have hcast : (((j + 1) * (b - 1) : ℕ) : ℝ) ≤ ((b ^ (j + 1) : ℕ) : ℝ) := by
                  exact_mod_cast mul_sub_one_le_pow_succ hb4 j
                rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
                  Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hcast
        have hcoeff : (b : ℝ) ^ (((j + 1 + (M + 1) : ℕ) : ℝ) * δ) ≤
            (b : ℝ) ^ δ * BM * ((b : ℝ) ^ (2 * δ)) ^ (j + 1) := by
          dsimp [BM]
          rw [← Real.rpow_natCast ((b : ℝ) ^ (2 * δ)), ← Real.rpow_mul hb_pos.le,
            ← Real.rpow_add hb_pos, ← Real.rpow_add hb_pos]
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ b)) ?_
          push_cast; nlinarith [hδ]
        calc (b : ℝ) ^ (((j + 1 + (M + 1) : ℕ) : ℝ) * δ) * ‖z‖ ^ (b ^ (j + 1 + (M + 1)))
            ≤ ((b : ℝ) ^ δ * BM * ((b : ℝ) ^ (2 * δ)) ^ (j + 1)) *
                Real.exp (-((j + 1 : ℝ) * ((b : ℝ) - 1))) :=
              mul_le_mul hcoeff hr_pow (by positivity) (by positivity)
          _ = (b : ℝ) ^ δ * BM *
                ((b : ℝ) ^ (2 * δ) * Real.exp (-(b : ℝ) + 1)) ^ (j + 1) := by
              rw [mul_assoc, mul_pow, ← Real.exp_nat_mul]; congr 3; push_cast; ring
          _ ≤ (b : ℝ) ^ δ * BM * (1 / 8 : ℝ) ^ (j + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbtail _) (by positivity)
    have htsum_rhs : Summable fun j : ℕ ↦
        (b : ℝ) ^ δ * BM * (if j = 0 then (1 : ℝ) else (1 / 8 : ℝ) ^ j) := by
      rw [← summable_nat_add_iff 1]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      simpa only [pow_succ', ← mul_assoc] using
        (summable_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)).mul_left
          ((b : ℝ) ^ δ * BM * (1 / 8 : ℝ))
    calc ∑' j : ℕ, ‖lacTerm b δ (j + (M + 1)) z‖
        ≤ ∑' j : ℕ, (b : ℝ) ^ δ * BM * (if j = 0 then (1 : ℝ) else (1 / 8 : ℝ) ^ j) :=
          (hfull_sum.comp_injective fun _ _ h ↦ by omega).tsum_le_tsum hterm htsum_rhs
      _ = (b : ℝ) ^ δ * BM + ∑' j : ℕ, (b : ℝ) ^ δ * BM * (1 / 8 : ℝ) ^ (j + 1) := by
          rw [← htsum_rhs.sum_add_tsum_nat_add 1, Finset.sum_range_one]; simp
      _ = (b : ℝ) ^ δ * (8 / 7) * BM := by rw [tsum_mul_left, tsum_one_eighth_succ]; ring
  linarith

private lemma lacSubseq_near_boundary_lower {b : ℕ} (hb4 : 4 ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hbδ : 4 ≤ (b : ℝ) ^ δ) (hbtail : (b : ℝ) ^ (2 * δ) * Real.exp (-(b : ℝ) + 1) ≤ 1 / 8)
    {φ : ℕ → ℕ} (hφ_lo : ∀ k, k + 1 ≤ φ k) (hφ_hi : ∀ k, φ k ≤ 2 * k + 2)
    (hφ_step : ∀ k, φ (k + 1) = φ k + 2)
    {a₀ : ℂ} {K : ℕ} (ha₀ : ‖a₀‖ ≤ (b : ℝ) ^ ((φ K : ℝ) * δ) * (1 / 16 : ℝ) ^ (K + 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz_pow_M_ge : Real.exp (-1) ≤ ‖z‖ ^ (b ^ φ K))
    (hz_pow_M1 : ‖z‖ ^ (b ^ (φ K + 1)) ≤ Real.exp (-1)) :
    1 / 12 * (b : ℝ) ^ ((φ K : ℝ) * δ) ≤ ‖a₀ + ∑' k : ℕ, lacTerm b δ (φ k) z‖ := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hφ_add : ∀ k d : ℕ, φ (k + d) = φ k + 2 * d := by
    intro k d; induction d with
    | zero => simp
    | succ d ih => rw [← Nat.add_assoc, hφ_step, ih]; omega
  let M : ℕ := φ K
  let BM : ℝ := (b : ℝ) ^ ((M : ℝ) * δ)
  have hBM_pos : 0 < BM := Real.rpow_pos_of_pos hb_pos _
  have hsum := summable_lacTerm_subseq hb4 hδ hφ_lo hφ_hi hz
  have hq16 : ((b : ℝ) ^ (2 * δ))⁻¹ ≤ 1 / 16 := by
    have hb2δ : 16 ≤ (b : ℝ) ^ (2 * δ) := by
      have : (b : ℝ) ^ (2 * δ) = ((b : ℝ) ^ δ) ^ 2 := by
        rw [← Real.rpow_natCast ((b : ℝ) ^ δ), ← Real.rpow_mul hb_pos.le]; congr 1; ring
      rw [this]; nlinarith [hbδ]
    rw [one_div]; exact inv_anti₀ (by norm_num) hb2δ
  have hsplit := hsum.sum_add_tsum_nat_add (K + 1)
  rw [Finset.sum_range_succ] at hsplit
  have huK_eq : lacTerm b δ (φ K) z =
      (a₀ + ∑' k : ℕ, lacTerm b δ (φ k) z) -
        (a₀ + ∑ k ∈ Finset.range K, lacTerm b δ (φ k) z) -
        ∑' j : ℕ, lacTerm b δ (φ (j + (K + 1))) z := by rw [← hsplit]; ring
  have hmain : Real.exp (-1) * BM ≤ ‖lacTerm b δ (φ K) z‖ := by
    rw [norm_lacTerm]; dsimp [BM, M]; nlinarith [hz_pow_M_ge]
  have hhead_le : ‖a₀ + ∑ k ∈ Finset.range K, lacTerm b δ (φ k) z‖ ≤ 1 / 15 * BM := by
    have htri1 : ‖a₀ + ∑ k ∈ Finset.range K, lacTerm b δ (φ k) z‖ ≤
        ‖a₀‖ + ∑ k ∈ Finset.range K, ‖lacTerm b δ (φ k) z‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    have hsum_succ : ‖a₀‖ + ∑ k ∈ Finset.range K, ‖lacTerm b δ (φ k) z‖ ≤
        ∑ j ∈ Finset.range (K + 1), BM * (1 / 16 : ℝ) ^ (K + 1 - j) := by
      rw [Finset.sum_range_succ']; simp only [Nat.sub_zero]
      have hk_le : ∀ k ∈ Finset.range K,
          ‖lacTerm b δ (φ k) z‖ ≤ BM * (1 / 16 : ℝ) ^ (K + 1 - (k + 1)) := by
        intro k hk
        have hk_lt : k < K := Finset.mem_range.mp hk
        rw [norm_lacTerm, Nat.succ_sub_succ]
        have hM_sub : M = φ k + 2 * (K - k) := by
          dsimp [M]; rw [← hφ_add k (K - k), Nat.add_sub_of_le hk_lt.le]
        have hcoeff : (b : ℝ) ^ ((φ k : ℝ) * δ) = BM * (((b : ℝ) ^ (2 * δ))⁻¹) ^ (K - k) := by
          dsimp [BM]; rw [hM_sub, inv_pow, ← Real.rpow_natCast ((b : ℝ) ^ (2 * δ)),
            ← Real.rpow_mul hb_pos.le, ← Real.rpow_neg hb_pos.le, ← Real.rpow_add hb_pos]
          congr 1; push_cast; ring
        refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz0 hz1.le)).trans ?_
        rw [hcoeff]; exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hq16 (K - k)) hBM_pos.le
      have ha₀' : ‖a₀‖ ≤ BM * (1 / 16 : ℝ) ^ (K + 1) := ha₀
      linarith [Finset.sum_le_sum hk_le]
    have hrefl : ∑ j ∈ Finset.range (K + 1), BM * (1 / 16 : ℝ) ^ (K + 1 - j) ≤ 1 / 15 * BM := by
      rw [← Finset.mul_sum]
      have hr' : ∑ j ∈ Finset.range (K + 1), (1 / 16 : ℝ) ^ (K + 1 - j) =
          ∑ j ∈ Finset.range (K + 1), (1 / 16 : ℝ) ^ (j + 1) := by
        rw [← Finset.sum_range_reflect (fun j ↦ (1 / 16 : ℝ) ^ (j + 1)) (K + 1)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < K + 1 := Finset.mem_range.mp hj
        congr 1; omega
      rw [hr']
      have hle_tsum : ∑ j ∈ Finset.range (K + 1), (1 / 16 : ℝ) ^ (j + 1) ≤ 1 / 15 := by
        rw [← tsum_one_sixteenth_succ]
        exact (((summable_geometric_of_lt_one (r := (1 / 16 : ℝ)) (by norm_num)
          (by norm_num)).mul_left (1 / 16 : ℝ)).congr fun j ↦ by ring).sum_le_tsum
          _ fun _ _ ↦ by positivity
      nlinarith
    exact htri1.trans (hsum_succ.trans hrefl)
  have htail_le : ‖∑' j : ℕ, lacTerm b δ (φ (j + (K + 1))) z‖ ≤ 1 / 7 * BM := by
    have hsub_norm : Summable fun j : ℕ ↦ ‖lacTerm b δ (φ (j + (K + 1))) z‖ :=
      hsum.norm.comp_injective fun _ _ h ↦ by omega
    have hterm : ∀ j : ℕ, ‖lacTerm b δ (φ (j + (K + 1))) z‖ ≤
        BM * (1 / 8 : ℝ) ^ (j + 1) := fun j ↦ by
      rw [norm_lacTerm]
      have heq : φ (j + (K + 1)) = M + 2 * (j + 1) := by
        rw [Nat.add_comm j (K + 1), hφ_add (K + 1) j, hφ_step]; dsimp [M]; omega
      rw [heq]; exact tail_term_le_one_eighth_pow hb4 hbtail hz0 hz_pow_M1 j
    calc ‖∑' j : ℕ, lacTerm b δ (φ (j + (K + 1))) z‖
        ≤ ∑' j : ℕ, ‖lacTerm b δ (φ (j + (K + 1))) z‖ := norm_tsum_le_tsum_norm hsub_norm
      _ ≤ ∑' j : ℕ, BM * (1 / 8 : ℝ) ^ (j + 1) :=
          hsub_norm.tsum_le_tsum hterm (summable_mul_one_eighth_succ BM)
      _ = 1 / 7 * BM := by rw [tsum_mul_left, tsum_one_eighth_succ]; ring
  have hexp_inv_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have htri_uK : ‖lacTerm b δ (φ K) z‖ ≤
      ‖a₀ + ∑' k : ℕ, lacTerm b δ (φ k) z‖ +
        ‖a₀ + ∑ k ∈ Finset.range K, lacTerm b δ (φ k) z‖ +
        ‖∑' j : ℕ, lacTerm b δ (φ (j + (K + 1))) z‖ := by
    rw [huK_eq]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  dsimp [BM, M] at hmain hhead_le htail_le htri_uK
  linarith [mul_lt_mul_of_pos_right hexp_inv_gt hBM_pos]

private lemma lacPair_near_boundary_bound {b : ℕ} (hb4 : 4 ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (hbδ : 4 ≤ (b : ℝ) ^ δ) (hbtail : (b : ℝ) ^ (2 * δ) * Real.exp (-(b : ℝ) + 1) ≤ 1 / 8)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hlarge : Real.exp (-1 / (b : ℝ)) < ‖z‖) :
    1 / 12 * (2 * (b : ℝ)) ^ (-δ) * (1 - ‖z‖) ^ (-δ) ≤
        ‖lacEven b δ z‖ + ‖lacOdd b δ z‖ ∧
      ‖lacEven b δ z‖ + ‖lacOdd b δ z‖ ≤
        (1 + 2 * (4 / 3 + (b : ℝ) ^ δ * (8 / 7))) * (1 - ‖z‖) ^ (-δ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_pos : 0 < ‖z‖ := (Real.exp_pos _).trans hlarge
  have hneg_div : -1 / (b : ℝ) = -(1 / (b : ℝ)) := neg_div _ _
  have hz_gt_half : 1 / 2 < ‖z‖ := by
    have h1 : 1 - 1 / (b : ℝ) ≤ Real.exp (-1 / (b : ℝ)) := by
      have := Real.add_one_le_exp (-1 / (b : ℝ)); linarith
    have h2 : (1 : ℝ) / (b : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb4)
    linarith
  let t : ℝ := -Real.log ‖z‖
  have ht_pos : 0 < t := neg_pos.mpr (Real.log_neg hz_pos hz1)
  have ht_lt_inv_b : t < 1 / (b : ℝ) := by
    dsimp [t]; have hlog := Real.log_lt_log (Real.exp_pos _) hlarge
    rw [Real.log_exp] at hlog; linarith
  have ht_lo : 1 - ‖z‖ ≤ t := by dsimp [t]; linarith [Real.log_le_sub_one_of_pos hz_pos]
  have ht_hi : t ≤ 2 * (1 - ‖z‖) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hz_pos)
    rw [Real.log_inv] at h
    have h1 : t ≤ (1 - ‖z‖) / ‖z‖ := by
      dsimp [t]; rw [le_div_iff₀ hz_pos]
      have hmul := mul_le_mul_of_nonneg_right h hz_pos.le
      rw [sub_mul, inv_mul_cancel₀ hz_pos.ne', one_mul] at hmul; linarith
    have h2 : (1 - ‖z‖) / ‖z‖ ≤ 2 * (1 - ‖z‖) := by rw [div_le_iff₀ hz_pos]; nlinarith
    exact h1.trans h2
  have hex_n : ∃ n : ℕ, 1 / t < (b : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / t)
    refine ⟨n, hn.trans_le ?_⟩
    exact_mod_cast Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < b))
  classical
  let n₀ : ℕ := Nat.find hex_n
  have hn₀_spec : 1 / t < (b : ℝ) ^ n₀ := Nat.find_spec hex_n
  have hb_lt_inv_t : (b : ℝ) < 1 / t := (lt_one_div hb_pos ht_pos).mpr ht_lt_inv_b
  have hn₀_ge2 : 2 ≤ n₀ := by
    by_contra hlt2
    rcases n₀ with _ | _ | n₀
    · simp only [pow_zero] at hn₀_spec
      have : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb4
      linarith
    · simp only [zero_add, pow_one] at hn₀_spec; linarith
    · omega
  let M : ℕ := n₀ - 1
  have hM_ge1 : 1 ≤ M := by dsimp [M]; omega
  have hn₀_eq : n₀ = M + 1 := by dsimp [M]; omega
  rw [hn₀_eq] at hn₀_spec
  have hM_min : (b : ℝ) ^ M ≤ 1 / t := by
    by_contra hlt; exact Nat.find_min hex_n (by dsimp [M]; omega) (not_le.mp hlt)
  let BM : ℝ := (b : ℝ) ^ ((M : ℝ) * δ)
  have hBM_pos : 0 < BM := Real.rpow_pos_of_pos hb_pos _
  have hBM_le_rpow : BM ≤ (1 - ‖z‖) ^ (-δ) := by
    dsimp [BM]
    rw [Real.rpow_mul hb_pos.le, Real.rpow_natCast,
      Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
    refine Real.rpow_le_rpow (pow_nonneg hb_pos.le M) ?_ hδ.le
    calc (b : ℝ) ^ M ≤ 1 / t := hM_min
      _ = t⁻¹ := one_div t
      _ ≤ (1 - ‖z‖)⁻¹ := inv_anti₀ (by linarith) ht_lo
  have hrpow_le_BM : (1 - ‖z‖) ^ (-δ) ≤ (2 * (b : ℝ)) ^ δ * BM := by
    have hinv_le : (1 - ‖z‖)⁻¹ ≤ 2 * (b : ℝ) * (b : ℝ) ^ M := by
      have h1 : (1 - ‖z‖)⁻¹ ≤ 2 * (1 / t) := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
        have hdiv : 1 ≤ 2 * (1 - ‖z‖) / t := by
          have := div_le_div_of_nonneg_right ht_hi ht_pos.le
          rwa [div_self ht_pos.ne'] at this
        calc 1 ≤ 2 * (1 - ‖z‖) / t := hdiv
          _ = 2 * (1 / t) * (1 - ‖z‖) := by ring
      have h2 : 2 * (1 / t) < 2 * (b : ℝ) ^ (M + 1) := by linarith
      rw [pow_succ'] at h2; linarith
    rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
    calc ((1 - ‖z‖)⁻¹) ^ δ
        ≤ (2 * (b : ℝ) * (b : ℝ) ^ M) ^ δ := Real.rpow_le_rpow (by positivity) hinv_le hδ.le
      _ = (2 * (b : ℝ)) ^ δ * ((b : ℝ) ^ M) ^ δ := Real.mul_rpow (by positivity) (by positivity)
      _ = (2 * (b : ℝ)) ^ δ * BM := by
          dsimp [BM]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]
  have hz_pow_M1 : ‖z‖ ^ (b ^ (M + 1)) ≤ Real.exp (-1) := by
    have ht_gt : 1 < t * ((b ^ (M + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; linarith [(div_lt_iff₀ ht_pos).mp hn₀_spec]
    rw [← Real.exp_log hz_pos, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have : ((b ^ (M + 1) : ℕ) : ℝ) * Real.log ‖z‖ = -(t * ((b ^ (M + 1) : ℕ) : ℝ)) := by
      dsimp [t]; ring
    linarith
  have hz_pow_M_ge : Real.exp (-1) ≤ ‖z‖ ^ (b ^ M) := by
    have ht_le : t * ((b ^ M : ℕ) : ℝ) ≤ 1 := by
      rw [Nat.cast_pow]; have := (le_div_iff₀ ht_pos).mp hM_min; linarith
    rw [← Real.exp_log hz_pos, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have : ((b ^ M : ℕ) : ℝ) * Real.log ‖z‖ = -(t * ((b ^ M : ℕ) : ℝ)) := by dsimp [t]; ring
    linarith
  refine ⟨?_, ?_⟩
  · have hq16 : ((b : ℝ) ^ (2 * δ))⁻¹ ≤ 1 / 16 := by
      have hb2δ : 16 ≤ (b : ℝ) ^ (2 * δ) := by
        have : (b : ℝ) ^ (2 * δ) = ((b : ℝ) ^ δ) ^ 2 := by
          rw [← Real.rpow_natCast ((b : ℝ) ^ δ), ← Real.rpow_mul hb_pos.le]; congr 1; ring
        rw [this]; nlinarith [hbδ]
      rw [one_div]; exact inv_anti₀ (by norm_num) hb2δ
    have hlower_BM : 1 / 12 * BM ≤ ‖lacEven b δ z‖ + ‖lacOdd b δ z‖ := by
      rcases Nat.even_or_odd M with ⟨m, hm⟩ | ⟨K, hK⟩
      · have hm_ge1 : 1 ≤ m := by omega
        let K : ℕ := m - 1
        have hM_eq : M = 2 * (K + 1) := by dsimp [K]; omega
        have ha₀ : ‖(1 : ℂ)‖ ≤
            (b : ℝ) ^ (((2 * (K + 1) : ℕ) : ℝ) * δ) * (1 / 16 : ℝ) ^ (K + 1) := by
          have heq : (b : ℝ) ^ (((2 * (K + 1) : ℕ) : ℝ) * δ) *
              (((b : ℝ) ^ (2 * δ))⁻¹) ^ (K + 1) = 1 := by
            rw [inv_pow, ← Real.rpow_natCast ((b : ℝ) ^ (2 * δ)),
              ← Real.rpow_mul hb_pos.le, ← Real.rpow_neg hb_pos.le, ← Real.rpow_add hb_pos]
            have hexp : (((2 * (K + 1) : ℕ) : ℝ) * δ) + -(2 * δ * ((K + 1 : ℕ) : ℝ)) = 0 := by
              push_cast; ring
            rw [hexp, Real.rpow_zero]
          rw [norm_one]; conv_lhs => rw [← heq]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hq16 (K + 1)) (by positivity)
        have hlo := lacSubseq_near_boundary_lower hb4 hδ hbδ hbtail
          (φ := fun k ↦ 2 * (k + 1)) (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ by omega)
          ha₀ hz (hM_eq ▸ hz_pow_M_ge) (hM_eq ▸ hz_pow_M1)
        change 1 / 12 * (b : ℝ) ^ (((2 * (K + 1) : ℕ) : ℝ) * δ) ≤ ‖lacEven b δ z‖ at hlo
        dsimp [BM]; rw [hM_eq]; linarith [norm_nonneg (lacOdd b δ z)]
      · have hlo := lacSubseq_near_boundary_lower hb4 hδ hbδ hbtail
          (φ := fun k ↦ 2 * k + 1) (fun _ ↦ by omega) (fun _ ↦ by omega) (fun _ ↦ by omega)
          (a₀ := 0) (by rw [norm_zero]; positivity) hz (hK ▸ hz_pow_M_ge) (hK ▸ hz_pow_M1)
        rw [zero_add] at hlo
        change 1 / 12 * (b : ℝ) ^ (((2 * K + 1 : ℕ) : ℝ) * δ) ≤ ‖lacOdd b δ z‖ at hlo
        dsimp [BM]; rw [hK]; linarith [norm_nonneg (lacEven b δ z)]
    calc 1 / 12 * (2 * (b : ℝ)) ^ (-δ) * (1 - ‖z‖) ^ (-δ)
        ≤ 1 / 12 * (2 * (b : ℝ)) ^ (-δ) * ((2 * (b : ℝ)) ^ δ * BM) :=
          mul_le_mul_of_nonneg_left hrpow_le_BM (by positivity)
      _ = 1 / 12 * ((2 * (b : ℝ)) ^ (-δ) * (2 * (b : ℝ)) ^ δ) * BM := by ring
      _ = 1 / 12 * BM := by
          rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ ‖lacEven b δ z‖ + ‖lacOdd b δ z‖ := hlower_BM
  · have hfull_sum : Summable fun m : ℕ ↦ ‖lacTerm b δ m z‖ := by
      rw [← summable_nat_add_iff 1]
      exact (summable_lacTerm_subseq hb4 hδ (φ := fun m ↦ m + 1)
        (fun _ ↦ le_rfl) (fun m ↦ by omega) hz).norm
    have hsum₁_norm : Summable fun k : ℕ ↦ ‖lacTerm b δ (2 * (k + 1)) z‖ :=
      (summable_lacTerm_subseq hb4 hδ (φ := fun k ↦ 2 * (k + 1))
        (fun _ ↦ by omega) (fun _ ↦ by omega) hz).norm
    have hsum₂_norm : Summable fun k : ℕ ↦ ‖lacTerm b δ (2 * k + 1) z‖ :=
      (summable_lacTerm_subseq hb4 hδ (φ := fun k ↦ 2 * k + 1)
        (fun _ ↦ by omega) (fun _ ↦ by omega) hz).norm
    have hf₁_le : ‖lacEven b δ z‖ ≤ 1 + ∑' m : ℕ, ‖lacTerm b δ m z‖ := by
      dsimp [lacEven]
      have hsubseq := tsum_comp_le_tsum hfull_sum (fun _ ↦ norm_nonneg _)
        (φ := fun k ↦ 2 * (k + 1)) (fun _ _ h ↦ by dsimp at h; omega)
      calc ‖(1 : ℂ) + ∑' k : ℕ, lacTerm b δ (2 * (k + 1)) z‖
          ≤ 1 + ‖∑' k : ℕ, lacTerm b δ (2 * (k + 1)) z‖ := by simpa using norm_add_le (1 : ℂ) _
        _ ≤ 1 + ∑' k : ℕ, ‖lacTerm b δ (2 * (k + 1)) z‖ :=
            add_le_add_right (norm_tsum_le_tsum_norm hsum₁_norm) 1
        _ ≤ 1 + ∑' m : ℕ, ‖lacTerm b δ m z‖ := add_le_add_right hsubseq 1
    have hf₂_le : ‖lacOdd b δ z‖ ≤ ∑' m : ℕ, ‖lacTerm b δ m z‖ :=
      (norm_tsum_le_tsum_norm hsum₂_norm).trans
        (tsum_comp_le_tsum hfull_sum (fun _ ↦ norm_nonneg _)
          (φ := fun k ↦ 2 * k + 1) (fun _ _ h ↦ by dsimp at h; omega))
    have hfull_le := lacFull_tsum_le hb4 hδ hbδ hbtail hz hz_pow_M1
    have h1_le_BM : 1 ≤ BM := Real.one_le_rpow
      (by exact_mod_cast (by omega : 1 ≤ b)) (mul_nonneg (Nat.cast_nonneg M) hδ.le)
    calc ‖lacEven b δ z‖ + ‖lacOdd b δ z‖
        ≤ (1 + 2 * (4 / 3 + (b : ℝ) ^ δ * (8 / 7))) * BM := by dsimp [BM] at *; linarith
      _ ≤ (1 + 2 * (4 / 3 + (b : ℝ) ^ δ * (8 / 7))) * (1 - ‖z‖) ^ (-δ) := by gcongr

/-- For every `0 < δ`, there exist holomorphic functions `f₁, f₂ : ℂ → ℂ` on the open unit disc and
constants `0 < c ≤ C` such that `c * (1 - ‖z‖) ^ (-δ) ≤ ‖f₁ z‖ + ‖f₂ z‖ ≤ C * (1 - ‖z‖) ^ (-δ)` for
all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_holomorphic_pair_norm_add_asymp {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f₁ f₂ : ℂ → ℂ) (c C : ℝ),
      0 < c ∧ c ≤ C ∧
      DifferentiableOn ℂ f₁ (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ f₂ (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        c * (1 - ‖z‖) ^ (-δ) ≤ ‖f₁ z‖ + ‖f₂ z‖ ∧
        ‖f₁ z‖ + ‖f₂ z‖ ≤ C * (1 - ‖z‖) ^ (-δ) := by
  obtain ⟨b, hb4, hbδ, hbtail⟩ := exists_lacunary_base hδ
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hexp_lt_one : Real.exp (-1 / (b : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos one_pos hb_pos))
  let c₀ : ℝ := 6 / 7 * (1 - Real.exp (-1 / (b : ℝ))) ^ δ
  let c₁ : ℝ := 1 / 12 * (2 * (b : ℝ)) ^ (-δ)
  let c : ℝ := min c₀ c₁
  have hc_pos : 0 < c := lt_min
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (sub_pos.mpr hexp_lt_one) δ))
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) (-δ)))
  let C_small : ℝ := (1 + (b : ℝ) ^ δ) * (8 / 7)
  let C_large : ℝ := 1 + 2 * (4 / 3 + (b : ℝ) ^ δ * (8 / 7))
  let C : ℝ := max c (max C_small C_large)
  refine ⟨lacEven b δ, lacOdd b δ, c, C, hc_pos, le_max_left _ _,
    differentiableOn_lacEven hb4 hδ, differentiableOn_lacOdd hb4 hδ, fun z hz ↦ ?_⟩
  have hrpow_nn : 0 ≤ (1 - ‖z‖) ^ (-δ) :=
    Real.rpow_nonneg (by linarith [mem_ball_zero_iff.mp hz]) (-δ)
  rcases le_or_gt ‖z‖ (Real.exp (-1 / (b : ℝ))) with hsmall | hlarge
  · obtain ⟨hlo, hhi⟩ := lacPair_small_norm_bound hb4 hδ hbtail hz hsmall
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left c₀ c₁) hrpow_nn).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hrpow_nn)⟩
  · obtain ⟨hlo, hhi⟩ := lacPair_near_boundary_bound hb4 hδ hbδ hbtail hz hlarge
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right c₀ c₁) hrpow_nn).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hrpow_nn)⟩

/-- No single holomorphic function `f` on the open unit disc can satisfy a radial lower bound
`c * (1 - ‖z‖) ^ (-δ) ≤ ‖f z‖` with `0 < δ` and `0 < c`, demonstrating why a pair of functions is
necessary in `Complex.exists_holomorphic_pair_norm_add_asymp`. -/
theorem not_exists_holomorphic_rpow_lower_bound {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ¬∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, c * (1 - ‖z‖) ^ (-δ) ≤ ‖f z‖ := by
  rintro ⟨f, hf, hlo⟩
  have hne : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 := by
    intro z hz hfz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hpos : 0 < c * (1 - ‖z‖) ^ (-δ) := mul_pos hc (Real.rpow_pos_of_pos (by linarith) (-δ))
    have hle := hlo z hz
    rw [hfz, norm_zero] at hle; linarith
  let g : ℂ → ℂ := fun z ↦ (f z)⁻¹
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hf.inv hne
  have hg0_pos : 0 < ‖g 0‖ := by
    rw [norm_inv]; exact inv_pos.mpr (norm_pos_iff.mpr (hne 0 (mem_ball_self zero_lt_one)))
  have hbase_pos : 0 < c * ‖g 0‖ / 2 := div_pos (mul_pos hc hg0_pos) zero_lt_two
  let ε : ℝ := min (1 / 2) ((c * ‖g 0‖ / 2) ^ (1 / δ))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos hbase_pos (1 / δ))
  have hε_lt_one : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let r : ℝ := 1 - ε
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  have hg_cl : DifferentiableOn ℂ g (closure (ball (0 : ℂ) r)) := by
    rw [closure_ball (0 : ℂ) hr_pos.ne']
    exact hg.mono (closedBall_subset_ball hr_lt_one)
  have hmax : ‖g 0‖ ≤ c⁻¹ * ε ^ δ := by
    refine norm_le_of_forall_mem_frontier_norm_le
      (U := ball (0 : ℂ) r) isBounded_ball hg_cl.diffContOnCl (fun w hw ↦ ?_)
      (subset_closure (mem_ball_self hr_pos))
    rw [frontier_ball (0 : ℂ) hr_pos.ne', Metric.mem_sphere, dist_zero_right] at hw
    have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw.symm ▸ hr_lt_one)
    have hfw : c * ε ^ (-δ) ≤ ‖f w‖ := by
      have h1 : 1 - ‖w‖ = ε := by rw [hw]; dsimp [r]; ring
      simpa only [h1] using hlo w hw_ball
    dsimp [g]
    rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr (hne w hw_ball))
      (mul_pos (inv_pos.mpr hc) (Real.rpow_pos_of_pos hε_pos δ))]
    calc (c⁻¹ * ε ^ δ)⁻¹ = c * (ε ^ δ)⁻¹ := by rw [mul_inv, inv_inv]
      _ = c * ε ^ (-δ) := by rw [← Real.rpow_neg hε_pos.le]
      _ ≤ ‖f w‖ := hfw
  have hε_le : ε ^ δ ≤ c * ‖g 0‖ / 2 := by
    calc ε ^ δ ≤ ((c * ‖g 0‖ / 2) ^ (1 / δ)) ^ δ :=
          Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hδ.le
      _ = c * ‖g 0‖ / 2 := by
          rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
  have hbound : ‖g 0‖ ≤ ‖g 0‖ / 2 := by
    calc ‖g 0‖ ≤ c⁻¹ * ε ^ δ := hmax
      _ ≤ c⁻¹ * (c * ‖g 0‖ / 2) := mul_le_mul_of_nonneg_left hε_le (by positivity)
      _ = ‖g 0‖ / 2 := by field_simp [hc.ne']
  linarith

/-- Any pair of functions satisfying the two-sided `(1 - ‖z‖) ^ (-δ)` growth estimate on the open
unit disc with `0 < δ` and `0 < c` has positive modulus sum at the origin and is unbounded near
the unit circle. -/
theorem norm_add_asymp_unbounded {f₁ f₂ : ℂ → ℂ} {δ c C : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1,
      c * (1 - ‖z‖) ^ (-δ) ≤ ‖f₁ z‖ + ‖f₂ z‖ ∧
      ‖f₁ z‖ + ‖f₂ z‖ ≤ C * (1 - ‖z‖) ^ (-δ)) :
    (c ≤ ‖f₁ 0‖ + ‖f₂ 0‖ ∧ ‖f₁ 0‖ + ‖f₂ 0‖ ≤ C) ∧
      ∀ M : ℝ, ∃ z ∈ ball (0 : ℂ) 1, M < ‖f₁ z‖ + ‖f₂ z‖ := by
  refine ⟨?_, fun M ↦ ?_⟩
  · simpa only [norm_zero, sub_zero, Real.one_rpow, mul_one] using
      hbound 0 (mem_ball_self zero_lt_one)
  · let B : ℝ := max 1 M
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
    let ε : ℝ := min (1 / 2) ((c / (B + 1)) ^ (1 / δ))
    have hε_pos : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) (1 / δ))
    have hε_lt_one : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let r : ℝ := 1 - ε
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt_one : r < 1 := by dsimp [r]; linarith
    have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt_one
    refine ⟨(r : ℂ), hr_mem, ?_⟩
    have hzr := (hbound (r : ℂ) hr_mem).1
    have hnorm_r : 1 - ‖(r : ℂ)‖ = ε := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; dsimp [r]; ring
    rw [hnorm_r] at hzr
    have hε_le : ε ^ δ ≤ c / (B + 1) := by
      calc ε ^ δ ≤ ((c / (B + 1)) ^ (1 / δ)) ^ δ :=
            Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hδ.le
        _ = c / (B + 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
    have hB1 : B + 1 ≤ c * ε ^ (-δ) := by
      rw [Real.rpow_neg hε_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hε_pos δ)]
      have hmul := mul_le_mul_of_nonneg_left hε_le (by positivity : 0 ≤ B + 1)
      have hcancel : (B + 1) * (c / (B + 1)) = c := by field_simp [(by positivity : B + 1 ≠ 0)]
      linarith
    linarith [le_max_right 1 M]

end LacunaryHolomorphicPair

end Complex
