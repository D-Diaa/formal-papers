module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Additive Minor-Arc Exponential Sums and Vaughan's Bilinear Estimate

Formalizes R. C. Vaughan's (1977) minor-arc exponential-sum estimates and H. Davenport's
(Ch. 24, 28) linear, logarithmic, reciprocal-distance, and bilinear trigonometric bounds:
1. `addPhase`, `distInt`: $e(x) = \exp(2\pi i x)$, nearest-integer norm $\|x\|$, and Jordan's bounds
   $2 \|x\| \le |\sin(\pi x)|$ and $4 \|x\| \le \|1 - e(x)\|$.
2. `minorArcCap`, `linearPhaseSum`, `logPhaseSum`: geometric cancellation $(2 \|\theta\|)^{-1}$ and
   Abel summation for logarithmic phase sums.
3. `bijOn_zmod_affine_Ioc`, `sum_Ioc_min_inv_two_mul_distInt_le`,
   `sum_Icc_min_inv_two_mul_distInt_le`, `sum_Icc_min_div_inv_two_mul_distInt_le`: modular spacing
   and block/global reciprocal sums under $|\alpha - a/q| \le q^{-2}$, $\gcd(a, q) = 1$.
4. `rectBilinearPhaseSum`, `norm_rectBilinearPhaseSum_sq_le_min`,
   `norm_rectBilinearPhaseSum_sq_le_of_rat_approx`: Vaughan's Cauchy–Schwarz bilinear dispersion
   bound and explicit minor-arc saving.
5. Rational evaluations ($\theta = 1/2, 1/3, 1/4$), saving witness, and sharpness counterexamples.
-/

@[expose] public section

namespace NumberTheory.SieveMethods.VaughanDispersion.AdditiveMinorArcs

open Finset

/-! ### 1. Additive Exponential Phase `addPhase` and Nearest-Integer Distance `distInt` -/

/-- The standard $1$-periodic additive character $e(x) = \exp(2\pi i x)$ on $\mathbb{R}$. -/
noncomputable def addPhase (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- Definitional unfolding of `addPhase`. -/
theorem addPhase_def (x : ℝ) : addPhase x = Complex.exp (2 * Real.pi * Complex.I * x) := rfl

/-- At the origin, $e(0) = 1$. -/
@[simp] theorem addPhase_zero : addPhase 0 = 1 := by simp [addPhase]

/-- At any integer $n \in \mathbb{Z}$, $e(n) = 1$. -/
@[simp] theorem addPhase_intCast (n : ℤ) : addPhase (n : ℝ) = 1 := by
  have h : (2 * Real.pi * Complex.I * (n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [addPhase_def, h]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- At $1$, $e(1) = 1$. -/
@[simp] theorem addPhase_one : addPhase 1 = 1 := by simpa using addPhase_intCast 1

/-- Additive character law $e(x + y) = e(x) e(y)$. -/
theorem addPhase_add (x y : ℝ) : addPhase (x + y) = addPhase x * addPhase y := by
  rw [addPhase_def, addPhase_def, addPhase_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Multiplicative inversion $e(-x) = e(x)^{-1}$. -/
theorem addPhase_neg (x : ℝ) : addPhase (-x) = (addPhase x)⁻¹ := by
  rw [addPhase_def, addPhase_def, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- Unit modulus $\|e(x)\| = 1$ for every $x \in \mathbb{R}$. -/
@[simp] theorem norm_addPhase (x : ℝ) : ‖addPhase x‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [addPhase_def, h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

/-- Complex conjugation $\overline{e(x)} = e(-x)$. -/
@[simp] theorem star_addPhase (x : ℝ) : star (addPhase x) = addPhase (-x) := by
  rw [addPhase_def, addPhase_def, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring_nf

/-- Integer-shift periodicity $e(x + n) = e(x)$ for $n \in \mathbb{Z}$. -/
@[simp] theorem addPhase_add_intCast (x : ℝ) (n : ℤ) : addPhase (x + n) = addPhase x := by
  rw [addPhase_add, addPhase_intCast, mul_one]

/-- Exact chord-length identity $\|1 - e(x)\| = 2 |\sin(\pi x)|$. -/
theorem norm_one_sub_addPhase (x : ℝ) : ‖1 - addPhase x‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h : (2 * Real.pi * Complex.I * x : ℂ) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [norm_sub_rev, addPhase_def, h, Complex.norm_exp_I_mul_ofReal_sub_one,
    show (2 * Real.pi * x) / 2 = Real.pi * x by ring, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]

/-- Distance $\|x\| = |x - \lfloor x + 1/2 \rfloor|$ to the nearest integer. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (Int.floor (x + 1 / 2) : ℝ)|

/-- Definitional unfolding of `distInt`. -/
theorem distInt_def (x : ℝ) : distInt x = |x - (Int.floor (x + 1 / 2) : ℝ)| := rfl

/-- Nonnegativity $0 \le \|x\|$. -/
theorem distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

/-- Upper bound $\|x\| \le 1/2$ for every real number $x$. -/
theorem distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 :=
  abs_le.mpr ⟨by linarith [Int.floor_le (x + 1 / 2)],
    by linarith [Int.lt_floor_add_one (x + 1 / 2)]⟩

/-- Minimality $\|x\| \le |x - n|$ over all integers $n \in \mathbb{Z}$. -/
theorem distInt_le_abs_sub_int (x : ℝ) (n : ℤ) : distInt x ≤ |x - (n : ℝ)| := by
  set k : ℤ := Int.floor (x + 1 / 2)
  have hlo : (k : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have hhi : x + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  have hk_half : |x - (k : ℝ)| ≤ 1 / 2 := distInt_le_half x
  rw [distInt_def]
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · have hnk : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    exact hk_half.trans ((by linarith : 1 / 2 ≤ x - (n : ℝ)).trans (le_abs_self _))
  · exact le_rfl
  · have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    rw [abs_sub_comm x (n : ℝ)]
    exact hk_half.trans ((by linarith : 1 / 2 ≤ (n : ℝ) - x).trans (le_abs_self _))

/-- Existence of a nearest integer achieving $\|x\| = |x - n|$. -/
theorem exists_int_distInt_eq (x : ℝ) : ∃ n : ℤ, distInt x = |x - (n : ℝ)| :=
  ⟨Int.floor (x + 1 / 2), rfl⟩

/-- Integer-translation periodicity $\|x + n\| = \|x\|$ for $n \in \mathbb{Z}$. -/
@[simp] theorem distInt_add_intCast (x : ℝ) (n : ℤ) : distInt (x + n) = distInt x := by
  rw [distInt_def, distInt_def, show x + (n : ℝ) + 1 / 2 = (x + 1 / 2) + (n : ℝ) by ring,
    Int.floor_add_intCast, Int.cast_add]
  congr 1
  ring

/-- Vanishing of `distInt` at $0$. -/
@[simp] theorem distInt_zero : distInt 0 = 0 := by
  rw [distInt_def, zero_add, (Int.floor_eq_iff (z := 0)).mpr ⟨by norm_num, by norm_num⟩]
  simp

/-- Vanishing of `distInt` at every integer $n \in \mathbb{Z}$. -/
@[simp] theorem distInt_intCast (n : ℤ) : distInt (n : ℝ) = 0 := by
  simpa using distInt_add_intCast 0 n

/-- Even symmetry $\|-x\| = \|x\|$ of `distInt`. -/
@[simp] theorem distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  have hle : ∀ y : ℝ, distInt (-y) ≤ distInt y := fun y ↦ by
    set k : ℤ := Int.floor (y + 1 / 2)
    have hneg : |-y - ((-k : ℤ) : ℝ)| = |-(y - (k : ℝ))| := by
      congr 1
      push_cast
      ring
    exact (distInt_le_abs_sub_int (-y) (-k)).trans_eq (hneg.trans (abs_neg _))
  exact le_antisymm (hle x) (by simpa using hle (-x))

/-- Subadditivity $\|x + y\| \le \|x\| + \|y\|$ of the nearest-integer distance. -/
theorem distInt_add_le (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  set kx : ℤ := Int.floor (x + 1 / 2)
  set ky : ℤ := Int.floor (y + 1 / 2)
  have hsplit : |x + y - ((kx + ky : ℤ) : ℝ)| = |(x - (kx : ℝ)) + (y - (ky : ℝ))| := by
    congr 1
    push_cast
    ring
  exact (distInt_le_abs_sub_int (x + y) (kx + ky)).trans
    (hsplit.le.trans (abs_add_le (x - (kx : ℝ)) (y - (ky : ℝ))))

/-- Characterization of integer points: $\|x\| = 0$ if and only if $x \in \mathbb{Z}$. -/
theorem distInt_eq_zero_iff (x : ℝ) : distInt x = 0 ↔ ∃ n : ℤ, x = (n : ℝ) := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ distInt_intCast n⟩
  rw [distInt_def, abs_eq_zero, sub_eq_zero] at h
  exact ⟨Int.floor (x + 1 / 2), h⟩

/-- Interior interval lower bound: if $\delta \le x \le 1 - \delta$, then $\delta \le \|x\|$. -/
theorem le_distInt_of_mem_Icc {δ x : ℝ} (hlo : δ ≤ x) (hhi : x ≤ 1 - δ) : δ ≤ distInt x := by
  rw [distInt_def]
  set n : ℤ := Int.floor (x + 1 / 2)
  rcases le_or_gt n 0 with hn0 | hn1
  · have hnR : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
    exact (by linarith : δ ≤ x - (n : ℝ)).trans (le_abs_self _)
  · have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [abs_sub_comm x (n : ℝ)]
    exact (by linarith : δ ≤ (n : ℝ) - x).trans (le_abs_self _)

/-- **Jordan's Sine Lower Bound**: $2 \|x\| \le |\sin(\pi x)|$ for all $x \in \mathbb{R}$. -/
theorem two_mul_distInt_le_abs_sin_pi_mul (x : ℝ) :
    2 * distInt x ≤ |Real.sin (Real.pi * x)| := by
  set k : ℤ := Int.floor (x + 1 / 2)
  set δ : ℝ := x - (k : ℝ)
  have hδ_half : |δ| ≤ 1 / 2 := distInt_le_half x
  have hchord_eq : 2 * |Real.sin (Real.pi * x)| = 2 * |Real.sin (Real.pi * δ)| := by
    rw [← norm_one_sub_addPhase x, ← norm_one_sub_addPhase δ,
      show x = δ + (k : ℝ) by ring, addPhase_add_intCast]
  rw [distInt_def, show |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * δ)| by linarith]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * |δ|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsin_abs : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
    rcases le_or_gt 0 δ with h0 | h0
    · rw [abs_of_nonneg h0] at hsin_nn ⊢
      exact abs_of_nonneg hsin_nn
    · rw [abs_of_neg h0] at hsin_nn ⊢
      have hneg : Real.sin (Real.pi * δ) = -Real.sin (Real.pi * (-δ)) := by
        rw [← Real.sin_neg]
        ring_nf
      rw [hneg, abs_neg, abs_of_nonneg hsin_nn]
  rw [hsin_abs]
  have hjordan := Real.mul_le_sin (x := Real.pi * |δ|) (by positivity) (by nlinarith [Real.pi_pos])
  rwa [show 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| by field_simp [Real.pi_ne_zero]] at hjordan

/-- **Jordan's Phase Lower Bound**: $4 \|x\| \le \|1 - e(x)\|$ for all $x \in \mathbb{R}$. -/
theorem four_mul_distInt_le_norm_one_sub_addPhase (x : ℝ) :
    4 * distInt x ≤ ‖1 - addPhase x‖ := by
  rw [norm_one_sub_addPhase]
  linarith [two_mul_distInt_le_abs_sin_pi_mul x]

/-! ### 2. Linear Geometric Kernel and Logarithmic Exponential Sum Bounds -/

/-- Guarded minor-arc reciprocal cap $\kappa_2(W, \theta)$. -/
noncomputable def minorArcCap (W θ : ℝ) : ℝ :=
  if distInt θ = 0 then W else min W (2 * distInt θ)⁻¹

/-- Definitional unfolding of `minorArcCap`. -/
theorem minorArcCap_def (W θ : ℝ) :
    minorArcCap W θ = if distInt θ = 0 then W else min W (2 * distInt θ)⁻¹ := rfl

/-- Evaluation of `minorArcCap` when $\|\theta\| = 0$. -/
@[simp] theorem minorArcCap_of_distInt_eq_zero {W θ : ℝ} (h : distInt θ = 0) :
    minorArcCap W θ = W := by simp [minorArcCap, h]

/-- Evaluation of `minorArcCap` when $\|\theta\| \neq 0$. -/
theorem minorArcCap_of_distInt_ne_zero {W θ : ℝ} (h : distInt θ ≠ 0) :
    minorArcCap W θ = min W (2 * distInt θ)⁻¹ := by simp [minorArcCap, h]

/-- Nonnegativity of `minorArcCap W θ` for $W \ge 0$. -/
theorem minorArcCap_nonneg {W : ℝ} (hW : 0 ≤ W) (θ : ℝ) : 0 ≤ minorArcCap W θ := by
  by_cases h : distInt θ = 0
  · simp [minorArcCap, h, hW]
  · rw [minorArcCap_of_distInt_ne_zero h]
    exact le_min hW (inv_nonneg.mpr (mul_nonneg zero_le_two (distInt_nonneg θ)))

/-- Trivial upper bound `minorArcCap W θ ≤ W`. -/
theorem minorArcCap_le_left (W θ : ℝ) : minorArcCap W θ ≤ W := by
  by_cases h : distInt θ = 0
  · simp [minorArcCap, h]
  · exact (minorArcCap_of_distInt_ne_zero h).trans_le (min_le_left _ _)

/-- Reciprocal upper bound `minorArcCap W θ ≤ (2 * distInt θ)⁻¹` when `distInt θ ≠ 0`. -/
theorem minorArcCap_le_inv_two_mul_distInt {W θ : ℝ} (h : distInt θ ≠ 0) :
    minorArcCap W θ ≤ (2 * distInt θ)⁻¹ :=
  (minorArcCap_of_distInt_ne_zero h).trans_le (min_le_right _ _)

/-- Monotonicity of `minorArcCap` in the cap parameter $W$. -/
theorem minorArcCap_mono_left {W₁ W₂ : ℝ} (h : W₁ ≤ W₂) (θ : ℝ) :
    minorArcCap W₁ θ ≤ minorArcCap W₂ θ := by
  by_cases h0 : distInt θ = 0
  · simp [minorArcCap, h0, h]
  · rw [minorArcCap_of_distInt_ne_zero h0, minorArcCap_of_distInt_ne_zero h0]
    exact min_le_min_right _ h

/-- For $W \ge 0$, $\min(W, (2 \|\theta\|)^{-1}) \le \kappa_2(W, \theta)$. -/
theorem min_le_minorArcCap {W : ℝ} (hW : 0 ≤ W) (θ : ℝ) :
    min W (2 * distInt θ)⁻¹ ≤ minorArcCap W θ := by
  by_cases h0 : distInt θ = 0
  · rw [minorArcCap_of_distInt_eq_zero h0, h0, mul_zero, inv_zero, min_eq_right hW]
    exact hW
  · rw [minorArcCap_of_distInt_ne_zero h0]

/-- Linear geometric exponential sum $\sum_{k \in (A, B]} e(k \theta)$ over natural integers. -/
noncomputable def linearPhaseSum (A B : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioc A B, addPhase ((k : ℝ) * θ)

/-- Definitional unfolding of `linearPhaseSum`. -/
theorem linearPhaseSum_def (A B : ℕ) (θ : ℝ) :
    linearPhaseSum A B θ = ∑ k ∈ Finset.Ioc A B, addPhase ((k : ℝ) * θ) := rfl

/-- Empty-interval vanishing `linearPhaseSum A A θ = 0`. -/
@[simp] theorem linearPhaseSum_self (A : ℕ) (θ : ℝ) : linearPhaseSum A A θ = 0 := by
  simp [linearPhaseSum]

/-- Vanishing of `linearPhaseSum A B θ` whenever $B \le A$. -/
theorem linearPhaseSum_eq_zero_of_le {A B : ℕ} (h : B ≤ A) (θ : ℝ) :
    linearPhaseSum A B θ = 0 := by
  rw [linearPhaseSum_def, Finset.Ioc_eq_empty (by omega), Finset.sum_empty]

/-- Telescoping identity $(1 - e(\theta)) \sum_{k = A + 1}^{B} e(k \theta) =
e((A + 1)\theta) - e((B + 1)\theta)$. -/
theorem one_sub_addPhase_mul_linearPhaseSum {A B : ℕ} (hAB : A ≤ B) (θ : ℝ) :
    (1 - addPhase θ) * linearPhaseSum A B θ =
      addPhase (((A + 1 : ℕ) : ℝ) * θ) - addPhase (((B + 1 : ℕ) : ℝ) * θ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAB
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : Finset.Ioc A (A + (d + 1)) = insert (A + d + 1) (Finset.Ioc A (A + d)) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : A + d + 1 ∉ Finset.Ioc A (A + d) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [linearPhaseSum_def, hsplit, Finset.sum_insert hnotmem, mul_add,
      ← linearPhaseSum_def A (A + d) θ, ih (Nat.le_add_right A d)]
    have hterm : (1 - addPhase θ) * addPhase (((A + d + 1 : ℕ) : ℝ) * θ) =
        addPhase (((A + d + 1 : ℕ) : ℝ) * θ) - addPhase (((A + (d + 1) + 1 : ℕ) : ℝ) * θ) := by
      rw [sub_mul, one_mul, ← addPhase_add]
      congr 2
      push_cast
      ring
    rw [hterm]
    ring

/-- Unconditional trivial bound $\|\sum_{A < k \le B} e(k \theta)\| \le ((B - A : \mathbb{N}) :
\mathbb{R})$. -/
theorem norm_linearPhaseSum_le_natSub (A B : ℕ) (θ : ℝ) :
    ‖linearPhaseSum A B θ‖ ≤ ((B - A : ℕ) : ℝ) := by
  rw [linearPhaseSum_def]
  refine (norm_sum_le _ _).trans_eq ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ norm_addPhase _, Finset.sum_const, Nat.card_Ioc]
  simp

/-- Trivial linear exponential-sum bound $\|\sum_{A < k \le B} e(k \theta)\| \le B - A$. -/
theorem norm_linearPhaseSum_le_sub {A B : ℕ} (hAB : A ≤ B) (θ : ℝ) :
    ‖linearPhaseSum A B θ‖ ≤ (B : ℝ) - (A : ℝ) :=
  (norm_linearPhaseSum_le_natSub A B θ).trans_eq (Nat.cast_sub hAB)

/-- **Davenport's Linear Cancellation Bound**: when $\|\theta\| \neq 0$,
$\|\sum_{A < k \le B} e(k \theta)\| \le (2 \|\theta\|)^{-1}$. -/
theorem norm_linearPhaseSum_le_inv_two_mul_distInt (A B : ℕ) {θ : ℝ} (hθ : distInt θ ≠ 0) :
    ‖linearPhaseSum A B θ‖ ≤ (2 * distInt θ)⁻¹ := by
  have hpos : 0 < distInt θ := lt_of_le_of_ne (distInt_nonneg θ) (Ne.symm hθ)
  rcases le_or_gt B A with hBA | hAB
  · rw [linearPhaseSum_eq_zero_of_le hBA, norm_zero]
    positivity
  · have hprod_le : ‖(1 - addPhase θ) * linearPhaseSum A B θ‖ ≤ 2 := by
      rw [one_sub_addPhase_mul_linearPhaseSum hAB.le θ]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_addPhase, norm_addPhase]
      norm_num
    rw [norm_mul] at hprod_le
    have h4 : 4 * distInt θ * ‖linearPhaseSum A B θ‖ ≤ 2 :=
      (mul_le_mul_of_nonneg_right (four_mul_distInt_le_norm_one_sub_addPhase θ)
        (norm_nonneg _)).trans hprod_le
    have hinv_eq : 2 / (4 * distInt θ) = (2 * distInt θ)⁻¹ := by
      field_simp [hθ]
      norm_num
    rw [← hinv_eq]
    exact (le_div_iff₀' (by positivity : 0 < 4 * distInt θ)).mpr h4

/-- Guarded combined linear bound `‖linearPhaseSum A B θ‖ ≤ minorArcCap (B - A) θ`. -/
theorem norm_linearPhaseSum_le_minorArcCap {A B : ℕ} (hAB : A ≤ B) (θ : ℝ) :
    ‖linearPhaseSum A B θ‖ ≤ minorArcCap ((B : ℝ) - (A : ℝ)) θ := by
  by_cases h0 : distInt θ = 0
  · exact (minorArcCap_of_distInt_eq_zero h0).symm ▸ norm_linearPhaseSum_le_sub hAB θ
  · rw [minorArcCap_of_distInt_ne_zero h0]
    exact le_min (norm_linearPhaseSum_le_sub hAB θ)
      (norm_linearPhaseSum_le_inv_two_mul_distInt A B h0)

/-- Combined `min` linear bound when $A \le B$ and $\|\theta\| \neq 0$. -/
theorem norm_linearPhaseSum_le_min {A B : ℕ} (hAB : A ≤ B) {θ : ℝ} (hθ : distInt θ ≠ 0) :
    ‖linearPhaseSum A B θ‖ ≤ min ((B : ℝ) - (A : ℝ)) (2 * distInt θ)⁻¹ :=
  minorArcCap_of_distInt_ne_zero hθ ▸ norm_linearPhaseSum_le_minorArcCap hAB θ

/-- Logarithmic exponential sum $\sum_{k \in (A, B]} (\log k) e(k \theta)$. -/
noncomputable def logPhaseSum (A B : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioc A B, (Real.log k : ℂ) * addPhase ((k : ℝ) * θ)

/-- Definitional unfolding of `logPhaseSum`. -/
theorem logPhaseSum_def (A B : ℕ) (θ : ℝ) :
    logPhaseSum A B θ = ∑ k ∈ Finset.Ioc A B, (Real.log k : ℂ) * addPhase ((k : ℝ) * θ) := rfl

/-- Empty-interval vanishing `logPhaseSum A A θ = 0`. -/
@[simp] theorem logPhaseSum_self (A : ℕ) (θ : ℝ) : logPhaseSum A A θ = 0 := by simp [logPhaseSum]

private lemma sum_Ico_log_succ_sub_eq {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) =
      Real.log b - Real.log a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega,
      Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih (Nat.le_add_right a d)]
    push_cast
    ring

private lemma logPhaseSum_eq_abel_tail (A B : ℕ) (θ : ℝ) :
    logPhaseSum A B θ =
      (Real.log ((A + 1 : ℕ) : ℝ) : ℂ) * linearPhaseSum A B θ +
        ∑ j ∈ Finset.Ico (A + 1) B,
          ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) * linearPhaseSum j B θ := by
  have hterm : ∀ k ∈ Finset.Ioc A B, (Real.log k : ℂ) * addPhase ((k : ℝ) * θ) =
      (Real.log ((A + 1 : ℕ) : ℝ) : ℂ) * addPhase ((k : ℝ) * θ) +
        ∑ j ∈ Finset.Ico (A + 1) B, if j < k then
          ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) * addPhase ((k : ℝ) * θ)
        else 0 := fun k hk ↦ by
    rw [Finset.mem_Ioc] at hk
    have hfilt : (Finset.Ico (A + 1) B).filter (· < k) = Finset.Ico (A + 1) k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, ← Complex.ofReal_sum,
      sum_Ico_log_succ_sub_eq (by omega : A + 1 ≤ k)]
    push_cast
    ring
  rw [logPhaseSum_def, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← linearPhaseSum_def A B θ, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  have hfilt : (Finset.Ioc A B).filter (j < ·) = Finset.Ioc j B := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_filter, hfilt, ← Finset.mul_sum, ← linearPhaseSum_def j B θ]

/-- **Abel Summation Bound for Logarithmic Phase Sums (Guarded Form)**. -/
theorem norm_logPhaseSum_le_minorArcCap {A B : ℕ} (hAB : A ≤ B) (hB : 1 ≤ B) (θ : ℝ) :
    ‖logPhaseSum A B θ‖ ≤ Real.log B * minorArcCap ((B : ℝ) - (A : ℝ)) θ := by
  have hcap_nn := minorArcCap_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hAB)) θ
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · rw [logPhaseSum_self, norm_zero]
    exact mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hB)) hcap_nn
  · rw [logPhaseSum_eq_abel_tail A B θ]
    have hlogA1_nn : 0 ≤ Real.log ((A + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_pos A)
    have hhead : ‖(Real.log ((A + 1 : ℕ) : ℝ) : ℂ) * linearPhaseSum A B θ‖ ≤
        Real.log ((A + 1 : ℕ) : ℝ) * minorArcCap ((B : ℝ) - (A : ℝ)) θ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogA1_nn]
      exact mul_le_mul_of_nonneg_left (norm_linearPhaseSum_le_minorArcCap hlt.le θ) hlogA1_nn
    have htail_term : ∀ j ∈ Finset.Ico (A + 1) B,
        ‖((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) * linearPhaseSum j B θ‖ ≤
          (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) * minorArcCap ((B : ℝ) - (A : ℝ)) θ :=
      fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        have hj_pos : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
        have hdiff_nn : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log j :=
          sub_nonneg.mpr (Real.log_le_log hj_pos (by exact_mod_cast Nat.le_succ j))
        have hAj : (A : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : A ≤ j)
        have hjB : ‖linearPhaseSum j B θ‖ ≤ minorArcCap ((B : ℝ) - (A : ℝ)) θ :=
          (norm_linearPhaseSum_le_minorArcCap hj.2.le θ).trans
            (minorArcCap_mono_left (W₂ := (B : ℝ) - (A : ℝ)) (by linarith) θ)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_left hjB hdiff_nn
    refine ((norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)).trans ?_
    refine (add_le_add hhead (Finset.sum_le_sum htail_term)).trans_eq ?_
    rw [← Finset.sum_mul, sum_Ico_log_succ_sub_eq (by omega : A + 1 ≤ B)]
    ring

/-- **Abel Summation Bound for Logarithmic Phase Sums**: for $A \le B$, $1 \le B$, and
$\|\theta\| \neq 0$, $\|\sum_{A < k \le B} (\log k) e(k \theta)\| \le (\log B)
\min(B - A, (2 \|\theta\|)^{-1})$. -/
theorem norm_logPhaseSum_le_min {A B : ℕ} (hAB : A ≤ B) (hB : 1 ≤ B) {θ : ℝ}
    (hθ : distInt θ ≠ 0) :
    ‖logPhaseSum A B θ‖ ≤ Real.log B * min ((B : ℝ) - (A : ℝ)) (2 * distInt θ)⁻¹ :=
  minorArcCap_of_distInt_ne_zero hθ ▸ norm_logPhaseSum_le_minorArcCap hAB hB θ

/-! ### 3. Dirichlet Rational-Approximation Reciprocal Sum Lemmas -/

private lemma int_gcd_eq_one_of_coprime {a q : ℕ} (h : Nat.Coprime a q) :
    Int.gcd (a : ℤ) q = 1 := by
  rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast]
  exact Nat.coprime_iff_gcd_eq_one.mp h

/-- On $(m_0, m_0 + q]$ with $\gcd(a, q) = 1$, $m \mapsto ((m a + k_0) \bmod q).\mathrm{val}$ in
`ZMod q` is a bijection onto `{0, ..., q - 1}`. -/
theorem bijOn_zmod_affine_Ioc (q : ℕ) [NeZero q] {a : ℤ} (hcop : Int.gcd a q = 1)
    (k₀ : ℤ) (m₀ : ℕ) :
    Set.BijOn (fun m : ℕ ↦ ((m : ZMod q) * (a : ZMod q) + (k₀ : ZMod q)).val)
      (Finset.Ioc m₀ (m₀ + q) : Set ℕ) (Finset.range q : Set ℕ) := by
  set f : ℕ → ℕ := fun m ↦ ((m : ZMod q) * (a : ZMod q) + (k₀ : ZMod q)).val
  have hmaps : Set.MapsTo f (Finset.Ioc m₀ (m₀ + q) : Set ℕ) (Finset.range q : Set ℕ) :=
    fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _))
  have hinj : Set.InjOn f (Finset.Ioc m₀ (m₀ + q) : Set ℕ) := fun m₁ hm₁ m₂ hm₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Ioc] at hm₁ hm₂
    have hmul : (((m₁ : ℤ) * a - (m₂ : ℤ) * a : ℤ) : ZMod q) = 0 := by
      simpa using sub_eq_zero.mpr (add_right_cancel (ZMod.val_injective q heq))
    have hdvd_prod : (q : ℤ) ∣ ((m₁ : ℤ) - m₂) * a :=
      sub_mul (m₁ : ℤ) m₂ a ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hmul
    have hdvd_diff : (q : ℤ) ∣ (m₁ : ℤ) - m₂ :=
      (Int.isCoprime_iff_gcd_eq_one.mpr hcop).symm.dvd_of_dvd_mul_left
        (mul_comm ((m₁ : ℤ) - m₂) a ▸ hdvd_prod)
    have hdvd_nat : q ∣ ((m₁ : ℤ) - m₂).natAbs := by
      simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd_diff
    by_contra hne
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) hdvd_nat
    rcases Int.natAbs_eq ((m₁ : ℤ) - m₂) with hsign | hsign
    · omega
    · omega
  have hsub : (Finset.Ioc m₀ (m₀ + q)).image f ⊆ Finset.range q := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
    exact hmaps hm
  have heq_set : (Finset.Ioc m₀ (m₀ + q)).image f = Finset.range q :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Ioc, Finset.card_range]
      omega)
  refine ⟨hmaps, hinj, fun r hr ↦ ?_⟩
  rw [Finset.mem_coe, ← heq_set, Finset.mem_image] at hr
  rcases hr with ⟨m, hm, rfl⟩
  exact ⟨m, hm, rfl⟩

private noncomputable def residueWeight (W : ℝ) (q r : ℕ) : ℝ :=
  if r = 0 ∨ r = 1 ∨ r = q - 1 then W
  else (q : ℝ) / (2 * ((min (r - 1) (q - 1 - r) : ℕ) : ℝ))

private lemma sum_range_residueWeight_le {q : ℕ} (hq : 4 ≤ q) (W : ℝ) :
    ∑ r ∈ Finset.range q, residueWeight W q r ≤ 3 * W + (q : ℝ) * (1 + Real.log q) := by
  have hpart : Finset.range q = {0, 1, q - 1} ∪ Finset.Icc 2 (q - 2) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0, 1, q - 1} : Finset ℕ) (Finset.Icc 2 (q - 2)) := by
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hr₁ hr₂
    omega
  rw [hpart, Finset.sum_union hdisj]
  have hbd3 : ∑ r ∈ ({0, 1, q - 1} : Finset ℕ), residueWeight W q r = 3 * W := by
    rw [Finset.sum_insert (by simp [show 0 ≠ q - 1 by omega]),
      Finset.sum_insert (by simp [show 1 ≠ q - 1 by omega]), Finset.sum_singleton]
    simp only [residueWeight, true_or, or_true, ↓reduceIte]
    ring
  have hpt_mid : ∀ r ∈ Finset.Icc 2 (q - 2), residueWeight W q r ≤
      (q : ℝ) / (2 * ((r - 1 : ℕ) : ℝ)) + (q : ℝ) / (2 * ((q - 1 - r : ℕ) : ℝ)) := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    simp only [residueWeight, (show ¬ (r = 0 ∨ r = 1 ∨ r = q - 1) by omega), ↓reduceIte]
    have ha : 0 ≤ (q : ℝ) / (2 * ((r - 1 : ℕ) : ℝ)) := by positivity
    have hb : 0 ≤ (q : ℝ) / (2 * ((q - 1 - r : ℕ) : ℝ)) := by positivity
    rcases min_cases (r - 1) (q - 1 - r) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]
      linarith
    · rw [hm]
      linarith
  have hharm : ∑ t ∈ Finset.Icc 1 (q - 3), (q : ℝ) / (2 * (t : ℝ)) ≤
      ((q : ℝ) / 2) * (1 + Real.log q) := by
    have hsub : ∑ t ∈ Finset.Icc 1 (q - 3), (t : ℝ)⁻¹ ≤ 1 + Real.log q :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        (fun _ _ _ ↦ by positivity)).trans
        ((by simp [harmonic_eq_sum_Icc] : ∑ t ∈ Finset.Icc 1 q, (t : ℝ)⁻¹ = harmonic q).trans_le
          (harmonic_le_one_add_log q))
    rw [show ∑ t ∈ Finset.Icc 1 (q - 3), (q : ℝ) / (2 * (t : ℝ)) =
        ((q : ℝ) / 2) * ∑ t ∈ Finset.Icc 1 (q - 3), (t : ℝ)⁻¹ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact mul_le_mul_of_nonneg_left hsub (by positivity)
  have hs1 : ∑ r ∈ Finset.Icc 2 (q - 2), (q : ℝ) / (2 * ((r - 1 : ℕ) : ℝ)) =
      ∑ t ∈ Finset.Icc 1 (q - 3), (q : ℝ) / (2 * (t : ℝ)) := by
    refine Finset.sum_nbij (fun r ↦ r - 1) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)
      (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Icc] at hr ⊢
      omega
    · rw [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
      dsimp only at heq
      omega
    · rw [Finset.mem_coe, Finset.mem_Icc] at ht
      refine ⟨t + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
  have hs2 : ∑ r ∈ Finset.Icc 2 (q - 2), (q : ℝ) / (2 * ((q - 1 - r : ℕ) : ℝ)) =
      ∑ t ∈ Finset.Icc 1 (q - 3), (q : ℝ) / (2 * (t : ℝ)) := by
    refine Finset.sum_nbij (fun r ↦ q - 1 - r) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)
      (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Icc] at hr ⊢
      omega
    · rw [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
      dsimp only at heq
      omega
    · rw [Finset.mem_coe, Finset.mem_Icc] at ht
      refine ⟨q - 1 - t, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
  have hmid := Finset.sum_le_sum hpt_mid
  rw [Finset.sum_add_distrib, hs1, hs2] at hmid
  linarith [hbd3, hmid, hharm]

private lemma sum_Ioc_minorArcCap_le_of_ge_four {q : ℕ} [NeZero q] {a : ℤ} {α W : ℝ}
    (hq : 4 ≤ q) (hcop : Int.gcd a q = 1)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (m₀ : ℕ) :
    ∑ m ∈ Finset.Ioc m₀ (m₀ + q), minorArcCap W ((m : ℝ) * α) ≤
      3 * W + (q : ℝ) * (1 + Real.log q) := by
  have hq4R : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  set β : ℝ := α - (a : ℝ) / q
  set φ₀ : ℝ := ((m₀ : ℝ) + ((q : ℝ) + 1) / 2) * β
  set k₀ : ℤ := Int.floor ((q : ℝ) * φ₀ + 1 / 2)
  set u : ℝ := (q : ℝ) * φ₀ - (k₀ : ℝ)
  have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr
    ⟨by linarith [Int.floor_le ((q : ℝ) * φ₀ + 1 / 2)],
      by linarith [Int.lt_floor_add_one ((q : ℝ) * φ₀ + 1 / 2)]⟩
  set f : ℕ → ℕ := fun m ↦ ((m : ZMod q) * (a : ZMod q) + (k₀ : ZMod q)).val
  have hbij := bijOn_zmod_affine_Ioc q hcop k₀ m₀
  have hpt : ∀ m ∈ Finset.Ioc m₀ (m₀ + q),
      minorArcCap W ((m : ℝ) * α) ≤ residueWeight W q (f m) := fun m hm ↦ by
    rw [Finset.mem_Ioc] at hm
    set r : ℕ := f m
    have hr_lt : r < q := ZMod.val_lt _
    by_cases hbd : r = 0 ∨ r = 1 ∨ r = q - 1
    · simp only [residueWeight, r, hbd, ↓reduceIte]
      exact minorArcCap_le_left W ((m : ℝ) * α)
    · simp only [residueWeight, r, hbd, ↓reduceIte]
      push Not at hbd
      rcases hbd with ⟨hr0, hr1, hrq⟩
      set ε : ℝ := u / (q : ℝ) + (((m : ℝ) - m₀) - ((q : ℝ) + 1) / 2) * β
      have hm_lo : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hm_hi : (m : ℝ) ≤ (m₀ : ℝ) + q := by exact_mod_cast hm.2
      have hmid_abs : |((m : ℝ) - m₀) - ((q : ℝ) + 1) / 2| ≤ ((q : ℝ) - 1) / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hε_lt : |ε| < 1 / (q : ℝ) := by
        have h1 : |u / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
          rw [abs_div, abs_of_pos hq_pos]
          exact (div_le_div_of_nonneg_right hu_abs hq_pos.le).trans_eq (by ring)
        have h2 : |(((m : ℝ) - m₀) - ((q : ℝ) + 1) / 2) * β| ≤
            ((q : ℝ) - 1) / (2 * (q : ℝ) ^ 2) := by
          rw [abs_mul]
          exact (mul_le_mul hmid_abs hα (abs_nonneg _) (by linarith)).trans_eq (by ring)
        have hsum_eq : 1 / (2 * (q : ℝ)) + ((q : ℝ) - 1) / (2 * (q : ℝ) ^ 2) =
            1 / (q : ℝ) - 1 / (2 * (q : ℝ) ^ 2) := by
          field_simp [hq_ne]
          ring
        have hpos_sq : 0 < 1 / (2 * (q : ℝ) ^ 2) := by positivity
        linarith [abs_add_le (u / (q : ℝ)) ((((m : ℝ) - m₀) - ((q : ℝ) + 1) / 2) * β)]
      have hcast : (((m : ℤ) * a + k₀ : ℤ) : ZMod q) =
          (m : ZMod q) * (a : ZMod q) + (k₀ : ZMod q) := by
        push_cast
        rfl
      have hmod_Z : (r : ℤ) = ((m : ℤ) * a + k₀) % (q : ℤ) := by
        have hv := ZMod.val_intCast (n := q) ((m : ℤ) * a + k₀)
        rwa [hcast] at hv
      set t : ℤ := ((m : ℤ) * a + k₀) / (q : ℤ)
      have hdiv_R : (m : ℝ) * a + k₀ = (r : ℝ) + (q : ℝ) * t := by
        exact_mod_cast (by linarith [Int.mul_ediv_add_emod ((m : ℤ) * a + k₀) (q : ℤ)] :
          (m : ℤ) * a + k₀ = (r : ℤ) + (q : ℤ) * t)
      have hr_eq : (r : ℝ) = (m : ℝ) * a + k₀ - (q : ℝ) * t := by linarith [hdiv_R]
      have hdecomp : (m : ℝ) * α = ((r : ℝ) / q + ε) + (t : ℝ) := by
        dsimp only [ε, u, φ₀, β]
        rw [hr_eq]
        field_simp [hq_ne]
        ring
      set s : ℕ := min (r - 1) (q - 1 - r)
      have hs1_nat : s ≤ r - 1 := min_le_left _ _
      have hs2_nat : s ≤ q - 1 - r := min_le_right _ _
      have hs_pos : 1 ≤ s := le_min (by omega) (by omega)
      have hs_posR : (0 : ℝ) < (s : ℝ) / q := by positivity
      have hε_bounds := abs_lt.mp hε_lt
      have hs_le1 : (s : ℝ) ≤ (r : ℝ) - 1 := by
        have hreal : (s : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (show s + 1 ≤ r by omega)
        linarith
      have hs_le2 : (s : ℝ) ≤ (q : ℝ) - 1 - r := by
        have hreal : (s : ℝ) + r + 1 ≤ (q : ℝ) := by exact_mod_cast (show s + r + 1 ≤ q by omega)
        linarith
      have hy_lo : (s : ℝ) / q ≤ (r : ℝ) / q + ε := by
        have h1 := div_le_div_of_nonneg_right hs_le1 hq_pos.le
        rw [sub_div] at h1
        linarith [hε_bounds.1]
      have hy_hi : (r : ℝ) / q + ε ≤ 1 - (s : ℝ) / q := by
        have h1 := div_le_div_of_nonneg_right hs_le2 hq_pos.le
        have h2 : 1 - ((q : ℝ) - 1 - r) / q = (r : ℝ) / q + 1 / (q : ℝ) := by
          field_simp [hq_ne]
          ring
        linarith [hε_bounds.2]
      have hdist_lb : (s : ℝ) / q ≤ distInt ((m : ℝ) * α) := by
        rw [hdecomp, distInt_add_intCast]
        exact le_distInt_of_mem_Icc hy_lo hy_hi
      have hs_ne : (s : ℝ) ≠ 0 := by positivity
      calc minorArcCap W ((m : ℝ) * α)
          ≤ (2 * distInt ((m : ℝ) * α))⁻¹ :=
            minorArcCap_le_inv_two_mul_distInt (hs_posR.trans_le hdist_lb).ne'
        _ ≤ (2 * ((s : ℝ) / q))⁻¹ := inv_anti₀ (by positivity) (by linarith)
        _ = (q : ℝ) / (2 * (s : ℝ)) := by field_simp [hq_ne, hs_ne]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_bij (fun m _ ↦ f m) (fun m hm ↦ hbij.mapsTo hm)
    (fun m₁ hm₁ m₂ hm₂ h ↦ hbij.injOn hm₁ hm₂ h)
    (fun r hr ↦ by
      rcases hbij.surjOn hr with ⟨m, hm, rfl⟩
      exact ⟨m, hm, rfl⟩) (fun _ _ ↦ rfl)]
  exact sum_range_residueWeight_le hq W

/-- **Davenport's Block Reciprocal-Distance Lemma (Guarded Form)**. -/
theorem sum_Ioc_minorArcCap_le {q : ℕ} {a : ℤ} {α W : ℝ} (hq : 1 ≤ q) (hW : 0 ≤ W)
    (hcop : Int.gcd a q = 1) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (m₀ : ℕ) :
    ∑ m ∈ Finset.Ioc m₀ (m₀ + q), minorArcCap W ((m : ℝ) * α) ≤
      3 * W + (q : ℝ) * (1 + Real.log q) := by
  by_cases hq4 : 4 ≤ q
  · exact @sum_Ioc_minorArcCap_le_of_ge_four q ⟨by omega⟩ a α W hq4 hcop hα m₀
  · have hq3 : q ≤ 3 := by omega
    have h1 : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr hq)
    calc ∑ m ∈ Finset.Ioc m₀ (m₀ + q), minorArcCap W ((m : ℝ) * α)
        ≤ ∑ _m ∈ Finset.Ioc m₀ (m₀ + q), W :=
          Finset.sum_le_sum fun m _ ↦ minorArcCap_le_left W ((m : ℝ) * α)
      _ = (q : ℝ) * W := by
          rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
      _ ≤ 3 * W := mul_le_mul_of_nonneg_right (by exact_mod_cast hq3) hW
      _ ≤ 3 * W + (q : ℝ) * (1 + Real.log q) := le_add_of_nonneg_right (by positivity)

/-- **Davenport's Block Reciprocal-Distance Lemma**. -/
theorem sum_Ioc_min_inv_two_mul_distInt_le {q : ℕ} {a : ℤ} {α W : ℝ} (hq : 1 ≤ q) (hW : 0 ≤ W)
    (hcop : Int.gcd a q = 1) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (m₀ : ℕ) :
    ∑ m ∈ Finset.Ioc m₀ (m₀ + q), min W (2 * distInt ((m : ℝ) * α))⁻¹ ≤
      3 * W + (q : ℝ) * (1 + Real.log q) :=
  (Finset.sum_le_sum (s := Finset.Ioc m₀ (m₀ + q))
    fun m _ ↦ min_le_minorArcCap hW ((m : ℝ) * α)).trans (sum_Ioc_minorArcCap_le hq hW hcop hα m₀)

/-- `Nat.Coprime` version of Davenport's block reciprocal-distance lemma. -/
theorem sum_Ioc_min_inv_two_mul_distInt_le_of_coprime {a q : ℕ} {α W : ℝ} (hq : 1 ≤ q)
    (hW : 0 ≤ W) (hcop : Nat.Coprime a q) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (m₀ : ℕ) :
    ∑ m ∈ Finset.Ioc m₀ (m₀ + q), min W (2 * distInt ((m : ℝ) * α))⁻¹ ≤
      3 * W + (q : ℝ) * (1 + Real.log q) :=
  sum_Ioc_min_inv_two_mul_distInt_le (a := (a : ℤ)) hq hW (int_gcd_eq_one_of_coprime hcop)
    (by simpa using hα) m₀

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    linarith [Finset.sum_nonneg fun x (_ : x ∈ t i ∩ s.biUnion t) ↦ hf x]

/-- **Global Constant-Weight Reciprocal Sum Bound (Guarded Form)**. -/
theorem sum_Icc_minorArcCap_le {q M : ℕ} {a : ℤ} {α W : ℝ} (hq : 1 ≤ q) (hW : 0 ≤ W)
    (hcop : Int.gcd a q = 1) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Finset.Icc 1 M, minorArcCap W ((m : ℝ) * α) ≤
      ((M / q + 1 : ℕ) : ℝ) * (3 * W + (q : ℝ) * (1 + Real.log q)) := by
  have hcov : Finset.Icc 1 M ⊆
      (Finset.range (M / q + 1)).biUnion (fun b ↦ Finset.Ioc (b * q) (b * q + q)) := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    refine Finset.mem_biUnion.mpr ⟨(m - 1) / q,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))), ?_⟩
    have hlo := Nat.div_mul_le_self (m - 1) q
    have hhi := Nat.lt_div_mul_add (a := m - 1) hq
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  calc ∑ m ∈ Finset.Icc 1 M, minorArcCap W ((m : ℝ) * α)
      ≤ ∑ b ∈ Finset.range (M / q + 1),
          ∑ m ∈ Finset.Ioc (b * q) (b * q + q), minorArcCap W ((m : ℝ) * α) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcov
          (fun m _ _ ↦ minorArcCap_nonneg hW ((m : ℝ) * α))).trans
          (sum_biUnion_le_of_nonneg _ _ _ (fun m ↦ minorArcCap_nonneg hW ((m : ℝ) * α)))
    _ ≤ ∑ _b ∈ Finset.range (M / q + 1), (3 * W + (q : ℝ) * (1 + Real.log q)) :=
        Finset.sum_le_sum fun b _ ↦ sum_Ioc_minorArcCap_le hq hW hcop hα (b * q)
    _ = ((M / q + 1 : ℕ) : ℝ) * (3 * W + (q : ℝ) * (1 + Real.log q)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Global Constant-Weight Reciprocal Sum Bound**. -/
theorem sum_Icc_min_inv_two_mul_distInt_le {q M : ℕ} {a : ℤ} {α W : ℝ} (hq : 1 ≤ q)
    (hW : 0 ≤ W) (hcop : Int.gcd a q = 1) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Finset.Icc 1 M, min W (2 * distInt ((m : ℝ) * α))⁻¹ ≤
      ((M / q + 1 : ℕ) : ℝ) * (3 * W + (q : ℝ) * (1 + Real.log q)) :=
  (Finset.sum_le_sum (s := Finset.Icc 1 M)
    fun m _ ↦ min_le_minorArcCap hW ((m : ℝ) * α)).trans (sum_Icc_minorArcCap_le hq hW hcop hα)

/-- `Nat.Coprime` version of the global constant-weight reciprocal sum bound. -/
theorem sum_Icc_min_inv_two_mul_distInt_le_of_coprime {a q M : ℕ} {α W : ℝ} (hq : 1 ≤ q)
    (hW : 0 ≤ W) (hcop : Nat.Coprime a q) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Finset.Icc 1 M, min W (2 * distInt ((m : ℝ) * α))⁻¹ ≤
      ((M / q + 1 : ℕ) : ℝ) * (3 * W + (q : ℝ) * (1 + Real.log q)) :=
  sum_Icc_min_inv_two_mul_distInt_le (a := (a : ℤ)) hq hW (int_gcd_eq_one_of_coprime hcop)
    (by simpa using hα)

private lemma distInt_nat_mul_ge_one_div_two_q {q m : ℕ} {a : ℤ} {α : ℝ}
    (hq : 2 ≤ q) (hm1 : 1 ≤ m) (hm2 : m ≤ q / 2) (hcop : Int.gcd a q = 1)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    1 / (2 * (q : ℝ)) ≤ distInt ((m : ℝ) * α) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hnot_dvd : ¬ ((q : ℤ) ∣ (m : ℤ) * a) := fun hdvd ↦ by
    have hdvd_m : (q : ℤ) ∣ (m : ℤ) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr hcop).symm.dvd_of_dvd_mul_left (mul_comm (m : ℤ) a ▸ hdvd)
    have hle := Nat.le_of_dvd hm1 (Int.ofNat_dvd.mp hdvd_m)
    omega
  have hrat_lb : 1 / (q : ℝ) ≤ distInt ((((m : ℤ) * a : ℤ) : ℝ) / q) := by
    obtain ⟨k, hk⟩ := exists_int_distInt_eq ((((m : ℤ) * a : ℤ) : ℝ) / q)
    rw [hk, show (((m : ℤ) * a : ℤ) : ℝ) / q - (k : ℝ) = (((m : ℤ) * a - k * q : ℤ) : ℝ) / q by
      field_simp [hq_ne]
      push_cast
      ring, abs_div, abs_of_pos hq_pos]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Int.one_le_abs (fun heq ↦ hnot_dvd ⟨k, by linarith⟩)) hq_pos.le
  have hm_le : (m : ℝ) ≤ (q : ℝ) / 2 := by
    have h2m : (2 * m : ℝ) ≤ q := by exact_mod_cast (show 2 * m ≤ q by omega)
    linarith
  have herr_ub : |(m : ℝ) * (α - (a : ℝ) / q)| ≤ 1 / (2 * (q : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    exact (mul_le_mul hm_le hα (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hq_ne])
  have htri : distInt ((((m : ℤ) * a : ℤ) : ℝ) / q) ≤
      distInt ((m : ℝ) * α) + |(m : ℝ) * (α - (a : ℝ) / q)| := by
    rw [show (((m : ℤ) * a : ℤ) : ℝ) / q = (m : ℝ) * α + (-((m : ℝ) * (α - (a : ℝ) / q))) by
      push_cast
      field_simp [hq_ne]
      ring]
    refine (distInt_add_le _ _).trans ?_
    rw [distInt_neg]
    have h0 := distInt_le_abs_sub_int ((m : ℝ) * (α - (a : ℝ) / q)) 0
    rw [Int.cast_zero, sub_zero] at h0
    linarith
  have hdiff_eq : 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by
    field_simp [hq_ne]
    ring
  linarith

private lemma sum_Icc_init_minorArcCap_div_le {q K : ℕ} {a : ℤ} {α X : ℝ}
    (hq : 1 ≤ q) (hK : K ≤ q / 2) (hcop : Int.gcd a q = 1)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Finset.Icc 1 K, minorArcCap (X / (m : ℝ)) ((m : ℝ) * α) ≤
      4 * (q : ℝ) * (1 + Real.log q) := by
  have hlog_q : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  by_cases hq2 : 2 ≤ q
  · have hsub : Finset.Icc 1 K ⊆ Finset.Ioc 0 (0 + q) := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hpt : ∀ m ∈ Finset.Icc 1 K,
        minorArcCap (X / (m : ℝ)) ((m : ℝ) * α) ≤ minorArcCap (q : ℝ) ((m : ℝ) * α) :=
      fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        have hlb := distInt_nat_mul_ge_one_div_two_q hq2 hm.1 (hm.2.trans hK) hcop hα
        have hpos : 0 < distInt ((m : ℝ) * α) :=
          (by positivity : 0 < 1 / (2 * (q : ℝ))).trans_le hlb
        have hq_ne : (q : ℝ) ≠ 0 := by positivity
        have h2 : (1 : ℝ) / q ≤ 2 * distInt ((m : ℝ) * α) := by
          have hmul := mul_le_mul_of_nonneg_left hlb zero_le_two
          rwa [show (2 : ℝ) * (1 / (2 * (q : ℝ))) = 1 / (q : ℝ) by field_simp [hq_ne]] at hmul
        have hinv_le : (2 * distInt ((m : ℝ) * α))⁻¹ ≤ (q : ℝ) :=
          (inv_anti₀ (by positivity) h2).trans_eq (by field_simp [hq_ne])
        rw [minorArcCap_of_distInt_ne_zero hpos.ne', minorArcCap_of_distInt_ne_zero hpos.ne',
          min_eq_right hinv_le]
        exact min_le_right _ _
    exact ((Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun m _ _ ↦ minorArcCap_nonneg (Nat.cast_nonneg q) ((m : ℝ) * α)))).trans
      ((sum_Ioc_minorArcCap_le hq (Nat.cast_nonneg q) hcop hα 0).trans (by nlinarith))
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- **Global Hyperbolic Reciprocal Sum Bound (Guarded Form)**. -/
theorem sum_Icc_minorArcCap_div_le {q M : ℕ} {a : ℤ} {α X : ℝ} (hq : 1 ≤ q) (hM : 1 ≤ M)
    (hX : 0 ≤ X) (hcop : Int.gcd a q = 1) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Finset.Icc 1 M, minorArcCap (X / (m : ℝ)) ((m : ℝ) * α) ≤
      (9 * X / (q : ℝ)) * (1 + Real.log M) + ((M : ℝ) + 5 * q) * (1 + Real.log q) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlog_M : 0 ≤ Real.log M := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  have hlog_q : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  have hsplit : Finset.Icc 1 M = Finset.Icc 1 (min M (q / 2)) ∪ Finset.Icc (q / 2 + 1) M := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (min M (q / 2))) (Finset.Icc (q / 2 + 1) M) := by
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rw [Finset.mem_Icc] at hm₁ hm₂
    omega
  have hinit := sum_Icc_init_minorArcCap_div_le (X := X) hq (min_le_right M (q / 2)) hcop hα
  have hcov : Finset.Icc (q / 2 + 1) M ⊆ (insert 0 (Finset.Icc 1 (M / q))).biUnion
      (fun b ↦ Finset.Ioc (q / 2 + b * q) (q / 2 + b * q + q)) := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    set b : ℕ := (m - (q / 2 + 1)) / q
    have hb_le : b ≤ M / q := Nat.div_le_div_right (by omega)
    have hb_mem : b ∈ insert 0 (Finset.Icc 1 (M / q)) := by
      rcases Nat.eq_zero_or_pos b with hb0 | hbpos
      · exact Finset.mem_insert.mpr (Or.inl hb0)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_Icc.mpr ⟨hbpos, hb_le⟩))
    have hlo : b * q ≤ m - (q / 2 + 1) := Nat.div_mul_le_self _ q
    have hhi : m - (q / 2 + 1) < b * q + q := Nat.lt_div_mul_add hq
    exact Finset.mem_biUnion.mpr ⟨b, hb_mem, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  have hb0 : ∑ m ∈ Finset.Ioc (q / 2) (q / 2 + q), minorArcCap (X / (m : ℝ)) ((m : ℝ) * α) ≤
      6 * X / (q : ℝ) + (q : ℝ) * (1 + Real.log q) := by
    have hmono : ∀ m ∈ Finset.Ioc (q / 2) (q / 2 + q),
        minorArcCap (X / (m : ℝ)) ((m : ℝ) * α) ≤
          minorArcCap (2 * X / (q : ℝ)) ((m : ℝ) * α) := fun m hm ↦ by
      rw [Finset.mem_Ioc] at hm
      have hqm : (q : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show q ≤ 2 * m by omega)
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      exact minorArcCap_mono_left ((div_le_div_iff₀ hm_pos hq_pos).mpr (by nlinarith)) _
    exact ((Finset.sum_le_sum hmono).trans
      (sum_Ioc_minorArcCap_le hq (by positivity) hcop hα (q / 2))).trans_eq (by ring)
  have hb_pos : ∀ b ∈ Finset.Icc 1 (M / q),
      ∑ m ∈ Finset.Ioc (q / 2 + b * q) (q / 2 + b * q + q),
          minorArcCap (X / (m : ℝ)) ((m : ℝ) * α) ≤
        (3 * X / (q : ℝ)) * (b : ℝ)⁻¹ + (q : ℝ) * (1 + Real.log q) := fun b hb ↦ by
    rw [Finset.mem_Icc] at hb
    have hbR_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb.1
    have hmono : ∀ m ∈ Finset.Ioc (q / 2 + b * q) (q / 2 + b * q + q),
        minorArcCap (X / (m : ℝ)) ((m : ℝ) * α) ≤
          minorArcCap (X / ((b : ℝ) * q)) ((m : ℝ) * α) := fun m hm ↦ by
      rw [Finset.mem_Ioc] at hm
      exact minorArcCap_mono_left (div_le_div_of_nonneg_left hX (mul_pos hbR_pos hq_pos)
        (by exact_mod_cast (show b * q ≤ m by omega))) _
    exact ((Finset.sum_le_sum hmono).trans
      (sum_Ioc_minorArcCap_le hq (by positivity) hcop hα (q / 2 + b * q))).trans_eq
      (by field_simp [hq_pos.ne', hbR_pos.ne'])
  have hharm_b : ∑ b ∈ Finset.Icc 1 (M / q), (b : ℝ)⁻¹ ≤ 1 + Real.log M :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self M q))
      (fun _ _ _ ↦ by positivity)).trans
      ((by simp [harmonic_eq_sum_Icc] : ∑ b ∈ Finset.Icc 1 M, (b : ℝ)⁻¹ = harmonic M).trans_le
        (harmonic_le_one_add_log M))
  have hdiv_le : ((M / q : ℕ) : ℝ) * (q : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self M q
  have htail : ∑ m ∈ Finset.Icc (q / 2 + 1) M, minorArcCap (X / (m : ℝ)) ((m : ℝ) * α) ≤
      6 * X / (q : ℝ) + (q : ℝ) * (1 + Real.log q) +
        (3 * X / (q : ℝ)) * (1 + Real.log M) + (M : ℝ) * (1 + Real.log q) := by
    calc ∑ m ∈ Finset.Icc (q / 2 + 1) M, minorArcCap (X / (m : ℝ)) ((m : ℝ) * α)
        ≤ ∑ b ∈ insert 0 (Finset.Icc 1 (M / q)),
            ∑ m ∈ Finset.Ioc (q / 2 + b * q) (q / 2 + b * q + q),
              minorArcCap (X / (m : ℝ)) ((m : ℝ) * α) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hcov
            (fun m _ _ ↦ minorArcCap_nonneg (div_nonneg hX (Nat.cast_nonneg m)) _)).trans
            (sum_biUnion_le_of_nonneg _ _ _
              (fun m ↦ minorArcCap_nonneg (div_nonneg hX (Nat.cast_nonneg m)) _))
      _ ≤ (6 * X / (q : ℝ) + (q : ℝ) * (1 + Real.log q)) +
            ∑ b ∈ Finset.Icc 1 (M / q),
              ((3 * X / (q : ℝ)) * (b : ℝ)⁻¹ + (q : ℝ) * (1 + Real.log q)) := by
          rw [Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 (M / q)), zero_mul, add_zero]
          exact add_le_add hb0 (Finset.sum_le_sum hb_pos)
      _ ≤ 6 * X / (q : ℝ) + (q : ℝ) * (1 + Real.log q) +
            (3 * X / (q : ℝ)) * (1 + Real.log M) + (M : ℝ) * (1 + Real.log q) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
          simp only [Nat.add_sub_cancel, nsmul_eq_mul]
          have h1 := mul_le_mul_of_nonneg_left hharm_b (by positivity : 0 ≤ 3 * X / (q : ℝ))
          have h2 := mul_le_mul_of_nonneg_right hdiv_le (by linarith : 0 ≤ 1 + Real.log q)
          have h3 : ((M / q : ℕ) : ℝ) * ((q : ℝ) * (1 + Real.log q)) =
              (((M / q : ℕ) : ℝ) * (q : ℝ)) * (1 + Real.log q) := by ring
          linarith
  rw [hsplit, Finset.sum_union hdisj]
  have hXq_nn : 0 ≤ X / (q : ℝ) := div_nonneg hX hq_pos.le
  have h6 : 6 * X / (q : ℝ) ≤ (6 * X / (q : ℝ)) * (1 + Real.log M) := by
    rw [show 6 * X / (q : ℝ) = 6 * (X / (q : ℝ)) by ring]
    nlinarith
  have hexp : (9 * X / (q : ℝ)) * (1 + Real.log M) + ((M : ℝ) + 5 * q) * (1 + Real.log q) =
      4 * (q : ℝ) * (1 + Real.log q) + (6 * X / (q : ℝ)) * (1 + Real.log M) +
        (q : ℝ) * (1 + Real.log q) + (3 * X / (q : ℝ)) * (1 + Real.log M) +
        (M : ℝ) * (1 + Real.log q) := by ring
  linarith [hinit, htail, h6, hexp]

/-- **Global Hyperbolic Reciprocal Sum Bound**: $\sum_{m=1}^{M} \min(X/m, (2\|m\alpha\|)^{-1})
\le \frac{9X}{q}(1 + \log M) + (M + 5q)(1 + \log q)$. -/
theorem sum_Icc_min_div_inv_two_mul_distInt_le {q M : ℕ} {a : ℤ} {α X : ℝ} (hq : 1 ≤ q)
    (hM : 1 ≤ M) (hX : 0 ≤ X) (hcop : Int.gcd a q = 1)
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ∑ m ∈ Finset.Icc 1 M, min (X / (m : ℝ)) (2 * distInt ((m : ℝ) * α))⁻¹ ≤
      (9 * X / (q : ℝ)) * (1 + Real.log M) + ((M : ℝ) + 5 * q) * (1 + Real.log q) :=
  (Finset.sum_le_sum (s := Finset.Icc 1 M) fun m _ ↦
    min_le_minorArcCap (div_nonneg hX (Nat.cast_nonneg m)) ((m : ℝ) * α)).trans
    (sum_Icc_minorArcCap_div_le hq hM hX hcop hα)

/-! ### 4. Vaughan's Bilinear Cauchy–Schwarz Exponential Sum Bound -/

/-- Rectangular bilinear exponential sum $\sum_{m} \sum_{k} \alpha_m \beta_k e(m k \theta)$. -/
noncomputable def rectBilinearPhaseSum (α_seq β_seq : ℕ → ℂ) (M₀ M K₀ K : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Ioc M₀ (M₀ + M),
    ∑ k ∈ Finset.Ioc K₀ (K₀ + K), α_seq m * β_seq k * addPhase (((m * k : ℕ) : ℝ) * θ)

/-- Definitional unfolding of `rectBilinearPhaseSum`. -/
theorem rectBilinearPhaseSum_def (α_seq β_seq : ℕ → ℂ) (M₀ M K₀ K : ℕ) (θ : ℝ) :
    rectBilinearPhaseSum α_seq β_seq M₀ M K₀ K θ = ∑ m ∈ Finset.Ioc M₀ (M₀ + M),
      ∑ k ∈ Finset.Ioc K₀ (K₀ + K), α_seq m * β_seq k * addPhase (((m * k : ℕ) : ℝ) * θ) := rfl

private lemma norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]

private lemma shift_corr_le_sum_norm_sq (β_seq : ℕ → ℂ) (K₀ K h : ℕ) :
    2 * (∑ k₂ ∈ (Finset.Ioc K₀ (K₀ + K)).filter (fun k₂ ↦ k₂ + h ∈ Finset.Ioc K₀ (K₀ + K)),
          ‖β_seq (k₂ + h)‖ * ‖β_seq k₂‖) ≤
      2 * ∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β_seq k‖ ^ 2 := by
  set IK : Finset ℕ := Finset.Ioc K₀ (K₀ + K)
  set S : Finset ℕ := IK.filter (fun k₂ ↦ k₂ + h ∈ IK)
  have h2ab : ∑ k₂ ∈ S, 2 * (‖β_seq (k₂ + h)‖ * ‖β_seq k₂‖) ≤
      ∑ k₂ ∈ S, (‖β_seq (k₂ + h)‖ ^ 2 + ‖β_seq k₂‖ ^ 2) :=
    Finset.sum_le_sum fun k₂ _ ↦ by nlinarith [sq_nonneg (‖β_seq (k₂ + h)‖ - ‖β_seq k₂‖)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2ab
  have hinj : Set.InjOn (fun k₂ : ℕ ↦ k₂ + h) (S : Set ℕ) := fun a _ b _ hab ↦ by
    dsimp only at hab
    omega
  have hsub : S.image (fun k₂ ↦ k₂ + h) ⊆ IK := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨k₂, hk₂, rfl⟩
    exact (Finset.mem_filter.mp hk₂).2
  have h1 : ∑ k₂ ∈ S, ‖β_seq (k₂ + h)‖ ^ 2 ≤ ∑ k ∈ IK, ‖β_seq k‖ ^ 2 := by
    rw [← Finset.sum_image (f := fun k ↦ ‖β_seq k‖ ^ 2) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
  have h2 : ∑ k₂ ∈ S, ‖β_seq k₂‖ ^ 2 ≤ ∑ k ∈ IK, ‖β_seq k‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
  linarith

/-- **Inner Bilinear Mean-Square Dispersion Inequality**. -/
theorem sum_Ioc_norm_innerPhaseSum_sq_le (β_seq : ℕ → ℂ) (M₀ M K₀ K : ℕ) (θ : ℝ) :
    ∑ m ∈ Finset.Ioc M₀ (M₀ + M),
        ‖∑ k ∈ Finset.Ioc K₀ (K₀ + K), β_seq k * addPhase (((m * k : ℕ) : ℝ) * θ)‖ ^ 2 ≤
      (∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β_seq k‖ ^ 2) *
        ((M : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 K, minorArcCap (M : ℝ) ((h : ℝ) * θ)) := by
  set IM : Finset ℕ := Finset.Ioc M₀ (M₀ + M)
  set IK : Finset ℕ := Finset.Ioc K₀ (K₀ + K)
  have hexpand : ∑ m ∈ IM, ‖∑ k ∈ IK, β_seq k * addPhase (((m * k : ℕ) : ℝ) * θ)‖ ^ 2 =
      (∑ p ∈ IK ×ˢ IK, β_seq p.1 * star (β_seq p.2) *
        ∑ m ∈ IM, addPhase ((m : ℝ) * (((p.1 : ℝ) - p.2) * θ))).re := by
    have hm : ∀ m ∈ IM, ‖∑ k ∈ IK, β_seq k * addPhase (((m * k : ℕ) : ℝ) * θ)‖ ^ 2 =
        (∑ p ∈ IK ×ˢ IK, β_seq p.1 * star (β_seq p.2) *
          addPhase ((m : ℝ) * (((p.1 : ℝ) - p.2) * θ))).re := fun m _ ↦ by
      rw [norm_sq_eq_re_mul_star, star_sum, Finset.sum_mul]
      congr 1
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [star_mul', star_addPhase]
      have hphase : addPhase (((m * k₁ : ℕ) : ℝ) * θ) * addPhase (-(((m * k₂ : ℕ) : ℝ) * θ)) =
          addPhase ((m : ℝ) * (((k₁ : ℝ) - k₂) * θ)) := by
        rw [← addPhase_add]
        congr 1
        push_cast
        ring
      rw [show (β_seq k₁ * addPhase (((m * k₁ : ℕ) : ℝ) * θ)) *
            (star (β_seq k₂) * addPhase (-(((m * k₂ : ℕ) : ℝ) * θ))) =
          β_seq k₁ * star (β_seq k₂) *
            (addPhase (((m * k₁ : ℕ) : ℝ) * θ) * addPhase (-(((m * k₂ : ℕ) : ℝ) * θ))) by ring,
        hphase]
    rw [Finset.sum_congr rfl hm, ← Complex.re_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
  have hre_le : (∑ p ∈ IK ×ˢ IK, β_seq p.1 * star (β_seq p.2) *
        ∑ m ∈ IM, addPhase ((m : ℝ) * (((p.1 : ℝ) - p.2) * θ))).re ≤
      ∑ p ∈ IK ×ˢ IK, ‖β_seq p.1‖ * ‖β_seq p.2‖ *
        ‖∑ m ∈ IM, addPhase ((m : ℝ) * (((p.1 : ℝ) - p.2) * θ))‖ := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_))
    rw [norm_mul, norm_mul, norm_star]
  set D_diag : Finset (ℕ × ℕ) := (IK ×ˢ IK).filter (fun p ↦ p.1 = p.2)
  set D_gt : Finset (ℕ × ℕ) := (IK ×ˢ IK).filter (fun p ↦ p.2 < p.1)
  set D_lt : Finset (ℕ × ℕ) := (IK ×ˢ IK).filter (fun p ↦ p.1 < p.2)
  have hpart : IK ×ˢ IK = D_diag ∪ (D_gt ∪ D_lt) := by
    ext p
    simp only [D_diag, D_gt, D_lt, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp ↦ (lt_trichotomy p.1 p.2).elim (fun h ↦ Or.inr (Or.inr ⟨hp, h⟩))
        (fun h ↦ h.elim (fun h0 ↦ Or.inl ⟨hp, h0⟩) (fun h1 ↦ Or.inr (Or.inl ⟨hp, h1⟩))),
      fun h ↦ h.elim And.left (fun h' ↦ h'.elim And.left And.left)⟩
  have hdisj1 : Disjoint D_diag (D_gt ∪ D_lt) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [D_diag, D_gt, D_lt, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp2 with ⟨_, h⟩ | ⟨_, h⟩
    · omega
    · omega
  have hdisj2 : Disjoint D_gt D_lt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [D_gt, D_lt, Finset.mem_filter] at hp1 hp2
    omega
  set term : ℕ × ℕ → ℝ := fun p ↦
    ‖β_seq p.1‖ * ‖β_seq p.2‖ * ‖∑ m ∈ IM, addPhase ((m : ℝ) * (((p.1 : ℝ) - p.2) * θ))‖
  have hdiag_eq : ∑ p ∈ D_diag, term p = (M : ℝ) * ∑ k ∈ IK, ‖β_seq k‖ ^ 2 := by
    have hbij : ∑ p ∈ D_diag, term p = ∑ k ∈ IK, ‖β_seq k‖ ^ 2 * (M : ℝ) := by
      refine Finset.sum_nbij (fun p ↦ p.1)
        (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq ((Finset.mem_filter.mp hp₁).2.symm.trans
          (heq.trans (Finset.mem_filter.mp hp₂).2)))
        (fun k hk ↦ ⟨(k, k), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_coe.mp hk, Finset.mem_coe.mp hk⟩, rfl⟩), rfl⟩)
        fun p hp ↦ ?_
      dsimp only [term]
      rw [(Finset.mem_filter.mp hp).2, sub_self, zero_mul]
      have hsum_m : ∑ _m ∈ IM, addPhase ((_m : ℝ) * 0) = (M : ℂ) := by
        simp [IM, mul_zero, Nat.card_Ioc]
      rw [hsum_m, Complex.norm_natCast]
      ring
    rw [hbij, ← Finset.sum_mul, mul_comm]
  have hsymm_off : ∑ p ∈ D_lt, term p = ∑ p ∈ D_gt, term p := by
    refine Finset.sum_nbij Prod.swap (fun p hp ↦ ?_) (fun _ _ _ _ heq ↦ Prod.swap_injective heq)
      (fun p hp ↦ ?_) (fun p _ ↦ ?_)
    · rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp hprod).symm, hlt⟩
    · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hprod, hgt⟩
      exact ⟨p.swap, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr (Finset.mem_product.mp hprod).symm, hgt⟩), Prod.swap_swap p⟩
    · dsimp only [term, Prod.swap]
      rw [mul_comm ‖β_seq p.1‖ ‖β_seq p.2‖]
      congr 1
      have hconj : ∑ m ∈ IM, addPhase ((m : ℝ) * (((p.1 : ℝ) - p.2) * θ)) =
          star (∑ m ∈ IM, addPhase ((m : ℝ) * (((p.2 : ℝ) - p.1) * θ))) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [star_addPhase]
        congr 1
        ring
      rw [hconj, norm_star]
  have hgt_le : 2 * ∑ p ∈ D_gt, term p ≤ (∑ k ∈ IK, ‖β_seq k‖ ^ 2) *
      (2 * ∑ h ∈ Finset.Icc 1 K, minorArcCap (M : ℝ) ((h : ℝ) * θ)) := by
    set S_h : ℕ → Finset ℕ := fun h ↦ IK.filter (fun k₂ ↦ k₂ + h ∈ IK)
    have hsigma_eq : ∑ p ∈ D_gt, term p = ∑ x ∈ (Finset.Icc 1 K).sigma S_h,
        ‖β_seq (x.2 + x.1)‖ * ‖β_seq x.2‖ * ‖linearPhaseSum M₀ (M₀ + M) ((x.1 : ℝ) * θ)‖ := by
      refine Finset.sum_nbij (fun p ↦ ⟨p.1 - p.2, p.2⟩) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun x hx ↦ ?_) (fun p hp ↦ ?_)
      · rcases Finset.mem_filter.mp hp with ⟨hprod, hgt⟩
        rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
        have hp1' : K₀ < p.1 ∧ p.1 ≤ K₀ + K := Finset.mem_Ioc.mp hp1
        have hp2' : K₀ < p.2 ∧ p.2 ≤ K₀ + K := Finset.mem_Ioc.mp hp2
        have hfst : 1 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ K := ⟨by omega, by omega⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr hfst, Finset.mem_filter.mpr ⟨hp2, ?_⟩⟩
        rwa [show p.2 + (p.1 - p.2) = p.1 by omega]
      · have hgt1 := (Finset.mem_filter.mp hp₁).2
        have hgt2 := (Finset.mem_filter.mp hp₂).2
        have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congr_arg Sigma.fst heq
        have h2 : p₁.2 = p₂.2 := congr_arg Sigma.snd heq
        exact Prod.ext (by omega) h2
      · rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hx) with ⟨hh, hk₂⟩
        rcases Finset.mem_filter.mp hk₂ with ⟨hk₂_mem, hsum_mem⟩
        rw [Finset.mem_Icc] at hh
        refine ⟨(x.2 + x.1, x.2), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hsum_mem, hk₂_mem⟩, by omega⟩), ?_⟩
        ext
        · dsimp only
          omega
        · rfl
      · have hgt := (Finset.mem_filter.mp hp).2
        dsimp only [term]
        rw [show p.2 + (p.1 - p.2) = p.1 by omega, Nat.cast_sub hgt.le]
        rfl
    rw [hsigma_eq, Finset.sum_sigma, Finset.mul_sum]
    have hper_h : ∀ h ∈ Finset.Icc 1 K, 2 * ∑ k₂ ∈ S_h h,
        ‖β_seq (k₂ + h)‖ * ‖β_seq k₂‖ * ‖linearPhaseSum M₀ (M₀ + M) ((h : ℝ) * θ)‖ ≤
          (2 * ∑ k ∈ IK, ‖β_seq k‖ ^ 2) * minorArcCap (M : ℝ) ((h : ℝ) * θ) := fun h _ ↦ by
      rw [← Finset.sum_mul, ← mul_assoc]
      have hlin : ‖linearPhaseSum M₀ (M₀ + M) ((h : ℝ) * θ)‖ ≤
          minorArcCap (M : ℝ) ((h : ℝ) * θ) := by
        simpa using norm_linearPhaseSum_le_minorArcCap (Nat.le_add_right M₀ M) ((h : ℝ) * θ)
      exact (mul_le_mul_of_nonneg_right (shift_corr_le_sum_norm_sq β_seq K₀ K h)
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hlin
          (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    refine (Finset.sum_le_sum hper_h).trans_eq ?_
    rw [← Finset.mul_sum]
    ring
  rw [hexpand]
  refine hre_le.trans ?_
  rw [show (∑ p ∈ IK ×ˢ IK, ‖β_seq p.1‖ * ‖β_seq p.2‖ *
      ‖∑ m ∈ IM, addPhase ((m : ℝ) * (((p.1 : ℝ) - p.2) * θ))‖) =
      ∑ p ∈ IK ×ˢ IK, term p from rfl,
    hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2, hsymm_off, hdiag_eq,
    show ∑ p ∈ D_gt, term p + ∑ p ∈ D_gt, term p = 2 * ∑ p ∈ D_gt, term p by ring]
  linarith [hgt_le]

/-- **Vaughan's Bilinear Cauchy–Schwarz Bound (Guarded Form)**. -/
theorem norm_rectBilinearPhaseSum_sq_le_minorArcCap (α_seq β_seq : ℕ → ℂ) (M₀ M K₀ K : ℕ)
    (θ : ℝ) :
    ‖rectBilinearPhaseSum α_seq β_seq M₀ M K₀ K θ‖ ^ 2 ≤
      (∑ m ∈ Finset.Ioc M₀ (M₀ + M), ‖α_seq m‖ ^ 2) *
        (∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β_seq k‖ ^ 2) *
        ((M : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 K, minorArcCap (M : ℝ) ((h : ℝ) * θ)) := by
  set IM : Finset ℕ := Finset.Ioc M₀ (M₀ + M)
  set IK : Finset ℕ := Finset.Ioc K₀ (K₀ + K)
  set F : ℕ → ℂ := fun m ↦ ∑ k ∈ IK, β_seq k * addPhase (((m * k : ℕ) : ℝ) * θ)
  have hfac : rectBilinearPhaseSum α_seq β_seq M₀ M K₀ K θ = ∑ m ∈ IM, α_seq m * F m := by
    rw [rectBilinearPhaseSum_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have htri : ‖∑ m ∈ IM, α_seq m * F m‖ ≤ ∑ m ∈ IM, ‖α_seq m‖ * ‖F m‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ norm_mul _ _)
  have hcs : ‖∑ m ∈ IM, α_seq m * F m‖ ^ 2 ≤ (∑ m ∈ IM, ‖α_seq m‖ ^ 2) * ∑ m ∈ IM, ‖F m‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq IM (fun m ↦ ‖α_seq m‖) (fun m ↦ ‖F m‖))
  rw [hfac, mul_assoc]
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (sum_Ioc_norm_innerPhaseSum_sq_le β_seq M₀ M K₀ K θ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Vaughan's Bilinear Cauchy–Schwarz Bound (`min` Form)** when $\|h \theta\| \neq 0$. -/
theorem norm_rectBilinearPhaseSum_sq_le_min (α_seq β_seq : ℕ → ℂ) (M₀ M K₀ K : ℕ) {θ : ℝ}
    (hθ : ∀ h ∈ Finset.Icc 1 K, distInt ((h : ℝ) * θ) ≠ 0) :
    ‖rectBilinearPhaseSum α_seq β_seq M₀ M K₀ K θ‖ ^ 2 ≤
      (∑ m ∈ Finset.Ioc M₀ (M₀ + M), ‖α_seq m‖ ^ 2) *
        (∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β_seq k‖ ^ 2) *
        ((M : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 K, min (M : ℝ) (2 * distInt ((h : ℝ) * θ))⁻¹) := by
  rw [← Finset.sum_congr rfl fun h hh ↦ minorArcCap_of_distInt_ne_zero (W := (M : ℝ)) (hθ h hh)]
  exact norm_rectBilinearPhaseSum_sq_le_minorArcCap α_seq β_seq M₀ M K₀ K θ

/-- **Vaughan's Minor-Arc Bilinear Bound (Block-Count Form)**. -/
theorem norm_rectBilinearPhaseSum_sq_le_of_int_rat_approx (α_seq β_seq : ℕ → ℂ)
    (M₀ M K₀ K : ℕ) {q : ℕ} {a : ℤ} {θ : ℝ} (hq : 1 ≤ q) (hcop : Int.gcd a q = 1)
    (hθ : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖rectBilinearPhaseSum α_seq β_seq M₀ M K₀ K θ‖ ^ 2 ≤
      (∑ m ∈ Finset.Ioc M₀ (M₀ + M), ‖α_seq m‖ ^ 2) *
        (∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β_seq k‖ ^ 2) *
        ((M : ℝ) + 2 * ((K / q + 1 : ℕ) : ℝ) * (3 * (M : ℝ) + (q : ℝ) * (1 + Real.log q))) := by
  have h1 := norm_rectBilinearPhaseSum_sq_le_minorArcCap α_seq β_seq M₀ M K₀ K θ
  have h2 := sum_Icc_minorArcCap_le (M := K) hq (Nat.cast_nonneg M) hcop hθ
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith)
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- **Vaughan's Symmetric Minor-Arc Bilinear Inequality (Vaughan 1977)** for $2 \le q$,
`Nat.Coprime a q`, and $|\theta - a/q| \le q^{-2}$. -/
theorem norm_rectBilinearPhaseSum_sq_le_of_rat_approx (α_seq β_seq : ℕ → ℂ)
    (M₀ M K₀ K : ℕ) {a q : ℕ} {θ : ℝ} (hq : 2 ≤ q) (hcop : Nat.Coprime a q)
    (hθ : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖rectBilinearPhaseSum α_seq β_seq M₀ M K₀ K θ‖ ^ 2 ≤
      7 * ((∑ m ∈ Finset.Ioc M₀ (M₀ + M), ‖α_seq m‖ ^ 2) *
        (∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β_seq k‖ ^ 2)) *
        ((M : ℝ) + (M : ℝ) * K / q + K + q) * (1 + Real.log q) := by
  have hq1 : 1 ≤ q := by omega
  have hbase := norm_rectBilinearPhaseSum_sq_le_of_int_rat_approx (a := (a : ℤ))
    α_seq β_seq M₀ M K₀ K hq1 (int_gcd_eq_one_of_coprime hcop) (by simpa using hθ)
  have hq_pos : (0 : ℝ) < q := by positivity
  have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr hq1)
  have hdiv_le : ((K / q + 1 : ℕ) : ℝ) ≤ (K : ℝ) / q + 1 := by
    have hmul : ((K / q : ℕ) : ℝ) * (q : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.div_mul_le_self K q
    have hle : ((K / q : ℕ) : ℝ) ≤ (K : ℝ) / q := (le_div_iff₀ hq_pos).mpr hmul
    push_cast
    linarith
  have hfactor : (M : ℝ) + 2 * ((K / q + 1 : ℕ) : ℝ) * (3 * (M : ℝ) + (q : ℝ) * (1 + Real.log q)) ≤
      7 * ((M : ℝ) + (M : ℝ) * K / q + K + q) * (1 + Real.log q) := by
    have hstep1 := mul_le_mul_of_nonneg_right (by linarith : 2 * ((K / q + 1 : ℕ) : ℝ) ≤
        2 * ((K : ℝ) / q + 1)) (by positivity : 0 ≤ 3 * (M : ℝ) + (q : ℝ) * (1 + Real.log q))
    have hexp : (M : ℝ) + 2 * ((K : ℝ) / q + 1) * (3 * (M : ℝ) + (q : ℝ) * (1 + Real.log q)) =
        7 * (M : ℝ) + 6 * ((M : ℝ) * K / q) + 2 * ((K : ℝ) + q) * (1 + Real.log q) := by
      field_simp [hq_pos.ne']
      ring
    have hMK_nn : 0 ≤ (M : ℝ) * K / q := by positivity
    nlinarith [mul_nonneg (Nat.cast_nonneg M) hlog_nn, mul_nonneg hMK_nn hlog_nn]
  set P : ℝ := (∑ m ∈ Finset.Ioc M₀ (M₀ + M), ‖α_seq m‖ ^ 2) *
      (∑ k ∈ Finset.Ioc K₀ (K₀ + K), ‖β_seq k‖ ^ 2)
  have hP_nn : 0 ≤ P := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine (hbase.trans (mul_le_mul_of_nonneg_left hfactor hP_nn)).trans_eq ?_
  dsimp only [P]
  ring

/-! ### 5. Small-Parameter Sanity Checks, Non-Vacuity Witnesses, and Sharpness Counterexamples -/

/-- Exact evaluation $e(1/2) = -1$. -/
theorem addPhase_half : addPhase (1 / 2) = -1 := by
  have h : (2 * Real.pi * Complex.I * (1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [addPhase_def, h, Complex.exp_pi_mul_I]

/-- Exact evaluation $\|1/2\| = 1/2$. -/
theorem distInt_half : distInt (1 / 2) = 1 / 2 := by
  rw [distInt_def, show Int.floor ((1 / 2 : ℝ) + 1 / 2) = 1 by norm_num]
  norm_num

/-- Sharpness of Jordan's lower bound at $x = 1/2$: $\|1 - e(1/2)\| = 2 = 4 \|1/2\|$. -/
theorem norm_one_sub_addPhase_half :
    ‖1 - addPhase (1 / 2)‖ = 2 ∧ 4 * distInt (1 / 2) = ‖1 - addPhase (1 / 2)‖ := by
  rw [addPhase_half, distInt_half]
  norm_num

/-- Sharpness and full-period evaluations of `linearPhaseSum` at $\theta = 1/2$. -/
theorem norm_linearPhaseSum_zero_one_half :
    linearPhaseSum 0 1 (1 / 2) = -1 ∧ ‖linearPhaseSum 0 1 (1 / 2)‖ = (2 * distInt (1 / 2))⁻¹ ∧
      linearPhaseSum 0 2 (1 / 2) = 0 := by
  have h1 : linearPhaseSum 0 1 (1 / 2) = -1 := by
    rw [linearPhaseSum_def, show Finset.Ioc 0 1 = {1} by decide, Finset.sum_singleton,
      Nat.cast_one, one_mul, addPhase_half]
  have h2 : linearPhaseSum 0 2 (1 / 2) = 0 := by
    rw [linearPhaseSum_def, show Finset.Ioc 0 2 = {1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton, Nat.cast_one, one_mul, addPhase_half,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, addPhase_one]
    ring
  rw [h1, h2, distInt_half]
  norm_num

/-- Evaluations at $\theta = 1/3$ ($q = 3, a = 1$). -/
theorem evaluations_one_third :
    distInt (1 / 3) = 1 / 3 ∧ ‖1 - addPhase (1 / 3)‖ = Real.sqrt 3 ∧
      linearPhaseSum 0 3 (1 / 3) = 0 := by
  have hd : distInt (1 / 3) = 1 / 3 := by
    rw [distInt_def, (Int.floor_eq_iff (z := 0)).mpr ⟨by norm_num, by norm_num⟩]
    norm_num
  have hn : ‖1 - addPhase (1 / 3)‖ = Real.sqrt 3 := by
    rw [norm_one_sub_addPhase, show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring,
      Real.sin_pi_div_three, abs_of_nonneg (by positivity)]
    ring
  have hprod : (1 - addPhase (1 / 3)) * linearPhaseSum 0 3 (1 / 3) = 0 := by
    rw [one_sub_addPhase_mul_linearPhaseSum (by omega : 0 ≤ 3) (1 / 3)]
    have hshift : ((3 + 1 : ℕ) : ℝ) * (1 / 3) = ((0 + 1 : ℕ) : ℝ) * (1 / 3) + (1 : ℤ) := by
      push_cast
      ring
    rw [hshift, addPhase_add_intCast, sub_self]
  exact ⟨hd, hn, (mul_eq_zero.mp hprod).resolve_left (norm_ne_zero_iff.mp (hn ▸ by positivity))⟩

/-- Exact evaluation $e(1/4) = i$. -/
theorem addPhase_one_fourth : addPhase (1 / 4) = Complex.I := by
  have h : (2 * Real.pi * Complex.I * (1 / 4 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [addPhase_def, h, Complex.exp_mul_I]
  simp

/-- Evaluations at $\theta = 1/4$ ($q = 4, a = 1$). -/
theorem evaluations_one_fourth :
    distInt (1 / 4) = 1 / 4 ∧ ‖1 - addPhase (1 / 4)‖ = Real.sqrt 2 ∧
      linearPhaseSum 0 2 (1 / 4) = Complex.I - 1 ∧ linearPhaseSum 0 4 (1 / 4) = 0 := by
  have hd : distInt (1 / 4) = 1 / 4 := by
    rw [distInt_def, (Int.floor_eq_iff (z := 0)).mpr ⟨by norm_num, by norm_num⟩]
    norm_num
  have hn : ‖1 - addPhase (1 / 4)‖ = Real.sqrt 2 := by
    rw [norm_one_sub_addPhase, show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring,
      Real.sin_pi_div_four, abs_of_nonneg (by positivity)]
    ring
  have hs2 : linearPhaseSum 0 2 (1 / 4) = Complex.I - 1 := by
    rw [linearPhaseSum_def, show Finset.Ioc 0 2 = {1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton, show ((1 : ℕ) : ℝ) * (1 / 4) = 1 / 4 by norm_num,
      show ((2 : ℕ) : ℝ) * (1 / 4) = 1 / 2 by norm_num, addPhase_one_fourth, addPhase_half]
    ring
  have hprod : (1 - addPhase (1 / 4)) * linearPhaseSum 0 4 (1 / 4) = 0 := by
    rw [one_sub_addPhase_mul_linearPhaseSum (by omega : 0 ≤ 4) (1 / 4)]
    have hshift : ((4 + 1 : ℕ) : ℝ) * (1 / 4) = ((0 + 1 : ℕ) : ℝ) * (1 / 4) + (1 : ℤ) := by
      push_cast
      ring
    rw [hshift, addPhase_add_intCast, sub_self]
  exact ⟨hd, hn, hs2,
    (mul_eq_zero.mp hprod).resolve_left (norm_ne_zero_iff.mp (hn ▸ by positivity))⟩

/-- Small-parameter bilinear evaluation on $1 \le m, k \le 2$ at $\theta = 1/2$. -/
theorem rectBilinearPhaseSum_ones_two_two_half :
    rectBilinearPhaseSum (fun _ ↦ 1) (fun _ ↦ 1) 0 2 0 2 (1 / 2) = 2 := by
  rw [rectBilinearPhaseSum_def, show Finset.Ioc 0 2 = {1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton]
  have h11 : addPhase (((1 * 1 : ℕ) : ℝ) * (1 / 2)) = -1 := by simpa using addPhase_half
  have h12 : addPhase (((2 : ℕ) : ℝ) * (1 / 2)) = 1 := by simp
  have h22 : addPhase (((2 * 2 : ℕ) : ℝ) * (1 / 2)) = 1 := by
    rw [show ((2 * 2 : ℕ) : ℝ) * (1 / 2) = ((2 : ℤ) : ℝ) by norm_num, addPhase_intCast]
  simp only [Nat.one_mul, Nat.mul_one, h11, h12, h22]
  ring

/-- **Non-Vacuity Witness for Minor-Arc Bilinear Saving** at $(a, q) = (1, 64)$, $M = K = 1000$. -/
theorem exists_minor_arc_bilinear_saving_witness :
    ∃ (a q M K : ℕ) (θ : ℝ),
      2 ≤ q ∧ Nat.Coprime a q ∧ |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 ∧
        ‖rectBilinearPhaseSum (fun _ ↦ 1) (fun _ ↦ 1) 0 M 0 K θ‖ ^ 2 <
          ((M * K : ℕ) : ℝ) ^ 2 := by
  refine ⟨1, 64, 1000, 1000, 1 / 64, by omega, by decide, by norm_num, ?_⟩
  have hbound := norm_rectBilinearPhaseSum_sq_le_of_rat_approx
    (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) 0 1000 0 1000 (a := 1) (q := 64) (θ := 1 / 64)
    (by omega) (by decide) (by norm_num)
  have hsum : ∑ _m ∈ Finset.Ioc 0 (0 + 1000), ‖(1 : ℂ)‖ ^ 2 = (1000 : ℝ) := by simp [Nat.card_Ioc]
  rw [hsum] at hbound
  have hlog64 : Real.log 64 < 5 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  calc ‖rectBilinearPhaseSum (fun _ ↦ 1) (fun _ ↦ 1) 0 1000 0 1000 (1 / 64)‖ ^ 2
      ≤ 7 * ((1000 : ℝ) * 1000) *
          ((1000 : ℝ) + (1000 : ℝ) * 1000 / 64 + 1000 + 64) * (1 + Real.log 64) := hbound
    _ < 7 * ((1000 : ℝ) * 1000) *
          ((1000 : ℝ) + (1000 : ℝ) * 1000 / 64 + 1000 + 64) * (1 + 5) := by nlinarith [hlog64]
    _ < (((1000 * 1000 : ℕ) : ℝ)) ^ 2 := by norm_num

/-- **Sharpness Counterexample 1 (Major-Arc Non-Cancellation)** at $\theta = 0$ ($q = 1$). -/
theorem major_arc_zero_no_cancellation (B M K : ℕ) :
    distInt 0 = 0 ∧ ‖linearPhaseSum 0 B 0‖ = (B : ℝ) ∧
      ‖rectBilinearPhaseSum (fun _ ↦ 1) (fun _ ↦ 1) 0 M 0 K 0‖ = (M : ℝ) * K := by
  refine ⟨distInt_zero, ?_, ?_⟩
  · rw [linearPhaseSum_def]
    simp [mul_zero, Nat.card_Ioc]
  · rw [rectBilinearPhaseSum_def]
    simp [mul_zero, Nat.card_Ioc]

/-- **Sharpness Counterexample 2a (Non-Coprime Period Collapse)** at $a = 2, q = 4$. -/
theorem non_coprime_two_four_even_collapse :
    ¬ Nat.Coprime 2 4 ∧ |(2 : ℝ) / 4 - (2 : ℝ) / 4| ≤ 1 / (4 : ℝ) ^ 2 ∧
      (∀ t : ℕ, distInt (((2 * t : ℕ) : ℝ) * ((2 : ℝ) / 4)) = 0) ∧
      (2 : ℕ) ∈ Finset.Ioc 0 4 ∧ (4 : ℕ) ∈ Finset.Ioc 0 4 ∧
      distInt ((2 : ℝ) * ((2 : ℝ) / 4)) = 0 ∧ distInt ((4 : ℝ) * ((2 : ℝ) / 4)) = 0 := by
  have hev : ∀ t : ℕ, distInt (((2 * t : ℕ) : ℝ) * ((2 : ℝ) / 4)) = 0 := fun t ↦ by
    have h : ((2 * t : ℕ) : ℝ) * ((2 : ℝ) / 4) = ((t : ℤ) : ℝ) := by
      push_cast
      ring
    rw [h, distInt_intCast]
  exact ⟨by decide, by norm_num, hev, by decide, by decide, hev 1, hev 2⟩

/-- **Sharpness Counterexample 2b (Failure of Davenport's Block Bound Without Coprimality)**. -/
theorem non_coprime_block_bound_counterexample :
    ¬ Nat.Coprime 4 8 ∧ |(4 : ℝ) / 8 - (4 : ℝ) / 8| ≤ 1 / (8 : ℝ) ^ 2 ∧
      3 * (30 : ℝ) + 8 * (1 + Real.log 8) <
        ∑ m ∈ Finset.Ioc (0 : ℕ) 8, minorArcCap 30 ((m : ℝ) * ((4 : ℝ) / 8)) := by
  refine ⟨by decide, by norm_num, ?_⟩
  have hsub : ({2, 4, 6, 8} : Finset ℕ) ⊆ Finset.Ioc (0 : ℕ) 8 := by decide
  have hm : ∀ n : ℕ, minorArcCap 30 (n : ℝ) = 30 := fun n ↦
    minorArcCap_of_distInt_eq_zero (by simpa using distInt_intCast n)
  have heven : ∑ m ∈ ({2, 4, 6, 8} : Finset ℕ),
      minorArcCap 30 ((m : ℝ) * ((4 : ℝ) / 8)) = 120 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : minorArcCap 30 (1 : ℝ) = 30 := by simpa using hm 1
    have h2 : minorArcCap 30 (2 : ℝ) = 30 := by simpa using hm 2
    have h3 : minorArcCap 30 (3 : ℝ) = 30 := by simpa using hm 3
    have h4 : minorArcCap 30 (4 : ℝ) = 30 := by simpa using hm 4
    norm_num [h1, h2, h3, h4]
  have hsum_ge : (120 : ℝ) ≤
      ∑ m ∈ Finset.Ioc (0 : ℕ) 8, minorArcCap 30 ((m : ℝ) * ((4 : ℝ) / 8)) := by
    rw [← heven]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun m _ _ ↦ minorArcCap_nonneg (by norm_num : (0 : ℝ) ≤ 30) ((m : ℝ) * ((4 : ℝ) / 8)))
  have hlog8 : Real.log 8 < 21 / 10 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  linarith

end NumberTheory.SieveMethods.VaughanDispersion.AdditiveMinorArcs
