module

public import PaperLib.NumberTheory.EpsteinZeta.PlanarThetaDuality

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Horizontal Monotonicity of Planar Lattice Theta Functions

This module proves the horizontal strict monotonicity step of H. L. Montgomery's minimal theta
theorem (1988): for every `Real.sqrt 3 / 2 ≤ y` and `0 < t`, the parameterized planar lattice theta
function `x ↦ latticeTheta (planarParamLattice x y) t` is strictly antitone across `[0, 1 / 2]`.

The proof differentiates the row decomposition `planarTheta_eq_shiftedPlanarTheta_sum` term-by-term,
establishes two-sided `sin (2 π u)` bounds for `-∂_u shiftedPlanarTheta α u` across both regimes
`0 < α ≤ 4` (via its Fourier sine series) and `4 ≤ α` (via direct paired Gaussian differences), and
combines the resulting ratio bound with planar theta inversion `latticeTheta_planar_inv`.

## Main declarations

* `ZLattice.strictAntiOn_latticeTheta_planarParamLattice_fst`: for `Real.sqrt 3 / 2 ≤ y` and
  `0 < t`, `x ↦ latticeTheta (planarParamLattice x y) t` is strictly antitone on
  `Set.Icc 0 (1 / 2)`.
-/

public section

open Filter MeasureTheory Module Submodule Topology
open scoped Pointwise Real RealInnerProductSpace

namespace ZLattice

section HorizontalMonotonicity

private lemma one_add_sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one, zero_add] at h
  linarith

private lemma abs_sin_nat_mul_le (k : ℕ) (θ : ℝ) :
    |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * |Real.sin θ| := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((k : ℝ) * θ) * Real.cos θ| + |Real.cos ((k : ℝ) * θ) * Real.sin θ| :=
          abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| := by
          rw [abs_mul, abs_mul]
      _ ≤ ((k : ℝ) * |Real.sin θ|) * 1 + 1 * |Real.sin θ| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = ((k : ℝ) + 1) * |Real.sin θ| := by ring

private noncomputable def shiftedThetaNegDeriv (α u : ℝ) : ℝ :=
  2 * Real.pi * α * ∑' m : ℤ, ((m : ℝ) + u) * Real.exp (-Real.pi * α * ((m : ℝ) + u) ^ 2)

private lemma summable_exp_int_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable fun m : ℤ ↦ |(m : ℝ)| ^ k * Real.exp (-c * (m : ℝ) ^ 2) := by
  have hc' : 0 < c / Real.pi := div_pos hc Real.pi_pos
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hc' k).congr fun m ↦ ?_
  rw [Int.cast_abs]
  congr 2
  field_simp [Real.pi_ne_zero]
  ring

private lemma gauss_deriv_term_bound {α : ℝ} (hα : 0 < α) (z : ℝ) :
    |2 * Real.pi * α * z * Real.exp (-Real.pi * α * z ^ 2)| ≤
      (2 * Real.pi * α + 4) * Real.exp (-(Real.pi * α / 2) * z ^ 2) := by
  have hz1 : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z, abs_nonneg z]
  have hexp : Real.pi * α / 2 * z ^ 2 + 1 ≤ Real.exp (Real.pi * α / 2 * z ^ 2) :=
    Real.add_one_le_exp _
  have hpa : 0 < Real.pi * α := mul_pos Real.pi_pos hα
  have hlin : 2 * Real.pi * α * |z| ≤
      (2 * Real.pi * α + 4) * Real.exp (Real.pi * α / 2 * z ^ 2) := by
    calc 2 * Real.pi * α * |z|
        ≤ 2 * Real.pi * α * (1 + z ^ 2) := by gcongr
      _ ≤ (2 * Real.pi * α + 4) * (Real.pi * α / 2 * z ^ 2 + 1) := by
          nlinarith [mul_nonneg (sq_nonneg (Real.pi * α)) (sq_nonneg z)]
      _ ≤ (2 * Real.pi * α + 4) * Real.exp (Real.pi * α / 2 * z ^ 2) := by gcongr
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * α),
    abs_of_pos (Real.exp_pos _)]
  calc 2 * Real.pi * α * |z| * Real.exp (-Real.pi * α * z ^ 2)
      ≤ (2 * Real.pi * α + 4) * Real.exp (Real.pi * α / 2 * z ^ 2) *
          Real.exp (-Real.pi * α * z ^ 2) := by gcongr
    _ = (2 * Real.pi * α + 4) * Real.exp (-(Real.pi * α / 2) * z ^ 2) := by
        rw [mul_assoc (2 * Real.pi * α + 4), ← Real.exp_add]; congr 2; ring

private lemma hasDerivAt_shiftedPlanarTheta {α : ℝ} (hα : 0 < α) (u₀ : ℝ) :
    HasDerivAt (shiftedPlanarTheta α) (-shiftedThetaNegDeriv α u₀) u₀ := by
  let S : Set ℝ := Set.Ioo (u₀ - 1) (u₀ + 1)
  let R : ℝ := |u₀| + 1
  let C₀ : ℝ := (2 * Real.pi * α + 4) * Real.exp (Real.pi * α / 2 * R ^ 2)
  let B : ℤ → ℝ := fun m ↦ C₀ * Real.exp (-(Real.pi * α / 4) * (m : ℝ) ^ 2)
  have hB_sum : Summable B := by
    have h0 := (summable_exp_int_sq (by positivity : 0 < Real.pi * α / 4) 0).mul_left C₀
    exact h0.congr fun m ↦ by simp [B, pow_zero]
  let g : ℤ → ℝ → ℝ := fun m u ↦ Real.exp (-Real.pi * α * ((m : ℝ) + u) ^ 2)
  let g' : ℤ → ℝ → ℝ := fun m u ↦
    -2 * Real.pi * α * ((m : ℝ) + u) * Real.exp (-Real.pi * α * ((m : ℝ) + u) ^ 2)
  have hg_deriv (m : ℤ) (u : ℝ) (_ : u ∈ S) : HasDerivAt (g m) (g' m u) u := by
    have h1 : HasDerivAt (fun v : ℝ ↦ -Real.pi * α * ((m : ℝ) + v) ^ 2)
        (-2 * Real.pi * α * ((m : ℝ) + u)) u := by
      have hp := ((hasDerivAt_id' u).const_add (m : ℝ)).pow 2
      exact (hp.const_mul (-Real.pi * α)).congr_deriv (by ring)
    exact (h1.exp).congr_deriv (by dsimp [g']; ring)
  have hg_bound (m : ℤ) (u : ℝ) (hu : u ∈ S) : ‖g' m u‖ ≤ B m := by
    have hu_abs : |u| ≤ R := by
      rw [Set.mem_Ioo] at hu
      rw [abs_le]
      refine ⟨by dsimp [R]; linarith [neg_abs_le u₀], by dsimp [R]; linarith [le_abs_self u₀]⟩
    have hsq : (m : ℝ) ^ 2 / 2 - R ^ 2 ≤ ((m : ℝ) + u) ^ 2 := by
      have h0 : 0 ≤ ((m : ℝ) / 2 + u) ^ 2 + (m : ℝ) ^ 2 / 4 := by positivity
      have hu2 : u ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg u, sq_abs u]
      nlinarith
    rw [Real.norm_eq_abs]
    have hneg : g' m u =
        -(2 * Real.pi * α * ((m : ℝ) + u) * Real.exp (-Real.pi * α * ((m : ℝ) + u) ^ 2)) := by
      dsimp [g']; ring
    rw [hneg, abs_neg]
    refine (gauss_deriv_term_bound hα ((m : ℝ) + u)).trans ?_
    dsimp [B, C₀]
    rw [mul_assoc (2 * Real.pi * α + 4), ← Real.exp_add]
    gcongr
    nlinarith [mul_pos Real.pi_pos hα]
  have hd := hasDerivAt_tsum_of_isPreconnected hB_sum isOpen_Ioo (convex_Ioo _ _).isPreconnected
    hg_deriv hg_bound (by simp [S] : u₀ ∈ S) (summable_shiftedPlanarTheta hα u₀)
    (by simp [S] : u₀ ∈ S)
  have hsum_eq : (∑' m : ℤ, g' m u₀) = -shiftedThetaNegDeriv α u₀ := by
    dsimp [g', shiftedThetaNegDeriv]
    have hrew : (fun m : ℤ ↦ -2 * Real.pi * α * ((m : ℝ) + u₀) *
        Real.exp (-Real.pi * α * ((m : ℝ) + u₀) ^ 2)) =
      fun m : ℤ ↦ -(2 * Real.pi * α * (((m : ℝ) + u₀) *
        Real.exp (-Real.pi * α * ((m : ℝ) + u₀) ^ 2))) := by ext m; ring
    rw [hrew, tsum_neg, tsum_mul_left]
  rw [hsum_eq] at hd
  simpa only [funext (shiftedPlanarTheta_def α), g] using hd

private lemma shiftedThetaNegDeriv_eq_fourier {α : ℝ} (hα : 0 < α) (u : ℝ) :
    shiftedThetaNegDeriv α u =
      4 * Real.pi * (Real.sqrt α)⁻¹ * ∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / α) *
          Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u) := by
  let g : ℤ → ℝ → ℝ := fun k v ↦
    Real.exp (-Real.pi * (k : ℝ) ^ 2 / α) * Real.cos (2 * Real.pi * (k : ℝ) * v)
  let g' : ℤ → ℝ → ℝ := fun k v ↦
    -(2 * Real.pi * (k : ℝ) * Real.exp (-Real.pi * (k : ℝ) ^ 2 / α) *
      Real.sin (2 * Real.pi * (k : ℝ) * v))
  let B : ℤ → ℝ := fun k ↦ 2 * Real.pi * (|(k : ℝ)| ^ 1 * Real.exp (-(Real.pi / α) * (k : ℝ) ^ 2))
  have hB_sum : Summable B := (summable_exp_int_sq (div_pos Real.pi_pos hα) 1).mul_left _
  have hg_deriv (k : ℤ) (v : ℝ) : HasDerivAt (g k) (g' k v) v := by
    have h1 : HasDerivAt (fun w : ℝ ↦ 2 * Real.pi * (k : ℝ) * w) (2 * Real.pi * (k : ℝ)) v := by
      simpa using (hasDerivAt_id v).const_mul (2 * Real.pi * (k : ℝ))
    exact ((h1.cos).const_mul (Real.exp (-Real.pi * (k : ℝ) ^ 2 / α))).congr_deriv (by
      dsimp [g']; ring)
  have hg_bound (k : ℤ) (v : ℝ) : ‖g' k v‖ ≤ B k := by
    rw [Real.norm_eq_abs]
    dsimp [g', B]
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos,
      abs_of_pos (Real.exp_pos _), pow_one,
      show -Real.pi * (k : ℝ) ^ 2 / α = -(Real.pi / α) * (k : ℝ) ^ 2 by ring]
    calc 2 * Real.pi * |(k : ℝ)| * Real.exp (-(Real.pi / α) * (k : ℝ) ^ 2) *
          |Real.sin (2 * Real.pi * (k : ℝ) * v)|
        ≤ 2 * Real.pi * |(k : ℝ)| * Real.exp (-(Real.pi / α) * (k : ℝ) ^ 2) * 1 := by
          gcongr; exact Real.abs_sin_le_one _
      _ = 2 * Real.pi * (|(k : ℝ)| * Real.exp (-(Real.pi / α) * (k : ℝ) ^ 2)) := by ring
  have hg0 : Summable fun k : ℤ ↦ g k 0 := by
    refine Summable.of_norm_bounded (summable_exp_int_sq (div_pos Real.pi_pos hα) 0) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp [g]
    rw [mul_zero, Real.cos_zero, mul_one, abs_of_pos (Real.exp_pos _), pow_zero, one_mul]
    exact le_of_eq (by congr 1; ring)
  have hd_four : HasDerivAt (fun v ↦ (Real.sqrt α)⁻¹ * ∑' k : ℤ, g k v)
      ((Real.sqrt α)⁻¹ * ∑' k : ℤ, g' k u) u :=
    (hasDerivAt_tsum hB_sum hg_deriv hg_bound hg0 u).const_mul (Real.sqrt α)⁻¹
  have hd_eq : HasDerivAt (shiftedPlanarTheta α) ((Real.sqrt α)⁻¹ * ∑' k : ℤ, g' k u) u := by
    simpa only [funext (shiftedPlanarTheta_eq_fourier hα)] using hd_four
  have huniq := (hasDerivAt_shiftedPlanarTheta hα u).unique hd_eq
  have hg'_sum : Summable fun k : ℤ ↦ g' k u :=
    Summable.of_norm_bounded hB_sum fun k ↦ hg_bound k u
  have hhs := hg'_sum.hasSum.nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at hhs
  have hg'0 : g' 0 u = 0 := by simp [g']
  rw [Finset.sum_range_one, Nat.cast_zero, neg_zero, hg'0, add_zero] at hhs
  have hpair (n : ℕ) :
      g' ↑(n + 1) u + g' (-↑(n + 1)) u =
      -(4 * Real.pi * (((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / α) *
        Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u))) := by
    dsimp [g']
    push_cast
    rw [neg_sq,
      show 2 * Real.pi * -((n : ℝ) + 1) * u = -(2 * Real.pi * ((n : ℝ) + 1) * u) by ring,
      Real.sin_neg]
    ring
  simp_rw [hpair] at hhs
  have htsum := hhs.tsum_eq
  rw [tsum_neg, tsum_mul_left] at htsum
  have htsum' : (∑' k : ℤ, g' k u) =
      -(4 * Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / α) *
          Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)) := by
    linarith
  calc shiftedThetaNegDeriv α u
      = -((Real.sqrt α)⁻¹ * ∑' k : ℤ, g' k u) := by linarith [huniq]
    _ = 4 * Real.pi * (Real.sqrt α)⁻¹ * ∑' n : ℕ,
          ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / α) *
            Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u) := by
        rw [htsum']; ring

private lemma summable_fourier_deriv_nat {α : ℝ} (hα : 0 < α) :
    Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / α) := by
  have hZ := summable_exp_int_sq (div_pos Real.pi_pos hα) 1
  have hnat : Summable fun n : ℕ ↦
      |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ 1 * Real.exp (-(Real.pi / α) * (((n + 1 : ℕ) : ℝ) ^ 2)) := by
    have hcomp : Summable fun n : ℕ ↦
        |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ 1 *
          Real.exp (-(Real.pi / α) * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) :=
      hZ.comp_injective fun a b h ↦ Nat.succ.inj (Int.ofNat_inj.mp h)
    exact hcomp.congr fun n ↦ by rw [Int.cast_natCast]
  refine hnat.congr fun n ↦ ?_
  rw [Int.cast_natCast, pow_one, abs_of_nonneg (Nat.cast_nonneg (n + 1))]
  congr 2; ring

private lemma shiftedThetaNegDeriv_add_one {α : ℝ} (hα : 0 < α) (u : ℝ) :
    shiftedThetaNegDeriv α (u + 1) = shiftedThetaNegDeriv α u := by
  rw [shiftedThetaNegDeriv_eq_fourier hα, shiftedThetaNegDeriv_eq_fourier hα]
  congr 1
  refine tsum_congr fun n ↦ ?_
  congr 1
  have hper : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (u + 1) =
      2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u + ((n + 1 : ℕ) : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [hper, Real.sin_add_int_mul_two_pi]

private lemma shiftedThetaNegDeriv_neg {α : ℝ} (hα : 0 < α) (u : ℝ) :
    shiftedThetaNegDeriv α (-u) = -shiftedThetaNegDeriv α u := by
  rw [shiftedThetaNegDeriv_eq_fourier hα, shiftedThetaNegDeriv_eq_fourier hα, ← mul_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [mul_neg, Real.sin_neg, mul_neg]

private lemma shiftedThetaNegDeriv_zero {α : ℝ} (hα : 0 < α) :
    shiftedThetaNegDeriv α 0 = 0 := by
  rw [shiftedThetaNegDeriv_eq_fourier hα]
  simp

private lemma shiftedThetaNegDeriv_half {α : ℝ} (hα : 0 < α) :
    shiftedThetaNegDeriv α (1 / 2) = 0 := by
  rw [shiftedThetaNegDeriv_eq_fourier hα]
  have hterm (n : ℕ) : Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2)) = 0 := by
    rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2) = ((n + 1 : ℕ) : ℝ) * Real.pi by ring]
    exact Real.sin_nat_mul_pi (n + 1)
  simp_rw [hterm, mul_zero, tsum_zero, mul_zero]

private lemma nat_add_three_sq_le (j : ℕ) :
    ((j + 3 : ℕ) : ℝ) ^ 2 ≤ 9 * (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hstep : ((j + 4 : ℕ) : ℝ) ^ 2 ≤ 2 * ((j + 3 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    calc ((j + 1 + 3 : ℕ) : ℝ) ^ 2
        = ((j + 4 : ℕ) : ℝ) ^ 2 := by ring_nf
      _ ≤ 2 * ((j + 3 : ℕ) : ℝ) ^ 2 := hstep
      _ ≤ 2 * (9 * (2 : ℝ) ^ j) := by linarith
      _ = 9 * (2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring

private lemma exp_neg_nine_fourths_lt : Real.exp (-(9 / 4 : ℝ)) < 1 / 8 := by
  have h1 : (65 / 32 : ℝ) ≤ Real.exp (3 / 4) := by
    have h := one_add_sq_div_two_le_exp (x := 3 / 4) (by norm_num)
    linarith
  have h3 : (65 / 32 : ℝ) ^ 3 ≤ Real.exp (9 / 4) := by
    calc (65 / 32 : ℝ) ^ 3 ≤ (Real.exp (3 / 4)) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      _ = Real.exp (9 / 4) := by rw [← Real.exp_nat_mul]; norm_num
  have hgt8 : (8 : ℝ) < Real.exp (9 / 4) := lt_of_lt_of_le (by norm_num) h3
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
  exact hgt8

private lemma exp_neg_three_le : Real.exp (-3 : ℝ) ≤ 1 / 16 := by
  have h1 : (65 / 32 : ℝ) ≤ Real.exp (3 / 4) := by
    have h := one_add_sq_div_two_le_exp (x := 3 / 4) (by norm_num)
    linarith
  have h4 : (65 / 32 : ℝ) ^ 4 ≤ Real.exp 3 := by
    calc (65 / 32 : ℝ) ^ 4 ≤ (Real.exp (3 / 4)) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hge16 : (16 : ℝ) ≤ Real.exp 3 := le_trans (by norm_num) h4
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) hge16

private lemma fourier_tail_le_three_fifths {c : ℝ} (hc : 3 / 4 ≤ c) :
    Summable (fun j : ℕ ↦ ((j + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-c * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) ∧
      ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-c * (((j + 2 : ℕ) : ℝ) ^ 2 - 1)) ≤ 3 / 5 := by
  let f : ℕ → ℝ := fun j ↦ ((j + 2 : ℕ) : ℝ) ^ 2 * Real.exp (-c * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))
  let g : ℕ → ℝ := fun j ↦
    if j = 0 then 4 * Real.exp (-(9 / 4 : ℝ)) else 9 * (1 / 16 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ (j - 1)
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable fun j : ℕ ↦ 9 * (1 / 16 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    exact hgeom.congr fun j ↦ by simp [g]
  have hfg (j : ℕ) : f j ≤ g j := by
    rcases j with _ | j
    · simp only [f, g, ↓reduceIte, Nat.zero_add, Nat.cast_ofNat]
      have h1 : ((2 : ℝ) ^ 2 : ℝ) = 4 := by norm_num
      rw [h1]
      gcongr
      linarith
    · simp only [f, g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        add_tsub_cancel_right]
      have hj_eq : j + 1 + 2 = j + 3 := by omega
      rw [hj_eq]
      have hsq_lb : 4 * ((j + 2 : ℕ) : ℝ) ≤ ((j + 3 : ℕ) : ℝ) ^ 2 - 1 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hexp_le : Real.exp (-c * (((j + 3 : ℕ) : ℝ) ^ 2 - 1)) ≤
          (1 / 16 : ℝ) ^ (j + 2) := by
        have hc_lb : (3 : ℝ) * ((j + 2 : ℕ) : ℝ) ≤ c * (((j + 3 : ℕ) : ℝ) ^ 2 - 1) := by
          calc (3 : ℝ) * ((j + 2 : ℕ) : ℝ)
              = (3 / 4 : ℝ) * (4 * ((j + 2 : ℕ) : ℝ)) := by ring
            _ ≤ c * (((j + 3 : ℕ) : ℝ) ^ 2 - 1) :=
                mul_le_mul hc hsq_lb (by positivity) (by linarith)
        calc Real.exp (-c * (((j + 3 : ℕ) : ℝ) ^ 2 - 1))
            ≤ Real.exp (-((j + 2 : ℕ) * (3 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (-3 : ℝ)) ^ (j + 2) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (1 / 16 : ℝ) ^ (j + 2) :=
                pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_le (j + 2)
      calc ((j + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-c * (((j + 3 : ℕ) : ℝ) ^ 2 - 1))
          ≤ (9 * (2 : ℝ) ^ j) * (1 / 16 : ℝ) ^ (j + 2) :=
            mul_le_mul (nat_add_three_sq_le j) hexp_le (Real.exp_pos _).le (by positivity)
        _ = 9 * (1 / 16 : ℝ) ^ 2 * ((2 : ℝ) ^ j * (1 / 16 : ℝ) ^ j) := by
            rw [pow_add]; ring
        _ = 9 * (1 / 16 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp [f]; positivity) hfg hg_sum
  refine ⟨hf_sum, (hf_sum.tsum_le_tsum hfg hg_sum).trans ?_⟩
  rw [hg_sum.tsum_eq_zero_add]
  have hshift : (∑' j : ℕ, g (j + 1)) =
      9 * (1 / 16 : ℝ) ^ 2 * ∑' j : ℕ, (1 / 8 : ℝ) ^ j := by
    rw [← tsum_mul_left]
    exact tsum_congr fun j ↦ by simp [g]
  rw [hshift, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  dsimp [g]
  linarith [exp_neg_nine_fourths_lt]

private lemma shiftedThetaNegDeriv_bounds_le_four {α u : ℝ} (hα : 0 < α) (hα4 : α ≤ 4)
    (hu0 : 0 < u) (hu12 : u < 1 / 2) :
    let C : ℝ := 4 * Real.pi * (Real.sqrt α)⁻¹ * Real.exp (-Real.pi / α)
    (2 / 5) * C * Real.sin (2 * Real.pi * u) ≤ shiftedThetaNegDeriv α u ∧
      shiftedThetaNegDeriv α u ≤ (8 / 5) * C * Real.sin (2 * Real.pi * u) := by
  intro C
  have hsin_pos : 0 < Real.sin (2 * Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos hu0) (by nlinarith [Real.pi_pos])
  have hc : 3 / 4 ≤ Real.pi / α := by
    rw [le_div_iff₀ hα]
    nlinarith [Real.pi_gt_three]
  obtain ⟨htail_sum, htail_le⟩ := fourier_tail_le_three_fifths hc
  let term : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / α) *
      Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)
  have hterm_sum : Summable term := by
    refine Summable.of_norm_bounded (summable_fourier_deriv_nat hα) fun n ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp [term]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  rw [shiftedThetaNegDeriv_eq_fourier hα]
  change (2 / 5) * C * Real.sin (2 * Real.pi * u) ≤ 4 * Real.pi * (Real.sqrt α)⁻¹ * ∑' n, term n ∧
    4 * Real.pi * (Real.sqrt α)⁻¹ * ∑' n, term n ≤ (8 / 5) * C * Real.sin (2 * Real.pi * u)
  rw [hterm_sum.tsum_eq_zero_add]
  have ht0 : term 0 = Real.exp (-Real.pi / α) * Real.sin (2 * Real.pi * u) := by
    dsimp [term]; norm_num
  have hrem_abs : |∑' j : ℕ, term (j + 1)| ≤
      Real.exp (-Real.pi / α) * Real.sin (2 * Real.pi * u) * (3 / 5) := by
    have hdom_sum : Summable fun j : ℕ ↦
        Real.exp (-Real.pi / α) * Real.sin (2 * Real.pi * u) *
          (((j + 2 : ℕ) : ℝ) ^ 2 *
            Real.exp (-(Real.pi / α) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) :=
      htail_sum.mul_left _
    have hterm_bd (j : ℕ) : ‖term (j + 1)‖ ≤
        Real.exp (-Real.pi / α) * Real.sin (2 * Real.pi * u) *
          (((j + 2 : ℕ) : ℝ) ^ 2 *
            Real.exp (-(Real.pi / α) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) := by
      rw [Real.norm_eq_abs]
      dsimp [term]
      have hj2 : j + 1 + 1 = j + 2 := by omega
      rw [hj2, abs_mul, abs_of_nonneg (by positivity)]
      have hsin_k : |Real.sin (2 * Real.pi * ((j + 2 : ℕ) : ℝ) * u)| ≤
          ((j + 2 : ℕ) : ℝ) * Real.sin (2 * Real.pi * u) := by
        rw [show 2 * Real.pi * ((j + 2 : ℕ) : ℝ) * u = ((j + 2 : ℕ) : ℝ) * (2 * Real.pi * u) by
          ring]
        simpa [abs_of_pos hsin_pos] using abs_sin_nat_mul_le (j + 2) (2 * Real.pi * u)
      have hexp_split : Real.exp (-Real.pi * ((j + 2 : ℕ) : ℝ) ^ 2 / α) =
          Real.exp (-Real.pi / α) *
            Real.exp (-(Real.pi / α) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      calc ((j + 2 : ℕ) : ℝ) *
            (Real.exp (-Real.pi / α) *
              Real.exp (-(Real.pi / α) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) *
            |Real.sin (2 * Real.pi * ((j + 2 : ℕ) : ℝ) * u)|
          ≤ ((j + 2 : ℕ) : ℝ) *
              (Real.exp (-Real.pi / α) *
                Real.exp (-(Real.pi / α) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) *
              (((j + 2 : ℕ) : ℝ) * Real.sin (2 * Real.pi * u)) := by gcongr
        _ = Real.exp (-Real.pi / α) * Real.sin (2 * Real.pi * u) *
              (((j + 2 : ℕ) : ℝ) ^ 2 *
                Real.exp (-(Real.pi / α) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) := by ring
    have hnorm_sum : Summable fun j : ℕ ↦ ‖term (j + 1)‖ :=
      ((summable_nat_add_iff 1).mpr hterm_sum).norm
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
    refine (hnorm_sum.tsum_le_tsum hterm_bd hdom_sum).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left htail_le (by positivity)
  rw [ht0]
  have hK_pos : 0 < 4 * Real.pi * (Real.sqrt α)⁻¹ := by positivity
  obtain ⟨hl, hr⟩ := abs_le.mp hrem_abs
  dsimp [C]
  constructor <;> nlinarith

private lemma two_s_exp_neg_le_eight {s : ℝ} :
    2 * s * Real.exp (-s) ≤ 8 * Real.exp (-(3 / 4) * s) := by
  have h1 : s / 4 + 1 ≤ Real.exp (s / 4) := Real.add_one_le_exp (s / 4)
  have h2 : 2 * s ≤ 8 * Real.exp (s / 4) := by linarith
  calc 2 * s * Real.exp (-s)
      ≤ 8 * Real.exp (s / 4) * Real.exp (-s) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 8 * Real.exp (-(3 / 4) * s) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma gauss_phi_diff_bounds {α a b : ℝ} (hα : 4 ≤ α) (hab : a ≤ b) (ha : 1 / 4 ≤ a) :
    let φ : ℝ → ℝ := fun r ↦ r * Real.exp (-Real.pi * α * r ^ 2)
    (b - a) * ((1 / 2 : ℝ) * Real.exp (-Real.pi * α * b ^ 2)) ≤ φ a - φ b ∧
      φ a - φ b ≤ (b - a) * (8 * Real.exp (-(3 / 4) * Real.pi * α * a ^ 2)) := by
  intro φ
  let negφ : ℝ → ℝ := fun r ↦ -φ r
  have hderiv (r : ℝ) : HasDerivAt negφ
      ((2 * Real.pi * α * r ^ 2 - 1) * Real.exp (-Real.pi * α * r ^ 2)) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -Real.pi * α * x ^ 2) (-2 * Real.pi * α * r) r := by
      exact ((hasDerivAt_pow 2 r).const_mul (-Real.pi * α)).congr_deriv (by ring)
    exact (((hasDerivAt_id' r).mul h1.exp).neg).congr_deriv (by ring)
  have hcont : ContinuousOn negφ (Set.Icc a b) :=
    fun r _ ↦ (hderiv r).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ negφ (Set.Ioo a b) :=
    fun r _ ↦ (hderiv r).differentiableAt.differentiableWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, ⟨hac, hcb⟩, hc_eq⟩ := exists_deriv_eq_slope negφ hlt hcont hdiff
    rw [(hderiv c).deriv, eq_div_iff (sub_pos.mpr hlt).ne'] at hc_eq
    have hdiff_eq : φ a - φ b =
        ((2 * Real.pi * α * c ^ 2 - 1) * Real.exp (-Real.pi * α * c ^ 2)) * (b - a) := by
      dsimp [negφ] at hc_eq; linarith
    have hc_ge : 1 / 4 ≤ c := ha.trans hac.le
    have hcoef_lb : 1 / 2 ≤ 2 * Real.pi * α * c ^ 2 - 1 := by
      have hc2 : 1 / 16 ≤ c ^ 2 := by nlinarith
      have hpa : 12 ≤ Real.pi * α := by nlinarith [Real.pi_gt_three]
      have hpac : 12 * (1 / 16 : ℝ) ≤ (Real.pi * α) * c ^ 2 :=
        mul_le_mul hpa hc2 (by norm_num) (by positivity)
      linarith
    have hlb : (1 / 2 : ℝ) * Real.exp (-Real.pi * α * b ^ 2) ≤
        (2 * Real.pi * α * c ^ 2 - 1) * Real.exp (-Real.pi * α * c ^ 2) := by
      have hexp_le : Real.exp (-Real.pi * α * b ^ 2) ≤ Real.exp (-Real.pi * α * c ^ 2) :=
        Real.exp_le_exp.mpr (by
          have hcb2 : c ^ 2 ≤ b ^ 2 := by nlinarith [hcb.le]
          have hpa_pos : 0 < Real.pi * α := by positivity
          nlinarith)
      exact mul_le_mul hcoef_lb hexp_le (Real.exp_pos _).le (by linarith)
    have hub : (2 * Real.pi * α * c ^ 2 - 1) * Real.exp (-Real.pi * α * c ^ 2) ≤
        8 * Real.exp (-(3 / 4) * Real.pi * α * a ^ 2) := by
      calc (2 * Real.pi * α * c ^ 2 - 1) * Real.exp (-Real.pi * α * c ^ 2)
          ≤ 2 * (Real.pi * α * c ^ 2) * Real.exp (-(Real.pi * α * c ^ 2)) := by
            have := Real.exp_pos (-Real.pi * α * c ^ 2)
            rw [show -(Real.pi * α * c ^ 2) = -Real.pi * α * c ^ 2 by ring]
            nlinarith
        _ ≤ 8 * Real.exp (-(3 / 4) * (Real.pi * α * c ^ 2)) := two_s_exp_neg_le_eight
        _ ≤ 8 * Real.exp (-(3 / 4) * Real.pi * α * a ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hac2 : a ^ 2 ≤ c ^ 2 := by nlinarith [hac.le]
            have hpa_pos : 0 < Real.pi * α := by positivity
            nlinarith
    rw [hdiff_eq]
    exact ⟨by nlinarith [sub_pos.mpr hlt], by nlinarith [sub_pos.mpr hlt]⟩

private lemma exp_neg_sixty_nine_sixteenths_le : Real.exp (-(69 / 16 : ℝ)) ≤ 1 / 32 := by
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have := one_add_sq_div_two_le_exp (x := 1) zero_le_one; linarith
  have he4 : (5 / 2 : ℝ) ^ 4 ≤ Real.exp 4 := by
    calc (5 / 2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h32 : (32 : ℝ) ≤ Real.exp (69 / 16) :=
    le_trans (by norm_num) (he4.trans (Real.exp_le_exp.mpr (by norm_num)))
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h32

private lemma summable_gauss_deriv_shifted {α : ℝ} (hα : 0 < α) (u : ℝ) :
    Summable fun m : ℤ ↦ ((m : ℝ) + u) * Real.exp (-Real.pi * α * ((m : ℝ) + u) ^ 2) :=
  Summable.of_norm_bounded ((summable_shiftedPlanarTheta (half_pos hα) u).mul_left
    ((2 * Real.pi * α + 4) / (2 * Real.pi * α))) fun m ↦ by
    rw [Real.norm_eq_abs]
    have hb := gauss_deriv_term_bound hα ((m : ℝ) + u)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * α)] at hb
    have hpos : 0 < 2 * Real.pi * α := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀' hpos, abs_mul,
      show -Real.pi * (α / 2) = -(Real.pi * α / 2) by ring]
    linarith

private lemma shiftedThetaNegDeriv_bounds_ge_four_left {α u : ℝ} (hα : 4 ≤ α)
    (hu0 : 0 < u) (hu14 : u ≤ 1 / 4) :
    (1 / 2) * α * Real.exp (-Real.pi * α / 4) * Real.sin (2 * Real.pi * u) ≤
        shiftedThetaNegDeriv α u ∧
      shiftedThetaNegDeriv α u ≤ 8 * Real.pi * α * Real.sin (2 * Real.pi * u) := by
  have hα_pos : 0 < α := by linarith
  let φ : ℝ → ℝ := fun r ↦ r * Real.exp (-Real.pi * α * r ^ 2)
  let termZ : ℤ → ℝ := fun m ↦ ((m : ℝ) + u) * Real.exp (-Real.pi * α * ((m : ℝ) + u) ^ 2)
  have hsum_m : Summable termZ := summable_gauss_deriv_shifted hα_pos u
  have hhs := hsum_m.hasSum.nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at hhs
  have htZ0 : termZ 0 = φ u := by simp [termZ, φ]
  rw [Finset.sum_range_one, Nat.cast_zero, neg_zero, htZ0] at hhs
  have hpair (k : ℕ) :
      termZ ↑(k + 1) + termZ (-↑(k + 1)) =
        -(φ (((k + 1 : ℕ) : ℝ) - u) - φ (((k + 1 : ℕ) : ℝ) + u)) := by
    dsimp [termZ, φ]
    push_cast
    have hsq : (-((k : ℝ) + 1) + u) ^ 2 = ((k : ℝ) + 1 - u) ^ 2 := by ring
    rw [hsq]; ring
  simp_rw [hpair] at hhs
  have hdecomp : shiftedThetaNegDeriv α u =
      2 * Real.pi * α * (φ u - ∑' k : ℕ, (φ (((k + 1 : ℕ) : ℝ) - u) -
        φ (((k + 1 : ℕ) : ℝ) + u))) := by
    have hts := hhs.tsum_eq
    rw [tsum_neg] at hts
    dsimp [termZ] at hts
    have hts' : (∑' m : ℤ, ((m : ℝ) + u) * Real.exp (-Real.pi * α * ((m : ℝ) + u) ^ 2)) =
        φ u - ∑' k : ℕ, (φ (((k + 1 : ℕ) : ℝ) - u) - φ (((k + 1 : ℕ) : ℝ) + u)) := by
      linarith
    rw [shiftedThetaNegDeriv, hts']
  have hk_bounds (k : ℕ) :
      0 ≤ φ (((k + 1 : ℕ) : ℝ) - u) - φ (((k + 1 : ℕ) : ℝ) + u) ∧
        φ (((k + 1 : ℕ) : ℝ) - u) - φ (((k + 1 : ℕ) : ℝ) + u) ≤
          16 * u * Real.exp (-Real.pi * α * u ^ 2) * (1 / 32 : ℝ) ^ (k + 1) := by
    have ha : 1 / 4 ≤ ((k + 1 : ℕ) : ℝ) - u := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
    have hab : ((k + 1 : ℕ) : ℝ) - u ≤ ((k + 1 : ℕ) : ℝ) + u := by linarith
    obtain ⟨hlb, hub⟩ := gauss_phi_diff_bounds hα hab ha
    refine ⟨le_trans (mul_nonneg (by linarith) (by positivity)) hlb, ?_⟩
    have hba : (((k + 1 : ℕ) : ℝ) + u) - (((k + 1 : ℕ) : ℝ) - u) = 2 * u := by ring
    rw [hba] at hub
    refine hub.trans ?_
    have hexp_diff : (23 / 64 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
        (3 / 4) * (((k + 1 : ℕ) : ℝ) - u) ^ 2 - u ^ 2 := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    have hexp_step : Real.exp (-(3 / 4) * Real.pi * α * (((k + 1 : ℕ) : ℝ) - u) ^ 2) ≤
        Real.exp (-Real.pi * α * u ^ 2) * (1 / 32 : ℝ) ^ (k + 1) := by
      calc Real.exp (-(3 / 4) * Real.pi * α * (((k + 1 : ℕ) : ℝ) - u) ^ 2)
          = Real.exp (-Real.pi * α * u ^ 2) *
              Real.exp (-Real.pi * α * ((3 / 4) * (((k + 1 : ℕ) : ℝ) - u) ^ 2 - u ^ 2)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-Real.pi * α * u ^ 2) *
              Real.exp (-((k + 1 : ℕ) * (69 / 16 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            have hpa : 12 ≤ Real.pi * α := by nlinarith [Real.pi_gt_three]
            have h1 : 12 * ((23 / 64 : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤
                Real.pi * α * ((3 / 4) * (((k + 1 : ℕ) : ℝ) - u) ^ 2 - u ^ 2) :=
              mul_le_mul hpa hexp_diff (by positivity) (by positivity)
            linarith
        _ = Real.exp (-Real.pi * α * u ^ 2) * (Real.exp (-(69 / 16 : ℝ))) ^ (k + 1) := by
            congr 1; rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.pi * α * u ^ 2) * (1 / 32 : ℝ) ^ (k + 1) := by
            gcongr
            exact exp_neg_sixty_nine_sixteenths_le
    calc 2 * u * (8 * Real.exp (-(3 / 4) * Real.pi * α * (((k + 1 : ℕ) : ℝ) - u) ^ 2))
        = 16 * u * Real.exp (-(3 / 4) * Real.pi * α * (((k + 1 : ℕ) : ℝ) - u) ^ 2) := by ring
      _ ≤ 16 * u * (Real.exp (-Real.pi * α * u ^ 2) * (1 / 32 : ℝ) ^ (k + 1)) := by gcongr
      _ = 16 * u * Real.exp (-Real.pi * α * u ^ 2) * (1 / 32 : ℝ) ^ (k + 1) := by ring
  have htail_dom : Summable fun k : ℕ ↦
      16 * u * Real.exp (-Real.pi * α * u ^ 2) * (1 / 32 : ℝ) ^ (k + 1) := by
    have hg := (summable_geometric_of_lt_one (r := (1 / 32 : ℝ)) (by norm_num)
      (by norm_num)).mul_left (16 * u * Real.exp (-Real.pi * α * u ^ 2) * (1 / 32 : ℝ))
    exact hg.congr fun k ↦ by rw [pow_succ]; ring
  have htail_sum : Summable fun k : ℕ ↦
      φ (((k + 1 : ℕ) : ℝ) - u) - φ (((k + 1 : ℕ) : ℝ) + u) :=
    Summable.of_nonneg_of_le (fun k ↦ (hk_bounds k).1) (fun k ↦ (hk_bounds k).2) htail_dom
  have htail_nn : 0 ≤ ∑' k : ℕ, (φ (((k + 1 : ℕ) : ℝ) - u) - φ (((k + 1 : ℕ) : ℝ) + u)) :=
    tsum_nonneg fun k ↦ (hk_bounds k).1
  have htail_ub : ∑' k : ℕ, (φ (((k + 1 : ℕ) : ℝ) - u) - φ (((k + 1 : ℕ) : ℝ) + u)) ≤
      (16 / 31 : ℝ) * φ u := by
    refine (htail_sum.tsum_le_tsum (fun k ↦ (hk_bounds k).2) htail_dom).trans ?_
    have hrew : (fun k : ℕ ↦ 16 * u * Real.exp (-Real.pi * α * u ^ 2) * (1 / 32 : ℝ) ^ (k + 1)) =
        fun k : ℕ ↦ (16 * φ u * (1 / 32 : ℝ)) * (1 / 32 : ℝ) ^ k := by
      ext k; dsimp [φ]; rw [pow_succ]; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have hφu : 0 ≤ φ u := by dsimp [φ]; positivity
    linarith
  have hjordan : 4 * u ≤ Real.sin (2 * Real.pi * u) := by
    have h := Real.le_sin_mul (x := 4 * u) (by linarith) (by linarith)
    simpa [show Real.pi / 2 * (4 * u) = 2 * Real.pi * u by ring] using h
  have hsin_ub : Real.sin (2 * Real.pi * u) ≤ 2 * Real.pi * u :=
    Real.sin_le (by positivity)
  rw [hdecomp]
  constructor
  · have hφ_lb : (15 / 31 : ℝ) * φ u ≤
        φ u - ∑' k : ℕ, (φ (((k + 1 : ℕ) : ℝ) - u) - φ (((k + 1 : ℕ) : ℝ) + u)) := by linarith
    have hexp_u : Real.exp (-Real.pi * α / 4) ≤ (1 / 2 : ℝ) * Real.exp (-Real.pi * α * u ^ 2) := by
      have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith
      have hpa12 : 12 ≤ Real.pi * α := by nlinarith [Real.pi_gt_three]
      have hpa_pos : 0 < Real.pi * α := mul_pos Real.pi_pos hα_pos
      have hexp_sub : Real.pi * α * u ^ 2 + 1 ≤ Real.pi * α / 4 := by nlinarith
      have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      calc Real.exp (-Real.pi * α / 4)
          ≤ Real.exp (-1 - Real.pi * α * u ^ 2) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-1 : ℝ) * Real.exp (-Real.pi * α * u ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) * Real.exp (-Real.pi * α * u ^ 2) :=
              mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
    calc (1 / 2) * α * Real.exp (-Real.pi * α / 4) * Real.sin (2 * Real.pi * u)
        ≤ (1 / 2) * α * ((1 / 2 : ℝ) * Real.exp (-Real.pi * α * u ^ 2)) *
            (2 * Real.pi * u) := by
          gcongr; exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos hu0)
            (by nlinarith [Real.pi_pos])).le
      _ = (1 / 2 : ℝ) * (Real.pi * α * φ u) := by dsimp [φ]; ring
      _ ≤ (30 / 31 : ℝ) * (Real.pi * α * φ u) := by
          have hnn : 0 ≤ Real.pi * α * φ u := by dsimp [φ]; positivity
          linarith
      _ = 2 * Real.pi * α * ((15 / 31 : ℝ) * φ u) := by ring
      _ ≤ 2 * Real.pi * α * (φ u - ∑' k : ℕ,
            (φ (((k + 1 : ℕ) : ℝ) - u) - φ (((k + 1 : ℕ) : ℝ) + u))) := by gcongr
  · calc 2 * Real.pi * α * (φ u - ∑' k : ℕ,
          (φ (((k + 1 : ℕ) : ℝ) - u) - φ (((k + 1 : ℕ) : ℝ) + u)))
        ≤ 2 * Real.pi * α * φ u :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 2 * Real.pi * α * u := by
          dsimp [φ]
          have h1 : Real.exp (-Real.pi * α * u ^ 2) ≤ 1 := by
            refine Real.exp_le_one_iff.mpr ?_
            have hnn : 0 ≤ Real.pi * α * u ^ 2 := by positivity
            linarith
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hu0.le h1) (by positivity)
      _ ≤ 2 * Real.pi * α * ((1 / 4) * Real.sin (2 * Real.pi * u)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 8 * Real.pi * α * Real.sin (2 * Real.pi * u) := by
          have hsin_nn : 0 ≤ Real.sin (2 * Real.pi * u) := by linarith
          have hpa_pos : 0 < Real.pi * α := mul_pos Real.pi_pos hα_pos
          nlinarith

private lemma shiftedThetaNegDeriv_bounds_ge_four_right {α u : ℝ} (hα : 4 ≤ α)
    (hu14 : 1 / 4 ≤ u) (hu12 : u < 1 / 2) :
    (1 / 2) * α * Real.exp (-Real.pi * α / 4) * Real.sin (2 * Real.pi * u) ≤
        shiftedThetaNegDeriv α u ∧
      shiftedThetaNegDeriv α u ≤ 16 * Real.pi * α * Real.sin (2 * Real.pi * u) := by
  have hα_pos : 0 < α := by linarith
  set δ : ℝ := 1 / 2 - u
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_le : δ ≤ 1 / 4 := by dsimp [δ]; linarith
  have hu_eq : u = 1 / 2 - δ := by dsimp [δ]; ring
  have hsin_eq : Real.sin (2 * Real.pi * u) = Real.sin (2 * Real.pi * δ) := by
    rw [hu_eq, show 2 * Real.pi * (1 / 2 - δ) = Real.pi - 2 * Real.pi * δ by ring, Real.sin_pi_sub]
  let φ : ℝ → ℝ := fun r ↦ r * Real.exp (-Real.pi * α * r ^ 2)
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun k : ℕ ↦ (k : ℤ)) (fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ))
      invFun := fun m ↦ if 0 ≤ m then .inl m.toNat else .inr ((-m - 1).toNat)
      left_inv := fun s ↦ by rcases s with k | k <;> simp; omega
      right_inv := fun m ↦ by
        dsimp; split_ifs with h
        · simp [Int.toNat_of_nonneg h]
        · simp; omega }
  have hsum_m := summable_gauss_deriv_shifted hα_pos u
  have hsum_e : Summable fun s : ℕ ⊕ ℕ ↦
      ((e s : ℝ) + u) * Real.exp (-Real.pi * α * ((e s : ℝ) + u) ^ 2) :=
    e.summable_iff.mpr hsum_m
  have hinl_eq (k : ℕ) :
      ((e (.inl k) : ℝ) + u) * Real.exp (-Real.pi * α * ((e (.inl k) : ℝ) + u) ^ 2) =
        φ ((k : ℝ) + 1 / 2 - δ) := by
    dsimp [e, φ]
    rw [Int.cast_natCast, hu_eq, show (k : ℝ) + (1 / 2 - δ) = (k : ℝ) + 1 / 2 - δ by ring]
  have hinr_eq (k : ℕ) :
      ((e (.inr k) : ℝ) + u) * Real.exp (-Real.pi * α * ((e (.inr k) : ℝ) + u) ^ 2) =
        -φ ((k : ℝ) + 1 / 2 + δ) := by
    dsimp [e, φ]
    rw [hu_eq]; push_cast
    have hsq : (-((k : ℝ) + 1) + (1 / 2 - δ)) ^ 2 = ((k : ℝ) + 1 / 2 + δ) ^ 2 := by ring
    rw [hsq]; ring
  have hsum_inl : Summable fun k : ℕ ↦ φ ((k : ℝ) + 1 / 2 - δ) :=
    (hsum_e.comp_injective Sum.inl_injective).congr hinl_eq
  have hsum_inr : Summable fun k : ℕ ↦ -φ ((k : ℝ) + 1 / 2 + δ) :=
    (hsum_e.comp_injective Sum.inr_injective).congr hinr_eq
  have hdecomp : shiftedThetaNegDeriv α u =
      2 * Real.pi * α * ∑' k : ℕ, (φ ((k : ℝ) + 1 / 2 - δ) - φ ((k : ℝ) + 1 / 2 + δ)) := by
    let F : ℕ ⊕ ℕ → ℝ := fun s ↦
      ((e s : ℝ) + u) * Real.exp (-Real.pi * α * ((e s : ℝ) + u) ^ 2)
    have hhs_inl : HasSum (fun k : ℕ ↦ F (.inl k)) (∑' k : ℕ, φ ((k : ℝ) + 1 / 2 - δ)) :=
      hsum_inl.hasSum.congr_fun hinl_eq
    have hhs_inr : HasSum (fun k : ℕ ↦ F (.inr k)) (∑' k : ℕ, -φ ((k : ℝ) + 1 / 2 + δ)) :=
      hsum_inr.hasSum.congr_fun hinr_eq
    have hhs_sum : HasSum F
        ((∑' k : ℕ, φ ((k : ℝ) + 1 / 2 - δ)) + ∑' k : ℕ, -φ ((k : ℝ) + 1 / 2 + δ)) :=
      hhs_inl.sum hhs_inr
    have hhs_Z := (e.hasSum_iff
      (f := fun m : ℤ ↦ ((m : ℝ) + u) * Real.exp (-Real.pi * α * ((m : ℝ) + u) ^ 2))).mp hhs_sum
    rw [shiftedThetaNegDeriv, hhs_Z.tsum_eq, ← hsum_inl.tsum_add hsum_inr]
    rfl
  have hpair_sum : Summable fun k : ℕ ↦ φ ((k : ℝ) + 1 / 2 - δ) - φ ((k : ℝ) + 1 / 2 + δ) :=
    (hsum_inl.add hsum_inr).congr fun k ↦ by ring
  have hk_nn (k : ℕ) : 0 ≤ φ ((k : ℝ) + 1 / 2 - δ) - φ ((k : ℝ) + 1 / 2 + δ) := by
    have ha : 1 / 4 ≤ (k : ℝ) + 1 / 2 - δ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hab : (k : ℝ) + 1 / 2 - δ ≤ (k : ℝ) + 1 / 2 + δ := by linarith
    exact le_trans (mul_nonneg (by linarith) (by positivity)) (gauss_phi_diff_bounds hα hab ha).1
  have hk_ub (k : ℕ) : φ ((k : ℝ) + 1 / 2 - δ) - φ ((k : ℝ) + 1 / 2 + δ) ≤
      16 * δ * (1 / 2 : ℝ) ^ k := by
    have ha : 1 / 4 ≤ (k : ℝ) + 1 / 2 - δ := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hab : (k : ℝ) + 1 / 2 - δ ≤ (k : ℝ) + 1 / 2 + δ := by linarith
    have hub := (gauss_phi_diff_bounds hα hab ha).2
    rw [show ((k : ℝ) + 1 / 2 + δ) - ((k : ℝ) + 1 / 2 - δ) = 2 * δ by ring] at hub
    refine hub.trans ?_
    have hexp_k : Real.exp (-(3 / 4) * Real.pi * α * ((k : ℝ) + 1 / 2 - δ) ^ 2) ≤
        (1 / 2 : ℝ) ^ k := by
      have hk_sq : (k : ℝ) ≤ ((k : ℝ) + 1 / 2 - δ) ^ 2 := by
        rcases k with _ | k'
        · simp [sq_nonneg]
        · have hk1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
          nlinarith
      have hpa3 : (3 : ℝ) ≤ (3 / 4) * Real.pi * α := by nlinarith [Real.pi_gt_three]
      have hprod_ge : (3 : ℝ) * (k : ℝ) ≤
          (3 / 4) * Real.pi * α * ((k : ℝ) + 1 / 2 - δ) ^ 2 :=
        mul_le_mul hpa3 hk_sq (Nat.cast_nonneg k) (by positivity)
      calc Real.exp (-(3 / 4) * Real.pi * α * ((k : ℝ) + 1 / 2 - δ) ^ 2)
          ≤ Real.exp (-(k : ℝ)) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
        _ = (Real.exp (-1 : ℝ)) ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le (by
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (by norm_num) he1) k
    calc 2 * δ * (8 * Real.exp (-(3 / 4) * Real.pi * α * ((k : ℝ) + 1 / 2 - δ) ^ 2))
        = 16 * δ * Real.exp (-(3 / 4) * Real.pi * α * ((k : ℝ) + 1 / 2 - δ) ^ 2) := by ring
      _ ≤ 16 * δ * (1 / 2 : ℝ) ^ k := by gcongr
  rw [hdecomp, hsin_eq]
  constructor
  · have h0_le : φ (1 / 2 - δ) - φ (1 / 2 + δ) ≤
        ∑' k : ℕ, (φ ((k : ℝ) + 1 / 2 - δ) - φ ((k : ℝ) + 1 / 2 + δ)) := by
      simpa using hpair_sum.le_tsum 0 fun k _ ↦ hk_nn k
    have hhalf1 : (0 : ℝ) ≤ φ (1 / 2) - φ (1 / 2 + δ) :=
      le_trans (mul_nonneg (by linarith) (by positivity))
        (gauss_phi_diff_bounds hα (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 + δ) (by norm_num)).1
    have hhalf2 : δ * ((1 / 2 : ℝ) * Real.exp (-Real.pi * α * (1 / 2 : ℝ) ^ 2)) ≤
        φ (1 / 2 - δ) - φ (1 / 2) := by
      have h := (gauss_phi_diff_bounds hα (by linarith : 1 / 2 - δ ≤ 1 / 2) (by linarith)).1
      rw [show (1 / 2 : ℝ) - (1 / 2 - δ) = δ by ring] at h
      exact h
    have h0_lb : (1 / 2 : ℝ) * δ * Real.exp (-Real.pi * α / 4) ≤
        φ (1 / 2 - δ) - φ (1 / 2 + δ) := by
      rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
        show -Real.pi * α * (1 / 4 : ℝ) = -Real.pi * α / 4 by ring] at hhalf2
      linarith
    have hsin_le : Real.sin (2 * Real.pi * δ) ≤ 2 * Real.pi * δ := Real.sin_le (by positivity)
    calc (1 / 2) * α * Real.exp (-Real.pi * α / 4) * Real.sin (2 * Real.pi * δ)
        ≤ (1 / 2) * α * Real.exp (-Real.pi * α / 4) * (2 * Real.pi * δ) := by gcongr
      _ = 2 * Real.pi * α * ((1 / 2 : ℝ) * δ * Real.exp (-Real.pi * α / 4)) := by ring
      _ ≤ 2 * Real.pi * α * ∑' k : ℕ,
            (φ ((k : ℝ) + 1 / 2 - δ) - φ ((k : ℝ) + 1 / 2 + δ)) :=
          mul_le_mul_of_nonneg_left (h0_lb.trans h0_le) (by positivity)
  · have hgeom_sum : Summable fun k : ℕ ↦ 16 * δ * (1 / 2 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htsum_ub : ∑' k : ℕ, (φ ((k : ℝ) + 1 / 2 - δ) - φ ((k : ℝ) + 1 / 2 + δ)) ≤ 32 * δ := by
      refine (hpair_sum.tsum_le_tsum hk_ub hgeom_sum).trans ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      linarith
    have hjordan : 4 * δ ≤ Real.sin (2 * Real.pi * δ) := by
      have h := Real.le_sin_mul (x := 4 * δ) (by linarith) (by linarith)
      simpa [show Real.pi / 2 * (4 * δ) = 2 * Real.pi * δ by ring] using h
    calc 2 * Real.pi * α * ∑' k : ℕ, (φ ((k : ℝ) + 1 / 2 - δ) - φ ((k : ℝ) + 1 / 2 + δ))
        ≤ 2 * Real.pi * α * (32 * δ) :=
          mul_le_mul_of_nonneg_left htsum_ub (by positivity)
      _ = 16 * Real.pi * α * (4 * δ) := by ring
      _ ≤ 16 * Real.pi * α * Real.sin (2 * Real.pi * δ) := by gcongr

private noncomputable def shiftedLowerConst (α : ℝ) : ℝ :=
  if α ≤ 4 then (2 / 5) * (4 * Real.pi * (Real.sqrt α)⁻¹ * Real.exp (-Real.pi / α))
  else (1 / 2) * α * Real.exp (-Real.pi * α / 4)

private noncomputable def shiftedUpperConst (α : ℝ) : ℝ :=
  if α ≤ 4 then (8 / 5) * (4 * Real.pi * (Real.sqrt α)⁻¹ * Real.exp (-Real.pi / α))
  else 16 * Real.pi * α

private lemma shiftedLowerConst_pos {α : ℝ} (hα : 0 < α) : 0 < shiftedLowerConst α := by
  dsimp [shiftedLowerConst]
  split_ifs <;> positivity

private lemma shiftedUpperConst_pos {α : ℝ} (hα : 0 < α) : 0 < shiftedUpperConst α := by
  dsimp [shiftedUpperConst]
  split_ifs <;> positivity

private lemma shiftedThetaNegDeriv_sin_bounds_Ioo {α u : ℝ} (hα : 0 < α)
    (hu0 : 0 < u) (hu12 : u < 1 / 2) :
    shiftedLowerConst α * Real.sin (2 * Real.pi * u) ≤ shiftedThetaNegDeriv α u ∧
      shiftedThetaNegDeriv α u ≤ shiftedUpperConst α * Real.sin (2 * Real.pi * u) := by
  dsimp [shiftedLowerConst, shiftedUpperConst]
  split_ifs with hle
  · exact shiftedThetaNegDeriv_bounds_le_four hα hle hu0 hu12
  · have hge : 4 ≤ α := le_of_not_ge hle
    have hsin_pos : 0 < Real.sin (2 * Real.pi * u) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos hu0) (by nlinarith [Real.pi_pos])
    rcases le_or_gt u (1 / 4) with h14 | h14
    · obtain ⟨hl, hr⟩ := shiftedThetaNegDeriv_bounds_ge_four_left hge hu0 h14
      have hpos : 0 < Real.pi * α * Real.sin (2 * Real.pi * u) :=
        mul_pos (mul_pos Real.pi_pos hα) hsin_pos
      exact ⟨hl, hr.trans (by linarith)⟩
    · exact shiftedThetaNegDeriv_bounds_ge_four_right hge h14.le hu12

private lemma abs_shiftedThetaNegDeriv_le {α : ℝ} (hα : 0 < α) (u : ℝ) :
    |shiftedThetaNegDeriv α u| ≤ shiftedUpperConst α * |Real.sin (2 * Real.pi * u)| := by
  let k : ℤ := ⌊u⌋
  set f : ℝ := u - k
  have hf0 : 0 ≤ f := Int.fract_nonneg u
  have hf1 : f < 1 := Int.fract_lt_one u
  have hper_g : shiftedThetaNegDeriv α u = shiftedThetaNegDeriv α f := by
    have hshift : ∀ m : ℤ, shiftedThetaNegDeriv α (f + m) = shiftedThetaNegDeriv α f := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [Int.cast_add, Int.cast_one, ← add_assoc, shiftedThetaNegDeriv_add_one hα, ih]
      | pred n ih =>
        have h2 := shiftedThetaNegDeriv_add_one hα (f + (-(n : ℤ) - 1 : ℤ))
        have h3 : f + (-(n : ℤ) - 1 : ℤ) + 1 = f + (-(n : ℤ) : ℤ) := by push_cast; ring
        rw [h3, ih] at h2
        exact h2.symm
    have heq : u = f + k := by dsimp [f]; ring
    rw [heq, hshift k]
  have hper_sin : |Real.sin (2 * Real.pi * u)| = |Real.sin (2 * Real.pi * f)| := by
    have heq : 2 * Real.pi * u = 2 * Real.pi * f + k * (2 * Real.pi) := by dsimp [f]; ring
    rw [heq, Real.sin_add_int_mul_two_pi]
  rw [hper_g, hper_sin]
  rcases eq_or_lt_of_le hf0 with hf_zero | hf_pos
  · rw [← hf_zero, shiftedThetaNegDeriv_zero hα, mul_zero, Real.sin_zero, abs_zero, mul_zero]
  · rcases lt_trichotomy f (1 / 2) with hlt | heq | hgt
    · have hsin_pos : 0 < Real.sin (2 * Real.pi * f) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos hf_pos) (by nlinarith [Real.pi_pos])
      obtain ⟨hl, hr⟩ := shiftedThetaNegDeriv_sin_bounds_Ioo hα hf_pos hlt
      have hpos : 0 ≤ shiftedThetaNegDeriv α f :=
        le_trans (mul_nonneg (shiftedLowerConst_pos hα).le hsin_pos.le) hl
      rwa [abs_of_nonneg hpos, abs_of_pos hsin_pos]
    · rw [heq, shiftedThetaNegDeriv_half hα, abs_zero,
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi, abs_zero, mul_zero]
    · set w : ℝ := 1 - f
      have hw0 : 0 < w := by dsimp [w]; linarith
      have hw12 : w < 1 / 2 := by dsimp [w]; linarith
      have hfw : shiftedThetaNegDeriv α f = -shiftedThetaNegDeriv α w := by
        have h1 := shiftedThetaNegDeriv_add_one hα (-w)
        have h2 : -w + 1 = f := by dsimp [w]; ring
        rw [h2, shiftedThetaNegDeriv_neg hα] at h1
        exact h1
      have hsin_pos : 0 < Real.sin (2 * Real.pi * w) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos hw0) (by nlinarith [Real.pi_pos])
      have hsin_fw : |Real.sin (2 * Real.pi * f)| = Real.sin (2 * Real.pi * w) := by
        have h1 : 2 * Real.pi * f = 2 * Real.pi - 2 * Real.pi * w := by dsimp [w]; ring
        rw [h1, Real.sin_two_pi_sub, abs_neg, abs_of_pos hsin_pos]
      obtain ⟨hl, hr⟩ := shiftedThetaNegDeriv_sin_bounds_Ioo hα hw0 hw12
      have hpos : 0 ≤ shiftedThetaNegDeriv α w :=
        le_trans (mul_nonneg (shiftedLowerConst_pos hα).le hsin_pos.le) hl
      rw [hfw, abs_neg, abs_of_nonneg hpos, hsin_fw]
      exact hr

private lemma planarTheta_outer_tail_ratio_lt {y s : ℝ}
    (hy : Real.sqrt 3 / 2 ≤ y) (hs1 : 1 ≤ s) :
    shiftedUpperConst (s / y) *
        (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(Real.pi * (s * y)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) <
      shiftedLowerConst (s / y) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  set α : ℝ := s / y
  have hα : 0 < α := div_pos hs_pos hy_pos
  have hs3 : (3 / 2 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsy : Real.sqrt 3 / 2 ≤ s * y := by nlinarith
  have hc_fourier : 3 / 4 ≤ Real.pi * (s * y) := by nlinarith [Real.pi_gt_three]
  obtain ⟨htail_sum, _⟩ := fourier_tail_le_three_fifths hc_fourier
  by_cases hα4 : α ≤ 4
  · have hM_eq : shiftedUpperConst α = 4 * shiftedLowerConst α := by
      simp only [shiftedUpperConst, shiftedLowerConst, hα4, ↓reduceIte]; ring
    have hsmall : ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) ^ 2 *
        Real.exp (-(Real.pi * (s * y)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1)) < 1 / 4 := by
      have hpsy : 9 / 4 < Real.pi * (s * y) := by nlinarith [Real.pi_gt_three]
      rw [htail_sum.tsum_eq_zero_add]
      have hj0 : ((0 + 2 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(Real.pi * (s * y)) * (((0 + 2 : ℕ) : ℝ) ^ 2 - 1)) < 1 / 8 := by
        have hexp6 : Real.exp (-(Real.pi * (s * y)) * 3) < (1 / 16 : ℝ) ^ 2 := by
          calc Real.exp (-(Real.pi * (s * y)) * 3)
              < Real.exp (-6 : ℝ) := Real.exp_lt_exp.mpr (by linarith)
            _ = (Real.exp (-3 : ℝ)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_le 2
        norm_num at hexp6 ⊢
        linarith
      have hj_rest : ∑' j : ℕ, ((j + 1 + 2 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(Real.pi * (s * y)) * (((j + 1 + 2 : ℕ) : ℝ) ^ 2 - 1)) ≤ 9 / 224 := by
        let dom : ℕ → ℝ := fun j ↦ 9 * (1 / 16 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ j
        have hdom : Summable dom :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have hsub := (summable_nat_add_iff 1).mpr htail_sum
        refine (hsub.tsum_le_tsum (fun j ↦ ?_) hdom).trans ?_
        · dsimp [dom]
          have hj3 : j + 1 + 2 = j + 3 := by omega
          rw [hj3]
          have hsq_lb : 4 * ((j + 2 : ℕ) : ℝ) ≤ ((j + 3 : ℕ) : ℝ) ^ 2 - 1 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
          have hexp_le : Real.exp (-(Real.pi * (s * y)) * (((j + 3 : ℕ) : ℝ) ^ 2 - 1)) ≤
              (1 / 16 : ℝ) ^ (j + 2) := by
            calc Real.exp (-(Real.pi * (s * y)) * (((j + 3 : ℕ) : ℝ) ^ 2 - 1))
                ≤ Real.exp (-((j + 2 : ℕ) * (3 : ℝ))) := Real.exp_le_exp.mpr (by
                    have h1 : (3 / 4 : ℝ) * (4 * ((j + 2 : ℕ) : ℝ)) ≤
                        Real.pi * (s * y) * (((j + 3 : ℕ) : ℝ) ^ 2 - 1) :=
                      mul_le_mul hc_fourier hsq_lb (by positivity) (by linarith)
                    linarith)
              _ = (Real.exp (-3 : ℝ)) ^ (j + 2) := by
                    rw [← Real.exp_nat_mul]; congr 1; ring
              _ ≤ (1 / 16 : ℝ) ^ (j + 2) :=
                    pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_le (j + 2)
          calc ((j + 3 : ℕ) : ℝ) ^ 2 *
                Real.exp (-(Real.pi * (s * y)) * (((j + 3 : ℕ) : ℝ) ^ 2 - 1))
              ≤ (9 * (2 : ℝ) ^ j) * (1 / 16 : ℝ) ^ (j + 2) :=
                mul_le_mul (nat_add_three_sq_le j) hexp_le (Real.exp_pos _).le (by positivity)
            _ = 9 * (1 / 16 : ℝ) ^ 2 * ((2 : ℝ) ^ j * (1 / 16 : ℝ) ^ j) := by
                rw [pow_add]; ring
            _ = 9 * (1 / 16 : ℝ) ^ 2 * (1 / 8 : ℝ) ^ j := by rw [← mul_pow]; norm_num
        · dsimp [dom]
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
      linarith
    rw [hM_eq]
    nlinarith [shiftedLowerConst_pos hα]
  · have hα_gt : 4 < α := lt_of_not_ge hα4
    have hM_eq : shiftedUpperConst α = 16 * Real.pi * α := by
      simp only [shiftedUpperConst, hα4, ↓reduceIte]
    have hm_eq : shiftedLowerConst α = (1 / 2) * α * Real.exp (-Real.pi * α / 4) := by
      simp only [shiftedLowerConst, hα4, ↓reduceIte]
    rw [hM_eq, hm_eq]
    have hy2_ge : 3 / 4 ≤ y ^ 2 := by
      have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
      rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
      linarith
    have hsy_eq : s * y = α * y ^ 2 := by dsimp [α]; field_simp [hy_pos.ne']
    have hpa_y2 : (3 / 4 : ℝ) * (Real.pi * α) ≤ Real.pi * (α * y ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hy2_ge (by positivity : 0 ≤ Real.pi * α)
      linarith
    obtain ⟨hf2_sum, hf2_le⟩ := fourier_tail_le_three_fifths (c := Real.pi * (s * y) / 3) (by
      rw [hsy_eq]; nlinarith [Real.pi_gt_three])
    have hfactor_le : ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) ^ 2 *
        Real.exp (-(Real.pi * (s * y)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1)) ≤
        Real.exp (-2 * Real.pi * (s * y)) * (3 / 5) := by
      have hdom := hf2_sum.mul_left (Real.exp (-2 * Real.pi * (s * y)))
      refine (htail_sum.tsum_le_tsum (fun j ↦ ?_) hdom).trans ?_
      · have hj2_ge : (3 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ 2 - 1 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
        calc ((j + 2 : ℕ) : ℝ) ^ 2 *
              Real.exp (-(Real.pi * (s * y)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))
            = ((j + 2 : ℕ) : ℝ) ^ 2 *
                Real.exp (-(Real.pi * (s * y)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1)) := rfl
          _ ≤ ((j + 2 : ℕ) : ℝ) ^ 2 *
                Real.exp ((-2 * Real.pi * (s * y)) +
                  (-(Real.pi * (s * y) / 3) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have hps_pos : 0 < Real.pi * (s * y) := by positivity
              nlinarith
          _ = Real.exp (-2 * Real.pi * (s * y)) *
                (((j + 2 : ℕ) : ℝ) ^ 2 *
                  Real.exp (-(Real.pi * (s * y) / 3) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) := by
              rw [Real.exp_add]; ring
      · rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left hf2_le (Real.exp_pos _).le
    have hexp_crush : Real.exp (-2 * Real.pi * (s * y)) <
        (1 / 64 : ℝ) * Real.pi⁻¹ * Real.exp (-Real.pi * α / 4) := by
      have hdiff : Real.pi * α / 4 + 12 < 2 * Real.pi * (s * y) := by
        rw [hsy_eq]
        nlinarith [Real.pi_gt_three]
      have he12 : 64 * Real.pi < Real.exp 12 := by
        have he3 : (16 : ℝ) ≤ Real.exp 3 := by
          have h := exp_neg_three_le
          rw [Real.exp_neg, one_div] at h
          exact (inv_le_inv₀ (Real.exp_pos 3) (by norm_num)).mp h
        have he12_lb : (16 : ℝ) ^ 4 ≤ Real.exp 12 := by
          calc (16 : ℝ) ^ 4 ≤ (Real.exp 3) ^ 4 := pow_le_pow_left₀ (by norm_num) he3 4
            _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.pi_lt_four]
      have h1 : Real.exp (-12 : ℝ) < (64 * Real.pi)⁻¹ := by
        rw [Real.exp_neg]; exact inv_strictAnti₀ (by positivity) he12
      calc Real.exp (-2 * Real.pi * (s * y))
          < Real.exp (-12 - Real.pi * α / 4) := Real.exp_lt_exp.mpr (by linarith)
        _ = Real.exp (-12 : ℝ) * Real.exp (-Real.pi * α / 4) := by
              rw [← Real.exp_add]; congr 1; ring
        _ < (64 * Real.pi)⁻¹ * Real.exp (-Real.pi * α / 4) :=
              mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
        _ = (1 / 64 : ℝ) * Real.pi⁻¹ * Real.exp (-Real.pi * α / 4) := by
              rw [mul_inv_rev]; ring
    calc 16 * Real.pi * α *
          (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) ^ 2 *
            Real.exp (-(Real.pi * (s * y)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1)))
        ≤ 16 * Real.pi * α * (Real.exp (-2 * Real.pi * (s * y)) * (3 / 5)) :=
          mul_le_mul_of_nonneg_left hfactor_le (by positivity)
      _ < 16 * Real.pi * α *
            (((1 / 64 : ℝ) * Real.pi⁻¹ * Real.exp (-Real.pi * α / 4)) * (3 / 5)) :=
          mul_lt_mul_of_pos_left
            (mul_lt_mul_of_pos_right hexp_crush (by norm_num)) (by positivity)
      _ = (3 / 20 : ℝ) * α * Real.exp (-Real.pi * α / 4) := by
          field_simp [Real.pi_ne_zero]; ring
      _ < (1 / 2) * α * Real.exp (-Real.pi * α / 4) := by
          have : 0 < α * Real.exp (-Real.pi * α / 4) := by positivity
          linarith

private lemma strictAntiOn_latticeTheta_planarParamLattice_fst_of_one_le {y s : ℝ}
    (hy : Real.sqrt 3 / 2 ≤ y) (hs1 : 1 ≤ s) :
    StrictAntiOn (fun x ↦ latticeTheta (planarParamLattice x y) s) (Set.Icc 0 (1 / 2)) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  set α : ℝ := s / y
  have hα : 0 < α := div_pos hs_pos hy_pos
  have hc_fourier : 3 / 4 ≤ Real.pi * (s * y) := by
    have hs3 : (3 / 2 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsy : Real.sqrt 3 / 2 ≤ s * y := by nlinarith
    nlinarith [Real.pi_gt_three]
  obtain ⟨htail_sum, _⟩ := fourier_tail_le_three_fifths hc_fourier
  let term : ℕ → ℝ → ℝ := fun n x ↦
    Real.exp (-Real.pi * s * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
      shiftedPlanarTheta α (((n + 1 : ℕ) : ℝ) * x)
  let term' : ℕ → ℝ → ℝ := fun n x ↦
    -(((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * s * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
      shiftedThetaNegDeriv α (((n + 1 : ℕ) : ℝ) * x))
  let B : ℕ → ℝ := fun n ↦ shiftedUpperConst α *
    (((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 / (s * y)⁻¹))
  have hB_sum : Summable B :=
    (summable_fourier_deriv_nat (inv_pos.mpr (mul_pos hs_pos hy_pos))).mul_left
      (shiftedUpperConst α)
  have hterm_deriv (n : ℕ) (x : ℝ) : HasDerivAt (term n) (term' n x) x := by
    have h1 : HasDerivAt (fun z : ℝ ↦ ((n + 1 : ℕ) : ℝ) * z) (((n + 1 : ℕ) : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (((n + 1 : ℕ) : ℝ))
    have h2 := (hasDerivAt_shiftedPlanarTheta hα (((n + 1 : ℕ) : ℝ) * x)).comp x h1
    exact (h2.const_mul (Real.exp (-Real.pi * s * y * ((n + 1 : ℕ) : ℝ) ^ 2))).congr_deriv (by
      dsimp [term']; ring)
  have hterm_bd (n : ℕ) (x : ℝ) : ‖term' n x‖ ≤ B n := by
    rw [Real.norm_eq_abs]
    dsimp [term', B]
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (Real.exp_pos _), div_inv_eq_mul]
    have hg_bd := (abs_shiftedThetaNegDeriv_le hα (((n + 1 : ℕ) : ℝ) * x)).trans
      (mul_le_of_le_one_right (shiftedUpperConst_pos hα).le (Real.abs_sin_le_one _))
    calc ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * s * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
          |shiftedThetaNegDeriv α (((n + 1 : ℕ) : ℝ) * x)|
        ≤ ((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * s * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
            shiftedUpperConst α := by gcongr
      _ = shiftedUpperConst α *
            (((n + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (s * y))) := by
          rw [show -Real.pi * s * y * ((n + 1 : ℕ) : ℝ) ^ 2 =
            -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (s * y) by ring]
          ring
  have hterm0 : Summable fun n : ℕ ↦ term n 0 := by
    have hswap : Summable fun p : ℤ × ℤ ↦
        Real.exp (-Real.pi * s * (((p.2 : ℝ) + (p.1 : ℝ) * 0) ^ 2 / y + (p.1 : ℝ) ^ 2 * y)) :=
      (Equiv.prodComm ℤ ℤ).summable_iff.mpr (summable_planarTheta_prod 0 hy_pos hs_pos)
    have hrow0 (k : ℤ) :
        (∑' m : ℤ, Real.exp (-Real.pi * s * (((m : ℝ) + (k : ℝ) * 0) ^ 2 / y +
            (k : ℝ) ^ 2 * y))) =
          Real.exp (-Real.pi * s * y * (k : ℝ) ^ 2) * shiftedPlanarTheta α 0 := by
      rw [shiftedPlanarTheta_def, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      dsimp [α]; rw [← Real.exp_add]; congr 1; field_simp [hy_pos.ne']; ring
    have hZ : Summable fun k : ℤ ↦
        Real.exp (-Real.pi * s * y * (k : ℝ) ^ 2) * shiftedPlanarTheta α 0 :=
      (hswap.prod).congr hrow0
    exact (hZ.comp_injective fun a b h ↦ Nat.succ.inj (Int.ofNat_inj.mp h)).congr fun n ↦ by
      simp [term]
  have hall_deriv (x : ℝ) : HasDerivAt
      (fun z ↦ latticeTheta (planarParamLattice z y) s)
      (2 * ∑' n : ℕ, term' n x) x := by
    have hd := ((hasDerivAt_tsum hB_sum hterm_deriv hterm_bd hterm0 x).const_mul 2).const_add
      (shiftedPlanarTheta α 0)
    simpa only [funext fun z ↦ planarTheta_eq_shiftedPlanarTheta_sum z hy_pos hs_pos, term] using hd
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2))
    (fun x _ ↦ (hall_deriv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hall_deriv x).deriv]
  have hsum_t' : Summable fun n : ℕ ↦ term' n x :=
    Summable.of_norm_bounded hB_sum fun n ↦ hterm_bd n x
  rw [hsum_t'.tsum_eq_zero_add]
  have hsin_pos : 0 < Real.sin (2 * Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos hx.1)
      (by nlinarith [hx.2, Real.pi_pos])
  have ht0_ub : term' 0 x ≤
      -Real.exp (-Real.pi * s * y) * (shiftedLowerConst α * Real.sin (2 * Real.pi * x)) := by
    dsimp [term']
    simp only [Nat.cast_one, one_pow, mul_one, one_mul]
    have hlb := (shiftedThetaNegDeriv_sin_bounds_Ioo hα hx.1 hx.2).1
    have hm := mul_le_mul_of_nonneg_left hlb (Real.exp_pos (-Real.pi * s * y)).le
    linarith
  have hrem_abs : |∑' j : ℕ, term' (j + 1) x| ≤
      Real.exp (-Real.pi * s * y) * shiftedUpperConst α * Real.sin (2 * Real.pi * x) *
        ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(Real.pi * (s * y)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
    have hdom_sum := htail_sum.mul_left
      (Real.exp (-Real.pi * s * y) * shiftedUpperConst α * Real.sin (2 * Real.pi * x))
    have hnorm_sum : Summable fun j : ℕ ↦ ‖term' (j + 1) x‖ :=
      ((summable_nat_add_iff 1).mpr hsum_t').norm
    have hj_bd (j : ℕ) : ‖term' (j + 1) x‖ ≤
        Real.exp (-Real.pi * s * y) * shiftedUpperConst α * Real.sin (2 * Real.pi * x) *
          (((j + 2 : ℕ) : ℝ) ^ 2 *
            Real.exp (-(Real.pi * (s * y)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) := by
      rw [Real.norm_eq_abs]
      dsimp [term']
      have hj2 : j + 1 + 1 = j + 2 := by omega
      rw [hj2, abs_neg, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (Real.exp_pos _)]
      have hg_bd := abs_shiftedThetaNegDeriv_le hα (((j + 2 : ℕ) : ℝ) * x)
      have hsin_k : |Real.sin (2 * Real.pi * (((j + 2 : ℕ) : ℝ) * x))| ≤
          ((j + 2 : ℕ) : ℝ) * Real.sin (2 * Real.pi * x) := by
        rw [show 2 * Real.pi * (((j + 2 : ℕ) : ℝ) * x) =
          ((j + 2 : ℕ) : ℝ) * (2 * Real.pi * x) by ring]
        simpa [abs_of_pos hsin_pos] using abs_sin_nat_mul_le (j + 2) (2 * Real.pi * x)
      have hexp_split : Real.exp (-Real.pi * s * y * ((j + 2 : ℕ) : ℝ) ^ 2) =
          Real.exp (-Real.pi * s * y) *
            Real.exp (-(Real.pi * (s * y)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      calc ((j + 2 : ℕ) : ℝ) *
            (Real.exp (-Real.pi * s * y) *
              Real.exp (-(Real.pi * (s * y)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) *
            |shiftedThetaNegDeriv α (((j + 2 : ℕ) : ℝ) * x)|
          ≤ ((j + 2 : ℕ) : ℝ) *
              (Real.exp (-Real.pi * s * y) *
                Real.exp (-(Real.pi * (s * y)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) *
              (shiftedUpperConst α * (((j + 2 : ℕ) : ℝ) * Real.sin (2 * Real.pi * x))) := by
            gcongr; exact hg_bd.trans (mul_le_mul_of_nonneg_left hsin_k
              (shiftedUpperConst_pos hα).le)
        _ = Real.exp (-Real.pi * s * y) * shiftedUpperConst α * Real.sin (2 * Real.pi * x) *
              (((j + 2 : ℕ) : ℝ) ^ 2 *
                Real.exp (-(Real.pi * (s * y)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) := by ring
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
    refine (hnorm_sum.tsum_le_tsum hj_bd hdom_sum).trans ?_
    rw [tsum_mul_left]
  have hrem_ub := (le_abs_self _).trans hrem_abs
  have hstrict_ratio := planarTheta_outer_tail_ratio_lt hy hs1
  have hprod_lt : Real.exp (-Real.pi * s * y) * shiftedUpperConst α * Real.sin (2 * Real.pi * x) *
      (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) ^ 2 *
        Real.exp (-(Real.pi * (s * y)) * (((j + 2 : ℕ) : ℝ) ^ 2 - 1))) <
      Real.exp (-Real.pi * s * y) * (shiftedLowerConst α * Real.sin (2 * Real.pi * x)) := by
    have hpos : 0 < Real.exp (-Real.pi * s * y) * Real.sin (2 * Real.pi * x) :=
      mul_pos (Real.exp_pos _) hsin_pos
    have hmul := mul_lt_mul_of_pos_left hstrict_ratio hpos
    dsimp [α]
    linarith
  linarith

/-- **Horizontal strict monotonicity of `latticeTheta` on `[0, 1 / 2]`**: for every
`Real.sqrt 3 / 2 ≤ y` and `0 < t`, `x ↦ latticeTheta (planarParamLattice x y) t` is strictly
antitone on `Set.Icc 0 (1 / 2)`. -/
theorem strictAntiOn_latticeTheta_planarParamLattice_fst {y t : ℝ}
    (hy : Real.sqrt 3 / 2 ≤ y) (ht : 0 < t) :
    StrictAntiOn (fun x ↦ latticeTheta (planarParamLattice x y) t) (Set.Icc 0 (1 / 2)) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  rcases le_or_gt 1 t with ht1 | ht1
  · exact strictAntiOn_latticeTheta_planarParamLattice_fst_of_one_le hy ht1
  · have htinv1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1.le
    have hanti_inv := strictAntiOn_latticeTheta_planarParamLattice_fst_of_one_le hy htinv1
    intro x₁ hx₁ x₂ hx₂ hlt
    dsimp only
    rw [latticeTheta_planar_inv (isUnitCovolume_planarParamLattice x₂ hy_pos) ht,
      latticeTheta_planar_inv (isUnitCovolume_planarParamLattice x₁ hy_pos) ht]
    exact mul_lt_mul_of_pos_left (hanti_inv hx₁ hx₂ hlt) (inv_pos.mpr ht)

end HorizontalMonotonicity

end ZLattice

end
