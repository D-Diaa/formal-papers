/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DiskEnergy
public import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeApprox
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polar Dyadic Boxes and Garnett's Halving Lemma

This module defines the polar dyadic boxes `Complex.polarBox` on the unit disk and proves Garnett's
polar halving lemma (`Complex.polar_halving_lemma`) using an explicit Blaschke-product barrier and
the holomorphic maximum modulus principle.

## Main results

* `Complex.polar_halving_lemma`: if `∃ z₀ ∈ polarBox I₀.1 I₀.2, ε ≤ ‖B z₀‖`
  (`0 < ε ≤ 1 / 2`) and `G` is a finite pairwise non-nested family of strict descendants of `I₀`
  with `‖B‖ ≤ ε ^ 200000`, then `∑ J ∈ G, polarLen J.1 ≤ (1 / 2) * polarLen I₀.1`.
-/

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal Real

namespace Complex

section PolarBoxes

/-- Dyadic interval length `2⁻¹ ^ k`. -/
@[expose] public def polarLen (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k

public theorem polarLen_pos (k : ℕ) : 0 < polarLen k := by
  unfold polarLen; positivity

public theorem polarLen_succ (k : ℕ) : polarLen (k + 1) = polarLen k / 2 := by
  unfold polarLen; rw [pow_succ]; ring

public theorem polarLen_eq_pow_mul {a b : ℕ} (h : a ≤ b) :
    polarLen a = (2 : ℝ) ^ (b - a) * polarLen b := by
  unfold polarLen
  have h1 : (2 : ℝ) ^ (b - a) * (2 : ℝ)⁻¹ ^ (b - a) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have h2 : (2 : ℝ)⁻¹ ^ b = (2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  rw [h2, mul_left_comm, h1, mul_one]

/-- Closed polar top-half dyadic box `Q_{k, j}` in the unit disk. -/
@[expose] public def polarBox (k j : ℕ) : Set ℂ :=
  {z : ℂ | ∃ r t : ℝ,
    1 - polarLen k ≤ r ∧ r ≤ 1 - polarLen (k + 1) ∧
    (j : ℝ) * polarLen k ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) * polarLen k ∧
    z = (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)}

/-- Center of `polarBox k j`. -/
@[expose] public def polarBoxCenter (k j : ℕ) : ℂ :=
  ((1 - (3 / 4 : ℝ) * polarLen k : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * ((((j : ℝ) + 1 / 2) * polarLen k : ℝ) : ℂ) * Complex.I)

public lemma polarLen_def (k : ℕ) : polarLen k = (2 : ℝ)⁻¹ ^ k := rfl

public lemma polarBoxCenter_def (k j : ℕ) :
    polarBoxCenter k j =
      ((1 - (3 / 4 : ℝ) * polarLen k : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * ((((j : ℝ) + 1 / 2) * polarLen k : ℝ) : ℂ) * Complex.I) := rfl

@[simp] public lemma polarLen_zero : polarLen 0 = 1 := by simp [polarLen]

/-- Dyadic descendant relation: `IsDesc b a` means `I_b ⊆ I_a`. -/
@[expose] public def IsDesc (b a : ℕ × ℕ) : Prop :=
  a.1 ≤ b.1 ∧ a.2 * 2 ^ (b.1 - a.1) ≤ b.2 ∧ b.2 < (a.2 + 1) * 2 ^ (b.1 - a.1)

/-- Strict dyadic descendant relation (`a.1 < b.1` and `I_b ⊆ I_a`). -/
@[expose] public def IsStrictDesc (b a : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∧ a.2 * 2 ^ (b.1 - a.1) ≤ b.2 ∧ b.2 < (a.2 + 1) * 2 ^ (b.1 - a.1)

public instance : DecidableRel IsDesc := fun b a ↦
  inferInstanceAs (Decidable
    (a.1 ≤ b.1 ∧ a.2 * 2 ^ (b.1 - a.1) ≤ b.2 ∧ b.2 < (a.2 + 1) * 2 ^ (b.1 - a.1)))

public instance : DecidableRel IsStrictDesc := fun b a ↦
  inferInstanceAs (Decidable
    (a.1 < b.1 ∧ a.2 * 2 ^ (b.1 - a.1) ≤ b.2 ∧ b.2 < (a.2 + 1) * 2 ^ (b.1 - a.1)))

public theorem isDesc_refl (a : ℕ × ℕ) : IsDesc a a := by
  refine ⟨le_rfl, ?_, ?_⟩ <;> simp

public theorem isDesc_of_isStrictDesc {b a : ℕ × ℕ} (h : IsStrictDesc b a) : IsDesc b a :=
  ⟨h.1.le, h.2.1, h.2.2⟩

public theorem isDesc_trans {c b a : ℕ × ℕ} (hcb : IsDesc c b) (hba : IsDesc b a) :
    IsDesc c a := by
  have h1 := hba.1
  have h2 := hcb.1
  have hpow : 2 ^ (c.1 - a.1) = 2 ^ (b.1 - a.1) * 2 ^ (c.1 - b.1) := by
    rw [← pow_add]; congr 1; omega
  refine ⟨h1.trans h2, ?_, ?_⟩
  · rw [hpow, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ hba.2.1).trans hcb.2.1
  · rw [hpow, ← mul_assoc]
    have hlt : b.2 + 1 ≤ (a.2 + 1) * 2 ^ (b.1 - a.1) := hba.2.2
    exact hcb.2.2.trans_le (Nat.mul_le_mul_right _ hlt)

public theorem isDesc_parent {k j : ℕ} (hk : 1 ≤ k) : IsDesc (k, j) (k - 1, j / 2) := by
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : k - (k - 1) = 1 := by omega
    rw [h1, pow_one]
    exact Nat.div_mul_le_self j 2
  · have h1 : k - (k - 1) = 1 := by omega
    rw [h1, pow_one]
    omega

public theorem isDesc_interval_subset {b a : ℕ × ℕ} (h : IsDesc b a) :
    (a.2 : ℝ) * polarLen a.1 ≤ (b.2 : ℝ) * polarLen b.1 ∧
      ((b.2 + 1 : ℕ) : ℝ) * polarLen b.1 ≤ ((a.2 + 1 : ℕ) : ℝ) * polarLen a.1 := by
  rw [polarLen_eq_pow_mul h.1]
  have hpos : 0 < polarLen b.1 := polarLen_pos b.1
  constructor
  · have hle : (a.2 : ℝ) * (2 : ℝ) ^ (b.1 - a.1) ≤ (b.2 : ℝ) := by
      exact_mod_cast h.2.1
    nlinarith
  · have hle : ((b.2 + 1 : ℕ) : ℝ) ≤ ((a.2 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (b.1 - a.1) := by
      exact_mod_cast h.2.2
    nlinarith

public theorem polarLen_le_one_eighth {k : ℕ} (hk : 3 ≤ k) : polarLen k ≤ 1 / 8 := by
  unfold polarLen
  have h1 : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith [show ((2 : ℝ)⁻¹ ^ 3 : ℝ) = 1 / 8 by norm_num]

public theorem norm_polarBox_eq {r t : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    show (2 : ℂ) * Real.pi * t * Complex.I = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

public theorem polarBox_subset_ball {k j : ℕ} (hk : 3 ≤ k) :
    polarBox k j ⊆ ball (0 : ℂ) 1 := by
  rintro z ⟨r, t, hr1, hr2, -, -, rfl⟩
  have hlen := polarLen_le_one_eighth hk
  have hr0 : 0 ≤ r := by linarith
  rw [mem_ball_zero_iff, norm_polarBox_eq hr0]
  linarith [polarLen_pos (k + 1)]

public theorem polarBox_norm_bounds {k j : ℕ} (hk : 3 ≤ k) {z : ℂ} (hz : z ∈ polarBox k j) :
    1 - polarLen k ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - polarLen (k + 1) := by
  rcases hz with ⟨r, t, hr1, hr2, -, -, rfl⟩
  have hr0 : 0 ≤ r := by linarith [polarLen_le_one_eighth hk]
  rw [norm_polarBox_eq hr0]
  exact ⟨hr1, hr2⟩

public theorem isCompact_polarBox (k j : ℕ) : IsCompact (polarBox k j) := by
  let S : Set (ℝ × ℝ) :=
    Icc (1 - polarLen k) (1 - polarLen (k + 1)) ×ˢ
      Icc ((j : ℝ) * polarLen k) (((j + 1 : ℕ) : ℝ) * polarLen k)
  let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp (2 * Real.pi * p.2 * Complex.I)
  have hcomp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcont : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
          continuous_const)))
  have heq : polarBox k j = φ '' S := by
    ext z
    simp only [polarBox, mem_ofPred_eq, mem_image, Prod.exists, S, mem_prod, mem_Icc, φ]
    constructor
    · rintro ⟨r, t, h1, h2, h3, h4, rfl⟩
      exact ⟨r, t, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
    · rintro ⟨r, t, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
      exact ⟨r, t, h1, h2, h3, h4, rfl⟩
  rw [heq]
  exact hcomp.image hcont

public theorem polarBoxCenter_norm {k j : ℕ} (hk : 3 ≤ k) :
    ‖polarBoxCenter k j‖ = 1 - (3 / 4 : ℝ) * polarLen k := by
  unfold polarBoxCenter
  have hlen := polarLen_le_one_eighth hk
  exact norm_polarBox_eq (by linarith)

public theorem polarBoxCenter_mem_ball {k j : ℕ} (hk : 3 ≤ k) :
    polarBoxCenter k j ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, polarBoxCenter_norm hk]
  linarith [polarLen_pos k]

/-- Small open ball around `polarBoxCenter k j` stays strictly inside `polarBox k j`. -/
public theorem ball_polarBoxCenter_subset_polarBox {k j : ℕ} (hk : 3 ≤ k) :
    ball (polarBoxCenter k j) (polarLen k / 16) ⊆ polarBox k j := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  set L : ℝ := polarLen k
  have hL_pos : 0 < L := polarLen_pos k
  have hL_le : L ≤ 1 / 8 := polarLen_le_one_eighth hk
  set r₀ : ℝ := 1 - (3 / 4 : ℝ) * L
  set t₀ : ℝ := ((j : ℝ) + 1 / 2) * L
  have hr₀_ge : 7 / 8 ≤ r₀ := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := by linarith
  have hzc_norm : ‖polarBoxCenter k j‖ = r₀ := polarBoxCenter_norm hk
  have hr_diff : |‖w‖ - r₀| < L / 16 := by
    rw [← hzc_norm]
    exact (abs_norm_sub_norm_le w (polarBoxCenter k j)).trans_lt hw
  have hr_lo : 1 - L ≤ ‖w‖ := by
    have := (abs_lt.mp hr_diff).1
    dsimp [r₀] at this; linarith
  have hr_hi : ‖w‖ ≤ 1 - polarLen (k + 1) := by
    rw [polarLen_succ]
    have := (abs_lt.mp hr_diff).2
    dsimp [r₀] at this; linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  have hzc_ne : polarBoxCenter k j ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hzc_norm; linarith
  set u : ℂ := w / polarBoxCenter k j
  have hu_sub : ‖u - 1‖ < L / 14 := by
    have heq : u - 1 = (w - polarBoxCenter k j) / polarBoxCenter k j := by
      dsimp [u]; field_simp [hzc_ne]
    rw [heq, norm_div, hzc_norm]
    calc ‖w - polarBoxCenter k j‖ / r₀
        < (L / 16) / r₀ := div_lt_div_of_pos_right hw hr₀_pos
      _ ≤ (L / 16) / (7 / 8) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hr₀_ge
      _ = L / 14 := by ring
  have hu_re_pos : 0 < u.re := by
    have h1 : |u.re - 1| ≤ ‖u - 1‖ := by
      simpa using Complex.abs_re_le_norm (u - 1)
    have h2 : u.re - 1 ≥ -(L / 14) := by linarith [(abs_le.mp h1).1]
    linarith
  have hu_im_abs : |u.im| < L / 14 :=
    (by simpa using Complex.abs_im_le_norm (u - 1) : |u.im| ≤ ‖u - 1‖).trans_lt hu_sub
  have hu_norm_ge : 1 / 2 ≤ ‖u‖ := by
    have h1 : 1 - ‖u‖ ≤ ‖u - 1‖ := by
      calc 1 - ‖u‖ = ‖(1 : ℂ)‖ - ‖u‖ := by simp
        _ ≤ ‖(1 : ℂ) - u‖ := norm_sub_norm_le _ _
        _ = ‖u - 1‖ := norm_sub_rev _ _
    linarith
  have harg_le : |Complex.arg u| ≤ L / 2 := by
    have harg_lt : |Complex.arg u| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re_pos)
    have hsin_eq : |Real.sin (Complex.arg u)| = |u.im| / ‖u‖ := by
      rw [Complex.sin_arg, abs_div, abs_of_nonneg (norm_nonneg u)]
    have hjordan : 2 / Real.pi * |Complex.arg u| ≤ |Real.sin (Complex.arg u)| :=
      Real.mul_abs_le_abs_sin harg_lt.le
    have hsin_le : |Real.sin (Complex.arg u)| ≤ L / 7 := by
      rw [hsin_eq]
      calc |u.im| / ‖u‖ ≤ (L / 14) / (1 / 2) :=
            div_le_div₀ (by positivity) hu_im_abs.le (by norm_num) hu_norm_ge
        _ = L / 7 := by ring
    have hpi : Real.pi ≤ 7 / 2 := le_trans Real.pi_lt_d2.le (by norm_num)
    have h1 : |Complex.arg u| ≤ Real.pi / 2 * (L / 7) := by
      have h2 := hjordan.trans hsin_le
      calc |Complex.arg u| = (Real.pi / 2) * (2 / Real.pi * |Complex.arg u|) := by
            field_simp [Real.pi_ne_zero]
        _ ≤ (Real.pi / 2) * (L / 7) := mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  set t : ℝ := t₀ + Complex.arg u / (2 * Real.pi)
  have ht_diff : |t - t₀| ≤ L / 2 := by
    have heq : t - t₀ = Complex.arg u / (2 * Real.pi) := by ring
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    calc |Complex.arg u| / (2 * Real.pi)
        ≤ |Complex.arg u| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one h2pi
      _ = |Complex.arg u| := div_one _
      _ ≤ L / 2 := harg_le
  refine ⟨‖w‖, t, hr_lo, hr_hi, ?_, ?_, ?_⟩
  · have := (abs_le.mp ht_diff).1
    dsimp [t₀] at this; linarith
  · have := (abs_le.mp ht_diff).2
    dsimp [t₀] at this; push_cast; linarith
  · have hu_polar : (‖u‖ : ℂ) * Complex.exp (Complex.arg u * Complex.I) = u :=
      Complex.norm_mul_exp_arg_mul_I u
    have hphase : Complex.exp (2 * Real.pi * t * Complex.I) =
        Complex.exp (2 * Real.pi * t₀ * Complex.I) * Complex.exp (Complex.arg u * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [t]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      push_cast
      field_simp [hpi]
    have hu_norm : ‖u‖ = ‖w‖ / r₀ := by
      dsimp [u]; rw [norm_div, hzc_norm]
    rw [hphase]
    calc w = u * polarBoxCenter k j := by dsimp [u]; field_simp [hzc_ne]
      _ = ((‖u‖ : ℂ) * Complex.exp (Complex.arg u * Complex.I)) *
            ((r₀ : ℂ) * Complex.exp (2 * Real.pi * t₀ * Complex.I)) := by
          rw [hu_polar]; rfl
      _ = ((‖u‖ * r₀ : ℝ) : ℂ) *
            (Complex.exp (2 * Real.pi * t₀ * Complex.I) *
              Complex.exp (Complex.arg u * Complex.I)) := by
          push_cast; ring
      _ = (‖w‖ : ℂ) *
            (Complex.exp (2 * Real.pi * t₀ * Complex.I) *
              Complex.exp (Complex.arg u * Complex.I)) := by
          rw [hu_norm, div_mul_cancel₀ _ hr₀_pos.ne']

public theorem polarBoxCenter_mem_interior {k j : ℕ} (hk : 3 ≤ k) :
    polarBoxCenter k j ∈ interior (polarBox k j) :=
  interior_maximal (ball_polarBoxCenter_subset_polarBox hk) isOpen_ball
    (mem_ball_self (by have := polarLen_pos k; positivity))

public theorem norm_sub_polarBoxCenter_ge_of_not_mem_interior {k j : ℕ} (hk : 3 ≤ k)
    {z : ℂ} (hz : z ∉ interior (polarBox k j)) :
    polarLen k / 16 ≤ ‖z - polarBoxCenter k j‖ := by
  by_contra hlt
  push Not at hlt
  have hmem : z ∈ ball (polarBoxCenter k j) (polarLen k / 16) := by
    rwa [mem_ball, dist_eq_norm]
  exact hz (interior_maximal (ball_polarBoxCenter_subset_polarBox hk) isOpen_ball hmem)

/-- Every point `z ∈ ball 0 1` with `7 / 8 ≤ ‖z‖` belongs to some `polarBox k j` (`3 ≤ k`,
`j < 2 ^ k`). -/
public theorem exists_mem_polarBox_of_ge_seven_eighths {z : ℂ}
    (hz1 : ‖z‖ < 1) (hz7 : 7 / 8 ≤ ‖z‖) :
    ∃ k j : ℕ, 3 ≤ k ∧ j < 2 ^ k ∧ z ∈ polarBox k j := by
  have hpos : 0 < 1 - ‖z‖ := by linarith
  have hle : 1 - ‖z‖ ≤ 1 / 8 := by linarith
  have hex_k :
      ∃ k : ℕ, 3 ≤ k ∧ polarLen (k + 1) ≤ 1 - ‖z‖ ∧ 1 - ‖z‖ ≤ polarLen k := by
    have harch : ∃ n : ℕ, polarLen n < 1 - ‖z‖ := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2 : ℝ)⁻¹ < 1)
      exact ⟨n, hn⟩
    let n₀ := Nat.find harch
    have hn₀_spec : polarLen n₀ < 1 - ‖z‖ := Nat.find_spec harch
    have hn₀_ge : 4 ≤ n₀ := by
      by_contra hlt
      push Not at hlt
      have hle3 : n₀ ≤ 3 := by omega
      have h1 : (1 / 8 : ℝ) ≤ polarLen n₀ := by
        unfold polarLen
        calc (1 / 8 : ℝ) = (2 : ℝ)⁻¹ ^ 3 := by norm_num
          _ ≤ (2 : ℝ)⁻¹ ^ n₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hle3
      linarith
    refine ⟨n₀ - 1, by omega, ?_, ?_⟩
    · have : n₀ - 1 + 1 = n₀ := by omega
      rw [this]; exact hn₀_spec.le
    · have hnot : ¬ polarLen (n₀ - 1) < 1 - ‖z‖ := Nat.find_min harch (by omega)
      linarith
  obtain ⟨k, hk, hrad1, hrad2⟩ := hex_k
  set θ : ℝ := Complex.arg z
  set t : ℝ := if 0 ≤ θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have ht_mem : 0 ≤ t ∧ t < 1 := by
    have harg := Complex.neg_pi_lt_arg z
    have harg2 := Complex.arg_le_pi z
    dsimp [t]
    split_ifs with h0
    · constructor
      · positivity
      · rw [div_lt_one h2pi_pos]; linarith [Real.pi_pos]
    · push Not at h0
      constructor
      · exact div_nonneg (by linarith) h2pi_pos.le
      · rw [div_lt_one h2pi_pos]; linarith
  have ht0 : 0 ≤ t := ht_mem.1
  set j : ℕ := Nat.floor (t * (2 : ℝ) ^ k)
  have hj_lt : j < 2 ^ k := by
    have hlt : t * (2 : ℝ) ^ k < ((2 ^ k : ℕ) : ℝ) := by
      push_cast
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      nlinarith [ht_mem.2]
    exact (Nat.floor_lt (by positivity)).mpr hlt
  have hj_lo : (j : ℝ) * polarLen k ≤ t := by
    have h1 : (j : ℝ) ≤ t * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
    have h2 : (2 : ℝ) ^ k * polarLen k = 1 := by
      unfold polarLen; rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    have hposL := polarLen_pos k
    calc (j : ℝ) * polarLen k ≤ (t * (2 : ℝ) ^ k) * polarLen k :=
          mul_le_mul_of_nonneg_right h1 hposL.le
      _ = t * ((2 : ℝ) ^ k * polarLen k) := by ring
      _ = t := by rw [h2, mul_one]
  have hj_hi : t ≤ ((j + 1 : ℕ) : ℝ) * polarLen k := by
    have h1 : t * (2 : ℝ) ^ k < ((j + 1 : ℕ) : ℝ) := by
      simpa using Nat.lt_floor_add_one (t * (2 : ℝ) ^ k)
    have h2 : (2 : ℝ) ^ k * polarLen k = 1 := by
      unfold polarLen; rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    have hposL := polarLen_pos k
    calc t = t * ((2 : ℝ) ^ k * polarLen k) := by rw [h2, mul_one]
      _ = (t * (2 : ℝ) ^ k) * polarLen k := by ring
      _ ≤ ((j + 1 : ℕ) : ℝ) * polarLen k := mul_le_mul_of_nonneg_right h1.le hposL.le
  refine ⟨k, j, hk, hj_lt, ‖z‖, t, by linarith, by linarith, hj_lo, hj_hi, ?_⟩
  have hexp_eq : Complex.exp (2 * Real.pi * t * Complex.I) = Complex.exp (θ * Complex.I) := by
    dsimp [t]
    split_ifs with h0
    · congr 1
      have hne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
      push_cast; field_simp [hne]
    · have hne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
      have h1 :
          (2 * Real.pi : ℂ) * (((θ + 2 * Real.pi) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
            (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; field_simp [hne]
      rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp_eq, Complex.norm_mul_exp_arg_mul_I]

end PolarBoxes

section PotentialAndHalving

/-- Exact algebraic identity for `‖1 - conj w * z‖²` in polar coordinates. -/
public theorem norm_one_sub_conj_mul_sq (r s t u : ℝ) :
    ‖1 - starRingEnd ℂ ((s : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)) *
      ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I))‖ ^ 2 =
    (1 - r * s) ^ 2 + 4 * r * s * Real.sin (Real.pi * (t - u)) ^ 2 := by
  have hconj : starRingEnd ℂ ((s : ℂ) * Complex.exp (2 * Real.pi * u * Complex.I)) =
      (s : ℂ) * Complex.exp (-(2 * Real.pi * u) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat]
  rw [hconj]
  set θ : ℝ := 2 * Real.pi * (t - u)
  have hprod : (s : ℂ) * Complex.exp (-(2 * Real.pi * u) * Complex.I) *
      ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)) =
      ((r * s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    calc (s : ℂ) * Complex.exp (-(2 * Real.pi * u) * Complex.I) *
          ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I))
        = ((r * s : ℝ) : ℂ) * (Complex.exp (-(2 * Real.pi * u) * Complex.I) *
            Complex.exp (2 * Real.pi * t * Complex.I)) := by push_cast; ring
      _ = ((r * s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; dsimp [θ]; push_cast; ring
  rw [hprod, Complex.exp_mul_I]
  have hre : (1 - ((r * s : ℝ) : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).re =
      1 - r * s * Real.cos θ := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
  have him : (1 - ((r * s : ℝ) : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I)).im =
      -(r * s * Real.sin θ) := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have htrig : Real.cos θ = 1 - 2 * Real.sin (Real.pi * (t - u)) ^ 2 := by
    have h2 : θ = 2 * (Real.pi * (t - u)) := by dsimp [θ]; ring
    rw [h2, Real.cos_two_mul']
    have hcs := Real.sin_sq_add_cos_sq (Real.pi * (t - u))
    nlinarith
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    have hcs2 := Real.sin_sq_add_cos_sq θ; linarith
  have hsq : -(r * s * Real.sin θ) * -(r * s * Real.sin θ) = (r * s) ^ 2 * Real.sin θ ^ 2 := by
    ring
  rw [hsq, hsin2, htrig]
  ring

/-- Self-term lower bound on the boundary of `Q_K`: `1 / 96 ≤ ‖b_{z_K}(z)‖`. -/
private theorem norm_blaschkeFactor_self_ge {k j : ℕ} (hk : 3 ≤ k) {z : ℂ}
    (hz : z ∈ polarBox k j) (hnot : z ∉ interior (polarBox k j)) :
    (1 / 96 : ℝ) ≤ ‖blaschkeFactor (polarBoxCenter k j) z‖ := by
  set L : ℝ := polarLen k
  have hL_pos : 0 < L := polarLen_pos k
  have hL_le : L ≤ 1 / 8 := polarLen_le_one_eighth hk
  have hnum : L / 16 ≤ ‖z - polarBoxCenter k j‖ :=
    norm_sub_polarBoxCenter_ge_of_not_mem_interior hk hnot
  rcases hz with ⟨r, t, hr1, hr2, ht1, ht2, rfl⟩
  set r₀ : ℝ := 1 - (3 / 4 : ℝ) * L
  set t₀ : ℝ := ((j : ℝ) + 1 / 2) * L
  have hrr₀ : |1 - r * r₀| ≤ 2 * L := by
    have hr_le1 : r ≤ 1 := by linarith [polarLen_pos (k + 1)]
    have hr_nn : 0 ≤ r := by linarith
    have hr₀_le1 : r₀ ≤ 1 := by dsimp [r₀]; linarith
    have h1 : 0 ≤ 1 - r * r₀ := by nlinarith
    have h2 : 1 - r * r₀ ≤ 2 * L := by dsimp [r₀]; nlinarith
    rw [abs_of_nonneg h1]; exact h2
  have ht_diff : |t - t₀| ≤ L / 2 := by
    rw [abs_le]
    dsimp [t₀]
    push_cast at ht2
    constructor <;> linarith
  have hsin_le : |Real.sin (Real.pi * (t - t₀))| ≤ 2 * L := by
    calc |Real.sin (Real.pi * (t - t₀))| ≤ |Real.pi * (t - t₀)| := Real.abs_sin_le_abs
      _ = Real.pi * |t - t₀| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ 4 * (L / 2) := mul_le_mul (le_trans Real.pi_lt_d2.le (by norm_num)) ht_diff
          (abs_nonneg _) (by norm_num)
      _ = 2 * L := by ring
  have hden_sq : ‖1 - starRingEnd ℂ (polarBoxCenter k j) *
      ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I))‖ ^ 2 ≤ (6 * L) ^ 2 := by
    unfold polarBoxCenter
    rw [norm_one_sub_conj_mul_sq]
    have hr_le1 : r ≤ 1 := by linarith [polarLen_pos (k + 1)]
    have hr_nn : 0 ≤ r := by linarith
    have hr₀_le1 : r₀ ≤ 1 := by dsimp [r₀]; linarith
    have hr₀_nn : 0 ≤ r₀ := by dsimp [r₀]; linarith
    have h1 : (1 - r * r₀) ^ 2 ≤ (2 * L) ^ 2 := by
      rw [← sq_abs (1 - r * r₀)]; exact pow_le_pow_left₀ (abs_nonneg _) hrr₀ 2
    have h2 : Real.sin (Real.pi * (t - t₀)) ^ 2 ≤ (2 * L) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    have hrr₀_le : r * r₀ ≤ 1 := by nlinarith
    have h3 : 4 * r * r₀ * Real.sin (Real.pi * (t - t₀)) ^ 2 ≤ 4 * (2 * L) ^ 2 := by
      have : 4 * r * r₀ ≤ 4 := by linarith
      nlinarith [sq_nonneg (Real.sin (Real.pi * (t - t₀)))]
    change (1 - r * r₀) ^ 2 + 4 * r * r₀ * Real.sin (Real.pi * (t - t₀)) ^ 2 ≤ (6 * L) ^ 2
    nlinarith
  have hden_le : ‖1 - starRingEnd ℂ (polarBoxCenter k j) *
      ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I))‖ ≤ 6 * L := by
    nlinarith [norm_nonneg (1 - starRingEnd ℂ (polarBoxCenter k j) *
      ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)))]
  have hden_pos : 0 < ‖1 - starRingEnd ℂ (polarBoxCenter k j) *
      ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I))‖ := by
    rw [norm_pos_iff]
    intro h0
    have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
    rw [norm_mul, Complex.norm_conj, polarBoxCenter_norm hk,
      norm_polarBox_eq (by linarith), norm_one] at hnorm
    have hr_lt : r < 1 := by linarith [polarLen_pos (k + 1)]
    have hr₀_lt : 1 - (3 / 4 : ℝ) * L < 1 := by linarith
    nlinarith [polarLen_le_one_eighth hk]
  rw [blaschkeFactor_def, norm_div]
  calc (1 / 96 : ℝ) = (L / 16) / (6 * L) := by field_simp [hL_pos.ne']; ring
    _ ≤ ‖(r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I) - polarBoxCenter k j‖ /
        ‖1 - starRingEnd ℂ (polarBoxCenter k j) *
          ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I))‖ :=
      div_le_div₀ (by positivity) hnum hden_pos hden_le

/-- Identity `1 - ‖b_w(z)‖² = (1 - ‖w‖²)(1 - ‖z‖²) / ‖1 - conj w * z‖²`. -/
private theorem one_sub_norm_blaschkeFactor_sq (w z : ℂ)
    (hden : 1 - starRingEnd ℂ w * z ≠ 0) :
    1 - ‖blaschkeFactor w z‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ w * z‖ ^ 2 := by
  rw [blaschkeFactor_def, norm_div, div_pow]
  have hne : ‖1 - starRingEnd ℂ w * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)
  rw [one_sub_div hne]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Non-overlapping dyadic intervals inside a common ancestor `I₀` (`k₀ ≥ 3`) have centers
separated from points of the other interval by at least half the length. -/
private theorem abs_sub_center_ge_half_of_not_desc {a b : ℕ × ℕ}
    (h1 : ¬ IsDesc a b) (h2 : ¬ IsDesc b a)
    {t : ℝ} (ht1 : (a.2 : ℝ) * polarLen a.1 ≤ t)
    (ht2 : t ≤ ((a.2 + 1 : ℕ) : ℝ) * polarLen a.1) :
    polarLen b.1 / 2 ≤ |t - ((b.2 : ℝ) + 1 / 2) * polarLen b.1| := by
  have hdisj : ((a.2 + 1 : ℕ) : ℝ) * polarLen a.1 ≤ (b.2 : ℝ) * polarLen b.1 ∨
      ((b.2 + 1 : ℕ) : ℝ) * polarLen b.1 ≤ (a.2 : ℝ) * polarLen a.1 := by
    by_cases hle : b.1 ≤ a.1
    · have hnot : ¬ (b.2 * 2 ^ (a.1 - b.1) ≤ a.2 ∧ a.2 < (b.2 + 1) * 2 ^ (a.1 - b.1)) :=
        fun hc ↦ h1 ⟨hle, hc.1, hc.2⟩
      rw [polarLen_eq_pow_mul hle]
      have hpos := polarLen_pos a.1
      rcases lt_or_ge a.2 (b.2 * 2 ^ (a.1 - b.1)) with hlt | hge
      · left
        have hnat : a.2 + 1 ≤ b.2 * 2 ^ (a.1 - b.1) := hlt
        have hreal : ((a.2 + 1 : ℕ) : ℝ) ≤ (b.2 : ℝ) * (2 : ℝ) ^ (a.1 - b.1) := by
          exact_mod_cast hnat
        nlinarith
      · right
        have hnat : (b.2 + 1) * 2 ^ (a.1 - b.1) ≤ a.2 := by omega
        have hreal : ((b.2 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (a.1 - b.1) ≤ (a.2 : ℝ) := by
          exact_mod_cast hnat
        nlinarith
    · push Not at hle
      have hle' : a.1 ≤ b.1 := hle.le
      have hnot : ¬ (a.2 * 2 ^ (b.1 - a.1) ≤ b.2 ∧ b.2 < (a.2 + 1) * 2 ^ (b.1 - a.1)) :=
        fun hc ↦ h2 ⟨hle', hc.1, hc.2⟩
      rw [polarLen_eq_pow_mul hle']
      have hpos := polarLen_pos b.1
      rcases lt_or_ge b.2 (a.2 * 2 ^ (b.1 - a.1)) with hlt | hge
      · right
        have hnat : b.2 + 1 ≤ a.2 * 2 ^ (b.1 - a.1) := hlt
        have hreal : ((b.2 + 1 : ℕ) : ℝ) ≤ (a.2 : ℝ) * (2 : ℝ) ^ (b.1 - a.1) := by
          exact_mod_cast hnat
        nlinarith
      · left
        have hnat : (a.2 + 1) * 2 ^ (b.1 - a.1) ≤ b.2 := by omega
        have hreal : ((a.2 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (b.1 - a.1) ≤ (b.2 : ℝ) := by
          exact_mod_cast hnat
        nlinarith
  rcases hdisj with hl | hr
  · rw [abs_of_nonpos (by linarith [polarLen_pos b.1])]
    linarith
  · rw [abs_of_nonneg (by push_cast at hr; linarith [polarLen_pos b.1])]
    push_cast at hr; linarith

/-- Single off-box term bound in the Blaschke barrier potential estimate. -/
private theorem blaschke_barrier_term_le {I₀ K J : ℕ × ℕ} (hk₀ : 3 ≤ I₀.1)
    (hK_desc : IsStrictDesc K I₀) (hJ_desc : IsStrictDesc J I₀)
    (hnotKJ : ¬ IsDesc K J) (hnotJK : ¬ IsDesc J K)
    {r t : ℝ} (hr1 : 1 - polarLen K.1 ≤ r) (hr2 : r ≤ 1 - polarLen (K.1 + 1))
    (ht1 : (K.2 : ℝ) * polarLen K.1 ≤ t) (ht2 : t ≤ ((K.2 + 1 : ℕ) : ℝ) * polarLen K.1) :
    -Real.log ‖blaschkeFactor (polarBoxCenter J.1 J.2)
        ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I))‖ ≤
      16 * ∫ s in ((J.2 : ℝ) * polarLen J.1)..(((J.2 + 1 : ℕ) : ℝ) * polarLen J.1),
        (1 - r) / ((1 - r) ^ 2 + (s - t) ^ 2) := by
  have hkK : 3 ≤ K.1 := le_trans hk₀ hK_desc.1.le
  have hkJ : 3 ≤ J.1 := le_trans hk₀ hJ_desc.1.le
  set z₀ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)
  set h : ℝ := 1 - r
  set L_J : ℝ := polarLen J.1
  set r_J : ℝ := 1 - (3 / 4 : ℝ) * L_J
  set t_J : ℝ := ((J.2 : ℝ) + 1 / 2) * L_J
  have hL₀ : polarLen I₀.1 ≤ 1 / 8 := polarLen_le_one_eighth hk₀
  have hLJ_pos : 0 < L_J := polarLen_pos J.1
  have hr_ge : 7 / 8 ≤ r := by linarith [polarLen_le_one_eighth hkK]
  have hr_lt1 : r < 1 := by linarith [polarLen_pos (K.1 + 1)]
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hrJ_ge : 7 / 8 ≤ r_J := by dsimp [r_J]; linarith [polarLen_le_one_eighth hkJ]
  have hrJ_lt1 : r_J < 1 := by dsimp [r_J]; linarith
  have ht_ge : L_J / 2 ≤ |t - t_J| :=
    abs_sub_center_ge_half_of_not_desc hnotKJ hnotJK ht1 ht2
  have ht_le : |t - t_J| ≤ 1 / 8 := by
    have hK_int := isDesc_interval_subset (isDesc_of_isStrictDesc hK_desc)
    have hJ_int := isDesc_interval_subset (isDesc_of_isStrictDesc hJ_desc)
    have htJ_lo : (I₀.2 : ℝ) * polarLen I₀.1 ≤ t_J := by
      dsimp [t_J]; linarith [hJ_int.1]
    have htJ_hi : t_J ≤ ((I₀.2 + 1 : ℕ) : ℝ) * polarLen I₀.1 := by
      dsimp [t_J]; push_cast at hJ_int ⊢; linarith [hJ_int.2]
    have hlen_I₀ :
        ((I₀.2 + 1 : ℕ) : ℝ) * polarLen I₀.1 - (I₀.2 : ℝ) * polarLen I₀.1 =
          polarLen I₀.1 := by push_cast; ring
    rw [abs_le]; constructor <;> linarith [hK_int.1, hK_int.2]
  have hden_ge : (1 - r * r_J) ^ 2 + 12 * (t - t_J) ^ 2 ≤
      ‖1 - starRingEnd ℂ (polarBoxCenter J.1 J.2) * z₀‖ ^ 2 := by
    dsimp [z₀, polarBoxCenter]
    rw [norm_one_sub_conj_mul_sq]
    have harg_le : |Real.pi * (t - t_J)| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    have hsin_ge : 2 * |t - t_J| ≤ |Real.sin (Real.pi * (t - t_J))| := by
      have hj := Real.mul_abs_le_abs_sin harg_le
      rw [abs_mul, abs_of_pos Real.pi_pos] at hj
      have hsimp : 2 / Real.pi * (Real.pi * |t - t_J|) = 2 * |t - t_J| := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hsin_sq : 4 * (t - t_J) ^ 2 ≤ Real.sin (Real.pi * (t - t_J)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hsin_ge 2
      rw [sq_abs, mul_pow, sq_abs] at h1
      linarith
    have hrr_ge : 3 ≤ 4 * r * r_J := by nlinarith only [hr_ge, hrJ_ge]
    change (1 - r * r_J) ^ 2 + 12 * (t - t_J) ^ 2 ≤
      (1 - r * r_J) ^ 2 + 4 * r * r_J * Real.sin (Real.pi * (t - t_J)) ^ 2
    nlinarith only [hrr_ge, hsin_sq, sq_nonneg (t - t_J)]
  have hrr_pos : 0 < 1 - r * r_J := by nlinarith only [hr_ge, hr_lt1, hrJ_ge, hrJ_lt1]
  have hden_pos : 0 < ‖1 - starRingEnd ℂ (polarBoxCenter J.1 J.2) * z₀‖ ^ 2 := by
    have : 0 < (1 - r * r_J) ^ 2 + 12 * (t - t_J) ^ 2 := by positivity
    linarith
  have hden_ne : 1 - starRingEnd ℂ (polarBoxCenter J.1 J.2) * z₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow (by norm_num)] at hden_pos; exact lt_irrefl 0 hden_pos
  have hnorm_id := one_sub_norm_blaschkeFactor_sq (polarBoxCenter J.1 J.2) z₀ hden_ne
  rw [polarBoxCenter_norm hkJ, norm_polarBox_eq (by linarith)] at hnorm_id
  have h1sub_le_78 : 1 - ‖blaschkeFactor (polarBoxCenter J.1 J.2) z₀‖ ^ 2 ≤ 7 / 8 := by
    rw [hnorm_id, div_le_iff₀ hden_pos]
    set A := 1 - r * r_J
    set B := |t - t_J|
    have hA_ge : 1 - r ≤ A := by dsimp [A]; nlinarith only [hr_ge, hrJ_lt1]
    have h1r2 : 1 - r ^ 2 ≤ 2 * A := by nlinarith only [hA_ge, hr_ge, hr_lt1]
    have h1rJ2 : 1 - r_J ^ 2 ≤ 3 * B := by
      have h1 : 1 - r_J = (3 / 4 : ℝ) * L_J := by dsimp [r_J]; ring
      have h2 : 1 - r_J ^ 2 ≤ 2 * (1 - r_J) := by nlinarith only [hrJ_ge, hrJ_lt1]
      linarith
    have hnum_le : (1 - r_J ^ 2) * (1 - r ^ 2) ≤ 6 * A * B := by
      have h2 : 0 ≤ 1 - r ^ 2 := by nlinarith only [hr_ge, hr_lt1]
      have hB0 : 0 ≤ B := abs_nonneg _
      calc (1 - r_J ^ 2) * (1 - r ^ 2)
          ≤ (3 * B) * (2 * A) := mul_le_mul h1rJ2 h1r2 h2 (by linarith)
        _ = 6 * A * B := by ring
    have hquad : 6 * A * B ≤ (7 / 8 : ℝ) * (A ^ 2 + 12 * B ^ 2) := by
      nlinarith only [sq_nonneg (7 * A - 24 * B)]
    have hB2 : B ^ 2 = (t - t_J) ^ 2 := sq_abs _
    rw [hB2] at hquad
    change (1 - r_J ^ 2) * (1 - r ^ 2) ≤
      7 / 8 * ‖1 - starRingEnd ℂ (polarBoxCenter J.1 J.2) * z₀‖ ^ 2
    nlinarith only [hnum_le, hquad, hden_ge]
  have hb_sq_ge : (1 / 8 : ℝ) ≤ ‖blaschkeFactor (polarBoxCenter J.1 J.2) z₀‖ ^ 2 := by
    linarith
  have hb_pos : 0 < ‖blaschkeFactor (polarBoxCenter J.1 J.2) z₀‖ := by
    nlinarith only [hb_sq_ge, norm_nonneg (blaschkeFactor (polarBoxCenter J.1 J.2) z₀)]
  have hlog_le_4 : -Real.log ‖blaschkeFactor (polarBoxCenter J.1 J.2) z₀‖ ≤
      4 * (1 - ‖blaschkeFactor (polarBoxCenter J.1 J.2) z₀‖ ^ 2) := by
    set x := ‖blaschkeFactor (polarBoxCenter J.1 J.2) z₀‖ ^ 2
    have hx_pos : 0 < x := by positivity
    have h1 : Real.log (1 / x) ≤ 1 / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : 1 / x - 1 = (1 - x) / x := by field_simp [hx_pos.ne']
    have h3 : (1 - x) / x ≤ 8 * (1 - x) := by
      have h1x : 0 ≤ 1 - x := by
        rw [hnorm_id]
        change 0 ≤ (1 - r_J ^ 2) * (1 - r ^ 2) /
          ‖1 - starRingEnd ℂ (polarBoxCenter J.1 J.2) * z₀‖ ^ 2
        exact div_nonneg
          (mul_nonneg (by nlinarith only [hrJ_ge, hrJ_lt1]) (by nlinarith only [hr_ge, hr_lt1]))
          hden_pos.le
      rw [div_le_iff₀ hx_pos]; nlinarith only [hb_sq_ge, h1x]
    have h4 :
        Real.log (1 / x) = -2 * Real.log ‖blaschkeFactor (polarBoxCenter J.1 J.2) z₀‖ := by
      dsimp [x]; rw [one_div, Real.log_inv, Real.log_pow]; ring
    linarith
  have h1sub_int : 1 - ‖blaschkeFactor (polarBoxCenter J.1 J.2) z₀‖ ^ 2 ≤
      4 * ∫ s in ((J.2 : ℝ) * L_J)..(((J.2 + 1 : ℕ) : ℝ) * L_J),
        h / (h ^ 2 + (s - t) ^ 2) := by
    have ha_le : (J.2 : ℝ) * L_J ≤ ((J.2 + 1 : ℕ) : ℝ) * L_J := by
      push_cast; linarith
    have hlen_eq : ((J.2 + 1 : ℕ) : ℝ) * L_J - (J.2 : ℝ) * L_J = L_J := by push_cast; ring
    have hpt : ∀ s ∈ Icc ((J.2 : ℝ) * L_J) (((J.2 + 1 : ℕ) : ℝ) * L_J),
        (1 - r_J ^ 2) * (1 - r ^ 2) /
            ‖1 - starRingEnd ℂ (polarBoxCenter J.1 J.2) * z₀‖ ^ 2 ≤
          4 * L_J * (h / (h ^ 2 + (s - t) ^ 2)) := by
      intro s hs
      have hst : |s - t| ≤ 2 * |t - t_J| := by
        have hsJ : |s - t_J| ≤ L_J / 2 := by
          rw [abs_le]; dsimp [t_J]; push_cast at hs; constructor <;> linarith [hs.1, hs.2]
        calc |s - t| = |(s - t_J) + (t_J - t)| := by ring_nf
          _ ≤ |s - t_J| + |t_J - t| := abs_add_le _ _
          _ = |s - t_J| + |t - t_J| := by rw [abs_sub_comm t_J t]
          _ ≤ |t - t_J| + |t - t_J| := by linarith
          _ = 2 * |t - t_J| := by ring
      have hst_sq : (s - t) ^ 2 ≤ 4 * (t - t_J) ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hst 2
        rw [sq_abs, mul_pow, sq_abs] at h1; linarith
      have hden_s : (3 / 4 : ℝ) * (h ^ 2 + (s - t) ^ 2) ≤
          ‖1 - starRingEnd ℂ (polarBoxCenter J.1 J.2) * z₀‖ ^ 2 := by
        have hh_le : h ≤ 1 - r * r_J := by dsimp [h]; nlinarith only [hr_ge, hrJ_lt1]
        have hh_sq : h ^ 2 ≤ (1 - r * r_J) ^ 2 := pow_le_pow_left₀ hh_pos.le hh_le 2
        linarith [sq_nonneg (1 - r * r_J), sq_nonneg (t - t_J)]
      have hnum_le : (1 - r_J ^ 2) * (1 - r ^ 2) ≤ 3 * L_J * h := by
        have hrJ_eq : 1 - r_J = (3 / 4 : ℝ) * L_J := by dsimp [r_J]; ring
        have h1 : 1 - r_J ^ 2 ≤ (3 / 2 : ℝ) * L_J := by nlinarith only [hrJ_eq, hrJ_lt1]
        have hh_eq : 1 - r = h := rfl
        have h2 : 1 - r ^ 2 ≤ 2 * h := by nlinarith only [hh_eq, hr_lt1]
        have h1nn : 0 ≤ 1 - r_J ^ 2 := by nlinarith only [hrJ_ge, hrJ_lt1]
        have h2nn : 0 ≤ 1 - r ^ 2 := by nlinarith only [hr_ge, hr_lt1]
        nlinarith only [h1, h2, h1nn, h2nn]
      have hhs_pos : 0 < h ^ 2 + (s - t) ^ 2 := by positivity
      calc (1 - r_J ^ 2) * (1 - r ^ 2) /
            ‖1 - starRingEnd ℂ (polarBoxCenter J.1 J.2) * z₀‖ ^ 2
          ≤ (3 * L_J * h) / ((3 / 4 : ℝ) * (h ^ 2 + (s - t) ^ 2)) :=
            div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hLJ_pos.le) hh_pos.le)
              hnum_le (by positivity) hden_s
        _ = 4 * L_J * (h / (h ^ 2 + (s - t) ^ 2)) := by field_simp [hhs_pos.ne']
    have hcont_f : Continuous (fun s : ℝ ↦ h / (h ^ 2 + (s - t) ^ 2)) :=
      continuous_const.div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun s ↦ by positivity)
    have hint_le : ∫ s in ((J.2 : ℝ) * L_J)..(((J.2 + 1 : ℕ) : ℝ) * L_J),
          ((1 - r_J ^ 2) * (1 - r ^ 2) /
            ‖1 - starRingEnd ℂ (polarBoxCenter J.1 J.2) * z₀‖ ^ 2) / L_J ≤
        ∫ s in ((J.2 : ℝ) * L_J)..(((J.2 + 1 : ℕ) : ℝ) * L_J),
          4 * (h / (h ^ 2 + (s - t) ^ 2)) := by
      refine intervalIntegral.integral_mono_on ha_le intervalIntegrable_const
        ((hcont_f.const_mul 4).intervalIntegrable _ _) fun s hs ↦ ?_
      rw [div_le_iff₀ hLJ_pos]
      simpa [mul_comm, mul_assoc, mul_left_comm] using hpt s hs
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen_eq,
      mul_div_cancel₀ _ hLJ_pos.ne', intervalIntegral.integral_const_mul] at hint_le
    rw [hnorm_id]
    exact hint_le
  linarith

/-- Potential upper bound `∑_{J ∈ G} (-log ‖b_{z_J}(z)‖) ≤ 80` on the boundary of `Q_K`
(`K ∈ G`), for pairwise non-nested strict descendants `G` of `I₀` (`I₀.1 ≥ 3`). -/
private theorem blaschke_barrier_potential_le {I₀ : ℕ × ℕ} (hk₀ : 3 ≤ I₀.1)
    {G : Finset (ℕ × ℕ)} (hG_desc : ∀ J ∈ G, IsStrictDesc J I₀)
    (hG_disj : ∀ J₁ ∈ G, ∀ J₂ ∈ G, J₁ ≠ J₂ → ¬ IsDesc J₁ J₂)
    {K : ℕ × ℕ} (hK : K ∈ G) {z : ℂ} (hzK : z ∈ polarBox K.1 K.2)
    (hnot : z ∉ interior (polarBox K.1 K.2)) :
    ∑ J ∈ G, (-Real.log ‖blaschkeFactor (polarBoxCenter J.1 J.2) z‖) ≤ 80 := by
  classical
  have hkK : 3 ≤ K.1 := le_trans hk₀ (hG_desc K hK).1.le
  rcases hzK with ⟨r, t, hr1, hr2, ht1, ht2, rfl⟩
  set z₀ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)
  have hr_lt1 : r < 1 := by linarith [polarLen_pos (K.1 + 1)]
  set h : ℝ := 1 - r
  have hh_pos : 0 < h := by dsimp [h]; linarith
  rw [← Finset.add_sum_erase _ _ hK]
  have hself : -Real.log ‖blaschkeFactor (polarBoxCenter K.1 K.2) z₀‖ ≤ 7 := by
    have hge := norm_blaschkeFactor_self_ge hkK ⟨r, t, hr1, hr2, ht1, ht2, rfl⟩ hnot
    have hlog_le :
        -Real.log ‖blaschkeFactor (polarBoxCenter K.1 K.2) z₀‖ ≤ Real.log 96 := by
      have h1 :
          Real.log (1 / 96 : ℝ) ≤ Real.log ‖blaschkeFactor (polarBoxCenter K.1 K.2) z₀‖ :=
        Real.log_le_log (by norm_num) hge
      rw [one_div, Real.log_inv] at h1
      linarith
    have h96 : Real.log 96 ≤ 7 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (96 : ℝ) ≤ 2 ^ 7 := by norm_num
        _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he 7
        _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hsum_terms :
      ∑ J ∈ G.erase K, (-Real.log ‖blaschkeFactor (polarBoxCenter J.1 J.2) z₀‖) ≤
        16 * ∑ J ∈ G.erase K,
          ∫ s in ((J.2 : ℝ) * polarLen J.1)..(((J.2 + 1 : ℕ) : ℝ) * polarLen J.1),
            h / (h ^ 2 + (s - t) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun J hJ ↦ ?_
    have hJ_mem := Finset.mem_of_mem_erase hJ
    have hJK := Finset.ne_of_mem_erase hJ
    exact blaschke_barrier_term_le hk₀ (hG_desc K hK) (hG_desc J hJ_mem)
      (hG_disj K hK J hJ_mem hJK.symm) (hG_disj J hJ_mem K hK hJK) hr1 hr2 ht1 ht2
  set a₀ : ℝ := (I₀.2 : ℝ) * polarLen I₀.1
  set b₀ : ℝ := ((I₀.2 + 1 : ℕ) : ℝ) * polarLen I₀.1
  have ha₀b₀ : a₀ ≤ b₀ := by dsimp [a₀, b₀]; push_cast; linarith [polarLen_pos I₀.1]
  have hf_cont : Continuous (fun s : ℝ ↦ h / (h ^ 2 + (s - t) ^ 2)) :=
    continuous_const.div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun s ↦ by positivity)
  have hf_nn : ∀ s : ℝ, 0 ≤ h / (h ^ 2 + (s - t) ^ 2) := fun s ↦ by positivity
  have hf_intI₀ : IntegrableOn (fun s : ℝ ↦ h / (h ^ 2 + (s - t) ^ 2)) (Icc a₀ b₀) :=
    hf_cont.continuousOn.integrableOn_Icc
  have hdisj_Ioo : Set.PairwiseDisjoint (G.erase K : Set (ℕ × ℕ))
      (fun J ↦ Ioo ((J.2 : ℝ) * polarLen J.1) (((J.2 + 1 : ℕ) : ℝ) * polarLen J.1)) := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro s hs₁ hs₂
    have h1 := hG_disj J₁ (Finset.mem_of_mem_erase hJ₁) J₂ (Finset.mem_of_mem_erase hJ₂) hne
    have h2 :=
      hG_disj J₂ (Finset.mem_of_mem_erase hJ₂) J₁ (Finset.mem_of_mem_erase hJ₁) hne.symm
    have hge := abs_sub_center_ge_half_of_not_desc h1 h2 hs₁.1.le hs₁.2.le
    have hlt : |s - ((J₂.2 : ℝ) + 1 / 2) * polarLen J₂.1| < polarLen J₂.1 / 2 := by
      rw [abs_lt]; push_cast at hs₂; constructor <;> linarith [hs₂.1, hs₂.2]
    linarith
  have hsub_I₀ : ∀ J ∈ G.erase K,
      Ioo ((J.2 : ℝ) * polarLen J.1) (((J.2 + 1 : ℕ) : ℝ) * polarLen J.1) ⊆
        Icc a₀ b₀ := by
    intro J hJ s hs
    have hdesc := isDesc_interval_subset (isDesc_of_isStrictDesc (hG_desc J
      (Finset.mem_of_mem_erase hJ)))
    exact ⟨by linarith [hs.1, hdesc.1], by linarith [hs.2, hdesc.2]⟩
  have hsum_eq_biUnion :
      ∑ J ∈ G.erase K,
          ∫ s in ((J.2 : ℝ) * polarLen J.1)..(((J.2 + 1 : ℕ) : ℝ) * polarLen J.1),
            h / (h ^ 2 + (s - t) ^ 2) =
        ∫ s in ⋃ J ∈ G.erase K,
            Ioo ((J.2 : ℝ) * polarLen J.1) (((J.2 + 1 : ℕ) : ℝ) * polarLen J.1),
          h / (h ^ 2 + (s - t) ^ 2) := by
    have hrewrite : ∀ J ∈ G.erase K,
        ∫ s in ((J.2 : ℝ) * polarLen J.1)..(((J.2 + 1 : ℕ) : ℝ) * polarLen J.1),
            h / (h ^ 2 + (s - t) ^ 2) =
          ∫ s in Ioo ((J.2 : ℝ) * polarLen J.1) (((J.2 + 1 : ℕ) : ℝ) * polarLen J.1),
            h / (h ^ 2 + (s - t) ^ 2) := by
      intro J _
      have haJ : (J.2 : ℝ) * polarLen J.1 ≤ ((J.2 + 1 : ℕ) : ℝ) * polarLen J.1 := by
        push_cast; linarith [polarLen_pos J.1]
      rw [intervalIntegral.integral_of_le haJ, integral_Ioc_eq_integral_Ioo]
    rw [Finset.sum_congr rfl hrewrite,
      ← integral_biUnion_finset (G.erase K) (fun _ _ ↦ measurableSet_Ioo) hdisj_Ioo
        (fun J hJ ↦ hf_intI₀.mono_set (hsub_I₀ J hJ))]
  have hbiUnion_le :
      ∫ s in ⋃ J ∈ G.erase K,
            Ioo ((J.2 : ℝ) * polarLen J.1) (((J.2 + 1 : ℕ) : ℝ) * polarLen J.1),
          h / (h ^ 2 + (s - t) ^ 2) ≤
        ∫ s in a₀..b₀, h / (h ^ 2 + (s - t) ^ 2) := by
    rw [intervalIntegral.integral_of_le ha₀b₀, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hf_intI₀ (Eventually.of_forall hf_nn)
      (Eventually.of_forall (iUnion₂_subset hsub_I₀))
  have harctan_le : ∫ s in a₀..b₀, h / (h ^ 2 + (s - t) ^ 2) ≤ 4 := by
    have hderiv : ∀ s ∈ uIcc a₀ b₀,
        HasDerivAt (fun x : ℝ ↦ Real.arctan ((x - t) / h)) (h / (h ^ 2 + (s - t) ^ 2)) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ ↦ (x - t) / h) (1 / h) s :=
        ((hasDerivAt_id s).sub_const t).div_const h
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.arctan ((x - t) / h))
          ((1 + ((s - t) / h) ^ 2)⁻¹ * (1 / h)) s := by
        simpa only [Function.comp_def, one_div] using
          (Real.hasDerivAt_arctan ((s - t) / h)).comp s h1
      have hden_ne : h ^ 2 + (s - t) ^ 2 ≠ 0 := by positivity
      have heq : (1 + ((s - t) / h) ^ 2)⁻¹ * (1 / h) = h / (h ^ 2 + (s - t) ^ 2) := by
        field_simp [hh_pos.ne', hden_ne]
      rwa [heq] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hf_cont.intervalIntegrable a₀ b₀)]
    have h1 := Real.arctan_lt_pi_div_two ((b₀ - t) / h)
    have h2 := Real.neg_pi_div_two_lt_arctan ((a₀ - t) / h)
    have hpi : Real.pi ≤ 4 := le_trans Real.pi_lt_d2.le (by norm_num)
    linarith
  have hsum_le :
      ∑ J ∈ G.erase K,
          (-Real.log ‖blaschkeFactor (polarBoxCenter J.1 J.2) z₀‖) ≤ 64 := by
    calc ∑ J ∈ G.erase K, (-Real.log ‖blaschkeFactor (polarBoxCenter J.1 J.2) z₀‖)
        ≤ 16 * ∑ J ∈ G.erase K,
            ∫ s in ((J.2 : ℝ) * polarLen J.1)..(((J.2 + 1 : ℕ) : ℝ) * polarLen J.1),
              h / (h ^ 2 + (s - t) ^ 2) := hsum_terms
      _ = 16 * ∫ s in ⋃ J ∈ G.erase K,
            Ioo ((J.2 : ℝ) * polarLen J.1) (((J.2 + 1 : ℕ) : ℝ) * polarLen J.1),
            h / (h ^ 2 + (s - t) ^ 2) := by rw [hsum_eq_biUnion]
      _ ≤ 16 * ∫ s in a₀..b₀, h / (h ^ 2 + (s - t) ^ 2) :=
          mul_le_mul_of_nonneg_left hbiUnion_le (by norm_num)
      _ ≤ 16 * 4 := mul_le_mul_of_nonneg_left harctan_le (by norm_num)
      _ = 64 := by norm_num
  linarith

/-- Potential lower bound at `z₀ ∈ polarBox I₀.1 I₀.2` for a finite family `G` of strict
descendants of `I₀` (`k₀ ≥ 3`). -/
private theorem blaschke_barrier_potential_ge {I₀ : ℕ × ℕ} (hk₀ : 3 ≤ I₀.1)
    {G : Finset (ℕ × ℕ)} (hG_desc : ∀ J ∈ G, IsStrictDesc J I₀)
    {z₀ : ℂ} (hz₀ : z₀ ∈ polarBox I₀.1 I₀.2)
    (hne : ∀ J ∈ G, z₀ ≠ polarBoxCenter J.1 J.2) :
    (∑ J ∈ G, polarLen J.1) / (400 * polarLen I₀.1) ≤
      ∑ J ∈ G, (-Real.log ‖blaschkeFactor (polarBoxCenter J.1 J.2) z₀‖) := by
  rcases hz₀ with ⟨r₀, t₀, hr₀1, hr₀2, ht₀1, ht₀2, rfl⟩
  set z : ℂ := (r₀ : ℂ) * Complex.exp (2 * Real.pi * t₀ * Complex.I)
  set L₀ : ℝ := polarLen I₀.1
  have hL₀_pos : 0 < L₀ := polarLen_pos I₀.1
  have hL₀_le : L₀ ≤ 1 / 8 := polarLen_le_one_eighth hk₀
  have hr₀_ge : 7 / 8 ≤ r₀ := by linarith
  have hr₀_le : r₀ ≤ 1 - L₀ / 2 := by rw [polarLen_succ] at hr₀2; exact hr₀2
  have hr₀_lt1 : r₀ < 1 := by linarith
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun J hJ ↦ ?_
  have hdesc := hG_desc J hJ
  have hkJ : 3 ≤ J.1 := le_trans hk₀ hdesc.1.le
  set L_J : ℝ := polarLen J.1
  have hLJ_pos : 0 < L_J := polarLen_pos J.1
  have hLJ_le : L_J ≤ L₀ := by
    unfold L_J L₀ polarLen
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hdesc.1.le
  set r_J : ℝ := 1 - (3 / 4 : ℝ) * L_J
  set t_J : ℝ := ((J.2 : ℝ) + 1 / 2) * L_J
  have hrJ_ge : 7 / 8 ≤ r_J := by dsimp [r_J]; linarith [polarLen_le_one_eighth hkJ]
  have hrJ_lt1 : r_J < 1 := by dsimp [r_J]; linarith
  have hden_ne : 1 - starRingEnd ℂ (polarBoxCenter J.1 J.2) * z ≠ 0 := by
    intro h0
    have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
    rw [norm_mul, Complex.norm_conj, polarBoxCenter_norm hkJ,
      norm_polarBox_eq (by linarith), norm_one] at hnorm
    nlinarith
  have hden_sq_le :
      ‖1 - starRingEnd ℂ (polarBoxCenter J.1 J.2) * z‖ ^ 2 ≤ 75 * L₀ ^ 2 := by
    dsimp [z, polarBoxCenter]
    rw [norm_one_sub_conj_mul_sq]
    have h1 : 0 ≤ 1 - r₀ * r_J := by nlinarith
    have h2 : 1 - r₀ * r_J ≤ 2 * L₀ := by dsimp [r_J]; nlinarith
    have hsq1 : (1 - r₀ * r_J) ^ 2 ≤ 4 * L₀ ^ 2 := by nlinarith
    have hJ_int := isDesc_interval_subset (isDesc_of_isStrictDesc hdesc)
    have ht_diff : |t₀ - t_J| ≤ L₀ := by
      have htJ_lo : (I₀.2 : ℝ) * L₀ ≤ t_J := by dsimp [t_J]; linarith [hJ_int.1]
      have htJ_hi : t_J ≤ ((I₀.2 + 1 : ℕ) : ℝ) * L₀ := by
        dsimp [t_J]; push_cast at hJ_int ⊢; linarith [hJ_int.2]
      have hlen_I₀ : ((I₀.2 + 1 : ℕ) : ℝ) * L₀ - (I₀.2 : ℝ) * L₀ = L₀ := by
        push_cast; ring
      rw [abs_le]; constructor <;> linarith
    have hsin_le : |Real.sin (Real.pi * (t₀ - t_J))| ≤ 4 * L₀ := by
      calc |Real.sin (Real.pi * (t₀ - t_J))| ≤ |Real.pi * (t₀ - t_J)| := Real.abs_sin_le_abs
        _ = Real.pi * |t₀ - t_J| := by rw [abs_mul, abs_of_pos Real.pi_pos]
        _ ≤ 4 * L₀ := mul_le_mul (le_trans Real.pi_lt_d2.le (by norm_num)) ht_diff
            (abs_nonneg _) (by norm_num)
    have hsin_sq : Real.sin (Real.pi * (t₀ - t_J)) ^ 2 ≤ 16 * L₀ ^ 2 := by
      have h3 := pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      rw [sq_abs] at h3; linarith
    have hrr_le : 4 * r₀ * r_J ≤ 4 := by nlinarith only [hr₀_ge, hr₀_lt1, hrJ_ge, hrJ_lt1]
    change (1 - r₀ * r_J) ^ 2 + 4 * r₀ * r_J * Real.sin (Real.pi * (t₀ - t_J)) ^ 2 ≤
      75 * L₀ ^ 2
    nlinarith only [hsq1, hsin_sq, hrr_le, sq_nonneg (Real.sin (Real.pi * (t₀ - t_J)))]
  have hden_pos : 0 < ‖1 - starRingEnd ℂ (polarBoxCenter J.1 J.2) * z‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hden_ne) 2
  have h1sub_ge :
      L_J / (200 * L₀) ≤ 1 - ‖blaschkeFactor (polarBoxCenter J.1 J.2) z‖ ^ 2 := by
    rw [one_sub_norm_blaschkeFactor_sq _ _ hden_ne, polarBoxCenter_norm hkJ,
      norm_polarBox_eq (by linarith)]
    have hnum_ge : (3 / 8 : ℝ) * L_J * L₀ ≤ (1 - r_J ^ 2) * (1 - r₀ ^ 2) := by
      have hrJ_eq : 1 - r_J = (3 / 4 : ℝ) * L_J := by dsimp [r_J]; ring
      have h1 : (3 / 4 : ℝ) * L_J ≤ 1 - r_J ^ 2 := by nlinarith only [hrJ_eq, hrJ_ge, hrJ_lt1]
      have h2 : L₀ / 2 ≤ 1 - r₀ ^ 2 := by nlinarith only [hr₀_ge, hr₀_le, hr₀_lt1]
      nlinarith only [h1, h2, hLJ_pos, hL₀_pos]
    calc L_J / (200 * L₀) = ((3 / 8 : ℝ) * L_J * L₀) / (75 * L₀ ^ 2) := by
          field_simp [hL₀_pos.ne']; ring
      _ ≤ ((1 - r_J ^ 2) * (1 - r₀ ^ 2)) /
            ‖1 - starRingEnd ℂ (polarBoxCenter J.1 J.2) * z‖ ^ 2 :=
          div_le_div₀
            (mul_nonneg (by nlinarith only [hrJ_ge, hrJ_lt1])
              (by nlinarith only [hr₀_ge, hr₀_lt1]))
            hnum_ge hden_pos hden_sq_le
  have hb_pos : 0 < ‖blaschkeFactor (polarBoxCenter J.1 J.2) z‖ := by
    rw [blaschkeFactor_def, norm_div]
    exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne J hJ))) (norm_pos_iff.mpr hden_ne)
  have hlog_ge : (1 / 2 : ℝ) * (1 - ‖blaschkeFactor (polarBoxCenter J.1 J.2) z‖ ^ 2) ≤
      -Real.log ‖blaschkeFactor (polarBoxCenter J.1 J.2) z‖ := by
    set x := ‖blaschkeFactor (polarBoxCenter J.1 J.2) z‖ ^ 2
    have hx_pos : 0 < x := by positivity
    have h1 : 1 - (x⁻¹)⁻¹ ≤ Real.log x⁻¹ :=
      Real.one_sub_inv_le_log_of_pos (inv_pos.mpr hx_pos)
    rw [inv_inv, Real.log_inv] at h1
    have h2 : Real.log x = 2 * Real.log ‖blaschkeFactor (polarBoxCenter J.1 J.2) z‖ := by
      dsimp [x]; rw [Real.log_pow]; ring
    linarith
  calc L_J / (400 * L₀) = (1 / 2 : ℝ) * (L_J / (200 * L₀)) := by ring
    _ ≤ (1 / 2 : ℝ) * (1 - ‖blaschkeFactor (polarBoxCenter J.1 J.2) z‖ ^ 2) := by linarith
    _ ≤ -Real.log ‖blaschkeFactor (polarBoxCenter J.1 J.2) z‖ := hlog_ge

/-- Any finite Blaschke product is holomorphic on a slightly larger disk `ball 0 R` (`1 < R`). -/
public theorem exists_radius_differentiableOn_blaschkeProduct (u : Circle) (A : Multiset ℂ)
    (hA : ∀ a ∈ A, ‖a‖ < 1) :
    ∃ R : ℝ, 1 < R ∧ DifferentiableOn ℂ (blaschkeProduct u A) (ball (0 : ℂ) R) := by
  classical
  by_cases hne : A = 0
  · refine ⟨2, one_lt_two, ?_⟩
    have h0 : blaschkeProduct u A = fun _ ↦ (u : ℂ) := by
      ext z; simp [hne, blaschkeProduct_def]
    rw [h0]
    exact differentiableOn_const _
  · have hfin : A.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty]
      exact hne
    obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := A.toFinset.exists_max_image (fun a ↦ ‖a‖) hfin
    have ha₀_lt : ‖a₀‖ < 1 := hA a₀ (Multiset.mem_toFinset.mp ha₀_mem)
    let R : ℝ := if ‖a₀‖ = 0 then 2 else (1 + ‖a₀‖⁻¹) / 2
    have hR : 1 < R := by
      dsimp [R]
      split_ifs with h0
      · norm_num
      · have hpos : 0 < ‖a₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hinv : 1 < ‖a₀‖⁻¹ := (one_lt_inv₀ hpos).mpr ha₀_lt
        linarith
    refine ⟨R, hR, ?_⟩
    have hprod_diff : ∀ (M : Multiset ℂ), (∀ a ∈ M, ‖a‖ ≤ ‖a₀‖) →
        DifferentiableOn ℂ (fun z ↦ (M.map (fun a ↦ blaschkeFactor a z)).prod)
          (ball (0 : ℂ) R) := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp [differentiableOn_const]
      | cons a s ih =>
        intro hM
        have ha_le : ‖a‖ ≤ ‖a₀‖ := hM a (Multiset.mem_cons_self a s)
        have hs_le : ∀ b ∈ s, ‖b‖ ≤ ‖a₀‖ :=
          fun b hb ↦ hM b (Multiset.mem_cons_of_mem hb)
        have hden : ∀ z ∈ ball (0 : ℂ) R, 1 - starRingEnd ℂ a * z ≠ 0 := by
          intro z hz heq
          have hzn : ‖z‖ < R := mem_ball_zero_iff.mp hz
          have h1 : ‖a‖ * ‖z‖ = 1 := by
            have : starRingEnd ℂ a * z = 1 := (sub_eq_zero.mp heq).symm
            simpa [norm_mul, Complex.norm_conj] using congrArg norm this
          by_cases h0 : ‖a₀‖ = 0
          · have ha0 : ‖a‖ = 0 := le_antisymm (ha_le.trans_eq h0) (norm_nonneg _)
            rw [ha0, zero_mul] at h1
            exact zero_ne_one h1
          · have hpos : 0 < ‖a₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
            have hReq : R = (1 + ‖a₀‖⁻¹) / 2 := by simp [R, h0]
            have hinv : 1 < ‖a₀‖⁻¹ := (one_lt_inv₀ hpos).mpr ha₀_lt
            have hlt : ‖z‖ < ‖a₀‖⁻¹ := by linarith
            have : ‖a‖ * ‖z‖ < 1 := calc
              ‖a‖ * ‖z‖ ≤ ‖a₀‖ * ‖z‖ :=
                mul_le_mul_of_nonneg_right ha_le (norm_nonneg _)
              _ < ‖a₀‖ * ‖a₀‖⁻¹ := mul_lt_mul_of_pos_left hlt hpos
              _ = 1 := mul_inv_cancel₀ hpos.ne'
            linarith
        have hf_diff : DifferentiableOn ℂ (blaschkeFactor a) (ball (0 : ℂ) R) :=
          (differentiableOn_id.sub (differentiableOn_const a)).div
            ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
            hden
        have hcons : (fun z ↦ ((a ::ₘ s).map (fun b ↦ blaschkeFactor b z)).prod) =
            fun z ↦ blaschkeFactor a z * (s.map (fun b ↦ blaschkeFactor b z)).prod := by
          ext z; simp
        rw [hcons]
        exact hf_diff.fun_mul (ih hs_le)
    have hB_eq : blaschkeProduct u A =
        fun z ↦ (u : ℂ) * (A.map (fun a ↦ blaschkeFactor a z)).prod := rfl
    rw [hB_eq]
    exact (differentiableOn_const _).fun_mul
      (hprod_diff A fun a ha ↦ ha₀_max a (Multiset.mem_toFinset.mpr ha))

/-- **Garnett's Polar Halving Lemma** via the explicit Blaschke-product barrier and the
holomorphic maximum modulus principle. -/
public theorem polar_halving_lemma {u : Circle} {A : Multiset ℂ} (hA : ∀ a ∈ A, ‖a‖ < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε12 : ε ≤ 1 / 2)
    {I₀ : ℕ × ℕ} (hk₀ : 3 ≤ I₀.1)
    {z₀ : ℂ} (hz₀_mem : z₀ ∈ polarBox I₀.1 I₀.2)
    (hz₀_ge : ε ≤ ‖blaschkeProduct u A z₀‖)
    {G : Finset (ℕ × ℕ)} (hG_desc : ∀ J ∈ G, IsStrictDesc J I₀)
    (hG_disj : ∀ J₁ ∈ G, ∀ J₂ ∈ G, J₁ ≠ J₂ → ¬ IsDesc J₁ J₂)
    (hG_small : ∀ J ∈ G, ∀ z ∈ polarBox J.1 J.2,
      ‖blaschkeProduct u A z‖ ≤ ε ^ (200000 : ℕ)) :
    ∑ J ∈ G, polarLen J.1 ≤ (1 / 2 : ℝ) * polarLen I₀.1 := by
  classical
  set B : ℂ → ℂ := blaschkeProduct u A
  set A_star : Multiset ℂ := G.val.map (fun J ↦ polarBoxCenter J.1 J.2)
  set B_star : ℂ → ℂ := blaschkeProduct 1 A_star
  have hA_star : ∀ a ∈ A_star, ‖a‖ < 1 := by
    intro a ha
    rw [Multiset.mem_map] at ha
    rcases ha with ⟨J, hJ, rfl⟩
    exact mem_ball_zero_iff.mp (polarBoxCenter_mem_ball (le_trans hk₀ (hG_desc J hJ).1.le))
  have hA' : IsUnitDiscBlaschkeZeros A := isUnitDiscBlaschkeZeros_iff.mpr hA
  have hA_star' : IsUnitDiscBlaschkeZeros A_star := isUnitDiscBlaschkeZeros_iff.mpr hA_star
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (1 / ε) := by
    have h2le : (2 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]; linarith
    have hexp : Real.exp (1 / 2) ≤ 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
      _ ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) h2le
  have hlog_pos : 0 < Real.log (1 / ε) := by linarith
  set K : ℕ := Nat.floor ((200000 : ℝ) * Real.log (1 / ε))
  have hK_le : (K : ℝ) ≤ (200000 : ℝ) * Real.log (1 / ε) :=
    Nat.floor_le (by positivity)
  have hK_ge : (100000 : ℝ) * Real.log (1 / ε) ≤ (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((200000 : ℝ) * Real.log (1 / ε))
    linarith
  set Kset : Set ℂ := ⋃ J ∈ G, polarBox J.1 J.2
  set Ω₀ : Set ℂ := ball (0 : ℂ) 1 \ Kset
  have hKset_closed : IsClosed Kset :=
    G.isCompact_biUnion (fun J _ ↦ isCompact_polarBox J.1 J.2) |>.isClosed
  have hΩ₀_open : IsOpen Ω₀ := isOpen_ball.sdiff hKset_closed
  have hΩ₀_bdd : Bornology.IsBounded Ω₀ := isBounded_ball.subset sdiff_subset
  have hcl_sub : closure Ω₀ ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall
  have hcl_not_int : ∀ z ∈ closure Ω₀, ∀ J ∈ G, z ∉ interior (polarBox J.1 J.2) := by
    intro z hz J hJ hint
    have hdisj : Disjoint (interior (polarBox J.1 J.2)) Ω₀ := by
      rw [Set.disjoint_left]
      intro w hw1 hw2
      exact hw2.2 (Set.mem_biUnion hJ (interior_subset hw1))
    have hmem := mem_closure_iff.mp hz (interior (polarBox J.1 J.2)) isOpen_interior hint
    rcases hmem with ⟨w, hw1, hw2⟩
    exact Set.disjoint_left.mp hdisj hw1 hw2
  have hB_star_norm : ∀ z : ℂ,
      ‖B_star z‖ = ∏ J ∈ G, ‖blaschkeFactor (polarBoxCenter J.1 J.2) z‖ := by
    intro z
    dsimp [B_star, A_star, blaschkeProduct_def]
    rw [norm_mul, norm_one, one_mul, Multiset.map_map]
    exact norm_prod G (fun J ↦ blaschkeFactor (polarBoxCenter J.1 J.2) z)
  have hB_star_ne : ∀ z ∈ closure Ω₀, B_star z ≠ 0 := by
    intro z hz
    rw [← norm_ne_zero_iff, hB_star_norm, Finset.prod_ne_zero_iff]
    intro J hJ
    rw [norm_ne_zero_iff, blaschkeFactor_def]
    have hkJ : 3 ≤ J.1 := le_trans hk₀ (hG_desc J hJ).1.le
    have hnum_ne : z - polarBoxCenter J.1 J.2 ≠ 0 := by
      intro h0
      rw [sub_eq_zero.mp h0] at hz
      exact hcl_not_int _ hz J hJ (polarBoxCenter_mem_interior hkJ)
    have hden_ne : 1 - starRingEnd ℂ (polarBoxCenter J.1 J.2) * z ≠ 0 := by
      intro h0
      have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
      rw [norm_mul, Complex.norm_conj, norm_one] at hnorm
      have hzc_lt : ‖polarBoxCenter J.1 J.2‖ < 1 :=
        mem_ball_zero_iff.mp (polarBoxCenter_mem_ball hkJ)
      have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hcl_sub hz)
      nlinarith [norm_nonneg (polarBoxCenter J.1 J.2), norm_nonneg z]
    exact div_ne_zero hnum_ne hden_ne
  obtain ⟨R₁, hR₁, hB_diff⟩ := exists_radius_differentiableOn_blaschkeProduct u A hA
  obtain ⟨R₂, hR₂, hBs_diff⟩ :=
    exists_radius_differentiableOn_blaschkeProduct 1 A_star hA_star
  set R : ℝ := min R₁ R₂
  have hR : 1 < R := lt_min hR₁ hR₂
  have hF_diff : DiffContOnCl ℂ (fun z ↦ B z ^ (80 : ℕ) / B_star z ^ K) Ω₀ := by
    have hsub_R : closure Ω₀ ⊆ ball (0 : ℂ) R := hcl_sub.trans (closedBall_subset_ball hR)
    have hB_R : DifferentiableOn ℂ B (ball (0 : ℂ) R) :=
      hB_diff.mono (ball_subset_ball (min_le_left _ _))
    have hBs_R : DifferentiableOn ℂ B_star (ball (0 : ℂ) R) :=
      hBs_diff.mono (ball_subset_ball (min_le_right _ _))
    have hd_cl : DifferentiableOn ℂ (fun z ↦ B z ^ (80 : ℕ) / B_star z ^ K) (closure Ω₀) :=
      (hB_R.mono hsub_R |>.pow 80).div (hBs_R.mono hsub_R |>.pow K)
        (fun z hz ↦ pow_ne_zero K (hB_star_ne z hz))
    exact ⟨hd_cl.mono subset_closure, hd_cl.continuousOn⟩
  have hF_bdry : ∀ z ∈ frontier Ω₀, ‖B z ^ (80 : ℕ) / B_star z ^ K‖ ≤ 1 := by
    intro z hz
    have hz_cl : z ∈ closure Ω₀ := hz.1
    have hz_not : z ∉ Ω₀ := by
      have := hz.2; rwa [hΩ₀_open.interior_eq] at this
    rw [norm_div, norm_pow, norm_pow]
    have hBs_pos : 0 < ‖B_star z‖ ^ K := pow_pos (norm_pos_iff.mpr (hB_star_ne z hz_cl)) K
    rw [div_le_one hBs_pos]
    by_cases hball : z ∈ ball (0 : ℂ) 1
    · have hzKset : z ∈ Kset := by
        by_contra hnotK
        exact hz_not ⟨hball, hnotK⟩
      rw [Set.mem_iUnion₂] at hzKset
      rcases hzKset with ⟨K₀, hK₀, hzK₀⟩
      have hnot_int : z ∉ interior (polarBox K₀.1 K₀.2) := hcl_not_int z hz_cl K₀ hK₀
      have hpot := blaschke_barrier_potential_le hk₀ hG_desc hG_disj hK₀ hzK₀ hnot_int
      have hlog_Bs : -Real.log ‖B_star z‖ =
          ∑ J ∈ G, (-Real.log ‖blaschkeFactor (polarBoxCenter J.1 J.2) z‖) := by
        rw [hB_star_norm, Real.log_prod, ← Finset.sum_neg_distrib]
        intro J hJ
        have hpos : 0 < ‖B_star z‖ := norm_pos_iff.mpr (hB_star_ne z hz_cl)
        rw [hB_star_norm] at hpos
        exact ne_of_gt (by
          by_contra hle
          push Not at hle
          have h0 : ‖blaschkeFactor (polarBoxCenter J.1 J.2) z‖ = 0 :=
            le_antisymm hle (norm_nonneg _)
          have hp0 : ∏ J' ∈ G, ‖blaschkeFactor (polarBoxCenter J'.1 J'.2) z‖ = 0 :=
            Finset.prod_eq_zero hJ h0
          linarith)
      have hBs_ge : Real.exp (-80) ≤ ‖B_star z‖ := by
        have h1 : (-80 : ℝ) ≤ Real.log ‖B_star z‖ := by linarith
        calc Real.exp (-80) ≤ Real.exp (Real.log ‖B_star z‖) := Real.exp_le_exp.mpr h1
          _ = ‖B_star z‖ := Real.exp_log (norm_pos_iff.mpr (hB_star_ne z hz_cl))
      have hBsK_ge : Real.exp (-(80 * (K : ℝ))) ≤ ‖B_star z‖ ^ K := by
        calc Real.exp (-(80 * (K : ℝ))) = Real.exp ((K : ℕ) * (-80 : ℝ)) := by congr 1; ring
          _ = Real.exp (-80) ^ K := Real.exp_nat_mul (-80) K
          _ ≤ ‖B_star z‖ ^ K := pow_le_pow_left₀ (Real.exp_pos _).le hBs_ge K
      have hB_le : ‖B z‖ ≤ Real.exp (-(K : ℝ)) := by
        have hsmall := hG_small K₀ hK₀ z hzK₀
        have heps_eq : ε ^ (200000 : ℕ) = Real.exp (-((200000 : ℝ) * Real.log (1 / ε))) := by
          calc ε ^ (200000 : ℕ) = Real.exp (Real.log ε) ^ (200000 : ℕ) := by
                rw [Real.exp_log hε0]
            _ = Real.exp ((200000 : ℕ) * Real.log ε) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp (-((200000 : ℝ) * Real.log (1 / ε))) := by
                congr 1; rw [one_div, Real.log_inv]; push_cast; ring
        calc ‖B z‖ ≤ ε ^ (200000 : ℕ) := hsmall
          _ = Real.exp (-((200000 : ℝ) * Real.log (1 / ε))) := heps_eq
          _ ≤ Real.exp (-(K : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      calc ‖B z‖ ^ (80 : ℕ) ≤ Real.exp (-(K : ℝ)) ^ (80 : ℕ) :=
            pow_le_pow_left₀ (norm_nonneg _) hB_le 80
        _ = Real.exp ((80 : ℕ) * (-(K : ℝ))) := (Real.exp_nat_mul _ 80).symm
        _ = Real.exp (-(80 * (K : ℝ))) := by congr 1; push_cast; ring
        _ ≤ ‖B_star z‖ ^ K := hBsK_ge
    · have hsph : z ∈ sphere (0 : ℂ) 1 := by
        have hle : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hcl_sub hz_cl)
        have hge : 1 ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hball)
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm hle hge
      rw [norm_blaschkeProduct_eq_one u hA' hsph, norm_blaschkeProduct_eq_one 1 hA_star' hsph,
        one_pow, one_pow]
  have hz₀_mem_Ω₀ : z₀ ∈ Ω₀ := by
    refine ⟨polarBox_subset_ball hk₀ hz₀_mem, ?_⟩
    intro hzK
    rw [Set.mem_iUnion₂] at hzK
    rcases hzK with ⟨J, hJ, hzJ⟩
    have hle := hG_small J hJ z₀ hzJ
    have hlt : ε ^ (200000 : ℕ) < ε := by
      have h1 : ε ^ (200000 : ℕ) = ε * ε ^ (199999 : ℕ) := by rw [← pow_succ']
      have h2 : ε ^ (199999 : ℕ) < 1 := pow_lt_one₀ hε0.le (by linarith) (by norm_num)
      nlinarith
    linarith
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hΩ₀_bdd hF_diff hF_bdry
    (subset_closure hz₀_mem_Ω₀)
  rw [norm_div, norm_pow, norm_pow] at hmax
  have hBs₀_pos : 0 < ‖B_star z₀‖ :=
    norm_pos_iff.mpr (hB_star_ne z₀ (subset_closure hz₀_mem_Ω₀))
  have hB₀_le_Bs₀ : ‖B z₀‖ ^ (80 : ℕ) ≤ ‖B_star z₀‖ ^ K :=
    (div_le_one (pow_pos hBs₀_pos K)).mp hmax
  have hlog_ineq : (K : ℝ) * (-Real.log ‖B_star z₀‖) ≤ 80 * Real.log (1 / ε) := by
    have h1 : Real.log (ε ^ (80 : ℕ)) ≤ Real.log (‖B_star z₀‖ ^ K) :=
      Real.log_le_log (pow_pos hε0 80)
        ((pow_le_pow_left₀ hε0.le hz₀_ge 80).trans hB₀_le_Bs₀)
    rw [Real.log_pow, Real.log_pow] at h1
    rw [one_div, Real.log_inv]
    push_cast at h1
    linarith
  have hlog_Bs₀ : -Real.log ‖B_star z₀‖ =
      ∑ J ∈ G, (-Real.log ‖blaschkeFactor (polarBoxCenter J.1 J.2) z₀‖) := by
    rw [hB_star_norm, Real.log_prod, ← Finset.sum_neg_distrib]
    intro J hJ
    by_contra h0
    have hp0 : ∏ J' ∈ G, ‖blaschkeFactor (polarBoxCenter J'.1 J'.2) z₀‖ = 0 :=
      Finset.prod_eq_zero hJ h0
    rw [← hB_star_norm] at hp0
    linarith
  have hz₀_ne_c : ∀ J ∈ G, z₀ ≠ polarBoxCenter J.1 J.2 := by
    intro J hJ h0
    rw [h0] at hz₀_mem_Ω₀
    exact hz₀_mem_Ω₀.2 (Set.mem_biUnion hJ (interior_subset
      (polarBoxCenter_mem_interior (le_trans hk₀ (hG_desc J hJ).1.le))))
  have hpot_ge := blaschke_barrier_potential_ge hk₀ hG_desc hz₀_mem hz₀_ne_c
  rw [← hlog_Bs₀] at hpot_ge
  have hsum_nn : 0 ≤ ∑ J ∈ G, polarLen J.1 :=
    Finset.sum_nonneg fun J _ ↦ (polarLen_pos J.1).le
  have hL₀_pos : 0 < polarLen I₀.1 := polarLen_pos I₀.1
  have hchain : (100000 : ℝ) * Real.log (1 / ε) *
      ((∑ J ∈ G, polarLen J.1) / (400 * polarLen I₀.1)) ≤ 80 * Real.log (1 / ε) := by
    calc (100000 : ℝ) * Real.log (1 / ε) *
            ((∑ J ∈ G, polarLen J.1) / (400 * polarLen I₀.1))
        ≤ (K : ℝ) * (-Real.log ‖B_star z₀‖) :=
          mul_le_mul hK_ge hpot_ge (by positivity) (Nat.cast_nonneg K)
      _ ≤ 80 * Real.log (1 / ε) := hlog_ineq
  have hcancel :
      (100000 : ℝ) * ((∑ J ∈ G, polarLen J.1) / (400 * polarLen I₀.1)) ≤ 80 := by
    nlinarith [hlog_pos]
  rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 400 * polarLen I₀.1)] at hcancel
  linarith

end PotentialAndHalving

end Complex

