/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.AbelIteration.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth Real Tetration, Super-Logarithms, and Global Shift Reduction

Real-analytic and $C^\infty$ theory of tetration $\mathrm{tet}_b : (-2, \infty) \to \mathbb{R}$
and its inverse super-logarithm $\mathrm{slog}_b : \mathbb{R} \to (-2, \infty)$ for bases
$b > e^{1/e}$, built over the Abel conjugacy framework of
`PaperLib.Analysis.SpecialFunctions.AbelIteration.Basic`. All declarations are proved under
standard Lean axioms.

## Main definitions

- `PaperLib.Real.tetrateNat`: natural-height tetration `a ↑↑ n`.
- `PaperLib.Real.sroot`: super-roots on `[1, ∞)` via `Function.invFunOn`.
- `PaperLib.Real.IsTetration`: axiomatic characterization of tetration/super-logarithm pairs.
- `PaperLib.Real.logBase`: base-`b` logarithm `Real.log z / Real.log b`.
- `PaperLib.Real.slogShiftCount`: minimal natural iterate count reducing `logBase b` into `(0, 1]`.
- `PaperLib.Real.globalSlogApprox`: piecewise global shift extension of a seed super-logarithm
  approximation on `(0, 1]` to all of `ℝ`.

## Main results

- `PaperLib.Real.tetrateNat_def`, `PaperLib.Real.tetrateNat_zero`,
  `PaperLib.Real.tetrateNat_succ`, `PaperLib.Real.tetrateNat_one`,
  `PaperLib.Real.tetrateNat_two_one`, `PaperLib.Real.tetrateNat_two_two`,
  `PaperLib.Real.tetrateNat_two_three`, `PaperLib.Real.tetrateNat_two_four`:
  natural-height tetration recursion laws, values at base `2`, monotonicity in base and height,
  continuity, and divergence to `+∞`.
- `PaperLib.Real.sroot_def`, `PaperLib.Real.bijOn_tetrateNat_Ici`,
  `PaperLib.Real.one_le_sroot`, `PaperLib.Real.tetrateNat_sroot`,
  `PaperLib.Real.sroot_tetrateNat`, `PaperLib.Real.tetrateNat_eq_iff_sroot_eq`:
  super-roots on `[1, ∞)` and exact inversion for `n ≥ 1`.
- `PaperLib.Real.isTetration_def`, `PaperLib.Real.isTetration_iff`,
  `PaperLib.Real.IsTetration.slog_one`, `PaperLib.Real.IsTetration.slog_zero`,
  `PaperLib.Real.IsTetration.slog_base`,
  `PaperLib.Real.IsTetration.tet_natCast_eq_tetrateNat`,
  `PaperLib.Real.IsTetration.slog_rpow`,
  `PaperLib.Real.IsTetration.isAbelConjugacyOn`,
  `PaperLib.Real.IsTetration.abelFracIterate_slog_eq_tet`,
  `PaperLib.Real.IsTetration.expIterate_comp_half`:
  consequences of the tetration axioms, induced Abel conjugacy, and exponential half-iterate.
- `PaperLib.Real.exists_pos_add_le_rpow`, `PaperLib.Real.logBase_def`,
  `PaperLib.Real.exists_iterate_logBase_mem_Ioc`, `PaperLib.Real.slogShiftCount_spec`,
  `PaperLib.Real.IsTetration.slog_eq_add_slogShiftCount`,
  `PaperLib.Real.IsTetration.slog_eq_slog_rpow_sub_one`,
  `PaperLib.Real.IsTetration.tet_eq_iterate_rpow_sub_ceil`,
  `PaperLib.Real.IsTetration.tet_eq_logBase_of_ceil_eq_neg_one`,
  `PaperLib.Real.IsTetration.tet_eq_logBase_iterate_rpow_ceil_add_one`,
  `PaperLib.Real.globalSlogApprox_def`,
  `PaperLib.Real.IsTetration.abs_globalSlogApprox_sub_slog_le`:
  strict base gap above $e^{1/e}$, terminating reduction of `logBase b` into $(0, 1]$,
  $\lceil y \rceil + (y - \lceil y \rceil)$ reconstruction, and uniform error propagation.
- `PaperLib.Real.exists_contDiff_isTetration`,
  `PaperLib.Real.exp_exp_neg_one_rpow_exp_one`,
  `PaperLib.Real.logBase_exp_exp_neg_one_exp_one`,
  `PaperLib.Real.not_isTetration_exp_exp_neg_one`:
  unconditional $C^\infty$ realization of `(tet, slog)` via `Real.smoothTransition` for every
  $b > e^{1/e}$, and boundary sharpness at $b = e^{1/e}$.

## References

- G. Szekeres, *Regular iteration of real and complex functions*, Acta Mathematica, 1958,
  DOI `10.1007/bf02559539`.
- I. N. Baker, *Permutable power series and regular iteration*, Journal of the Australian
  Mathematical Society, 1962, DOI `10.1017/s1446788700026884`.
- W. Paulsen, *Tetration for complex bases*, Advances in Computational Mathematics, 2018,
  DOI `10.1007/s10444-018-9615-7`.
- W. Rudin, *Real and Complex Analysis*, McGraw-Hill, 1987.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace PaperLib.Real

/-! ### 1. Natural Tetration and Super-Roots -/

section NaturalTetration

/-- Natural-height tetration `tetrateNat a n = a ↑↑ n` defined recursively by `a ↑↑ 0 = 1` and
`a ↑↑ (n + 1) = a ^ (a ↑↑ n)`. -/
noncomputable def tetrateNat (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => a ^ tetrateNat a n

/-- Definitional recursion equations for `PaperLib.Real.tetrateNat`. -/
theorem tetrateNat_def (a : ℝ) :
    tetrateNat a 0 = 1 ∧ ∀ n : ℕ, tetrateNat a (n + 1) = a ^ tetrateNat a n := by
  exact ⟨rfl, fun _ ↦ rfl⟩

@[simp]
theorem tetrateNat_zero (a : ℝ) : tetrateNat a 0 = 1 := by
  rfl

@[simp]
theorem tetrateNat_succ (a : ℝ) (n : ℕ) : tetrateNat a (n + 1) = a ^ tetrateNat a n := by
  rfl

theorem tetrateNat_one (a : ℝ) : tetrateNat a 1 = a := by
  rw [tetrateNat_succ, tetrateNat_zero, _root_.Real.rpow_one]

/-- Base-`2` tetration at height `1`: `tetrateNat 2 1 = 2`. -/
theorem tetrateNat_two_one : tetrateNat 2 1 = 2 := by rw [tetrateNat_one]

/-- Base-`2` tetration at height `2`: `tetrateNat 2 2 = 4`. -/
theorem tetrateNat_two_two : tetrateNat 2 2 = 4 := by
  rw [tetrateNat_succ, tetrateNat_one]
  norm_num

/-- Base-`2` tetration at height `3`: `tetrateNat 2 3 = 16`. -/
theorem tetrateNat_two_three : tetrateNat 2 3 = 16 := by
  rw [tetrateNat_succ, tetrateNat_two_two]
  norm_num

/-- Base-`2` tetration at height `4`: `tetrateNat 2 4 = 65536`. -/
theorem tetrateNat_two_four : tetrateNat 2 4 = 65536 := by
  rw [tetrateNat_succ, tetrateNat_two_three, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num,
    _root_.Real.rpow_natCast]
  norm_num

/-- Natural tetration is strictly positive for every positive base `a > 0`. -/
theorem tetrateNat_pos {a : ℝ} (ha : 0 < a) : ∀ n : ℕ, 0 < tetrateNat a n
  | 0 => one_pos
  | n + 1 => _root_.Real.rpow_pos_of_pos ha (tetrateNat a n)

/-- For `1 ≤ a`, `1 ≤ tetrateNat a n` for every `n : ℕ`. -/
theorem one_le_tetrateNat {a : ℝ} (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ tetrateNat a n
  | 0 => le_rfl
  | n + 1 => _root_.Real.one_le_rpow ha (zero_le_one.trans (one_le_tetrateNat ha n))

/-- For `1 < a` and `1 ≤ n`, `1 < tetrateNat a n`. -/
theorem one_lt_tetrateNat {a : ℝ} (ha : 1 < a) : ∀ {n : ℕ}, 1 ≤ n → 1 < tetrateNat a n
  | 1, _ => by simpa only [tetrateNat_one] using ha
  | n + 2, _ =>
    _root_.Real.one_lt_rpow ha (zero_lt_one.trans (one_lt_tetrateNat ha (Nat.le_add_left 1 n)))

/-- Natural tetration at base `1` is identically `1`. -/
@[simp]
theorem tetrateNat_one_base : ∀ n : ℕ, tetrateNat 1 n = 1
  | 0 => rfl
  | _ + 1 => by rw [tetrateNat_succ, _root_.Real.one_rpow]

/-- Monotonicity of `tetrateNat a` in the height `n` for `1 ≤ a`. -/
theorem tetrateNat_mono_right {a : ℝ} (ha : 1 ≤ a) : Monotone (tetrateNat a) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => simp only [tetrateNat_zero, tetrateNat_succ, _root_.Real.rpow_one, ha]
  | succ n ih => exact _root_.Real.rpow_le_rpow_of_exponent_le ha ih

/-- Strict monotonicity of `tetrateNat a` in the height `n` for `1 < a`. -/
theorem tetrateNat_strictMono_right {a : ℝ} (ha : 1 < a) : StrictMono (tetrateNat a) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  induction n with
  | zero => simp only [tetrateNat_zero, tetrateNat_succ, _root_.Real.rpow_one, ha]
  | succ n ih => exact _root_.Real.rpow_lt_rpow_of_exponent_lt ha ih

/-- Monotonicity of `a ↦ tetrateNat a n` in the base `a ∈ [1, ∞)`. -/
theorem tetrateNat_mono_left {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, tetrateNat a n ≤ tetrateNat b n
  | 0 => le_rfl
  | n + 1 => by
    have hna : 0 ≤ tetrateNat a n := zero_le_one.trans (one_le_tetrateNat ha n)
    have h1 : a ^ tetrateNat a n ≤ b ^ tetrateNat a n :=
      _root_.Real.rpow_le_rpow (zero_le_one.trans ha) hab hna
    have h2 : b ^ tetrateNat a n ≤ b ^ tetrateNat b n :=
      _root_.Real.rpow_le_rpow_of_exponent_le (ha.trans hab) (tetrateNat_mono_left ha hab n)
    exact h1.trans h2

/-- Strict monotonicity of `a ↦ tetrateNat a n` on `[1, ∞)` for `1 ≤ n`. -/
theorem tetrateNat_strictMonoOn_left {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun a ↦ tetrateNat a n) (Set.Ici 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    intro _ _ _ _ hab
    simpa only [zero_add, tetrateNat_one] using hab
  | succ k ih =>
    intro a ha b hb hab
    have hka : 0 < tetrateNat a (k + 1) := tetrateNat_pos (zero_lt_one.trans_le ha) (k + 1)
    have h1 : a ^ tetrateNat a (k + 1) < b ^ tetrateNat a (k + 1) :=
      _root_.Real.rpow_lt_rpow (zero_le_one.trans ha) hab hka
    have h2 : b ^ tetrateNat a (k + 1) ≤ b ^ tetrateNat b (k + 1) :=
      _root_.Real.rpow_le_rpow_of_exponent_le hb (ih ha hb hab).le
    exact h1.trans_le h2

/-- Continuity of `a ↦ tetrateNat a n` on `(0, ∞)`. -/
theorem continuousOn_tetrateNat :
    ∀ n : ℕ, ContinuousOn (fun a ↦ tetrateNat a n) (Set.Ioi 0)
  | 0 => continuousOn_const
  | n + 1 =>
    ContinuousOn.rpow continuousOn_id (continuousOn_tetrateNat n) fun _ ha ↦
      Or.inl (Set.mem_Ioi.mp ha).ne'

/-- Lower bound `a ≤ tetrateNat a n` for `1 ≤ a` and `1 ≤ n`. -/
theorem self_le_tetrateNat {a : ℝ} (ha : 1 ≤ a) {n : ℕ} (hn : 1 ≤ n) : a ≤ tetrateNat a n := by
  simpa only [tetrateNat_one] using tetrateNat_mono_right ha hn

/-- For `1 ≤ n`, `a ↦ tetrateNat a n` diverges to `+∞` as `a → +∞`. -/
theorem tendsto_tetrateNat_atTop {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (fun a ↦ tetrateNat a n) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono' Filter.atTop
    ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun _ ha ↦ self_le_tetrateNat ha hn)
    Filter.tendsto_id

/-- The **`n`-th super-root** `sroot n x`, defined as `Function.invFunOn (tetrateNat · n) [1, ∞) x`.
-/
noncomputable def sroot (n : ℕ) (x : ℝ) : ℝ :=
  Function.invFunOn (fun a ↦ tetrateNat a n) (Set.Ici 1) x

/-- Definitional equality for `PaperLib.Real.sroot`. -/
theorem sroot_def (n : ℕ) (x : ℝ) :
    sroot n x = Function.invFunOn (fun a ↦ tetrateNat a n) (Set.Ici 1) x := by
  rfl

/-- For `1 ≤ n`, `a ↦ tetrateNat a n` is a bijection `[1, ∞) → [1, ∞)`. -/
theorem bijOn_tetrateNat_Ici {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn (fun a ↦ tetrateNat a n) (Set.Ici 1) (Set.Ici 1) := by
  refine ⟨fun a ha ↦ one_le_tetrateNat ha n, (tetrateNat_strictMonoOn_left hn).injOn, ?_⟩
  have hcont : ContinuousOn (fun a ↦ tetrateNat a n) (Set.Ici 1) :=
    (continuousOn_tetrateNat n).mono (Set.Ici_subset_Ioi.mpr zero_lt_one)
  have hiv := intermediate_value_Ici hcont (tendsto_tetrateNat_atTop hn)
  rw [tetrateNat_one_base] at hiv
  exact fun x hx ↦ hiv hx

/-- For `1 ≤ n` and `1 ≤ x`, `1 ≤ sroot n x`. -/
theorem one_le_sroot {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 1 ≤ x) : 1 ≤ sroot n x :=
  (bijOn_tetrateNat_Ici hn).surjOn.mapsTo_invFunOn hx

/-- Right inverse property for `sroot`: `tetrateNat (sroot n x) n = x` when `1 ≤ n` and `1 ≤ x`.
-/
theorem tetrateNat_sroot {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 1 ≤ x) :
    tetrateNat (sroot n x) n = x :=
  (bijOn_tetrateNat_Ici hn).surjOn.rightInvOn_invFunOn hx

/-- Left inverse property for `sroot`: `sroot n (tetrateNat a n) = a` when `1 ≤ n` and `1 ≤ a`. -/
theorem sroot_tetrateNat {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 1 ≤ a) :
    sroot n (tetrateNat a n) = a :=
  (bijOn_tetrateNat_Ici hn).injOn.leftInvOn_invFunOn ha

/-- Exact equivalence `tetrateNat a n = x ↔ sroot n x = a` for `1 ≤ n`, `1 ≤ a`, and `1 ≤ x`. -/
theorem tetrateNat_eq_iff_sroot_eq {n : ℕ} (hn : 1 ≤ n) {a x : ℝ} (ha : 1 ≤ a) (hx : 1 ≤ x) :
    tetrateNat a n = x ↔ sroot n x = a := by
  refine ⟨fun h ↦ h ▸ sroot_tetrateNat hn ha, fun h ↦ h ▸ tetrateNat_sroot hn hx⟩

end NaturalTetration

/-! ### 2. Axiomatic Tetration and Super-Logarithm -/

section AxiomaticTetration

/-- A pair `(tet, slog)` is a **real tetration / super-logarithm pair** for base `b` if `1 < b`,
`tet` maps `(-2, ∞)` bijectively onto `ℝ`, `slog` is its two-sided inverse (`(-2, ∞) ↔ ℝ`),
`tet 0 = 1`, and `tet (y + 1) = b ^ tet y` for all `y > -2`. -/
@[expose]
def IsTetration (b : ℝ) (tet slog : ℝ → ℝ) : Prop :=
  1 < b ∧ Set.BijOn tet (Set.Ioi (-2)) Set.univ ∧
    (∀ y ∈ Set.Ioi (-2), slog (tet y) = y) ∧ (∀ z : ℝ, tet (slog z) = z) ∧
    tet 0 = 1 ∧ (∀ y ∈ Set.Ioi (-2), tet (y + 1) = b ^ tet y)

/-- Definitional equality for `PaperLib.Real.IsTetration`. -/
theorem isTetration_def (b : ℝ) (tet slog : ℝ → ℝ) :
    IsTetration b tet slog =
      (1 < b ∧ Set.BijOn tet (Set.Ioi (-2)) Set.univ ∧
        (∀ y ∈ Set.Ioi (-2), slog (tet y) = y) ∧ (∀ z : ℝ, tet (slog z) = z) ∧
        tet 0 = 1 ∧ (∀ y ∈ Set.Ioi (-2), tet (y + 1) = b ^ tet y)) :=
  rfl

/-- Characterization of `PaperLib.Real.IsTetration`. -/
@[grind =]
theorem isTetration_iff {b : ℝ} {tet slog : ℝ → ℝ} :
    IsTetration b tet slog ↔
      1 < b ∧ Set.BijOn tet (Set.Ioi (-2)) Set.univ ∧
        (∀ y ∈ Set.Ioi (-2), slog (tet y) = y) ∧ (∀ z : ℝ, tet (slog z) = z) ∧
        tet 0 = 1 ∧ (∀ y ∈ Set.Ioi (-2), tet (y + 1) = b ^ tet y) :=
  Iff.rfl

namespace IsTetration

variable {b : ℝ} {tet slog : ℝ → ℝ}

/-- Base condition `1 < b` extracted from `IsTetration b tet slog`. -/
theorem one_lt_base (h : IsTetration b tet slog) : 1 < b := h.1

/-- Bijectivity of `tet` from `(-2, ∞)` onto `ℝ`. -/
theorem bijOn_tet (h : IsTetration b tet slog) : Set.BijOn tet (Set.Ioi (-2)) Set.univ := h.2.1

/-- Left inverse identity `slog (tet y) = y` for `y > -2`. -/
theorem slog_tet (h : IsTetration b tet slog) {y : ℝ} (hy : y ∈ Set.Ioi (-2)) :
    slog (tet y) = y :=
  h.2.2.1 y hy

/-- Right inverse identity `tet (slog z) = z` for all `z : ℝ`. -/
theorem tet_slog (h : IsTetration b tet slog) (z : ℝ) : tet (slog z) = z :=
  h.2.2.2.1 z

/-- Normalization `tet 0 = 1`. -/
theorem tet_zero (h : IsTetration b tet slog) : tet 0 = 1 :=
  h.2.2.2.2.1

/-- Functional shift equation `tet (y + 1) = b ^ tet y` for `y > -2`. -/
theorem tet_add_one (h : IsTetration b tet slog) {y : ℝ} (hy : y ∈ Set.Ioi (-2)) :
    tet (y + 1) = b ^ tet y :=
  h.2.2.2.2.2 y hy

/-- Every `z : ℝ` satisfies `slog z ∈ Set.Ioi (-2)`. -/
theorem slog_mem (h : IsTetration b tet slog) (z : ℝ) : slog z ∈ Set.Ioi (-2) := by
  obtain ⟨y, hy, hyz⟩ := h.bijOn_tet.surjOn (Set.mem_univ z)
  rw [← hyz, h.slog_tet hy]
  exact hy

/-- Value `slog 1 = 0`. -/
theorem slog_one (h : IsTetration b tet slog) : slog 1 = 0 := by
  rw [← h.tet_zero]
  exact h.slog_tet (by norm_num)

/-- Value `tet (-1) = 0`. -/
theorem tet_neg_one (h : IsTetration b tet slog) : tet (-1) = 0 := by
  have hm1 : (-1 : ℝ) ∈ Set.Ioi (-2) := by norm_num
  have h0 := h.tet_add_one hm1
  rw [neg_add_cancel, h.tet_zero] at h0
  have hb0 : 0 < b := lt_trans zero_lt_one h.one_lt_base
  have h1 : b ^ (0 : ℝ) = b ^ tet (-1) := (_root_.Real.rpow_zero b).trans h0
  exact ((_root_.Real.rpow_right_inj hb0 h.one_lt_base.ne').mp h1).symm

/-- Value `slog 0 = -1`. -/
theorem slog_zero (h : IsTetration b tet slog) : slog 0 = -1 := by
  rw [← h.tet_neg_one]
  exact h.slog_tet (by norm_num)

/-- Value `tet 1 = b`. -/
theorem tet_one (h : IsTetration b tet slog) : tet 1 = b := by
  have h01 := h.tet_add_one (by norm_num : (0 : ℝ) ∈ Set.Ioi (-2))
  simpa only [zero_add, h.tet_zero, _root_.Real.rpow_one] using h01

/-- Value `slog b = 1`. -/
theorem slog_base (h : IsTetration b tet slog) : slog b = 1 := by
  rw [← h.tet_one]
  exact h.slog_tet (by norm_num)

/-- Agreement of `tet` at natural numbers with `tetrateNat b`: `tet n = tetrateNat b n`. -/
theorem tet_natCast_eq_tetrateNat (h : IsTetration b tet slog) :
    ∀ n : ℕ, tet n = tetrateNat b n
  | 0 => by simpa only [Nat.cast_zero, tetrateNat_zero] using h.tet_zero
  | n + 1 => by
    have hn : (n : ℝ) ∈ Set.Ioi (-2) := by
      rw [Set.mem_Ioi]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_add, Nat.cast_one, h.tet_add_one hn, h.tet_natCast_eq_tetrateNat n,
      tetrateNat_succ]

/-- Abel functional equation for the super-logarithm: `slog (b ^ z) = slog z + 1` for all `z`. -/
theorem slog_rpow (h : IsTetration b tet slog) (z : ℝ) : slog (b ^ z) = slog z + 1 := by
  have hz : slog z ∈ Set.Ioi (-2) := h.slog_mem z
  have hz1 : slog z + 1 ∈ Set.Ioi (-2) := by
    rw [Set.mem_Ioi] at hz ⊢
    linarith
  have htet : tet (slog z + 1) = b ^ z := by
    rw [h.tet_add_one hz, h.tet_slog z]
  rw [← htet]
  exact h.slog_tet hz1

/-- Every `IsTetration b tet slog` pair realizes an Abel conjugacy for `z ↦ b ^ z` via `slog` on
`Set.univ` with coordinate image `Set.Ioi (-2)`. -/
theorem isAbelConjugacyOn (h : IsTetration b tet slog) :
    PaperLib.Dynamics.IsAbelConjugacyOn (fun z ↦ b ^ z) slog Set.univ (Set.Ioi (-2)) := by
  refine ⟨Set.mapsTo_univ _ _, ⟨fun z _ ↦ h.slog_mem z, ?_, ?_⟩, fun t ht ↦ ?_, fun z _ ↦
    h.slog_rpow z⟩
  · intro z₁ _ z₂ _ h12
    have htet := congrArg tet h12
    simpa only [h.tet_slog] using htet
  · intro y hy
    exact ⟨tet y, Set.mem_univ _, h.slog_tet hy⟩
  · rw [Set.mem_Ioi] at ht ⊢
    linarith

/-- Expressing fractional iterates of `z ↦ b ^ z` via `tet` and `slog` whenever `slog x + t > -2`.
-/
theorem abelFracIterate_slog_eq_tet (h : IsTetration b tet slog) {x t : ℝ}
    (ht : slog x + t ∈ Set.Ioi (-2)) :
    PaperLib.Dynamics.abelFracIterate slog Set.univ t x = tet (slog x + t) :=
  PaperLib.Dynamics.abelFracIterate_eq_of_eq h.isAbelConjugacyOn.injOn (Set.mem_univ _)
    (h.slog_tet ht)

/-- Exponential half-iterate identity: `tet (slog (tet (slog x + 1 / 2)) + 1 / 2) = b ^ x` for
all `x : ℝ`. -/
theorem expIterate_comp_half (h : IsTetration b tet slog) (x : ℝ) :
    tet (slog (tet (slog x + 1 / 2)) + 1 / 2) = b ^ x := by
  have hx : slog x ∈ Set.Ioi (-2) := h.slog_mem x
  have h1 : slog x + 1 / 2 ∈ Set.Ioi (-2) := by
    rw [Set.mem_Ioi] at hx ⊢
    linarith
  rw [h.slog_tet h1]
  have h2 : slog x + 1 / 2 + 1 / 2 = slog x + 1 := by ring
  rw [h2, h.tet_add_one hx, h.tet_slog x]

end IsTetration

end AxiomaticTetration

/-! ### 3. Base-$e^{1/e}$ Threshold, `logBase`, `slogShiftCount`, and Global Shift -/

section GlobalShift

/-- Uniform positive gap above the identity for bases `b > exp (exp (-1))`:
there exists `δ > 0` such that `x + δ ≤ b ^ x` for every `x : ℝ`. -/
theorem exists_pos_add_le_rpow {b : ℝ} (hb : _root_.Real.exp (_root_.Real.exp (-1)) < b) :
    ∃ δ > 0, ∀ x : ℝ, x + δ ≤ b ^ x := by
  have hb1 : 1 < b := (_root_.Real.one_lt_exp_iff.mpr (_root_.Real.exp_pos (-1))).trans hb
  have hlam_gt : _root_.Real.exp (-1) < _root_.Real.log b := by
    rw [← _root_.Real.log_exp (_root_.Real.exp (-1))]
    exact _root_.Real.log_lt_log (_root_.Real.exp_pos _) hb
  have hlam_pos : 0 < _root_.Real.log b := (_root_.Real.exp_pos (-1)).trans hlam_gt
  have hlog_lam : -1 < _root_.Real.log (_root_.Real.log b) := by
    rw [← _root_.Real.log_exp (-1)]
    exact _root_.Real.log_lt_log (_root_.Real.exp_pos (-1)) hlam_gt
  refine ⟨(1 + _root_.Real.log (_root_.Real.log b)) / _root_.Real.log b,
    div_pos (by linarith) hlam_pos, fun x ↦ ?_⟩
  have hexp : _root_.Real.log b * x + _root_.Real.log (_root_.Real.log b) + 1 ≤
      _root_.Real.exp (_root_.Real.log b * x + _root_.Real.log (_root_.Real.log b)) :=
    _root_.Real.add_one_le_exp (_root_.Real.log b * x + _root_.Real.log (_root_.Real.log b))
  have hrhs : _root_.Real.exp (_root_.Real.log b * x + _root_.Real.log (_root_.Real.log b)) =
    _root_.Real.log b * b ^ x := by
    rw [_root_.Real.exp_add, _root_.Real.exp_log hlam_pos,
      _root_.Real.rpow_def_of_pos (lt_trans zero_lt_one hb1),
      mul_comm]
  rw [hrhs] at hexp
  have hdiv := div_le_div_of_nonneg_right hexp hlam_pos.le
  have hsimp1 : (_root_.Real.log b * x + _root_.Real.log (_root_.Real.log b) +
    1) / _root_.Real.log b =
      x + (1 + _root_.Real.log (_root_.Real.log b)) / _root_.Real.log b := by
    field_simp
    ring
  have hsimp2 : (_root_.Real.log b * b ^ x) / _root_.Real.log b = b ^ x :=
    mul_div_cancel_left₀ (b ^ x) hlam_pos.ne'
  rwa [hsimp1, hsimp2] at hdiv

/-- Base-`b` logarithm `logBase b z = Real.log z / Real.log b`. -/
noncomputable def logBase (b z : ℝ) : ℝ :=
  _root_.Real.log z / _root_.Real.log b

/-- Definitional equality for `PaperLib.Real.logBase`. -/
theorem logBase_def (b z : ℝ) : logBase b z = _root_.Real.log z / _root_.Real.log b := by
  rfl

/-- Left inverse identity `logBase b (b ^ x) = x` for `0 < b` and `b ≠ 1`. -/
theorem logBase_rpow {b : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) (x : ℝ) :
    logBase b (b ^ x) = x := by
  rw [logBase_def, _root_.Real.log_rpow hb0]
  exact mul_div_cancel_right₀ x (_root_.Real.log_ne_zero_of_pos_of_ne_one hb0 hb1)

/-- Right inverse identity `b ^ logBase b z = z` for `0 < b`, `b ≠ 1`, and `0 < z`. -/
theorem rpow_logBase {b z : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) (hz : 0 < z) :
    b ^ logBase b z = z := by
  rw [logBase_def, _root_.Real.rpow_def_of_pos hb0, mul_div_cancel₀ _
    (_root_.Real.log_ne_zero_of_pos_of_ne_one hb0 hb1), _root_.Real.exp_log hz]

@[simp]
theorem logBase_one (b : ℝ) : logBase b 1 = 0 := by
  rw [logBase_def, _root_.Real.log_one, zero_div]

@[simp]
theorem logBase_self {b : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) : logBase b b = 1 :=
  div_self (_root_.Real.log_ne_zero_of_pos_of_ne_one hb0 hb1)

/-- Strict positivity of `logBase b z` when `1 < b` and `1 < z`. -/
theorem logBase_pos {b z : ℝ} (hb : 1 < b) (hz : 1 < z) : 0 < logBase b z :=
  div_pos (_root_.Real.log_pos hz) (_root_.Real.log_pos hb)

/-- Strict contraction gap for `logBase b` when `Real.exp (Real.exp (-1)) < b`:
there exists `δ > 0` such that `logBase b z + δ ≤ z` for all `z > 0`. -/
theorem logBase_add_le_self {b : ℝ} (hb : _root_.Real.exp (_root_.Real.exp (-1)) < b) :
    ∃ δ > 0, ∀ {z : ℝ}, 0 < z → logBase b z + δ ≤ z := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_add_le_rpow hb
  have hb1 : 1 < b := (_root_.Real.one_lt_exp_iff.mpr (_root_.Real.exp_pos (-1))).trans hb
  refine ⟨δ, hδ_pos, fun {z} hz ↦ ?_⟩
  have h := hδ (logBase b z)
  rwa [rpow_logBase (lt_trans zero_lt_one hb1) hb1.ne' hz] at h

/-- Termination of iterating `logBase b` into `Set.Ioc 0 1` for `z > 1` when
`_root_.Real.exp (_root_.Real.exp (-1)) < b`. -/
theorem exists_iterate_logBase_mem_Ioc {b z : ℝ} (hb : _root_.Real.exp (_root_.Real.exp (-1)) < b)
    (hz : 1 < z) :
    ∃ n : ℕ, 0 < n ∧ (logBase b)^[n] z ∈ Set.Ioc 0 1 ∧ ∀ k < n, 1 < (logBase b)^[k] z := by
  classical
  have hb1 : 1 < b := (_root_.Real.one_lt_exp_iff.mpr (_root_.Real.exp_pos (-1))).trans hb
  obtain ⟨δ, hδ_pos, hδ⟩ := logBase_add_le_self hb
  have hbound : ∀ k : ℕ, (∀ j < k, 1 < (logBase b)^[j] z) →
      (logBase b)^[k] z + k * δ ≤ z := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : ∀ j < k, 1 < (logBase b)^[j] z := fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
      have hpos_k : 0 < (logBase b)^[k] z := lt_trans zero_lt_one (hk k (Nat.lt_succ_self k))
      have hstep : (logBase b)^[k + 1] z + δ ≤ (logBase b)^[k] z := by
        rw [Function.iterate_succ_apply']
        exact hδ hpos_k
      have ihk := ih hk'
      push_cast
      linarith
  have hex_le : ∃ n : ℕ, (logBase b)^[n] z ≤ 1 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨N, hN⟩ := exists_nat_gt (z / δ)
    have hlt := hbound N fun j _ ↦ hnone j
    have h1lt := hnone N
    have hNδ : z < N * δ := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  set n := Nat.find hex_le
  have hn_le : (logBase b)^[n] z ≤ 1 := Nat.find_spec hex_le
  have hn_min : ∀ k < n, 1 < (logBase b)^[k] z := fun k hk ↦
    lt_of_not_ge (Nat.find_min hex_le hk)
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exfalso
      have h0le : (logBase b)^[0] z ≤ 1 := h0 ▸ hn_le
      simp only [Function.iterate_zero, id_eq] at h0le
      linarith
    · exact hpos
  have hn_prev : 1 < (logBase b)^[n - 1] z := hn_min (n - 1) (Nat.sub_lt hn_pos Nat.one_pos)
  have hmem_pos : 0 < (logBase b)^[n] z := by
    have hsucc : (n - 1).succ = n := by omega
    rw [← hsucc, Function.iterate_succ_apply']
    exact logBase_pos hb1 hn_prev
  exact ⟨n, hn_pos, ⟨hmem_pos, hn_le⟩, hn_min⟩

/-- For `z > 1`, the least iterate count `n : ℕ` with `(logBase b)^[n] z ∈ Set.Ioc 0 1`
(returning `0` when `z ≤ 1` or when no such iterate exists). -/
noncomputable def slogShiftCount (b z : ℝ) : ℕ := by
  classical
  exact if 1 < z then
    if h : ∃ n : ℕ, (logBase b)^[n] z ∈ Set.Ioc 0 1 then Nat.find h else 0
  else 0

/-- For `z ≤ 1`, `slogShiftCount b z = 0`. -/
@[simp]
theorem slogShiftCount_eq_zero_of_le_one {b z : ℝ} (hz : z ≤ 1) : slogShiftCount b z = 0 := by
  classical
  exact ite_eq_right (not_lt_of_ge hz)

/-- For `b > exp (exp (-1))` and `z > 1`, `0 < slogShiftCount b z`. -/
theorem slogShiftCount_pos {b z : ℝ} (hb : _root_.Real.exp (_root_.Real.exp (-1)) < b) (hz : 1 < z)
    :
    0 < slogShiftCount b z := by
  classical
  obtain ⟨n, _, hn_mem, _⟩ := exists_iterate_logBase_mem_Ioc hb hz
  have hex : ∃ m : ℕ, (logBase b)^[m] z ∈ Set.Ioc 0 1 := ⟨n, hn_mem⟩
  have hspec : slogShiftCount b z = Nat.find hex := (ite_eq_left hz).trans (dite_eq_left hex)
  rw [hspec]
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · exfalso
    have h0mem : (logBase b)^[0] z ∈ Set.Ioc 0 1 := h0 ▸ Nat.find_spec hex
    simp only [Function.iterate_zero, id_eq, Set.mem_Ioc] at h0mem
    linarith
  · exact hpos

/-- For `b > exp (exp (-1))` and `z > 0`, `(logBase b)^[slogShiftCount b z] z ∈ Set.Ioc 0 1`. -/
theorem iterate_logBase_slogShiftCount_mem_Ioc {b z : ℝ}
    (hb : _root_.Real.exp (_root_.Real.exp (-1)) < b)
    (hz : 0 < z) : (logBase b)^[slogShiftCount b z] z ∈ Set.Ioc 0 1 := by
  classical
  rcases le_or_gt z 1 with hz1 | hz1
  · rw [slogShiftCount_eq_zero_of_le_one hz1]
    exact ⟨hz, hz1⟩
  · obtain ⟨n, _, hn_mem, _⟩ := exists_iterate_logBase_mem_Ioc hb hz1
    have hex : ∃ m : ℕ, (logBase b)^[m] z ∈ Set.Ioc 0 1 := ⟨n, hn_mem⟩
    have hspec : slogShiftCount b z = Nat.find hex := (ite_eq_left hz1).trans (dite_eq_left hex)
    rw [hspec]
    exact Nat.find_spec hex

/-- Before reaching `slogShiftCount b z`, every iterate `(logBase b)^[k] z` strictly exceeds `1`.
-/
theorem one_lt_iterate_logBase_of_lt_slogShiftCount {b z : ℝ}
    (hb : _root_.Real.exp (_root_.Real.exp (-1)) < b) {k : ℕ} (hk : k < slogShiftCount b z) :
    1 < (logBase b)^[k] z := by
  classical
  rcases le_or_gt z 1 with hz1 | hz1
  · rw [slogShiftCount_eq_zero_of_le_one hz1] at hk
    exact (Nat.not_lt_zero k hk).elim
  · obtain ⟨n, _, hn_mem, hn_min⟩ := exists_iterate_logBase_mem_Ioc hb hz1
    have hex : ∃ m : ℕ, (logBase b)^[m] z ∈ Set.Ioc 0 1 := ⟨n, hn_mem⟩
    have hspec : slogShiftCount b z = Nat.find hex := (ite_eq_left hz1).trans (dite_eq_left hex)
    have hk' : k < n := hk.trans_le (hspec ▸ Nat.find_le hn_mem)
    exact hn_min k hk'

/-- Characterization of `PaperLib.Real.slogShiftCount b z` for `b > exp (exp (-1))` and `z > 1`:
`0 < slogShiftCount b z`, `(logBase b)^[slogShiftCount b z] z ∈ Set.Ioc 0 1`, and every earlier
iterate strictly exceeds `1`. -/
theorem slogShiftCount_spec {b z : ℝ} (hb : _root_.Real.exp (_root_.Real.exp (-1)) < b) (hz : 1 < z)
    :
    0 < slogShiftCount b z ∧
      (logBase b)^[slogShiftCount b z] z ∈ Set.Ioc 0 1 ∧
      ∀ k < slogShiftCount b z, 1 < (logBase b)^[k] z :=
  ⟨slogShiftCount_pos hb hz, iterate_logBase_slogShiftCount_mem_Ioc hb (lt_trans zero_lt_one hz),
    fun _ hk ↦ one_lt_iterate_logBase_of_lt_slogShiftCount hb hk⟩

namespace IsTetration

variable {b : ℝ} {tet slog : ℝ → ℝ}

/-- Every `y > -1` maps to a strictly positive value under `tet`. -/
theorem tet_pos_of_gt_neg_one (h : IsTetration b tet slog) {y : ℝ} (hy : -1 < y) : 0 < tet y := by
  have hy1 : y - 1 ∈ Set.Ioi (-2) := by
    rw [Set.mem_Ioi]
    linarith
  have heq : tet y = b ^ tet (y - 1) := by
    simpa only [sub_add_cancel] using h.tet_add_one hy1
  rw [heq]
  exact _root_.Real.rpow_pos_of_pos (lt_trans zero_lt_one h.one_lt_base) _

/-- Every nonpositive argument `z ≤ 0` satisfies `slog z ≤ -1`. -/
theorem slog_le_neg_one_of_nonpos (h : IsTetration b tet slog) {z : ℝ} (hz : z ≤ 0) :
    slog z ≤ -1 := by
  by_contra hlt
  push Not at hlt
  have hpos := h.tet_pos_of_gt_neg_one hlt
  rw [h.tet_slog] at hpos
  linarith

/-- Every `u ∈ Set.Ioc 0 1` satisfies `slog u ∈ Set.Ioc (-1) 0`. -/
theorem slog_mem_Ioc_of_mem_Ioc (h : IsTetration b tet slog) {u : ℝ} (hu : u ∈ Set.Ioc 0 1) :
    slog u ∈ Set.Ioc (-1) 0 := by
  have hb0 : 0 < b := lt_trans zero_lt_one h.one_lt_base
  set x : ℝ := logBase b u
  have hx_nonpos : x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (_root_.Real.log_nonpos hu.1.le hu.2)
      (_root_.Real.log_pos h.one_lt_base).le
  have hx_eq : b ^ x = u := rpow_logBase hb0 h.one_lt_base.ne' hu.1
  have hsx_le : slog x ≤ -1 := h.slog_le_neg_one_of_nonpos hx_nonpos
  have hsx_gt : -2 < slog x := h.slog_mem x
  have hsu : slog u = slog x + 1 := by
    rw [← hx_eq, h.slog_rpow]
  rw [Set.mem_Ioc]
  constructor <;> linarith

/-- Exact shift identity for `z > 1`:
`slog z = slog ((logBase b)^[slogShiftCount b z] z) + slogShiftCount b z`. -/
theorem slog_eq_add_slogShiftCount (h : IsTetration b tet slog)
    (hb : _root_.Real.exp (_root_.Real.exp (-1)) < b) {z : ℝ} (hz : 1 < z) :
    slog z = slog ((logBase b)^[slogShiftCount b z] z) + slogShiftCount b z := by
  have hb0 : 0 < b := lt_trans zero_lt_one h.one_lt_base
  have hstep : ∀ k : ℕ, k ≤ slogShiftCount b z →
      0 < (logBase b)^[k] z ∧ slog z = slog ((logBase b)^[k] z) + k := by
    intro k hk
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, add_zero]
      exact ⟨lt_trans zero_lt_one hz, trivial⟩
    | succ k ih =>
      have hk_lt : k < slogShiftCount b z := Nat.lt_of_succ_le hk
      have ihk := ih hk_lt.le
      have hk1_pos : 0 < (logBase b)^[k + 1] z := by
        rcases eq_or_lt_of_le hk with heq | hlt
        · rw [heq]
          exact (iterate_logBase_slogShiftCount_mem_Ioc hb (lt_trans zero_lt_one hz)).1
        · exact lt_trans zero_lt_one (one_lt_iterate_logBase_of_lt_slogShiftCount hb hlt)
      have hpow : b ^ ((logBase b)^[k + 1] z) = (logBase b)^[k] z := by
        rw [Function.iterate_succ_apply']
        exact rpow_logBase hb0 h.one_lt_base.ne' ihk.1
      have hs : slog ((logBase b)^[k] z) = slog ((logBase b)^[k + 1] z) + 1 := by
        rw [← hpow, h.slog_rpow]
      refine ⟨hk1_pos, ?_⟩
      rw [ihk.2, hs, Nat.cast_add, Nat.cast_one]
      ring
  exact (hstep (slogShiftCount b z) le_rfl).2

/-- Exact shift identity for `z ≤ 0`: `slog z = slog (b ^ z) - 1` with `b ^ z ∈ Set.Ioc 0 1`. -/
theorem slog_eq_slog_rpow_sub_one (h : IsTetration b tet slog) {z : ℝ} (hz : z ≤ 0) :
    slog z = slog (b ^ z) - 1 ∧ b ^ z ∈ Set.Ioc 0 1 := by
  have hb0 : 0 < b := lt_trans zero_lt_one h.one_lt_base
  refine ⟨?_, _root_.Real.rpow_pos_of_pos hb0 z,
    _root_.Real.rpow_le_one_of_one_le_of_nonpos h.one_lt_base.le hz⟩
  rw [h.slog_rpow]
  ring

end IsTetration

/-- Fractional remainder `y - ⌈y⌉` always lies in `Set.Ioc (-1) 0`. -/
theorem sub_ceil_mem_Ioc (y : ℝ) : y - (⌈y⌉ : ℝ) ∈ Set.Ioc (-1) 0 := by
  have h1 : (⌈y⌉ : ℝ) < y + 1 := Int.ceil_lt_add_one y
  have h2 : y ≤ (⌈y⌉ : ℝ) := Int.le_ceil y
  exact ⟨by linarith, by linarith⟩

/-- Any `y > -2` satisfies `-1 ≤ ⌈y⌉`. -/
theorem neg_one_le_ceil_of_gt_neg_two {y : ℝ} (hy : -2 < y) : (-1 : ℤ) ≤ ⌈y⌉ := by
  have hlt : ((-2 : ℤ) : ℝ) < (⌈y⌉ : ℝ) := by
    push_cast
    exact hy.trans_le (Int.le_ceil y)
  have hlt' : (-2 : ℤ) < ⌈y⌉ := Int.cast_lt.mp hlt
  omega

namespace IsTetration

variable {b : ℝ} {tet slog : ℝ → ℝ}

/-- Iterated exponential shift of `tet`: `tet (r + n) = (fun x ↦ b ^ x)^[n] (tet r)` for
`r > -2` and `n : ℕ`. -/
theorem tet_add_natCast (h : IsTetration b tet slog) {r : ℝ} (hr : r ∈ Set.Ioi (-2)) :
    ∀ n : ℕ, tet (r + n) = (fun x ↦ b ^ x)^[n] (tet r)
  | 0 => by simp only [Nat.cast_zero, add_zero, Function.iterate_zero, id_eq]
  | n + 1 => by
    have hrn : r + n ∈ Set.Ioi (-2) := by
      rw [Set.mem_Ioi] at hr ⊢
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, h.tet_add_one hrn, h.tet_add_natCast hr n,
      Function.iterate_succ_apply']

/-- Reconstruction of `tet y` from `y = ⌈y⌉ + (y - ⌈y⌉)` when `0 ≤ ⌈y⌉`. -/
theorem tet_eq_iterate_rpow_sub_ceil (h : IsTetration b tet slog) {y : ℝ} (hy : 0 ≤ ⌈y⌉) :
    tet y = (fun x ↦ b ^ x)^[Int.toNat ⌈y⌉] (tet (y - ⌈y⌉)) := by
  have hr : y - (⌈y⌉ : ℝ) ∈ Set.Ioi (-2) := by
    rw [Set.mem_Ioi]
    linarith [(sub_ceil_mem_Ioc y).1]
  have hnat : ((Int.toNat ⌈y⌉ : ℕ) : ℝ) = (⌈y⌉ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hy
  have hy_eq : y = (y - (⌈y⌉ : ℝ)) + (Int.toNat ⌈y⌉ : ℕ) := by
    rw [hnat]
    ring
  conv_lhs => rw [hy_eq]
  exact h.tet_add_natCast hr (Int.toNat ⌈y⌉)

/-- Reconstruction of `tet y` when `-2 < y` and `⌈y⌉ = -1`. -/
theorem tet_eq_logBase_of_ceil_eq_neg_one (h : IsTetration b tet slog) {y : ℝ}
    (hy : y ∈ Set.Ioi (-2)) (hceil : ⌈y⌉ = -1) :
    tet y = logBase b (tet (y - ⌈y⌉)) := by
  have hy_eq : y - (⌈y⌉ : ℝ) = y + 1 := by
    rw [hceil]
    push_cast
    ring
  rw [hy_eq, h.tet_add_one hy]
  exact (logBase_rpow (lt_trans zero_lt_one h.one_lt_base) h.one_lt_base.ne' _).symm

/-- Unified `y = ⌈y⌉ + (y - ⌈y⌉)` tetration reconstruction for all `y > -2`:
`tet y = logBase b ((fun x ↦ b ^ x)^[(⌈y⌉ + 1).toNat] (tet (y - ⌈y⌉)))`. -/
theorem tet_eq_logBase_iterate_rpow_ceil_add_one (h : IsTetration b tet slog) {y : ℝ}
    (hy : y ∈ Set.Ioi (-2)) :
    tet y = logBase b ((fun x ↦ b ^ x)^[Int.toNat (⌈y⌉ + 1)] (tet (y - ⌈y⌉))) := by
  have hm1 : (-1 : ℤ) ≤ ⌈y⌉ := neg_one_le_ceil_of_gt_neg_two hy
  have hnn : 0 ≤ ⌈y⌉ + 1 := by omega
  have hnat : ((Int.toNat (⌈y⌉ + 1) : ℕ) : ℝ) = (⌈y⌉ : ℝ) + 1 := by
    have h' : ((Int.toNat (⌈y⌉ + 1) : ℕ) : ℤ) = ⌈y⌉ + 1 := Int.toNat_of_nonneg hnn
    exact_mod_cast h'
  have hr : y - (⌈y⌉ : ℝ) ∈ Set.Ioi (-2) := by
    rw [Set.mem_Ioi]
    linarith [(sub_ceil_mem_Ioc y).1]
  have hy_eq : y + 1 = (y - (⌈y⌉ : ℝ)) + (Int.toNat (⌈y⌉ + 1) : ℕ) := by
    rw [hnat]
    ring
  rw [← h.tet_add_natCast hr (Int.toNat (⌈y⌉ + 1)), ← hy_eq, h.tet_add_one hy]
  exact (logBase_rpow (lt_trans zero_lt_one h.one_lt_base) h.one_lt_base.ne' _).symm

end IsTetration

/-- Global extension of a seed super-logarithm approximation `S : ℝ → ℝ` from `(0, 1]` to all
of `ℝ`: uses `S (b ^ z) - 1` for `z ≤ 0`, `S z` on `(0, 1]`, and
`S ((logBase b)^[slogShiftCount b z] z) + slogShiftCount b z` for `z > 1`. -/
noncomputable def globalSlogApprox (b : ℝ) (S : ℝ → ℝ) (z : ℝ) : ℝ :=
  if z ≤ 0 then S (b ^ z) - 1
  else if z ≤ 1 then S z
  else S ((logBase b)^[slogShiftCount b z] z) + slogShiftCount b z

/-- Definitional equality for `PaperLib.Real.globalSlogApprox`. -/
theorem globalSlogApprox_def (b : ℝ) (S : ℝ → ℝ) (z : ℝ) :
    globalSlogApprox b S z =
      if z ≤ 0 then S (b ^ z) - 1
      else if z ≤ 1 then S z
      else S ((logBase b)^[slogShiftCount b z] z) + slogShiftCount b z := by
  rfl

@[simp]
theorem globalSlogApprox_le_zero (b : ℝ) (S : ℝ → ℝ) {z : ℝ} (hz : z ≤ 0) :
    globalSlogApprox b S z = S (b ^ z) - 1 :=
  ite_eq_left hz

@[simp]
theorem globalSlogApprox_mem_Ioc (b : ℝ) (S : ℝ → ℝ) {z : ℝ} (hz : z ∈ Set.Ioc 0 1) :
    globalSlogApprox b S z = S z := by
  rw [globalSlogApprox_def, ite_eq_right (not_le_of_gt hz.1), ite_eq_left hz.2]

@[simp]
theorem globalSlogApprox_one_lt (b : ℝ) (S : ℝ → ℝ) {z : ℝ} (hz : 1 < z) :
    globalSlogApprox b S z = S ((logBase b)^[slogShiftCount b z] z) + slogShiftCount b z := by
  rw [globalSlogApprox_def, ite_eq_right (not_le_of_gt (lt_trans zero_lt_one hz)),
    ite_eq_right (not_le_of_gt hz)]

/-- **Uniform error propagation**: if `S` approximates `slog` within `ε` on `Set.Ioc 0 1`, then
`globalSlogApprox b S` approximates `slog` within `ε` on all of `ℝ`. -/
theorem IsTetration.abs_globalSlogApprox_sub_slog_le {b ε : ℝ} {tet slog S : ℝ → ℝ}
    (h : IsTetration b tet slog) (hb : _root_.Real.exp (_root_.Real.exp (-1)) < b)
    (hS : ∀ u ∈ Set.Ioc 0 1, |S u - slog u| ≤ ε) (z : ℝ) :
    |globalSlogApprox b S z - slog z| ≤ ε := by
  rcases le_or_gt z 0 with hz0 | hz0
  · obtain ⟨hs, hmem⟩ := h.slog_eq_slog_rpow_sub_one hz0
    rw [globalSlogApprox_le_zero b S hz0, hs]
    have hdiff : S (b ^ z) - 1 - (slog (b ^ z) - 1) = S (b ^ z) - slog (b ^ z) := by ring
    rw [hdiff]
    exact hS (b ^ z) hmem
  · rcases le_or_gt z 1 with hz1 | hz1
    · rw [globalSlogApprox_mem_Ioc b S ⟨hz0, hz1⟩]
      exact hS z ⟨hz0, hz1⟩
    · rw [globalSlogApprox_one_lt b S hz1, h.slog_eq_add_slogShiftCount hb hz1]
      have hdiff :
          S ((logBase b)^[slogShiftCount b z] z) + slogShiftCount b z -
            (slog ((logBase b)^[slogShiftCount b z] z) + slogShiftCount b z) =
            S ((logBase b)^[slogShiftCount b z] z) - slog ((logBase b)^[slogShiftCount b z] z) := by
        ring
      rw [hdiff]
      exact hS _ (iterate_logBase_slogShiftCount_mem_Ioc hb hz0)

end GlobalShift

/-! ### 4. Unconditional $C^\infty$ Realization and Boundary Sharpness -/

section SmoothRealization

/-- Slope parameter `m = (2 + 2 * Real.log b)⁻¹` ensuring `m < 1 / 2 < b ^ (-m)` for all
`b > 1`. -/
private noncomputable def tetSeedSlope (b : ℝ) : ℝ :=
  (2 + 2 * _root_.Real.log b)⁻¹

private lemma tetSeedSlope_pos {b : ℝ} (hb : 1 < b) : 0 < tetSeedSlope b :=
  inv_pos.mpr (by linarith [_root_.Real.log_pos hb])

private lemma tetSeedSlope_lt_half {b : ℝ} (hb : 1 < b) : tetSeedSlope b < 1 / 2 := by
  rw [tetSeedSlope, inv_eq_one_div, div_lt_div_iff₀ (by linarith [_root_.Real.log_pos hb]) two_pos]
  linarith [_root_.Real.log_pos hb]

private lemma half_lt_rpow_neg_tetSeedSlope {b : ℝ} (hb : 1 < b) :
    1 / 2 < b ^ (-tetSeedSlope b) := by
  have hlog_pos : 0 < _root_.Real.log b := _root_.Real.log_pos hb
  have hm_mul : tetSeedSlope b * _root_.Real.log b < 1 / 2 := by
    rw [tetSeedSlope, inv_mul_eq_div, div_lt_div_iff₀ (by linarith) two_pos]
    linarith
  have hexp_gt : -(1 / 2 : ℝ) < -(tetSeedSlope b * _root_.Real.log b) := by linarith
  have h1 : (1 / 2 : ℝ) ≤ _root_.Real.exp (-(1 / 2 : ℝ)) := by
    linarith [_root_.Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : _root_.Real.exp (-(1 / 2 : ℝ)) < _root_.Real.exp (_root_.Real.log b * (-tetSeedSlope b))
    := by
    rw [_root_.Real.exp_lt_exp]
    linarith [hexp_gt]
  rw [_root_.Real.rpow_def_of_pos (lt_trans zero_lt_one hb)]
  exact h1.trans_lt h2

/-- Smooth core on `[-1, 0]` blending the linear germ `m * (y + 1)` (identically equal for
`y ≤ -2 / 3`) to the exponential germ `b ^ (m * y)` (identically equal for `-1 / 3 ≤ y`). -/
private noncomputable def tetSeed (b y : ℝ) : ℝ :=
  (1 - _root_.Real.smoothTransition (3 * y + 2)) * (tetSeedSlope b * (y + 1)) +
    _root_.Real.smoothTransition (3 * y + 2) * b ^ (tetSeedSlope b * y)

private lemma contDiff_tetSeed {b : ℝ} (hb : 1 < b) : ContDiff ℝ ∞ (tetSeed b) := by
  have hst : ContDiff ℝ ∞ (fun y : ℝ ↦ _root_.Real.smoothTransition (3 * y + 2)) :=
    (_root_.Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hlin : ContDiff ℝ ∞ (fun y : ℝ ↦ tetSeedSlope b * (y + 1)) :=
    contDiff_const.mul (contDiff_id.add contDiff_const)
  have hexp : ContDiff ℝ ∞ (fun y : ℝ ↦ b ^ (tetSeedSlope b * y)) := by
    have heq : (fun y : ℝ ↦ b ^ (tetSeedSlope b * y)) =
        fun y ↦ _root_.Real.exp (_root_.Real.log b * (tetSeedSlope b * y)) := by
      ext y
      exact _root_.Real.rpow_def_of_pos (lt_trans zero_lt_one hb) (tetSeedSlope b * y)
    rw [heq]
    exact _root_.Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.mul contDiff_id))
  exact ((contDiff_const.sub hst).mul hlin).add (hst.mul hexp)

private lemma tetSeed_of_le {b y : ℝ} (hy : y ≤ -2 / 3) :
    tetSeed b y = tetSeedSlope b * (y + 1) := by
  have hle : 3 * y + 2 ≤ 0 := by linarith
  simp [tetSeed, _root_.Real.smoothTransition.zero_of_nonpos hle]

private lemma tetSeed_of_ge {b y : ℝ} (hy : -1 / 3 ≤ y) :
    tetSeed b y = b ^ (tetSeedSlope b * y) := by
  have hge : 1 ≤ 3 * y + 2 := by linarith
  simp [tetSeed, _root_.Real.smoothTransition.one_of_one_le hge]

private lemma deriv_tetSeed_pos {b : ℝ} (hb : 1 < b) {y : ℝ} (hy : y ∈ Set.Icc (-1) 0) :
    0 < deriv (tetSeed b) y := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  let τ : ℝ → ℝ := fun u ↦ _root_.Real.smoothTransition (3 * u + 2)
  have hst_diff : DifferentiableAt ℝ _root_.Real.smoothTransition (3 * y + 2) :=
    ((_root_.Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)) (3 * y + 2)
  have hτ : HasDerivAt τ (deriv _root_.Real.smoothTransition (3 * y + 2) * 3) y := by
    simpa only [Function.comp_def, mul_one] using
      hst_diff.hasDerivAt.comp y (((hasDerivAt_id' y).const_mul 3).add_const 2)
  have hlin := ((hasDerivAt_id' y).add_const 1).const_mul (tetSeedSlope b)
  have hmy : HasDerivAt (fun u : ℝ ↦ tetSeedSlope b * u) (tetSeedSlope b) y := by
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul (tetSeedSlope b)
  have hexp := hmy.const_rpow hb0
  have h1τ := (hasDerivAt_const y (1 : ℝ)).sub hτ
  have hprod := (h1τ.mul hlin).add (hτ.mul hexp)
  have hseed_eq : tetSeed b =
      ((fun _ ↦ (1 : ℝ)) - τ) * (fun u ↦ tetSeedSlope b * (u + 1)) +
        τ * (fun u ↦ b ^ (tetSeedSlope b * u)) :=
    rfl
  have hderiv_eq : deriv (tetSeed b) y =
      (deriv _root_.Real.smoothTransition (3 * y + 2) * 3) *
          (b ^ (tetSeedSlope b * y) - tetSeedSlope b * (y + 1)) +
        ((1 - τ y) * tetSeedSlope b +
          τ y * (_root_.Real.log b * tetSeedSlope b * b ^ (tetSeedSlope b * y))) := by
    rw [hseed_eq, hprod.deriv]
    simp only [Pi.sub_apply]
    ring
  rw [hderiv_eq]
  have hm_pos : 0 < tetSeedSlope b := tetSeedSlope_pos hb
  have hτ_nn : 0 ≤ deriv _root_.Real.smoothTransition (3 * y + 2) :=
    _root_.Real.smoothTransition.monotone.deriv_nonneg
  have hgap : 0 < b ^ (tetSeedSlope b * y) - tetSeedSlope b * (y + 1) := by
    have h1 : tetSeedSlope b * (y + 1) < 1 / 2 := by
      have hle1 : tetSeedSlope b * (y + 1) ≤ tetSeedSlope b * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [hy.2]) hm_pos.le
      linarith [tetSeedSlope_lt_half hb]
    have h2 : 1 / 2 < b ^ (tetSeedSlope b * y) := by
      have hmy_ge : -tetSeedSlope b ≤ tetSeedSlope b * y := by
        nlinarith [hy.1, hm_pos]
      exact (half_lt_rpow_neg_tetSeedSlope hb).trans_le
        (_root_.Real.rpow_le_rpow_of_exponent_le hb.le hmy_ge)
    linarith
  have hterm1 : 0 ≤ (deriv _root_.Real.smoothTransition (3 * y + 2) * 3) *
      (b ^ (tetSeedSlope b * y) - tetSeedSlope b * (y + 1)) :=
    mul_nonneg (mul_nonneg hτ_nn (by norm_num)) hgap.le
  have hτ0 : 0 ≤ τ y := _root_.Real.smoothTransition.nonneg _
  have hτ1 : τ y ≤ 1 := _root_.Real.smoothTransition.le_one _
  have hexp_deriv_pos : 0 < _root_.Real.log b * tetSeedSlope b * b ^ (tetSeedSlope b * y) :=
    mul_pos (mul_pos (_root_.Real.log_pos hb) hm_pos) (_root_.Real.rpow_pos_of_pos hb0 _)
  have hterm2 : 0 < (1 - τ y) * tetSeedSlope b +
      τ y * (_root_.Real.log b * tetSeedSlope b * b ^ (tetSeedSlope b * y)) := by
    rcases le_or_gt (τ y) (1 / 2) with hτh | hτh
    · have hA : 0 < (1 - τ y) * tetSeedSlope b := mul_pos (by linarith) hm_pos
      have hB : 0 ≤ τ y * (_root_.Real.log b * tetSeedSlope b * b ^ (tetSeedSlope b * y)) :=
        mul_nonneg hτ0 hexp_deriv_pos.le
      linarith
    · have hA : 0 ≤ (1 - τ y) * tetSeedSlope b := mul_nonneg (by linarith) hm_pos.le
      have hB : 0 < τ y * (_root_.Real.log b * tetSeedSlope b * b ^ (tetSeedSlope b * y)) :=
        mul_pos (by linarith) hexp_deriv_pos
      linarith
  linarith

private lemma strictMonoOn_tetSeed {b : ℝ} (hb : 1 < b) :
    StrictMonoOn (tetSeed b) (Set.Icc (-1) 0) :=
  strictMonoOn_of_deriv_pos (convex_Icc (-1) 0) (contDiff_tetSeed hb).continuous.continuousOn
    fun _ hy ↦ deriv_tetSeed_pos hb (interior_subset hy)

private lemma tetSeed_pos_of_mem_Ioc {b : ℝ} (hb : 1 < b) {y : ℝ} (hy : y ∈ Set.Ioc (-1) 0) :
    0 < tetSeed b y := by
  have h0 : tetSeed b (-1) = 0 := by
    rw [tetSeed_of_le (by norm_num)]
    ring
  rw [← h0]
  exact strictMonoOn_tetSeed hb ⟨le_rfl, by norm_num⟩ ⟨hy.1.le, hy.2⟩ hy.1

/-- Explicit $C^\infty$ tetration function constructed from `tetSeed b` on `(-2, ∞)`. -/
private noncomputable def tetRealization (b y : ℝ) : ℝ :=
  if y ≤ -1 then logBase b (tetSeed b (y + 1))
  else (fun x ↦ b ^ x)^[Int.toNat ⌈y⌉] (tetSeed b (y - ⌈y⌉))

private lemma tetRealization_of_Ioc {b y : ℝ} (hy1 : -1 < y) (hy2 : y ≤ 0) :
    tetRealization b y = tetSeed b y := by
  have hceil : ⌈y⌉ = 0 := by
    rw [Int.ceil_eq_iff]
    norm_num
    exact ⟨hy1, hy2⟩
  rw [tetRealization, ite_eq_right (not_le_of_gt hy1), hceil]
  simp only [Int.toNat_zero, Function.iterate_zero, id_eq, Int.cast_zero, sub_zero]

private lemma tetRealization_add_one {b : ℝ} (hb : 1 < b) {y : ℝ} (hy : -2 < y) :
    tetRealization b (y + 1) = b ^ tetRealization b y := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  rcases le_or_gt y (-1) with hy1 | hy1
  · have hy1' : -1 < y + 1 := by linarith
    have hy2' : y + 1 ≤ 0 := by linarith
    rw [tetRealization_of_Ioc hy1' hy2', tetRealization, ite_eq_left hy1]
    have hpos : 0 < tetSeed b (y + 1) := tetSeed_pos_of_mem_Ioc hb ⟨hy1', hy2'⟩
    exact (rpow_logBase hb0 hb.ne' hpos).symm
  · have hceil_nn : 0 ≤ ⌈y⌉ := by
      have hlt : ((-1 : ℤ) : ℝ) < (⌈y⌉ : ℝ) := by
        push_cast
        exact hy1.trans_le (Int.le_ceil y)
      have hlt' : (-1 : ℤ) < ⌈y⌉ := Int.cast_lt.mp hlt
      omega
    have hceil1 : ⌈y + 1⌉ = ⌈y⌉ + 1 := Int.ceil_add_one y
    have htoNat : Int.toNat (⌈y⌉ + 1) = Int.toNat ⌈y⌉ + 1 := by omega
    rw [tetRealization, ite_eq_right (by linarith), hceil1, htoNat, Function.iterate_succ_apply']
    rw [tetRealization, ite_eq_right (not_le_of_gt hy1)]
    congr 3
    push_cast
    ring

private lemma tetRealization_contDiffAt_and_deriv_pos_small {b : ℝ} (hb : 1 < b) :
    ∀ y ∈ Set.Ioo (-2 : ℝ) (1 / 3),
      ContDiffAt ℝ ∞ (tetRealization b) y ∧ 0 < deriv (tetRealization b) y := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hlogb : 0 < _root_.Real.log b := _root_.Real.log_pos hb
  have hseed_cd := contDiff_tetSeed hb
  intro y hy
  rcases lt_trichotomy y (-1) with hlt1 | rfl | hgt1
  · have hopen : IsOpen (Set.Ioo (-2 : ℝ) (-1)) := isOpen_Ioo
    have heq : tetRealization b =ᶠ[𝓝 y] fun u ↦ logBase b (tetSeed b (u + 1)) := by
      filter_upwards [hopen.mem_nhds ⟨hy.1, hlt1⟩] with u hu
      exact ite_eq_left hu.2.le
    have hmem : y + 1 ∈ Set.Ioc (-1 : ℝ) 0 := ⟨by linarith [hy.1], by linarith⟩
    have hpos : 0 < tetSeed b (y + 1) := tetSeed_pos_of_mem_Ioc hb hmem
    have hlog_cd : ContDiffAt ℝ ∞ (fun u ↦ logBase b (tetSeed b (u + 1))) y := by
      have hc := (_root_.Real.contDiffAt_log (n := ∞)).mpr hpos.ne'
      exact (hc.comp y (hseed_cd.contDiffAt.comp y (contDiffAt_id.add contDiffAt_const))).div_const
        (_root_.Real.log b)
    have hdiff_seed : DifferentiableAt ℝ (tetSeed b) (y + 1) :=
      (hseed_cd.differentiable (by simp)) (y + 1)
    have hd_seed : HasDerivAt (fun u ↦ tetSeed b (u + 1)) (deriv (tetSeed b) (y + 1)) y := by
      simpa only [Function.comp_def, mul_one] using
        hdiff_seed.hasDerivAt.comp y ((hasDerivAt_id' y).add_const 1)
    have hd_log : HasDerivAt (fun u ↦ logBase b (tetSeed b (u + 1)))
        (((tetSeed b (y + 1))⁻¹ * deriv (tetSeed b) (y + 1)) / _root_.Real.log b) y :=
      ((hd_seed.log hpos.ne').div_const (_root_.Real.log b)).congr_deriv (by ring)
    refine ⟨hlog_cd.congr_of_eventuallyEq heq, ?_⟩
    rw [heq.deriv_eq, hd_log.deriv]
    exact div_pos (mul_pos (inv_pos.mpr hpos)
      (deriv_tetSeed_pos hb ⟨hmem.1.le, hmem.2⟩)) hlogb
  · have hopen : IsOpen (Set.Ioo (-4 / 3 : ℝ) (-2 / 3)) := isOpen_Ioo
    have heq : tetRealization b =ᶠ[𝓝 (-1 : ℝ)] fun u ↦ tetSeedSlope b * (u + 1) := by
      filter_upwards [hopen.mem_nhds ⟨by norm_num, by norm_num⟩] with u hu
      rcases le_or_gt u (-1) with hu1 | hu1
      · rw [tetRealization, ite_eq_left hu1, tetSeed_of_ge (by linarith [hu.1])]
        exact logBase_rpow hb0 hb.ne' _
      · rw [tetRealization_of_Ioc hu1 (by linarith [hu.2]), tetSeed_of_le hu.2.le]
    have hcd : ContDiffAt ℝ ∞ (fun u : ℝ ↦ tetSeedSlope b * (u + 1)) (-1) :=
      (contDiff_const.mul (contDiff_id.add contDiff_const)).contDiffAt
    have hd : HasDerivAt (fun u : ℝ ↦ tetSeedSlope b * (u + 1)) (tetSeedSlope b) (-1) := by
      simpa only [mul_one] using ((hasDerivAt_id' (-1 : ℝ)).add_const 1).const_mul (tetSeedSlope b)
    refine ⟨hcd.congr_of_eventuallyEq heq, ?_⟩
    rw [heq.deriv_eq, hd.deriv]
    exact tetSeedSlope_pos hb
  · rcases lt_or_ge y 0 with hlt0 | hge0
    · have hopen : IsOpen (Set.Ioo (-1 : ℝ) 0) := isOpen_Ioo
      have heq : tetRealization b =ᶠ[𝓝 y] tetSeed b := by
        filter_upwards [hopen.mem_nhds ⟨hgt1, hlt0⟩] with u hu
        exact tetRealization_of_Ioc hu.1 hu.2.le
      refine ⟨hseed_cd.contDiffAt.congr_of_eventuallyEq heq, ?_⟩
      rw [heq.deriv_eq]
      exact deriv_tetSeed_pos hb ⟨hgt1.le, hlt0.le⟩
    · have hopen : IsOpen (Set.Ioo (-1 / 3 : ℝ) (1 / 3)) := isOpen_Ioo
      have heq : tetRealization b =ᶠ[𝓝 y] fun u ↦ b ^ (tetSeedSlope b * u) := by
        filter_upwards [hopen.mem_nhds ⟨by linarith, hy.2⟩] with u hu
        rcases le_or_gt u 0 with hu0 | hu0
        · rw [tetRealization_of_Ioc (by linarith [hu.1]) hu0, tetSeed_of_ge hu.1.le]
        · rw [← sub_add_cancel u 1, tetRealization_add_one hb (by linarith [hu.1]),
            tetRealization_of_Ioc (by linarith [hu.1]) (by linarith [hu.2]),
            tetSeed_of_le (by linarith [hu.2])]
      have hcd : ContDiffAt ℝ ∞ (fun u : ℝ ↦ b ^ (tetSeedSlope b * u)) y := by
        have hfn : (fun u : ℝ ↦ b ^ (tetSeedSlope b * u)) =
            fun u ↦ _root_.Real.exp (_root_.Real.log b * (tetSeedSlope b * u)) := by
          ext u
          exact _root_.Real.rpow_def_of_pos hb0 _
        rw [hfn]
        exact (_root_.Real.contDiff_exp.comp
          (contDiff_const.mul (contDiff_const.mul contDiff_id))).contDiffAt
      have hd : HasDerivAt (fun u : ℝ ↦ b ^ (tetSeedSlope b * u))
          (_root_.Real.log b * tetSeedSlope b * b ^ (tetSeedSlope b * y)) y :=
        ((hasDerivAt_id' y).const_mul (tetSeedSlope b) |>.congr_deriv
          (mul_one _)).const_rpow hb0
      refine ⟨hcd.congr_of_eventuallyEq heq, ?_⟩
      rw [heq.deriv_eq, hd.deriv]
      exact mul_pos (mul_pos hlogb (tetSeedSlope_pos hb)) (_root_.Real.rpow_pos_of_pos hb0 _)

private lemma tetRealization_contDiffAt_and_deriv_pos {b : ℝ} (hb : 1 < b) :
    ∀ n : ℕ, ∀ y ∈ Set.Ioo (-2 : ℝ) (n + 1 / 3 : ℝ),
      ContDiffAt ℝ ∞ (tetRealization b) y ∧ 0 < deriv (tetRealization b) y
  | 0, y, hy => tetRealization_contDiffAt_and_deriv_pos_small hb y (by simpa using hy)
  | n + 1, y, hy => by
    rcases lt_or_ge y (n + 1 / 3 : ℝ) with hlt | hge
    · exact tetRealization_contDiffAt_and_deriv_pos hb n y ⟨hy.1, hlt⟩
    · have hy_pos : 0 < y := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith [hn0]
      have hb0 : 0 < b := lt_trans zero_lt_one hb
      have hym1 : y - 1 ∈ Set.Ioo (-2 : ℝ) (n + 1 / 3 : ℝ) := by
        refine ⟨by linarith, ?_⟩
        push_cast at hy ⊢
        linarith [hy.2]
      obtain ⟨hcd_m1, hpos_m1⟩ := tetRealization_contDiffAt_and_deriv_pos hb n (y - 1) hym1
      have heq : tetRealization b =ᶠ[𝓝 y] fun u ↦ b ^ tetRealization b (u - 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds hy_pos] with u hu
        have heq1 := tetRealization_add_one hb (by linarith [Set.mem_Ioi.mp hu] : -2 < u - 1)
        simpa only [sub_add_cancel] using heq1
      have hcomp_cd : ContDiffAt ℝ ∞ (fun u ↦ b ^ tetRealization b (u - 1)) y := by
        have hfn : (fun u ↦ b ^ tetRealization b (u - 1)) =
            fun u ↦ _root_.Real.exp (_root_.Real.log b * tetRealization b (u - 1)) := by
          ext u
          exact _root_.Real.rpow_def_of_pos hb0 _
        rw [hfn]
        exact _root_.Real.contDiff_exp.contDiffAt.comp y
          (contDiffAt_const.mul (hcd_m1.comp y (contDiffAt_id.sub contDiffAt_const)))
      have hdiff_m1 : DifferentiableAt ℝ (tetRealization b) (y - 1) :=
        hcd_m1.differentiableAt (by simp)
      have hd_sub : HasDerivAt (fun u ↦ tetRealization b (u - 1))
          (deriv (tetRealization b) (y - 1)) y := by
        simpa only [Function.comp_def, mul_one] using
          hdiff_m1.hasDerivAt.comp y ((hasDerivAt_id' y).sub_const 1)
      have hd_pow : HasDerivAt (fun u ↦ b ^ tetRealization b (u - 1))
          (_root_.Real.log b * deriv (tetRealization b) (y - 1) * b ^ tetRealization b (y - 1)) y :=
        hd_sub.const_rpow hb0
      refine ⟨hcomp_cd.congr_of_eventuallyEq heq, ?_⟩
      rw [heq.deriv_eq, hd_pow.deriv]
      exact mul_pos (mul_pos (_root_.Real.log_pos hb) hpos_m1) (_root_.Real.rpow_pos_of_pos hb0 _)

/-- **Unconditional $C^\infty$ realization**: for every base `b > exp (exp (-1))`, there exist
explicit functions `tet, slog : ℝ → ℝ` (constructed from `_root_.Real.smoothTransition`) satisfying
`PaperLib.Real.IsTetration b tet slog`, `StrictMonoOn tet (Set.Ioi (-2))`, `StrictMono slog`,
`ContDiffOn ℝ ∞ tet (Set.Ioi (-2))`, and `ContDiff ℝ ∞ slog`. -/
theorem exists_contDiff_isTetration {b : ℝ} (hb : _root_.Real.exp (_root_.Real.exp (-1)) < b) :
    ∃ tet slog : ℝ → ℝ,
      IsTetration b tet slog ∧
        StrictMonoOn tet (Set.Ioi (-2)) ∧
        StrictMono slog ∧
        ContDiffOn ℝ ∞ tet (Set.Ioi (-2)) ∧
        ContDiff ℝ ∞ slog := by
  have hb1 : 1 < b := (_root_.Real.one_lt_exp_iff.mpr (_root_.Real.exp_pos (-1))).trans hb
  let tet := tetRealization b
  let slog := Function.invFunOn tet (Set.Ioi (-2))
  have hpoint : ∀ y ∈ Set.Ioi (-2 : ℝ), ContDiffAt ℝ ∞ tet y ∧ 0 < deriv tet y := by
    intro y hy
    obtain ⟨n, hn⟩ := exists_nat_gt y
    exact tetRealization_contDiffAt_and_deriv_pos hb1 n y ⟨hy, by linarith⟩
  have hcd_tet : ContDiffOn ℝ ∞ tet (Set.Ioi (-2)) := fun y hy ↦
    (hpoint y hy).1.contDiffWithinAt
  have hmono_tet : StrictMonoOn tet (Set.Ioi (-2)) :=
    strictMonoOn_of_deriv_pos (convex_Ioi (-2)) hcd_tet.continuousOn fun y hy ↦
      (hpoint y (interior_subset hy)).2
  have htet0 : tet 0 = 1 := by
    dsimp only [tet]
    rw [tetRealization_of_Ioc (by norm_num) le_rfl, tetSeed_of_ge (by norm_num)]
    simp only [mul_zero, _root_.Real.rpow_zero]
  have hshift : ∀ y ∈ Set.Ioi (-2 : ℝ), tet (y + 1) = b ^ tet y := fun _ hy ↦
    tetRealization_add_one hb1 hy
  have hnat : ∀ n : ℕ, tet n = tetrateNat b n := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero, tetrateNat_zero] using htet0
    | succ n ih =>
      have hn : (n : ℝ) ∈ Set.Ioi (-2) := by
        rw [Set.mem_Ioi]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [Nat.cast_add, Nat.cast_one, hshift n hn, ih, tetrateNat_succ]
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_add_le_rpow hb
  have hgrow : ∀ n : ℕ, 1 + n * δ ≤ tetrateNat b n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [tetrateNat_succ]
      have hstep := hδ (tetrateNat b n)
      push_cast
      linarith
  have hsurj : Set.SurjOn tet (Set.Ioi (-2)) Set.univ := by
    intro z _
    obtain ⟨n, hn⟩ := exists_nat_gt ((z - 1) / δ)
    have hzn : z < tet n := by
      have hnd : z - 1 < n * δ := (div_lt_iff₀ hδ_pos).mp hn
      linarith [hgrow n, hnat n]
    set m := tetSeedSlope b
    have hm_pos : 0 < m := tetSeedSlope_pos hb1
    set ε : ℝ := min (1 / 4) (b ^ (z - 1) / m)
    have hε_pos : 0 < ε :=
      lt_min (by norm_num)
        (div_pos (_root_.Real.rpow_pos_of_pos (lt_trans zero_lt_one hb1) _) hm_pos)
    set ylo : ℝ := -2 + ε
    have hylo_lt_n : ylo ≤ n := by
      have hε_le : ε ≤ 1 / 4 := min_le_left _ _
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hylo_le_neg1 : ylo ≤ -1 := by
      have hε_le : ε ≤ 1 / 4 := min_le_left _ _
      linarith
    have hylo_lt : tet ylo < z := by
      have hε_le2 : ε ≤ b ^ (z - 1) / m := min_le_right _ _
      have hylo1_le : ylo + 1 ≤ -2 / 3 := by
        have hε_le : ε ≤ 1 / 4 := min_le_left _ _
        linarith
      have hmem1 : ylo + 1 ∈ Set.Ioc (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
      have hseed_pos : 0 < tetSeed b (ylo + 1) := tetSeed_pos_of_mem_Ioc hb1 hmem1
      have hseed_eq : tetSeed b (ylo + 1) = m * ε := by
        rw [tetSeed_of_le hylo1_le]
        dsimp only [ylo]
        ring
      have hseed_le : tetSeed b (ylo + 1) ≤ b ^ (z - 1) := by
        rw [hseed_eq, mul_comm]
        exact (le_div_iff₀ hm_pos).mp hε_le2
      have hlog_le : logBase b (tetSeed b (ylo + 1)) ≤ logBase b (b ^ (z - 1)) :=
        div_le_div_of_nonneg_right (_root_.Real.log_le_log hseed_pos hseed_le)
          (_root_.Real.log_pos hb1).le
      rw [logBase_rpow (lt_trans zero_lt_one hb1) hb1.ne'] at hlog_le
      have htet_ylo : tet ylo = logBase b (tetSeed b (ylo + 1)) := ite_eq_left hylo_le_neg1
      linarith
    have hcont_Icc : ContinuousOn tet (Set.Icc ylo n) :=
      hcd_tet.continuousOn.mono fun u hu ↦ by
        rw [Set.mem_Ioi]
        linarith [hu.1]
    obtain ⟨y, hy_mem, hyz⟩ := intermediate_value_Icc hylo_lt_n hcont_Icc ⟨hylo_lt.le, hzn.le⟩
    exact ⟨y, by rw [Set.mem_Ioi]; linarith [hy_mem.1], hyz⟩
  have hbij : Set.BijOn tet (Set.Ioi (-2)) Set.univ :=
    ⟨Set.mapsTo_univ _ _, hmono_tet.injOn, hsurj⟩
  have histet : IsTetration b tet slog := by
    refine ⟨hb1, hbij, fun y hy ↦ hbij.injOn.leftInvOn_invFunOn hy,
      fun z ↦ hbij.surjOn.rightInvOn_invFunOn (Set.mem_univ z), htet0, hshift⟩
  have hmono_slog : StrictMono slog := by
    intro z₁ z₂ hz
    by_contra hle
    push Not at hle
    have htet_le := hmono_tet.monotoneOn (histet.slog_mem z₂) (histet.slog_mem z₁) hle
    rw [histet.tet_slog z₁, histet.tet_slog z₂] at htet_le
    linarith
  have hcd_slog : ContDiff ℝ ∞ slog := by
    rw [← contDiffOn_univ]
    exact PaperLib.Dynamics.contDiffOn_invFunOn_of_strictMonoOn isOpen_Ioi hbij hmono_tet hcd_tet
      fun y hy ↦ (hpoint y hy).2.ne'
  exact ⟨tet, slog, histet, hmono_tet, hmono_slog, hcd_tet, hcd_slog⟩

/-- Boundary sharpness at `b = exp (exp (-1))`: `b ^ exp 1 = exp 1`. -/
theorem exp_exp_neg_one_rpow_exp_one :
    (_root_.Real.exp (_root_.Real.exp (-1))) ^ _root_.Real.exp 1 = _root_.Real.exp 1 := by
  rw [← _root_.Real.exp_mul, ← _root_.Real.exp_add, neg_add_cancel, _root_.Real.exp_zero]

/-- Boundary sharpness at `b = exp (exp (-1))`: `logBase b` fixes `exp 1`. -/
theorem logBase_exp_exp_neg_one_exp_one :
    logBase (_root_.Real.exp (_root_.Real.exp (-1))) (_root_.Real.exp 1) = _root_.Real.exp 1 := by
  have hb0 : 0 < _root_.Real.exp (_root_.Real.exp (-1)) := _root_.Real.exp_pos _
  have hb1 : _root_.Real.exp (_root_.Real.exp (-1)) ≠ 1 :=
    (_root_.Real.one_lt_exp_iff.mpr (_root_.Real.exp_pos (-1))).ne'
  conv_lhs => rw [← exp_exp_neg_one_rpow_exp_one]
  exact logBase_rpow hb0 hb1 (_root_.Real.exp 1)

/-- Boundary nonexistence witness: no pair `(tet, slog)` satisfies `IsTetration` at the critical
base `b = exp (exp (-1))`, since `slog (b ^ exp 1) = slog (exp 1)` conflicts with
`slog (b ^ z) = slog z + 1`. -/
theorem not_isTetration_exp_exp_neg_one (tet slog : ℝ → ℝ) :
    ¬ IsTetration (_root_.Real.exp (_root_.Real.exp (-1))) tet slog := by
  intro h
  have hs := h.slog_rpow (_root_.Real.exp 1)
  rw [exp_exp_neg_one_rpow_exp_one] at hs
  linarith

end SmoothRealization


end PaperLib.Real
