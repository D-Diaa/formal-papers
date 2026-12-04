/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Parabolic Fatou Coordinates for Joukowski Maps

This file develops the parabolic Fatou coordinate infrastructure at `∞` for the Joukowski family
`joukowskiMap A u = A + u + u⁻¹` (`A ≠ 0`):

1. **Wide Attracting Petal and Complement Bound**: in the normalized coordinate `v = u / A`,
   `normJoukowski c v = v + 1 + c / v` (`c = A⁻²`) preserves the wide wedge
   `widePetal R₀ = {v | v.re + |v.im| / 2 > R₀}` on which orbits escape to `∞`, and every
   sufficiently large point outside `widePetal R₀` lies in the left half-plane `{v | v.re < -R₁}`.
2. **Attracting and Repelling Fatou Coordinates** (`exists_attracting_fatou_coord`,
   `exists_repelling_fatou_coord`): constructed via uniform Weierstrass convergence of
   `v_k ∓ k - c * log (±v_k)`, with Cauchy derivative estimates `‖Φ_±' - 1‖ ≤ 1 / 4` and
   univalence.
3. **Generic Banach-Contraction Inverse** (`exists_wedge_right_inverse_of_coord_approx`): on the
   shift-invariant open convex wedge `parabolicWedge R₂ = {w | w.re - |w.im| > R₂}`.
-/

public section

namespace Dynamics

open Complex Filter Metric Set Topology
open scoped Real

/-! ### Section 1: Joukowski Map, Basin of Infinity, and Open Wedge -/

/-- The Joukowski rational map `F_A u = A + u + u⁻¹` arising as the rescaled return map near a
parabolic cusp of the period-`n` curve. -/
noncomputable def joukowskiMap (A u : ℂ) : ℂ := A + u + u⁻¹

@[simp]
theorem joukowskiMap_apply (A u : ℂ) : joukowskiMap A u = A + u + u⁻¹ := by
  rw [joukowskiMap]

theorem joukowskiMap_one (A : ℂ) : joukowskiMap A 1 = A + 2 := by
  simp [joukowskiMap]
  ring

theorem joukowskiMap_neg_one (A : ℂ) : joukowskiMap A (-1) = A - 2 := by
  simp [joukowskiMap]
  ring

theorem joukowskiMap_inv (A u : ℂ) : joukowskiMap A u⁻¹ = joukowskiMap A u := by
  simp only [joukowskiMap_apply, inv_inv]
  ring

theorem hasDerivAt_joukowskiMap (A : ℂ) {u : ℂ} (hu : u ≠ 0) :
    HasDerivAt (joukowskiMap A) (1 - (u ^ 2)⁻¹) u := by
  have h1 : HasDerivAt (fun z : ℂ => A + z) 1 u := (hasDerivAt_id u).const_add A
  have h2 : HasDerivAt (fun z : ℂ => z⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu
  have h3 : HasDerivAt (fun z : ℂ => A + z + z⁻¹) (1 - (u ^ 2)⁻¹) u := by
    simpa [sub_eq_add_neg] using h1.fun_add h2
  exact h3.congr_of_eventuallyEq (Eventually.of_forall fun z => joukowskiMap_apply A z)

theorem differentiableAt_joukowskiMap (A : ℂ) {u : ℂ} (hu : u ≠ 0) :
    DifferentiableAt ℂ (joukowskiMap A) u :=
  (hasDerivAt_joukowskiMap A hu).differentiableAt

/-- The attracting basin of `∞` for `joukowskiMap A`: points whose entire forward orbit avoids
the pole `0` and diverges in norm to `∞`. -/
def joukowskiBasinInfty (A : ℂ) : Set ℂ :=
  {u : ℂ | (∀ k, (joukowskiMap A)^[k] u ≠ 0) ∧
    Tendsto (fun k => ‖(joukowskiMap A)^[k] u‖) atTop atTop}

@[simp]
theorem mem_joukowskiBasinInfty_iff (A u : ℂ) :
    u ∈ joukowskiBasinInfty A ↔
      (∀ k, (joukowskiMap A)^[k] u ≠ 0) ∧
      Tendsto (fun k => ‖(joukowskiMap A)^[k] u‖) atTop atTop :=
  Iff.rfl

theorem ne_zero_of_mem_joukowskiBasinInfty {A u : ℂ} (hu : u ∈ joukowskiBasinInfty A) :
    u ≠ 0 :=
  hu.1 0

theorem map_mem_joukowskiBasinInfty {A u : ℂ} (hu : u ∈ joukowskiBasinInfty A) :
    joukowskiMap A u ∈ joukowskiBasinInfty A := by
  refine ⟨fun k => ?_, ?_⟩
  · simpa only [Function.iterate_succ_apply] using hu.1 (k + 1)
  · have hshift : (fun k => ‖(joukowskiMap A)^[k] (joukowskiMap A u)‖) =
        fun k => ‖(joukowskiMap A)^[k + 1] u‖ := by
      funext k
      rw [Function.iterate_succ_apply]
    rw [hshift]
    exact hu.2.comp (tendsto_add_atTop_nat 1)

theorem mem_joukowskiBasinInfty_of_map {A u : ℂ} (hu0 : u ≠ 0)
    (hmap : joukowskiMap A u ∈ joukowskiBasinInfty A) :
    u ∈ joukowskiBasinInfty A := by
  refine ⟨fun k => ?_, ?_⟩
  · cases k with
    | zero => exact hu0
    | succ k => simpa only [Function.iterate_succ_apply] using hmap.1 k
  · have hshift : (fun k => ‖(joukowskiMap A)^[k + 1] u‖) =
        fun k => ‖(joukowskiMap A)^[k] (joukowskiMap A u)‖ := by
      funext k
      rw [Function.iterate_succ_apply]
    exact (tendsto_add_atTop_iff_nat 1).mp (by simpa only [hshift] using hmap.2)

/-- Open convex shift-invariant wedge `{w : ℂ | R < w.re - |w.im|}` used for Fatou coordinates. -/
def parabolicWedge (R : ℝ) : Set ℂ := {w : ℂ | R < w.re - |w.im|}

@[simp]
theorem mem_parabolicWedge_iff (R : ℝ) (w : ℂ) :
    w ∈ parabolicWedge R ↔ R < w.re - |w.im| :=
  Iff.rfl

theorem isOpen_parabolicWedge (R : ℝ) : IsOpen (parabolicWedge R) :=
  isOpen_lt continuous_const
    (Complex.continuous_re.sub (continuous_abs.comp Complex.continuous_im))

theorem convex_parabolicWedge (R : ℝ) : Convex ℝ (parabolicWedge R) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_parabolicWedge_iff] at hx hy ⊢
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
  have habs : |a * x.im + b * y.im| ≤ a * |x.im| + b * |y.im| := by
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hstrict : R < a * (x.re - |x.im|) + b * (y.re - |y.im|) := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]
      linarith
    · have h1 : a * R < a * (x.re - |x.im|) :=
        mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (Ne.symm ha0))
      have h2 : b * R ≤ b * (y.re - |y.im|) := mul_le_mul_of_nonneg_left hy.le hb
      have h3 : (a + b) * R = R := by rw [hab, one_mul]
      linarith
  linarith

theorem add_one_mem_parabolicWedge {R : ℝ} {w : ℂ} (hw : w ∈ parabolicWedge R) :
    w + 1 ∈ parabolicWedge R := by
  simp only [mem_parabolicWedge_iff, Complex.add_re, Complex.one_re, Complex.add_im,
    Complex.one_im, add_zero] at hw ⊢
  linarith

theorem add_nat_mem_parabolicWedge_shift {R : ℝ} {k : ℕ} {w : ℂ}
    (hw : w ∈ parabolicWedge (R - (k + 1 : ℕ))) :
    w + 1 ∈ parabolicWedge (R - (k : ℕ)) := by
  simp only [mem_parabolicWedge_iff, Complex.add_re, Complex.one_re, Complex.add_im,
    Complex.one_im, add_zero, Nat.cast_add, Nat.cast_one] at hw ⊢
  linarith

/-! ### Section 2: Normalized Map, Wide Attracting Petal, and Log Bounds -/

/-- Normalized coordinate map `G c v = v + 1 + c / v` corresponding to `v = u / A` with
`c = A⁻²`. -/
noncomputable def normJoukowski (c v : ℂ) : ℂ := v + 1 + c / v

@[simp]
theorem normJoukowski_apply (c v : ℂ) : normJoukowski c v = v + 1 + c / v := by
  rw [normJoukowski]

theorem normJoukowski_conj {A : ℂ} (hA : A ≠ 0) (v : ℂ) :
    A * normJoukowski (A ^ 2)⁻¹ v = joukowskiMap A (A * v) := by
  simp only [normJoukowski, joukowskiMap]
  by_cases hv : v = 0
  · simp [hv]
  · field_simp [hA, hv]
    ring

theorem normJoukowski_iterate_conj {A : ℂ} (hA : A ≠ 0) (k : ℕ) (v : ℂ) :
    A * (normJoukowski (A ^ 2)⁻¹)^[k] v = (joukowskiMap A)^[k] (A * v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← normJoukowski_conj hA, ih]

/-- Wide attracting wedge `W_+ = {v | v.re + |v.im| / 2 > R₀}` for `normJoukowski c`. -/
def widePetal (R₀ : ℝ) : Set ℂ := {v : ℂ | R₀ < v.re + |v.im| / 2}

@[simp]
theorem mem_widePetal_iff (R₀ : ℝ) (v : ℂ) :
    v ∈ widePetal R₀ ↔ R₀ < v.re + |v.im| / 2 := Iff.rfl

private lemma norm_gt_half_of_mem_widePetal {R₀ : ℝ} (hR₀ : 0 < R₀) {v : ℂ}
    (hv : v ∈ widePetal R₀) : R₀ / 2 < ‖v‖ := by
  have h1 : R₀ < v.re + |v.im| / 2 := hv
  have h2 : R₀ ^ 2 < (v.re + |v.im| / 2) ^ 2 := by nlinarith [hR₀, h1]
  have h3 : (v.re + |v.im| / 2) ^ 2 ≤ (5 / 4 : ℝ) * (v.re ^ 2 + v.im ^ 2) := by
    have hsq : 0 ≤ (v.re / 2 - |v.im|) ^ 2 := sq_nonneg _
    have hab : |v.im| ^ 2 = v.im ^ 2 := sq_abs v.im
    nlinarith
  have h4 : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg v]

private lemma normJoukowski_mem_widePetal {c : ℂ} {R₀ : ℝ}
    (hR₀ : 8 ≤ R₀) (hRc : 16 * ‖c‖ ≤ R₀) {v : ℂ} (hv : v ∈ widePetal R₀) :
    normJoukowski c v ∈ widePetal (R₀ + 3 / 4) ∧
      v.re + |v.im| / 2 + 3 / 4 < (normJoukowski c v).re + |(normJoukowski c v).im| / 2 := by
  have hv_norm : R₀ / 2 < ‖v‖ := norm_gt_half_of_mem_widePetal (by linarith) hv
  have hcv : ‖c / v‖ ≤ 1 / 8 := by
    rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖v‖)]
    nlinarith
  have hre_cv : -(1 / 8 : ℝ) ≤ (c / v).re := by
    have := Complex.abs_re_le_norm (c / v)
    linarith [abs_le.mp (this.trans hcv)]
  have him_cv : |(c / v).im| ≤ 1 / 8 := (Complex.abs_im_le_norm (c / v)).trans hcv
  have hre : (normJoukowski c v).re ≥ v.re + 1 - 1 / 8 := by
    simp only [normJoukowski, Complex.add_re, Complex.one_re]
    linarith
  have him : |(normJoukowski c v).im| ≥ |v.im| - 1 / 8 := by
    simp only [normJoukowski, Complex.add_im, Complex.one_im, add_zero]
    have htri := abs_sub_abs_le_abs_add v.im (c / v).im
    linarith
  have hstep : v.re + |v.im| / 2 + 3 / 4 <
      (normJoukowski c v).re + |(normJoukowski c v).im| / 2 := by linarith
  exact ⟨by dsimp [widePetal] at hv ⊢; linarith, hstep⟩

theorem mul_mem_joukowskiBasinInfty_of_mem_widePetal {A : ℂ} (hA : A ≠ 0) {R₀ : ℝ}
    (hR₀ : 8 ≤ R₀) (hRc : 16 * ‖(A ^ 2)⁻¹‖ ≤ R₀) {v : ℂ} (hv : v ∈ widePetal R₀) :
    A * v ∈ joukowskiBasinInfty A := by
  set c : ℂ := (A ^ 2)⁻¹
  have hiter : ∀ k : ℕ,
      (normJoukowski c)^[k] v ∈ widePetal (R₀ + (3 / 4 : ℝ) * k) := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hge : (normJoukowski c)^[k] v ∈ widePetal R₀ := by
        dsimp [widePetal] at ih ⊢
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have hstep := (normJoukowski_mem_widePetal hR₀ hRc hge).2
      dsimp [widePetal] at ih ⊢
      push_cast
      linarith
  refine ⟨fun k => ?_, ?_⟩
  · rw [← normJoukowski_iterate_conj hA k v]
    have hvk := hiter k
    have hpos : 0 < (R₀ + (3 / 4 : ℝ) * k) / 2 := by positivity
    have hne : (normJoukowski c)^[k] v ≠ 0 := by
      intro h0
      have hgt := norm_gt_half_of_mem_widePetal (by positivity) hvk
      rw [h0, norm_zero] at hgt
      linarith
    exact mul_ne_zero hA hne
  · rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * max B 0 / ‖A‖ - R₀) * 4 / 3)
    refine ⟨N, fun k hk => ?_⟩
    rw [← normJoukowski_iterate_conj hA k v, norm_mul]
    have hgt := norm_gt_half_of_mem_widePetal (by positivity) (hiter k)
    have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    have hk_cast : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have h1 : max B 0 ≤ ‖A‖ * ((R₀ + 3 / 4 * (k : ℝ)) / 2) := by
      have h2 : 2 * max B 0 / ‖A‖ < R₀ + 3 / 4 * (k : ℝ) := by linarith
      have h3 : 2 * max B 0 < (R₀ + 3 / 4 * (k : ℝ)) * ‖A‖ := (div_lt_iff₀ hApos).mp h2
      linarith
    have h2 : ‖A‖ * ((R₀ + 3 / 4 * (k : ℝ)) / 2) ≤ ‖A‖ * ‖(normJoukowski c)^[k] v‖ :=
      mul_le_mul_of_nonneg_left hgt.le hApos.le
    exact (le_max_left B 0).trans (h1.trans h2)

/-- Complement of the wide attracting petal: any point outside `widePetal R₀` with norm exceeding
`5 * R₁` (for `R₁ ≥ R₀ > 0`) lies in the left half-plane `{v | v.re < -R₁}`. -/
theorem re_lt_neg_of_not_mem_widePetal {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR : R₀ ≤ R₁)
    {v : ℂ} (hnot : v ∉ widePetal R₀) (hnorm : 5 * R₁ < ‖v‖) :
    v.re < -R₁ := by
  dsimp [widePetal] at hnot
  push Not at hnot
  by_contra hge
  push Not at hge
  have hre_le : v.re ≤ R₁ := by linarith [abs_nonneg v.im]
  have him_le : |v.im| ≤ 4 * R₁ := by linarith
  have hsq : v.re ^ 2 + v.im ^ 2 ≤ 17 * R₁ ^ 2 := by
    have h1 : v.re ^ 2 ≤ R₁ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_le, abs_of_pos (by linarith)]; exact ⟨hge, hre_le⟩)
    have h2 : v.im ^ 2 ≤ (4 * R₁) ^ 2 := by
      rw [← sq_abs v.im]
      nlinarith [abs_nonneg v.im]
    linarith
  have hnorm_sq : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg v]

/-- `Complex.log (x * y) = Complex.log x + Complex.log y` whenever both factors have positive real
part. -/
theorem log_mul_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Complex.log (x * y) = Complex.log x + Complex.log y := by
  have hx0 : x ≠ 0 := by intro h; rw [h] at hx; simp at hx
  have hy0 : y ≠ 0 := by intro h; rw [h] at hy; simp at hy
  have hax : |Complex.arg x| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  have hay : |Complex.arg y| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy)
  exact Complex.log_mul hx0 hy0 ⟨by linarith [(abs_lt.mp hax).1, (abs_lt.mp hay).1],
    by linarith [(abs_lt.mp hax).2, (abs_lt.mp hay).2]⟩

/-- Elementary log error bound: if `‖z‖ ≤ 1 / 2`, then `‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2`. -/
theorem norm_log_one_add_sub_self_le_sq {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
  have h1 := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hz (by norm_num))
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have h2 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ ^ 2 * 2 / 2 := by gcongr
  linarith

/-- Explicit holomorphic quadratic inverse of `normJoukowski c` on the left half-plane
`{w | w.re < -R₁}`. -/
private noncomputable def normJoukowskiInv (c w : ℂ) : ℂ :=
  (w - 1) * (1 + Complex.exp (Complex.log (1 - 4 * c / (w - 1) ^ 2) / 2)) / 2

private lemma normJoukowskiInv_props {c : ℂ} {R₁ : ℝ} (hR₁ : 8 ≤ R₁) (hRc : 16 * ‖c‖ ≤ R₁)
    {w : ℂ} (hw : w.re < -R₁) :
    DifferentiableAt ℂ (normJoukowskiInv c) w ∧
    ‖normJoukowskiInv c w - (w - 1)‖ ≤ 1 / 4 ∧
    (normJoukowskiInv c w).re < w.re - 3 / 4 ∧
    normJoukowskiInv c w ≠ 0 ∧
    normJoukowski c (normJoukowskiInv c w) = w := by
  have hw1_re : (w - 1).re < -(R₁ + 1) := by simp; linarith
  have hw1_norm : R₁ + 1 < ‖w - 1‖ := by
    have h1 := Complex.abs_re_le_norm (w - 1)
    have h2 : R₁ + 1 < |(w - 1).re| := by rw [abs_of_neg (by linarith)]; linarith
    exact h2.trans_le h1
  have hw1_ne : w - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  set ζ : ℂ := -4 * c / (w - 1) ^ 2
  have hζ_norm : ‖ζ‖ ≤ 1 / 4 := by
    dsimp [ζ]
    rw [norm_div, norm_mul, norm_neg, norm_pow]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg c]
  have h1ζ_eq : 1 - 4 * c / (w - 1) ^ 2 = 1 + ζ := by
    dsimp [ζ]; ring
  have h1ζ_re : (1 / 2 : ℝ) < (1 + ζ).re := by
    simp only [Complex.add_re, Complex.one_re]
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm ζ).trans hζ_norm)).1
    linarith
  have h1ζ_slit : 1 - 4 * c / (w - 1) ^ 2 ∈ Complex.slitPlane := by
    rw [h1ζ_eq, Complex.mem_slitPlane_iff]
    exact Or.inl (by linarith)
  have hdiff : DifferentiableAt ℂ (normJoukowskiInv c) w := by
    have hinner : DifferentiableAt ℂ (fun z : ℂ => 1 - 4 * c / (z - 1) ^ 2) w :=
      (differentiableAt_const _).sub ((differentiableAt_const _).div
        ((differentiableAt_id.sub (differentiableAt_const _)).pow 2) (pow_ne_zero 2 hw1_ne))
    have hsqrt : DifferentiableAt ℂ
        (fun z : ℂ => Complex.exp (Complex.log (1 - 4 * c / (z - 1) ^ 2) / 2)) w :=
      (((Complex.differentiableAt_log h1ζ_slit).comp (g := Complex.log) w hinner).div_const 2).cexp
    exact (((differentiableAt_id.sub (differentiableAt_const _)).mul
      ((differentiableAt_const _).add hsqrt)).div_const 2)
  set s : ℂ := Complex.exp (Complex.log (1 - 4 * c / (w - 1) ^ 2) / 2)
  have hs_sq : s ^ 2 = 1 - 4 * c / (w - 1) ^ 2 := by
    dsimp [s]
    rw [← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * (Complex.log (1 - 4 * c / (w - 1) ^ 2) / 2) =
        Complex.log (1 - 4 * c / (w - 1) ^ 2) := by push_cast; ring
    rw [h2, Complex.exp_log (Complex.slitPlane_ne_zero h1ζ_slit)]
  have hs_re_pos : 0 < s.re := by
    dsimp [s]
    rw [Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have harg : |Complex.arg (1 - 4 * c / (w - 1) ^ 2)| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [h1ζ_eq]; linarith))
    have him : (Complex.log (1 - 4 * c / (w - 1) ^ 2) / 2).im =
        Complex.arg (1 - 4 * c / (w - 1) ^ 2) / 2 := by
      rw [Complex.div_ofNat_im, Complex.log_im]
    rw [him]
    constructor <;> linarith [(abs_lt.mp harg).1, (abs_lt.mp harg).2, Real.pi_pos]
  have hs_add_one : 1 ≤ ‖s + 1‖ := by
    have hre : 1 ≤ (s + 1).re := by simp; linarith
    exact hre.trans (Complex.re_le_norm _)
  have hs_sub_one : ‖s - 1‖ ≤ ‖ζ‖ := by
    have hprod : (s - 1) * (s + 1) = ζ := by
      calc (s - 1) * (s + 1) = s ^ 2 - 1 := by ring
        _ = (1 + ζ) - 1 := by rw [hs_sq, h1ζ_eq]
        _ = ζ := by ring
    have hnorm_prod : ‖s - 1‖ * ‖s + 1‖ = ‖ζ‖ := by rw [← norm_mul, hprod]
    nlinarith [norm_nonneg (s - 1)]
  have hdist8 : ‖normJoukowskiInv c w - (w - 1)‖ ≤ 1 / 8 := by
    have heq : normJoukowskiInv c w - (w - 1) = (w - 1) * (s - 1) / 2 := by
      dsimp [normJoukowskiInv, s]
      ring
    rw [heq, norm_div, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have hbound : ‖w - 1‖ * ‖s - 1‖ ≤ ‖w - 1‖ * (4 * ‖c‖ / ‖w - 1‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖s - 1‖ ≤ ‖ζ‖ := hs_sub_one
        _ = 4 * ‖c‖ / ‖w - 1‖ ^ 2 := by
          dsimp [ζ]
          rw [norm_div, norm_mul, norm_neg, norm_pow]
          have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
          rw [h4]
    have hsimp : ‖w - 1‖ * (4 * ‖c‖ / ‖w - 1‖ ^ 2) / 2 = 2 * ‖c‖ / ‖w - 1‖ := by
      field_simp [norm_ne_zero_iff.mpr hw1_ne]
      ring
    have hle : 2 * ‖c‖ / ‖w - 1‖ ≤ 1 / 8 := by
      rw [div_le_iff₀ (by linarith : 0 < ‖w - 1‖)]
      nlinarith
    linarith
  have hdist : ‖normJoukowskiInv c w - (w - 1)‖ ≤ 1 / 4 := by linarith
  have hre_lt : (normJoukowskiInv c w).re < w.re - 3 / 4 := by
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hdist8)).2
    simp only [Complex.sub_re, Complex.one_re] at h1
    linarith
  have hne0 : normJoukowskiInv c w ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hre_lt
    linarith
  have hright_inv : normJoukowski c (normJoukowskiInv c w) = w := by
    have hquad : (normJoukowskiInv c w) ^ 2 - (w - 1) * normJoukowskiInv c w + c = 0 := by
      dsimp [normJoukowskiInv]
      change ((w - 1) * (1 + s) / 2) ^ 2 - (w - 1) * ((w - 1) * (1 + s) / 2) + c = 0
      calc ((w - 1) * (1 + s) / 2) ^ 2 - (w - 1) * ((w - 1) * (1 + s) / 2) + c
          = (w - 1) ^ 2 / 4 * (s ^ 2 - 1) + c := by ring
        _ = (w - 1) ^ 2 / 4 * (-4 * c / (w - 1) ^ 2) + c := by rw [hs_sq]; ring
        _ = 0 := by field_simp [hw1_ne]; ring
    dsimp [normJoukowski]
    field_simp [hne0]
    linear_combination hquad
  exact ⟨hdiff, hdist, hre_lt, hne0, hright_inv⟩

private lemma normJoukowskiInv_left_inv {c : ℂ} {R₁ : ℝ} (hR₁ : 8 ≤ R₁) (hRc : 16 * ‖c‖ ≤ R₁)
    {v : ℂ} (hv : v.re < -R₁) (hGv : (normJoukowski c v).re < -R₁) :
    normJoukowskiInv c (normJoukowski c v) = v := by
  set w := normJoukowski c v
  set u := normJoukowskiInv c w
  have hu_props := normJoukowskiInv_props hR₁ hRc hGv
  have hv_ne : v ≠ 0 := by intro h0; rw [h0] at hv; simp at hv; linarith
  have hv_norm : R₁ < ‖v‖ := by
    have h1 := Complex.abs_re_le_norm v
    have h2 : R₁ < |v.re| := by rw [abs_of_neg (by linarith)]; linarith
    exact h2.trans_le h1
  have hu_norm : R₁ < ‖u‖ := by
    have hre : u.re < -R₁ := by linarith [hu_props.2.2.1]
    have h1 := Complex.abs_re_le_norm u
    have h2 : R₁ < |u.re| := by rw [abs_of_neg (by linarith)]; linarith
    exact h2.trans_le h1
  have hquad_v : v ^ 2 - (w - 1) * v + c = 0 := by
    dsimp [w, normJoukowski]
    field_simp [hv_ne]
    ring
  have hquad_u : u ^ 2 - (w - 1) * u + c = 0 := by
    have h := hu_props.2.2.2.2
    have hu_ne : u ≠ 0 := hu_props.2.2.2.1
    dsimp [normJoukowski] at h
    have h1 : u * (u + 1 + c / u) = u * w := congrArg (u * ·) h
    field_simp [hu_ne] at h1
    linear_combination h1
  by_contra hne
  have hsub : (u - v) * (u + v - (w - 1)) = 0 := by linear_combination hquad_u - hquad_v
  have hsum : u + v = w - 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne))
  have hprod : u * v = c := by linear_combination -hquad_v + v * hsum
  have hnorm_eq : ‖u‖ * ‖v‖ = ‖c‖ := by rw [← norm_mul, hprod]
  nlinarith [norm_nonneg c]

/-! ### Section 3: Attracting and Repelling Fatou Coordinates -/

private lemma sum_inv_sq_le {R₁ : ℝ} (hR₁ : 16 ≤ R₁) (m n : ℕ) (hmn : m ≤ n) :
    ∑ j ∈ Finset.Ico m n, (1 : ℝ) / (R₁ + (3 / 4 : ℝ) * j) ^ 2 ≤
      (4 / 3 : ℝ) / (R₁ + (3 / 4 : ℝ) * m - 3 / 4) := by
  set g : ℕ → ℝ := fun j => (4 / 3 : ℝ) / (R₁ + (3 / 4 : ℝ) * j - 3 / 4)
  have hstep_le : ∀ j : ℕ, (1 : ℝ) / (R₁ + (3 / 4 : ℝ) * j) ^ 2 ≤ g j - g (j + 1) := by
    intro j
    set x : ℝ := R₁ + (3 / 4 : ℝ) * j
    have hx : 16 ≤ x := by
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      dsimp [x]
      linarith
    have h1 : R₁ + (3 / 4 : ℝ) * ((j + 1 : ℕ) : ℝ) - 3 / 4 = x := by
      dsimp [x]
      push_cast
      ring
    dsimp only [g]
    rw [h1]
    have hx0 : x ≠ 0 := by linarith
    have hx34 : x - 3 / 4 ≠ 0 := by linarith
    have hdiff : (4 / 3 : ℝ) / (x - 3 / 4) - (4 / 3 : ℝ) / x = 1 / ((x - 3 / 4) * x) := by
      rw [div_sub_div _ _ hx34 hx0,
        div_eq_div_iff (mul_ne_zero hx34 hx0) (mul_ne_zero hx34 hx0)]
      ring
    rw [hdiff]
    exact div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)
  have htele : ∑ j ∈ Finset.Ico m n, (g j - g (j + 1)) = g m - g n := by
    have h1 := Finset.sum_Ico_sub (f := g) hmn
    have h2 : ∑ j ∈ Finset.Ico m n, (g j - g (j + 1)) =
        -(∑ j ∈ Finset.Ico m n, (g (j + 1) - g j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h2, h1]
    ring
  have hle := Finset.sum_le_sum (s := Finset.Ico m n) fun j _ => hstep_le j
  rw [htele] at hle
  have hpos : 0 ≤ g n := by
    dsimp [g]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : 0 < R₁ + (3 / 4 : ℝ) * n - 3 / 4 := by linarith
    positivity
  dsimp [g] at hle hpos
  linarith

/-- Generic uniform Weierstrass construction of a Fatou coordinate on a half-plane, yielding
`‖Φ v - v‖` control and `‖deriv Φ v - 1‖ ≤ 1 / 4`. -/
theorem exists_attracting_fatou_coord (c : ℂ) :
    ∃ R₁ : ℝ, 16 ≤ R₁ ∧ 32 * ‖c‖ ≤ R₁ ∧
      ∃ Φ : ℂ → ℂ,
        DifferentiableOn ℂ Φ {v : ℂ | R₁ < v.re} ∧
        (∀ v : ℂ, R₁ < v.re → (normJoukowski c v).re > v.re + 3 / 4) ∧
        (∀ v : ℂ, R₁ < v.re → Φ (normJoukowski c v) = Φ v + 1) ∧
        (∀ v : ℂ, R₁ < v.re → ‖Φ v - (v - c * Complex.log v)‖ ≤ 1 / 8) ∧
        (∀ v : ℂ, R₁ + 2 < v.re → ‖deriv Φ v - 1‖ ≤ 1 / 4) := by
  -- Pick `R₁` sufficiently large so the telescoping error sum is bounded by `1 / 8` and
  -- Cauchy's estimate on unit balls gives `‖Φ' - 1‖ ≤ 1 / 4`.
  set K : ℝ := ‖c‖ * (‖c‖ + 4) + 1
  have hK : 0 < K := by positivity
  set R₁ : ℝ := max (max 16 (32 * ‖c‖)) (max (64 * K) (32 * ‖c‖ + 16))
  have hR₁_16 : 16 ≤ R₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hR₁_c : 32 * ‖c‖ ≤ R₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hR₁_K : 64 * K ≤ R₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hstep : ∀ v : ℂ, R₁ < v.re → v.re + 3 / 4 < (normJoukowski c v).re := by
    intro v hv
    have hv_norm : R₁ < ‖v‖ := hv.trans_le (Complex.re_le_norm v)
    have hcv : ‖c / v‖ ≤ 1 / 32 := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      nlinarith
    have hre : -(1 / 32 : ℝ) ≤ (c / v).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans hcv)).1
    simp only [normJoukowski, Complex.add_re, Complex.one_re]
    linarith
  have hiter_re : ∀ (k : ℕ) (v : ℂ), R₁ < v.re →
      R₁ + (3 / 4 : ℝ) * k < ((normJoukowski c)^[k] v).re := by
    intro k v hv
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk : R₁ < ((normJoukowski c)^[k] v).re := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have hs := hstep _ hk
      push_cast
      linarith
  have hiter_diff : ∀ k : ℕ, DifferentiableOn ℂ ((normJoukowski c)^[k]) {v : ℂ | R₁ < v.re} := by
    intro k
    induction k with
    | zero => exact differentiableOn_id
    | succ k ih =>
      have hmaps : MapsTo ((normJoukowski c)^[k]) {v : ℂ | R₁ < v.re} {v : ℂ | R₁ < v.re} := by
        intro v hv
        have hk := hiter_re k v hv
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        change R₁ < ((normJoukowski c)^[k] v).re
        linarith
      have hG_diff : DifferentiableOn ℂ (normJoukowski c) {v : ℂ | R₁ < v.re} := by
        refine (differentiableOn_id.add (differentiableOn_const 1)).add
          ((differentiableOn_const c).div differentiableOn_id fun v hv h0 => ?_)
        rw [h0] at hv
        simp at hv
        linarith
      simpa only [Function.iterate_succ'] using hG_diff.comp ih hmaps
  -- Approximants `a k v = G^[k] v - k - c * log (G^[k] v)`.
  set a : ℕ → ℂ → ℂ := fun k v =>
    (normJoukowski c)^[k] v - (k : ℂ) - c * Complex.log ((normJoukowski c)^[k] v)
  have ha_diff : ∀ k : ℕ, DifferentiableOn ℂ (a k) {v : ℂ | R₁ < v.re} := by
    intro k
    refine ((hiter_diff k).sub (differentiableOn_const _)).sub
      ((differentiableOn_const c).mul ?_)
    intro v hv
    have hre : 0 < ((normJoukowski c)^[k] v).re := by
      have hk := hiter_re k v hv
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hslit : (normJoukowski c)^[k] v ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl hre)
    exact ((Complex.differentiableAt_log hslit).comp_differentiableWithinAt v (hiter_diff k v hv))
  have hdelta_bound : ∀ (k : ℕ) (v : ℂ), R₁ < v.re →
      ‖a (k + 1) v - a k v‖ ≤ K / (R₁ + (3 / 4 : ℝ) * k) ^ 2 := by
    intro k v hv
    set vk : ℂ := (normJoukowski c)^[k] v
    have hvk_re : R₁ + (3 / 4 : ℝ) * k < vk.re := hiter_re k v hv
    have hR_pos : 0 < R₁ + (3 / 4 : ℝ) * k := by positivity
    have hvk_norm : R₁ + (3 / 4 : ℝ) * k < ‖vk‖ := hvk_re.trans_le (Complex.re_le_norm vk)
    have hvk_ne : vk ≠ 0 := norm_pos_iff.mp (by linarith)
    set z : ℂ := vk⁻¹ + c / vk ^ 2
    have hz_norm : ‖z‖ ≤ 2 / ‖vk‖ := by
      have h1 : ‖z‖ ≤ ‖vk⁻¹‖ + ‖c / vk ^ 2‖ := norm_add_le _ _
      rw [norm_inv, norm_div, norm_pow] at h1
      have hcv : ‖c‖ / ‖vk‖ ≤ 1 := by
        rw [div_le_one (by linarith)]
        nlinarith
      have h2 : ‖c‖ / ‖vk‖ ^ 2 ≤ 1 / ‖vk‖ := by
        rw [sq, div_mul_eq_div_div]
        exact div_le_div_of_nonneg_right hcv (norm_nonneg vk)
      calc ‖z‖ ≤ ‖vk‖⁻¹ + ‖c‖ / ‖vk‖ ^ 2 := h1
        _ ≤ 1 / ‖vk‖ + 1 / ‖vk‖ := by rw [← one_div]; linarith
        _ = 2 / ‖vk‖ := by ring
    have hz_half : ‖z‖ ≤ 1 / 2 := by
      have h1 : 2 / ‖vk‖ ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      exact hz_norm.trans h1
    have h1z_re : 0 < (1 + z).re := by
      have h1 := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz_half)).1
      simp only [Complex.add_re, Complex.one_re]
      linarith
    have hprod : normJoukowski c vk = vk * (1 + z) := by
      dsimp [normJoukowski, z]
      field_simp [hvk_ne]
      ring
    have hlog_sub : Complex.log (normJoukowski c vk) - Complex.log vk = Complex.log (1 + z) := by
      rw [hprod, log_mul_of_re_pos (by linarith) h1z_re]
      ring
    have hdiff_eq : a (k + 1) v - a k v =
        c * (vk⁻¹ - Complex.log (1 + z)) := by
      have hiter1 : (normJoukowski c)^[k + 1] v = normJoukowski c vk :=
        Function.iterate_succ_apply' (normJoukowski c) k v
      change ((normJoukowski c)^[k + 1] v - ((k + 1 : ℕ) : ℂ) -
          c * Complex.log ((normJoukowski c)^[k + 1] v)) -
          (vk - (k : ℂ) - c * Complex.log vk) = c * (vk⁻¹ - Complex.log (1 + z))
      rw [hiter1]
      have hGsub : normJoukowski c vk - vk - 1 = c * vk⁻¹ := by
        dsimp [normJoukowski]
        rw [div_eq_mul_inv]
        ring
      push_cast
      linear_combination hGsub - c * hlog_sub
    rw [hdiff_eq, norm_mul]
    have hinner : ‖vk⁻¹ - Complex.log (1 + z)‖ ≤ (‖c‖ + 4) / ‖vk‖ ^ 2 := by
      have hsplit : vk⁻¹ - Complex.log (1 + z) = (z - Complex.log (1 + z)) - c / vk ^ 2 := by
        dsimp [z]; ring
      rw [hsplit]
      have hlog_err : ‖z - Complex.log (1 + z)‖ ≤ ‖z‖ ^ 2 := by
        rw [norm_sub_rev]
        exact norm_log_one_add_sub_self_le_sq hz_half
      calc ‖(z - Complex.log (1 + z)) - c / vk ^ 2‖
          ≤ ‖z - Complex.log (1 + z)‖ + ‖c / vk ^ 2‖ := norm_sub_le _ _
        _ ≤ ‖z‖ ^ 2 + ‖c‖ / ‖vk‖ ^ 2 := by
          rw [norm_div, norm_pow]
          linarith
        _ ≤ (2 / ‖vk‖) ^ 2 + ‖c‖ / ‖vk‖ ^ 2 := by
          gcongr
        _ = (‖c‖ + 4) / ‖vk‖ ^ 2 := by ring
    calc ‖c‖ * ‖vk⁻¹ - Complex.log (1 + z)‖
        ≤ ‖c‖ * ((‖c‖ + 4) / ‖vk‖ ^ 2) := mul_le_mul_of_nonneg_left hinner (norm_nonneg c)
      _ = ‖c‖ * (‖c‖ + 4) / ‖vk‖ ^ 2 := by ring
      _ ≤ K / ‖vk‖ ^ 2 := by
        gcongr
        dsimp [K]
        linarith
      _ ≤ K / (R₁ + (3 / 4 : ℝ) * k) ^ 2 := by
        gcongr
  have hcauchy_bound : ∀ (m n : ℕ), m ≤ n → ∀ v : ℂ, R₁ < v.re →
      ‖a n v - a m v‖ ≤ K * ((4 / 3 : ℝ) / (R₁ + (3 / 4 : ℝ) * m - 3 / 4)) := by
    intro m n hmn v hv
    have htele : a n v - a m v = ∑ j ∈ Finset.Ico m n, (a (j + 1) v - a j v) :=
      (Finset.sum_Ico_sub (f := fun j => a j v) hmn).symm
    rw [htele]
    calc ‖∑ j ∈ Finset.Ico m n, (a (j + 1) v - a j v)‖
        ≤ ∑ j ∈ Finset.Ico m n, ‖a (j + 1) v - a j v‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico m n, K / (R₁ + (3 / 4 : ℝ) * j) ^ 2 :=
        Finset.sum_le_sum fun j _ => hdelta_bound j v hv
      _ = K * ∑ j ∈ Finset.Ico m n, (1 : ℝ) / (R₁ + (3 / 4 : ℝ) * j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ K * ((4 / 3 : ℝ) / (R₁ + (3 / 4 : ℝ) * m - 3 / 4)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le hR₁_16 m n hmn) hK.le
  -- Uniform Cauchy on `{v | R₁ < v.re}` gives uniform limit `Φ`.
  have huc : UniformCauchySeqOn a atTop {v : ℂ | R₁ < v.re} := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * (4 / 3 * K / ε + 1) / 3)
    refine ⟨N, fun m hm n hn v hv => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm, norm_sub_rev]
    refine (hcauchy_bound m n hmn v hv).trans_lt ?_
    have hden : 0 < R₁ + (3 / 4 : ℝ) * m - 3 / 4 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hm_cast : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    rw [mul_div_assoc', div_lt_iff₀ hden]
    have h1 : 4 / 3 * K / ε < (3 / 4 : ℝ) * m - 3 / 4 := by linarith
    have h2 : 4 / 3 * K < ε * ((3 / 4 : ℝ) * m - 3 / 4) := by
      have := (div_lt_iff₀ hε).mp h1
      linarith
    nlinarith
  have hlim_ex : ∀ v ∈ {v : ℂ | R₁ < v.re}, ∃ L : ℂ, Tendsto (fun k => a k v) atTop (𝓝 L) := by
    intro v hv
    exact cauchySeq_tendsto_of_complete (huc.cauchySeq hv)
  set Φ : ℂ → ℂ := fun v => limUnder atTop (fun k => a k v)
  have htend : TendstoUniformlyOn a Φ atTop {v : ℂ | R₁ < v.re} := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp huc (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk v hv => ?_⟩
    obtain ⟨L, hL⟩ := hlim_ex v hv
    have hΦv : Φ v = L := hL.limUnder_eq
    rw [hΦv, dist_comm]
    have hle : dist (a k v) L ≤ ε / 2 :=
      le_of_tendsto (tendsto_const_nhds.dist hL)
        (Filter.eventually_atTop.mpr ⟨N, fun j hj => (hN k hk j hj v hv).le⟩)
    linarith
  have hopen : IsOpen {v : ℂ | R₁ < v.re} := isOpen_lt continuous_const Complex.continuous_re
  have hΦ_diff : DifferentiableOn ℂ Φ {v : ℂ | R₁ < v.re} :=
    htend.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall ha_diff) hopen
  have hΦ_conj : ∀ v : ℂ, R₁ < v.re → Φ (normJoukowski c v) = Φ v + 1 := by
    intro v hv
    have hGv : R₁ < (normJoukowski c v).re := by linarith [hstep v hv]
    have h1 : Tendsto (fun k => a k (normJoukowski c v)) atTop (𝓝 (Φ (normJoukowski c v))) :=
      htend.tendsto_at hGv
    have h2 : Tendsto (fun k => a (k + 1) v + 1) atTop (𝓝 (Φ v + 1)) :=
      ((htend.tendsto_at hv).comp (tendsto_add_atTop_nat 1)).add tendsto_const_nhds
    have heq : ∀ k : ℕ, a k (normJoukowski c v) = a (k + 1) v + 1 := by
      intro k
      dsimp [a]
      push_cast
      ring
    simp_rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hΦ_approx : ∀ v : ℂ, R₁ < v.re → ‖Φ v - (v - c * Complex.log v)‖ ≤ 1 / 8 := by
    intro v hv
    have ha0 : a 0 v = v - c * Complex.log v := by simp [a]
    rw [← ha0]
    have ht : Tendsto (fun n => ‖a n v - a 0 v‖) atTop (𝓝 ‖Φ v - a 0 v‖) :=
      ((htend.tendsto_at hv).sub tendsto_const_nhds).norm
    have hbound : ∀ n : ℕ, ‖a n v - a 0 v‖ ≤ 1 / 8 := by
      intro n
      refine (hcauchy_bound 0 n (Nat.zero_le n) v hv).trans ?_
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < R₁ - 3 / 4)]
      nlinarith
    exact le_of_tendsto ht (Eventually.of_forall hbound)
  have hΦ_deriv : ∀ v : ℂ, R₁ + 2 < v.re → ‖deriv Φ v - 1‖ ≤ 1 / 4 := by
    intro v hv
    set g : ℂ → ℂ := fun z => Φ z - (z - c * Complex.log z)
    have hsub : closedBall v 1 ⊆ {z : ℂ | R₁ < z.re} := by
      intro z hz
      have hzv : ‖z - v‖ ≤ 1 := mem_closedBall_iff_norm.mp hz
      have hre : -(1 : ℝ) ≤ (z - v).re := (abs_le.mp ((Complex.abs_re_le_norm _).trans hzv)).1
      simp only [Complex.sub_re] at hre
      change R₁ < z.re
      linarith
    have hg_diff : DifferentiableOn ℂ g {z : ℂ | R₁ < z.re} := by
      refine hΦ_diff.sub (differentiableOn_id.sub ((differentiableOn_const c).mul fun z hz => ?_))
      exact (Complex.differentiableAt_log
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by dsimp at hz; linarith)))).differentiableWithinAt
    have hg_dc : DiffContOnCl ℂ g (ball v 1) :=
      ⟨hg_diff.mono (ball_subset_closedBall.trans hsub),
        hg_diff.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
    have hg_deriv_bound : ‖deriv g v‖ ≤ 1 / 8 := by
      have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hg_dc
        (C := 1 / 8) fun z hz => hΦ_approx z (hsub (sphere_subset_closedBall hz))
      simpa using h1
    have hv_mem : v ∈ {z : ℂ | R₁ < z.re} := by dsimp; linarith
    have hΦ_at : DifferentiableAt ℂ Φ v :=
      (hΦ_diff v hv_mem).differentiableAt (hopen.mem_nhds hv_mem)
    have hlog_at : HasDerivAt Complex.log v⁻¹ v :=
      Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))
    have hg_at : HasDerivAt g (deriv Φ v - (1 - c * v⁻¹)) v :=
      hΦ_at.hasDerivAt.sub ((hasDerivAt_id v).sub (hlog_at.const_mul c))
    have hdg : deriv Φ v - 1 = deriv g v - c * v⁻¹ := by
      rw [hg_at.deriv]
      ring
    rw [hdg]
    have hcv : ‖c * v⁻¹‖ ≤ 1 / 8 := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀]
      · have hvn : R₁ < ‖v‖ := (by linarith : R₁ < v.re).trans_le (Complex.re_le_norm v)
        nlinarith
      · exact (by linarith : (0 : ℝ) < v.re).trans_le (Complex.re_le_norm v)
    calc ‖deriv g v - c * v⁻¹‖ ≤ ‖deriv g v‖ + ‖c * v⁻¹‖ := norm_sub_le _ _
      _ ≤ 1 / 8 + 1 / 8 := add_le_add hg_deriv_bound hcv
      _ = 1 / 4 := by norm_num
  exact ⟨R₁, hR₁_16, hR₁_c, Φ, hΦ_diff, hstep, hΦ_conj, hΦ_approx, hΦ_deriv⟩

/-- Repelling Fatou coordinate `Φ_-` on a left half-plane `{w | w.re < -R₁}` satisfying
`Φ_- (normJoukowski c v) = Φ_- v + 1` and `‖deriv Φ_- w - 1‖ ≤ 1 / 4` (hence univalent on
`{w | w.re < -(R₁ + 2)}`). -/
theorem exists_repelling_fatou_coord (c : ℂ) :
    ∃ R₁ : ℝ, 16 ≤ R₁ ∧ 32 * ‖c‖ ≤ R₁ ∧
      ∃ Φ : ℂ → ℂ,
        DifferentiableOn ℂ Φ {w : ℂ | w.re < -R₁} ∧
        (∀ w : ℂ, w.re < -R₁ → (normJoukowski c w).re < -R₁ →
          Φ (normJoukowski c w) = Φ w + 1) ∧
        (∀ w : ℂ, w.re < -(R₁ + 2) → ‖deriv Φ w - 1‖ ≤ 1 / 4) ∧
        InjOn Φ {w : ℂ | w.re < -(R₁ + 2)} := by
  set K : ℝ := ‖c‖ * (‖c‖ + 4) + 1
  have hK : 0 < K := by positivity
  set R₁ : ℝ := max (max 16 (32 * ‖c‖)) (max (64 * K) (32 * ‖c‖ + 16))
  have hR₁_16 : 16 ≤ R₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hR₁_8 : 8 ≤ R₁ := by linarith
  have hR₁_c : 32 * ‖c‖ ≤ R₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hR₁_16c : 16 * ‖c‖ ≤ R₁ := by linarith [norm_nonneg c]
  have hR₁_K : 64 * K ≤ R₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hiter_re : ∀ (k : ℕ) (w : ℂ), w.re < -R₁ →
      ((normJoukowskiInv c)^[k] w).re < -(R₁ + (3 / 4 : ℝ) * k) := by
    intro k w hw
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk : ((normJoukowskiInv c)^[k] w).re < -R₁ := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have hs := (normJoukowskiInv_props hR₁_8 hR₁_16c hk).2.2.1
      push_cast
      linarith
  have hiter_diff : ∀ k : ℕ,
      DifferentiableOn ℂ ((normJoukowskiInv c)^[k]) {w : ℂ | w.re < -R₁} := by
    intro k
    induction k with
    | zero => exact differentiableOn_id
    | succ k ih =>
      have hmaps : MapsTo ((normJoukowskiInv c)^[k]) {w : ℂ | w.re < -R₁} {w : ℂ | w.re < -R₁} := by
        intro w hw
        have hk := hiter_re k w hw
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        change ((normJoukowskiInv c)^[k] w).re < -R₁
        linarith
      have hG_diff : DifferentiableOn ℂ (normJoukowskiInv c) {w : ℂ | w.re < -R₁} := fun w hw =>
        (normJoukowskiInv_props hR₁_8 hR₁_16c hw).1.differentiableWithinAt
      simpa only [Function.iterate_succ'] using hG_diff.comp ih hmaps
  set a : ℕ → ℂ → ℂ := fun k w =>
    (normJoukowskiInv c)^[k] w + (k : ℂ) - c * Complex.log (-((normJoukowskiInv c)^[k] w))
  have ha_diff : ∀ k : ℕ, DifferentiableOn ℂ (a k) {w : ℂ | w.re < -R₁} := by
    intro k
    refine ((hiter_diff k).add (differentiableOn_const _)).sub
      ((differentiableOn_const c).mul ?_)
    intro w hw
    have hre : 0 < (-((normJoukowskiInv c)^[k] w)).re := by
      have hk := hiter_re k w hw
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      simp only [Complex.neg_re]
      linarith
    have hslit : -((normJoukowskiInv c)^[k] w) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl hre)
    exact (Complex.differentiableAt_log hslit).comp_differentiableWithinAt w
      (hiter_diff k w hw).neg
  have hdelta_bound : ∀ (k : ℕ) (w : ℂ), w.re < -R₁ →
      ‖a (k + 1) w - a k w‖ ≤ K / (R₁ + (3 / 4 : ℝ) * k) ^ 2 := by
    intro k w hw
    set wk : ℂ := (normJoukowskiInv c)^[k] w
    set wk1 : ℂ := normJoukowskiInv c wk
    have hwk_re : wk.re < -(R₁ + (3 / 4 : ℝ) * k) := hiter_re k w hw
    have hwk_lt : wk.re < -R₁ := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hprops := normJoukowskiInv_props hR₁_8 hR₁_16c hwk_lt
    have hwk1_re : wk1.re < -(R₁ + (3 / 4 : ℝ) * k) := by
      have := hprops.2.2.1
      linarith
    have hR_pos : 0 < R₁ + (3 / 4 : ℝ) * k := by positivity
    have hwk1_norm : R₁ + (3 / 4 : ℝ) * k < ‖wk1‖ := by
      have h1 := Complex.abs_re_le_norm wk1
      have h2 : R₁ + (3 / 4 : ℝ) * k < |wk1.re| := by rw [abs_of_neg (by linarith)]; linarith
      exact h2.trans_le h1
    have hwk1_ne : wk1 ≠ 0 := hprops.2.2.2.1
    have hG_eq : normJoukowski c wk1 = wk := hprops.2.2.2.2
    set z : ℂ := wk1⁻¹ + c / wk1 ^ 2
    have hz_norm : ‖z‖ ≤ 2 / ‖wk1‖ := by
      have h1 : ‖z‖ ≤ ‖wk1⁻¹‖ + ‖c / wk1 ^ 2‖ := norm_add_le _ _
      rw [norm_inv, norm_div, norm_pow] at h1
      have hcv : ‖c‖ / ‖wk1‖ ≤ 1 := by
        rw [div_le_one (by linarith)]
        nlinarith
      have h2 : ‖c‖ / ‖wk1‖ ^ 2 ≤ 1 / ‖wk1‖ := by
        rw [sq, div_mul_eq_div_div]
        exact div_le_div_of_nonneg_right hcv (norm_nonneg wk1)
      calc ‖z‖ ≤ ‖wk1‖⁻¹ + ‖c‖ / ‖wk1‖ ^ 2 := h1
        _ ≤ 1 / ‖wk1‖ + 1 / ‖wk1‖ := by rw [← one_div]; linarith
        _ = 2 / ‖wk1‖ := by ring
    have hz_half : ‖z‖ ≤ 1 / 2 := by
      have h1 : 2 / ‖wk1‖ ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      exact hz_norm.trans h1
    have h1z_re : 0 < (1 + z).re := by
      have h1 := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz_half)).1
      simp only [Complex.add_re, Complex.one_re]
      linarith
    have hprod : -wk = (-wk1) * (1 + z) := by
      rw [← hG_eq]
      dsimp [normJoukowski, z]
      field_simp [hwk1_ne]
      ring
    have hlog_sub : Complex.log (-wk) - Complex.log (-wk1) = Complex.log (1 + z) := by
      rw [hprod, log_mul_of_re_pos (by simp only [Complex.neg_re]; linarith) h1z_re]
      ring
    have hdiff_eq : a (k + 1) w - a k w = c * (Complex.log (1 + z) - wk1⁻¹) := by
      have hiter1 : (normJoukowskiInv c)^[k + 1] w = wk1 :=
        Function.iterate_succ_apply' (normJoukowskiInv c) k w
      change ((normJoukowskiInv c)^[k + 1] w + ((k + 1 : ℕ) : ℂ) -
          c * Complex.log (-((normJoukowskiInv c)^[k + 1] w))) -
          (wk + (k : ℂ) - c * Complex.log (-wk)) = c * (Complex.log (1 + z) - wk1⁻¹)
      rw [hiter1]
      have hGsub : wk1 - wk + 1 = -(c * wk1⁻¹) := by
        rw [← hG_eq]
        dsimp [normJoukowski]
        rw [div_eq_mul_inv]
        ring
      push_cast
      linear_combination hGsub + c * hlog_sub
    rw [hdiff_eq, norm_mul]
    have hinner : ‖Complex.log (1 + z) - wk1⁻¹‖ ≤ (‖c‖ + 4) / ‖wk1‖ ^ 2 := by
      have hsplit : Complex.log (1 + z) - wk1⁻¹ = (Complex.log (1 + z) - z) + c / wk1 ^ 2 := by
        dsimp [z]; ring
      rw [hsplit]
      calc ‖(Complex.log (1 + z) - z) + c / wk1 ^ 2‖
          ≤ ‖Complex.log (1 + z) - z‖ + ‖c / wk1 ^ 2‖ := norm_add_le _ _
        _ ≤ ‖z‖ ^ 2 + ‖c‖ / ‖wk1‖ ^ 2 := by
          rw [norm_div, norm_pow]
          linarith [norm_log_one_add_sub_self_le_sq hz_half]
        _ ≤ (2 / ‖wk1‖) ^ 2 + ‖c‖ / ‖wk1‖ ^ 2 := by gcongr
        _ = (‖c‖ + 4) / ‖wk1‖ ^ 2 := by ring
    calc ‖c‖ * ‖Complex.log (1 + z) - wk1⁻¹‖
        ≤ ‖c‖ * ((‖c‖ + 4) / ‖wk1‖ ^ 2) := mul_le_mul_of_nonneg_left hinner (norm_nonneg c)
      _ = ‖c‖ * (‖c‖ + 4) / ‖wk1‖ ^ 2 := by ring
      _ ≤ K / ‖wk1‖ ^ 2 := by gcongr; dsimp [K]; linarith
      _ ≤ K / (R₁ + (3 / 4 : ℝ) * k) ^ 2 := by gcongr
  have hcauchy_bound : ∀ (m n : ℕ), m ≤ n → ∀ w : ℂ, w.re < -R₁ →
      ‖a n w - a m w‖ ≤ K * ((4 / 3 : ℝ) / (R₁ + (3 / 4 : ℝ) * m - 3 / 4)) := by
    intro m n hmn w hw
    have htele : a n w - a m w = ∑ j ∈ Finset.Ico m n, (a (j + 1) w - a j w) :=
      (Finset.sum_Ico_sub (f := fun j => a j w) hmn).symm
    rw [htele]
    calc ‖∑ j ∈ Finset.Ico m n, (a (j + 1) w - a j w)‖
        ≤ ∑ j ∈ Finset.Ico m n, ‖a (j + 1) w - a j w‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico m n, K / (R₁ + (3 / 4 : ℝ) * j) ^ 2 :=
        Finset.sum_le_sum fun j _ => hdelta_bound j w hw
      _ = K * ∑ j ∈ Finset.Ico m n, (1 : ℝ) / (R₁ + (3 / 4 : ℝ) * j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ K * ((4 / 3 : ℝ) / (R₁ + (3 / 4 : ℝ) * m - 3 / 4)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le hR₁_16 m n hmn) hK.le
  have huc : UniformCauchySeqOn a atTop {w : ℂ | w.re < -R₁} := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * (4 / 3 * K / ε + 1) / 3)
    refine ⟨N, fun m hm n hn w hw => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm, norm_sub_rev]
    refine (hcauchy_bound m n hmn w hw).trans_lt ?_
    have hden : 0 < R₁ + (3 / 4 : ℝ) * m - 3 / 4 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hm_cast : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    rw [mul_div_assoc', div_lt_iff₀ hden]
    have h1 : 4 / 3 * K / ε < (3 / 4 : ℝ) * m - 3 / 4 := by linarith
    have h2 : 4 / 3 * K < ε * ((3 / 4 : ℝ) * m - 3 / 4) := by
      have := (div_lt_iff₀ hε).mp h1
      linarith
    nlinarith
  set Φ : ℂ → ℂ := fun w => limUnder atTop (fun k => a k w)
  have htend : TendstoUniformlyOn a Φ atTop {w : ℂ | w.re < -R₁} := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp huc (ε / 2) (half_pos hε)
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk w hw => ?_⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (huc.cauchySeq hw)
    have hΦw : Φ w = L := hL.limUnder_eq
    rw [hΦw, dist_comm]
    have hle : dist (a k w) L ≤ ε / 2 :=
      le_of_tendsto (tendsto_const_nhds.dist hL)
        (Filter.eventually_atTop.mpr ⟨N, fun j hj => (hN k hk j hj w hw).le⟩)
    linarith
  have hopen : IsOpen {w : ℂ | w.re < -R₁} := isOpen_lt Complex.continuous_re continuous_const
  have hΦ_diff : DifferentiableOn ℂ Φ {w : ℂ | w.re < -R₁} :=
    htend.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall ha_diff) hopen
  have hΦ_inv : ∀ w : ℂ, w.re < -R₁ → Φ (normJoukowskiInv c w) = Φ w - 1 := by
    intro w hw
    have hGw : (normJoukowskiInv c w).re < -R₁ := by
      linarith [(normJoukowskiInv_props hR₁_8 hR₁_16c hw).2.2.1]
    have h1 : Tendsto (fun k => a k (normJoukowskiInv c w)) atTop (𝓝 (Φ (normJoukowskiInv c w))) :=
      htend.tendsto_at hGw
    have h2 : Tendsto (fun k => a (k + 1) w - 1) atTop (𝓝 (Φ w - 1)) :=
      ((htend.tendsto_at hw).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
    have heq : ∀ k : ℕ, a k (normJoukowskiInv c w) = a (k + 1) w - 1 := by
      intro k
      dsimp [a]
      push_cast
      ring
    simp_rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hΦ_conj : ∀ w : ℂ, w.re < -R₁ → (normJoukowski c w).re < -R₁ →
      Φ (normJoukowski c w) = Φ w + 1 := by
    intro w hw hGw
    have h1 := hΦ_inv (normJoukowski c w) hGw
    rw [normJoukowskiInv_left_inv hR₁_8 hR₁_16c hw hGw] at h1
    linear_combination -h1
  have hΦ_approx : ∀ w : ℂ, w.re < -R₁ → ‖Φ w - (w - c * Complex.log (-w))‖ ≤ 1 / 8 := by
    intro w hw
    have ha0 : a 0 w = w - c * Complex.log (-w) := by simp [a]
    rw [← ha0]
    have ht : Tendsto (fun n => ‖a n w - a 0 w‖) atTop (𝓝 ‖Φ w - a 0 w‖) :=
      ((htend.tendsto_at hw).sub tendsto_const_nhds).norm
    have hbound : ∀ n : ℕ, ‖a n w - a 0 w‖ ≤ 1 / 8 := by
      intro n
      refine (hcauchy_bound 0 n (Nat.zero_le n) w hw).trans ?_
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < R₁ - 3 / 4)]
      nlinarith
    exact le_of_tendsto ht (Eventually.of_forall hbound)
  have hΦ_deriv : ∀ w : ℂ, w.re < -(R₁ + 2) → ‖deriv Φ w - 1‖ ≤ 1 / 4 := by
    intro w hw
    set g : ℂ → ℂ := fun z => Φ z - (z - c * Complex.log (-z))
    have hsub : closedBall w 1 ⊆ {z : ℂ | z.re < -R₁} := by
      intro z hz
      have hzw : ‖z - w‖ ≤ 1 := mem_closedBall_iff_norm.mp hz
      have hre : (z - w).re ≤ 1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hzw)).2
      simp only [Complex.sub_re] at hre
      change z.re < -R₁
      linarith
    have hg_diff : DifferentiableOn ℂ g {z : ℂ | z.re < -R₁} := by
      refine hΦ_diff.sub (differentiableOn_id.sub ((differentiableOn_const c).mul fun z hz => ?_))
      have hslit : -z ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; dsimp at hz; linarith))
      exact (Complex.differentiableAt_log hslit).comp_differentiableWithinAt z
        differentiableWithinAt_id.neg
    have hg_dc : DiffContOnCl ℂ g (ball w 1) :=
      ⟨hg_diff.mono (ball_subset_closedBall.trans hsub),
        hg_diff.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
    have hg_deriv_bound : ‖deriv g w‖ ≤ 1 / 8 := by
      have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hg_dc
        (C := 1 / 8) fun z hz => hΦ_approx z (hsub (sphere_subset_closedBall hz))
      simpa using h1
    have hw_mem : w ∈ {z : ℂ | z.re < -R₁} := by dsimp; linarith
    have hΦ_at : DifferentiableAt ℂ Φ w :=
      (hΦ_diff w hw_mem).differentiableAt (hopen.mem_nhds hw_mem)
    have hlog_at : HasDerivAt (fun z : ℂ => Complex.log (-z)) w⁻¹ w := by
      have hslit : -w ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      have hc := (Complex.hasDerivAt_log hslit).comp w (hasDerivAt_id w).neg
      have hval : (-w)⁻¹ * (-1 : ℂ) = w⁻¹ := by rw [inv_neg]; ring
      simpa only [Function.comp_def, hval] using hc
    have hg_at : HasDerivAt g (deriv Φ w - (1 - c * w⁻¹)) w :=
      hΦ_at.hasDerivAt.sub ((hasDerivAt_id w).sub (hlog_at.const_mul c))
    have hdg : deriv Φ w - 1 = deriv g w - c * w⁻¹ := by
      rw [hg_at.deriv]
      ring
    rw [hdg]
    have hcw : ‖c * w⁻¹‖ ≤ 1 / 8 := by
      have hwn : R₁ < ‖w‖ := by
        have h1 := Complex.abs_re_le_norm w
        have h2 : R₁ < |w.re| := by rw [abs_of_neg (by linarith)]; linarith
        exact h2.trans_le h1
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      nlinarith
    calc ‖deriv g w - c * w⁻¹‖ ≤ ‖deriv g w‖ + ‖c * w⁻¹‖ := norm_sub_le _ _
      _ ≤ 1 / 8 + 1 / 8 := add_le_add hg_deriv_bound hcw
      _ = 1 / 4 := by norm_num
  have hΦ_inj : InjOn Φ {w : ℂ | w.re < -(R₁ + 2)} := by
    intro w₁ hw₁ w₂ hw₂ heq
    set S : Set ℂ := {w : ℂ | w.re < -(R₁ + 2)}
    have hS_open : IsOpen S := isOpen_lt Complex.continuous_re continuous_const
    have hS_conv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      change (a • x + b • y).re < -(R₁ + 2)
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hx' : x.re < -(R₁ + 2) := hx
      have hy' : y.re < -(R₁ + 2) := hy
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]
        linarith
      · have h1 : a * x.re < a * (-(R₁ + 2)) :=
          mul_lt_mul_of_pos_left hx' (lt_of_le_of_ne ha (Ne.symm ha0))
        have h2 : b * y.re ≤ b * (-(R₁ + 2)) := mul_le_mul_of_nonneg_left hy'.le hb
        have h3 : (a + b) * (-(R₁ + 2)) = -(R₁ + 2) := by rw [hab, one_mul]
        linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun z => Φ z - z)
      (fun z hz => ((hΦ_diff z (by dsimp [S] at hz; dsimp; linarith)).differentiableAt
        (hopen.mem_nhds (by dsimp [S] at hz; dsimp; linarith))).sub differentiableAt_id)
      (fun z hz => by
        have hd : deriv (fun ζ => Φ ζ - ζ) z = deriv Φ z - 1 := by
          have hz_at := (hΦ_diff z (by dsimp [S] at hz; dsimp; linarith)).differentiableAt
            (hopen.mem_nhds (by dsimp [S] at hz; dsimp; linarith))
          exact (hz_at.hasDerivAt.sub (hasDerivAt_id z)).deriv
        rw [hd]
        exact hΦ_deriv z hz)
      hS_conv hw₂ hw₁
    have hsub : (Φ w₁ - w₁) - (Φ w₂ - w₂) = -(w₁ - w₂) := by rw [heq]; ring
    rw [hsub, norm_neg] at hmvt
    have hzero : ‖w₁ - w₂‖ = 0 := by linarith [norm_nonneg (w₁ - w₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact ⟨R₁, hR₁_16, hR₁_c, Φ, hΦ_diff, hΦ_conj, hΦ_deriv, hΦ_inj⟩

/-! ### Section 4: Generic Banach-Contraction Inverse on `parabolicWedge` -/

/-- Generic Banach-contraction inverse on `parabolicWedge R₂`: if `Φ` is holomorphic on
`{v | R₁ < v.re}` with `‖deriv Φ v - 1‖ ≤ 1 / 4` and sublinear error
`‖Φ w - w‖ ≤ (w.re - R₁) / 8` on `parabolicWedge R₂` (`R₁ + 2 ≤ R₂`), then `Φ` has a holomorphic
injective right inverse `γ : parabolicWedge R₂ → {v | R₁ < v.re}` with `Φ (γ w) = w`. -/
theorem exists_wedge_right_inverse_of_coord_approx {R₁ R₂ : ℝ} (hR : R₁ + 2 ≤ R₂)
    {Φ : ℂ → ℂ} (hΦ_diff : DifferentiableOn ℂ Φ {v : ℂ | R₁ < v.re})
    (hΦ_deriv : ∀ v : ℂ, R₁ < v.re → ‖deriv Φ v - 1‖ ≤ 1 / 4)
    (hΦ_err : ∀ w ∈ parabolicWedge R₂, ‖Φ w - w‖ ≤ (w.re - R₁) / 8) :
    ∃ γ : ℂ → ℂ,
      DifferentiableOn ℂ γ (parabolicWedge R₂) ∧
      InjOn γ (parabolicWedge R₂) ∧
      MapsTo γ (parabolicWedge R₂) {v : ℂ | R₁ < v.re} ∧
      (∀ w ∈ parabolicWedge R₂, Φ (γ w) = w) ∧
      InjOn Φ {v : ℂ | R₁ < v.re} := by
  set P : Set ℂ := {v : ℂ | R₁ < v.re}
  have hP_open : IsOpen P := isOpen_lt continuous_const Complex.continuous_re
  have hP_conv : Convex ℝ P := by
    intro x hx y hy a b ha hb hab
    change R₁ < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : R₁ < x.re := hx
    have hy' : R₁ < y.re := hy
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]
      linarith
    · have h1 : a * R₁ < a * x.re :=
        mul_lt_mul_of_pos_left hx' (lt_of_le_of_ne ha (Ne.symm ha0))
      have h2 : b * R₁ ≤ b * y.re := mul_le_mul_of_nonneg_left hy'.le hb
      have h3 : (a + b) * R₁ = R₁ := by rw [hab, one_mul]
      linarith
  have hlip : ∀ v₁ ∈ P, ∀ v₂ ∈ P, ‖(v₁ - Φ v₁) - (v₂ - Φ v₂)‖ ≤ (1 / 4 : ℝ) * ‖v₁ - v₂‖ := by
    intro v₁ hv₁ v₂ hv₂
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun z => z - Φ z)
      (fun z hz => differentiableAt_id.sub ((hΦ_diff z hz).differentiableAt (hP_open.mem_nhds hz)))
      (fun z hz => by
        have h1 : deriv (fun ζ => ζ - Φ ζ) z = 1 - deriv Φ z :=
          ((hasDerivAt_id z).sub
            ((hΦ_diff z hz).differentiableAt (hP_open.mem_nhds hz)).hasDerivAt).deriv
        rw [h1, norm_sub_rev]
        exact hΦ_deriv z hz)
      hP_conv hv₂ hv₁
    simpa [sub_eq_add_neg] using hmvt
  have hΦ_inj : InjOn Φ P := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 := hlip v₁ hv₁ v₂ hv₂
    have h2 : (v₁ - Φ v₁) - (v₂ - Φ v₂) = v₁ - v₂ := by rw [heq]; ring
    rw [h2] at h1
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (v₁ - v₂)]))
  have hex_inv : ∀ w ∈ parabolicWedge R₂, ∃ v ∈ P, Φ v = w := by
    intro w hw
    have hw_re : R₂ < w.re := by
      have : R₂ < w.re - |w.im| := hw
      linarith [abs_nonneg w.im]
    set ρ : ℝ := (w.re - R₁) / 2
    have hρ : 0 < ρ := by dsimp [ρ]; linarith
    set B : Set ℂ := closedBall w ρ
    have hB_sub : B ⊆ P := by
      intro z hz
      have hzw : ‖z - w‖ ≤ ρ := mem_closedBall_iff_norm.mp hz
      have hre : -ρ ≤ (z - w).re := (abs_le.mp ((Complex.abs_re_le_norm _).trans hzw)).1
      simp only [Complex.sub_re] at hre
      change R₁ < z.re
      dsimp only [ρ] at hre
      linarith
    set T : ℂ → ℂ := fun z => z + (w - Φ z)
    have hT_maps : MapsTo T B B := by
      intro z hz
      have hzw : ‖z - w‖ ≤ ρ := mem_closedBall_iff_norm.mp hz
      rw [mem_closedBall_iff_norm]
      have hsplit : T z - w = ((z - Φ z) - (w - Φ w)) + (w - Φ w) := by dsimp [T]; ring
      rw [hsplit]
      have hwP : w ∈ P := by change R₁ < w.re; linarith
      have h1 := hlip z (hB_sub hz) w hwP
      have h2 : ‖w - Φ w‖ ≤ ρ / 4 := by
        rw [norm_sub_rev]
        have := hΦ_err w hw
        dsimp [ρ]
        linarith
      calc ‖((z - Φ z) - (w - Φ w)) + (w - Φ w)‖
          ≤ ‖(z - Φ z) - (w - Φ w)‖ + ‖w - Φ w‖ := norm_add_le _ _
        _ ≤ (1 / 4 : ℝ) * ‖z - w‖ + ρ / 4 := add_le_add h1 h2
        _ ≤ (1 / 4 : ℝ) * ρ + ρ / 4 := by linarith
        _ ≤ ρ := by linarith
    have hT_contr : ContractingWith (1 / 4 : NNReal) (hT_maps.restrict T B B) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have hcoe : ((1 / 4 : NNReal) : ℝ) = (1 / 4 : ℝ) := by norm_num
      rw [hcoe]
      change ‖T x.1 - T y.1‖ ≤ (1 / 4 : ℝ) * ‖x.1 - y.1‖
      have hsub : T x.1 - T y.1 = (x.1 - Φ x.1) - (y.1 - Φ y.1) := by dsimp [T]; ring
      rw [hsub]
      exact hlip x.1 (hB_sub x.2) y.1 (hB_sub y.2)
    have hB_comp : IsComplete B := isClosed_closedBall.isComplete
    obtain ⟨v, hvB, hfix, -, -⟩ :=
      hT_contr.exists_fixedPoint' hB_comp hT_maps (mem_closedBall_self hρ.le) (edist_ne_top _ _)
    refine ⟨v, hB_sub hvB, ?_⟩
    have hTv : v + (w - Φ v) = v := hfix
    linear_combination -hTv
  classical
  have hex_all : ∀ w : ℂ, ∃ v : ℂ, w ∈ parabolicWedge R₂ → v ∈ P ∧ Φ v = w := by
    intro w
    by_cases hw : w ∈ parabolicWedge R₂
    · obtain ⟨v, hvP, hveq⟩ := hex_inv w hw
      exact ⟨v, fun _ => ⟨hvP, hveq⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose γ hγ using hex_all
  have hγ_mem : ∀ w ∈ parabolicWedge R₂, γ w ∈ P := fun w hw => (hγ w hw).1
  have hγ_right : ∀ w ∈ parabolicWedge R₂, Φ (γ w) = w := fun w hw => (hγ w hw).2
  have hγ_inj : InjOn γ (parabolicWedge R₂) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [← hγ_right w₁ hw₁, ← hγ_right w₂ hw₂, heq]
  have hγ_lip : ∀ w₁ ∈ parabolicWedge R₂, ∀ w₂ ∈ parabolicWedge R₂,
      ‖γ w₁ - γ w₂‖ ≤ (4 / 3 : ℝ) * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    have h1 := hlip (γ w₁) (hγ_mem w₁ hw₁) (γ w₂) (hγ_mem w₂ hw₂)
    rw [hγ_right w₁ hw₁, hγ_right w₂ hw₂] at h1
    have h2 : ‖γ w₁ - γ w₂‖ - ‖w₁ - w₂‖ ≤ ‖(γ w₁ - w₁) - (γ w₂ - w₂)‖ := by
      have heq : (γ w₁ - w₁) - (γ w₂ - w₂) = (γ w₁ - γ w₂) - (w₁ - w₂) := by ring
      rw [heq]
      exact norm_sub_norm_le _ _
    linarith
  have hγ_diff : DifferentiableOn ℂ γ (parabolicWedge R₂) := by
    intro w₀ hw₀
    have hγ₀P : γ w₀ ∈ P := hγ_mem w₀ hw₀
    have hΦ_at : DifferentiableAt ℂ Φ (γ w₀) :=
      (hΦ_diff (γ w₀) hγ₀P).differentiableAt (hP_open.mem_nhds hγ₀P)
    have hΦ'_ne : deriv Φ (γ w₀) ≠ 0 := by
      intro h0
      have := hΦ_deriv (γ w₀) hγ₀P
      rw [h0, zero_sub, norm_neg, norm_one] at this
      norm_num at this
    have hγ_cont : ContinuousAt γ w₀ := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_parabolicWedge R₂) w₀ hw₀
      refine ⟨min r (3 * ε / 4), lt_min hr (by positivity), fun w hw => ?_⟩
      have hw_mem : w ∈ parabolicWedge R₂ := hball (lt_of_lt_of_le hw (min_le_left _ _))
      rw [dist_eq_norm] at hw ⊢
      have h1 := hγ_lip w hw_mem w₀ hw₀
      have h2 : ‖w - w₀‖ < 3 * ε / 4 := lt_of_lt_of_le hw (min_le_right _ _)
      linarith
    have hd : HasDerivAt γ (deriv Φ (γ w₀))⁻¹ w₀ := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hslope_Φ : Tendsto (fun v => (v - γ w₀)⁻¹ * (Φ v - Φ (γ w₀)))
          (𝓝[≠] (γ w₀)) (𝓝 (deriv Φ (γ w₀))) :=
        (hasDerivAt_iff_tendsto_slope.mp hΦ_at.hasDerivAt).congr fun v => by
          simp [slope_def_field, div_eq_inv_mul]
      have hγ_tend : Tendsto (fun t : ℂ => γ (w₀ + t)) (𝓝[≠] 0) (𝓝[≠] (γ w₀)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h1 : Tendsto (fun t : ℂ => w₀ + t) (𝓝[≠] 0) (𝓝 w₀) := by
            simpa using ((continuous_const_add w₀).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
          exact hγ_cont.tendsto.comp h1
        · filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds ((isOpen_parabolicWedge R₂).mem_nhds hw₀ |> fun h =>
              (continuous_const_add w₀).continuousAt.preimage_mem_nhds (by simpa using h))]
            with t ht0 hmem
          intro heq
          have hwt : w₀ + t = w₀ := hγ_inj hmem hw₀ heq
          have ht_eq : t = 0 := by linear_combination hwt
          exact ht0 ht_eq
      have hcomp := (hslope_Φ.comp hγ_tend).inv₀ hΦ'_ne
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((continuous_const_add w₀).continuousAt.preimage_mem_nhds
          (by simpa using (isOpen_parabolicWedge R₂).mem_nhds hw₀))] with t ht0 hmem
      rw [Function.comp_apply, hγ_right (w₀ + t) hmem, hγ_right w₀ hw₀, add_sub_cancel_left]
      simp only [smul_eq_mul, mul_inv, inv_inv]
      ring
    exact hd.differentiableAt.differentiableWithinAt
  exact ⟨γ, hγ_diff, hγ_inj, hγ_mem, hγ_right, hΦ_inj⟩

end Dynamics
