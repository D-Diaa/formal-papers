/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
import PaperLib.Analysis.Complex.RationalApproximation
import PaperLib.Analysis.MeromorphicDifference.CartanSplitting
import PaperLib.Analysis.MeromorphicDifference.DiskApproximation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Fundamental Matrix Solutions on Horizontal Strips

This module constructs holomorphic pointwise-invertible fundamental matrix solutions `Y` of
`Y (z + 1) = F z * Y z` on any horizontal strip `{z : ℂ | |z.im| < R}` for an entire
pointwise-invertible matrix function `F : ℂ → Matrix (Fin m) (Fin m) ℂ`.

The construction transfers the unit-shift cocycle to a two-patch overlap on the annulus
`{w : ℂ | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ}` (`ρ = exp (2 * π * R)`), approximates the cocycle inverse on the
disjoint upper and lower overlap rectangles via homotopy logarithm factorization,
transvection-diagonal exponential decomposition, and polynomial Runge approximation, splits the
resulting close-to-identity cocycle via the multiplicative Cartan lemma, and propagates the
pulled-back solution across the full strip via the integer cocycle of `F`.

## Main results

* `TauCeti.RiemannSurface.MeromorphicFunction.exists_strip_fundamental_solution`:
  For any entire pointwise-invertible matrix function `F` and any `R > 0`, there exists a
  holomorphic pointwise-invertible matrix function `Y` on `{z : ℂ | |z.im| < R}` satisfying
  `Y (z + 1) = F z * Y z` for all `z` with `|z.im| < R`.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology Polynomial
open Bornology Complex Filter Metric Set

namespace TauCeti.RiemannSurface.MeromorphicFunction

attribute [local instance] Matrix.linftyOpTopologicalSpace

private noncomputable def entryEvalCLM {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm A i j)

/-! ### Exponential factorization of constant invertible complex matrices -/

private lemma diagonal_pow {m : ℕ} (d : Fin m → ℂ) (n : ℕ) :
    Matrix.diagonal d ^ n = Matrix.diagonal (fun i ↦ d i ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [pow_succ, ih, Matrix.diagonal_mul_diagonal]

private lemma exp_diagonal {m : ℕ} (d : Fin m → ℂ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Complex.exp (d i)) := by
  have hsum : Summable fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • Matrix.diagonal d ^ n := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) (Matrix.diagonal d)).of_norm
  ext i j
  have h1 : (NormedSpace.exp (Matrix.diagonal d)) i j =
      entryEvalCLM i j (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • Matrix.diagonal d ^ n) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]; rfl
  rw [h1, (entryEvalCLM i j).map_tsum hsum]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun n ↦ ?_
    change ((n.factorial : ℂ)⁻¹ • Matrix.diagonal d ^ n) i i = d i ^ n / (n.factorial : ℂ)
    rw [diagonal_pow, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, div_eq_inv_mul]
  · rw [Matrix.diagonal_apply_ne _ hij]
    have hzero : ∀ n : ℕ,
        entryEvalCLM i j ((n.factorial : ℂ)⁻¹ • Matrix.diagonal d ^ n) = 0 := fun n ↦ by
      change ((n.factorial : ℂ)⁻¹ • Matrix.diagonal d ^ n) i j = 0
      rw [diagonal_pow, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_zero]
    simp [hzero]

private lemma exp_of_sq_eq_zero {m : ℕ} {N : Matrix (Fin m) (Fin m) ℂ} (hN : N ^ 2 = 0) :
    NormedSpace.exp N = 1 + N := by
  have hpow : ∀ n : ℕ, 2 ≤ n → N ^ n = 0 := fun n hn ↦ by
    have heq : n = 2 + (n - 2) := by omega
    rw [heq, pow_add, hN, zero_mul]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  · intro n hn
    have hge : 2 ≤ n := by
      rw [Finset.mem_range, not_lt] at hn
      exact hn
    rw [hpow n hge, smul_zero]

private lemma single_sq_eq_zero {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : ℂ) :
    (Matrix.single i j c) ^ 2 = 0 := by
  rw [sq]
  ext r k
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  simp only [Matrix.single_apply]
  split_ifs with h1 h2
  · exact False.elim (hij (h2.1.trans h1.2.symm))
  · simp
  · simp
  · simp

private lemma exists_exp_prod_eq_of_isUnit_complex {m : ℕ}
    {C : Matrix (Fin m) (Fin m) ℂ} (hC : IsUnit C) :
    ∃ L : List (Matrix (Fin m) (Fin m) ℂ), (L.map NormedSpace.exp).prod = C := by
  have hdet : C.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det C).mp hC).ne_zero
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M ↦ ∃ L : List (Matrix (Fin m) (Fin m) ℂ), (L.map NormedSpace.exp).prod = M)
    C hdet ?_ ?_ ?_
  · intro D hD
    rw [Matrix.det_diagonal] at hD
    have hDi : ∀ i : Fin m, D i ≠ 0 := fun i ↦
      Finset.prod_ne_zero_iff.mp hD i (Finset.mem_univ i)
    refine ⟨[Matrix.diagonal fun i ↦ Complex.log (D i)], ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, exp_diagonal]
    congr 1; funext i
    exact Complex.exp_log (hDi i)
  · intro t
    refine ⟨[Matrix.single t.i t.j t.c], ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Matrix.TransvectionStruct.toMatrix, Matrix.transvection]
    exact exp_of_sq_eq_zero (single_sq_eq_zero t.hij t.c)
  · rintro A B _ _ ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
    exact ⟨L₁ ++ L₂, by rw [List.map_append, List.prod_append, hL₁, hL₂]⟩

/-! ### Compactness and filled hull of two disjoint rectangles -/

private lemma two_rectangles_compact_and_filledHull {δ ρ : ℝ} (hδ : 0 < δ) (hδρ : 3 * δ < ρ) :
    let Kp : Set ℂ := {w : ℂ | -δ ≤ w.re ∧ w.re ≤ δ ∧ 3 * δ ≤ w.im ∧ w.im ≤ ρ}
    let Km : Set ℂ := {w : ℂ | -δ ≤ w.re ∧ w.re ≤ δ ∧ -ρ ≤ w.im ∧ w.im ≤ -3 * δ}
    IsCompact (Kp ∪ Km) ∧ TauCeti.filledHull (Kp ∪ Km) = Kp ∪ Km := by
  intro Kp Km
  have hrect_cpt : ∀ a b c d : ℝ,
      IsCompact {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ c ≤ w.im ∧ w.im ≤ d} := fun a b c d ↦ by
    let S : Set ℂ := {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ c ≤ w.im ∧ w.im ≤ d}
    have hcl : IsClosed S :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_im).inter
            (isClosed_le Complex.continuous_im continuous_const)))
    let R : ℝ := max |a| |b| + max |c| |d|
    have hsub : S ⊆ closedBall (0 : ℂ) R := fun w hw ↦ by
      have hw' : a ≤ w.re ∧ w.re ≤ b ∧ c ≤ w.im ∧ w.im ≤ d := hw
      rw [mem_closedBall_zero_iff]
      have hre : |w.re| ≤ max |a| |b| := by
        rw [abs_le]
        exact ⟨by linarith [hw'.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [hw'.2.1, le_abs_self b, le_max_right |a| |b|]⟩
      have him : |w.im| ≤ max |c| |d| := by
        rw [abs_le]
        exact ⟨by linarith [hw'.2.2.1, neg_abs_le c, le_max_left |c| |d|],
          by linarith [hw'.2.2.2, le_abs_self d, le_max_right |c| |d|]⟩
      exact (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add hre him)
    exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hcl hsub
  refine ⟨(hrect_cpt _ _ _ _).union (hrect_cpt _ _ _ _),
    Subset.antisymm (fun x hx ↦ ?_) TauCeti.subset_filledHull⟩
  by_contra hxnot
  have hx_bdd : IsBounded (connectedComponentIn (Kp ∪ Km)ᶜ x) :=
    TauCeti.mem_filledHull_iff.mp hx
  have hray_absurd : ∀ v : ℂ, ‖v‖ = 1 →
      (∀ t : ℝ, 0 ≤ t → x + (t : ℂ) * v ∉ Kp ∪ Km) → False := fun v hv hray ↦ by
    let ray : Set ℂ := (fun t : ℝ ↦ x + (t : ℂ) * v) '' Ici (0 : ℝ)
    have hconn : IsPreconnected ray :=
      isPreconnected_Ici.image _
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    have hsub : ray ⊆ (Kp ∪ Km)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hmem
      exact hray t ht hmem
    have hx_ray : x ∈ ray := ⟨0, le_rfl, by simp⟩
    have hcomp : ray ⊆ connectedComponentIn (Kp ∪ Km)ᶜ x :=
      hconn.subset_connectedComponentIn hx_ray hsub
    obtain ⟨C, hC⟩ := (hx_bdd.subset hcomp).subset_closedBall (0 : ℂ)
    let t : ℝ := max 0 (C + ‖x‖ + 1)
    have ht0 : 0 ≤ t := le_max_left _ _
    have hmem := hC ⟨t, ht0, rfl⟩
    rw [mem_closedBall_zero_iff] at hmem
    have hnorm_tv : ‖(t : ℂ) * v‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, hv, mul_one]
    have htri : t - ‖x‖ ≤ ‖x + (t : ℂ) * v‖ := by
      have h1 := norm_sub_norm_le ((t : ℂ) * v) (-x)
      rw [sub_neg_eq_add, add_comm, norm_neg, hnorm_tv] at h1
      exact h1
    linarith [le_max_right (0 : ℝ) (C + ‖x‖ + 1)]
  by_cases hre1 : δ < x.re
  · exact hray_absurd 1 norm_one fun t ht hmem ↦ by
      have hre : (x + (t : ℂ) * 1).re = x.re + t := by simp
      rcases hmem with h | h <;> linarith [h.2.1]
  · push Not at hre1
    by_cases hre2 : x.re < -δ
    · exact hray_absurd (-1) (by simp) fun t ht hmem ↦ by
        have hre : (x + (t : ℂ) * (-1)).re = x.re - t := by simp [sub_eq_add_neg]
        rcases hmem with h | h <;> linarith [h.1]
    · push Not at hre2
      by_cases him1 : ρ < x.im
      · exact hray_absurd I norm_I fun t ht hmem ↦ by
          have him : (x + (t : ℂ) * I).im = x.im + t := by simp
          rcases hmem with h | h <;> linarith [h.2.2.2]
      · push Not at him1
        by_cases him2 : x.im < -ρ
        · exact hray_absurd (-I) (by simp) fun t ht hmem ↦ by
            have him : (x + (t : ℂ) * (-I)).im = x.im - t := by simp [sub_eq_add_neg]
            rcases hmem with h | h <;> linarith [h.2.2.1]
        · push Not at him2
          have him_lt : x.im < 3 * δ := by
            by_contra hge
            push Not at hge
            exact hxnot (Or.inl ⟨hre2, hre1, hge, him1⟩)
          have him_gt : -3 * δ < x.im := by
            by_contra hle
            push Not at hle
            exact hxnot (Or.inr ⟨hre2, hre1, him2, hle⟩)
          exact hray_absurd 1 norm_one fun t _ hmem ↦ by
            have him : (x + (t : ℂ) * 1).im = x.im := by simp
            rcases hmem with h | h
            · linarith [h.2.2.1]
            · linarith [h.2.2.2]

/-! ### Entire `GL_m` approximation of the strip-overlap cocycle inverse -/

private lemma exists_entire_approx_overlap_cocycle_inv {m : ℕ}
    {F : ℂ → Matrix (Fin m) (Fin m) ℂ} (hF_diff : Differentiable ℂ F)
    (hF_unit : ∀ z : ℂ, IsUnit (F z))
    {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    let ρ : ℝ := Real.exp (2 * Real.pi * R)
    let δ : ℝ := ρ⁻¹ / 4
    let Kp : Set ℂ := {w : ℂ | -δ ≤ w.re ∧ w.re ≤ δ ∧ 3 * δ ≤ w.im ∧ w.im ≤ ρ}
    let Km : Set ℂ := {w : ℂ | -δ ≤ w.re ∧ w.re ≤ δ ∧ -ρ ≤ w.im ∧ w.im ≤ -3 * δ}
    let Minv : ℂ → Matrix (Fin m) (Fin m) ℂ :=
      fun w ↦ if 0 < w.im then 1 else F ((2 * (Real.pi : ℂ) * I)⁻¹ * Complex.log w)
    ∃ E : ℂ → Matrix (Fin m) (Fin m) ℂ,
      Differentiable ℂ E ∧
      (∀ w : ℂ, IsUnit (E w)) ∧
      (∀ w ∈ Kp ∪ Km, ‖E w - Minv w‖ < ε) := by
  intro ρ δ Kp Km Minv
  have hρ_gt1 : 1 < ρ := Real.one_lt_exp_iff.mpr (by positivity)
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have hρinv_lt1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ_gt1
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have h3δ_lt_ρ : 3 * δ < ρ := by dsimp only [δ]; linarith
  let U : Set ℂ := {w : ℂ | -2 * δ < w.re ∧ w.re < 2 * δ ∧ -2 * ρ < w.im ∧ w.im < -δ}
  let Ksub : Set ℂ := {w : ℂ | -(3 / 2 * δ) ≤ w.re ∧ w.re ≤ 3 / 2 * δ ∧
    -(3 / 2 * ρ) ≤ w.im ∧ w.im ≤ -(2 * δ)}
  let V : Set ℂ := {w : ℂ | -(3 / 2 * δ) < w.re ∧ w.re < 3 / 2 * δ ∧
    -(3 / 2 * ρ) < w.im ∧ w.im < -(2 * δ)}
  let Rp : Set ℂ := {w : ℂ | -(3 / 2 * δ) < w.re ∧ w.re < 3 / 2 * δ ∧
    2 * δ < w.im ∧ w.im < 3 / 2 * ρ}
  have hrect_open : ∀ a b c d : ℝ,
      IsOpen {w : ℂ | a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d} := fun a b c d ↦
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hV_open : IsOpen V := hrect_open _ _ _ _
  have hRp_open : IsOpen Rp := hrect_open _ _ _ _
  have hKsub_cpt : IsCompact Ksub := by
    have hcl : IsClosed Ksub :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_im).inter
            (isClosed_le Complex.continuous_im continuous_const)))
    have hsub : Ksub ⊆ closedBall (0 : ℂ) (2 * δ + 2 * ρ) := fun w hw ↦ by
      rw [mem_closedBall_zero_iff]
      have h1 : |w.re| ≤ 2 * δ := abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2.1]⟩
      have h2 : |w.im| ≤ 2 * ρ := abs_le.mpr ⟨by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩
      exact (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add h1 h2)
    exact (isCompact_closedBall (0 : ℂ) (2 * δ + 2 * ρ)).of_isClosed_subset hcl hsub
  have hVKsub : V ⊆ Ksub := fun w hw ↦ ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
  have hKsubU : Ksub ⊆ U := fun w hw ↦
    ⟨by linarith [hw.1], by linarith [hw.2.1], by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩
  let w₀ : ℂ := ⟨0, -(3 * δ)⟩
  have hw₀U : w₀ ∈ U := ⟨by simp [w₀]; linarith, by simp [w₀]; linarith,
    by simp [w₀]; linarith, by simp [w₀]; linarith⟩
  have hstar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Ksub,
      ((1 - t : ℝ) : ℂ) * w₀ + (t : ℂ) * w ∈ Ksub := by
    intro t ⟨ht0, ht1⟩ w hw
    have hre : (((1 - t : ℝ) : ℂ) * w₀ + (t : ℂ) * w).re = t * w.re := by simp [w₀]
    have him : (((1 - t : ℝ) : ℂ) * w₀ + (t : ℂ) * w).im = (1 - t) * (-(3 * δ)) + t * w.im := by
      simp [w₀]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hre]; nlinarith [hw.1]
    · rw [hre]; nlinarith [hw.2.1]
    · rw [him]; nlinarith [hw.2.2.1]
    · rw [him]; nlinarith [hw.2.2.2]
  let G : ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun w ↦ F ((2 * (Real.pi : ℂ) * I)⁻¹ * Complex.log w)
  have hG_diff : DifferentiableOn ℂ G U := by
    have hlog_d : DifferentiableOn ℂ Complex.log U := fun w hw ↦
      (Complex.differentiableAt_log (Or.inr (by linarith [hw.2.2.2]))).differentiableWithinAt
    exact hF_diff.differentiableOn.comp
      ((differentiableOn_const _).mul hlog_d) (fun _ _ ↦ mem_univ _)
  obtain ⟨N₁, L, hL_diff, hL_prod⟩ :=
    exists_homotopy_log_factorization_of_starConvex hV_open hKsub_cpt hVKsub hKsubU hw₀U hstar
      hG_diff (fun w _ ↦ hF_unit _)
  obtain ⟨Clist, hClist⟩ := exists_exp_prod_eq_of_isUnit_complex (hF_unit _)
  let N : ℕ := N₁ + Clist.length
  let B : Fin N → ℂ → Matrix (Fin m) (Fin m) ℂ := fun k w ↦
    if 0 < w.im then 0
    else if h : k.1 < N₁ then L ⟨k.1, h⟩ w
    else Clist[k.1 - N₁]'(by omega)
  have hB_diff : ∀ k : Fin N, DifferentiableOn ℂ (B k) (Rp ∪ V) := fun k w hw ↦ by
    rcases hw with hRp | hV
    · have hcongr : DifferentiableOn ℂ (B k) Rp :=
        (differentiableOn_const 0).congr fun z hz ↦ by
          have him : 0 < z.im := by linarith [hz.2.2.1]
          dsimp only [B]; rw [ite_eq_left him]
      exact (hcongr.differentiableAt (hRp_open.mem_nhds hRp)).differentiableWithinAt
    · have hcongr : DifferentiableOn ℂ (B k) V := by
        by_cases hk : k.1 < N₁
        · exact (hL_diff ⟨k.1, hk⟩).congr fun z hz ↦ by
            have hnot : ¬ (0 < z.im) := by linarith [hz.2.2.2]
            dsimp only [B]; rw [ite_eq_right hnot, dite_eq_left hk]
        · exact (differentiableOn_const _).congr fun z hz ↦ by
            have hnot : ¬ (0 < z.im) := by linarith [hz.2.2.2]
            dsimp only [B]; rw [ite_eq_right hnot, dite_eq_right hk]
      exact (hcongr.differentiableAt (hV_open.mem_nhds hV)).differentiableWithinAt
  have hB_prod : ∀ w ∈ Kp ∪ Km,
      (List.ofFn fun k : Fin N ↦ NormedSpace.exp (B k w)).prod = Minv w := fun w hw ↦ by
    rcases hw with hKp | hKm
    · have him : 0 < w.im := by linarith [hKp.2.2.1]
      have hlist : (List.ofFn fun k : Fin N ↦ NormedSpace.exp (B k w)) =
          List.replicate N (1 : Matrix (Fin m) (Fin m) ℂ) := by
        apply List.ext_getElem
        · simp
        · intro i h1 _
          simp only [List.getElem_ofFn, List.getElem_replicate, B, ite_eq_left him,
            NormedSpace.exp_zero]
      rw [hlist, List.prod_replicate, one_pow]
      dsimp only [Minv]; rw [ite_eq_left him]
    · have hnot : ¬ (0 < w.im) := by linarith [hKm.2.2.2]
      have hwV : w ∈ V :=
        ⟨by linarith [hKm.1], by linarith [hKm.2.1], by linarith [hKm.2.2.1],
          by linarith [hKm.2.2.2]⟩
      have hsplit : (List.ofFn fun k : Fin N ↦ NormedSpace.exp (B k w)) =
          (List.ofFn fun j : Fin N₁ ↦ NormedSpace.exp (L j w)) ++
            Clist.map NormedSpace.exp := by
        apply List.ext_getElem
        · simp [N]
        · intro i h1 h2
          rw [List.getElem_ofFn]
          by_cases hi : i < N₁
          · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
            dsimp only [B]; rw [ite_eq_right hnot, dite_eq_left hi]
          · rw [List.getElem_append_right (by simpa using not_lt.mp hi)]
            simp only [List.length_ofFn, List.getElem_map]
            dsimp only [B]; rw [ite_eq_right hnot, dite_eq_right hi]
      rw [hsplit, List.prod_append, hClist, hL_prod w hwV]
      dsimp only [Minv]; rw [ite_eq_right hnot]
  obtain ⟨hK_cpt, hK_fill⟩ := two_rectangles_compact_and_filledHull hδ_pos h3δ_lt_ρ
  have hKsub_open : Kp ∪ Km ⊆ Rp ∪ V := fun w hw ↦ by
    rcases hw with h | h
    · exact Or.inl ⟨by linarith [h.1], by linarith [h.2.1],
        by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
    · exact Or.inr ⟨by linarith [h.1], by linarith [h.2.1],
        by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  have hB_bd_ex : ∀ k : Fin N, ∃ M0 : ℝ, ∀ w ∈ Kp ∪ Km, ‖B k w‖ ≤ M0 := fun k ↦
    hK_cpt.exists_bound_of_continuousOn ((hB_diff k).continuousOn.mono hKsub_open)
  choose Bk hBk using hB_bd_ex
  let S_B : ℝ := ∑ k : Fin N, max (Bk k) 0
  let B₀ : ℝ := max 0 S_B + 1
  have hB₀_ge : 1 ≤ B₀ := by dsimp only [B₀]; linarith [le_max_left 0 S_B]
  have hB_le : ∀ k : Fin N, ∀ w ∈ Kp ∪ Km, ‖B k w‖ ≤ B₀ := fun k w hw ↦ by
    have h1 : max (Bk k) 0 ≤ S_B :=
      Finset.single_le_sum (fun j _ ↦ le_max_right (Bk j) 0) (Finset.mem_univ k)
    have h2 : Bk k ≤ max (Bk k) 0 := le_max_left _ _
    have h3 : S_B ≤ max 0 S_B := le_max_right _ _
    dsimp only [B₀]; linarith [hBk k w hw]
  let Bexp : ℝ := Real.exp (B₀ + 1)
  have hBexp_ge1 : 1 ≤ Bexp := Real.one_le_exp (by linarith)
  let η' : ℝ := min 1 (ε / ((N : ℝ) * Bexp ^ N * Bexp + 1))
  have hη'_pos : 0 < η' := lt_min zero_lt_one (div_pos hε (by positivity))
  have hηm_pos : 0 < η' / ((m : ℝ) + 1) := div_pos hη'_pos (by positivity)
  have happrox : ∀ k : Fin N, ∃ Q : ℂ → Matrix (Fin m) (Fin m) ℂ,
      Differentiable ℂ Q ∧ ∀ w ∈ Kp ∪ Km, ‖Q w - B k w‖ < η' := fun k ↦ by
    have hentry : ∀ i j : Fin m, ∃ P : ℂ[X],
        ∀ w ∈ Kp ∪ Km, ‖B k w i j - P.eval w‖ < η' / ((m : ℝ) + 1) := fun i j ↦
      Complex.runge_polynomial_approx hK_cpt hK_fill (hRp_open.union hV_open) hKsub_open
        (differentiableOn_matrix_iff.mp (hB_diff k) i j) hηm_pos
    choose P hP using hentry
    refine ⟨fun w ↦ Matrix.of fun i j ↦ (P i j).eval w,
      differentiable_matrix_iff.mpr fun i j ↦ (P i j).differentiable, fun w hw ↦ ?_⟩
    have hle : ‖(Matrix.of fun i j ↦ (P i j).eval w) - B k w‖ ≤
        (m : ℝ) * (η' / ((m : ℝ) + 1)) :=
      matrix_norm_le_of_entry_le hηm_pos.le fun i j ↦ by
        change ‖(P i j).eval w - B k w i j‖ ≤ η' / ((m : ℝ) + 1)
        rw [norm_sub_rev]
        exact (hP i j w hw).le
    have hlt : (m : ℝ) * (η' / ((m : ℝ) + 1)) < η' := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [hη'_pos]
    exact lt_of_le_of_lt hle hlt
  choose Q hQ_diff hQ_close using happrox
  let E : ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun w ↦ (List.ofFn fun k : Fin N ↦ NormedSpace.exp (Q k w)).prod
  refine ⟨E, ?_, ?_, ?_⟩
  · have hexp_d : Differentiable ℂ (NormedSpace.exp : Matrix (Fin m) (Fin m) ℂ →
        Matrix (Fin m) (Fin m) ℂ) := fun X ↦ (NormedSpace.exp_analytic X).differentiableAt
    have hprod_d : ∀ s : ℕ, ∀ (f : Fin s → ℂ → Matrix (Fin m) (Fin m) ℂ),
        (∀ j, Differentiable ℂ (f j)) →
          Differentiable ℂ fun w ↦ (List.ofFn fun j ↦ f j w).prod := by
      intro s
      induction s with
      | zero => intro _ _; simp
      | succ s ih =>
        intro f hf
        have : (fun w ↦ (List.ofFn fun j : Fin (s + 1) ↦ f j w).prod) =
            fun w ↦ f 0 w * (List.ofFn fun j : Fin s ↦ f j.succ w).prod :=
          funext fun w ↦ by rw [List.ofFn_succ, List.prod_cons]
        rw [this]
        exact (hf 0).mul (ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ))
    exact hprod_d N (fun k w ↦ NormedSpace.exp (Q k w)) (fun k ↦ hexp_d.comp (hQ_diff k))
  · intro w
    have hprod_u : ∀ (L₀ : List (Matrix (Fin m) (Fin m) ℂ)),
        (∀ X ∈ L₀, IsUnit X) → IsUnit L₀.prod := by
      intro L₀
      induction L₀ with
      | nil => intro _; exact isUnit_one
      | cons X Xs ih =>
        intro h
        rw [List.prod_cons]
        exact (h X List.mem_cons_self).mul (ih fun Y hY ↦ h Y (List.mem_cons_of_mem X hY))
    refine hprod_u _ fun X hX ↦ ?_
    rw [List.mem_ofFn] at hX
    rcases hX with ⟨k, rfl⟩
    exact NormedSpace.isUnit_exp _
  · intro w hw
    let f : Fin N → Matrix (Fin m) (Fin m) ℂ := fun k ↦ NormedSpace.exp (Q k w)
    let g : Fin N → Matrix (Fin m) (Fin m) ℂ := fun k ↦ NormedSpace.exp (B k w)
    have hQ_le : ∀ k : Fin N, ‖Q k w‖ ≤ B₀ + 1 := fun k ↦ by
      have h1 : ‖Q k w - B k w‖ ≤ 1 := (hQ_close k w hw).le.trans (min_le_left _ _)
      calc ‖Q k w‖ = ‖(Q k w - B k w) + B k w‖ := by abel_nf
        _ ≤ ‖Q k w - B k w‖ + ‖B k w‖ := norm_add_le _ _
        _ ≤ 1 + B₀ := add_le_add h1 (hB_le k w hw)
        _ = B₀ + 1 := add_comm _ _
    have hf_le : ∀ k : Fin N, ‖f k‖ ≤ Bexp := fun k ↦
      (norm_exp_matrix_le _).trans (Real.exp_le_exp.mpr (hQ_le k))
    have hg_le : ∀ k : Fin N, ‖g k‖ ≤ Bexp := fun k ↦
      (norm_exp_matrix_le _).trans
        (Real.exp_le_exp.mpr ((hB_le k w hw).trans (by linarith)))
    have hfg_le : ∀ k : Fin N, ‖f k - g k‖ ≤ η' * Bexp := fun k ↦ by
      have hmax : max ‖Q k w‖ ‖B k w‖ ≤ B₀ + 1 :=
        max_le (hQ_le k) ((hB_le k w hw).trans (by linarith))
      exact (norm_exp_sub_exp_le _ _).trans
        (mul_le_mul (hQ_close k w hw).le (Real.exp_le_exp.mpr hmax)
          (Real.exp_pos _).le hη'_pos.le)
    have hprod_diff := norm_list_prod_sub_le hBexp_ge1 hf_le hg_le hfg_le
    have hη_le : η' ≤ ε / ((N : ℝ) * Bexp ^ N * Bexp + 1) := min_le_right _ _
    have hden_pos : 0 < (N : ℝ) * Bexp ^ N * Bexp + 1 := by positivity
    rw [← hB_prod w hw]
    calc ‖(List.ofFn f).prod - (List.ofFn g).prod‖
        ≤ (N : ℝ) * Bexp ^ N * (η' * Bexp) := hprod_diff
      _ = η' * ((N : ℝ) * Bexp ^ N * Bexp) := by ring
      _ ≤ (ε / ((N : ℝ) * Bexp ^ N * Bexp + 1)) * ((N : ℝ) * Bexp ^ N * Bexp) :=
          mul_le_mul_of_nonneg_right hη_le (by positivity)
      _ < (ε / ((N : ℝ) * Bexp ^ N * Bexp + 1)) * ((N : ℝ) * Bexp ^ N * Bexp + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden_pos)
      _ = ε := div_mul_cancel₀ ε hden_pos.ne'

/-! ### Horizontal cutoff and Cartan splitting of the annulus cocycle -/

private lemma exists_horizontal_cutoff {δ ρ : ℝ} (hδ : 0 < δ) :
    let AR : Set ℂ := {w : ℂ | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ}
    let U₁ : Set ℂ := {w : ℂ | w ∈ AR ∧ -δ < w.re}
    let U₂ : Set ℂ := {w : ℂ | w ∈ AR ∧ w.re < δ}
    ∃ (χ : ℂ → ℝ) (Md : ℝ),
      ContDiff ℝ 2 χ ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z ∈ U₁ \ U₂, χ =ᶠ[𝓝 z] 1) ∧
      (∀ z ∈ U₂ \ U₁, χ =ᶠ[𝓝 z] 0) ∧
      0 ≤ Md ∧
      (∀ z, ‖fderiv ℝ χ z‖ ≤ Md) ∧
      (∀ z ∈ U₁ ∩ U₂, fderiv ℝ χ z ≠ 0 → z ∈ closedBall (0 : ℂ) ρ) := by
  intro AR U₁ U₂
  let φ : ℂ → ℝ := fun w ↦ δ⁻¹ * w.re + 1 / 2
  let χ : ℂ → ℝ := fun w ↦ Real.smoothTransition (φ w)
  have hφ_cd : ContDiff ℝ 2 φ :=
    (contDiff_const.mul Complex.reCLM.contDiff).add contDiff_const
  have hχ_cd : ContDiff ℝ 2 χ := Real.smoothTransition.contDiff.comp hφ_cd
  obtain ⟨L0, hL0⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  let L : ℝ := max L0 0
  have hL_nonneg : 0 ≤ L := le_max_right _ _
  let Md : ℝ := L * δ⁻¹ * ‖Complex.reCLM‖
  have hMd_nonneg : 0 ≤ Md := by dsimp only [Md]; positivity
  have hφ_fderiv : ∀ z : ℂ, HasFDerivAt φ (δ⁻¹ • Complex.reCLM) z := fun z ↦ by
    have h1 : HasFDerivAt (fun w : ℂ ↦ δ⁻¹ * w.re) (δ⁻¹ • Complex.reCLM) z :=
      Complex.reCLM.hasFDerivAt.const_mul δ⁻¹
    simpa [φ] using h1.add_const (1 / 2 : ℝ)
  have hχ_deriv : ∀ z : ℂ, ‖fderiv ℝ χ z‖ ≤ Md := fun z ↦ by
    have hfd := (hφ_fderiv z).smoothTransition
    rw [hfd.fderiv, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    have hL1 : ‖deriv Real.smoothTransition (φ z)‖ ≤ L := (hL0 (φ z)).trans (le_max_left _ _)
    calc ‖deriv Real.smoothTransition (φ z)‖ * (δ⁻¹ * ‖Complex.reCLM‖)
        ≤ L * (δ⁻¹ * ‖Complex.reCLM‖) :=
          mul_le_mul_of_nonneg_right hL1 (by positivity)
      _ = Md := by dsimp only [Md]; ring
  refine ⟨χ, Md, hχ_cd,
    fun z ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    ?_, ?_, hMd_nonneg, hχ_deriv, ?_⟩
  · intro z hz
    have hge : δ ≤ z.re := not_lt.mp fun hlt ↦ hz.2 ⟨hz.1.1, hlt⟩
    have hopen : IsOpen {w : ℂ | δ / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show δ / 2 < z.re by linarith)] with w hw
    have h1 : 1 ≤ φ w := by
      dsimp only [φ]
      have hmul : 1 / 2 < δ⁻¹ * w.re := by
        rw [inv_mul_eq_div, lt_div_iff₀ hδ]; linarith
      linarith
    exact Real.smoothTransition.one_of_one_le h1
  · intro z hz
    have hle : z.re ≤ -δ := not_lt.mp fun hlt ↦ hz.2 ⟨hz.1.1, hlt⟩
    have hopen : IsOpen {w : ℂ | w.re < -δ / 2} := isOpen_lt Complex.continuous_re continuous_const
    filter_upwards [hopen.mem_nhds (show z.re < -δ / 2 by linarith)] with w hw
    have h0 : φ w ≤ 0 := by
      dsimp only [φ]
      have hmul : δ⁻¹ * w.re < -(1 / 2) := by
        rw [inv_mul_eq_div, div_lt_iff₀ hδ]; linarith
      linarith
    exact Real.smoothTransition.zero_of_nonpos h0
  · intro z hz _
    exact mem_closedBall_zero_iff.mpr hz.1.1.2.le

private lemma exists_annulus_cocycle_splitting {m : ℕ}
    {F : ℂ → Matrix (Fin m) (Fin m) ℂ} (hF_diff : Differentiable ℂ F)
    (hF_unit : ∀ z : ℂ, IsUnit (F z)) {R : ℝ} (hR : 0 < R) :
    let ρ : ℝ := Real.exp (2 * Real.pi * R)
    let δ : ℝ := ρ⁻¹ / 4
    let AR : Set ℂ := {w : ℂ | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ}
    let U₁ : Set ℂ := {w : ℂ | w ∈ AR ∧ -δ < w.re}
    let U₂ : Set ℂ := {w : ℂ | w ∈ AR ∧ w.re < δ}
    ∃ Ψ₁ Ψ₂ : ℂ → Matrix (Fin m) (Fin m) ℂ,
      DifferentiableOn ℂ Ψ₁ U₁ ∧
      DifferentiableOn ℂ Ψ₂ U₂ ∧
      (∀ w ∈ U₁, IsUnit (Ψ₁ w)) ∧
      (∀ w ∈ U₂, IsUnit (Ψ₂ w)) ∧
      (∀ w ∈ U₁ ∩ U₂, 0 < w.im → Ψ₁ w = Ψ₂ w) ∧
      (∀ w ∈ U₁ ∩ U₂, w.im < 0 →
        F ((2 * (Real.pi : ℂ) * I)⁻¹ * Complex.log w) * Ψ₁ w = Ψ₂ w) := by
  intro ρ δ AR U₁ U₂
  have hρ_gt1 : 1 < ρ := Real.one_lt_exp_iff.mpr (by positivity)
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have hρinv_lt1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ_gt1
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have h3δ_lt_ρ : 3 * δ < ρ := by dsimp only [δ]; linarith
  have hAR_open : IsOpen AR :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hU₁_open : IsOpen U₁ := hAR_open.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hU₂_open : IsOpen U₂ := hAR_open.inter (isOpen_lt Complex.continuous_re continuous_const)
  let Kp : Set ℂ := {w : ℂ | -δ ≤ w.re ∧ w.re ≤ δ ∧ 3 * δ ≤ w.im ∧ w.im ≤ ρ}
  let Km : Set ℂ := {w : ℂ | -δ ≤ w.re ∧ w.re ≤ δ ∧ -ρ ≤ w.im ∧ w.im ≤ -3 * δ}
  have hU12_sub : U₁ ∩ U₂ ⊆ Kp ∪ Km := fun w hw ↦ by
    have hre_le : |w.re| < δ := abs_lt.mpr ⟨hw.1.2, hw.2.2⟩
    have hnorm_gt : 4 * δ < ‖w‖ := by dsimp only [δ]; linarith [hw.1.1.1]
    have him_sq : (3 * δ) ^ 2 < w.im ^ 2 := by
      have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hre_sq : w.re ^ 2 < δ ^ 2 := by
        nlinarith [(abs_lt.mp hre_le).1, (abs_lt.mp hre_le).2]
      nlinarith
    have him_le : |w.im| ≤ ρ := (Complex.abs_im_le_norm w).trans hw.1.1.2.le
    rcases lt_or_ge 0 w.im with him_pos | him_nonpos
    · refine Or.inl ⟨hw.1.2.le, hw.2.2.le, ?_, (abs_le.mp him_le).2⟩
      nlinarith
    · refine Or.inr ⟨hw.1.2.le, hw.2.2.le, (abs_le.mp him_le).1, ?_⟩
      nlinarith
  let M : ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun w ↦ if 0 < w.im then 1 else (F ((2 * (Real.pi : ℂ) * I)⁻¹ * Complex.log w))⁻¹
  let Minv : ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun w ↦ if 0 < w.im then 1 else F ((2 * (Real.pi : ℂ) * I)⁻¹ * Complex.log w)
  have hMinv_mul_M : ∀ w : ℂ, Minv w * M w = 1 := fun w ↦ by
    dsimp only [Minv, M]
    split_ifs
    · exact Matrix.mul_one 1
    · exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hF_unit _))
  let Wp : Set ℂ := {w : ℂ | 0 < w.im}
  let Wm : Set ℂ := {w : ℂ | w.im < 0}
  have hWp_open : IsOpen Wp := isOpen_lt continuous_const Complex.continuous_im
  have hWm_open : IsOpen Wm := isOpen_lt Complex.continuous_im continuous_const
  have hM_diff_W : DifferentiableOn ℂ M (Wp ∪ Wm) := fun w hw ↦ by
    rcases hw with hWp | hWm
    · have h1 : DifferentiableOn ℂ M Wp := (differentiableOn_const 1).congr fun z hz ↦ by
        have him : 0 < z.im := hz
        dsimp only [M]; rw [ite_eq_left him]
      exact (h1.differentiableAt (hWp_open.mem_nhds hWp)).differentiableWithinAt
    · have hlog_d : DifferentiableOn ℂ Complex.log Wm := fun z hz ↦
        (Complex.differentiableAt_log (Or.inr (ne_of_lt hz))).differentiableWithinAt
      have hFc : DifferentiableOn ℂ (fun z ↦ F ((2 * (Real.pi : ℂ) * I)⁻¹ * Complex.log z)) Wm :=
        hF_diff.differentiableOn.comp ((differentiableOn_const _).mul hlog_d) (fun _ _ ↦ mem_univ _)
      have h1 : DifferentiableOn ℂ M Wm :=
        (differentiableOn_matrix_inv hFc (fun z _ ↦ hF_unit _)).congr fun z hz ↦ by
          have hnot : ¬ (0 < z.im) := not_lt.mpr hz.le
          dsimp only [M]; rw [ite_eq_right hnot]
      exact (h1.differentiableAt (hWm_open.mem_nhds hWm)).differentiableWithinAt
  have hK_sub_W : Kp ∪ Km ⊆ Wp ∪ Wm := fun w hw ↦ by
    rcases hw with h | h
    · exact Or.inl (by change 0 < w.im; linarith [h.2.2.1])
    · exact Or.inr (by change w.im < 0; linarith [h.2.2.2])
  obtain ⟨hK_cpt, _⟩ := two_rectangles_compact_and_filledHull hδ_pos h3δ_lt_ρ
  obtain ⟨M0, hM0⟩ := hK_cpt.exists_bound_of_continuousOn (hM_diff_W.continuousOn.mono hK_sub_W)
  let Mbd : ℝ := max M0 1
  have hMbd_pos : 0 < Mbd := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_le : ∀ w ∈ Kp ∪ Km, ‖M w‖ ≤ Mbd := fun w hw ↦ (hM0 w hw).trans (le_max_left _ _)
  obtain ⟨χ, Md, hχ_cd, hχ_bd, hχ_one, hχ_zero, hMd, hχ_deriv, hχ_supp⟩ :=
    exists_horizontal_cutoff (ρ := ρ) hδ_pos
  have hC_ge : 1 ≤ additiveSplitConst ρ Md := one_le_additiveSplitConst hρ_pos hMd
  let ε₀ : ℝ := (8 * additiveSplitConst ρ Md)⁻¹ / Mbd
  have hε₀_pos : 0 < ε₀ := div_pos (inv_pos.mpr (by linarith)) hMbd_pos
  obtain ⟨E, hE_diff, hE_unit, hE_close⟩ :=
    exists_entire_approx_overlap_cocycle_inv hF_diff hF_unit hR hε₀_pos
  let G : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ E w * M w
  have hG_diff : DifferentiableOn ℂ G (U₁ ∩ U₂) :=
    hE_diff.differentiableOn.mul (hM_diff_W.mono (hU12_sub.trans hK_sub_W))
  have hG_close : ∀ w ∈ U₁ ∩ U₂, ‖G w - 1‖ ≤ (8 * additiveSplitConst ρ Md)⁻¹ := fun w hw ↦ by
    have hdiff : G w - 1 = (E w - Minv w) * M w := by
      dsimp only [G]; rw [sub_mul, hMinv_mul_M w]
    rw [hdiff]
    calc ‖(E w - Minv w) * M w‖ ≤ ‖E w - Minv w‖ * ‖M w‖ := norm_mul_le _ _
      _ ≤ ε₀ * Mbd :=
          mul_le_mul (hE_close w (hU12_sub hw)).le (hM_le w (hU12_sub hw))
            (norm_nonneg _) hε₀_pos.le
      _ = (8 * additiveSplitConst ρ Md)⁻¹ := div_mul_cancel₀ _ hMbd_pos.ne'
  obtain ⟨H₁, H₂, hH₁_d, hH₂_d, hH₁_u, hH₂_u, hCartan, _⟩ :=
    exists_cartan_splitting_of_cutoff hU₁_open hU₂_open hχ_cd hχ_bd hχ_one hχ_zero
      hMd hρ_pos hχ_deriv hχ_supp hG_diff hG_close
  let Ψ₁ : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ (E w)⁻¹ * H₁ w
  let Ψ₂ : ℂ → Matrix (Fin m) (Fin m) ℂ := H₂
  have hEinv_u : ∀ w : ℂ, IsUnit (E w)⁻¹ := fun w ↦ by
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hE_unit w)
    exact Units.isUnit ⟨(E w)⁻¹, E w, Matrix.nonsing_inv_mul _ hd, Matrix.mul_nonsing_inv _ hd⟩
  have hrel : ∀ w ∈ U₁ ∩ U₂, Ψ₁ w = M w * Ψ₂ w := fun w hw ↦ by
    have hEu := (Matrix.isUnit_iff_isUnit_det _).mp (hE_unit w)
    have hH2u := (Matrix.isUnit_iff_isUnit_det _).mp (hH₂_u w hw.2)
    have h1 : M w = Ψ₁ w * (Ψ₂ w)⁻¹ := by
      calc M w = ((E w)⁻¹ * E w) * M w := by rw [Matrix.nonsing_inv_mul _ hEu, Matrix.one_mul]
        _ = (E w)⁻¹ * G w := by dsimp only [G]; rw [Matrix.mul_assoc]
        _ = (E w)⁻¹ * (H₁ w * (H₂ w)⁻¹) := by rw [hCartan w hw]
        _ = Ψ₁ w * (Ψ₂ w)⁻¹ := by dsimp only [Ψ₁, Ψ₂]; rw [Matrix.mul_assoc]
    calc Ψ₁ w = Ψ₁ w * ((Ψ₂ w)⁻¹ * Ψ₂ w) := by
          rw [Matrix.nonsing_inv_mul _ hH2u, Matrix.mul_one]
      _ = (Ψ₁ w * (Ψ₂ w)⁻¹) * Ψ₂ w := (Matrix.mul_assoc _ _ _).symm
      _ = M w * Ψ₂ w := by rw [← h1]
  refine ⟨Ψ₁, Ψ₂,
    (differentiableOn_matrix_inv hE_diff.differentiableOn (fun w _ ↦ hE_unit w)).mul hH₁_d,
    hH₂_d, fun w hw ↦ (hEinv_u w).mul (hH₁_u w hw), hH₂_u, ?_, ?_⟩
  · intro w hw him
    rw [hrel w hw]
    dsimp only [M]; rw [ite_eq_left him, Matrix.one_mul]
  · intro w hw him
    have hnot : ¬ (0 < w.im) := not_lt.mpr him.le
    rw [hrel w hw]
    dsimp only [M]; rw [ite_eq_right hnot, ← Matrix.mul_assoc]
    have hFu := (Matrix.isUnit_iff_isUnit_det _).mp
      (hF_unit ((2 * (Real.pi : ℂ) * I)⁻¹ * Complex.log w))
    rw [Matrix.mul_nonsing_inv _ hFu, Matrix.one_mul]

/-! ### Integer cocycle and exponential covering helpers -/

private def natCocycle {m : ℕ} (F : ℂ → Matrix (Fin m) (Fin m) ℂ) :
    ℕ → ℂ → Matrix (Fin m) (Fin m) ℂ
  | 0, _ => 1
  | n + 1, z => F (z + (n : ℂ)) * natCocycle F n z

private lemma natCocycle_add {m : ℕ} (F : ℂ → Matrix (Fin m) (Fin m) ℂ) (k l : ℕ) (z : ℂ) :
    natCocycle F (k + l) z = natCocycle F k (z + (l : ℂ)) * natCocycle F l z := by
  induction k with
  | zero => simp [natCocycle]
  | succ k ih =>
    have hadd : k + 1 + l = (k + l) + 1 := by omega
    rw [hadd, natCocycle, ih, natCocycle, Matrix.mul_assoc]
    have harg : z + ((k + l : ℕ) : ℂ) = z + (l : ℂ) + (k : ℂ) := by push_cast; ring
    rw [harg]

private lemma natCocycle_diff {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hF : Differentiable ℂ F) (n : ℕ) : Differentiable ℂ (natCocycle F n) := by
  induction n with
  | zero => exact differentiable_const 1
  | succ n ih => exact (hF.comp (differentiable_id.add (differentiable_const _))).mul ih

private lemma natCocycle_unit {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hF : ∀ z, IsUnit (F z)) (n : ℕ) (z : ℂ) : IsUnit (natCocycle F n z) := by
  induction n with
  | zero => exact isUnit_one
  | succ n ih => exact (hF _).mul ih

private lemma inv_mul_eq_of_unit {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : IsUnit A) (hB : IsUnit B) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  have hAd := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBd := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hABd := (Matrix.isUnit_iff_isUnit_det (A * B)).mp (hA.mul hB)
  have hprod1 : (B⁻¹ * A⁻¹) * (A * B) = 1 := by
    calc (B⁻¹ * A⁻¹) * (A * B) = B⁻¹ * ((A⁻¹ * A) * B) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * B := by rw [Matrix.nonsing_inv_mul _ hAd, Matrix.one_mul]
      _ = 1 := Matrix.nonsing_inv_mul _ hBd
  calc (A * B)⁻¹ = 1 * (A * B)⁻¹ := (Matrix.one_mul _).symm
    _ = ((B⁻¹ * A⁻¹) * (A * B)) * (A * B)⁻¹ := by rw [hprod1]
    _ = (B⁻¹ * A⁻¹) * ((A * B) * (A * B)⁻¹) := Matrix.mul_assoc _ _ _
    _ = B⁻¹ * A⁻¹ := by rw [Matrix.mul_nonsing_inv _ hABd, Matrix.mul_one]

private noncomputable def intCocycle {m : ℕ} (F : ℂ → Matrix (Fin m) (Fin m) ℂ) :
    ℤ → ℂ → Matrix (Fin m) (Fin m) ℂ
  | Int.ofNat n, z => natCocycle F n z
  | Int.negSucc n, z => (natCocycle F (n + 1) (z - ((n + 1 : ℕ) : ℂ)))⁻¹

private lemma intCocycle_diff {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hF : Differentiable ℂ F) (hFu : ∀ z, IsUnit (F z)) (k : ℤ) :
    Differentiable ℂ (intCocycle F k) := by
  cases k with
  | ofNat n => exact natCocycle_diff hF n
  | negSucc n =>
    rw [← differentiableOn_univ]
    exact differentiableOn_matrix_inv
      ((natCocycle_diff hF (n + 1)).comp
        (differentiable_id.sub (differentiable_const _))).differentiableOn
      fun z _ ↦ natCocycle_unit hFu (n + 1) _

private lemma intCocycle_unit {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hFu : ∀ z, IsUnit (F z)) (k : ℤ) (z : ℂ) : IsUnit (intCocycle F k z) := by
  cases k with
  | ofNat n => exact natCocycle_unit hFu n z
  | negSucc n =>
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp
      (natCocycle_unit hFu (n + 1) (z - ((n + 1 : ℕ) : ℂ)))
    exact Units.isUnit ⟨_, _, Matrix.nonsing_inv_mul _ hd, Matrix.mul_nonsing_inv _ hd⟩

private lemma intCocycle_succ {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hFu : ∀ z, IsUnit (F z)) (k : ℤ) (z : ℂ) :
    intCocycle F (k + 1) z = F (z + (k : ℂ)) * intCocycle F k z := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      have h1 : (Int.negSucc 0 : ℤ) + 1 = 0 := rfl
      rw [h1]
      dsimp only [intCocycle, natCocycle]
      have harg : z - ((0 + 1 : ℕ) : ℂ) + ((0 : ℕ) : ℂ) = z + ((Int.negSucc 0 : ℤ) : ℂ) := by
        push_cast [Int.negSucc_eq]; ring
      rw [harg, Matrix.mul_one]
      exact (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hFu _))).symm
    | succ n =>
      have h1 : Int.negSucc (n + 1) + 1 = Int.negSucc n := rfl
      rw [h1]
      dsimp only [intCocycle]
      let u : ℂ := z - ((n + 2 : ℕ) : ℂ)
      have harg1 : z + ((Int.negSucc (n + 1) : ℤ) : ℂ) = u := by
        dsimp only [u]; push_cast [Int.negSucc_eq]; ring
      have harg2 : u + ((1 : ℕ) : ℂ) = z - ((n + 1 : ℕ) : ℂ) := by
        dsimp only [u]; push_cast; ring
      have hfac : natCocycle F (n + 2) u =
          natCocycle F (n + 1) (z - ((n + 1 : ℕ) : ℂ)) * F u := by
        have := natCocycle_add F (n + 1) 1 u
        rw [harg2] at this
        simpa [natCocycle] using this
      have hF_det := (Matrix.isUnit_iff_isUnit_det _).mp (hFu u)
      have hinv : (natCocycle F (n + 2) u)⁻¹ =
          (F u)⁻¹ * (natCocycle F (n + 1) (z - ((n + 1 : ℕ) : ℂ)))⁻¹ := by
        rw [hfac]
        exact inv_mul_eq_of_unit (natCocycle_unit hFu (n + 1) (z - ((n + 1 : ℕ) : ℂ))) (hFu u)
      rw [harg1]
      change (natCocycle F (n + 1) (z - ((n + 1 : ℕ) : ℂ)))⁻¹ =
        F u * (natCocycle F (n + 2) u)⁻¹
      rw [hinv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hF_det, Matrix.one_mul]

private lemma intCocycle_mul_right {m : ℕ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hFu : ∀ z, IsUnit (F z)) (k : ℤ) (w : ℂ) :
    intCocycle F k (w + 1) * F w = intCocycle F (k + 1) w := by
  cases k with
  | ofNat n =>
    have h1 : (Int.ofNat n : ℤ) + 1 = Int.ofNat (n + 1) := rfl
    rw [h1]
    dsimp only [intCocycle]
    have := natCocycle_add F n 1 w
    simpa [natCocycle] using this.symm
  | negSucc n =>
    cases n with
    | zero =>
      have h1 : (Int.negSucc 0 : ℤ) + 1 = 0 := rfl
      rw [h1]
      dsimp only [intCocycle, natCocycle]
      have harg : w + 1 - ((0 + 1 : ℕ) : ℂ) + ((0 : ℕ) : ℂ) = w := by push_cast; ring
      rw [harg, Matrix.mul_one]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hFu w))
    | succ n =>
      have h1 : Int.negSucc (n + 1) + 1 = Int.negSucc n := rfl
      rw [h1]
      dsimp only [intCocycle]
      let u : ℂ := w - ((n + 1 : ℕ) : ℂ)
      have harg1 : w + 1 - ((n + 2 : ℕ) : ℂ) = u := by dsimp only [u]; push_cast; ring
      have harg2 : u + ((n + 1 : ℕ) : ℂ) = w := by dsimp only [u]; push_cast; ring
      have hfac : natCocycle F (n + 2) u = F w * natCocycle F (n + 1) u := by
        rw [natCocycle, harg2]
      have hF_det := (Matrix.isUnit_iff_isUnit_det _).mp (hFu w)
      have hinv : (natCocycle F (n + 2) u)⁻¹ = (natCocycle F (n + 1) u)⁻¹ * (F w)⁻¹ := by
        rw [hfac]
        exact inv_mul_eq_of_unit (hFu w) (natCocycle_unit hFu (n + 1) u)
      rw [harg1]
      change (natCocycle F (n + 2) u)⁻¹ * F w = (natCocycle F (n + 1) u)⁻¹
      rw [hinv, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hF_det, Matrix.mul_one]

/-! ### Main horizontal-strip fundamental solution theorem -/

/-- **Fundamental matrix solution on a horizontal strip**: for any entire pointwise-invertible
matrix function `F : ℂ → Matrix (Fin m) (Fin m) ℂ` and any `R > 0`, there exists a holomorphic
pointwise-invertible matrix function `Y` on `{z : ℂ | |z.im| < R}` solving
`Y (z + 1) = F z * Y z`. -/
theorem exists_strip_fundamental_solution {m : ℕ}
    {F : ℂ → Matrix (Fin m) (Fin m) ℂ} (hF_diff : Differentiable ℂ F)
    (hF_unit : ∀ z : ℂ, IsUnit (F z)) {R : ℝ} (hR : 0 < R) :
    ∃ Y : ℂ → Matrix (Fin m) (Fin m) ℂ,
      DifferentiableOn ℂ Y {z : ℂ | |z.im| < R} ∧
      (∀ z : ℂ, |z.im| < R → IsUnit (Y z)) ∧
      (∀ z : ℂ, |z.im| < R → Y (z + 1) = F z * Y z) := by
  let ρ : ℝ := Real.exp (2 * Real.pi * R)
  let δ : ℝ := ρ⁻¹ / 4
  have hρ_gt1 : 1 < ρ := Real.one_lt_exp_iff.mpr (by positivity)
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let AR : Set ℂ := {w : ℂ | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ}
  let U₁ : Set ℂ := {w : ℂ | w ∈ AR ∧ -δ < w.re}
  let U₂ : Set ℂ := {w : ℂ | w ∈ AR ∧ w.re < δ}
  obtain ⟨Ψ₁, Ψ₂, hΨ₁_d, hΨ₂_d, hΨ₁_u, hΨ₂_u, hΨ_eq, hΨ_jump⟩ :=
    exists_annulus_cocycle_splitting hF_diff hF_unit hR
  let e : ℂ → ℂ := fun z ↦ Complex.exp (2 * (Real.pi : ℂ) * I * z)
  have he_diff : Differentiable ℂ e :=
    Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)
  have he_per : ∀ z : ℂ, e (z + 1) = e z := fun z ↦ by
    dsimp only [e]
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have he_re : ∀ z : ℂ, (e z).re = Real.exp (-2 * Real.pi * z.im) * Real.cos (2 * Real.pi * z.re) :=
    fun z ↦ by
      dsimp only [e]; rw [Complex.exp_re]
      congr 1 <;> simp
  have he_im : ∀ z : ℂ, (e z).im = Real.exp (-2 * Real.pi * z.im) * Real.sin (2 * Real.pi * z.re) :=
    fun z ↦ by
      dsimp only [e]; rw [Complex.exp_im]
      congr 1 <;> simp
  have he_norm : ∀ z : ℂ, ‖e z‖ = Real.exp (-2 * Real.pi * z.im) := fun z ↦ by
    dsimp only [e]; rw [Complex.norm_exp]
    congr 1; simp
  have he_AR : ∀ z : ℂ, |z.im| < R → e z ∈ AR := fun z hz ↦ by
    rw [abs_lt] at hz
    refine ⟨?_, ?_⟩
    · rw [he_norm, show ρ⁻¹ = Real.exp (-2 * Real.pi * R) by
        dsimp only [ρ]; rw [← Real.exp_neg]; congr 1; ring]
      exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
    · rw [he_norm]
      exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  let η : ℝ := min (1 / 16) (δ / (4 * Real.pi * ρ))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have hη_le1 : η ≤ 1 / 16 := min_le_left _ _
  have hη_le2 : 2 * Real.pi * ρ * η ≤ δ / 2 := by
    have h1 : η ≤ δ / (4 * Real.pi * ρ) := min_le_right _ _
    have h2 : 0 < 4 * Real.pi * ρ := by positivity
    calc 2 * Real.pi * ρ * η ≤ 2 * Real.pi * ρ * (δ / (4 * Real.pi * ρ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ / 2 := by field_simp [ne_of_gt Real.pi_pos, ne_of_gt hρ_pos]; ring
  have he_near_quarter : ∀ z : ℂ, |z.im| < R → |z.re - 1 / 4| < η →
      |(e z).re| < δ ∧ 0 < (e z).im := fun z hz hre ↦ by
    have h1 := (he_AR z hz).2
    rw [he_norm] at h1
    refine ⟨?_, ?_⟩
    · rw [he_re, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hcos : Real.cos (2 * Real.pi * z.re) = -Real.sin (2 * Real.pi * (z.re - 1 / 4)) := by
        rw [show 2 * Real.pi * z.re = 2 * Real.pi * (z.re - 1 / 4) + Real.pi / 2 by ring,
          Real.cos_add_pi_div_two]
      rw [hcos, abs_neg]
      have hsin : |Real.sin (2 * Real.pi * (z.re - 1 / 4))| ≤ 2 * Real.pi * |z.re - 1 / 4| := by
        calc |Real.sin (2 * Real.pi * (z.re - 1 / 4))|
            ≤ |2 * Real.pi * (z.re - 1 / 4)| := Real.abs_sin_le_abs
          _ = 2 * Real.pi * |z.re - 1 / 4| := by
              rw [abs_mul, abs_of_pos (by positivity)]
      calc Real.exp (-2 * Real.pi * z.im) * |Real.sin (2 * Real.pi * (z.re - 1 / 4))|
          ≤ ρ * (2 * Real.pi * |z.re - 1 / 4|) :=
            mul_le_mul h1.le hsin (abs_nonneg _) hρ_pos.le
        _ < ρ * (2 * Real.pi * η) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hre (by positivity)) hρ_pos
        _ = 2 * Real.pi * ρ * η := by ring
        _ < δ := by linarith
    · rw [he_im]
      refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
      · nlinarith [(abs_lt.mp hre).1, Real.pi_pos]
      · nlinarith [(abs_lt.mp hre).2, Real.pi_pos]
  have he_near_neg_quarter : ∀ z : ℂ, |z.im| < R → |z.re + 1 / 4| < η →
      |(e z).re| < δ ∧ (e z).im < 0 ∧
      (2 * (Real.pi : ℂ) * I)⁻¹ * Complex.log (e z) = z := fun z hz hre ↦ by
    have h1 := (he_AR z hz).2
    rw [he_norm] at h1
    refine ⟨?_, ?_, ?_⟩
    · rw [he_re, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hcos : Real.cos (2 * Real.pi * z.re) = Real.sin (2 * Real.pi * (z.re + 1 / 4)) := by
        rw [show 2 * Real.pi * z.re = 2 * Real.pi * (z.re + 1 / 4) - Real.pi / 2 by ring,
          Real.cos_sub_pi_div_two]
      rw [hcos]
      have hsin : |Real.sin (2 * Real.pi * (z.re + 1 / 4))| ≤ 2 * Real.pi * |z.re + 1 / 4| := by
        calc |Real.sin (2 * Real.pi * (z.re + 1 / 4))|
            ≤ |2 * Real.pi * (z.re + 1 / 4)| := Real.abs_sin_le_abs
          _ = 2 * Real.pi * |z.re + 1 / 4| := by
              rw [abs_mul, abs_of_pos (by positivity)]
      calc Real.exp (-2 * Real.pi * z.im) * |Real.sin (2 * Real.pi * (z.re + 1 / 4))|
          ≤ ρ * (2 * Real.pi * |z.re + 1 / 4|) :=
            mul_le_mul h1.le hsin (abs_nonneg _) hρ_pos.le
        _ < ρ * (2 * Real.pi * η) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hre (by positivity)) hρ_pos
        _ = 2 * Real.pi * ρ * η := by ring
        _ < δ := by linarith
    · rw [he_im]
      refine mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_)
      · nlinarith [(abs_lt.mp hre).2, Real.pi_pos]
      · nlinarith [(abs_lt.mp hre).1, Real.pi_pos]
    · dsimp only [e]
      have him_eq : (2 * (Real.pi : ℂ) * I * z).im = 2 * Real.pi * z.re := by simp
      have hlog : Complex.log (Complex.exp (2 * (Real.pi : ℂ) * I * z)) =
          2 * (Real.pi : ℂ) * I * z :=
        Complex.log_exp (by rw [him_eq]; nlinarith [(abs_lt.mp hre).1, Real.pi_pos])
          (by rw [him_eq]; nlinarith [(abs_lt.mp hre).2, Real.pi_pos])
      rw [hlog, ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]
  let S : Set ℂ := {z : ℂ | |z.im| < R}
  let W₁ : Set ℂ := {z : ℂ | z ∈ S ∧ -(1 / 4) - η < z.re ∧ z.re < 1 / 4 + η}
  let W₂ : Set ℂ := {z : ℂ | z ∈ S ∧ 1 / 4 - η < z.re ∧ z.re < 3 / 4 + η}
  have hS_open : IsOpen S :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hW₁_open : IsOpen W₁ := hS_open.inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))
  have hW₂_open : IsOpen W₂ := hS_open.inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))
  have he_W₁ : MapsTo e W₁ U₁ := fun z hz ↦ by
    refine ⟨he_AR z hz.1, ?_⟩
    by_cases h1 : -(1 / 4) < z.re ∧ z.re < 1 / 4
    · have hpos : 0 < (e z).re := by
        rw [he_re]
        exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
          ⟨by nlinarith [h1.1, Real.pi_pos], by nlinarith [h1.2, Real.pi_pos]⟩)
      linarith
    · by_cases h2 : z.re ≤ -(1 / 4)
      · have hnear : |z.re + 1 / 4| < η := abs_lt.mpr ⟨by linarith [hz.2.1], by linarith⟩
        exact (abs_lt.mp (he_near_neg_quarter z hz.1 hnear).1).1
      · push Not at h2
        have h3 : 1 / 4 ≤ z.re := by by_contra hlt; exact h1 ⟨h2, not_le.mp hlt⟩
        have hnear : |z.re - 1 / 4| < η := abs_lt.mpr ⟨by linarith, by linarith [hz.2.2]⟩
        exact (abs_lt.mp (he_near_quarter z hz.1 hnear).1).1
  have he_W₂ : MapsTo e W₂ U₂ := fun z hz ↦ by
    refine ⟨he_AR z hz.1, ?_⟩
    by_cases h1 : 1 / 4 < z.re ∧ z.re < 3 / 4
    · have hneg : (e z).re < 0 := by
        rw [he_re]
        have hcos : Real.cos (2 * Real.pi * z.re) = -Real.cos (2 * Real.pi * z.re - Real.pi) := by
          rw [← Real.cos_add_pi (2 * Real.pi * z.re - Real.pi)]
          congr 1; ring
        rw [hcos]
        refine mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.mpr (Real.cos_pos_of_mem_Ioo
          ⟨by nlinarith [h1.1, Real.pi_pos], by nlinarith [h1.2, Real.pi_pos]⟩))
      linarith
    · by_cases h2 : z.re ≤ 1 / 4
      · have hnear : |z.re - 1 / 4| < η := abs_lt.mpr ⟨by linarith [hz.2.1], by linarith⟩
        exact (abs_lt.mp (he_near_quarter z hz.1 hnear).1).2
      · push Not at h2
        have h3 : 3 / 4 ≤ z.re := by by_contra hlt; exact h1 ⟨h2, not_le.mp hlt⟩
        have hzm1 : |(z - 1).im| < R := by simpa [S] using hz.1
        have hnear : |(z - 1).re + 1 / 4| < η := by
          have : (z - 1).re + 1 / 4 = z.re - 3 / 4 := by simp; ring
          rw [this]; exact abs_lt.mpr ⟨by linarith, by linarith [hz.2.2]⟩
        have heq : e z = e (z - 1) := by simpa [sub_add_cancel] using he_per (z - 1)
        rw [heq]
        exact (abs_lt.mp (he_near_neg_quarter (z - 1) hzm1 hnear).1).2
  let Y₀ : ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun z ↦ if z.re < 1 / 4 then Ψ₁ (e z) else Ψ₂ (e z)
  have hY₀_eq1 : ∀ z ∈ W₁, Y₀ z = Ψ₁ (e z) := fun z hz ↦ by
    dsimp only [Y₀]
    split_ifs with hlt
    · rfl
    · have hnear : |z.re - 1 / 4| < η :=
        abs_lt.mpr ⟨by linarith [not_lt.mp hlt], by linarith [hz.2.2]⟩
      have hw₂ : z ∈ W₂ := ⟨hz.1, by linarith [not_lt.mp hlt], by linarith [hz.2.2]⟩
      exact (hΨ_eq (e z) ⟨he_W₁ hz, he_W₂ hw₂⟩ (he_near_quarter z hz.1 hnear).2).symm
  have hY₀_eq2 : ∀ z ∈ W₂, Y₀ z = Ψ₂ (e z) := fun z hz ↦ by
    dsimp only [Y₀]
    split_ifs with hlt
    · have hnear : |z.re - 1 / 4| < η := abs_lt.mpr ⟨by linarith [hz.2.1], by linarith⟩
      have hw₁ : z ∈ W₁ := ⟨hz.1, by linarith [hz.2.1], by linarith⟩
      exact hΨ_eq (e z) ⟨he_W₁ hw₁, he_W₂ hz⟩ (he_near_quarter z hz.1 hnear).2
    · rfl
  have hY₀_d : DifferentiableOn ℂ Y₀ (W₁ ∪ W₂) := fun z hz ↦ by
    rcases hz with h1 | h2
    · have hd : DifferentiableOn ℂ Y₀ W₁ :=
        (hΨ₁_d.comp he_diff.differentiableOn he_W₁).congr hY₀_eq1
      exact (hd.differentiableAt (hW₁_open.mem_nhds h1)).differentiableWithinAt
    · have hd : DifferentiableOn ℂ Y₀ W₂ :=
        (hΨ₂_d.comp he_diff.differentiableOn he_W₂).congr hY₀_eq2
      exact (hd.differentiableAt (hW₂_open.mem_nhds h2)).differentiableWithinAt
  have hY₀_u : ∀ z ∈ W₁ ∪ W₂, IsUnit (Y₀ z) := fun z hz ↦ by
    rcases hz with h1 | h2
    · rw [hY₀_eq1 z h1]; exact hΨ₁_u (e z) (he_W₁ h1)
    · rw [hY₀_eq2 z h2]; exact hΨ₂_u (e z) (he_W₂ h2)
  have hY₀_jump : ∀ z ∈ S, |z.re + 1 / 4| < η → Y₀ (z + 1) = F z * Y₀ z := fun z hz hnear ↦ by
    have hzW₁ : z ∈ W₁ := ⟨hz, by linarith [(abs_lt.mp hnear).1], by linarith [(abs_lt.mp hnear).2]⟩
    have hzp1W₂ : z + 1 ∈ W₂ :=
      ⟨by simpa [S] using hz, by simp; linarith [(abs_lt.mp hnear).1],
        by simp; linarith [(abs_lt.mp hnear).2]⟩
    rw [hY₀_eq1 z hzW₁, hY₀_eq2 (z + 1) hzp1W₂, he_per z]
    have hinfo := he_near_neg_quarter z hz hnear
    have hU12 : e z ∈ U₁ ∩ U₂ := ⟨he_W₁ hzW₁, by rw [← he_per z]; exact he_W₂ hzp1W₂⟩
    have hstep := hΨ_jump (e z) hU12 hinfo.2.1
    rw [hinfo.2.2] at hstep
    exact hstep.symm
  let Y : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦
    let n : ℤ := ⌊z.re + 1 / 4⌋
    intCocycle F n (z - (n : ℂ)) * Y₀ (z - (n : ℂ))
  have hY_local : ∀ n : ℤ, ∀ z ∈ S,
      (n : ℝ) - 1 / 4 - η < z.re → z.re < (n : ℝ) + 3 / 4 →
      Y z = intCocycle F n (z - (n : ℂ)) * Y₀ (z - (n : ℂ)) := fun n z hz hgt hlt ↦ by
    let k : ℤ := ⌊z.re + 1 / 4⌋
    have hk_le : k ≤ n := Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith))
    have hk_ge : n - 1 ≤ k := Int.le_floor.mpr (by push_cast; linarith)
    by_cases hkn : k = n
    · change intCocycle F k (z - (k : ℂ)) * Y₀ (z - (k : ℂ)) = _
      rw [hkn]
    · have hkeq : k = n - 1 := by omega
      change intCocycle F k (z - (k : ℂ)) * Y₀ (z - (k : ℂ)) = _
      rw [hkeq]
      have hzn_lt : z.re < (n : ℝ) - 1 / 4 := by
        have := Int.lt_floor_add_one (z.re + 1 / 4)
        have : (k : ℝ) = (n : ℝ) - 1 := by exact_mod_cast hkeq
        linarith
      have hnear : |(z - (n : ℂ)).re + 1 / 4| < η := by
        simp only [sub_re, intCast_re]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hznS : z - (n : ℂ) ∈ S := by simpa [S] using hz
      have hshift : z - (((n - 1 : ℤ) : ℂ)) = (z - (n : ℂ)) + 1 := by push_cast; ring
      rw [hshift, hY₀_jump (z - (n : ℂ)) hznS hnear, ← Matrix.mul_assoc,
        intCocycle_mul_right hF_unit (n - 1) (z - (n : ℂ)), sub_add_cancel]
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro z₀ hz₀
    let n : ℤ := ⌊z₀.re + 1 / 4⌋
    let O : Set ℂ := {z : ℂ | z ∈ S ∧ (n : ℝ) - 1 / 4 - η < z.re ∧ z.re < (n : ℝ) + 3 / 4}
    have hO_open : IsOpen O := hS_open.inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const))
    have hz₀O : z₀ ∈ O := by
      have h1 : (n : ℝ) ≤ z₀.re + 1 / 4 := Int.floor_le _
      have h2 : z₀.re + 1 / 4 < (n : ℝ) + 1 := Int.lt_floor_add_one _
      exact ⟨hz₀, by linarith, by linarith⟩
    have hmaps : MapsTo (fun z : ℂ ↦ z - (n : ℂ)) O (W₁ ∪ W₂) := fun z hz ↦ by
      have hzS : z - (n : ℂ) ∈ S := by simpa [S] using hz.1
      by_cases hmid : z.re - (n : ℝ) < 1 / 4
      · exact Or.inl ⟨hzS, by simp; linarith [hz.2.1], by simp; linarith⟩
      · exact Or.inr ⟨hzS, by simp; linarith [not_lt.mp hmid], by simp; linarith [hz.2.2]⟩
    have hYn_d : DifferentiableOn ℂ
        (fun z ↦ intCocycle F n (z - (n : ℂ)) * Y₀ (z - (n : ℂ))) O :=
      ((intCocycle_diff hF_diff hF_unit n).comp
        (differentiable_id.sub (differentiable_const _))).differentiableOn.mul
        (hY₀_d.comp (differentiableOn_id.sub (differentiableOn_const _)) hmaps)
    have hYO_d : DifferentiableOn ℂ Y O :=
      hYn_d.congr fun z hz ↦ hY_local n z hz.1 hz.2.1 hz.2.2
    exact (hYO_d.differentiableAt (hO_open.mem_nhds hz₀O)).differentiableWithinAt
  · intro z hz
    let n : ℤ := ⌊z.re + 1 / 4⌋
    have h1 : (n : ℝ) ≤ z.re + 1 / 4 := Int.floor_le _
    have h2 : z.re + 1 / 4 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hznW : z - (n : ℂ) ∈ W₁ ∪ W₂ := by
      have hzS : z - (n : ℂ) ∈ S := by simpa [S] using hz
      by_cases hmid : z.re - (n : ℝ) < 1 / 4
      · exact Or.inl ⟨hzS, by simp; linarith, by simp; linarith⟩
      · exact Or.inr ⟨hzS, by simp; linarith [not_lt.mp hmid], by simp; linarith⟩
    exact (intCocycle_unit hF_unit n _).mul (hY₀_u _ hznW)
  · intro z hz
    let n : ℤ := ⌊z.re + 1 / 4⌋
    have hfl : ⌊(z + 1).re + 1 / 4⌋ = n + 1 := by
      have : (z + 1).re + 1 / 4 = (z.re + 1 / 4) + 1 := by simp; ring
      rw [this, Int.floor_add_one]
    have hsub : z + 1 - (((n + 1 : ℤ) : ℂ)) = z - (n : ℂ) := by push_cast; ring
    have hadd : z - (n : ℂ) + (n : ℂ) = z := sub_add_cancel z _
    dsimp only [Y]
    rw [hfl, hsub, intCocycle_succ hF_unit n (z - (n : ℂ)), hadd, Matrix.mul_assoc]

end TauCeti.RiemannSurface.MeromorphicFunction
