/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Holomorphic and Planar Harmonic Uniqueness from Graph Boundaries

Boundary uniqueness principles for holomorphic and planar harmonic functions on subgraph domains:

1. **Painlevé removability and vanishing across a graph**: a continuous Banach-valued function on
   an open planar domain that is holomorphic off a Lipschitz graph is holomorphic across it via a
   strip-wise Morera argument, yielding identity principles from Lipschitz or `C¹` graphs.
2. **Planar harmonic Cauchy uniqueness**: for a `C²` planar harmonic function `u : ℝ × ℝ → ℝ`,
   the conjugate gradient `u_x - i u_y` is holomorphic; vanishing of `u` and its normal derivative
   on a `C¹` graph or flat horizontal segment forces `u = 0` throughout any preconnected domain.
3. **Subgraph lens maximum-principle uniqueness**: two positive continuous profiles `ℓ₁, ℓ₂` on
   `[0, L]` whose `C²` harmonic Dirichlet solutions agree on `D(min(ℓ₁, ℓ₂))` and satisfy
   homogeneous lateral Dirichlet or dissipative Robin / Neumann conditions coincide whenever the
   shared bottom trace is nontrivial.

## Main declarations

* `Complex.differentiableOn_of_continuousOn_of_differentiableOn_off_lipschitz_graph`
* `Complex.eqOn_zero_of_tendsto_zero_on_lipschitz_graph`,
  `Complex.eqOn_zero_of_zero_on_lipschitz_graph`, `Complex.eqOn_zero_of_zero_on_graph`
* `Complex.differentiableOn_complex_conjugate_gradient`,
  `Complex.tangential_deriv_eq_zero_of_tendsto_zero_on_graph`,
  `Complex.harmonic_eqOn_zero_of_cauchy_zero_on_graph`,
  `Complex.harmonic_eqOn_zero_of_cauchy_zero_on_segment`
* `Complex.eq_of_subgraph_harmonic_dirichlet`, `Complex.eq_of_subgraph_harmonic_robin`,
  `Complex.harmonic_sinh_mul_sin_witness`

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw-Hill (1979).
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001).
-/

public section

namespace Complex

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology intervalIntegral
open scoped Interval NNReal ENNReal

section GraphRemovability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private noncomputable def rectBoundary (F : ℂ → E) (x₁ x₂ y₁ y₂ : ℝ) : E :=
  (∫ x : ℝ in x₁..x₂, F (x + y₁ * I)) - (∫ x : ℝ in x₁..x₂, F (x + y₂ * I)) +
    I • (∫ y : ℝ in y₁..y₂, F (x₂ + y * I)) - I • (∫ y : ℝ in y₁..y₂, F (x₁ + y * I))

private lemma rectBoundary_swap_re (F : ℂ → E) (x₁ x₂ y₁ y₂ : ℝ) :
    rectBoundary F x₂ x₁ y₁ y₂ = -rectBoundary F x₁ x₂ y₁ y₂ := by
  simp only [rectBoundary, intervalIntegral.integral_symm x₁ x₂]; abel

private lemma rectBoundary_swap_im (F : ℂ → E) (x₁ x₂ y₁ y₂ : ℝ) :
    rectBoundary F x₁ x₂ y₂ y₁ = -rectBoundary F x₁ x₂ y₁ y₂ := by
  simp only [rectBoundary, intervalIntegral.integral_symm y₁ y₂, smul_neg]; abel

private lemma rectBoundary_split_re {F : ℂ → E} {x₁ x₂ x₃ y₁ y₂ : ℝ}
    (hx₁₂ : x₁ ≤ x₂) (hx₂₃ : x₂ ≤ x₃) (hy : y₁ ≤ y₂)
    (hcont : ContinuousOn F (Icc x₁ x₃ ×ℂ Icc y₁ y₂)) :
    rectBoundary F x₁ x₃ y₁ y₂ = rectBoundary F x₁ x₂ y₁ y₂ + rectBoundary F x₂ x₃ y₁ y₂ := by
  have hH : ∀ y ∈ Icc y₁ y₂, ContinuousOn (fun x : ℝ ↦ F (x + y * I)) (Icc x₁ x₃) := fun y hy' ↦
    hcont.comp (by fun_prop) fun x hx ↦ ⟨by simpa using hx, by simpa using hy'⟩
  have hi₁ := fun y hy' ↦ ((hH y hy').mono
    (by rw [uIcc_of_le hx₁₂]; exact Icc_subset_Icc_right hx₂₃)).intervalIntegrable (μ := volume)
  have hi₂ := fun y hy' ↦ ((hH y hy').mono
    (by rw [uIcc_of_le hx₂₃]; exact Icc_subset_Icc_left hx₁₂)).intervalIntegrable (μ := volume)
  rw [rectBoundary, rectBoundary, rectBoundary,
    ← integral_add_adjacent_intervals (hi₁ y₁ ⟨le_rfl, hy⟩) (hi₂ y₁ ⟨le_rfl, hy⟩),
    ← integral_add_adjacent_intervals (hi₁ y₂ ⟨hy, le_rfl⟩) (hi₂ y₂ ⟨hy, le_rfl⟩)]; abel

private lemma rectBoundary_split_im {F : ℂ → E} {x₁ x₂ y₁ y₂ y₃ : ℝ}
    (hx : x₁ ≤ x₂) (hy₁₂ : y₁ ≤ y₂) (hy₂₃ : y₂ ≤ y₃)
    (hcont : ContinuousOn F (Icc x₁ x₂ ×ℂ Icc y₁ y₃)) :
    rectBoundary F x₁ x₂ y₁ y₃ = rectBoundary F x₁ x₂ y₁ y₂ + rectBoundary F x₁ x₂ y₂ y₃ := by
  have hV : ∀ x ∈ Icc x₁ x₂, ContinuousOn (fun y : ℝ ↦ F (x + y * I)) (Icc y₁ y₃) := fun x hx' ↦
    hcont.comp (by fun_prop) fun y hy ↦ ⟨by simpa using hx', by simpa using hy⟩
  have hi₁ := fun x hx' ↦ ((hV x hx').mono
    (by rw [uIcc_of_le hy₁₂]; exact Icc_subset_Icc_right hy₂₃)).intervalIntegrable (μ := volume)
  have hi₂ := fun x hx' ↦ ((hV x hx').mono
    (by rw [uIcc_of_le hy₂₃]; exact Icc_subset_Icc_left hy₁₂)).intervalIntegrable (μ := volume)
  rw [rectBoundary, rectBoundary, rectBoundary,
    ← integral_add_adjacent_intervals (hi₁ x₂ ⟨hx, le_rfl⟩) (hi₂ x₂ ⟨hx, le_rfl⟩),
    ← integral_add_adjacent_intervals (hi₁ x₁ ⟨le_rfl, hx⟩) (hi₂ x₁ ⟨le_rfl, hx⟩),
    smul_add, smul_add]; abel

private lemma rectBoundary_sub_const [CompleteSpace E] {F : ℂ → E} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (c : E) (hcont : ContinuousOn F (Icc x₁ x₂ ×ℂ Icc y₁ y₂)) :
    rectBoundary (fun z ↦ F z - c) x₁ x₂ y₁ y₂ = rectBoundary F x₁ x₂ y₁ y₂ := by
  have hH : ∀ y ∈ Icc y₁ y₂, IntervalIntegrable (fun x : ℝ ↦ F (x + y * I)) volume x₁ x₂ :=
    fun y hy' ↦ (hcont.comp (by fun_prop) fun x hx' ↦
      ⟨by simpa [uIcc_of_le hx] using hx', by simpa using hy'⟩).intervalIntegrable
  have hV : ∀ x ∈ Icc x₁ x₂, IntervalIntegrable (fun y : ℝ ↦ F (x + y * I)) volume y₁ y₂ :=
    fun x hx' ↦ (hcont.comp (by fun_prop) fun y hy' ↦
      ⟨by simpa using hx', by simpa [uIcc_of_le hy] using hy'⟩).intervalIntegrable
  simp only [rectBoundary,
    intervalIntegral.integral_sub (hH y₁ ⟨le_rfl, hy⟩) intervalIntegrable_const,
    intervalIntegral.integral_sub (hH y₂ ⟨hy, le_rfl⟩) intervalIntegrable_const,
    intervalIntegral.integral_sub (hV x₂ ⟨hx, le_rfl⟩) intervalIntegrable_const,
    intervalIntegral.integral_sub (hV x₁ ⟨le_rfl, hx⟩) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_sub]; abel

private lemma norm_rectBoundary_le {G : ℂ → E} {x₁ x₂ y₁ y₂ M : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hbound : ∀ z ∈ Icc x₁ x₂ ×ℂ Icc y₁ y₂, ‖G z‖ ≤ M) :
    ‖rectBoundary G x₁ x₂ y₁ y₂‖ ≤ M * (2 * (x₂ - x₁) + 2 * (y₂ - y₁)) := by
  have hH : ∀ y ∈ Icc y₁ y₂, ‖∫ x : ℝ in x₁..x₂, G (x + y * I)‖ ≤ M * (x₂ - x₁) := fun y hy' ↦ by
    rw [← abs_of_nonneg (sub_nonneg.mpr hx)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx' ↦ hbound (x + y * I)
      ⟨by simpa using Ioc_subset_Icc_self (uIoc_of_le hx ▸ hx'), by simpa using hy'⟩
  have hV : ∀ x ∈ Icc x₁ x₂, ‖I • ∫ y : ℝ in y₁..y₂, G (x + y * I)‖ ≤ M * (y₂ - y₁) :=
    fun x hx' ↦ by
      rw [norm_smul, norm_I, one_mul, ← abs_of_nonneg (sub_nonneg.mpr hy)]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun y hy' ↦ hbound (x + y * I)
        ⟨by simpa using hx', by simpa using Ioc_subset_Icc_self (uIoc_of_le hy ▸ hy')⟩
  have h1 := hH y₁ ⟨le_rfl, hy⟩; have h2 := hH y₂ ⟨hy, le_rfl⟩
  have h3 := hV x₂ ⟨hx, le_rfl⟩; have h4 := hV x₁ ⟨le_rfl, hx⟩
  rw [rectBoundary]
  exact (norm_sub_le _ _).trans (by
    linarith [norm_add_le
      ((∫ x : ℝ in x₁..x₂, G (x + y₁ * I)) - ∫ x : ℝ in x₁..x₂, G (x + y₂ * I))
      (I • ∫ y : ℝ in y₁..y₂, G (x₂ + y * I)),
      norm_sub_le (∫ x : ℝ in x₁..x₂, G (x + y₁ * I)) (∫ x : ℝ in x₁..x₂, G (x + y₂ * I))])

private lemma rectBoundary_sum_re {F : ℂ → E} {u₁ δx v₁ v₂ : ℝ} (hδx : 0 ≤ δx) (hv : v₁ ≤ v₂) :
    ∀ n : ℕ, ContinuousOn F (Icc u₁ (u₁ + (n : ℝ) * δx) ×ℂ Icc v₁ v₂) →
      rectBoundary F u₁ (u₁ + (n : ℝ) * δx) v₁ v₂ = ∑ k ∈ Finset.range n,
        rectBoundary F (u₁ + (k : ℝ) * δx) (u₁ + ((k + 1 : ℕ) : ℝ) * δx) v₁ v₂
  | 0, _ => by simp [rectBoundary]
  | n + 1, hcont => by
      have hx₁ : u₁ ≤ u₁ + (n : ℝ) * δx := le_add_of_nonneg_right (mul_nonneg n.cast_nonneg hδx)
      have hx₂ : u₁ + (n : ℝ) * δx ≤ u₁ + ((n + 1 : ℕ) : ℝ) * δx := by push_cast; linarith
      rw [rectBoundary_split_re hx₁ hx₂ hv hcont,
        rectBoundary_sum_re hδx hv n (hcont.mono fun _ hz ↦ ⟨Icc_subset_Icc_right hx₂ hz.1, hz.2⟩),
        Finset.sum_range_succ]

private lemma rectBoundary_eq_zero_off_graph {Ω : Set ℂ} {F : ℂ → E} {γ : ℝ → ℝ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hcont : ContinuousOn F Ω)
    (hdiff : DifferentiableOn ℂ F (Ω ∩ {z : ℂ | z.im ≠ γ z.re}))
    (hsub : Icc x₁ x₂ ×ℂ Icc y₁ y₂ ⊆ Ω) (hoff : ∀ z ∈ Ioo x₁ x₂ ×ℂ Ioo y₁ y₂, z.im ≠ γ z.re) :
    rectBoundary F x₁ x₂ y₁ y₂ = 0 := by
  let z : ℂ := (x₁ : ℂ) + (y₁ : ℂ) * I; let w : ℂ := (x₂ : ℂ) + (y₂ : ℂ) * I
  have hrect : ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) = Icc x₁ x₂ ×ℂ Icc y₁ y₂ := by
    simp [z, w, uIcc_of_le hx, uIcc_of_le hy]
  have hopen : Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) =
      Ioo x₁ x₂ ×ℂ Ioo y₁ y₂ := by
    simp [z, w, min_eq_left hx, max_eq_right hx, min_eq_left hy, max_eq_right hy]
  simpa [rectBoundary, z, w] using
    Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F z w
      (hrect ▸ hcont.mono hsub) (hopen ▸ hdiff.mono fun p hp ↦
        ⟨hsub ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩, hoff p hp⟩)

private lemma rectBoundary_eq_zero_of_lipschitz [CompleteSpace E] {Ω : Set ℂ} {F : ℂ → E}
    {γ : ℝ → ℝ} {K : ℝ≥0} (hγ : LipschitzWith K γ) (hcont : ContinuousOn F Ω)
    (hdiff : DifferentiableOn ℂ F (Ω ∩ {z : ℂ | z.im ≠ γ z.re}))
    {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ < u₂) (hv : v₁ < v₂) (hsub : Icc u₁ u₂ ×ℂ Icc v₁ v₂ ⊆ Ω) :
    rectBoundary F u₁ u₂ v₁ v₂ = 0 := by
  rw [← norm_le_zero_iff]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  have hCpos : 0 < (4 * (K : ℝ) + 6) * (u₂ - u₁) := mul_pos (by positivity) (sub_pos.mpr hu)
  set η : ℝ := ε / ((4 * (K : ℝ) + 6) * (u₂ - u₁))
  obtain ⟨δ_uc, hδ_uc_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.reProdIm isCompact_Icc).uniformContinuousOn_of_continuous (hcont.mono hsub))
    η (div_pos hε hCpos)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((2 * (K : ℝ) + 3) * (u₂ - u₁)) / δ_uc)
  set N : ℕ := max N₀ 1
  have hNpos : (0 : ℝ) < (N : ℝ) :=
    by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  set δx : ℝ := (u₂ - u₁) / (N : ℝ)
  have hδxpos : 0 < δx := div_pos (sub_pos.mpr hu) hNpos
  have hdiam : (2 * (K : ℝ) + 3) * δx < δ_uc := by
    have h1 := (div_lt_iff₀ hδ_uc_pos).mp
      (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left N₀ 1) : (N₀ : ℝ) ≤ (N : ℝ)))
    dsimp [δx]; rw [← mul_div_assoc, div_lt_iff₀ hNpos]; linarith
  have hu_end : u₁ + (N : ℝ) * δx = u₂ := by dsimp [δx]; rw [mul_div_cancel₀ _ hNpos.ne']; ring
  have hsum := rectBoundary_sum_re hδxpos.le hv.le N (by rw [hu_end]; exact hcont.mono hsub)
  rw [hu_end] at hsum; rw [hsum]
  have hcol : ∀ k ∈ Finset.range N,
      ‖rectBoundary F (u₁ + (k : ℝ) * δx) (u₁ + ((k + 1 : ℕ) : ℝ) * δx) v₁ v₂‖ ≤
        η * ((4 * (K : ℝ) + 6) * δx) := by
    intro k hk
    set xk : ℝ := u₁ + (k : ℝ) * δx; set xk1 : ℝ := u₁ + ((k + 1 : ℕ) : ℝ) * δx
    have hxk_le : xk ≤ xk1 := by dsimp [xk, xk1]; push_cast; linarith
    have hxk_diff : xk1 - xk = δx := by dsimp [xk, xk1]; push_cast; ring
    have hxk1_u₂ : xk1 ≤ u₂ := by
      have : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
        by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      nlinarith [hu_end]
    have hcol_sub : Icc xk xk1 ×ℂ Icc v₁ v₂ ⊆ Icc u₁ u₂ ×ℂ Icc v₁ v₂ := fun _ hz ↦
      ⟨Icc_subset_Icc (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg hδxpos.le)) hxk1_u₂ hz.1,
        hz.2⟩
    set y_lo : ℝ := max v₁ (min v₂ (γ xk - ((K : ℝ) + 1) * δx))
    set y_hi : ℝ := max v₁ (min v₂ (γ xk + ((K : ℝ) + 1) * δx))
    have hKδ : 0 < ((K : ℝ) + 1) * δx := mul_pos (by positivity) hδxpos
    have hv₁_lo : v₁ ≤ y_lo := le_max_left _ _
    have hlo_hi : y_lo ≤ y_hi := max_le_max_left v₁ (min_le_min_left v₂ (by linarith))
    have hhi_v₂ : y_hi ≤ v₂ := max_le hv.le (min_le_left _ _)
    have hy_diff : y_hi - y_lo ≤ 2 * ((K : ℝ) + 1) * δx := by
      dsimp [y_lo, y_hi]; simp only [max_def, min_def]; split_ifs <;> linarith
    have hlip : ∀ z : ℂ, z.re ∈ Ioo xk xk1 → |γ z.re - γ xk| ≤ (K : ℝ) * δx := fun z hz ↦ by
      have h1 := hγ.dist_le_mul z.re xk
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hz.2]) K.coe_nonneg)
    have hbot0 : rectBoundary F xk xk1 v₁ y_lo = 0 := by
      refine rectBoundary_eq_zero_off_graph hxk_le hv₁_lo hcont hdiff
        (fun _ hz ↦ hsub (hcol_sub ⟨hz.1, Icc_subset_Icc_right (hlo_hi.trans hhi_v₂) hz.2⟩))
        fun z hz ↦ ?_
      have hv₁_le : v₁ ≤ min v₂ (γ xk - ((K : ℝ) + 1) * δx) :=
        ((lt_max_iff.mp (hz.2.1.trans hz.2.2)).resolve_left (lt_irrefl v₁)).le
      have hylo_ub : y_lo ≤ γ xk - ((K : ℝ) + 1) * δx := by
        dsimp [y_lo]; rw [max_eq_right hv₁_le]; exact min_le_right _ _
      exact ne_of_lt (by linarith [(abs_le.mp (hlip z hz.1)).1, hz.2.2])
    have htop0 : rectBoundary F xk xk1 y_hi v₂ = 0 := by
      refine rectBoundary_eq_zero_off_graph hxk_le hhi_v₂ hcont hdiff
        (fun _ hz ↦ hsub (hcol_sub ⟨hz.1, Icc_subset_Icc_left (hv₁_lo.trans hlo_hi) hz.2⟩))
        fun z hz ↦ ?_
      have hlt2 : min v₂ (γ xk + ((K : ℝ) + 1) * δx) < v₂ :=
        lt_of_le_of_lt (le_max_right _ _) (hz.2.1.trans hz.2.2)
      have hyhi_lb : γ xk + ((K : ℝ) + 1) * δx ≤ y_hi := by
        have hle : γ xk + ((K : ℝ) + 1) * δx ≤ v₂ := by
          by_contra h; rw [min_eq_left (not_le.mp h).le] at hlt2; exact lt_irrefl _ hlt2
        dsimp [y_hi]; rw [min_eq_right hle]; exact le_max_right _ _
      exact ne_of_gt (by linarith [(abs_le.mp (hlip z hz.1)).2, hz.2.1])
    set w₀ : ℂ := (xk : ℂ) + (y_lo : ℂ) * I
    have hw₀_mem : w₀ ∈ Icc u₁ u₂ ×ℂ Icc v₁ v₂ :=
      hcol_sub ⟨by simp [w₀, hxk_le], by simp [w₀, hv₁_lo, hlo_hi.trans hhi_v₂]⟩
    have hmid_sub : Icc xk xk1 ×ℂ Icc y_lo y_hi ⊆ Icc u₁ u₂ ×ℂ Icc v₁ v₂ :=
      fun _ hz ↦ hcol_sub ⟨hz.1, Icc_subset_Icc hv₁_lo hhi_v₂ hz.2⟩
    rw [rectBoundary_split_im hxk_le hv₁_lo (hlo_hi.trans hhi_v₂)
        (hcont.mono (hcol_sub.trans hsub)),
      rectBoundary_split_im hxk_le hlo_hi hhi_v₂
        (hcont.mono fun _ hz ↦ hsub (hcol_sub ⟨hz.1, Icc_subset_Icc_left hv₁_lo hz.2⟩)),
      hbot0, htop0, zero_add, add_zero,
      ← rectBoundary_sub_const hxk_le hlo_hi (F w₀) (hcont.mono (hmid_sub.trans hsub))]
    refine (norm_rectBoundary_le (M := η) hxk_le hlo_hi fun z hz ↦ ?_).trans ?_
    · have hz_eq : z - w₀ = ((z.re - xk : ℝ) : ℂ) + ((z.im - y_lo : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [w₀]
      have hdist : dist z w₀ < δ_uc := by
        rw [dist_eq_norm, hz_eq]
        have hn : ‖((z.re - xk : ℝ) : ℂ) + ((z.im - y_lo : ℝ) : ℂ) * I‖ ≤
            (z.re - xk) + (z.im - y_lo) := by
          refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_real, norm_mul, Complex.norm_real, norm_I, mul_one, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hz.1.1),
            abs_of_nonneg (sub_nonneg.mpr hz.2.1)]
        linarith [hz.1.2, hz.2.2, hy_diff]
      exact (dist_eq_norm (F z) (F w₀) ▸ huc z (hmid_sub hz) w₀ hw₀_mem hdist).le
    · rw [hxk_diff]
      exact mul_le_mul_of_nonneg_left (by linarith [hy_diff]) (div_pos hε hCpos).le
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hcol)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact le_of_eq (by dsimp [η, δx]; field_simp [hNpos.ne', hCpos.ne'])

/-- **Painlevé removability across a Lipschitz graph.** Any Banach-valued function `F : ℂ → E`
that is continuous on an open set `Ω ⊆ ℂ` and `ℂ`-differentiable off `{z ∈ Ω | z.im = γ z.re}`
for a `K`-Lipschitz function `γ : ℝ → ℝ` is `ℂ`-differentiable on all of `Ω`. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_off_lipschitz_graph
    [CompleteSpace E] {Ω : Set ℂ} {F : ℂ → E} {γ : ℝ → ℝ} {K : ℝ≥0}
    (hγ : LipschitzWith K γ) (hΩ : IsOpen Ω) (hcont : ContinuousOn F Ω)
    (hdiff : DifferentiableOn ℂ F (Ω ∩ {z : ℂ | z.im ≠ γ z.re})) :
    DifferentiableOn ℂ F Ω := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hΩ).mp ⟨fun z w hsub ↦ ?_, hcont⟩
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  change rectBoundary F z.re w.re z.im w.im = 0
  have hle : ∀ x₁ x₂ y₁ y₂ : ℝ, x₁ ≤ x₂ → y₁ ≤ y₂ →
      Icc x₁ x₂ ×ℂ Icc y₁ y₂ ⊆ Rectangle z w → rectBoundary F x₁ x₂ y₁ y₂ = 0 := by
    intro x₁ x₂ y₁ y₂ hx hy hr
    rcases eq_or_lt_of_le hx with rfl | hxlt; · simp [rectBoundary]
    rcases eq_or_lt_of_le hy with rfl | hylt; · simp [rectBoundary]
    exact rectBoundary_eq_zero_of_lipschitz hγ hcont hdiff hxlt hylt (hr.trans hsub)
  rcases le_total z.re w.re with hx | hx <;> rcases le_total z.im w.im with hy | hy
  · exact hle z.re w.re z.im w.im hx hy (by simp [Rectangle, uIcc_of_le hx, uIcc_of_le hy])
  · rw [← neg_eq_zero, ← rectBoundary_swap_im]
    exact hle z.re w.re w.im z.im hx hy (by simp [Rectangle, uIcc_of_le hx, uIcc_of_ge hy])
  · rw [← neg_eq_zero, ← rectBoundary_swap_re]
    exact hle w.re z.re z.im w.im hx hy (by simp [Rectangle, uIcc_of_ge hx, uIcc_of_le hy])
  · rw [rectBoundary_swap_re F w.re z.re z.im w.im, rectBoundary_swap_im F w.re z.re w.im z.im,
      neg_neg]
    exact hle w.re z.re w.im z.im hx hy (by simp [Rectangle, uIcc_of_ge hx, uIcc_of_ge hy])

private lemma lipschitzWith_clamp {γ : ℝ → ℝ} {K : ℝ≥0} {a₁ b₁ : ℝ} (hab : a₁ ≤ b₁)
    (hγ : LipschitzOnWith K γ (Icc a₁ b₁)) :
    LipschitzWith K (fun x : ℝ ↦ γ (max a₁ (min b₁ x))) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hm : ∀ t : ℝ, max a₁ (min b₁ t) ∈ Icc a₁ b₁ :=
      fun _ ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    refine (hγ.dist_le_mul _ (hm x) _ (hm y)).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    simp only [max_def, min_def]
    split_ifs <;> constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]

/-- **Holomorphic vanishing from a Lipschitz graph boundary (limit form).** If `f : ℂ → E` is
`ℂ`-differentiable on an open preconnected set `D` containing
`S = {z : ℂ | z.re ∈ Ioo a b ∧ c < z.im ∧ z.im < γ z.re}` (`a < b`, `γ` `K`-Lipschitz on `Ioo a b`
with `c < γ x`) and `f → 0` along `S` at `(x : ℂ) + (γ x : ℂ) * I` for all `x ∈ Ioo a b`, then
`f = 0` on `D`. -/
theorem eqOn_zero_of_tendsto_zero_on_lipschitz_graph [CompleteSpace E]
    {a b c : ℝ} {γ : ℝ → ℝ} {K : ℝ≥0} {D : Set ℂ} {f : ℂ → E}
    (hab : a < b) (hγ : LipschitzOnWith K γ (Ioo a b)) (hc : ∀ x ∈ Ioo a b, c < γ x)
    (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    (hsub : {z : ℂ | z.re ∈ Ioo a b ∧ c < z.im ∧ z.im < γ z.re} ⊆ D)
    (hf : DifferentiableOn ℂ f D)
    (hlim : ∀ x ∈ Ioo a b, Tendsto f
      (𝓝[{z : ℂ | z.re ∈ Ioo a b ∧ c < z.im ∧ z.im < γ z.re}] ((x : ℂ) + (γ x : ℂ) * I)) (𝓝 0)) :
    EqOn f 0 D := by
  set x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hcx₀ : c < γ x₀ := hc x₀ hx₀
  set c₁ : ℝ := (c + γ x₀) / 2; set M : ℝ := γ x₀ + 1
  have hcc₁ : c < c₁ := by dsimp [c₁]; linarith
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (isOpen_Ioo.mem_nhds hx₀) ((hγ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hx₀))
      |>.preimage_mem_nhds (Ioo_mem_nhds (by dsimp [c₁]; linarith : c₁ < γ x₀)
        (by dsimp [M]; linarith : γ x₀ < M))))
  set a₁ : ℝ := x₀ - r₀ / 2; set b₁ : ℝ := x₀ + r₀ / 2
  have ha₁b₁ : a₁ < b₁ := by dsimp [a₁, b₁]; linarith
  have hIcc : Icc a₁ b₁ ⊆ Ioo a b := fun x hx ↦ (hr₀_sub (by
    change x₀ - r₀ / 2 ≤ x ∧ x ≤ x₀ + r₀ / 2 at hx
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2])).1
  set γ₁ : ℝ → ℝ := fun x ↦ γ (max a₁ (min b₁ x))
  have hγ₁_lip : LipschitzWith K γ₁ := lipschitzWith_clamp ha₁b₁.le (hγ.mono hIcc)
  have hγ₁_eq : ∀ x ∈ Icc a₁ b₁, γ₁ x = γ x :=
    fun x hx ↦ by simp [γ₁, min_eq_right hx.2, max_eq_right hx.1]
  set R : Set ℂ := Ioo a₁ b₁ ×ℂ Ioo c₁ M
  have hR_open : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  have hR_conn : IsPreconnected R := by
    have : R = Complex.equivRealProdCLM.symm '' (Ioo a₁ b₁ ×ˢ Ioo c₁ M) := by
      ext z; exact ⟨fun hz ↦ ⟨(z.re, z.im), hz, by simp [Complex.equivRealProdCLM_symm_apply]⟩,
        fun ⟨⟨x, y⟩, h, h'⟩ ↦ h' ▸ ⟨by simpa [Complex.equivRealProdCLM_symm_apply] using h.1,
          by simpa [Complex.equivRealProdCLM_symm_apply] using h.2⟩⟩
    exact this ▸ (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      Complex.equivRealProdCLM.symm.continuous.continuousOn
  let F : ℂ → E := fun z ↦ if z.im < γ₁ z.re then f z else 0
  have hlow_open : IsOpen (R ∩ {z : ℂ | z.im < γ₁ z.re}) :=
    hR_open.inter (isOpen_lt continuous_im (hγ₁_lip.continuous.comp continuous_re))
  have hhigh_open : IsOpen (R ∩ {z : ℂ | γ₁ z.re < z.im}) :=
    hR_open.inter (isOpen_lt (hγ₁_lip.continuous.comp continuous_re) continuous_im)
  have hlow_S : R ∩ {z : ℂ | z.im < γ₁ z.re} ⊆
      {z : ℂ | z.re ∈ Ioo a b ∧ c < z.im ∧ z.im < γ z.re} := fun z ⟨hzR, hzim⟩ ↦
    ⟨hIcc (Ioo_subset_Icc_self hzR.1), hcc₁.trans hzR.2.1,
      by simpa [hγ₁_eq z.re (Ioo_subset_Icc_self hzR.1)] using hzim⟩
  have hF_low : DifferentiableOn ℂ F (R ∩ {z : ℂ | z.im < γ₁ z.re}) :=
    (hf.mono (hlow_S.trans hsub)).congr fun z hz ↦ ite_eq_left hz.2
  have hF_high : DifferentiableOn ℂ F (R ∩ {z : ℂ | γ₁ z.re < z.im}) :=
    (differentiableOn_const (0 : E)).congr fun z hz ↦ ite_eq_right (not_lt.mpr hz.2.le)
  have hF_off : DifferentiableOn ℂ F (R ∩ {z : ℂ | z.im ≠ γ₁ z.re}) := by
    rw [show R ∩ {z : ℂ | z.im ≠ γ₁ z.re} =
      (R ∩ {z : ℂ | z.im < γ₁ z.re}) ∪ (R ∩ {z : ℂ | γ₁ z.re < z.im}) by
        ext z; simp only [mem_inter_iff, mem_ofPred_eq, mem_union, ne_iff_lt_or_gt]; tauto]
    exact hF_low.union_of_isOpen hF_high hlow_open hhigh_open
  have hF_cont : ContinuousOn F R := fun z₀ hz₀ ↦ by
    rcases lt_trichotomy z₀.im (γ₁ z₀.re) with hlt | heq | hgt
    · exact (hF_low.continuousOn.continuousAt (hlow_open.mem_nhds ⟨hz₀, hlt⟩)).continuousWithinAt
    · refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
      have hx₁ : z₀.re ∈ Icc a₁ b₁ := Ioo_subset_Icc_self hz₀.1
      have hz₀_eq : (z₀.re : ℂ) + (γ z₀.re : ℂ) * I = z₀ := by
        apply Complex.ext <;> simp [heq, hγ₁_eq z₀.re hx₁]
      have hFz₀ : F z₀ = 0 := ite_eq_right (by rw [heq]; exact lt_irrefl _)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (by simpa only [hz₀_eq] using hlim z₀.re (hIcc hx₁)) ε hε
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp (hR_open.mem_nhds hz₀)
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun w hw ↦ ?_⟩
      by_cases hwlt : w.im < γ₁ w.re
      · rw [show F w = f w from ite_eq_left hwlt, hFz₀]
        exact hδ₁ (hlow_S ⟨hδ₂ (lt_of_lt_of_le hw (min_le_right _ _)), hwlt⟩)
          (lt_of_lt_of_le hw (min_le_left _ _))
      · simp [F, hwlt, hFz₀, hε]
    · exact (hF_high.continuousOn.continuousAt (hhigh_open.mem_nhds ⟨hz₀, hgt⟩)).continuousWithinAt
  have hF_holo := differentiableOn_of_continuousOn_of_differentiableOn_off_lipschitz_graph
    hγ₁_lip hR_open hF_cont hF_off
  have hx₀_Ioo : x₀ ∈ Ioo a₁ b₁ := ⟨by dsimp [a₁]; linarith, by dsimp [b₁]; linarith⟩
  have hz₁ : (x₀ : ℂ) + (((γ x₀ + M) / 2 : ℝ) : ℂ) * I ∈ R ∩ {z : ℂ | γ₁ z.re < z.im} := by
    refine ⟨⟨by simpa using hx₀_Ioo, by simp; dsimp [c₁, M]; constructor <;> linarith⟩, ?_⟩
    change γ₁ _ < _; simp [hγ₁_eq x₀ (Ioo_subset_Icc_self hx₀_Ioo), M]; linarith
  have hF0 : EqOn F 0 R :=
    ((Complex.analyticOnNhd_iff_differentiableOn hR_open).mpr hF_holo)
      |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero hR_conn hz₁.1
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hhigh_open.mem_nhds hz₁,
        fun _ hz ↦ ite_eq_right (not_lt.mpr hz.2.le)⟩)
  have hz₂ : (x₀ : ℂ) + (((c₁ + γ x₀) / 2 : ℝ) : ℂ) * I ∈ R ∩ {z : ℂ | z.im < γ₁ z.re} := by
    refine ⟨⟨by simpa using hx₀_Ioo, by simp; dsimp [c₁, M]; constructor <;> linarith⟩, ?_⟩
    change _ < γ₁ _; simp [hγ₁_eq x₀ (Ioo_subset_Icc_self hx₀_Ioo)]; dsimp [c₁]; linarith
  exact ((Complex.analyticOnNhd_iff_differentiableOn hD_open).mpr hf)
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero hD_conn (hsub (hlow_S hz₂))
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hlow_open.mem_nhds hz₂,
      fun z hz ↦ (ite_eq_left hz.2).symm.trans (hF0 hz.1)⟩)

/-- **Holomorphic vanishing from a Lipschitz graph boundary.** If `f : ℂ → E` is `ℂ`-differentiable
on an open preconnected set `D` containing `{z : ℂ | z.re ∈ Ioo a b ∧ c < z.im ∧ z.im < γ z.re}`,
is continuous on `{z : ℂ | z.re ∈ Ioo a b ∧ c < z.im ∧ z.im ≤ γ z.re}`, and vanishes along the
Lipschitz graph `y = γ(x)` (`x ∈ Ioo a b`), then `f = 0` on `D`. -/
theorem eqOn_zero_of_zero_on_lipschitz_graph [CompleteSpace E]
    {a b c : ℝ} {γ : ℝ → ℝ} {K : ℝ≥0} {D : Set ℂ} {f : ℂ → E}
    (hab : a < b) (hγ : LipschitzOnWith K γ (Ioo a b)) (hc : ∀ x ∈ Ioo a b, c < γ x)
    (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    (hsub : {z : ℂ | z.re ∈ Ioo a b ∧ c < z.im ∧ z.im < γ z.re} ⊆ D)
    (hf : DifferentiableOn ℂ f D)
    (hcont : ContinuousOn f {z : ℂ | z.re ∈ Ioo a b ∧ c < z.im ∧ z.im ≤ γ z.re})
    (hzero : ∀ x ∈ Ioo a b, f ((x : ℂ) + (γ x : ℂ) * I) = 0) :
    EqOn f 0 D :=
  eqOn_zero_of_tendsto_zero_on_lipschitz_graph hab hγ hc hD_open hD_conn hsub hf fun x hx ↦ by
    have hc_at := (hcont ((x : ℂ) + (γ x : ℂ) * I) (by simp [hx.1, hx.2, hc x hx])).mono
      fun _ (hz : _ ∈ {z : ℂ | z.re ∈ Ioo a b ∧ c < z.im ∧ z.im < γ z.re}) ↦
        ⟨hz.1, hz.2.1, hz.2.2.le⟩
    simpa [ContinuousWithinAt, hzero x hx] using hc_at

private lemma exists_lipschitzOnWith_subinterval {a b : ℝ} {γ : ℝ → ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 1 γ (Ioo a b)) :
    ∃ a₁ b₁ : ℝ, a₁ < b₁ ∧ Icc a₁ b₁ ⊆ Ioo a b ∧ ∃ C : ℝ≥0, LipschitzOnWith C γ (Icc a₁ b₁) := by
  set a₁ : ℝ := (3 * a + b) / 4; set b₁ : ℝ := (a + 3 * b) / 4
  have hsub : Icc a₁ b₁ ⊆ Ioo a b := fun x hx ↦
    ⟨by dsimp [a₁] at hx; linarith [hx.1], by dsimp [b₁] at hx; linarith [hx.2]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (((hγ.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub).nnNorm)
  exact ⟨a₁, b₁, by dsimp [a₁, b₁]; linarith, hsub, C,
    (convex_Icc a₁ b₁).lipschitzOnWith_of_nnNorm_deriv_le
      (fun x hx ↦ (hγ.contDiffAt (isOpen_Ioo.mem_nhds (hsub hx))).differentiableAt one_ne_zero)
      fun x hx ↦ hC (mem_image_of_mem _ hx)⟩

/-- **Holomorphic vanishing from a `C¹` graph boundary.** If `γ : ℝ → ℝ` is `C¹` on `Ioo a b` with
`c < γ x`, `D ⊆ ℂ` is open and preconnected containing
`{z | z.re ∈ Ioo a b ∧ c < z.im ∧ z.im < γ z.re}`, and `f : ℂ → E` is `ℂ`-differentiable on `D`,
continuous up to the graph, and zero along `(x : ℂ) + (γ x : ℂ) * I`, then `f = 0` on `D`. -/
theorem eqOn_zero_of_zero_on_graph [CompleteSpace E]
    {a b c : ℝ} {γ : ℝ → ℝ} {D : Set ℂ} {f : ℂ → E}
    (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Ioo a b)) (hc : ∀ x ∈ Ioo a b, c < γ x)
    (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    (hsub : {z : ℂ | z.re ∈ Ioo a b ∧ c < z.im ∧ z.im < γ z.re} ⊆ D)
    (hf : DifferentiableOn ℂ f D)
    (hcont : ContinuousOn f {z : ℂ | z.re ∈ Ioo a b ∧ c < z.im ∧ z.im ≤ γ z.re})
    (hzero : ∀ x ∈ Ioo a b, f ((x : ℂ) + (γ x : ℂ) * I) = 0) :
    EqOn f 0 D := by
  obtain ⟨a₁, b₁, ha₁b₁, hIcc, C, hlip⟩ := exists_lipschitzOnWith_subinterval hab hγ
  exact eqOn_zero_of_zero_on_lipschitz_graph ha₁b₁ (hlip.mono Ioo_subset_Icc_self)
    (fun x hx ↦ hc x (hIcc (Ioo_subset_Icc_self hx))) hD_open hD_conn
    (fun z hz ↦ hsub ⟨hIcc (Ioo_subset_Icc_self hz.1), hz.2⟩) hf
    (hcont.mono fun z hz ↦ ⟨hIcc (Ioo_subset_Icc_self hz.1), hz.2⟩)
    (fun x hx ↦ hzero x (hIcc (Ioo_subset_Icc_self hx)))

end GraphRemovability

section PlanarHarmonicCauchy

private lemma deriv_re_eq_fderiv_one {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p) :
    deriv (fun x : ℝ ↦ u (x, p.2)) p.1 = fderiv ℝ u p (1, 0) :=
  (hu.hasFDerivAt.comp_hasDerivAt p.1
    (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv

private lemma deriv_im_eq_fderiv_I {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p) :
    deriv (fun y : ℝ ↦ u (p.1, y)) p.2 = fderiv ℝ u p (0, 1) :=
  (hu.hasFDerivAt.comp_hasDerivAt p.2
    (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv

private lemma fderiv_comp_equivRealProdCLM_one {u : ℝ × ℝ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u (z.re, z.im)) :
    fderiv ℝ (u ∘ Complex.equivRealProdCLM) z 1 = deriv (fun x : ℝ ↦ u (x, z.im)) z.re := by
  have hv := hu.comp z Complex.equivRealProdCLM.differentiableAt
  have hφ : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * I) 1 z.re := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const ((z.im : ℂ) * I)
  simpa [Function.comp_def] using
    (hv.hasFDerivAt.comp_hasDerivAt_of_eq z.re hφ (re_add_im z).symm).deriv.symm

private lemma fderiv_comp_equivRealProdCLM_I {u : ℝ × ℝ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u (z.re, z.im)) :
    fderiv ℝ (u ∘ Complex.equivRealProdCLM) z I = deriv (fun y : ℝ ↦ u (z.re, y)) z.im := by
  have hv := hu.comp z Complex.equivRealProdCLM.differentiableAt
  have hφ : HasDerivAt (fun y : ℝ ↦ (z.re : ℂ) + (y : ℂ) * I) I z.im := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const I).const_add (z.re : ℂ)
  simpa [Function.comp_def] using
    (hv.hasFDerivAt.comp_hasDerivAt_of_eq z.im hφ (re_add_im z).symm).deriv.symm

private lemma harmonicOnNhd_comp_equivRealProdCLM {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hD_open : IsOpen D) (hu : ContDiffOn ℝ 2 u D)
    (hlap : ∀ p ∈ D, deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 +
      deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2 = 0) :
    HarmonicOnNhd (u ∘ Complex.equivRealProdCLM) {z : ℂ | (z.re, z.im) ∈ D} := by
  set Ω : Set ℂ := {z : ℂ | (z.re, z.im) ∈ D}
  have hΩ_open : IsOpen Ω := hD_open.preimage Complex.equivRealProdCLM.continuous
  have hv_cd : ∀ w ∈ Ω, ContDiffAt ℝ 2 (u ∘ Complex.equivRealProdCLM) w := fun w hw ↦
    (hu.contDiffAt (hD_open.mem_nhds hw)).comp w Complex.equivRealProdCLM.contDiff.contDiffAt
  have hv_lap : ∀ w ∈ Ω, Δ (u ∘ Complex.equivRealProdCLM) w = 0 := fun w hw ↦ by
    set v : ℂ → ℝ := u ∘ Complex.equivRealProdCLM
    have hfd : DifferentiableAt ℝ (fderiv ℝ v) w :=
      ((hv_cd w hw).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hfd]
    have hφx : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (w.im : ℂ) * I) 1 w.re := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := w.re)).add_const ((w.im : ℂ) * I)
    have hφy : HasDerivAt (fun y : ℝ ↦ (w.re : ℂ) + (y : ℂ) * I) I w.im := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := w.im)).mul_const I).const_add (w.re : ℂ)
    have hdx1 := ((hfd.clm_apply (differentiableAt_const 1)).hasFDerivAt.comp_hasDerivAt_of_eq
      w.re hφx (re_add_im w).symm).deriv
    have hdyI := ((hfd.clm_apply (differentiableAt_const I)).hasFDerivAt.comp_hasDerivAt_of_eq
      w.im hφy (re_add_im w).symm).deriv
    have hevx : (fun x : ℝ ↦ fderiv ℝ v ((x : ℂ) + (w.im : ℂ) * I) 1) =ᶠ[𝓝 w.re]
        fun x : ℝ ↦ deriv (fun x' ↦ u (x', w.im)) x := by
      filter_upwards [(hΩ_open.preimage (by fun_prop : Continuous fun x : ℝ ↦
        (x : ℂ) + (w.im : ℂ) * I)).mem_nhds (by simpa [re_add_im] using hw)] with x hx
      simpa using fderiv_comp_equivRealProdCLM_one
        ((hu.contDiffAt (hD_open.mem_nhds hx)).differentiableAt (by decide))
    have hevy : (fun y : ℝ ↦ fderiv ℝ v ((w.re : ℂ) + (y : ℂ) * I) I) =ᶠ[𝓝 w.im]
        fun y : ℝ ↦ deriv (fun y' ↦ u (w.re, y')) y := by
      filter_upwards [(hΩ_open.preimage (by fun_prop : Continuous fun y : ℝ ↦
        (w.re : ℂ) + (y : ℂ) * I)).mem_nhds (by simpa [re_add_im] using hw)] with y hy
      simpa using fderiv_comp_equivRealProdCLM_I
        ((hu.contDiffAt (hD_open.mem_nhds hy)).differentiableAt (by decide))
    rw [← hdx1, ← hdyI]
    simp only [Function.comp_def]
    rw [hevx.deriv_eq, hevy.deriv_eq]
    exact hlap _ hw
  exact fun z hz ↦ ⟨hv_cd z hz, Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Ω, hΩ_open.mem_nhds hz, fun w hw ↦ hv_lap w hw⟩⟩

/-- **Holomorphicity of the planar conjugate gradient.** If `u : ℝ × ℝ → ℝ` is `C²` on an open set
`D ⊆ ℝ × ℝ` and satisfies `u_{xx} + u_{yy} = 0` on `D`, then
`z ↦ u_x(z.re, z.im) - i u_y(z.re, z.im)` is `ℂ`-differentiable on
`{z : ℂ | (z.re, z.im) ∈ D}`. -/
theorem differentiableOn_complex_conjugate_gradient {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hD_open : IsOpen D) (hu : ContDiffOn ℝ 2 u D)
    (hlap : ∀ p ∈ D, deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 +
      deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2 = 0) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.ofReal (deriv (fun x ↦ u (x, z.im)) z.re) -
        I * Complex.ofReal (deriv (fun y ↦ u (z.re, y)) z.im))
      {z : ℂ | (z.re, z.im) ∈ D} := fun z hz ↦ by
  have hharm := harmonicOnNhd_comp_equivRealProdCLM hD_open hu hlap
  refine (HarmonicAt.differentiableAt_complex_partial (hharm z hz)).differentiableWithinAt.congr
    (fun w hw ↦ ?_) ?_
  · have hdu := (hu.contDiffAt (hD_open.mem_nhds hw)).differentiableAt (by decide)
    simp [fderiv_comp_equivRealProdCLM_one hdu, fderiv_comp_equivRealProdCLM_I hdu]
  · have hdu := (hu.contDiffAt (hD_open.mem_nhds hz)).differentiableAt (by decide)
    simp [fderiv_comp_equivRealProdCLM_one hdu, fderiv_comp_equivRealProdCLM_I hdu]

/-- **Vanishing tangential derivative along a `C¹` graph.** If `u : ℝ × ℝ → ℝ` is `ℝ`-differentiable
on an open set `D` containing `S = {p | p.1 ∈ Ioo a b ∧ c < p.2 ∧ p.2 < γ p.1}`, tends to `0` at
every graph point `(t, γ t)` along `S`, and its partial derivatives `(u_x, u_y)` tend to
`(ux₀, uy₀)` at `(x, γ x)` along `S`, then `ux₀ + deriv γ x * uy₀ = 0`. -/
theorem tangential_deriv_eq_zero_of_tendsto_zero_on_graph
    {a b c : ℝ} {γ : ℝ → ℝ} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {x ux₀ uy₀ : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Ioo a b)) (hc : ∀ t ∈ Ioo a b, c < γ t) (hD_open : IsOpen D)
    (hsub : {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ c < p.2 ∧ p.2 < γ p.1} ⊆ D)
    (hu : DifferentiableOn ℝ u D)
    (hu0 : ∀ t ∈ Ioo a b,
      Tendsto u (𝓝[{p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ c < p.2 ∧ p.2 < γ p.1}] (t, γ t)) (𝓝 0))
    (hx : x ∈ Ioo a b)
    (hux : Tendsto (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u (t, p.2)) p.1)
      (𝓝[{p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ c < p.2 ∧ p.2 < γ p.1}] (x, γ x)) (𝓝 ux₀))
    (huy : Tendsto (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u (p.1, t)) p.2)
      (𝓝[{p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ c < p.2 ∧ p.2 < γ p.1}] (x, γ x)) (𝓝 uy₀)) :
    ux₀ + deriv γ x * uy₀ = 0 := by
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ c < p.2 ∧ p.2 < γ p.1}
  rw [← abs_nonpos_iff]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  set M : ℝ := 3 + |deriv γ x| + |uy₀|
  have hMpos : 0 < M := by positivity
  set η : ℝ := min 1 (ε / M)
  have hηpos : 0 < η := lt_min zero_lt_one (div_pos hε hMpos)
  obtain ⟨r₁, hr₁_pos, hr₁x⟩ := Metric.tendsto_nhdsWithin_nhds.mp hux η hηpos
  obtain ⟨r₂, hr₂_pos, hr₂y⟩ := Metric.tendsto_nhdsWithin_nhds.mp huy η hηpos
  set r₀ : ℝ := min r₁ r₂
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos hr₂_pos
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_Ioo.mem_nhds hx)
    (Filter.inter_mem ((hγ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hx)).preimage_mem_nhds
      (Metric.ball_mem_nhds (γ x) (by positivity : 0 < r₀ / 4)))
      (((hγ.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
        (isOpen_Ioo.mem_nhds hx)).preimage_mem_nhds (Metric.ball_mem_nhds (deriv γ x) hηpos))))
  set h : ℝ := min (ρ₁ / 2) (r₀ / 2)
  have hh_pos : 0 < h := lt_min (half_pos hρ₁_pos) (half_pos hr₀_pos)
  have hIcc_ball : Icc x (x + h) ⊆ ball x ρ₁ := fun t ht ↦ by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr ht.2)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₁_pos))
  have hIcc_Ioo : Icc x (x + h) ⊆ Ioo a b := fun t ht ↦ (hρ₁ (hIcc_ball ht)).1
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨x, le_rfl, le_add_of_nonneg_right hh_pos.le⟩
    ((hγ.continuousOn.mono hIcc_Ioo).sub (continuousOn_const (c := c)))
  have hgap_pos : 0 < γ t_min - c := sub_pos.mpr (hc t_min (hIcc_Ioo ht_min_mem))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hu0 x hx)
    (η * h / 2) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hu0 (x + h) (hIcc_Ioo ⟨le_add_of_nonneg_right hh_pos.le, le_rfl⟩)) (η * h / 2) (by positivity)
  set δ₀ : ℝ := min (min (γ t_min - c) (r₀ / 4)) (min δ₁ δ₂)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hgap_pos (by positivity)) (lt_min hδ₁_pos hδ₂_pos)
  set δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hcurve_S : ∀ t ∈ Icc x (x + h), (t, γ t - δ) ∈ S := fun t ht ↦ by
    have : δ < γ t_min - c :=
      lt_of_lt_of_le (half_lt_self hδ₀_pos) ((min_le_left _ _).trans (min_le_left _ _))
    have hmin_t : γ t_min - c ≤ γ t - c := isMinOn_iff.mp ht_min t ht
    exact ⟨hIcc_Ioo ht, lt_sub_iff_add_lt.mpr (lt_sub_iff_add_lt'.mp (lt_of_lt_of_le this hmin_t)),
      sub_lt_self _ hδ_pos⟩
  let g : ℝ → ℝ := fun t ↦ u (t, γ t - δ)
  let g' : ℝ → ℝ := fun t ↦ deriv (fun s ↦ u (s, γ t - δ)) t +
    deriv γ t * deriv (fun s ↦ u (t, s)) (γ t - δ)
  have hg_deriv : ∀ t ∈ Icc x (x + h), HasDerivAt g (g' t) t := fun t ht ↦ by
    have hdu := hu.differentiableAt (hD_open.mem_nhds (hsub (hcurve_S t ht)))
    have hdγ := ((hγ.contDiffAt (isOpen_Ioo.mem_nhds (hIcc_Ioo ht))).differentiableAt
      one_ne_zero).hasDerivAt
    have hcomp := hdu.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hdγ.sub_const δ))
    have hv : ((1 : ℝ), deriv γ t) = (1, 0) + deriv γ t • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rwa [hv, map_add, map_smul, smul_eq_mul, ← deriv_re_eq_fderiv_one hdu,
      ← deriv_im_eq_fderiv_I hdu] at hcomp
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' (lt_add_of_pos_right x hh_pos)
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ hg_deriv t (Ioo_subset_Icc_self ht)
  have hξ_Icc : ξ ∈ Icc x (x + h) := Ioo_subset_Icc_self hξ
  have hpξ_dist : dist (ξ, γ ξ - δ) (x, γ x) < r₀ := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have hγξ : |γ ξ - γ x| < r₀ / 4 := by simpa [Real.dist_eq] using (hρ₁ (hIcc_ball hξ_Icc)).2.1
    have hδ_r : δ < r₀ / 4 :=
      lt_of_lt_of_le (half_lt_self hδ₀_pos) ((min_le_left _ _).trans (min_le_right _ _))
    have htri : |γ ξ - δ - γ x| ≤ |γ ξ - γ x| + |δ| := by
      simpa [sub_right_comm] using abs_sub (γ ξ - γ x) δ
    refine ⟨?_, ?_⟩
    · rw [abs_of_pos (sub_pos.mpr hξ.1)]
      exact lt_of_lt_of_le (sub_lt_iff_lt_add'.mpr hξ.2)
        ((min_le_right _ _).trans (half_le_self hr₀_pos.le))
    · rw [abs_of_pos hδ_pos] at htri
      calc |γ ξ - δ - γ x| ≤ |γ ξ - γ x| + δ := htri
        _ < r₀ / 4 + r₀ / 4 := add_lt_add hγξ hδ_r
        _ = r₀ / 2 := by ring
        _ < r₀ := half_lt_self hr₀_pos
  have hux_c : |deriv (fun s ↦ u (s, γ ξ - δ)) ξ - ux₀| < η := by
    simpa [Real.dist_eq] using hr₁x (hcurve_S ξ hξ_Icc)
      (lt_of_lt_of_le hpξ_dist (min_le_left _ _))
  have huy_c : |deriv (fun s ↦ u (ξ, s)) (γ ξ - δ) - uy₀| < η := by
    simpa [Real.dist_eq] using hr₂y (hcurve_S ξ hξ_Icc)
      (lt_of_lt_of_le hpξ_dist (min_le_right _ _))
  have hdγ_c : |deriv γ ξ - deriv γ x| < η := by
    simpa [Real.dist_eq] using (hρ₁ (hIcc_ball hξ_Icc)).2.2
  have huy_bdd : |deriv (fun s ↦ u (ξ, s)) (γ ξ - δ)| ≤ |uy₀| + 1 := by
    have hη1 : η ≤ 1 := min_le_left _ _
    exact sub_le_iff_le_add'.mp
      ((abs_sub_abs_le_abs_sub (deriv (fun s ↦ u (ξ, s)) (γ ξ - δ)) uy₀).trans
        (huy_c.le.trans hη1))
  have hu_x : |g x| < η * h / 2 := by
    have : δ < δ₁ := lt_of_lt_of_le (half_lt_self hδ₀_pos)
      ((min_le_right _ _).trans (min_le_left _ _))
    simpa [g, Real.dist_eq] using hδ₁ (hcurve_S x ⟨le_rfl, le_add_of_nonneg_right hh_pos.le⟩)
      (by simp [Prod.dist_eq, abs_of_pos hδ_pos, hδ₁_pos, this])
  have hu_xh : |g (x + h)| < η * h / 2 := by
    have : δ < δ₂ := lt_of_lt_of_le (half_lt_self hδ₀_pos)
      ((min_le_right _ _).trans (min_le_right _ _))
    simpa [g, Real.dist_eq] using hδ₂ (hcurve_S (x + h) ⟨le_add_of_nonneg_right hh_pos.le, le_rfl⟩)
      (by simp [Prod.dist_eq, abs_of_pos hδ_pos, hδ₂_pos, this])
  have hslope_le : |g' ξ| ≤ η := by
    rw [show g' ξ = (g (x + h) - g x) / h by simpa [add_sub_cancel_left] using hslope,
      abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
    exact (abs_sub _ _).trans (by have := add_lt_add hu_xh hu_x; ring_nf at this ⊢; exact this.le)
  have hid : ux₀ + deriv γ x * uy₀ = g' ξ - (deriv (fun s ↦ u (s, γ ξ - δ)) ξ - ux₀) -
      (deriv γ ξ - deriv γ x) * deriv (fun s ↦ u (ξ, s)) (γ ξ - δ) -
      deriv γ x * (deriv (fun s ↦ u (ξ, s)) (γ ξ - δ) - uy₀) := by dsimp [g']; ring
  have hp1 : |(deriv γ ξ - deriv γ x) * deriv (fun s ↦ u (ξ, s)) (γ ξ - δ)| ≤ η * (|uy₀| + 1) := by
    rw [abs_mul]; exact mul_le_mul hdγ_c.le huy_bdd (abs_nonneg _) hηpos.le
  have hp2 : |deriv γ x * (deriv (fun s ↦ u (ξ, s)) (γ ξ - δ) - uy₀)| ≤ |deriv γ x| * η := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left huy_c.le (abs_nonneg _)
  have htri : |ux₀ + deriv γ x * uy₀| ≤ M * η := by
    rw [hid]
    have h1 := abs_sub (g' ξ - (deriv (fun s ↦ u (s, γ ξ - δ)) ξ - ux₀))
      ((deriv γ ξ - deriv γ x) * deriv (fun s ↦ u (ξ, s)) (γ ξ - δ))
    have h2 := abs_sub (g' ξ) (deriv (fun s ↦ u (s, γ ξ - δ)) ξ - ux₀)
    calc _ ≤ _ := abs_sub _ _
      _ ≤ (|g' ξ| + |deriv (fun s ↦ u (s, γ ξ - δ)) ξ - ux₀| +
            |(deriv γ ξ - deriv γ x) * deriv (fun s ↦ u (ξ, s)) (γ ξ - δ)|) +
            |deriv γ x * (deriv (fun s ↦ u (ξ, s)) (γ ξ - δ) - uy₀)| := by
        gcongr; exact h1.trans (add_le_add h2 le_rfl)
      _ ≤ (η + η + η * (|uy₀| + 1)) + |deriv γ x| * η := by gcongr
      _ = M * η := by dsimp [M]; ring
  exact htri.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hMpos.le).trans
    (by rw [mul_div_cancel₀ _ hMpos.ne']))

private lemma eqOn_const_of_conjugate_gradient_zero {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hD_open : IsOpen D) (hD_conn : IsPreconnected D) (hu : DifferentiableOn ℝ u D)
    (hF0 : EqOn (fun z : ℂ ↦ Complex.ofReal (deriv (fun x ↦ u (x, z.im)) z.re) -
      I * Complex.ofReal (deriv (fun y ↦ u (z.re, y)) z.im)) 0 {z : ℂ | (z.re, z.im) ∈ D}) :
    ∀ p ∈ D, ∀ q ∈ D, u p = u q := fun p hp q hq ↦ by
  refine hD_open.is_const_of_fderiv_eq_zero hD_conn hu (fun r hr ↦ ?_) hp hq
  have h0 := hF0 (show (r.1 : ℂ) + (r.2 : ℂ) * I ∈ {z : ℂ | (z.re, z.im) ∈ D} by simp [hr])
  have hdu := hu.differentiableAt (hD_open.mem_nhds hr)
  have hre0 : fderiv ℝ u r (1, 0) = 0 := by
    rw [← deriv_re_eq_fderiv_one hdu]; simpa using congrArg Complex.re h0
  have him0 : fderiv ℝ u r (0, 1) = 0 := by
    rw [← deriv_im_eq_fderiv_I hdu]; have := congrArg Complex.im h0; simp at this; linarith
  refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
  rw [show (v₁, v₂) = v₁ • ((1 : ℝ), (0 : ℝ)) + v₂ • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, map_smul, hre0, him0]; simp

/-- **Planar harmonic Cauchy uniqueness from a `C¹` graph.** Let `D ⊆ ℝ × ℝ` be open and
preconnected containing `S = {p | p.1 ∈ Ioo a b ∧ c < p.2 ∧ p.2 < γ p.1}` (`a < b`, `γ` `C¹` on
`Ioo a b` with `c < γ x`). If `u : ℝ × ℝ → ℝ` is `C²` with `u_{xx} + u_{yy} = 0` on `D`, `u → 0`
along `S` at `(x, γ x)`, and `(u_x, u_y)` has boundary limits `(ux₀ x, uy₀ x)` satisfying
`-deriv γ x * ux₀ x + uy₀ x = 0`, then `u = 0` on `D`. -/
theorem harmonic_eqOn_zero_of_cauchy_zero_on_graph
    {a b c : ℝ} {γ : ℝ → ℝ} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {ux₀ uy₀ : ℝ → ℝ}
    (hab : a < b) (hγ : ContDiffOn ℝ 1 γ (Ioo a b)) (hc : ∀ x ∈ Ioo a b, c < γ x)
    (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    (hsub : {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ c < p.2 ∧ p.2 < γ p.1} ⊆ D)
    (hu : ContDiffOn ℝ 2 u D)
    (hlap : ∀ p ∈ D, deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 +
      deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2 = 0)
    (hu0 : ∀ x ∈ Ioo a b,
      Tendsto u (𝓝[{p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ c < p.2 ∧ p.2 < γ p.1}] (x, γ x)) (𝓝 0))
    (hux : ∀ x ∈ Ioo a b, Tendsto (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u (t, p.2)) p.1)
      (𝓝[{p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ c < p.2 ∧ p.2 < γ p.1}] (x, γ x)) (𝓝 (ux₀ x)))
    (huy : ∀ x ∈ Ioo a b, Tendsto (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u (p.1, t)) p.2)
      (𝓝[{p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ c < p.2 ∧ p.2 < γ p.1}] (x, γ x)) (𝓝 (uy₀ x)))
    (hnorm : ∀ x ∈ Ioo a b, -deriv γ x * ux₀ x + uy₀ x = 0) :
    EqOn u 0 D := by
  have hu_diff : DifferentiableOn ℝ u D := (hu.of_le one_le_two).differentiableOn one_ne_zero
  have hgrad0 : ∀ x ∈ Ioo a b, ux₀ x = 0 ∧ uy₀ x = 0 := fun x hx ↦ by
    have htan := tangential_deriv_eq_zero_of_tendsto_zero_on_graph hγ hc hD_open hsub hu_diff
      hu0 hx (hux x hx) (huy x hx)
    have hprod : (1 + deriv γ x ^ 2) * ux₀ x = 0 := by
      linear_combination htan - deriv γ x * hnorm x hx
    have hux0 : ux₀ x = 0 := (mul_eq_zero.mp hprod).resolve_left (by positivity)
    exact ⟨hux0, by simpa [hux0] using hnorm x hx⟩
  obtain ⟨a₁, b₁, ha₁b₁, hIcc, C, hlip⟩ := exists_lipschitzOnWith_subinterval hab hγ
  set Ω : Set ℂ := {z : ℂ | (z.re, z.im) ∈ D}
  have hΩ_conn : IsPreconnected Ω := by
    have : Ω = Complex.equivRealProdCLM.symm '' D := by
      ext z; exact ⟨fun hz ↦ ⟨(z.re, z.im), hz, by simp [Complex.equivRealProdCLM_symm_apply]⟩,
        fun ⟨⟨x, y⟩, h, h'⟩ ↦ h' ▸ by simpa [Ω, Complex.equivRealProdCLM_symm_apply] using h⟩
    exact this ▸ hD_conn.image _ Complex.equivRealProdCLM.symm.continuous.continuousOn
  have hF0 : EqOn (fun z : ℂ ↦ Complex.ofReal (deriv (fun x ↦ u (x, z.im)) z.re) -
      I * Complex.ofReal (deriv (fun y ↦ u (z.re, y)) z.im)) 0 Ω := by
    refine eqOn_zero_of_tendsto_zero_on_lipschitz_graph ha₁b₁ (hlip.mono Ioo_subset_Icc_self)
      (fun x hx ↦ hc x (hIcc (Ioo_subset_Icc_self hx)))
      (hD_open.preimage Complex.equivRealProdCLM.continuous) hΩ_conn
      (fun z hz ↦ hsub ⟨hIcc (Ioo_subset_Icc_self hz.1), hz.2⟩)
      (differentiableOn_complex_conjugate_gradient hD_open hu hlap) fun x hx ↦ ?_
    have hx' : x ∈ Ioo a b := hIcc (Ioo_subset_Icc_self hx)
    have hmap : Tendsto Complex.equivRealProdCLM
        (𝓝[{z : ℂ | z.re ∈ Ioo a₁ b₁ ∧ c < z.im ∧ z.im < γ z.re}] ((x : ℂ) + (γ x : ℂ) * I))
        (𝓝[{p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ c < p.2 ∧ p.2 < γ p.1}] (x, γ x)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun z hz ↦
        ⟨hIcc (Ioo_subset_Icc_self hz.1), hz.2⟩⟩
      have h1 : Tendsto Complex.equivRealProdCLM (𝓝 ((x : ℂ) + (γ x : ℂ) * I)) (𝓝 (x, γ x)) := by
        simpa using (Complex.equivRealProdCLM.continuous.continuousAt
          (x := (x : ℂ) + (γ x : ℂ) * I)).tendsto
      exact h1.mono_left nhdsWithin_le_nhds
    have htx := (Complex.continuous_ofReal.tendsto 0).comp
      (((hgrad0 x hx').1 ▸ hux x hx').comp hmap)
    have hty := (Complex.continuous_ofReal.tendsto 0).comp
      (((hgrad0 x hx').2 ▸ huy x hx').comp hmap)
    simpa [Function.comp_def] using htx.sub (hty.const_mul I)
  have hconst := eqOn_const_of_conjugate_gradient_zero hD_open hD_conn hu_diff hF0
  intro p hp; by_contra hup
  set x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Ioo a b := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hu0 x₀ hx₀) |u p|
    (abs_pos.mpr hup)
  set η : ℝ := min (δ' / 2) ((γ x₀ - c) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ'_pos) (half_pos (sub_pos.mpr (hc x₀ hx₀)))
  have hqS : (x₀, γ x₀ - η) ∈ {q : ℝ × ℝ | q.1 ∈ Ioo a b ∧ c < q.2 ∧ q.2 < γ q.1} :=
    ⟨hx₀, by linarith [min_le_right (δ' / 2) ((γ x₀ - c) / 2)], by linarith⟩
  have hlt := hδ' hqS (by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, show γ x₀ - η - γ x₀ = -η by ring, abs_neg,
      abs_of_pos hη_pos, max_eq_right hη_pos.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ'_pos))
  rw [Real.dist_eq, sub_zero, hconst p hp _ (hsub hqS)] at hlt
  exact lt_irrefl _ hlt

/-- **Planar harmonic Cauchy uniqueness from a flat horizontal segment.** If `D ⊆ ℝ × ℝ` is open
and preconnected containing `Ioo a b ×ˢ Ioo 0 c` (`a < b`, `0 < c`), and `u : ℝ × ℝ → ℝ` is `C²`
with `u_{xx} + u_{yy} = 0` on `D` such that `u → 0`, `u_x → ux₀ x`, and `u_y → 0` along
`Ioo a b ×ˢ Ioo 0 c` at `(x, 0)` for all `x ∈ Ioo a b`, then `u = 0` on `D`. -/
theorem harmonic_eqOn_zero_of_cauchy_zero_on_segment
    {a b c : ℝ} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {ux₀ : ℝ → ℝ}
    (hab : a < b) (hc : 0 < c) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    (hsub : Ioo a b ×ˢ Ioo 0 c ⊆ D) (hu : ContDiffOn ℝ 2 u D)
    (hlap : ∀ p ∈ D, deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 +
      deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2 = 0)
    (hu0 : ∀ x ∈ Ioo a b, Tendsto u (𝓝[Ioo a b ×ˢ Ioo 0 c] (x, 0)) (𝓝 0))
    (hux : ∀ x ∈ Ioo a b, Tendsto (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u (t, p.2)) p.1)
      (𝓝[Ioo a b ×ˢ Ioo 0 c] (x, 0)) (𝓝 (ux₀ x)))
    (huy : ∀ x ∈ Ioo a b, Tendsto (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u (p.1, t)) p.2)
      (𝓝[Ioo a b ×ˢ Ioo 0 c] (x, 0)) (𝓝 0)) :
    EqOn u 0 D := by
  let σ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
  have hσ_cont : Continuous σ := continuous_fst.prodMk continuous_snd.neg
  have hσ_cd : ContDiff ℝ 2 σ := contDiff_fst.prodMk contDiff_snd.neg
  set D' : Set (ℝ × ℝ) := σ ⁻¹' D
  have hD'_conn : IsPreconnected D' := by
    have : D' = σ '' D := by
      ext p; exact ⟨fun hp ↦ ⟨σ p, hp, by simp [σ]⟩, fun ⟨q, hq, h⟩ ↦ h ▸ by simpa [D', σ] using hq⟩
    exact this ▸ hD_conn.image _ hσ_cont.continuousOn
  let u' : ℝ × ℝ → ℝ := u ∘ σ
  have hdy : ∀ p : ℝ × ℝ, deriv (fun y ↦ u' (p.1, y)) p.2 = -deriv (fun y ↦ u (p.1, y)) (-p.2) :=
    fun p ↦ deriv_comp_neg (f := fun y ↦ u (p.1, y)) p.2
  have hlap' : ∀ p ∈ D', deriv (fun x ↦ deriv (fun x' ↦ u' (x', p.2)) x) p.1 +
      deriv (fun y ↦ deriv (fun y' ↦ u' (p.1, y')) y) p.2 = 0 := fun p hp ↦ by
    have hy2 : deriv (fun y ↦ deriv (fun y' ↦ u' (p.1, y')) y) p.2 =
        deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) (-p.2) := by
      rw [show (fun y ↦ deriv (fun y' ↦ u' (p.1, y')) y) =
        -(fun y ↦ deriv (fun y' ↦ u (p.1, y')) (-y)) from funext fun y ↦ hdy (p.1, y),
        deriv.neg, deriv_comp_neg (f := deriv fun y' ↦ u (p.1, y')), neg_neg]
    rw [hy2]
    exact hlap (σ p) hp
  have hmap : ∀ x ∈ Ioo a b, Tendsto σ
      (𝓝[{p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ -c < p.2 ∧ p.2 < 0}] (x, 0))
      (𝓝[Ioo a b ×ˢ Ioo 0 c] (x, 0)) := fun x _ ↦
    tendsto_nhdsWithin_iff.mpr ⟨(by simpa [σ] using (hσ_cont.continuousAt
      (x := (x, (0 : ℝ)))).tendsto.mono_left nhdsWithin_le_nhds),
      eventually_nhdsWithin_of_forall fun _ hp ↦ ⟨hp.1, neg_pos.mpr hp.2.2, neg_lt.mp hp.2.1⟩⟩
  have hu'0 := harmonic_eqOn_zero_of_cauchy_zero_on_graph (γ := fun _ ↦ 0) (ux₀ := ux₀)
    (uy₀ := fun _ ↦ 0) hab contDiffOn_const (fun _ _ ↦ neg_lt_zero.mpr hc)
    (hD_open.preimage hσ_cont) hD'_conn
    (fun _ hp ↦ hsub ⟨hp.1, neg_pos.mpr hp.2.2, neg_lt.mp hp.2.1⟩)
    (hu.comp hσ_cd.contDiffOn fun _ hp ↦ hp) hlap'
    (fun x hx ↦ (hu0 x hx).comp (hmap x hx)) (fun x hx ↦ (hux x hx).comp (hmap x hx))
    (fun x hx ↦ by
      rw [show (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u' (p.1, t)) p.2) =
        fun p : ℝ × ℝ ↦ -deriv (fun t ↦ u (p.1, t)) (-p.2) from funext hdy]
      simpa [Function.comp_def, σ] using ((huy x hx).comp (hmap x hx)).neg)
    (fun _ _ ↦ by simp)
  exact fun p hp ↦ by simpa [u', σ] using hu'0 (show σ p ∈ D' by simpa [D', σ] using hp)

end PlanarHarmonicCauchy

section SubgraphLensUniqueness

private def subgraph (L : ℝ) (ℓ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ p.1}

private lemma isOpen_inter_lt_of_continuousOn {α : Type*} [TopologicalSpace α] {U : Set α}
    {f g : α → ℝ} (hU : IsOpen U) (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    IsOpen {x ∈ U | f x < g x} := by
  rw [isOpen_iff_mem_nhds]; intro x hx
  exact Filter.mem_of_superset (Filter.inter_mem (hU.mem_nhds hx.1)
    (((hg.continuousAt (hU.mem_nhds hx.1)).sub (hf.continuousAt (hU.mem_nhds hx.1)))
      |>.preimage_mem_nhds (Ioi_mem_nhds (sub_pos.mpr hx.2)))) fun _ hy ↦ ⟨hy.1, sub_pos.mp hy.2⟩

private lemma isOpen_subgraph {L : ℝ} {ℓ : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Icc 0 L)) :
    IsOpen (subgraph L ℓ) := by
  rw [show subgraph L ℓ = {p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2} | p.2 < ℓ p.1} by
    ext p; simp [subgraph, and_assoc] ]
  exact isOpen_inter_lt_of_continuousOn
    ((isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt continuous_const continuous_snd))
    continuousOn_snd ((hℓ.mono Ioo_subset_Icc_self).comp continuousOn_fst fun _ hp ↦ hp.1)

private lemma isPreconnected_subgraph {L : ℝ} {ℓ : ℝ → ℝ}
    (hℓ : ContinuousOn ℓ (Icc 0 L)) (hpos : ∀ x ∈ Icc 0 L, 0 < ℓ x) :
    IsPreconnected (subgraph L ℓ) := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, q.2 * ℓ q.1)
  have himg : φ '' (Ioo 0 L ×ˢ Ioo 0 1) = subgraph L ℓ := by
    ext p; constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have hℓx := hpos x (Ioo_subset_Icc_self hx)
      exact ⟨hx, mul_pos ht.1 hℓx, by simpa using mul_lt_mul_of_pos_right ht.2 hℓx⟩
    · intro hp; have hℓp := hpos p.1 (Ioo_subset_Icc_self hp.1)
      exact ⟨(p.1, p.2 / ℓ p.1), ⟨hp.1, div_pos hp.2.1 hℓp, (div_lt_one hℓp).mpr hp.2.2⟩,
        by simp [φ, div_mul_cancel₀ _ hℓp.ne']⟩
  exact himg ▸ (isPreconnected_Ioo.prod isPreconnected_Ioo).image φ (continuousOn_fst.prodMk
    (continuousOn_snd.mul ((hℓ.mono Ioo_subset_Icc_self).comp continuousOn_fst fun _ hq ↦ hq.1)))

private lemma mem_closure_subgraph {L : ℝ} {ℓ : ℝ → ℝ} (hL : 0 < L)
    (hℓ : ContinuousOn ℓ (Icc 0 L)) (hpos : ∀ x ∈ Icc 0 L, 0 < ℓ x)
    {p : ℝ × ℝ} (hx : p.1 ∈ Icc 0 L) (hy0 : 0 ≤ p.2) (hy1 : p.2 ≤ ℓ p.1) :
    p ∈ closure (subgraph L ℓ) := by
  rw [Metric.mem_closure_iff]; intro r hr
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousWithinAt_iff.mp (hℓ p.1 hx) (r / 4) (by positivity)
  obtain ⟨x', hx'_Ioo, hx'_dist⟩ := Metric.mem_closure_iff.mp
    (show p.1 ∈ closure (Ioo 0 L) by rwa [closure_Ioo hL.ne])
    (min ρ (r / 2)) (lt_min hρ_pos (half_pos hr))
  have hx'_Icc : x' ∈ Icc 0 L := Ioo_subset_Icc_self hx'_Ioo
  have hℓ_c : |ℓ x' - ℓ p.1| < r / 4 := by
    simpa [Real.dist_eq] using hρ hx'_Icc
      (lt_of_lt_of_le (dist_comm p.1 x' ▸ hx'_dist) (min_le_left _ _))
  set η : ℝ := min (ℓ x' / 3) (r / 4)
  have hη_pos : 0 < η := lt_min (div_pos (hpos x' hx'_Icc) (by norm_num)) (by positivity)
  set y' : ℝ := max η (min p.2 (ℓ x' - η))
  refine ⟨(x', y'), ⟨hx'_Ioo, lt_of_lt_of_le hη_pos (le_max_left _ _),
    max_lt (by linarith [min_le_left (ℓ x' / 3) (r / 4)])
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨lt_of_lt_of_le hx'_dist ((min_le_right _ _).trans (half_le_self hr.le)), ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hη_r : η ≤ r / 4 := min_le_right _ _
  have hlo : p.2 - r < y' := lt_of_lt_of_le
    (lt_min (by linarith) (by linarith [(abs_lt.mp hℓ_c).1])) (le_max_right _ _)
  have hhi : y' < p.2 + r := max_lt (by linarith)
    (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  exact ⟨by linarith, by linarith⟩

private lemma eq_zero_of_subgraph_localMax {L : ℝ} {ℓ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hℓ : ContinuousOn ℓ (Icc 0 L)) (hpos : ∀ x ∈ Icc 0 L, 0 < ℓ x)
    (hu_cont : ContinuousOn u (closure (subgraph L ℓ))) (hu_cd : ContDiffOn ℝ 2 u (subgraph L ℓ))
    (hlap : ∀ p ∈ subgraph L ℓ, deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 +
      deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2 = 0)
    (htop : ∀ x ∈ Icc 0 L, u (x, ℓ x) = 0)
    {z₀ : ℂ} (hz₀ : (z₀.re, z₀.im) ∈ subgraph L ℓ)
    (hmax : IsLocalMax (u ∘ Complex.equivRealProdCLM) z₀) :
    (u ∘ Complex.equivRealProdCLM) z₀ = 0 := by
  set Ω : Set ℂ := {z : ℂ | (z.re, z.im) ∈ subgraph L ℓ}
  set v : ℂ → ℝ := u ∘ Complex.equivRealProdCLM
  have hharm := harmonicOnNhd_comp_equivRealProdCLM (isOpen_subgraph hℓ) hu_cd hlap
  have hev : (fun z ↦ v z - v z₀) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [TauCeti.eventually_eq_of_laplacian_nonneg_of_isLocalMax (hharm z₀ hz₀).1
      ((hharm z₀ hz₀).2.mono fun _ h ↦ le_of_eq h.symm) hmax] with z hz
    exact sub_eq_zero.mpr hz
  have hΩ_conn : IsPreconnected Ω := by
    have : Ω = Complex.equivRealProdCLM.symm '' subgraph L ℓ := by
      ext z; exact ⟨fun hz ↦ ⟨(z.re, z.im), hz, by simp [Complex.equivRealProdCLM_symm_apply]⟩,
        fun ⟨⟨x, y⟩, h, h'⟩ ↦ h' ▸ by simpa [Ω, Complex.equivRealProdCLM_symm_apply] using h⟩
    exact this ▸ (isPreconnected_subgraph hℓ hpos).image _
      Complex.equivRealProdCLM.symm.continuous.continuousOn
  have hana : AnalyticOnNhd ℝ (fun z ↦ v z - v z₀) Ω :=
    fun z hz ↦ HarmonicAt.analyticAt (hharm.sub (harmonicOnNhd_const (v z₀)) z hz)
  have hzero := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_conn hz₀ hev
  have hu_const : EqOn u (fun _ ↦ v z₀) (subgraph L ℓ) := fun p hp ↦ by
    have h0 := hzero (show (p.1 : ℂ) + (p.2 : ℂ) * I ∈ Ω by simp [Ω, hp])
    exact sub_eq_zero.mp (by simpa [v] using h0)
  have hx_mid : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  have hcl := hu_const.of_subset_closure hu_cont continuousOn_const subset_closure le_rfl
    (mem_closure_subgraph hL hℓ hpos (p := (L / 2, ℓ (L / 2))) hx_mid (hpos _ hx_mid).le le_rfl)
  simpa [htop (L / 2) hx_mid] using hcl.symm

private lemma hopf_inward_ray_neg {v : ℂ → ℝ} {c e : ℂ} {R d : ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1) (hv_cont : ContinuousOn v (closedBall c R))
    (hharm : HarmonicOnNhd v (ball c R))
    (hlt : ∀ z ∈ ball c R, v z < v (c + (R : ℂ) * e))
    (hle : ∀ z ∈ sphere c R, v z ≤ v (c + (R : ℂ) * e))
    (hray : HasDerivWithinAt (fun t : ℝ ↦ v (c + (R : ℂ) * e - (t : ℂ) * e)) d (Ici 0) 0) :
    d < 0 := by
  set z₀ : ℂ := c + (R : ℂ) * e
  have hS₁_ball : sphere c (R / 2) ⊆ ball c R := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm, mem_sphere_iff_norm.mp hz]; linarith
  obtain ⟨w₁, hw₁_mem, hw₁_max⟩ := (isCompact_sphere c (R / 2)).exists_isMaxOn
    ⟨c + ((R / 2 : ℝ) : ℂ) * e, by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hR), he, mul_one]⟩
    (hv_cont.mono (hS₁_ball.trans ball_subset_closedBall))
  have hw₁_lt : v w₁ < v z₀ := hlt w₁ (hS₁_ball hw₁_mem)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set ε : ℝ := (v z₀ - v w₁) / Real.log 2
  have hε : 0 < ε := div_pos (sub_pos.mpr hw₁_lt) hlog2
  set A : Set ℂ := closedBall c R \ ball c (R / 2)
  let ψ : ℂ → ℝ := fun z ↦ Real.log R - Real.log ‖z - c‖
  have hzc_ne : ∀ z ∈ A, z - c ≠ 0 := fun z hz h0 ↦
    hz.2 (by rw [mem_ball, dist_eq_norm, h0, norm_zero]; exact half_pos hR)
  have hψ_cd : ∀ z ∈ A, ContDiffAt ℝ 2 ψ z := fun z hz ↦
    contDiffAt_const.sub (((contDiffAt_norm ℝ (hzc_ne z hz)).comp z
      (contDiffAt_id.sub contDiffAt_const)).log (norm_ne_zero_iff.mpr (hzc_ne z hz)))
  have hA_int_ball : interior A ⊆ ball c R :=
    (interior_mono Set.sdiff_subset).trans (by rw [interior_closedBall c hR.ne'])
  have hA_le : ∀ z ∈ A, v z + ε * ψ z ≤ v z₀ :=
    TauCeti.le_of_laplacian_nonneg_le_frontier ((isCompact_closedBall c R).diff isOpen_ball)
      ((hv_cont.mono Set.sdiff_subset).add
        (continuousOn_const.mul fun z hz ↦ (hψ_cd z hz).continuousAt.continuousWithinAt))
      (fun z hz ↦ (hharm z (hA_int_ball hz)).1.add ((hψ_cd z (interior_subset hz)).const_smul ε))
      (fun z hz ↦ by
        have hzA := interior_subset hz; have hcd_v := (hharm z (hA_int_ball hz)).1
        have hlap_ψ : Δ ψ z = 0 := by
          have heq : ψ = (fun _ : ℂ ↦ Real.log R) - fun w : ℂ ↦ Real.log ‖w + (-c)‖ := by
            ext w; simp [ψ, sub_eq_add_neg]
          have hzc_add : z + -c ≠ 0 := by rw [← sub_eq_add_neg]; exact hzc_ne z hzA
          have hcd_l : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log ‖w + (-c)‖) z :=
            ((contDiffAt_norm ℝ hzc_add).comp z (contDiffAt_id.add contDiffAt_const)).log
              (norm_ne_zero_iff.mpr hzc_add)
          rw [heq, contDiffAt_const.laplacian_sub hcd_l, laplacian_const, Pi.zero_apply, zero_sub,
            congrFun (TauCeti.laplacian_comp_add_right (fun w : ℂ ↦ Real.log ‖w‖) (-c)) z,
            ← sub_eq_add_neg, TauCeti.laplacian_log_norm_of_ne (hzc_ne z hzA),
            Complex.finrank_real_complex]
          norm_num
        have hψ_smul : ContDiffAt ℝ 2 (ε • ψ) z := (hψ_cd z hzA).const_smul ε
        have hadd := hcd_v.laplacian_add hψ_smul
        have hsmul := laplacian_smul ε (hψ_cd z hzA)
        change 0 ≤ Δ (v + ε • ψ) z
        rw [hadd, (hharm z (hA_int_ball hz)).2.eq_of_nhds, hsmul, hlap_ψ]; simp)
      (fun z hz ↦ by
        rcases TauCeti.frontier_closedBall_sdiff_ball_subset c (R / 2) R hz with hsR | hs2
        · simpa [ψ, mem_sphere_iff_norm.mp hsR] using hle z hsR
        · have hv_le : v z ≤ v w₁ := isMaxOn_iff.mp hw₁_max z hs2
          have hψ2 : ψ z = Real.log 2 := by
            dsimp [ψ]; rw [mem_sphere_iff_norm.mp hs2, ← Real.log_div hR.ne' (half_pos hR).ne']
            congr 1; field_simp [hR.ne']
          rw [hψ2]; dsimp [ε]; rw [div_mul_cancel₀ _ hlog2.ne']; linarith)
  let g : ℝ → ℝ := fun t ↦ v (z₀ - (t : ℂ) * e) + ε * (Real.log R - Real.log (R - t))
  have hg_d : HasDerivWithinAt g (d + ε * R⁻¹) (Ici 0) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ ε * (Real.log R - Real.log (R - t))) (ε * R⁻¹) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (R - t)) (-R⁻¹) 0 := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_id (0 : ℝ)).const_sub R).log (by simpa using hR.ne')
      simpa using ((hasDerivAt_const (0 : ℝ) (Real.log R)).sub h1).const_mul ε
    exact hray.add hl.hasDerivWithinAt
  have hg_max : IsLocalMaxOn g (Ici 0) 0 := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hR)), self_mem_nhdsWithin] with
      t ht_lt ht_nonneg
    rcases eq_or_lt_of_le (mem_Ici.mp ht_nonneg) with rfl | ht_pos
    · exact le_rfl
    · have ht_half : t < R / 2 := mem_Iio.mp ht_lt
      have hzt_norm : ‖z₀ - (t : ℂ) * e - c‖ = R - t := by
        rw [show z₀ - (t : ℂ) * e - c = ((R - t : ℝ) : ℂ) * e by dsimp [z₀]; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), he, mul_one]
      have hzt_A : z₀ - (t : ℂ) * e ∈ A :=
        ⟨mem_closedBall_iff_norm.mpr (by rw [hzt_norm]; linarith),
          fun hb ↦ by have := mem_ball_iff_norm.mp hb; rw [hzt_norm] at this; linarith⟩
      simpa [g, ψ, z₀, hzt_norm] using hA_le (z₀ - (t : ℂ) * e) hzt_A
  linarith [hg_max.hasDerivWithinAt_Ici_nonpos hg_d, mul_pos hε (inv_pos.mpr hR)]

private lemma exists_mem_Ioo_bottom_ne_zero_symm {L : ℝ} {ℓ₁ ℓ₂ : ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 L)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 L))
    (hpos₁ : ∀ x ∈ Icc 0 L, 0 < ℓ₁ x) (hpos₂ : ∀ x ∈ Icc 0 L, 0 < ℓ₂ x)
    (hu₁_cont : ContinuousOn u₁ (closure (subgraph L ℓ₁)))
    (hu₂_cont : ContinuousOn u₂ (closure (subgraph L ℓ₂)))
    (hagree : EqOn u₁ u₂ (subgraph L (fun x ↦ min (ℓ₁ x) (ℓ₂ x))))
    (hne : ∃ x ∈ Ioo 0 L, u₁ (x, 0) ≠ 0) :
    ∃ x ∈ Ioo 0 L, u₂ (x, 0) ≠ 0 := by
  obtain ⟨x₀, hx₀, h0⟩ := hne
  have hcl := hagree.of_subset_closure
    (hu₁_cont.mono (closure_mono fun p (hp : p ∈ subgraph L _) ↦
      ⟨hp.1, hp.2.1, hp.2.2.trans_le (min_le_left _ _)⟩))
    (hu₂_cont.mono (closure_mono fun p (hp : p ∈ subgraph L _) ↦
      ⟨hp.1, hp.2.1, hp.2.2.trans_le (min_le_right _ _)⟩))
    subset_closure le_rfl
    (mem_closure_subgraph hL (hℓ₁.inf hℓ₂) (fun x hx ↦ lt_min (hpos₁ x hx) (hpos₂ x hx))
      (p := (x₀, 0)) (Ioo_subset_Icc_self hx₀) le_rfl
      (lt_min (hpos₁ x₀ (Ioo_subset_Icc_self hx₀)) (hpos₂ x₀ (Ioo_subset_Icc_self hx₀))).le)
  exact ⟨x₀, hx₀, hcl ▸ h0⟩

private lemma le_of_subgraph_harmonic_no_lateral_max
    {L : ℝ} {ℓ₁ ℓ₂ : ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ} (hL : 0 < L)
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 L)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 L))
    (hpos₁ : ∀ x ∈ Icc 0 L, 0 < ℓ₁ x) (hpos₂ : ∀ x ∈ Icc 0 L, 0 < ℓ₂ x)
    (hu₁_cont : ContinuousOn u₁ (closure (subgraph L ℓ₁)))
    (hu₁_cd : ContDiffOn ℝ 2 u₁ (subgraph L ℓ₁))
    (hlap₁ : ∀ p ∈ subgraph L ℓ₁, deriv (fun x ↦ deriv (fun x' ↦ u₁ (x', p.2)) x) p.1 +
      deriv (fun y ↦ deriv (fun y' ↦ u₁ (p.1, y')) y) p.2 = 0)
    (htop₁ : ∀ x ∈ Icc 0 L, u₁ (x, ℓ₁ x) = 0)
    (hu₂_cont : ContinuousOn u₂ (closure (subgraph L ℓ₂)))
    (htop₂ : ∀ x ∈ Icc 0 L, u₂ (x, ℓ₂ x) = 0)
    (hagree : EqOn u₁ u₂ (subgraph L (fun x ↦ min (ℓ₁ x) (ℓ₂ x))))
    (hne : ∃ x ∈ Ioo 0 L, u₁ (x, 0) ≠ 0)
    (hlat_pos : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∀ z₀ : ℂ, z₀ ∈ closure {z : ℂ | z.re ∈ Ioo 0 L ∧ ℓ₂ z.re < z.im ∧ z.im < ℓ₁ z.re} →
        (z₀.re = 0 ∨ z₀.re = L) → ℓ₂ z₀.re < z₀.im → z₀.im < ℓ₁ z₀.re →
        IsMaxOn (fun z : ℂ ↦ s * u₁ (z.re, z.im))
          (closure {z : ℂ | z.re ∈ Ioo 0 L ∧ ℓ₂ z.re < z.im ∧ z.im < ℓ₁ z.re}) z₀ →
        s * u₁ (z₀.re, z₀.im) ≤ 0) :
    ∀ x ∈ Icc 0 L, ℓ₁ x ≤ ℓ₂ x := by
  intro x_bad hx_bad; by_contra hlt_bad; rw [not_le] at hlt_bad
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp ((hℓ₁.sub hℓ₂) x_bad hx_bad)
    ((ℓ₁ x_bad - ℓ₂ x_bad) / 2) (half_pos (sub_pos.mpr hlt_bad))
  obtain ⟨x₀, hx₀_Ioo, hx₀_dist⟩ := Metric.mem_closure_iff.mp
    (show x_bad ∈ closure (Ioo 0 L) by rwa [closure_Ioo hL.ne]) δ hδ_pos
  have hx₀_lt : ℓ₂ x₀ < ℓ₁ x₀ := by
    have hc := hδ (Ioo_subset_Icc_self hx₀_Ioo) (dist_comm x_bad x₀ ▸ hx₀_dist)
    rw [Real.dist_eq] at hc; dsimp at hc; linarith [(abs_lt.mp hc).1]
  set U : Set ℂ := {z : ℂ | z.re ∈ Ioo 0 L ∧ ℓ₂ z.re < z.im ∧ z.im < ℓ₁ z.re}
  set K : Set ℂ := closure U
  have hU_open : IsOpen U := by
    have h2 : IsOpen {z ∈ {z : ℂ | z.re ∈ Ioo 0 L} | ℓ₂ z.re < z.im} :=
      isOpen_inter_lt_of_continuousOn (isOpen_Ioo.preimage continuous_re)
        ((hℓ₂.mono Ioo_subset_Icc_self).comp continuous_re.continuousOn fun _ hz ↦ hz)
        continuous_im.continuousOn
    rw [show U = {z ∈ {z ∈ {z : ℂ | z.re ∈ Ioo 0 L} | ℓ₂ z.re < z.im} | z.im < ℓ₁ z.re} by
      ext z; simp [U, and_assoc] ]
    exact isOpen_inter_lt_of_continuousOn h2 continuous_im.continuousOn
      ((hℓ₁.mono Ioo_subset_Icc_self).comp continuous_re.continuousOn fun _ hz ↦ hz.1)
  have hU_ne : U.Nonempty := ⟨(x₀ : ℂ) + (((ℓ₂ x₀ + ℓ₁ x₀) / 2 : ℝ) : ℂ) * I,
    by simp [U, hx₀_Ioo.1, hx₀_Ioo.2]; constructor <;> linarith⟩
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hℓ₁
  have hK_F : K ⊆ {z : ℂ | z.re ∈ Icc 0 L ∧ ℓ₂ z.re ≤ z.im ∧ z.im ≤ ℓ₁ z.re} := by
    refine closure_minimal (fun z hz ↦ ⟨Ioo_subset_Icc_self hz.1, hz.2.1.le, hz.2.2.le⟩) ?_
    have h1 : IsClosed {z : ℂ | z.re ∈ Icc 0 L} := isClosed_Icc.preimage continuous_re
    rw [show {z : ℂ | z.re ∈ Icc 0 L ∧ ℓ₂ z.re ≤ z.im ∧ z.im ≤ ℓ₁ z.re} =
      ({z : ℂ | z.re ∈ Icc 0 L} ∩ (fun z : ℂ ↦ z.im - ℓ₂ z.re) ⁻¹' Ici 0) ∩
      ({z : ℂ | z.re ∈ Icc 0 L} ∩ (fun z : ℂ ↦ ℓ₁ z.re - z.im) ⁻¹' Ici 0) by
        ext z; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, sub_nonneg]; tauto]
    exact ((continuous_im.continuousOn.sub (hℓ₂.comp continuous_re.continuousOn fun _ hz ↦ hz))
      |>.preimage_isClosed_of_isClosed h1 isClosed_Ici).inter
      (((hℓ₁.comp continuous_re.continuousOn fun _ hz ↦ hz).sub continuous_im.continuousOn)
        |>.preimage_isClosed_of_isClosed h1 isClosed_Ici)
  have hK_comp : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset
    isClosed_closure fun z hz ↦ ⟨(hK_F hz).1, (hpos₂ z.re (hK_F hz).1).le.trans (hK_F hz).2.1,
      (hK_F hz).2.2.trans (hM₁ (mem_image_of_mem _ (hK_F hz).1))⟩
  have hint_K : interior K ⊆ U := fun z hz ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hδr : 0 < r / 2 := half_pos hr_pos
    have hb1 := hK_F (hr_sub (show z - ((r / 2 : ℝ) : ℂ) ∈ ball z r by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hδr]; exact half_lt_self hr_pos))
    have hb2 := hK_F (hr_sub (show z + ((r / 2 : ℝ) : ℂ) ∈ ball z r by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hδr]; exact half_lt_self hr_pos))
    have hb3 := hK_F (hr_sub (show z - ((r / 2 : ℝ) : ℂ) * I ∈ ball z r by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
        norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hδr]; exact half_lt_self hr_pos))
    have hb4 := hK_F (hr_sub (show z + ((r / 2 : ℝ) : ℂ) * I ∈ ball z r by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, norm_I,
        mul_one, Real.norm_eq_abs, abs_of_pos hδr]; exact half_lt_self hr_pos))
    exact ⟨⟨by linarith [show 0 ≤ (z - ((r / 2 : ℝ) : ℂ)).re from hb1.1.1, sub_re z (r / 2 : ℝ),
        ofReal_re (r / 2)],
      by linarith [show (z + ((r / 2 : ℝ) : ℂ)).re ≤ L from hb2.1.2, add_re z (r / 2 : ℝ),
        ofReal_re (r / 2)]⟩,
      by have hre : (z - ((r / 2 : ℝ) : ℂ) * I).re = z.re := by simp
         have him : (z - ((r / 2 : ℝ) : ℂ) * I).im = z.im - r / 2 := by simp
         have h3 := hb3.2.1; rw [hre, him] at h3; linarith,
      by have hre : (z + ((r / 2 : ℝ) : ℂ) * I).re = z.re := by simp
         have him : (z + ((r / 2 : ℝ) : ℂ) * I).im = z.im + r / 2 := by simp
         have h4 := hb4.2.2; rw [hre, him] at h4; linarith⟩
  have hcl_min_eq := hagree.of_subset_closure
    (hu₁_cont.mono (closure_mono fun p (hp : p ∈ subgraph L _) ↦
      ⟨hp.1, hp.2.1, hp.2.2.trans_le (min_le_left _ _)⟩))
    (hu₂_cont.mono (closure_mono fun p (hp : p ∈ subgraph L _) ↦
      ⟨hp.1, hp.2.1, hp.2.2.trans_le (min_le_right _ _)⟩)) subset_closure le_rfl
  have hharm₁ := harmonicOnNhd_comp_equivRealProdCLM (isOpen_subgraph hℓ₁) hu₁_cd hlap₁
  have hsign : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ z ∈ K, s * u₁ (z.re, z.im) ≤ 0 := fun s hs ↦ by
    set vs : ℂ → ℝ := fun z ↦ s * u₁ (z.re, z.im)
    have hvs_harm : ∀ z ∈ interior K, HarmonicAt vs z := fun z hz ↦
      (hharm₁ z ⟨(hint_K hz).1,
        (hpos₂ z.re (Ioo_subset_Icc_self (hint_K hz).1)).trans (hint_K hz).2.1,
        (hint_K hz).2.2⟩).const_smul (c := s)
    obtain ⟨z_star, hz_fr, hz_max⟩ := TauCeti.exists_mem_frontier_isMaxOn_of_laplacian_nonneg
      hK_comp (hU_ne.mono subset_closure)
      (continuousOn_const.mul (hu₁_cont.comp Complex.equivRealProdCLM.continuous.continuousOn
        fun z hz ↦ mem_closure_subgraph hL hℓ₁ hpos₁ (p := (z.re, z.im)) (hK_F hz).1
          ((hpos₂ z.re (hK_F hz).1).le.trans (hK_F hz).2.1) (hK_F hz).2.2))
      (fun z hz ↦ (hvs_harm z hz).1) (fun z hz ↦ le_of_eq (hvs_harm z hz).2.eq_of_nhds.symm)
    intro z hz; refine (isMaxOn_iff.mp hz_max z hz).trans ?_
    have hzK : z_star ∈ K := isClosed_closure.frontier_subset hz_fr
    have hFs := hK_F hzK
    rcases eq_or_lt_of_le hFs.2.2 with htop | hlt_top
    · simp [htop, htop₁ z_star.re hFs.1]
    rcases eq_or_lt_of_le hFs.2.1 with hbot | hgt_bot
    · have hm : min (ℓ₁ z_star.re) (ℓ₂ z_star.re) = ℓ₂ z_star.re :=
        min_eq_right (hFs.2.1.trans hFs.2.2)
      have hu12 : u₁ (z_star.re, ℓ₂ z_star.re) = 0 := (hcl_min_eq (mem_closure_subgraph hL
        (hℓ₁.inf hℓ₂) (fun x hx ↦ lt_min (hpos₁ x hx) (hpos₂ x hx))
        (p := (z_star.re, ℓ₂ z_star.re)) hFs.1
        (hpos₂ z_star.re hFs.1).le (by rw [hm]))).trans (htop₂ z_star.re hFs.1)
      simp [← hbot, hu12]
    have hre_bdry : z_star.re = 0 ∨ z_star.re = L := by
      rcases eq_or_lt_of_le hFs.1.1 with h0 | hgt0; · exact Or.inl h0.symm
      rcases eq_or_lt_of_le hFs.1.2 with hL' | hltL; · exact Or.inr hL'
      exact False.elim (hz_fr.2 (interior_maximal subset_closure hU_open ⟨⟨hgt0, hltL⟩,
        hgt_bot, hlt_top⟩))
    exact hlat_pos s hs z_star hzK hre_bdry hgt_bot hlt_top hz_max
  obtain ⟨z_u, hz_u⟩ := hU_ne
  have hz_u_D : (z_u.re, z_u.im) ∈ subgraph L ℓ₁ :=
    ⟨hz_u.1, (hpos₂ z_u.re (Ioo_subset_Icc_self hz_u.1)).trans hz_u.2.1, hz_u.2.2⟩
  have hev0 : (u₁ ∘ Complex.equivRealProdCLM) =ᶠ[𝓝 z_u] 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hz_u, fun z hz ↦ by
      change u₁ (z.re, z.im) = 0
      linarith [hsign 1 (Or.inl rfl) z (subset_closure hz),
        hsign (-1) (Or.inr rfl) z (subset_closure hz)]⟩
  have hΩ₁_conn : IsPreconnected {z : ℂ | (z.re, z.im) ∈ subgraph L ℓ₁} := by
    have : {z : ℂ | (z.re, z.im) ∈ subgraph L ℓ₁} =
        Complex.equivRealProdCLM.symm '' subgraph L ℓ₁ := by
      ext z; exact ⟨fun hz ↦ ⟨(z.re, z.im), hz, by simp [Complex.equivRealProdCLM_symm_apply]⟩,
        fun ⟨⟨x, y⟩, h, h'⟩ ↦ h' ▸ by simpa [Complex.equivRealProdCLM_symm_apply] using h⟩
    exact this ▸ (isPreconnected_subgraph hℓ₁ hpos₁).image _
      Complex.equivRealProdCLM.symm.continuous.continuousOn
  have hana₁ : AnalyticOnNhd ℝ (u₁ ∘ Complex.equivRealProdCLM)
      {z : ℂ | (z.re, z.im) ∈ subgraph L ℓ₁} :=
    fun z hz ↦ HarmonicAt.analyticAt (hharm₁ z hz)
  have hall0 := hana₁.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ₁_conn hz_u_D hev0
  have hu₁_sub0 : EqOn u₁ 0 (subgraph L ℓ₁) := fun p hp ↦
    by simpa using hall0 (show (p.1 : ℂ) + (p.2 : ℂ) * I ∈ _ by simp [hp])
  have hu₁_cl0 : EqOn u₁ 0 (closure (subgraph L ℓ₁)) :=
    hu₁_sub0.of_subset_closure hu₁_cont continuousOn_const subset_closure le_rfl
  obtain ⟨x_ne, hx_ne, h_ne⟩ := hne
  exact h_ne (hu₁_cl0 (mem_closure_subgraph hL hℓ₁ hpos₁ (p := (x_ne, 0))
    (Ioo_subset_Icc_self hx_ne) le_rfl (hpos₁ x_ne (Ioo_subset_Icc_self hx_ne)).le))

/-- **Subgraph lens uniqueness under homogeneous lateral Dirichlet boundary conditions.** Let
`0 < L` and let `ℓ₁, ℓ₂ : ℝ → ℝ` be continuous and strictly positive on `Icc 0 L`. If `u₁, u₂`
are continuous on the closures of the open subgraphs `D(ℓ₁), D(ℓ₂)`, `C²` harmonic on their
interiors, vanish on the upper graphs `y = ℓ_i(x)` and lateral walls `x = 0, L`, agree on
`D(min(ℓ₁, ℓ₂))`, and satisfy `u₁(x, 0) ≠ 0` for some `x ∈ Ioo 0 L`, then `ℓ₁ = ℓ₂` on
`Icc 0 L`. -/
theorem eq_of_subgraph_harmonic_dirichlet
    {L : ℝ} {ℓ₁ ℓ₂ : ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ} (hL : 0 < L)
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 L)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 L))
    (hpos₁ : ∀ x ∈ Icc 0 L, 0 < ℓ₁ x) (hpos₂ : ∀ x ∈ Icc 0 L, 0 < ℓ₂ x)
    (hu₁_cont : ContinuousOn u₁ (closure {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ₁ p.1}))
    (hu₁_cd : ContDiffOn ℝ 2 u₁ {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ₁ p.1})
    (hlap₁ : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ₁ p.1},
      deriv (fun x ↦ deriv (fun x' ↦ u₁ (x', p.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ u₁ (p.1, y')) y) p.2 = 0)
    (htop₁ : ∀ x ∈ Icc 0 L, u₁ (x, ℓ₁ x) = 0)
    (hleft₁ : ∀ y ∈ Icc 0 (ℓ₁ 0), u₁ (0, y) = 0) (hright₁ : ∀ y ∈ Icc 0 (ℓ₁ L), u₁ (L, y) = 0)
    (hu₂_cont : ContinuousOn u₂ (closure {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ₂ p.1}))
    (hu₂_cd : ContDiffOn ℝ 2 u₂ {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ₂ p.1})
    (hlap₂ : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ₂ p.1},
      deriv (fun x ↦ deriv (fun x' ↦ u₂ (x', p.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ u₂ (p.1, y')) y) p.2 = 0)
    (htop₂ : ∀ x ∈ Icc 0 L, u₂ (x, ℓ₂ x) = 0)
    (hleft₂ : ∀ y ∈ Icc 0 (ℓ₂ 0), u₂ (0, y) = 0) (hright₂ : ∀ y ∈ Icc 0 (ℓ₂ L), u₂ (L, y) = 0)
    (hagree : EqOn u₁ u₂ {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < min (ℓ₁ p.1) (ℓ₂ p.1)})
    (hne : ∃ x ∈ Ioo 0 L, u₁ (x, 0) ≠ 0) :
    ∀ x ∈ Icc 0 L, ℓ₁ x = ℓ₂ x := by
  have hne₂ := exists_mem_Ioo_bottom_ne_zero_symm hL hℓ₁ hℓ₂ hpos₁ hpos₂ hu₁_cont hu₂_cont
    hagree hne
  have h12 := le_of_subgraph_harmonic_no_lateral_max hL hℓ₁ hℓ₂ hpos₁ hpos₂
    hu₁_cont hu₁_cd hlap₁ htop₁ hu₂_cont htop₂ hagree hne fun s _ z₀ _ hre hlo hhi _ ↦ by
      rcases hre with h0 | hL'
      · simp [h0, hleft₁ z₀.im ⟨(hpos₂ 0 ⟨le_rfl, hL.le⟩).le.trans (h0 ▸ hlo.le), h0 ▸ hhi.le⟩]
      · simp [hL', hright₁ z₀.im ⟨(hpos₂ L ⟨hL.le, le_rfl⟩).le.trans (hL' ▸ hlo.le), hL' ▸ hhi.le⟩]
  have h21 := le_of_subgraph_harmonic_no_lateral_max hL hℓ₂ hℓ₁ hpos₂ hpos₁
    hu₂_cont hu₂_cd hlap₂ htop₂ hu₁_cont htop₁
    (fun p hp ↦ (hagree ⟨hp.1, hp.2.1, by simpa [min_comm] using hp.2.2⟩).symm) hne₂
    fun s _ z₀ _ hre hlo hhi _ ↦ by
      rcases hre with h0 | hL'
      · simp [h0, hleft₂ z₀.im ⟨(hpos₁ 0 ⟨le_rfl, hL.le⟩).le.trans (h0 ▸ hlo.le), h0 ▸ hhi.le⟩]
      · simp [hL', hright₂ z₀.im ⟨(hpos₁ L ⟨hL.le, le_rfl⟩).le.trans (hL' ▸ hlo.le), hL' ▸ hhi.le⟩]
  exact fun x hx ↦ le_antisymm (h12 x hx) (h21 x hx)

private lemma robin_lateral_nonpos
    {L γ₀ γ_L : ℝ} {ℓ₁ ℓ₂ : ℝ → ℝ} {u₁ : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hγ₀ : 0 ≤ γ₀) (hγ_L : 0 ≤ γ_L)
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 L)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 L))
    (hpos₁ : ∀ x ∈ Icc 0 L, 0 < ℓ₁ x) (hpos₂ : ∀ x ∈ Icc 0 L, 0 < ℓ₂ x)
    (hu₁_cont : ContinuousOn u₁ (closure (subgraph L ℓ₁)))
    (hu₁_cd : ContDiffOn ℝ 2 u₁ (subgraph L ℓ₁))
    (hlap₁ : ∀ p ∈ subgraph L ℓ₁, deriv (fun x ↦ deriv (fun x' ↦ u₁ (x', p.2)) x) p.1 +
      deriv (fun y ↦ deriv (fun y' ↦ u₁ (p.1, y')) y) p.2 = 0)
    (htop₁ : ∀ x ∈ Icc 0 L, u₁ (x, ℓ₁ x) = 0)
    (hleft₁ : ∀ y ∈ Ioo 0 (ℓ₁ 0), HasDerivWithinAt (fun x ↦ u₁ (x, y)) (γ₀ * u₁ (0, y)) (Ici 0) 0)
    (hright₁ : ∀ y ∈ Ioo 0 (ℓ₁ L),
      HasDerivWithinAt (fun x ↦ u₁ (x, y)) (-γ_L * u₁ (L, y)) (Iic L) L)
    {z₀ : ℂ} (hre : z₀.re = 0 ∨ z₀.re = L) (hlo : ℓ₂ z₀.re < z₀.im) (hhi : z₀.im < ℓ₁ z₀.re)
    {s : ℝ} (hmax : IsMaxOn (fun z : ℂ ↦ s * u₁ (z.re, z.im))
      (closure {z : ℂ | z.re ∈ Ioo 0 L ∧ ℓ₂ z.re < z.im ∧ z.im < ℓ₁ z.re}) z₀) :
    s * u₁ (z₀.re, z₀.im) ≤ 0 := by
  by_contra hgt0; rw [not_le] at hgt0
  set U : Set ℂ := {z : ℂ | z.re ∈ Ioo 0 L ∧ ℓ₂ z.re < z.im ∧ z.im < ℓ₁ z.re}
  set vs : ℂ → ℝ := fun z ↦ s * u₁ (z.re, z.im)
  have hre_Icc : z₀.re ∈ Icc 0 L := by rcases hre with h0 | hL' <;> simp [*, hL.le]
  set gap : ℝ := min (z₀.im - ℓ₂ z₀.re) (ℓ₁ z₀.re - z₀.im) / 2
  have hgap : 0 < gap := half_pos (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp (hℓ₁ z₀.re hre_Icc) gap hgap
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp (hℓ₂ z₀.re hre_Icc) gap hgap
  set R : ℝ := min (min (δ₁ / 3) (δ₂ / 3)) (min (L / 3) (gap / 2))
  have hR : 0 < R := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hRL : R ≤ L / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hRg : R ≤ gap / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hRδ₁ : R ≤ δ₁ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hRδ₂ : R ≤ δ₂ / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hg1 : 2 * gap ≤ z₀.im - ℓ₂ z₀.re := by
    dsimp [gap]; linarith [min_le_left (z₀.im - ℓ₂ z₀.re) (ℓ₁ z₀.re - z₀.im)]
  have hg2 : 2 * gap ≤ ℓ₁ z₀.re - z₀.im := by
    dsimp [gap]; linarith [min_le_right (z₀.im - ℓ₂ z₀.re) (ℓ₁ z₀.re - z₀.im)]
  have hgeom : ∃ (c e : ℂ) (γw : ℝ), ‖e‖ = 1 ∧ 0 ≤ γw ∧ c + (R : ℂ) * e = z₀ ∧ ball c R ⊆ U ∧
      HasDerivWithinAt (fun t : ℝ ↦ vs (c + (R : ℂ) * e - (t : ℂ) * e)) (γw * vs z₀) (Ici 0) 0 := by
    rcases hre with h0 | hL'
    · refine ⟨(R : ℂ) + (z₀.im : ℂ) * I, -1, γ₀, by simp, hγ₀,
        by apply Complex.ext <;> simp [h0], fun w hw ↦ ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm] at hw
        have hre_a : |w.re - R| < R := lt_of_le_of_lt
          (by simpa using abs_re_le_norm (w - ((R : ℂ) + (z₀.im : ℂ) * I))) hw
        have him_a : |w.im - z₀.im| < R := lt_of_le_of_lt
          (by simpa using abs_im_le_norm (w - ((R : ℂ) + (z₀.im : ℂ) * I))) hw
        have hw_pos : 0 < w.re := by linarith [(abs_lt.mp hre_a).1]
        have hw_lt : w.re < L := by linarith [(abs_lt.mp hre_a).2]
        have hc1 := hδ₁ ⟨hw_pos.le, hw_lt.le⟩ (by
          rw [Real.dist_eq, h0, sub_zero, abs_of_pos hw_pos]; linarith [(abs_lt.mp hre_a).2])
        have hc2 := hδ₂ ⟨hw_pos.le, hw_lt.le⟩ (by
          rw [Real.dist_eq, h0, sub_zero, abs_of_pos hw_pos]; linarith [(abs_lt.mp hre_a).2])
        rw [Real.dist_eq] at hc1 hc2
        exact ⟨⟨hw_pos, hw_lt⟩, by linarith [(abs_lt.mp hc2).2, (abs_lt.mp him_a).1],
          by linarith [(abs_lt.mp hc1).1, (abs_lt.mp him_a).2]⟩
      · have hy : z₀.im ∈ Ioo 0 (ℓ₁ 0) :=
          ⟨lt_of_lt_of_le (hpos₂ 0 ⟨le_rfl, hL.le⟩) (h0 ▸ hlo.le), h0 ▸ hhi⟩
        have hfun : (fun t : ℝ ↦ vs (((R : ℂ) + (z₀.im : ℂ) * I) + (R : ℂ) * (-1) -
            (t : ℂ) * (-1))) = fun t : ℝ ↦ s * u₁ (t, z₀.im) := by
          ext t; simp [vs]
        have hd : γ₀ * vs z₀ = s * (γ₀ * u₁ (0, z₀.im)) := by simp [vs, h0]; ring
        rw [hfun, hd]
        exact (hleft₁ z₀.im hy).const_mul s
    · refine ⟨((L - R : ℝ) : ℂ) + (z₀.im : ℂ) * I, 1, γ_L, by simp, hγ_L,
        by apply Complex.ext <;> simp [hL'], fun w hw ↦ ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm] at hw
        have hre_a : |w.re - (L - R)| < R := lt_of_le_of_lt
          (by simpa using abs_re_le_norm (w - (((L - R : ℝ) : ℂ) + (z₀.im : ℂ) * I))) hw
        have him_a : |w.im - z₀.im| < R := lt_of_le_of_lt
          (by simpa using abs_im_le_norm (w - (((L - R : ℝ) : ℂ) + (z₀.im : ℂ) * I))) hw
        have hw_lt : w.re < L := by linarith [(abs_lt.mp hre_a).2]
        have hw_pos : 0 < w.re := by linarith [(abs_lt.mp hre_a).1]
        have hc1 := hδ₁ ⟨hw_pos.le, hw_lt.le⟩ (by
          rw [Real.dist_eq, hL', abs_sub_comm, abs_of_pos (sub_pos.mpr hw_lt)]
          linarith [(abs_lt.mp hre_a).1])
        have hc2 := hδ₂ ⟨hw_pos.le, hw_lt.le⟩ (by
          rw [Real.dist_eq, hL', abs_sub_comm, abs_of_pos (sub_pos.mpr hw_lt)]
          linarith [(abs_lt.mp hre_a).1])
        rw [Real.dist_eq] at hc1 hc2
        exact ⟨⟨hw_pos, hw_lt⟩, by linarith [(abs_lt.mp hc2).2, (abs_lt.mp him_a).1],
          by linarith [(abs_lt.mp hc1).1, (abs_lt.mp him_a).2]⟩
      · have hy : z₀.im ∈ Ioo 0 (ℓ₁ L) :=
          ⟨lt_of_lt_of_le (hpos₂ L ⟨hL.le, le_rfl⟩) (hL' ▸ hlo.le), hL' ▸ hhi⟩
        have hcomp := ((hright₁ z₀.im hy).const_mul s).comp_of_eq (0 : ℝ)
          ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).const_sub L)
          (fun t (ht : t ∈ Ici 0) ↦
            show L - t ∈ Iic L by change L - t ≤ L; linarith [mem_Ici.mp ht])
          (sub_zero L).symm
        have hfun : (fun t : ℝ ↦ vs ((((L - R : ℝ) : ℂ) + (z₀.im : ℂ) * I) + (R : ℂ) * 1 -
            (t : ℂ) * 1)) = (fun y : ℝ ↦ s * u₁ (y, z₀.im)) ∘ fun x : ℝ ↦ L - id x := by
          ext t; simp [vs]
        have hd : γ_L * vs z₀ = s * (-γ_L * u₁ (L, z₀.im)) * -1 := by simp [vs, hL']; ring
        rw [hfun, hd]
        exact hcomp
  obtain ⟨c, e, γw, he, hγw, hz₀_eq, hball_U, hray⟩ := hgeom
  have hcb_K : closedBall c R ⊆ closure U := by
    rw [← closure_ball c hR.ne']; exact closure_mono hball_U
  have hcb_cl₁ : ∀ w ∈ closedBall c R, (w.re, w.im) ∈ closure (subgraph L ℓ₁) := fun w hw ↦
    closure_minimal (s := U) (t := {z : ℂ | (z.re, z.im) ∈ closure (subgraph L ℓ₁)})
      (fun z hz ↦ subset_closure (s := subgraph L ℓ₁)
        ⟨hz.1, (hpos₂ z.re (Ioo_subset_Icc_self hz.1)).trans hz.2.1, hz.2.2⟩)
      (isClosed_closure.preimage Complex.equivRealProdCLM.continuous) (hcb_K hw)
  by_cases hex_eq : ∃ w₀ ∈ ball c R, vs w₀ = vs z₀
  · obtain ⟨w₀, hw₀_ball, hw₀_eq⟩ := hex_eq
    have hw₀_U := hball_U hw₀_ball
    have h0_eq := eq_zero_of_subgraph_localMax hL hℓ₁ hpos₁ (continuousOn_const.mul hu₁_cont)
      (contDiffOn_const.mul hu₁_cd) (fun p hp ↦ by
        simp only [Pi.mul_apply, deriv_const_mul_field]; linear_combination s * hlap₁ p hp)
      (fun x hx ↦ by simp [htop₁ x hx])
      ⟨hw₀_U.1, (hpos₂ w₀.re (Ioo_subset_Icc_self hw₀_U.1)).trans hw₀_U.2.1, hw₀_U.2.2⟩
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw₀_ball) fun w hw ↦ by
        change vs w ≤ vs w₀; rw [hw₀_eq]
        exact isMaxOn_iff.mp hmax w (hcb_K (ball_subset_closedBall hw)))
    change vs w₀ = 0 at h0_eq; linarith
  · push Not at hex_eq
    have hd_neg := hopf_inward_ray_neg hR he
      (continuousOn_const.mul
        (hu₁_cont.comp Complex.equivRealProdCLM.continuous.continuousOn hcb_cl₁))
      (((harmonicOnNhd_comp_equivRealProdCLM (isOpen_subgraph hℓ₁) hu₁_cd hlap₁).const_smul
        (c := s)).mono fun w hw ↦ ⟨(hball_U hw).1,
          (hpos₂ w.re (Ioo_subset_Icc_self (hball_U hw).1)).trans (hball_U hw).2.1,
          (hball_U hw).2.2⟩)
      (fun w hw ↦ hz₀_eq ▸ lt_of_le_of_ne
        (isMaxOn_iff.mp hmax w (hcb_K (ball_subset_closedBall hw))) (hex_eq w hw))
      (fun w hw ↦ hz₀_eq ▸ isMaxOn_iff.mp hmax w (hcb_K (sphere_subset_closedBall hw))) hray
    linarith [mul_nonneg hγw hgt0.le]

/-- **Subgraph lens uniqueness under homogeneous lateral Robin or Neumann boundary conditions.**
Let `0 < L`, `0 ≤ γ₀`, `0 ≤ γ_L`, and let `ℓ₁, ℓ₂ : ℝ → ℝ` be continuous and strictly positive on
`Icc 0 L`. If `u₁, u₂` are continuous on the closures of `D(ℓ₁), D(ℓ₂)`, `C²` harmonic on their
interiors, vanish on `y = ℓ_i(x)`, satisfy `∂_x u_i(0, y) = γ₀ u_i(0, y)` (from `x ≥ 0`) and
`-∂_x u_i(L, y) = γ_L u_i(L, y)` (from `x ≤ L`), agree on `D(min(ℓ₁, ℓ₂))`, and satisfy
`u₁(x, 0) ≠ 0` for some `x ∈ Ioo 0 L`, then `ℓ₁ = ℓ₂` on `Icc 0 L`. -/
theorem eq_of_subgraph_harmonic_robin
    {L γ₀ γ_L : ℝ} {ℓ₁ ℓ₂ : ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hγ₀ : 0 ≤ γ₀) (hγ_L : 0 ≤ γ_L)
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 L)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 L))
    (hpos₁ : ∀ x ∈ Icc 0 L, 0 < ℓ₁ x) (hpos₂ : ∀ x ∈ Icc 0 L, 0 < ℓ₂ x)
    (hu₁_cont : ContinuousOn u₁ (closure {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ₁ p.1}))
    (hu₁_cd : ContDiffOn ℝ 2 u₁ {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ₁ p.1})
    (hlap₁ : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ₁ p.1},
      deriv (fun x ↦ deriv (fun x' ↦ u₁ (x', p.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ u₁ (p.1, y')) y) p.2 = 0)
    (htop₁ : ∀ x ∈ Icc 0 L, u₁ (x, ℓ₁ x) = 0)
    (hleft₁ : ∀ y ∈ Ioo 0 (ℓ₁ 0), HasDerivWithinAt (fun x ↦ u₁ (x, y)) (γ₀ * u₁ (0, y)) (Ici 0) 0)
    (hright₁ : ∀ y ∈ Ioo 0 (ℓ₁ L),
      HasDerivWithinAt (fun x ↦ u₁ (x, y)) (-γ_L * u₁ (L, y)) (Iic L) L)
    (hu₂_cont : ContinuousOn u₂ (closure {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ₂ p.1}))
    (hu₂_cd : ContDiffOn ℝ 2 u₂ {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ₂ p.1})
    (hlap₂ : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ₂ p.1},
      deriv (fun x ↦ deriv (fun x' ↦ u₂ (x', p.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ u₂ (p.1, y')) y) p.2 = 0)
    (htop₂ : ∀ x ∈ Icc 0 L, u₂ (x, ℓ₂ x) = 0)
    (hleft₂ : ∀ y ∈ Ioo 0 (ℓ₂ 0), HasDerivWithinAt (fun x ↦ u₂ (x, y)) (γ₀ * u₂ (0, y)) (Ici 0) 0)
    (hright₂ : ∀ y ∈ Ioo 0 (ℓ₂ L),
      HasDerivWithinAt (fun x ↦ u₂ (x, y)) (-γ_L * u₂ (L, y)) (Iic L) L)
    (hagree : EqOn u₁ u₂ {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < min (ℓ₁ p.1) (ℓ₂ p.1)})
    (hne : ∃ x ∈ Ioo 0 L, u₁ (x, 0) ≠ 0) :
    ∀ x ∈ Icc 0 L, ℓ₁ x = ℓ₂ x := by
  have hne₂ := exists_mem_Ioo_bottom_ne_zero_symm hL hℓ₁ hℓ₂ hpos₁ hpos₂ hu₁_cont hu₂_cont
    hagree hne
  have h12 := le_of_subgraph_harmonic_no_lateral_max hL hℓ₁ hℓ₂ hpos₁ hpos₂
    hu₁_cont hu₁_cd hlap₁ htop₁ hu₂_cont htop₂ hagree hne fun _ _ _ _ hre hlo hhi hmax ↦
      robin_lateral_nonpos hL hγ₀ hγ_L hℓ₁ hℓ₂ hpos₁ hpos₂ hu₁_cont hu₁_cd hlap₁ htop₁
        hleft₁ hright₁ hre hlo hhi hmax
  have h21 := le_of_subgraph_harmonic_no_lateral_max hL hℓ₂ hℓ₁ hpos₂ hpos₁
    hu₂_cont hu₂_cd hlap₂ htop₂ hu₁_cont htop₁
    (fun p hp ↦ (hagree ⟨hp.1, hp.2.1, by simpa [min_comm] using hp.2.2⟩).symm) hne₂
    fun _ _ _ _ hre hlo hhi hmax ↦
      robin_lateral_nonpos hL hγ₀ hγ_L hℓ₂ hℓ₁ hpos₂ hpos₁ hu₂_cont hu₂_cd hlap₂ htop₂
        hleft₂ hright₂ hre hlo hhi hmax
  exact fun x hx ↦ le_antisymm (h12 x hx) (h21 x hx)

/-- **Sharpness witness for Cauchy boundary uniqueness.** The function
`u(x, y) = Real.sinh y * Real.sin x` is `C²` and harmonic on all of `ℝ × ℝ` and vanishes
identically along `y = 0`, yet does not vanish identically when `u_y(x, 0) = Real.sin x ≠ 0`. -/
theorem harmonic_sinh_mul_sin_witness :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.sinh p.2 * Real.sin p.1) ∧
    (∀ p : ℝ × ℝ,
      deriv (fun x ↦ deriv (fun x' ↦ Real.sinh p.2 * Real.sin x') x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ Real.sinh y' * Real.sin p.1) y) p.2 = 0) ∧
    (∀ x : ℝ, Real.sinh (0 : ℝ) * Real.sin x = 0) ∧
    Real.sinh (1 : ℝ) * Real.sin (Real.pi / 2) ≠ 0 := by
  refine ⟨by fun_prop, fun p ↦ ?_, fun _ ↦ by simp, ?_⟩
  · rw [show (fun x ↦ deriv (fun x' ↦ Real.sinh p.2 * Real.sin x') x) =
      fun x ↦ Real.sinh p.2 * Real.cos x from
        funext fun x ↦ ((Real.hasDerivAt_sin x).const_mul (Real.sinh p.2)).deriv,
      ((Real.hasDerivAt_cos p.1).const_mul (Real.sinh p.2)).deriv,
      show (fun y ↦ deriv (fun y' ↦ Real.sinh y' * Real.sin p.1) y) =
      fun y ↦ Real.cosh y * Real.sin p.1 from
        funext fun y ↦ ((Real.hasDerivAt_sinh y).mul_const (Real.sin p.1)).deriv,
      ((Real.hasDerivAt_cosh p.2).mul_const (Real.sin p.1)).deriv]
    ring
  · rw [Real.sin_pi_div_two, mul_one]; exact (Real.sinh_pos_iff.mpr zero_lt_one).ne'

end SubgraphLensUniqueness

end Complex
