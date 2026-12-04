/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.FlattenedChart
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.LocalW4sPatch
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables

import PaperLib.Analysis.PDE.MongeAmpere.Sb.DiffeoShift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Chart Pullback Helpers and `Dir2Seq` Transfer

Provides composition derivative bounds, order-4 symmetry swaps, `W^{2,s}` change-of-variables
chart data `exists_chart_cov_data`, tangential shift pullback identities
`shiftDir2_eq_comp_chart` / `norm_iteratedFDeriv_shiftDir2_le`, and `Dir2Seq` transfer
`wkp2_comp_chart_dir2Seq` used by `ChartW4sPatch`.
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass norm_iteratedFDeriv_fderiv_apply_open_le
  shiftDir1 shiftDir2)
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.MongeAmpere

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Section 1: Composition Bounds and Order-4 Symmetry Helpers -/

section Helpers

/-- Uniform Faà di Bruno multiplier for composition derivatives up to order `K`. -/
def compDerivFactor (K : ℕ) (B : ℝ) : ℝ :=
  max 1 B ^ K * ∑ r ∈ Finset.range (K + 1), (Fintype.card (OrderedFinpartition r) : ℝ)

lemma compDerivFactor_nonneg (K : ℕ) (B : ℝ) : 0 ≤ compDerivFactor K B :=
  mul_nonneg (pow_nonneg (le_max_of_le_left zero_le_one) _)
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

lemma norm_iteratedFDeriv_comp_bound {m K j : ℕ} (hj : j ≤ K)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hS₁ : IsOpen S₁) (hS₂ : IsOpen S₂)
    {Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ S₁) (hΦz : Φ z ∈ S₂)
    (hg : ContDiffOn ℝ K g S₂) (hΦ : ContDiffOn ℝ K Φ S₁)
    {B Mg : ℝ} (hB : ∀ k, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k Φ z‖ ≤ B)
    (hMg : 0 ≤ Mg) (hg_bd : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g (Φ z)‖ ≤ Mg) :
    ‖iteratedFDeriv ℝ j (g ∘ Φ) z‖ ≤ compDerivFactor K B * Mg := by
  have hgj : ContDiffAt ℝ j g (Φ z) :=
    (hg.of_le (by exact_mod_cast hj)).contDiffAt (hS₂.mem_nhds hΦz)
  have hΦj : ContDiffAt ℝ j Φ z :=
    (hΦ.of_le (by exact_mod_cast hj)).contDiffAt (hS₁.mem_nhds hz)
  have h1 := hgj.norm_iteratedFDeriv_comp_le_sum hΦj fun k hk1 hkj ↦ hB k hk1 (hkj.trans hj)
  have hsum : ∑ c : OrderedFinpartition j, ‖iteratedFDeriv ℝ c.length g (Φ z)‖ ≤
      (Fintype.card (OrderedFinpartition j) : ℝ) * Mg := by
    calc ∑ c : OrderedFinpartition j, ‖iteratedFDeriv ℝ c.length g (Φ z)‖
        ≤ ∑ _c : OrderedFinpartition j, Mg :=
          Finset.sum_le_sum fun c _ ↦ hg_bd c.length c.length_le
      _ = (Fintype.card (OrderedFinpartition j) : ℝ) * Mg := by simp [Finset.sum_const]
  have hpow : max 1 B ^ j ≤ max 1 B ^ K := pow_le_pow_right₀ (le_max_left 1 B) hj
  have hcard : (Fintype.card (OrderedFinpartition j) : ℝ) ≤
      ∑ r ∈ Finset.range (K + 1), (Fintype.card (OrderedFinpartition r) : ℝ) :=
    Finset.single_le_sum (fun r _ ↦ (Nat.cast_nonneg _ : 0 ≤ (Fintype.card _ : ℝ)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  calc ‖iteratedFDeriv ℝ j (g ∘ Φ) z‖
      ≤ max 1 B ^ j *
          ∑ c : OrderedFinpartition j, ‖iteratedFDeriv ℝ c.length g (Φ z)‖ := h1
    _ ≤ max 1 B ^ j * ((Fintype.card (OrderedFinpartition j) : ℝ) * Mg) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg (le_max_of_le_left zero_le_one) _)
    _ = (max 1 B ^ j * (Fintype.card (OrderedFinpartition j) : ℝ)) * Mg := by ring
    _ ≤ compDerivFactor K B * Mg := by
        refine mul_le_mul_of_nonneg_right ?_ hMg
        exact mul_le_mul hpow hcard (Nat.cast_nonneg _)
          (pow_nonneg (le_max_of_le_left zero_le_one) _)

lemma iteratedFDeriv_four_swap01 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 4 f W)
    {z : E} (hz : z ∈ W) (u v w y : E) :
    iteratedFDeriv ℝ 4 f z ![u, v, w, y] = iteratedFDeriv ℝ 4 f z ![v, u, w, y] := by
  rw [iteratedFDeriv_four_eq_two_iterated hW hf hz, iteratedFDeriv_four_eq_two_iterated hW hf hz]
  have hf2 : ContDiffAt ℝ 2 (iteratedFDeriv ℝ 2 f) z :=
    (hf.contDiffAt (hW.mem_nhds hz)).iteratedFDeriv_right (m := 2) (by norm_num)
  let hev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![w, y]
  have hcomp : ContDiffAt ℝ 2 (fun x ↦ iteratedFDeriv ℝ 2 f x ![w, y]) z :=
    hev.contDiff.contDiffAt.comp z hf2
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  exact (hcomp.isSymmSndFDerivAt (by norm_num)).eq u v

lemma iteratedFDeriv_four_swap23 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 4 f W)
    {z : E} (hz : z ∈ W) (u v w y : E) :
    iteratedFDeriv ℝ 4 f z ![u, v, w, y] = iteratedFDeriv ℝ 4 f z ![u, v, y, w] := by
  rw [iteratedFDeriv_four_eq_two_iterated hW hf hz, iteratedFDeriv_four_eq_two_iterated hW hf hz]
  have heq : (fun x ↦ iteratedFDeriv ℝ 2 f x ![w, y]) =ᶠ[𝓝 z]
      (fun x ↦ iteratedFDeriv ℝ 2 f x ![y, w]) := by
    filter_upwards [hW.mem_nhds hz] with x hx
    have hsym := ((hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffAt
      (hW.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    exact hsym.eq w y
  exact congrArg (fun T ↦ T ![u, v]) ((Filter.EventuallyEq.iteratedFDeriv ℝ heq 2).eq_of_nhds)

lemma iteratedFDeriv_four_swap12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 4 f W)
    {z : E} (hz : z ∈ W) (u v w y : E) :
    iteratedFDeriv ℝ 4 f z ![u, v, w, y] = iteratedFDeriv ℝ 4 f z ![u, w, v, y] := by
  have hfd1 : ContDiffOn ℝ 3 (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (m := 3) (by norm_num)
  let evy : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ y
  have hcd : ContDiffOn ℝ 3 (fun t ↦ fderiv ℝ f t y) W := evy.contDiff.comp_contDiffOn hfd1
  have heq : (fun x ↦ iteratedFDeriv ℝ 2 (fun t ↦ fderiv ℝ f t y) x ![v, w]) =ᶠ[𝓝 z]
      (fun x ↦ iteratedFDeriv ℝ 2 (fun t ↦ fderiv ℝ f t y) x ![w, v]) := by
    filter_upwards [hW.mem_nhds hz] with x hx
    have hsym := ((hcd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (hW.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    exact hsym.eq v w
  have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (fun t ↦ fderiv ℝ f t y)) z :=
    ((hcd.contDiffAt (hW.mem_nhds hz)).iteratedFDeriv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have heq3 : iteratedFDeriv ℝ 3 (fun t ↦ fderiv ℝ f t y) z =
      evy.compContinuousMultilinearMap (iteratedFDeriv ℝ 3 (fderiv ℝ f) z) :=
    evy.iteratedFDeriv_comp_left (hfd1.contDiffAt (hW.mem_nhds hz)) (by norm_num)
  have h_eval : ∀ p q : E, iteratedFDeriv ℝ 4 f z ![u, p, q, y] =
      fderiv ℝ (fun x ↦ iteratedFDeriv ℝ 2 (fun t ↦ fderiv ℝ f t y) x ![p, q]) z u :=
    fun p q ↦ by
      have h4 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 3) (f := f) (x := z)
        (m := ![u, p, q, y])
      have hinit4 : Fin.init ![u, p, q, y] = ![u, p, q] := by ext i; fin_cases i <;> rfl
      have hlast4 : ![u, p, q, y] (Fin.last 3) = y := rfl
      rw [hinit4, hlast4] at h4
      have h3 := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := 2)
        (f := fun t ↦ fderiv ℝ f t y) (x := z) (m := ![u, p, q])
      have htail3 : Fin.tail ![u, p, q] = ![p, q] := by ext i; fin_cases i <;> rfl
      rw [htail3] at h3
      let hev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![p, q]
      have h4' : iteratedFDeriv ℝ 4 f z ![u, p, q, y] =
          iteratedFDeriv ℝ 3 (fun t ↦ fderiv ℝ f t y) z ![u, p, q] := by
        rw [h4, heq3]; rfl
      have hclm := (hev.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv
      rw [h4', h3]
      exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L u) hclm).symm
  rw [h_eval v w, heq.fderiv_eq, h_eval w v]

lemma iteratedFDeriv_four_swap_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ 4 f W)
    {z : E} (hz : z ∈ W) (u v w y : E) :
    iteratedFDeriv ℝ 4 f z ![u, v, w, y] = iteratedFDeriv ℝ 4 f z ![w, y, u, v] := by
  rw [iteratedFDeriv_four_swap12 hW hf hz,
    iteratedFDeriv_four_swap23 hW hf hz,
    iteratedFDeriv_four_swap01 hW hf hz,
    iteratedFDeriv_four_swap12 hW hf hz]

lemma exists_chart_cov_data {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀) :
    let r₀ : ℝ := c.R / 4
    let W_flat : Opens (EuclideanSpace ℝ (Fin (m + 1))) := halfBallOpen m r₀
    let U_nhd : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
      ⟨c.Φ '' ball 0 r₀, c.isOpen_image_ball (by dsimp only [r₀]; linarith [c.R_pos])⟩
    let W_amb : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
      ⟨c.Φ '' W_flat,
        Sb.GraphBoundaryChart.isOpen_image_halfBallOpen hΩ.isOpen c
          (by dsimp only [r₀]; linarith [c.R_pos])⟩
    ∃ (C_Φ4 C_Ψ4 C_B2 C_J2 : ℝ),
      0 ≤ C_Φ4 ∧ 0 ≤ C_Ψ4 ∧ 0 ≤ C_B2 ∧ 0 ≤ C_J2 ∧
      W_amb ≤ ⟨Ω, hΩ.isOpen⟩ ∧
      (U_nhd : Set (EuclideanSpace ℝ (Fin (m + 1)))) ∩ Ω = W_amb ∧
      x₀ ∈ U_nhd ∧
      Bornology.IsBounded (W_flat : Set (EuclideanSpace ℝ (Fin (m + 1)))) ∧
      Bornology.IsBounded (W_amb : Set (EuclideanSpace ℝ (Fin (m + 1)))) ∧
      Wkp.IsChangeOfVariables 2 W_flat W_amb c.Φ C_Φ4 c.c₀ ∧
      Wkp.IsChangeOfVariables 4 W_amb W_flat c.Ψ C_Ψ4 c.c₁ ∧
      (∀ i, 1 ≤ i → i ≤ 4 → ∀ z ∈ (W_flat : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ‖iteratedFDeriv ℝ i c.Φ z‖ ≤ C_Φ4) ∧
      (∀ p q r : Fin (m + 1), ∀ i ≤ 2,
        ∀ z ∈ (W_flat : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          ‖iteratedFDeriv ℝ i
            (fun w ↦ fderiv ℝ (fderiv ℝ c.Φ) w (eBasis m p) (eBasis m q) r) z‖ ≤
              C_B2) ∧
      (∀ i ≤ 2,
        ∀ z ∈ (W_flat : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          ‖iteratedFDeriv ℝ i (fun w ↦ (fderiv ℝ c.Φ w).det ^ 2) z‖ ≤ C_J2) := by
  let r₀ : ℝ := c.R / 4
  have hr₀_pos : 0 < r₀ := by positivity [c.R_pos]
  have hr₀_lt : r₀ < c.R := by dsimp only [r₀]; linarith [c.R_pos]
  have hr₀_R : r₀ ≤ c.R := hr₀_lt.le
  let W_flat : Opens (Euc m) := halfBallOpen m r₀
  let U_nhd : Opens (Euc m) := ⟨c.Φ '' ball 0 r₀, c.isOpen_image_ball hr₀_R⟩
  let W_amb : Opens (Euc m) :=
    ⟨c.Φ '' (W_flat : Set (Euc m)),
      Sb.GraphBoundaryChart.isOpen_image_halfBallOpen hΩ.isOpen c hr₀_R⟩
  have hWΩ : W_amb ≤ ⟨Ω, hΩ.isOpen⟩ := fun y hy ↦ by
    change y ∈ c.Φ '' (halfBallOpen m r₀ : Set (Euc m)) at hy
    rw [Sb.GraphBoundaryChart.image_halfBallOpen_eq c hr₀_R] at hy
    exact hy.2
  have hUΩ : (U_nhd : Set (Euc m)) ∩ Ω = W_amb :=
    (Sb.GraphBoundaryChart.image_halfBallOpen_eq c hr₀_R).symm
  have hx₀U : x₀ ∈ U_nhd := ⟨0, mem_ball_self hr₀_pos, c.Φ_zero⟩
  have hWf_bdd : Bornology.IsBounded (W_flat : Set (Euc m)) :=
    isBounded_ball.subset inter_subset_left
  have hWa_bdd : Bornology.IsBounded (W_amb : Set (Euc m)) :=
    hΩ.isBounded.subset hWΩ
  have hcb_sub : closedBall (0 : Euc m) r₀ ⊆ ball 0 c.R := closedBall_subset_ball hr₀_lt
  have hWf_sub : (W_flat : Set (Euc m)) ⊆ closedBall (0 : Euc m) r₀ :=
    fun z hz ↦ ball_subset_closedBall hz.1
  have hKΦ_cpt : IsCompact (closedBall (0 : Euc m) r₀) := isCompact_closedBall _ _
  have hKΨ_cpt : IsCompact (c.Φ '' closedBall (0 : Euc m) r₀) :=
    hKΦ_cpt.image_of_continuousOn (c.contDiffOn_Φ.continuousOn.mono hcb_sub)
  have hKΨ_sub : c.Φ '' closedBall (0 : Euc m) r₀ ⊆ c.V := by
    rintro _ ⟨z, hz, rfl⟩
    exact c.mapsTo_Φ (hcb_sub hz)
  have hWa_sub : (W_amb : Set (Euc m)) ⊆ c.Φ '' closedBall (0 : Euc m) r₀ := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hWf_sub hz, rfl⟩
  have hΦ4_cd : ContDiffOn ℝ 4 c.Φ (ball 0 c.R) := c.contDiffOn_Φ.of_le (by norm_num)
  have hΨ4_cd : ContDiffOn ℝ 4 c.Ψ c.V := c.contDiffOn_Ψ.of_le (by norm_num)
  choose M_Φ hMΦ using fun i : Fin 5 ↦
    hKΦ_cpt.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hΦ4_cd isOpen_ball
        (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).mono hcb_sub)
  choose M_Ψ hMΨ using fun i : Fin 5 ↦
    hKΨ_cpt.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hΨ4_cd c.isOpen_V
        (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).mono hKΨ_sub)
  let C_Φ4 : ℝ := ∑ i : Fin 5, max (M_Φ i) 0
  let C_Ψ4 : ℝ := ∑ i : Fin 5, max (M_Ψ i) 0
  have hCΦ4_nn : 0 ≤ C_Φ4 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hCΨ4_nn : 0 ≤ C_Ψ4 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hΦ4_bd : ∀ i ≤ 4, ∀ z ∈ closedBall (0 : Euc m) r₀,
      ‖iteratedFDeriv ℝ i c.Φ z‖ ≤ C_Φ4 := fun i hi z hz ↦ by
    let idx : Fin 5 := ⟨i, Nat.lt_succ_of_le hi⟩
    calc ‖iteratedFDeriv ℝ i c.Φ z‖ ≤ M_Φ idx := hMΦ idx z hz
      _ ≤ max (M_Φ idx) 0 := le_max_left _ _
      _ ≤ C_Φ4 :=
          Finset.single_le_sum (fun j _ ↦ le_max_right (M_Φ j) 0) (Finset.mem_univ idx)
  have hΨ4_bd : ∀ i ≤ 4, ∀ y ∈ c.Φ '' closedBall (0 : Euc m) r₀,
      ‖iteratedFDeriv ℝ i c.Ψ y‖ ≤ C_Ψ4 := fun i hi y hy ↦ by
    let idx : Fin 5 := ⟨i, Nat.lt_succ_of_le hi⟩
    calc ‖iteratedFDeriv ℝ i c.Ψ y‖ ≤ M_Ψ idx := hMΨ idx y hy
      _ ≤ max (M_Ψ idx) 0 := le_max_left _ _
      _ ≤ C_Ψ4 :=
          Finset.single_le_sum (fun j _ ↦ le_max_right (M_Ψ j) 0) (Finset.mem_univ idx)
  have hΦ_cov : Wkp.IsChangeOfVariables 2 W_flat W_amb c.Φ C_Φ4 c.c₀ :=
    { contDiffOn := (c.contDiffOn_Φ.of_le (by norm_num)).mono (fun _ hx ↦ hcb_sub (hWf_sub hx))
      differentiableOn :=
        ((c.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero).mono
          (fun _ hx ↦ hcb_sub (hWf_sub hx))
      injOn := c.leftInvOn.injOn.mono (fun _ hx ↦ hcb_sub (hWf_sub hx))
      mapsTo := mapsTo_image c.Φ W_flat
      norm_iteratedFDeriv_le := fun i _ hi2 z hz ↦
        hΦ4_bd i (hi2.trans (by norm_num)) z (hWf_sub hz)
      pos := c.c₀_pos
      le_abs_det := fun z hz ↦ c.abs_det_fderiv_Φ_ge z (hcb_sub (hWf_sub hz)) }
  have hΨ_maps : MapsTo c.Ψ W_amb W_flat := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [c.leftInvOn (hcb_sub (hWf_sub hz))]
  have hΨ_cov : Wkp.IsChangeOfVariables 4 W_amb W_flat c.Ψ C_Ψ4 c.c₁ :=
    { contDiffOn := hΨ4_cd.mono (fun _ hy ↦ hKΨ_sub (hWa_sub hy))
      differentiableOn :=
        ((c.contDiffOn_Ψ.of_le (by norm_num)).differentiableOn one_ne_zero).mono
          (fun _ hy ↦ hKΨ_sub (hWa_sub hy))
      injOn := c.rightInvOn.injOn.mono (fun _ hy ↦ hKΨ_sub (hWa_sub hy))
      mapsTo := hΨ_maps
      norm_iteratedFDeriv_le := fun i _ hi4 y hy ↦ hΨ4_bd i hi4 y (hWa_sub hy)
      pos := c.c₁_pos
      le_abs_det := fun y hy ↦ c.abs_det_fderiv_Ψ_ge y (hKΨ_sub (hWa_sub hy)) }
  let Bfn : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → Euc m → ℝ :=
    fun pqr w ↦ fderiv ℝ (fderiv ℝ c.Φ) w (eBasis m pqr.1) (eBasis m pqr.2.1) pqr.2.2
  have hBfn_cd : ∀ pqr, ContDiffOn ℝ 2 (Bfn pqr) (ball 0 c.R) := fun pqr ↦ by
    have hd2 : ContDiffOn ℝ 3 (fderiv ℝ (fderiv ℝ c.Φ)) (ball 0 c.R) :=
      (c.contDiffOn_Φ.fderiv_of_isOpen isOpen_ball (m := 4) (by norm_num)).fderiv_of_isOpen
        isOpen_ball (m := 3) (by norm_num)
    let ev1 : (Euc m →L[ℝ] Euc m →L[ℝ] Euc m) →L[ℝ] (Euc m →L[ℝ] Euc m) :=
      ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] Euc m) (eBasis m pqr.1)
    let ev2 : (Euc m →L[ℝ] Euc m) →L[ℝ] Euc m :=
      ContinuousLinearMap.apply ℝ (Euc m) (eBasis m pqr.2.1)
    let ev3 : Euc m →L[ℝ] ℝ := EuclideanSpace.proj pqr.2.2
    exact ((ev3.comp (ev2.comp ev1)).contDiff.comp_contDiffOn hd2).of_le (by norm_num)
  choose M_B hMB using fun pqr (i : Fin 3) ↦
    hKΦ_cpt.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv (hBfn_cd pqr) isOpen_ball
        (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).mono hcb_sub)
  let C_B2 : ℝ := ∑ pqr, ∑ i : Fin 3, max (M_B pqr i) 0
  have hCB2_nn : 0 ≤ C_B2 := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hB2_bd : ∀ p q r : Fin (m + 1), ∀ i ≤ 2, ∀ z ∈ (W_flat : Set (Euc m)),
      ‖iteratedFDeriv ℝ i
        (fun w ↦ fderiv ℝ (fderiv ℝ c.Φ) w (eBasis m p) (eBasis m q) r) z‖ ≤ C_B2 :=
    fun p q r i hi z hz ↦ by
      let idx : Fin 3 := ⟨i, Nat.lt_succ_of_le hi⟩
      calc ‖iteratedFDeriv ℝ i (Bfn (p, q, r)) z‖
          ≤ M_B (p, q, r) idx := hMB (p, q, r) idx z (hWf_sub hz)
        _ ≤ max (M_B (p, q, r) idx) 0 := le_max_left _ _
        _ ≤ ∑ j : Fin 3, max (M_B (p, q, r) j) 0 :=
            Finset.single_le_sum (fun j _ ↦ le_max_right (M_B (p, q, r) j) 0)
              (Finset.mem_univ idx)
        _ ≤ C_B2 := Finset.single_le_sum
            (fun x _ ↦ Finset.sum_nonneg fun j _ ↦ le_max_right (M_B x j) 0)
            (Finset.mem_univ (p, q, r))
  let Jfn : Euc m → ℝ := fun w ↦ (fderiv ℝ c.Φ w).det ^ 2
  have hJfn_cd : ContDiffOn ℝ 2 Jfn (ball 0 c.R) := by
    have hd1 : ContDiffOn ℝ 4 (fderiv ℝ c.Φ) (ball 0 c.R) :=
      c.contDiffOn_Φ.fderiv_of_isOpen isOpen_ball (m := 4) (by norm_num)
    have hdet : ContDiffOn ℝ 4 (fun w ↦ (fderiv ℝ c.Φ w).det) (ball 0 c.R) :=
      ContinuousLinearMap.contDiff_det.comp_contDiffOn hd1
    exact (hdet.pow 2).of_le (by norm_num)
  choose M_J hMJ using fun i : Fin 3 ↦
    hKΦ_cpt.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hJfn_cd isOpen_ball
        (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).mono hcb_sub)
  let C_J2 : ℝ := ∑ i : Fin 3, max (M_J i) 0
  have hCJ2_nn : 0 ≤ C_J2 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hJ2_bd : ∀ i ≤ 2, ∀ z ∈ (W_flat : Set (Euc m)),
      ‖iteratedFDeriv ℝ i Jfn z‖ ≤ C_J2 := fun i hi z hz ↦ by
    let idx : Fin 3 := ⟨i, Nat.lt_succ_of_le hi⟩
    calc ‖iteratedFDeriv ℝ i Jfn z‖
        ≤ M_J idx := hMJ idx z (hWf_sub hz)
      _ ≤ max (M_J idx) 0 := le_max_left _ _
      _ ≤ C_J2 := Finset.single_le_sum (fun j _ ↦ le_max_right (M_J j) 0) (Finset.mem_univ idx)
  exact ⟨C_Φ4, C_Ψ4, C_B2, C_J2, hCΦ4_nn, hCΨ4_nn, hCB2_nn, hCJ2_nn, hWΩ, hUΩ, hx₀U,
    hWf_bdd, hWa_bdd, hΦ_cov, hΨ_cov,
    fun i _ hi4 z hz ↦ hΦ4_bd i hi4 z (hWf_sub hz), hB2_bd, hJ2_bd⟩

end Helpers

/-! ## Section 2: Shift Pullback and `Dir2Seq` Chart Transfer -/

section Pullback

lemma shiftDir2_eq_comp_chart {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {r₀ : ℝ} (hr₀ : r₀ ≤ c.R)
    {p₀ q₀ : Fin (m + 1)} {S_p S_q : DomainShiftFamily m Ω}
    (hSp : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀,
      S_p.X (c.Φ z) = fderiv ℝ c.Φ z (eBasis m p₀))
    (hSq : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀,
      S_q.X (c.Φ z) = fderiv ℝ c.Φ z (eBasis m q₀))
    {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hv : ContDiffOn ℝ 2 v Ω)
    {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ (halfBallOpen m r₀ : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    iteratedFDeriv ℝ 2 (v ∘ c.Φ) z ![eBasis m p₀, eBasis m q₀] =
      shiftDir2 S_q.X S_p.X v (c.Φ z) := by
  let W_f : Set (Euc m) := (halfBallOpen m r₀ : Set (Euc m))
  have hWf_open : IsOpen W_f := (halfBallOpen m r₀).isOpen
  have hmaps : MapsTo c.Φ W_f Ω := fun w hw ↦
    (c.mem_Ω_iff w (ball_subset_ball hr₀ hw.1)).2 hw.2
  have hΦ2 : ContDiffOn ℝ 2 c.Φ W_f :=
    (c.contDiffOn_Φ.of_le (by norm_num)).mono (fun w hw ↦ ball_subset_ball hr₀ hw.1)
  have hv_comp : ContDiffOn ℝ 2 (v ∘ c.Φ) W_f := hv.comp hΦ2 hmaps
  have hfd_comp :
      fderiv ℝ (fun w ↦ fderiv ℝ (v ∘ c.Φ) w (eBasis m q₀)) z (eBasis m p₀) =
        iteratedFDeriv ℝ 2 (v ∘ c.Φ) z ![eBasis m p₀, eBasis m q₀] := by
    rw [iteratedFDeriv_two_apply]
    have hd1 : DifferentiableAt ℝ (fderiv ℝ (v ∘ c.Φ)) z :=
      ((hv_comp.fderiv_of_isOpen hWf_open (m := 1) (by norm_num)).contDiffAt
        (hWf_open.mem_nhds hz)).differentiableAt one_ne_zero
    let evq : (Euc m →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (eBasis m q₀)
    have hclm := (evq.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv
    change (fderiv ℝ (⇑evq ∘ fderiv ℝ (v ∘ c.Φ)) z) (eBasis m p₀) =
      evq (fderiv ℝ (fderiv ℝ (v ∘ c.Φ)) z (eBasis m p₀))
    exact congrArg (fun L : Euc m →L[ℝ] ℝ ↦ L (eBasis m p₀)) hclm
  have h1_ev : (fun w ↦ fderiv ℝ (v ∘ c.Φ) w (eBasis m q₀)) =ᶠ[𝓝 z]
      (fun w ↦ shiftDir1 S_q.X v (c.Φ w)) := by
    filter_upwards [hWf_open.mem_nhds hz] with w hw
    have hdv : DifferentiableAt ℝ v (c.Φ w) :=
      ((hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
        (hΩ_open.mem_nhds (hmaps hw))).differentiableAt one_ne_zero
    have hdΦ : DifferentiableAt ℝ c.Φ w :=
      ((hΦ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
        (hWf_open.mem_nhds hw)).differentiableAt one_ne_zero
    have hclm := (hdv.hasFDerivAt.comp w hdΦ.hasFDerivAt).fderiv
    change fderiv ℝ (v ∘ c.Φ) w (eBasis m q₀) = fderiv ℝ v (c.Φ w) (S_q.X (c.Φ w))
    rw [hclm, ContinuousLinearMap.comp_apply, hSq w hw.1]
  have hd_sh1 : DifferentiableAt ℝ (shiftDir1 S_q.X v) (c.Φ z) := by
    have hcd1 : ContDiffOn ℝ 1 (shiftDir1 S_q.X v) Ω :=
      (hv.fderiv_of_isOpen hΩ_open (m := 1) (by norm_num)).clm_apply
        ((S_q.contDiff_X.of_le (by norm_num)).contDiffOn)
    exact (hcd1.contDiffAt (hΩ_open.mem_nhds (hmaps hz))).differentiableAt one_ne_zero
  have hdΦz : DifferentiableAt ℝ c.Φ z :=
    ((hΦ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hWf_open.mem_nhds hz)).differentiableAt one_ne_zero
  rw [← hfd_comp, h1_ev.fderiv_eq]
  change (fderiv ℝ (shiftDir1 S_q.X v ∘ c.Φ) z) (eBasis m p₀) = shiftDir2 S_q.X S_p.X v (c.Φ z)
  rw [(hd_sh1.hasFDerivAt.comp z hdΦz.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ← hSp z hz.1]
  rfl

lemma norm_iteratedFDeriv_shiftDir2_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩo : IsOpen Ω)
    (S_q S_p : DomainShiftFamily m Ω) {B_q B_p M : ℝ}
    (hBq : 0 ≤ B_q) (hBp : 0 ≤ B_p) (hM : 0 ≤ M)
    (hSq_bd : ∀ j ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S_q.X x‖ ≤ B_q)
    (hSp_bd : ∀ j ≤ 1, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j S_p.X x‖ ≤ B_p)
    {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hv_cd : ContDiffOn ℝ 3 v Ω)
    (hv_bd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j v x‖ ≤ M)
    {i : ℕ} (hi : i ≤ 1) {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    ‖iteratedFDeriv ℝ i (shiftDir2 S_q.X S_p.X v) x‖ ≤ 8 * M * B_q * B_p := by
  have hsh1_cd : ContDiffOn ℝ 2 (shiftDir1 S_q.X v) Ω :=
    (hv_cd.fderiv_of_isOpen hΩo (m := 2) (by norm_num)).clm_apply
      ((S_q.contDiff_X.of_le (by norm_num)).contDiffOn)
  have hsh1_bd : ∀ j ≤ 2, ∀ y ∈ Ω,
      ‖iteratedFDeriv ℝ j (shiftDir1 S_q.X v) y‖ ≤ 4 * M * B_q := by
    intro j hj y hy
    have h1 := norm_iteratedFDeriv_fderiv_apply_open_le hΩo (m := 2) hM hBq
      hv_cd ((S_q.contDiff_X.of_le (by norm_num)).contDiffOn) hj hv_bd hSq_bd hy
    refine h1.trans ?_
    have hpow : (2 : ℝ) ^ j ≤ 4 := by
      have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hj
      linarith
    have hMB : 0 ≤ M * B_q := mul_nonneg hM hBq
    calc (2 : ℝ) ^ j * M * B_q = (2 : ℝ) ^ j * (M * B_q) := by ring
      _ ≤ 4 * (M * B_q) := mul_le_mul_of_nonneg_right hpow hMB
      _ = 4 * M * B_q := by ring
  have h2 := norm_iteratedFDeriv_fderiv_apply_open_le hΩo (m := 1)
    (mul_nonneg (mul_nonneg (by norm_num) hM) hBq) hBp
    hsh1_cd ((S_p.contDiff_X.of_le (by norm_num)).contDiffOn) hi hsh1_bd hSp_bd hx
  refine h2.trans ?_
  have hpow : (2 : ℝ) ^ i ≤ 2 := by
    have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hi
    linarith
  have hMB : 0 ≤ 4 * M * B_q * B_p :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hBq) hBp
  calc (2 : ℝ) ^ i * (4 * M * B_q) * B_p = (2 : ℝ) ^ i * (4 * M * B_q * B_p) := by ring
    _ ≤ 2 * (4 * M * B_q * B_p) := mul_le_mul_of_nonneg_right hpow hMB
    _ = 8 * M * B_q * B_p := by ring

lemma wkp2_comp_chart_dir2Seq {m : ℕ}
    {W_flat W_amb : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hWa_bdd : Bornology.IsBounded (W_amb : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ⊤)
    {Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {L_Φ c_Φ : ℝ}
    (hΦ_cov : Wkp.IsChangeOfVariables 2 W_flat W_amb Φ L_Φ c_Φ)
    {σ : ℕ → ℕ} {M₁ C₂ M_f C_f : ℝ}
    (hM₁ : 0 ≤ M₁) (_hC₂ : 0 ≤ C₂) (hMf : 0 ≤ M_f) (_hCf : 0 ≤ C_f)
    (hCf_ge : Wkp.compLBound s 2 L_Φ c_Φ *
      (2 * M₁ * ((volume.restrict (W_amb : Set (EuclideanSpace ℝ (Fin (m + 1))))) univ ^
        (1 / s.toReal)).toReal + C₂) ≤ C_f)
    {f_seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf_cd : ∀ k, ContDiffOn ℝ 2 (f_seq k) W_amb)
    (hf_b1 : ∀ k, ∀ i ≤ 1, ∀ x ∈ (W_amb : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ‖iteratedFDeriv ℝ i (f_seq k) x‖ ≤ M₁)
    (hf_c1 : ∀ i ≤ 1, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
      ∀ x ∈ (W_amb : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ‖iteratedFDeriv ℝ i (f_seq (σ k)) x - iteratedFDeriv ℝ i (f_seq (σ j)) x‖ ≤ ε)
    (hf_mem2 : ∀ k, MemLp (iteratedFDeriv ℝ 2 (f_seq k)) s (volume.restrict W_amb))
    (hf_b2 : ∀ k, lpNorm (iteratedFDeriv ℝ 2 (f_seq k)) s (volume.restrict W_amb) ≤ C₂)
    (hf_c2 : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
      lpNorm (iteratedFDeriv ℝ 2 (f_seq (σ k) - f_seq (σ j))) s (volume.restrict W_amb) ≤ ε)
    (hg_cd : ∀ k, ContDiffOn ℝ 2 (fun z ↦ f_seq k (Φ z)) W_flat)
    (hg_b1 : ∀ k, ∀ i ≤ 1, ∀ z ∈ (W_flat : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      ‖iteratedFDeriv ℝ i (fun z ↦ f_seq k (Φ z)) z‖ ≤ M_f)
    (hg_c1 : ∀ i ≤ 1, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ j ≥ N,
      ∀ z ∈ (W_flat : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        ‖iteratedFDeriv ℝ i (fun z ↦ f_seq (σ k) (Φ z)) z -
          iteratedFDeriv ℝ i (fun z ↦ f_seq (σ j) (Φ z)) z‖ ≤ ε) :
    Dir2Seq W_flat s σ Set.univ M_f C_f (fun k z ↦ f_seq k (Φ z)) := by
  let _ : IsFiniteMeasure (volume.restrict (W_amb : Set (Euc m))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hWa_bdd.measure_lt_top⟩
  let vWa : ℝ := ((volume.restrict (W_amb : Set (Euc m))) univ ^ (1 / s.toReal)).toReal
  have hvWa_nn : 0 ≤ vWa := ENNReal.toReal_nonneg
  have hmem_low : ∀ k, ∀ i ≤ 1,
      MemLp (iteratedFDeriv ℝ i (f_seq k)) s (volume.restrict W_amb) := fun k i hi ↦
    MemLp.of_bound
      ((ContinuousOn.continuousOn_iteratedFDeriv (hf_cd k) W_amb.isOpen
        (by exact_mod_cast (hi.trans (by omega : 1 ≤ 2)))).aestronglyMeasurable
        W_amb.isOpen.measurableSet)
      M₁ ((ae_restrict_mem W_amb.isOpen.measurableSet).mono (hf_b1 k i hi))
  have hmem_all : ∀ k, ∀ i ≤ 2,
      MemLp (iteratedFDeriv ℝ i (f_seq k)) s (volume.restrict W_amb) := fun k i hi ↦ by
    by_cases hi1 : i ≤ 1
    · exact hmem_low k i hi1
    · obtain rfl : i = 2 := by omega
      exact hf_mem2 k
  choose w_amb hw_ae using fun k ↦
    Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := W_amb) (p := s) 2
      (hf_cd k) (hmem_all k)
  have hlp_low : ∀ k, ∀ i ≤ 1,
      lpNorm (iteratedFDeriv ℝ i (f_seq k)) s (volume.restrict W_amb) ≤ M₁ * vWa :=
    fun k i hi ↦ by
      obtain ⟨v, hv_ae, hv_n⟩ := lp_const_bound_of_ae_lp hs_top hWa_bdd
        (iteratedFDeriv ℝ i (f_seq k)) hM₁ (hmem_low k i hi).aestronglyMeasurable
        ((ae_restrict_mem W_amb.isOpen.measurableSet).mono (hf_b1 k i hi))
      rw [Lp.norm_def, eLpNorm_congr_ae hv_ae] at hv_n
      exact hv_n
  have hw_norm : ∀ k, ‖w_amb k‖ ≤ 2 * M₁ * vWa + C₂ := fun k ↦ by
    have hsum := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2 (w_amb k)
      (hf_cd k) (hw_ae k)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    linarith [hlp_low k 0 (by omega), hlp_low k 1 le_rfl, hf_b2 k]
  have hw_cau : CauchySeq (fun k ↦ w_amb (σ k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (4 * (vWa + 1))
    obtain ⟨N₀, hN₀⟩ := hf_c1 0 (by omega) δ (by positivity)
    obtain ⟨N₁, hN₁⟩ := hf_c1 1 le_rfl δ (by positivity)
    obtain ⟨N₂, hN₂⟩ := hf_c2 (ε / 4) (by positivity)
    refine ⟨max N₀ (max N₁ N₂), fun k hk j hj ↦ ?_⟩
    have hval_sub : (Wkp.value 2 (w_amb (σ k) - w_amb (σ j)) : Euc m → ℝ)
        =ᵐ[volume.restrict (W_amb : Set (Euc m))] f_seq (σ k) - f_seq (σ j) := by
      have hvw : Wkp.value 2 (w_amb (σ k) - w_amb (σ j)) =
          Wkp.value 2 (w_amb (σ k)) - Wkp.value 2 (w_amb (σ j)) := by
        rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
      filter_upwards [hvw ▸ Lp.coeFn_sub (w_amb (σ k)).value (w_amb (σ j)).value,
        hw_ae (σ k), hw_ae (σ j)] with x hx h1 h2
      rw [hx, Pi.sub_apply, h1, h2]; rfl
    have hsum := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2
      (w_amb (σ k) - w_amb (σ j)) ((hf_cd (σ k)).sub (hf_cd (σ j))) hval_sub
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    have h0_pt : ∀ x ∈ (W_amb : Set (Euc m)),
        ‖iteratedFDeriv ℝ 0 (f_seq (σ k) - f_seq (σ j)) x‖ ≤ δ := fun x hx ↦ by
      have hk0 : ContDiffAt ℝ 0 (f_seq (σ k)) x :=
        ((hf_cd (σ k)).of_le (by norm_num)).contDiffAt (W_amb.isOpen.mem_nhds hx)
      have hj0 : ContDiffAt ℝ 0 (f_seq (σ j)) x :=
        ((hf_cd (σ j)).of_le (by norm_num)).contDiffAt (W_amb.isOpen.mem_nhds hx)
      rw [iteratedFDeriv_sub_apply hk0 hj0]
      exact hN₀ k ((le_max_left _ _).trans hk) j ((le_max_left _ _).trans hj) x hx
    have h1_pt : ∀ x ∈ (W_amb : Set (Euc m)),
        ‖iteratedFDeriv ℝ 1 (f_seq (σ k) - f_seq (σ j)) x‖ ≤ δ := fun x hx ↦ by
      have hk1 : ContDiffAt ℝ 1 (f_seq (σ k)) x :=
        ((hf_cd (σ k)).of_le (by norm_num)).contDiffAt (W_amb.isOpen.mem_nhds hx)
      have hj1 : ContDiffAt ℝ 1 (f_seq (σ j)) x :=
        ((hf_cd (σ j)).of_le (by norm_num)).contDiffAt (W_amb.isOpen.mem_nhds hx)
      rw [iteratedFDeriv_sub_apply hk1 hj1]
      exact hN₁ k (((le_max_left N₁ N₂).trans (le_max_right _ _)).trans hk) j
        (((le_max_left N₁ N₂).trans (le_max_right _ _)).trans hj) x hx
    have hlp_bd : ∀ i ≤ 1, (∀ x ∈ (W_amb : Set (Euc m)),
        ‖iteratedFDeriv ℝ i (f_seq (σ k) - f_seq (σ j)) x‖ ≤ δ) →
        lpNorm (iteratedFDeriv ℝ i (f_seq (σ k) - f_seq (σ j))) s (volume.restrict W_amb) ≤
          δ * vWa := fun i hi hpt ↦ by
      have hm := (hmem_low (σ k) i hi).sub (hmem_low (σ j) i hi)
      have hm_sub : MemLp (iteratedFDeriv ℝ i (f_seq (σ k) - f_seq (σ j))) s
          (volume.restrict W_amb) := by
        refine hm.ae_eq ?_
        filter_upwards [ae_restrict_mem W_amb.isOpen.measurableSet] with x hx
        have hi2 : (i : WithTop ℕ∞) ≤ 2 := by exact_mod_cast (hi.trans (by omega : 1 ≤ 2))
        have hck : ContDiffAt ℝ i (f_seq (σ k)) x :=
          ((hf_cd (σ k)).of_le hi2).contDiffAt (W_amb.isOpen.mem_nhds hx)
        have hcj : ContDiffAt ℝ i (f_seq (σ j)) x :=
          ((hf_cd (σ j)).of_le hi2).contDiffAt (W_amb.isOpen.mem_nhds hx)
        exact (iteratedFDeriv_sub_apply hck hcj).symm
      obtain ⟨v, hv_ae, hv_n⟩ := lp_const_bound_of_ae_lp hs_top hWa_bdd
        (iteratedFDeriv ℝ i (f_seq (σ k) - f_seq (σ j))) (by positivity)
        hm_sub.aestronglyMeasurable ((ae_restrict_mem W_amb.isOpen.measurableSet).mono hpt)
      rw [Lp.norm_def, eLpNorm_congr_ae hv_ae] at hv_n
      exact hv_n
    have ht0 := (hlp_bd 0 (by omega) h0_pt).trans (by
      calc δ * vWa ≤ δ * (vWa + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = ε / 4 := by dsimp only [δ]; field_simp)
    have ht1 := (hlp_bd 1 le_rfl h1_pt).trans (by
      calc δ * vWa ≤ δ * (vWa + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = ε / 4 := by dsimp only [δ]; field_simp)
    have ht2 := hN₂ k (((le_max_right N₁ N₂).trans (le_max_right _ _)).trans hk) j
      (((le_max_right N₁ N₂).trans (le_max_right _ _)).trans hj)
    have hsub_fn : (fun x ↦ f_seq (σ k) x - f_seq (σ j) x) = f_seq (σ k) - f_seq (σ j) := rfl
    rw [hsub_fn] at hsum
    rw [dist_eq_norm]
    linarith
  let w_flat : ℕ → Wkp volume W_flat s 2 := fun k ↦ Wkp.compL hΦ_cov hs_top (w_amb k)
  refine Dir2Seq.of_w2s_c1 hMf _hCf hg_cd hg_b1 hg_c1 w_flat ?_ ?_
    ((Wkp.compL hΦ_cov hs_top).uniformContinuous.comp_cauchySeq hw_cau)
  · intro k
    filter_upwards [Wkp.value_compL_ae hΦ_cov hs_top (w_amb k), hΦ_cov.ae_comp (hw_ae k)]
      with z h1 h2
    exact h1.trans h2
  · intro k
    calc ‖w_flat k‖ ≤ Wkp.compLBound s 2 L_Φ c_Φ * ‖w_amb k‖ :=
          Wkp.norm_compL_le hΦ_cov hs_top (w_amb k)
      _ ≤ Wkp.compLBound s 2 L_Φ c_Φ * (2 * M₁ * vWa + C₂) :=
          mul_le_mul_of_nonneg_left (hw_norm k) (Wkp.compLBound_nonneg s 2 L_Φ hΦ_cov.pos)
      _ ≤ C_f := hCf_ge

end Pullback

end TauCeti.PDE

end
