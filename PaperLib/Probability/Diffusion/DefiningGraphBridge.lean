/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import PaperLib.Analysis.ParabolicEllipticSchauder.ReflectedCoeffs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Defining-Function to $C^{2,\alpha}$ Graph-Chart and Conormal-Chart Bridge

This module proves the inverse boundary-regularity bridge from uniformly $C^{2,\alpha}$
defining-function boundaries (`TauCeti.PDE.HasCkHolderDefiningBoundary`) to uniformly $C^{2,\alpha}$
rotated graph-chart boundaries (`MeasureTheory.HasCkHolderBoundary`) and local conormal
boundary-flattening charts (`TauCeti.PDE.ConormalChart`) on arbitrary (possibly unbounded) open
Euclidean domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$, $\alpha \in (0, 1)$), together with
conormal normal-derivative, symmetrized test-function, and even $H^1$ pullback-reflection transfer.

## Main results

* `PaperLib.ProbabilityTheory.exists_hasCkHolderBoundary_of_defining`: uniform $C^{2,\alpha}$
  defining-function boundaries satisfy `MeasureTheory.HasCkHolderBoundary 2 α r₁ M₁ Ω` for uniform
  parameters $r_1 > 0$ and $M_1 > 0$.
* `PaperLib.ProbabilityTheory.exists_conormalChart_of_defining`: every boundary point of a uniform
  $C^{2,\alpha}$ defining-function domain in $\mathbb{R}^{m+1}$ admits a local `ConormalChart`.
* `PaperLib.ProbabilityTheory.normalDeriv_zero_on_conormalChart_frontier`: vanishing vertical
  derivative on $\{y_m = 0\}$ pushes forward along $\chi^{-1}$ to vanishing inward normal derivative
  on $\partial\Omega$.
* `PaperLib.ProbabilityTheory.exists_symmetrized_pushforward_cpt`: compactly supported $C^2_c$
  pushforward of a symmetrized test function $\varphi + \varphi \circ \rho_m$ across $\chi$.
* `PaperLib.ProbabilityTheory.exists_evenReflected_sob_unbounded`: even $H^1$ pullback-reflection of
  any $u \in H^1(\Omega)$ across a local conormal chart on an arbitrary open domain $\Omega$.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, Berlin, reprint of the 1998 edition, 2001.
* D. W. Stroock and S. R. S. Varadhan, *Diffusion processes with boundary conditions*, Comm. Pure
  Appl. Math. **24** (1971), 147–225.

## Tags

defining function, boundary graph chart, conormal chart, implicit function theorem, Hölder boundary
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open _root_.ProbabilityTheory TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

namespace PaperLib.ProbabilityTheory

section DefiningToChartBridge

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev eM (m : ℕ) : Euc (m + 1) := EuclideanSpace.single (Fin.last m) (1 : ℝ)

private lemma smul_bound_holder_on {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {S : Set E} {c : E → ℝ} {v : E → V} {Mc Kc Mv Kv α : ℝ} (hMc : 0 ≤ Mc) (hc_bd :
  ∀ x ∈ S, |c x| ≤ Mc) (hc_h : ∀ x ∈ S, ∀ y ∈ S, ‖c x - c y‖ ≤ Kc * ‖x - y‖ ^ α) (hv_bd : ∀ x ∈ S,
  ‖v x‖ ≤ Mv) (hv_h : ∀ x ∈ S, ∀ y ∈ S, ‖v x - v y‖ ≤ Kv * ‖x - y‖ ^ α) : (∀ x ∈ S, ‖c x • v x‖ ≤
  Mc * Mv) ∧ (∀ x ∈ S, ∀ y ∈ S, ‖c x • v x - c y • v y‖ ≤ (Kc * Mv + Mc * Kv) * ‖x - y‖ ^ α) := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hc_bd x hx) (hv_bd x hx) (norm_nonneg _) hMc
  · have hsplit : c x • v x - c y • v y = (c x - c y) • v x + c y • (v x - v y) := by
      rw [sub_smul, smul_sub]; abel
    rw [hsplit]
    calc ‖(c x - c y) • v x + c y • (v x - v y)‖ ≤ ‖(c x - c y) • v x‖ + ‖c y • (v x - v y)‖ :=
        norm_add_le _ _
      _ = ‖c x - c y‖ * ‖v x‖ + ‖c y‖ * ‖v x - v y‖ := by rw [norm_smul, norm_smul]
      _ ≤ (Kc * ‖x - y‖ ^ α) * Mv + Mc * (Kv * ‖x - y‖ ^ α) := add_le_add (mul_le_mul (hc_h x hx y
        hy) (hv_bd x hx) (norm_nonneg _) ((norm_nonneg _).trans (hc_h x hx y hy))) (mul_le_mul
        (by rw [Real.norm_eq_abs]; exact hc_bd y hy) (hv_h x hx y hy) (norm_nonneg _) hMc)
      _ = (Kc * Mv + Mc * Kv) * ‖x - y‖ ^ α := by ring

private lemma smulRight_bound_holder_on {E U W : Type*} [NormedAddCommGroup E] [NormedAddCommGroup
  U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Set E} {ℓ : E → (U →L[ℝ] ℝ)}
  {v : E → W} {Mℓ Kℓ Mv Kv α : ℝ} (hMℓ : 0 ≤ Mℓ) (hℓ_bd : ∀ x ∈ S, ‖ℓ x‖ ≤ Mℓ) (hℓ_h : ∀ x ∈ S, ∀ y
  ∈ S, ‖ℓ x - ℓ y‖ ≤ Kℓ * ‖x - y‖ ^ α) (hv_bd : ∀ x ∈ S, ‖v x‖ ≤ Mv) (hv_h : ∀ x ∈ S, ∀ y ∈ S, ‖v x
  - v y‖ ≤ Kv * ‖x - y‖ ^ α) : (∀ x ∈ S, ‖(ℓ x).smulRight (v x)‖ ≤ Mℓ * Mv) ∧ (∀ x ∈ S, ∀ y ∈ S,
  ‖(ℓ x).smulRight (v x) - (ℓ y).smulRight (v y)‖ ≤ (Kℓ * Mv + Mℓ * Kv) * ‖x - y‖ ^ α) := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (hℓ_bd x hx) (hv_bd x hx) (norm_nonneg _) hMℓ
  · have hsplit : (ℓ x).smulRight (v x) - (ℓ y).smulRight (v y) =
        (ℓ x - ℓ y).smulRight (v x) + (ℓ y).smulRight (v x - v y) := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply, sub_smul, smul_sub]
      abel
    rw [hsplit]
    calc ‖(ℓ x - ℓ y).smulRight (v x) + (ℓ y).smulRight (v x - v y)‖ ≤ ‖(ℓ x - ℓ y).smulRight (v
        x)‖ + ‖(ℓ y).smulRight (v x - v y)‖ := norm_add_le _ _
      _ = ‖ℓ x - ℓ y‖ * ‖v x‖ + ‖ℓ y‖ * ‖v x - v y‖ := by
          rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ (Kℓ * ‖x - y‖ ^ α) * Mv + Mℓ * (Kv * ‖x - y‖ ^ α) := add_le_add (mul_le_mul (hℓ_h x hx y
        hy) (hv_bd x hx) (norm_nonneg _) ((norm_nonneg _).trans (hℓ_h x hx y hy))) (mul_le_mul
        (hℓ_bd y hy) (hv_h x hx y hy) (norm_nonneg _) hMℓ)
      _ = (Kℓ * Mv + Mℓ * Kv) * ‖x - y‖ ^ α := by ring

private lemma holder_on_small_ball_of_lip {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup
  F] {R K α : ℝ} (hR : R ≤ 1 / 2) (hK : 0 ≤ K) (hα : 0 ≤ α ∧ α ≤ 1) {f : E → F} (hlip : ∀ x ∈ ball
  (0 : E) R, ∀ y ∈ ball (0 : E) R, ‖f x - f y‖ ≤ K * ‖x - y‖) : ∀ x ∈ ball (0 : E) R, ∀ y ∈ ball (0
  : E) R, ‖f x - f y‖ ≤ K * ‖x - y‖ ^ α := by
  intro x hx y hy
  have hle1 : ‖x - y‖ ≤ 1 := by
    rw [mem_ball_zero_iff] at hx hy
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 1 := by linarith
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
    subst hxy; rw [sub_self, sub_self, norm_zero, norm_zero]
    exact mul_nonneg hK (Real.rpow_nonneg le_rfl α)
  · calc ‖f x - f y‖ ≤ K * ‖x - y‖ := hlip x hx y hy
      _ = K * ‖x - y‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ K * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hpos hle1
        hα.2) hK

private lemma holder_global_of_ball_zero_out {E F : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] {r₁ r₂ : ℝ} (M K : ℝ) {α : ℝ} (hr : r₁ < r₂) (hM : 0 ≤ M) (hK : 0 ≤ K)
  (hα0 : 0 ≤ α) {g : E → F} (hzero : ∀ x, x ∉ closedBall (0 : E) r₁ → g x = 0) (hbd : ∀ x ∈ ball (0
  : E) r₂, ‖g x‖ ≤ M) (hhold : ∀ x ∈ ball (0 : E) r₂, ∀ y ∈ ball (0 : E) r₂, ‖g x - g y‖ ≤ K * ‖x -
  y‖ ^ α) : (∀ x, ‖g x‖ ≤ M) ∧ (∀ x y, ‖g x - g y‖ ≤ max K (2 * M * (r₂ - r₁)⁻¹ ^ α) * ‖x - y‖ ^ α)
  := by
  have hgap : 0 < r₂ - r₁ := sub_pos.mpr hr
  have hbd_all : ∀ x, ‖g x‖ ≤ M := fun x ↦ by
    by_cases hx : x ∈ ball (0 : E) r₂
    · exact hbd x hx
    · rw [hzero x (fun hm ↦ hx (closedBall_subset_ball hr hm)), norm_zero]; exact hM
  have hfar : ∀ {x y : E}, r₂ - r₁ ≤ ‖x - y‖ → ‖g x - g y‖ ≤ max K (2 * M * (r₂ - r₁)⁻¹ ^ α) * ‖x -
    y‖ ^ α := fun {x y} hdist ↦ by
    have h1 : 1 ≤ (r₂ - r₁)⁻¹ * ‖x - y‖ := (le_inv_mul_iff₀ hgap).mpr (by linarith)
    have hpow : 1 ≤ (r₂ - r₁)⁻¹ ^ α * ‖x - y‖ ^ α := by
      rw [← Real.mul_rpow (inv_nonneg.mpr hgap.le) (norm_nonneg _)]; exact Real.one_le_rpow h1 hα0
    calc ‖g x - g y‖ ≤ ‖g x‖ + ‖g y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hbd_all x) (hbd_all y)
      _ = 2 * M * 1 := by ring
      _ ≤ 2 * M * ((r₂ - r₁)⁻¹ ^ α * ‖x - y‖ ^ α) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 * M * (r₂ - r₁)⁻¹ ^ α) * ‖x - y‖ ^ α := by ring
      _ ≤ max K (2 * M * (r₂ - r₁)⁻¹ ^ α) * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_right (le_max_right
        _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hout : ∀ {a b : E}, a ∉ ball (0 : E) r₂ → ‖g a - g b‖ ≤ max K (2 * M * (r₂ - r₁)⁻¹ ^ α) * ‖a
    - b‖ ^ α := fun {a b} ha ↦ by
    have ha1 : a ∉ closedBall (0 : E) r₁ := fun hm ↦ ha (closedBall_subset_ball hr hm)
    by_cases hb1 : b ∈ closedBall (0 : E) r₁
    · refine hfar ?_
      rw [mem_closedBall_zero_iff] at hb1; rw [mem_ball_zero_iff, not_lt] at ha
      linarith [(show ‖a‖ = ‖b + (a - b)‖ by congr 1; abel).trans_le (norm_add_le _ _)]
    · rw [hzero a ha1, hzero b hb1, sub_self, norm_zero]
      exact mul_nonneg (le_trans hK (le_max_left _ _)) (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨hbd_all, fun x y ↦ ?_⟩
  by_cases hx : x ∈ ball (0 : E) r₂
  · by_cases hy : y ∈ ball (0 : E) r₂
    · exact (hhold x hx y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
    · rw [norm_sub_rev, norm_sub_rev x y]; exact hout hy
  · exact hout hx

private def splitJoinZeroCLM (m : ℕ) : Euc m →L[ℝ] Euc (m + 1) := LinearMap.mkContinuous
    { toFun := fun y' ↦ @euclideanSplitJoin (m + 1) y' 0
      map_add' := fun a b ↦ by
        ext i; simp only [PiLp.add_apply, euclideanSplitJoin_apply]; split_ifs <;> simp
      map_smul' := fun r a ↦ by
        ext i; simp only [PiLp.smul_apply, euclideanSplitJoin_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp }
    1 fun y' ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclideanSplitJoin (Nat.succ_pos m)
        y' 0]
      linarith

private lemma norm_splitJoinZeroCLM_le (m : ℕ) : ‖splitJoinZeroCLM m‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma splitJoin_eq_add_smul_eLast (m : ℕ) (y' : Euc m) (t : ℝ) : @euclideanSplitJoin (m +
  1) y' t = splitJoinZeroCLM m y' + t • eM m := by
  ext i
  rcases eq_or_ne i (Fin.last m) with rfl | hne
  · simp [splitJoinZeroCLM, euclideanSplitJoin_apply]
  · have hlt : i.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h ↦ hne (Fin.ext h))
    simp [splitJoinZeroCLM, euclideanSplitJoin_apply, hlt, hne]

private lemma inner_single_last_eq_verticalCoord (m : ℕ) (v : Euc (m + 1)) : ⟪eM m, v⟫_ℝ =
  verticalCoord v := by
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul,
    verticalCoord_apply_of_pos (Nat.succ_pos m)]
  rfl

private lemma exists_smooth_cutoff_fin (m : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ (η : Euc m
  → ℝ) (Bη : ℝ), ContDiff ℝ ∞ η ∧ 1 ≤ Bη ∧ (∀ y', 0 ≤ η y' ∧ η y' ≤ 1) ∧ (∀ y' ∈ closedBall (0 :
  Euc m) a, η y' = 1) ∧ (∀ y', y' ∉ closedBall (0 : Euc m) b → η y' = 0) ∧ (∀ y', ‖fderiv ℝ η y'‖ ≤
  Bη) ∧ (∀ y', ‖fderiv ℝ (fderiv ℝ η) y'‖ ≤ Bη) ∧ (∀ x y, ‖fderiv ℝ η x - fderiv ℝ η y‖ ≤ Bη * ‖x -
  y‖) ∧ (∀ x y, ‖fderiv ℝ (fderiv ℝ η) x - fderiv ℝ (fderiv ℝ η) y‖ ≤ Bη * ‖x - y‖) := by
  let η_b : ContDiffBump (0 : Euc m) :=
    { rIn := a, rOut := b, rIn_pos := ha, rIn_lt_rOut := hab }
  let η : Euc m → ℝ := η_b
  have hη_cd : ContDiff ℝ ∞ η := η_b.contDiff
  have hη_one : ∀ y' ∈ closedBall (0 : Euc m) a, η y' = 1 := fun _ hy' ↦ η_b.one_of_mem_closedBall
    hy'
  have hη_zero : ∀ y', y' ∉ closedBall (0 : Euc m) b → η y' = 0 := fun y' hy' ↦
    image_eq_zero_of_notMem_tsupport (by dsimp only [η]; rwa [η_b.tsupport_eq])
  have hη_cpt : HasCompactSupport η := η_b.hasCompactSupport
  have hfd1_cd : ContDiff ℝ 2 (fderiv ℝ η) := hη_cd.fderiv_right (m := 2) (by simp)
  have hfd2_cd : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ η)) := (hη_cd.fderiv_right (m := ∞) (by simp)
    ).fderiv_right (m := 1) (by simp)
  have hfd1_cpt : HasCompactSupport (fderiv ℝ η) := hη_cpt.fderiv ℝ
  have hfd2_cpt : HasCompactSupport (fderiv ℝ (fderiv ℝ η)) := hfd1_cpt.fderiv ℝ
  obtain ⟨B1, hB1⟩ := hfd1_cpt.exists_bound_of_continuous hfd1_cd.continuous
  obtain ⟨B2, hB2⟩ := hfd2_cpt.exists_bound_of_continuous hfd2_cd.continuous
  obtain ⟨B3, hB3⟩ := (hfd2_cpt.fderiv ℝ).exists_bound_of_continuous (hfd2_cd.continuous_fderiv
    one_ne_zero)
  let Bη : ℝ := max 1 (max B1 (max B2 B3))
  have hB1_le : ∀ y', ‖fderiv ℝ η y'‖ ≤ Bη := fun y' ↦ (hB1 y').trans ((le_max_left _ _).trans
    (le_max_right _ _))
  have hB2_le : ∀ y', ‖fderiv ℝ (fderiv ℝ η) y'‖ ≤ Bη := fun y' ↦ (hB2 y').trans (((le_max_left _
    _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hB3_le : ∀ y', ‖fderiv ℝ (fderiv ℝ (fderiv ℝ η)) y'‖ ≤ Bη := fun y' ↦ (hB3 y').trans
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  refine ⟨η, Bη, hη_cd, le_max_left _ _, fun _ ↦ ⟨η_b.nonneg, η_b.le_one⟩, hη_one, hη_zero, hB1_le,
    hB2_le, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hfd1_cd.of_le one_le_two).differentiable one_ne_zero z)
      (fun z _ ↦ hB2_le z) (mem_univ y) (mem_univ x)
  · exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hfd2_cd.differentiable one_ne_zero z)
      (fun z _ ↦ hB3_le z) (mem_univ y) (mem_univ x)

private lemma exists_implicit_root_c2 {m : ℕ} {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 / 8) {F
  : Euc (m + 1) → ℝ} (hF_cd : ContDiff ℝ 2 F) (hF0 : F 0 = 0) (hF_em_ge : ∀ y ∈ ball (0 : Euc (m +
  1)) (3 * δ₁), 5 / 8 ≤ fderiv ℝ F y (eM m)) (hF_J₀_le : ∀ y ∈ ball (0 : Euc (m + 1)) (3 * δ₁),
  ‖(fderiv ℝ F y).comp (splitJoinZeroCLM m)‖ ≤ 3 / 8) : ∃ ψ₀ : Euc m → ℝ, ψ₀ 0 = 0 ∧ ContDiffOn ℝ 2
  ψ₀ (ball 0 (2 * δ₁)) ∧ (∀ y' ∈ ball (0 : Euc m) (2 * δ₁),
        |ψ₀ y'| ≤ 1 ∧
          splitJoinZeroCLM m y' + ψ₀ y' • eM m ∈ ball (0 : Euc (m + 1)) (3 * δ₁)) ∧
      (∀ {y' : Euc m} {t : ℝ}, ‖y'‖ < 2 * δ₁ → t ∈ Icc (-(2 * δ₁)) (2 * δ₁) → (F (splitJoinZeroCLM
        m y' + t • eM m) = 0 ↔ t = ψ₀ y') ∧ (0 < F (splitJoinZeroCLM m y' + t • eM m) ↔ ψ₀ y' < t))
        ∧
      (∀ y' ∈ ball (0 : Euc m) (2 * δ₁), fderiv ℝ ψ₀ y' = (-(fderiv ℝ F (splitJoinZeroCLM m y' + ψ₀
        y' • eM m) (eM m))⁻¹) • ((fderiv ℝ F (splitJoinZeroCLM m y' + ψ₀ y' • eM m)).comp
        (splitJoinZeroCLM m))) := by
  let e_m : Euc (m + 1) := eM m
  let J₀ : Euc m →L[ℝ] Euc (m + 1) := splitJoinZeroCLM m
  have hmem_3δ₁ : ∀ {y' : Euc m} {t : ℝ}, ‖y'‖ < 2 * δ₁ → |t| ≤ 2 * δ₁ → J₀ y' + t • e_m ∈ ball (0
    : Euc (m + 1)) (3 * δ₁) := fun {y' t} hy' ht ↦ by
    rw [mem_ball_zero_iff, ← splitJoin_eq_add_smul_eLast m y' t, ← sq_lt_sq₀ (norm_nonneg _)
      (by positivity) , norm_sq_euclideanSplitJoin (Nat.succ_pos m)]
    have h1 : ‖y'‖ ^ 2 < (2 * δ₁) ^ 2 := (sq_lt_sq₀ (norm_nonneg _) (by positivity) ).mpr hy'
    have h2 : t ^ 2 ≤ (2 * δ₁) ^ 2 := by
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ht
    nlinarith
  have hh_anti : ∀ y' : Euc m, ‖y'‖ < 2 * δ₁ → AntitoneOn (fun t ↦ (5 / 8 : ℝ) * t - F (J₀ y' + t •
    e_m)) (Icc (-(2 * δ₁)) (2 * δ₁)) := fun y' hy' ↦ by
      have hh_d : ∀ t, HasDerivAt (fun s ↦ (5 / 8 : ℝ) * s - F (J₀ y' + s • e_m)) ((5 / 8 : ℝ) -
        fderiv ℝ F (J₀ y' + t • e_m) e_m) t := fun t ↦ (((hasDerivAt_id t).const_mul (5 / 8 :
        ℝ)).congr_deriv (mul_one _)).sub ((hF_cd.differentiable (by norm_num)
        _).hasFDerivAt.comp_hasDerivAt t
            (by simpa using ((hasDerivAt_id t).smul_const e_m).const_add (J₀ y')))
      exact antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ ↦ (hh_d
        t).continuousAt.continuousWithinAt) (fun t _ ↦ (hh_d
        t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hh_d t).deriv]
          linarith [hF_em_ge _ (hmem_3δ₁ hy' (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))]
  have hg_strictMono : ∀ y' : Euc m, ‖y'‖ < 2 * δ₁ → StrictMonoOn (fun t ↦ F (J₀ y' + t • e_m))
    (Icc (-(2 * δ₁)) (2 * δ₁)) := fun y' hy' a ha b hb hab ↦ by
      have h := hh_anti y' hy' ha hb hab.le; dsimp only at h; linarith
  have hroot_ex : ∀ y' : Euc m, ‖y'‖ < 2 * δ₁ → ∃ t ∈ Ioo (-(2 * δ₁)) (2 * δ₁), F (J₀ y' + t • e_m)
    = 0 := fun y' hy' ↦ by
    have hF_y0 : |F (J₀ y')| ≤ 3 / 4 * δ₁ := by
      let γ₀ : Euc m → ℝ := fun w' ↦ F (J₀ w')
      have hγ₀_diff : ∀ w' ∈ ball (0 : Euc m) (2 * δ₁), HasFDerivAt γ₀ ((fderiv ℝ F (J₀ w')).comp
        J₀) w' := fun w' _ ↦ (hF_cd.differentiable (by norm_num) _).hasFDerivAt.comp w'
        J₀.hasFDerivAt
      have hmvt := (convex_ball (0 : Euc m) (2 * δ₁)).norm_image_sub_le_of_norm_fderiv_le (fun w'
        hw' ↦ (hγ₀_diff w' hw').differentiableAt) (fun w' hw' ↦ by
          rw [(hγ₀_diff w' hw').fderiv]
          exact hF_J₀_le (J₀ w') (by
            simpa using hmem_3δ₁ (t := 0) (mem_ball_zero_iff.mp hw') (by rw [abs_zero]; positivity)
              ))
        (mem_ball_self (by positivity)) (mem_ball_zero_iff.mpr hy')
      have hγ00 : γ₀ 0 = 0 := by simp [γ₀, hF0]
      rw [hγ00, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt; exact hmvt.trans (by linarith)
    let g_line : ℝ → ℝ := fun t ↦ F (J₀ y' + t • e_m)
    have h0_mem : (0 : ℝ) ∈ Icc (-(2 * δ₁)) (2 * δ₁) := ⟨by linarith, by linarith⟩
    have h_pos_end := hh_anti y' hy' h0_mem ⟨by linarith, le_rfl⟩ (by linarith)
    have h_neg_end := hh_anti y' hy' ⟨le_rfl, by linarith⟩ h0_mem (by linarith)
    dsimp only at h_pos_end h_neg_end
    rw [zero_smul, add_zero, mul_zero, zero_sub] at h_pos_end h_neg_end
    have hg_hi : 0 < g_line (2 * δ₁) := by dsimp only [g_line]; linarith [(abs_le.mp hF_y0).1]
    have hg_lo : g_line (-(2 * δ₁)) < 0 := by dsimp only [g_line]; linarith [(abs_le.mp hF_y0).2]
    have hg_cont : Continuous g_line :=
      hF_cd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    rcases intermediate_value_Icc (by linarith) hg_cont.continuousOn ⟨hg_lo.le, hg_hi.le⟩ with
      ⟨t, ht_Icc, hgt0⟩
    exact ⟨t, ⟨lt_of_le_of_ne ht_Icc.1 (by rintro rfl; linarith),
      lt_of_le_of_ne ht_Icc.2 (by rintro rfl; linarith)⟩, hgt0⟩
  classical
  let ψ₀ : Euc m → ℝ := fun y' ↦ if hy' : ‖y'‖ < 2 * δ₁ then (hroot_ex y' hy').choose else 0
  have hψ₀_spec : ∀ {y' : Euc m}, ‖y'‖ < 2 * δ₁ → ψ₀ y' ∈ Ioo (-(2 * δ₁)) (2 * δ₁) ∧ F (J₀ y' + ψ₀
    y' • e_m) = 0 := fun {y'} hy' ↦ by
    simpa only [ψ₀, dite_eq_left hy'] using (hroot_ex y' hy').choose_spec
  have hψ₀_char : ∀ {y' : Euc m} {t : ℝ}, ‖y'‖ < 2 * δ₁ → t ∈ Icc (-(2 * δ₁)) (2 * δ₁) → (F (J₀ y'
    + t • e_m) = 0 ↔ t = ψ₀ y') ∧ (0 < F (J₀ y' + t • e_m) ↔ ψ₀ y' < t) := fun {y' t} hy' ht ↦ by
    obtain ⟨hψ_mem, hψ_zero⟩ := hψ₀_spec hy'
    refine ⟨⟨fun ht0 ↦ (hg_strictMono y' hy').injOn ht (Ioo_subset_Icc_self hψ_mem) (ht0.trans
      hψ_zero.symm), fun hteq ↦ hteq ▸ hψ_zero⟩, ?_⟩
    rw [← hψ_zero]; exact (hg_strictMono y' hy').lt_iff_lt (Ioo_subset_Icc_self hψ_mem) ht
  have hψ₀_zero : ψ₀ 0 = 0 := by
    symm
    exact ((hψ₀_char (by simpa using mul_pos two_pos hδ₁_pos)
      ⟨by linarith, by linarith⟩).1).mp (by simp [hF0])
  let F_prod : Euc m × ℝ → ℝ := fun p ↦ F (J₀ p.1 + p.2 • e_m)
  have hF_prod_cd : ContDiff ℝ 2 F_prod := hF_cd.comp ((J₀.contDiff.comp contDiff_fst).add
    (contDiff_snd.smul contDiff_const))
  have hψ₀_cd2 : ContDiffOn ℝ 2 ψ₀ (ball (0 : Euc m) (2 * δ₁)) := by
    intro y'₀ hy'₀
    have hy'₀_lt : ‖y'₀‖ < 2 * δ₁ := by simpa [mem_ball_zero_iff] using hy'₀
    obtain ⟨ht₀_mem, ht₀_zero⟩ := hψ₀_spec hy'₀_lt; let p₀ : Euc m × ℝ := (y'₀, ψ₀ y'₀)
    have hp₀_3δ₁ : J₀ p₀.1 + p₀.2 • e_m ∈ ball (0 : Euc (m + 1)) (3 * δ₁) := hmem_3δ₁ hy'₀_lt
      (abs_le.mpr ⟨ht₀_mem.1.le, ht₀_mem.2.le⟩)
    let c₀ : ℝ := fderiv ℝ F (J₀ p₀.1 + p₀.2 • e_m) e_m
    have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (by norm_num) (hF_em_ge _ hp₀_3δ₁)
    have hfd_prod : HasFDerivAt F_prod (((fderiv ℝ F (J₀ p₀.1 + p₀.2 • e_m)).comp J₀).comp
      (ContinuousLinearMap.fst ℝ (Euc m) ℝ) + c₀ • ContinuousLinearMap.snd ℝ (Euc m) ℝ) p₀ := by
      have h1 : HasFDerivAt (fun p : Euc m × ℝ ↦ J₀ p.1 + p.2 • e_m) (J₀.comp
        (ContinuousLinearMap.fst ℝ (Euc m) ℝ) + (ContinuousLinearMap.snd ℝ (Euc m) ℝ).smulRight
        e_m) p₀ := (J₀.hasFDerivAt.comp p₀ (hasFDerivAt_fst (𝕜 := ℝ))).add ((hasFDerivAt_snd (𝕜 :=
        ℝ)).smul_const e_m)
      refine ((hF_cd.differentiable (by norm_num) _).hasFDerivAt.comp p₀ h1).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨u', s⟩ ↦ ?_
      dsimp only [c₀]; simp [mul_comm]
    have hcomp_inr : fderiv ℝ F_prod p₀ ∘L ContinuousLinearMap.inr ℝ (Euc m) ℝ = c₀ •
      ContinuousLinearMap.id ℝ ℝ := by
      rw [hfd_prod.fderiv]; exact ContinuousLinearMap.ext fun s ↦ by simp
    have hinv : (fderiv ℝ F_prod p₀ ∘L ContinuousLinearMap.inr ℝ (Euc m) ℝ).IsInvertible := by
      rw [hcomp_inr]
      exact ⟨(LinearEquiv.smulOfNeZero ℝ ℝ c₀ hc₀_pos.ne').toContinuousLinearEquiv,
        ContinuousLinearMap.ext fun s ↦ by simp⟩
    have hcd_at : ContDiffAt ℝ 2 F_prod p₀ := hF_prod_cd.contDiffAt
    let g_loc : Euc m → ℝ := hcd_at.implicitFunction (by norm_num) hinv
    have hg_cd2 : ContDiffAt ℝ 2 g_loc y'₀ := hcd_at.contDiffAt_implicitFunction (by norm_num) hinv
    have hg_self : g_loc y'₀ = ψ₀ y'₀ := hcd_at.implicitFunction_apply_self (by norm_num) hinv
    have hg_ev_zero : ∀ᶠ y' in 𝓝 y'₀, F_prod (y', g_loc y') = F_prod p₀ :=
      hcd_at.eventually_apply_implicitFunction (by norm_num) hinv
    have hg_in_Ioo : ∀ᶠ y' in 𝓝 y'₀, g_loc y' ∈ Ioo (-(2 * δ₁)) (2 * δ₁) :=
      hg_cd2.continuousAt.preimage_mem_nhds (by rw [hg_self]; exact isOpen_Ioo.mem_nhds ht₀_mem)
    have hev_eq : ψ₀ =ᶠ[𝓝 y'₀] g_loc := by
      filter_upwards [isOpen_ball.mem_nhds hy'₀, hg_in_Ioo, hg_ev_zero] with y' hy'_b hy'_Ioo hy'_z
      have hy'_lt : ‖y'‖ < 2 * δ₁ := by simpa [mem_ball_zero_iff] using hy'_b
      have hz0 : F (J₀ y' + g_loc y' • e_m) = 0 := by simpa only [F_prod, p₀, ht₀_zero] using hy'_z
      exact (((hψ₀_char hy'_lt (Ioo_subset_Icc_self hy'_Ioo)).1).mp hz0).symm
    exact (hg_cd2.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  refine ⟨ψ₀, hψ₀_zero, hψ₀_cd2, fun y' hy' ↦ ?_, hψ₀_char, fun y' hy' ↦ ?_⟩
  · have hy'_lt : ‖y'‖ < 2 * δ₁ := by simpa [mem_ball_zero_iff] using hy'
    obtain ⟨hψ_mem, _⟩ := hψ₀_spec hy'_lt
    have habs : |ψ₀ y'| ≤ 2 * δ₁ := abs_le.mpr ⟨hψ_mem.1.le, hψ_mem.2.le⟩
    exact ⟨habs.trans (by linarith), hmem_3δ₁ hy'_lt habs⟩
  · let G : Euc m → Euc (m + 1) := fun w' ↦ J₀ w' + ψ₀ w' • e_m
    have hy'_lt : ‖y'‖ < 2 * δ₁ := by simpa [mem_ball_zero_iff] using hy'
    obtain ⟨hψ_mem, _⟩ := hψ₀_spec hy'_lt
    have hGy : G y' ∈ ball (0 : Euc (m + 1)) (3 * δ₁) := hmem_3δ₁ hy'_lt (abs_le.mpr ⟨hψ_mem.1.le,
      hψ_mem.2.le⟩)
    have hdG : HasFDerivAt G (J₀ + (fderiv ℝ ψ₀ y').smulRight e_m) y' := by
      have hdψ := ((hψ₀_cd2.of_le one_le_two).differentiableOn one_ne_zero y' hy'
        |>.differentiableAt (isOpen_ball.mem_nhds hy')).hasFDerivAt
      exact J₀.hasFDerivAt.add (hdψ.smul_const e_m)
    have hcomp_zero : (F ∘ G) =ᶠ[𝓝 y'] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hy'] with w' hw'
      exact (hψ₀_spec (by simpa [mem_ball_zero_iff] using hw')).2
    have hdFG : HasFDerivAt (F ∘ G) ((fderiv ℝ F (G y')).comp (J₀ + (fderiv ℝ ψ₀ y').smulRight
      e_m)) y' := (hF_cd.differentiable (by norm_num) (G y')).hasFDerivAt.comp y' hdG
    have hzero_clm : (fderiv ℝ F (G y')).comp (J₀ + (fderiv ℝ ψ₀ y').smulRight e_m) = 0 :=
      hdFG.fderiv.symm.trans (hcomp_zero.fderiv_eq.trans (by simp) )
    have hu_pos : 0 < fderiv ℝ F (G y') e_m := lt_of_lt_of_le (by norm_num) (hF_em_ge (G y') hGy)
    refine ContinuousLinearMap.ext fun v' ↦ ?_
    have happ := congrArg (fun L : Euc m →L[ℝ] ℝ ↦ L v') hzero_clm
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      zero_apply, map_add, map_smul, smul_eq_mul] at happ
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    change fderiv ℝ ψ₀ y' v' = -(fderiv ℝ F (G y') e_m)⁻¹ * (fderiv ℝ F (G y')) (J₀ v')
    calc fderiv ℝ ψ₀ y' v' = -((fderiv ℝ F (G y')) (J₀ v')) / fderiv ℝ F (G y') e_m := by
          rw [eq_div_iff hu_pos.ne']; linarith
      _ = -(fderiv ℝ F (G y') e_m)⁻¹ * (fderiv ℝ F (G y')) (J₀ v') := by ring

private lemma implicit_root_c2_jet_bounds {m : ℕ} {δ₁ M₀ : ℝ} (hM₀_one : 1 ≤ M₀) {F : Euc (m + 1) →
  ℝ} (hF_cd : ContDiff ℝ 2 F) (hF_em_ge : ∀ y ∈ ball (0 : Euc (m + 1)) (3 * δ₁), 5 / 8 ≤ fderiv ℝ F
  y (eM m)) (hF_J₀_le : ∀ y ∈ ball (0 : Euc (m + 1)) (3 * δ₁), ‖(fderiv ℝ F y).comp
  (splitJoinZeroCLM m)‖ ≤ 3 / 8) (hF_fd2_bd : ∀ y ∈ ball (0 : Euc (m + 1)) (3 * δ₁), ‖fderiv ℝ
  (fderiv ℝ F) y‖ ≤ M₀) {ψ₀ : Euc m → ℝ} (hψ₀_cd2 : ContDiffOn ℝ 2 ψ₀ (ball 0 (2 * δ₁))) (hG_mem :
  ∀ y' ∈ ball (0 : Euc m) (2 * δ₁), splitJoinZeroCLM m y' + ψ₀ y' • eM m ∈ ball (0 : Euc (m + 1))
  (3 * δ₁)) (hψ₀_fd_eq : ∀ y' ∈ ball (0 : Euc m) (2 * δ₁), fderiv ℝ ψ₀ y' = (-(fderiv ℝ F
  (splitJoinZeroCLM m y' + ψ₀ y' • eM m) (eM m))⁻¹) • ((fderiv ℝ F (splitJoinZeroCLM m y' + ψ₀ y' •
  eM m)).comp (splitJoinZeroCLM m))) :
    let e_m : Euc (m + 1) := eM m
    let J₀ : Euc m →L[ℝ] Euc (m + 1) := splitJoinZeroCLM m
    let G : Euc m → Euc (m + 1) := fun y' ↦ J₀ y' + ψ₀ y' • e_m
    (∀ y' ∈ ball (0 : Euc m) (2 * δ₁), HasFDerivAt G (J₀ + (fderiv ℝ ψ₀ y').smulRight e_m) y') ∧
    (∀ y' ∈ ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ ψ₀ y'‖ ≤ 1) ∧
    (∀ y' ∈ ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ G y'‖ ≤ 2) ∧
    (∀ a ∈ ball (0 : Euc m) (2 * δ₁), ∀ b ∈ ball (0 : Euc m) (2 * δ₁), ‖G a - G b‖ ≤ 2 * ‖a - b‖) ∧
    (∀ a ∈ ball (0 : Euc m) (2 * δ₁), ∀ b ∈ ball (0 : Euc m) (2 * δ₁), ‖ψ₀ a - ψ₀ b‖ ≤ 1 * ‖a - b‖)
      ∧
    (∀ y' ∈ ball (0 : Euc m) (2 * δ₁), fderiv ℝ (fderiv ℝ ψ₀) y' = (-(fderiv ℝ F (G y') e_m)⁻¹) •
      (((ContinuousLinearMap.compL ℝ (Euc m) (Euc (m + 1)) ℝ).flip J₀).comp ((fderiv ℝ (fderiv ℝ F)
      (G y')).comp (fderiv ℝ G y'))) + (((fderiv ℝ F (G y') e_m ^ 2)⁻¹ •
      ((ContinuousLinearMap.apply ℝ ℝ e_m).comp ((fderiv ℝ (fderiv ℝ F) (G y')).comp (fderiv ℝ G
      y')))).smulRight ((fderiv ℝ F (G y')).comp J₀))) ∧
    (∀ y' ∈ ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ (fderiv ℝ ψ₀) y'‖ ≤ 10 * M₀) ∧
    (∀ a ∈ ball (0 : Euc m) (2 * δ₁), ∀ b ∈ ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ ψ₀ a - fderiv ℝ ψ₀
      b‖ ≤ (10 * M₀) * ‖a - b‖) := by
  intro e_m J₀ G
  have hem_norm : ‖e_m‖ = 1 := by simp [e_m, PiLp.norm_single]
  have hJ₀_norm : ‖J₀‖ ≤ 1 := norm_splitJoinZeroCLM_le m
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_one
  have hG_hasFDeriv : ∀ y' ∈ ball (0 : Euc m) (2 * δ₁), HasFDerivAt G (J₀ + (fderiv ℝ ψ₀
    y').smulRight e_m) y' := fun y' hy' ↦ by
    have hdψ := ((hψ₀_cd2.of_le one_le_two).differentiableOn one_ne_zero y' hy'
      |>.differentiableAt (isOpen_ball.mem_nhds hy')).hasFDerivAt
    exact J₀.hasFDerivAt.add (hdψ.smul_const e_m)
  let u_den : Euc m → ℝ := fun y' ↦ fderiv ℝ F (G y') e_m
  let s_sc : Euc m → ℝ := fun y' ↦ -(u_den y')⁻¹
  let L_num : Euc m → (Euc m →L[ℝ] ℝ) := fun y' ↦ (fderiv ℝ F (G y')).comp J₀
  have hψ₀_fd_bd : ∀ y' ∈ ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ ψ₀ y'‖ ≤ 1 := fun y' hy' ↦ by
    rw [hψ₀_fd_eq y' hy', norm_smul, Real.norm_eq_abs]
    have hu_ge : 5 / 8 ≤ u_den y' := hF_em_ge (G y') (hG_mem y' hy')
    have hs_le : |s_sc y'| ≤ 8 / 5 := by
      dsimp only [s_sc]; rw [abs_neg, abs_inv, abs_of_pos (by linarith)]
      exact ((inv_le_inv₀ (by linarith) (by norm_num)).mpr hu_ge).trans (by norm_num)
    have hL_le : ‖L_num y'‖ ≤ 3 / 8 := hF_J₀_le (G y') (hG_mem y' hy')
    exact (mul_le_mul hs_le hL_le (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hG_fd_bd : ∀ y' ∈ ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ G y'‖ ≤ 2 := fun y' hy' ↦ by
    rw [(hG_hasFDeriv y' hy').fderiv]
    refine (norm_add_le _ _).trans ((add_le_add hJ₀_norm (ContinuousLinearMap.norm_smulRight_apply
      _ _).le).trans ?_)
    rw [hem_norm, mul_one]; linarith [hψ₀_fd_bd y' hy']
  have hG_lip : ∀ a ∈ ball (0 : Euc m) (2 * δ₁), ∀ b ∈ ball (0 : Euc m) (2 * δ₁), ‖G a - G b‖ ≤ 2 *
    ‖a - b‖ := fun a ha b hb ↦ (convex_ball (0 : Euc m) (2 *
    δ₁)).norm_image_sub_le_of_norm_fderiv_le (fun w hw ↦ (hG_hasFDeriv w hw).differentiableAt)
    hG_fd_bd hb ha
  have hψ₀_lip : ∀ a ∈ ball (0 : Euc m) (2 * δ₁), ∀ b ∈ ball (0 : Euc m) (2 * δ₁), ‖ψ₀ a - ψ₀ b‖ ≤
    1 * ‖a - b‖ := fun a ha b hb ↦ (convex_ball (0 : Euc m) (2 *
    δ₁)).norm_image_sub_le_of_norm_fderiv_le (fun w hw ↦ ((hψ₀_cd2.of_le
    one_le_two).differentiableOn one_ne_zero w hw ).differentiableAt (isOpen_ball.mem_nhds hw))
    hψ₀_fd_bd hb ha
  let eval_em : (Euc (m + 1) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e_m
  let comp_J₀ : (Euc (m + 1) →L[ℝ] ℝ) →L[ℝ] (Euc m →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ (Euc m)
    (Euc (m + 1)) ℝ).flip J₀
  have heval_norm : ‖eval_em‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    simpa [eval_em, hem_norm, mul_one] using L.le_opNorm e_m
  have hcompJ₀_norm : ‖comp_J₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    simpa [comp_J₀, mul_one] using (ContinuousLinearMap.opNorm_comp_le L J₀).trans
      (mul_le_of_le_one_right (norm_nonneg L) hJ₀_norm)
  let D₂ : Euc m → (Euc m →L[ℝ] (Euc (m + 1) →L[ℝ] ℝ)) := fun y' ↦ (fderiv ℝ (fderiv ℝ F) (G
    y')).comp (fderiv ℝ G y')
  have hF_fd_diff : Differentiable ℝ (fderiv ℝ F) := (hF_cd.fderiv_right (m := 1) (le_rfl : (1 :
    WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  have hψ₀_fd2_eq : ∀ y' ∈ ball (0 : Euc m) (2 * δ₁), fderiv ℝ (fderiv ℝ ψ₀) y' = s_sc y' •
    (comp_J₀.comp (D₂ y')) + ((u_den y' ^ 2)⁻¹ • (eval_em.comp (D₂ y'))).smulRight (L_num y') :=
    fun y' hy' ↦ by
    have hev : fderiv ℝ ψ₀ =ᶠ[𝓝 y'] fun w' ↦ s_sc w' • L_num w' := Filter.eventually_of_mem
      (isOpen_ball.mem_nhds hy') fun w' hw' ↦ hψ₀_fd_eq w' hw'
    have hd_FF : HasFDerivAt (fun w' ↦ fderiv ℝ F (G w')) (D₂ y') y' := (hF_fd_diff
      _).hasFDerivAt.comp y' ((hG_hasFDeriv y' hy').congr_fderiv (hG_hasFDeriv y' hy').fderiv.symm)
    have hu_ne : u_den y' ≠ 0 := by linarith [hF_em_ge (G y') (hG_mem y' hy')]
    have hd_s : HasFDerivAt s_sc ((u_den y' ^ 2)⁻¹ • (eval_em.comp (D₂ y'))) y' :=
      (((HasDerivAt.inv (hasDerivAt_id (u_den y')) hu_ne).neg).comp_hasFDerivAt y'
      (eval_em.hasFDerivAt.comp y' hd_FF)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [div_eq_inv_mul])
    exact hev.fderiv_eq.trans (hd_s.smul (comp_J₀.hasFDerivAt.comp y' hd_FF)).fderiv
  have hD₂_bd : ∀ y' ∈ ball (0 : Euc m) (2 * δ₁), ‖D₂ y'‖ ≤ 2 * M₀ := fun y' hy' ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (hF_fd2_bd _ (hG_mem y' hy'))
    (hG_fd_bd y' hy') (norm_nonneg _) hM₀_pos.le).trans_eq (by ring) )
  have hψ₀_fd2_bd : ∀ y' ∈ ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ (fderiv ℝ ψ₀) y'‖ ≤ 10 * M₀ := fun
    y' hy' ↦ by
    rw [hψ₀_fd2_eq y' hy']; have hu_ge : 5 / 8 ≤ u_den y' := hF_em_ge (G y') (hG_mem y' hy')
    have hs_le : |s_sc y'| ≤ 2 := by
      dsimp only [s_sc]; rw [abs_neg, abs_inv, abs_of_pos (by linarith)]
      exact ((inv_le_inv₀ (by linarith) (by norm_num)).mpr hu_ge).trans (by norm_num)
    have hu2_inv : (u_den y' ^ 2)⁻¹ ≤ 3 := ((inv_le_inv₀ (by positivity) (by norm_num) ).mpr
        (by nlinarith : (25 / 64 : ℝ) ≤ u_den y' ^ 2)).trans (by norm_num)
    have ht1 : ‖s_sc y' • (comp_J₀.comp (D₂ y'))‖ ≤ 4 * M₀ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hs_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        hcompJ₀_norm (hD₂_bd y' hy') (norm_nonneg _) zero_le_one)) (norm_nonneg _)
        zero_le_two).trans_eq (by ring)
    have ht2 : ‖((u_den y' ^ 2)⁻¹ • (eval_em.comp (D₂ y'))).smulRight (L_num y')‖ ≤ 6 * M₀ := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul hu2_inv ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul heval_norm (hD₂_bd y' hy') (norm_nonneg _) zero_le_one)) (norm_nonneg _)
        (by norm_num) )
        ((hF_J₀_le _ (hG_mem y' hy')).trans (by norm_num : (3 / 8 : ℝ) ≤ 1))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hψ₀_fd1_lip : ∀ a ∈ ball (0 : Euc m) (2 * δ₁), ∀ b ∈ ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ ψ₀
    a - fderiv ℝ ψ₀ b‖ ≤ (10 * M₀) * ‖a - b‖ := fun a ha b hb ↦ (convex_ball (0 : Euc m) (2 *
    δ₁)).norm_image_sub_le_of_norm_fderiv_le (fun w hw ↦ (((hψ₀_cd2.fderivWithin
    isOpen_ball.uniqueDiffOn (m := 1) le_rfl).congr fun q hq ↦ (fderivWithin_of_isOpen isOpen_ball
    hq).symm).differentiableOn one_ne_zero w hw).differentiableAt (isOpen_ball.mem_nhds hw))
    hψ₀_fd2_bd hb ha
  exact ⟨hG_hasFDeriv, hψ₀_fd_bd, hG_fd_bd, hG_lip, hψ₀_lip, hψ₀_fd2_eq, hψ₀_fd2_bd, hψ₀_fd1_lip⟩

private lemma implicit_root_c2_holder_bounds {m : ℕ} {δ₁ M₀ α : ℝ} (_hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁
  ≤ 1 / 8) (hM₀_one : 1 ≤ M₀) (hα : 0 < α ∧ α < 1) {F : Euc (m + 1) → ℝ} (hF_cd : ContDiff ℝ 2 F)
  (_hF_fd0_norm : ‖fderiv ℝ F 0‖ ≤ 1) (_hF_fd_near : ∀ y ∈ ball (0 : Euc (m + 1)) (3 * δ₁),
    ‖fderiv ℝ F y - fderiv ℝ F 0‖ ≤ 3 / 8)
  (hF_em_ge : ∀ y ∈ ball (0 : Euc (m + 1)) (3 * δ₁), 5 / 8 ≤ fderiv ℝ F y (eM m))
  (hF_J₀_le : ∀ y ∈ ball (0 : Euc (m + 1)) (3 * δ₁), ‖(fderiv ℝ F y).comp (splitJoinZeroCLM m)‖ ≤
    3 / 8)
  (hF_fd2_bd : ∀ y ∈ ball (0 : Euc (m + 1)) (3 * δ₁), ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ M₀)
  (hF_fd2_hold : ∀ x ∈ ball (0 : Euc (m + 1)) (3 * δ₁), ∀ y ∈ ball (0 : Euc (m + 1)) (3 * δ₁),
    ‖fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ F) y‖ ≤ M₀ * ‖x - y‖ ^ α) {ψ₀ :
  Euc m → ℝ} (hψ₀_cd2 : ContDiffOn ℝ 2 ψ₀ (ball 0 (2 * δ₁))) (hG_mem : ∀ y' ∈ ball (0 : Euc m) (2 *
  δ₁), splitJoinZeroCLM m y' + ψ₀ y' • eM m ∈ ball (0 : Euc (m + 1)) (3 * δ₁)) (hψ₀_fd_eq : ∀ y' ∈
  ball (0 : Euc m) (2 * δ₁), fderiv ℝ ψ₀ y' = (-(fderiv ℝ F (splitJoinZeroCLM m y' + ψ₀ y' • eM m)
  (eM m))⁻¹) • ((fderiv ℝ F (splitJoinZeroCLM m y' + ψ₀ y' • eM m)).comp (splitJoinZeroCLM m))) :
  (∀ y' ∈ ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ ψ₀ y'‖ ≤ 1) ∧ (∀ a ∈ ball (0 : Euc m) (2 * δ₁), ∀ b
  ∈ ball (0 : Euc m) (2 * δ₁), ‖ψ₀ a - ψ₀ b‖ ≤ 1 * ‖a - b‖) ∧ (∀ a ∈ ball (0 : Euc m) (2 * δ₁), ∀ b
  ∈ ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ ψ₀ a - fderiv ℝ ψ₀ b‖ ≤ (10 * M₀) * ‖a - b‖) ∧ (∀ y' ∈
  ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ (fderiv ℝ ψ₀) y'‖ ≤ 10 * M₀) ∧ (∀ a ∈ ball (0 : Euc m) (2 *
  δ₁), ∀ b ∈ ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ (fderiv ℝ ψ₀) a - fderiv ℝ (fderiv ℝ ψ₀) b‖ ≤
  (200 * M₀ ^ 2) * ‖a - b‖ ^ α) := by
  obtain ⟨hG_hasFDeriv, hψ₀_fd_bd, hG_fd_bd, hG_lip, hψ₀_lip, hψ₀_fd2_eq, hψ₀_fd2_bd, hψ₀_fd1_lip⟩
    := implicit_root_c2_jet_bounds hM₀_one hF_cd hF_em_ge hF_J₀_le hF_fd2_bd hψ₀_cd2 hG_mem
    hψ₀_fd_eq
  let e_m : Euc (m + 1) := eM m
  have hem_norm : ‖e_m‖ = 1 := by simp [e_m, PiLp.norm_single]
  let J₀ : Euc m →L[ℝ] Euc (m + 1) := splitJoinZeroCLM m
  have hJ₀_norm : ‖J₀‖ ≤ 1 := norm_splitJoinZeroCLM_le m
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_one
  have h2δ₁_half : 2 * δ₁ ≤ 1 / 2 := by linarith
  let G : Euc m → Euc (m + 1) := fun y' ↦ J₀ y' + ψ₀ y' • e_m
  let u_den : Euc m → ℝ := fun y' ↦ fderiv ℝ F (G y') e_m
  let s_sc : Euc m → ℝ := fun y' ↦ -(u_den y')⁻¹
  let L_num : Euc m → (Euc m →L[ℝ] ℝ) := fun y' ↦ (fderiv ℝ F (G y')).comp J₀
  let eval_em : (Euc (m + 1) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e_m
  let comp_J₀ : (Euc (m + 1) →L[ℝ] ℝ) →L[ℝ] (Euc m →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ (Euc m)
    (Euc (m + 1)) ℝ).flip J₀
  have heval_norm : ‖eval_em‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      simpa [eval_em, hem_norm, mul_one] using L.le_opNorm e_m
  have hcompJ₀_norm : ‖comp_J₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      simpa [comp_J₀, mul_one] using (ContinuousLinearMap.opNorm_comp_le L J₀).trans
        (mul_le_of_le_one_right (norm_nonneg L) hJ₀_norm)
  let D₂ : Euc m → (Euc m →L[ℝ] (Euc (m + 1) →L[ℝ] ℝ)) := fun y' ↦ (fderiv ℝ (fderiv ℝ F) (G
    y')).comp (fderiv ℝ G y')
  have hD₂_bd : ∀ y' ∈ ball (0 : Euc m) (2 * δ₁), ‖D₂ y'‖ ≤ 2 * M₀ := fun y' hy' ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (hF_fd2_bd _ (hG_mem y' hy'))
    (hG_fd_bd y' hy') (norm_nonneg _) hM₀_pos.le).trans_eq (by ring))
  have hd_FF : ∀ w ∈ ball (0 : Euc m) (2 * δ₁), HasFDerivAt (fun q ↦ fderiv ℝ F (G q)) (D₂ w) w :=
    fun w hw ↦ (((hF_cd.fderiv_right (m := 1) (le_rfl : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
    one_ne_zero _).hasFDerivAt.comp w ((hG_hasFDeriv w hw).congr_fderiv (hG_hasFDeriv w
    hw).fderiv.symm))
  have hcompD₂_bd : ∀ w ∈ ball (0 : Euc m) (2 * δ₁), ‖comp_J₀.comp (D₂ w)‖ ≤ 2 * M₀ := fun w hw ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul hcompJ₀_norm (hD₂_bd w hw)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hevalD₂_bd : ∀ w ∈ ball (0 : Euc m) (2 * δ₁), ‖eval_em.comp (D₂ w)‖ ≤ 2 * M₀ := fun w hw ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul heval_norm (hD₂_bd w hw)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hu2_inv : ∀ w ∈ ball (0 : Euc m) (2 * δ₁), (u_den w ^ 2)⁻¹ ≤ 3 := fun w hw ↦ by
    have hu := hF_em_ge (G w) (hG_mem w hw)
    have hsq : (5 / 8 : ℝ) ^ 2 ≤ u_den w ^ 2 := sq_le_sq' (by linarith) hu
    exact ((inv_le_inv₀ (sq_pos_of_pos (by linarith)) (by norm_num)).mpr hsq).trans (by norm_num)
  have hD₂_hold : ∀ a ∈ ball (0 : Euc m) (2 * δ₁), ∀ b ∈ ball (0 : Euc m) (2 * δ₁), ‖D₂ a - D₂ b‖ ≤
    (14 * M₀ ^ 2) * ‖a - b‖ ^ α := fun a ha b hb ↦ by
    rw [show D₂ a - D₂ b = (fderiv ℝ (fderiv ℝ F) (G a) - fderiv ℝ (fderiv ℝ F) (G b)).comp (fderiv
      ℝ G a) + (fderiv ℝ (fderiv ℝ F) (G b)).comp (fderiv ℝ G a - fderiv ℝ G b) from
      ContinuousLinearMap.ext fun _ ↦ by
        simp only [D₂, sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub,
          sub_add_sub_cancel]]
    have hGa_b : ‖G a - G b‖ ^ α ≤ 2 * ‖a - b‖ ^ α := by
      calc ‖G a - G b‖ ^ α ≤ (2 * ‖a - b‖) ^ α := Real.rpow_le_rpow (norm_nonneg _) (hG_lip a ha b
          hb) hα.1.le
        _ = 2 ^ α * ‖a - b‖ ^ α := Real.mul_rpow zero_le_two (norm_nonneg _)
        _ ≤ 2 ^ (1 : ℝ) * ‖a - b‖ ^ α := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le one_le_two hα.2.le) (Real.rpow_nonneg (norm_nonneg _)
          _)
        _ = 2 * ‖a - b‖ ^ α := by rw [Real.rpow_one]
    have ht1 : ‖(fderiv ℝ (fderiv ℝ F) (G a) - fderiv ℝ (fderiv ℝ F) (G b)).comp (fderiv ℝ G a)‖ ≤
      4 * M₀ * ‖a - b‖ ^ α := ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (hF_fd2_hold _ (hG_mem a ha) _ (hG_mem b hb)) (hG_fd_bd a ha) (norm_nonneg _) (by positivity)
      )).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGa_b hM₀_pos.le)
      zero_le_two).trans_eq (by ring))
    have hG_fd_diff : ‖fderiv ℝ G a - fderiv ℝ G b‖ ≤ (10 * M₀) * ‖a - b‖ ^ α :=
      holder_on_small_ball_of_lip h2δ₁_half (by positivity) ⟨hα.1.le, hα.2.le⟩ (fun x hx y hy ↦ by
          rw [show fderiv ℝ G x - fderiv ℝ G y = (fderiv ℝ ψ₀ x - fderiv ℝ ψ₀ y).smulRight e_m by
            rw [(hG_hasFDeriv x hx).fderiv, (hG_hasFDeriv y hy).fderiv]
            exact ContinuousLinearMap.ext fun _ ↦ by simp [sub_smul]; rfl]
          exact (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
            (by rw [hem_norm, mul_one]; exact hψ₀_fd1_lip x hx y hy)) a ha b hb
    have ht2 : ‖(fderiv ℝ (fderiv ℝ F) (G b)).comp (fderiv ℝ G a - fderiv ℝ G b)‖ ≤ 10 * M₀ ^ 2 *
      ‖a - b‖ ^ α := ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hF_fd2_bd _
      (hG_mem b hb)) hG_fd_diff (norm_nonneg _) hM₀_pos.le)).trans_eq (by ring)
    have hM₀_sq : M₀ ≤ M₀ ^ 2 := le_self_pow₀ hM₀_one two_ne_zero
    have h14 : 4 * M₀ * ‖a - b‖ ^ α + 10 * M₀ ^ 2 * ‖a - b‖ ^ α ≤ (14 * M₀ ^ 2) * ‖a - b‖ ^ α := by
      calc 4 * M₀ * ‖a - b‖ ^ α + 10 * M₀ ^ 2 * ‖a - b‖ ^ α
          = (4 * M₀ + 10 * M₀ ^ 2) * ‖a - b‖ ^ α := by ring
        _ ≤ (14 * M₀ ^ 2) * ‖a - b‖ ^ α :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
    exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans h14
  refine ⟨hψ₀_fd_bd, hψ₀_lip, hψ₀_fd1_lip, hψ₀_fd2_bd, fun a ha b hb ↦ ?_⟩
  rw [hψ₀_fd2_eq a ha, hψ₀_fd2_eq b hb]
  have hs_bd : ∀ x ∈ ball (0 : Euc m) (2 * δ₁), |s_sc x| ≤ 8 / 5 := fun x hx ↦ by
    have hu := hF_em_ge (G x) (hG_mem x hx)
    dsimp only [s_sc]; rw [abs_neg, abs_inv, abs_of_pos (by linarith)]
    exact ((inv_le_inv₀ (by linarith) (by norm_num)).mpr hu).trans (by norm_num)
  have hs_lip : ∀ x ∈ ball (0 : Euc m) (2 * δ₁), ∀ y ∈ ball (0 : Euc m) (2 * δ₁),
      ‖s_sc x - s_sc y‖ ≤ (6 * M₀) * ‖x - y‖ := fun x hx y hy ↦ by
    have hd : ∀ w ∈ ball (0 : Euc m) (2 * δ₁), HasFDerivAt s_sc ((u_den w ^ 2)⁻¹ • (eval_em.comp
      (D₂ w))) w := fun w hw ↦ by
      have hu_ne : u_den w ≠ 0 := by linarith [hF_em_ge (G w) (hG_mem w hw)]
      exact (((HasDerivAt.inv (hasDerivAt_id (u_den w)) hu_ne).neg).comp_hasFDerivAt w
        (eval_em.hasFDerivAt.comp w (hd_FF w hw))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [div_eq_inv_mul])
    refine (convex_ball (0 : Euc m) (2 * δ₁)).norm_image_sub_le_of_norm_fderiv_le (fun w hw ↦ (hd
      w hw).differentiableAt) (fun w hw ↦ ?_) hy hx
    rw [(hd w hw).fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact (mul_le_mul (hu2_inv w hw) (hevalD₂_bd w hw) (norm_nonneg _) (by norm_num)).trans_eq
      (by ring)
  have hs_hold := holder_on_small_ball_of_lip h2δ₁_half (by positivity) ⟨hα.1.le, hα.2.le⟩ hs_lip
  have hu2_hold := holder_on_small_ball_of_lip h2δ₁_half (by positivity) ⟨hα.1.le, hα.2.le⟩
    (K := 55 * M₀) fun x hx y hy ↦ by
      have hsq_eq : (u_den x ^ 2)⁻¹ - (u_den y ^ 2)⁻¹ = (s_sc x + s_sc y) * (s_sc x - s_sc y) := by
        dsimp only [s_sc]; rw [← sq_sub_sq, neg_sq, neg_sq, inv_pow, inv_pow]
      rw [Real.norm_eq_abs, hsq_eq, abs_mul]
      have hsum : |s_sc x + s_sc y| ≤ 16 / 5 :=
        (abs_add_le _ _).trans ((add_le_add (hs_bd x hx) (hs_bd y hy)).trans_eq (by norm_num))
      exact (mul_le_mul hsum (by simpa [Real.norm_eq_abs] using hs_lip x hx y hy)
        (abs_nonneg _) (by norm_num)).trans
        (by linarith [mul_nonneg hM₀_pos.le (norm_nonneg (x - y))])
  have hL_hold := holder_on_small_ball_of_lip h2δ₁_half (by positivity) ⟨hα.1.le, hα.2.le⟩ (K := 2
    * M₀) fun x hx y hy ↦ by
      have hd_L : ∀ w ∈ ball (0 : Euc m) (2 * δ₁), HasFDerivAt L_num (comp_J₀.comp (D₂ w)) w := fun
        w hw ↦ comp_J₀.hasFDerivAt.comp w (hd_FF w hw)
      exact (convex_ball (0 : Euc m) (2 * δ₁)).norm_image_sub_le_of_norm_fderiv_le (fun w hw ↦
        (hd_L w hw).differentiableAt)
        (fun w hw ↦ by rw [(hd_L w hw).fderiv]; exact hcompD₂_bd w hw) hy hx
  have hb1 := (smul_bound_holder_on (Mc := 8 / 5) (Kc := 6 * M₀) (Mv := 2 * M₀) (Kv := 14 * M₀ ^ 2)
    (by norm_num) hs_bd hs_hold hcompD₂_bd (fun x hx y hy ↦ by
      rw [← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul hcompJ₀_norm (hD₂_hold x hx
        y hy) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))).2 a ha b hb
  have hb_inner := smul_bound_holder_on (Mc := 3) (Kc := 55 * M₀) (Mv := 2 * M₀) (Kv := 14 * M₀ ^
    2) (by norm_num)
    (fun x hx ↦ by rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]; exact hu2_inv x hx)
    hu2_hold hevalD₂_bd (fun x hx y hy ↦ by
      rw [← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul heval_norm (hD₂_hold x hx y
        hy) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
  have hb2 := (smulRight_bound_holder_on (α := α) (Mℓ := 3 * (2 * M₀)) (Kℓ := 55 * M₀ * (2 * M₀) +
    3 * (14 * M₀ ^ 2)) (Mv := 1) (Kv := 2 * M₀) (by positivity) hb_inner.1 hb_inner.2 (fun x hx ↦
    (hF_J₀_le _ (hG_mem x hx)).trans (by norm_num)) hL_hold).2 a ha b hb
  rw [add_sub_add_comm]
  have hcoef : (6 * M₀ * (2 * M₀) + 8 / 5 * (14 * M₀ ^ 2)) * ‖a - b‖ ^ α +
      ((55 * M₀ * (2 * M₀) + 3 * (14 * M₀ ^ 2)) * 1 + 3 * (2 * M₀) * (2 * M₀)) *
      ‖a - b‖ ^ α ≤ (200 * M₀ ^ 2) * ‖a - b‖ ^ α := by
    calc _ = (992 / 5) * (M₀ ^ 2 * ‖a - b‖ ^ α) := by ring
      _ ≤ 200 * (M₀ ^ 2 * ‖a - b‖ ^ α) :=
          mul_le_mul_of_nonneg_right (by norm_num)
            (mul_nonneg (sq_nonneg M₀) (Real.rpow_nonneg (norm_nonneg _) _))
      _ = (200 * M₀ ^ 2) * ‖a - b‖ ^ α := by ring
  exact ((norm_add_le _ _).trans (add_le_add hb1 hb2)).trans hcoef

private def cutoffProfileM1 (δ₁ Bη M₀ α : ℝ) : ℝ :=
  let M_prod2 := 10 * M₀ + 3 * Bη
  let K_prod2 := 200 * M₀ ^ 2 + 30 * M₀ * Bη + 4 * Bη
  max (1 + 2 * Bη + M_prod2) (max K_prod2 (2 * M_prod2 * (2 * δ₁ - 3 / 2 * δ₁)⁻¹ ^ α))

private lemma cutoff_profile_c2_holder_bounds {m : ℕ} {δ₁ Bη M₀ α : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le :
  δ₁ ≤ 1 / 8) (hBη_one : 1 ≤ Bη) (hM₀_one : 1 ≤ M₀) (hα : 0 < α ∧ α < 1) {η ψ₀ : Euc m → ℝ} (hη_cd
  : ContDiff ℝ ∞ η) (hη_01 : ∀ y', 0 ≤ η y' ∧ η y' ≤ 1) (hη_zero : ∀ y', y' ∉ closedBall (0 : Euc
  m) (3 / 2 * δ₁) → η y' = 0) (hη_fd1 : ∀ y', ‖fderiv ℝ η y'‖ ≤ Bη) (hη_fd2 : ∀ y', ‖fderiv ℝ
  (fderiv ℝ η) y'‖ ≤ Bη) (hη_lip1 : ∀ x y, ‖fderiv ℝ η x - fderiv ℝ η y‖ ≤ Bη * ‖x - y‖) (hη_lip2 :
  ∀ x y, ‖fderiv ℝ (fderiv ℝ η) x - fderiv ℝ (fderiv ℝ η) y‖ ≤ Bη * ‖x - y‖) (hψ₀_0 : ψ₀ 0 = 0)
  (hψ₀_cd2 : ContDiffOn ℝ 2 ψ₀ (ball 0 (2 * δ₁))) (hψ₀_bd : ∀ y' ∈ ball (0 : Euc m) (2 * δ₁), |ψ₀
  y'| ≤ 1) (hψ₀_fd_bd : ∀ y' ∈ ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ ψ₀ y'‖ ≤ 1) (hψ₀_lip : ∀ a ∈
  ball (0 : Euc m) (2 * δ₁), ∀ b ∈ ball (0 : Euc m) (2 * δ₁), ‖ψ₀ a - ψ₀ b‖ ≤ 1 * ‖a - b‖)
  (hψ₀_fd1_lip : ∀ a ∈ ball (0 : Euc m) (2 * δ₁), ∀ b ∈ ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ ψ₀ a -
  fderiv ℝ ψ₀ b‖ ≤ (10 * M₀) * ‖a - b‖) (hψ₀_fd2_bd : ∀ y' ∈ ball (0 : Euc m) (2 * δ₁), ‖fderiv ℝ
  (fderiv ℝ ψ₀) y'‖ ≤ 10 * M₀) (hψ₀_fd2_hold : ∀ a ∈ ball (0 : Euc m) (2 * δ₁), ∀ b ∈ ball (0 : Euc
  m) (2 * δ₁), ‖fderiv ℝ (fderiv ℝ ψ₀) a - fderiv ℝ (fderiv ℝ ψ₀) b‖ ≤ (200 * M₀ ^ 2) * ‖a - b‖ ^
  α) : (fun y' ↦ η y' * ψ₀ y') 0 = 0 ∧ ContDiff ℝ 2 (fun y' ↦ η y' * ψ₀ y') ∧ (∀ k ≤ 2, ∀ x',
  ‖iteratedFDeriv ℝ k (fun y' ↦ η y' * ψ₀ y') x'‖ ≤ cutoffProfileM1 δ₁ Bη M₀ α) ∧ (∀ a b,
  ‖iteratedFDeriv ℝ 2 (fun y' ↦ η y' * ψ₀ y') a - iteratedFDeriv ℝ 2 (fun y' ↦ η y' * ψ₀ y') b‖ ≤
  cutoffProfileM1 δ₁ Bη M₀ α * ‖a - b‖ ^ α) := by
  let ψ : Euc m → ℝ := fun y' ↦ η y' * ψ₀ y'
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_one
  have hBη_pos : 0 < Bη := lt_of_lt_of_le zero_lt_one hBη_one
  have h2δ₁_half : 2 * δ₁ ≤ 1 / 2 := by linarith
  have hsub_32_2 : closedBall (0 : Euc m) (3 / 2 * δ₁) ⊆ ball (0 : Euc m) (2 * δ₁) :=
    closedBall_subset_ball (by linarith)
  have hψ_zero_out : ∀ y', y' ∉ closedBall (0 : Euc m) (3 / 2 * δ₁) → ψ y' = 0 :=
    fun y' hy' ↦ by simp [ψ, hη_zero y' hy']
  have hψ_cd2 : ContDiff ℝ 2 ψ := by
    rw [contDiff_iff_contDiffAt]; intro y'
    by_cases hy' : y' ∈ ball (0 : Euc m) (2 * δ₁)
    · exact (hη_cd.of_le (by simp)).contDiffAt.mul
        (hψ₀_cd2.contDiffAt (isOpen_ball.mem_nhds hy'))
    · have hnot : y' ∉ closedBall (0 : Euc m) (3 / 2 * δ₁) := fun hm ↦ hy' (hsub_32_2 hm)
      have hev : ψ =ᶠ[𝓝 y'] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w' hw'
        exact hψ_zero_out w' hw'
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hψ_fd1_ball : ∀ y' ∈ ball (0 : Euc m) (2 * δ₁), HasFDerivAt ψ (η y' • fderiv ℝ ψ₀ y' + ψ₀ y'
    • fderiv ℝ η y') y' := fun y' hy' ↦ (hη_cd.differentiable (by simp) y').hasFDerivAt.mul
    (((hψ₀_cd2.of_le one_le_two).differentiableOn one_ne_zero y' hy'
        |>.differentiableAt (isOpen_ball.mem_nhds hy')).hasFDerivAt)
  have hψ_fd2_ball : ∀ y' ∈ ball (0 : Euc m) (2 * δ₁), fderiv ℝ (fderiv ℝ ψ) y' = (η y' • fderiv ℝ
    (fderiv ℝ ψ₀) y' + (fderiv ℝ η y').smulRight (fderiv ℝ ψ₀ y')) + (ψ₀ y' • fderiv ℝ (fderiv ℝ η)
    y' + (fderiv ℝ ψ₀ y').smulRight (fderiv ℝ η y')) := fun y' hy' ↦ by
      have hev : fderiv ℝ ψ =ᶠ[𝓝 y'] fun w' ↦ η w' • fderiv ℝ ψ₀ w' + ψ₀ w' • fderiv ℝ η w' := by
        filter_upwards [isOpen_ball.mem_nhds hy'] with w' hw'
        exact (hψ_fd1_ball w' hw').fderiv
      have hdη1 := (hη_cd.differentiable (by simp) y').hasFDerivAt
      have hdη2 := ((hη_cd.fderiv_right (m := 1) (by simp) ).differentiable one_ne_zero
        y').hasFDerivAt
      have hdψ1 := ((hψ₀_cd2.of_le one_le_two).differentiableOn one_ne_zero y' hy'
        |>.differentiableAt (isOpen_ball.mem_nhds hy')).hasFDerivAt
      have hdψ2 : HasFDerivAt (fderiv ℝ ψ₀) (fderiv ℝ (fderiv ℝ ψ₀) y') y' :=
        (((hψ₀_cd2.fderivWithin isOpen_ball.uniqueDiffOn (m := 1) le_rfl).congr fun q hq ↦
        (fderivWithin_of_isOpen isOpen_ball hq).symm).differentiableOn one_ne_zero y' hy'
        |>.differentiableAt (isOpen_ball.mem_nhds hy')).hasFDerivAt
      exact hev.fderiv_eq.trans ((hdη1.smul hdψ2).add (hdψ1.smul hdη2)).fderiv
  have hψ_ev0 : ∀ {y'}, y' ∉ closedBall (0 : Euc m) (3 / 2 * δ₁) → ψ =ᶠ[𝓝 y'] 0 := fun {y'} hy' ↦
    Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hy') fun w' hw' ↦
    hψ_zero_out w' hw'
  have hψ_fd2_zero_out : ∀ y', y' ∉ closedBall (0 : Euc m) (3 / 2 * δ₁) → fderiv ℝ (fderiv ℝ ψ) y'
    = 0 := fun y' hy' ↦ by
    have hev : fderiv ℝ ψ =ᶠ[𝓝 y'] 0 := Filter.eventually_of_mem
      (isClosed_closedBall.isOpen_compl.mem_nhds hy') fun w' hw' ↦ by simp [(hψ_ev0 hw').fderiv_eq]
    simp [hev.fderiv_eq]
  have hη_h0 := holder_on_small_ball_of_lip h2δ₁_half hBη_pos.le ⟨hα.1.le, hα.2.le⟩ fun x _ y _ ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ (hη_cd.of_le (by simp)
    ).differentiable one_ne_zero w) (fun w _ ↦ hη_fd1 w) (mem_univ y) (mem_univ x)
  have hη_h1 := holder_on_small_ball_of_lip h2δ₁_half hBη_pos.le ⟨hα.1.le, hα.2.le⟩ fun x _ y _ ↦
    hη_lip1 x y
  have hη_h2 := holder_on_small_ball_of_lip h2δ₁_half hBη_pos.le ⟨hα.1.le, hα.2.le⟩ fun x _ y _ ↦
    hη_lip2 x y
  have hψ₀_h0 := holder_on_small_ball_of_lip h2δ₁_half zero_le_one ⟨hα.1.le, hα.2.le⟩ hψ₀_lip
  have hψ₀_h1 := holder_on_small_ball_of_lip h2δ₁_half (by positivity) ⟨hα.1.le, hα.2.le⟩
    hψ₀_fd1_lip
  have hp1 := smul_bound_holder_on (Mc := 1) (Kc := Bη) (Mv := 10 * M₀) (Kv := 200 * M₀ ^ 2)
    zero_le_one
    (fun x _ ↦ by rw [abs_of_nonneg (hη_01 x).1]; exact (hη_01 x).2)
    hη_h0 hψ₀_fd2_bd hψ₀_fd2_hold
  have hp2 := smulRight_bound_holder_on (Mℓ := Bη) (Kℓ := Bη) (Mv := 1) (Kv := 10 * M₀) hBη_pos.le
    (fun x _ ↦ hη_fd1 x) hη_h1 hψ₀_fd_bd hψ₀_h1
  have hp3 := smul_bound_holder_on (Mc := 1) (Kc := 1) (Mv := Bη) (Kv := Bη) zero_le_one hψ₀_bd
    hψ₀_h0 (fun x _ ↦ hη_fd2 x) hη_h2
  have hp4 := smulRight_bound_holder_on (Mℓ := 1) (Kℓ := 10 * M₀) (Mv := Bη) (Kv := Bη) zero_le_one
    hψ₀_fd_bd hψ₀_h1 (fun x _ ↦ hη_fd1 x) hη_h1
  obtain ⟨hψ_fd2_all_bd, hψ_fd2_all_hold⟩ := holder_global_of_ball_zero_out (10 * M₀ + 3 * Bη) (200
    * M₀ ^ 2 + 30 * M₀ * Bη + 4 * Bη)
    (show 3 / 2 * δ₁ < 2 * δ₁ by linarith) (by positivity) (by positivity)
    hα.1.le hψ_fd2_zero_out
    (fun y' hy' ↦ by
      rw [hψ_fd2_ball y' hy']
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
        ((add_le_add (add_le_add (hp1.1 y' hy') (hp2.1 y' hy')) (add_le_add (hp3.1 y' hy') (hp4.1
        y' hy'))).trans_eq (by ring) ))
    (fun a ha b hb ↦ by
      rw [hψ_fd2_ball a ha, hψ_fd2_ball b hb,
        add_sub_add_comm, add_sub_add_comm, add_sub_add_comm]
      exact (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
        (add_le_add (add_le_add (hp1.2 a ha b hb) (hp2.2 a ha b hb)) (add_le_add (hp3.2 a ha b hb)
        (hp4.2 a ha b hb)))).trans_eq (by ring))
  refine ⟨by simp [hψ₀_0], hψ_cd2, fun k hk x' ↦ ?_, fun a b ↦ ?_⟩
  · rcases k with _ | _ | _ | _
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have h0 : |ψ x'| ≤ 1 := by
        by_cases hx' : x' ∈ ball (0 : Euc m) (2 * δ₁)
        · rw [abs_mul, abs_of_nonneg (hη_01 x').1]
          exact (mul_le_mul (hη_01 x').2 (hψ₀_bd x' hx') (abs_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
        · rw [hψ_zero_out x' (fun hm ↦ hx' (hsub_32_2 hm)), abs_zero]; exact zero_le_one
      exact h0.trans ((by linarith : (1 : ℝ) ≤ 1 + 2 * Bη + (10 * M₀ + 3 * Bη)).trans
        (le_max_left _ _))
    · rw [norm_iteratedFDeriv_one]
      have h1 : ‖fderiv ℝ ψ x'‖ ≤ 1 + Bη := by
        by_cases hx' : x' ∈ ball (0 : Euc m) (2 * δ₁)
        · rw [(hψ_fd1_ball x' hx').fderiv]
          calc ‖η x' • fderiv ℝ ψ₀ x' + ψ₀ x' • fderiv ℝ η x'‖
              ≤ |η x'| * ‖fderiv ℝ ψ₀ x'‖ + |ψ₀ x'| * ‖fderiv ℝ η x'‖ := by
                simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (η x' • fderiv ℝ ψ₀ x')
                  (ψ₀ x' • fderiv ℝ η x')
            _ ≤ 1 * 1 + 1 * Bη := add_le_add
                (mul_le_mul (by rw [abs_of_nonneg (hη_01 x').1]; exact (hη_01 x').2)
                  (hψ₀_fd_bd x' hx') (norm_nonneg _) zero_le_one)
                (mul_le_mul (hψ₀_bd x' hx') (hη_fd1 x') (norm_nonneg _) zero_le_one)
            _ = 1 + Bη := by ring
        · rw [(hψ_ev0 (fun hm ↦ hx' (hsub_32_2 hm))).fderiv_eq]
          simp only [fderiv_zero, Pi.zero_apply, norm_zero]; positivity
      exact h1.trans ((by linarith :
        1 + Bη ≤ 1 + 2 * Bη + (10 * M₀ + 3 * Bη)).trans (le_max_left _ _))
    · change ‖iteratedFDeriv ℝ 2 ψ x'‖ ≤ cutoffProfileM1 δ₁ Bη M₀ α
      rw [← LinearIsometryEquiv.norm_map (continuousMultilinearCurryFin2 ℝ (Euc m) ℝ),
        TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two ψ x']
      exact (hψ_fd2_all_bd x').trans ((by linarith :
        10 * M₀ + 3 * Bη ≤ 1 + 2 * Bη + (10 * M₀ + 3 * Bη)).trans (le_max_left _ _))
    · omega
  · rw [← TauCeti.norm_fderiv_fderiv_sub]
    exact (hψ_fd2_all_hold a b).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))

/-- Every open domain $\Omega \subseteq \mathbb{R}^d$ satisfying the uniform $C^{2,\alpha}$
defining-function boundary predicate ($\alpha \in (0, 1)$) admits uniform parameters $r_1 > 0$
and $M_1 > 0$ satisfying `MeasureTheory.HasCkHolderBoundary 2 α r₁ M₁ Ω`. -/
theorem exists_hasCkHolderBoundary_of_defining {d : ℕ} {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin
  d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1) : ∃ r₁ M₁ : ℝ, 0 < r₁ ∧ 0
  < M₁ ∧ MeasureTheory.HasCkHolderBoundary 2 α r₁ M₁ Ω := by
  rcases d with _ | m
  · exact absurd hΩ.one_le_dim (by omega)
  rcases hasCkHolderDefiningBoundary_iff.mp hΩ with ⟨_, _, _, hr₀, _hM, hopen, hdef⟩
  let e_m : Euc (m + 1) := eM m
  have hem_norm : ‖e_m‖ = 1 := by simp [e_m, PiLp.norm_single]
  let J₀ := splitJoinZeroCLM m
  have hJ₀_norm : ‖J₀‖ ≤ 1 := norm_splitJoinZeroCLM_le m; let M₀ : ℝ := max M 1
  have hM₀_one : 1 ≤ M₀ := le_max_right M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_one
  have hM_le_M₀ : M ≤ M₀ := le_max_left M 1; let δ₁ : ℝ := min (r₀ / 4) (1 / (8 * M₀))
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have h3δ₁_lt_r₀ : 3 * δ₁ < r₀ := by linarith [min_le_left (r₀ / 4) (1 / (8 * M₀))]
  have hM₀_3δ₁ : M₀ * (3 * δ₁) ≤ 3 / 8 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (min_le_right _ _) (by norm_num) ) hM₀_pos.le).trans_eq (by field_simp [hM₀_pos.ne'])
  have hδ₁_le_eighth : δ₁ ≤ 1 / 8 := (min_le_right _ _).trans (one_div_le_one_div_of_le
    (by norm_num) (by linarith) )
  obtain ⟨η, Bη, hη_cd, hBη_one, hη_01, hη_one, hη_zero, hη_fd1, hη_fd2, hη_lip1, hη_lip2⟩ :=
    exists_smooth_cutoff_fin m hδ₁_pos (show δ₁ < 3 / 2 * δ₁ by linarith)
  let M₁ : ℝ := cutoffProfileM1 δ₁ Bη M₀ α
  have hM₁_pos : 0 < M₁ :=
    lt_of_lt_of_le (by linarith : (0 : ℝ) < 1 + 2 * Bη + (10 * M₀ + 3 * Bη)) (le_max_left _ _)
  let r₁ : ℝ := min δ₁ (2 * δ₁ / (2 * M₁ + 2))
  have hr₁_pos : 0 < r₁ := lt_min hδ₁_pos (div_pos (by linarith) (by positivity))
  refine ⟨r₁, M₁, hr₁_pos, hM₁_pos, hasCkHolderBoundary_iff.mpr ⟨Nat.succ_pos m, by omega,
    hα.1.le, hα.2.le, hr₁_pos, hM₁_pos, hopen, fun z hz ↦ ?_⟩⟩
  obtain ⟨φ, hφ_cd, hφz, hgrad1, hφ_bd, hφ_hold, hΩ_eq, hfr_eq⟩ := hdef z hz
  let g₀ : ℝ := ‖gradient φ z‖
  have hg₀_pos : 0 < g₀ := lt_of_lt_of_le zero_lt_one hgrad1
  have hg₀_inv_le : g₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgrad1
  let ν : Euc (m + 1) := g₀⁻¹ • gradient φ z
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg₀_pos.le), inv_mul_cancel₀ hg₀_pos.ne']
  let Q : Euc (m + 1) ≃ₗᵢ[ℝ] Euc (m + 1) := (ℝ ∙ (ν - e_m))ᗮ.reflection
  have hQsymm_em : Q.symm e_m = ν := Q.symm_apply_eq.mpr (Submodule.reflection_sub (hν_norm.trans
    hem_norm.symm)).symm
  let F : Euc (m + 1) → ℝ := fun y ↦ g₀⁻¹ * φ (z + Q.symm y)
  have hF_cd : ContDiff ℝ 2 F := contDiff_const.mul (hφ_cd.comp (contDiff_const.add
    Q.symm.toContinuousLinearMap.contDiff))
  have hF0 : F 0 = 0 := by simp [F, hφz]
  let postL : (Euc (m + 1) →L[ℝ] ℝ) →L[ℝ] (Euc (m + 1) →L[ℝ] ℝ) := g₀⁻¹ •
    ((ContinuousLinearMap.compL ℝ (Euc (m + 1)) (Euc (m + 1)) ℝ).flip Q.symm.toContinuousLinearMap)
  have hpostL_norm : ‖postL‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg₀_pos.le)]
    have hflip : ‖(ContinuousLinearMap.compL ℝ (Euc (m + 1)) (Euc (m + 1)) ℝ).flip
      Q.symm.toContinuousLinearMap‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L
      ↦ by
        simpa [one_mul] using (ContinuousLinearMap.opNorm_comp_le L
          Q.symm.toContinuousLinearMap).trans (mul_le_of_le_one_right (norm_nonneg L)
          (LinearIsometry.norm_toContinuousLinearMap_le Q.symm.toLinearIsometry))
    exact (mul_le_mul hg₀_inv_le hflip (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hF_fd : ∀ y : Euc (m + 1), fderiv ℝ F y = postL (fderiv ℝ φ (z + Q.symm y)) := fun y ↦
    (((hφ_cd.differentiable (by norm_num) _).hasFDerivAt.comp y
    (Q.symm.toContinuousLinearMap.hasFDerivAt.const_add z)).const_mul g₀⁻¹).fderiv
  have hF_fd0 : ∀ v : Euc (m + 1), fderiv ℝ F 0 v = verticalCoord v := fun v ↦ by
    rw [hF_fd 0, map_zero, add_zero]; change g₀⁻¹ * fderiv ℝ φ z (Q.symm v) = verticalCoord v
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
    change g₀⁻¹ * ⟪gradient φ z, Q.symm v⟫_ℝ = verticalCoord v
    rw [← real_inner_smul_left, ← show ν = g₀⁻¹ • gradient φ z from rfl, ← hQsymm_em,
      LinearIsometryEquiv.inner_map_map, inner_single_last_eq_verticalCoord]
  have hF_fd0_norm : ‖fderiv ℝ F 0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v
    ↦ by
      rw [hF_fd0 v, one_mul, Real.norm_eq_abs, verticalCoord_apply_of_pos (Nat.succ_pos m)]
      exact PiLp.norm_apply_le v ⟨m, Nat.lt_succ_self m⟩
  have hF_fd0_em : fderiv ℝ F 0 e_m = 1 := by
    rw [hF_fd0 e_m, ← inner_single_last_eq_verticalCoord]; change ⟪e_m, e_m⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hem_norm, one_pow]
  have hF_fd0_J₀ : (fderiv ℝ F 0).comp J₀ = 0 := ContinuousLinearMap.ext fun y' ↦ by
      rw [ContinuousLinearMap.comp_apply, zero_apply, hF_fd0 (J₀ y')]
      exact verticalCoord_euclideanSplitJoin (Nat.succ_pos m) y' 0
  have hF_fd2 : ∀ y : Euc (m + 1), fderiv ℝ (fderiv ℝ F) y = (postL.comp (fderiv ℝ (fderiv ℝ φ) (z
    + Q.symm y))).comp Q.symm.toContinuousLinearMap := fun y ↦ by
    rw [show fderiv ℝ F = fun w ↦ postL (fderiv ℝ φ (z + Q.symm w)) from funext hF_fd]
    exact (postL.hasFDerivAt.comp y (((hφ_cd.fderiv_right (m := 1) (by norm_num) ).differentiable
      one_ne_zero _).hasFDerivAt.comp y (Q.symm.toContinuousLinearMap.hasFDerivAt.const_add
      z))).fderiv
  have hB3_sub : ball (0 : Euc (m + 1)) (3 * δ₁) ⊆ ball (0 : Euc (m + 1)) r₀ := ball_subset_ball
    h3δ₁_lt_r₀.le
  have hzQ : ∀ w ∈ ball (0 : Euc (m + 1)) r₀, z + Q.symm w ∈ ball z r₀ := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Q.symm.norm_map]
    simpa [mem_ball_zero_iff] using hw
  have hnorm_postQ : ∀ A : Euc (m + 1) →L[ℝ] (Euc (m + 1) →L[ℝ] ℝ), ‖(postL.comp A).comp
    Q.symm.toContinuousLinearMap‖ ≤ ‖A‖ := fun A ↦ ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _)
    (LinearIsometry.norm_toContinuousLinearMap_le Q.symm.toLinearIsometry) (norm_nonneg _)
    (by positivity) )).trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg A)
    hpostL_norm) zero_le_one).trans_eq (mul_one _))
  have hF_fd2_bd : ∀ y ∈ ball (0 : Euc (m + 1)) r₀, ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ M₀ := fun y hy ↦ by
    rw [hF_fd2 y]
    refine (hnorm_postQ _).trans ((?_ : _ ≤ M).trans hM_le_M₀)
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two φ (z + Q.symm y),
      LinearIsometryEquiv.norm_map]
    exact hφ_bd 2 le_rfl _ (hzQ y hy)
  have hF_fd2_hold : ∀ x ∈ ball (0 : Euc (m + 1)) r₀, ∀ y ∈ ball (0 : Euc (m + 1)) r₀, ‖fderiv ℝ
    (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ F) y‖ ≤ M₀ * ‖x - y‖ ^ α := fun x hx y hy ↦ by
    rw [hF_fd2 x, hF_fd2 y, ← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.comp_sub]
    refine (hnorm_postQ _).trans ((?_ : _ ≤ M * ‖x - y‖ ^ α).trans (mul_le_mul_of_nonneg_right
      hM_le_M₀ (Real.rpow_nonneg (norm_nonneg _) _)))
    rw [TauCeti.norm_fderiv_fderiv_sub]
    have h1 := hφ_hold hα.1 (z + Q.symm x) (hzQ x hx) (z + Q.symm y) (hzQ y hy)
    rwa [add_sub_add_left_eq_sub, ← map_sub, Q.symm.norm_map] at h1
  have hF_fd_near : ∀ y ∈ ball (0 : Euc (m + 1)) (3 * δ₁), ‖fderiv ℝ F y - fderiv ℝ F 0‖ ≤ 3 / 8 :=
    fun y hy ↦ by
    have hmvt := (convex_ball (0 : Euc (m + 1)) (3 * δ₁)).norm_image_sub_le_of_norm_fderiv_le (fun
      w _ ↦ (hF_cd.fderiv_right (m := 1) (by norm_num) ).differentiable one_ne_zero w) (fun w hw ↦
      hF_fd2_bd w (hB3_sub hw)) (mem_ball_self (by positivity) ) hy
    rw [sub_zero] at hmvt
    have hy_lt : ‖y‖ < 3 * δ₁ := by simpa [mem_ball_zero_iff] using hy
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hy_lt.le hM₀_pos.le).trans hM₀_3δ₁)
  have hF_em_ge : ∀ y ∈ ball (0 : Euc (m + 1)) (3 * δ₁), 5 / 8 ≤ fderiv ℝ F y e_m := fun y hy ↦ by
      have h1 := (fderiv ℝ F y - fderiv ℝ F 0).le_opNorm e_m
      rw [sub_apply, hF_fd0_em, hem_norm, mul_one, Real.norm_eq_abs] at h1
      linarith [(abs_le.mp (h1.trans (hF_fd_near y hy))).1]
  have hF_J₀_le : ∀ y ∈ ball (0 : Euc (m + 1)) (3 * δ₁), ‖(fderiv ℝ F y).comp J₀‖ ≤ 3 / 8 := fun y
    hy ↦ by
    have heq : (fderiv ℝ F y).comp J₀ = (fderiv ℝ F y - fderiv ℝ F 0).comp J₀ := by
      rw [ContinuousLinearMap.sub_comp, hF_fd0_J₀, sub_zero]
    rw [heq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (hF_fd_near y hy) hJ₀_norm
      (norm_nonneg _) (by positivity) ).trans_eq (mul_one _))
  obtain ⟨ψ₀, hψ₀_0, hψ₀_cd2, hψ₀_bd_mem, hψ₀_char, hψ₀_fd_eq⟩ := exists_implicit_root_c2 hδ₁_pos
    hδ₁_le_eighth hF_cd hF0 hF_em_ge hF_J₀_le
  obtain ⟨hψ₀_fd_bd, hψ₀_lip, hψ₀_fd1_lip, hψ₀_fd2_bd, hψ₀_fd2_hold⟩ :=
    implicit_root_c2_holder_bounds hδ₁_pos hδ₁_le_eighth hM₀_one hα hF_cd hF_fd0_norm hF_fd_near
    hF_em_ge hF_J₀_le (fun y hy ↦ hF_fd2_bd y (hB3_sub hy)) (fun x hx y hy ↦ hF_fd2_hold x (hB3_sub
    hx) y (hB3_sub hy)) hψ₀_cd2 (fun y' hy' ↦ (hψ₀_bd_mem y' hy').2) hψ₀_fd_eq
  let ψ : Euc m → ℝ := fun y' ↦ η y' * ψ₀ y'
  obtain ⟨hψ0, hψ_cd2, hψ_bd_all, hψ_hold_all⟩ := cutoff_profile_c2_holder_bounds hδ₁_pos
    hδ₁_le_eighth hBη_one hM₀_one hα hη_cd hη_01 hη_zero hη_fd1 hη_fd2 hη_lip1 hη_lip2 hψ₀_0
    hψ₀_cd2 (fun y' hy' ↦ (hψ₀_bd_mem y' hy').1) hψ₀_fd_bd hψ₀_lip hψ₀_fd1_lip hψ₀_fd2_bd
    hψ₀_fd2_hold
  let C : BoundaryGraphChart (m + 1) := { center := z, rotation := Q, profile := ψ }
  refine ⟨C, rfl, hψ0, hψ_cd2, hψ_bd_all, fun _ ↦ hψ_hold_all, ?_⟩
  rw [BoundaryGraphChart.matchesCylinder_iff]
  have hcyl_props : ∀ y ∈ boundaryCylinder (m + 1) r₁ M₁, ‖tangentialCoord y‖ < 2 * δ₁ ∧
    verticalCoord y ∈ Icc (-(2 * δ₁)) (2 * δ₁) ∧ ψ (tangentialCoord y) = ψ₀ (tangentialCoord y) ∧
    C.fromCoord y ∈ ball z r₀ ∧ y = J₀ (tangentialCoord y) + verticalCoord y • e_m := fun y hy ↦ by
    rcases mem_boundaryCylinder.mp hy with ⟨hty, hvy⟩
    have hty_δ₁ : ‖tangentialCoord y‖ < δ₁ := hty.trans_le (min_le_left _ _)
    have hvy_2δ₁ : |verticalCoord y| < 2 * δ₁ :=
      hvy.trans_le ((le_div_iff₀' (by positivity : (0 : ℝ) < 2 * M₁ + 2)).mp (min_le_right _ _))
    have hη1 : η (tangentialCoord y) = 1 := hη_one _ (mem_closedBall_zero_iff.mpr hty_δ₁.le)
    have hy_decomp : y = J₀ (tangentialCoord y) + verticalCoord y • e_m := by
      conv_lhs => rw [← euclideanSplitJoin_tangentialCoord_verticalCoord y]
      exact splitJoin_eq_add_smul_eLast m (tangentialCoord y) (verticalCoord y)
    have hy_ball_r₀ : C.fromCoord y ∈ ball z r₀ := by
      rw [BoundaryGraphChart.fromCoord_apply, mem_ball, dist_eq_norm, add_sub_cancel_left,
        Q.symm.norm_map]
      refine lt_of_lt_of_le ?_ h3δ₁_lt_r₀.le
      rw [← euclideanSplitJoin_tangentialCoord_verticalCoord y, ← sq_lt_sq₀ (norm_nonneg _)
        (by positivity) , norm_sq_euclideanSplitJoin (Nat.succ_pos m)]
      have h1 : ‖tangentialCoord y‖ ^ 2 < δ₁ ^ 2 := (sq_lt_sq₀ (norm_nonneg _) hδ₁_pos.le).mpr
        hty_δ₁
      have h2 : verticalCoord y ^ 2 < (2 * δ₁) ^ 2 := by
        rw [← sq_abs]; exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mpr hvy_2δ₁
      nlinarith
    exact ⟨by linarith, abs_le.mp hvy_2δ₁.le, by simp [ψ, hη1], hy_ball_r₀, hy_decomp⟩
  have hF_sign : ∀ y ∈ boundaryCylinder (m + 1) r₁ M₁, (C.fromCoord y ∈ Ω ↔ ψ (tangentialCoord y) <
    verticalCoord y) ∧ (C.fromCoord y ∈ frontier Ω ↔ verticalCoord y = ψ (tangentialCoord y)) :=
    fun y hy ↦ by
    obtain ⟨hty, hvy, hψ_eq, hball, hy_eq⟩ := hcyl_props y hy
    have h1 : C.fromCoord y ∈ Ω ↔ C.fromCoord y ∈ Ω ∩ ball z r₀ := ⟨fun h ↦ ⟨h, hball⟩, fun h ↦
      h.1⟩
    have h2 : C.fromCoord y ∈ frontier Ω ↔ C.fromCoord y ∈ frontier Ω ∩ ball z r₀ := ⟨fun h ↦ ⟨h,
      hball⟩, fun h ↦ h.1⟩
    have hball' : C.center + C.rotation.symm y ∈ ball z r₀ := BoundaryGraphChart.fromCoord_apply C
      y ▸ hball
    rw [h1, hΩ_eq, h2, hfr_eq, mem_ofPred_eq, mem_ofPred_eq, BoundaryGraphChart.fromCoord_apply,
      hψ_eq, ← (hψ₀_char hty hvy).2, ← (hψ₀_char hty hvy).1, ← hy_eq]
    exact ⟨⟨fun ⟨_, hp⟩ ↦ mul_pos (inv_pos.mpr hg₀_pos) hp, fun hp ↦ ⟨hball',
      (mul_pos_iff_of_pos_left (inv_pos.mpr hg₀_pos)).mp hp⟩⟩,
      ⟨fun ⟨_, hz0⟩ ↦ by dsimp only [F]; rw [hz0, mul_zero],
        fun hz0 ↦ ⟨hball', (mul_eq_zero.mp hz0).resolve_left (inv_ne_zero hg₀_pos.ne')⟩⟩⟩
  refine ⟨?_, ?_⟩ <;> ext y <;> simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
  · exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hy, (hF_sign y hy).1.mp hx⟩,
      fun ⟨hy, hlt⟩ ↦ ⟨(hF_sign y hy).1.mpr hlt, hy⟩⟩
  · exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hy, (hF_sign y hy).2.mp hx⟩,
      fun ⟨hy, heq⟩ ↦ ⟨(hF_sign y hy).2.mpr heq, hy⟩⟩

/-- Every boundary point $q \in \partial\Omega$ of a domain $\Omega \subseteq \mathbb{R}^{m+1}$
satisfying `HasCkHolderDefiningBoundary 2 α r₀ M Ω` ($\alpha \in (0, 1)$) admits a local
$C^{2,\alpha}$ conormal boundary-flattening chart `ConormalChart m α Ω q`. -/
theorem exists_conormalChart_of_defining {m : ℕ} {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin (m +
  1)))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1) {q : EuclideanSpace ℝ
  (Fin (m + 1))} (hq : q ∈ frontier Ω) : Nonempty (ConormalChart m α Ω q) := by
  obtain ⟨r₁, M₁, _, _, hck⟩ := exists_hasCkHolderBoundary_of_defining hΩ hα
  exact exists_conormalChart hck hα.1 hq

end DefiningToChartBridge

section ConormalChartTransfer

private abbrev EucT (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma continuous_verticalCoord_succ (m : ℕ) : Continuous (verticalCoord (n := m + 1)) := by
  rw [show (verticalCoord (n := m + 1)) = ⇑(verticalCLM m) from funext fun y ↦ (verticalCLM_apply m
    y).symm]
  exact (verticalCLM m).continuous

private lemma measurePreserving_vertReflect_neg_pos_local (m : ℕ) (r : ℝ) : MeasurePreserving
  (scrVertRefl m) (volume.restrict (ball (0 : EucT (m + 1)) r ∩ {y | verticalCoord y < 0}))
  (volume.restrict (ball (0 : EucT (m + 1)) r ∩ {y | 0 < verticalCoord y})) := by
  have hpre : ball (0 : EucT (m + 1)) r ∩ {y | verticalCoord y < 0} = scrVertRefl m ⁻¹' (ball (0 :
    EucT (m + 1)) r ∩ {y | 0 < verticalCoord y}) := by
    ext y; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, verticalCoord_vertReflect]
    exact ⟨fun ⟨hB, hN⟩ ↦ ⟨mem_ball_vertReflect.mpr hB, by linarith⟩,
      fun ⟨hB, hP⟩ ↦ ⟨mem_ball_vertReflect.mp hB, by linarith⟩⟩
  rw [hpre]
  exact (scr_mp_vertReflect m).restrict_preimage_emb (scrVertRefl
    m).toHomeomorph.measurableEmbedding _

/-- Pushing forward any $w \in C^2(\mathbb{R}^{m+1})$ with vanishing vertical derivative on
$\{y_m = 0\} \cap B(0, \frac{3}{16}\chi.\mathrm{radius})$ along $\chi^{-1}$ produces a function
with vanishing inward normal derivative on $\partial\Omega \cap \chi(B(0, \frac{3}{16}
\chi.\mathrm{radius}))$. -/
theorem normalDeriv_zero_on_conormalChart_frontier {m : ℕ} {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ
  (Fin (m + 1)))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {z : EuclideanSpace ℝ (Fin (m +
  1))} (χ : ConormalChart m α Ω z) {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hw_cd : ContDiff ℝ 2
  w) (hw_norm : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 16 * χ.radius), verticalCoord
  y = 0 → fderiv ℝ w y (eLast m) = 0) : ∀ p ∈ frontier Ω ∩ (χ.homeomorph '' ball (0 :
  EuclideanSpace ℝ (Fin (m + 1))) (3 / 16 * χ.radius)), ⟪gradient (fun x ↦ w (χ.homeomorph.symm x))
  p, inwardUnitNormal Ω p⟫_ℝ = 0 := by
  rcases hasCkHolderDefiningBoundary_iff.mp hΩ with ⟨_, _, _, hr₀, _, _, hdef⟩
  rintro p ⟨hp_fr, y, hy_ball, hp_eq⟩
  have hy_cball : y ∈ closedBall (0 : EucT (m + 1)) χ.radius := ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith [χ.radius_pos]) ) hy_ball
  have hy_src : y ∈ χ.homeomorph.source := χ.closedBall_subset_source hy_cball
  have hp_map : χ.map y = p := by rw [← χ.coe_homeomorph]; exact hp_eq
  have hy0 : verticalCoord y = 0 := by rw [← χ.mem_frontier_iff y hy_cball, hp_map]; exact hp_fr
  have hp_tgt : p ∈ χ.homeomorph.target := by rw [← hp_eq]; exact χ.homeomorph.map_source hy_src
  have hsymm_p : χ.homeomorph.symm p = y := by rw [← hp_eq]; exact χ.homeomorph.left_inv hy_src
  let A : EucT (m + 1) →L[ℝ] EucT (m + 1) := fderiv ℝ χ.map y
  let B : EucT (m + 1) →L[ℝ] EucT (m + 1) := fderiv ℝ χ.homeomorph.symm p
  have hAB_id : A.comp B = ContinuousLinearMap.id ℝ (EucT (m + 1)) := by
    have hev : (fun x ↦ χ.map (χ.homeomorph.symm x)) =ᶠ[𝓝 p] id := by
      filter_upwards [χ.homeomorph.open_target.mem_nhds hp_tgt] with x hx
      rw [← χ.coe_homeomorph, χ.homeomorph.right_inv hx]; rfl
    have hcomp := fderiv_comp p (χ.contDiff_map.differentiable (by norm_num) _)
      ((χ.contDiffOn_symm.differentiableOn (by norm_num) p hp_tgt).differentiableAt
      (χ.homeomorph.open_target.mem_nhds hp_tgt))
    rw [hsymm_p] at hcomp; exact hcomp.symm.trans (hev.fderiv_eq.trans (fderiv_fun_id (𝕜 := ℝ)))
  let ν_p : EucT (m + 1) := inwardUnitNormal Ω p
  let u₀ : EucT (m + 1) := B ν_p
  have hAu₀ : A u₀ = ν_p := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using congrArg (fun L
      : EucT (m + 1) →L[ℝ] EucT (m + 1) ↦ L ν_p) hAB_id
  have hu₀_sum : u₀ = (∑ i : Fin m, u₀ i.castSucc • EuclideanSpace.single i.castSucc (1 : ℝ)) + u₀
    (Fin.last m) • eLast m := by
    rw [eLast_def, ← Fin.sum_univ_castSucc (fun a : Fin (m + 1) ↦ u₀ a • EuclideanSpace.single a (1
      : ℝ))]
    ext c; simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single c]
    · simp [EuclideanSpace.single]
    · intro a _ hac; simp [EuclideanSpace.single, hac.symm]
    · intro hc; exact (hc (Finset.mem_univ c)).elim
  let τ : EucT (m + 1) := ∑ i : Fin m, u₀ i.castSucc • A (EuclideanSpace.single i.castSucc 1)
  have hν_decomp : ν_p = τ + u₀ (Fin.last m) • A (eLast m) := by
    conv_lhs => rw [← hAu₀, hu₀_sum]
    rw [map_add, map_sum, map_smul]; simp only [τ, map_smul]
  have hτ_orth_last : ⟪τ, A (eLast m)⟫_ℝ = 0 := by
    simp only [τ, sum_inner, real_inner_smul_left]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [χ.conormal_orthog y hy0 i, mul_zero]
  obtain ⟨φ_p, hφ_cd, hφp, hgrad1, _, _, hΩ_eq, hfr_eq⟩ := hdef p hp_fr
  have hν_eq : ν_p = ‖gradient φ_p p‖⁻¹ • gradient φ_p p := inwardUnitNormal_eq_of_localDefining
    hr₀ (hφ_cd.of_le (by norm_num) ).contDiffOn hφp (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
    hgrad1)) hΩ_eq hfr_eq
  have hν_orth_tan : ∀ i : Fin m, ⟪ν_p, A (EuclideanSpace.single i.castSucc 1)⟫_ℝ = 0 := fun i ↦ by
    let e_i : EucT (m + 1) := EuclideanSpace.single i.castSucc (1 : ℝ)
    let γ : ℝ → EucT (m + 1) := fun s ↦ χ.map (y + s • e_i)
    have hγ0 : γ 0 = p := by simp [γ, hp_map]
    have hγ_cont : Continuous γ := χ.contDiff_map.continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const))
    have hev_cball : ∀ᶠ s in 𝓝 (0 : ℝ), y + s • e_i ∈ closedBall (0 : EucT (m + 1)) χ.radius :=
      Filter.eventually_of_mem ((isOpen_ball.preimage (continuous_const.add (continuous_id.smul
      continuous_const))).mem_nhds
        (by simpa using ball_subset_ball (by linarith [χ.radius_pos]) hy_ball))
        fun _ hs ↦ ball_subset_closedBall hs
    have hev_ball_p : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ ball p r₀ := hγ_cont.continuousAt.preimage_mem_nhds
        (by rw [hγ0]; exact isOpen_ball.mem_nhds (mem_ball_self hr₀))
    have hev_zero : (fun s ↦ φ_p (γ s)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [hev_cball, hev_ball_p] with s hs_cb hs_bp
      have hv0 : verticalCoord (y + s • e_i) = 0 := by
        rw [verticalCoord_add, hy0, zero_add, verticalCoord_apply_of_pos (Nat.succ_pos m)]
        have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ i.castSucc := fun h ↦ (ne_of_lt
          i.isLt) (congrArg Fin.val h).symm
        simp [e_i, EuclideanSpace.single, hne]
      have hfr_s : γ s ∈ frontier Ω ∩ ball p r₀ := ⟨(χ.mem_frontier_iff _ hs_cb).mpr hv0, hs_bp⟩
      rw [hfr_eq, mem_ofPred_eq] at hfr_s; exact hfr_s.2
    have hd_φγ : HasDerivAt (fun s ↦ φ_p (γ s)) ((fderiv ℝ φ_p p) (A e_i)) 0 :=
      (show HasFDerivAt φ_p (fderiv ℝ φ_p p) (γ 0) by
        rw [hγ0]; exact (hφ_cd.differentiable (by norm_num) p).hasFDerivAt).comp_hasDerivAt 0
        ((show HasFDerivAt χ.map A (y + (0 : ℝ) • e_i) by
          simpa using (χ.contDiff_map.differentiable (by norm_num) y).hasFDerivAt).comp_hasDerivAt
            0
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_i).const_add y))
    have hfd0 : (fderiv ℝ φ_p p) (A e_i) = 0 := hd_φγ.deriv.symm.trans (hev_zero.deriv_eq.trans
      (deriv_const (0 : ℝ) (0 : ℝ)))
    rw [hν_eq, real_inner_smul_left, show ⟪gradient φ_p p, A e_i⟫_ℝ = (fderiv ℝ φ_p p) (A e_i) by
      simp [gradient, InnerProductSpace.toDual_symm_apply], hfd0, mul_zero]
  have hν_orth_τ : ⟪ν_p, τ⟫_ℝ = 0 := by
    simp only [τ, inner_sum, real_inner_smul_right]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hν_orth_tan i, mul_zero]
  have hτ_zero : τ = 0 := by
    have hsub : τ = ν_p - u₀ (Fin.last m) • A (eLast m) := eq_sub_of_add_eq hν_decomp.symm
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    calc ⟪τ, τ⟫_ℝ = ⟪ν_p - u₀ (Fin.last m) • A (eLast m), τ⟫_ℝ := by rw [← hsub]
      _ = ⟪ν_p, τ⟫_ℝ - u₀ (Fin.last m) * ⟪A (eLast m), τ⟫_ℝ := by
          rw [inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [hν_orth_τ, real_inner_comm, hτ_orth_last, mul_zero, sub_zero]
  have hν_col : ν_p = u₀ (Fin.last m) • A (eLast m) := by rw [hν_decomp, hτ_zero, zero_add]
  let f_q : EucT (m + 1) → ℝ := fun x ↦ w (χ.homeomorph.symm x)
  have hf_comp : (fun z' ↦ f_q (χ.map z')) =ᶠ[𝓝 y] w := by
    filter_upwards [χ.homeomorph.open_source.mem_nhds hy_src] with z' hz'
    dsimp only [f_q]; rw [← χ.coe_homeomorph, χ.homeomorph.left_inv hz']
  have hdiff_fq : DifferentiableAt ℝ f_q p := (hw_cd.differentiable (by norm_num)
    (χ.homeomorph.symm p)).comp p ((χ.contDiffOn_symm.differentiableOn (by norm_num) p
    hp_tgt).differentiableAt (χ.homeomorph.open_target.mem_nhds hp_tgt))
  have hchain_fq : (fderiv ℝ f_q p).comp A = fderiv ℝ w y := by
    have h1 := fderiv_comp y (by rw [hp_map]; exact hdiff_fq) (χ.contDiff_map.differentiable
      (by norm_num) y)
    rw [hp_map] at h1; exact h1.symm.trans hf_comp.fderiv_eq
  have hfd_last : (fderiv ℝ f_q p) (A (eLast m)) = 0 := by
    simpa only [ContinuousLinearMap.comp_apply, hw_norm y hy_ball hy0] using congrArg (fun L : EucT
      (m + 1) →L[ℝ] ℝ ↦ L (eLast m)) hchain_fq
  change ⟪gradient f_q p, ν_p⟫_ℝ = 0
  rw [hν_col, real_inner_smul_right,
    show ⟪gradient f_q p, A (eLast m)⟫_ℝ = (fderiv ℝ f_q p) (A (eLast m)) by
      simp [gradient, InnerProductSpace.toDual_symm_apply], hfd_last, mul_zero]

/-- Pushes forward the symmetrized test function $\varphi + \varphi \circ \rho_m$ across a local
conormal chart $\chi$ to a compactly supported $v \in C^2_c(\mathbb{R}^{m+1})$ vanishing along with
$\nabla v$ on $\Omega \setminus \chi(B(0, r_2) \cap \{y_m > 0\})$. -/
theorem exists_symmetrized_pushforward_cpt {m : ℕ} {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin (m +
  1)))} {z : EuclideanSpace ℝ (Fin (m + 1))} (χ : ConormalChart m θ Ω z) {r₂ : ℝ} (hr₂_lt : r₂ <
  χ.radius) (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, isOpen_ball⟩, ℝ)) : ∃ v :
  EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ 2 v ∧ HasCompactSupport v ∧ (∀ x ∈ Ω, x ∉ χ.map ''
  (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂ ∩ {y | 0 < verticalCoord y}) → v x = 0 ∧ ∇ v x = 0)
  ∧ (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₂, v (χ.map y) = φ y + φ (scrVertRefl m y) ∧
  (fderiv ℝ χ.map y).adjoint (∇ v (χ.map y)) = ∇ (fun w ↦ φ w + φ (scrVertRefl m w)) y) := by
  let ψ : EucT (m + 1) → ℝ := fun y ↦ φ y + φ (scrVertRefl m y)
  have hψ_cd : ContDiff ℝ ∞ ψ := φ.contDiff.add (φ.contDiff.comp (scrVertRefl
    m).toContinuousLinearMap.contDiff)
  set K : Set (EucT (m + 1)) := tsupport (φ : EucT (m + 1) → ℝ) ∪ scrVertRefl m ⁻¹' tsupport (φ :
    EucT (m + 1) → ℝ)
  have hK_comp : IsCompact K := φ.hasCompactSupport.isCompact.union ((scrVertRefl
    m).toHomeomorph.isCompact_preimage.mpr φ.hasCompactSupport.isCompact)
  have hK_ball : K ⊆ ball (0 : EucT (m + 1)) r₂ := union_subset φ.tsupport_subset fun _ hy ↦
    mem_ball_vertReflect.mp (φ.tsupport_subset hy)
  have hK_src : K ⊆ χ.homeomorph.source := hK_ball.trans ((ball_subset_closedBall.trans
    (closedBall_subset_closedBall hr₂_lt.le)).trans χ.closedBall_subset_source)
  have hψ_zero_off_K : ∀ y ∉ K, ψ y = 0 := fun y hy ↦ by
    simp [ψ, image_eq_zero_of_notMem_tsupport (fun h ↦ hy (Or.inl h)),
      image_eq_zero_of_notMem_tsupport (fun h ↦ hy (Or.inr h))]
  set T : Set (EucT (m + 1)) := χ.homeomorph '' K
  have hT_comp : IsCompact T := hK_comp.image_of_continuousOn (χ.homeomorph.continuousOn.mono
    hK_src)
  have hT_closed : IsClosed T := hT_comp.isClosed
  have hT_tgt : T ⊆ χ.homeomorph.target := by
    rintro x ⟨y, hyK, rfl⟩; exact χ.homeomorph.map_source (hK_src hyK)
  let v : EucT (m + 1) → ℝ := χ.homeomorph.target.indicator (fun x ↦ ψ (χ.homeomorph.symm x))
  have hv_zero_off_T : ∀ x ∉ T, v x = 0 := fun x hx ↦ by
    dsimp only [v]
    by_cases hxt : x ∈ χ.homeomorph.target
    · rw [indicator_of_mem hxt]
      exact hψ_zero_off_K _ fun hKsymm ↦ hx ⟨χ.homeomorph.symm x, hKsymm, χ.homeomorph.right_inv
        hxt⟩
    · exact indicator_of_notMem hxt _
  have hv_cpt : HasCompactSupport v := HasCompactSupport.of_support_subset_isCompact hT_comp
    fun x hx ↦ by by_contra hnot; exact hx (hv_zero_off_T x hnot)
  have hv_cd2 : ContDiff ℝ 2 v := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hxt : x ∈ χ.homeomorph.target
    · exact ((hψ_cd.of_le (by simp)).contDiffAt.comp x
        (χ.contDiffOn_symm.contDiffAt (χ.homeomorph.open_target.mem_nhds hxt))
        ).congr_of_eventuallyEq (Filter.eventually_of_mem (χ.homeomorph.open_target.mem_nhds hxt)
          fun x' hx' ↦ indicator_of_mem hx' _)
    · exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
        (hT_closed.isOpen_compl.mem_nhds (fun hxT ↦ hxt (hT_tgt hxT)))
        fun x' hx' ↦ hv_zero_off_T x' hx')
  refine ⟨v, hv_cd2, hv_cpt, ?_, ?_⟩
  · intro x hxΩ hxnot
    have hxT : x ∉ T := by
      rintro ⟨y, hyK, rfl⟩
      have hy_cb : y ∈ closedBall (0 : EucT (m + 1)) χ.radius := closedBall_subset_closedBall
        hr₂_lt.le (ball_subset_closedBall (hK_ball hyK))
      have hy_pos : 0 < verticalCoord y := by
        rw [← χ.mem_domain_iff y hy_cb]; simpa only [χ.coe_homeomorph] using hxΩ
      exact hxnot ⟨y, ⟨hK_ball hyK, hy_pos⟩, by rw [← χ.coe_homeomorph]⟩
    have hev : v =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
      (hT_closed.isOpen_compl.mem_nhds hxT) fun x' hx' ↦ hv_zero_off_T x' hx'
    exact ⟨hv_zero_off_T x hxT, by simp [gradient, hev.fderiv_eq]⟩
  · intro y hy; have hy_src : y ∈ χ.homeomorph.source := χ.closedBall_subset_source
      (closedBall_subset_closedBall hr₂_lt.le (ball_subset_closedBall hy))
    have hmap_tgt : χ.map y ∈ χ.homeomorph.target := by
      rw [← χ.coe_homeomorph]; exact χ.homeomorph.map_source hy_src
    have hsymm_map : χ.homeomorph.symm (χ.map y) = y := by
      rw [← χ.coe_homeomorph]; exact χ.homeomorph.left_inv hy_src
    have hcomp_ev : (fun w ↦ v (χ.map w)) =ᶠ[𝓝 y] ψ := by
      filter_upwards [χ.homeomorph.open_source.mem_nhds hy_src] with w hw
      dsimp only [v]
      rw [indicator_of_mem (by rw [← χ.coe_homeomorph]; exact χ.homeomorph.map_source hw),
        show χ.homeomorph.symm (χ.map w) = w by
          rw [← χ.coe_homeomorph]; exact χ.homeomorph.left_inv hw]
    have hfd_comp : fderiv ℝ ψ y = (fderiv ℝ v (χ.map y)).comp (fderiv ℝ χ.map y) := by
      rw [← hcomp_ev.fderiv_eq]
      exact fderiv_comp y (hv_cd2.differentiable (by norm_num) (χ.map y))
        (χ.contDiff_map.differentiable (by norm_num) y)
    refine ⟨by dsimp only [v]; rw [indicator_of_mem hmap_tgt, hsymm_map], ext_inner_right ℝ fun w ↦
      ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_left, gradient, gradient,
      InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply, hfd_comp,
      ContinuousLinearMap.comp_apply]

private lemma exists_evenExtend_halfSpace_local {m : ℕ} (u_half : W1p volume ⟨{y : EucT (m + 1) | 0
  < verticalCoord y}, isOpen_lt continuous_const (continuous_verticalCoord_succ m)⟩ 2) : ∃ u_ext :
  W1p volume (⊤ : Opens (EucT (m + 1))) 2, (∀ᵐ y ∂volume, W1p.value u_ext y = {w : EucT (m + 1) | 0
  < verticalCoord w}.indicator (W1p.value u_half) y + {w : EucT (m + 1) | 0 < verticalCoord
  w}.indicator (W1p.value u_half) (scrVertRefl m y)) ∧ (∀ᵐ y ∂volume, W1p.gradient u_ext y = {w :
  EucT (m + 1) | 0 < verticalCoord w}.indicator (W1p.gradient u_half) y + scrVertRefl m ({w : EucT
  (m + 1) | 0 < verticalCoord w}.indicator (W1p.gradient u_half) (scrVertRefl m y))) := by
  let H_pos : Opens (EucT (m + 1)) := ⟨{y | 0 < verticalCoord y}, isOpen_lt continuous_const
    (continuous_verticalCoord_succ m)⟩
  have h_eq_half : (normalHalfSpace (E := EucT m) 0 : Set (WithLp 2 (ℝ × EucT m))) = (scrSplitEq
    m).toAffineIsometryEquiv ⁻¹' (H_pos : Set (EucT (m + 1))) := preimage_splitEquiv_upperHalf m
  have h_eq_top : ((⊤ : Opens (EucT (m + 1))) : Set (EucT (m + 1))) = (scrSplitEq
    m).symm.toAffineIsometryEquiv ⁻¹'
        ((⊤ : Opens (WithLp 2 (ℝ × EucT m))) : Set (WithLp 2 (ℝ × EucT m))) := by simp
  let u_prod := W1p.compAffineIsometryEquivL (scrSplitEq m).toAffineIsometryEquiv h_eq_half u_half
  let u_ext_prod : W1p volume ⊤ 2 := W1p.extendByReflectionL 0 u_prod
  let u_e : W1p volume ⊤ 2 := W1p.compAffineIsometryEquivL (scrSplitEq
    m).symm.toAffineIsometryEquiv h_eq_top u_ext_prod
  have hmp_symm : MeasurePreserving (scrSplitEq m).symm volume volume := (scrSplitEq
    m).symm.toAffineIsometryEquiv.measurePreserving
  have hmem1 : ∀ y : EucT (m + 1), (scrSplitEq m).symm y ∈ (normalHalfSpace (E := EucT m) 0 : Set
    (WithLp 2 (ℝ × EucT m))) ↔ y ∈ (H_pos : Set (EucT (m + 1))) := fun y ↦ by
    simp [mem_normalHalfSpace, scrSplitEq_symm_apply, H_pos]
  have hmem2 : ∀ y : EucT (m + 1), normalReflection (EucT m) 0 ((scrSplitEq m).symm y) ∈
    (normalHalfSpace (E := EucT m) 0 : Set (WithLp 2 (ℝ × EucT m))) ↔ scrVertRefl m y ∈ (H_pos :
    Set (EucT (m + 1))) := fun y ↦ by
    rw [SetLike.mem_coe, mem_normalHalfSpace, normalReflection_apply, scrSplitEq_symm_apply]
    change 0 < 2 * 0 - verticalCoord y ↔ 0 < verticalCoord (scrVertRefl m y)
    rw [verticalCoord_vertReflect]; ring_nf
  have hsp2 : ∀ y : EucT (m + 1), scrSplitEq m (normalReflection (EucT m) 0 ((scrSplitEq m).symm
    y)) = scrVertRefl m y := fun y ↦ by
    rw [splitEquiv_normalReflection, (scrSplitEq m).apply_symm_apply]
  refine ⟨u_e, ?_, ?_⟩
  · have h1 : W1p.value u_e =ᵐ[volume]
        fun y ↦ W1p.value u_ext_prod ((scrSplitEq m).symm y) := by
      simpa only [Opens.coe_top, Measure.restrict_univ,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv] using W1p.value_compAffineIsometryEquivL_ae
        (scrSplitEq m).symm.toAffineIsometryEquiv h_eq_top u_ext_prod
    have hI := (ae_eq_restrict_iff_indicator_ae_eq (normalHalfSpace (E := EucT m)
      0).isOpen.measurableSet).mp (W1p.value_compAffineIsometryEquivL_ae (scrSplitEq
      m).toAffineIsometryEquiv h_eq_half u_half)
    filter_upwards [h1, hmp_symm.quasiMeasurePreserving.ae (W1p.value_extendByReflectionL_ae 0
      u_prod), hmp_symm.quasiMeasurePreserving.ae hI, hmp_symm.quasiMeasurePreserving.ae
      ((measurePreserving_normalReflection (E := EucT m) 0).quasiMeasurePreserving.ae hI)] with y
      hy1 hy2 hy3 hy4
    rw [hy1, hy2, hy3, hy4]; congr 1
    · by_cases hyH : y ∈ {w : EucT (m + 1) | 0 < verticalCoord w}
      · rw [indicator_of_mem ((hmem1 y).mpr hyH), indicator_of_mem hyH]
        exact congrArg (W1p.value u_half) ((scrSplitEq m).apply_symm_apply y)
      · rw [indicator_of_notMem (mt (hmem1 y).mp hyH), indicator_of_notMem hyH]
    · by_cases hyH : scrVertRefl m y ∈ {w : EucT (m + 1) | 0 < verticalCoord w}
      · rw [indicator_of_mem ((hmem2 y).mpr hyH), indicator_of_mem hyH]
        exact congrArg (W1p.value u_half) (hsp2 y)
      · rw [indicator_of_notMem (mt (hmem2 y).mp hyH), indicator_of_notMem hyH]
  · have h1 : W1p.gradient u_e =ᵐ[volume]
        fun y ↦ scrSplitEq m (W1p.gradient u_ext_prod ((scrSplitEq m).symm y)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv,
        LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv,
        LinearIsometryEquiv.symm_symm] using W1p.gradient_compAffineIsometryEquivL_ae (scrSplitEq
        m).symm.toAffineIsometryEquiv h_eq_top u_ext_prod
    have hI := (ae_eq_restrict_iff_indicator_ae_eq (normalHalfSpace (E := EucT m)
      0).isOpen.measurableSet).mp (W1p.gradient_compAffineIsometryEquivL_ae (scrSplitEq
      m).toAffineIsometryEquiv h_eq_half u_half)
    filter_upwards [h1, hmp_symm.quasiMeasurePreserving.ae (W1p.gradient_extendByReflectionL_ae 0
      u_prod), hmp_symm.quasiMeasurePreserving.ae hI, hmp_symm.quasiMeasurePreserving.ae
      ((measurePreserving_normalReflection (E := EucT m) 0).quasiMeasurePreserving.ae hI)] with y
      hy1 hy2 hy3 hy4
    rw [hy1, hy2, map_add, splitEquiv_normalLinearReflection, hy3, hy4]; congr 1
    · by_cases hyH : y ∈ {w : EucT (m + 1) | 0 < verticalCoord w}
      · rw [indicator_of_mem ((hmem1 y).mpr hyH), indicator_of_mem hyH,
          LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv,
          LinearIsometryEquiv.coe_toAffineIsometryEquiv, (scrSplitEq m).apply_symm_apply]
        exact congrArg (W1p.gradient u_half) ((scrSplitEq m).apply_symm_apply y)
      · rw [indicator_of_notMem (mt (hmem1 y).mp hyH), indicator_of_notMem hyH, map_zero]
    · congr 1
      by_cases hyH : scrVertRefl m y ∈ {w : EucT (m + 1) | 0 < verticalCoord w}
      · rw [indicator_of_mem ((hmem2 y).mpr hyH), indicator_of_mem hyH,
          LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv,
          LinearIsometryEquiv.coe_toAffineIsometryEquiv, (scrSplitEq m).apply_symm_apply]
        exact congrArg (W1p.gradient u_half) (hsp2 y)
      · rw [indicator_of_notMem (mt (hmem2 y).mp hyH), indicator_of_notMem hyH, map_zero]

private lemma exists_localized_pullback_unbounded {m : ℕ} {θ : ℝ} {Ω : Set (EucT (m + 1))} (hΩ :
  IsOpen Ω) {z : EucT (m + 1)} (χ : ConormalChart m θ Ω z) (u : W1p volume ⟨Ω, hΩ⟩ 2) : ∃ u_half :
  W1p volume ⟨{y : EucT (m + 1) | 0 < verticalCoord y}, isOpen_lt continuous_const
  (continuous_verticalCoord_succ m)⟩ 2, (W1p.value u_half =ᵐ[volume.restrict (ball (0 : EucT (m +
  1)) (3 / 4 * χ.radius) ∩ {y | 0 < verticalCoord y})] fun y ↦ W1p.value u (χ.map y)) ∧
  (W1p.gradient u_half =ᵐ[volume.restrict (ball (0 : EucT (m + 1)) (3 / 4 * χ.radius) ∩ {y | 0 <
  verticalCoord y})] fun y ↦ (fderiv ℝ χ.map y).adjoint (W1p.gradient u (χ.map y))) := by
  let r₁ : ℝ := χ.radius
  let r₂ : ℝ := 3 / 4 * r₁
  have hr₁ : 0 < r₁ := χ.radius_pos
  let U_pos : Opens (EucT (m + 1)) := ⟨ball (0 : EucT (m + 1)) r₁ ∩ {y | 0 < verticalCoord y},
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_verticalCoord_succ m))⟩
  let H_pos : Opens (EucT (m + 1)) := ⟨{y | 0 < verticalCoord y}, isOpen_lt continuous_const
    (continuous_verticalCoord_succ m)⟩
  let B₂_pos : Set (EucT (m + 1)) := ball (0 : EucT (m + 1)) r₂ ∩ {y | 0 < verticalCoord y}
  have hU_le_H : U_pos ≤ H_pos := fun _ hy ↦ hy.2
  obtain ⟨c₀, hc₀, hdet⟩ := χ.det_lower; obtain ⟨L, _, hL⟩ := χ.fderiv_upper
  have hU_cball : (U_pos : Set (EucT (m + 1))) ⊆ closedBall (0 : EucT (m + 1)) r₁ := fun _ hy ↦
    ball_subset_closedBall hy.1
  have hΦ_diff : DifferentiableOn ℝ χ.map U_pos := (χ.contDiff_map.differentiable (by norm_num)
    ).differentiableOn
  have hΦ_inj : InjOn χ.map U_pos := by
    rw [← χ.coe_homeomorph]; exact χ.homeomorph.injOn.mono (hU_cball.trans
      χ.closedBall_subset_source)
  have hΦ_maps : MapsTo χ.map U_pos (⟨Ω, hΩ⟩ : Opens (EucT (m + 1))) := fun y hy ↦
    (χ.mem_domain_iff y (hU_cball hy)).mpr hy.2
  have hΦ_L : ∀ y ∈ (U_pos : Set (EucT (m + 1))), ‖fderiv ℝ χ.map y‖ ≤ L := fun y hy ↦ hL y
    (hU_cball hy)
  have hΦ_det : ∀ y ∈ (U_pos : Set (EucT (m + 1))), c₀ ≤ |(fderiv ℝ χ.map y).det| := fun y hy ↦
    hdet y (hU_cball hy)
  let η_b : ContDiffBump (0 : EucT (m + 1)) :=
    { rIn := 3 / 4 * r₁, rOut := 7 / 8 * r₁, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  obtain ⟨M_grad, hM_grad⟩ := (isCompact_closedBall (0 : EucT (m + 1)) (7 / 8 *
    r₁)).exists_bound_of_continuousOn (contDiff_gradient (k := 0) (η_b.contDiff (n :=
    1))).continuous.continuousOn
  let Mη : ℝ := max 1 M_grad
  have hMη_nn : 0 ≤ Mη := zero_le_one.trans (le_max_left _ _)
  have hη_bd : ∀ y, |(η_b : EucT (m + 1) → ℝ) y| ≤ Mη := fun y ↦ by
    rw [abs_of_nonneg η_b.nonneg]; exact η_b.le_one.trans (le_max_left _ _)
  have hη_gbd : ∀ y, ‖∇ (η_b : EucT (m + 1) → ℝ) y‖ ≤ Mη := fun y ↦ by
    by_cases hy : y ∈ closedBall (0 : EucT (m + 1)) (7 / 8 * r₁)
    · exact (hM_grad y hy).trans (le_max_right _ _)
    · rw [gradient, fderiv_of_notMem_tsupport ℝ (by rw [η_b.tsupport_eq]; exact hy),
        map_zero, norm_zero]
      exact hMη_nn
  have hη_supp : (H_pos : Set (EucT (m + 1))) ∩ tsupport (η_b : EucT (m + 1) → ℝ) ⊆ U_pos := by
    intro y ⟨hyH, hyS⟩; rw [η_b.tsupport_eq] at hyS
    exact ⟨closedBall_subset_ball (show η_b.rOut < r₁ by dsimp only [η_b]; linarith) hyS, hyH⟩
  have hη_one : ∀ y ∈ ball (0 : EucT (m + 1)) r₂, (η_b : EucT (m + 1) → ℝ) y = 1 ∧ ∇ (η_b : EucT (m
    + 1) → ℝ) y = 0 := fun y hy ↦ by
    have hev : (η_b : EucT (m + 1) → ℝ) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem
      (isOpen_ball.mem_nhds hy) fun w hw ↦ η_b.one_of_mem_closedBall (ball_subset_closedBall hw)
    exact ⟨η_b.one_of_mem_closedBall (ball_subset_closedBall hy), by simp [gradient,
      hev.fderiv_eq]⟩
  have hB₂_pos_H : B₂_pos ⊆ (H_pos : Set (EucT (m + 1))) := inter_subset_right
  have hB₂_pos_U : B₂_pos ⊆ (U_pos : Set (EucT (m + 1))) := fun _ ⟨hyB, hyP⟩ ↦ ⟨ball_subset_ball
    (by dsimp only [r₂]; linarith) hyB, hyP⟩
  have hpos_meas : MeasurableSet B₂_pos := measurableSet_ball.inter (isOpen_lt continuous_const
    (continuous_verticalCoord_succ m)).measurableSet
  let u_pull : W1p volume U_pos 2 := W1p.compL χ.map ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps
    hΦ_L hc₀ hΦ_det u
  let u_h : W1p volume H_pos 2 := W1p.localizeL hU_le_H η_b η_b.contDiff hMη_nn (fun y _ ↦ hη_bd y)
    (fun y _ ↦ hη_gbd y) hη_supp u_pull
  have hcomp_v := ae_restrict_of_ae_restrict_of_subset hB₂_pos_U (W1p.value_compL_ae χ.map
    ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L hc₀ hΦ_det u)
  have hcomp_g := ae_restrict_of_ae_restrict_of_subset hB₂_pos_U (W1p.gradient_compL_ae χ.map
    ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L hc₀ hΦ_det u)
  refine ⟨u_h, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hB₂_pos_H
      (W1p.value_localizeL_ae hU_le_H η_b.contDiff hMη_nn (fun y _ ↦ hη_bd y) (fun y _ ↦ hη_gbd y)
        hη_supp u_pull), hcomp_v, ae_restrict_mem hpos_meas] with y hy1 hy2 hy
    rw [hy1, indicator_of_mem (hB₂_pos_U hy), hy2, (hη_one y hy.1).1, one_smul]
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hB₂_pos_H
      (W1p.gradient_localizeL_ae hU_le_H η_b.contDiff hMη_nn (fun y _ ↦ hη_bd y) (fun y _ ↦ hη_gbd
        y) hη_supp u_pull), hcomp_v, hcomp_g, ae_restrict_mem hpos_meas]
      with y hy1 hyV hyG hy
    rw [hy1, indicator_of_mem (hB₂_pos_U hy), hyV, hyG, (hη_one y hy.1).1, (hη_one y hy.1).2,
      one_smul, smul_zero, add_zero]

/-- Pulls back any $u \in H^1(\Omega)$ along a local conormal chart $\chi$ on an arbitrary open
domain $\Omega \subseteq \mathbb{R}^{m+1}$ and reflects it evenly across $\{y_m = 0\}$ to obtain
$\hat{u} \in H^1(B(0, \frac{3}{4}\chi.\mathrm{radius}))$ with explicit upper and lower half-ball
value and gradient representations. -/
theorem exists_evenReflected_sob_unbounded {m : ℕ} {θ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin (m +
  1)))} (hΩ : IsOpen Ω) {z : EuclideanSpace ℝ (Fin (m + 1))} (χ : ConormalChart m θ Ω z) (u : W1p
  volume ⟨Ω, hΩ⟩ 2) : ∃ u_hat : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4 *
  χ.radius), isOpen_ball⟩ 2, (W1p.value u_hat =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin
  (m + 1))) (3 / 4 * χ.radius) ∩ {y | 0 < verticalCoord y})] fun y ↦ W1p.value u (χ.map y)) ∧
  (W1p.gradient u_hat =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4 *
  χ.radius) ∩ {y | 0 < verticalCoord y})] fun y ↦ (fderiv ℝ χ.map y).adjoint (W1p.gradient u (χ.map
  y))) ∧ (W1p.value u_hat =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4 *
  χ.radius) ∩ {y | verticalCoord y < 0})] fun y ↦ W1p.value u (χ.map (scrVertRefl m y))) ∧
  (W1p.gradient u_hat =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4 *
  χ.radius) ∩ {y | verticalCoord y < 0})] fun y ↦ scrVertRefl m ((fderiv ℝ χ.map (scrVertRefl m
  y)).adjoint (W1p.gradient u (χ.map (scrVertRefl m y))))) := by
  let r₂ : ℝ := 3 / 4 * χ.radius
  let H_set : Set (EucT (m + 1)) := {y | 0 < verticalCoord y}
  let B₂ : Opens (EucT (m + 1)) := ⟨ball (0 : EucT (m + 1)) r₂, isOpen_ball⟩
  let B₂_pos : Set (EucT (m + 1)) := ball (0 : EucT (m + 1)) r₂ ∩ H_set
  let B₂_neg : Set (EucT (m + 1)) := ball (0 : EucT (m + 1)) r₂ ∩ {y | verticalCoord y < 0}
  have hpos_meas : MeasurableSet B₂_pos := measurableSet_ball.inter (isOpen_lt continuous_const
    (continuous_verticalCoord_succ m)).measurableSet
  have hneg_meas : MeasurableSet B₂_neg := measurableSet_ball.inter (isOpen_lt
    (continuous_verticalCoord_succ m) continuous_const).measurableSet
  obtain ⟨u_half, hv_pos_half, hg_pos_half⟩ := exists_localized_pullback_unbounded hΩ χ u
  obtain ⟨u_ext, hval_ext, hgrad_ext⟩ := exists_evenExtend_halfSpace_local u_half
  let u_hat : W1p volume B₂ 2 := W1p.restrictL (le_top : B₂ ≤ ⊤) u_ext
  have hmp_neg_pos := measurePreserving_vertReflect_neg_pos_local m r₂
  have hv_r_pos := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : B₂_pos ⊆ B₂)
    (W1p.value_restrictL_ae (le_top : B₂ ≤ ⊤) u_ext)
  have hg_r_pos := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : B₂_pos ⊆ B₂)
    (W1p.gradient_restrictL_ae (le_top : B₂ ≤ ⊤) u_ext)
  have hv_r_neg := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : B₂_neg ⊆ B₂)
    (W1p.value_restrictL_ae (le_top : B₂ ≤ ⊤) u_ext)
  have hg_r_neg := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : B₂_neg ⊆ B₂)
    (W1p.gradient_restrictL_ae (le_top : B₂ ≤ ⊤) u_ext)
  have hρH : ∀ {y}, y ∈ H_set → scrVertRefl m y ∉ H_set := fun {y} hyP h ↦ by
    have h' : 0 < verticalCoord (scrVertRefl m y) := h
    rw [verticalCoord_vertReflect] at h'; linarith [show 0 < verticalCoord y from hyP]
  have hρN : ∀ {y}, verticalCoord y < 0 → scrVertRefl m y ∈ H_set ∧ y ∉ H_set := fun {y} hyN ↦ ⟨by
    change 0 < verticalCoord (scrVertRefl m y); rw [verticalCoord_vertReflect]; linarith, fun h ↦
    lt_asymm (show 0 < verticalCoord y from h) hyN⟩
  refine ⟨u_hat, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hv_r_pos, ae_restrict_of_ae hval_ext, hv_pos_half, ae_restrict_mem hpos_meas]
      with y hr he hh ⟨_, hyP⟩
    rw [hr, he, indicator_of_mem hyP, indicator_of_notMem (hρH hyP), add_zero, hh]
  · filter_upwards [hg_r_pos, ae_restrict_of_ae hgrad_ext, hg_pos_half, ae_restrict_mem hpos_meas]
      with y hr he hh ⟨_, hyP⟩
    rw [hr, he, indicator_of_mem hyP, indicator_of_notMem (hρH hyP), map_zero, add_zero, hh]
  · filter_upwards [hv_r_neg, ae_restrict_of_ae hval_ext,
      hmp_neg_pos.quasiMeasurePreserving.ae hv_pos_half, ae_restrict_mem hneg_meas]
      with y hr he hh ⟨_, hyN⟩
    rw [hr, he, indicator_of_notMem (hρN hyN).2, zero_add, indicator_of_mem (hρN hyN).1, hh]
  · filter_upwards [hg_r_neg, ae_restrict_of_ae hgrad_ext,
      hmp_neg_pos.quasiMeasurePreserving.ae hg_pos_half, ae_restrict_mem hneg_meas]
      with y hr he hh ⟨_, hyN⟩
    rw [hr, he, indicator_of_notMem (hρN hyN).2, zero_add, indicator_of_mem (hρN hyN).1, hh]

end ConormalChartTransfer

end PaperLib.ProbabilityTheory
