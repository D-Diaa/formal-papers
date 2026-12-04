/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.StablePLaplace.Basic

import PaperLib.Analysis.NonlinearPotentialPDE.StablePLaplace.Pohozaev
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# DFSV Liouville Theorems for Stable and Outside-Compact Stable `p`-Laplace Solutions

Proves the two main Damascelli–Farina–Sciunzi–Valdinoci (2009) Liouville theorems:

## Main declarations

* `TauCeti.PDE.eq_zero_of_isStableLaneEmdenPLaplaceOn_univ`: entire `C¹` stable solutions vanish
  identically for every `IsDFSVSubcritical N p lam`.
* `TauCeti.PDE.eq_zero_of_isStableLaneEmdenPLaplaceOutsideOn_univ`: entire `C¹` solutions stable
  outside a compact set `K` vanish identically for every `IsSobolevSubcriticalP N p lam`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

private lemma contOn_abs_rpow {E : Type*} [TopologicalSpace E] {Ω : Set E}
    {g : E → ℝ} {α : ℝ} (hα : 0 ≤ α) (hg : ContinuousOn g Ω) :
    ContinuousOn (fun x ↦ |g x| ^ α) Ω :=
  (continuous_abs.rpow_const fun _ ↦ Or.inr hα).comp_continuousOn hg

private lemma contOn_norm_rpow {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {Ω : Set E} {g : E → F} {α : ℝ} (hα : 0 ≤ α) (hg : ContinuousOn g Ω) :
    ContinuousOn (fun x ↦ ‖g x‖ ^ α) Ω :=
  hg.norm.rpow_const fun _ _ ↦ Or.inr hα

private lemma contOn_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    ContinuousOn (∇ u) Ω := fun _ hx ↦
  ((hu.contDiffAt (hΩ.mem_nhds hx)).gradient_right (m := 0) le_rfl).continuousAt.continuousWithinAt

private lemma intOn_cs {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {Ω L : Set E} (hΩ : IsOpen Ω)
    (hL : IsCompact L) (hLΩ : L ⊆ Ω) {g : E → ℝ} (hg : ContinuousOn g Ω)
    (hzero : ∀ x ∉ L, g x = 0) : IntegrableOn g Ω volume := by
  obtain ⟨M₀, hM₀⟩ := hL.exists_bound_of_continuousOn (hg.mono hLΩ)
  refine ((integrable_indicator_iff hL.measurableSet).mpr
    (integrableOn_const hL.measure_lt_top.ne :
      IntegrableOn (fun _ ↦ max M₀ 0) L volume)).integrableOn.mono'
    (hg.aestronglyMeasurable hΩ.measurableSet) ((ae_restrict_iff' hΩ.measurableSet).mpr
      (ae_of_all _ fun x _ ↦ by
        by_cases hx : x ∈ L
        · rw [indicator_of_mem hx]; exact (hM₀ x hx).trans (le_max_left _ _)
        · rw [indicator_of_notMem hx, hzero x hx, norm_zero]))

/-! ### 1. Caccioppoli–Young Estimates and Entire Stable DFSV Liouville Theorem -/

section EntireLiouville

private lemma contDiff_abs_rpow_mul {α : ℝ} (hα : 1 ≤ α) :
    ContDiff ℝ 1 (fun s : ℝ ↦ |s| ^ (α - 1) * s) :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_abs_rpow_mul hα t).differentiableAt, by
    rw [show (deriv fun s : ℝ ↦ |s| ^ (α - 1) * s) = fun t ↦ α * |t| ^ (α - 1) from
      funext fun t ↦ (hasDerivAt_abs_rpow_mul hα t).deriv]
    exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hα))⟩

private lemma contDiff_abs_rpow_mul_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {u η : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) {α : ℝ} (hα : 1 ≤ α)
    (hη : ContDiff ℝ 1 η) (hηs : tsupport η ⊆ Ω) :
    ContDiff ℝ 1 (fun y ↦ (|u y| ^ (α - 1) * u y) * η y) := by
  rw [show (fun y ↦ (|u y| ^ (α - 1) * u y) * η y) =
      fun y ↦ η y • ((fun s : ℝ ↦ |s| ^ (α - 1) * s) ∘ u) y from funext fun _ ↦ mul_comm _ _]
  exact ((contDiff_abs_rpow_mul hα).comp_contDiffOn hu).contDiff_smul_of_tsupport_subset hΩ
    hη.contDiffOn hηs

private lemma gradient_abs_rpow_mul_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {u η : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    {α : ℝ} (hα : 1 ≤ α) {x : E} (hx : x ∈ Ω) (hη : ContDiff ℝ 1 η) :
    ∇ (fun y ↦ (|u y| ^ (α - 1) * u y) * η y) x =
      (α * |u x| ^ (α - 1) * η x) • ∇ u x + (|u x| ^ (α - 1) * u x) • ∇ η x := by
  have hmul := ((hasDerivAt_abs_rpow_mul hα (u x)).comp_hasFDerivAt x
    ((hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt).mul
    (hη.differentiable one_ne_zero x).hasFDerivAt
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, show (fun y ↦ (|u y| ^ (α - 1) * u y) * η y) =
    ((fun s : ℝ ↦ |s| ^ (α - 1) * s) ∘ u) * η from rfl, hmul.fderiv]
  ext v; simp only [add_apply, smul_apply, Function.comp_apply, smul_eq_mul, toDual_apply_apply,
    inner_add_left, inner_smul_left, conj_trivial, inner_gradient_left]; ring

private lemma abs_rpow_mul_abs_rpow_mul_eq {a b t : ℝ} (hsum : a + b ≠ 0) :
    (|t| ^ (a - 1) * t) * (|t| ^ (b - 1) * t) = |t| ^ (a + b) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow hsum]
  · have ht0 : 0 < |t| := abs_pos.mpr ht
    calc (|t| ^ (a - 1) * t) * (|t| ^ (b - 1) * t)
        = |t| ^ (a - 1) * |t| ^ (b - 1) * |t| ^ 2 := by rw [sq_abs t]; ring
      _ = |t| ^ (a - 1) * |t| ^ (b - 1) * |t| ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = |t| ^ (a + b) := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring

private lemma weighted_young_le {a b p q δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ)
    (hpq : p.HolderConjugate q) :
    a * b ≤ δ * (a ^ p / p) + δ ^ (1 - q) * (b ^ q / q) := by
  have hp_pos : 0 < p := hpq.pos; let d : ℝ := δ ^ (1 / p); have hd : 0 < d := by positivity
  have hy := Real.young_inequality_of_nonneg (mul_nonneg hd.le ha)
    (mul_nonneg (inv_nonneg.mpr hd.le) hb) hpq
  have hprod : (d * a) * (d⁻¹ * b) = a * b := by field_simp [hd.ne']
  have hd_p : (d * a) ^ p / p = δ * (a ^ p / p) := by
    rw [Real.mul_rpow hd.le ha, show d ^ p = δ by
      dsimp [d]; rw [← Real.rpow_mul hδ.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]]; ring
  have hd_q : (d⁻¹ * b) ^ q / q = δ ^ (1 - q) * (b ^ q / q) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hd.le) hb, show (d⁻¹) ^ q = δ ^ (1 - q) by
      dsimp [d]; rw [← Real.rpow_neg hδ.le, ← Real.rpow_mul hδ.le]
      congr 1; have hinv := hpq.inv_add_inv_eq_one
      field_simp [hp_pos.ne', hpq.symm.ne_zero] at hinv ⊢; linarith]; ring
  linarith

private lemma complete_square_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B P : ℝ} (hA : 0 < A) (X Y : E) :
    -A * ‖X‖ ^ 2 + B * ⟪X, Y⟫_ℝ + P * ‖Y‖ ^ 2 ≤ (P + B ^ 2 / (4 * A)) * ‖Y‖ ^ 2 := by
  have h0 : 0 ≤ A * ‖X - (B / (2 * A)) • Y‖ ^ 2 := mul_nonneg hA.le (sq_nonneg _)
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
    mul_add, mul_sub, show A * ((B / (2 * A)) ^ 2 * ‖Y‖ ^ 2) = (B ^ 2 / (4 * A)) * ‖Y‖ ^ 2 by
      field_simp [hA.ne']; ring,
    show A * (2 * (B / (2 * A) * ⟪X, Y⟫_ℝ)) = B * ⟪X, Y⟫_ℝ by field_simp [hA.ne']] at h0; linarith

private lemma young_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 0 < γ) (X Y : E) :
    -2 * ⟪X, Y⟫_ℝ ≤ (γ / 2) * ‖X‖ ^ 2 + (2 / γ) * ‖Y‖ ^ 2 := by
  have h0 : 0 ≤ ‖(γ / 2) ^ (1 / 2 : ℝ) • X + (2 / γ) ^ (1 / 2 : ℝ) • Y‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow, mul_pow,
    inner_smul_left, inner_smul_right, conj_trivial] at h0
  have h1 : ((γ / 2) ^ (1 / 2 : ℝ)) ^ 2 = γ / 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; norm_num
  have h2 : ((2 / γ) ^ (1 / 2 : ℝ)) ^ 2 = 2 / γ := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; norm_num
  have h3 : (γ / 2) ^ (1 / 2 : ℝ) * (2 / γ) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (γ / 2) * (2 / γ) = 1 by field_simp [hγ.ne'], Real.one_rpow]
  rw [← mul_assoc _ _ ⟪X, Y⟫_ℝ, h3, one_mul, h1, h2] at h0; nlinarith

private lemma dfsv_caccioppoli_pointwise {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p γ θ A B : ℝ} (hp : 2 < p) (hγ : 1 ≤ γ)
    (hA : 0 < A) (hA_def : A = θ * γ - (p - 1) * ((γ + 1) / 2) ^ 2)
    (hB_def : B = (p - 1) * (γ + 1) - 2 * θ) {Ω : Set E} (hΩ : IsOpen Ω)
    {u η : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) (hη : ContDiff ℝ 1 η) {x : E} (hx : x ∈ Ω) :
    let φ : E → ℝ := fun y ↦ (|u y| ^ ((γ - 1) / 2) * u y) * η y
    let ψ : E → ℝ := fun y ↦ (|u y| ^ (γ - 1) * u y) * η y ^ 2
    (‖∇ u x‖ ^ (p - 2) * ‖∇ φ x‖ ^ 2 + (p - 2) * ‖∇ u x‖ ^ (p - 4) * (⟪∇ u x, ∇ φ x⟫_ℝ) ^ 2) -
        θ * ⟪pLaplaceVec p (∇ u x), ∇ ψ x⟫_ℝ ≤
      (p - 1 + B ^ 2 / (4 * A)) * (|u x| ^ (γ + 1) * ‖∇ u x‖ ^ (p - 2) * ‖∇ η x‖ ^ 2) ∧
    (γ / 2) * (|u x| ^ (γ - 1) * η x ^ 2 * ‖∇ u x‖ ^ p) ≤ ⟪pLaplaceVec p (∇ u x), ∇ ψ x⟫_ℝ +
      (2 / γ) * (|u x| ^ (γ + 1) * ‖∇ u x‖ ^ (p - 2) * ‖∇ η x‖ ^ 2) := by
  intro φ ψ
  have hφ_grad : ∇ φ x = ((γ + 1) / 2 * |u x| ^ ((γ - 1) / 2) * η x) • ∇ u x +
      (|u x| ^ ((γ - 1) / 2) * u x) • ∇ η x := by
    simpa only [φ, show (γ + 1) / 2 - 1 = (γ - 1) / 2 by ring] using
      gradient_abs_rpow_mul_mul hΩ hu (by linarith : 1 ≤ (γ + 1) / 2) hx hη
  have hψ_grad : ∇ ψ x = (γ * |u x| ^ (γ - 1) * η x ^ 2) • ∇ u x +
      (2 * (|u x| ^ (γ - 1) * u x) * η x) • ∇ η x := by
    have h1 := gradient_abs_rpow_mul_mul hΩ hu hγ hx (hη.pow 2)
    have hη2 : ∇ (fun y ↦ η y ^ 2) x = (2 * η x) • ∇ η x := by
      apply (InnerProductSpace.toDual ℝ E).injective
      rw [toDual_gradient, ((hη.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
      ext v; simp [mul_comm]
    rw [hη2, smul_smul] at h1; simpa [ψ, mul_assoc, mul_left_comm, mul_comm] using h1
  let X : E := (|u x| ^ ((γ - 1) / 2) * η x * ‖∇ u x‖ ^ ((p - 2) / 2)) • ∇ u x
  let Y : E := (|u x| ^ ((γ - 1) / 2) * u x * ‖∇ u x‖ ^ ((p - 2) / 2)) • ∇ η x
  have hu_sq : |u x| ^ ((γ - 1) / 2) * |u x| ^ ((γ - 1) / 2) = |u x| ^ (γ - 1) := by
    rcases eq_or_ne (γ - 1) 0 with h0 | hne
    · simp [h0]
    · rw [← Real.rpow_add' (abs_nonneg _) (mt (fun h ↦ by linarith) hne)]; ring_nf
  have hux_sq : (|u x| ^ ((γ - 1) / 2) * u x) ^ 2 = |u x| ^ (γ + 1) := by
    rw [mul_pow, ← sq_abs (u x), ← Real.rpow_two (|u x| ^ _), ← Real.rpow_two |u x|,
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_add' (abs_nonneg _) (by linarith)]; ring_nf
  have hg_sq : ‖∇ u x‖ ^ ((p - 2) / 2) * ‖∇ u x‖ ^ ((p - 2) / 2) = ‖∇ u x‖ ^ (p - 2) := by
    rw [← Real.rpow_add' (norm_nonneg _) (by linarith : (p - 2) / 2 + (p - 2) / 2 ≠ 0)]; ring_nf
  have hg_p : ‖∇ u x‖ ^ (p - 2) * ‖∇ u x‖ ^ 2 = ‖∇ u x‖ ^ p := by
    rw [← Real.rpow_two ‖∇ u x‖, ← Real.rpow_add' (norm_nonneg _) (by linarith)]; ring_nf
  have hX_sq : ‖X‖ ^ 2 = |u x| ^ (γ - 1) * η x ^ 2 * ‖∇ u x‖ ^ p := by
    dsimp [X]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, mul_pow,
      sq (|u x| ^ _), hu_sq, sq (‖∇ u x‖ ^ _), hg_sq, mul_assoc _ _ (‖∇ u x‖ ^ 2), hg_p]
  have hXY : ⟪X, Y⟫_ℝ = |u x| ^ (γ - 1) * u x * η x * ‖∇ u x‖ ^ (p - 2) * ⟪∇ u x, ∇ η x⟫_ℝ := by
    dsimp [X, Y]; rw [inner_smul_left, inner_smul_right, conj_trivial]; calc
      _ = (|u x| ^ ((γ - 1) / 2) * |u x| ^ ((γ - 1) / 2)) * u x * η x *
            (‖∇ u x‖ ^ ((p - 2) / 2) * ‖∇ u x‖ ^ ((p - 2) / 2)) * ⟪∇ u x, ∇ η x⟫_ℝ := by ring
      _ = _ := by rw [hu_sq, hg_sq]
  have hY_sq : ‖Y‖ ^ 2 = |u x| ^ (γ + 1) * ‖∇ u x‖ ^ (p - 2) * ‖∇ η x‖ ^ 2 := by
    dsimp [Y]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, hux_sq, sq, hg_sq]
  have hstab_pt : ‖∇ u x‖ ^ (p - 2) * ‖∇ φ x‖ ^ 2 =
      ((γ + 1) / 2) ^ 2 * ‖X‖ ^ 2 + (γ + 1) * ⟪X, Y⟫_ℝ + ‖Y‖ ^ 2 := by
    have hsm : ‖∇ u x‖ ^ ((p - 2) / 2) • ∇ φ x = ((γ + 1) / 2) • X + Y := by
      simp only [X, Y, hφ_grad, smul_add, smul_smul]; congr 1 <;> congr 1 <;> ring
    rw [show ‖∇ u x‖ ^ (p - 2) * ‖∇ φ x‖ ^ 2 = ‖‖∇ u x‖ ^ ((p - 2) / 2) • ∇ φ x‖ ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_pow,
        sq (‖∇ u x‖ ^ _), hg_sq], hsm, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_left, conj_trivial]; ring
  have hweak_pt : ⟪pLaplaceVec p (∇ u x), ∇ ψ x⟫_ℝ = γ * ‖X‖ ^ 2 + 2 * ⟪X, Y⟫_ℝ := by
    rw [pLaplaceVec_def, hψ_grad, inner_smul_left, inner_add_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial, hX_sq, hXY]; calc
      _ = γ * (|u x| ^ (γ - 1) * η x ^ 2 * (‖∇ u x‖ ^ (p - 2) * ‖∇ u x‖ ^ 2)) +
            2 * (|u x| ^ (γ - 1) * u x * η x * ‖∇ u x‖ ^ (p - 2) * ⟪∇ u x, ∇ η x⟫_ℝ) := by ring
      _ = _ := by rw [hg_p]
  have hsec_le := mul_le_mul_of_nonneg_left (norm_rpow_mul_inner_sq_le hp (∇ u x) (∇ φ x))
    (by linarith : 0 ≤ p - 2)
  refine ⟨?_, by
    rw [← hX_sq, ← hY_sq, hweak_pt]; linarith [young_inner_le (by linarith : 0 < γ) X Y]⟩
  rw [← hY_sq]; have hlin : (p - 1) * (‖∇ u x‖ ^ (p - 2) * ‖∇ φ x‖ ^ 2) -
      θ * ⟪pLaplaceVec p (∇ u x), ∇ ψ x⟫_ℝ = -A * ‖X‖ ^ 2 + B * ⟪X, Y⟫_ℝ + (p - 1) * ‖Y‖ ^ 2 := by
    rw [hstab_pt, hweak_pt, hA_def, hB_def]; ring
  linarith [complete_square_le (B := B) (P := p - 1) hA X Y]

private lemma dfsv_young_pointwise {p lam γ : ℝ} {m : ℕ} {C₁ : ℝ} (hp : 2 < p)
    (hlam : p - 1 < lam) (hγ : 1 ≤ γ) (hC₁ : 0 < C₁) (hm2 : 2 ≤ m)
    (hm_ge : p * (lam + γ) / (2 * (lam + 1 - p)) ≤ (m : ℝ)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {a b φ g : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ φ → φ ≤ 1 → 0 ≤ g →
      C₁ * (m : ℝ) ^ 2 * a ^ (γ + 1) * b ^ (p - 2) * φ ^ (2 * m - 2) * g ^ 2 ≤
        (1 / 2) * ((a ^ (lam + γ) + a ^ (γ - 1) * b ^ p) * φ ^ (2 * m)) +
          C₂ * g ^ (p * (lam + γ) / (lam + 1 - p)) := by
  have hp_pos : 0 < p := by linarith
  have hden : 0 < lam + 1 - p := by linarith
  have hgp : 0 < γ + p - 1 := by linarith
  have hlg : 0 < lam + γ := by linarith
  have h2mp : p < 2 * (m : ℝ) := by
    have h1 := (one_lt_div hden).mpr (by linarith : lam + 1 - p < lam + γ)
    have h2 : p / 2 < p * (lam + γ) / (2 * (lam + 1 - p)) :=
      (lt_mul_of_one_lt_right (by positivity : 0 < p / 2) h1).trans_eq (by field_simp [hden.ne'])
    linarith
  set r₁ := p / (p - 2); set r₁' := p / 2
  have hr₁ : r₁.HolderConjugate r₁' := by
    rw [Real.holderConjugate_iff]; exact ⟨(one_lt_div (by linarith)).mpr (by linarith),
      by dsimp [r₁, r₁']; field_simp [(by linarith : p - 2 ≠ 0), hp_pos.ne']; ring⟩
  set r₂ := (lam + γ) / (γ + p - 1); set r₂' := (lam + γ) / (lam + 1 - p)
  have hr₂ : r₂.HolderConjugate r₂' := by
    rw [Real.holderConjugate_iff]; exact ⟨(one_lt_div hgp).mpr (by linarith),
      by dsimp [r₂, r₂']; field_simp [hgp.ne', hden.ne']; ring⟩
  set K₂ := (r₁ / 2) ^ (1 - r₁') * (C₁ * (m : ℝ) ^ 2) ^ r₁' / r₁'
  have hr₁_pos : 0 < r₁ := div_pos hp_pos (by linarith)
  have hr₂_pos : 0 < r₂ := div_pos hlg hgp
  refine ⟨(r₂ / 2) ^ (1 - r₂') * K₂ ^ r₂' / r₂', by positivity, fun {a b φ g} ha hb hφ0 hφ1 hg ↦ ?_⟩
  have he_phi : 2 * (m : ℝ) * (p - 2) / p + (2 * (m : ℝ) - p) * (2 / p) = 2 * (m : ℝ) - 2 := by
    field_simp [hp_pos.ne']; ring
  have he_a : (γ - 1) * (p - 2) / p + 2 * (γ + p - 1) / p = γ + 1 := by
    field_simp [hp_pos.ne']; ring
  let u₁ := a ^ ((γ - 1) * (p - 2) / p) * b ^ (p - 2) * φ ^ (2 * (m : ℝ) * (p - 2) / p)
  let v₁ := C₁ * (m : ℝ) ^ 2 * a ^ (2 * (γ + p - 1) / p) *
    φ ^ ((2 * (m : ℝ) - p) * (2 / p)) * g ^ 2
  have hy1 := weighted_young_le (a := u₁) (b := v₁) (by positivity) (by positivity)
    (half_pos hr₁_pos) hr₁
  have hu₁_pow : (r₁ / 2) * (u₁ ^ r₁ / r₁) = (1 / 2) * (a ^ (γ - 1) * b ^ p * φ ^ (2 * m)) := by
    dsimp [u₁]; rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha, ← Real.rpow_mul hb,
      ← Real.rpow_mul hφ0, ← Real.rpow_natCast φ (2 * m),
      show (γ - 1) * (p - 2) / p * r₁ = γ - 1 by
        dsimp [r₁]; field_simp [hp_pos.ne', (by linarith : p - 2 ≠ 0)],
      show (p - 2) * r₁ = p by dsimp [r₁]; field_simp [(by linarith : p - 2 ≠ 0)],
      show 2 * (m : ℝ) * (p - 2) / p * r₁ = ((2 * m : ℕ) : ℝ) by
        dsimp [r₁]; push_cast; field_simp [hp_pos.ne', (by linarith : p - 2 ≠ 0)]]
    field_simp [hr₁.ne_zero]
  have hv₁_pow : (r₁ / 2) ^ (1 - r₁') * (v₁ ^ r₁' / r₁') =
      K₂ * a ^ (γ + p - 1) * φ ^ (2 * (m : ℝ) - p) * g ^ p := by
    dsimp [v₁, K₂]; rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul ha, ← Real.rpow_mul hφ0, ← Real.rpow_two g, ← Real.rpow_mul hg,
      show 2 * (γ + p - 1) / p * r₁' = γ + p - 1 by dsimp [r₁']; field_simp [hp_pos.ne'],
      show (2 * (m : ℝ) - p) * (2 / p) * r₁' = 2 * (m : ℝ) - p by
        dsimp [r₁']; field_simp [hp_pos.ne'],
      show (2 : ℝ) * r₁' = p by dsimp [r₁']; ring]; ring
  have hφ_le : φ ^ (2 * (m : ℝ) - p) ≤ φ ^ (2 * (m : ℝ) / r₂) := by
    have hexp : 2 * (m : ℝ) / r₂ ≤ 2 * (m : ℝ) - p := by
      have hmul := (div_le_iff₀ (by positivity : 0 < 2 * (lam + 1 - p))).mp hm_ge
      dsimp [r₂]; rw [div_div_eq_mul_div, div_le_iff₀ hlg]; linarith
    rcases eq_or_lt_of_le hφ0 with rfl | hφ_pos
    · rw [Real.zero_rpow (by linarith), Real.zero_rpow (div_pos (by positivity) hr₂_pos).ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hφ_pos hφ1 hexp
  let u₂ := a ^ (γ + p - 1) * φ ^ (2 * (m : ℝ) / r₂); let v₂ := K₂ * g ^ p
  have hy2 := weighted_young_le (a := u₂) (b := v₂) (by positivity) (by positivity)
    (half_pos hr₂_pos) hr₂
  have hu₂_pow : (r₂ / 2) * (u₂ ^ r₂ / r₂) = (1 / 2) * (a ^ (lam + γ) * φ ^ (2 * m)) := by
    dsimp [u₂]; rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha,
      ← Real.rpow_mul hφ0, ← Real.rpow_natCast φ (2 * m),
      show (γ + p - 1) * r₂ = lam + γ by dsimp [r₂]; field_simp [hgp.ne'],
      show 2 * (m : ℝ) / r₂ * r₂ = ((2 * m : ℕ) : ℝ) by push_cast; field_simp [hr₂.ne_zero]]
    field_simp [hr₂.ne_zero]
  have hv₂_pow : (r₂ / 2) ^ (1 - r₂') * (v₂ ^ r₂' / r₂') =
      ((r₂ / 2) ^ (1 - r₂') * K₂ ^ r₂' / r₂') * g ^ (p * (lam + γ) / (lam + 1 - p)) := by
    dsimp [v₂]; rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hg,
      show p * r₂' = p * (lam + γ) / (lam + 1 - p) by dsimp [r₂']; ring]; ring
  have hprod1 : C₁ * (m : ℝ) ^ 2 * a ^ (γ + 1) * b ^ (p - 2) * φ ^ (2 * m - 2) * g ^ 2 =
      u₁ * v₁ := by
    dsimp [u₁, v₁]; rw [← Real.rpow_natCast φ (2 * m - 2),
      show ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 by push_cast [(by omega : 2 ≤ 2 * m)]; ring,
      ← he_phi, Real.rpow_add' hφ0 (by rw [he_phi]; linarith),
      show a ^ (γ + 1) = a ^ ((γ - 1) * (p - 2) / p) * a ^ (2 * (γ + p - 1) / p) by
        rw [← he_a, Real.rpow_add' ha (by rw [he_a]; linarith)]]; ring
  have hle_2 : K₂ * a ^ (γ + p - 1) * φ ^ (2 * (m : ℝ) - p) * g ^ p ≤ u₂ * v₂ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_le (by positivity))
      (by positivity)).trans_eq (by dsimp [u₂, v₂]; ring)
  rw [← hprod1, hu₁_pow, hv₁_pow] at hy1; rw [hu₂_pow, hv₂_pow] at hy2; linarith

private lemma dfsv_power_bound_outside {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {p lam c γ : ℝ} (hp : 2 < p)
    (hc : 0 < c) (hlam : p - 1 < lam) (hγ : 1 ≤ γ)
    (hstab_exp : ((γ + 1) / 2) ^ 2 < (lam / (p - 1)) * γ)
    {Ω K : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : IsStableLaneEmdenPLaplaceOutsideOn p lam c Ω K u) :
    ∃ (m : ℕ) (C₂ : ℝ), 2 ≤ m ∧ 0 < C₂ ∧
      ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω \ K →
        (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
        ∫ x in Ω, (|u x| ^ (lam + γ) + |u x| ^ (γ - 1) * ‖∇ u x‖ ^ p) * φ x ^ (2 * m) ≤
          C₂ * ∫ x in Ω, ‖∇ φ x‖ ^ (p * (lam + γ) / (lam + 1 - p)) := by
  obtain ⟨hsol, hstab⟩ := (isStableLaneEmdenPLaplaceOutsideOn_iff _ _ _ _ _ _).mp hu
  obtain ⟨hu_cd, hweak_eq⟩ := (isWeakLaneEmdenPLaplaceSolOn_iff _ _ _ _ _).mp hsol
  have hp1_pos : 0 < p - 1 := by linarith
  have hmul_exp : (p - 1) * ((γ + 1) / 2) ^ 2 < lam * γ := by
    have h1 := mul_lt_mul_of_pos_left hstab_exp hp1_pos
    rwa [← mul_assoc, mul_div_cancel₀ _ hp1_pos.ne'] at h1
  let θ := ((p - 1) * ((γ + 1) / 2) ^ 2 / γ + lam) / 2
  have hθ_lt : θ < lam := by
    have hdiv := (div_lt_iff₀ (by linarith : 0 < γ)).mpr hmul_exp; dsimp [θ]; linarith
  have hA_pos : 0 < θ * γ - (p - 1) * ((γ + 1) / 2) ^ 2 := by
    dsimp [θ]; field_simp [(by linarith : γ ≠ 0)]; linarith
  set A := θ * γ - (p - 1) * ((γ + 1) / 2) ^ 2; set B := (p - 1) * (γ + 1) - 2 * θ
  set K₀ := (p - 1 + B ^ 2 / (4 * A)) / (c * (lam - θ))
  have hK₀_pos : 0 < K₀ := div_pos (by positivity) (mul_pos hc (sub_pos.mpr hθ_lt))
  set C₁ := K₀ + (2 * c * K₀ / γ + 4 / γ ^ 2)
  set m := max 2 ⌈p * (lam + γ) / (2 * (lam + 1 - p))⌉₊
  have hm2 : 2 ≤ m := le_max_left _ _; have hm_ne : m ≠ 0 := by omega
  obtain ⟨C₂, hC₂, hyoung⟩ := dfsv_young_pointwise hp hlam hγ (by positivity : 0 < C₁) hm2
    ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _))
  refine ⟨m, 2 * C₂, hm2, by positivity, fun φ hφ hφc hφs hφ0 hφ1 ↦ ?_⟩
  have hgrad_u := contOn_grad hΩ hu_cd
  have hL := hφc.isCompact; have hφ_Ω := hφs.trans sdiff_subset
  have hden_pos : 0 < lam + 1 - p := by linarith
  have hlg_pos : 0 < lam + γ := by linarith
  have hintOn : ∀ {f : E → ℝ}, ContinuousOn f Ω → (∀ x ∉ tsupport φ, f x = 0) →
      IntegrableOn f Ω volume := fun hc hz ↦ intOn_cs hΩ hL hφ_Ω hc hz
  let η : E → ℝ := fun x ↦ φ x ^ m; have hη := hφ.pow m
  have hηc := hφc.comp_left (zero_pow hm_ne)
  have hsub_η := tsupport_comp_subset (g := fun t : ℝ ↦ t ^ m) (zero_pow hm_ne) φ
  have hηs : tsupport η ⊆ Ω \ K := hsub_η.trans hφs
  have hη2s := (tsupport_comp_subset (g := fun t : ℝ ↦ t ^ 2) (by norm_num) η).trans hηs
  let φ₀ : E → ℝ := fun y ↦ (|u y| ^ ((γ - 1) / 2) * u y) * η y
  let ψ : E → ℝ := fun y ↦ (|u y| ^ (γ - 1) * u y) * η y ^ 2
  have hφ₀_cd : ContDiff ℝ 1 φ₀ := by
    simpa only [φ₀, show (γ + 1) / 2 - 1 = (γ - 1) / 2 by ring] using
      contDiff_abs_rpow_mul_mul hΩ hu_cd (by linarith : 1 ≤ (γ + 1) / 2) hη
        (hηs.trans sdiff_subset)
  have hψ_cd := contDiff_abs_rpow_mul_mul hΩ hu_cd hγ (hη.pow 2) (hη2s.trans sdiff_subset)
  have hweak_ψ := hweak_eq ψ hψ_cd ((hηc.comp_left (zero_pow two_ne_zero)).mul_left)
    ((tsupport_mul_subset_right (f := fun y ↦ |u y| ^ (γ - 1) * u y)).trans
      (hη2s.trans sdiff_subset))
  have hstab_φ₀ := hstab φ₀ hφ₀_cd (hηc.mul_left)
    ((tsupport_mul_subset_right (f := fun y ↦ |u y| ^ ((γ - 1) / 2) * u y)).trans hηs)
  have hint_u_lam : IntegrableOn (fun x ↦ |u x| ^ (lam + γ) * η x ^ 2) Ω volume :=
    hintOn ((contOn_abs_rpow (by linarith) hu_cd.continuousOn).mul
      (hη.continuous.pow 2).continuousOn)
      fun x hx ↦ by simp [η, image_eq_zero_of_notMem_tsupport hx, zero_pow hm_ne]
  have hint_grad : IntegrableOn (fun x ↦ |u x| ^ (γ - 1) * ‖∇ u x‖ ^ p * η x ^ 2) Ω volume :=
    hintOn (((contOn_abs_rpow (by linarith) hu_cd.continuousOn).mul
      (contOn_norm_rpow (by linarith) hgrad_u)).mul (hη.continuous.pow 2).continuousOn)
      fun x hx ↦ by simp [η, image_eq_zero_of_notMem_tsupport hx, zero_pow hm_ne]
  have hint_rhs : IntegrableOn (fun x ↦ |u x| ^ (γ + 1) * ‖∇ u x‖ ^ (p - 2) * ‖∇ η x‖ ^ 2) Ω
      volume := hintOn (((contOn_abs_rpow (by linarith) hu_cd.continuousOn).mul
      (contOn_norm_rpow (by linarith) hgrad_u)).mul
      ((hη.continuous_gradient one_ne_zero).norm.pow 2).continuousOn) fun x hx ↦ by
        have hxm : x ∉ tsupport η := fun h ↦ hx (hsub_η h)
        rw [TauCeti.gradient_of_notMem_tsupport hxm, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hint_weak : IntegrableOn (fun x ↦ ⟪pLaplaceVec p (∇ u x), ∇ ψ x⟫_ℝ) Ω volume :=
    hintOn (((continuous_pLaplaceVec (one_lt_two.trans hp)).comp_continuousOn hgrad_u).inner
      (hψ_cd.continuous_gradient one_ne_zero).continuousOn) fun x hx ↦ by
        have hxψ : x ∉ tsupport ψ := fun h ↦ hx (hsub_η ((tsupport_comp_subset
          (g := fun t : ℝ ↦ t ^ 2) (by norm_num) η) (tsupport_mul_subset_right h)))
        rw [TauCeti.gradient_of_notMem_tsupport hxψ, inner_zero_right]
  have hint_sec_grad : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ (p - 2) * ‖∇ φ₀ x‖ ^ 2 +
      (p - 2) * ‖∇ u x‖ ^ (p - 4) * (⟪∇ u x, ∇ φ₀ x⟫_ℝ) ^ 2) Ω volume :=
    hintOn (((contOn_norm_rpow (by linarith) hgrad_u).mul
      ((hφ₀_cd.continuous_gradient one_ne_zero).norm.pow 2).continuousOn).add
      (((continuousOn_const (c := p - 2)).mul ((continuous_rpow_mul_inner_sq hp).comp_continuousOn
        (hgrad_u.prodMk (hφ₀_cd.continuous_gradient one_ne_zero).continuousOn))).congr fun _ _ ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply]; ring)) fun x hx ↦ by
      have hxφ : x ∉ tsupport φ₀ := fun h ↦ hx (hsub_η (tsupport_mul_subset_right h))
      rw [TauCeti.gradient_of_notMem_tsupport hxφ, norm_zero, inner_zero_right,
        zero_pow two_ne_zero, mul_zero, mul_zero, add_zero]
  have hint_g : IntegrableOn (fun x ↦ ‖∇ φ x‖ ^ (p * (lam + γ) / (lam + 1 - p))) Ω volume :=
    hintOn ((hφ.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦
      Or.inr (div_pos (mul_pos (by linarith) hlg_pos) hden_pos).le).continuousOn fun x hx ↦ by
        rw [TauCeti.gradient_of_notMem_tsupport hx, norm_zero,
          Real.zero_rpow (div_pos (mul_pos (by linarith) hlg_pos) hden_pos).ne']
  have hW_eq : ∫ x in Ω, ⟪pLaplaceVec p (∇ u x), ∇ ψ x⟫_ℝ =
      c * ∫ x in Ω, |u x| ^ (lam + γ) * η x ^ 2 := by
    rw [hweak_ψ, setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_, integral_const_mul]
    dsimp only [ψ]; rw [show c * |u x| ^ (lam - 1) * u x * (|u x| ^ (γ - 1) * u x * η x ^ 2) =
      c * (((|u x| ^ (lam - 1) * u x) * (|u x| ^ (γ - 1) * u x)) * η x ^ 2) by ring,
      abs_rpow_mul_abs_rpow_mul_eq (by linarith : lam + γ ≠ 0)]
  have hrhs_eq_φ₀ : ∀ x, c * lam * |u x| ^ (lam - 1) * φ₀ x ^ 2 =
      c * lam * (|u x| ^ (lam + γ) * η x ^ 2) := fun x ↦ by
    dsimp only [φ₀]
    have hsq : (|u x| ^ ((γ - 1) / 2) * u x) ^ 2 = |u x| ^ (γ + 1) := by
      rw [mul_pow, ← sq_abs (u x), ← Real.rpow_two (|u x| ^ _), ← Real.rpow_two |u x|,
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_add' (abs_nonneg _) (by linarith)]; ring_nf
    have hpow : |u x| ^ (lam - 1) * |u x| ^ (γ + 1) = |u x| ^ (lam + γ) := by
      rcases eq_or_ne (u x) 0 with h0 | h0
      · simp [h0, Real.zero_rpow (by linarith : γ + 1 ≠ 0),
          Real.zero_rpow (by linarith : lam + γ ≠ 0)]
      · rw [← Real.rpow_add (abs_pos.mpr h0)]; congr 1; ring
    calc c * lam * |u x| ^ (lam - 1) * ((|u x| ^ ((γ - 1) / 2) * u x) * η x) ^ 2
        = c * lam * (|u x| ^ (lam - 1) * (|u x| ^ ((γ - 1) / 2) * u x) ^ 2 * η x ^ 2) := by ring
      _ = _ := by rw [hsq, hpow]
  have hS_eq : laneEmdenPLaplaceSecondVar p lam c Ω u φ₀ =
      (∫ x in Ω, ‖∇ u x‖ ^ (p - 2) * ‖∇ φ₀ x‖ ^ 2 +
        (p - 2) * ‖∇ u x‖ ^ (p - 4) * (⟪∇ u x, ∇ φ₀ x⟫_ℝ) ^ 2) -
      c * lam * ∫ x in Ω, |u x| ^ (lam + γ) * η x ^ 2 := by
    rw [laneEmdenPLaplaceSecondVar_def, integral_sub hint_sec_grad (IntegrableOn.congr_fun
      (hint_u_lam.const_mul (c * lam)) (fun x _ ↦ (hrhs_eq_φ₀ x).symm) hΩ.measurableSet),
      setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ hrhs_eq_φ₀ x, integral_const_mul]
  have hcomb_1 : ∫ x in Ω, |u x| ^ (lam + γ) * η x ^ 2 ≤
      K₀ * ∫ x in Ω, |u x| ^ (γ + 1) * ‖∇ u x‖ ^ (p - 2) * ‖∇ η x‖ ^ 2 := by
    have h1 := setIntegral_mono_on hint_sec_grad ((hint_weak.const_mul θ).add
      (hint_rhs.const_mul (p - 1 + B ^ 2 / (4 * A)))) hΩ.measurableSet fun x hx ↦ by
        dsimp only [Pi.add_apply]
        linarith [(dfsv_caccioppoli_pointwise hp hγ hA_pos rfl rfl hΩ hu_cd hη hx).1]
    dsimp only [Pi.add_apply] at h1
    rw [integral_add (hint_weak.const_mul θ) (hint_rhs.const_mul (p - 1 + B ^ 2 / (4 * A))),
      integral_const_mul, integral_const_mul, hW_eq] at h1
    have h2 : c * (lam - θ) * ∫ x in Ω, |u x| ^ (lam + γ) * η x ^ 2 ≤
        (p - 1 + B ^ 2 / (4 * A)) *
          ∫ x in Ω, |u x| ^ (γ + 1) * ‖∇ u x‖ ^ (p - 2) * ‖∇ η x‖ ^ 2 := by
      linarith [hstab_φ₀, hS_eq]
    exact ((le_div_iff₀' (mul_pos hc (sub_pos.mpr hθ_lt))).mpr h2).trans_eq
      (by dsimp only [K₀]; ring)
  have hcomb_2 : ∫ x in Ω, |u x| ^ (γ - 1) * ‖∇ u x‖ ^ p * η x ^ 2 ≤
      (2 * c * K₀ / γ + 4 / γ ^ 2) *
        ∫ x in Ω, |u x| ^ (γ + 1) * ‖∇ u x‖ ^ (p - 2) * ‖∇ η x‖ ^ 2 := by
    have h1 := setIntegral_mono_on (hint_grad.const_mul (γ / 2))
      (hint_weak.add (hint_rhs.const_mul (2 / γ))) hΩ.measurableSet fun x hx ↦ by
        dsimp only [Pi.add_apply]
        linarith [(dfsv_caccioppoli_pointwise hp hγ hA_pos rfl rfl hΩ hu_cd hη hx).2]
    dsimp only [Pi.add_apply] at h1
    rw [integral_const_mul, integral_add hint_weak (hint_rhs.const_mul (2 / γ)),
      integral_const_mul, hW_eq] at h1
    have h2 : (γ / 2) * ∫ x in Ω, |u x| ^ (γ - 1) * ‖∇ u x‖ ^ p * η x ^ 2 ≤
        (c * K₀ + 2 / γ) * ∫ x in Ω, |u x| ^ (γ + 1) * ‖∇ u x‖ ^ (p - 2) * ‖∇ η x‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hcomb_1 hc.le]
    exact ((div_le_div_iff_of_pos_right (by linarith : 0 < γ / 2)).mpr h2 |>.trans_eq'
      (by rw [mul_div_cancel_left₀ _ (by linarith : γ / 2 ≠ 0)])).trans_eq
      (by rw [mul_div_right_comm]; congr 1; field_simp [(by linarith : γ ≠ 0)]; ring)
  have hgrad_pow : ∀ x, ‖∇ η x‖ ^ 2 = (m : ℝ) ^ 2 * φ x ^ (2 * m - 2) * ‖∇ φ x‖ ^ 2 := fun x ↦ by
    have hfd : HasFDerivAt η (((m : ℝ) * φ x ^ (m - 1)) • fderiv ℝ φ x) x :=
      ((hφ.differentiable one_ne_zero x).hasFDerivAt.pow m).congr_fderiv (by simp)
    have hgrad_eq : ∇ η x = ((m : ℝ) * φ x ^ (m - 1)) • ∇ φ x := by
      apply (InnerProductSpace.toDual ℝ E).injective; rw [toDual_gradient, hfd.fderiv]; ext v
      simp [smul_eq_mul]
    rw [hgrad_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, ← pow_mul,
      show (m - 1) * 2 = 2 * m - 2 by omega]
  have hint_lhs : IntegrableOn
      (fun x ↦ (|u x| ^ (lam + γ) + |u x| ^ (γ - 1) * ‖∇ u x‖ ^ p) * φ x ^ (2 * m)) Ω volume :=
    (hint_u_lam.add hint_grad).congr_fun (fun x _ ↦ by
      dsimp only [Pi.add_apply, η]; rw [← pow_mul, mul_comm m 2]; ring) hΩ.measurableSet
  have hmono : C₁ * ∫ x in Ω, |u x| ^ (γ + 1) * ‖∇ u x‖ ^ (p - 2) * ‖∇ η x‖ ^ 2 ≤
      (1 / 2) * (∫ x in Ω, (|u x| ^ (lam + γ) + |u x| ^ (γ - 1) * ‖∇ u x‖ ^ p) * φ x ^ (2 * m)) +
        C₂ * ∫ x in Ω, ‖∇ φ x‖ ^ (p * (lam + γ) / (lam + 1 - p)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_lhs.const_mul (1 / 2)) (hint_g.const_mul C₂)]
    refine setIntegral_mono_on (hint_rhs.const_mul C₁)
      ((hint_lhs.const_mul (1 / 2)).add (hint_g.const_mul C₂)) hΩ.measurableSet fun x _ ↦ ?_
    rw [hgrad_pow x, show C₁ * (|u x| ^ (γ + 1) * ‖∇ u x‖ ^ (p - 2) *
        ((m : ℝ) ^ 2 * φ x ^ (2 * m - 2) * ‖∇ φ x‖ ^ 2)) = C₁ * (m : ℝ) ^ 2 *
        |u x| ^ (γ + 1) * ‖∇ u x‖ ^ (p - 2) * φ x ^ (2 * m - 2) * ‖∇ φ x‖ ^ 2 by ring]
    exact hyoung (abs_nonneg (u x)) (norm_nonneg (∇ u x)) (hφ0 x) (hφ1 x) (norm_nonneg (∇ φ x))
  have hc_eta : ∫ x in Ω, (|u x| ^ (lam + γ) + |u x| ^ (γ - 1) * ‖∇ u x‖ ^ p) * φ x ^ (2 * m) =
      (∫ x in Ω, |u x| ^ (lam + γ) * η x ^ 2) +
        ∫ x in Ω, |u x| ^ (γ - 1) * ‖∇ u x‖ ^ p * η x ^ 2 := by
    rw [← integral_add hint_u_lam hint_grad]; exact setIntegral_congr_fun hΩ.measurableSet
      fun x _ ↦ by dsimp only [η]; rw [← pow_mul, mul_comm m 2]; ring
  dsimp only [C₁] at hmono hc_eta ⊢; linarith

/-- **DFSV Liouville theorem for stable entire solutions**: for any dimension `N`, `2 < p`,
`0 < c`, and `IsDFSVSubcritical N p lam`, any `C¹` stable weak solution of
`-Δ_p u = c |u| ^ (lam - 1) * u` on all of `EuclideanSpace ℝ (Fin N)` vanishes identically. -/
theorem eq_zero_of_isStableLaneEmdenPLaplaceOn_univ {N : ℕ} {p lam c : ℝ}
    (hp : 2 < p) (hc : 0 < c) (hsub : IsDFSVSubcritical N p lam)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsStableLaneEmdenPLaplaceOn p lam c univ u) :
    ∀ x, u x = 0 := by
  have hu_out : IsStableLaneEmdenPLaplaceOutsideOn p lam c univ ∅ u := by
    simpa only [isStableLaneEmdenPLaplaceOn_def] using hu
  obtain ⟨hu_weak, _⟩ := (isStableLaneEmdenPLaplaceOutsideOn_iff _ _ _ _ _ _).mp hu_out
  have hlam : p - 1 < lam := ((isDFSVSubcritical_iff _ _ _).mp hsub).1
  rcases Nat.eq_zero_or_pos N with rfl | _
  · exact eq_zero_of_isWeakLaneEmdenPLaplaceSolOn_fin_zero hc (by linarith) hu_weak
  · obtain ⟨γ, hγ1, hstab, hN_lt⟩ := exists_dfsv_gamma_of_isDFSVSubcritical hp hsub
    obtain ⟨m, C₂, hm2, hC₂, hbound⟩ :=
      dfsv_power_bound_outside hp hc hlam hγ1 hstab isOpen_univ hu_out
    set q := p * (lam + γ) / (lam + 1 - p)
    have hq_pos : 0 < q := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    obtain ⟨C_b, _, hgrad_int⟩ := integral_norm_gradient_dfsvRadialBump_rescaled_le (N := N) hq_pos
    have hu_cd := ((isWeakLaneEmdenPLaplaceSolOn_iff _ _ _ _ _).mp hu_weak).1
    have hu_cont : Continuous u := continuousOn_univ.mp hu_cd.continuousOn
    refine eq_zero_of_ball_rpow_integral_eq_zero (by linarith : 0 < lam + γ) hu_cont fun R₀ hR₀ ↦ ?_
    have hle_R : ∀ R : ℝ, max R₀ 1 ≤ R →
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R₀, |u x| ^ (lam + γ) ≤
          C₂ * C_b * R ^ ((N : ℝ) - q) := fun R hR ↦ by
      have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
      have hRR₀ : R₀ ≤ R := (le_max_left _ _).trans hR
      have hR_pos : 0 < R := by linarith
      obtain ⟨hφR_cd, hφR_c, hφR_supp⟩ := dfsvRadialBump_rescaled_props (N := N) hR_pos
      let φR : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ dfsvRadialBump (R⁻¹ • y)
      have hbd := hbound φR hφR_cd hφR_c (by simp) (fun _ ↦ dfsvRadialBump_nonneg _)
        (fun _ ↦ dfsvRadialBump_le_one _)
      have hint_lhs : IntegrableOn
          (fun x ↦ (|u x| ^ (lam + γ) + |u x| ^ (γ - 1) * ‖∇ u x‖ ^ p) * φR x ^ (2 * m))
          univ volume := intOn_cs isOpen_univ (isCompact_closedBall 0 (2 * R)) (subset_univ _)
          ((((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).comp hu_cont).add
            (((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ γ - 1)).comp
              hu_cont).mul ((continuousOn_univ.mp (contOn_grad isOpen_univ
                hu_cd)).norm.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p)))).mul
            (hφR_cd.continuous.pow (2 * m))).continuousOn fun x hx ↦ by
              dsimp only [φR]; rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφR_supp hm),
                zero_pow (by omega : 2 * m ≠ 0), mul_zero]
      have hlow : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R₀, |u x| ^ (lam + γ) ≤
          ∫ x in univ, (|u x| ^ (lam + γ) + |u x| ^ (γ - 1) * ‖∇ u x‖ ^ p) * φR x ^ (2 * m) := by
        refine le_trans (setIntegral_mono_on (((hu_cont.abs.rpow_const fun _ ↦
            Or.inr (by linarith))).continuousOn.integrableOn_compact
              (isCompact_closedBall 0 R₀) |>.mono_set ball_subset_closedBall)
            (hint_lhs.mono_set (subset_univ _)) measurableSet_ball fun x hx ↦ ?_)
          (setIntegral_mono_set hint_lhs (ae_of_all _ fun x ↦ by
            have := Real.rpow_nonneg (abs_nonneg (u x)) (lam + γ)
            have := Real.rpow_nonneg (abs_nonneg (u x)) (γ - 1)
            have := Real.rpow_nonneg (norm_nonneg (∇ u x)) p
            have := pow_nonneg (dfsvRadialBump_nonneg (R⁻¹ • x)) (2 * m); positivity)
            (EventuallySubset.of_subset (subset_univ _)))
        have h1 : φR x = 1 := dfsvRadialBump_one_of_norm_le <| by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_le_one₀ hR_pos]
          exact (mem_ball_zero_iff.mp hx).le.trans hRR₀
        have hnn : 0 ≤ |u x| ^ (γ - 1) * ‖∇ u x‖ ^ p := mul_nonneg
          (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
        rw [h1, one_pow, mul_one]; linarith
      rw [setIntegral_univ, setIntegral_univ] at hbd; rw [setIntegral_univ] at hlow
      exact (hlow.trans hbd).trans ((mul_le_mul_of_nonneg_left (hgrad_int R hR1) hC₂.le).trans_eq
        (by ring))
    have htend : Tendsto (fun R : ℝ ↦ C₂ * C_b * R ^ ((N : ℝ) - q)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -((N : ℝ) - q))).const_mul (C₂ * C_b)
    exact le_antisymm (ge_of_tendsto htend (eventually_atTop.mpr ⟨max R₀ 1, hle_R⟩))
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

end EntireLiouville


/-! ### 5. Pohozaev Identity and Exterior Stable DFSV Liouville Theorem -/

section OutsideCompactLiouville

private lemma integrable_of_ball_integral_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {f : E → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hball : ∀ R : ℝ, 1 ≤ R → ∫ x in ball (0 : E) R, f x ≤ M) : Integrable f volume := by
  refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)]
  have huniv : (fun x ↦ ENNReal.ofReal (f x)) =
      fun x ↦ ⨆ k : ℕ, (ball (0 : E) ((k : ℝ) + 1)).indicator (ENNReal.ofReal ∘ f) x := by
    ext x; obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    have hx : x ∈ ball (0 : E) ((k : ℝ) + 1) := by rw [mem_ball_zero_iff]; linarith
    refine le_antisymm (le_iSup_of_le k (by rw [indicator_of_mem hx]; rfl)) (iSup_le fun j ↦ ?_)
    by_cases h : x ∈ ball (0 : E) ((j : ℝ) + 1)
    · rw [indicator_of_mem h]; rfl
    · rw [indicator_of_notMem h]; exact bot_le
  rw [huniv, lintegral_iSup
    (fun k ↦ (ENNReal.continuous_ofReal.comp hf_cont).measurable.indicator measurableSet_ball)
    (fun k₁ k₂ hk x ↦ indicator_le_indicator_of_subset (ball_subset_ball (by
      exact_mod_cast Nat.add_le_add_right hk 1)) (fun _ ↦ bot_le) x)]
  refine (iSup_le fun k ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := M))
  rw [lintegral_indicator measurableSet_ball]
  have hint_k : IntegrableOn f (ball (0 : E) ((k : ℝ) + 1)) volume :=
    (hf_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 ((k : ℝ) + 1))).mono_set ball_subset_closedBall
  dsimp only [Function.comp_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ hf_nn)]
  exact ENNReal.ofReal_le_ofReal (hball ((k : ℝ) + 1) (by linarith))

private lemma rpow_add_le_two_rpow_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ q ≤ (2 * max a b) ^ q := Real.rpow_le_rpow (by positivity) hm hq.le
  rw [Real.mul_rpow (by positivity) (by positivity)] at h1
  have hmax : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases max_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
    · exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
  exact h1.trans (mul_le_mul_of_nonneg_left hmax (by positivity))

private lemma integrable_rpow_and_norm_grad_of_isStableOutside {N : ℕ} (_hN : 1 ≤ N)
    {p lam c : ℝ} (hp : 2 < p) (hc : 0 < c) (hsob : IsSobolevSubcriticalP N p lam)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsStableLaneEmdenPLaplaceOutsideOn p lam c univ K u) :
    Integrable (fun x ↦ |u x| ^ (lam + 1)) volume ∧
      Integrable (fun x ↦ ‖∇ u x‖ ^ p) volume := by
  have hlam : p - 1 < lam := ((isSobolevSubcriticalP_iff _ _ _).mp hsob).1
  have hN_lt : (N : ℝ) < p * (lam + 1) / (lam + 1 - p) := dim_lt_of_isSobolevSubcriticalP hp hsob
  have hstab_exp : ((1 + 1) / 2 : ℝ) ^ 2 < (lam / (p - 1)) * 1 := by
    norm_num; rw [one_lt_div (by linarith)]; linarith
  obtain ⟨m, C₂, hm2, hC₂, hbound⟩ := dfsv_power_bound_outside hp hc hlam le_rfl hstab_exp
    isOpen_univ hu
  set q := p * (lam + 1) / (lam + 1 - p)
  have hq_pos : 0 < q := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  obtain ⟨C_b, hC_b, hgrad_int⟩ := integral_norm_gradient_dfsvRadialBump_rescaled_le (N := N) hq_pos
  obtain ⟨R₀₀, hK_sub⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin N))
  set R₀ := max R₀₀ 1; have hR₀1 : 1 ≤ R₀ := le_max_right _ _; have hR₀ : 0 < R₀ := by linarith
  have hK_ball : K ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) R₀ :=
    hK_sub.trans (ball_subset_ball (le_max_left _ _))
  have hu_cd := ((isWeakLaneEmdenPLaplaceSolOn_iff _ _ _ _ _).mp
    ((isStableLaneEmdenPLaplaceOutsideOn_iff _ _ _ _ _ _).mp hu).1).1
  have hf_cont : Continuous (fun x ↦ |u x| ^ (lam + 1) + ‖∇ u x‖ ^ p) :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).comp
      (continuousOn_univ.mp hu_cd.continuousOn)).add ((continuousOn_univ.mp
      (contOn_grad isOpen_univ hu_cd)).norm.rpow_const fun _ ↦ Or.inr (by linarith))
  set M₀ := ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R₀), (|u x| ^ (lam + 1) + ‖∇ u x‖ ^ p)
  have hM₀_nn : 0 ≤ M₀ := setIntegral_nonneg measurableSet_ball fun _ _ ↦ by positivity
  set M := M₀ + C₂ * 2 ^ q * (C_b + C_b * R₀ ^ ((N : ℝ) - q))
  have hint_ball : ∀ R : ℝ, 1 ≤ R →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R, (|u x| ^ (lam + 1) + ‖∇ u x‖ ^ p) ≤ M := by
    intro R hR1; rcases le_or_gt R (2 * R₀) with hle | hgt
    · exact (setIntegral_mono_set ((hf_cont.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * R₀))).mono_set ball_subset_closedBall)
        (ae_of_all _ fun _ ↦ by positivity)
        (EventuallySubset.of_subset (ball_subset_ball hle))).trans
        (le_add_of_nonneg_right (by positivity))
    · have hR_pos : 0 < R := by linarith
      let φR : EuclideanSpace ℝ (Fin N) → ℝ :=
        fun y ↦ dfsvRadialBump (R⁻¹ • y) - dfsvRadialBump (R₀⁻¹ • y)
      obtain ⟨hcdR, hcR, hsR⟩ := dfsvRadialBump_rescaled_props (N := N) hR_pos
      obtain ⟨hcd0, hc0, hs0⟩ := dfsvRadialBump_rescaled_props (N := N) hR₀
      have hφR_cd : ContDiff ℝ 1 φR := hcdR.sub hcd0
      have hφR_c : HasCompactSupport φR := hcR.sub hc0
      have hφR_supp : tsupport φR ⊆ univ \ K := fun x hx ↦ ⟨mem_univ x, fun hKx ↦ by
        have hball : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R₀ := hK_ball hKx
        have hev : φR =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hball) fun y hy ↦ by
            have hyR₀ : ‖R₀⁻¹ • y‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le), inv_mul_le_one₀ hR₀]
              exact (mem_ball_zero_iff.mp hy).le
            have hyR : ‖R⁻¹ • y‖ ≤ 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_le_one₀ hR_pos]
              exact (mem_ball_zero_iff.mp hy).le.trans (by linarith)
            simp [φR, dfsvRadialBump_one_of_norm_le hyR, dfsvRadialBump_one_of_norm_le hyR₀]
        exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hx⟩
      have hφR_0 : ∀ x, 0 ≤ φR x := fun x ↦ sub_nonneg.mpr (dfsvRadialBump_antitone_norm <| by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
          Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le)]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hR₀ (by linarith)) (norm_nonneg x))
      have hφR_1 : ∀ x, φR x ≤ 1 := fun x ↦ by
        linarith [dfsvRadialBump_le_one (R⁻¹ • x), dfsvRadialBump_nonneg (R₀⁻¹ • x)]
      have hbd := hbound φR hφR_cd hφR_c hφR_supp hφR_0 hφR_1
      have hbd_clean : ∫ x, (|u x| ^ (lam + 1) + ‖∇ u x‖ ^ p) * φR x ^ (2 * m) ≤
          C₂ * ∫ x, ‖∇ φR x‖ ^ q := by
        simpa [setIntegral_univ, Real.rpow_zero, one_mul] using hbd
      have hgrad_le : ∀ x, ‖∇ φR x‖ ^ q ≤ 2 ^ q * (‖∇ (fun y ↦ dfsvRadialBump (R⁻¹ • y)) x‖ ^ q +
          ‖∇ (fun y ↦ dfsvRadialBump (R₀⁻¹ • y)) x‖ ^ q) :=
        fun x ↦ by
          have hsub : ∇ φR x = ∇ (fun y ↦ dfsvRadialBump (R⁻¹ • y)) x -
              ∇ (fun y ↦ dfsvRadialBump (R₀⁻¹ • y)) x := by
            apply (InnerProductSpace.toDual ℝ _).injective
            rw [toDual_gradient, show φR = (fun y ↦ dfsvRadialBump (R⁻¹ • y)) -
              (fun y ↦ dfsvRadialBump (R₀⁻¹ • y)) from rfl,
              fderiv_sub (hcdR.differentiable one_ne_zero x) (hcd0.differentiable one_ne_zero x)]
            ext v; simp
          have hnm : ‖∇ φR x‖ ≤ ‖∇ (fun y ↦ dfsvRadialBump (R⁻¹ • y)) x‖ +
              ‖∇ (fun y ↦ dfsvRadialBump (R₀⁻¹ • y)) x‖ := by rw [hsub]; exact norm_sub_le _ _
          exact (Real.rpow_le_rpow (norm_nonneg _) hnm hq_pos.le).trans
            (rpow_add_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq_pos)
      have hint_g1 : Integrable (fun x ↦ ‖∇ (fun y ↦ dfsvRadialBump (R⁻¹ • y)) x‖ ^ q) volume :=
        ((hcdR.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦
          Or.inr hq_pos.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
            fun x hx ↦ hsR (by by_contra hm; simp [TauCeti.gradient_of_notMem_tsupport hm,
              Real.zero_rpow hq_pos.ne'] at hx))
      have hint_g0 : Integrable (fun x ↦ ‖∇ (fun y ↦ dfsvRadialBump (R₀⁻¹ • y)) x‖ ^ q) volume :=
        ((hcd0.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦
          Or.inr hq_pos.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R₀))
            fun x hx ↦ hs0 (by by_contra hm; simp [TauCeti.gradient_of_notMem_tsupport hm,
              Real.zero_rpow hq_pos.ne'] at hx))
      have hint_gφ : Integrable (fun x ↦ ‖∇ φR x‖ ^ q) volume :=
        ((hφR_cd.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦
          Or.inr hq_pos.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact
            (isCompact_closedBall 0 (2 * R)) fun x hx ↦ by
              by_contra hball; have hnotR : x ∉ tsupport (fun y ↦ dfsvRadialBump (R⁻¹ • y)) :=
                fun hm ↦ hball (hsR hm)
              have hnot0 : x ∉ tsupport (fun y ↦ dfsvRadialBump (R₀⁻¹ • y)) :=
                fun hm ↦ hball (closedBall_subset_closedBall (by linarith) (hs0 hm))
              have hev : φR =ᶠ[𝓝 x] 0 :=
                ((notMem_tsupport_iff_eventuallyEq.mp hnotR).sub
                  (notMem_tsupport_iff_eventuallyEq.mp hnot0)).mono fun y hy ↦ by
                    simpa [φR] using hy
              have hgr0 : ∇ φR x = 0 := by
                apply (InnerProductSpace.toDual ℝ _).injective
                rw [toDual_gradient, hev.fderiv_eq]; simp
              simp [hgr0, Real.zero_rpow hq_pos.ne'] at hx)
      have hg_int : ∫ x, ‖∇ φR x‖ ^ q ≤
          2 ^ q * (C_b * R ^ ((N : ℝ) - q) + C_b * R₀ ^ ((N : ℝ) - q)) :=
        (integral_mono hint_gφ ((hint_g1.add hint_g0).const_mul (2 ^ q)) hgrad_le).trans
          (by rw [integral_const_mul]
              dsimp only [Pi.add_apply]
              rw [integral_add hint_g1 hint_g0]
              exact mul_le_mul_of_nonneg_left (add_le_add (hgrad_int R hR1) (hgrad_int R₀ hR₀1))
                (by positivity))
      have hRpow_le : R ^ ((N : ℝ) - q) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
      have hint_lhs : Integrable (fun x ↦ (|u x| ^ (lam + 1) + ‖∇ u x‖ ^ p) * φR x ^ (2 * m))
          volume := (hf_cont.mul (hφR_cd.continuous.pow (2 * m))).integrable_of_hasCompactSupport
        (hφR_c.comp_left (zero_pow (by omega : 2 * m ≠ 0))).mul_left
      have hsplit : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R,
            (|u x| ^ (lam + 1) + ‖∇ u x‖ ^ p) ≤
          M₀ + ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R \ ball 0 (2 * R₀),
            (|u x| ^ (lam + 1) + ‖∇ u x‖ ^ p) := by
        have hint_R : IntegrableOn (fun x ↦ |u x| ^ (lam + 1) + ‖∇ u x‖ ^ p)
            (ball (0 : EuclideanSpace ℝ (Fin N)) R) volume :=
          (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
            ball_subset_closedBall
        rw [← setIntegral_union disjoint_sdiff_self_right
          (measurableSet_ball.diff measurableSet_ball)
          (hint_R.mono_set (ball_subset_ball hgt.le)) (hint_R.mono_set sdiff_subset),
          union_sdiff_cancel (ball_subset_ball hgt.le)]
      have hdiff_le : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) R \ ball 0 (2 * R₀),
            (|u x| ^ (lam + 1) + ‖∇ u x‖ ^ p) ≤
          ∫ x, (|u x| ^ (lam + 1) + ‖∇ u x‖ ^ p) * φR x ^ (2 * m) := by
        refine (setIntegral_mono_on (hf_cont.continuousOn.integrableOn_compact
            (isCompact_closedBall 0 R) |>.mono_set (sdiff_subset.trans ball_subset_closedBall))
          hint_lhs.integrableOn (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_).trans
          (setIntegral_le_integral hint_lhs (ae_of_all _ fun x ↦ mul_nonneg (add_nonneg
            (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
            (pow_nonneg (hφR_0 x) _)))
        have h1 : φR x = 1 := by
          have hR_le : ‖R⁻¹ • x‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_le_one₀ hR_pos]
            exact (mem_ball_zero_iff.mp hx.1).le
          have h0_ge : 2 ≤ ‖R₀⁻¹ • x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le), inv_mul_eq_div,
              le_div_iff₀ hR₀]
            have hnot : ¬ ‖x‖ < 2 * R₀ := by simpa [mem_ball_zero_iff] using hx.2
            linarith [not_lt.mp hnot]
          simp [φR, dfsvRadialBump_one_of_norm_le hR_le, dfsvRadialBump_zero_of_le_norm h0_ge]
        rw [h1, one_pow, mul_one]
      have hC_bound : C₂ * (2 ^ q * (C_b * R ^ ((N : ℝ) - q) + C_b * R₀ ^ ((N : ℝ) - q))) ≤
          C₂ * 2 ^ q * (C_b + C_b * R₀ ^ ((N : ℝ) - q)) := by
        rw [mul_assoc C₂]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_of_le_one_right hC_b hRpow_le) le_rfl) (by positivity)) hC₂.le
      linarith [hbd_clean, mul_le_mul_of_nonneg_left hg_int hC₂.le]
  have hint_sum := integrable_of_ball_integral_le (by positivity) hf_cont
    (fun _ ↦ by positivity) hint_ball
  refine ⟨hint_sum.mono' ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).comp
    (continuousOn_univ.mp hu_cd.continuousOn)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_),
    hint_sum.mono' ((continuousOn_univ.mp (contOn_grad isOpen_univ hu_cd)).norm.rpow_const
      fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (by positivity)]; exact le_add_of_nonneg_right (by positivity)
  · rw [Real.norm_of_nonneg (by positivity)]; exact le_add_of_nonneg_left (by positivity)

/-- **DFSV Liouville theorem for solutions stable outside a compact set**: for any dimension `N`,
`2 < p`, `0 < c`, `IsSobolevSubcriticalP N p lam`, and compact `K`, any `C¹` entire weak solution
of `-Δ_p u = c |u| ^ (lam - 1) * u` that is stable outside `K` vanishes identically. -/
theorem eq_zero_of_isStableLaneEmdenPLaplaceOutsideOn_univ {N : ℕ} {p lam c : ℝ}
    (hp : 2 < p) (hc : 0 < c) (hsob : IsSobolevSubcriticalP N p lam)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsStableLaneEmdenPLaplaceOutsideOn p lam c univ K u) :
    ∀ x, u x = 0 := by
  have hu_weak := ((isStableLaneEmdenPLaplaceOutsideOn_iff _ _ _ _ _ _).mp hu).1
  have hlam_gt : p - 1 < lam := ((isSobolevSubcriticalP_iff _ _ _).mp hsob).1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact eq_zero_of_isWeakLaneEmdenPLaplaceSolOn_fin_zero hc (by linarith) hu_weak
  · obtain ⟨hint_u, hint_g⟩ := integrable_rpow_and_norm_grad_of_isStableOutside hN hp hc hsob hK hu
    have hN_lt := dim_lt_of_isSobolevSubcriticalP hp hsob
    have hpoh := global_pohozaev_of_integrable hp (by linarith) hu_weak hint_u hint_g
    have henergy := global_energy_eq_of_integrable hp hlam_gt hN_lt hu_weak hint_u hint_g
    have hcomb : c * ((p - (N : ℝ)) / p + (N : ℝ) / (lam + 1)) * ∫ x, |u x| ^ (lam + 1) = 0 := by
      rw [henergy] at hpoh; ring_nf at hpoh ⊢; linarith
    have hcoeff_pos : 0 < c * ((p - (N : ℝ)) / p + (N : ℝ) / (lam + 1)) := by
      have hden : 0 < lam + 1 - p := by linarith
      have hmul : (N : ℝ) * (lam + 1 - p) < p * (lam + 1) := (lt_div_iff₀ hden).mp hN_lt
      have hlam1_ne : lam + 1 ≠ 0 := by linarith
      have hsum : (p - (N : ℝ)) / p + (N : ℝ) / (lam + 1) =
          (p * (lam + 1) - (N : ℝ) * (lam + 1 - p)) / (p * (lam + 1)) := by
        field_simp [(by linarith : p ≠ 0), hlam1_ne]; ring
      rw [hsum]; exact mul_pos hc (div_pos (by linarith) (mul_pos (by linarith) (by linarith)))
    have hint_zero : ∫ x, |u x| ^ (lam + 1) = 0 :=
      (mul_eq_zero.mp hcomb).resolve_left hcoeff_pos.ne'
    have hlam1_nn : 0 ≤ lam + 1 := by linarith
    have hu_cd := ((isWeakLaneEmdenPLaplaceSolOn_iff _ _ _ _ _).mp hu_weak).1
    refine eq_zero_of_ball_rpow_integral_eq_zero (α := lam + 1) (by linarith)
      (continuousOn_univ.mp hu_cd.continuousOn) fun R₀ _ ↦ le_antisymm ?_
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    exact (setIntegral_le_integral hint_u
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).trans_eq hint_zero

end OutsideCompactLiouville

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness**: for any dimension `N`, `u ≡ 0` is a `C¹` stable weak entire
solution of `-Δ_3 u = |u|^2 u` on `EuclideanSpace ℝ (Fin N)`. -/
theorem isStableLaneEmdenPLaplaceOn_zero_witness (N : ℕ) :
    IsStableLaneEmdenPLaplaceOn 3 3 1 (univ : Set (EuclideanSpace ℝ (Fin N))) 0 := by
  rw [isStableLaneEmdenPLaplaceOn_iff, isWeakLaneEmdenPLaplaceSolOn_iff]
  refine ⟨⟨contDiffOn_const, fun φ _ _ _ ↦ ?_⟩, fun φ _ _ _ ↦ ?_⟩
  · simp [pLaplaceVec_zero]
  · rw [laneEmdenPLaplaceSecondVar_def]; simp [Real.zero_rpow (by norm_num : (3 : ℝ) - 2 ≠ 0),
      Real.zero_rpow (by norm_num : (3 : ℝ) - 4 ≠ 0),
      Real.zero_rpow (by norm_num : (3 : ℝ) - 1 ≠ 0)]

/-- **Exponent-regime separation witness**: for `p = 3` and `N = 10`, `lam = 4` is
DFSV-subcritical (`IsDFSVSubcritical 10 3 4`) without being Sobolev-subcritical
(`¬ IsSobolevSubcriticalP 10 3 4`), whereas `lam = 15` exceeds `dfsvCriticalExponent 10 3`
(`¬ IsDFSVSubcritical 10 3 15`). -/
theorem dfsvCriticalExponent_separation_witness :
    IsDFSVSubcritical 10 3 4 ∧ ¬ IsSobolevSubcriticalP 10 3 4 ∧ ¬ IsDFSVSubcritical 10 3 15 := by
  have hN : (3 : ℝ) * (3 + 3) / (3 - 1) < (10 : ℝ) := by norm_num
  obtain ⟨_, hcrit⟩ := dfsvCriticalExponent_eq (N := 10) (p := 3) (by norm_num) hN
  have hs_sq : (Real.sqrt 18) ^ 2 = 18 := Real.sq_sqrt (by norm_num)
  have hs_lo : (4.2 : ℝ) < Real.sqrt 18 := by nlinarith [Real.sqrt_nonneg 18]
  have hs_hi : Real.sqrt 18 < (4.25 : ℝ) := by nlinarith [Real.sqrt_nonneg 18]
  have hcrit_simp : dfsvCriticalExponent 10 3 = 2 * (1 + 9 / ((Real.sqrt 18 + 2) *
      (Real.sqrt 18 - 4))) := by
    rw [hcrit]; norm_num; ring_nf
  have hden_pos : 0 < (Real.sqrt 18 + 2) * (Real.sqrt 18 - 4) := by nlinarith
  have hcrit_gt4 : 4 < dfsvCriticalExponent 10 3 := by
    rw [hcrit_simp]; have h1 : 1 < 9 / ((Real.sqrt 18 + 2) * (Real.sqrt 18 - 4)) := by
      rw [one_lt_div hden_pos]; nlinarith
    linarith
  have hcrit_lt15 : dfsvCriticalExponent 10 3 < 15 := by
    rw [hcrit_simp]; have h1 : 9 / ((Real.sqrt 18 + 2) * (Real.sqrt 18 - 4)) < 13 / 2 := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]; nlinarith
    linarith
  refine ⟨(isDFSVSubcritical_iff 10 3 4).mpr ⟨by norm_num, fun _ ↦ hcrit_gt4⟩, fun hsob ↦ ?_,
    fun hsub ↦ ?_⟩
  · have hlt := ((isSobolevSubcriticalP_iff 10 3 4).mp hsob).2 (by norm_num)
    norm_num at hlt
  · have hlt := ((isDFSVSubcritical_iff 10 3 15).mp hsub).2 hN
    linarith

/-- **Failure witness for nonzero constants**: on `EuclideanSpace ℝ (Fin 1)`, `u ≡ 1` is not a
weak solution of `-Δ_3 u = |u|^2 u`. -/
theorem not_isWeakLaneEmdenPLaplaceSolOn_const_one_witness :
    ¬ IsWeakLaneEmdenPLaplaceSolOn 3 3 1 (univ : Set (EuclideanSpace ℝ (Fin 1))) (fun _ ↦ 1) := by
  intro hsol
  obtain ⟨hφ_cd, hφ_c, _⟩ := dfsvRadialBump_rescaled_props (N := 1) (R := 1) one_pos
  have hweak := ((isWeakLaneEmdenPLaplaceSolOn_iff _ _ _ _ _).mp hsol).2
    (fun y : EuclideanSpace ℝ (Fin 1) ↦ dfsvRadialBump ((1 : ℝ)⁻¹ • y))
    hφ_cd hφ_c (subset_univ _)
  have hgrad0 : ∀ x : EuclideanSpace ℝ (Fin 1),
      ∇ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) x = 0 := fun _ ↦ by simp
  simp only [hgrad0, pLaplaceVec_zero, inner_zero_left, integral_zero, setIntegral_univ, one_mul,
    abs_one, Real.one_rpow, mul_one, inv_one, one_smul] at hweak
  have hint_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin 1), dfsvRadialBump y := by
    have hint_b : Integrable (dfsvRadialBump (N := 1)) volume :=
      contDiff_dfsvRadialBump.continuous.integrable_of_hasCompactSupport (by simpa using hφ_c)
    have hle : 1 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ≤
        ∫ y : EuclideanSpace ℝ (Fin 1), dfsvRadialBump y :=
      (setIntegral_mono_on (integrableOn_const (C := 1) measure_ball_lt_top.ne) hint_b.integrableOn
        measurableSet_ball fun y hy ↦ by
          rw [dfsvRadialBump_one_of_norm_le (mem_ball_zero_iff.mp hy).le]).trans
        (setIntegral_le_integral hint_b (ae_of_all _ fun _ ↦ dfsvRadialBump_nonneg _)) |>.trans_eq'
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])
    have hvol : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
      rw [Measure.real_def]; exact ENNReal.toReal_pos
        (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    linarith
  linarith

/-- **Singular radial annulus witness**: on the open annulus
`Ω = {x ∈ ℝ⁶ : 1 < ‖x‖ ∧ ‖x‖ < 2}`, `u x = ‖x‖⁻¹` is a nontrivial `C¹` weak solution of
`-Δ_3 u = |u| ^ 4 * u`, showing both non-vacuity of `IsWeakLaneEmdenPLaplaceSolOn` on bounded
domains and necessity of entire `C¹` regularity in
`eq_zero_of_isStableLaneEmdenPLaplaceOutsideOn_univ`. -/
theorem isWeakLaneEmdenPLaplaceSolOn_radial_annulus_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 6)) := {x | 1 < ‖x‖ ∧ ‖x‖ < 2}
    let u : EuclideanSpace ℝ (Fin 6) → ℝ := fun x ↦ ‖x‖⁻¹
    ∃ x ∈ Ω, u x ≠ 0 ∧ IsWeakLaneEmdenPLaplaceSolOn 3 5 1 Ω u := by
  intro Ω u
  let x₀ : EuclideanSpace ℝ (Fin 6) := (3 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hx₀ : x₀ ∈ Ω := by
    have hnorm : ‖x₀‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), PiLp.norm_single]; norm_num
    exact ⟨by linarith, by linarith⟩
  refine ⟨x₀, hx₀, by simp [u, show ‖x₀‖ = 3 / 2 by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), PiLp.norm_single]; norm_num], ?_⟩
  have hΩ_open : IsOpen Ω := (isOpen_Ioi.preimage continuous_norm).inter
    (isOpen_Iio.preimage continuous_norm)
  have hΩ_sub : Ω ⊆ {x : EuclideanSpace ℝ (Fin 6) | x ≠ 0} := fun x hx h0 ↦ by
    have := hx.1; simp [h0] at this; linarith
  have hu_cd_ne : ContDiffOn ℝ 1 u {x : EuclideanSpace ℝ (Fin 6) | x ≠ 0} := by
    have heq : EqOn u (fun x ↦ (‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) {x | x ≠ 0} := fun x hx ↦ by
      have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      dsimp [u]; rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hp.le]
      norm_num; exact (Real.rpow_neg_one ‖x‖).symm
    exact ((contDiff_norm_sq ℝ).contDiffOn.rpow_const_of_ne (p := (-1 / 2 : ℝ)) fun x hx ↦
      (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne').congr heq
  let G : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun x ↦ (-(‖x‖ ^ 2) ^ (-5 / 2 : ℝ)) • x
  have hG_cd : ContDiffOn ℝ 1 G {x : EuclideanSpace ℝ (Fin 6) | x ≠ 0} :=
    (((contDiff_norm_sq ℝ).contDiffOn.rpow_const_of_ne (p := (-5 / 2 : ℝ)) fun x hx ↦
      (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne').neg).smul contDiff_id.contDiffOn
  have hgrad_u : ∀ x ∈ Ω, ∇ u x = (-(‖x‖ ^ 2) ^ (-3 / 2 : ℝ)) • x := fun x hx ↦ by
    have hnx : 0 < ‖x‖ := by linarith [hx.1]
    have hfd_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6)) x) x := by
      convert ((contDiff_norm_sq ℝ).differentiable one_ne_zero x).hasFDerivAt using 1
      ext v; simp [two_smul]
    have hfd_pow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ (‖y‖ ^ 2) ^ (-1 / 2 : ℝ))
        ((-(‖x‖ ^ 2) ^ (-3 / 2 : ℝ)) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6)) x) x := by
      refine ((Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ))
        (Or.inl (sq_pos_of_pos hnx).ne')).comp_hasFDerivAt x hfd_sq).congr_fderiv ?_
      ext v; simp; norm_num; ring
    have hev : u =ᶠ[𝓝 x] fun y ↦ (‖y‖ ^ 2) ^ (-1 / 2 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds (hΩ_sub hx)) fun y hy ↦ by
        have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
        dsimp [u]; rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hny.le]
        norm_num; exact (Real.rpow_neg_one ‖y‖).symm
    have hfd_u := hfd_pow.congr_of_eventuallyEq hev
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6))).injective
    rw [toDual_gradient, hfd_u.fderiv]; ext v; simp
  have hJp_eq : ∀ x ∈ Ω, pLaplaceVec 3 (∇ u x) = G x := fun x hx ↦ by
    have hnx : 0 < ‖x‖ := by linarith [hx.1]
    rw [hgrad_u x hx, pLaplaceVec_def, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _), smul_smul]
    congr 1; norm_num
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx.le, ← Real.rpow_mul hnx.le]
    push_cast
    rw [show ‖x‖ ^ ((2 : ℝ) * -(3 / 2)) * ‖x‖ * ‖x‖ ^ ((2 : ℝ) * -(3 / 2)) =
        ‖x‖ ^ (-3 : ℝ) * ‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (-3 : ℝ) by rw [Real.rpow_one]; norm_num,
      ← Real.rpow_add hnx, ← Real.rpow_add hnx]; norm_num
  refine (isWeakLaneEmdenPLaplaceSolOn_iff _ _ _ _ _).mpr ⟨hu_cd_ne.mono hΩ_sub,
    fun φ hφ hφc hφs ↦ ?_⟩
  have hdiv_G : ∀ x ∈ Ω, (∑ i : Fin 6, fderiv ℝ (fun y ↦ G y i) x (EuclideanSpace.single i 1)) =
      -(1 * |u x| ^ ((5 : ℝ) - 1) * u x) := fun x hx ↦ by
    have hnx : 0 < ‖x‖ := by linarith [hx.1]
    have hfd_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6)) x) x := by
      convert ((contDiff_norm_sq ℝ).differentiable one_ne_zero x).hasFDerivAt using 1
      ext v; simp [two_smul]
    have hfd_pow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ -(‖y‖ ^ 2) ^ (-5 / 2 : ℝ))
        ((5 * (‖x‖ ^ 2) ^ (-7 / 2 : ℝ)) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6)) x) x := by
      refine (((Real.hasDerivAt_rpow_const (p := (-5 / 2 : ℝ))
        (Or.inl (sq_pos_of_pos hnx).ne')).comp_hasFDerivAt x hfd_sq).neg).congr_fderiv ?_
      ext v; simp; norm_num; ring
    have hfd_coord : ∀ i : Fin 6, fderiv ℝ (fun y ↦ G y i) x (EuclideanSpace.single i 1) =
        -(‖x‖ ^ 2) ^ (-5 / 2 : ℝ) + 5 * (‖x‖ ^ 2) ^ (-7 / 2 : ℝ) * (x i) ^ 2 := fun i ↦ by
      have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 6) ↦ G y i)
          (-(‖x‖ ^ 2) ^ (-5 / 2 : ℝ) • (EuclideanSpace.proj i :
            EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ) + x i •
              ((5 * (‖x‖ ^ 2) ^ (-7 / 2 : ℝ)) •
                InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6)) x)) x :=
        hfd_pow.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).hasFDerivAt
      rw [hmul.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply]
      have hproj_i : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ)
          (EuclideanSpace.single i 1) = 1 := by
        change (EuclideanSpace.single i (1 : ℝ)) i = 1; simp
      rw [hproj_i, EuclideanSpace.inner_single_right, conj_trivial]; ring
    simp_rw [hfd_coord, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [show (∑ i : Fin 6, x i ^ 2) = ‖x‖ ^ 2 by rw [EuclideanSpace.norm_sq_eq]; simp]
    rw [show 5 * (‖x‖ ^ 2) ^ (-7 / 2 : ℝ) * ‖x‖ ^ 2 = 5 * (‖x‖ ^ 2) ^ (-5 / 2 : ℝ) by
      calc 5 * (‖x‖ ^ 2) ^ (-7 / 2 : ℝ) * ‖x‖ ^ 2
          = 5 * ((‖x‖ ^ 2) ^ (-7 / 2 : ℝ) * (‖x‖ ^ 2) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 5 * (‖x‖ ^ 2) ^ (-5 / 2 : ℝ) := by
            rw [← Real.rpow_add (sq_pos_of_pos hnx)]; norm_num]
    dsimp [u]; rw [abs_of_pos (inv_pos.mpr hnx), ← Real.rpow_natCast ‖x‖ 2,
      ← Real.rpow_mul hnx.le, ← Real.rpow_neg_one, ← Real.rpow_mul hnx.le]
    push_cast; norm_num; rw [Real.rpow_neg_one]; field_simp [hnx.ne']; ring
  have hcomp_cd : ∀ i : Fin 6, ContDiff ℝ 1 (fun x ↦ φ x * G x i) := fun i ↦ by
    have hGi : ContDiffOn ℝ 1 (fun x ↦ G x i) {x | x ≠ 0} :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).contDiff).comp_contDiffOn hG_cd
    simpa only [smul_eq_mul, mul_comm] using
      hGi.contDiff_smul_of_tsupport_subset isOpen_ne hφ.contDiffOn (hφs.trans hΩ_sub)
  have hsum_ibp : ∑ i : Fin 6, ∫ x, fderiv ℝ (fun y ↦ φ y * G y i) x (EuclideanSpace.single i 1) =
      0 := Finset.sum_eq_zero fun i _ ↦
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hcomp_cd i) hφc.mul_right _
  have hfd_prod : ∀ i : Fin 6, ∀ x,
      fderiv ℝ (fun y ↦ φ y * G y i) x (EuclideanSpace.single i 1) =
        (if x ∈ Ω then ∇ φ x i * G x i + φ x * fderiv ℝ (fun y ↦ G y i) x
          (EuclideanSpace.single i 1) else 0) := fun i x ↦ by
    by_cases hx : x ∈ Ω
    · simp only [hx, ↓reduceIte]
      have hG_at : DifferentiableAt ℝ (fun y ↦ G y i) x :=
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ).differentiableAt.comp x
          ((hG_cd.contDiffAt (isOpen_ne.mem_nhds (hΩ_sub hx))).differentiableAt one_ne_zero))
      have hmul := (hφ.differentiable one_ne_zero x).hasFDerivAt.mul hG_at.hasFDerivAt
      have heq : (fun y ↦ φ y * G y i) = φ * fun y ↦ G y i := rfl
      rw [heq, hmul.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]
      rw [← inner_gradient_left (f := φ) (x := x), EuclideanSpace.inner_single_right,
        conj_trivial]; ring
    · simp only [hx, ↓reduceIte]
      have hnot : x ∉ tsupport (fun y ↦ φ y * G y i) := fun hm ↦
        hx (hφs (tsupport_mul_subset_left hm))
      rw [fderiv_of_notMem_tsupport ℝ hnot]; simp
  have hint_term : ∀ i : Fin 6, Integrable (fun x ↦ fderiv ℝ (fun y ↦ φ y * G y i) x
      (EuclideanSpace.single i 1)) volume := fun i ↦
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hcomp_cd i) hφc.mul_right _
  rw [← integral_finsetSum _ fun i _ ↦ hint_term i] at hsum_ibp
  have hset_eq : ∫ x in Ω, (⟪pLaplaceVec 3 (∇ u x), ∇ φ x⟫_ℝ -
      (1 * |u x| ^ ((5 : ℝ) - 1) * u x) * φ x) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx ↦ by
      simp only [hfd_prod _ x, hx, ↓reduceIte, Finset.sum_const_zero]]
      at hsum_ibp
    refine Eq.trans ?_ hsum_ibp
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ ?_
    simp_rw [hfd_prod _ x]
    simp only [hx, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv_G x hx, hJp_eq x hx]
    rw [show (∑ i : Fin 6, ∇ φ x i * G x i) = ⟪G x, ∇ φ x⟫_ℝ by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [RCLike.inner_apply]]
    ring
  have hint_L : IntegrableOn (fun x ↦ ⟪pLaplaceVec 3 (∇ u x), ∇ φ x⟫_ℝ) Ω volume :=
    intOn_cs hΩ_open hφc.isCompact hφs (((continuous_pLaplaceVec (by norm_num)).comp_continuousOn
      (contOn_grad hΩ_open (hu_cd_ne.mono hΩ_sub))).inner
      (hφ.continuous_gradient one_ne_zero).continuousOn) fun x hx ↦ by
        rw [TauCeti.gradient_of_notMem_tsupport hx, inner_zero_right]
  have hcont_R : ContinuousOn (fun x ↦ (1 * |u x| ^ ((5 : ℝ) - 1) * u x) * φ x) Ω :=
    (((continuousOn_const (c := (1 : ℝ))).mul ((continuous_abs_rpow_mul
      (by norm_num : (0 : ℝ) < 5)).comp_continuousOn (hu_cd_ne.mono hΩ_sub).continuousOn)).mul
      hφ.continuous.continuousOn).congr fun _ _ ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply]; ring
  have hint_R : IntegrableOn (fun x ↦ (1 * |u x| ^ ((5 : ℝ) - 1) * u x) * φ x) Ω volume :=
    intOn_cs hΩ_open hφc.isCompact hφs hcont_R fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  rw [integral_sub hint_L hint_R] at hset_eq; linarith

end Witnesses

end TauCeti.PDE

end
