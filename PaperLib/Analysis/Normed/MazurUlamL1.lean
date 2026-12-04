/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.Mankiewicz
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Tan's Theorem: The Mazur--Ulam Property for Real $L^1(\mu)$ Spaces

This module proves Tan's 2011 theorem that every real $L^1(\mu)$ space on a finite measure space
has the Mazur--Ulam property: every surjective isometry from the unit sphere of
`MeasureTheory.Lp ℝ 1 μ` onto the unit sphere of an arbitrary real normed space `Y` extends
uniquely to a surjective real-linear isometry `MeasureTheory.Lp ℝ 1 μ ≃ₗᵢ[ℝ] Y`.

## Main declarations

* `MeasureTheory.Lp.hasMazurUlamProperty_one_real`: for any finite measure `μ`,
  `NormedSpace.HasMazurUlamProperty (MeasureTheory.Lp ℝ 1 μ)`.
* `MeasureTheory.Lp.existsUnique_linearIsometryEquiv_of_sphere_one_real`: every surjective isometry
  between the unit sphere of `MeasureTheory.Lp ℝ 1 μ` and that of a real normed space `Y` admits a
  unique extension to a surjective real-linear isometry `MeasureTheory.Lp ℝ 1 μ ≃ₗᵢ[ℝ] Y`.
* `MeasureTheory.Lp.hasMazurUlamProperty_one_real_Icc_witness`: concrete nontrivial witness on
  `L¹([0, 1])` with restricted Lebesgue measure.
-/

public section

open Set Metric MeasureTheory Filter Topology
open scoped Pointwise

namespace MeasureTheory.Lp

section HelperLemmas

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Closed midpoint-convex subsets of a real normed space are convex. -/
private lemma convex_of_isClosed_midpoint {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set Y} (hclosed : IsClosed S)
    (hmid : ∀ x ∈ S, ∀ y ∈ S, (2⁻¹ : ℝ) • (x + y) ∈ S) : Convex ℝ S := by
  have hdyadic : ∀ n : ℕ, ∀ k : ℕ, k ≤ 2 ^ n → ∀ x ∈ S, ∀ y ∈ S,
      ((k : ℝ) / (2 : ℝ) ^ n) • x + (1 - (k : ℝ) / (2 : ℝ) ^ n) • y ∈ S := by
    intro n
    induction n with
    | zero =>
      intro k hk x hx y hy
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl <;> simpa using ‹_›
    | succ n ih =>
      intro k hk x hx y hy
      by_cases hle : k ≤ 2 ^ n
      · have h1 := ih k hle x hx y hy
        have h2 := hmid _ h1 y hy
        have heq : (2⁻¹ : ℝ) • (((k : ℝ) / (2 : ℝ) ^ n) • x +
            (1 - (k : ℝ) / (2 : ℝ) ^ n) • y + y) =
            ((k : ℝ) / (2 : ℝ) ^ (n + 1)) • x + (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) • y := by
          have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
          rw [smul_add, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
          congr 1
          · congr 1; rw [hpow]; field_simp
          · congr 1; rw [hpow]; field_simp; ring
        rwa [heq] at h2
      · set m : ℕ := k - 2 ^ n
        have hm_le : m ≤ 2 ^ n := by omega
        have hk_eq : (k : ℝ) = (2 : ℝ) ^ n + (m : ℝ) := by
          have : k = 2 ^ n + m := by omega
          exact_mod_cast this
        have h1 := ih m hm_le x hx y hy
        have h2 := hmid x hx _ h1
        have heq : (2⁻¹ : ℝ) • (x + (((m : ℝ) / (2 : ℝ) ^ n) • x +
            (1 - (m : ℝ) / (2 : ℝ) ^ n) • y)) =
            ((k : ℝ) / (2 : ℝ) ^ (n + 1)) • x + (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) • y := by
          have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
          rw [smul_add, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
          congr 1
          · congr 1; rw [hk_eq, hpow]; field_simp
          · congr 1; rw [hk_eq, hpow]; field_simp; ring
        rwa [heq] at h2
  intro x hx y hy a b ha hb hab
  have ha1 : a ≤ 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]
  let k : ℕ → ℕ := fun n => Nat.floor (a * (2 : ℝ) ^ n)
  let t : ℕ → ℝ := fun n => (k n : ℝ) / (2 : ℝ) ^ n
  have hk_le : ∀ n, k n ≤ 2 ^ n := by
    intro n
    have h1 : a * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) n]
    have h2 : a * (2 : ℝ) ^ n ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h1
    exact Nat.floor_le_of_le h2
  have ht_mem : ∀ n, t n • x + (1 - t n) • y ∈ S := fun n => hdyadic n (k n) (hk_le n) x hx y hy
  have ht_tendsto : Tendsto t atTop (𝓝 a) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (g := fun n : ℕ => 1 / (2 : ℝ) ^ n) (fun _ => norm_nonneg _) (fun n => ?_) ?_)
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl1 : (k n : ℝ) ≤ a * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
      have hfl2 : a * (2 : ℝ) ^ n < (k n : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [Real.norm_eq_abs, abs_le]
      have hsub : t n - a = ((k n : ℝ) - a * (2 : ℝ) ^ n) / (2 : ℝ) ^ n := by
        simp only [t]; field_simp [h2pos.ne']
      constructor
      · have : -1 / (2 : ℝ) ^ n ≤ ((k n : ℝ) - a * (2 : ℝ) ^ n) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right (by linarith) h2pos.le
        rw [neg_div] at this
        linarith
      · have : ((k n : ℝ) - a * (2 : ℝ) ^ n) / (2 : ℝ) ^ n ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) h2pos.le
        have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n := by positivity
        linarith
    · have : Tendsto (fun n : ℕ => ((2⁻¹ : ℝ) ^ n)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa [inv_pow, one_div] using this
  have hcomb : Tendsto (fun n => t n • x + (1 - t n) • y) atTop (𝓝 (a • x + (1 - a) • y)) :=
    (ht_tendsto.smul_const x).add ((tendsto_const_nhds.sub ht_tendsto).smul_const y)
  exact hclosed.mem_of_tendsto hcomb (Eventually.of_forall ht_mem)

/-- A measurable sign function `θ : Ω → ℝ` taking values in `{-1, 1}`. -/
private def IsSign (θ : Ω → ℝ) : Prop :=
  Measurable θ ∧ ∀ ω, θ ω = 1 ∨ θ ω = -1

private lemma IsSign.neg {θ : Ω → ℝ} (hθ : IsSign θ) : IsSign (fun ω => -θ ω) :=
  ⟨hθ.1.neg, fun ω => by rcases hθ.2 ω with h | h <;> simp [h]⟩

private lemma IsSign.abs_eq_one {θ : Ω → ℝ} (hθ : IsSign θ) (ω : Ω) : |θ ω| = 1 := by
  rcases hθ.2 ω with h | h <;> simp [h]

private lemma IsSign.mul_self {θ : Ω → ℝ} (hθ : IsSign θ) (ω : Ω) : θ ω * θ ω = 1 := by
  rcases hθ.2 ω with h | h <;> simp [h]

private lemma IsSign.integrable_mul {θ : Ω → ℝ} (hθ : IsSign θ) (x : Lp ℝ 1 μ) :
    Integrable (fun ω => θ ω * x ω) μ := by
  have hx : Integrable (fun ω => x ω) μ := L1.integrable_coeFn x
  refine hx.norm.mono' (hθ.1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x)) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_mul, hθ.abs_eq_one ω, one_mul, Real.norm_eq_abs]

/-- The positive face in the unit sphere of `L¹(μ)` associated with a measurable sign `θ`. -/
private def l1Face (μ : Measure Ω) (θ : Ω → ℝ) : Set (Lp ℝ 1 μ) :=
  {u : Lp ℝ 1 μ | ‖u‖ = 1 ∧ ∀ᵐ ω ∂μ, 0 ≤ θ ω * u ω}

private lemma l1Face_isClosed {θ : Ω → ℝ} (hθ : IsSign θ) : IsClosed (l1Face μ θ) := by
  have h1 : IsClosed {u : Lp ℝ 1 μ | ‖u‖ = 1} :=
    isClosed_eq continuous_norm continuous_const
  have h2 : IsClosed {u : Lp ℝ 1 μ | ∀ᵐ ω ∂μ, 0 ≤ θ ω * u ω} := by
    have heq : {u : Lp ℝ 1 μ | ∀ᵐ ω ∂μ, 0 ≤ θ ω * u ω} =
        {u : Lp ℝ 1 μ | ∫ ω, θ ω * u ω ∂μ = ‖u‖} := by
      ext u
      simp only [mem_ofPred_eq]
      rw [L1.norm_eq_integral_norm]
      constructor
      · intro hu
        refine integral_congr_ae ?_
        filter_upwards [hu] with ω hω
        rw [Real.norm_eq_abs]
        have h1 : |θ ω * u ω| = |u ω| := by rw [abs_mul, hθ.abs_eq_one ω, one_mul]
        rw [← h1, abs_of_nonneg hω]
      · intro hint
        have hnonneg : 0 ≤ᵐ[μ] fun ω => ‖u ω‖ - θ ω * u ω := by
          filter_upwards with ω
          change (0 : ℝ) ≤ ‖u ω‖ - θ ω * u ω
          rw [Real.norm_eq_abs]
          have h1 : θ ω * u ω ≤ |θ ω * u ω| := le_abs_self _
          rw [abs_mul, hθ.abs_eq_one ω, one_mul] at h1
          linarith
        have hint' : Integrable (fun ω => ‖u ω‖ - θ ω * u ω) μ :=
          (L1.integrable_coeFn u).norm.sub (hθ.integrable_mul u)
        have hzero : ∫ ω, (‖u ω‖ - θ ω * u ω) ∂μ = 0 := by
          rw [integral_sub (L1.integrable_coeFn u).norm (hθ.integrable_mul u), hint, sub_self]
        have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint').mp hzero
        filter_upwards [hae] with ω hω
        have hnorm : ‖u ω‖ = θ ω * u ω := sub_eq_zero.mp hω
        linarith [norm_nonneg (u ω)]
    rw [heq]
    have hcont : Continuous (fun u : Lp ℝ 1 μ => ∫ ω, θ ω * u ω ∂μ) := by
      refine Metric.continuous_iff.mpr fun u ε hε => ⟨ε, hε, fun v huv => ?_⟩
      rw [Real.dist_eq, ← integral_sub (hθ.integrable_mul v) (hθ.integrable_mul u)]
      have hle : |∫ ω, (θ ω * v ω - θ ω * u ω) ∂μ| ≤ ‖v - u‖ := by
        calc
          |∫ ω, (θ ω * v ω - θ ω * u ω) ∂μ|
              = ‖∫ ω, (θ ω * v ω - θ ω * u ω) ∂μ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ ω, ‖θ ω * v ω - θ ω * u ω‖ ∂μ := norm_integral_le_integral_norm _
          _ = ∫ ω, ‖(v - u) ω‖ ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub v u] with ω hω
            rw [Pi.sub_apply] at hω
            rw [hω, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul, hθ.abs_eq_one ω,
              one_mul]
          _ = ‖v - u‖ := (L1.norm_eq_integral_norm (v - u)).symm
      rw [dist_eq_norm_sub] at huv
      exact hle.trans_lt huv
    exact isClosed_eq hcont continuous_norm
  exact h1.inter h2

private lemma exists_full_support_mem_l1Face [IsFiniteMeasure μ] (hμ : μ univ ≠ 0)
    {θ : Ω → ℝ} (hθ : IsSign θ) :
    ∃ u₀ ∈ l1Face μ θ, ∀ᵐ ω ∂μ, u₀ ω ≠ 0 := by
  have hmem : MemLp θ 1 μ := by
    refine MemLp.of_bound hθ.1.aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, hθ.abs_eq_one ω]
  set g : Lp ℝ 1 μ := hmem.toLp θ
  have hg_ae : g =ᵐ[μ] θ := hmem.coeFn_toLp
  have hg_norm : ‖g‖ = μ.real univ := by
    rw [L1.norm_eq_integral_norm]
    have : ∫ ω, ‖g ω‖ ∂μ = ∫ _ω, (1 : ℝ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hg_ae] with ω hω
      rw [hω, Real.norm_eq_abs, hθ.abs_eq_one ω]
    rw [this, integral_const, smul_eq_mul, mul_one]
  have hμ_pos : 0 < μ.real univ := ENNReal.toReal_pos hμ (measure_ne_top μ univ)
  set u₀ : Lp ℝ 1 μ := (μ.real univ)⁻¹ • g
  refine ⟨u₀, ⟨?_, ?_⟩, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le), hg_norm,
      inv_mul_cancel₀ hμ_pos.ne']
  · filter_upwards [Lp.coeFn_smul (μ.real univ)⁻¹ g, hg_ae] with ω hsmul hgω
    rw [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [hsmul, hgω, ← mul_assoc, mul_comm (θ ω), mul_assoc, hθ.mul_self ω, mul_one]
    exact inv_nonneg.mpr hμ_pos.le
  · filter_upwards [Lp.coeFn_smul (μ.real univ)⁻¹ g, hg_ae] with ω hsmul hgω
    rw [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [hsmul, hgω]
    have hθne : θ ω ≠ 0 := by rcases hθ.2 ω with h | h <;> simp [h]
    exact mul_ne_zero (inv_ne_zero hμ_pos.ne') hθne

private lemma norm_sub_eq_two_of_mem_faces {θ : Ω → ℝ} (hθ : IsSign θ)
    {u v : Lp ℝ 1 μ} (hu : u ∈ l1Face μ θ) (hv : v ∈ l1Face μ (fun ω => -θ ω)) :
    ‖u - v‖ = 2 := by
  have h1 : ‖u - v‖ = ∫ ω, (‖u ω‖ + ‖v ω‖) ∂μ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u v, hu.2, hv.2] with ω hsub huω hvω
    rw [Pi.sub_apply] at hsub
    rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have ha : |θ ω * u ω| = |u ω| := by rw [abs_mul, hθ.abs_eq_one ω, one_mul]
    have hb : |θ ω * v ω| = |v ω| := by rw [abs_mul, hθ.abs_eq_one ω, one_mul]
    have hab : |θ ω * (u ω - v ω)| = |u ω - v ω| := by rw [abs_mul, hθ.abs_eq_one ω, one_mul]
    rw [← ha, ← hb, ← hab, mul_sub]
    have hv' : θ ω * v ω ≤ 0 := by linarith
    rw [abs_of_nonneg huω, abs_of_nonpos hv', abs_of_nonneg (by linarith)]
    ring
  rw [h1, integral_add (L1.integrable_coeFn u).norm (L1.integrable_coeFn v).norm,
    ← L1.norm_eq_integral_norm, ← L1.norm_eq_integral_norm, hu.1, hv.1]
  norm_num

private lemma mem_neg_face_of_full_support_dist_two {θ : Ω → ℝ} (hθ : IsSign θ)
    {u v : Lp ℝ 1 μ} (hu : u ∈ l1Face μ θ) (hsupp : ∀ᵐ ω ∂μ, u ω ≠ 0)
    (hv_norm : ‖v‖ = 1) (hdist : ‖u - v‖ = 2) :
    v ∈ l1Face μ (fun ω => -θ ω) := by
  refine ⟨hv_norm, ?_⟩
  have hnonneg : 0 ≤ᵐ[μ] fun ω => ‖u ω‖ + ‖v ω‖ - ‖(u - v) ω‖ := by
    filter_upwards [Lp.coeFn_sub u v] with ω hsub
    change (0 : ℝ) ≤ ‖u ω‖ + ‖v ω‖ - ‖(u - v) ω‖
    rw [Pi.sub_apply] at hsub
    rw [hsub]
    linarith [norm_sub_le (u ω) (v ω)]
  have hint1 : Integrable (fun ω => ‖u ω‖ + ‖v ω‖) μ :=
    (L1.integrable_coeFn u).norm.add (L1.integrable_coeFn v).norm
  have hint : Integrable (fun ω => ‖u ω‖ + ‖v ω‖ - ‖(u - v) ω‖) μ :=
    hint1.sub (L1.integrable_coeFn (u - v)).norm
  have hzero : ∫ ω, (‖u ω‖ + ‖v ω‖ - ‖(u - v) ω‖) ∂μ = 0 := by
    rw [integral_sub hint1 (L1.integrable_coeFn (u - v)).norm,
      integral_add (L1.integrable_coeFn u).norm (L1.integrable_coeFn v).norm,
      ← L1.norm_eq_integral_norm, ← L1.norm_eq_integral_norm, ← L1.norm_eq_integral_norm,
      hu.1, hv_norm, hdist]
    norm_num
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero
  filter_upwards [hae, Lp.coeFn_sub u v, hu.2, hsupp] with ω hω hsub huω hune
  rw [Pi.sub_apply] at hsub
  change ‖u ω‖ + ‖v ω‖ - ‖(u - v) ω‖ = 0 at hω
  rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at hω
  have hEq : |u ω - v ω| = |u ω| + |v ω| := by linarith
  have hθu_pos : 0 < θ ω * u ω := by
    have hne : θ ω * u ω ≠ 0 := mul_ne_zero (by rcases hθ.2 ω with h | h <;> simp [h]) hune
    exact lt_of_le_of_ne huω hne.symm
  have hmul : |θ ω * u ω - θ ω * v ω| = |θ ω * u ω| + |θ ω * v ω| := by
    rw [← mul_sub, abs_mul, abs_mul, abs_mul, hθ.abs_eq_one ω, one_mul, one_mul, one_mul]
    exact hEq
  by_contra hlt
  push Not at hlt
  have hθv_pos : 0 < θ ω * v ω := by linarith
  rw [abs_of_pos hθu_pos, abs_of_pos hθv_pos] at hmul
  rcases le_total (θ ω * u ω) (θ ω * v ω) with hle | hle
  · rw [abs_of_nonpos (by linarith)] at hmul
    linarith
  · rw [abs_of_nonneg (by linarith)] at hmul
    linarith

private noncomputable def sphereExtend {Y : Type*} [NormedAddCommGroup Y]
    (Δ : sphere (0 : Lp ℝ 1 μ) 1 ≃ᵢ sphere (0 : Y) 1) (u : Lp ℝ 1 μ) : Y :=
  if hu : ‖u‖ = 1 then (Δ ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩).1 else 0

private lemma sphereExtend_eq {Y : Type*} [NormedAddCommGroup Y]
    (Δ : sphere (0 : Lp ℝ 1 μ) 1 ≃ᵢ sphere (0 : Y) 1) {u : Lp ℝ 1 μ} (hu : ‖u‖ = 1) :
    sphereExtend Δ u = (Δ ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩).1 := by
  simp only [sphereExtend, hu, ↓reduceDIte]

private lemma face_image_isClosed {Y : Type*} [NormedAddCommGroup Y]
    (Δ : sphere (0 : Lp ℝ 1 μ) 1 ≃ᵢ sphere (0 : Y) 1) {θ : Ω → ℝ} (hθ : IsSign θ) :
    IsClosed (sphereExtend Δ '' l1Face μ θ) := by
  rw [← isSeqClosed_iff_isClosed]
  intro yseq y hyseq htend
  choose useq huseq hyuseq using hyseq
  have hy_norm : ‖y‖ = 1 := by
    have hnorm_seq : (fun n => ‖yseq n‖) = fun _ => (1 : ℝ) := by
      funext n
      rw [← hyuseq n, sphereExtend_eq Δ (huseq n).1]
      exact mem_sphere_zero_iff_norm.mp (Δ _).2
    have ht1 : Tendsto (fun n => ‖yseq n‖) atTop (𝓝 ‖y‖) :=
      continuous_norm.tendsto y |>.comp htend
    rw [hnorm_seq] at ht1
    exact tendsto_nhds_unique ht1 tendsto_const_nhds
  let u : Lp ℝ 1 μ := (Δ.symm ⟨y, mem_sphere_zero_iff_norm.mpr hy_norm⟩).1
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (Δ.symm _).2
  have huseq_tend : Tendsto useq atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero] at htend ⊢
    have hdist_eq : ∀ n, dist (useq n) u = dist (yseq n) y := fun n => by
      have h1 := Δ.dist_eq ⟨useq n, mem_sphere_zero_iff_norm.mpr (huseq n).1⟩
        (Δ.symm ⟨y, mem_sphere_zero_iff_norm.mpr hy_norm⟩)
      rw [IsometryEquiv.apply_symm_apply] at h1
      have h2 : (Δ ⟨useq n, mem_sphere_zero_iff_norm.mpr (huseq n).1⟩).1 = yseq n := by
        rw [← sphereExtend_eq Δ (huseq n).1, hyuseq n]
      simpa only [Subtype.dist_eq, h2, u] using h1.symm
    simpa only [hdist_eq] using htend
  refine ⟨u, (l1Face_isClosed hθ).mem_of_tendsto huseq_tend (Eventually.of_forall huseq), ?_⟩
  rw [sphereExtend_eq Δ hu_norm]
  have hsub : (⟨u, mem_sphere_zero_iff_norm.mpr hu_norm⟩ : sphere (0 : Lp ℝ 1 μ) 1) =
      Δ.symm ⟨y, mem_sphere_zero_iff_norm.mpr hy_norm⟩ := Subtype.ext rfl
  rw [hsub, IsometryEquiv.apply_symm_apply]

private lemma face_image_neg_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [IsFiniteMeasure μ] (hμ : μ univ ≠ 0)
    (Δ : sphere (0 : Lp ℝ 1 μ) 1 ≃ᵢ sphere (0 : Y) 1) {θ : Ω → ℝ} (hθ : IsSign θ) :
    sphereExtend Δ '' l1Face μ (fun ω => -θ ω) = -(sphereExtend Δ '' l1Face μ θ) := by
  have hsub_neg : ∀ {η : Ω → ℝ}, IsSign η →
      -(sphereExtend Δ '' l1Face μ η) ⊆ sphereExtend Δ '' l1Face μ (fun ω => -η ω) := by
    intro η hη y hy
    rcases Set.mem_neg.mp hy with ⟨u, hu, hfu⟩
    have hy_eq : y = -sphereExtend Δ u := by
      have := congrArg Neg.neg hfu
      simpa only [neg_neg] using this.symm
    rw [hy_eq]
    obtain ⟨u₀, hu₀, hu₀_supp⟩ := exists_full_support_mem_l1Face hμ hη
    have hfull : ∀ {w : Lp ℝ 1 μ}, w ∈ l1Face μ η → (∀ᵐ ω ∂μ, w ω ≠ 0) →
        -sphereExtend Δ w ∈ sphereExtend Δ '' l1Face μ (fun ω => -η ω) := by
      intro w hw hw_supp
      have hfw_norm : ‖sphereExtend Δ w‖ = 1 := by
        rw [sphereExtend_eq Δ hw.1]
        exact mem_sphere_zero_iff_norm.mp (Δ _).2
      have hneg_mem : -sphereExtend Δ w ∈ sphere (0 : Y) 1 := by
        rw [mem_sphere_zero_iff_norm, _root_.norm_neg, hfw_norm]
      set v : Lp ℝ 1 μ := (Δ.symm ⟨-sphereExtend Δ w, hneg_mem⟩).1
      have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (Δ.symm _).2
      have hdist : ‖w - v‖ = 2 := by
        have h1 := Δ.dist_eq ⟨w, mem_sphere_zero_iff_norm.mpr hw.1⟩
          (Δ.symm ⟨-sphereExtend Δ w, hneg_mem⟩)
        rw [IsometryEquiv.apply_symm_apply] at h1
        have h2 : dist (sphereExtend Δ w) (-sphereExtend Δ w) = dist w v := by
          simpa only [Subtype.dist_eq, sphereExtend_eq Δ hw.1, v] using h1
        rw [dist_eq_norm_sub, dist_eq_norm_sub, sub_neg_eq_add, ← two_smul ℝ (sphereExtend Δ w),
          norm_smul, Real.norm_two, hfw_norm, mul_one] at h2
        exact h2.symm
      have hv_mem : v ∈ l1Face μ (fun ω => -η ω) :=
        mem_neg_face_of_full_support_dist_two hη hw hw_supp hv_norm hdist
      refine ⟨v, hv_mem, ?_⟩
      rw [sphereExtend_eq Δ hv_norm]
      have hsub : (⟨v, mem_sphere_zero_iff_norm.mpr hv_norm⟩ : sphere (0 : Lp ℝ 1 μ) 1) =
          Δ.symm ⟨-sphereExtend Δ w, hneg_mem⟩ := Subtype.ext rfl
      rw [hsub, IsometryEquiv.apply_symm_apply]
    let c : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    let w : ℕ → Lp ℝ 1 μ := fun n => u + c n • u₀
    have hw_nonneg : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ η ω * (w n) ω := by
      intro n
      filter_upwards [Lp.coeFn_add u (c n • u₀), Lp.coeFn_smul (c n) u₀, hu.2, hu₀.2] with
        ω hadd hsmul huω hu₀ω
      rw [Pi.add_apply] at hadd
      rw [Pi.smul_apply, smul_eq_mul] at hsmul
      rw [hadd, hsmul, mul_add]
      have hc : 0 ≤ c n := by positivity
      have hterm : 0 ≤ η ω * (c n * u₀ ω) := by
        rw [← mul_assoc, mul_comm (η ω), mul_assoc]
        exact mul_nonneg hc hu₀ω
      linarith
    have hw_norm : ∀ n, ‖w n‖ = 1 + c n := by
      intro n
      rw [L1.norm_eq_integral_norm]
      have h1 : ∫ ω, ‖(w n) ω‖ ∂μ = ∫ ω, (‖u ω‖ + c n * ‖u₀ ω‖) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u (c n • u₀), Lp.coeFn_smul (c n) u₀, hu.2, hu₀.2] with
          ω hadd hsmul huω hu₀ω
        rw [Pi.add_apply] at hadd
        rw [Pi.smul_apply, smul_eq_mul] at hsmul
        have hc : 0 ≤ c n := by positivity
        have hpos : 0 ≤ η ω * (u ω + c n * u₀ ω) := by
          rw [mul_add, ← mul_assoc, mul_comm (η ω), mul_assoc]
          linarith [mul_nonneg hc hu₀ω]
        rw [hadd, hsmul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        have ha : |η ω * (u ω + c n * u₀ ω)| = |u ω + c n * u₀ ω| := by
          rw [abs_mul, hη.abs_eq_one ω, one_mul]
        have hb : |η ω * u ω| = |u ω| := by rw [abs_mul, hη.abs_eq_one ω, one_mul]
        have hd : |η ω * u₀ ω| = |u₀ ω| := by rw [abs_mul, hη.abs_eq_one ω, one_mul]
        rw [← ha, ← hb, ← hd, abs_of_nonneg hpos, abs_of_nonneg huω, abs_of_nonneg hu₀ω]
        ring
      rw [h1, integral_add (L1.integrable_coeFn u).norm ((L1.integrable_coeFn u₀).norm.const_mul _),
        integral_const_mul, ← L1.norm_eq_integral_norm, ← L1.norm_eq_integral_norm, hu.1, hu₀.1,
        mul_one]
    let un : ℕ → Lp ℝ 1 μ := fun n => (1 + c n)⁻¹ • w n
    have hun_mem : ∀ n, un n ∈ l1Face μ η := by
      intro n
      have hpos : 0 < 1 + c n := by positivity
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), hw_norm n,
          inv_mul_cancel₀ hpos.ne']
      · filter_upwards [Lp.coeFn_smul (1 + c n)⁻¹ (w n), hw_nonneg n] with ω hsmul hwω
        rw [Pi.smul_apply, smul_eq_mul] at hsmul
        rw [hsmul, ← mul_assoc, mul_comm (η ω), mul_assoc]
        exact mul_nonneg (inv_nonneg.mpr hpos.le) hwω
    have hun_supp : ∀ n, ∀ᵐ ω ∂μ, (un n) ω ≠ 0 := by
      intro n
      have hpos : 0 < 1 + c n := by positivity
      have hcpos : 0 < c n := by positivity
      filter_upwards [Lp.coeFn_smul (1 + c n)⁻¹ (w n), Lp.coeFn_add u (c n • u₀),
        Lp.coeFn_smul (c n) u₀, hu.2, hu₀.2, hu₀_supp] with
          ω hsmul1 hadd hsmul2 huω hu₀ω hu₀ne
      rw [Pi.smul_apply, smul_eq_mul] at hsmul1 hsmul2
      rw [Pi.add_apply] at hadd
      rw [hsmul1, hadd, hsmul2]
      have hηu₀_pos : 0 < η ω * u₀ ω := by
        have hne : η ω * u₀ ω ≠ 0 := mul_ne_zero (by rcases hη.2 ω with h | h <;> simp [h]) hu₀ne
        exact lt_of_le_of_ne hu₀ω hne.symm
      have hηsum : 0 < η ω * (u ω + c n * u₀ ω) := by
        rw [mul_add, ← mul_assoc, mul_comm (η ω), mul_assoc]
        linarith [mul_pos hcpos hηu₀_pos]
      have hsum_ne : u ω + c n * u₀ ω ≠ 0 := fun h0 => by simp [h0] at hηsum
      exact mul_ne_zero (inv_ne_zero hpos.ne') hsum_ne
    have hc_tend : Tendsto c atTop (𝓝 0) := by
      simpa only [c, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hun_tend : Tendsto un atTop (𝓝 u) := by
      have hinv : Tendsto (fun n => (1 + c n)⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ)).add hc_tend).inv₀ (by norm_num)
      have hw_tend : Tendsto w atTop (𝓝 u) := by
        simpa using tendsto_const_nhds.add (hc_tend.smul_const u₀)
      simpa using hinv.smul hw_tend
    have hfun_tend : Tendsto (fun n => -sphereExtend Δ (un n)) atTop (𝓝 (-sphereExtend Δ u)) := by
      refine Tendsto.neg ?_
      rw [tendsto_iff_dist_tendsto_zero] at hun_tend ⊢
      have hdist : ∀ n, dist (sphereExtend Δ (un n)) (sphereExtend Δ u) = dist (un n) u := by
        intro n
        rw [sphereExtend_eq Δ (hun_mem n).1, sphereExtend_eq Δ hu.1]
        exact Δ.dist_eq ⟨un n, mem_sphere_zero_iff_norm.mpr (hun_mem n).1⟩
          ⟨u, mem_sphere_zero_iff_norm.mpr hu.1⟩
      simpa only [hdist] using hun_tend
    exact (face_image_isClosed Δ hη.neg).mem_of_tendsto hfun_tend
      (Eventually.of_forall fun n => hfull (hun_mem n) (hun_supp n))
  refine Subset.antisymm ?_ (hsub_neg hθ)
  have h1 := hsub_neg hθ.neg
  have hnegneg : (fun ω => -(-θ ω)) = θ := by funext ω; exact neg_neg (θ ω)
  rw [hnegneg] at h1
  intro y hy
  exact Set.mem_neg.mpr (h1 (Set.neg_mem_neg.mpr hy))

private lemma face_image_convex {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [IsFiniteMeasure μ] (hμ : μ univ ≠ 0)
    (Δ : sphere (0 : Lp ℝ 1 μ) 1 ≃ᵢ sphere (0 : Y) 1) {θ : Ω → ℝ} (hθ : IsSign θ) :
    Convex ℝ (sphereExtend Δ '' l1Face μ θ) := by
  refine convex_of_isClosed_midpoint (face_image_isClosed Δ hθ) ?_
  rintro y₁ ⟨u₁, hu₁, rfl⟩ y₂ ⟨u₂, hu₂, rfl⟩
  have hneg_eq := face_image_neg_eq hμ Δ hθ
  have hneg2 : -sphereExtend Δ u₂ ∈ sphereExtend Δ '' l1Face μ (fun ω => -θ ω) := by
    rw [hneg_eq]
    exact Set.neg_mem_neg.mpr ⟨u₂, hu₂, rfl⟩
  rcases hneg2 with ⟨v₂, hv₂, hv₂_eq⟩
  have hsum_norm : ‖sphereExtend Δ u₁ + sphereExtend Δ u₂‖ = 2 := by
    have h1 := Δ.dist_eq ⟨u₁, mem_sphere_zero_iff_norm.mpr hu₁.1⟩
      ⟨v₂, mem_sphere_zero_iff_norm.mpr hv₂.1⟩
    have h2 : dist (sphereExtend Δ u₁) (sphereExtend Δ v₂) = dist u₁ v₂ := by
      simpa only [Subtype.dist_eq, sphereExtend_eq Δ hu₁.1, sphereExtend_eq Δ hv₂.1] using h1
    rw [hv₂_eq, dist_eq_norm_sub, sub_neg_eq_add, dist_eq_norm_sub] at h2
    rw [h2, norm_sub_eq_two_of_mem_faces hθ hu₁ hv₂]
  set m : Y := (2⁻¹ : ℝ) • (sphereExtend Δ u₁ + sphereExtend Δ u₂)
  have hm_norm : ‖m‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hsum_norm]
    norm_num
  set w : Lp ℝ 1 μ := (Δ.symm ⟨m, mem_sphere_zero_iff_norm.mpr hm_norm⟩).1
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (Δ.symm _).2
  have hfw : sphereExtend Δ w = m := by
    rw [sphereExtend_eq Δ hw_norm]
    have hsub : (⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩ : sphere (0 : Lp ℝ 1 μ) 1) =
        Δ.symm ⟨m, mem_sphere_zero_iff_norm.mpr hm_norm⟩ := Subtype.ext rfl
    rw [hsub, IsometryEquiv.apply_symm_apply]
  have hdist1 : ‖u₁ - w‖ = (2⁻¹ : ℝ) * ‖u₁ - u₂‖ := by
    have h3 : ‖sphereExtend Δ u₁ - m‖ = ‖u₁ - w‖ := by
      rw [← hfw, ← dist_eq_norm_sub, ← dist_eq_norm_sub,
        sphereExtend_eq Δ hu₁.1, sphereExtend_eq Δ hw_norm]
      exact Δ.dist_eq ⟨u₁, mem_sphere_zero_iff_norm.mpr hu₁.1⟩
        ⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩
    have h4 : ‖sphereExtend Δ u₁ - sphereExtend Δ u₂‖ = ‖u₁ - u₂‖ := by
      rw [← dist_eq_norm_sub, ← dist_eq_norm_sub,
        sphereExtend_eq Δ hu₁.1, sphereExtend_eq Δ hu₂.1]
      exact Δ.dist_eq ⟨u₁, mem_sphere_zero_iff_norm.mpr hu₁.1⟩
        ⟨u₂, mem_sphere_zero_iff_norm.mpr hu₂.1⟩
    rw [← h3, ← h4,
      show sphereExtend Δ u₁ - m = (2⁻¹ : ℝ) • (sphereExtend Δ u₁ - sphereExtend Δ u₂) by
        simp only [m]; module,
      norm_smul, Real.norm_of_nonneg (by positivity)]
  have hdist2 : ‖w - u₂‖ = (2⁻¹ : ℝ) * ‖u₁ - u₂‖ := by
    have h3 : ‖m - sphereExtend Δ u₂‖ = ‖w - u₂‖ := by
      rw [← hfw, ← dist_eq_norm_sub, ← dist_eq_norm_sub,
        sphereExtend_eq Δ hw_norm, sphereExtend_eq Δ hu₂.1]
      exact Δ.dist_eq ⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩
        ⟨u₂, mem_sphere_zero_iff_norm.mpr hu₂.1⟩
    have h4 : ‖sphereExtend Δ u₁ - sphereExtend Δ u₂‖ = ‖u₁ - u₂‖ := by
      rw [← dist_eq_norm_sub, ← dist_eq_norm_sub,
        sphereExtend_eq Δ hu₁.1, sphereExtend_eq Δ hu₂.1]
      exact Δ.dist_eq ⟨u₁, mem_sphere_zero_iff_norm.mpr hu₁.1⟩
        ⟨u₂, mem_sphere_zero_iff_norm.mpr hu₂.1⟩
    rw [← h3, ← h4,
      show m - sphereExtend Δ u₂ = (2⁻¹ : ℝ) • (sphereExtend Δ u₁ - sphereExtend Δ u₂) by
        simp only [m]; module,
      norm_smul, Real.norm_of_nonneg (by positivity)]
  have htri : ‖u₁ - w‖ + ‖w - u₂‖ = ‖u₁ - u₂‖ := by linarith
  have hnonneg : 0 ≤ᵐ[μ] fun ω => ‖(u₁ - w) ω‖ + ‖(w - u₂) ω‖ - ‖(u₁ - u₂) ω‖ := by
    filter_upwards [Lp.coeFn_sub u₁ w, Lp.coeFn_sub w u₂, Lp.coeFn_sub u₁ u₂] with ω h1 h2 h3
    change (0 : ℝ) ≤ ‖(u₁ - w) ω‖ + ‖(w - u₂) ω‖ - ‖(u₁ - u₂) ω‖
    rw [Pi.sub_apply] at h1 h2 h3
    rw [h1, h2, h3]
    have := norm_add_le (u₁ ω - w ω) (w ω - u₂ ω)
    rw [sub_add_sub_cancel] at this
    linarith
  have hint1 : Integrable (fun ω => ‖(u₁ - w) ω‖ + ‖(w - u₂) ω‖) μ :=
    (L1.integrable_coeFn (u₁ - w)).norm.add (L1.integrable_coeFn (w - u₂)).norm
  have hint : Integrable (fun ω => ‖(u₁ - w) ω‖ + ‖(w - u₂) ω‖ - ‖(u₁ - u₂) ω‖) μ :=
    hint1.sub (L1.integrable_coeFn (u₁ - u₂)).norm
  have hzero : ∫ ω, (‖(u₁ - w) ω‖ + ‖(w - u₂) ω‖ - ‖(u₁ - u₂) ω‖) ∂μ = 0 := by
    rw [integral_sub hint1 (L1.integrable_coeFn (u₁ - u₂)).norm,
      integral_add (L1.integrable_coeFn (u₁ - w)).norm (L1.integrable_coeFn (w - u₂)).norm,
      ← L1.norm_eq_integral_norm, ← L1.norm_eq_integral_norm, ← L1.norm_eq_integral_norm, htri,
      sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero
  have hw_nonneg : ∀ᵐ ω ∂μ, 0 ≤ θ ω * w ω := by
    filter_upwards [hae, Lp.coeFn_sub u₁ w, Lp.coeFn_sub w u₂, Lp.coeFn_sub u₁ u₂,
      hu₁.2, hu₂.2] with ω hω h1 h2 h3 hu₁ω hu₂ω
    rw [Pi.sub_apply] at h1 h2 h3
    change ‖(u₁ - w) ω‖ + ‖(w - u₂) ω‖ - ‖(u₁ - u₂) ω‖ = 0 at hω
    rw [h1, h2, h3, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at hω
    have hmul : |θ ω * u₁ ω - θ ω * w ω| + |θ ω * w ω - θ ω * u₂ ω| =
        |θ ω * u₁ ω - θ ω * u₂ ω| := by
      have ha : |θ ω * u₁ ω - θ ω * w ω| = |u₁ ω - w ω| := by
        rw [← mul_sub, abs_mul, hθ.abs_eq_one ω, one_mul]
      have hb : |θ ω * w ω - θ ω * u₂ ω| = |w ω - u₂ ω| := by
        rw [← mul_sub, abs_mul, hθ.abs_eq_one ω, one_mul]
      have hc : |θ ω * u₁ ω - θ ω * u₂ ω| = |u₁ ω - u₂ ω| := by
        rw [← mul_sub, abs_mul, hθ.abs_eq_one ω, one_mul]
      rw [ha, hb, hc]
      linarith
    by_contra hlt
    push Not at hlt
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)] at hmul
    rcases le_total (θ ω * u₁ ω) (θ ω * u₂ ω) with hle | hle
    · rw [abs_of_nonpos (by linarith)] at hmul
      linarith
    · rw [abs_of_nonneg (by linarith)] at hmul
      linarith
  exact ⟨w, ⟨hw_norm, hw_nonneg⟩, hfw⟩

private lemma exists_sign_functional {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [IsFiniteMeasure μ] (hμ : μ univ ≠ 0)
    (Δ : sphere (0 : Lp ℝ 1 μ) 1 ≃ᵢ sphere (0 : Y) 1) {θ : Ω → ℝ} (hθ : IsSign θ) :
    ∃ ψ : StrongDual ℝ Y, ‖ψ‖ ≤ 1 ∧
      ∀ x : sphere (0 : Lp ℝ 1 μ) 1, ψ (Δ x).1 = ∫ ω, θ ω * x.1 ω ∂μ := by
  have hconv : Convex ℝ (sphereExtend Δ '' l1Face μ θ) := face_image_convex hμ Δ hθ
  have hdisj : Disjoint (ball (0 : Y) 1) (sphereExtend Δ '' l1Face μ θ) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨u, hu, rfl⟩
    rw [mem_ball_zero_iff, sphereExtend_eq Δ hu.1] at hy
    have hnorm : ‖(Δ ⟨u, mem_sphere_zero_iff_norm.mpr hu.1⟩).1‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (Δ _).2
    linarith
  obtain ⟨φ, c, hφ_lt, hφ_ge⟩ := geometric_hahn_banach_open (convex_ball (0 : Y) 1) isOpen_ball
    hconv hdisj
  have hc_pos : 0 < c := by
    have h0 := hφ_lt 0 (mem_ball_self zero_lt_one)
    simpa only [map_zero] using h0
  let ψ : StrongDual ℝ Y := c⁻¹ • φ
  have hψ_le_one : ∀ y : Y, ‖y‖ < 1 → ψ y < 1 := by
    intro y hy
    change c⁻¹ * φ y < 1
    rw [inv_mul_lt_iff₀ hc_pos, mul_one]
    exact hφ_lt y (mem_ball_zero_iff.mpr hy)
  have hψ_norm : ‖ψ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound ψ zero_le_one fun y => ?_
    rw [one_mul]
    by_cases hy : y = 0
    · simp [hy]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hscale : ∀ s ∈ ({(1 : ℝ), -1} : Set ℝ), ψ ((‖y‖ + ε)⁻¹ • (s • y)) < 1 := by
        intro s hs
        apply hψ_le_one
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hs1 : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
        rw [hs1, one_mul, inv_mul_lt_iff₀ (by positivity), mul_one]
        linarith
      have hpos : ψ y < ‖y‖ + ε := by
        have h1 := hscale 1 (by simp)
        rw [one_smul, map_smul, smul_eq_mul, inv_mul_lt_iff₀ (by positivity), mul_one] at h1
        exact h1
      have hneg : -ψ y < ‖y‖ + ε := by
        have h1 := hscale (-1) (by simp)
        rw [neg_one_smul, map_smul, map_neg, smul_eq_mul,
          inv_mul_lt_iff₀ (by positivity), mul_one] at h1
        exact h1
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
  have hψ_pos : ∀ u ∈ l1Face μ θ, ψ (sphereExtend Δ u) = 1 := by
    intro u hu
    have hge : 1 ≤ ψ (sphereExtend Δ u) := by
      change 1 ≤ c⁻¹ * φ (sphereExtend Δ u)
      rw [le_inv_mul_iff₀ hc_pos, mul_one]
      exact hφ_ge (sphereExtend Δ u) ⟨u, hu, rfl⟩
    have hle : ψ (sphereExtend Δ u) ≤ 1 := by
      have h1 : ‖ψ (sphereExtend Δ u)‖ ≤ ‖ψ‖ * ‖sphereExtend Δ u‖ := ψ.le_opNorm _
      have hfnorm : ‖sphereExtend Δ u‖ = 1 := by
        rw [sphereExtend_eq Δ hu.1]
        exact mem_sphere_zero_iff_norm.mp (Δ _).2
      rw [hfnorm, mul_one, Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans hψ_norm)
    linarith
  have hψ_neg : ∀ v ∈ l1Face μ (fun ω => -θ ω), ψ (sphereExtend Δ v) = -1 := by
    intro v hv
    have hneg_eq := face_image_neg_eq hμ Δ hθ
    have hv_in : -sphereExtend Δ v ∈ sphereExtend Δ '' l1Face μ θ := by
      have hv1 : sphereExtend Δ v ∈ -(sphereExtend Δ '' l1Face μ θ) := by
        rw [← hneg_eq]
        exact ⟨v, hv, rfl⟩
      exact Set.mem_neg.mp hv1
    rcases hv_in with ⟨u, hu, hueq⟩
    have h1 : ψ (sphereExtend Δ v) = -ψ (sphereExtend Δ u) := by
      rw [hueq, map_neg, neg_neg]
    rw [h1, hψ_pos u hu]
  refine ⟨ψ, hψ_norm, fun x => ?_⟩
  have hx_norm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hfx : sphereExtend Δ x.1 = (Δ x).1 := sphereExtend_eq Δ hx_norm
  rw [← hfx]
  let A : Set Ω := {ω | 0 ≤ θ ω * x.1 ω}
  have hA_meas : NullMeasurableSet A μ := by
    have hmeas : AEMeasurable (fun ω => θ ω * x.1 ω) μ :=
      (hθ.1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x.1)).aemeasurable
    exact hmeas.nullMeasurableSet_preimage measurableSet_Ici
  set p : ℝ := ∫ ω in A, ‖x.1 ω‖ ∂μ
  set q : ℝ := ∫ ω in Aᶜ, ‖x.1 ω‖ ∂μ
  have hp_nonneg : 0 ≤ p := integral_nonneg fun _ => norm_nonneg _
  have hq_nonneg : 0 ≤ q := integral_nonneg fun _ => norm_nonneg _
  have hpq : p + q = 1 := by
    rw [integral_add_compl₀ hA_meas (L1.integrable_coeFn x.1).norm,
      ← L1.norm_eq_integral_norm, hx_norm]
  have hint_eq : ∫ ω, θ ω * x.1 ω ∂μ = p - q := by
    rw [← integral_add_compl₀ hA_meas (hθ.integrable_mul x.1)]
    have hA_eq : ∫ ω in A, θ ω * x.1 ω ∂μ = p := by
      refine setIntegral_congr_ae₀ hA_meas ?_
      filter_upwards with ω hω
      rw [Real.norm_eq_abs]
      have h1 : |θ ω * x.1 ω| = |x.1 ω| := by rw [abs_mul, hθ.abs_eq_one ω, one_mul]
      rw [← h1, abs_of_nonneg hω]
    have hAc_eq : ∫ ω in Aᶜ, θ ω * x.1 ω ∂μ = -q := by
      rw [← integral_neg]
      refine setIntegral_congr_ae₀ hA_meas.compl ?_
      filter_upwards with ω hω
      rw [mem_compl_iff, mem_ofPred_eq, not_le] at hω
      rw [Real.norm_eq_abs]
      have h1 : |θ ω * x.1 ω| = |x.1 ω| := by rw [abs_mul, hθ.abs_eq_one ω, one_mul]
      rw [← h1, abs_of_neg hω, neg_neg]
    rw [hA_eq, hAc_eq]
    ring
  rw [hint_eq]
  by_cases hp0 : p = 0
  · have hq1 : q = 1 := by linarith
    have hA_zero : ∀ᵐ ω ∂μ, ω ∈ A → x.1 ω = 0 := by
      have hintA : Integrable (A.indicator fun ω => ‖x.1 ω‖) μ :=
        (L1.integrable_coeFn x.1).norm.indicator₀ hA_meas
      have hnonnegA : 0 ≤ᵐ[μ] A.indicator (fun ω => ‖x.1 ω‖) := by
        filter_upwards with ω
        change (0 : ℝ) ≤ A.indicator (fun ω => ‖x.1 ω‖) ω
        by_cases hω : ω ∈ A <;> simp [hω]
      have hz : ∫ ω, A.indicator (fun ω => ‖x.1 ω‖) ω ∂μ = 0 := by
        rw [integral_indicator₀ hA_meas]
        exact hp0
      have hae := (integral_eq_zero_iff_of_nonneg_ae hnonnegA hintA).mp hz
      filter_upwards [hae] with ω hω hωA
      change A.indicator (fun ω => ‖x.1 ω‖) ω = 0 at hω
      rw [indicator_of_mem hωA, norm_eq_zero] at hω
      exact hω
    have hx_face : x.1 ∈ l1Face μ (fun ω => -θ ω) := by
      refine ⟨hx_norm, ?_⟩
      filter_upwards [hA_zero] with ω hω
      by_cases hωA : ω ∈ A
      · simp [hω hωA]
      · simp only [A, mem_ofPred_eq, not_le] at hωA
        linarith
    rw [hψ_neg x.1 hx_face, hp0, hq1]
    norm_num
  · by_cases hq0 : q = 0
    · have hp1 : p = 1 := by linarith
      have hAc_zero : ∀ᵐ ω ∂μ, ω ∈ Aᶜ → x.1 ω = 0 := by
        have hintAc : Integrable (Aᶜ.indicator fun ω => ‖x.1 ω‖) μ :=
          (L1.integrable_coeFn x.1).norm.indicator₀ hA_meas.compl
        have hnonnegAc : 0 ≤ᵐ[μ] Aᶜ.indicator (fun ω => ‖x.1 ω‖) := by
          filter_upwards with ω
          change (0 : ℝ) ≤ Aᶜ.indicator (fun ω => ‖x.1 ω‖) ω
          by_cases hω : ω ∈ Aᶜ <;> simp [hω]
        have hz : ∫ ω, Aᶜ.indicator (fun ω => ‖x.1 ω‖) ω ∂μ = 0 := by
          rw [integral_indicator₀ hA_meas.compl]
          exact hq0
        have hae := (integral_eq_zero_iff_of_nonneg_ae hnonnegAc hintAc).mp hz
        filter_upwards [hae] with ω hω hωAc
        change Aᶜ.indicator (fun ω => ‖x.1 ω‖) ω = 0 at hω
        rw [indicator_of_mem hωAc, norm_eq_zero] at hω
        exact hω
      have hx_face : x.1 ∈ l1Face μ θ := by
        refine ⟨hx_norm, ?_⟩
        filter_upwards [hAc_zero] with ω hω
        by_cases hωA : ω ∈ A
        · exact hωA
        · simp [hω hωA]
      rw [hψ_pos x.1 hx_face, hp1, hq0]
      norm_num
    · have hp_pos : 0 < p := lt_of_le_of_ne hp_nonneg (Ne.symm hp0)
      have hq_pos : 0 < q := lt_of_le_of_ne hq_nonneg (Ne.symm hq0)
      have hmemA : MemLp (A.indicator x.1) 1 μ :=
        memLp_one_iff_integrable.mpr ((L1.integrable_coeFn x.1).indicator₀ hA_meas)
      have hmemAc : MemLp (Aᶜ.indicator x.1) 1 μ :=
        memLp_one_iff_integrable.mpr ((L1.integrable_coeFn x.1).indicator₀ hA_meas.compl)
      set u : Lp ℝ 1 μ := p⁻¹ • hmemA.toLp (A.indicator x.1)
      set v : Lp ℝ 1 μ := q⁻¹ • hmemAc.toLp (Aᶜ.indicator x.1)
      have hu_ae : u =ᵐ[μ] fun ω => p⁻¹ * A.indicator x.1 ω := by
        filter_upwards [Lp.coeFn_smul p⁻¹ (hmemA.toLp (A.indicator x.1)),
          hmemA.coeFn_toLp] with ω h1 h2
        rw [Pi.smul_apply, smul_eq_mul] at h1
        rw [h1, h2]
      have hv_ae : v =ᵐ[μ] fun ω => q⁻¹ * Aᶜ.indicator x.1 ω := by
        filter_upwards [Lp.coeFn_smul q⁻¹ (hmemAc.toLp (Aᶜ.indicator x.1)),
          hmemAc.coeFn_toLp] with ω h1 h2
        rw [Pi.smul_apply, smul_eq_mul] at h1
        rw [h1, h2]
      have hu_mem : u ∈ l1Face μ θ := by
        refine ⟨?_, ?_⟩
        · rw [L1.norm_eq_integral_norm]
          have h1 : ∫ ω, ‖u ω‖ ∂μ = p⁻¹ * ∫ ω, A.indicator (fun ω => ‖x.1 ω‖) ω ∂μ := by
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [hu_ae] with ω hω
            rw [hω, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le)]
            by_cases hωA : ω ∈ A <;> simp [hωA]
          rw [h1, integral_indicator₀ hA_meas, inv_mul_cancel₀ hp_pos.ne']
        · filter_upwards [hu_ae] with ω hω
          rw [hω, ← mul_assoc, mul_comm (θ ω), mul_assoc]
          by_cases hωA : ω ∈ A
          · rw [indicator_of_mem hωA]
            exact mul_nonneg (inv_nonneg.mpr hp_pos.le) hωA
          · simp [indicator_of_notMem hωA]
      have hv_mem : v ∈ l1Face μ (fun ω => -θ ω) := by
        refine ⟨?_, ?_⟩
        · rw [L1.norm_eq_integral_norm]
          have h1 : ∫ ω, ‖v ω‖ ∂μ = q⁻¹ * ∫ ω, Aᶜ.indicator (fun ω => ‖x.1 ω‖) ω ∂μ := by
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [hv_ae] with ω hω
            rw [hω, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
            by_cases hωA : ω ∈ Aᶜ <;> simp [hωA]
          rw [h1, integral_indicator₀ hA_meas.compl, inv_mul_cancel₀ hq_pos.ne']
        · filter_upwards [hv_ae] with ω hω
          rw [hω, ← mul_assoc, mul_comm (-θ ω), mul_assoc]
          by_cases hωA : ω ∈ Aᶜ
          · rw [indicator_of_mem hωA]
            simp only [A, mem_compl_iff, mem_ofPred_eq, not_le] at hωA
            exact mul_nonneg (inv_nonneg.mpr hq_pos.le) (by linarith)
          · simp [indicator_of_notMem hωA]
      have hdist_u : ‖u - x.1‖ = 2 * q := by
        rw [L1.norm_eq_integral_norm,
          ← integral_add_compl₀ hA_meas (L1.integrable_coeFn (u - x.1)).norm]
        have h1 : ∫ ω in A, ‖(u - x.1) ω‖ ∂μ = (p⁻¹ - 1) * p := by
          rw [← integral_const_mul]
          refine setIntegral_congr_ae₀ hA_meas ?_
          filter_upwards [Lp.coeFn_sub u x.1, hu_ae] with ω hsub huω hωA
          rw [Pi.sub_apply] at hsub
          rw [hsub, huω, indicator_of_mem hωA, show p⁻¹ * x.1 ω - x.1 ω = (p⁻¹ - 1) * x.1 ω by ring,
            norm_mul, Real.norm_of_nonneg (by
              have hp_le1 : p ≤ 1 := by linarith
              have : 1 ≤ p⁻¹ := (one_le_inv₀ hp_pos).mpr hp_le1
              linarith)]
        have h2 : ∫ ω in Aᶜ, ‖(u - x.1) ω‖ ∂μ = q := by
          refine setIntegral_congr_ae₀ hA_meas.compl ?_
          filter_upwards [Lp.coeFn_sub u x.1, hu_ae] with ω hsub huω hωAc
          rw [Pi.sub_apply] at hsub
          have hnotA : ω ∉ A := hωAc
          rw [hsub, huω, indicator_of_notMem hnotA, mul_zero, zero_sub, _root_.norm_neg]
        rw [h1, h2]
        have hcalc : (p⁻¹ - 1) * p = 1 - p := by field_simp [hp_pos.ne']
        linarith
      have hdist_v : ‖x.1 - v‖ = 2 * p := by
        rw [L1.norm_eq_integral_norm,
          ← integral_add_compl₀ hA_meas (L1.integrable_coeFn (x.1 - v)).norm]
        have h1 : ∫ ω in A, ‖(x.1 - v) ω‖ ∂μ = p := by
          refine setIntegral_congr_ae₀ hA_meas ?_
          filter_upwards [Lp.coeFn_sub x.1 v, hv_ae] with ω hsub hvω hωA
          rw [Pi.sub_apply] at hsub
          have hnotAc : ω ∉ Aᶜ := not_not.mpr hωA
          rw [hsub, hvω, indicator_of_notMem hnotAc, mul_zero, sub_zero]
        have h2 : ∫ ω in Aᶜ, ‖(x.1 - v) ω‖ ∂μ = (q⁻¹ - 1) * q := by
          rw [← integral_const_mul]
          refine setIntegral_congr_ae₀ hA_meas.compl ?_
          filter_upwards [Lp.coeFn_sub x.1 v, hv_ae] with ω hsub hvω hωAc
          rw [Pi.sub_apply] at hsub
          rw [hsub, hvω, indicator_of_mem hωAc,
            show x.1 ω - q⁻¹ * x.1 ω = -(q⁻¹ - 1) * x.1 ω by ring,
            norm_mul, _root_.norm_neg, Real.norm_of_nonneg (by
              have hq_le1 : q ≤ 1 := by linarith
              have : 1 ≤ q⁻¹ := (one_le_inv₀ hq_pos).mpr hq_le1
              linarith)]
        rw [h1, h2]
        have hcalc : (q⁻¹ - 1) * q = 1 - q := by field_simp [hq_pos.ne']
        linarith
      have hbound_u : 1 - ψ (sphereExtend Δ x.1) ≤ 2 * q := by
        have h1 : ψ (sphereExtend Δ u - sphereExtend Δ x.1) ≤
            ‖sphereExtend Δ u - sphereExtend Δ x.1‖ := by
          have := (le_abs_self _).trans (ψ.le_opNorm (sphereExtend Δ u - sphereExtend Δ x.1))
          exact this.trans (mul_le_of_le_one_left (norm_nonneg _) hψ_norm)
        have h2 : ‖sphereExtend Δ u - sphereExtend Δ x.1‖ = ‖u - x.1‖ := by
          rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, sphereExtend_eq Δ hu_mem.1, hfx]
          exact Δ.dist_eq ⟨u, mem_sphere_zero_iff_norm.mpr hu_mem.1⟩ x
        rw [map_sub, hψ_pos u hu_mem, h2, hdist_u] at h1
        exact h1
      have hbound_v : ψ (sphereExtend Δ x.1) - (-1) ≤ 2 * p := by
        have h1 : ψ (sphereExtend Δ x.1 - sphereExtend Δ v) ≤
            ‖sphereExtend Δ x.1 - sphereExtend Δ v‖ := by
          have := (le_abs_self _).trans (ψ.le_opNorm (sphereExtend Δ x.1 - sphereExtend Δ v))
          exact this.trans (mul_le_of_le_one_left (norm_nonneg _) hψ_norm)
        have h2 : ‖sphereExtend Δ x.1 - sphereExtend Δ v‖ = ‖x.1 - v‖ := by
          rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, sphereExtend_eq Δ hv_mem.1, hfx]
          exact Δ.dist_eq x ⟨v, mem_sphere_zero_iff_norm.mpr hv_mem.1⟩
        rw [map_sub, hψ_neg v hv_mem, h2, hdist_v] at h1
        exact h1
      linarith

end HelperLemmas

section MainTheorem

/-- **Tan's Theorem (2011)**: every real $L^1(\mu)$ space over a finite measure space `(Ω, μ)` has
the Mazur--Ulam property: every surjective isometry between the unit sphere of
`MeasureTheory.Lp ℝ 1 μ` and that of an arbitrary real normed space `Y` extends to a surjective
real-linear isometry `MeasureTheory.Lp ℝ 1 μ ≃ₗᵢ[ℝ] Y`. -/
theorem hasMazurUlamProperty_one_real.{u, v} {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    NormedSpace.HasMazurUlamProperty.{u, v} (Lp ℝ 1 μ) := by
  rw [NormedSpace.hasMazurUlamProperty_iff]
  intro Y _ _ Δ
  by_cases hμ : μ univ = 0
  · have : Subsingleton (Lp ℝ 1 μ) := by
      refine ⟨fun a b => ?_⟩
      apply Lp.ext
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (subset_univ _) hμ
    have hYsub : Subsingleton Y := by
      refine ⟨fun y₁ y₂ => ?_⟩
      by_contra hne
      have hnz : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
      have hn : ‖y₁ - y₂‖ ≠ 0 := norm_ne_zero_iff.mpr hnz
      let y0 : sphere (0 : Y) 1 := ⟨‖y₁ - y₂‖⁻¹ • (y₁ - y₂), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hn⟩
      have hx0 := (Δ.symm y0).2
      rw [mem_sphere_zero_iff_norm, Subsingleton.elim (Δ.symm y0).1 0, norm_zero] at hx0
      norm_num at hx0
    let f : Lp ℝ 1 μ →ₗᵢ[ℝ] Y :=
      { toFun := fun _ => 0
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp
        norm_map' := fun x => by
          rw [Subsingleton.elim x 0]
          simp }
    refine ⟨LinearIsometryEquiv.ofSurjective f fun y => ⟨0, Subsingleton.elim 0 y⟩, fun x => ?_⟩
    exact Subsingleton.elim _ _
  · classical
    let Tfun : Lp ℝ 1 μ → Y := fun x =>
      if hx : x = 0 then 0 else
        ‖x‖ • (Δ ⟨‖x‖⁻¹ • x, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩).1
    have hT_sphere : ∀ x : sphere (0 : Lp ℝ 1 μ) 1, Tfun x.1 = (Δ x).1 := by
      intro x
      have hxnorm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      have hxne : x.1 ≠ 0 := fun h0 => by simp [h0] at hxnorm
      simp only [Tfun, hxne, ↓reduceDIte, hxnorm, inv_one, one_smul]
    have hT_norm : ∀ x : Lp ℝ 1 μ, ‖Tfun x‖ = ‖x‖ := by
      intro x
      by_cases hx : x = 0
      · simp [Tfun, hx]
      · simp only [Tfun, hx, ↓reduceDIte, norm_smul, norm_norm]
        rw [mem_sphere_zero_iff_norm.mp (Δ _).2, mul_one]
    have hψ_eval : ∀ {θ : Ω → ℝ}, IsSign θ →
        ∃ ψ : StrongDual ℝ Y, ∀ x : Lp ℝ 1 μ, ψ (Tfun x) = ∫ ω, θ ω * x ω ∂μ := by
      intro θ hθ
      obtain ⟨ψ, _, hψ⟩ := exists_sign_functional hμ Δ hθ
      refine ⟨ψ, fun x => ?_⟩
      by_cases hx : x = 0
      · simp only [Tfun, hx, ↓reduceDIte, map_zero]
        symm
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 1 μ] with ω hω
        rw [hω, Pi.zero_apply, mul_zero]
      · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        set u : sphere (0 : Lp ℝ 1 μ) 1 := ⟨‖x‖⁻¹ • x, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ hnorm⟩
        simp only [Tfun, hx, ↓reduceDIte, map_smul, smul_eq_mul]
        rw [hψ u, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul ‖x‖⁻¹ x] with ω hω
        rw [Pi.smul_apply, smul_eq_mul] at hω
        change ‖x‖ * (θ ω * (‖x‖⁻¹ • x) ω) = θ ω * x ω
        rw [hω]
        field_simp [hnorm]
    have hsep : ∀ y : Y,
        (∀ ψ : StrongDual ℝ Y, (∃ θ : Ω → ℝ, IsSign θ ∧
          ∀ x : Lp ℝ 1 μ, ψ (Tfun x) = ∫ ω, θ ω * x ω ∂μ) → ψ y = 0) → y = 0 := by
      intro y hy
      by_contra hne
      have hnorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      let u : sphere (0 : Y) 1 := ⟨‖y‖⁻¹ • y, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hnorm⟩
      set x : sphere (0 : Lp ℝ 1 μ) 1 := Δ.symm u
      let g : Ω → ℝ := (Lp.aestronglyMeasurable x.1).mk x.1
      have hg_meas : Measurable g := (Lp.aestronglyMeasurable x.1).stronglyMeasurable_mk.measurable
      have hg_ae : x.1 =ᵐ[μ] g := (Lp.aestronglyMeasurable x.1).ae_eq_mk
      let θ : Ω → ℝ := fun ω => if 0 ≤ g ω then 1 else -1
      have hθ : IsSign θ := by
        refine ⟨Measurable.ite (measurableSet_Ici.preimage hg_meas) measurable_const
          measurable_const, fun ω => ?_⟩
        by_cases h : 0 ≤ g ω <;> simp [θ, h]
      obtain ⟨ψ, hψ⟩ := hψ_eval hθ
      have hψy0 : ψ y = 0 := hy ψ ⟨θ, hθ, hψ⟩
      have hTx : Tfun x.1 = u.1 := by
        rw [hT_sphere x]
        simp [x]
      have hψu : ψ u.1 = 1 := by
        rw [← hTx, hψ x.1]
        have h1 : ∫ ω, θ ω * x.1 ω ∂μ = ∫ ω, ‖x.1 ω‖ ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hg_ae] with ω hω
          rw [hω, Real.norm_eq_abs]
          by_cases h : 0 ≤ g ω
          · simp [θ, h, abs_of_nonneg h]
          · push Not at h
            simp [θ, not_le.mpr h, abs_of_neg h]
        rw [h1, ← L1.norm_eq_integral_norm, mem_sphere_zero_iff_norm.mp x.2]
      have hψu0 : ψ u.1 = 0 := by
        change ψ (‖y‖⁻¹ • y) = 0
        rw [map_smul, hψy0, smul_zero]
      linarith
    have hT_add : ∀ x₁ x₂ : Lp ℝ 1 μ, Tfun (x₁ + x₂) = Tfun x₁ + Tfun x₂ := by
      intro x₁ x₂
      apply eq_of_sub_eq_zero
      apply hsep
      rintro ψ ⟨θ, hθ, hψ⟩
      rw [map_sub, map_add, hψ (x₁ + x₂), hψ x₁, hψ x₂,
        ← integral_add (hθ.integrable_mul x₁) (hθ.integrable_mul x₂)]
      have hcongr : ∫ ω, θ ω * (x₁ + x₂) ω ∂μ = ∫ ω, (θ ω * x₁ ω + θ ω * x₂ ω) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add x₁ x₂] with ω hω
        rw [Pi.add_apply] at hω
        rw [hω, mul_add]
      rw [hcongr, sub_self]
    have hT_smul : ∀ (a : ℝ) (x : Lp ℝ 1 μ), Tfun (a • x) = a • Tfun x := by
      intro a x
      apply eq_of_sub_eq_zero
      apply hsep
      rintro ψ ⟨θ, hθ, hψ⟩
      rw [map_sub, map_smul, hψ (a • x), hψ x, smul_eq_mul, ← integral_const_mul]
      have hcongr : ∫ ω, θ ω * (a • x) ω ∂μ = ∫ ω, a * (θ ω * x ω) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul a x] with ω hω
        rw [Pi.smul_apply, smul_eq_mul] at hω
        rw [hω]
        ring
      rw [hcongr, sub_self]
    have hT_surj : Function.Surjective Tfun := by
      intro y
      by_cases hy : y = 0
      · exact ⟨0, by simp [Tfun, hy]⟩
      · have hnorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
        let u : sphere (0 : Y) 1 := ⟨‖y‖⁻¹ • y, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ hnorm⟩
        refine ⟨‖y‖ • (Δ.symm u).1, ?_⟩
        rw [hT_smul, hT_sphere (Δ.symm u), IsometryEquiv.apply_symm_apply]
        change ‖y‖ • (‖y‖⁻¹ • y) = y
        exact smul_inv_smul₀ hnorm y
    let f : Lp ℝ 1 μ →ₗᵢ[ℝ] Y :=
      { toFun := Tfun
        map_add' := hT_add
        map_smul' := hT_smul
        norm_map' := hT_norm }
    exact ⟨LinearIsometryEquiv.ofSurjective f hT_surj, hT_sphere⟩

/-- Uniqueness form of Tan's theorem: every surjective isometry from the unit sphere of
`MeasureTheory.Lp ℝ 1 μ` (`[IsFiniteMeasure μ]`) onto the unit sphere of a real normed space `Y`
extends uniquely to a surjective real-linear isometry `MeasureTheory.Lp ℝ 1 μ ≃ₗᵢ[ℝ] Y`. -/
theorem existsUnique_linearIsometryEquiv_of_sphere_one_real.{u, v} {Ω : Type u}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Δ : sphere (0 : Lp ℝ 1 μ) 1 ≃ᵢ sphere (0 : Y) 1) :
    ∃! T : Lp ℝ 1 μ ≃ₗᵢ[ℝ] Y, ∀ x : sphere (0 : Lp ℝ 1 μ) 1, T x.1 = (Δ x).1 :=
  (hasMazurUlamProperty_one_real μ).existsUnique_linearIsometryEquiv Δ

/-- Concrete nontrivial witness of Tan's theorem on `L¹([0, 1])` with restricted Lebesgue
measure. -/
theorem hasMazurUlamProperty_one_real_Icc_witness.{v} :
    Nontrivial (Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) ∧
      NormedSpace.HasMazurUlamProperty.{0, v} (Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))) := by
  have hmem : MemLp (fun _ : ℝ => (1 : ℝ)) 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
    memLp_const (1 : ℝ)
  refine ⟨⟨⟨hmem.toLp (fun _ => 1), 0, fun heq => ?_⟩⟩, hasMazurUlamProperty_one_real _⟩
  have hnorm : ‖hmem.toLp (fun _ => (1 : ℝ))‖ = 0 := by rw [heq, norm_zero]
  rw [L1.norm_eq_integral_norm] at hnorm
  have h1 : ∫ ω, ‖hmem.toLp (fun _ => (1 : ℝ)) ω‖ ∂(volume.restrict (Icc (0 : ℝ) 1)) =
      ∫ _ω, (1 : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)) := by
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with ω hω
    rw [hω, norm_one]
  rw [h1, integral_const, smul_eq_mul, mul_one, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Icc] at hnorm
  norm_num at hnorm

end MainTheorem

end MeasureTheory.Lp
