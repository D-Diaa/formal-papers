/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Analysis.Complex.InnerFunction.Radial

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Dynamics.Complex.FatouSullivan.StolzLift
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Boundary Rigidity for Quasiconformal Self-Maps of the Unit Disk

This module proves the boundary rigidity step in Sullivan's no-wandering-domains theorem:
if $u \colon \mathbb{D} \to \mathbb{C}$ is a bounded injective holomorphic map and
$\varphi \colon \mathbb{C} \to \mathbb{C}$ is a $C^1$ map on a neighborhood of
$\overline{\mathbb{D}}$ with strictly positive Jacobian determinant on $\overline{\mathbb{D}}$
that maps $\mathbb{D}$ into $\mathbb{D}$, restricts to a bijection of $\partial \mathbb{D}$,
and preserves every radial limit of $u$ (in the sense that
$u(r \zeta) \to q \implies u(\varphi(r \zeta)) \to q$ as $r \to 1^-$), then
$\varphi(\zeta) = \zeta$ for all $\zeta \in \partial \mathbb{D}$.

Building on `PaperLib.Dynamics.Complex.FatouSullivan.StolzLift` (Stolz-cone limits and the
bi-Lipschitz $C^1$ angular lift $\Phi \colon \mathbb{R} \to \mathbb{R}$), this module proves:
1. Non-constancy of `Complex.innerRadialMap u` on every nonempty open arc of $\partial \mathbb{D}$
   via the rotation-product trick and the Poisson integral representation;
2. Every radial limit of an injective holomorphic map on $\mathbb{D}$ lies outside $u(\mathbb{D})$;
3. The Jordan-curve separation contradiction via `TauCeti.IsJordanCurve`.

## Main declarations

* `PaperLib.Dynamics.eqOn_sphere_id_of_boundary_fixing`
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace PaperLib.Dynamics

section BoundaryRigidity

/-! ### Step 1: Non-constancy of `innerRadialMap u` on every nonempty open arc -/

/-- Helper: `unitCircleParam` is `2π`-periodic. -/
private lemma unitCircleParam_add_two_pi (θ : ℝ) :
    unitCircleParam (θ + 2 * π) = unitCircleParam θ := by
  simp only [unitCircleParam_def, Complex.ofReal_add, mul_add, Complex.exp_add]
  have h2pi : Complex.exp (I * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [show I * ((2 * π : ℝ) : ℂ) = 2 * (π : ℂ) * I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  rw [h2pi, mul_one]

/-- Helper: finite products of differentiable-on functions are differentiable-on. -/
private lemma differentiableOn_finset_prod' {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    {U : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a s ha ih =>
    have hfun : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z := by
      ext z; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Helper: finite products preserve `Tendsto`. -/
private lemma tendsto_finset_prod' {α ι : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℂ}
    {c : ι → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For a bounded injective holomorphic map `u` on `ball 0 1`,
`innerRadialMap u (unitCircleParam θ)` cannot be a.e. equal to a constant `c` on any nonempty
open interval `(a, b)`. -/
private lemma not_ae_innerRadialMap_const_on_Ioo {u : ℂ → ℂ}
    (hu : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) u)
    (hu_inj : Set.InjOn u (ball (0 : ℂ) 1))
    {a b : ℝ} (hab : a < b) (c : ℂ) :
    ¬ (∀ᵐ θ ∂(volume.restrict (Ioo a b)), innerRadialMap u (unitCircleParam θ) = c) := by
  intro hae_c
  -- Obtain a null set `N_rad ⊆ ℝ` outside which `u` has radial limit `innerRadialMap u`.
  have hrad_uc : ∀ᵐ ξ ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ u ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 (innerRadialMap u ξ)) :=
    ae_exists_radial_limit_of_isBoundedHolomorphicOn hu
  obtain ⟨S_rad, hS_sub, hS_meas, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hrad_uc)
  let N_rad : Set ℝ := unitCircleParam ⁻¹' S_rad
  have hN_rad_per : ∀ θ : ℝ, θ + 2 * π ∈ N_rad ↔ θ ∈ N_rad := fun θ ↦ by
    simp [N_rad, unitCircleParam_add_two_pi]
  have hN_rad_Ioc : volume (N_rad ∩ Ioc (0 : ℝ) (2 * π)) = 0 := by
    rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_unitCircleParam hS_meas,
      Measure.restrict_apply (measurable_unitCircleParam hS_meas)] at hS_null
    have hne : ENNReal.ofReal (2 * π)⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne'
    exact (mul_eq_zero.mp hS_null).resolve_left hne
  have hN_rad_zero : volume N_rad = 0 := volume_eq_zero_of_periodic_of_Ioc hN_rad_per hN_rad_Ioc
  -- Choose `n ≥ 1` with `2 * π / n < b - a`, and set `δ := 2 * π / n`, `ω := unitCircleParam δ`.
  let n : ℕ := Nat.floor (2 * π / (b - a)) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hδ_lt : 2 * π / (n : ℝ) < b - a := by
    have hba : 0 < b - a := sub_pos.mpr hab
    rw [div_lt_iff₀ hn_pos]
    have hlt : 2 * π / (b - a) < (n : ℝ) := by
      dsimp only [n]; push_cast; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hba] at hlt
    linarith
  let δ : ℝ := 2 * π / (n : ℝ)
  let ω : ℂ := unitCircleParam δ
  have hω_pow : ∀ k : ℕ, ω ^ k = unitCircleParam ((k : ℝ) * δ) := fun k ↦ by
    simp only [ω, unitCircleParam_def, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  -- Define `P w = ∏ k : Fin n, (u (ω ^ k * w) - c)`.
  let P : ℂ → ℂ := fun w ↦ ∏ k : Fin n, (u (ω ^ (k : ℕ) * w) - c)
  have hP_bdd : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) P := by
    rcases hu with ⟨hu_diff, M, hM0, hM⟩
    refine ⟨?_, (M + ‖c‖) ^ n, by positivity, ?_⟩
    · refine differentiableOn_finset_prod' Finset.univ fun k _ ↦ ?_
      have hmul_ball : ∀ w ∈ ball (0 : ℂ) 1, ω ^ (k : ℕ) * w ∈ ball (0 : ℂ) 1 := by
        intro w hw
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_mul, norm_pow, norm_unitCircleParam, one_pow, one_mul]
        exact hw
      exact (hu_diff.comp (differentiable_id.const_mul _).differentiableOn hmul_ball).sub
        (differentiableOn_const c)
    · intro w hw
      dsimp only [P]
      rw [norm_prod]
      have hfactor : ∀ k : Fin n, ‖u (ω ^ (k : ℕ) * w) - c‖ ≤ M + ‖c‖ := fun k ↦ by
        have hmem : ω ^ (k : ℕ) * w ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff] at hw ⊢
          rw [norm_mul, norm_pow, norm_unitCircleParam, one_pow, one_mul]
          exact hw
        exact (norm_sub_le _ _).trans (by linarith [hM _ hmem])
      have hprod_le : ∀ s : Finset (Fin n),
          ∏ k ∈ s, ‖u (ω ^ (k : ℕ) * w) - c‖ ≤ ∏ _k ∈ s, (M + ‖c‖) := fun s ↦
        Finset.induction_on s (by simp) fun a s ha ih ↦ by
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hfactor a) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (by positivity)
      calc ∏ k : Fin n, ‖u (ω ^ (k : ℕ) * w) - c‖
          ≤ ∏ _k : Fin n, (M + ‖c‖) := hprod_le Finset.univ
        _ = (M + ‖c‖) ^ n := by simp
  -- Show `innerRadialMap P (unitCircleParam θ) = 0` for a.e. `θ ∈ ℝ`.
  let B : Set ℝ := { θ : ℝ | innerRadialMap u (unitCircleParam θ) ≠ c }
  have hB_Ioo : volume (B ∩ Ioo a b) = 0 := by
    have h1 := ae_iff.mp hae_c
    rwa [Measure.restrict_apply' measurableSet_Ioo] at h1
  let N_bad : Set ℝ := (⋃ k : Fin n, (fun θ : ℝ ↦ θ + (k : ℝ) * δ) ⁻¹' N_rad) ∪
    (⋃ k : Fin n, ⋃ m : ℤ,
      (fun θ : ℝ ↦ θ + (k : ℝ) * δ + (m : ℝ) * (2 * π)) ⁻¹' (B ∩ Ioo a b))
  have hN_bad_zero : volume N_bad = 0 := by
    refine measure_union_null (measure_iUnion_null fun k ↦ ?_)
      (measure_iUnion_null fun k ↦ measure_iUnion_null fun m ↦ ?_)
    · rw [measure_preimage_add_right]; exact hN_rad_zero
    · have heq : (fun θ : ℝ ↦ θ + (k : ℝ) * δ + (m : ℝ) * (2 * π)) =
          fun θ : ℝ ↦ θ + ((k : ℝ) * δ + (m : ℝ) * (2 * π)) := by ext θ; ring
      rw [heq, measure_preimage_add_right]
      exact hB_Ioo
  have hP_rad_zero : ∀ θ : ℝ, θ ∉ N_bad → innerRadialMap P (unitCircleParam θ) = 0 := by
    intro θ hθ
    -- Step A: find `k : Fin n` and `m : ℤ` such that `θ + k * δ + m * 2π ∈ Ioo a b`.
    have hex_km : ∃ (k : Fin n) (m : ℤ), θ + (k : ℝ) * δ + (m : ℝ) * (2 * π) ∈ Ioo a b := by
      let m' : ℤ := ⌈(b - θ) / (2 * π)⌉ - 1
      have hm'1 : (b - θ) / (2 * π) ≤ (m' : ℝ) + 1 := by
        have := Int.le_ceil ((b - θ) / (2 * π))
        push_cast [m']; linarith
      have hm'2 : (m' : ℝ) < (b - θ) / (2 * π) := by
        have := Int.ceil_lt_add_one ((b - θ) / (2 * π))
        push_cast [m']; linarith
      rw [div_le_iff₀ Real.two_pi_pos] at hm'1
      rw [lt_div_iff₀ Real.two_pi_pos] at hm'2
      let y : ℝ := b - (θ + (m' : ℝ) * (2 * π))
      have hy_pos : 0 < y := by dsimp only [y]; linarith
      have hy_le : y ≤ 2 * π := by dsimp only [y]; linarith
      have hδ_pos : 0 < δ := by positivity
      let j_int : ℤ := ⌈y / δ⌉ - 1
      have hj_nn : 0 ≤ j_int := by
        have h1 : (0 : ℝ) < y / δ := div_pos hy_pos hδ_pos
        have h2 : (1 : ℤ) ≤ ⌈y / δ⌉ := Int.one_le_ceil_iff.mpr h1
        omega
      have hj_lt : j_int < (n : ℤ) := by
        have h1 : y / δ ≤ (n : ℝ) := by
          rw [div_le_iff₀ hδ_pos]
          have hnd : (n : ℝ) * δ = 2 * π := by dsimp only [δ]; field_simp [hn_pos.ne']
          linarith
        have h2 : ⌈y / δ⌉ ≤ (n : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h1)
        omega
      let k : Fin n := ⟨j_int.toNat, by omega⟩
      have hk_cast : (k : ℝ) = (j_int : ℝ) := by
        have hkz : ((k : ℕ) : ℤ) = j_int := Int.toNat_of_nonneg hj_nn
        exact_mod_cast hkz
      have hk_lt_y : (k : ℝ) * δ < y := by
        have h1 : (j_int : ℝ) < y / δ := by
          have := Int.ceil_lt_add_one (y / δ)
          push_cast [j_int]; linarith
        rw [lt_div_iff₀ hδ_pos] at h1
        rwa [hk_cast]
      have hy_le_k1 : y ≤ ((k : ℝ) + 1) * δ := by
        have h1 : y / δ ≤ (j_int : ℝ) + 1 := by
          have := Int.le_ceil (y / δ)
          push_cast [j_int]; linarith
        rw [div_le_iff₀ hδ_pos] at h1
        rwa [hk_cast]
      refine ⟨k, m', ?_, ?_⟩
      · dsimp only [y] at hy_le_k1; linarith
      · dsimp only [y] at hk_lt_y; linarith
    obtain ⟨k₀, m₀, hkm₀⟩ := hex_km
    -- Since `θ ∉ N_bad`, `innerRadialMap u (unitCircleParam (θ + k₀ * δ)) = c`.
    have hk₀_eq : innerRadialMap u (ω ^ (k₀ : ℕ) * unitCircleParam θ) = c := by
      have hnotB : θ + (k₀ : ℝ) * δ + (m₀ : ℝ) * (2 * π) ∉ B ∩ Ioo a b := fun hmem ↦
        hθ (Or.inr (mem_iUnion.mpr ⟨k₀, mem_iUnion.mpr ⟨m₀, hmem⟩⟩))
      have hnotB' : θ + (k₀ : ℝ) * δ + (m₀ : ℝ) * (2 * π) ∉ B := fun h ↦ hnotB ⟨h, hkm₀⟩
      have hper_m : unitCircleParam (θ + (k₀ : ℝ) * δ + (m₀ : ℝ) * (2 * π)) =
          unitCircleParam (θ + (k₀ : ℝ) * δ) := by
        simp only [unitCircleParam_def, Complex.ofReal_add, mul_add, Complex.exp_add]
        have h1 : Complex.exp (I * (((m₀ : ℝ) * (2 * π) : ℝ) : ℂ)) = 1 := by
          rw [Complex.exp_eq_one_iff]
          refine ⟨m₀, ?_⟩
          push_cast; ring
        rw [h1, mul_one]
      have hprod : ω ^ (k₀ : ℕ) * unitCircleParam θ = unitCircleParam (θ + (k₀ : ℝ) * δ) := by
        rw [hω_pow, unitCircleParam_def, unitCircleParam_def, unitCircleParam_def,
          ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hprod, ← hper_m]
      exact not_not.mp hnotB'
    -- Moreover, for every `k : Fin n`, `u` has radial limit at `ω ^ k * unitCircleParam θ`.
    have hrad_k : ∀ k : Fin n,
        Tendsto (fun r : ℝ ↦ u ((r : ℂ) * (ω ^ (k : ℕ) * unitCircleParam θ)))
          (𝓝[<] (1 : ℝ)) (𝓝 (innerRadialMap u (ω ^ (k : ℕ) * unitCircleParam θ))) := by
      intro k
      have hnotN : θ + (k : ℝ) * δ ∉ N_rad := fun hmem ↦
        hθ (Or.inl (mem_iUnion.mpr ⟨k, hmem⟩))
      have hprod : ω ^ (k : ℕ) * unitCircleParam θ = unitCircleParam (θ + (k : ℝ) * δ) := by
        rw [hω_pow, unitCircleParam_def, unitCircleParam_def, unitCircleParam_def,
          ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hprod]
      by_contra hnot
      exact hnotN (hS_sub hnot)
    have hP_lim : Tendsto (fun r : ℝ ↦ P ((r : ℂ) * unitCircleParam θ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hprod_lim : Tendsto (fun r : ℝ ↦ ∏ k : Fin n,
          (u ((r : ℂ) * (ω ^ (k : ℕ) * unitCircleParam θ)) - c)) (𝓝[<] (1 : ℝ))
          (𝓝 (∏ k : Fin n, (innerRadialMap u (ω ^ (k : ℕ) * unitCircleParam θ) - c))) :=
        tendsto_finset_prod' Finset.univ fun k _ ↦ (hrad_k k).sub tendsto_const_nhds
      have hval0 : ∏ k : Fin n, (innerRadialMap u (ω ^ (k : ℕ) * unitCircleParam θ) - c) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hk₀_eq, sub_self])
      rw [hval0] at hprod_lim
      convert hprod_lim using 1
      ext r
      dsimp only [P]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      congr 2; ring
    exact innerRadialMap_eq_of_tendsto (unitCircleParam_mem_unitCircleSet θ) hP_lim
  -- By the Poisson integral formula, `P w = 0` for every `w ∈ ball 0 1`.
  have hP_zero : ∀ w ∈ ball (0 : ℂ) 1, P w = 0 := by
    intro w hw
    rw [eq_integral_poissonKernel_innerRadialMap_of_isBoundedHolomorphicOn hP_bdd hw,
      integral_unitCircleMeasure_eq, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hae0 : (fun θ : ℝ ↦ poissonKernel 0 w (unitCircleParam θ) •
        innerRadialMap P (unitCircleParam θ)) =ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * π))]
        fun _ ↦ (0 : ℂ) := by
      have hnull : volume.restrict (Ioc (0 : ℝ) (2 * π)) N_bad = 0 :=
        le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans (le_of_eq hN_bad_zero))
      filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ
      simp [hP_rad_zero θ hθ]
    rw [integral_congr_ae hae0, integral_zero, smul_zero]
  -- Pigeonhole on `ball 0 1` vs `Fin n` contradicts injectivity of `u`.
  have hex_k : ∀ m : ℕ, ∃ k : Fin n, u (ω ^ (k : ℕ) * (((m : ℝ) + 2)⁻¹ : ℂ)) = c := by
    intro m
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hmem : ((((m : ℝ) + 2)⁻¹ : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    have h0 := hP_zero _ hmem
    dsimp only [P] at h0
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp h0
    exact ⟨k, by simpa using sub_eq_zero.mp hk⟩
  let f_idx : ℕ → Fin n := fun m ↦ (hex_k m).choose
  obtain ⟨m₁, m₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f_idx
  let k : Fin n := f_idx m₁
  have h1 : u (ω ^ (k : ℕ) * (((m₁ : ℝ) + 2)⁻¹ : ℂ)) = c := (hex_k m₁).choose_spec
  have h2 : u (ω ^ (k : ℕ) * (((m₂ : ℝ) + 2)⁻¹ : ℂ)) = c := by
    have := (hex_k m₂).choose_spec
    dsimp only [f_idx] at hfeq
    rwa [← hfeq] at this
  have hmem1 : ω ^ (k : ℕ) * (((m₁ : ℝ) + 2)⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_unitCircleParam, one_pow, one_mul]
    have hm_pos : (0 : ℝ) < (m₁ : ℝ) + 2 := by positivity
    rw [show ((((m₁ : ℝ) + 2)⁻¹ : ℂ)) = (((((m₁ : ℝ) + 2)⁻¹ : ℝ)) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hmem2 : ω ^ (k : ℕ) * (((m₂ : ℝ) + 2)⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_unitCircleParam, one_pow, one_mul]
    have hm_pos : (0 : ℝ) < (m₂ : ℝ) + 2 := by positivity
    rw [show ((((m₂ : ℝ) + 2)⁻¹ : ℂ)) = (((((m₂ : ℝ) + 2)⁻¹ : ℝ)) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have heq_arg := hu_inj hmem1 hmem2 (h1.trans h2.symm)
  have hω_ne : ω ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (unitCircleParam_ne_zero _)
  have hinv_eq : (((m₁ : ℝ) + 2)⁻¹ : ℂ) = (((m₂ : ℝ) + 2)⁻¹ : ℂ) :=
    mul_left_cancel₀ hω_ne heq_arg
  have hreal_eq : ((m₁ : ℝ) + 2)⁻¹ = ((m₂ : ℝ) + 2)⁻¹ := by
    have : (((((m₁ : ℝ) + 2)⁻¹ : ℝ)) : ℂ) = (((((m₂ : ℝ) + 2)⁻¹ : ℝ)) : ℂ) := by
      simpa using hinv_eq
    exact Complex.ofReal_injective this
  have hadd_eq : (m₁ : ℝ) + 2 = (m₂ : ℝ) + 2 := inv_injective hreal_eq
  have hm_eq : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
  exact hne (Nat.cast_injective hm_eq)

/-! ### Step 2: Radial limits lie outside `u '' ball 0 1`, Jordan curve & main theorem -/

/-- A radial limit of an injective holomorphic map on `ball 0 1` cannot lie in `u '' ball 0 1`. -/
private lemma radial_limit_notMem_image {u : ℂ → ℂ}
    (hu_diff : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hu_inj : Set.InjOn u (ball (0 : ℂ) 1))
    {ζ q : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1)
    (hrad : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 q)) :
    q ∉ u '' ball (0 : ℂ) 1 := by
  rintro ⟨w, hw, rfl⟩
  have hζ_norm : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
  rw [mem_ball_zero_iff] at hw
  let ε : ℝ := (1 - ‖w‖) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hsub : ball w ε ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball] at hz
    rw [mem_ball_zero_iff]
    calc ‖z‖ ≤ ‖w‖ + ‖z - w‖ := norm_le_insert' z w
      _ < ‖w‖ + ε := by rw [dist_eq_norm] at hz; linarith
      _ < 1 := by dsimp only [ε]; linarith
  have hopen : IsOpen (u '' ball w ε) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      (hu_diff.mono hsub) (hu_inj.mono hsub)
  have hmem_nhds : u '' ball w ε ∈ 𝓝 (u w) := hopen.mem_nhds ⟨w, mem_ball_self hε_pos, rfl⟩
  have hev := hrad.eventually hmem_nhds
  have hgt_mem : Ioo (‖w‖ + ε) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by dsimp only [ε]; linarith)
  obtain ⟨r, hr_im, hr_Ioo⟩ := (hev.and hgt_mem).exists
  rcases hr_im with ⟨z, hz_ball, hzu⟩
  have hr_mem : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hr_Ioo.1, norm_nonneg w]), hζ_norm, mul_one]
    exact hr_Ioo.2
  have hz_eq : z = (r : ℂ) * ζ := hu_inj (hsub hz_ball) hr_mem hzu
  have hnorm_z : ‖z‖ < ‖w‖ + ε := by
    rw [mem_ball, dist_eq_norm] at hz_ball
    calc ‖z‖ ≤ ‖w‖ + ‖z - w‖ := norm_le_insert' z w
      _ < ‖w‖ + ε := by linarith
  have hnorm_r : ‖(r : ℂ) * ζ‖ = r := by
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hr_Ioo.1, norm_nonneg w]), hζ_norm, mul_one]
  rw [hz_eq, hnorm_r] at hnorm_z
  linarith [hr_Ioo.1]

/-- For `r ∈ (0, 1)`, there exist points `z_pos, z_neg : Circle` with `(1 - z.re) / 2 = r` and
`0 ≤ z_pos.im`, `z_neg.im < 0`. -/
private lemma exists_circle_of_r {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∃ z : Circle, (1 - (z : ℂ).re) / 2 = r ∧ 0 ≤ (z : ℂ).im) ∧
    (∃ z : Circle, (1 - (z : ℂ).re) / 2 = r ∧ (z : ℂ).im < 0) := by
  let re0 : ℝ := 1 - 2 * r
  have hre0_sq : re0 ^ 2 < 1 := by dsimp only [re0]; nlinarith
  let im0 : ℝ := Real.sqrt (1 - re0 ^ 2)
  have him0_pos : 0 < im0 := Real.sqrt_pos.mpr (by linarith)
  have hnorm_pos : ‖(⟨re0, im0⟩ : ℂ)‖ = 1 := by
    have hsq : ‖(⟨re0, im0⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change re0 * re0 + im0 * im0 = 1
      rw [← sq, ← sq, Real.sq_sqrt (by linarith)]
      ring
    nlinarith [norm_nonneg (⟨re0, im0⟩ : ℂ)]
  have hnorm_neg : ‖(⟨re0, -im0⟩ : ℂ)‖ = 1 := by
    have hsq : ‖(⟨re0, -im0⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change re0 * re0 + (-im0) * (-im0) = 1
      rw [neg_mul_neg, ← sq, ← sq, Real.sq_sqrt (by linarith)]
      ring
    nlinarith [norm_nonneg (⟨re0, -im0⟩ : ℂ)]
  refine ⟨⟨⟨⟨re0, im0⟩, mem_sphere_zero_iff_norm.mpr hnorm_pos⟩, ?_, him0_pos.le⟩,
    ⟨⟨⟨re0, -im0⟩, mem_sphere_zero_iff_norm.mpr hnorm_neg⟩, ?_, by change -im0 < 0; linarith⟩⟩ <;>
    (change (1 - re0) / 2 = r; dsimp only [re0]; ring)

/-- **Boundary rigidity theorem**: if `u` is a bounded injective holomorphic map on `ball 0 1` and
`φ` is `C¹` near `closedBall 0 1` with strictly positive Jacobian determinant on `closedBall 0 1`,
maps `ball 0 1` into `ball 0 1` and `sphere 0 1` bijectively onto `sphere 0 1`, and preserves every
radial limit of `u`, then `φ` fixes `sphere 0 1` pointwise. -/
theorem eqOn_sphere_id_of_boundary_fixing
    {u : ℂ → ℂ} {φ : ℂ → ℂ}
    (hu_bdd : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) u)
    (hu_inj : Set.InjOn u (ball (0 : ℂ) 1))
    (hφ_cd : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 φ z)
    (hφ_det : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < (fderiv ℝ φ z).det)
    (hφ_ball : ∀ z ∈ ball (0 : ℂ) 1, φ z ∈ ball (0 : ℂ) 1)
    (hφ_sphere : Set.BijOn φ (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1))
    (hfix : ∀ (ζ q : ℂ), ζ ∈ sphere (0 : ℂ) 1 →
      Tendsto (fun r : ℝ ↦ u ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 q) →
      Tendsto (fun r : ℝ ↦ u (φ ((r : ℂ) * ζ))) (𝓝[<] (1 : ℝ)) (𝓝 q)) :
    ∀ ζ ∈ sphere (0 : ℂ) 1, φ ζ = ζ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨ζ₀, hζ₀_sph, hφζ₀_ne⟩ := hnot
  have hζ₀_norm : ‖ζ₀‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ₀_sph
  -- Construct the `C¹` strictly increasing bi-Lipschitz angular lift `Φ₀ : ℝ → ℝ`.
  obtain ⟨Φ₀, m_lam, M_lam, hm_pos, _, hΦ₀_cont, hΦ₀_mono, hΦ₀_lift, hΦ₀_per, hΦ₀_biLip⟩ :=
    exists_angular_lift hφ_cd hφ_det hφ_ball hφ_sphere
  -- Pick `θ₀` with `unitCircleParam θ₀ = ζ₀` and shift `Φ₀` by `2π k` so `θ₀ < Φ θ₀ < θ₀ + 2π`.
  let θ₀ : ℝ := Complex.arg ζ₀
  have hθ₀_eq : unitCircleParam θ₀ = ζ₀ := by
    have h := Complex.norm_mul_exp_arg_mul_I ζ₀
    rw [hζ₀_norm, Complex.ofReal_one, one_mul] at h
    simpa [unitCircleParam_def, θ₀, mul_comm] using h
  let k_shift : ℤ := ⌊(Φ₀ θ₀ - θ₀) / (2 * π)⌋
  let Φ : ℝ → ℝ := fun θ ↦ Φ₀ θ - (k_shift : ℝ) * (2 * π)
  have hΦ_cont : Continuous Φ := hΦ₀_cont.sub continuous_const
  have hΦ_mono : StrictMono Φ := fun a b hab ↦ sub_lt_sub_right (hΦ₀_mono hab) _
  have hΦ_per : ∀ θ : ℝ, Φ (θ + 2 * π) = Φ θ + 2 * π := fun θ ↦ by
    dsimp only [Φ]; rw [hΦ₀_per]; ring
  have hΦ_lift : ∀ θ : ℝ, φ (unitCircleParam θ) = unitCircleParam (Φ θ) := fun θ ↦ by
    rw [hΦ₀_lift θ]
    dsimp only [Φ]
    simp only [unitCircleParam_def, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
    have h1 : Complex.exp (I * (((k_shift : ℝ) * (2 * π) : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨k_shift, by push_cast; ring⟩
    rw [h1, div_one]
  have hΦ_low : ∀ x y : ℝ, m_lam * |x - y| ≤ |Φ x - Φ y| := fun x y ↦ by
    have : Φ x - Φ y = Φ₀ x - Φ₀ y := by dsimp only [Φ]; ring
    rw [this]; exact (hΦ₀_biLip x y).1
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    -- Since `Φ (n * 2π) = Φ 0 + n * 2π`, `Φ` is unbounded above and below; apply IVT.
    have hshift : ∀ n : ℤ, Φ ((n : ℝ) * (2 * π)) = Φ 0 + (n : ℝ) * (2 * π) := by
      intro n
      refine Int.induction_on n (by simp) ?_ ?_
      · intro m ih
        have heq : (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * π) = ((m : ℤ) : ℝ) * (2 * π) + 2 * π := by
          push_cast; ring
        rw [heq, hΦ_per, ih]; push_cast; ring
      · intro m ih
        have heq : ((-(m : ℤ) : ℤ) : ℝ) * (2 * π) =
            ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π := by push_cast; ring
        have h1 := hΦ_per (((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
        rw [← heq, ih] at h1
        have h2 : Φ (((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * π)) =
            Φ 0 + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * π) := by
          push_cast at h1 ⊢; linarith
        exact h2
    let n₁ : ℤ := ⌊(y - Φ 0) / (2 * π)⌋
    let n₂ : ℤ := ⌈(y - Φ 0) / (2 * π)⌉ + 1
    have hn_le : (n₁ : ℝ) * (2 * π) ≤ (n₂ : ℝ) * (2 * π) := by
      have h1 : (n₁ : ℝ) ≤ (y - Φ 0) / (2 * π) := Int.floor_le _
      have h2 : (y - Φ 0) / (2 * π) ≤ (⌈(y - Φ 0) / (2 * π)⌉ : ℝ) := Int.le_ceil _
      have h3 : (n₁ : ℝ) ≤ (n₂ : ℝ) := by push_cast [n₂]; linarith
      exact mul_le_mul_of_nonneg_right h3 Real.two_pi_pos.le
    have hy_mem : y ∈ Icc (Φ ((n₁ : ℝ) * (2 * π))) (Φ ((n₂ : ℝ) * (2 * π))) := by
      rw [hshift n₁, hshift n₂]
      have h1 : (n₁ : ℝ) ≤ (y - Φ 0) / (2 * π) := Int.floor_le _
      have h2 : (y - Φ 0) / (2 * π) ≤ (⌈(y - Φ 0) / (2 * π)⌉ : ℝ) := Int.le_ceil _
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_le_iff₀ Real.two_pi_pos] at h2
      push_cast [n₂]
      exact ⟨by linarith, by nlinarith [Real.two_pi_pos]⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hn_le hΦ_cont.continuousOn hy_mem
    exact ⟨x, hx⟩
  have hθ₀_lt_Φ : θ₀ < Φ θ₀ ∧ Φ θ₀ < θ₀ + 2 * π := by
    have h1 : (k_shift : ℝ) ≤ (Φ₀ θ₀ - θ₀) / (2 * π) := Int.floor_le _
    have h2 : (Φ₀ θ₀ - θ₀) / (2 * π) < (k_shift : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ Real.two_pi_pos] at h1
    rw [div_lt_iff₀ Real.two_pi_pos] at h2
    have hge : θ₀ ≤ Φ θ₀ := by dsimp only [Φ]; linarith
    have hlt : Φ θ₀ < θ₀ + 2 * π := by dsimp only [Φ]; linarith
    have hne : Φ θ₀ ≠ θ₀ := fun heq ↦ by
      apply hφζ₀_ne
      rw [← hθ₀_eq, hΦ_lift θ₀, heq]
    exact ⟨lt_of_le_of_ne hge hne.symm, hlt⟩
  -- Choose small `δ > 0` so `θ₀ + δ < Φ (θ₀ - δ)` and `Φ (θ₀ + δ) < (θ₀ - δ) + 2 * π`.
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ θ₀ + δ < Φ (θ₀ - δ) ∧ Φ (θ₀ + δ) < (θ₀ - δ) + 2 * π := by
    have hcont1 : Continuous (fun d : ℝ ↦ Φ (θ₀ - d) - (θ₀ + d)) :=
      (hΦ_cont.comp (continuous_const.sub continuous_id)).sub (continuous_const.add continuous_id)
    have hcont2 : Continuous (fun d : ℝ ↦ (θ₀ - d) + 2 * π - Φ (θ₀ + d)) :=
      ((continuous_const.sub continuous_id).add continuous_const).sub
        (hΦ_cont.comp (continuous_const.add continuous_id))
    have hpos1 : 0 < Φ (θ₀ - 0) - (θ₀ + 0) := by simp [hθ₀_lt_Φ.1]
    have hpos2 : 0 < (θ₀ - 0) + 2 * π - Φ (θ₀ + 0) := by simp [hθ₀_lt_Φ.2]
    have hnhds1 : { d : ℝ | 0 < Φ (θ₀ - d) - (θ₀ + d) } ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt continuous_const hcont1).mem_nhds hpos1
    have hnhds2 : { d : ℝ | 0 < (θ₀ - d) + 2 * π - Φ (θ₀ + d) } ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt continuous_const hcont2).mem_nhds hpos2
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2)
    have hmem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
    obtain ⟨h1, h2⟩ := hr_sub hmem
    have h1' : 0 < Φ (θ₀ - r / 2) - (θ₀ + r / 2) := h1
    have h2' : 0 < θ₀ - r / 2 + 2 * π - Φ (θ₀ + r / 2) := h2
    exact ⟨r / 2, by positivity, by linarith, by linarith⟩
  obtain ⟨δ, hδ_pos, hδ1, hδ2⟩ := hex_δ
  -- Construct the null set `N_all` outside which radial limits exist at both `θ` and `Φ θ`.
  have hrad_uc : ∀ᵐ ξ ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ u ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 (innerRadialMap u ξ)) :=
    ae_exists_radial_limit_of_isBoundedHolomorphicOn hu_bdd
  obtain ⟨S_rad, hS_sub, hS_meas, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hrad_uc)
  let N_rad : Set ℝ := unitCircleParam ⁻¹' S_rad
  have hN_rad_per : ∀ θ : ℝ, θ + 2 * π ∈ N_rad ↔ θ ∈ N_rad := fun θ ↦ by
    simp [N_rad, unitCircleParam_add_two_pi]
  have hN_rad_Ioc : volume (N_rad ∩ Ioc (0 : ℝ) (2 * π)) = 0 := by
    rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_unitCircleParam hS_meas,
      Measure.restrict_apply (measurable_unitCircleParam hS_meas)] at hS_null
    have hne : ENNReal.ofReal (2 * π)⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne'
    exact (mul_eq_zero.mp hS_null).resolve_left hne
  have hN_rad_zero : volume N_rad = 0 := volume_eq_zero_of_periodic_of_Ioc hN_rad_per hN_rad_Ioc
  let N_all : Set ℝ := N_rad ∪ Φ ⁻¹' N_rad
  have hN_all_zero : volume N_all = 0 :=
    measure_union_null hN_rad_zero
      (volume_preimage_eq_zero_of_biLip hm_pos hΦ_surj hΦ_low hN_rad_zero)
  -- Pick `θ₁ ∈ (θ₀ - δ, θ₀) \ N_all` and `θ₂ ∈ (θ₀, θ₀ + δ) \ N_all` with distinct radial limits.
  have hex_θ₁ : ∃ θ₁ ∈ Ioo (θ₀ - δ) θ₀, θ₁ ∉ N_all := by
    by_contra hall
    push Not at hall
    have hsub : Ioo (θ₀ - δ) θ₀ ⊆ N_all := fun x hx ↦ hall x hx
    have h0 : volume (Ioo (θ₀ - δ) θ₀) = 0 := measure_mono_null hsub hN_all_zero
    rw [Real.volume_Ioo] at h0
    have hpos : (0 : ℝ) < θ₀ - (θ₀ - δ) := by linarith
    exact (ENNReal.ofReal_pos.mpr hpos).ne' h0
  obtain ⟨θ₁, hθ₁_Ioo, hθ₁_good⟩ := hex_θ₁
  let ζ₁ : ℂ := unitCircleParam θ₁
  let η₁ : ℂ := unitCircleParam (Φ θ₁)
  let c₁ : ℂ := innerRadialMap u ζ₁
  have hex_θ₂ : ∃ θ₂ ∈ Ioo θ₀ (θ₀ + δ), θ₂ ∉ N_all ∧
      innerRadialMap u (unitCircleParam θ₂) ≠ c₁ := by
    by_contra hall
    push Not at hall
    apply not_ae_innerRadialMap_const_on_Ioo hu_bdd hu_inj (show θ₀ < θ₀ + δ by linarith) c₁
    have hnull : volume.restrict (Ioo θ₀ (θ₀ + δ)) N_all = 0 :=
      le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans (le_of_eq hN_all_zero))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hnull] with θ hθI hθN
    exact hall θ hθI hθN
  obtain ⟨θ₂, hθ₂_Ioo, hθ₂_good, hc₂_ne⟩ := hex_θ₂
  let ζ₂ : ℂ := unitCircleParam θ₂
  let η₂ : ℂ := unitCircleParam (Φ θ₂)
  let c₂ : ℂ := innerRadialMap u ζ₂
  -- Ordering: `θ₁ < θ₂ < Φ θ₁ < Φ θ₂ < θ₁ + 2π`.
  have hord1 : θ₁ < θ₂ := hθ₁_Ioo.2.trans hθ₂_Ioo.1
  have hord2 : θ₂ < Φ θ₁ := hθ₂_Ioo.2.trans (hδ1.trans (hΦ_mono hθ₁_Ioo.1))
  have hord3 : Φ θ₁ < Φ θ₂ := hΦ_mono hord1
  have hord4 : Φ θ₂ < θ₁ + 2 * π :=
    (hΦ_mono hθ₂_Ioo.2).trans (hδ2.trans (by linarith [hθ₁_Ioo.1]))
  -- Prove radial limits agree at `ζ_i` and `η_i = φ ζ_i` via Stolz cone + `hfix`.
  have hrad_agree : ∀ θ : ℝ, θ ∉ N_all →
      Tendsto (fun r : ℝ ↦ u ((r : ℂ) * unitCircleParam θ)) (𝓝[<] (1 : ℝ))
        (𝓝 (innerRadialMap u (unitCircleParam θ))) ∧
      Tendsto (fun r : ℝ ↦ u ((r : ℂ) * unitCircleParam (Φ θ))) (𝓝[<] (1 : ℝ))
        (𝓝 (innerRadialMap u (unitCircleParam θ))) := by
    intro θ hθ
    have hnot1 : θ ∉ N_rad := fun h ↦ hθ (Or.inl h)
    have hnot2 : Φ θ ∉ N_rad := fun h ↦ hθ (Or.inr h)
    have hr1 : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * unitCircleParam θ)) (𝓝[<] (1 : ℝ))
        (𝓝 (innerRadialMap u (unitCircleParam θ))) := by
      by_contra hnot; exact hnot1 (hS_sub hnot)
    have hr2 : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * unitCircleParam (Φ θ))) (𝓝[<] (1 : ℝ))
        (𝓝 (innerRadialMap u (unitCircleParam (Φ θ)))) := by
      by_contra hnot; exact hnot2 (hS_sub hnot)
    have hfix_θ := hfix (unitCircleParam θ) (innerRadialMap u (unitCircleParam θ))
      (unitCircleParam_mem_unitCircleSet θ) hr1
    obtain ⟨C, hC0, hstolz⟩ := exists_stolz_of_deriv_sphere
      (unitCircleParam_mem_unitCircleSet θ)
      (hφ_cd _ (sphere_subset_closedBall (unitCircleParam_mem_unitCircleSet θ)))
      (hφ_det _ (sphere_subset_closedBall (unitCircleParam_mem_unitCircleSet θ)))
      hφ_ball hφ_sphere.mapsTo
    -- Pick a sequence `r_k ∈ (0, 1)` increasing to `1` inside the Stolz cone.
    obtain ⟨εs, hεs_lt1, hεs_sub⟩ :=
      (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).mp hstolz
    have hεs_lt1' : εs < 1 := hεs_lt1
    let rseq : ℕ → ℝ := fun k ↦ 1 - (min (1 - εs) (1 / 2)) / ((k : ℝ) + 2)
    have hrseq_mem : ∀ k, rseq k ∈ Ioo εs 1 ∧ rseq k ∈ Ioo (0 : ℝ) 1 := by
      intro k
      have hm_pos' : 0 < min (1 - εs) (1 / 2) := lt_min (by linarith) (by norm_num)
      have hm_le1 : min (1 - εs) (1 / 2) ≤ 1 - εs := min_le_left _ _
      have hm_le2 : min (1 - εs) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_pos : 0 < min (1 - εs) (1 / 2) / ((k : ℝ) + 2) := by positivity
      have hdiv_lt : min (1 - εs) (1 / 2) / ((k : ℝ) + 2) < min (1 - εs) (1 / 2) :=
        div_lt_self hm_pos' (by linarith)
      exact ⟨⟨by dsimp only [rseq]; linarith, by dsimp only [rseq]; linarith⟩,
        ⟨by dsimp only [rseq]; linarith, by dsimp only [rseq]; linarith⟩⟩
    have hrseq_lim : Tendsto rseq atTop (𝓝[<] (1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k ↦ (hrseq_mem k).2.2⟩
      have h0 : Tendsto (fun k : ℕ ↦ (min (1 - εs) (1 / 2)) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [rseq] using tendsto_const_nhds.sub h0
    have hφ_cont_θ : ContinuousAt φ (unitCircleParam θ) :=
      (hφ_cd _ (sphere_subset_closedBall (unitCircleParam_mem_unitCircleSet θ))).continuousAt
    have hseq_lim : Tendsto (fun k ↦ φ ((rseq k : ℂ) * unitCircleParam θ)) atTop
        (𝓝 (unitCircleParam (Φ θ))) := by
      rw [← hΦ_lift θ]
      have h1 : Tendsto (fun k ↦ (rseq k : ℂ) * unitCircleParam θ) atTop
          (𝓝 (unitCircleParam θ)) := by
        have := (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (hrseq_lim.mono_right nhdsWithin_le_nhds)).mul_const (unitCircleParam θ)
        simpa using this
      exact hφ_cont_θ.tendsto.comp h1
    have hseq_ball : ∀ k, φ ((rseq k : ℂ) * unitCircleParam θ) ∈ ball (0 : ℂ) 1 := by
      intro k
      refine hφ_ball _ ?_
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hrseq_mem k).2.1.le, norm_unitCircleParam, mul_one]
      exact (hrseq_mem k).2.2
    have hseq_stolz : ∀ k, ‖φ ((rseq k : ℂ) * unitCircleParam θ) - unitCircleParam (Φ θ)‖ ≤
        C * (1 - ‖φ ((rseq k : ℂ) * unitCircleParam θ)‖) := fun k ↦ by
      rw [← hΦ_lift θ]
      exact hεs_sub (hrseq_mem k).1
    have hlim_stolz := tendsto_of_tendsto_radial_of_stolz hu_bdd
      (unitCircleParam_mem_unitCircleSet (Φ θ)) hr2 hC0 hseq_ball hseq_lim hseq_stolz
    have hlim_fix : Tendsto (fun k ↦ u (φ ((rseq k : ℂ) * unitCircleParam θ))) atTop
        (𝓝 (innerRadialMap u (unitCircleParam θ))) := hfix_θ.comp hrseq_lim
    have heq_val : innerRadialMap u (unitCircleParam (Φ θ)) =
        innerRadialMap u (unitCircleParam θ) := tendsto_nhds_unique hlim_stolz hlim_fix
    rw [heq_val] at hr2
    exact ⟨hr1, hr2⟩
  obtain ⟨hrad_ζ₁, hrad_η₁⟩ := hrad_agree θ₁ hθ₁_good
  obtain ⟨hrad_ζ₂, hrad_η₂⟩ := hrad_agree θ₂ hθ₂_good
  have hc₁_notMem : c₁ ∉ u '' ball (0 : ℂ) 1 :=
    radial_limit_notMem_image hu_bdd.1 hu_inj (unitCircleParam_mem_unitCircleSet θ₁) hrad_ζ₁
  have hc₂_notMem : c₂ ∉ u '' ball (0 : ℂ) 1 :=
    radial_limit_notMem_image hu_bdd.1 hu_inj (unitCircleParam_mem_unitCircleSet θ₂) hrad_ζ₂
  have hζ₁_ne_η₁ : ζ₁ ≠ η₁ := by
    intro heq
    have hexp : Complex.exp (((Φ θ₁ - θ₁ : ℝ) : ℂ) * I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
      simpa [ζ₁, η₁, unitCircleParam_def, mul_comm] using heq.symm
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
    have hdiff : Φ θ₁ - θ₁ = (m : ℝ) * (2 * π) := by
      have h1 : (((Φ θ₁ - θ₁ : ℝ) : ℂ) * I) = (((m : ℝ) * (2 * π) : ℝ) : ℂ) * I := by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc, mul_left_comm, mul_comm]
          using hm
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
    have hpos : 0 < Φ θ₁ - θ₁ := by linarith
    have hlt2pi : Φ θ₁ - θ₁ < 2 * π := by linarith
    have hm1 : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.two_pi_pos]
    have hm2 : (m : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
    have hi1 : (0 : ℤ) < m := by exact_mod_cast hm1
    have hi2 : m < 1 := by exact_mod_cast hm2
    omega
  -- Build the Jordan curve `J₁ = u([0, ζ₁] ∪ [0, η₁]) ∪ {c₁}` via `g : Circle → ℂ`.
  let g : Circle → ℂ := fun z ↦
    let r : ℝ := (1 - (z : ℂ).re) / 2
    if r = 1 then c₁
    else if 0 ≤ (z : ℂ).im then u ((r : ℂ) * ζ₁)
    else u ((r : ℂ) * η₁)
  let J₁ : Set ℂ := Set.range g
  have hre_bounds : ∀ z : Circle, -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := fun z ↦ by
    have h1 : |(z : ℂ).re| ≤ 1 := by
      calc |(z : ℂ).re| ≤ ‖(z : ℂ)‖ := Complex.abs_re_le_norm _
        _ = 1 := Circle.norm_coe z
    exact abs_le.mp h1
  have hr_bounds : ∀ z : Circle, 0 ≤ (1 - (z : ℂ).re) / 2 ∧ (1 - (z : ℂ).re) / 2 ≤ 1 := fun z ↦
    ⟨by linarith [(hre_bounds z).2], by linarith [(hre_bounds z).1]⟩
  have hre_eq_neg_one_iff : ∀ z : Circle, (z : ℂ).re = -1 ↔ z = -1 := fun z ↦ by
    constructor
    · intro hre
      have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq (z : ℂ)
        rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at this
        linarith
      have him0 : (z : ℂ).im = 0 := by nlinarith
      apply Subtype.ext
      apply Complex.ext
      · simpa using hre
      · simpa using him0
    · rintro rfl; simp
  have hre_eq_one_iff : ∀ z : Circle, (z : ℂ).re = 1 ↔ z = 1 := fun z ↦ by
    constructor
    · intro hre
      have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq (z : ℂ)
        rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at this
        linarith
      have him0 : (z : ℂ).im = 0 := by nlinarith
      apply Subtype.ext
      apply Complex.ext
      · simpa using hre
      · simpa using him0
    · rintro rfl; simp
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z₀
    let rfun : Circle → ℝ := fun z ↦ (1 - (z : ℂ).re) / 2
    have hrfun_cont : Continuous rfun :=
      (continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val)).div_const 2
    by_cases hm1 : z₀ = -1
    · subst hm1
      have hg_val : g (-1) = c₁ := by simp [g]
      rw [ContinuousAt, hg_val, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ :=
        (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).mp (hrad_ζ₁ (Metric.ball_mem_nhds c₁ hε))
      obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ :=
        (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).mp (hrad_η₁ (Metric.ball_mem_nhds c₁ hε))
      let δm : ℝ := max δ₁ δ₂
      have hδm_lt1 : δm < 1 := max_lt hδ₁ hδ₂
      have hr_open : { z : Circle | δm < rfun z } ∈ 𝓝 (-1 : Circle) :=
        (isOpen_lt continuous_const hrfun_cont).mem_nhds
          (by dsimp only [rfun]; norm_num; exact hδm_lt1)
      filter_upwards [hr_open] with z hz
      dsimp only [g]
      split_ifs with hr1 him
      · simpa using hε
      · have hlt1 : rfun z < 1 := lt_of_le_of_ne (hr_bounds z).2 hr1
        exact hδ₁_sub ⟨(le_max_left _ _).trans_lt hz, hlt1⟩
      · have hlt1 : rfun z < 1 := lt_of_le_of_ne (hr_bounds z).2 hr1
        exact hδ₂_sub ⟨(le_max_right _ _).trans_lt hz, hlt1⟩
    · by_cases h1 : z₀ = 1
      · subst h1
        have hg_val : g 1 = u 0 := by simp [g]
        rw [ContinuousAt, hg_val, Metric.tendsto_nhds]
        intro ε hε
        have hu0_cont : ContinuousAt u 0 :=
          hu_bdd.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
        obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
          Metric.mem_nhds_iff.mp (hu0_cont (Metric.ball_mem_nhds (u 0) hε))
        have hopen : { z : Circle | rfun z < min ρ 1 } ∈ 𝓝 (1 : Circle) :=
          (isOpen_lt hrfun_cont continuous_const).mem_nhds
            (by
              change (1 - (1 : ℂ).re) / 2 < min ρ 1
              rw [Complex.one_re, sub_self, zero_div]
              exact lt_min hρ_pos one_pos)
        filter_upwards [hopen] with z hz
        have hr_lt1 : rfun z < 1 := hz.trans_le (min_le_right _ _)
        have hr_ltρ : rfun z < ρ := hz.trans_le (min_le_left _ _)
        have hr_nn : 0 ≤ rfun z := (hr_bounds z).1
        dsimp only [g]
        rw [ite_eq_right hr_lt1.ne]
        split_ifs
        · exact hρ_sub (by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn,
              norm_unitCircleParam, mul_one]; exact hr_ltρ)
        · exact hρ_sub (by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nn,
              norm_unitCircleParam, mul_one]; exact hr_ltρ)
      · have hre_ne1 : (z₀ : ℂ).re ≠ 1 := fun h ↦ h1 ((hre_eq_one_iff z₀).mp h)
        have hre_nem1 : (z₀ : ℂ).re ≠ -1 := fun h ↦ hm1 ((hre_eq_neg_one_iff z₀).mp h)
        have him_ne0 : (z₀ : ℂ).im ≠ 0 := by
          intro h0
          have hsq : (z₀ : ℂ).re ^ 2 + (z₀ : ℂ).im ^ 2 = 1 := by
            have := Complex.normSq_eq_norm_sq (z₀ : ℂ)
            rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at this
            linarith
          rw [h0] at hsq
          have hre2 : (z₀ : ℂ).re ^ 2 = 1 := by linarith
          rcases sq_eq_one_iff.mp hre2 with h | h
          · exact hre_ne1 h
          · exact hre_nem1 h
        have hr0_lt1 : rfun z₀ < 1 := lt_of_le_of_ne (hr_bounds z₀).2 (by
          dsimp only [rfun]; intro h; exact hre_nem1 (by linarith))
        rcases lt_or_gt_of_ne him_ne0 with him_lt | him_gt
        · have hev : g =ᶠ[𝓝 z₀] fun z ↦ u ((rfun z : ℂ) * η₁) := by
            have ho1 : { z : Circle | rfun z < 1 } ∈ 𝓝 z₀ :=
              (isOpen_lt hrfun_cont continuous_const).mem_nhds hr0_lt1
            have ho2 : { z : Circle | (z : ℂ).im < 0 } ∈ 𝓝 z₀ :=
              (isOpen_lt (Complex.continuous_im.comp continuous_subtype_val)
                continuous_const).mem_nhds him_lt
            filter_upwards [Filter.inter_mem ho1 ho2] with z ⟨hz1, hz2⟩
            dsimp only [g]
            rw [ite_eq_right hz1.ne, ite_eq_right (not_le.mpr hz2)]
          have hmem : (rfun z₀ : ℂ) * η₁ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hr_bounds z₀).1, norm_unitCircleParam, mul_one]
            exact hr0_lt1
          have harg_cont : ContinuousAt (fun z : Circle ↦ (rfun z : ℂ) * η₁) z₀ :=
            ((Complex.continuous_ofReal.comp hrfun_cont).mul continuous_const).continuousAt
          have hu_cont : ContinuousAt u ((rfun z₀ : ℂ) * η₁) :=
            hu_bdd.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hmem)
          exact (ContinuousAt.comp (g := u) (f := fun z : Circle ↦ (rfun z : ℂ) * η₁)
            hu_cont harg_cont).congr hev.symm
        · have hev : g =ᶠ[𝓝 z₀] fun z ↦ u ((rfun z : ℂ) * ζ₁) := by
            have ho1 : { z : Circle | rfun z < 1 } ∈ 𝓝 z₀ :=
              (isOpen_lt hrfun_cont continuous_const).mem_nhds hr0_lt1
            have ho2 : { z : Circle | 0 < (z : ℂ).im } ∈ 𝓝 z₀ :=
              (isOpen_lt continuous_const
                (Complex.continuous_im.comp continuous_subtype_val)).mem_nhds him_gt
            filter_upwards [Filter.inter_mem ho1 ho2] with z ⟨hz1, hz2⟩
            dsimp only [g]
            rw [ite_eq_right hz1.ne, ite_eq_left hz2.le]
          have hmem : (rfun z₀ : ℂ) * ζ₁ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hr_bounds z₀).1, norm_unitCircleParam, mul_one]
            exact hr0_lt1
          have harg_cont : ContinuousAt (fun z : Circle ↦ (rfun z : ℂ) * ζ₁) z₀ :=
            ((Complex.continuous_ofReal.comp hrfun_cont).mul continuous_const).continuousAt
          have hu_cont : ContinuousAt u ((rfun z₀ : ℂ) * ζ₁) :=
            hu_bdd.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hmem)
          exact (ContinuousAt.comp (g := u) (f := fun z : Circle ↦ (rfun z : ℂ) * ζ₁)
            hu_cont harg_cont).congr hev.symm
  have hg_inj : Function.Injective g := by
    intro z₁ z₂ hgz
    set r₁ : ℝ := (1 - (z₁ : ℂ).re) / 2
    set r₂ : ℝ := (1 - (z₂ : ℂ).re) / 2
    have hr1_b := hr_bounds z₁
    have hr2_b := hr_bounds z₂
    have hball_z : ∀ (r : ℝ) (ξ : ℂ), 0 ≤ r → r < 1 → ‖ξ‖ = 1 →
        (r : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
      intro r ξ hr0 hr1 hξn
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hξn, mul_one]
      exact hr1
    by_cases h1 : r₁ = 1
    · by_cases h2 : r₂ = 1
      · have hz1 : z₁ = -1 := (hre_eq_neg_one_iff z₁).mp (by dsimp only [r₁] at h1; linarith)
        have hz2 : z₂ = -1 := (hre_eq_neg_one_iff z₂).mp (by dsimp only [r₂] at h2; linarith)
        rw [hz1, hz2]
      · dsimp only [g] at hgz
        rw [ite_eq_left h1, ite_eq_right h2] at hgz
        have hr2_lt : r₂ < 1 := lt_of_le_of_ne hr2_b.2 h2
        split_ifs at hgz
        · exact (hc₁_notMem
            ⟨_, hball_z r₂ ζ₁ hr2_b.1 hr2_lt (norm_unitCircleParam _), hgz.symm⟩).elim
        · exact (hc₁_notMem
            ⟨_, hball_z r₂ η₁ hr2_b.1 hr2_lt (norm_unitCircleParam _), hgz.symm⟩).elim
    · by_cases h2 : r₂ = 1
      · dsimp only [g] at hgz
        rw [ite_eq_right h1, ite_eq_left h2] at hgz
        have hr1_lt : r₁ < 1 := lt_of_le_of_ne hr1_b.2 h1
        split_ifs at hgz
        · exact (hc₁_notMem ⟨_, hball_z r₁ ζ₁ hr1_b.1 hr1_lt (norm_unitCircleParam _), hgz⟩).elim
        · exact (hc₁_notMem ⟨_, hball_z r₁ η₁ hr1_b.1 hr1_lt (norm_unitCircleParam _), hgz⟩).elim
      · have hr1_lt : r₁ < 1 := lt_of_le_of_ne hr1_b.2 h1
        have hr2_lt : r₂ < 1 := lt_of_le_of_ne hr2_b.2 h2
        dsimp only [g] at hgz
        rw [ite_eq_right h1, ite_eq_right h2] at hgz
        have hsq_eq : ∀ z : Circle, (z : ℂ).im ^ 2 = 1 - (z : ℂ).re ^ 2 := fun z ↦ by
          have := Complex.normSq_eq_norm_sq (z : ℂ)
          rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at this
          linarith
        split_ifs at hgz with hi1 hi2 hi2
        · have heq := hu_inj (hball_z r₁ ζ₁ hr1_b.1 hr1_lt (norm_unitCircleParam _))
            (hball_z r₂ ζ₁ hr2_b.1 hr2_lt (norm_unitCircleParam _)) hgz
          have hr_eq : r₁ = r₂ := Complex.ofReal_injective
            (mul_right_cancel₀ (unitCircleParam_ne_zero _) heq)
          have hre_eq : (z₁ : ℂ).re = (z₂ : ℂ).re := by dsimp only [r₁, r₂] at hr_eq; linarith
          have him_sq : (z₁ : ℂ).im ^ 2 = (z₂ : ℂ).im ^ 2 := by rw [hsq_eq, hsq_eq, hre_eq]
          have him_eq : (z₁ : ℂ).im = (z₂ : ℂ).im := by nlinarith
          exact Subtype.ext (Complex.ext hre_eq him_eq)
        · have heq := hu_inj (hball_z r₁ ζ₁ hr1_b.1 hr1_lt (norm_unitCircleParam _))
            (hball_z r₂ η₁ hr2_b.1 hr2_lt (norm_unitCircleParam _)) hgz
          have hr_eq : r₁ = r₂ := by
            have hn := congrArg norm heq
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hr1_b.1, Real.norm_of_nonneg hr2_b.1,
              norm_unitCircleParam, norm_unitCircleParam, mul_one, mul_one] at hn
            exact hn
          by_cases hr0 : r₁ = 0
          · have hz1 : z₁ = 1 := (hre_eq_one_iff z₁).mp (by dsimp only [r₁] at hr0; linarith)
            have hz2 : z₂ = 1 :=
              (hre_eq_one_iff z₂).mp (by dsimp only [r₁, r₂] at hr0 hr_eq; linarith)
            rw [hz1, hz2]
          · rw [hr_eq] at heq
            exact (hζ₁_ne_η₁
              (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hr_eq ▸ hr0)) heq)).elim
        · have heq := hu_inj (hball_z r₁ η₁ hr1_b.1 hr1_lt (norm_unitCircleParam _))
            (hball_z r₂ ζ₁ hr2_b.1 hr2_lt (norm_unitCircleParam _)) hgz
          have hr_eq : r₁ = r₂ := by
            have hn := congrArg norm heq
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hr1_b.1, Real.norm_of_nonneg hr2_b.1,
              norm_unitCircleParam, norm_unitCircleParam, mul_one, mul_one] at hn
            exact hn
          by_cases hr0 : r₁ = 0
          · have hz1 : z₁ = 1 := (hre_eq_one_iff z₁).mp (by dsimp only [r₁] at hr0; linarith)
            have hz2 : z₂ = 1 :=
              (hre_eq_one_iff z₂).mp (by dsimp only [r₁, r₂] at hr0 hr_eq; linarith)
            rw [hz1, hz2]
          · rw [hr_eq] at heq
            exact (hζ₁_ne_η₁
              (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hr_eq ▸ hr0)) heq).symm).elim
        · have heq := hu_inj (hball_z r₁ η₁ hr1_b.1 hr1_lt (norm_unitCircleParam _))
            (hball_z r₂ η₁ hr2_b.1 hr2_lt (norm_unitCircleParam _)) hgz
          have hr_eq : r₁ = r₂ := Complex.ofReal_injective
            (mul_right_cancel₀ (unitCircleParam_ne_zero _) heq)
          have hre_eq : (z₁ : ℂ).re = (z₂ : ℂ).re := by dsimp only [r₁, r₂] at hr_eq; linarith
          have him_sq : (z₁ : ℂ).im ^ 2 = (z₂ : ℂ).im ^ 2 := by rw [hsq_eq, hsq_eq, hre_eq]
          have him_eq : (z₁ : ℂ).im = (z₂ : ℂ).im := by
            have h1' : (z₁ : ℂ).im < 0 := not_le.mp hi1
            have h2' : (z₂ : ℂ).im < 0 := not_le.mp hi2
            nlinarith
          exact Subtype.ext (Complex.ext hre_eq him_eq)
  have hJ₁ : TauCeti.IsJordanCurve J₁ := by
    let e : Circle ≃ J₁ := Equiv.ofBijective (fun z ↦ ⟨g z, mem_range_self z⟩)
      ⟨fun z₁ z₂ h ↦ hg_inj (congrArg Subtype.val h), fun ⟨y, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩⟩
    have he_cont : Continuous e := hg_cont.subtype_mk _
    exact TauCeti.isJordanCurve_iff.mpr ⟨(he_cont.homeoOfEquivCompactToT2).symm⟩
  -- Define the two open sectors `S_pos` and `S_neg` of `ball 0 1` separated by `[0, ζ₁] ∪ [0, η₁]`.
  let pol : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * unitCircleParam p.2
  have hpol_cont : Continuous pol :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  let S_pos : Set ℂ := pol '' (Ioo (0 : ℝ) 1 ×ˢ Ioo θ₁ (Φ θ₁))
  let S_neg : Set ℂ := pol '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (Φ θ₁) (θ₁ + 2 * π))
  have hS_pos_sub : S_pos ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
    rw [mem_ball_zero_iff]
    dsimp only [pol]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, norm_unitCircleParam, mul_one]
    exact hr.2
  have hS_neg_sub : S_neg ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
    rw [mem_ball_zero_iff]
    dsimp only [pol]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, norm_unitCircleParam, mul_one]
    exact hr.2
  have hS_pos_conn : IsConnected S_pos :=
    ((isConnected_Ioo zero_lt_one).prod (isConnected_Ioo (hord1.trans hord2))).image
      pol hpol_cont.continuousOn
  have hS_neg_conn : IsConnected S_neg :=
    ((isConnected_Ioo zero_lt_one).prod (isConnected_Ioo (hord3.trans hord4))).image
      pol hpol_cont.continuousOn
  -- Neither `u '' S_pos` nor `u '' S_neg` meets `J₁`.
  have hdisj_ray : ∀ (r : ℝ) (θ : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      unitCircleParam θ ≠ ζ₁ → unitCircleParam θ ≠ η₁ →
      u ((r : ℂ) * unitCircleParam θ) ∉ J₁ := by
    intro r θ hr hne1 hne2 ⟨z, hz⟩
    set rz : ℝ := (1 - (z : ℂ).re) / 2
    have hmem_p : (r : ℂ) * unitCircleParam θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        norm_unitCircleParam, mul_one]
      exact hr.2
    dsimp only [g] at hz
    by_cases hrz1 : rz = 1
    · rw [ite_eq_left hrz1] at hz
      exact hc₁_notMem ⟨_, hmem_p, hz.symm⟩
    · rw [ite_eq_right hrz1] at hz
      have hrz_lt : rz < 1 := lt_of_le_of_ne (hr_bounds z).2 hrz1
      have hrz_nn : 0 ≤ rz := (hr_bounds z).1
      split_ifs at hz
      · have hmem_z : (rz : ℂ) * ζ₁ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrz_nn,
            norm_unitCircleParam, mul_one]; exact hrz_lt
        have heq := hu_inj hmem_z hmem_p hz
        have hreq : rz = r := by
          have hn := congrArg norm heq
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hrz_nn,
            Real.norm_of_nonneg hr.1.le, norm_unitCircleParam, norm_unitCircleParam,
            mul_one, mul_one] at hn
          exact hn
        rw [hreq] at heq
        exact hne1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.1.ne') heq.symm)
      · have hmem_z : (rz : ℂ) * η₁ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrz_nn,
            norm_unitCircleParam, mul_one]; exact hrz_lt
        have heq := hu_inj hmem_z hmem_p hz
        have hreq : rz = r := by
          have hn := congrArg norm heq
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hrz_nn,
            Real.norm_of_nonneg hr.1.le, norm_unitCircleParam, norm_unitCircleParam,
            mul_one, mul_one] at hn
          exact hn
        rw [hreq] at heq
        exact hne2 (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.1.ne') heq.symm)
  have hparam_ne_of_Ioo : ∀ {a b θ : ℝ}, a < θ → θ < b → b - a ≤ 2 * π →
      unitCircleParam θ ≠ unitCircleParam a ∧ unitCircleParam θ ≠ unitCircleParam b := by
    intro a b θ h1 h2 hlen
    have haux : ∀ x y : ℝ, 0 < y - x → y - x < 2 * π →
        unitCircleParam y ≠ unitCircleParam x := by
      intro x y hpos hlt heq
      have hexp : Complex.exp (((y - x : ℝ) : ℂ) * I) = 1 := by
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
        simpa [unitCircleParam_def, mul_comm] using heq
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
      have hdiff : y - x = (m : ℝ) * (2 * π) := by
        have h1' : (((y - x : ℝ) : ℂ) * I) = (((m : ℝ) * (2 * π) : ℝ) : ℂ) * I := by
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc, mul_left_comm, mul_comm]
            using hm
        exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1')
      have hm1 : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.two_pi_pos]
      have hm2 : (m : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
      have hi1 : (0 : ℤ) < m := by exact_mod_cast hm1
      have hi2 : m < 1 := by exact_mod_cast hm2
      omega
    exact ⟨haux a θ (by linarith) (by linarith), (haux θ b (by linarith) (by linarith)).symm⟩
  have huS_pos_sub_compl : u '' S_pos ⊆ J₁ᶜ := by
    rintro _ ⟨_, ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩, rfl⟩
    have hne := hparam_ne_of_Ioo hθ.1 hθ.2 (by linarith)
    exact hdisj_ray r θ hr hne.1 hne.2
  have huS_neg_sub_compl : u '' S_neg ⊆ J₁ᶜ := by
    rintro _ ⟨_, ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩, rfl⟩
    have hne := hparam_ne_of_Ioo hθ.1 hθ.2 (by linarith)
    have h2pi : unitCircleParam (θ₁ + 2 * π) = ζ₁ := unitCircleParam_add_two_pi θ₁
    rw [h2pi] at hne
    exact hdisj_ray r θ hr hne.2 hne.1
  -- Every point of `(u '' ball 0 1) \ J₁` lies in `u '' S_pos ∪ u '' S_neg`.
  have hcover_sdiff : (u '' ball (0 : ℂ) 1) \ J₁ ⊆ u '' S_pos ∪ u '' S_neg := by
    rintro y ⟨⟨w, hw_ball, rfl⟩, hnotJ⟩
    have hw_ne0 : w ≠ 0 := by
      rintro rfl
      exact hnotJ ⟨1, by simp [g]⟩
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne0
    have hw_norm_lt1 : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw_ball
    let α₀ : ℝ := Complex.arg w
    have hw_polar : (‖w‖ : ℂ) * unitCircleParam α₀ = w := by
      simpa [unitCircleParam_def, α₀, mul_comm] using Complex.norm_mul_exp_arg_mul_I w
    let k : ℤ := ⌊(α₀ - θ₁) / (2 * π)⌋
    let θ : ℝ := α₀ - (k : ℝ) * (2 * π)
    have hθ_ge : θ₁ ≤ θ := by
      have h1 : (k : ℝ) ≤ (α₀ - θ₁) / (2 * π) := Int.floor_le _
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      dsimp only [θ]; linarith
    have hθ_lt : θ < θ₁ + 2 * π := by
      have h2 : (α₀ - θ₁) / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      rw [div_lt_iff₀ Real.two_pi_pos] at h2
      dsimp only [θ]; linarith
    have hparam_θ : unitCircleParam θ = unitCircleParam α₀ := by
      dsimp only [θ]
      simp only [unitCircleParam_def, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
      have h1 : Complex.exp (I * (((k : ℝ) * (2 * π) : ℝ) : ℂ)) = 1 := by
        rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩
      rw [h1, div_one]
    have hw_eq : pol (‖w‖, θ) = w := by dsimp only [pol]; rw [hparam_θ, hw_polar]
    have hθ_ne_θ₁ : θ ≠ θ₁ := by
      intro hθ_eq
      obtain ⟨z0, hr_eq, him_nn⟩ := (exists_circle_of_r hw_norm_pos hw_norm_lt1).1
      have hw_z : (‖w‖ : ℂ) * ζ₁ = w := by
        calc (‖w‖ : ℂ) * ζ₁ = pol (‖w‖, θ) := by simp [pol, ζ₁, hθ_eq]
          _ = w := hw_eq
      have hgz0 : g z0 = u w := by
        dsimp only [g]
        rw [hr_eq, ite_eq_right hw_norm_lt1.ne, ite_eq_left him_nn, hw_z]
      exact hnotJ ⟨z0, hgz0⟩
    have hθ_ne_Φ : θ ≠ Φ θ₁ := by
      intro hθ_eq
      obtain ⟨z0, hr_eq, him_neg⟩ := (exists_circle_of_r hw_norm_pos hw_norm_lt1).2
      have hw_z : (‖w‖ : ℂ) * η₁ = w := by
        calc (‖w‖ : ℂ) * η₁ = pol (‖w‖, θ) := by simp [pol, η₁, hθ_eq]
          _ = w := hw_eq
      have hgz0 : g z0 = u w := by
        dsimp only [g]
        rw [hr_eq, ite_eq_right hw_norm_lt1.ne, ite_eq_right (not_le.mpr him_neg), hw_z]
      exact hnotJ ⟨z0, hgz0⟩
    rcases lt_or_gt_of_ne hθ_ne_Φ with hlt | hgt
    · exact Or.inl ⟨w, ⟨(‖w‖, θ),
        ⟨⟨hw_norm_pos, hw_norm_lt1⟩, lt_of_le_of_ne hθ_ge hθ_ne_θ₁.symm, hlt⟩, hw_eq⟩, rfl⟩
    · exact Or.inr ⟨w, ⟨(‖w‖, θ), ⟨⟨hw_norm_pos, hw_norm_lt1⟩, hgt, hθ_lt⟩, hw_eq⟩, rfl⟩
  -- Jordan curve separation: `U_in = filledHull J₁ \ J₁` and `U_out = (filledHull J₁)ᶜ`.
  let U_in : Set ℂ := TauCeti.filledHull J₁ \ J₁
  let U_out : Set ℂ := (TauCeti.filledHull J₁)ᶜ
  have hsplit : ∀ S : Set ℂ, IsConnected S → S ⊆ J₁ᶜ → S ⊆ U_in ∨ S ⊆ U_out := by
    intro S hS hSc
    obtain ⟨x, hx⟩ := hS.nonempty
    have hcomp := hS.isPreconnected.subset_connectedComponentIn hx hSc
    rcases hJ₁.connectedComponentIn_eq_filledHull_sdiff_or_compl (hSc hx) with h | h
    · exact Or.inl (hcomp.trans (le_of_eq h))
    · exact Or.inr (hcomp.trans (le_of_eq h))
  have huS_pos_conn : IsConnected (u '' S_pos) :=
    hS_pos_conn.image u (hu_bdd.1.continuousOn.mono hS_pos_sub)
  have huS_neg_conn : IsConnected (u '' S_neg) :=
    hS_neg_conn.image u (hu_bdd.1.continuousOn.mono hS_neg_sub)
  -- `u 0 ∈ J₁ = frontier U_in = frontier U_out`, and `u '' ball 0 1` is an open nbhd of `u 0`.
  have hu0_J₁ : u 0 ∈ J₁ := ⟨1, by simp [g]⟩
  have hV_open : IsOpen (u '' ball (0 : ℂ) 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hu_bdd.1 hu_inj
  have hV_nhds : u '' ball (0 : ℂ) 1 ∈ 𝓝 (u 0) :=
    hV_open.mem_nhds ⟨0, mem_ball_self one_pos, rfl⟩
  have hmeet_in : ((u '' ball (0 : ℂ) 1) ∩ U_in).Nonempty := by
    have hcl : u 0 ∈ closure U_in := by
      rw [hJ₁.closure_filledHull_sdiff]; exact TauCeti.subset_filledHull hu0_J₁
    exact mem_closure_iff_nhds.mp hcl _ hV_nhds
  have hmeet_out : ((u '' ball (0 : ℂ) 1) ∩ U_out).Nonempty := by
    have hcl : u 0 ∈ closure U_out := by
      have hf : u 0 ∈ frontier U_out := by
        dsimp only [U_out]; rw [frontier_compl, hJ₁.frontier_filledHull]; exact hu0_J₁
      exact hf.1
    exact mem_closure_iff_nhds.mp hcl _ hV_nhds
  have hc₂_cl_S_pos : c₂ ∈ closure (u '' S_pos) := by
    refine mem_closure_of_tendsto hrad_ζ₂ ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact ⟨(r : ℂ) * ζ₂, ⟨(r, θ₂), ⟨hr, hord1, hord2⟩, rfl⟩, rfl⟩
  have hc₂_cl_S_neg : c₂ ∈ closure (u '' S_neg) := by
    refine mem_closure_of_tendsto hrad_η₂ ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact ⟨(r : ℂ) * η₂, ⟨(r, Φ θ₂), ⟨hr, hord3, hord4⟩, rfl⟩, rfl⟩
  -- Hence `c₂ ∈ closure U_in ∩ closure U_out = J₁`.
  have hc₂_in_J₁ : c₂ ∈ J₁ := by
    have hdisj_io : Disjoint U_in U_out := disjoint_compl_right.mono_left sdiff_subset
    have hc₂_both : c₂ ∈ closure U_in ∧ c₂ ∈ closure U_out := by
      rcases hsplit (u '' S_pos) huS_pos_conn huS_pos_sub_compl with h1 | h1 <;>
        rcases hsplit (u '' S_neg) huS_neg_conn huS_neg_sub_compl with h2 | h2
      · exfalso
        obtain ⟨y, hyV, hy_out⟩ := hmeet_out
        have hy_notJ : y ∉ J₁ := fun hyJ ↦ hy_out (TauCeti.subset_filledHull hyJ)
        rcases hcover_sdiff ⟨hyV, hy_notJ⟩ with hy | hy
        · exact hdisj_io.le_bot ⟨h1 hy, hy_out⟩
        · exact hdisj_io.le_bot ⟨h2 hy, hy_out⟩
      · exact ⟨closure_mono h1 hc₂_cl_S_pos, closure_mono h2 hc₂_cl_S_neg⟩
      · exact ⟨closure_mono h2 hc₂_cl_S_neg, closure_mono h1 hc₂_cl_S_pos⟩
      · exfalso
        obtain ⟨y, hyV, hy_in⟩ := hmeet_in
        rcases hcover_sdiff ⟨hyV, hy_in.2⟩ with hy | hy
        · exact hdisj_io.le_bot ⟨hy_in, h1 hy⟩
        · exact hdisj_io.le_bot ⟨hy_in, h2 hy⟩
    have hcl_in : c₂ ∈ TauCeti.filledHull J₁ := by
      simpa [U_in, hJ₁.closure_filledHull_sdiff] using hc₂_both.1
    have hcl_out : c₂ ∉ TauCeti.filledHull J₁ \ J₁ := by
      simpa [U_out, hJ₁.closure_compl_filledHull] using hc₂_both.2
    by_contra hnotJ
    exact hcl_out ⟨hcl_in, hnotJ⟩
  -- Since `c₂ ∈ J₁` and `c₂ ∉ u '' ball 0 1`, we must have `c₂ = c₁`, contradicting `hc₂_ne`.
  obtain ⟨z, hz⟩ := hc₂_in_J₁
  set rz : ℝ := (1 - (z : ℂ).re) / 2
  dsimp only [g] at hz
  by_cases hrz1 : rz = 1
  · rw [ite_eq_left hrz1] at hz
    exact hc₂_ne hz.symm
  · rw [ite_eq_right hrz1] at hz
    have hrz_lt : rz < 1 := lt_of_le_of_ne (hr_bounds z).2 hrz1
    have hrz_nn : 0 ≤ rz := (hr_bounds z).1
    split_ifs at hz
    · exact hc₂_notMem ⟨(rz : ℂ) * ζ₁, by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrz_nn,
          norm_unitCircleParam, mul_one]; exact hrz_lt, hz⟩
    · exact hc₂_notMem ⟨(rz : ℂ) * η₁, by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrz_nn,
          norm_unitCircleParam, mul_one]; exact hrz_lt, hz⟩

end BoundaryRigidity

end PaperLib.Dynamics
