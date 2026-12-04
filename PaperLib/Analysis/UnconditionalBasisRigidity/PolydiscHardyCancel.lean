/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Complemented Convex Non-Embedding and Finite-Dimensional TVS Cancellation

This module provides two structural results used in the Albiac–Ansorena–Wojtaszczyk direct-sum
splitting proof for `PolydiscHardy p d × Y`:

1. **No infinite-dimensional complemented convex subspace in `ℓ^r`-dominated spaces**
   (`moduleFinite_of_complemented_convex_in_lr_basis`): inside a quasi-normed space with an
   `ℓ^r`-dominated (`0 < r < 1`) normalized quasi-unconditional basis, any complemented subspace
   satisfying a uniform finite-sum triangle inequality is finite-dimensional.
2. **Finite-dimensional TVS cancellation** (`exists_continuousLinearEquiv_of_prod_field`,
   `exists_continuousLinearEquiv_of_prod_fin`,
   `exists_continuousLinearEquiv_of_prod_finiteDimensional`): for any topological vector spaces
   `U, V` over `𝕜`, `U × F₁ ≃L[𝕜] V × F₂` with `finrank 𝕜 F₁ = finrank 𝕜 F₂`
   implies `U ≃L[𝕜] V`.
-/

noncomputable section

open Filter Set Topology

namespace PolydiscHardyCancel

public section

/-! ### Section 1: No Infinite-Dimensional Complemented Convex Subspace -/

/-- If `f` sums unconditionally to `x` in a quasi-normed space `(E, KE)` and all finite partial
sums have norm at most `M`, then `‖x‖ ≤ KE * M`. -/
theorem norm_le_of_hasSum_quasi {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Norm E] [UniformSpace E] [Bornology E]
    {KE : ℝ} (hE : NormedSpace.IsQuasiNormedSpace 𝕜 E KE)
    {f : ℕ → E} {x : E} (hf : HasSum f x) {M : ℝ}
    (hM : ∀ F : Finset ℕ, ‖∑ n ∈ F, f n‖ ≤ M) :
    ‖x‖ ≤ KE * M := by
  have hKE_pos : 0 < KE := zero_lt_one.trans_le hE.one_le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have htend : Tendsto (fun F : Finset ℕ ↦ ‖(∑ n ∈ F, f n) - x‖) atTop (𝓝 0) :=
    hE.tendsto_iff_norm_sub_tendsto.mp hf
  have hlt := (Metric.tendsto_atTop.mp htend (ε / KE) (div_pos hε hKE_pos))
  obtain ⟨F, hF⟩ := hlt
  have hdist : ‖(∑ n ∈ F, f n) - x‖ < ε / KE := by
    have h1 := hF F Finset.Subset.rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hE.norm_nonneg _)] at h1
  have hsub : ‖x - ∑ n ∈ F, f n‖ = ‖(∑ n ∈ F, f n) - x‖ := by
    rw [← hE.norm_neg, neg_sub]
  have hdecomp : x = (x - ∑ n ∈ F, f n) + ∑ n ∈ F, f n := by abel
  calc
    ‖x‖ = ‖(x - ∑ n ∈ F, f n) + ∑ n ∈ F, f n‖ := by rw [← hdecomp]
    _ ≤ KE * (‖x - ∑ n ∈ F, f n‖ + ‖∑ n ∈ F, f n‖) := hE.norm_add_le _ _
    _ ≤ KE * (ε / KE + M) := by
      rw [hsub]
      exact mul_le_mul_of_nonneg_left (add_le_add hdist.le (hM F)) hKE_pos.le
    _ = KE * M + ε := by field_simp [hKE_pos.ne']; ring

/-- In a quasi-normed space `E` admitting an `ℓ^r`-dominated (`0 < r < 1`) normalized
quasi-unconditional basis `(e, ee)`, every complemented subspace `N` satisfying a uniform
finite-sum triangle inequality (`‖∑ k, u k‖ ≤ C_N * ∑ k, ‖u k‖`) is finite-dimensional. -/
theorem moduleFinite_of_complemented_convex_in_lr_basis
    {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Norm E] [UniformSpace E] [Bornology E]
    {KE : ℝ} (hE : NormedSpace.IsQuasiNormedSpace 𝕜 E KE)
    {e : ℕ → E} {ee : ℕ → (E →L[𝕜] 𝕜)}
    (he_norm : NormedSpace.IsNormalizedQuasiUnconditionalBasis e ee)
    {r C_r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hCr : 0 < C_r)
    (hlr : ∀ (F : Finset ℕ) (a : ℕ → 𝕜),
      (∑ n ∈ F, ‖a n‖ ^ r) ^ (1 / r) ≤ C_r * ‖∑ n ∈ F, a n • e n‖)
    (N : Submodule 𝕜 E) (P : E →L[𝕜] N) (hP : ∀ x : N, P x = x)
    {C_N : ℝ} (hCN : 0 < C_N)
    (hconv : ∀ (m : ℕ) (u : Fin m → N),
      ‖∑ k : Fin m, (u k : E)‖ ≤ C_N * ∑ k : Fin m, ‖(u k : E)‖) :
    Module.Finite 𝕜 N := by
  classical
  have hKE_pos : 0 < KE := zero_lt_one.trans_le hE.one_le
  obtain ⟨he_ub, he_n⟩ := (NormedSpace.isNormalizedQuasiUnconditionalBasis_iff e ee).mp he_norm
  obtain ⟨_, he_hasSum, Ke, hKe1, hKe⟩ :=
    (NormedSpace.isQuasiUnconditionalBasis_iff e ee).mp he_ub
  have hKe_pos : 0 < Ke := zero_lt_one.trans_le hKe1
  let P' : E →L[𝕜] E := N.subtypeL.comp P
  obtain ⟨C_P, hCP_pos, hCP_bd⟩ := hE.exists_pos_hasQuasiOpBound hE P'
  obtain ⟨_, hCP⟩ := (NormedSpace.hasQuasiOpBound_iff P' C_P).mp hCP_bd
  have hP'_norm : ∀ x : E, ‖(P x : E)‖ ≤ C_P * ‖x‖ := fun x ↦ hCP x
  have hconv_finset : ∀ (F : Finset ℕ) (u : ℕ → N),
      ‖∑ n ∈ F, (u n : E)‖ ≤ C_N * ∑ n ∈ F, ‖(u n : E)‖ := fun F u ↦ by
    let eqv := F.equivFin
    have h1 : (∑ n ∈ F, (u n : E)) = ∑ k : Fin F.card, (u (eqv.symm k) : E) := by
      rw [← Finset.sum_coe_sort F (fun n ↦ (u n : E))]
      exact Fintype.sum_equiv eqv _ _ fun x ↦ by simp
    have h2 : (∑ n ∈ F, ‖(u n : E)‖) = ∑ k : Fin F.card, ‖(u (eqv.symm k) : E)‖ := by
      rw [← Finset.sum_coe_sort F (fun n ↦ ‖(u n : E)‖)]
      exact Fintype.sum_equiv eqv _ _ fun x ↦ by simp
    rw [h1, h2]
    exact hconv F.card (fun k ↦ u (eqv.symm k))
  -- ℓ^r domination on basis coefficients
  have hcoeff_r : ∀ (x : E) (F : Finset ℕ),
      ∑ n ∈ F, ‖ee n x‖ ^ r ≤ (C_r * Ke * ‖x‖) ^ r := fun x F ↦ by
    have h1 : (∑ n ∈ F, ‖ee n x‖ ^ r) ^ (1 / r) ≤ C_r * Ke * ‖x‖ := by
      have h2 := hlr F (fun n ↦ ee n x)
      have h3 : ‖∑ n ∈ F, ee n x • e n‖ ≤ Ke * ‖x‖ := by
        have hrew : (∑ n ∈ F, ee n x • e n) = ∑ n ∈ F, ((1 : 𝕜) * ee n x) • e n := by
          simp_rw [one_mul]
        rw [hrew]
        exact hKe x F (fun _ ↦ 1) (fun _ _ ↦ by simp)
      calc
        (∑ n ∈ F, ‖ee n x‖ ^ r) ^ (1 / r) ≤ C_r * ‖∑ n ∈ F, ee n x • e n‖ := h2
        _ ≤ C_r * (Ke * ‖x‖) := mul_le_mul_of_nonneg_left h3 hCr.le
        _ = C_r * Ke * ‖x‖ := by ring
    have hsum_nn : 0 ≤ ∑ n ∈ F, ‖ee n x‖ ^ r :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hrhs_nn : 0 ≤ C_r * Ke * ‖x‖ := mul_nonneg (by positivity) (hE.norm_nonneg x)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) h1 hr0.le
    rwa [← Real.rpow_mul hsum_nn, one_div_mul_cancel hr0.ne', Real.rpow_one] at hpow
  have hcoeff_pt : ∀ (x : E) (n : ℕ), ‖ee n x‖ ≤ C_r * Ke * ‖x‖ := fun x n ↦ by
    have h1 := hcoeff_r x {n}
    rw [Finset.sum_singleton] at h1
    exact (Real.rpow_le_rpow_iff (norm_nonneg _)
      (mul_nonneg (by positivity) (hE.norm_nonneg x)) hr0).mp h1
  -- Key sup-norm domination on N: if ∀ n, ‖ee n x‖ ≤ S then ‖x‖ ≤ C_sup * S
  let C_sup : ℝ := max 1 ((KE * C_N * C_P * (C_r * Ke) ^ r) ^ (1 / (1 - r)))
  have hCsup_ge1 : 1 ≤ C_sup := le_max_left _ _
  have hCsup_pos : 0 < C_sup := zero_lt_one.trans_le hCsup_ge1
  have hsup_dom : ∀ (x : N) (S : ℝ), 0 ≤ S → (∀ n : ℕ, ‖ee n (x : E)‖ ≤ S) →
      ‖(x : E)‖ ≤ C_sup * S := by
    intro x S hS hle
    by_cases hx0 : (x : E) = 0
    · rw [hx0, hE.norm_zero]; exact mul_nonneg hCsup_pos.le hS
    have hx_pos : 0 < ‖(x : E)‖ :=
      lt_of_le_of_ne (hE.norm_nonneg _) (Ne.symm (mt (hE.norm_eq_zero _).mp hx0))
    have hsum_P : HasSum (fun n ↦ ee n (x : E) • (P (e n) : E)) (x : E) := by
      have h1 := (he_hasSum (x : E)).map P'.toLinearMap P'.continuous
      have hPx : P' (x : E) = (x : E) := by
        change (P x : E) = (x : E); rw [hP x]
      change HasSum (fun n ↦ P' (ee n (x : E) • e n)) (P' (x : E)) at h1
      rw [hPx] at h1
      exact h1.congr_fun fun n ↦ by
        rw [map_smul]; rfl
    have hpartial : ∀ F : Finset ℕ,
        ‖∑ n ∈ F, ee n (x : E) • (P (e n) : E)‖ ≤
          C_N * C_P * S ^ (1 - r) * (C_r * Ke * ‖(x : E)‖) ^ r := fun F ↦ by
      have h1 := hconv_finset F (fun n ↦ ee n (x : E) • P (e n))
      have h2 : ∑ n ∈ F, ‖ee n (x : E) • (P (e n) : E)‖ ≤
          C_P * ∑ n ∈ F, ‖ee n (x : E)‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [hE.norm_smul]
        have hPn : ‖(P (e n) : E)‖ ≤ C_P := by
          simpa [he_n n] using hP'_norm (e n)
        calc
          ‖ee n (x : E)‖ * ‖(P (e n) : E)‖ ≤ ‖ee n (x : E)‖ * C_P :=
            mul_le_mul_of_nonneg_left hPn (norm_nonneg _)
          _ = C_P * ‖ee n (x : E)‖ := mul_comm _ _
      have h3 : ∑ n ∈ F, ‖ee n (x : E)‖ ≤
          S ^ (1 - r) * ∑ n ∈ F, ‖ee n (x : E)‖ ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        by_cases h0 : ‖ee n (x : E)‖ = 0
        · rw [h0, Real.zero_rpow hr0.ne', mul_zero]
        · have hpos : 0 < ‖ee n (x : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          calc
            ‖ee n (x : E)‖ = ‖ee n (x : E)‖ ^ (1 - r) * ‖ee n (x : E)‖ ^ r := by
              rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
            _ ≤ S ^ (1 - r) * ‖ee n (x : E)‖ ^ r :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (norm_nonneg _) (hle n) (by linarith))
                (Real.rpow_nonneg (norm_nonneg _) _)
      calc
        ‖∑ n ∈ F, ee n (x : E) • (P (e n) : E)‖
            ≤ C_N * ∑ n ∈ F, ‖ee n (x : E) • (P (e n) : E)‖ := h1
        _ ≤ C_N * (C_P * ∑ n ∈ F, ‖ee n (x : E)‖) := mul_le_mul_of_nonneg_left h2 hCN.le
        _ ≤ C_N * (C_P * (S ^ (1 - r) * (C_r * Ke * ‖(x : E)‖) ^ r)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCP_pos.le) hCN.le
          exact h3.trans (mul_le_mul_of_nonneg_left (hcoeff_r (x : E) F)
            (Real.rpow_nonneg hS _))
        _ = C_N * C_P * S ^ (1 - r) * (C_r * Ke * ‖(x : E)‖) ^ r := by ring
    have hx_le := norm_le_of_hasSum_quasi hE hsum_P hpartial
    rw [Real.mul_rpow (by positivity) hx_pos.le] at hx_le
    have hpow_le : ‖(x : E)‖ ^ (1 - r) ≤
        (KE * C_N * C_P * (C_r * Ke) ^ r) * S ^ (1 - r) := by
      have hmul : ‖(x : E)‖ ^ (1 - r) * ‖(x : E)‖ ^ r ≤
          ((KE * C_N * C_P * (C_r * Ke) ^ r) * S ^ (1 - r)) * ‖(x : E)‖ ^ r := by
        rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
        calc
          ‖(x : E)‖ ≤ KE * (C_N * C_P * S ^ (1 - r) *
              ((C_r * Ke) ^ r * ‖(x : E)‖ ^ r)) := hx_le
          _ = ((KE * C_N * C_P * (C_r * Ke) ^ r) * S ^ (1 - r)) * ‖(x : E)‖ ^ r := by ring
      exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hx_pos r)
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have hC0_nn : 0 ≤ KE * C_N * C_P * (C_r * Ke) ^ r := by positivity
    have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) hpow_le (inv_nonneg.mpr h1mr.le)
    rw [← Real.rpow_mul hx_pos.le, mul_inv_cancel₀ h1mr.ne', Real.rpow_one,
      Real.mul_rpow hC0_nn (Real.rpow_nonneg hS _),
      ← Real.rpow_mul hS, mul_inv_cancel₀ h1mr.ne', Real.rpow_one, ← one_div] at hfinal
    exact hfinal.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hS)
  -- Coordinate tail decay for every vector x : E
  have hcoeff_tendsto : ∀ (x : E) (δ : ℝ),
      0 < δ → ∃ L : ℕ, ∀ n ≥ L, ‖ee n x‖ ≤ δ := by
    intro x δ hδ
    have hsum : Summable fun n ↦ ‖ee n x‖ ^ r :=
      summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (hcoeff_r x)
    have htend := hsum.tendsto_atTop_zero
    have hev := (Metric.tendsto_atTop.mp htend (δ ^ r) (Real.rpow_pos_of_pos hδ r))
    obtain ⟨L, hL⟩ := hev
    refine ⟨L, fun n hn ↦ ?_⟩
    have h1 := hL n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at h1
    exact ((Real.rpow_le_rpow_iff (norm_nonneg _) hδ.le hr0).mp h1.le)
  -- Proof by contradiction using a gliding hump of length m
  by_contra hinf
  set m : ℕ := Nat.ceil (4 * C_sup * (C_r * Ke * C_sup * (C_r * Ke + 1))) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set δ : ℝ := 1 / (4 * (m : ℝ) * C_sup)
  have hδ_pos : 0 < δ := by positivity
  -- Inductive step: given threshold L, pick unit x ∈ N vanishing below L, peak n ≥ L, next L'
  have hstep : ∀ L : ℕ, ∃ (x : N) (n L' : ℕ),
      L ≤ n ∧ n < L' ∧ ‖(x : E)‖ = 1 ∧ (∀ i < L, ee i (x : E) = 0) ∧
      1 / (2 * C_sup) < ‖ee n (x : E)‖ ∧ (∀ i ≥ L', ‖ee i (x : E)‖ ≤ δ) := by
    intro L
    let φ : N →ₗ[𝕜] (Fin L → 𝕜) :=
      { toFun := fun x i ↦ ee i.1 (x : E)
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun c x ↦ by ext i; simp }
    have hnot_inj : ¬ Function.Injective φ := fun hinj ↦
      hinf (Module.Finite.of_injective φ hinj)
    have hker_ne : LinearMap.ker φ ≠ ⊥ := mt LinearMap.ker_eq_bot.mp hnot_inj
    obtain ⟨x₀, hx₀_ker, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hx₀E_ne : (x₀ : E) ≠ 0 := fun h ↦ hx₀_ne (Subtype.ext h)
    have hx₀_pos : 0 < ‖(x₀ : E)‖ :=
      lt_of_le_of_ne (hE.norm_nonneg _) (Ne.symm (mt (hE.norm_eq_zero _).mp hx₀E_ne))
    let x : N := ((‖(x₀ : E)‖⁻¹ : ℝ) : 𝕜) • x₀
    have hx_norm : ‖(x : E)‖ = 1 := by
      change ‖((‖(x₀ : E)‖⁻¹ : ℝ) : 𝕜) • (x₀ : E)‖ = 1
      rw [hE.norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hx₀_pos),
        inv_mul_cancel₀ hx₀_pos.ne']
    have hx_van : ∀ i < L, ee i (x : E) = 0 := fun i hi ↦ by
      have h0 : ee i (x₀ : E) = 0 := congrFun hx₀_ker ⟨i, hi⟩
      change ee i (((‖(x₀ : E)‖⁻¹ : ℝ) : 𝕜) • (x₀ : E)) = 0
      rw [map_smul, h0, smul_zero]
    have hpeak : ∃ n : ℕ, 1 / (2 * C_sup) < ‖ee n (x : E)‖ := by
      by_contra hall
      push Not at hall
      have h1 := hsup_dom x (1 / (2 * C_sup)) (by positivity) hall
      rw [hx_norm] at h1
      have h2 : C_sup * (1 / (2 * C_sup)) = 1 / 2 := by field_simp [hCsup_pos.ne']
      linarith
    obtain ⟨n, hn_gt⟩ := hpeak
    have hLn : L ≤ n := by
      by_contra hlt
      push Not at hlt
      rw [hx_van n hlt, norm_zero] at hn_gt
      have hpos : (0 : ℝ) < 1 / (2 * C_sup) := by positivity
      linarith
    obtain ⟨L₀, hL₀⟩ := hcoeff_tendsto (x : E) δ hδ_pos
    refine ⟨x, n, max (n + 1) L₀, hLn, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _),
      hx_norm, hx_van, hn_gt, fun i hi ↦ hL₀ i ((le_max_right _ _).trans hi)⟩
  -- Build strictly increasing thresholds L_0 < L_1 < ... and vectors x_k, peaks n_k
  let stepData : ℕ → Σ' (_ : ℕ), N × ℕ × ℕ := fun k ↦
    Nat.recOn k
      ⟨0, Classical.choose (hstep 0), Classical.choose (Classical.choose_spec (hstep 0)),
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep 0)))⟩
      fun _ prev ↦
        let L := prev.2.2.2
        ⟨L, Classical.choose (hstep L), Classical.choose (Classical.choose_spec (hstep L)),
          Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep L)))⟩
  let L : ℕ → ℕ := fun k ↦ (stepData k).1
  let x : ℕ → N := fun k ↦ (stepData k).2.1
  let n : ℕ → ℕ := fun k ↦ (stepData k).2.2.1
  let Lnext : ℕ → ℕ := fun k ↦ (stepData k).2.2.2
  have hL_succ : ∀ k : ℕ, L (k + 1) = Lnext k := fun _ ↦ rfl
  have hspec : ∀ k : ℕ,
      L k ≤ n k ∧ n k < L (k + 1) ∧ ‖(x k : E)‖ = 1 ∧
      (∀ i < L k, ee i (x k : E) = 0) ∧
      1 / (2 * C_sup) < ‖ee (n k) (x k : E)‖ ∧
      (∀ i ≥ L (k + 1), ‖ee i (x k : E)‖ ≤ δ) := by
    intro k
    cases k with
    | zero => exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep 0)))
    | succ k =>
      exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep (Lnext k))))
  have hL_strict : StrictMono L := strictMono_nat_of_lt_succ fun k ↦
    lt_of_le_of_lt (hspec k).1 (hspec k).2.1
  have hn_strict : StrictMono n := fun j k hjk ↦ by
    calc
      n j < L (j + 1) := (hspec j).2.1
      _ ≤ L k := hL_strict.monotone hjk
      _ ≤ n k := (hspec k).1
  -- Form the sum v = ∑_{k < m} x_k ∈ N
  let v : N := ∑ k : Fin m, x k.1
  -- Upper bound on sup_i ‖ee i v‖ → upper bound on ‖v‖
  have hv_coord : ∀ i : ℕ, ‖ee i (v : E)‖ ≤ C_r * Ke + 1 := by
    intro i
    have hv_eq : ee i (v : E) = ∑ k : Fin m, ee i (x k.1 : E) := by
      have h1 : (v : E) = ∑ k : Fin m, (x k.1 : E) := Submodule.coe_sum _ _ _
      rw [h1, map_sum]
    rw [hv_eq]
    have htri : ‖∑ k : Fin m, ee i (x k.1 : E)‖ ≤ ∑ k : Fin m, ‖ee i (x k.1 : E)‖ :=
      norm_sum_le _ _
    have huniq : ∀ j k : Fin m, (L j.1 ≤ i ∧ i < L (j.1 + 1)) →
        (L k.1 ≤ i ∧ i < L (k.1 + 1)) → j = k := fun j k hj hk ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : L (j.1 + 1) ≤ L k.1 := hL_strict.monotone hlt
        omega
      · have hle : L (k.1 + 1) ≤ L j.1 := hL_strict.monotone hgt
        omega
    by_cases hex : ∃ k₀ : Fin m, L k₀.1 ≤ i ∧ i < L (k₀.1 + 1)
    · obtain ⟨k₀, hk₀⟩ := hex
      have hsplit : ∑ k : Fin m, ‖ee i (x k.1 : E)‖ =
          ‖ee i (x k₀.1 : E)‖ + ∑ k ∈ Finset.univ.erase k₀, ‖ee i (x k.1 : E)‖ :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ k₀)).symm
      have h1 : ‖ee i (x k₀.1 : E)‖ ≤ C_r * Ke := by
        simpa [(hspec k₀.1).2.2.1] using hcoeff_pt (x k₀.1 : E) i
      have h2 : ∑ k ∈ Finset.univ.erase k₀, ‖ee i (x k.1 : E)‖ ≤ (m : ℝ) * δ := by
        calc
          ∑ k ∈ Finset.univ.erase k₀, ‖ee i (x k.1 : E)‖
              ≤ ∑ _k ∈ Finset.univ.erase k₀, δ := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
                by_cases hiL : i < L k.1
                · rw [(hspec k.1).2.2.2.1 i hiL, norm_zero]; exact hδ_pos.le
                · push Not at hiL
                  have hiR : L (k.1 + 1) ≤ i := by
                    by_contra hlt; push Not at hlt
                    exact hne (huniq k k₀ ⟨hiL, hlt⟩ hk₀)
                  exact (hspec k.1).2.2.2.2.2 i hiR
          _ ≤ ∑ _k : Fin m, δ :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  (fun _ _ _ ↦ hδ_pos.le)
          _ = (m : ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
      have hmδ : (m : ℝ) * δ ≤ 1 := by
        dsimp only [δ]
        have h1' : (m : ℝ) * (1 / (4 * (m : ℝ) * C_sup)) = 1 / (4 * C_sup) := by
          field_simp [hm_cast_pos.ne', hCsup_pos.ne']
        rw [h1']
        exact (div_le_one (by positivity)).mpr (by linarith)
      linarith
    · push Not at hex
      have hall : ∀ k : Fin m, ‖ee i (x k.1 : E)‖ ≤ δ := fun k ↦ by
        by_cases hiL : i < L k.1
        · rw [(hspec k.1).2.2.2.1 i hiL, norm_zero]; exact hδ_pos.le
        · push Not at hiL
          exact (hspec k.1).2.2.2.2.2 i (hex k hiL)
      have h2 : ∑ k : Fin m, ‖ee i (x k.1 : E)‖ ≤ (m : ℝ) * δ := by
        calc
          ∑ k : Fin m, ‖ee i (x k.1 : E)‖ ≤ ∑ _k : Fin m, δ :=
            Finset.sum_le_sum fun k _ ↦ hall k
          _ = (m : ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
      have hmδ : (m : ℝ) * δ ≤ 1 := by
        dsimp only [δ]
        have h1' : (m : ℝ) * (1 / (4 * (m : ℝ) * C_sup)) = 1 / (4 * C_sup) := by
          field_simp [hm_cast_pos.ne', hCsup_pos.ne']
        rw [h1']
        exact (div_le_one (by positivity)).mpr (by linarith)
      have hCrKe_nn : 0 ≤ C_r * Ke := by positivity
      linarith
  have hv_upper : ‖(v : E)‖ ≤ C_sup * (C_r * Ke + 1) :=
    hsup_dom v (C_r * Ke + 1) (by positivity) hv_coord
  -- Lower bound on ‖ee (n k) v‖ for each k < m
  have hv_peak : ∀ k : Fin m, 1 / (4 * C_sup) ≤ ‖ee (n k.1) (v : E)‖ := by
    intro k
    have hv_eq : ee (n k.1) (v : E) =
        ee (n k.1) (x k.1 : E) + ∑ j ∈ Finset.univ.erase k, ee (n k.1) (x j.1 : E) := by
      have h1 : (v : E) = ∑ j : Fin m, (x j.1 : E) := Submodule.coe_sum _ _ _
      rw [h1, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hoff :
        ‖∑ j ∈ Finset.univ.erase k, ee (n k.1) (x j.1 : E)‖ ≤ 1 / (4 * C_sup) := by
      calc
        ‖∑ j ∈ Finset.univ.erase k, ee (n k.1) (x j.1 : E)‖
            ≤ ∑ j ∈ Finset.univ.erase k, ‖ee (n k.1) (x j.1 : E)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase k, δ := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hne : j ≠ k := (Finset.mem_erase.mp hj).1
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · have hge : L (j.1 + 1) ≤ n k.1 :=
                  (hL_strict.monotone hlt).trans (hspec k.1).1
                exact (hspec j.1).2.2.2.2.2 (n k.1) hge
              · have hlt' : n k.1 < L j.1 :=
                  lt_of_lt_of_le (hspec k.1).2.1 (hL_strict.monotone hgt)
                rw [(hspec j.1).2.2.2.1 (n k.1) hlt', norm_zero]; exact hδ_pos.le
        _ ≤ ∑ _j : Fin m, δ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ ↦ hδ_pos.le)
        _ = (m : ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ = 1 / (4 * C_sup) := by
              dsimp only [δ]; field_simp [hm_cast_pos.ne', hCsup_pos.ne']
    have hrev : ‖ee (n k.1) (x k.1 : E)‖ -
        ‖∑ j ∈ Finset.univ.erase k, ee (n k.1) (x j.1 : E)‖ ≤
          ‖ee (n k.1) (v : E)‖ := by
      have h1 := norm_add_le (ee (n k.1) (v : E))
        (-∑ j ∈ Finset.univ.erase k, ee (n k.1) (x j.1 : E))
      have hsum_eq : ee (n k.1) (v : E) +
          (-∑ j ∈ Finset.univ.erase k, ee (n k.1) (x j.1 : E)) = ee (n k.1) (x k.1 : E) := by
        rw [hv_eq, add_neg_cancel_right]
      rw [hsum_eq, norm_neg] at h1
      linarith
    have hdiag := (hspec k.1).2.2.2.2.1
    have hsub_eq : 1 / (2 * C_sup) - 1 / (4 * C_sup) = 1 / (4 * C_sup) := by
      field_simp [hCsup_pos.ne']; ring
    linarith
  -- Combine with ℓ^r domination to contradict m
  let F : Finset ℕ := (Finset.univ : Finset (Fin m)).image fun k ↦ n k.1
  have hF_inj : Set.InjOn (fun k : Fin m ↦ n k.1) (Finset.univ : Finset (Fin m)) :=
    fun a _ b _ h ↦ Fin.ext (hn_strict.injective h)
  have hsum_low : (m : ℝ) * (1 / (4 * C_sup)) ^ r ≤ ∑ i ∈ F, ‖ee i (v : E)‖ ^ r := by
    dsimp only [F]
    rw [Finset.sum_image hF_inj]
    calc
      (m : ℝ) * (1 / (4 * C_sup)) ^ r = ∑ _k : Fin m, (1 / (4 * C_sup)) ^ r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k : Fin m, ‖ee (n k.1) (v : E)‖ ^ r :=
        Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (by positivity) (hv_peak k) hr0.le
  have hsum_high : ∑ i ∈ F, ‖ee i (v : E)‖ ^ r ≤ (C_r * Ke * ‖(v : E)‖) ^ r :=
    hcoeff_r (v : E) F
  have hpow := Real.rpow_le_rpow (by positivity) (hsum_low.trans hsum_high) (inv_nonneg.mpr hr0.le)
  rw [Real.mul_rpow hm_cast_pos.le (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hr0.ne', Real.rpow_one,
    ← Real.rpow_mul (mul_nonneg (by positivity) (hE.norm_nonneg _)),
    mul_inv_cancel₀ hr0.ne', Real.rpow_one] at hpow
  have hm_le_rpow : (m : ℝ) ≤ (m : ℝ) ^ r⁻¹ := by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hinv_ge1 : (1 : ℝ) ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1.le
    calc
      (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ r⁻¹ := Real.rpow_le_rpow_of_exponent_le hm_ge1 hinv_ge1
  have hcontra : (m : ℝ) * (1 / (4 * C_sup)) ≤ C_r * Ke * C_sup * (C_r * Ke + 1) := by
    calc
      (m : ℝ) * (1 / (4 * C_sup)) ≤ (m : ℝ) ^ r⁻¹ * (1 / (4 * C_sup)) :=
        mul_le_mul_of_nonneg_right hm_le_rpow (by positivity)
      _ ≤ C_r * Ke * ‖(v : E)‖ := hpow
      _ ≤ C_r * Ke * (C_sup * (C_r * Ke + 1)) :=
        mul_le_mul_of_nonneg_left hv_upper (by positivity)
      _ = C_r * Ke * C_sup * (C_r * Ke + 1) := by ring
  have hm_big : 4 * C_sup * (C_r * Ke * C_sup * (C_r * Ke + 1)) < (m : ℝ) := by
    have h1 : 4 * C_sup * (C_r * Ke * C_sup * (C_r * Ke + 1)) ≤
        (Nat.ceil (4 * C_sup * (C_r * Ke * C_sup * (C_r * Ke + 1))) : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) =
        (Nat.ceil (4 * C_sup * (C_r * Ke * C_sup * (C_r * Ke + 1))) : ℝ) + 1 := by
      dsimp only [m]; push_cast; rfl
    linarith
  have hcontra2 : (m : ℝ) ≤ 4 * C_sup * (C_r * Ke * C_sup * (C_r * Ke + 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hcontra (show (0 : ℝ) ≤ 4 * C_sup by positivity)
    have hlhs : 4 * C_sup * ((m : ℝ) * (1 / (4 * C_sup))) = (m : ℝ) := by
      field_simp [hCsup_pos.ne']
    linarith
  linarith


/-! ### Section 4: Finite-Dimensional TVS Cancellation -/

private lemma exists_ker_equiv_of_dual_pair {𝕜 W : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul 𝕜 W]
    (f₁ f₂ : W →L[𝕜] 𝕜) (x₁ x₂ : W) (h₁ : f₁ x₁ = 1) (h₂ : f₂ x₂ = 1) :
    Nonempty (f₁.ker ≃L[𝕜] f₂.ker) := by
  by_cases h12 : f₁ x₂ ≠ 0
  · let toF : f₁.ker →L[𝕜] f₂.ker :=
      (f₁.ker.subtypeL - (f₂.comp f₁.ker.subtypeL).smulRight x₂).codRestrict
        f₂.ker fun u ↦ by
          change f₂ (u.1 - f₂ u.1 • x₂) = 0
          rw [map_sub, map_smul, h₂, smul_eq_mul, mul_one, sub_self]
    let invF : f₂.ker →L[𝕜] f₁.ker :=
      (f₂.ker.subtypeL -
        (((f₁ x₂)⁻¹ • f₁).comp f₂.ker.subtypeL).smulRight x₂).codRestrict
        f₁.ker fun v ↦ by
          change f₁ (v.1 - ((f₁ x₂)⁻¹ * f₁ v.1) • x₂) = 0
          rw [map_sub, map_smul, smul_eq_mul, mul_assoc, mul_comm (f₁ v.1), ← mul_assoc,
            inv_mul_cancel₀ h12, one_mul, sub_self]
    refine ⟨ContinuousLinearEquiv.equivOfInverse toF invF (fun u ↦ ?_) (fun v ↦ ?_)⟩
    · apply Subtype.ext
      change (u.1 - f₂ u.1 • x₂) -
        ((f₁ x₂)⁻¹ * f₁ (u.1 - f₂ u.1 • x₂)) • x₂ = u.1
      have hu : f₁ u.1 = 0 := u.2
      rw [map_sub, hu, zero_sub, map_smul, smul_eq_mul, mul_neg, mul_comm (f₂ u.1), ← mul_assoc,
        inv_mul_cancel₀ h12, one_mul, neg_smul, sub_neg_eq_add, sub_add_cancel]
    · apply Subtype.ext
      change (v.1 - ((f₁ x₂)⁻¹ * f₁ v.1) • x₂) -
        f₂ (v.1 - ((f₁ x₂)⁻¹ * f₁ v.1) • x₂) • x₂ = v.1
      have hv : f₂ v.1 = 0 := v.2
      rw [map_sub, hv, zero_sub, map_smul, h₂, smul_eq_mul, mul_one, neg_smul, sub_neg_eq_add,
        sub_add_cancel]
  · push Not at h12
    by_cases h21 : f₂ x₁ ≠ 0
    · let toF : f₂.ker →L[𝕜] f₁.ker :=
        (f₂.ker.subtypeL - (f₁.comp f₂.ker.subtypeL).smulRight x₁).codRestrict
          f₁.ker fun v ↦ by
            change f₁ (v.1 - f₁ v.1 • x₁) = 0
            rw [map_sub, map_smul, h₁, smul_eq_mul, mul_one, sub_self]
      let invF : f₁.ker →L[𝕜] f₂.ker :=
        (f₁.ker.subtypeL -
          (((f₂ x₁)⁻¹ • f₂).comp f₁.ker.subtypeL).smulRight x₁).codRestrict
          f₂.ker fun u ↦ by
            change f₂ (u.1 - ((f₂ x₁)⁻¹ * f₂ u.1) • x₁) = 0
            rw [map_sub, map_smul, smul_eq_mul, mul_assoc, mul_comm (f₂ u.1), ← mul_assoc,
              inv_mul_cancel₀ h21, one_mul, sub_self]
      exact ⟨(ContinuousLinearEquiv.equivOfInverse toF invF (fun v ↦ by
        apply Subtype.ext
        change (v.1 - f₁ v.1 • x₁) -
          ((f₂ x₁)⁻¹ * f₂ (v.1 - f₁ v.1 • x₁)) • x₁ = v.1
        have hv : f₂ v.1 = 0 := v.2
        rw [map_sub, hv, zero_sub, map_smul, smul_eq_mul, mul_neg, mul_comm (f₁ v.1),
          ← mul_assoc, inv_mul_cancel₀ h21, one_mul, neg_smul, sub_neg_eq_add,
          sub_add_cancel]) (fun u ↦ by
        apply Subtype.ext
        change (u.1 - ((f₂ x₁)⁻¹ * f₂ u.1) • x₁) -
          f₁ (u.1 - ((f₂ x₁)⁻¹ * f₂ u.1) • x₁) • x₁ = u.1
        have hu : f₁ u.1 = 0 := u.2
        rw [map_sub, hu, zero_sub, map_smul, h₁, smul_eq_mul, mul_one, neg_smul, sub_neg_eq_add,
          sub_add_cancel])).symm⟩
    · push Not at h21
      -- Involution α(w) = w + (f₁ w - f₂ w) • (x₂ - x₁) swaps ker f₁ and ker f₂
      let α : W →L[𝕜] W :=
        ContinuousLinearMap.id 𝕜 W + (f₁ - f₂).smulRight (x₂ - x₁)
      have hf₁α : ∀ w : W, f₁ (α w) = f₂ w := fun w ↦ by
        change f₁ (w + (f₁ w - f₂ w) • (x₂ - x₁)) = f₂ w
        rw [map_add, map_smul, map_sub, h12, h₁, smul_eq_mul]; ring
      have hf₂α : ∀ w : W, f₂ (α w) = f₁ w := fun w ↦ by
        change f₂ (w + (f₁ w - f₂ w) • (x₂ - x₁)) = f₁ w
        rw [map_add, map_smul, map_sub, h₂, h21, smul_eq_mul]; ring
      have hαα : ∀ w : W, α (α w) = w := fun w ↦ by
        change (w + (f₁ w - f₂ w) • (x₂ - x₁)) +
          (f₁ (α w) - f₂ (α w)) • (x₂ - x₁) = w
        rw [hf₁α, hf₂α, add_assoc, ← add_smul]
        have : (f₁ w - f₂ w) + (f₂ w - f₁ w) = 0 := by ring
        rw [this, zero_smul, add_zero]
      let toF : f₁.ker →L[𝕜] f₂.ker :=
        (α.comp f₁.ker.subtypeL).codRestrict f₂.ker fun u ↦ by
          change f₂ (α u.1) = 0; rw [hf₂α]; exact u.2
      let invF : f₂.ker →L[𝕜] f₁.ker :=
        (α.comp f₂.ker.subtypeL).codRestrict f₁.ker fun v ↦ by
          change f₁ (α v.1) = 0; rw [hf₁α]; exact v.2
      exact ⟨ContinuousLinearEquiv.equivOfInverse toF invF
        (fun u ↦ Subtype.ext (hαα u.1)) (fun v ↦ Subtype.ext (hαα v.1))⟩

/-- **One-dimensional TVS cancellation**: for any topological vector spaces `U, V` over a
nontrivially normed field `𝕜`, `(U × 𝕜) ≃L[𝕜] (V × 𝕜)` implies `U ≃L[𝕜] V`. -/
theorem exists_continuousLinearEquiv_of_prod_field
    {𝕜 U V : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup U] [Module 𝕜 U] [TopologicalSpace U]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
    (e : (U × 𝕜) ≃L[𝕜] (V × 𝕜)) :
    Nonempty (U ≃L[𝕜] V) := by
  let f₁ : (V × 𝕜) →L[𝕜] 𝕜 :=
    (ContinuousLinearMap.snd 𝕜 U 𝕜).comp e.symm.toContinuousLinearMap
  let f₂ : (V × 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.snd 𝕜 V 𝕜
  have h₁ : f₁ (e (0, 1)) = 1 := by simp [f₁]
  have h₂ : f₂ (0, 1) = 1 := rfl
  obtain ⟨eK⟩ := exists_ker_equiv_of_dual_pair f₁ f₂ (e (0, 1)) (0, 1) h₁ h₂
  -- U ≃L[𝕜] f₁.ker
  let eU : U ≃L[𝕜] f₁.ker :=
    ContinuousLinearEquiv.equivOfInverse
      ((e.toContinuousLinearMap.comp (ContinuousLinearMap.inl 𝕜 U 𝕜)).codRestrict f₁.ker
        fun u ↦ by simp [f₁])
      ((ContinuousLinearMap.fst 𝕜 U 𝕜).comp
        (e.symm.toContinuousLinearMap.comp f₁.ker.subtypeL))
      (fun u ↦ by
        change (e.symm (e (u, 0))).1 = u
        rw [e.symm_apply_apply])
      (fun w ↦ by
        apply Subtype.ext
        have hw : (e.symm w.1).2 = 0 := w.2
        change e ((e.symm w.1).1, 0) = w.1
        rw [← hw, Prod.mk.eta, e.apply_symm_apply])
  -- f₂.ker ≃L[𝕜] V
  let eV : f₂.ker ≃L[𝕜] V :=
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst 𝕜 V 𝕜).comp f₂.ker.subtypeL)
      ((ContinuousLinearMap.inl 𝕜 V 𝕜).codRestrict f₂.ker fun _ ↦ rfl)
      (fun w ↦ by
        apply Subtype.ext
        have hw : w.1.2 = 0 := w.2
        change (w.1.1, 0) = w.1
        rw [← hw])
      (fun _ ↦ rfl)
  exact ⟨(eU.trans eK).trans eV⟩

/-- **Finite-dimensional `Fin m → 𝕜` TVS cancellation**: for any topological vector spaces
`U, V` over a nontrivially normed field `𝕜`,
`(U × (Fin m → 𝕜)) ≃L[𝕜] (V × (Fin m → 𝕜))` implies `U ≃L[𝕜] V`. -/
theorem exists_continuousLinearEquiv_of_prod_fin
    {𝕜 U V : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup U] [Module 𝕜 U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] [ContinuousSMul 𝕜 U]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] :
    ∀ {m : ℕ}, ((U × (Fin m → 𝕜)) ≃L[𝕜] (V × (Fin m → 𝕜))) →
      Nonempty (U ≃L[𝕜] V)
  | 0, e => by
    let e0U : U ≃L[𝕜] (U × (Fin 0 → 𝕜)) :=
      ContinuousLinearEquiv.equivOfInverse
        (ContinuousLinearMap.inl 𝕜 U (Fin 0 → 𝕜))
        (ContinuousLinearMap.fst 𝕜 U (Fin 0 → 𝕜))
        (fun _ ↦ rfl) (fun p ↦ Prod.ext rfl (Subsingleton.elim _ _))
    let e0V : (V × (Fin 0 → 𝕜)) ≃L[𝕜] V :=
      ContinuousLinearEquiv.equivOfInverse
        (ContinuousLinearMap.fst 𝕜 V (Fin 0 → 𝕜))
        (ContinuousLinearMap.inl 𝕜 V (Fin 0 → 𝕜))
        (fun p ↦ Prod.ext rfl (Subsingleton.elim _ _)) (fun _ ↦ rfl)
    exact ⟨(e0U.trans e).trans e0V⟩
  | m + 1, e => by
    let split : (Fin (m + 1) → 𝕜) ≃L[𝕜] ((Fin m → 𝕜) × 𝕜) :=
      ContinuousLinearEquiv.equivOfInverse
        ((ContinuousLinearMap.pi fun i : Fin m ↦ ContinuousLinearMap.proj i.castSucc).prod
          (ContinuousLinearMap.proj (Fin.last m)))
        (ContinuousLinearMap.pi fun i : Fin (m + 1) ↦
          Fin.lastCases (ContinuousLinearMap.snd 𝕜 (Fin m → 𝕜) 𝕜)
            (fun j ↦ (ContinuousLinearMap.proj j).comp
              (ContinuousLinearMap.fst 𝕜 (Fin m → 𝕜) 𝕜)) i)
        (fun f ↦ by
          funext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp)
        (fun p ↦ by
          refine Prod.ext (funext fun j ↦ ?_) ?_ <;> simp)
    let assocU : ((U × (Fin m → 𝕜)) × 𝕜) ≃L[𝕜] (U × (Fin (m + 1) → 𝕜)) :=
      (ContinuousLinearEquiv.prodAssoc 𝕜 U (Fin m → 𝕜) 𝕜).trans
        ((ContinuousLinearEquiv.refl 𝕜 U).prodCongr split.symm)
    let assocV : (V × (Fin (m + 1) → 𝕜)) ≃L[𝕜] ((V × (Fin m → 𝕜)) × 𝕜) :=
      ((ContinuousLinearEquiv.refl 𝕜 V).prodCongr split).trans
        (ContinuousLinearEquiv.prodAssoc 𝕜 V (Fin m → 𝕜) 𝕜).symm
    obtain ⟨e'⟩ := exists_continuousLinearEquiv_of_prod_field ((assocU.trans e).trans assocV)
    exact exists_continuousLinearEquiv_of_prod_fin e'

/-- **General finite-dimensional TVS cancellation**: if `F₁` and `F₂` are Hausdorff
finite-dimensional vector spaces over a complete nontrivially normed field `𝕜` of the same
`finrank`, then `(U × F₁) ≃L[𝕜] (V × F₂)` implies `U ≃L[𝕜] V`. -/
theorem exists_continuousLinearEquiv_of_prod_finiteDimensional
    {𝕜 U V F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup U] [Module 𝕜 U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] [ContinuousSMul 𝕜 U]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
    [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
    [IsTopologicalAddGroup F₁] [ContinuousSMul 𝕜 F₁]
    [T2Space F₁] [FiniteDimensional 𝕜 F₁]
    [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]
    [IsTopologicalAddGroup F₂] [ContinuousSMul 𝕜 F₂]
    [T2Space F₂] [FiniteDimensional 𝕜 F₂]
    (hdim : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F₂)
    (e : (U × F₁) ≃L[𝕜] (V × F₂)) :
    Nonempty (U ≃L[𝕜] V) := by
  let b₁ := Module.finBasis 𝕜 F₁
  let b₂ := Module.finBasis 𝕜 F₂
  let eF₁_lin : (Fin (Module.finrank 𝕜 F₁) → 𝕜) ≃ₗ[𝕜] F₁ := b₁.equivFun.symm
  let eF₁ : (Fin (Module.finrank 𝕜 F₁) → 𝕜) ≃L[𝕜] F₁ :=
    { eF₁_lin with
      continuous_toFun := eF₁_lin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := eF₁_lin.symm.toLinearMap.continuous_of_finiteDimensional }
  let eF₂_lin : F₂ ≃ₗ[𝕜] (Fin (Module.finrank 𝕜 F₁) → 𝕜) :=
    b₂.equivFun.trans (LinearEquiv.funCongrLeft 𝕜 𝕜 (finCongr hdim))
  let eF₂ : F₂ ≃L[𝕜] (Fin (Module.finrank 𝕜 F₁) → 𝕜) :=
    { eF₂_lin with
      continuous_toFun := eF₂_lin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := eF₂_lin.symm.toLinearMap.continuous_of_finiteDimensional }
  let e' : (U × (Fin (Module.finrank 𝕜 F₁) → 𝕜)) ≃L[𝕜]
      (V × (Fin (Module.finrank 𝕜 F₁) → 𝕜)) :=
    (((ContinuousLinearEquiv.refl 𝕜 U).prodCongr eF₁).trans e).trans
      ((ContinuousLinearEquiv.refl 𝕜 V).prodCongr eF₂)
  exact exists_continuousLinearEquiv_of_prod_fin e'

end

end PolydiscHardyCancel
