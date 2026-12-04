/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.InfiniteDimManifolds.TameFrechetSpaces
public import PaperLib.Analysis.Calculus.BastianiCalculus

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tame Homogeneity, Taylor Remainder, and Local Injectivity Estimates on $\Sigma(B)$

Foundational analytical estimates under standard Lean axioms supporting the discrete Nash–Moser
modified Newton iteration on Hamilton's exponentially weighted sequence space $\Sigma(B)$.

## Main results

- `PaperLib.TameFrechet.isTameLinearMap_of_isTameMapOn_prod_slice`: a linear fixed-base slice of a
  tame map on `U ×ˢ Set.univ` is a tame linear map.
- `PaperLib.TameFrechet.sigmaSpace_eq_zero_of_grade_eq_zero`: every grading seminorm `grade n` on
  `SigmaSpace B` is a norm.
- `PaperLib.TameFrechet.sigmaSpace_taylor_second_order_le`: second-order Taylor remainder bound in
  the grading norms of `SigmaSpace B`.
- `PaperLib.TameFrechet.nmTheta`, `PaperLib.TameFrechet.sigmaSmoothing_grade_gain`,
  `PaperLib.TameFrechet.sigmaSmoothing_grade_rem`: superexponential smoothing schedule
  $\theta_k = T^{(3/2)^k}$ and unit-constant smoothing bounds on `SigmaSpace B`.
- `PaperLib.TameFrechet.SigmaTameBounds`, `PaperLib.TameFrechet.exists_sigmaTameBounds`,
  `PaperLib.TameFrechet.sigmaSpace_local_lipschitz_estimate`: normalized tame estimates for
  $P$, $DP$, the second-order Taylor remainder, and $V$, and the local low-norm Lipschitz /
  injectivity estimate on a grading ball.

## References

- R. S. Hamilton, *The Inverse Function Theorem of Nash and Moser*, Bull. Amer. Math. Soc. (N.S.)
  **7** (1982), no. 1, 65–222, Part II §2.1 and Part III §1,
  DOI `10.1090/S0273-0979-1982-15004-2`.
-/

public section

open Filter Set Topology
open scoped BigOperators Topology

namespace PaperLib.TameFrechet

open _root_.TameFrechet

universe u

/-! ### 1. Tame linearity of fixed-base slices and homogeneity estimates -/

section SliceTameLinearity

private lemma le_of_forall_pos_mul_le {a b c : ℝ} (h : ∀ t : ℝ, 0 < t → t * a ≤ b + t * c) :
    a ≤ c := by
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < a - c := sub_pos.mpr hlt
  let t : ℝ := max 1 ((|b| + 1) / (a - c))
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 := h t ht
  have h2 : |b| + 1 ≤ t * (a - c) := by
    have hle : (|b| + 1) / (a - c) ≤ t := le_max_right _ _
    exact (div_le_iff₀ hdiff).mp hle
  have hb : b ≤ |b| := le_abs_self b
  linarith

private lemma linear_homogeneity_bound
    {F G : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    [AddCommGroup G] [Module ℝ G] [UniformSpace G] [GradedFrechetSpace G]
    {L : F → G} (hL_smul : ∀ (c : ℝ) (v : F), L (c • v) = c • L v)
    {n r K : ℕ} {δ C A : ℝ} (hδ : 0 < δ)
    (hball : ∀ v : F, grade K v < δ → grade n (L v) ≤ C * (A + grade (n + r) v)) :
    ∀ v : F, grade n (L v) ≤ C * (2 / δ) * A * grade K v + C * grade (n + r) v := by
  intro v
  by_cases hv : grade K v = 0
  · have hmul : ∀ t : ℝ, 0 < t → t * grade n (L v) ≤ C * A + t * (C * grade (n + r) v) := by
      intro t ht
      have htv : grade K (t • v) < δ := by
        rw [grade_smul, hv, mul_zero]
        exact hδ
      have hb := hball (t • v) htv
      rw [hL_smul, grade_smul, grade_smul, abs_of_pos ht] at hb
      linarith
    have hle := le_of_forall_pos_mul_le hmul
    rw [hv, mul_zero, zero_add]
    exact hle
  · have hv_pos : 0 < grade K v := lt_of_le_of_ne (grade_nonneg K v) (Ne.symm hv)
    let lam : ℝ := (δ / 2) / grade K v
    have hlam_pos : 0 < lam := div_pos (half_pos hδ) hv_pos
    have hlam_v : grade K (lam • v) < δ := by
      rw [grade_smul, abs_of_pos hlam_pos]
      have heq : lam * grade K v = δ / 2 := div_mul_cancel₀ (δ / 2) hv_pos.ne'
      rw [heq]
      linarith
    have hb := hball (lam • v) hlam_v
    rw [hL_smul, grade_smul, grade_smul, abs_of_pos hlam_pos] at hb
    have hdiv : grade n (L v) ≤ lam⁻¹ * (C * A) + C * grade (n + r) v := by
      have h1 : lam * grade n (L v) ≤ C * A + lam * (C * grade (n + r) v) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam_pos.le)
      rw [inv_mul_cancel_left₀ hlam_pos.ne', mul_add, inv_mul_cancel_left₀ hlam_pos.ne'] at h2
      exact h2
    have hinv : lam⁻¹ = (2 / δ) * grade K v := by
      dsimp only [lam]
      field_simp
    rw [hinv] at hdiv
    linarith

private lemma bilinear_homogeneity_bound
    {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    {B : F → F → F}
    (hB_smul₁ : ∀ (c : ℝ) (v w : F), B (c • v) w = c • B v w)
    (hB_smul₂ : ∀ (c : ℝ) (v w : F), B v (c • w) = c • B v w)
    (hB_zero₁ : ∀ w : F, B 0 w = 0) (hB_zero₂ : ∀ v : F, B v 0 = 0)
    (hnorm : ∀ {K : ℕ} {v : F}, grade K v = 0 → v = 0)
    {n r K : ℕ} {δ C A : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hball : ∀ v w : F, grade K v < δ → grade K w < δ →
      grade n (B v w) ≤ C * (A + grade (n + r) v + grade (n + r) w)) :
    ∀ v w : F, grade n (B v w) ≤
      C * (2 / δ) ^ 2 * A * grade K v * grade K w +
      C * (2 / δ) * grade (n + r) v * grade K w +
      C * (2 / δ) * grade K v * grade (n + r) w := by
  intro v w
  by_cases hv : grade K v = 0
  · rw [hnorm hv, hB_zero₁, grade_zero]
    positivity [grade_nonneg (n + r) v, grade_nonneg (n + r) w, grade_nonneg K v, grade_nonneg K w]
  · by_cases hw : grade K w = 0
    · rw [hnorm hw, hB_zero₂, grade_zero]
      positivity [grade_nonneg (n + r) v, grade_nonneg (n + r) w,
        grade_nonneg K v, grade_nonneg K w]
    · have hv_pos : 0 < grade K v := lt_of_le_of_ne (grade_nonneg K v) (Ne.symm hv)
      have hw_pos : 0 < grade K w := lt_of_le_of_ne (grade_nonneg K w) (Ne.symm hw)
      let lam : ℝ := (δ / 2) / grade K v
      let mu : ℝ := (δ / 2) / grade K w
      have hlam_pos : 0 < lam := div_pos (half_pos hδ) hv_pos
      have hmu_pos : 0 < mu := div_pos (half_pos hδ) hw_pos
      have hlam_v : grade K (lam • v) < δ := by
        rw [grade_smul, abs_of_pos hlam_pos, div_mul_cancel₀ _ hv_pos.ne']; linarith
      have hmu_w : grade K (mu • w) < δ := by
        rw [grade_smul, abs_of_pos hmu_pos, div_mul_cancel₀ _ hw_pos.ne']; linarith
      have hb := hball (lam • v) (mu • w) hlam_v hmu_w
      rw [hB_smul₁, hB_smul₂, grade_smul, grade_smul, grade_smul, grade_smul,
        abs_of_pos hlam_pos, abs_of_pos hmu_pos] at hb
      have hlm_pos : 0 < lam * mu := mul_pos hlam_pos hmu_pos
      have h1 : (lam * mu) * grade n (B v w) ≤
          C * A + lam * (C * grade (n + r) v) + mu * (C * grade (n + r) w) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlm_pos.le)
      rw [inv_mul_cancel_left₀ hlm_pos.ne'] at h2
      have hinv_lm : (lam * mu)⁻¹ = (2 / δ) ^ 2 * grade K v * grade K w := by
        dsimp only [lam, mu]; field_simp
      have hinv_m : (lam * mu)⁻¹ * lam = (2 / δ) * grade K w := by
        dsimp only [lam, mu]; field_simp
      have hinv_l : (lam * mu)⁻¹ * mu = (2 / δ) * grade K v := by
        dsimp only [lam, mu]; field_simp
      have hrhs : (lam * mu)⁻¹ * (C * A + lam * (C * grade (n + r) v) +
            mu * (C * grade (n + r) w)) =
          C * (2 / δ) ^ 2 * A * grade K v * grade K w +
          C * (2 / δ) * grade (n + r) v * grade K w +
          C * (2 / δ) * grade K v * grade (n + r) w := by
        calc (lam * mu)⁻¹ * (C * A + lam * (C * grade (n + r) v) +
              mu * (C * grade (n + r) w))
            = (lam * mu)⁻¹ * (C * A) + ((lam * mu)⁻¹ * lam) * (C * grade (n + r) v) +
              ((lam * mu)⁻¹ * mu) * (C * grade (n + r) w) := by ring
          _ = ((2 / δ) ^ 2 * grade K v * grade K w) * (C * A) +
              ((2 / δ) * grade K w) * (C * grade (n + r) v) +
              ((2 / δ) * grade K v) * (C * grade (n + r) w) := by
              rw [hinv_m, hinv_l, hinv_lm]
          _ = _ := by ring
      linarith

/-- A linear fixed-base slice `v ↦ Φ (x₀, v)` of a tame map `Φ : E × F → G` on `U ×ˢ Set.univ`
is a tame linear map `F →ₗ[ℝ] G`. -/
theorem isTameLinearMap_of_isTameMapOn_prod_slice
    {E F G : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [GradedFrechetSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [GradedFrechetSpace F]
    [AddCommGroup G] [Module ℝ G] [UniformSpace G] [GradedFrechetSpace G]
    {U : Set E} {x₀ : E} (hx₀ : x₀ ∈ U)
    {Φ : E × F → G} (hΦ : IsTameMapOn Φ (U ×ˢ Set.univ))
    (L : F →ₗ[ℝ] G) (hL : ∀ v : F, Φ (x₀, v) = L v) :
    IsTameLinearMap L := by
  obtain ⟨W, _, hWo, hx₀W, r, b, hEst⟩ := (isTameMapOn_iff.mp hΦ).2 (x₀, 0) ⟨hx₀, trivial⟩
  have hslice_nhds : (fun v : F ↦ (x₀, v)) ⁻¹' W ∈ 𝓝 (0 : F) :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hWo.mem_nhds hx₀W)
  obtain ⟨K, δ, hδ, hBall⟩ := exists_grade_ball_subset hslice_nhds
  refine isTameLinearMap_iff.mpr ⟨max r K, b, isTameLinearMapOf_iff.mpr fun n hn ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := isTameEstimateOn_iff.mp hEst n hn
  have hlin := linear_homogeneity_bound (L := fun v ↦ L v) (fun c v ↦ L.map_smul c v)
    (n := n) (r := r) (K := K) (δ := δ) (C := C) (A := 1 + grade (n + r) x₀) hδ
    fun v hv ↦ by
      have hmem : (x₀, v) ∈ W := hBall hv
      have hbv := hb (x₀, v) hmem
      rw [hL v, prod_grade] at hbv
      linarith
  refine ⟨C * (2 / δ) * (1 + grade (n + r) x₀) + C,
    by positivity [grade_nonneg (n + r) x₀], fun v ↦ ?_⟩
  have h1 : grade K v ≤ grade (n + max r K) v :=
    grade_mono ((le_max_right r K).trans (Nat.le_add_left _ n)) v
  have h2 : grade (n + r) v ≤ grade (n + max r K) v :=
    grade_mono (Nat.add_le_add_left (le_max_left r K) n) v
  have h3 := hlin v
  have hcoeff : 0 ≤ C * (2 / δ) * (1 + grade (n + r) x₀) :=
    by positivity [grade_nonneg (n + r) x₀]
  calc grade n (L v)
      ≤ C * (2 / δ) * (1 + grade (n + r) x₀) * grade K v + C * grade (n + r) v := h3
    _ ≤ C * (2 / δ) * (1 + grade (n + r) x₀) * grade (n + max r K) v +
          C * grade (n + max r K) v :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hcoeff) (mul_le_mul_of_nonneg_left h2 hC)
    _ = (C * (2 / δ) * (1 + grade (n + r) x₀) + C) * grade (n + max r K) v := by ring

end SliceTameLinearity

/-! ### 2. Second-order Taylor remainder bound on `SigmaSpace B` -/

section SigmaSpaceTaylor

/-- Every grading seminorm `grade n` on `SigmaSpace B` is a norm. -/
theorem sigmaSpace_eq_zero_of_grade_eq_zero {B : Type u} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {n : ℕ} {a : SigmaSpace B} (ha : grade n a = 0) :
    a = 0 := by
  refine SigmaSpace.ext_of_forall fun k ↦ ?_
  have h0 : grade 0 a ≤ grade n a := grade_mono (Nat.zero_le n) a
  have hk : ‖a k‖ ≤ grade 0 a := SigmaSpace.norm_coord_le_sigmaSeminorm_zero B k a
  exact norm_eq_zero.mp (le_antisymm (hk.trans (h0.trans ha.le)) (norm_nonneg _))

private lemma hasDerivAt_iff_tendsto_slope {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {g : ℝ → F} {w : F} {t₀ : ℝ} :
    HasDerivAt g w t₀ ↔ Tendsto (fun h : ℝ ↦ h⁻¹ • (g (t₀ + h) - g t₀)) (𝓝[≠] 0) (𝓝 w) := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
  have hzero : ∀ᶠ t : ℝ in 𝓝 t₀, t - t₀ = 0 →
      g t - g t₀ - ContinuousLinearMap.toSpanSingleton ℝ w (t - t₀) = 0 :=
    Filter.Eventually.of_forall fun t ht ↦ by simp [sub_eq_zero.mp ht]
  rw [Asymptotics.isLittleOTVS_iff_tendsto_inv_smul hzero]
  have hshift : 𝓝 t₀ = Filter.map (fun h : ℝ ↦ t₀ + h) (𝓝 0) := by simp
  rw [hshift, Filter.tendsto_map'_iff]
  dsimp only [Function.comp_def]
  have hprin : Tendsto (fun h : ℝ ↦ (t₀ + h - t₀)⁻¹ •
        (g (t₀ + h) - g t₀ - ContinuousLinearMap.toSpanSingleton ℝ w (t₀ + h - t₀))) (𝓝 0) (𝓝 0) ↔
      Tendsto (fun h : ℝ ↦ (t₀ + h - t₀)⁻¹ •
        (g (t₀ + h) - g t₀ - ContinuousLinearMap.toSpanSingleton ℝ w (t₀ + h - t₀)))
      (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_inf_principal_nhds_iff_of_forall_eq fun h hh ↦ by
      have hh0 : h = 0 := by simpa using hh
      simp [hh0]).symm
  rw [hprin]
  have hcongr : (fun h : ℝ ↦ (t₀ + h - t₀)⁻¹ •
        (g (t₀ + h) - g t₀ - ContinuousLinearMap.toSpanSingleton ℝ w (t₀ + h - t₀))) =ᶠ[𝓝[≠] 0]
      (fun h : ℝ ↦ h⁻¹ • (g (t₀ + h) - g t₀) - w) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh0 : h ≠ 0)
    simp [add_sub_cancel_left, smul_sub, inv_smul_smul₀ hh0]
  rw [tendsto_congr' hcongr]
  exact ⟨fun h ↦ by simpa using h.add (tendsto_const_nhds (x := w)),
    fun h ↦ by simpa [sub_eq_add_neg] using h.sub (tendsto_const_nhds (x := w))⟩

private lemma hasDerivAt_shift {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {g : ℝ → F} {w : F} {t₀ : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ g (t₀ + s)) w 0) : HasDerivAt g w t₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  simpa only [zero_add, add_zero] using h

private lemma clm_hasDerivAt_comp {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    (L : E →L[ℝ] F) {g : ℝ → E} {w : E} {t₀ : ℝ} (hg : HasDerivAt g w t₀) :
    HasDerivAt (fun t ↦ L (g t)) (L w) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  exact ((L.continuous.tendsto w).comp hg).congr fun h ↦ by simp [map_sub]

/-- Second-order Taylor remainder bound in the grading norms of `SigmaSpace B`: if `P` has first
and second directional derivatives along the segment `t ↦ x + t • v` (`t ∈ [0, 1]`) with
continuous second derivative bounded in `grade n` by `M`, then
`grade n (P (x + v) - P x - dP x v) ≤ M`. -/
theorem sigmaSpace_taylor_second_order_le
    {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {P : SigmaSpace B → SigmaSpace B}
    {dP : SigmaSpace B → SigmaSpace B →L[ℝ] SigmaSpace B}
    {D2P : SigmaSpace B → SigmaSpace B → SigmaSpace B → SigmaSpace B}
    {x v : SigmaSpace B}
    (hdP : ∀ t ∈ Icc (0 : ℝ) 1, BastianiDiff.HasDirectionalDerivAt P (dP (x + t • v)) (x + t • v))
    (hd2 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ dP (x + s • v) v) (D2P (x + t • v) v v) t)
    (hd2_cont : ContinuousOn (fun t : ℝ ↦ D2P (x + t • v) v v) (Icc (0 : ℝ) 1))
    {n : ℕ} {M : ℝ} (_hM_nonneg : 0 ≤ M)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, grade n (D2P (x + t • v) v v) ≤ M) :
    grade n (P (x + v) - P x - dP x v) ≤ M := by
  have _ : IsUniformAddGroup (SigmaSpace B) :=
    IsFrechetSpace.isUniformAddGroup ℝ (E := SigmaSpace B)
  have _ := (withSeminorms_grade (E := SigmaSpace B)).continuousSMul
  have hcoord : ∀ k : ℕ, ‖(P (x + v) - P x - dP x v) k‖ ≤
      ∫ t in (0 : ℝ)..1, ‖D2P (x + t • v) v v k‖ := by
    intro k
    let ev : SigmaSpace B →L[ℝ] B := SigmaSpace.coordCLM B k
    let γ : ℝ → B := fun t ↦ ev (P (x + t • v))
    let γ' : ℝ → B := fun t ↦ ev (dP (x + t • v) v)
    let γ'' : ℝ → B := fun t ↦ ev (D2P (x + t • v) v v)
    let φ : ℝ → B := fun t ↦ γ t + (1 - t) • γ' t
    have hγ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hline : HasDerivAt (fun s : ℝ ↦ P (x + (t + s) • v)) (dP (x + t • v) v) 0 := by
        simpa [add_smul, add_assoc] using (hdP t ht).hasDerivAt v
      exact clm_hasDerivAt_comp ev (hasDerivAt_shift hline)
    have hγ'_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt γ' (γ'' t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact clm_hasDerivAt_comp ev (hd2 t ht)
    have hφ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ ((1 - t) • γ'' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1 : ℝ) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 := (hγ_deriv t ht).add (h1.smul (hγ'_deriv t ht))
      convert h2 using 1
      simp
    have hψ_cont : ContinuousOn (fun t : ℝ ↦ (1 - t) • γ'' t) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (continuousOn_const.sub continuousOn_id).smul (ev.continuous.comp_continuousOn hd2_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hψ_cont.intervalIntegrable
    have hsub : φ 1 - φ 0 = (P (x + v) - P x - dP x v) k := by
      simp only [φ, γ, γ', ev, SigmaSpace.coordCLM_apply, sub_self, zero_smul, add_zero, sub_zero,
        one_smul, SigmaSpace.sub_apply]
      abel
    rw [hsub] at hftc
    rw [← hftc]
    have hnorm_cont : ContinuousOn (fun t : ℝ ↦ ‖γ'' t‖) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (ev.continuous.comp_continuousOn hd2_cont).norm
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 1) (f := fun t ↦ (1 - t) • γ'' t) zero_le_one
    refine h1.trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      (hψ_cont.norm.intervalIntegrable) (hnorm_cont.intervalIntegrable) fun t ht ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
  rw [SigmaSpace.grade_eq, sigmaSeminorm_apply]
  refine Real.tsum_le_of_sum_range_le
    (fun k ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) fun N ↦ ?_
  have hterm : ∀ k : ℕ,
      Real.exp ((n : ℝ) * k) * ‖(P (x + v) - P x - dP x v) k‖ ≤
        ∫ t in (0 : ℝ)..1, Real.exp ((n : ℝ) * k) * ‖D2P (x + t • v) v v k‖ := by
    intro k
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hcoord k) (Real.exp_pos _).le
  have hint : ∀ k : ℕ,
      IntervalIntegrable (fun t : ℝ ↦ Real.exp ((n : ℝ) * k) * ‖D2P (x + t • v) v v k‖)
        MeasureTheory.volume 0 1 := by
    intro k
    have hc : ContinuousOn (fun t : ℝ ↦ Real.exp ((n : ℝ) * k) * ‖D2P (x + t • v) v v k‖)
        (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul
        (((SigmaSpace.coordCLM B k).continuous.comp_continuousOn hd2_cont).norm)
    exact hc.intervalIntegrable
  have hsum_int : ∀ m : ℕ,
      IntervalIntegrable
        (fun t : ℝ ↦ ∑ k ∈ Finset.range m, Real.exp ((n : ℝ) * k) * ‖D2P (x + t • v) v v k‖)
        MeasureTheory.volume 0 1 ∧
      (∑ k ∈ Finset.range m,
          ∫ t in (0 : ℝ)..1, Real.exp ((n : ℝ) * k) * ‖D2P (x + t • v) v v k‖) =
        ∫ t in (0 : ℝ)..1,
          ∑ k ∈ Finset.range m, Real.exp ((n : ℝ) * k) * ‖D2P (x + t • v) v v k‖ := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, intervalIntegral.integral_zero]
      exact ⟨intervalIntegrable_const, trivial⟩
    | succ m ih =>
      have hadd_int : IntervalIntegrable
          (fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
            Real.exp ((n : ℝ) * k) * ‖D2P (x + t • v) v v k‖) MeasureTheory.volume 0 1 := by
        simpa only [Finset.sum_range_succ] using ih.1.add (hint m)
      refine ⟨hadd_int, ?_⟩
      rw [Finset.sum_range_succ, ih.2]
      simp_rw [Finset.sum_range_succ]
      exact (intervalIntegral.integral_add ih.1 (hint m)).symm
  calc ∑ k ∈ Finset.range N, Real.exp ((n : ℝ) * k) * ‖(P (x + v) - P x - dP x v) k‖
      ≤ ∑ k ∈ Finset.range N,
          ∫ t in (0 : ℝ)..1, Real.exp ((n : ℝ) * k) * ‖D2P (x + t • v) v v k‖ :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ∫ t in (0 : ℝ)..1,
          ∑ k ∈ Finset.range N, Real.exp ((n : ℝ) * k) * ‖D2P (x + t • v) v v k‖ :=
        (hsum_int N).2
    _ ≤ ∫ _ in (0 : ℝ)..1, M := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hsum_int N).1 intervalIntegrable_const fun t ht ↦ ?_
        have hsum_le : ∑ k ∈ Finset.range N,
            Real.exp ((n : ℝ) * k) * ‖D2P (x + t • v) v v k‖ ≤
              grade n (D2P (x + t • v) v v) := by
          rw [SigmaSpace.grade_eq, sigmaSeminorm_apply]
          exact ((D2P (x + t • v) v v).summable_norm n).sum_le_tsum (Finset.range N)
            fun k _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
        exact hsum_le.trans (hM t ht)
    _ = M := by simp

end SigmaSpaceTaylor

/-! ### 3. Superexponential smoothing schedule and unit-constant smoothing bounds -/

section SmoothingSchedule

/-- Superexponential smoothing parameter schedule `nmTheta T k = T ^ ((3 / 2 : ℝ) ^ k)`. -/
noncomputable def nmTheta (T : ℝ) (k : ℕ) : ℝ := T ^ ((3 / 2 : ℝ) ^ k)

/-- Initial value `nmTheta T 0 = T`. -/
theorem nmTheta_zero (T : ℝ) : nmTheta T 0 = T := by
  simp [nmTheta]

/-- Recurrence `nmTheta T (k + 1) = (nmTheta T k) ^ (3 / 2)`. -/
theorem nmTheta_succ (T : ℝ) (hT : 0 ≤ T) (k : ℕ) :
    nmTheta T (k + 1) = (nmTheta T k) ^ (3 / 2 : ℝ) := by
  simp only [nmTheta, pow_succ]
  rw [Real.rpow_mul hT]

/-- Positivity of `nmTheta T k` for `T > 0`. -/
theorem nmTheta_pos {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 < nmTheta T k :=
  Real.rpow_pos_of_pos hT _

/-- Monotone lower bound `T ≤ nmTheta T k` for `1 ≤ T`. -/
theorem nmTheta_ge_self {T : ℝ} (hT : 1 ≤ T) (k : ℕ) : T ≤ nmTheta T k := by
  have hexp : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
    _ ≤ T ^ ((3 / 2 : ℝ) ^ k) := Real.rpow_le_rpow_of_exponent_le hT hexp

/-- Unit lower bound `1 ≤ nmTheta T k` for `1 ≤ T`. -/
theorem nmTheta_ge_one {T : ℝ} (hT : 1 ≤ T) (k : ℕ) : 1 ≤ nmTheta T k :=
  hT.trans (nmTheta_ge_self hT k)

/-- Stepwise doubling `2 * nmTheta T k ≤ nmTheta T (k + 1)` for `4 ≤ T`. -/
theorem nmTheta_succ_ge_two_mul {T : ℝ} (hT : 4 ≤ T) (k : ℕ) :
    2 * nmTheta T k ≤ nmTheta T (k + 1) := by
  have h1 : 4 ≤ nmTheta T k := hT.trans (nmTheta_ge_self (by linarith) k)
  have hpos : 0 < nmTheta T k := by linarith
  rw [nmTheta_succ T (by linarith) k]
  have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [hsplit, Real.rpow_add hpos, Real.rpow_one]
  have hhalf : (2 : ℝ) ≤ (nmTheta T k) ^ (1 / 2 : ℝ) := by
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := h4.symm
      _ ≤ (nmTheta T k) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
  nlinarith

/-- Geometric growth `2 ^ i * nmTheta T k₀ ≤ nmTheta T (k₀ + i)` for `4 ≤ T`. -/
theorem nmTheta_add_ge_two_pow_mul {T : ℝ} (hT : 4 ≤ T) (k₀ i : ℕ) :
    (2 : ℝ) ^ i * nmTheta T k₀ ≤ nmTheta T (k₀ + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep := nmTheta_succ_ge_two_mul hT (k₀ + i)
    have hpow : (2 : ℝ) ^ (i + 1) * nmTheta T k₀ = 2 * ((2 : ℝ) ^ i * nmTheta T k₀) := by
      rw [pow_succ]; ring
    rw [hpow, ← Nat.add_assoc]
    linarith

/-- Exact power relation `(nmTheta T (k + 1)) ^ (2 * m) = (nmTheta T k) ^ (3 * m)`. -/
theorem nmTheta_succ_pow_two_mul {T : ℝ} (hT : 0 ≤ T) (k m : ℕ) :
    (nmTheta T (k + 1)) ^ (2 * m) = (nmTheta T k) ^ (3 * m) := by
  have htk : 0 ≤ nmTheta T k := Real.rpow_nonneg hT _
  rw [nmTheta_succ T hT k, ← Real.rpow_natCast, ← Real.rpow_mul htk]
  have hexp : (3 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) = ((3 * m : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

/-- Tail geometric bound for reciprocal powers of `nmTheta T`. -/
theorem nmTheta_inv_pow_sum_Ico_le {T : ℝ} (hT : 4 ≤ T) {p : ℕ} (hp : 1 ≤ p)
    (k₀ k : ℕ) :
    ∑ j ∈ Finset.Ico k₀ k, ((nmTheta T j) ^ p)⁻¹ ≤ 2 * ((nmTheta T k₀) ^ p)⁻¹ := by
  by_cases hle : k₀ ≤ k
  · have hbij : ∑ j ∈ Finset.Ico k₀ k, ((nmTheta T j) ^ p)⁻¹ =
        ∑ i ∈ Finset.range (k - k₀), ((nmTheta T (k₀ + i)) ^ p)⁻¹ := by
      refine Finset.sum_bij (fun j _ ↦ j - k₀) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro i hi
        simp only [Finset.mem_range] at hi
        refine ⟨k₀ + i, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩, by omega⟩
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        rw [Nat.add_sub_cancel' hj.1]
    rw [hbij]
    have hterm : ∀ i : ℕ, ((nmTheta T (k₀ + i)) ^ p)⁻¹ ≤
        ((nmTheta T k₀) ^ p)⁻¹ * ((1 / 2 : ℝ) ^ i) := by
      intro i
      have hpos₀ : 0 < nmTheta T k₀ := nmTheta_pos (by linarith) k₀
      have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i := pow_pos two_pos i
      have hle1 : ((2 : ℝ) ^ i * nmTheta T k₀) ^ p ≤ (nmTheta T (k₀ + i)) ^ p :=
        pow_le_pow_left₀ (by positivity) (nmTheta_add_ge_two_pow_mul hT k₀ i) p
      have h2pow : (2 : ℝ) ^ i ≤ ((2 : ℝ) ^ i) ^ p :=
        le_self_pow₀ (one_le_pow₀ (by norm_num)) (by omega)
      have hle2 : (2 : ℝ) ^ i * (nmTheta T k₀) ^ p ≤ (nmTheta T (k₀ + i)) ^ p := by
        calc (2 : ℝ) ^ i * (nmTheta T k₀) ^ p
            ≤ ((2 : ℝ) ^ i) ^ p * (nmTheta T k₀) ^ p :=
              mul_le_mul_of_nonneg_right h2pow (pow_nonneg hpos₀.le p)
          _ = ((2 : ℝ) ^ i * nmTheta T k₀) ^ p := (mul_pow _ _ _).symm
          _ ≤ (nmTheta T (k₀ + i)) ^ p := hle1
      have hinv := inv_anti₀ (by positivity) hle2
      have heq : ((2 : ℝ) ^ i * (nmTheta T k₀) ^ p)⁻¹ =
          ((nmTheta T k₀) ^ p)⁻¹ * ((1 / 2 : ℝ) ^ i) := by
        rw [mul_inv, one_div, inv_pow]; ring
      rwa [heq] at hinv
    calc ∑ i ∈ Finset.range (k - k₀), ((nmTheta T (k₀ + i)) ^ p)⁻¹
        ≤ ∑ i ∈ Finset.range (k - k₀), ((nmTheta T k₀) ^ p)⁻¹ * ((1 / 2 : ℝ) ^ i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((nmTheta T k₀) ^ p)⁻¹ * ∑ i ∈ Finset.range (k - k₀), (1 / 2 : ℝ) ^ i :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((nmTheta T k₀) ^ p)⁻¹ * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity [nmTheta_pos (by linarith : 0 < T) k₀])
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (k - k₀) := by positivity
          have hval : ((1 / 2 : ℝ) ^ (k - k₀) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (k - k₀) := by ring
          linarith
      _ = 2 * ((nmTheta T k₀) ^ p)⁻¹ := mul_comm _ _
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity [nmTheta_pos (by linarith : 0 < T) k₀]

/-- Prefix geometric bound for reciprocal powers of `nmTheta T`. -/
theorem nmTheta_inv_pow_sum_range_le {T : ℝ} (hT : 4 ≤ T) {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    ∑ j ∈ Finset.range k, ((nmTheta T j) ^ p)⁻¹ ≤ 2 * (T ^ p)⁻¹ := by
  have h := nmTheta_inv_pow_sum_Ico_le hT hp 0 k
  rwa [Nat.Ico_zero_eq_range, nmTheta_zero] at h

/-- Unboundedness of `nmTheta T k` for `4 ≤ T`. -/
theorem exists_nmTheta_ge {T : ℝ} (hT : 4 ≤ T) (R : ℝ) : ∃ k : ℕ, R ≤ nmTheta T k := by
  obtain ⟨k, hk⟩ := exists_nat_gt R
  refine ⟨k, hk.le.trans ?_⟩
  have h1 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have h2 := nmTheta_add_ge_two_pow_mul hT 0 k
  rw [zero_add, nmTheta_zero] at h2
  have h3 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k * T := le_mul_of_one_le_right (by positivity) (by linarith)
  exact h1.trans (h3.trans h2)

/-- Unit-constant smoothing gain estimate on `SigmaSpace B`. -/
theorem sigmaSmoothing_grade_gain {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {m n : ℕ} (hmn : m ≤ n) {θ : ℝ} (hθ : 1 ≤ θ) (a : SigmaSpace B) :
    grade n (sigmaSmoothing B θ a) ≤ θ ^ (n - m) * grade m a := by
  rw [SigmaSpace.grade_eq, SigmaSpace.grade_eq, sigmaSeminorm_apply, sigmaSeminorm_apply,
    ← (a.summable_norm m).tsum_mul_left]
  refine ((sigmaSmoothing B θ a).summable_norm n).tsum_le_tsum (fun k ↦ ?_)
    ((a.summable_norm m).mul_left (θ ^ (n - m)))
  simp only [sigmaSmoothing_apply]
  split_ifs with hk
  · have hcast : ((n - m : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hmn
    have hpow : Real.exp ((n : ℝ) * k) ≤ θ ^ (n - m) * Real.exp ((m : ℝ) * k) := by
      rw [← hcast, add_mul, Real.exp_add, Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.exp_pos _).le hk (n - m)) (Real.exp_pos _).le
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  · simp only [norm_zero, mul_zero]
    exact mul_nonneg (pow_nonneg (by linarith) _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

/-- Unit-constant smoothing remainder estimate on `SigmaSpace B`. -/
theorem sigmaSmoothing_grade_rem {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {m n : ℕ} (hmn : m ≤ n) {θ : ℝ} (hθ : 1 ≤ θ) (a : SigmaSpace B) :
    grade m (a - sigmaSmoothing B θ a) ≤ (θ ^ (n - m))⁻¹ * grade n a := by
  have hθ_pos : 0 < θ ^ (n - m) := pow_pos (by linarith) _
  have hmul : θ ^ (n - m) * grade m (a - sigmaSmoothing B θ a) ≤ grade n a := by
    rw [SigmaSpace.grade_eq, SigmaSpace.grade_eq, sigmaSeminorm_apply, sigmaSeminorm_apply,
      ← ((a - sigmaSmoothing B θ a).summable_norm m).tsum_mul_left]
    refine (((a - sigmaSmoothing B θ a).summable_norm m).mul_left (θ ^ (n - m))).tsum_le_tsum
      (fun k ↦ ?_) (a.summable_norm n)
    simp only [SigmaSpace.sub_apply, sigmaSmoothing_apply]
    split_ifs with hk
    · simp only [sub_self, norm_zero, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    · push Not at hk
      have hcast : ((n - m : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hmn
      have hpow : θ ^ (n - m) * Real.exp ((m : ℝ) * k) ≤ Real.exp ((n : ℝ) * k) := by
        rw [← hcast, add_mul, Real.exp_add, Real.exp_nat_mul (k : ℝ) (n - m)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by linarith : 0 ≤ θ) hk.le (n - m)) (Real.exp_pos _).le
      simpa [← mul_assoc] using mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hθ_pos.le)
  rwa [inv_mul_cancel_left₀ hθ_pos.ne'] at h2

end SmoothingSchedule

/-! ### 4. Normalized tame estimates and local injectivity on `SigmaSpace B` -/

section NormalizedTameData

/-- Normalized common-degree tame estimates on a grading ball `{ x | grade d x < δ } ⊆ U` around
`0` in `SigmaSpace B` for `P`, `dP`, the second-order Taylor remainder, and `V`. -/
structure SigmaTameBounds (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (U : Set (SigmaSpace B))
    (P : SigmaSpace B → SigmaSpace B)
    (dP : SigmaSpace B → SigmaSpace B →L[ℝ] SigmaSpace B)
    (V : SigmaSpace B → SigmaSpace B → SigmaSpace B) where
  /-- Common degree shift `d ≥ 1`. -/
  d : ℕ
  /-- Positivity `1 ≤ d`. -/
  hd_pos : 1 ≤ d
  /-- Common ball radius `0 < δ ≤ 1`. -/
  δ : ℝ
  /-- Positivity `0 < δ`. -/
  hδ_pos : 0 < δ
  /-- Upper bound `δ ≤ 1`. -/
  hδ_le : δ ≤ 1
  /-- The ball `{ x | grade d x < δ }` is contained in `U`. -/
  hball_sub : ∀ x : SigmaSpace B, grade d x < δ → x ∈ U
  /-- Level-dependent tame constant `C n ≥ 1`. -/
  C : ℕ → ℝ
  /-- Unit lower bound `1 ≤ C n`. -/
  hC_one : ∀ n : ℕ, 1 ≤ C n
  /-- Tame bound for `P`. -/
  hP_est : ∀ (n : ℕ) (x : SigmaSpace B), grade d x < δ →
    grade n (P x) ≤ C n * (1 + grade (n + d) x)
  /-- Homogeneous tame bound for `dP`. -/
  hdP_est : ∀ (n : ℕ) (x v : SigmaSpace B), grade d x < δ →
    grade n (dP x v) ≤ C n * (grade (n + d) v + (1 + grade (n + d) x) * grade d v)
  /-- Quadratic tame bound for the second-order Taylor remainder of `P`. -/
  hR_est : ∀ (n : ℕ) (x v : SigmaSpace B), grade d x < δ → grade d (x + v) < δ →
    grade n (P (x + v) - P x - dP x v) ≤
      C n * (grade (n + d) v * grade d v + (1 + grade (n + d) x) * (grade d v) ^ 2)
  /-- Homogeneous tame bound for the linear inverse family `V`. -/
  hV_est : ∀ (n : ℕ) (x h : SigmaSpace B), grade d x < δ →
    grade n (V x h) ≤ C n * (grade (n + d) h + (1 + grade (n + d) x) * grade d h)

private lemma taylor_remainder_level_bound
    {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {U : Set (SigmaSpace B)} {P : SigmaSpace B → SigmaSpace B}
    {dP : SigmaSpace B → SigmaSpace B →L[ℝ] SigmaSpace B}
    (hdP : ∀ x ∈ U, BastianiDiff.HasDirectionalDerivAt P (dP x) x)
    {d2 : SigmaSpace B × SigmaSpace B → SigmaSpace B × SigmaSpace B →L[ℝ] SigmaSpace B}
    {W2 : Set ((SigmaSpace B × SigmaSpace B) × SigmaSpace B × SigmaSpace B)}
    {r2 b2 d : ℕ} {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hle2 : r2 + b2 ≤ d)
    (hballU : ∀ x : SigmaSpace B, grade d x < δ → x ∈ U)
    (hB2' : ∀ x v w : SigmaSpace B, grade d x < δ → grade d v < δ → grade d w < δ →
      ((x, v), (w, (0 : SigmaSpace B))) ∈ W2)
    (hd2_cont : ContinuousOn (fun p : (SigmaSpace B × SigmaSpace B) ×
        (SigmaSpace B × SigmaSpace B) ↦ d2 p.1 p.2) ((U ×ˢ Set.univ) ×ˢ Set.univ))
    (hEst2 : IsTameEstimateOn r2 b2
      (fun p : (SigmaSpace B × SigmaSpace B) × (SigmaSpace B × SigmaSpace B) ↦ d2 p.1 p.2) W2)
    (hD2P_deriv : ∀ {x : SigmaSpace B}, x ∈ U → ∀ v w : SigmaSpace B,
      HasDerivAt (fun t : ℝ ↦ dP (x + t • w) v) (d2 (x, v) (w, 0)) 0)
    (hD2P_smul₁ : ∀ {x : SigmaSpace B}, x ∈ U → ∀ (c : ℝ) (v w : SigmaSpace B),
      d2 (x, c • v) (w, 0) = c • d2 (x, v) (w, 0))
    (hD2P_smul₂ : ∀ (x : SigmaSpace B) (c : ℝ) (v w : SigmaSpace B),
      d2 (x, v) (c • w, 0) = c • d2 (x, v) (w, 0))
    (hD2P_zero₁ : ∀ {x : SigmaSpace B}, x ∈ U → ∀ w : SigmaSpace B, d2 (x, 0) (w, 0) = 0)
    (hD2P_zero₂ : ∀ (x v : SigmaSpace B), d2 (x, v) (0, 0) = 0)
    (n : ℕ) :
    ∃ C ≥ 0, ∀ x v : SigmaSpace B, grade d x < δ → grade d (x + v) < δ →
      grade n (P (x + v) - P x - dP x v) ≤
        C * (grade (n + d) v * grade d v + (1 + grade (n + d) x) * (grade d v) ^ 2) := by
  have _ : IsUniformAddGroup (SigmaSpace B) :=
    IsFrechetSpace.isUniformAddGroup ℝ (E := SigmaSpace B)
  have _ := (withSeminorms_grade (E := SigmaSpace B)).continuousSMul
  let D2P : SigmaSpace B → SigmaSpace B → SigmaSpace B → SigmaSpace B :=
    fun x v w ↦ d2 (x, v) (w, 0)
  obtain ⟨C, hC, hb⟩ := isTameEstimateOn_iff.mp hEst2 (n + b2) (Nat.le_add_left b2 n)
  let K₂ : ℝ := C * ((2 / δ) ^ 2 + 2 * (2 / δ))
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨2 * K₂, by positivity, fun x v hx hxv ↦ ?_⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, grade d (x + t • v) < δ := by
    intro t ht
    have hconv : x + t • v = (1 - t) • x + t • (x + v) := by
      rw [smul_add, sub_smul, one_smul]; abel
    rw [hconv]
    calc grade d ((1 - t) • x + t • (x + v))
        ≤ grade d ((1 - t) • x) + grade d (t • (x + v)) := grade_add_le _ _ _
      _ = (1 - t) * grade d x + t * grade d (x + v) := by
          rw [grade_smul, grade_smul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
      _ < (1 - t) * δ + t * δ := by
          by_cases ht0 : t = 0
          · subst ht0; simpa using hx
          · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            have h1 : (1 - t) * grade d x ≤ (1 - t) * δ :=
              mul_le_mul_of_nonneg_left hx.le (by linarith [ht.2])
            have h2 : t * grade d (x + v) < t * δ := mul_lt_mul_of_pos_left hxv ht_pos
            linarith
      _ = δ := by ring
  have hv_d : grade d v ≤ 2 := by
    have hv_eq : v = (x + v) - x := (add_sub_cancel_left x v).symm
    calc grade d v = grade d ((x + v) - x) := by conv_lhs => rw [hv_eq]
      _ ≤ grade d (x + v) + grade d x := grade_sub_le d (x + v) x
      _ ≤ δ + δ := add_le_add hxv.le hx.le
      _ ≤ 2 := by linarith
  refine sigmaSpace_taylor_second_order_le (D2P := D2P)
    (fun t ht ↦ hdP _ (hballU _ (hseg t ht)))
    (fun t ht ↦ hasDerivAt_shift (by
      have h := hD2P_deriv (hballU _ (hseg t ht)) v v
      simpa [add_smul, add_assoc] using h))
    ?_ (by positivity [grade_nonneg (n + d) v, grade_nonneg d v, grade_nonneg (n + d) x]) ?_
  · have hmap_cont : Continuous (fun t : ℝ ↦ ((x + t • v, v), (v, (0 : SigmaSpace B)))) := by
      fun_prop
    exact hd2_cont.comp hmap_cont.continuousOn fun t ht ↦
      ⟨⟨hballU _ (hseg t ht), trivial⟩, trivial⟩
  · intro t ht
    have hxt := hseg t ht
    have hxtU : x + t • v ∈ U := hballU _ hxt
    have hA : 0 ≤ 1 + grade (n + b2 + r2) (x + t • v) := by
      linarith [grade_nonneg (n + b2 + r2) (x + t • v)]
    have hbil := bilinear_homogeneity_bound (B := D2P (x + t • v))
      (hD2P_smul₁ hxtU) (hD2P_smul₂ (x + t • v))
      (hD2P_zero₁ hxtU) (hD2P_zero₂ (x + t • v))
      (fun h ↦ sigmaSpace_eq_zero_of_grade_eq_zero h)
      (n := n + b2) (r := r2) (K := d) (δ := δ) (C := C)
      (A := 1 + grade (n + b2 + r2) (x + t • v)) hδ_pos hC hA fun a₁ a₂ ha₁ ha₂ ↦ by
        have hba := hb ((x + t • v, a₁), (a₂, 0)) (hB2' _ a₁ a₂ hxt ha₁ ha₂)
        simp only [prod_grade, grade_zero, add_zero] at hba
        change grade (n + b2) (D2P (x + t • v) a₁ a₂) ≤ _
        linarith
    have h1 := (grade_mono (Nat.le_add_right n b2) (D2P (x + t • v) v v)).trans (hbil v v)
    have hm_v : grade (n + b2 + r2) v ≤ grade (n + d) v := grade_mono (by omega) v
    have hm_xt : grade (n + b2 + r2) (x + t • v) ≤ grade (n + d) x + grade (n + d) v := by
      calc grade (n + b2 + r2) (x + t • v)
          ≤ grade (n + d) (x + t • v) := grade_mono (by omega) _
        _ ≤ grade (n + d) x + grade (n + d) (t • v) := grade_add_le _ _ _
        _ = grade (n + d) x + t * grade (n + d) v := by
            rw [grade_smul, abs_of_nonneg ht.1]
        _ ≤ grade (n + d) x + 1 * grade (n + d) v :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2 (grade_nonneg _ v))
        _ = grade (n + d) x + grade (n + d) v := by rw [one_mul]
    have hsq : grade d v * grade d v = (grade d v) ^ 2 := (sq _).symm
    have hgd : 0 ≤ grade d v := grade_nonneg d v
    have hgnd : 0 ≤ grade (n + d) v := grade_nonneg (n + d) v
    have hgnx : 0 ≤ grade (n + d) x := grade_nonneg (n + d) x
    have h2 : C * (2 / δ) ^ 2 * (1 + grade (n + b2 + r2) (x + t • v)) * grade d v * grade d v ≤
        C * (2 / δ) ^ 2 * (1 + grade (n + d) x) * (grade d v) ^ 2 +
        2 * C * (2 / δ) ^ 2 * (grade (n + d) v * grade d v) := by
      have hstep1 : (1 + grade (n + b2 + r2) (x + t • v)) * (grade d v) ^ 2 ≤
          (1 + grade (n + d) x + grade (n + d) v) * (grade d v) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hstep2 : grade (n + d) v * (grade d v) ^ 2 ≤ 2 * (grade (n + d) v * grade d v) := by
        calc grade (n + d) v * (grade d v) ^ 2
            = (grade (n + d) v * grade d v) * grade d v := by ring
          _ ≤ (grade (n + d) v * grade d v) * 2 :=
              mul_le_mul_of_nonneg_left hv_d (mul_nonneg hgnd hgd)
          _ = 2 * (grade (n + d) v * grade d v) := by ring
      have hstep3 :
          C * (2 / δ) ^ 2 * ((1 + grade (n + b2 + r2) (x + t • v)) * (grade d v) ^ 2) ≤
          C * (2 / δ) ^ 2 * ((1 + grade (n + d) x) * (grade d v) ^ 2 +
            2 * (grade (n + d) v * grade d v)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h3 : C * (2 / δ) * grade (n + b2 + r2) v * grade d v +
        C * (2 / δ) * grade d v * grade (n + b2 + r2) v ≤
        2 * C * (2 / δ) * (grade (n + d) v * grade d v) := by
      have : grade (n + b2 + r2) v * grade d v ≤ grade (n + d) v * grade d v :=
        mul_le_mul_of_nonneg_right hm_v hgd
      have : 0 ≤ C * (2 / δ) := by positivity
      nlinarith
    have h4 : 2 * C * (2 / δ) ^ 2 + 2 * C * (2 / δ) ≤ 2 * K₂ := by
      dsimp only [K₂]; linarith [show 0 ≤ C * (2 / δ) by positivity]
    have h5 : C * (2 / δ) ^ 2 ≤ 2 * K₂ := by
      dsimp only [K₂]; nlinarith [show 0 ≤ C * (2 / δ) ^ 2 by positivity,
        show 0 ≤ C * (2 / δ) by positivity]
    have h6 : (2 * C * (2 / δ) ^ 2 + 2 * C * (2 / δ)) * (grade (n + d) v * grade d v) +
        C * (2 / δ) ^ 2 * ((1 + grade (n + d) x) * (grade d v) ^ 2) ≤
        2 * K₂ * (grade (n + d) v * grade d v + (1 + grade (n + d) x) * (grade d v) ^ 2) := by
      have ha := mul_le_mul_of_nonneg_right h4 (mul_nonneg hgnd hgd)
      have hb' := mul_le_mul_of_nonneg_right h5
        (mul_nonneg (by linarith : 0 ≤ 1 + grade (n + d) x) (sq_nonneg (grade d v)))
      linarith
    linarith

/-- Existence of normalized common-degree tame estimates `SigmaTameBounds` around `0 ∈ U` for a
tame smooth map `P` with tame smooth inverse family `V`. -/
theorem exists_sigmaTameBounds
    {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {U : Set (SigmaSpace B)} (hU : IsOpen U) (h0U : (0 : SigmaSpace B) ∈ U)
    {P : SigmaSpace B → SigmaSpace B} (hP : IsTameSmoothOn P U)
    {dP : SigmaSpace B → SigmaSpace B →L[ℝ] SigmaSpace B}
    (hdP : ∀ x ∈ U, BastianiDiff.HasDirectionalDerivAt P (dP x) x)
    {V : SigmaSpace B → SigmaSpace B → SigmaSpace B}
    (hV_right : ∀ x ∈ U, ∀ h, dP x (V x h) = h)
    (hV_left : ∀ x ∈ U, ∀ v, V x (dP x v) = v)
    (hV_tame : IsTameSmoothOn (fun p : SigmaSpace B × SigmaSpace B ↦ V p.1 p.2) (U ×ˢ Set.univ)) :
    Nonempty (SigmaTameBounds B U P dP V) := by
  have _ : IsUniformAddGroup (SigmaSpace B) :=
    IsFrechetSpace.isUniformAddGroup ℝ (E := SigmaSpace B)
  have _ := (withSeminorms_grade (E := SigmaSpace B)).continuousSMul
  -- Extract orders 0, 1, 2 from hP and order 0 from hV_tame
  have hP0_map : IsTameMapOn P U := isTameSmoothNatOn_zero.mp (isTameSmoothOn_iff.mp hP 0)
  obtain ⟨_, dP₁, hdP₁, h1_sm⟩ := isTameSmoothNatOn_succ.mp (isTameSmoothOn_iff.mp hP 2)
  obtain ⟨hdP₁_map, d2, hd2, hd2_sm0⟩ := isTameSmoothNatOn_succ.mp h1_sm
  have hd2_map : IsTameMapOn (fun p : (SigmaSpace B × SigmaSpace B) ×
        (SigmaSpace B × SigmaSpace B) ↦ d2 p.1 p.2) ((U ×ˢ Set.univ) ×ˢ Set.univ) :=
    isTameSmoothNatOn_zero.mp hd2_sm0
  have hV_map : IsTameMapOn (fun p : SigmaSpace B × SigmaSpace B ↦ V p.1 p.2) (U ×ˢ Set.univ) :=
    isTameSmoothNatOn_zero.mp (isTameSmoothOn_iff.mp hV_tame 0)
  have hdP_eq : ∀ x ∈ U, dP₁ x = dP x := fun x hx ↦ (hdP₁ x hx).unique (hdP x hx)
  -- Local tame balls around 0 for P, dP₁, d2, V
  obtain ⟨VP, hVPU, hVPo, h0VP, rP, bP, hEstP⟩ := (isTameMapOn_iff.mp hP0_map).2 0 h0U
  obtain ⟨W1, _, hW1o, h0W1, r1, b1, hEst1⟩ :=
    (isTameMapOn_iff.mp hdP₁_map).2 (0, 0) ⟨h0U, trivial⟩
  obtain ⟨W2, _, hW2o, h0W2, r2, b2, hEst2⟩ :=
    (isTameMapOn_iff.mp hd2_map).2 ((0, 0), (0, 0)) ⟨⟨h0U, trivial⟩, trivial⟩
  obtain ⟨WV, _, hWVo, h0WV, rV, bV, hEstV⟩ :=
    (isTameMapOn_iff.mp hV_map).2 (0, 0) ⟨h0U, trivial⟩
  -- Find common grade ball { x | grade s0 x < δ } inside all four neighborhoods
  obtain ⟨kP, δP, hδP, hBP⟩ := exists_grade_ball_subset (hVPo.mem_nhds h0VP)
  obtain ⟨k1, δ1, hδ1, hB1⟩ := exists_grade_ball_subset (hW1o.mem_nhds h0W1)
  obtain ⟨k2, δ2, hδ2, hB2⟩ := exists_grade_ball_subset (hW2o.mem_nhds h0W2)
  obtain ⟨kV, δV, hδV, hBV⟩ := exists_grade_ball_subset (hWVo.mem_nhds h0WV)
  let s₀ : ℕ := max (max kP k1) (max k2 kV)
  let δ : ℝ := min 1 (min δP (min (δ1 / 2) (min (δ2 / 3) (δV / 2))))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 := min_le_left _ _
  have hδ_le_P : δ ≤ δP := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_1 : δ ≤ δ1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_2 : δ ≤ δ2 / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_le_V : δ ≤ δV / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  let d : ℕ := max 1 (max s₀ (max (max (rP + bP) (r1 + b1)) (max (r2 + b2) (rV + bV))))
  have hd_pos : 1 ≤ d := le_max_left _ _
  have hs₀_le_d : s₀ ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hBP' : ∀ x : SigmaSpace B, grade d x < δ → x ∈ VP := fun x hx ↦ hBP (by
    calc grade kP x ≤ grade s₀ x := grade_mono ((le_max_left kP k1).trans (le_max_left _ _)) x
      _ ≤ grade d x := grade_mono hs₀_le_d x
      _ < δ := hx
      _ ≤ δP := hδ_le_P)
  have hB1' : ∀ x v : SigmaSpace B, grade d x < δ → grade d v < δ → (x, v) ∈ W1 := by
    intro x v hx hv
    refine hB1 ?_
    change grade k1 x + grade k1 v < δ1
    have hxk : grade k1 x < δ := (grade_mono
      (((le_max_right kP k1).trans (le_max_left _ _)).trans hs₀_le_d) x).trans_lt hx
    have hvk : grade k1 v < δ := (grade_mono
      (((le_max_right kP k1).trans (le_max_left _ _)).trans hs₀_le_d) v).trans_lt hv
    linarith
  have hB2' : ∀ x v w : SigmaSpace B, grade d x < δ → grade d v < δ → grade d w < δ →
      ((x, v), (w, (0 : SigmaSpace B))) ∈ W2 := by
    intro x v w hx hv hw
    refine hB2 ?_
    change (grade k2 x + grade k2 v) + (grade k2 w + grade k2 (0 : SigmaSpace B)) < δ2
    rw [grade_zero, add_zero]
    have hk2 : k2 ≤ d := ((le_max_left k2 kV).trans (le_max_right _ _)).trans hs₀_le_d
    have hxk : grade k2 x < δ := (grade_mono hk2 x).trans_lt hx
    have hvk : grade k2 v < δ := (grade_mono hk2 v).trans_lt hv
    have hwk : grade k2 w < δ := (grade_mono hk2 w).trans_lt hw
    linarith
  have hBV' : ∀ x h : SigmaSpace B, grade d x < δ → grade d h < δ → (x, h) ∈ WV := by
    intro x h hx hh
    refine hBV ?_
    change grade kV x + grade kV h < δV
    have hkV : kV ≤ d := ((le_max_right k2 kV).trans (le_max_right _ _)).trans hs₀_le_d
    have hxk : grade kV x < δ := (grade_mono hkV x).trans_lt hx
    have hhk : grade kV h < δ := (grade_mono hkV h).trans_lt hh
    linarith
  -- Second directional derivative properties
  have hD2P_deriv : ∀ {x : SigmaSpace B}, x ∈ U → ∀ v w : SigmaSpace B,
      HasDerivAt (fun t : ℝ ↦ dP (x + t • w) v) (d2 (x, v) (w, 0)) 0 := by
    intro x hx v w
    have h1 : HasDerivAt (fun t : ℝ ↦ dP₁ (x + t • w) v) (d2 (x, v) (w, 0)) 0 := by
      simpa using (hd2 (x, v) ⟨hx, trivial⟩).hasDerivAt (w, 0)
    rw [hasDerivAt_iff_tendsto_slope] at h1 ⊢
    have hline : Continuous (fun t : ℝ ↦ x + t • w) := by fun_prop
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, x + t • w ∈ U :=
      ((hline.tendsto' 0 x (by simp)).eventually (hU.mem_nhds hx)).filter_mono nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [hev] with t ht
    rw [zero_add, zero_smul, add_zero, hdP_eq _ ht, hdP_eq x hx]
  have hD2P_smul₁ : ∀ {x : SigmaSpace B}, x ∈ U → ∀ (c : ℝ) (v w : SigmaSpace B),
      d2 (x, c • v) (w, 0) = c • d2 (x, v) (w, 0) := by
    intro x hx c v w
    have h1 := hasDerivAt_iff_tendsto_slope.mp (hD2P_deriv hx (c • v) w)
    have h2 : Tendsto
        (fun h : ℝ ↦ h⁻¹ • (dP (x + (0 + h) • w) (c • v) - dP (x + (0 : ℝ) • w) (c • v)))
        (𝓝[≠] 0) (𝓝 (c • d2 (x, v) (w, 0))) :=
      ((hasDerivAt_iff_tendsto_slope.mp (hD2P_deriv hx v w)).const_smul c).congr fun t ↦ by
        simp only [map_smul, smul_sub]
        rw [smul_comm c t⁻¹, smul_comm c t⁻¹]
    exact tendsto_nhds_unique h1 h2
  have hD2P_smul₂ : ∀ (x : SigmaSpace B) (c : ℝ) (v w : SigmaSpace B),
      d2 (x, v) (c • w, 0) = c • d2 (x, v) (w, 0) := fun x c v w ↦ by
    have hpair : (c • w, (0 : SigmaSpace B)) = c • (w, (0 : SigmaSpace B)) := by simp
    rw [hpair, map_smul]
  have hD2P_zero₁ : ∀ {x : SigmaSpace B}, x ∈ U → ∀ w : SigmaSpace B, d2 (x, 0) (w, 0) = 0 := by
    intro x hx w
    have h1 := hD2P_smul₁ hx 0 0 w
    simpa using h1
  have hD2P_zero₂ : ∀ (x v : SigmaSpace B), d2 (x, v) (0, 0) = 0 := fun x v ↦
    map_zero (d2 (x, v))
  -- Linearity of V x in its second argument for x ∈ U
  have hV_smul : ∀ {x : SigmaSpace B}, x ∈ U → ∀ (c : ℝ) (h : SigmaSpace B),
      V x (c • h) = c • V x h := by
    intro x hx c h
    calc V x (c • h) = V x (c • dP x (V x h)) := by rw [hV_right x hx h]
      _ = V x (dP x (c • V x h)) := by rw [map_smul]
      _ = c • V x h := hV_left x hx _
  -- Extract per-level constants for P, dP, R, V
  have hex_P : ∀ n : ℕ, ∃ C ≥ 0, ∀ x : SigmaSpace B, grade d x < δ →
      grade n (P x) ≤ C * (1 + grade (n + d) x) := by
    intro n
    obtain ⟨C, hC, hb⟩ := isTameEstimateOn_iff.mp hEstP (n + bP) (Nat.le_add_left bP n)
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    have h1 : grade n (P x) ≤ grade (n + bP) (P x) := grade_mono (Nat.le_add_right n bP) (P x)
    have h2 := hb x (hBP' x hx)
    have h3 : n + bP + rP ≤ n + d := by
      have : rP + bP ≤ d :=
        ((le_max_left _ _).trans (le_max_left _ _)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      omega
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (grade_mono h3 x) 1) hC))
  have hex_dP : ∀ n : ℕ, ∃ C ≥ 0, ∀ x v : SigmaSpace B, grade d x < δ →
      grade n (dP x v) ≤ C * (grade (n + d) v + (1 + grade (n + d) x) * grade d v) := by
    intro n
    obtain ⟨C, hC, hb⟩ := isTameEstimateOn_iff.mp hEst1 (n + b1) (Nat.le_add_left b1 n)
    have hle1 : r1 + b1 ≤ d :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨C * max 1 (2 / δ), by positivity, fun x v hx ↦ ?_⟩
    have hxU : x ∈ U := hVPU (hBP' x hx)
    have hlin := linear_homogeneity_bound (L := fun v ↦ dP x v) (fun c v ↦ map_smul (dP x) c v)
      (n := n + b1) (r := r1) (K := d) (δ := δ) (C := C) (A := 1 + grade (n + b1 + r1) x)
      hδ_pos fun w hw ↦ by
        have hbw := hb (x, w) (hB1' x w hx hw)
        rw [hdP_eq x hxU, prod_grade] at hbw
        linarith
    have h1 := (grade_mono (Nat.le_add_right n b1) (dP x v)).trans (hlin v)
    have hmx : grade (n + b1 + r1) x ≤ grade (n + d) x := grade_mono (by omega) x
    have hmv : grade (n + b1 + r1) v ≤ grade (n + d) v := grade_mono (by omega) v
    have h2 : C * (2 / δ) * (1 + grade (n + b1 + r1) x) * grade d v +
        C * grade (n + b1 + r1) v ≤
        C * max 1 (2 / δ) * (grade (n + d) v + (1 + grade (n + d) x) * grade d v) := by
      have hm1 : 1 ≤ max (1 : ℝ) (2 / δ) := le_max_left _ _
      have hm2 : 2 / δ ≤ max (1 : ℝ) (2 / δ) := le_max_right _ _
      have ha : C * (2 / δ) * (1 + grade (n + b1 + r1) x) * grade d v ≤
          C * max 1 (2 / δ) * ((1 + grade (n + d) x) * grade d v) := by
        have hpart1 : C * (2 / δ) ≤ C * max 1 (2 / δ) := mul_le_mul_of_nonneg_left hm2 hC
        have hpart2 : (1 + grade (n + b1 + r1) x) * grade d v ≤
            (1 + grade (n + d) x) * grade d v :=
          mul_le_mul_of_nonneg_right (by linarith) (grade_nonneg d v)
        calc C * (2 / δ) * (1 + grade (n + b1 + r1) x) * grade d v
            = (C * (2 / δ)) * ((1 + grade (n + b1 + r1) x) * grade d v) := by ring
          _ ≤ (C * max 1 (2 / δ)) * ((1 + grade (n + d) x) * grade d v) :=
              mul_le_mul hpart1 hpart2
                (by positivity [grade_nonneg (n + b1 + r1) x, grade_nonneg d v]) (by positivity)
      have hb' : C * grade (n + b1 + r1) v ≤ C * max 1 (2 / δ) * grade (n + d) v := by
        calc C * grade (n + b1 + r1) v ≤ C * grade (n + d) v := mul_le_mul_of_nonneg_left hmv hC
          _ ≤ C * max 1 (2 / δ) * grade (n + d) v :=
              mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right hC hm1) (grade_nonneg (n + d) v)
      linarith
    exact h1.trans h2
  have hex_R : ∀ n : ℕ, ∃ C ≥ 0, ∀ x v : SigmaSpace B, grade d x < δ → grade d (x + v) < δ →
      grade n (P (x + v) - P x - dP x v) ≤
        C * (grade (n + d) v * grade d v + (1 + grade (n + d) x) * (grade d v) ^ 2) := by
    have hle2 : r2 + b2 ≤ d :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    exact fun n ↦ taylor_remainder_level_bound hdP hδ_pos hδ_le hle2 (fun x hx ↦ hVPU (hBP' x hx))
      hB2' (isTameMapOn_iff.mp hd2_map).1 hEst2 hD2P_deriv hD2P_smul₁ hD2P_smul₂ hD2P_zero₁
      hD2P_zero₂ n
  have hex_V : ∀ n : ℕ, ∃ C ≥ 0, ∀ x h : SigmaSpace B, grade d x < δ →
      grade n (V x h) ≤ C * (grade (n + d) h + (1 + grade (n + d) x) * grade d h) := by
    intro n
    obtain ⟨C, hC, hb⟩ := isTameEstimateOn_iff.mp hEstV (n + bV) (Nat.le_add_left bV n)
    have hleV : rV + bV ≤ d :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨C * max 1 (2 / δ), by positivity, fun x h hx ↦ ?_⟩
    have hxU : x ∈ U := hVPU (hBP' x hx)
    have hlin := linear_homogeneity_bound (L := fun h ↦ V x h) (hV_smul hxU)
      (n := n + bV) (r := rV) (K := d) (δ := δ) (C := C) (A := 1 + grade (n + bV + rV) x)
      hδ_pos fun w hw ↦ by
        have hbw := hb (x, w) (hBV' x w hx hw)
        rw [prod_grade] at hbw
        linarith
    have h1 := (grade_mono (Nat.le_add_right n bV) (V x h)).trans (hlin h)
    have hmx : grade (n + bV + rV) x ≤ grade (n + d) x := grade_mono (by omega) x
    have hmh : grade (n + bV + rV) h ≤ grade (n + d) h := grade_mono (by omega) h
    have hm1 : 1 ≤ max (1 : ℝ) (2 / δ) := le_max_left _ _
    have hm2 : 2 / δ ≤ max (1 : ℝ) (2 / δ) := le_max_right _ _
    have ha : C * (2 / δ) * (1 + grade (n + bV + rV) x) * grade d h ≤
        C * max 1 (2 / δ) * ((1 + grade (n + d) x) * grade d h) := by
      calc C * (2 / δ) * (1 + grade (n + bV + rV) x) * grade d h
          = (C * (2 / δ)) * ((1 + grade (n + bV + rV) x) * grade d h) := by ring
        _ ≤ (C * max 1 (2 / δ)) * ((1 + grade (n + d) x) * grade d h) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm2 hC)
              (mul_le_mul_of_nonneg_right (by linarith) (grade_nonneg d h))
              (by positivity [grade_nonneg (n + bV + rV) x, grade_nonneg d h]) (by positivity)
    have hb' : C * grade (n + bV + rV) h ≤ C * max 1 (2 / δ) * grade (n + d) h := by
      calc C * grade (n + bV + rV) h ≤ C * grade (n + d) h := mul_le_mul_of_nonneg_left hmh hC
        _ ≤ C * max 1 (2 / δ) * grade (n + d) h :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hm1) (grade_nonneg (n + d) h)
    linarith
  choose CP _ hCP using hex_P
  choose CdP _ hCdP using hex_dP
  choose CR _ hCR using hex_R
  choose CV _ hCV using hex_V
  let C : ℕ → ℝ := fun n ↦ max 1 (max (max (CP n) (CdP n)) (max (CR n) (CV n)))
  have hC_one : ∀ n, 1 ≤ C n := fun n ↦ le_max_left _ _
  have hCP_le : ∀ n, CP n ≤ C n := fun n ↦
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hCdP_le : ∀ n, CdP n ≤ C n := fun n ↦
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hCR_le : ∀ n, CR n ≤ C n := fun n ↦
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCV_le : ∀ n, CV n ≤ C n := fun n ↦
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  exact ⟨{
    d := d, hd_pos := hd_pos, δ := δ, hδ_pos := hδ_pos, hδ_le := hδ_le
    hball_sub := fun x hx ↦ hVPU (hBP' x hx)
    C := C, hC_one := hC_one
    hP_est := fun n x hx ↦ (hCP n x hx).trans
      (mul_le_mul_of_nonneg_right (hCP_le n) (by linarith [grade_nonneg (n + d) x]))
    hdP_est := fun n x v hx ↦ (hCdP n x v hx).trans
      (mul_le_mul_of_nonneg_right (hCdP_le n)
        (by positivity [grade_nonneg (n + d) v, grade_nonneg (n + d) x, grade_nonneg d v]))
    hR_est := fun n x v hx hxv ↦ (hCR n x v hx hxv).trans
      (mul_le_mul_of_nonneg_right (hCR_le n)
        (by positivity [grade_nonneg (n + d) v, grade_nonneg d v, grade_nonneg (n + d) x]))
    hV_est := fun n x h hx ↦ (hCV n x h hx).trans
      (mul_le_mul_of_nonneg_right (hCV_le n)
        (by positivity [grade_nonneg (n + d) h, grade_nonneg (n + d) x, grade_nonneg d h]))
  }⟩

/-- Local low-norm Lipschitz (hence injectivity) estimate for `P` on the grading ball
`{ x | grade (3 * td.d) x < δ₁ }`. -/
theorem sigmaSpace_local_lipschitz_estimate
    {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {U : Set (SigmaSpace B)} {P : SigmaSpace B → SigmaSpace B}
    {dP : SigmaSpace B → SigmaSpace B →L[ℝ] SigmaSpace B}
    {V : SigmaSpace B → SigmaSpace B → SigmaSpace B}
    (hV_right : ∀ x ∈ U, ∀ h, dP x (V x h) = h)
    (hV_left : ∀ x ∈ U, ∀ v, V x (dP x v) = v)
    (td : SigmaTameBounds B U P dP V)
    {δ₁ : ℝ} (hδ₁_le_half : δ₁ ≤ td.δ / 2) (hδ₁_le_one : δ₁ ≤ 1)
    (hδ₁_small : 18 * td.C td.d * td.C (2 * td.d) * δ₁ ≤ 1 / 2)
    {x₁ x₂ : SigmaSpace B}
    (hx₁ : grade (3 * td.d) x₁ < δ₁) (hx₂ : grade (3 * td.d) x₂ < δ₁) :
    grade td.d (x₂ - x₁) ≤ 6 * td.C td.d * grade (2 * td.d) (P x₂ - P x₁) := by
  have h1 : grade td.d x₁ < td.δ :=
    (grade_mono (by omega : td.d ≤ 3 * td.d) x₁).trans_lt (hx₁.trans_le (by linarith [td.hδ_pos]))
  have h2 : grade td.d x₂ < td.δ :=
    (grade_mono (by omega : td.d ≤ 3 * td.d) x₂).trans_lt (hx₂.trans_le (by linarith [td.hδ_pos]))
  have hx₁U : x₁ ∈ U := td.hball_sub x₁ h1
  let v : SigmaSpace B := x₂ - x₁
  have hxv : x₁ + v = x₂ := add_sub_cancel x₁ x₂
  let R : SigmaSpace B := P x₂ - P x₁ - dP x₁ v
  have hV_sub : ∀ h₁ h₂ : SigmaSpace B, V x₁ (h₁ - h₂) = V x₁ h₁ - V x₁ h₂ := fun h₁ h₂ ↦ by
    calc V x₁ (h₁ - h₂) = V x₁ (dP x₁ (V x₁ h₁) - dP x₁ (V x₁ h₂)) := by
          rw [hV_right x₁ hx₁U h₁, hV_right x₁ hx₁U h₂]
      _ = V x₁ (dP x₁ (V x₁ h₁ - V x₁ h₂)) := by rw [map_sub]
      _ = V x₁ h₁ - V x₁ h₂ := hV_left x₁ hx₁U _
  have hv_eq : v = V x₁ (P x₂ - P x₁) - V x₁ R := by
    rw [← hV_sub]
    have hdiff : P x₂ - P x₁ - R = dP x₁ v := by dsimp only [R]; abel
    rw [hdiff, hV_left x₁ hx₁U v]
  have hV_d : ∀ h : SigmaSpace B, grade td.d (V x₁ h) ≤ 3 * td.C td.d * grade (2 * td.d) h := by
    intro h
    have hVe := td.hV_est td.d x₁ h h1
    have hx1_2d : grade (2 * td.d) x₁ ≤ 1 :=
      (grade_mono (by omega : 2 * td.d ≤ 3 * td.d) x₁).trans (hx₁.le.trans hδ₁_le_one)
    have hdh : grade td.d h ≤ grade (2 * td.d) h := grade_mono (by omega) h
    have heq2 : td.d + td.d = 2 * td.d := by omega
    rw [heq2] at hVe
    have hC0 : 0 ≤ td.C td.d := by linarith [td.hC_one td.d]
    have : grade (2 * td.d) h + (1 + grade (2 * td.d) x₁) * grade td.d h ≤
        3 * grade (2 * td.d) h := by nlinarith [grade_nonneg td.d h]
    nlinarith
  have hR_2d : grade (2 * td.d) R ≤ 6 * td.C (2 * td.d) * δ₁ * grade td.d v := by
    have hRe := td.hR_est (2 * td.d) x₁ v h1 (hxv.symm ▸ h2)
    rw [hxv] at hRe
    have heq3 : 2 * td.d + td.d = 3 * td.d := by omega
    rw [heq3] at hRe
    have hv3 : grade (3 * td.d) v ≤ 2 * δ₁ :=
      (grade_sub_le (3 * td.d) x₂ x₁).trans (by linarith)
    have hvd : grade td.d v ≤ 2 * δ₁ :=
      (grade_mono (by omega : td.d ≤ 3 * td.d) v).trans hv3
    have hx3 : 1 + grade (3 * td.d) x₁ ≤ 2 := by linarith
    have hC2 : 0 ≤ td.C (2 * td.d) := by linarith [td.hC_one (2 * td.d)]
    have hgv : 0 ≤ grade td.d v := grade_nonneg td.d v
    have hsq : (grade td.d v) ^ 2 ≤ (2 * δ₁) * grade td.d v := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hvd hgv
    have hsum : grade (3 * td.d) v * grade td.d v +
        (1 + grade (3 * td.d) x₁) * (grade td.d v) ^ 2 ≤ 6 * δ₁ * grade td.d v := by
      have ha : grade (3 * td.d) v * grade td.d v ≤ 2 * δ₁ * grade td.d v :=
        mul_le_mul_of_nonneg_right hv3 hgv
      have hb : (1 + grade (3 * td.d) x₁) * (grade td.d v) ^ 2 ≤
          2 * ((2 * δ₁) * grade td.d v) := by
        calc (1 + grade (3 * td.d) x₁) * (grade td.d v) ^ 2
            ≤ 2 * (grade td.d v) ^ 2 := mul_le_mul_of_nonneg_right hx3 (sq_nonneg _)
          _ ≤ 2 * ((2 * δ₁) * grade td.d v) := mul_le_mul_of_nonneg_left hsq (by norm_num)
      linarith
    calc grade (2 * td.d) R
        ≤ td.C (2 * td.d) * (grade (3 * td.d) v * grade td.d v +
            (1 + grade (3 * td.d) x₁) * (grade td.d v) ^ 2) := hRe
      _ ≤ td.C (2 * td.d) * (6 * δ₁ * grade td.d v) := mul_le_mul_of_nonneg_left hsum hC2
      _ = 6 * td.C (2 * td.d) * δ₁ * grade td.d v := by ring
  have htri : grade td.d v ≤ grade td.d (V x₁ (P x₂ - P x₁)) + grade td.d (V x₁ R) := by
    conv_lhs => rw [hv_eq]
    exact grade_sub_le td.d _ _
  have hVR : grade td.d (V x₁ R) ≤ (1 / 2) * grade td.d v := by
    calc grade td.d (V x₁ R) ≤ 3 * td.C td.d * grade (2 * td.d) R := hV_d R
      _ ≤ 3 * td.C td.d * (6 * td.C (2 * td.d) * δ₁ * grade td.d v) :=
          mul_le_mul_of_nonneg_left hR_2d (by linarith [td.hC_one td.d])
      _ = (18 * td.C td.d * td.C (2 * td.d) * δ₁) * grade td.d v := by ring
      _ ≤ (1 / 2) * grade td.d v := mul_le_mul_of_nonneg_right hδ₁_small (grade_nonneg td.d v)
  have hVP := hV_d (P x₂ - P x₁)
  linarith

end NormalizedTameData

end PaperLib.TameFrechet
