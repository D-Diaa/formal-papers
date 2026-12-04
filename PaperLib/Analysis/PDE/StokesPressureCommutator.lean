/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesPressureCompactness
public import PaperLib.Analysis.PDE.StokesPressurePatch

import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Liu–Liu–Pego Stokes Pressure Commutator Estimate

This module establishes the global Liu–Liu–Pego Stokes pressure commutator estimate on connected
bounded $C^{k,\gamma}$ ($k \ge 2$) domains `Ω ⊆ ℝ^d` (`2 ≤ d`), assembling the localized
single-patch commutator bound from `StokesPressurePatch` and the compactness `L²` pressure bound
from `StokesPressureCompactness`:

- `stokes_pressure_commutator_estimate`: for every `ε > 0`, there exists `C ≥ 0` such that
  for all `u ∈ H² ∩ H¹₀(Ω; ℝ^d)`,
  `‖stokesPressureGradL u‖² ≤ (1 / 2 + ε) * ‖vecRealLaplacianL u‖²`
  `  + C * ‖sobolevGradL u₁‖²`.

Unit-ball witnesses and zero-Dirichlet-trace sharpness counterexamples live in
`PaperLib.Analysis.EllipticBoundarySystems.StokesPressureWitnesses`.

## Main declarations

* `TauCeti.PDE.stokes_pressure_commutator_estimate`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv NNReal

namespace TauCeti.PDE

section StokesPressureCommutatorEstimate

private lemma sum_patches_theta_sq_integral_le {d k : ℕ} {η_s : ℝ} {G : Type*}
    [NormedAddCommGroup G] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (P : QuadraticBoundaryPartition d k η_s Ω)
    (f : Lp G 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∑ m : Fin P.n,
        ∫ x in (Ω : Set _), (P.patches m).θ x ^ 2 * ‖f x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  have hint : ∀ m : Fin P.n,
      Integrable (fun x ↦ (P.patches m).θ x ^ 2 * ‖f x‖ ^ 2) μΩ := fun m ↦
    integrable_theta_sq_mul_norm_sq (P.patches m).hθ_cd.continuous (P.patches m).hθ_bd f
  rw [← Lp.integral_norm_sq_eq_norm_sq f, ← integral_finsetSum Finset.univ fun m _ ↦ hint m]
  refine integral_mono_ae (integrable_finsetSum Finset.univ fun m _ ↦ hint m)
    (Lp.memLp f).norm.integrable_sq ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
  rw [← Finset.sum_mul]
  have hle : ∑ m : Fin P.n, (P.patches m).θ x ^ 2 ≤ 1 := by
    linarith [P.hsum_sq x (subset_closure hxΩ), sq_nonneg (P.θ₀ x)]
  exact mul_le_of_le_one_left (sq_nonneg _) hle

private lemma sum_mul_le_sqrt_sum_sq' {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∑ i, a i * b i ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b)

private lemma sum_patches_norms_bound {d k : ℕ} {η_s C_CZ : ℝ}
    (hη_s : 0 < η_s) (hη_s_le : η_s ≤ 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hcz : ∀ u : SobolevHkVec Ω 2, (∀ i : Fin d, HasZeroDirichletTrace (u i)) →
      ‖u‖ ≤ C_CZ * ‖vecRealLaplacianL u‖) (hC_CZ : 0 ≤ C_CZ)
    (P : QuadraticBoundaryPartition d k η_s Ω)
    (C_pt : Fin P.n → ℝ) (hC_pt : ∀ m, 0 ≤ C_pt m)
    (u : SobolevHkVec Ω 2) (hu_dir : ∀ i : Fin d, HasZeroDirichletTrace (u i))
    (p_s : W1p volume Ω 2) :
    let K₀ : ℝ := ∑ m : Fin P.n, C_pt m
    let A_lap : Fin P.n → ℝ := fun m ↦
      Real.sqrt (∫ x in (Ω : Set _), (P.patches m).θ x ^ 2 * ‖vecRealLaplacianL u x‖ ^ 2)
    let A_hess : Fin P.n → ℝ := fun m ↦ Real.sqrt (∑ i : Fin d,
      ∫ x in (Ω : Set _), (P.patches m).θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2)
    let A_dgl : Fin P.n → ℝ := fun m ↦ Real.sqrt (∫ x in (Ω : Set _),
      (P.patches m).θ x ^ 2 * ‖divGradSubLaplacianL u x‖ ^ 2)
    let P_grad : Fin P.n → ℝ := fun m ↦
      Real.sqrt (∫ x in (Ω : Set _), (P.patches m).θ x ^ 2 * ‖W1p.gradient p_s x‖ ^ 2)
    let P_val : Fin P.n → ℝ := fun m ↦
      Real.sqrt (∫ x in (Ω : Set _), (P.patches m).θ x ^ 2 * |W1p.value p_s x| ^ 2)
    let q_grad : Fin P.n → ℝ := fun m ↦
      Real.sqrt ((1 + η_s) ^ 3 * P_grad m ^ 2 + C_pt m * ‖W1p.value p_s‖ ^ 2)
    Real.sqrt (∑ m : Fin P.n, A_lap m ^ 2) ≤ ‖vecRealLaplacianL u‖ ∧
    Real.sqrt (∑ m : Fin P.n, A_hess m ^ 2) ≤ C_CZ * ‖vecRealLaplacianL u‖ ∧
    ‖divGradSubLaplacianL u‖ ≤
      ‖(divGradSubLaplacianL (Ω := Ω))‖ * C_CZ * ‖vecRealLaplacianL u‖ ∧
    Real.sqrt (∑ m : Fin P.n, A_dgl m ^ 2) ≤
      ‖(divGradSubLaplacianL (Ω := Ω))‖ * C_CZ * ‖vecRealLaplacianL u‖ ∧
    Real.sqrt (∑ m : Fin P.n, P_val m ^ 2) ≤ ‖W1p.value p_s‖ ∧
    Real.sqrt (∑ m : Fin P.n, q_grad m ^ 2) ≤
      (1 + η_s) ^ 2 * ‖W1p.gradient p_s‖ + Real.sqrt K₀ * ‖W1p.value p_s‖ ∧
    Real.sqrt (∑ m : Fin P.n, q_grad m ^ 2) ≤
      4 * ‖W1p.gradient p_s‖ + Real.sqrt K₀ * ‖W1p.value p_s‖ := by
  intro K₀ A_lap A_hess A_dgl P_grad P_val q_grad
  let C_dgl := ‖(divGradSubLaplacianL (Ω := Ω))‖
  have hC_dgl : 0 ≤ C_dgl := norm_nonneg _
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg fun m _ ↦ hC_pt m
  have hAlap_sum : Real.sqrt (∑ m : Fin P.n, A_lap m ^ 2) ≤ ‖vecRealLaplacianL u‖ := by
    refine (Real.sqrt_le_sqrt (le_of_eq_of_le ?_ (sum_patches_theta_sq_integral_le P
      (vecRealLaplacianL u)))).trans_eq (Real.sqrt_sq (norm_nonneg _))
    exact Finset.sum_congr rfl fun m _ ↦
      Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hAhess_sum :
      Real.sqrt (∑ m : Fin P.n, A_hess m ^ 2) ≤ C_CZ * ‖vecRealLaplacianL u‖ := by
    have hsq : ∑ m : Fin P.n, A_hess m ^ 2 ≤ (C_CZ * ‖vecRealLaplacianL u‖) ^ 2 := by
      have hsq_m : ∀ m : Fin P.n, A_hess m ^ 2 = ∑ i : Fin d, ∫ x in (Ω : Set _),
          (P.patches m).θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2 := fun m ↦
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      simp_rw [hsq_m]
      rw [Finset.sum_comm]
      calc ∑ i : Fin d, ∑ m : Fin P.n,
            ∫ x in (Ω : Set _), (P.patches m).θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2
          ≤ ∑ i : Fin d, ‖Wkp.iteratedGradient 1 (u i)‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ sum_patches_theta_sq_integral_le P _
        _ ≤ ∑ i : Fin d, ‖u i‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
              (Wkp.norm_iteratedGradient_le 1 (u i)) 2
        _ = ‖u‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ u).symm
        _ ≤ (C_CZ * ‖vecRealLaplacianL u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hcz u hu_dir) 2
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hC_CZ (norm_nonneg _)))
  have hdgl_norm : ‖divGradSubLaplacianL u‖ ≤ C_dgl * C_CZ * ‖vecRealLaplacianL u‖ :=
    ((divGradSubLaplacianL (Ω := Ω)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_left (hcz u hu_dir) hC_dgl) |>.trans_eq (by ring)
  have hAdgl_sum : Real.sqrt (∑ m : Fin P.n, A_dgl m ^ 2) ≤
      C_dgl * C_CZ * ‖vecRealLaplacianL u‖ := by
    have h1 : Real.sqrt (∑ m : Fin P.n, A_dgl m ^ 2) ≤ ‖divGradSubLaplacianL u‖ := by
      refine (Real.sqrt_le_sqrt (le_of_eq_of_le ?_ (sum_patches_theta_sq_integral_le P
        (divGradSubLaplacianL u)))).trans_eq (Real.sqrt_sq (norm_nonneg _))
      exact Finset.sum_congr rfl fun m _ ↦
        Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact h1.trans hdgl_norm
  have hPval_sum : Real.sqrt (∑ m : Fin P.n, P_val m ^ 2) ≤ ‖W1p.value p_s‖ := by
    have h1 : ∑ m : Fin P.n, P_val m ^ 2 ≤ ‖W1p.value p_s‖ ^ 2 := by
      refine (Finset.sum_le_sum fun m _ ↦ le_of_eq ?_).trans
        (sum_patches_theta_sq_integral_le P (W1p.value p_s))
      rw [Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      simp_rw [Real.norm_eq_abs]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hPgrad_sum : ∑ m : Fin P.n, P_grad m ^ 2 ≤ ‖W1p.gradient p_s‖ ^ 2 := by
    refine (Finset.sum_le_sum fun m _ ↦ le_of_eq ?_).trans
      (sum_patches_theta_sq_integral_le P (W1p.gradient p_s))
    exact Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hqgrad_sum : Real.sqrt (∑ m : Fin P.n, q_grad m ^ 2) ≤
      (1 + η_s) ^ 2 * ‖W1p.gradient p_s‖ + Real.sqrt K₀ * ‖W1p.value p_s‖ := by
    have hsq1 : ∑ m : Fin P.n, q_grad m ^ 2 ≤
        (1 + η_s) ^ 3 * ‖W1p.gradient p_s‖ ^ 2 + K₀ * ‖W1p.value p_s‖ ^ 2 := by
      have hterm : ∀ m : Fin P.n,
          q_grad m ^ 2 = (1 + η_s) ^ 3 * P_grad m ^ 2 + C_pt m * ‖W1p.value p_s‖ ^ 2 :=
        fun m ↦ by have hCm := hC_pt m; exact Real.sq_sqrt (by positivity)
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left hPgrad_sum (pow_nonneg (by linarith) 3)) le_rfl
    have hpow : (1 + η_s) ^ 3 ≤ ((1 + η_s) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (1 + η_s)]
    have h1 : (1 + η_s) ^ 3 * ‖W1p.gradient p_s‖ ^ 2 ≤
        ((1 + η_s) ^ 2 * ‖W1p.gradient p_s‖) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    have hk_sq : K₀ * ‖W1p.value p_s‖ ^ 2 = (Real.sqrt K₀ * ‖W1p.value p_s‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK₀]
    have h2 : 0 ≤ 2 * ((1 + η_s) ^ 2 * ‖W1p.gradient p_s‖) *
        (Real.sqrt K₀ * ‖W1p.value p_s‖) := by positivity
    have hsq2 : (1 + η_s) ^ 3 * ‖W1p.gradient p_s‖ ^ 2 + K₀ * ‖W1p.value p_s‖ ^ 2 ≤
        ((1 + η_s) ^ 2 * ‖W1p.gradient p_s‖ + Real.sqrt K₀ * ‖W1p.value p_s‖) ^ 2 := by
      linarith [show
        ((1 + η_s) ^ 2 * ‖W1p.gradient p_s‖ + Real.sqrt K₀ * ‖W1p.value p_s‖) ^ 2 =
          ((1 + η_s) ^ 2 * ‖W1p.gradient p_s‖) ^ 2 +
          (Real.sqrt K₀ * ‖W1p.value p_s‖) ^ 2 +
          2 * ((1 + η_s) ^ 2 * ‖W1p.gradient p_s‖) *
            (Real.sqrt K₀ * ‖W1p.value p_s‖) by ring]
    exact (Real.sqrt_le_sqrt (hsq1.trans hsq2)).trans_eq (Real.sqrt_sq (by positivity))
  have hqgrad_sum4 : Real.sqrt (∑ m : Fin P.n, q_grad m ^ 2) ≤
      4 * ‖W1p.gradient p_s‖ + Real.sqrt K₀ * ‖W1p.value p_s‖ :=
    hqgrad_sum.trans (add_le_add (mul_le_mul_of_nonneg_right
      (by nlinarith [hη_s, hη_s_le]) (norm_nonneg _)) le_rfl)
  exact ⟨hAlap_sum, hAhess_sum, hdgl_norm, hAdgl_sum, hPval_sum, hqgrad_sum, hqgrad_sum4⟩

private lemma sum_patches_stokes_commutator_bound {d k : ℕ} {η_s γ C_CZ : ℝ}
    (hd : 0 < d) (hk : 2 ≤ k) (hη_s : 0 < η_s) (hη_s_le : η_s ≤ 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain k γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcz : ∀ u : SobolevHkVec Ω 2, (∀ i : Fin d, HasZeroDirichletTrace (u i)) →
      ‖u‖ ≤ C_CZ * ‖vecRealLaplacianL u‖) (hC_CZ : 0 ≤ C_CZ)
    (P : QuadraticBoundaryPartition d k η_s Ω) :
    let c_tilde := 4 * (3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2) * C_CZ +
      ‖(divGradSubLaplacianL (Ω := Ω))‖ * C_CZ)
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (u : SobolevHkVec Ω 2) (p_s : W1p volume Ω 2),
        (∀ i : Fin d, HasZeroDirichletTrace (u i)) →
        W1p.gradientL p_s = stokesPressureGradL hd hΩ.isBoundedLipschitzDomain u →
        ‖stokesPressureGradL hd hΩ.isBoundedLipschitzDomain u‖ ^ 2 ≤
          ((1 + η_s) ^ 2 / Real.sqrt 2 + η_s * c_tilde) * ‖vecRealLaplacianL u‖ *
            ‖stokesPressureGradL hd hΩ.isBoundedLipschitzDomain u‖ +
          K₁ * ‖vecRealLaplacianL u‖ * ‖W1p.value p_s‖ +
          K₂ * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ *
            (‖stokesPressureGradL hd hΩ.isBoundedLipschitzDomain u‖ +
              ‖W1p.value p_s‖) := by
  intro c_tilde
  let C_dgl := ‖(divGradSubLaplacianL (Ω := Ω))‖
  have hC_dgl : 0 ≤ C_dgl := norm_nonneg _
  choose C_pt K_loc hC_pt hK_loc hpatch using
    fun m : Fin P.n ↦ single_patch_commutator_bound hd hk hη_s hη_s_le hΩ (P.patches m)
  let K₀ : ℝ := ∑ m : Fin P.n, C_pt m
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg fun m _ ↦ hC_pt m
  let K_loc_sum : ℝ := Real.sqrt (∑ m : Fin P.n, K_loc m ^ 2)
  let M_θ_sum : ℝ := Real.sqrt (∑ m : Fin P.n, (P.patches m).mTheta ^ 2)
  let K₁ : ℝ := (Real.sqrt K₀ + 1) / Real.sqrt 2 +
    (3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2) * C_CZ + C_dgl * C_CZ) * Real.sqrt K₀ +
    3 * Real.sqrt d * d * C_CZ / Real.sqrt 2 + M_θ_sum * C_dgl * C_CZ
  let K₂ : ℝ := K_loc_sum * (4 + Real.sqrt K₀ + 1)
  refine ⟨K₁, K₂, by positivity, by positivity, fun u p_s hu_dir hp_grad ↦ ?_⟩
  have hp_norm :
      ‖W1p.gradient p_s‖ = ‖stokesPressureGradL hd hΩ.isBoundedLipschitzDomain u‖ := by
    rw [← hp_grad, W1p.gradientL_apply]
  have hsplit := w1p_partition_sum_eq P p_s
  let hθ₀_bcd : IsBoundedContDiff 1 P.θ₀ :=
    IsBoundedContDiff.of_hasCompactSupport (P.hθ₀_cd.of_le (by simp)) P.hθ₀_cpt
  let hθ_bcd : ∀ m : Fin P.n, IsBoundedContDiff 1 (P.patches m).θ := fun m ↦
    IsBoundedContDiff.of_hasCompactSupport ((P.patches m).hθ_cd.of_le (by simp))
      (P.patches m).hθ_cpt
  let q₀ := w1pBoundedSMulL (Ω := Ω) hθ₀_bcd (w1pBoundedSMulL (Ω := Ω) hθ₀_bcd p_s)
  let q_θ : Fin P.n → W1p volume Ω 2 := fun m ↦
    w1pBoundedSMulL (Ω := Ω) (hθ_bcd m) (w1pBoundedSMulL (Ω := Ω) (hθ_bcd m) p_s)
  have hq₀_mem : q₀ ∈ w1p0Submodule volume Ω 2 :=
    mem_w1p0Submodule_of_tsupport_subset_open hd hΩ.isBoundedLipschitzDomain hθ₀_bcd
      P.hθ₀_supp _
  have h_energy : ‖stokesPressureGradL hd hΩ.isBoundedLipschitzDomain u‖ ^ 2 =
      ∑ m : Fin P.n, ⟪divGradSubLaplacianL u, W1p.gradient (q_θ m)⟫_ℝ := by
    have h_inner :
        ⟪stokesPressureGradL hd hΩ.isBoundedLipschitzDomain u, W1p.gradientL p_s⟫_ℝ =
          ⟪W1p.gradient p_s, W1p.gradient p_s⟫_ℝ := by
      rw [← hp_grad, W1p.gradientL_apply]
    rw [← hp_norm, ← real_inner_self_eq_norm_sq, ← h_inner,
      inner_stokesPressureGradL_gradient hd hΩ.isBoundedLipschitzDomain u p_s, hsplit,
      map_add, map_sum, inner_add_right,
      inner_divGradSubLaplacianL_gradient_eq_zero_of_mem_w1p0 u hq₀_mem, zero_add, inner_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [W1p.gradientL_apply]
  let A_lap : Fin P.n → ℝ := fun m ↦
    Real.sqrt (∫ x in (Ω : Set _), (P.patches m).θ x ^ 2 * ‖vecRealLaplacianL u x‖ ^ 2)
  let A_hess : Fin P.n → ℝ := fun m ↦ Real.sqrt (∑ i : Fin d,
    ∫ x in (Ω : Set _), (P.patches m).θ x ^ 2 * ‖Wkp.iteratedGradient 1 (u i) x‖ ^ 2)
  let A_dgl : Fin P.n → ℝ := fun m ↦ Real.sqrt (∫ x in (Ω : Set _),
    (P.patches m).θ x ^ 2 * ‖divGradSubLaplacianL u x‖ ^ 2)
  let P_grad : Fin P.n → ℝ := fun m ↦
    Real.sqrt (∫ x in (Ω : Set _), (P.patches m).θ x ^ 2 * ‖W1p.gradient p_s x‖ ^ 2)
  let P_val : Fin P.n → ℝ := fun m ↦
    Real.sqrt (∫ x in (Ω : Set _), (P.patches m).θ x ^ 2 * |W1p.value p_s x| ^ 2)
  let q_grad : Fin P.n → ℝ := fun m ↦
    Real.sqrt ((1 + η_s) ^ 3 * P_grad m ^ 2 + C_pt m * ‖W1p.value p_s‖ ^ 2)
  have hsum_le : ‖stokesPressureGradL hd hΩ.isBoundedLipschitzDomain u‖ ^ 2 ≤
      ∑ m : Fin P.n, ((1 / Real.sqrt 2 * A_lap m + η_s *
          (3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2) * A_hess m + A_dgl m)) * q_grad m +
        (1 / Real.sqrt 2 * A_lap m + 3 * Real.sqrt d * d * η_s / Real.sqrt 2 * A_hess m +
          (P.patches m).mTheta * ‖divGradSubLaplacianL u‖) * P_val m +
        K_loc m * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ *
          (q_grad m + P_val m)) := by
    rw [h_energy]
    exact Finset.sum_le_sum fun m _ ↦ (le_abs_self _).trans (hpatch m u hu_dir p_s)
  obtain ⟨hAlap_sum, hAhess_sum, hdgl_norm, hAdgl_sum, hPval_sum, hqgrad_sum, hqgrad_sum4⟩ :=
    sum_patches_norms_bound hη_s hη_s_le hcz hC_CZ P C_pt hC_pt u hu_dir p_s
  rw [hp_norm] at hqgrad_sum hqgrad_sum4
  let Δ := ‖vecRealLaplacianL u‖
  let P_n := ‖stokesPressureGradL hd hΩ.isBoundedLipschitzDomain u‖
  let V := ‖W1p.value p_s‖
  let G := ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖
  have hcs1 :
      ∑ m : Fin P.n, A_lap m * q_grad m ≤ Δ * ((1 + η_s) ^ 2 * P_n + Real.sqrt K₀ * V) :=
    (sum_mul_le_sqrt_sum_sq' A_lap q_grad).trans
      (mul_le_mul hAlap_sum hqgrad_sum (Real.sqrt_nonneg _) (norm_nonneg _))
  have hcs2 : ∑ m : Fin P.n, A_hess m * q_grad m ≤ C_CZ * Δ * (4 * P_n + Real.sqrt K₀ * V) :=
    (sum_mul_le_sqrt_sum_sq' A_hess q_grad).trans
      (mul_le_mul hAhess_sum hqgrad_sum4 (Real.sqrt_nonneg _) (mul_nonneg hC_CZ (norm_nonneg _)))
  have hcs3 : ∑ m : Fin P.n, A_dgl m * q_grad m ≤
      C_dgl * C_CZ * Δ * (4 * P_n + Real.sqrt K₀ * V) :=
    (sum_mul_le_sqrt_sum_sq' A_dgl q_grad).trans
      (mul_le_mul hAdgl_sum hqgrad_sum4 (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg hC_dgl hC_CZ) (norm_nonneg _)))
  have hcs4 : ∑ m : Fin P.n, A_lap m * P_val m ≤ Δ * V :=
    (sum_mul_le_sqrt_sum_sq' A_lap P_val).trans
      (mul_le_mul hAlap_sum hPval_sum (Real.sqrt_nonneg _) (norm_nonneg _))
  have hcs5 : ∑ m : Fin P.n, A_hess m * P_val m ≤ C_CZ * Δ * V :=
    (sum_mul_le_sqrt_sum_sq' A_hess P_val).trans
      (mul_le_mul hAhess_sum hPval_sum (Real.sqrt_nonneg _) (mul_nonneg hC_CZ (norm_nonneg _)))
  have hcs6 : ∑ m : Fin P.n, (P.patches m).mTheta * P_val m ≤ M_θ_sum * V :=
    (sum_mul_le_sqrt_sum_sq' (fun m ↦ (P.patches m).mTheta) P_val).trans
      (mul_le_mul_of_nonneg_left hPval_sum (Real.sqrt_nonneg _))
  have hcs7 : ∑ m : Fin P.n, K_loc m * q_grad m ≤ K_loc_sum * (4 * P_n + Real.sqrt K₀ * V) :=
    (sum_mul_le_sqrt_sum_sq' K_loc q_grad).trans
      (mul_le_mul_of_nonneg_left hqgrad_sum4 (Real.sqrt_nonneg _))
  have hcs8 : ∑ m : Fin P.n, K_loc m * P_val m ≤ K_loc_sum * V :=
    (sum_mul_le_sqrt_sum_sq' K_loc P_val).trans
      (mul_le_mul_of_nonneg_left hPval_sum (Real.sqrt_nonneg _))
  have hsum_expand :
      ∑ m : Fin P.n, ((1 / Real.sqrt 2 * A_lap m + η_s *
          (3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2) * A_hess m + A_dgl m)) * q_grad m +
        (1 / Real.sqrt 2 * A_lap m + 3 * Real.sqrt d * d * η_s / Real.sqrt 2 * A_hess m +
          (P.patches m).mTheta * ‖divGradSubLaplacianL u‖) * P_val m +
        K_loc m * G * (q_grad m + P_val m)) =
      (1 / Real.sqrt 2 * (∑ m, A_lap m * q_grad m) +
        1 / Real.sqrt 2 * (∑ m, A_lap m * P_val m)) +
      (η_s * (3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2)) * (∑ m, A_hess m * q_grad m) +
        η_s * (∑ m, A_dgl m * q_grad m)) +
      3 * Real.sqrt d * d * η_s / Real.sqrt 2 * (∑ m, A_hess m * P_val m) +
      ‖divGradSubLaplacianL u‖ * (∑ m, (P.patches m).mTheta * P_val m) +
      G * ((∑ m, K_loc m * q_grad m) + (∑ m, K_loc m * P_val m)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hbd_1 : 1 / Real.sqrt 2 * (∑ m, A_lap m * q_grad m) +
        1 / Real.sqrt 2 * (∑ m, A_lap m * P_val m) ≤
      ((1 + η_s) ^ 2 / Real.sqrt 2) * Δ * P_n +
        ((Real.sqrt K₀ + 1) / Real.sqrt 2) * Δ * V := by
    have h1 := mul_le_mul_of_nonneg_left hcs1 (by positivity : 0 ≤ 1 / Real.sqrt 2)
    have h2 := mul_le_mul_of_nonneg_left hcs4 (by positivity : 0 ≤ 1 / Real.sqrt 2)
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hbd_2 : η_s * (3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2)) *
        (∑ m, A_hess m * q_grad m) + η_s * (∑ m, A_dgl m * q_grad m) ≤
      η_s * c_tilde * Δ * P_n +
        ((3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2) * C_CZ + C_dgl * C_CZ) *
          Real.sqrt K₀) * Δ * V := by
    have h1 := mul_le_mul_of_nonneg_left hcs2
      (by positivity : 0 ≤ η_s * (3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2)))
    have h2 := mul_le_mul_of_nonneg_left hcs3 hη_s.le
    have hη_v : η_s * ((3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2) * C_CZ + C_dgl * C_CZ) *
        Real.sqrt K₀ * Δ * V) ≤
        ((3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2) * C_CZ + C_dgl * C_CZ) *
          Real.sqrt K₀) * Δ * V :=
      mul_le_of_le_one_left (by positivity) hη_s_le
    calc η_s * (3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2)) * (∑ m, A_hess m * q_grad m) +
          η_s * (∑ m, A_dgl m * q_grad m)
        ≤ η_s * (3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2)) *
            (C_CZ * Δ * (4 * P_n + Real.sqrt K₀ * V)) +
          η_s * (C_dgl * C_CZ * Δ * (4 * P_n + Real.sqrt K₀ * V)) := add_le_add h1 h2
      _ = η_s * c_tilde * Δ * P_n + η_s *
            ((3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2) * C_CZ + C_dgl * C_CZ) *
              Real.sqrt K₀ * Δ * V) := by dsimp only [c_tilde]; ring
      _ ≤ _ := add_le_add le_rfl hη_v
  have hbd_3 : 3 * Real.sqrt d * d * η_s / Real.sqrt 2 * (∑ m, A_hess m * P_val m) ≤
      (3 * Real.sqrt d * d * C_CZ / Real.sqrt 2) * Δ * V := by
    have h1 := mul_le_mul_of_nonneg_left hcs5
      (by positivity : 0 ≤ 3 * Real.sqrt d * d * η_s / Real.sqrt 2)
    have h2 : 3 * Real.sqrt d * d * η_s / Real.sqrt 2 * (C_CZ * Δ * V) ≤
        (3 * Real.sqrt d * d * C_CZ / Real.sqrt 2) * Δ * V := by
      rw [show 3 * Real.sqrt d * d * η_s / Real.sqrt 2 * (C_CZ * Δ * V) =
          η_s * ((3 * Real.sqrt d * d * C_CZ / Real.sqrt 2) * Δ * V) by ring]
      exact mul_le_of_le_one_left (by positivity) hη_s_le
    exact h1.trans h2
  have hbd_4 : ‖divGradSubLaplacianL u‖ * (∑ m, (P.patches m).mTheta * P_val m) ≤
      (M_θ_sum * C_dgl * C_CZ) * Δ * V := by
    have h1 := mul_le_mul_of_nonneg_left hcs6 (norm_nonneg (divGradSubLaplacianL u))
    have hM_nn : 0 ≤ M_θ_sum := Real.sqrt_nonneg _
    have h2 := mul_le_mul_of_nonneg_right hdgl_norm
      (mul_nonneg hM_nn (norm_nonneg (W1p.value p_s)))
    exact (h1.trans h2).trans_eq (by ring)
  have hbd_5 : G * ((∑ m, K_loc m * q_grad m) + (∑ m, K_loc m * P_val m)) ≤
      K₂ * G * (P_n + V) := by
    have hG_nn : 0 ≤ G := norm_nonneg _
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hcs7 hcs8) hG_nn
    have h2 : K_loc_sum * (4 * P_n + Real.sqrt K₀ * V) + K_loc_sum * V ≤
        K₂ * (P_n + V) := by
      have hK_nn : 0 ≤ K_loc_sum := Real.sqrt_nonneg _
      have hP_nn : 0 ≤ P_n := norm_nonneg _
      have hV_nn : 0 ≤ V := norm_nonneg _
      have hsub : K₂ * (P_n + V) - (K_loc_sum * (4 * P_n + Real.sqrt K₀ * V) + K_loc_sum * V) =
          K_loc_sum * ((Real.sqrt K₀ + 1) * P_n + 4 * V) := by dsimp only [K₂]; ring
      exact sub_nonneg.mp (hsub ▸ mul_nonneg hK_nn (add_nonneg
        (mul_nonneg (add_nonneg (Real.sqrt_nonneg K₀) zero_le_one) hP_nn)
        (mul_nonneg (by norm_num) hV_nn)))
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hG_nn)).trans_eq (by ring)
  rw [hsum_expand] at hsum_le
  have htot := add_le_add (add_le_add (add_le_add (add_le_add hbd_1 hbd_2) hbd_3) hbd_4) hbd_5
  exact hsum_le.trans (htot.trans_eq (by dsimp only [K₁]; ring))

private lemma young_absorb_stokes_commutator {ε : ℝ} (hε : 0 < ε) {c_tilde : ℝ}
    (hc : 0 ≤ c_tilde) :
    ∃ η_s : ℝ, 0 < η_s ∧ η_s ≤ 1 ∧
      ∀ (K₁ K₂ : ℝ), 0 ≤ K₁ → 0 ≤ K₂ →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (C_δ : ℝ), 0 ≤ C_δ →
            ∃ C : ℝ, 0 ≤ C ∧
              ∀ (P Δ V G : ℝ), 0 ≤ P → 0 ≤ Δ → 0 ≤ V → 0 ≤ G →
                P ^ 2 ≤ ((1 + η_s) ^ 2 / Real.sqrt 2 + η_s * c_tilde) * Δ * P +
                  K₁ * Δ * V + K₂ * G * (P + V) →
                V ≤ δ * Δ + C_δ * G →
                P ^ 2 ≤ (1 / 2 + ε) * Δ ^ 2 + C * G ^ 2 := by
  let r : ℝ := min (1 / 2 : ℝ) (ε / (2 + ε))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_eps : r ≤ ε / (2 + ε) := min_le_right _ _
  let η_s : ℝ := min 1 (r / (3 + c_tilde * Real.sqrt 2 + 1))
  have hη_pos : 0 < η_s := lt_min one_pos (div_pos hr_pos (by positivity))
  have hη_le1 : η_s ≤ 1 := min_le_left _ _
  have hη_r : η_s * (3 + c_tilde * Real.sqrt 2) ≤ r := by
    have hle : η_s ≤ r / (3 + c_tilde * Real.sqrt 2 + 1) := min_le_right _ _
    have hd1 : 0 < 3 + c_tilde * Real.sqrt 2 + 1 := by positivity
    calc η_s * (3 + c_tilde * Real.sqrt 2)
        ≤ (r / (3 + c_tilde * Real.sqrt 2 + 1)) * (3 + c_tilde * Real.sqrt 2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ ≤ (r / (3 + c_tilde * Real.sqrt 2 + 1)) * (3 + c_tilde * Real.sqrt 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hr_pos.le hd1.le)
      _ = r := div_mul_cancel₀ _ hd1.ne'
  let β : ℝ := (1 + η_s) ^ 2 + η_s * (c_tilde * Real.sqrt 2)
  have hβ_le : β ≤ 1 + r := by nlinarith
  let τ : ℝ := 1 - β / 2
  have hτ_pos : 1 / 4 ≤ τ := by dsimp only [τ]; linarith
  have hβτ : β / 4 ≤ (1 / 2 + ε / 2) * τ := by
    have h1 : r * (2 + ε) ≤ ε := (le_div_iff₀ (by positivity)).mp hr_eps
    have h2 : (1 + r) / 4 ≤ (1 / 2 + ε / 2) * (1 - (1 + r) / 2) := by nlinarith
    have h3 : (1 / 2 + ε / 2) * (1 - (1 + r) / 2) ≤ (1 / 2 + ε / 2) * τ :=
      mul_le_mul_of_nonneg_left (by dsimp only [τ]; linarith) (by positivity)
    linarith
  refine ⟨η_s, hη_pos, hη_le1, fun K₁ K₂ hK₁ hK₂ ↦ ?_⟩
  let δ : ℝ := (ε * τ) / (8 * (K₁ + 1))
  have hδ_pos : 0 < δ := div_pos (mul_pos hε (by linarith)) (by positivity)
  refine ⟨δ, hδ_pos, fun C_δ hC_δ ↦ ?_⟩
  let t : ℝ := (ε * τ) / (4 * (1 + ε))
  have ht_pos : 0 < t := div_pos (mul_pos hε (by linarith)) (by positivity)
  have ht_lt : t < τ := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  let L : ℝ := τ - t
  have hL_pos : 0 < L := sub_pos.mpr ht_lt
  let t_Δ : ℝ := (ε * τ) / 8
  have htΔ_pos : 0 < t_Δ := div_pos (mul_pos hε (by linarith)) (by positivity)
  let C : ℝ := (K₂ ^ 2 / (4 * t) + (K₁ * C_δ + K₂ * δ) ^ 2 / (4 * t_Δ) + K₂ * C_δ) / L
  refine ⟨C, by positivity, fun P Δ V G hP hΔ hV hG hP2 hV_bd ↦ ?_⟩
  have hlead : ((1 + η_s) ^ 2 / Real.sqrt 2 + η_s * c_tilde) * Δ * P ≤
      (β / 4) * Δ ^ 2 + (β / 2) * P ^ 2 := by
    have heq : ((1 + η_s) ^ 2 / Real.sqrt 2 + η_s * c_tilde) * Δ * P =
        (β / Real.sqrt 2) * Δ * P := by
      dsimp only [β]
      field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
    have hsq : 0 ≤ (β / 4) * (Δ - Real.sqrt 2 * P) ^ 2 :=
      mul_nonneg (by dsimp only [β]; positivity) (sq_nonneg _)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have h2s : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      rw [div_eq_div_iff (Real.sqrt_ne_zero'.mpr zero_lt_two) two_ne_zero, one_mul, ← sq, hs2]
    have hexp : (β / 4) * Δ ^ 2 + (β / 2) * P ^ 2 - (β / Real.sqrt 2) * Δ * P =
        (β / 4) * (Δ - Real.sqrt 2 * P) ^ 2 := by
      rw [show β / Real.sqrt 2 = β * (1 / Real.sqrt 2) from div_eq_mul_one_div _ _, h2s]
      linear_combination -(β / 4) * P ^ 2 * hs2
    linarith
  have hGP : K₂ * G * P ≤ t * P ^ 2 + (K₂ ^ 2 / (4 * t)) * G ^ 2 := by
    have hsq : 0 ≤ (K₂ * G - 2 * t * P) ^ 2 := sq_nonneg _
    have hd : K₂ * G * P = t * P ^ 2 + (K₂ ^ 2 / (4 * t)) * G ^ 2 -
        (K₂ * G - 2 * t * P) ^ 2 / (4 * t) := by
      field_simp; ring
    linarith [div_nonneg hsq (by positivity : 0 ≤ 4 * t)]
  have hV_term : K₁ * Δ * V + K₂ * G * V ≤
      K₁ * δ * Δ ^ 2 + (K₁ * C_δ + K₂ * δ) * Δ * G + K₂ * C_δ * G ^ 2 := by
    have h1 :=
      mul_le_mul_of_nonneg_left hV_bd (add_nonneg (mul_nonneg hK₁ hΔ) (mul_nonneg hK₂ hG))
    linarith [h1]
  have hDG : (K₁ * C_δ + K₂ * δ) * Δ * G ≤
      t_Δ * Δ ^ 2 + ((K₁ * C_δ + K₂ * δ) ^ 2 / (4 * t_Δ)) * G ^ 2 := by
    have hsq : 0 ≤ ((K₁ * C_δ + K₂ * δ) * G - 2 * t_Δ * Δ) ^ 2 := sq_nonneg _
    have hd : (K₁ * C_δ + K₂ * δ) * Δ * G =
        t_Δ * Δ ^ 2 + ((K₁ * C_δ + K₂ * δ) ^ 2 / (4 * t_Δ)) * G ^ 2 -
          ((K₁ * C_δ + K₂ * δ) * G - 2 * t_Δ * Δ) ^ 2 / (4 * t_Δ) := by
      field_simp; ring
    linarith [div_nonneg hsq (by positivity : 0 ≤ 4 * t_Δ)]
  have hKδ : K₁ * δ ≤ (ε * τ) / 8 := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show K₁ ≤ K₁ + 1 by linarith)
      (by positivity : 0 ≤ ε * τ)]
  have h_coeff : β / 4 + K₁ * δ + t_Δ ≤ (1 / 2 + ε) * L := by
    have ht_bd : (1 / 2 + ε) * t ≤ (ε * τ) / 4 := by
      have h1 : t * (4 * (1 + ε)) = ε * τ := div_mul_cancel₀ _ (by positivity)
      nlinarith
    dsimp only [L, t_Δ]
    linarith
  have hL_ineq : L * P ^ 2 ≤ (β / 4 + K₁ * δ + t_Δ) * Δ ^ 2 + (L * C) * G ^ 2 := by
    have hLC :
        L * C = K₂ ^ 2 / (4 * t) + (K₁ * C_δ + K₂ * δ) ^ 2 / (4 * t_Δ) + K₂ * C_δ :=
      mul_div_cancel₀ _ hL_pos.ne'
    rw [hLC]
    have hsplit : K₂ * G * (P + V) = K₂ * G * P + K₂ * G * V := by ring
    dsimp only [L, τ]
    linarith [hP2, hlead, hGP, hV_term, hDG, hsplit]
  have hL_final : L * P ^ 2 ≤ L * ((1 / 2 + ε) * Δ ^ 2 + C * G ^ 2) := by
    have hΔ_mul := mul_le_mul_of_nonneg_right h_coeff (sq_nonneg Δ)
    linarith
  exact le_of_mul_le_mul_left hL_final hL_pos

/-- **Liu–Liu–Pego Stokes pressure commutator estimate**: on any connected bounded
$C^{k,\gamma}$ domain `Ω ⊆ ℝ^d` (`d ≥ 2`, `k ≥ 2`), for every `ε > 0` there exists
`C ≥ 0` such that every `u ∈ H² ∩ H¹₀(Ω; ℝ^d)` satisfies
`‖stokesPressureGradL u‖² ≤ (1 / 2 + ε) * ‖vecRealLaplacianL u‖²`
`  + C * ‖sobolevGradL u₁‖²`. -/
theorem stokes_pressure_commutator_estimate {d k : ℕ} {γ : ℝ} (hk : 2 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain k γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : SobolevHkVec Ω 2, (∀ i : Fin d, HasZeroDirichletTrace (u i)) →
        ‖stokesPressureGradL (Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim)
            hΩ.isBoundedLipschitzDomain u‖ ^ 2 ≤
          (1 / 2 + ε) * ‖vecRealLaplacianL u‖ ^ 2 +
            C * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u)‖ ^ 2 := by
  have hd : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  obtain ⟨C_CZ, hC_CZ, hcz⟩ :=
    exists_w22_norm_le_vecRealLaplacianL_of_hasZeroDirichletTrace hk hΩ
  let c_tilde : ℝ := 4 * (3 * (Real.sqrt d * d / Real.sqrt 2 + 2 * d ^ 2) * C_CZ +
    ‖(divGradSubLaplacianL (Ω := Ω))‖ * C_CZ)
  obtain ⟨η_s, hη_pos, hη_le1, hyoung⟩ :=
    young_absorb_stokes_commutator hε (by positivity : 0 ≤ c_tilde)
  obtain ⟨P⟩ := exists_quadratic_boundary_partition hd hk hΩ hη_pos
  obtain ⟨K₁, K₂, hK₁, hK₂, hsum_bd⟩ :=
    sum_patches_stokes_commutator_bound hd hk hη_pos hη_le1 hΩ hcz hC_CZ.le P
  obtain ⟨δ, hδ, hyoung_δ⟩ := hyoung K₁ K₂ hK₁ hK₂
  obtain ⟨C_δ, hC_δ, hval_bd⟩ := exists_norm_value_stokesPressure_le hk hΩ hconn hδ
  obtain ⟨C, hC, hfinal⟩ := hyoung_δ C_δ hC_δ
  refine ⟨C, hC, fun u hu_dir ↦ ?_⟩
  obtain ⟨p_s, hp_mean, hp_grad, _⟩ :=
    exists_stokesPressure_zeroMean hd hΩ.isBoundedLipschitzDomain hconn.nonempty u
  exact hfinal _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (hsum_bd u p_s hu_dir hp_grad) (hval_bd u p_s hu_dir hp_mean hp_grad)

end StokesPressureCommutatorEstimate

end TauCeti.PDE
