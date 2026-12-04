module

public import PaperLib.Analysis.QuantitativeRectifiability.BiLipschitzLP

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Integral.CalderonZygmund.InnerProductSpace

/-!
# Calderón–Zygmund Weak-$(1, 1)$ and Hausdorff $L^2$ Bounds on Bi-Lipschitz Images

This module builds on `MeasureTheory.bilipschitz_squareFunction_volume_L2` to establish:
1. `MeasureTheory.bilipschitz_squareFunction_weak11`: verifying Hörmander's condition for the
   $\ell^2(\mathbb{Z})$-valued finite-scale kernel $k_S(u, v)$, invoking the Calderón–Zygmund
   weak-$(1, 1)$ theorem `TauCeti.exists_mul_volume_lt_enorm_le_of_hormander`, and pulling back
   via the Area formula (`lintegral_range_bilipschitz_eq`, `integral_range_bilipschitz_eq`)
   yields the uniform weak-$(1, 1)$ square-function bound on
   $(\Gamma, \mathcal{H}^d \llcorner_\Gamma)$.
2. `MeasureTheory.bilipschitz_squareFunction_hausdorff_L2`: area-formula transfer of the volume
   $L^2$ square-function bound to $d$-dimensional Hausdorff measure on $\mathrm{range}(g)$.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section BiLipschitzCZHelpers

/-- Pointwise norm-squared identity for finite sums of orthogonal basis elements in
`lp (fun _ : ℤ ↦ ℝ) 2`. -/
private theorem lp_two_norm_sq_finset_sum (S : Finset ℤ) (c : ℤ → ℝ) :
    ‖∑ k ∈ S, lp.single (2 : ℝ≥0∞) k (c k)‖ ^ 2 = ∑ k ∈ S, c k ^ 2 := by
  let v : lp (fun _ : ℤ ↦ ℝ) 2 := ∑ k ∈ S, lp.single (2 : ℝ≥0∞) k (c k)
  have hv_apply : ∀ j : ℤ, v j = if j ∈ S then c j else 0 := fun j ↦ by
    have h1 := congr_fun (lp.coeFn_sum (fun k ↦ lp.single (2 : ℝ≥0∞) k (c k)) S) j
    change v j = _
    rw [h1, Finset.sum_apply]
    simp_rw [lp.coeFn_single]
    exact Finset.sum_pi_single j c S
  have hnorm := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v
  have htoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htoReal] at hnorm
  have htsum : ∑' j : ℤ, ‖v j‖ ^ (2 : ℝ) = ∑ k ∈ S, c k ^ 2 := by
    have heq : (fun j : ℤ ↦ ‖v j‖ ^ (2 : ℝ)) =
        fun j ↦ if j ∈ S then c j ^ 2 else 0 := by
      ext j
      rw [hv_apply j]
      by_cases hj : j ∈ S
      · simp [hj, sq_abs]
      · simp [hj]
    rw [heq, tsum_eq_sum (s := S) (fun j hj ↦ by simp [hj])]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  rw [hnorm, htsum, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  norm_num

/-- Each coordinate embedding `lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k` has operator
norm at most `1`. -/
private theorem norm_singleCLM_le_one (k : ℤ) :
    have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    ‖lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k‖ ≤ 1 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [lp.singleContinuousLinearMap_apply,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), one_mul]

/-- Geometric tail sum bound for powers `((2 : ℝ) ^ (-k)) ^ (d + 1)` over `k ≥ k₀`. -/
private theorem sum_zpow_neg_pow_le_of_ge {d : ℕ} (S : Finset ℤ) (k₀ : ℤ) :
    ∑ k ∈ S.filter (fun k ↦ k₀ ≤ k), ((2 : ℝ) ^ (-k)) ^ (d + 1) ≤
      2 * ((2 : ℝ) ^ (-k₀)) ^ (d + 1) := by
  let S' := S.filter (fun k ↦ k₀ ≤ k)
  let T : Finset ℕ := S'.image (fun k ↦ (k - k₀).toNat)
  have hsum_eq : ∑ k ∈ S', ((2 : ℝ) ^ (-k)) ^ (d + 1) =
      ((2 : ℝ) ^ (-k₀)) ^ (d + 1) * ∑ n ∈ T, (((2 : ℝ) ^ (d + 1))⁻¹) ^ n := by
    rw [Finset.mul_sum]
    symm
    refine (Finset.sum_image (f := fun n : ℕ ↦
        ((2 : ℝ) ^ (-k₀)) ^ (d + 1) * (((2 : ℝ) ^ (d + 1))⁻¹) ^ n) ?_).trans ?_
    · intro a ha b hb hab
      dsimp only at hab
      have ha' : k₀ ≤ a := (Finset.mem_filter.mp ha).2
      have hb' : k₀ ≤ b := (Finset.mem_filter.mp hb).2
      omega
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k₀ ≤ k := (Finset.mem_filter.mp hk).2
      have hsplit : (-k : ℤ) = -k₀ + -((k - k₀).toNat : ℤ) := by omega
      rw [hsplit, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow]
      congr 1
      rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm, pow_mul, inv_pow]
  have hgeom : ∑ n ∈ T, (((2 : ℝ) ^ (d + 1))⁻¹) ^ n ≤ 2 := by
    let M : ℕ := T.sup id + 1
    have hsub : T ⊆ Finset.range M := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    have hq_le : ((2 : ℝ) ^ (d + 1))⁻¹ ≤ (1 / 2 : ℝ) := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (d + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le d))
      rw [one_div]
      exact inv_anti₀ zero_lt_two h2
    calc ∑ n ∈ T, (((2 : ℝ) ^ (d + 1))⁻¹) ^ n
        ≤ ∑ n ∈ Finset.range M, (((2 : ℝ) ^ (d + 1))⁻¹) ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ ∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ n :=
          Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (by positivity) hq_le n
      _ = 2 - 2 * (1 / 2 : ℝ) ^ M := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
      _ ≤ 2 := by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M by positivity]
  rw [hsum_eq]
  calc ((2 : ℝ) ^ (-k₀)) ^ (d + 1) * ∑ n ∈ T, (((2 : ℝ) ^ (d + 1))⁻¹) ^ n
      ≤ ((2 : ℝ) ^ (-k₀)) ^ (d + 1) * 2 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * ((2 : ℝ) ^ (-k₀)) ^ (d + 1) := mul_comm _ _

/-- Dyadic-annulus integral bound for `dist v v' / dist u v' ^ (d + 1)` on the exterior
`{u | 2 * dist v v' < dist u v'}`. -/
private theorem lintegral_hormander_decay_le {d : ℕ} (hd : 1 ≤ d)
    (v v' : EuclideanSpace ℝ (Fin d)) :
    let ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
    ∫⁻ u in {u : EuclideanSpace ℝ (Fin d) | 2 * dist v v' < dist u v'},
      ENNReal.ofReal (dist v v' / dist u v' ^ (d + 1)) ≤
      ENNReal.ofReal (ω * (2 : ℝ) ^ d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    intro h
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w ⟨0, hd⟩) h
    simp at this
  set B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  have hB₁_lt : volume B₁ < ⊤ := measure_ball_lt_top
  set ω : ℝ := (volume B₁).toReal
  have hω_nn : 0 ≤ ω := ENNReal.toReal_nonneg
  have hω_eq : volume B₁ = ENNReal.ofReal ω := (ENNReal.ofReal_toReal hB₁_lt.ne).symm
  by_cases hvv' : v = v'
  · subst hvv'
    simp only [dist_self, zero_div, ENNReal.ofReal_zero, lintegral_zero, zero_le]
  · set δ : ℝ := dist v v'
    have hδ_pos : 0 < δ := dist_pos.mpr hvv'
    let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
      {u | (2 : ℝ) ^ (n + 1) * δ ≤ dist u v' ∧ dist u v' < (2 : ℝ) ^ (n + 2) * δ}
    have hcov : {u : EuclideanSpace ℝ (Fin d) | 2 * δ < dist u v'} ⊆ ⋃ n : ℕ, A n := by
      intro u hu
      have hgt : 2 * δ < dist u v' := hu
      have hpos : 0 < dist u v' / (2 * δ) :=
        div_pos (lt_of_le_of_lt (by positivity) hgt) (by positivity)
      have hgt1 : 1 < dist u v' / (2 * δ) := (one_lt_div (by positivity)).mpr hgt
      set m : ℤ := ⌊Real.logb 2 (dist u v' / (2 * δ))⌋
      have hm_nn : 0 ≤ m := Int.floor_nonneg.mpr (Real.logb_nonneg (by norm_num) hgt1.le)
      have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nn
      refine Set.mem_iUnion.mpr ⟨m.toNat, ?_, ?_⟩
      · have hlog_ge : (m : ℝ) ≤ Real.logb 2 (dist u v' / (2 * δ)) := Int.floor_le _
        have hpow : (2 : ℝ) ^ m.toNat ≤ dist u v' / (2 * δ) := by
          have h1 : (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 (dist u v' / (2 * δ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_ge
          rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_intCast, ← hcast,
            zpow_natCast] at h1
          exact h1
        have h2 := (le_div_iff₀ (show 0 < 2 * δ by positivity)).mp hpow
        rw [pow_succ]; linarith
      · have hlog_lt : Real.logb 2 (dist u v' / (2 * δ)) < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have hpow : dist u v' / (2 * δ) < (2 : ℝ) ^ (m.toNat + 1) := by
          have h1 : (2 : ℝ) ^ Real.logb 2 (dist u v' / (2 * δ)) < (2 : ℝ) ^ ((m : ℝ) + 1) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog_lt
          rw [Real.rpow_logb (by norm_num) (by norm_num) hpos,
            show ((m : ℝ) + 1) = (((m.toNat + 1 : ℕ) : ℤ) : ℝ) by
              push_cast; rw [← Int.cast_natCast, hcast],
            Real.rpow_intCast, zpow_natCast] at h1
          exact h1
        have h2 := (div_lt_iff₀ (show 0 < 2 * δ by positivity)).mp hpow
        rw [pow_succ]; linarith
    have hstep : ∀ n : ℕ,
        ∫⁻ u in A n, ENNReal.ofReal (δ / dist u v' ^ (d + 1)) ≤
          ENNReal.ofReal (ω * (2 : ℝ) ^ d) * ENNReal.ofReal (((2 : ℝ) ^ (n + 1))⁻¹) := fun n ↦ by
      have hsub : A n ⊆ Metric.closedBall v' ((2 : ℝ) ^ (n + 2) * δ) := fun u hu ↦
        Metric.mem_closedBall.mpr hu.2.le
      have hA_meas : MeasurableSet (A n) :=
        (measurableSet_le measurable_const
          (continuous_id.dist continuous_const).measurable).inter
          (measurableSet_lt (continuous_id.dist continuous_const).measurable measurable_const)
      calc ∫⁻ u in A n, ENNReal.ofReal (δ / dist u v' ^ (d + 1))
          ≤ ∫⁻ _ in A n, ENNReal.ofReal (δ / ((2 : ℝ) ^ (n + 1) * δ) ^ (d + 1)) := by
            refine setLIntegral_mono' hA_meas fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
            exact div_le_div_of_nonneg_left hδ_pos.le (by positivity)
              (pow_le_pow_left₀ (by positivity) hu.1 (d + 1))
        _ = ENNReal.ofReal (δ / ((2 : ℝ) ^ (n + 1) * δ) ^ (d + 1)) * volume (A n) := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal (δ / ((2 : ℝ) ^ (n + 1) * δ) ^ (d + 1)) *
              volume (Metric.closedBall v' ((2 : ℝ) ^ (n + 2) * δ)) :=
            mul_le_mul_right (measure_mono hsub) _
        _ = ENNReal.ofReal (δ / ((2 : ℝ) ^ (n + 1) * δ) ^ (d + 1)) *
              (ENNReal.ofReal (((2 : ℝ) ^ (n + 2) * δ) ^ d) * ENNReal.ofReal ω) := by
            rw [Measure.addHaar_closedBall volume v' (by positivity),
              finrank_euclideanSpace_fin, hω_eq]
        _ = ENNReal.ofReal (ω * (2 : ℝ) ^ d) * ENNReal.ofReal (((2 : ℝ) ^ (n + 1))⁻¹) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h2p : (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
            rw [h2p, mul_pow, mul_pow, mul_pow, pow_succ]
            have hne1 : ((2 : ℝ) ^ (n + 1)) ^ d ≠ 0 := by positivity
            have hne2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
            have hne3 : δ ^ d ≠ 0 := by positivity
            have hne4 : δ ≠ 0 := hδ_pos.ne'
            field_simp [hne1, hne2, hne3, hne4]
            ring
    have hgeom_tsum : ∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (n + 1))⁻¹) = 1 := by
      have hrw : ∀ n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (n + 1))⁻¹) =
          (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n := fun n ↦ by
        rw [pow_succ, mul_inv, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.inv_pow, mul_comm]
      simp_rw [hrw]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have hsub1 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_inv_of_pos zero_lt_two, ← ENNReal.ofReal_sub _ (by norm_num)]
        norm_num
      rw [hsub1, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    calc ∫⁻ u in {u : EuclideanSpace ℝ (Fin d) | 2 * δ < dist u v'},
          ENNReal.ofReal (δ / dist u v' ^ (d + 1))
        ≤ ∫⁻ u in ⋃ n : ℕ, A n, ENNReal.ofReal (δ / dist u v' ^ (d + 1)) :=
          lintegral_mono_set hcov
      _ ≤ ∑' n : ℕ, ∫⁻ u in A n, ENNReal.ofReal (δ / dist u v' ^ (d + 1)) :=
          lintegral_iUnion_le A _
      _ ≤ ∑' n : ℕ,
            ENNReal.ofReal (ω * (2 : ℝ) ^ d) * ENNReal.ofReal (((2 : ℝ) ^ (n + 1))⁻¹) :=
          tsum_le_tsum hstep
      _ = ENNReal.ofReal (ω * (2 : ℝ) ^ d) *
            ∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (n + 1))⁻¹) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (ω * (2 : ℝ) ^ d) := by rw [hgeom_tsum, mul_one]

/-- Finite-scale $\ell^2(\mathbb{Z})$-valued Calderón–Zygmund operator and Hörmander kernel
associated to a global bi-Lipschitz map $g : \mathbb{R}^d \to \mathbb{R}^N$. -/
private theorem bilipschitz_finiteScale_cz_weak {d N : ℕ} (hd : 1 ≤ d)
    {L₁ L₂ : ℝ≥0} (hL₁ : 0 < (L₁ : ℝ)) (hL₂ : 0 < (L₂ : ℝ))
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : IsSmoothCompactOddKernel ψ)
    {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hL2 : ∀ ⦃g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)⦄,
      LipschitzWith L₁ g → AntilipschitzWith L₂ g →
      ∀ ⦃f : EuclideanSpace ℝ (Fin d) → ℝ⦄, MemLp f 2 volume →
        (∑' k : ℤ, ∫⁻ u : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal
            ((∫ v : EuclideanSpace ℝ (Fin d),
              dyadicScaledKernel d ψ k (g u - g v) * f v) ^ 2)) ≤
        ENNReal.ofReal C₂ *
          ∫⁻ v : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (f v ^ 2)) :
    ∃ A_cz : ℝ≥0,
      ∀ ⦃g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)⦄,
        LipschitzWith L₁ g → AntilipschitzWith L₂ g →
        ∀ (S : Finset ℤ) ⦃φ : EuclideanSpace ℝ (Fin d) → ℝ⦄, MemLp φ 2 volume →
          ∀ {t : ℝ}, 0 < t →
            ENNReal.ofReal t * volume {u : EuclideanSpace ℝ (Fin d) |
              t < Real.sqrt (∑ k ∈ S,
                (∫ v : EuclideanSpace ℝ (Fin d),
                  dyadicScaledKernel d ψ k (g u - g v) * φ v) ^ 2)} ≤
              (A_cz : ℝ≥0∞) * ∫⁻ v : EuclideanSpace ℝ (Fin d), ENNReal.ofReal |φ v| := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    intro h
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w ⟨0, hd⟩) h
    simp at this
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨R_ψ, M_ψ, L_ψ, hR_ge, hM_ge, hL_ge, hψ_supp, hψ_sup, hψ_lip⟩ :=
    hψ.exists_support_sup_lip_bounds
  have hR_pos : 0 < R_ψ := by linarith
  have hM_pos : 0 < M_ψ := by linarith
  have hL_pos : 0 < L_ψ := by linarith
  set ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω_pos : 0 < ω := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
    measure_ball_lt_top.ne
  let M_op : ℝ := Real.sqrt C₂
  have hMop_pos : 0 < M_op := Real.sqrt_pos.mpr hC₂_pos
  let C_H : ℝ := 2 * L_ψ * (L₁ : ℝ) * (2 * (L₂ : ℝ) * R_ψ) ^ (d + 1)
  let B_H : ℝ := C_H * (ω * (2 : ℝ) ^ d)
  have hCH_pos : 0 < C_H := by dsimp [C_H]; positivity
  have hBH_pos : 0 < B_H := by dsimp [B_H]; positivity
  let F := lp (fun _ : ℤ ↦ ℝ) 2
  obtain ⟨A_cz, hCZ⟩ := TauCeti.exists_mul_volume_lt_enorm_le_of_hormander
    (V := EuclideanSpace ℝ (Fin d)) (E := ℝ) (F := F)
    (M := ENNReal.ofReal M_op) (B := ENNReal.ofReal B_H)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨A_cz, fun g hg_lip hg_anti S φ₀ hφ₀ t ht ↦ ?_⟩
  have hψk_cont : ∀ k : ℤ, Continuous (dyadicScaledKernel d ψ k) := fun k ↦
    continuous_const.mul (hψ.contDiff.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-k))))
  have hψk_supp : ∀ (k : ℤ) (z : EuclideanSpace ℝ (Fin N)),
      R_ψ * (2 : ℝ) ^ k ≤ ‖z‖ → dyadicScaledKernel d ψ k z = 0 := fun k z hz ↦ by
    rw [dyadicScaledKernel_apply]
    have h1 : R_ψ ≤ ‖(2 : ℝ) ^ (-k) • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc R_ψ = (2 : ℝ) ^ (-k) * (R_ψ * (2 : ℝ) ^ k) := by
            rw [zpow_neg]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
        _ ≤ (2 : ℝ) ^ (-k) * ‖z‖ := mul_le_mul_of_nonneg_left hz (by positivity)
    rw [hψ_supp _ h1, mul_zero]
  have hψk_sup : ∀ (k : ℤ) (z : EuclideanSpace ℝ (Fin N)),
      |dyadicScaledKernel d ψ k z| ≤ M_ψ * ((2 : ℝ) ^ (-k)) ^ d := fun k z ↦ by
    rw [dyadicScaledKernel_apply, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hψ_sup _) (by positivity)
  have hψk_lip : ∀ (k : ℤ) (z₁ z₂ : EuclideanSpace ℝ (Fin N)),
      |dyadicScaledKernel d ψ k z₁ - dyadicScaledKernel d ψ k z₂| ≤
        L_ψ * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖z₁ - z₂‖ := fun k z₁ z₂ ↦ by
    rw [dyadicScaledKernel_apply, dyadicScaledKernel_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity)]
    calc ((2 : ℝ) ^ (-k)) ^ d * |ψ ((2 : ℝ) ^ (-k) • z₁) - ψ ((2 : ℝ) ^ (-k) • z₂)|
        ≤ ((2 : ℝ) ^ (-k)) ^ d *
            (L_ψ * ‖(2 : ℝ) ^ (-k) • z₁ - (2 : ℝ) ^ (-k) • z₂‖) :=
          mul_le_mul_of_nonneg_left (hψ_lip _ _) (by positivity)
      _ = L_ψ * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖z₁ - z₂‖ := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), pow_succ]; ring
  have hker_mem2 : ∀ (k : ℤ) (u : EuclideanSpace ℝ (Fin d)),
      MemLp (fun v : EuclideanSpace ℝ (Fin d) ↦
        dyadicScaledKernel d ψ k (g u - g v)) 2 volume := fun k u ↦ by
    refine memLp_two_of_lintegral_ofReal_sq_lt_top
      (((hψk_cont k).comp (continuous_const.sub hg_lip.continuous)).aestronglyMeasurable) ?_
    calc ∫⁻ v, ENNReal.ofReal (dyadicScaledKernel d ψ k (g u - g v) ^ 2)
        ≤ ∫⁻ _ in Metric.closedBall u ((L₂ : ℝ) * R_ψ * (2 : ℝ) ^ k),
            ENNReal.ofReal ((M_ψ * ((2 : ℝ) ^ (-k)) ^ d) ^ 2) := by
          rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
          refine lintegral_mono fun v ↦ ?_
          by_cases hv : v ∈ Metric.closedBall u ((L₂ : ℝ) * R_ψ * (2 : ℝ) ^ k)
          · rw [Set.indicator_of_mem hv]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hψk_sup k _) 2
          · rw [Set.indicator_of_notMem hv]
            have hgt : (L₂ : ℝ) * R_ψ * (2 : ℝ) ^ k < ‖u - v‖ := by
              rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hv; exact hv
            have hanti := hg_anti.le_mul_dist u v
            rw [dist_eq_norm, dist_eq_norm] at hanti
            have hge : R_ψ * (2 : ℝ) ^ k ≤ ‖g u - g v‖ :=
              le_of_mul_le_mul_left (by nlinarith : (L₂ : ℝ) * (R_ψ * (2 : ℝ) ^ k) ≤
                (L₂ : ℝ) * ‖g u - g v‖) hL₂
            rw [hψk_supp k _ hge]; simp
      _ = ENNReal.ofReal ((M_ψ * ((2 : ℝ) ^ (-k)) ^ d) ^ 2) *
            volume (Metric.closedBall u ((L₂ : ℝ) * R_ψ * (2 : ℝ) ^ k)) := by
          rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  let Q_S : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → F :=
    fun φ u ↦
      ∑ k ∈ S, lp.single (2 : ℝ≥0∞) k (∫ v, dyadicScaledKernel d ψ k (g u - g v) * φ v)
  have hQS_memLp : ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), MemLp φ 2 volume →
      MemLp (Q_S φ) 2 volume ∧
      eLpNorm (Q_S φ) 2 volume ≤ ENNReal.ofReal M_op * eLpNorm φ 2 volume := by
    intro φ hφ
    let φm := hφ.aestronglyMeasurable.mk φ
    have hφm_m : Measurable φm := hφ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hφm_ae : φ =ᵐ[volume] φm := hφ.aestronglyMeasurable.ae_eq_mk
    have hcomp_meas : ∀ k : ℤ, Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦
        ∫ v, dyadicScaledKernel d ψ k (g u - g v) * φ v) := fun k ↦ by
      have heq : (fun u ↦ ∫ v, dyadicScaledKernel d ψ k (g u - g v) * φ v) =
          fun u ↦ ∫ v, dyadicScaledKernel d ψ k (g u - g v) * φm v := by
        ext u
        exact integral_congr_ae (hφm_ae.mono fun v hv ↦ by dsimp only; rw [hv])
      rw [heq]
      have hprod : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          dyadicScaledKernel d ψ k (g p.1 - g p.2) * φm p.2) :=
        (((hψk_cont k).comp ((hg_lip.continuous.comp continuous_fst).sub
          (hg_lip.continuous.comp continuous_snd))).measurable).mul (hφm_m.comp measurable_snd)
      exact hprod.stronglyMeasurable.integral_prod_right'.measurable
    have hQS_meas : AEStronglyMeasurable (Q_S φ) volume := by
      refine Finset.aestronglyMeasurable_fun_sum S fun k _ ↦ ?_
      have hcont : Continuous (lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k) :=
        (lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k).continuous
      exact hcont.comp_aestronglyMeasurable (hcomp_meas k).aestronglyMeasurable
    have hsq_bound : ∫⁻ u, ‖Q_S φ u‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal C₂ * ∫⁻ v, ‖φ v‖ₑ ^ (2 : ℝ) := by
      have hlhs : ∫⁻ u, ‖Q_S φ u‖ₑ ^ (2 : ℝ) =
          ∑ k ∈ S, ∫⁻ u, ENNReal.ofReal
            ((∫ v, dyadicScaledKernel d ψ k (g u - g v) * φ v) ^ 2) := by
        have hpt : (fun u ↦ ‖Q_S φ u‖ₑ ^ (2 : ℝ)) =
            fun u ↦ ∑ k ∈ S, ENNReal.ofReal
              ((∫ v, dyadicScaledKernel d ψ k (g u - g v) * φ v) ^ 2) := by
          ext u
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            lp_two_norm_sq_finset_sum S _,
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
        rw [hpt]
        exact lintegral_finsetSum S fun k _ ↦
          ENNReal.measurable_ofReal.comp ((hcomp_meas k).pow_const 2)
      have hrhs : ∫⁻ v, ‖φ v‖ₑ ^ (2 : ℝ) = ∫⁻ v, ENNReal.ofReal (φ v ^ 2) := by
        refine lintegral_congr fun v ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [hlhs, hrhs]
      exact (sum_le_tsum S).trans (hL2 hg_lip hg_anti hφ)
    have hnorm_le : eLpNorm (Q_S φ) 2 volume ≤ ENNReal.ofReal M_op * eLpNorm φ 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hQS_meas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hφ.aestronglyMeasurable]
      have htoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [htoReal]
      calc (∫⁻ u, ‖Q_S φ u‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
          ≤ (ENNReal.ofReal C₂ * ∫⁻ v, ‖φ v‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
            ENNReal.rpow_le_rpow hsq_bound (by norm_num)
        _ = ENNReal.ofReal C₂ ^ (1 / (2 : ℝ)) *
              (∫⁻ v, ‖φ v‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ = ENNReal.ofReal M_op * (∫⁻ v, ‖φ v‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
            congr 1
            dsimp only [M_op]
            rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hC₂_pos.le (by norm_num)]
    exact ⟨hnorm_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.eLpNorm_lt_top),
      hnorm_le⟩
  let T_lin : Lp ℝ 2 volume →ₗ[ℝ] Lp F 2 volume :=
    { toFun := fun φ ↦ (hQS_memLp φ (Lp.memLp φ)).1.toLp (Q_S φ)
      map_add' := fun φ₁ φ₂ ↦ by
        refine Lp.ext ?_
        have h1 := MemLp.coeFn_toLp (hQS_memLp (φ₁ + φ₂ : Lp ℝ 2 volume) (Lp.memLp _)).1
        have h2 := Lp.coeFn_add ((hQS_memLp φ₁ (Lp.memLp φ₁)).1.toLp (Q_S φ₁))
          ((hQS_memLp φ₂ (Lp.memLp φ₂)).1.toLp (Q_S φ₂))
        have h3 := MemLp.coeFn_toLp (hQS_memLp φ₁ (Lp.memLp φ₁)).1
        have h4 := MemLp.coeFn_toLp (hQS_memLp φ₂ (Lp.memLp φ₂)).1
        filter_upwards [h1, h2, h3, h4] with u hu1 hu2 hu3 hu4
        rw [hu1, hu2, Pi.add_apply, hu3, hu4]
        dsimp only [Q_S]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have happ : ∀ x : ℝ, lp.single (2 : ℝ≥0∞) k x =
            lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k x := fun _ ↦ rfl
        rw [happ, happ, happ, ← map_add]
        congr 1
        have hae := Lp.coeFn_add φ₁ φ₂
        have hadd_eq :
            ∫ v, dyadicScaledKernel d ψ k (g u - g v) * (φ₁ + φ₂ : Lp ℝ 2 volume) v =
            ∫ v, (dyadicScaledKernel d ψ k (g u - g v) * φ₁ v +
              dyadicScaledKernel d ψ k (g u - g v) * φ₂ v) :=
          integral_congr_ae (hae.mono fun v hv ↦ by dsimp only; rw [hv, Pi.add_apply, mul_add])
        have hi1 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            dyadicScaledKernel d ψ k (g u - g v) * φ₁ v) volume :=
          (hker_mem2 k u).integrable_mul (Lp.memLp φ₁)
        have hi2 : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            dyadicScaledKernel d ψ k (g u - g v) * φ₂ v) volume :=
          (hker_mem2 k u).integrable_mul (Lp.memLp φ₂)
        rw [hadd_eq, integral_add hi1 hi2]
      map_smul' := fun c φ ↦ by
        refine Lp.ext ?_
        have h1 := MemLp.coeFn_toLp (hQS_memLp (c • φ : Lp ℝ 2 volume) (Lp.memLp _)).1
        have h2 := Lp.coeFn_smul c ((hQS_memLp φ (Lp.memLp φ)).1.toLp (Q_S φ))
        have h3 := MemLp.coeFn_toLp (hQS_memLp φ (Lp.memLp φ)).1
        filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
        rw [hu1, RingHom.id_apply, hu2, Pi.smul_apply, hu3]
        dsimp only [Q_S]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have happ : ∀ x : ℝ, lp.single (2 : ℝ≥0∞) k x =
            lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k x := fun _ ↦ rfl
        rw [happ, happ, ← map_smul]
        congr 1
        have hae := Lp.coeFn_smul c φ
        have hsmul_eq :
            ∫ v, dyadicScaledKernel d ψ k (g u - g v) * (c • φ : Lp ℝ 2 volume) v =
            ∫ v, c * (dyadicScaledKernel d ψ k (g u - g v) * φ v) :=
          integral_congr_ae (hae.mono fun v hv ↦ by
            dsimp only; rw [hv, Pi.smul_apply, smul_eq_mul]; ring)
        rw [hsmul_eq, integral_const_mul, smul_eq_mul] }
  let T_S : Lp ℝ 2 volume →L[ℝ] Lp F 2 volume :=
    T_lin.mkContinuous M_op fun φ ↦ by
      rw [Lp.norm_def, Lp.norm_def]
      have h1 : eLpNorm (T_lin φ) 2 volume ≤ ENNReal.ofReal M_op * eLpNorm φ 2 volume := by
        have hcoe := MemLp.coeFn_toLp (hQS_memLp φ (Lp.memLp φ)).1
        change eLpNorm ((hQS_memLp φ (Lp.memLp φ)).1.toLp (Q_S φ)) 2 volume ≤ _
        rw [eLpNorm_congr_ae hcoe]
        exact (hQS_memLp φ (Lp.memLp φ)).2
      calc (eLpNorm (T_lin φ) 2 volume).toReal
          ≤ (ENNReal.ofReal M_op * eLpNorm φ 2 volume).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp φ).eLpNorm_lt_top.ne) h1
        _ = M_op * (eLpNorm φ 2 volume).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMop_pos.le]
  have hT_norm : ‖T_S‖ₑ ≤ ENNReal.ofReal M_op := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (LinearMap.mkContinuous_norm_le T_lin hMop_pos.le _)
  let k_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (ℝ →L[ℝ] F) :=
    fun u v ↦
      ∑ k ∈ S, dyadicScaledKernel d ψ k (g u - g v) •
        lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k
  have hk_meas : StronglyMeasurable (Function.uncurry k_S) := by
    have heq : Function.uncurry k_S =
        fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∑ k ∈ S, dyadicScaledKernel d ψ k (g p.1 - g p.2) •
            lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k := rfl
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum S fun k _ ↦ ?_
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        dyadicScaledKernel d ψ k (g p.1 - g p.2)) :=
      (hψk_cont k).comp ((hg_lip.continuous.comp continuous_fst).sub
        (hg_lip.continuous.comp continuous_snd))
    exact hcont.stronglyMeasurable.smul_const _
  have hk_horm : ∀ v v' : EuclideanSpace ℝ (Fin d),
      ∫⁻ u in {u | 2 * dist v v' < dist u v'},
        ‖k_S u v - k_S u v'‖ₑ ≤ ENNReal.ofReal B_H := by
    intro v v'
    have hpt : ∀ u ∈ {u : EuclideanSpace ℝ (Fin d) | 2 * dist v v' < dist u v'},
        ‖k_S u v - k_S u v'‖ₑ ≤
          ENNReal.ofReal (C_H * (dist v v' / dist u v' ^ (d + 1))) := by
      intro u hu
      have hgt : 2 * dist v v' < dist u v' := hu
      have huv'_pos : 0 < dist u v' := lt_of_le_of_lt (mul_nonneg zero_le_two dist_nonneg) hgt
      have huv_ge : dist u v' / 2 < dist u v := by
        have htri := dist_triangle u v v'
        linarith
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub_eq : k_S u v - k_S u v' =
          ∑ k ∈ S, (dyadicScaledKernel d ψ k (g u - g v) -
            dyadicScaledKernel d ψ k (g u - g v')) •
              lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k := by
        dsimp only [k_S]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm
      set k₀ : ℤ := ⌊Real.logb 2 (dist u v' / (2 * (L₂ : ℝ) * R_ψ))⌋ + 1
      have hk₀_gt : dist u v' / (2 * (L₂ : ℝ) * R_ψ) < (2 : ℝ) ^ k₀ := by
        have hlog : Real.logb 2 (dist u v' / (2 * (L₂ : ℝ) * R_ψ)) < (k₀ : ℝ) := by
          dsimp [k₀]; push_cast; exact Int.lt_floor_add_one _
        have h1 :
            (2 : ℝ) ^ Real.logb 2 (dist u v' / (2 * (L₂ : ℝ) * R_ψ)) < (2 : ℝ) ^ (k₀ : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog
        rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
          Real.rpow_intCast] at h1
      have hzero_small : ∀ k ∈ S, k < k₀ →
          dyadicScaledKernel d ψ k (g u - g v) - dyadicScaledKernel d ψ k (g u - g v') = 0 := by
        intro k _ hk_lt
        have hk_le : k ≤ ⌊Real.logb 2 (dist u v' / (2 * (L₂ : ℝ) * R_ψ))⌋ := by omega
        have hpow_le : (2 : ℝ) ^ k ≤ dist u v' / (2 * (L₂ : ℝ) * R_ψ) := by
          have hlog_le : (k : ℝ) ≤ Real.logb 2 (dist u v' / (2 * (L₂ : ℝ) * R_ψ)) :=
            (Int.cast_le.mpr hk_le).trans (Int.floor_le _)
          have h1 : (2 : ℝ) ^ (k : ℝ) ≤
              (2 : ℝ) ^ Real.logb 2 (dist u v' / (2 * (L₂ : ℝ) * R_ψ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
          rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
            Real.rpow_intCast] at h1
        have h2LR : (2 : ℝ) ^ k * (2 * (L₂ : ℝ) * R_ψ) ≤ dist u v' :=
          (le_div_iff₀ (show 0 < 2 * (L₂ : ℝ) * R_ψ by positivity)).mp hpow_le
        have hanti1 := hg_anti.le_mul_dist u v
        have hanti2 := hg_anti.le_mul_dist u v'
        rw [dist_eq_norm (g u) (g v)] at hanti1
        rw [dist_eq_norm (g u) (g v')] at hanti2
        have hge1 : R_ψ * (2 : ℝ) ^ k ≤ ‖g u - g v‖ :=
          le_of_mul_le_mul_left (by nlinarith : (L₂ : ℝ) * (R_ψ * (2 : ℝ) ^ k) ≤
            (L₂ : ℝ) * ‖g u - g v‖) hL₂
        have hge2 : R_ψ * (2 : ℝ) ^ k ≤ ‖g u - g v'‖ :=
          le_of_mul_le_mul_left (by nlinarith : (L₂ : ℝ) * (R_ψ * (2 : ℝ) ^ k) ≤
            (L₂ : ℝ) * ‖g u - g v'‖) hL₂
        rw [hψk_supp k _ hge1, hψk_supp k _ hge2, sub_self]
      calc ‖k_S u v - k_S u v'‖
          ≤ ∑ k ∈ S, ‖(dyadicScaledKernel d ψ k (g u - g v) -
              dyadicScaledKernel d ψ k (g u - g v')) •
                lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k‖ := by
            rw [hsub_eq]; exact norm_sum_le S _
        _ ≤ ∑ k ∈ S, |dyadicScaledKernel d ψ k (g u - g v) -
              dyadicScaledKernel d ψ k (g u - g v')| := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (norm_singleCLM_le_one k)
        _ = ∑ k ∈ S.filter (fun k ↦ k₀ ≤ k), |dyadicScaledKernel d ψ k (g u - g v) -
              dyadicScaledKernel d ψ k (g u - g v')| := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ S) fun k hk hnot ↦ ?_
            have hk_lt : k < k₀ := by
              have h := mt (fun hle : k₀ ≤ k ↦ Finset.mem_filter.mpr ⟨hk, hle⟩) hnot
              omega
            rw [hzero_small k hk hk_lt, abs_zero]
        _ ≤ ∑ k ∈ S.filter (fun k ↦ k₀ ≤ k),
              L_ψ * (L₁ : ℝ) * dist v v' * ((2 : ℝ) ^ (-k)) ^ (d + 1) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hdiff : (g u - g v) - (g u - g v') = g v' - g v := by abel
            have hlip_g : ‖g v' - g v‖ ≤ (L₁ : ℝ) * dist v v' := by
              rw [← dist_eq_norm, dist_comm]; exact hg_lip.dist_le_mul v v'
            calc |dyadicScaledKernel d ψ k (g u - g v) - dyadicScaledKernel d ψ k (g u - g v')|
                ≤ L_ψ * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖(g u - g v) - (g u - g v')‖ :=
                  hψk_lip k _ _
              _ ≤ L_ψ * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ((L₁ : ℝ) * dist v v') := by
                  rw [hdiff]
                  exact mul_le_mul_of_nonneg_left hlip_g (by positivity)
              _ = L_ψ * (L₁ : ℝ) * dist v v' * ((2 : ℝ) ^ (-k)) ^ (d + 1) := by ring
        _ = L_ψ * (L₁ : ℝ) * dist v v' *
              ∑ k ∈ S.filter (fun k ↦ k₀ ≤ k), ((2 : ℝ) ^ (-k)) ^ (d + 1) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ L_ψ * (L₁ : ℝ) * dist v v' * (2 * ((2 : ℝ) ^ (-k₀)) ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left (sum_zpow_neg_pow_le_of_ge S k₀) (by positivity)
        _ ≤ C_H * (dist v v' / dist u v' ^ (d + 1)) := by
            have hinv : (2 : ℝ) ^ (-k₀) ≤ (2 * (L₂ : ℝ) * R_ψ) / dist u v' := by
              rw [zpow_neg, le_div_iff₀ huv'_pos]
              have h1 :=
                (div_lt_iff₀ (show 0 < 2 * (L₂ : ℝ) * R_ψ by positivity)).mp hk₀_gt
              have h2 : ((2 : ℝ) ^ k₀)⁻¹ * dist u v' ≤
                  ((2 : ℝ) ^ k₀)⁻¹ * ((2 : ℝ) ^ k₀ * (2 * (L₂ : ℝ) * R_ψ)) :=
                mul_le_mul_of_nonneg_left h1.le (by positivity)
              rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h2
            have hpow : ((2 : ℝ) ^ (-k₀)) ^ (d + 1) ≤
                (2 * (L₂ : ℝ) * R_ψ) ^ (d + 1) / dist u v' ^ (d + 1) := by
              rw [← div_pow]
              exact pow_le_pow_left₀ (by positivity) hinv (d + 1)
            calc L_ψ * (L₁ : ℝ) * dist v v' * (2 * ((2 : ℝ) ^ (-k₀)) ^ (d + 1))
                ≤ L_ψ * (L₁ : ℝ) * dist v v' *
                    (2 * ((2 * (L₂ : ℝ) * R_ψ) ^ (d + 1) / dist u v' ^ (d + 1))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hpow zero_le_two) (by positivity)
              _ = C_H * (dist v v' / dist u v' ^ (d + 1)) := by dsimp [C_H]; ring
    have hset_meas : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | 2 * dist v v' < dist u v'} :=
      measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable
    calc ∫⁻ u in {u | 2 * dist v v' < dist u v'}, ‖k_S u v - k_S u v'‖ₑ
        ≤ ∫⁻ u in {u | 2 * dist v v' < dist u v'},
            ENNReal.ofReal (C_H * (dist v v' / dist u v' ^ (d + 1))) :=
          setLIntegral_mono' hset_meas hpt
      _ = ENNReal.ofReal C_H * ∫⁻ u in {u | 2 * dist v v' < dist u v'},
            ENNReal.ofReal (dist v v' / dist u v' ^ (d + 1)) := by
          simp_rw [ENNReal.ofReal_mul hCH_pos.le]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C_H * ENNReal.ofReal (ω * (2 : ℝ) ^ d) :=
          mul_le_mul_right (lintegral_hormander_decay_le hd v v') _
      _ = ENNReal.ofReal B_H := (ENNReal.ofReal_mul hCH_pos.le).symm
  have hk_rep : ∀ (φ : Lp ℝ 2 volume) (s : Set (EuclideanSpace ℝ (Fin d))), IsCompact s →
      (∀ᵐ u, u ∉ s → φ u = 0) →
      ∀ᵐ u, u ∉ s → T_S φ u = ∫ v, k_S u v (φ v) := by
    intro φ s _ _
    filter_upwards [MemLp.coeFn_toLp (hQS_memLp φ (Lp.memLp φ)).1] with u hu _
    change ((hQS_memLp φ (Lp.memLp φ)).1.toLp (Q_S φ) : EuclideanSpace ℝ (Fin d) → F) u = _
    rw [hu]
    dsimp only [Q_S, k_S]
    have hsum_apply : (fun v ↦ (∑ k ∈ S, dyadicScaledKernel d ψ k (g u - g v) •
          lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k) (φ v)) =
        fun v ↦ ∑ k ∈ S, lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k
          (dyadicScaledKernel d ψ k (g u - g v) * φ v) := by
      funext v
      rw [sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_apply, ← map_smul, smul_eq_mul]
    rw [hsum_apply]
    have hint_sc : ∀ k ∈ S, Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        dyadicScaledKernel d ψ k (g u - g v) * φ v) volume := fun k _ ↦
      (hker_mem2 k u).integrable_mul (Lp.memLp φ)
    have hint_k : ∀ k ∈ S, Integrable (fun v ↦
        lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k
          (dyadicScaledKernel d ψ k (g u - g v) * φ v)) volume := fun k hk ↦
      (lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k).integrable_comp (hint_sc k hk)
    rw [integral_finsetSum S hint_k]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact ((lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 k).integral_comp_comm
      (hint_sc k hk)).symm
  have hweak_vol := hCZ T_S k_S hT_norm hk_meas hk_horm hk_rep
  let φ_Lp : Lp ℝ 2 volume := hφ₀.toLp φ₀
  have hφ_L1 : ∫⁻ u, ‖φ_Lp u‖ₑ = ∫⁻ v, ENNReal.ofReal |φ₀ v| := by
    refine lintegral_congr_ae (hφ₀.coeFn_toLp.mono fun u hu ↦ ?_)
    dsimp only [φ_Lp]
    rw [hu, Real.eNorm_eq_ofReal_abs]
  have hT_ae_norm : ∀ᵐ u, ‖T_S φ_Lp u‖ = Real.sqrt (∑ k ∈ S,
      (∫ v, dyadicScaledKernel d ψ k (g u - g v) * φ₀ v) ^ 2) := by
    have h1 := MemLp.coeFn_toLp (hQS_memLp φ_Lp (Lp.memLp φ_Lp)).1
    have h2 := hφ₀.coeFn_toLp
    filter_upwards [h1] with u hu
    change ‖((hQS_memLp φ_Lp (Lp.memLp φ_Lp)).1.toLp (Q_S φ_Lp) :
      EuclideanSpace ℝ (Fin d) → F) u‖ = _
    rw [hu]
    have hEqS : Q_S φ_Lp u = Q_S φ₀ u := by
      dsimp only [Q_S]
      refine Finset.sum_congr rfl fun k _ ↦ congr_arg _ ?_
      exact integral_congr_ae (h2.mono fun v hv ↦ by dsimp only; rw [hv])
    rw [hEqS]
    have hsq := lp_two_norm_sq_finset_sum S
      (fun k ↦ ∫ v, dyadicScaledKernel d ψ k (g u - g v) * φ₀ v)
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hvol_eq : volume {u : EuclideanSpace ℝ (Fin d) |
        t < Real.sqrt (∑ k ∈ S, (∫ v, dyadicScaledKernel d ψ k (g u - g v) * φ₀ v) ^ 2)} =
      volume {u : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < ‖T_S φ_Lp u‖ₑ} := by
    refine measure_congr ?_
    filter_upwards [hT_ae_norm] with u hu
    rw [← ofReal_norm, hu]
    exact ⟨fun h ↦ (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht h)).mpr h,
      fun h ↦ by
        by_contra hle
        exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (le_of_not_gt hle)) h⟩
  rw [hvol_eq, ← hφ_L1]
  exact hweak_vol φ_Lp (ENNReal.ofReal t)

end BiLipschitzCZHelpers

section WeakOneOne

/-- **Uniform weak-$(1, 1)$ square-function bound on global bi-Lipschitz images.**
For any $d \ge 1$, $L_1, L_2 > 0$, and smooth compactly supported odd wavelet kernel
$\psi : \mathbb{R}^N \to \mathbb{R}$, there exists $C_w > 0$ depending only on
$(d, N, L_1, L_2, \psi)$ such that for every global $(L_1, L_2)$-bi-Lipschitz map
$g : \mathbb{R}^d \to \mathbb{R}^N$, every finite set of scales $S \subset \mathbb{Z}$,
every $f \in L^2(\mathcal{H}^d \llcorner_{\mathrm{range}(g)})$, and every $t > 0$,
$$t \cdot \mathcal{H}^d\!\Bigl\{x \in \mathrm{range}(g) \;\Big|\;
    \Bigl(\sum_{k \in S} \Bigl(\int_{\mathrm{range}(g)} \psi_{d,k}(x - y) f(y) \,
      d\mathcal{H}^d(y)\Bigr)^2\Bigr)^{1/2} > t\Bigr\}
  \le C_w \int_{\mathrm{range}(g)} |f(y)| \, d\mathcal{H}^d(y).$$ -/
theorem bilipschitz_squareFunction_weak11 {d N : ℕ} (hd : 1 ≤ d)
    {L₁ L₂ : ℝ≥0} (hL₁ : 0 < (L₁ : ℝ)) (hL₂ : 0 < (L₂ : ℝ))
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) :
    ∃ C_w : ℝ, 0 < C_w ∧
      ∀ ⦃g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)⦄,
        LipschitzWith L₁ g → AntilipschitzWith L₂ g →
        ∀ (S : Finset ℤ) ⦃f : EuclideanSpace ℝ (Fin N) → ℝ⦄,
          MemLp f 2 (μH[d].restrict (Set.range g)) →
          ∀ {t : ℝ}, 0 < t →
            ENNReal.ofReal t *
              μH[d] {x ∈ Set.range g |
                t < Real.sqrt (∑ k ∈ S,
                  (∫ y in Set.range g,
                    dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2)} ≤
              ENNReal.ofReal C_w * ∫⁻ y in Set.range g, ENNReal.ofReal |f y| ∂μH[d] := by
  obtain ⟨C₂, hC₂_pos, hL2⟩ :=
    bilipschitz_squareFunction_volume_L2 (N := N) hd hL₁ hL₂ hψ
  obtain ⟨A_cz, hweak_vol⟩ :=
    bilipschitz_finiteScale_cz_weak hd hL₁ hL₂ hψ hC₂_pos hL2
  set α : ℝ≥0 := addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]
  have hα_ne : (α : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d
  have hα_pos : 0 < (α : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
      (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d))
  let C_w : ℝ := ((α : ℝ)⁻¹ * (L₁ : ℝ) ^ d) * (A_cz : ℝ) + 1
  have hCw_pos : 0 < C_w := by dsimp [C_w]; positivity
  refine ⟨C_w, hCw_pos, fun g hg_lip hg_anti S f hf t ht ↦ ?_⟩
  have hψk_cont : ∀ k : ℤ, Continuous (dyadicScaledKernel d ψ k) := fun k ↦
    continuous_const.mul (hψ.contDiff.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-k))))
  let fm := hf.aestronglyMeasurable.mk f
  have hfm_meas : Measurable fm := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfm_ae : f =ᵐ[μH[d].restrict (Set.range g)] fm := hf.aestronglyMeasurable.ae_eq_mk
  have hJ_meas : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ (fderiv ℝ g u).normDet) :=
    ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ g)
  have hJ_ae := ae_normDet_fderiv_bounds_of_bilipschitz hL₁ hL₂ hg_lip hg_anti
  let f_pull : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    (α : ℝ)⁻¹ * (fderiv ℝ g u).normDet * fm (g u)
  have hf_pull_meas : Measurable f_pull :=
    (measurable_const.mul hJ_meas).mul (hfm_meas.comp hg_lip.continuous.measurable)
  have hf_pull_memLp : MemLp f_pull 2 volume := by
    refine memLp_two_of_lintegral_ofReal_sq_lt_top hf_pull_meas.aestronglyMeasurable ?_
    have hbound : ∫⁻ u, ENNReal.ofReal (f_pull u ^ 2) ≤
        ENNReal.ofReal ((α : ℝ)⁻¹ * (L₁ : ℝ) ^ d) *
          ∫⁻ y in Set.range g, ENNReal.ofReal (fm y ^ 2) ∂μH[d] := by
      rw [lintegral_range_bilipschitz_eq hg_lip hg_anti,
        ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hα_ne),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hJ_ae] with u ⟨_, _, hhi⟩
      dsimp only [f_pull]
      have hJ_nn : 0 ≤ (fderiv ℝ g u).normDet := (fderiv ℝ g u).normDet_nonneg
      calc ENNReal.ofReal (((α : ℝ)⁻¹ * (fderiv ℝ g u).normDet * fm (g u)) ^ 2)
          = ENNReal.ofReal (((α : ℝ)⁻¹ * (fderiv ℝ g u).normDet) *
              ((α : ℝ)⁻¹ * (fderiv ℝ g u).normDet * fm (g u) ^ 2)) := by congr 1; ring
        _ ≤ ENNReal.ofReal (((α : ℝ)⁻¹ * (L₁ : ℝ) ^ d) *
              ((α : ℝ)⁻¹ * (fderiv ℝ g u).normDet * fm (g u) ^ 2)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hhi (by positivity)) (by positivity))
        _ = ENNReal.ofReal ((α : ℝ)⁻¹ * (L₁ : ℝ) ^ d) *
              ((α : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (fderiv ℝ g u).normDet *
                ENNReal.ofReal (fm (g u) ^ 2))) := by
            rw [ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_inv_of_pos hα_pos, ENNReal.ofReal_coe_nnreal, mul_assoc]
    refine hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    rw [lintegral_ofReal_sq_eq_ofReal_integral_sq (hf.ae_eq hfm_ae)]
    exact ENNReal.ofReal_lt_top
  have hL1_eq :
      ∫⁻ u, ENNReal.ofReal |f_pull u| = ∫⁻ y in Set.range g, ENNReal.ofReal |f y| ∂μH[d] := by
    have hrhs : ∫⁻ y in Set.range g, ENNReal.ofReal |f y| ∂μH[d] =
        ∫⁻ y in Set.range g, ENNReal.ofReal |fm y| ∂μH[d] :=
      lintegral_congr_ae (hfm_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [hrhs, lintegral_range_bilipschitz_eq hg_lip hg_anti,
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hα_ne)]
    refine lintegral_congr fun u ↦ ?_
    dsimp only [f_pull]
    have hJ_nn : 0 ≤ (fderiv ℝ g u).normDet := (fderiv ℝ g u).normDet_nonneg
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hα_pos.le),
      abs_of_nonneg hJ_nn, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hα_pos, ENNReal.ofReal_coe_nnreal, mul_assoc]
  have hQ_area_all : ∀ (k : ℤ) (x : EuclideanSpace ℝ (Fin N)),
      (∫ y in Set.range g, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) =
        ∫ v, dyadicScaledKernel d ψ k (x - g v) * f_pull v := fun k x ↦ by
    have h1 : ∫ y in Set.range g, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d] =
        ∫ y in Set.range g, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d] :=
      integral_congr_ae (hfm_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [h1, integral_range_bilipschitz_eq hL₁ hL₂ hg_lip hg_anti, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only [f_pull]; rw [smul_eq_mul]; ring
  set E_bad : Set (EuclideanSpace ℝ (Fin N)) :=
    {x ∈ Set.range g | t < Real.sqrt (∑ k ∈ S,
      (∫ y in Set.range g, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2)}
  set U_bad : Set (EuclideanSpace ℝ (Fin d)) :=
    {u : EuclideanSpace ℝ (Fin d) | t < Real.sqrt (∑ k ∈ S,
      (∫ v, dyadicScaledKernel d ψ k (g u - g v) * f_pull v) ^ 2)}
  have hS_meas_vol : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (∑ k ∈ S, (∫ v, dyadicScaledKernel d ψ k (g u - g v) * f_pull v) ^ 2)) := by
    refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum S fun k _ ↦ ?_)
    have hprod : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        dyadicScaledKernel d ψ k (g p.1 - g p.2) * f_pull p.2) :=
      (((hψk_cont k).comp ((hg_lip.continuous.comp continuous_fst).sub
        (hg_lip.continuous.comp continuous_snd))).measurable).mul
        (hf_pull_meas.comp measurable_snd)
    exact (hprod.stronglyMeasurable.integral_prod_right'.measurable).pow_const 2
  have hU_bad_meas : MeasurableSet U_bad := measurableSet_lt measurable_const hS_meas_vol
  have hE_bad_meas : MeasurableSet E_bad := by
    have hS_meas : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦
        Real.sqrt (∑ k ∈ S,
          (∫ y in Set.range g, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2)) := by
      refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum S fun k _ ↦ ?_)
      have hm : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦
          ∫ v, dyadicScaledKernel d ψ k (x - g v) * f_pull v) := by
        have hprod : Measurable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
            dyadicScaledKernel d ψ k (p.1 - g p.2) * f_pull p.2) :=
          (((hψk_cont k).comp (continuous_fst.sub
            (hg_lip.continuous.comp continuous_snd))).measurable).mul
            (hf_pull_meas.comp measurable_snd)
        exact hprod.stronglyMeasurable.integral_prod_right'.measurable
      simp_rw [hQ_area_all k]
      exact hm.pow_const 2
    exact (hg_anti.isClosed_range hg_lip.uniformContinuous).measurableSet.inter
      (measurableSet_lt measurable_const hS_meas)
  have hμ_bad : μH[d] E_bad ≤ ENNReal.ofReal ((α : ℝ)⁻¹ * (L₁ : ℝ) ^ d) * volume U_bad := by
    have hmeas_E : μH[d] E_bad = ∫⁻ x in Set.range g, E_bad.indicator 1 x ∂μH[d] := by
      have hsub : E_bad ⊆ Set.range g := fun x hx ↦ hx.1
      rw [lintegral_indicator_one hE_bad_meas,
        Measure.restrict_apply hE_bad_meas, Set.inter_eq_left.mpr hsub]
    rw [hmeas_E, lintegral_range_bilipschitz_eq hg_lip hg_anti]
    calc (α : ℝ≥0∞)⁻¹ *
            ∫⁻ u, ENNReal.ofReal (fderiv ℝ g u).normDet * E_bad.indicator 1 (g u)
        ≤ (α : ℝ≥0∞)⁻¹ * ∫⁻ u, ENNReal.ofReal ((L₁ : ℝ) ^ d) * U_bad.indicator 1 u := by
          refine mul_le_mul_right (lintegral_mono_ae ?_) _
          filter_upwards [hJ_ae] with u ⟨_, _, hhi⟩
          by_cases hu : g u ∈ E_bad
          · have huU : u ∈ U_bad := by
              have hlt : t < Real.sqrt (∑ k ∈ S,
                  (∫ y in Set.range g, dyadicScaledKernel d ψ k (g u - y) * f y ∂μH[d]) ^ 2) :=
                hu.2
              have hsum_eq : (∑ k ∈ S,
                    (∫ y in Set.range g, dyadicScaledKernel d ψ k (g u - y) * f y ∂μH[d]) ^ 2) =
                  ∑ k ∈ S, (∫ v, dyadicScaledKernel d ψ k (g u - g v) * f_pull v) ^ 2 :=
                Finset.sum_congr rfl fun k _ ↦ by rw [hQ_area_all k (g u)]
              rw [hsum_eq] at hlt
              exact hlt
            rw [Set.indicator_of_mem hu, Set.indicator_of_mem huU, Pi.one_apply, Pi.one_apply,
              mul_one, mul_one]
            exact ENNReal.ofReal_le_ofReal hhi
          · rw [Set.indicator_of_notMem hu, mul_zero]; exact bot_le
      _ = ENNReal.ofReal ((α : ℝ)⁻¹ * (L₁ : ℝ) ^ d) * ∫⁻ u, U_bad.indicator 1 u := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hα_pos,
            ENNReal.ofReal_coe_nnreal]
      _ = ENNReal.ofReal ((α : ℝ)⁻¹ * (L₁ : ℝ) ^ d) * volume U_bad := by
          rw [lintegral_indicator_one hU_bad_meas]
  calc ENNReal.ofReal t * μH[d] E_bad
      ≤ ENNReal.ofReal t * (ENNReal.ofReal ((α : ℝ)⁻¹ * (L₁ : ℝ) ^ d) * volume U_bad) :=
        mul_le_mul_right hμ_bad _
    _ = ENNReal.ofReal ((α : ℝ)⁻¹ * (L₁ : ℝ) ^ d) * (ENNReal.ofReal t * volume U_bad) := by ring
    _ ≤ ENNReal.ofReal ((α : ℝ)⁻¹ * (L₁ : ℝ) ^ d) *
          ((A_cz : ℝ≥0∞) * ∫⁻ u, ENNReal.ofReal |f_pull u|) :=
        mul_le_mul_right (hweak_vol hg_lip hg_anti S hf_pull_memLp ht) _
    _ = ENNReal.ofReal (((α : ℝ)⁻¹ * (L₁ : ℝ) ^ d) * (A_cz : ℝ)) *
          ∫⁻ y in Set.range g, ENNReal.ofReal |f y| ∂μH[d] := by
        rw [hL1_eq, ← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal C_w * ∫⁻ y in Set.range g, ENNReal.ofReal |f y| ∂μH[d] :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (by dsimp [C_w]; linarith)) _

/-- **Uniform $L^2(\mathcal{H}^d \llcorner_{\mathrm{range}(g)})$ square-function bound on global
bi-Lipschitz images.** Immediate area-formula transfer of `bilipschitz_squareFunction_volume_L2`
to $d$-dimensional Hausdorff measure on $\mathrm{range}(g)$. -/
theorem bilipschitz_squareFunction_hausdorff_L2 {d N : ℕ} (hd : 1 ≤ d)
    {L₁ L₂ : ℝ≥0} (hL₁ : 0 < (L₁ : ℝ)) (hL₂ : 0 < (L₂ : ℝ))
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ ⦃g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)⦄,
        LipschitzWith L₁ g → AntilipschitzWith L₂ g →
        ∀ ⦃f : EuclideanSpace ℝ (Fin N) → ℝ⦄,
          MemLp f 2 (μH[d].restrict (Set.range g)) →
          (∑' k : ℤ, ∫⁻ x in Set.range g,
            ENNReal.ofReal
              ((∫ y in Set.range g,
                dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ∂μH[d]) ≤
            ENNReal.ofReal C₂ * ∫⁻ y in Set.range g, ENNReal.ofReal (f y ^ 2) ∂μH[d] := by
  obtain ⟨C₂_vol, hC₂_pos, hL2_vol⟩ :=
    bilipschitz_squareFunction_volume_L2 (N := N) hd hL₁ hL₂ hψ
  set α : ℝ≥0 := addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]
  have hα_ne : (α : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d
  have hα_pos : 0 < (α : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
      (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d))
  let κ : ℝ := (α : ℝ)⁻¹ * (L₁ : ℝ) ^ d
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ ^ 2 * C₂_vol, by positivity, fun g hg_lip hg_anti f hf ↦ ?_⟩
  let fm := hf.aestronglyMeasurable.mk f
  have hfm_meas : Measurable fm := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfm_ae : f =ᵐ[μH[d].restrict (Set.range g)] fm := hf.aestronglyMeasurable.ae_eq_mk
  have hJ_meas : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ (fderiv ℝ g u).normDet) :=
    ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ g)
  have hJ_ae := ae_normDet_fderiv_bounds_of_bilipschitz hL₁ hL₂ hg_lip hg_anti
  let f_pull : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    (α : ℝ)⁻¹ * (fderiv ℝ g u).normDet * fm (g u)
  have hf_pull_meas : Measurable f_pull :=
    (measurable_const.mul hJ_meas).mul (hfm_meas.comp hg_lip.continuous.measurable)
  have hf_pull_sq : ∫⁻ u, ENNReal.ofReal (f_pull u ^ 2) ≤
      ENNReal.ofReal κ * ∫⁻ y in Set.range g, ENNReal.ofReal (f y ^ 2) ∂μH[d] := by
    have hrhs : ∫⁻ y in Set.range g, ENNReal.ofReal (f y ^ 2) ∂μH[d] =
        ∫⁻ y in Set.range g, ENNReal.ofReal (fm y ^ 2) ∂μH[d] :=
      lintegral_congr_ae (hfm_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [hrhs, lintegral_range_bilipschitz_eq hg_lip hg_anti,
      ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hα_ne),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hJ_ae] with u ⟨_, _, hhi⟩
    dsimp only [f_pull, κ]
    have hJ_nn : 0 ≤ (fderiv ℝ g u).normDet := (fderiv ℝ g u).normDet_nonneg
    calc ENNReal.ofReal (((α : ℝ)⁻¹ * (fderiv ℝ g u).normDet * fm (g u)) ^ 2)
        = ENNReal.ofReal (((α : ℝ)⁻¹ * (fderiv ℝ g u).normDet) *
            ((α : ℝ)⁻¹ * (fderiv ℝ g u).normDet * fm (g u) ^ 2)) := by congr 1; ring
      _ ≤ ENNReal.ofReal (((α : ℝ)⁻¹ * (L₁ : ℝ) ^ d) *
            ((α : ℝ)⁻¹ * (fderiv ℝ g u).normDet * fm (g u) ^ 2)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hhi (by positivity)) (by positivity))
      _ = ENNReal.ofReal ((α : ℝ)⁻¹ * (L₁ : ℝ) ^ d) *
            ((α : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (fderiv ℝ g u).normDet *
              ENNReal.ofReal (fm (g u) ^ 2))) := by
          rw [ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_inv_of_pos hα_pos, ENNReal.ofReal_coe_nnreal, mul_assoc]
  have hf_pull_memLp : MemLp f_pull 2 volume := by
    refine memLp_two_of_lintegral_ofReal_sq_lt_top hf_pull_meas.aestronglyMeasurable ?_
    refine hf_pull_sq.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    rw [lintegral_ofReal_sq_eq_ofReal_integral_sq hf]
    exact ENNReal.ofReal_lt_top
  have hQ_area : ∀ (k : ℤ) (u : EuclideanSpace ℝ (Fin d)),
      (∫ y in Set.range g, dyadicScaledKernel d ψ k (g u - y) * f y ∂μH[d]) =
        ∫ v, dyadicScaledKernel d ψ k (g u - g v) * f_pull v := fun k u ↦ by
    have h1 : ∫ y in Set.range g, dyadicScaledKernel d ψ k (g u - y) * f y ∂μH[d] =
        ∫ y in Set.range g, dyadicScaledKernel d ψ k (g u - y) * fm y ∂μH[d] :=
      integral_congr_ae (hfm_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [h1, integral_range_bilipschitz_eq hL₁ hL₂ hg_lip hg_anti, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only [f_pull]; rw [smul_eq_mul]; ring
  have hterm : ∀ k : ℤ,
      ∫⁻ x in Set.range g, ENNReal.ofReal
          ((∫ y in Set.range g,
            dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ∂μH[d] ≤
        ENNReal.ofReal κ * ∫⁻ u : EuclideanSpace ℝ (Fin d), ENNReal.ofReal
          ((∫ v, dyadicScaledKernel d ψ k (g u - g v) * f_pull v) ^ 2) := fun k ↦ by
    rw [lintegral_range_bilipschitz_eq hg_lip hg_anti]
    calc (α : ℝ≥0∞)⁻¹ * ∫⁻ u, ENNReal.ofReal (fderiv ℝ g u).normDet *
            ENNReal.ofReal ((∫ y in Set.range g,
              dyadicScaledKernel d ψ k (g u - y) * f y ∂μH[d]) ^ 2)
        ≤ (α : ℝ≥0∞)⁻¹ * ∫⁻ u, ENNReal.ofReal ((L₁ : ℝ) ^ d) *
            ENNReal.ofReal ((∫ v, dyadicScaledKernel d ψ k (g u - g v) * f_pull v) ^ 2) := by
          refine mul_le_mul_right (lintegral_mono_ae ?_) _
          filter_upwards [hJ_ae] with u ⟨_, _, hhi⟩
          rw [hQ_area k u]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hhi) _
      _ = ENNReal.ofReal κ * ∫⁻ u, ENNReal.ofReal
            ((∫ v, dyadicScaledKernel d ψ k (g u - g v) * f_pull v) ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
          congr 1
          dsimp only [κ]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hα_pos,
            ENNReal.ofReal_coe_nnreal]
  calc (∑' k : ℤ, ∫⁻ x in Set.range g, ENNReal.ofReal
          ((∫ y in Set.range g, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ∂μH[d])
      ≤ ∑' k : ℤ, ENNReal.ofReal κ * ∫⁻ u, ENNReal.ofReal
          ((∫ v, dyadicScaledKernel d ψ k (g u - g v) * f_pull v) ^ 2) := tsum_le_tsum hterm
    _ = ENNReal.ofReal κ * ∑' k : ℤ, ∫⁻ u, ENNReal.ofReal
          ((∫ v, dyadicScaledKernel d ψ k (g u - g v) * f_pull v) ^ 2) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal κ *
          (ENNReal.ofReal C₂_vol * ∫⁻ v, ENNReal.ofReal (f_pull v ^ 2)) :=
        mul_le_mul_right (hL2_vol hg_lip hg_anti hf_pull_memLp) _
    _ ≤ ENNReal.ofReal κ * (ENNReal.ofReal C₂_vol *
          (ENNReal.ofReal κ * ∫⁻ y in Set.range g, ENNReal.ofReal (f y ^ 2) ∂μH[d])) :=
        mul_le_mul_right (mul_le_mul_right hf_pull_sq _) _
    _ = ENNReal.ofReal (κ ^ 2 * C₂_vol) *
          ∫⁻ y in Set.range g, ENNReal.ofReal (f y ^ 2) ∂μH[d] := by
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul hκ_pos.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end WeakOneOne

end MeasureTheory
