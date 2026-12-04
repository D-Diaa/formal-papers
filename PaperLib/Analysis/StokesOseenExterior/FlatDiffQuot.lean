/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.FlatStokesCutoff
public import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.PDE.Regularity.Basic
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.Localization

/-!
# Tangential Difference Quotients for Half-Space Flattened Stokes

This module develops the tangential difference-quotient machinery on the upper half-space
`upperHalfSpace3 = {y ∈ ℝ³ | 0 < y₂}` for the flattened inhomogeneous Stokes system:

1. **Tangential difference quotients and master commutator**:
   Compact exhaustion gives `‖D_k^t w‖_{L²(H)} ≤ ‖∇w‖_{L²(H)}` for arbitrary `w ∈ H¹(H)`,
   and Lipschitz regularity of `flatSlope3 ψ j` gives the master commutator estimate
   `‖B_j (D_k^t v) - D_k^t (B_j v)‖_{L²(H)} ≤ M ‖∇v‖_{L²(H)}`.
2. **Half-space Piola-Bogovskii right inverse and tangential velocity regularity**:
   For compactly supported half-space solutions, correcting `∑_j B_j (D_k^t uH_j)` on
   `flatBoxOpen (2 * r₀)` yields uniform bounds on `‖∇ D_k^t uH_j‖_{L²(H)}` and hence
   `∂_k ∂_m uH_j ∈ L²(H)` (`k ∈ {0, 1}`, `m ∈ {0, 1, 2}`).
3. **Tangential pressure regularity**:
   Applying the half-space Piola-Bogovskii operator to `lpDiffQuot k t pH` yields uniform bounds
   on `‖lpDiffQuot k t pH‖_{L²(H)}` and hence `∂_k pH ∈ L²(H)` (`k ∈ {0, 1}`).
-/

public section

noncomputable section

open scoped ContDiff Distributions Gradient InnerProductSpace Matrix NNReal Topology
open Filter MeasureTheory Set TopologicalSpace Metric

namespace TauCeti.PDE

open PaperLib.Analysis.StokesOseenExterior

/-! ## Section 1: Tangential Difference Quotients and Master Commutator -/

section TangentialDiffQuot

/-- The `k`-th tangential coordinate unit vector (`e₀` or `e₁`) in `ℝ³`. -/
def tangentialUnit (k : Fin 2) : Euclid3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ ⟨k.1, by omega⟩

theorem tangentialUnit_eq_basisFun (k : Fin 2) :
    tangentialUnit k = EuclideanSpace.basisFun (Fin 3) ℝ ⟨k.1, by omega⟩ := by rfl

theorem tangentialUnit_zero :
    tangentialUnit 0 = EuclideanSpace.basisFun (Fin 3) ℝ 0 := by rfl

theorem tangentialUnit_one :
    tangentialUnit 1 = EuclideanSpace.basisFun (Fin 3) ℝ 1 := by rfl

@[simp]
theorem norm_tangentialUnit (k : Fin 2) : ‖tangentialUnit k‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 ⟨k.1, by omega⟩

theorem mapsTo_tangential (k : Fin 2) (t : ℝ) :
    MapsTo (· + t • tangentialUnit k)
      (upperHalfSpace3 : Set Euclid3) (upperHalfSpace3 : Set Euclid3) :=
  mapsTo_add_smul_upperHalfSpace3 k t

theorem rev_tangential (k : Fin 2) (t : ℝ) (x : Euclid3)
    (hx : x + t • tangentialUnit k ∈ (upperHalfSpace3 : Set Euclid3)) :
    x ∈ (upperHalfSpace3 : Set Euclid3) := by
  simpa [neg_smul, add_assoc] using mapsTo_tangential k (-t) hx

private lemma preimage_tangential_upperHalfSpace3 (k : Fin 2) (t : ℝ) :
    (· + t • tangentialUnit k) ⁻¹' (upperHalfSpace3 : Set Euclid3) =
      (upperHalfSpace3 : Set Euclid3) :=
  Set.ext fun x ↦ ⟨rev_tangential k t x, fun hx ↦ mapsTo_tangential k t hx⟩

/-- Tangential translations preserve the restricted Lebesgue measure on `upperHalfSpace3`. -/
theorem measurePreserving_tangential (k : Fin 2) (t : ℝ) :
    MeasurePreserving (· + t • tangentialUnit k)
      (volume.restrict (upperHalfSpace3 : Set Euclid3))
      (volume.restrict (upperHalfSpace3 : Set Euclid3)) := by
  have hmp := (measurePreserving_add_right volume (t • tangentialUnit k)).restrict_preimage
    upperHalfSpace3.isOpen.measurableSet
  rwa [preimage_tangential_upperHalfSpace3 k t] at hmp

/-- Compact-exhaustion difference-quotient bound on `upperHalfSpace3` for any `w ∈ H¹(H)`
(not requiring zero boundary trace). -/
theorem norm_value_differenceQuotient_upperHalfSpace3_le (k : Fin 2) (t : ℝ)
    (w : W1p volume upperHalfSpace3 2) :
    ‖W1p.value (W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) w)‖ ≤
      ‖W1p.gradient w‖ := by
  let H : Set Euclid3 := (upperHalfSpace3 : Set Euclid3)
  let q := W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) w
  let g : Euclid3 → ℝ := fun x ↦ t⁻¹ * (W1p.value w (x + t • tangentialUnit k) - W1p.value w x)
  have hg_asm : AEStronglyMeasurable g (volume.restrict H) :=
    (Lp.aestronglyMeasurable (W1p.value q)).congr
      (W1p.value_differenceQuotient_ae le_rfl (tangentialUnit k) t (mapsTo_tangential k t) w)
  have hinner : eLpNorm (fun x ↦ ⟪tangentialUnit k, W1p.gradient w x⟫_ℝ) 2 (volume.restrict H) ≤
      eLpNorm (W1p.gradient w : Euclid3 → Euclid3) 2 (volume.restrict H) := by
    refine eLpNorm_mono_ae
      (aestronglyMeasurable_const.inner (Lp.aestronglyMeasurable (W1p.gradient w)))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    simpa [norm_tangentialUnit] using abs_real_inner_le_norm (tangentialUnit k) (W1p.gradient w x)
  let K : ℕ → Set Euclid3 := fun n ↦
    closedBall (0 : Euclid3) ((n + 1 : ℕ) : ℝ) ∩ {y : Euclid3 | (((n + 1 : ℕ) : ℝ)⁻¹) ≤ y 2}
  have hK_comp : ∀ n, IsCompact (K n) := fun n ↦
    (isCompact_closedBall (0 : Euclid3) _).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous)
  have hK_meas : ∀ n, MeasurableSet (K n) := fun n ↦ (hK_comp n).measurableSet
  have hK_sub : ∀ n, K n ⊆ H := fun n y hy ↦ by
    change 0 < y 2
    exact lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 (Nat.succ_pos n))) hy.2
  have hK_mono : Monotone K := fun m n hmn y hy ↦ by
    have hmn' : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hmn 1
    refine ⟨closedBall_subset_closedBall hmn' hy.1, ?_⟩
    exact (inv_anti₀ (Nat.cast_pos.2 (Nat.succ_pos m)) hmn').trans hy.2
  have hK_union : (⋃ n, K n) = H := by
    refine Subset.antisymm (iUnion_subset hK_sub) fun y hy ↦ ?_
    have hy2 : 0 < y 2 := hy
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖y‖ (y 2)⁻¹)
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact (le_max_left _ _).trans (hn.trans (by push_cast; linarith))
    · have h1 : (y 2)⁻¹ ≤ ((n + 1 : ℕ) : ℝ) :=
        (le_max_right _ _).trans (hn.trans (by push_cast; linarith))
      exact (inv_le_comm₀ (Nat.cast_pos.2 (Nat.succ_pos n)) hy2).2 h1
  have hK_bound : ∀ n, eLpNorm g 2 (volume.restrict (K n)) ≤
      eLpNorm (W1p.gradient w : Euclid3 → Euclid3) 2 (volume.restrict H) := fun n ↦ by
    refine (W1p.eLpNorm_inv_mul_value_comp_add_smul_sub_le (by norm_num) w (tangentialUnit k) t
      (hK_comp n) subset_rfl fun x hx s _ ↦ ?_).trans hinner
    simpa only [smul_smul] using mapsTo_tangential k (s * t) (hK_sub n hx)
  have hlint_K : ∀ n,
      ∫⁻ x, (K n).indicator (fun z ↦ ‖g z‖ₑ ^ (2 : ℝ)) x ∂volume ≤
        ∫⁻ x in H, ‖(W1p.gradient w : Euclid3 → Euclid3) x‖ₑ ^ (2 : ℝ) ∂volume := fun n ↦ by
    have h1 := hK_bound n
    have hgn := hg_asm.mono_measure (Measure.restrict_mono (hK_sub n) le_rfl)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hgn,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable (W1p.gradient w))] at h1
    simp only [ENNReal.toReal_ofNat] at h1
    have h2 : (∫⁻ x in K n, ‖g x‖ₑ ^ (2 : ℝ) ∂volume) ≤
        ∫⁻ x in H, ‖(W1p.gradient w : Euclid3 → Euclid3) x‖ₑ ^ (2 : ℝ) ∂volume := by
      have hpow := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 2 by norm_num)
      rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
        ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    rwa [← lintegral_indicator (hK_meas n)] at h2
  have hg_meas : AEMeasurable (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) (volume.restrict H) :=
    hg_asm.eNorm.pow_const (2 : ℝ)
  have heLp_le : eLpNorm g 2 (volume.restrict H) ≤
      eLpNorm (W1p.gradient w : Euclid3 → Euclid3) 2 (volume.restrict H) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg_asm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable (W1p.gradient w))]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have hmeas_ind : ∀ n, AEMeasurable
        (fun x ↦ (K n).indicator (fun z ↦ ‖g z‖ₑ ^ (2 : ℝ)) x) volume := fun n ↦
      (aemeasurable_indicator_iff (hK_meas n)).2
        (hg_meas.mono_measure (Measure.restrict_mono (hK_sub n) le_rfl))
    have hmono_fn : Monotone fun n x ↦ (K n).indicator (fun z ↦ ‖g z‖ₑ ^ (2 : ℝ)) x := by
      intro m n hmn x
      dsimp only
      by_cases hx : x ∈ K m
      · rw [indicator_of_mem hx, indicator_of_mem (hK_mono hmn hx)]
      · rw [indicator_of_notMem hx]; exact bot_le
    have hsup_eq : ∀ x, (⨆ n, (K n).indicator (fun z ↦ ‖g z‖ₑ ^ (2 : ℝ)) x) =
        H.indicator (fun z ↦ ‖g z‖ₑ ^ (2 : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ H
      · rw [indicator_of_mem hx]
        rw [← hK_union, mem_iUnion] at hx
        rcases hx with ⟨n₀, hn₀⟩
        refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ x) ?_
        exact le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀])
      · rw [indicator_of_notMem hx]
        exact le_antisymm (iSup_le fun n ↦ by
          rw [indicator_of_notMem (fun hn ↦ hx (hK_sub n hn))]) bot_le
    rw [← lintegral_indicator upperHalfSpace3.isOpen.measurableSet]
    change ∫⁻ x, H.indicator (fun z ↦ ‖g z‖ₑ ^ (2 : ℝ)) x ∂volume ≤ _
    simp_rw [← hsup_eq]
    rw [lintegral_iSup' hmeas_ind (Eventually.of_forall fun x m n hmn ↦ hmono_fn hmn x)]
    exact iSup_le hlint_K
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (W1p.value_differenceQuotient_ae le_rfl (tangentialUnit k) t
      (mapsTo_tangential k t) w)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) heLp_le

/-- Tangential difference quotient on `L²(upperHalfSpace3)`. -/
def lpDiffQuot (k : Fin 2) (t : ℝ)
    (p : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))) :
    Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)) :=
  t⁻¹ • (Lp.compMeasurePreserving (· + t • tangentialUnit k)
    (measurePreserving_tangential k t) p - p)

theorem lpDiffQuot_apply_ae (k : Fin 2) (t : ℝ)
    (p : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))) :
    ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      (lpDiffQuot k t p : Euclid3 → ℝ) x =
        t⁻¹ * ((p : Euclid3 → ℝ) (x + t • tangentialUnit k) - (p : Euclid3 → ℝ) x) := by
  unfold lpDiffQuot
  filter_upwards [Lp.coeFn_smul t⁻¹
      (Lp.compMeasurePreserving (· + t • tangentialUnit k)
        (measurePreserving_tangential k t) p - p),
    Lp.coeFn_sub
      (Lp.compMeasurePreserving (· + t • tangentialUnit k)
        (measurePreserving_tangential k t) p) p,
    Lp.coeFn_compMeasurePreserving p (measurePreserving_tangential k t)] with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Function.comp_apply] at h1 h2 h3
  rw [h1, h2, h3]

theorem lpDiffQuot_zero (k : Fin 2) (t : ℝ) :
    lpDiffQuot k t 0 = 0 := by
  apply Lp.ext
  filter_upwards [lpDiffQuot_apply_ae k t 0,
    Lp.coeFn_zero ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
    (measurePreserving_tangential k t).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_zero ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)))] with x h1 h2 h3
  simp only [Function.comp_apply, Pi.zero_apply] at h2 h3
  rw [h1, h2, h3, sub_self, mul_zero]

theorem lpDiffQuot_sum {ι : Type*} [Countable ι] (s : Finset ι) (k : Fin 2) (t : ℝ)
    (p : ι → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))) :
    lpDiffQuot k t (∑ i ∈ s, p i) = ∑ i ∈ s, lpDiffQuot k t (p i) := by
  apply Lp.ext
  filter_upwards [lpDiffQuot_apply_ae k t (∑ i ∈ s, p i),
    Lp.coeFn_fun_finsetSum s (fun i ↦ lpDiffQuot k t (p i)),
    ae_all_iff.mpr fun i ↦ lpDiffQuot_apply_ae k t (p i),
    Lp.coeFn_fun_finsetSum s p,
    (measurePreserving_tangential k t).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_fun_finsetSum s p)] with x h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h5
  rw [h1, h2, h4, h5, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (h3 i).symm

theorem lpDiffQuot_value_eq (k : Fin 2) (t : ℝ) (w : W1p volume upperHalfSpace3 2) :
    lpDiffQuot k t (W1p.value w) =
      W1p.value (W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) w) := by
  apply Lp.ext
  filter_upwards [lpDiffQuot_apply_ae k t (W1p.value w),
    W1p.value_differenceQuotient_ae le_rfl (tangentialUnit k) t (mapsTo_tangential k t) w]
    with x h1 h2
  rw [h1, h2]

/-- Discrete integration by parts for `lpDiffQuot` on `L²(upperHalfSpace3)`. -/
theorem inner_lpDiffQuot_eq_neg (k : Fin 2) (t : ℝ)
    (p q : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))) :
    ⟪lpDiffQuot k t p, q⟫_ℝ = -⟪p, lpDiffQuot k (-t) q⟫_ℝ := by
  unfold lpDiffQuot
  rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right]
  have hshift : ⟪Lp.compMeasurePreserving (· + t • tangentialUnit k)
        (measurePreserving_tangential k t) p, q⟫_ℝ =
      ⟪p, Lp.compMeasurePreserving (· + (-t) • tangentialUnit k)
        (measurePreserving_tangential k (-t)) q⟫_ℝ := by
    have hL : ⟪Lp.compMeasurePreserving (· + t • tangentialUnit k)
          (measurePreserving_tangential k t) p, q⟫_ℝ =
        ∫ x in (upperHalfSpace3 : Set Euclid3),
          (p : Euclid3 → ℝ) (x + t • tangentialUnit k) * (q : Euclid3 → ℝ) x := by
      rw [inner_lp_eq_setIntegral_real]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving p (measurePreserving_tangential k t)] with x hx
      simp only [Function.comp_apply] at hx
      rw [hx]
    have hR : ⟪p, Lp.compMeasurePreserving (· + (-t) • tangentialUnit k)
          (measurePreserving_tangential k (-t)) q⟫_ℝ =
        ∫ x in (upperHalfSpace3 : Set Euclid3),
          (p : Euclid3 → ℝ) x * (q : Euclid3 → ℝ) (x + (-t) • tangentialUnit k) := by
      rw [inner_lp_eq_setIntegral_real]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving q (measurePreserving_tangential k (-t))]
        with x hx
      simp only [Function.comp_apply] at hx
      rw [hx]
    rw [hL, hR]
    have hmp := (measurePreserving_tangential k (-t)).integral_comp
      (MeasurableEquiv.addRight ((-t) • tangentialUnit k)).measurableEmbedding
      (fun x ↦ (p : Euclid3 → ℝ) (x + t • tangentialUnit k) * (q : Euclid3 → ℝ) x)
    have hsimp : (fun x ↦ (p : Euclid3 → ℝ)
          ((x + (-t) • tangentialUnit k) + t • tangentialUnit k) *
          (q : Euclid3 → ℝ) (x + (-t) • tangentialUnit k)) =
        fun x ↦ (p : Euclid3 → ℝ) x * (q : Euclid3 → ℝ) (x + (-t) • tangentialUnit k) := by
      funext x
      simp [add_assoc, neg_smul]
    rw [hsimp] at hmp
    exact hmp.symm
  rw [hshift, inv_neg]
  simp only [starRingEnd_apply, star_trivial]
  ring

private lemma abs_flatSlope3_sub_le {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (j : Fin 3) (x y : Euclid3) :
    |flatSlope3 ψ j x - flatSlope3 ψ j y| ≤ M * ‖x - y‖ := by
  fin_cases j
  · change |flatSlope3 ψ 0 x - flatSlope3 ψ 0 y| ≤ M * ‖x - y‖
    have h := (hψ.lipschitzWith_flatSlope (by norm_num) 0).dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at h
    rw [flatSlope3_zero, flatSlope3_zero]
    exact h
  · change |flatSlope3 ψ 1 x - flatSlope3 ψ 1 y| ≤ M * ‖x - y‖
    have h := (hψ.lipschitzWith_flatSlope (by norm_num) 1).dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at h
    rw [flatSlope3_one, flatSlope3_one]
    exact h
  · simpa [flatSlope3_two] using mul_nonneg hψ.pos.le (norm_nonneg (x - y))

/-- **Master commutator estimate on `upperHalfSpace3`**:
`‖B_j (D_k^t v) - D_k^t (B_j v)‖_{L²(H)} ≤ M ‖∇v‖_{L²(H)}` uniformly for all `t ∈ ℝ`. -/
theorem norm_flatDerivL_differenceQuotient_sub_le {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (j : Fin 3) (k : Fin 2) (t : ℝ)
    (v : W1p volume upperHalfSpace3 2) :
    ‖flatDerivL hψ upperHalfSpace3 j
        (W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) v) -
      lpDiffQuot k t (flatDerivL hψ upperHalfSpace3 j v)‖ ≤ M * ‖W1p.gradient v‖ := by
  let H : Set Euclid3 := (upperHalfSpace3 : Set Euclid3)
  let Dtv := W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) v
  let gShift : Lp Euclid3 2 (volume.restrict H) :=
    Lp.compMeasurePreserving (· + t • tangentialUnit k) (measurePreserving_tangential k t)
      (W1p.gradient v)
  have hdiff_ae : ∀ᵐ x ∂volume.restrict H,
      ((flatDerivL hψ upperHalfSpace3 j Dtv -
        lpDiffQuot k t (flatDerivL hψ upperHalfSpace3 j v) :
          Lp ℝ 2 (volume.restrict H)) : Euclid3 → ℝ) x =
      t⁻¹ * (flatSlope3 ψ j (x + t • tangentialUnit k) - flatSlope3 ψ j x) *
        ⟪(gShift : Euclid3 → Euclid3) x, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ := by
    have hcomp_B := (measurePreserving_tangential k t).quasiMeasurePreserving.ae_eq_comp
      (flatDerivL_apply_ae hψ j v)
    filter_upwards [Lp.coeFn_sub (flatDerivL hψ upperHalfSpace3 j Dtv)
        (lpDiffQuot k t (flatDerivL hψ upperHalfSpace3 j v)),
      flatDerivL_apply_ae hψ j Dtv,
      lpDiffQuot_apply_ae k t (flatDerivL hψ upperHalfSpace3 j v),
      flatDerivL_apply_ae hψ j v, hcomp_B,
      W1p.gradient_differenceQuotient_ae le_rfl (tangentialUnit k) t (mapsTo_tangential k t) v,
      Lp.coeFn_compMeasurePreserving (W1p.gradient v) (measurePreserving_tangential k t)]
      with x hsub hBD hlp hB hBs hgrad hgs
    simp only [Pi.sub_apply, Function.comp_apply] at hsub hBs hgs
    rw [hsub, hBD, hlp, hBs, hB, hgrad, hgs, inner_smul_left, inner_smul_left,
      inner_sub_left, inner_sub_left]
    simp only [conj_trivial]
    ring
  have hle_smul : ‖flatDerivL hψ upperHalfSpace3 j Dtv -
      lpDiffQuot k t (flatDerivL hψ upperHalfSpace3 j v)‖ ≤ ‖M • gShift‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hdiff_ae, Lp.coeFn_smul M gShift] with x hx hsm
    rw [hx, hsm, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hψ.pos, abs_mul, abs_mul]
    have h1 : |t⁻¹| * |flatSlope3 ψ j (x + t • tangentialUnit k) - flatSlope3 ψ j x| ≤ M := by
      rcases eq_or_ne t 0 with rfl | ht
      · simp [hψ.pos.le]
      · have hlip := abs_flatSlope3_sub_le hψ j (x + t • tangentialUnit k) x
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_tangentialUnit, mul_one] at hlip
        calc |t⁻¹| * |flatSlope3 ψ j (x + t • tangentialUnit k) - flatSlope3 ψ j x|
            ≤ |t|⁻¹ * (M * |t|) := by
              rw [abs_inv]
              exact mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 (abs_nonneg t))
          _ = M := by field_simp [abs_ne_zero.2 ht]
    have h2 : |⟪(gShift : Euclid3 → Euclid3) x,
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ| ≤ ‖(gShift : Euclid3 → Euclid3) x‖ := by
      have h := abs_real_inner_le_norm ((gShift : Euclid3 → Euclid3) x)
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      rwa [PiLp.norm_single, norm_one, mul_one] at h
    exact mul_le_mul h1 h2 (abs_nonneg _) hψ.pos.le
  refine hle_smul.trans_eq ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hψ.pos, Lp.norm_compMeasurePreserving]

/-- Summed master commutator bound: `‖∑_j B_j (D_k^t u_j) - D_k^t (∑_j B_j u_j)‖ ≤ M ∑_j ‖∇u_j‖`. -/
theorem norm_sum_flatDerivL_differenceQuotient_sub_le {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    (k : Fin 2) (t : ℝ) (u : Fin 3 → W1p volume upperHalfSpace3 2) :
    ‖∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j
        (W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) (u j)) -
      lpDiffQuot k t (∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (u j))‖ ≤
      M * ∑ j : Fin 3, ‖W1p.gradient (u j)‖ := by
  rw [lpDiffQuot_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
    norm_flatDerivL_differenceQuotient_sub_le hψ j k t (u j))

end TangentialDiffQuot

/-! ## Section 2: Half-Space Bogovskii + Piola Right Inverse and Tangential Velocity Estimates -/

section HalfSpaceTangentialVelocity

/-- Open cylinder `{y | ‖tangentialCoord y‖ < 2 r₀ ∧ y₂ < 2 r₀}` whose intersection with
`upperHalfSpace3` is `flatBoxOpen (2 * r₀)`. -/
private def bigBoxUpperOpen (r₀ : ℝ) : Opens Euclid3 :=
  ⟨{y : Euclid3 | ‖tangentialCoordCLM y‖ < 2 * r₀ ∧ (EuclideanSpace.proj (2 : Fin 3)) y < 2 * r₀},
    (isOpen_lt (continuous_norm.comp tangentialCoordCLM.continuous) continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const)⟩

private lemma mem_bigBoxUpperOpen {r₀ : ℝ} {y : Euclid3} :
    y ∈ (bigBoxUpperOpen r₀ : Set Euclid3) ↔ ‖tangentialCoord y‖ < 2 * r₀ ∧ y 2 < 2 * r₀ := by
  change ‖tangentialCoordCLM y‖ < 2 * r₀ ∧ y 2 < 2 * r₀ ↔ _
  rw [tangentialCoordCLM_apply]

private lemma flatBoxOpen_two_eq_inf (r₀ : ℝ) :
    flatBoxOpen (2 * r₀) = upperHalfSpace3 ⊓ bigBoxUpperOpen r₀ := by
  ext y
  rw [coe_flatBoxOpen, mem_flatBox, Opens.coe_inf, mem_inter_iff, SetLike.mem_coe,
    mem_upperHalfSpace3, mem_bigBoxUpperOpen]
  tauto

private lemma closedBall_subset_bigBoxUpperOpen {r₀ : ℝ} (hr₀ : 0 < r₀) :
    closedBall (0 : Euclid3) r₀ ⊆ (bigBoxUpperOpen r₀ : Set Euclid3) := by
  intro y hy
  rw [mem_closedBall_zero_iff] at hy
  rw [mem_bigBoxUpperOpen]
  refine ⟨?_, ?_⟩
  · have htan : ‖tangentialCoord y‖ ≤ ‖y‖ := by
      have h := tangentialCoordCLM.le_opNorm y
      rw [tangentialCoordCLM_apply] at h
      exact h.trans (mul_le_of_le_one_left (norm_nonneg y) norm_tangentialCoordCLM_le)
    linarith
  · have h2 : y 2 ≤ ‖y‖ := (le_abs_self (y 2)).trans (PiLp.norm_apply_le y 2)
    linarith

private lemma closedBall_inter_upperHalfSpace3_subset_flatBox_two {r₀ : ℝ} (hr₀ : 0 < r₀) :
    closedBall (0 : Euclid3) r₀ ∩ (upperHalfSpace3 : Set Euclid3) ⊆ flatBox (2 * r₀) := by
  intro y hy
  have h1 := (mem_bigBoxUpperOpen).1 (closedBall_subset_bigBoxUpperOpen hr₀ hy.1)
  have h2 : 0 < y 2 := mem_upperHalfSpace3.1 hy.2
  exact (mem_flatBox).2 ⟨h1.1, h2, h1.2⟩

private lemma mem_w1p0_of_opens_eq {U V Ω : Opens Euclid3} (hUV : U = V) (hU : U ≤ Ω)
    (u : W1p volume Ω 2) (hu : W1p.restrictL (hUV ▸ hU) u ∈ w1p0Submodule volume V 2) :
    W1p.restrictL hU u ∈ w1p0Submodule volume U 2 := by
  subst hUV
  exact hu

/-- Restricting a `W1p0` function on `upperHalfSpace3` supported in `closedBall 0 r₀` to
`flatBoxOpen (2 * r₀)` stays in `W1p0`. -/
private lemma restrictL_flatBoxOpen_two_mem_w1p0 {r₀ : ℝ} (hr₀ : 0 < r₀)
    {u : W1p0 volume upperHalfSpace3 2}
    (hsupp : ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ closedBall (0 : Euclid3) r₀ → W1p.value (u : W1p volume upperHalfSpace3 2) x = 0) :
    W1p.restrictL (flatBoxOpen_le_upperHalfSpace3 (2 * r₀)) (u : W1p volume upperHalfSpace3 2) ∈
      w1p0Submodule volume (flatBoxOpen (2 * r₀)) 2 := by
  have hmem := W1p.restrictL_mem_w1p0Submodule_of_isCompact
    (V := bigBoxUpperOpen r₀) (isCompact_closedBall (0 : Euclid3) r₀)
    (closedBall_subset_bigBoxUpperOpen hr₀) u.2 hsupp
  exact mem_w1p0_of_opens_eq (flatBoxOpen_two_eq_inf r₀)
    (flatBoxOpen_le_upperHalfSpace3 (2 * r₀)) (u : W1p volume upperHalfSpace3 2) hmem

/-- Extending a `W1p0` function from `flatBoxOpen (2 * r₀)` to `upperHalfSpace3` by zero gives a
`flatDerivL` agreeing with the zero-extension of `flatDerivL` on `flatBoxOpen (2 * r₀)`. -/
private lemma flatDerivL_extendByZeroL_ae {M r₀ : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (j : Fin 3)
    (v : W1p0 volume (flatBoxOpen (2 * r₀)) 2) :
    let hQ : flatBoxOpen (2 * r₀) ≤ upperHalfSpace3 := flatBoxOpen_le_upperHalfSpace3 (2 * r₀)
    ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      (flatDerivL hψ upperHalfSpace3 j (W1p0.extendByZeroL hQ v : W1p volume upperHalfSpace3 2) :
          Euclid3 → ℝ) x =
        (flatBox (2 * r₀)).indicator
          (flatDerivL hψ (flatBoxOpen (2 * r₀)) j
            (v : W1p volume (flatBoxOpen (2 * r₀)) 2) : Euclid3 → ℝ) x := by
  let Q := flatBoxOpen (2 * r₀)
  let hQ : Q ≤ upperHalfSpace3 := flatBoxOpen_le_upperHalfSpace3 (2 * r₀)
  have hQsub : (Q : Set Euclid3) ⊆ (upperHalfSpace3 : Set Euclid3) := hQ
  have hQmeas : MeasurableSet (Q : Set Euclid3) := Q.isOpen.measurableSet
  have hgrad : (W1p.gradient (W1p0.extendByZeroL hQ v : W1p volume upperHalfSpace3 2) :
        Euclid3 → Euclid3) =ᵐ[volume.restrict (upperHalfSpace3 : Set Euclid3)]
      (Q : Set Euclid3).indicator (W1p.gradient (v : W1p volume Q 2) : Euclid3 → Euclid3) := by
    rw [W1p0.gradient_extendByZeroL hQ v]
    exact coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) hQmeas.nullMeasurableSet hQsub
      (W1p.gradient (v : W1p volume Q 2))
  have hflatQ := (ae_restrict_iff' hQmeas).1 (flatDerivL_apply_ae hψ j (v : W1p volume Q 2))
  filter_upwards [flatDerivL_apply_ae hψ j (W1p0.extendByZeroL hQ v : W1p volume upperHalfSpace3 2),
    hgrad, ae_restrict_of_ae hflatQ] with x h1 h2 h3
  rw [h1, h2]
  by_cases hx : x ∈ (Q : Set Euclid3)
  · have hx' : x ∈ flatBox (2 * r₀) := hx
    rw [indicator_of_mem hx, indicator_of_mem hx', h3 hx]
  · have hx' : x ∉ flatBox (2 * r₀) := hx
    rw [indicator_of_notMem hx, indicator_of_notMem hx']
    simp

private lemma sum_flatDerivL_extendByZeroL_eq {M r₀ : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ)
    {g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hgsupp : ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ flatBox (2 * r₀) → (g : Euclid3 → ℝ) x = 0)
    (wQ : Fin 3 → W1p0 volume (flatBoxOpen (2 * r₀)) 2)
    (hdivQ : ∑ j : Fin 3, flatDerivL hψ (flatBoxOpen (2 * r₀)) j
        (wQ j : W1p volume (flatBoxOpen (2 * r₀)) 2) =
      Wkp.restrictL (flatBoxOpen_le_upperHalfSpace3 (2 * r₀)) 0 g) :
    ∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j
      (W1p0.extendByZeroL (flatBoxOpen_le_upperHalfSpace3 (2 * r₀)) (wQ j) :
        W1p volume upperHalfSpace3 2) = g := by
  let Q := flatBoxOpen (2 * r₀)
  let hQ : Q ≤ upperHalfSpace3 := flatBoxOpen_le_upperHalfSpace3 (2 * r₀)
  apply Lp.ext
  have hrest_ae : ((Wkp.restrictL hQ 0 g : Lp ℝ 2 (volume.restrict (Q : Set Euclid3))) :
        Euclid3 → ℝ) =ᵐ[volume.restrict (Q : Set Euclid3)] (g : Euclid3 → ℝ) := by
    simpa only [Wkp.value_zero] using Wkp.value_restrictL_ae hQ 0 g
  have hsumQ_ae : ∀ᵐ x ∂volume.restrict (Q : Set Euclid3),
      (∑ j : Fin 3, (flatDerivL hψ Q j (wQ j : W1p volume Q 2) : Euclid3 → ℝ) x) =
        (g : Euclid3 → ℝ) x := by
    have h1 := Lp.coeFn_fun_finsetSum Finset.univ
      (fun j : Fin 3 ↦ flatDerivL hψ Q j (wQ j : W1p volume Q 2))
    rw [hdivQ] at h1
    filter_upwards [h1, hrest_ae] with x hx1 hx2
    exact hx1.symm.trans hx2
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun j : Fin 3 ↦ flatDerivL hψ upperHalfSpace3 j
        (W1p0.extendByZeroL hQ (wQ j) : W1p volume upperHalfSpace3 2)),
    ae_all_iff.mpr fun j ↦ flatDerivL_extendByZeroL_ae hψ j (wQ j),
    ae_restrict_of_ae ((ae_restrict_iff' Q.isOpen.measurableSet).1 hsumQ_ae),
    hgsupp] with x hsumL hBj hQeq hzero
  rw [hsumL]
  by_cases hx : x ∈ flatBox (2 * r₀)
  · have hEq : ∑ j : Fin 3,
        (flatDerivL hψ upperHalfSpace3 j
          (W1p0.extendByZeroL hQ (wQ j) : W1p volume upperHalfSpace3 2) : Euclid3 → ℝ) x =
        ∑ j : Fin 3, (flatDerivL hψ Q j (wQ j : W1p volume Q 2) : Euclid3 → ℝ) x :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hBj j, indicator_of_mem hx]
    exact hEq.trans (hQeq hx)
  · rw [hzero hx]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hBj j, indicator_of_notMem hx]

private lemma exists_bogovskii_flatBoxOpen {r : ℝ} (hr : 0 < r) :
    ∃ B : l2ZeroMeanSubmodule (flatBoxOpen r) →L[ℝ] SobolevH10Vec (flatBoxOpen r),
      ∀ f : l2ZeroMeanSubmodule (flatBoxOpen r),
        sobolevDivH10L (Ω := flatBoxOpen r) (B f) =
          (f : Lp ℝ 2 (volume.restrict (flatBoxOpen r : Set Euclid3))) :=
  exists_bogovskii_starShaped (isStarShapedBall_flatBox hr)

private lemma exists_halfSpace_piola_bogovskii_of_op {M r₀ : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    (B : l2ZeroMeanSubmodule (flatBoxOpen (2 * r₀)) →L[ℝ] SobolevH10Vec (flatBoxOpen (2 * r₀)))
    (hB : ∀ f : l2ZeroMeanSubmodule (flatBoxOpen (2 * r₀)),
      sobolevDivH10L (Ω := flatBoxOpen (2 * r₀)) (B f) =
        (f : Lp ℝ 2 (volume.restrict (flatBoxOpen (2 * r₀) : Set Euclid3))))
    (g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)))
    (hgsupp : ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ flatBox (2 * r₀) → (g : Euclid3 → ℝ) x = 0)
    (hgint : ∫ x in flatBox (2 * r₀), (g : Euclid3 → ℝ) x = 0) :
    ∃ v : Fin 3 → W1p0 volume upperHalfSpace3 2,
      (∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (v j : W1p volume upperHalfSpace3 2) = g) ∧
      (∀ j : Fin 3, ‖(v j : W1p volume upperHalfSpace3 2)‖ ≤ ((1 + 4 * M) * ‖B‖) * ‖g‖) := by
  have hQ : flatBoxOpen (2 * r₀) ≤ upperHalfSpace3 := flatBoxOpen_le_upperHalfSpace3 (2 * r₀)
  let gQ : Lp ℝ 2 (volume.restrict (flatBoxOpen (2 * r₀) : Set Euclid3)) := Wkp.restrictL hQ 0 g
  have hrest_ae : (gQ : Euclid3 → ℝ) =ᵐ[volume.restrict (flatBoxOpen (2 * r₀) : Set Euclid3)]
      (g : Euclid3 → ℝ) := by
    simpa only [Wkp.value_zero] using Wkp.value_restrictL_ae hQ 0 g
  have hmeas_lt : volume (flatBoxOpen (2 * r₀) : Set Euclid3) < ⊤ :=
    (isBounded_flatBox (2 * r₀)).measure_lt_top
  have hgQ_mem : gQ ∈ l2ZeroMeanSubmodule (flatBoxOpen (2 * r₀)) := by
    rw [mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hmeas_lt, integral_congr_ae hrest_ae]
    exact hgint
  let gQ0 : l2ZeroMeanSubmodule (flatBoxOpen (2 * r₀)) := ⟨gQ, hgQ_mem⟩
  let wQ : Fin 3 → W1p0 volume (flatBoxOpen (2 * r₀)) 2 :=
    piolaH10 hψ (flatBoxOpen (2 * r₀)) (B gQ0)
  let v : Fin 3 → W1p0 volume upperHalfSpace3 2 := fun j ↦ W1p0.extendByZeroL hQ (wQ j)
  have hdivQ : ∑ j : Fin 3, flatDerivL hψ (flatBoxOpen (2 * r₀)) j
      (wQ j : W1p volume (flatBoxOpen (2 * r₀)) 2) = gQ := by
    rw [sum_flatDerivL_piolaH10 hψ (flatBoxOpen (2 * r₀)) (B gQ0), hB gQ0]
  refine ⟨v, sum_flatDerivL_extendByZeroL_eq hψ hgsupp wQ hdivQ, fun j ↦ ?_⟩
  have hnorm_gQ0 : ‖gQ0‖ ≤ ‖g‖ := Wkp.norm_restrictL_le hQ 0 g
  calc ‖(v j : W1p volume upperHalfSpace3 2)‖
      = ‖(wQ j : W1p volume (flatBoxOpen (2 * r₀)) 2)‖ := W1p0.norm_extendByZeroL hQ (wQ j)
    _ ≤ (1 + 4 * M) * ‖B gQ0‖ := norm_piolaH10_apply_le hψ (flatBoxOpen (2 * r₀)) (B gQ0) j
    _ ≤ (1 + 4 * M) * (‖B‖ * ‖gQ0‖) :=
        mul_le_mul_of_nonneg_left (B.le_opNorm gQ0) (by linarith [hψ.pos])
    _ ≤ (1 + 4 * M) * ‖B‖ * ‖g‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnorm_gQ0 (norm_nonneg B))
          (by linarith [hψ.pos])

/-- **Half-space Piola-Bogovskii right inverse** on `flatBoxOpen (2 * r₀)` extended by zero to
`upperHalfSpace3`: every `g ∈ L²(H)` vanishing a.e. outside `flatBox (2 * r₀)` with zero integral
on `flatBox (2 * r₀)` is `∑_j B_j v_j` for `v_j ∈ H¹₀(H)` with `‖v_j‖ ≤ C_w ‖g‖`. -/
theorem exists_halfSpace_piola_bogovskii {M r₀ : ℝ} (hr₀ : 0 < r₀)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ) :
    ∃ C_w : ℝ, 0 ≤ C_w ∧
      ∀ (g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))),
        (∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
          x ∉ flatBox (2 * r₀) → (g : Euclid3 → ℝ) x = 0) →
        (∫ x in flatBox (2 * r₀), (g : Euclid3 → ℝ) x = 0) →
        ∃ v : Fin 3 → W1p0 volume upperHalfSpace3 2,
          (∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (v j : W1p volume upperHalfSpace3 2) = g) ∧
          (∀ j : Fin 3, ‖(v j : W1p volume upperHalfSpace3 2)‖ ≤ C_w * ‖g‖) :=
  (exists_bogovskii_flatBoxOpen (show 0 < 2 * r₀ by linarith)).elim fun B hB ↦
    ⟨(1 + 4 * M) * ‖B‖, mul_nonneg (by linarith [hψ.pos]) (norm_nonneg B),
      fun g hgsupp hgint ↦ exists_halfSpace_piola_bogovskii_of_op hψ B hB g hgsupp hgint⟩

/-- Elementary quadratic-to-linear inequality without square roots:
if `a X² ≤ b E X + c E²` (`a > 0`, `b, c, E ≥ 0`), then `X ≤ (b / a + c / a + 1) E`. -/
private lemma le_mul_of_sq_le_linear_add_sq {a b c X E : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hE : 0 ≤ E)
    (h : a * X ^ 2 ≤ b * E * X + c * E ^ 2) :
    X ≤ (b / a + c / a + 1) * E := by
  let D : ℝ := b / a + c / a + 1
  have hD1 : 1 ≤ D := by
    have h1 : 0 ≤ b / a := div_nonneg hb ha.le
    have h2 : 0 ≤ c / a := div_nonneg hc ha.le
    dsimp only [D]; linarith
  have haD : a * D = b + c + a := by dsimp only [D]; field_simp [ha.ne']
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le hE with rfl | hEpos
  · simp only [mul_zero, zero_mul] at h hlt
    have hpos : 0 < a * X ^ 2 := mul_pos ha (sq_pos_of_pos hlt)
    linarith
  · have hXpos : 0 < X := (mul_pos (by linarith) hEpos).trans hlt
    have hEX : E ≤ X := le_of_lt ((le_mul_of_one_le_left hE hD1).trans_lt hlt)
    have h1 : c * E ^ 2 ≤ c * E * X := by
      have : c * E * E ≤ c * E * X := mul_le_mul_of_nonneg_left hEX (mul_nonneg hc hE)
      linarith
    have h2 : a * X ^ 2 ≤ (b + c) * E * X := by linarith
    have h3 : (b + c) * E * X < a * D * E * X := by
      have hEXp : 0 < E * X := mul_pos hEpos hXpos
      have hlt_bc : b + c < a * D := by linarith
      have := mul_lt_mul_of_pos_right hlt_bc hEXp
      linarith
    have h4 : a * D * E * X < a * X ^ 2 := by
      have hAXp : 0 < a * X := mul_pos ha hXpos
      have := mul_lt_mul_of_pos_left hlt hAXp
      linarith
    linarith

/-- Support propagation under small tangential shifts (`|t| < r₀ / 4`). -/
private lemma support_differenceQuotient_closedBall {r₀ : ℝ} (hr₀ : 0 < r₀)
    {u : W1p volume upperHalfSpace3 2}
    (hsupp : ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ ball (0 : Euclid3) (3 * r₀ / 4) → W1p.value u x = 0 ∧ W1p.gradient u x = 0)
    (k : Fin 2) {t : ℝ} (ht : |t| < r₀ / 4) :
    let Dtu := W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) u
    ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ closedBall (0 : Euclid3) r₀ →
        W1p.value Dtu x = 0 ∧ W1p.gradient Dtu x = 0 := by
  let Dtu := W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) u
  have hshift := (measurePreserving_tangential k t).quasiMeasurePreserving.ae_eq_comp
    (show (fun x ↦ x ∉ ball (0 : Euclid3) (3 * r₀ / 4) →
        W1p.value u x = 0 ∧ W1p.gradient u x = 0) =ᵐ[volume.restrict
          (upperHalfSpace3 : Set Euclid3)]
        fun _ ↦ True from hsupp.mono fun x hx ↦ eq_true hx)
  filter_upwards [W1p.value_differenceQuotient_ae le_rfl (tangentialUnit k) t
      (mapsTo_tangential k t) u,
    W1p.gradient_differenceQuotient_ae le_rfl (tangentialUnit k) t (mapsTo_tangential k t) u,
    hsupp, hshift] with x hv hg h0 hs hnot
  have hx_norm : r₀ < ‖x‖ := by
    rwa [mem_closedBall_zero_iff, not_le] at hnot
  have hx1 : x ∉ ball (0 : Euclid3) (3 * r₀ / 4) := by
    rw [mem_ball_zero_iff, not_lt]; linarith
  have hx2 : x + t • tangentialUnit k ∉ ball (0 : Euclid3) (3 * r₀ / 4) := by
    rw [mem_ball_zero_iff, not_lt]
    have htri : ‖x‖ ≤ ‖x + t • tangentialUnit k‖ + ‖t • tangentialUnit k‖ := by
      have := norm_sub_le (x + t • tangentialUnit k) (t • tangentialUnit k)
      simpa [add_sub_cancel_right] using this
    rw [norm_smul, Real.norm_eq_abs, norm_tangentialUnit, mul_one] at htri
    linarith
  have hs' : x + t • tangentialUnit k ∉ ball (0 : Euclid3) (3 * r₀ / 4) →
      W1p.value u (x + t • tangentialUnit k) = 0 ∧
      W1p.gradient u (x + t • tangentialUnit k) = 0 := of_eq_true hs
  rw [hv, hg, (h0 hx1).1, (h0 hx1).2, (hs' hx2).1, (hs' hx2).2]
  simp

private lemma coercivity_sum_flatPrincipal {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (w : Fin 3 → W1p volume upperHalfSpace3 2) :
    (1 / (3 * (1 + M) ^ 2)) * (∑ j : Fin 3, ‖W1p.gradient (w j)‖) ^ 2 ≤
      ∑ j : Fin 3, energyFormH1 (flatPrincipal ψ) 0 0 (w j) (w j) := by
  have hMpos : 0 < M := hψ.pos
  have ha0 := uniformlyEllipticOn_iff.1 (hψ.uniformlyEllipticOn_flatPrincipal (by norm_num))
  have ha : UniformlyEllipticOn (upperHalfSpace3 : Set Euclid3) (flatPrincipal ψ)
      (1 / (1 + M) ^ 2) ((1 + M) ^ 5) :=
    uniformlyEllipticOn_iff.2 ⟨ha0.1, ha0.2.1, fun x _ ↦ ha0.2.2 (mem_univ x)⟩
  have hK := (hψ.lipschitzWith_matrixBilinearForm_flatPrincipal (by norm_num)).lipschitzOnWith
    (s := (upperHalfSpace3 : Set Euclid3))
  let : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 3 → Fin 3 → ℝ))
  have hmeas : AEStronglyMeasurable (flatPrincipal ψ)
      (volume.restrict (upperHalfSpace3 : Set Euclid3)) :=
    (continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn).aestronglyMeasurable
      upperHalfSpace3.isOpen.measurableSet
  have hlow : ∀ j : Fin 3, (1 / (1 + M) ^ 2) * ‖W1p.gradient (w j)‖ ^ 2 ≤
      energyFormH1 (flatPrincipal ψ) 0 0 (w j) (w j) := fun j ↦
    ha.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (gamma := 0) hmeas
      aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) (w j)
  have hcs : (∑ j : Fin 3, ‖W1p.gradient (w j)‖) ^ 2 ≤
      3 * ∑ j : Fin 3, ‖W1p.gradient (w j)‖ ^ 2 := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖W1p.gradient (w 0)‖ - ‖W1p.gradient (w 1)‖),
      sq_nonneg (‖W1p.gradient (w 1)‖ - ‖W1p.gradient (w 2)‖),
      sq_nonneg (‖W1p.gradient (w 0)‖ - ‖W1p.gradient (w 2)‖)]
  calc (1 / (3 * (1 + M) ^ 2)) * (∑ j : Fin 3, ‖W1p.gradient (w j)‖) ^ 2
      ≤ (1 / (3 * (1 + M) ^ 2)) * (3 * ∑ j : Fin 3, ‖W1p.gradient (w j)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ∑ j : Fin 3, (1 / (1 + M) ^ 2) * ‖W1p.gradient (w j)‖ ^ 2 := by
        rw [← Finset.mul_sum]; field_simp
    _ ≤ ∑ j : Fin 3, energyFormH1 (flatPrincipal ψ) 0 0 (w j) (w j) :=
        Finset.sum_le_sum fun j _ ↦ hlow j

private lemma integrable_of_memLp_two_isBounded {s : Set Euclid3} (hs : Bornology.IsBounded s)
    {f : Euclid3 → ℝ} (hf : MemLp f 2 (volume.restrict s)) :
    Integrable f (volume.restrict s) := by
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs.measure_lt_top⟩
  exact hf.integrable one_le_two

private lemma norm_value_differenceQuotient_of_mem_w1p0 (k : Fin 2) (t : ℝ)
    {v : W1p volume upperHalfSpace3 2} (hv : v ∈ w1p0Submodule volume upperHalfSpace3 2) :
    ‖W1p.value (W1p.differenceQuotient le_rfl (tangentialUnit k) t
        (mapsTo_tangential k t) v)‖ ≤ ‖W1p.gradient v‖ := by
  have h := W1p0.norm_value_differenceQuotient_le (by norm_num)
    (mapsTo_tangential k t) (rev_tangential k t) ⟨v, hv⟩
  rwa [norm_tangentialUnit, one_mul] at h

private lemma abs_energyFormH1_flatPrincipal_dq_add_le {M : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    (k : Fin 2) (t : ℝ) (u v : W1p volume upperHalfSpace3 2) :
    |energyFormH1 (flatPrincipal ψ) 0 0
        (W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) u) v +
      energyFormH1 (flatPrincipal ψ) 0 0 u
        (W1p.differenceQuotient le_rfl (tangentialUnit k) (-t) (mapsTo_tangential k (-t)) v)| ≤
      (flatPrincipalLipConst M hψ.pos.le : ℝ) * ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by
  have hcoeff := hψ.memLp_energyIntegrand_flatPrincipal (by norm_num) upperHalfSpace3
  have hKlip := (hψ.lipschitzWith_matrixBilinearForm_flatPrincipal (by norm_num)).lipschitzOnWith
    (s := (upperHalfSpace3 : Set Euclid3))
  have hdq := abs_energyFormH1_differenceQuotient_add_le (mapsTo_tangential k) hcoeff hKlip t u v
  rwa [norm_tangentialUnit, mul_one] at hdq

private lemma diffQuot_div_properties {M r₀ : ℝ} (hr₀ : 0 < r₀)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    {hH : W1p volume upperHalfSpace3 2} {uH : Fin 3 → W1p volume upperHalfSpace3 2}
    (huH0 : ∀ j : Fin 3, uH j ∈ w1p0Submodule volume upperHalfSpace3 2)
    (hdivH : ∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (uH j) = W1p.value hH)
    (huH_supp : ∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ ball (0 : Euclid3) (3 * r₀ / 4) →
        W1p.value (uH j) x = 0 ∧ W1p.gradient (uH j) x = 0)
    (k : Fin 2) {t : ℝ} (ht : |t| < r₀ / 4) :
    (∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ flatBox (2 * r₀) →
        ((∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j
          (W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) (uH j)) :
            Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))) : Euclid3 → ℝ) x = 0) ∧
    (∫ x in flatBox (2 * r₀),
        ((∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j
          (W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) (uH j)) :
            Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))) : Euclid3 → ℝ) x = 0) ∧
    ‖∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j
        (W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) (uH j))‖ ≤
      ‖hH‖ + M * ∑ j : Fin 3, ‖uH j‖ := by
  let Dtu : Fin 3 → W1p volume upperHalfSpace3 2 := fun j ↦
    W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) (uH j)
  let g_div : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)) :=
    ∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (Dtu j)
  have hDtu_supp : ∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ closedBall (0 : Euclid3) r₀ →
        W1p.value (Dtu j) x = 0 ∧ W1p.gradient (Dtu j) x = 0 :=
    fun j ↦ support_differenceQuotient_closedBall hr₀ (huH_supp j) k ht
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun j : Fin 3 ↦ flatDerivL hψ upperHalfSpace3 j (Dtu j)),
      ae_all_iff.mpr fun j ↦ flatDerivL_apply_ae hψ j (Dtu j),
      ae_all_iff.mpr hDtu_supp,
      ae_restrict_mem upperHalfSpace3.isOpen.measurableSet] with x hsum hBj hs hxH hnot
    have hncb : x ∉ closedBall (0 : Euclid3) r₀ := fun hcb ↦
      hnot (closedBall_inter_upperHalfSpace3_subset_flatBox_two hr₀ ⟨hcb, hxH⟩)
    rw [hsum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hBj j, (hs j hncb).2]
    simp
  · have hQ : flatBoxOpen (2 * r₀) ≤ upperHalfSpace3 := flatBoxOpen_le_upperHalfSpace3 (2 * r₀)
    have hDtuQ : ∀ j : Fin 3,
        W1p.restrictL hQ (Dtu j) ∈ w1p0Submodule volume (flatBoxOpen (2 * r₀)) 2 := fun j ↦ by
      have hmem : Dtu j ∈ w1p0Submodule volume upperHalfSpace3 2 :=
        W1p.differenceQuotient_mem_w1p0Submodule (mapsTo_tangential k t) (rev_tangential k t)
          (huH0 j)
      exact restrictL_flatBoxOpen_two_mem_w1p0 (u := ⟨Dtu j, hmem⟩) hr₀
        ((hDtu_supp j).mono fun x hx hnot ↦ (hx hnot).1)
    have hrest : Wkp.restrictL hQ 0 g_div =
        ∑ j : Fin 3, flatDerivL hψ (flatBoxOpen (2 * r₀)) j (W1p.restrictL hQ (Dtu j)) := by
      simp only [g_div, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (flatDerivL_restrictL hψ hQ j _).symm
    have hrest_ae : ((Wkp.restrictL hQ 0 g_div :
          Lp ℝ 2 (volume.restrict (flatBoxOpen (2 * r₀) : Set Euclid3))) : Euclid3 → ℝ)
            =ᵐ[volume.restrict (flatBoxOpen (2 * r₀) : Set Euclid3)] (g_div : Euclid3 → ℝ) := by
      simpa only [Wkp.value_zero] using Wkp.value_restrictL_ae hQ 0 g_div
    have hQbdd : Bornology.IsBounded (flatBoxOpen (2 * r₀) : Set Euclid3) :=
      isBounded_flatBox (2 * r₀)
    change ∫ x in (flatBoxOpen (2 * r₀) : Set Euclid3), (g_div : Euclid3 → ℝ) x = 0
    rw [← integral_congr_ae hrest_ae, hrest,
      integral_congr_ae (Lp.coeFn_fun_finsetSum Finset.univ _),
      integral_finsetSum _ fun j _ ↦
        integrable_of_memLp_two_isBounded hQbdd (Lp.memLp _)]
    exact Finset.sum_eq_zero fun j _ ↦
      integral_flatDerivL_w1p0_eq_zero hψ (isBounded_flatBox (2 * r₀)) j ⟨_, hDtuQ j⟩
  · have hcomm : ‖g_div - W1p.value (W1p.differenceQuotient le_rfl (tangentialUnit k) t
        (mapsTo_tangential k t) hH)‖ ≤ M * ∑ j : Fin 3, ‖W1p.gradient (uH j)‖ := by
      have hc := norm_sum_flatDerivL_differenceQuotient_sub_le hψ k t uH
      rwa [hdivH, lpDiffQuot_value_eq k t hH] at hc
    have h1 := norm_le_norm_sub_add g_div
      (W1p.value (W1p.differenceQuotient le_rfl (tangentialUnit k) t
        (mapsTo_tangential k t) hH))
    have h2 : ‖W1p.value (W1p.differenceQuotient le_rfl (tangentialUnit k) t
          (mapsTo_tangential k t) hH)‖ ≤ ‖hH‖ :=
      (norm_value_differenceQuotient_upperHalfSpace3_le k t hH).trans (W1p.norm_gradient_le hH)
    have h3 : ∑ j : Fin 3, ‖W1p.gradient (uH j)‖ ≤ ∑ j : Fin 3, ‖uH j‖ :=
      Finset.sum_le_sum fun j _ ↦ W1p.norm_gradient_le _
    have h4 : M * ∑ j : Fin 3, ‖W1p.gradient (uH j)‖ ≤ M * ∑ j : Fin 3, ‖uH j‖ :=
      mul_le_mul_of_nonneg_left h3 hψ.pos.le
    calc ‖g_div‖
        ≤ ‖g_div - W1p.value (W1p.differenceQuotient le_rfl (tangentialUnit k) t
            (mapsTo_tangential k t) hH)‖ +
          ‖W1p.value (W1p.differenceQuotient le_rfl (tangentialUnit k) t
            (mapsTo_tangential k t) hH)‖ := h1
      _ ≤ M * ∑ j : Fin 3, ‖W1p.gradient (uH j)‖ + ‖hH‖ := add_le_add hcomm h2
      _ ≤ M * ∑ j : Fin 3, ‖uH j‖ + ‖hH‖ := add_le_add h4 le_rfl
      _ = ‖hH‖ + M * ∑ j : Fin 3, ‖uH j‖ := add_comm _ _

private lemma velocity_dq_energy_quadratic {M C_w E_H : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    {fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    {uH : Fin 3 → W1p volume upperHalfSpace3 2}
    (huH0 : ∀ j : Fin 3, uH j ∈ w1p0Submodule volume upperHalfSpace3 2)
    {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hmomH : ∀ (j : Fin 3) {v : W1p volume upperHalfSpace3 2},
      v ∈ w1p0Submodule volume upperHalfSpace3 2 →
      energyFormH1 (flatPrincipal ψ) 0 0 (uH j) v -
        ⟪pH, flatDerivL hψ upperHalfSpace3 j v⟫_ℝ = ⟪fH j, W1p.value v⟫_ℝ)
    (hfE : ∀ j : Fin 3, ‖fH j‖ ≤ E_H)
    (huE : ∀ j : Fin 3, ‖W1p.gradient (uH j)‖ ≤ E_H)
    (hpE : ‖pH‖ ≤ E_H) (hE_nn : 0 ≤ E_H)
    (k : Fin 2) (t : ℝ) (wt : Fin 3 → W1p volume upperHalfSpace3 2)
    (hwt0 : ∀ j : Fin 3, wt j ∈ w1p0Submodule volume upperHalfSpace3 2)
    (hwt_div : ∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (wt j) =
      ∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j
        (W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) (uH j)))
    (hwt_g : ∀ j : Fin 3, ‖W1p.gradient (wt j)‖ ≤ C_w * (1 + M) * E_H) :
    (1 / (3 * (1 + M) ^ 2)) *
        (∑ j : Fin 3, ‖W1p.gradient
          (W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t)
            (uH j))‖) ^ 2 ≤
      ((flatPrincipalLipConst M hψ.pos.le : ℝ) + 1 + M + (1 + M) ^ 5 * C_w * (1 + M)) * E_H *
        (∑ j : Fin 3, ‖W1p.gradient
          (W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t)
            (uH j))‖) +
      (3 * ((flatPrincipalLipConst M hψ.pos.le : ℝ) + 1 + M) * C_w * (1 + M)) * E_H ^ 2 := by
  let Dtu : Fin 3 → W1p volume upperHalfSpace3 2 := fun j ↦
    W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) (uH j)
  let zt : Fin 3 → W1p volume upperHalfSpace3 2 := fun j ↦ Dtu j - wt j
  let vt : Fin 3 → W1p volume upperHalfSpace3 2 := fun j ↦
    W1p.differenceQuotient le_rfl (tangentialUnit k) (-t) (mapsTo_tangential k (-t)) (zt j)
  have hzt0 : ∀ j : Fin 3, zt j ∈ w1p0Submodule volume upperHalfSpace3 2 := fun j ↦
    Submodule.sub_mem _
      (W1p.differenceQuotient_mem_w1p0Submodule (mapsTo_tangential k t) (rev_tangential k t)
        (huH0 j))
      (hwt0 j)
  have hvt0 : ∀ j : Fin 3, vt j ∈ w1p0Submodule volume upperHalfSpace3 2 := fun j ↦
    W1p.differenceQuotient_mem_w1p0Submodule (mapsTo_tangential k (-t)) (rev_tangential k (-t))
      (hzt0 j)
  let K : ℝ := (flatPrincipalLipConst M hψ.pos.le : ℝ)
  let X : ℝ := ∑ j : Fin 3, ‖W1p.gradient (Dtu j)‖
  let W : ℝ := C_w * (1 + M) * E_H
  have hMpos : 0 < M := hψ.pos
  have hK_nn : 0 ≤ K := (flatPrincipalLipConst M hψ.pos.le).2
  have hzt_div : ∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (zt j) = 0 := by
    have hsub : ∀ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (zt j) =
        flatDerivL hψ upperHalfSpace3 j (Dtu j) - flatDerivL hψ upperHalfSpace3 j (wt j) :=
      fun j ↦ map_sub _ _ _
    simp_rw [hsub]
    rw [Finset.sum_sub_distrib, ← hwt_div, sub_self]
  have hvt_div : ‖∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (vt j)‖ ≤
      M * ∑ j : Fin 3, ‖W1p.gradient (zt j)‖ := by
    have hcomm := norm_sum_flatDerivL_differenceQuotient_sub_le hψ k (-t) zt
    rwa [hzt_div, lpDiffQuot_zero, sub_zero] at hcomm
  have hzt_sum : ∑ j : Fin 3, ‖W1p.gradient (zt j)‖ ≤ X + 3 * W := by
    calc ∑ j : Fin 3, ‖W1p.gradient (zt j)‖
        ≤ ∑ j : Fin 3, (‖W1p.gradient (Dtu j)‖ + W) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [show W1p.gradient (zt j) = W1p.gradient (Dtu j) - W1p.gradient (wt j) from
              W1p.gradient_sub _ _]
            exact (norm_sub_le _ _).trans (add_le_add le_rfl (hwt_g j))
      _ = X + 3 * W := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          dsimp only [X]
          norm_num
  have hcoeff := hψ.memLp_energyIntegrand_flatPrincipal (by norm_num) upperHalfSpace3
  have hE_split : ∀ j : Fin 3,
      energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (Dtu j) =
        (energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (zt j) +
          energyFormH1 (flatPrincipal ψ) 0 0 (uH j) (vt j)) +
        (-⟪fH j, W1p.value (vt j)⟫_ℝ) +
        (-⟪pH, flatDerivL hψ upperHalfSpace3 j (vt j)⟫_ℝ) +
        energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (wt j) := fun j ↦ by
    have hmom := hmomH j (hvt0 j)
    have hadd : zt j + wt j = Dtu j := sub_add_cancel _ _
    have hlin : energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (Dtu j) =
        energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (zt j) +
        energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (wt j) :=
      (congrArg (energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j)) hadd.symm).trans
        (energyFormH1_add_right hcoeff (Dtu j) (zt j) (wt j))
    rw [hlin, ← hmom]
    ring
  have hT1 : ∑ j : Fin 3,
      (energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (zt j) +
        energyFormH1 (flatPrincipal ψ) 0 0 (uH j) (vt j)) ≤ K * E_H * (X + 3 * W) := by
    calc ∑ j : Fin 3, _
        ≤ ∑ j : Fin 3, K * ‖W1p.gradient (uH j)‖ * ‖W1p.gradient (zt j)‖ :=
          Finset.sum_le_sum fun j _ ↦
            (le_abs_self _).trans (abs_energyFormH1_flatPrincipal_dq_add_le hψ k t (uH j) (zt j))
      _ ≤ ∑ j : Fin 3, K * E_H * ‖W1p.gradient (zt j)‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (huE j) hK_nn) (norm_nonneg _)
      _ = K * E_H * ∑ j : Fin 3, ‖W1p.gradient (zt j)‖ := by rw [← Finset.mul_sum]
      _ ≤ K * E_H * (X + 3 * W) := mul_le_mul_of_nonneg_left hzt_sum (mul_nonneg hK_nn hE_nn)
  have hT2 : ∑ j : Fin 3, (-⟪fH j, W1p.value (vt j)⟫_ℝ) ≤ E_H * (X + 3 * W) := by
    calc ∑ j : Fin 3, (-⟪fH j, W1p.value (vt j)⟫_ℝ)
        ≤ ∑ j : Fin 3, |⟪fH j, W1p.value (vt j)⟫_ℝ| :=
          Finset.sum_le_sum fun j _ ↦ neg_le_abs _
      _ ≤ ∑ j : Fin 3, E_H * ‖W1p.gradient (zt j)‖ :=
          Finset.sum_le_sum fun j _ ↦ (abs_real_inner_le_norm _ _).trans <|
            mul_le_mul (hfE j) (norm_value_differenceQuotient_of_mem_w1p0 k (-t) (hzt0 j))
              (norm_nonneg _) hE_nn
      _ = E_H * ∑ j : Fin 3, ‖W1p.gradient (zt j)‖ := by rw [← Finset.mul_sum]
      _ ≤ E_H * (X + 3 * W) := mul_le_mul_of_nonneg_left hzt_sum hE_nn
  have hT3 : ∑ j : Fin 3, (-⟪pH, flatDerivL hψ upperHalfSpace3 j (vt j)⟫_ℝ) ≤
      M * E_H * (X + 3 * W) := by
    rw [Finset.sum_neg_distrib, ← inner_sum]
    calc -⟪pH, ∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (vt j)⟫_ℝ
        ≤ |⟪pH, ∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (vt j)⟫_ℝ| := neg_le_abs _
      _ ≤ ‖pH‖ * ‖∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (vt j)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ E_H * (M * (X + 3 * W)) :=
          mul_le_mul hpE (hvt_div.trans (mul_le_mul_of_nonneg_left hzt_sum hMpos.le))
            (norm_nonneg _) hE_nn
      _ = M * E_H * (X + 3 * W) := by ring
  have hT4 : ∑ j : Fin 3, energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (wt j) ≤
      (1 + M) ^ 5 * W * X := by
    have h1M5 : 0 ≤ (1 + M) ^ 5 := pow_nonneg (by linarith only [hMpos]) 5
    calc ∑ j : Fin 3, _
        ≤ ∑ j : Fin 3, ((1 + M) ^ 5 * W) * ‖W1p.gradient (Dtu j)‖ :=
          Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans <|
            ((abs_energyFormH1_flatPrincipal_le hψ _ _).trans
              (mul_le_mul_of_nonneg_left (hwt_g j) (mul_nonneg h1M5 (norm_nonneg _)))).trans_eq
              (by ring)
      _ = (1 + M) ^ 5 * W * X := by rw [← Finset.mul_sum]
  have hlow : (1 / (3 * (1 + M) ^ 2)) * X ^ 2 ≤
      ∑ j : Fin 3, energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (Dtu j) :=
    coercivity_sum_flatPrincipal hψ Dtu
  have hsum_eq : ∑ j : Fin 3, energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (Dtu j) =
      ∑ j : Fin 3, (energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (zt j) +
        energyFormH1 (flatPrincipal ψ) 0 0 (uH j) (vt j)) +
      ∑ j : Fin 3, (-⟪fH j, W1p.value (vt j)⟫_ℝ) +
      ∑ j : Fin 3, (-⟪pH, flatDerivL hψ upperHalfSpace3 j (vt j)⟫_ℝ) +
      ∑ j : Fin 3, energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (wt j) := by
    simp_rw [hE_split, Finset.sum_add_distrib]
  have hcomb : (K * E_H * (X + 3 * W)) + (E_H * (X + 3 * W)) + (M * E_H * (X + 3 * W)) +
      ((1 + M) ^ 5 * W * X) =
      (K + 1 + M + (1 + M) ^ 5 * C_w * (1 + M)) * E_H * X +
        (3 * (K + 1 + M) * C_w * (1 + M)) * E_H ^ 2 := by
    rw [show W = C_w * (1 + M) * E_H from rfl]
    ring
  calc (1 / (3 * (1 + M) ^ 2)) * X ^ 2
      ≤ ∑ j : Fin 3, energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (Dtu j) := hlow
    _ = _ := hsum_eq
    _ ≤ (K * E_H * (X + 3 * W)) + (E_H * (X + 3 * W)) + (M * E_H * (X + 3 * W)) +
          ((1 + M) ^ 5 * W * X) :=
        add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4
    _ = (K + 1 + M + (1 + M) ^ 5 * C_w * (1 + M)) * E_H * X +
          (3 * (K + 1 + M) * C_w * (1 + M)) * E_H ^ 2 := hcomb

private lemma norm_gradient_differenceQuotient_velocity_bound_aux
    {M r₀ C_w : ℝ} (hr₀ : 0 < r₀) (hC_w : 0 ≤ C_w)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    {fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    {hH : W1p volume upperHalfSpace3 2}
    {uH : Fin 3 → W1p volume upperHalfSpace3 2}
    (huH0 : ∀ j : Fin 3, uH j ∈ w1p0Submodule volume upperHalfSpace3 2)
    {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hsH : IsWeakFlattenedStokesOn hψ upperHalfSpace3 fH hH uH pH)
    (huH_supp : ∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ ball (0 : Euclid3) (3 * r₀ / 4) →
        W1p.value (uH j) x = 0 ∧ W1p.gradient (uH j) x = 0)
    (hBog : ∀ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
      (∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
        x ∉ flatBox (2 * r₀) → (g : Euclid3 → ℝ) x = 0) →
      (∫ x in flatBox (2 * r₀), (g : Euclid3 → ℝ) x = 0) →
      ∃ v : Fin 3 → W1p0 volume upperHalfSpace3 2,
        (∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (v j : W1p volume upperHalfSpace3 2) = g) ∧
        (∀ j : Fin 3, ‖(v j : W1p volume upperHalfSpace3 2)‖ ≤ C_w * ‖g‖))
    (k : Fin 2) {t : ℝ} (ht : |t| < r₀ / 4) :
    let K : ℝ := (flatPrincipalLipConst M hψ.pos.le : ℝ)
    let a : ℝ := 1 / (3 * (1 + M) ^ 2)
    let b : ℝ := K + 1 + M + (1 + M) ^ 5 * C_w * (1 + M)
    let c : ℝ := 3 * (K + 1 + M) * C_w * (1 + M)
    let E_H : ℝ := ∑ j : Fin 3, ‖fH j‖ + ‖hH‖ + ∑ j : Fin 3, ‖uH j‖ + ‖pH‖
    ∑ j : Fin 3, ‖W1p.gradient (W1p.differenceQuotient le_rfl (tangentialUnit k) t
        (mapsTo_tangential k t) (uH j))‖ ≤
      (b / a + c / a + 1) * E_H := by
  intro K a b c E_H
  have hMpos : 0 < M := hψ.pos
  have hK_nn : 0 ≤ K := (flatPrincipalLipConst M hψ.pos.le).2
  have hdivH := ((isWeakFlattenedStokesOn_iff hψ).1 hsH).1
  have hmomH0 := ((isWeakFlattenedStokesOn_iff hψ).1 hsH).2
  have hmomH : ∀ (j : Fin 3) {v : W1p volume upperHalfSpace3 2},
      v ∈ w1p0Submodule volume upperHalfSpace3 2 →
      energyFormH1 (flatPrincipal ψ) 0 0 (uH j) v -
        ⟪pH, flatDerivL hψ upperHalfSpace3 j v⟫_ℝ = ⟪fH j, W1p.value v⟫_ℝ :=
    fun j {v} hv ↦ hmomH0 j ⟨v, hv⟩
  have hdiv_props := diffQuot_div_properties hr₀ hψ huH0 hdivH huH_supp k ht
  have hg_supp := hdiv_props.1
  have hg_int := hdiv_props.2.1
  have hg_norm0 := hdiv_props.2.2
  have hf_nn : 0 ≤ ∑ j : Fin 3, ‖fH j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hu_nn : 0 ≤ ∑ j : Fin 3, ‖uH j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hh_nn : 0 ≤ ‖hH‖ := norm_nonneg hH
  have hp_nn : 0 ≤ ‖pH‖ := norm_nonneg pH
  have hE_nn : 0 ≤ E_H :=
    add_nonneg (add_nonneg (add_nonneg hf_nn hh_nn) hu_nn) hp_nn
  have hfE : ∀ j : Fin 3, ‖fH j‖ ≤ E_H := fun j ↦ by
    have hs := Finset.single_le_sum (fun l _ ↦ norm_nonneg (fH l)) (Finset.mem_univ j)
    dsimp only [E_H]
    exact hs.trans ((le_add_of_nonneg_right hh_nn).trans
      ((le_add_of_nonneg_right hu_nn).trans (le_add_of_nonneg_right hp_nn)))
  have huE : ∀ j : Fin 3, ‖W1p.gradient (uH j)‖ ≤ E_H := fun j ↦ by
    have h1 := (W1p.norm_gradient_le (uH j)).trans
      (Finset.single_le_sum (fun l _ ↦ norm_nonneg (uH l)) (Finset.mem_univ j))
    dsimp only [E_H]
    exact h1.trans
      ((le_add_of_nonneg_left (add_nonneg hf_nn hh_nn)).trans (le_add_of_nonneg_right hp_nn))
  have hpE : ‖pH‖ ≤ E_H :=
    le_add_of_nonneg_left (add_nonneg (add_nonneg hf_nn hh_nn) hu_nn)
  let gDiv := ∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j
      (W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) (uH j))
  have hg_norm : ‖gDiv‖ ≤ (1 + M) * E_H := by
    have hhE : ‖hH‖ ≤ E_H := by
      dsimp only [E_H]
      exact (le_add_of_nonneg_left hf_nn).trans
        ((le_add_of_nonneg_right hu_nn).trans (le_add_of_nonneg_right hp_nn))
    have huSumE : ∑ j : Fin 3, ‖uH j‖ ≤ E_H := by
      dsimp only [E_H]
      exact (le_add_of_nonneg_left (add_nonneg hf_nn hh_nn)).trans (le_add_of_nonneg_right hp_nn)
    calc ‖gDiv‖ ≤ ‖hH‖ + M * ∑ j : Fin 3, ‖uH j‖ := hg_norm0
      _ ≤ E_H + M * E_H := add_le_add hhE (mul_le_mul_of_nonneg_left huSumE hMpos.le)
      _ = (1 + M) * E_H := by ring
  obtain ⟨wt, hwt_div, hwt_norm⟩ := hBog gDiv hg_supp hg_int
  have hwt_g : ∀ j : Fin 3, ‖W1p.gradient (wt j : W1p volume upperHalfSpace3 2)‖ ≤
      C_w * (1 + M) * E_H := fun j ↦
    (W1p.norm_gradient_le _).trans ((hwt_norm j).trans
      ((mul_le_mul_of_nonneg_left hg_norm hC_w).trans_eq (by ring)))
  have hquad := velocity_dq_energy_quadratic hψ huH0 hmomH hfE huE hpE hE_nn
    k t (fun j ↦ (wt j : W1p volume upperHalfSpace3 2)) (fun j ↦ (wt j).2) hwt_div hwt_g
  have ha_pos : 0 < a :=
    div_pos one_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith only [hMpos])))
  have h1M5 : 0 ≤ (1 + M) ^ 5 := pow_nonneg (by linarith only [hMpos]) 5
  have hb_nn : 0 ≤ b :=
    add_nonneg (by linarith only [hK_nn, hMpos])
      (mul_nonneg (mul_nonneg h1M5 hC_w) (by linarith only [hMpos]))
  have hc_nn : 0 ≤ c :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hK_nn, hMpos])) hC_w)
      (by linarith only [hMpos])
  exact le_mul_of_sq_le_linear_add_sq ha_pos hb_nn hc_nn hE_nn hquad

/-- Uniform tangential velocity difference-quotient bound on `upperHalfSpace3`. -/
theorem norm_gradient_differenceQuotient_velocity_bound
    {M r₀ C_w : ℝ} (hr₀ : 0 < r₀) (hC_w : 0 ≤ C_w)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    {fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    {hH : W1p volume upperHalfSpace3 2}
    {uH : Fin 3 → W1p0 volume upperHalfSpace3 2}
    {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hsH : IsWeakFlattenedStokesOn hψ upperHalfSpace3 fH hH
      (fun j ↦ (uH j : W1p volume upperHalfSpace3 2)) pH)
    (huH_supp : ∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ ball (0 : Euclid3) (3 * r₀ / 4) →
        W1p.value (uH j : W1p volume upperHalfSpace3 2) x = 0 ∧
        W1p.gradient (uH j : W1p volume upperHalfSpace3 2) x = 0)
    (hBog : ∀ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
      (∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
        x ∉ flatBox (2 * r₀) → (g : Euclid3 → ℝ) x = 0) →
      (∫ x in flatBox (2 * r₀), (g : Euclid3 → ℝ) x = 0) →
      ∃ v : Fin 3 → W1p0 volume upperHalfSpace3 2,
        (∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (v j : W1p volume upperHalfSpace3 2) = g) ∧
        (∀ j : Fin 3, ‖(v j : W1p volume upperHalfSpace3 2)‖ ≤ C_w * ‖g‖))
    (k : Fin 2) {t : ℝ} (ht : |t| < r₀ / 4) :
    let K : ℝ := (flatPrincipalLipConst M hψ.pos.le : ℝ)
    let a : ℝ := 1 / (3 * (1 + M) ^ 2)
    let b : ℝ := K + 1 + M + (1 + M) ^ 5 * C_w * (1 + M)
    let c : ℝ := 3 * (K + 1 + M) * C_w * (1 + M)
    let E_H : ℝ := ∑ j : Fin 3, ‖fH j‖ + ‖hH‖ +
      ∑ j : Fin 3, ‖(uH j : W1p volume upperHalfSpace3 2)‖ + ‖pH‖
    ∑ j : Fin 3, ‖W1p.gradient (W1p.differenceQuotient le_rfl (tangentialUnit k) t
        (mapsTo_tangential k t) (uH j : W1p volume upperHalfSpace3 2))‖ ≤
      (b / a + c / a + 1) * E_H :=
  norm_gradient_differenceQuotient_velocity_bound_aux hr₀ hC_w hψ (fun j ↦ (uH j).2) hsH
    huH_supp hBog k ht

/-- Convert a uniform bound on tangential gradient difference quotients for `|t| < δ` into
`L²` weak tangential derivatives of every first derivative `∂_m u`. -/
theorem exists_tangential_second_derivs_of_dq_bound {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (u : W1p volume upperHalfSpace3 2) (k : Fin 2)
    (hdq : ∀ {t : ℝ}, |t| < δ →
      ‖W1p.gradient (W1p.differenceQuotient le_rfl (tangentialUnit k) t
        (mapsTo_tangential k t) u)‖ ≤ C) (m : Fin 3) :
    ∃ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
      ‖g‖ ≤ C ∧
      HasWeakLineDerivOn volume upperHalfSpace3
        (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin 3) ℝ m⟫_ℝ) g
        (tangentialUnit k) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hloc : LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient u x, b m⟫_ℝ)
      (upperHalfSpace3 : Set Euclid3) volume := by
    simpa using ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b m)).locallyIntegrableOn_deriv
  refine exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le hloc
    (tangentialUnit k) hC fun K hK _ ↦ Filter.Eventually.frequently ?_
  have hball : Metric.ball (0 : ℝ) δ ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)
  filter_upwards [hball] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  let g := W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) u
  have hae : (fun x ↦ t⁻¹ * (⟪W1p.gradient u (x + t • tangentialUnit k), b m⟫_ℝ -
        ⟪W1p.gradient u x, b m⟫_ℝ)) =ᵐ[volume.restrict (upperHalfSpace3 : Set Euclid3)]
      fun x ↦ ⟪W1p.gradient g x, b m⟫_ℝ := by
    filter_upwards [W1p.gradient_differenceQuotient_ae le_rfl (tangentialUnit k) t
      (mapsTo_tangential k t) u] with x hx
    rw [hx, inner_smul_left, inner_sub_left]
    simp [mul_sub]
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono hK le_rfl)).trans ?_
  rw [eLpNorm_congr_ae hae]
  calc eLpNorm (fun x ↦ ⟪W1p.gradient g x, b m⟫_ℝ) 2
          (volume.restrict (upperHalfSpace3 : Set Euclid3))
      ≤ eLpNorm (W1p.gradient g : Euclid3 → Euclid3) 2
          (volume.restrict (upperHalfSpace3 : Set Euclid3)) := by
        refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable (W1p.gradient g)).inner_const)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        simpa [b.orthonormal.1 m] using abs_real_inner_le_norm (W1p.gradient g x) (b m)
    _ = ENNReal.ofReal ‖W1p.gradient g‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hdq ht)

end HalfSpaceTangentialVelocity

/-! ## Section 3: Tangential Pressure Difference Quotients on `upperHalfSpace3` -/

section HalfSpaceTangentialPressure

private lemma lpDiffQuot_pressure_support_integral {r₀ : ℝ} (hr₀ : 0 < r₀)
    {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hpH_supp : ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ ball (0 : Euclid3) (3 * r₀ / 4) → (pH : Euclid3 → ℝ) x = 0)
    (k : Fin 2) {t : ℝ} (ht : |t| < r₀ / 4) :
    (∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ flatBox (2 * r₀) → (lpDiffQuot k t pH : Euclid3 → ℝ) x = 0) ∧
    (∫ x in flatBox (2 * r₀), (lpDiffQuot k t pH : Euclid3 → ℝ) x = 0) := by
  let dp := lpDiffQuot k t pH
  have hdp_supp : ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ flatBox (2 * r₀) → (dp : Euclid3 → ℝ) x = 0 := by
    have hshift := (measurePreserving_tangential k t).quasiMeasurePreserving.ae_eq_comp
      (show (fun x ↦ x ∉ ball (0 : Euclid3) (3 * r₀ / 4) → (pH : Euclid3 → ℝ) x = 0)
          =ᵐ[volume.restrict (upperHalfSpace3 : Set Euclid3)] fun _ ↦ True from
        hpH_supp.mono fun x hx ↦ eq_true hx)
    filter_upwards [lpDiffQuot_apply_ae k t pH, hpH_supp, hshift,
      ae_restrict_mem upperHalfSpace3.isOpen.measurableSet] with x h1 h0 hs hxH hnot
    have hncb : x ∉ closedBall (0 : Euclid3) r₀ := fun hcb ↦
      hnot (closedBall_inter_upperHalfSpace3_subset_flatBox_two hr₀ ⟨hcb, hxH⟩)
    rw [mem_closedBall_zero_iff, not_le] at hncb
    have hx1 : x ∉ ball (0 : Euclid3) (3 * r₀ / 4) := by
      rw [mem_ball_zero_iff, not_lt]; linarith
    have hx2 : x + t • tangentialUnit k ∉ ball (0 : Euclid3) (3 * r₀ / 4) := by
      rw [mem_ball_zero_iff, not_lt]
      have htri : ‖x‖ ≤ ‖x + t • tangentialUnit k‖ + ‖t • tangentialUnit k‖ := by
        have := norm_sub_le (x + t • tangentialUnit k) (t • tangentialUnit k)
        simpa [add_sub_cancel_right] using this
      rw [norm_smul, Real.norm_eq_abs, norm_tangentialUnit, mul_one] at htri
      linarith
    have hs' : x + t • tangentialUnit k ∉ ball (0 : Euclid3) (3 * r₀ / 4) →
        (pH : Euclid3 → ℝ) (x + t • tangentialUnit k) = 0 := of_eq_true hs
    rw [h1, h0 hx1, hs' hx2, sub_self, mul_zero]
  refine ⟨hdp_supp, ?_⟩
  have hpH_int : Integrable (pH : Euclid3 → ℝ)
      (volume.restrict (upperHalfSpace3 : Set Euclid3)) := by
    let S : Set Euclid3 := (upperHalfSpace3 : Set Euclid3) ∩ ball (0 : Euclid3) (3 * r₀ / 4)
    have hSmeas : MeasurableSet S :=
      upperHalfSpace3.isOpen.measurableSet.inter isOpen_ball.measurableSet
    have hmemS : MemLp (pH : Euclid3 → ℝ) 2 (volume.restrict S) :=
      (Lp.memLp pH).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    have hmem_on : IntegrableOn (pH : Euclid3 → ℝ) S volume :=
      integrable_of_memLp_two_isBounded (isBounded_ball.subset inter_subset_right) hmemS
    have heq_ind : (pH : Euclid3 → ℝ) =ᵐ[volume.restrict (upperHalfSpace3 : Set Euclid3)]
        S.indicator (pH : Euclid3 → ℝ) := by
      filter_upwards [hpH_supp,
        ae_restrict_mem upperHalfSpace3.isOpen.measurableSet] with x hx hxH
      by_cases hxb : x ∈ ball (0 : Euclid3) (3 * r₀ / 4)
      · rw [indicator_of_mem (show x ∈ S from ⟨hxH, hxb⟩)]
      · rw [indicator_of_notMem (fun h : x ∈ S ↦ hxb h.2), hx hxb]
    rw [integrable_congr heq_ind]
    exact ((integrable_indicator_iff hSmeas).2 hmem_on).integrableOn
  have hQ_eq_H : ∫ x in flatBox (2 * r₀), (dp : Euclid3 → ℝ) x =
      ∫ x in (upperHalfSpace3 : Set Euclid3), (dp : Euclid3 → ℝ) x := by
    have heq_ind : (dp : Euclid3 → ℝ) =ᵐ[volume.restrict (upperHalfSpace3 : Set Euclid3)]
        (flatBox (2 * r₀)).indicator (dp : Euclid3 → ℝ) := by
      filter_upwards [hdp_supp] with x hx
      by_cases hxq : x ∈ flatBox (2 * r₀)
      · rw [indicator_of_mem hxq]
      · rw [indicator_of_notMem hxq, hx hxq]
    rw [integral_congr_ae heq_ind,
      integral_indicator (isOpen_flatBox (2 * r₀)).measurableSet,
      Measure.restrict_restrict (isOpen_flatBox (2 * r₀)).measurableSet,
      inter_eq_left.2 (flatBox_subset_upperHalfSpace3 (2 * r₀))]
  rw [hQ_eq_H, integral_congr_ae (lpDiffQuot_apply_ae k t pH), integral_const_mul]
  have hshift_int : Integrable (fun x ↦ (pH : Euclid3 → ℝ) (x + t • tangentialUnit k))
      (volume.restrict (upperHalfSpace3 : Set Euclid3)) :=
    (measurePreserving_tangential k t).integrable_comp_emb
      (MeasurableEquiv.addRight (t • tangentialUnit k)).measurableEmbedding |>.2 hpH_int
  rw [integral_sub hshift_int hpH_int,
    (measurePreserving_tangential k t).integral_comp
      (MeasurableEquiv.addRight (t • tangentialUnit k)).measurableEmbedding
      (pH : Euclid3 → ℝ), sub_self, mul_zero]

private lemma lpDiffQuot_pressure_sq_le {M C_w C_v E_H : ℝ} (hC_w : 0 ≤ C_w)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    {fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    {uH : Fin 3 → W1p volume upperHalfSpace3 2}
    {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hmomH : ∀ (j : Fin 3) {v : W1p volume upperHalfSpace3 2},
      v ∈ w1p0Submodule volume upperHalfSpace3 2 →
      energyFormH1 (flatPrincipal ψ) 0 0 (uH j) v -
        ⟪pH, flatDerivL hψ upperHalfSpace3 j v⟫_ℝ = ⟪fH j, W1p.value v⟫_ℝ)
    (k : Fin 2) (t : ℝ)
    (hfE : ∑ j : Fin 3, ‖fH j‖ ≤ E_H)
    (huE : ∑ j : Fin 3, ‖W1p.gradient (uH j)‖ ≤ E_H)
    (hpE : ‖pH‖ ≤ E_H)
    (hvel : ∑ j : Fin 3, ‖W1p.gradient
        (W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) (uH j))‖ ≤
      C_v * E_H)
    (v : Fin 3 → W1p volume upperHalfSpace3 2)
    (hv0 : ∀ j : Fin 3, v j ∈ w1p0Submodule volume upperHalfSpace3 2)
    (hv_div : ∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (v j) = lpDiffQuot k t pH)
    (hv_g : ∀ j : Fin 3, ‖W1p.gradient (v j)‖ ≤ C_w * ‖lpDiffQuot k t pH‖) :
    ‖lpDiffQuot k t pH‖ ^ 2 ≤
      C_w * (1 + (1 + M) ^ 5 * C_v + (flatPrincipalLipConst M hψ.pos.le : ℝ) + 3 * M) *
        E_H * ‖lpDiffQuot k t pH‖ := by
  set K : ℝ := (flatPrincipalLipConst M hψ.pos.le : ℝ)
  set dp : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)) := lpDiffQuot k t pH
  have hMpos : 0 < M := hψ.pos
  have hK_nn : 0 ≤ K := (flatPrincipalLipConst M hψ.pos.le).2
  have h1M5 : 0 ≤ (1 + M) ^ 5 := pow_nonneg (by linarith only [hMpos]) 5
  let w : Fin 3 → W1p volume upperHalfSpace3 2 := fun j ↦
    W1p.differenceQuotient le_rfl (tangentialUnit k) (-t) (mapsTo_tangential k (-t)) (v j)
  let Dtu : Fin 3 → W1p volume upperHalfSpace3 2 := fun j ↦
    W1p.differenceQuotient le_rfl (tangentialUnit k) t (mapsTo_tangential k t) (uH j)
  have hw0 : ∀ j : Fin 3, w j ∈ w1p0Submodule volume upperHalfSpace3 2 := fun j ↦
    W1p.differenceQuotient_mem_w1p0Submodule (mapsTo_tangential k (-t)) (rev_tangential k (-t))
      (hv0 j)
  have hsq : ‖dp‖ ^ 2 = ∑ j : Fin 3,
      (⟪fH j, W1p.value (w j)⟫_ℝ +
        energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (v j) -
        (energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (v j) +
          energyFormH1 (flatPrincipal ψ) 0 0 (uH j) (w j)) +
        ⟪pH, flatDerivL hψ upperHalfSpace3 j (w j) -
          lpDiffQuot k (-t) (flatDerivL hψ upperHalfSpace3 j (v j))⟫_ℝ) := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => enter [2, j]; rw [inner_sub_right]
    rw [show ⟪dp, dp⟫_ℝ = ⟪dp, ∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (v j)⟫_ℝ from
        congrArg (⟪dp, ·⟫_ℝ) hv_div.symm,
      inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hibp : ⟪dp, flatDerivL hψ upperHalfSpace3 j (v j)⟫_ℝ =
        -⟪pH, lpDiffQuot k (-t) (flatDerivL hψ upperHalfSpace3 j (v j))⟫_ℝ :=
      inner_lpDiffQuot_eq_neg k t pH (flatDerivL hψ upperHalfSpace3 j (v j))
    have hmom := hmomH j (hw0 j)
    linarith only [hibp, hmom]
  have hstep : ∀ j : Fin 3,
      ⟪fH j, W1p.value (w j)⟫_ℝ +
        energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (v j) -
        (energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (v j) +
          energyFormH1 (flatPrincipal ψ) 0 0 (uH j) (w j)) +
        ⟪pH, flatDerivL hψ upperHalfSpace3 j (w j) -
          lpDiffQuot k (-t) (flatDerivL hψ upperHalfSpace3 j (v j))⟫_ℝ ≤
      (‖fH j‖ + (1 + M) ^ 5 * ‖W1p.gradient (Dtu j)‖ +
        K * ‖W1p.gradient (uH j)‖ + M * ‖pH‖) * (C_w * ‖dp‖) := fun j ↦ by
    have h1 : ⟪fH j, W1p.value (w j)⟫_ℝ ≤ ‖fH j‖ * (C_w * ‖dp‖) :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans <|
        mul_le_mul_of_nonneg_left
          ((norm_value_differenceQuotient_of_mem_w1p0 k (-t) (hv0 j)).trans (hv_g j))
          (norm_nonneg _))
    have h2 : energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (v j) ≤
        (1 + M) ^ 5 * ‖W1p.gradient (Dtu j)‖ * (C_w * ‖dp‖) :=
      (le_abs_self _).trans ((abs_energyFormH1_flatPrincipal_le hψ _ _).trans
        (mul_le_mul_of_nonneg_left (hv_g j) (mul_nonneg h1M5 (norm_nonneg _))))
    have h3 : -(energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (v j) +
          energyFormH1 (flatPrincipal ψ) 0 0 (uH j) (w j)) ≤
        K * ‖W1p.gradient (uH j)‖ * (C_w * ‖dp‖) :=
      (neg_le_abs _).trans ((abs_energyFormH1_flatPrincipal_dq_add_le hψ k t (uH j) (v j)).trans
        (mul_le_mul_of_nonneg_left (hv_g j) (mul_nonneg hK_nn (norm_nonneg _))))
    have h4 : ⟪pH, flatDerivL hψ upperHalfSpace3 j (w j) -
          lpDiffQuot k (-t) (flatDerivL hψ upperHalfSpace3 j (v j))⟫_ℝ ≤
        M * ‖pH‖ * (C_w * ‖dp‖) := by
      refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      have hcm := norm_flatDerivL_differenceQuotient_sub_le hψ j k (-t) (v j)
      calc ‖pH‖ * ‖flatDerivL hψ upperHalfSpace3 j (w j) -
            lpDiffQuot k (-t) (flatDerivL hψ upperHalfSpace3 j (v j))‖
          ≤ ‖pH‖ * (M * ‖W1p.gradient (v j)‖) :=
            mul_le_mul_of_nonneg_left hcm (norm_nonneg _)
        _ ≤ ‖pH‖ * (M * (C_w * ‖dp‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv_g j) hMpos.le)
              (norm_nonneg _)
        _ = M * ‖pH‖ * (C_w * ‖dp‖) := by ring
    have hstep_sum :
        ⟪fH j, W1p.value (w j)⟫_ℝ + energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (v j) +
          (-(energyFormH1 (flatPrincipal ψ) 0 0 (Dtu j) (v j) +
            energyFormH1 (flatPrincipal ψ) 0 0 (uH j) (w j))) +
          ⟪pH, flatDerivL hψ upperHalfSpace3 j (w j) -
            lpDiffQuot k (-t) (flatDerivL hψ upperHalfSpace3 j (v j))⟫_ℝ ≤
        (‖fH j‖ + (1 + M) ^ 5 * ‖W1p.gradient (Dtu j)‖ + K * ‖W1p.gradient (uH j)‖ +
          M * ‖pH‖) * (C_w * ‖dp‖) := by
      calc _ ≤ ‖fH j‖ * (C_w * ‖dp‖) + (1 + M) ^ 5 * ‖W1p.gradient (Dtu j)‖ * (C_w * ‖dp‖) +
            K * ‖W1p.gradient (uH j)‖ * (C_w * ‖dp‖) + M * ‖pH‖ * (C_w * ‖dp‖) :=
          add_le_add (add_le_add (add_le_add h1 h2) h3) h4
        _ = _ := by ring
    simpa only [sub_eq_add_neg] using hstep_sum
  have hsum1 : ∑ j : Fin 3,
      (‖fH j‖ + (1 + M) ^ 5 * ‖W1p.gradient (Dtu j)‖ + K * ‖W1p.gradient (uH j)‖ + M * ‖pH‖) ≤
      (1 + (1 + M) ^ 5 * C_v + K + 3 * M) * E_H := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hvel' := mul_le_mul_of_nonneg_left hvel h1M5
    have hKu := mul_le_mul_of_nonneg_left huE hK_nn
    have hMp : M * (3 * ‖pH‖) ≤ M * (3 * E_H) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpE (by norm_num : (0 : ℝ) ≤ 3)) hMpos.le
    have hnat : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [hnat]
    calc ∑ x : Fin 3, ‖fH x‖ + (1 + M) ^ 5 * ∑ x : Fin 3, ‖W1p.gradient (Dtu x)‖ +
          K * ∑ x : Fin 3, ‖W1p.gradient (uH x)‖ + M * (3 * ‖pH‖)
        ≤ E_H + (1 + M) ^ 5 * (C_v * E_H) + K * E_H + M * (3 * E_H) :=
          add_le_add (add_le_add (add_le_add hfE hvel') hKu) hMp
      _ = (1 + (1 + M) ^ 5 * C_v + K + 3 * M) * E_H := by ring
  rw [hsq]
  calc ∑ j : Fin 3, _
      ≤ ∑ j : Fin 3, (‖fH j‖ + (1 + M) ^ 5 * ‖W1p.gradient (Dtu j)‖ +
          K * ‖W1p.gradient (uH j)‖ + M * ‖pH‖) * (C_w * ‖dp‖) :=
        Finset.sum_le_sum fun j _ ↦ hstep j
    _ = (∑ j : Fin 3, (‖fH j‖ + (1 + M) ^ 5 * ‖W1p.gradient (Dtu j)‖ +
          K * ‖W1p.gradient (uH j)‖ + M * ‖pH‖)) * (C_w * ‖dp‖) := by rw [← Finset.sum_mul]
    _ ≤ (1 + (1 + M) ^ 5 * C_v + K + 3 * M) * E_H * (C_w * ‖dp‖) :=
        mul_le_mul_of_nonneg_right hsum1 (mul_nonneg hC_w (norm_nonneg _))
    _ = C_w * (1 + (1 + M) ^ 5 * C_v + K + 3 * M) * E_H * ‖dp‖ := by ring

private lemma norm_lpDiffQuot_pressure_bound_aux
    {M r₀ C_w C_v : ℝ} (hr₀ : 0 < r₀) (hC_w : 0 ≤ C_w) (hC_v : 0 ≤ C_v)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    {fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    {hH : W1p volume upperHalfSpace3 2}
    {uH : Fin 3 → W1p volume upperHalfSpace3 2}
    {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hsH : IsWeakFlattenedStokesOn hψ upperHalfSpace3 fH hH uH pH)
    (hpH_supp : ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ ball (0 : Euclid3) (3 * r₀ / 4) → (pH : Euclid3 → ℝ) x = 0)
    (hBog : ∀ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
      (∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
        x ∉ flatBox (2 * r₀) → (g : Euclid3 → ℝ) x = 0) →
      (∫ x in flatBox (2 * r₀), (g : Euclid3 → ℝ) x = 0) →
      ∃ v : Fin 3 → W1p0 volume upperHalfSpace3 2,
        (∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (v j : W1p volume upperHalfSpace3 2) = g) ∧
        (∀ j : Fin 3, ‖(v j : W1p volume upperHalfSpace3 2)‖ ≤ C_w * ‖g‖))
    (k : Fin 2) {t : ℝ} (ht : |t| < r₀ / 4)
    (hvel : ∑ j : Fin 3, ‖W1p.gradient (W1p.differenceQuotient le_rfl (tangentialUnit k) t
        (mapsTo_tangential k t) (uH j))‖ ≤
      C_v * (∑ j : Fin 3, ‖fH j‖ + ‖hH‖ + ∑ j : Fin 3, ‖uH j‖ + ‖pH‖)) :
    let K : ℝ := (flatPrincipalLipConst M hψ.pos.le : ℝ)
    let E_H : ℝ := ∑ j : Fin 3, ‖fH j‖ + ‖hH‖ + ∑ j : Fin 3, ‖uH j‖ + ‖pH‖
    ‖lpDiffQuot k t pH‖ ≤ C_w * (1 + (1 + M) ^ 5 * C_v + K + 3 * M) * E_H := by
  intro K E_H
  have hMpos : 0 < M := hψ.pos
  have hK_nn : 0 ≤ K := (flatPrincipalLipConst M hψ.pos.le).2
  have hmomH0 := ((isWeakFlattenedStokesOn_iff hψ).1 hsH).2
  have hmomH : ∀ (j : Fin 3) {v : W1p volume upperHalfSpace3 2},
      v ∈ w1p0Submodule volume upperHalfSpace3 2 →
      energyFormH1 (flatPrincipal ψ) 0 0 (uH j) v -
        ⟪pH, flatDerivL hψ upperHalfSpace3 j v⟫_ℝ = ⟪fH j, W1p.value v⟫_ℝ :=
    fun j {v} hv ↦ hmomH0 j ⟨v, hv⟩
  have hdp := lpDiffQuot_pressure_support_integral hr₀ hpH_supp k ht
  obtain ⟨v, hv_div, hv_norm⟩ := hBog (lpDiffQuot k t pH) hdp.1 hdp.2
  have hf_nn : 0 ≤ ∑ j : Fin 3, ‖fH j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hu_nn : 0 ≤ ∑ j : Fin 3, ‖uH j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hh_nn : 0 ≤ ‖hH‖ := norm_nonneg hH
  have hp_nn : 0 ≤ ‖pH‖ := norm_nonneg pH
  have hfE : ∑ j : Fin 3, ‖fH j‖ ≤ E_H := by
    dsimp only [E_H]
    exact ((le_add_of_nonneg_right hh_nn).trans (le_add_of_nonneg_right hu_nn)).trans
      (le_add_of_nonneg_right hp_nn)
  have huE : ∑ j : Fin 3, ‖W1p.gradient (uH j)‖ ≤ E_H := by
    have hgu : ∑ j : Fin 3, ‖W1p.gradient (uH j)‖ ≤ ∑ j : Fin 3, ‖uH j‖ :=
      Finset.sum_le_sum fun j _ ↦ W1p.norm_gradient_le _
    dsimp only [E_H]
    exact hgu.trans
      ((le_add_of_nonneg_left (add_nonneg hf_nn hh_nn)).trans (le_add_of_nonneg_right hp_nn))
  have hpE : ‖pH‖ ≤ E_H :=
    le_add_of_nonneg_left (add_nonneg (add_nonneg hf_nn hh_nn) hu_nn)
  have hE_nn : 0 ≤ E_H :=
    add_nonneg (add_nonneg (add_nonneg hf_nn hh_nn) hu_nn) hp_nn
  have hv_g : ∀ j : Fin 3, ‖W1p.gradient (v j : W1p volume upperHalfSpace3 2)‖ ≤
      C_w * ‖lpDiffQuot k t pH‖ := fun j ↦ (W1p.norm_gradient_le _).trans (hv_norm j)
  have hbound := lpDiffQuot_pressure_sq_le hC_w hψ hmomH k t hfE huE hpE hvel
    (fun j ↦ (v j : W1p volume upperHalfSpace3 2)) (fun j ↦ (v j).2) hv_div hv_g
  rcases eq_or_lt_of_le (norm_nonneg (lpDiffQuot k t pH)) with hzero | hpos
  · rw [← hzero]
    have h1M5 : 0 ≤ (1 + M) ^ 5 := pow_nonneg (by linarith only [hMpos]) 5
    have hprod : 0 ≤ (1 + M) ^ 5 * C_v := mul_nonneg h1M5 hC_v
    exact mul_nonneg (mul_nonneg hC_w (by linarith only [hprod, hK_nn, hMpos])) hE_nn
  · rw [sq] at hbound
    exact le_of_mul_le_mul_right hbound hpos

/-- Uniform tangential pressure difference-quotient bound on `upperHalfSpace3`. -/
theorem norm_lpDiffQuot_pressure_bound
    {M r₀ C_w C_v : ℝ} (hr₀ : 0 < r₀) (hC_w : 0 ≤ C_w) (hC_v : 0 ≤ C_v)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    {fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    {hH : W1p volume upperHalfSpace3 2}
    {uH : Fin 3 → W1p0 volume upperHalfSpace3 2}
    {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hsH : IsWeakFlattenedStokesOn hψ upperHalfSpace3 fH hH
      (fun j ↦ (uH j : W1p volume upperHalfSpace3 2)) pH)
    (hpH_supp : ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ ball (0 : Euclid3) (3 * r₀ / 4) → (pH : Euclid3 → ℝ) x = 0)
    (hBog : ∀ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
      (∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
        x ∉ flatBox (2 * r₀) → (g : Euclid3 → ℝ) x = 0) →
      (∫ x in flatBox (2 * r₀), (g : Euclid3 → ℝ) x = 0) →
      ∃ v : Fin 3 → W1p0 volume upperHalfSpace3 2,
        (∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (v j : W1p volume upperHalfSpace3 2) = g) ∧
        (∀ j : Fin 3, ‖(v j : W1p volume upperHalfSpace3 2)‖ ≤ C_w * ‖g‖))
    (k : Fin 2) {t : ℝ} (ht : |t| < r₀ / 4)
    (hvel : ∑ j : Fin 3, ‖W1p.gradient (W1p.differenceQuotient le_rfl (tangentialUnit k) t
        (mapsTo_tangential k t) (uH j : W1p volume upperHalfSpace3 2))‖ ≤
      C_v * (∑ j : Fin 3, ‖fH j‖ + ‖hH‖ +
        ∑ j : Fin 3, ‖(uH j : W1p volume upperHalfSpace3 2)‖ + ‖pH‖)) :
    let K : ℝ := (flatPrincipalLipConst M hψ.pos.le : ℝ)
    let E_H : ℝ := ∑ j : Fin 3, ‖fH j‖ + ‖hH‖ +
      ∑ j : Fin 3, ‖(uH j : W1p volume upperHalfSpace3 2)‖ + ‖pH‖
    ‖lpDiffQuot k t pH‖ ≤ C_w * (1 + (1 + M) ^ 5 * C_v + K + 3 * M) * E_H :=
  norm_lpDiffQuot_pressure_bound_aux hr₀ hC_w hC_v hψ hsH hpH_supp hBog k ht hvel

/-- Convert a uniform bound on tangential pressure difference quotients for `|t| < δ` into
`L²` weak tangential derivatives of `pH`. -/
theorem exists_tangential_pressure_deriv_of_dq_bound {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))) (k : Fin 2)
    (hdq : ∀ {t : ℝ}, |t| < δ → ‖lpDiffQuot k t pH‖ ≤ C) :
    ∃ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
      ‖g‖ ≤ C ∧ HasWeakLineDerivOn volume upperHalfSpace3 pH g (tangentialUnit k) := by
  have hloc : LocallyIntegrableOn (pH : Euclid3 → ℝ) (upperHalfSpace3 : Set Euclid3) volume :=
    Lp.locallyIntegrableOn pH one_le_two
  refine exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le hloc
    (tangentialUnit k) hC fun K hK _ ↦ Filter.Eventually.frequently ?_
  have hball : Metric.ball (0 : ℝ) δ ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)
  filter_upwards [hball] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono hK le_rfl)).trans ?_
  rw [← eLpNorm_congr_ae (lpDiffQuot_apply_ae k t pH),
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal (hdq ht)

end HalfSpaceTangentialPressure

end TauCeti.PDE
