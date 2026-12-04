module

public import PaperLib.Analysis.QuantitativeRectifiability.TentParaproduct

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Discrete $T(1)$ Square-Function Theorem for Ahlfors–David Regular Measures

This module proves `MeasureTheory.squareFunction_T1_bound`: for any smooth compactly supported
odd wavelet kernel $\psi : \mathbb{R}^N \to \mathbb{R}$, any measurable set
$\Gamma \subseteq \mathbb{R}^N$, and any measure $\nu$ supported on $\Gamma$ satisfying global
$d$-Ahlfors–David regularity and the Carleson packing condition for the wavelet averages
$b_k(x) = \int \psi_{d,k}(x - y) \, d\nu(y)$, the dyadic square function is bounded on $L^2(\nu)$
with a constant depending only on $(d, N, c_1, c_2, C_{\mathrm{Carl}}, \psi)$.

The proof splits $Q_k f = \widetilde{Q}_k f + b_k P_k f$ using the normalized tent averaging
operators from `TentParaproduct`:
1. The paraproduct term $\sum_k \int (b_k P_k f)^2 \, d\nu$ is bounded by
   `MeasureTheory.tentParaproduct_bound`.
2. The cancelled term $\sum_k \int (\widetilde{Q}_k f)^2 \, d\nu$ is bounded via $L^2$ duality,
   almost-orthogonality of $\widetilde{Q}_k \widetilde{Q}_j^*$ (from $\widetilde{Q}_k(1) = 0$ and
   Lipschitz regularity of $\widetilde{K}_j$), and Schur's test
   (`TauCeti.lintegral_rpow_lintegral_mul_le`).
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section CancelledHelpers

/-- Geometric decay sum bound: for any finite set `S : Finset ℤ` and any `k : ℤ`,
$\sum_{j \in S} 2^{-|j - k|} \le 3$. -/
private theorem sum_two_zpow_neg_abs_sub_le_three (S : Finset ℤ) (k : ℤ) :
    ∑ j ∈ S, (2 : ℝ) ^ (-|j - k|) ≤ 3 := by
  let S_eq : Finset ℤ := S.filter (fun j ↦ j = k)
  let S_pos : Finset ℤ := S.filter (fun j ↦ k < j)
  let S_neg : Finset ℤ := S.filter (fun j ↦ j < k)
  have hpart : ∑ j ∈ S, (2 : ℝ) ^ (-|j - k|) =
      (∑ j ∈ S_eq, (2 : ℝ) ^ (-|j - k|)) +
      (∑ j ∈ S_pos, (2 : ℝ) ^ (-|j - k|)) +
      (∑ j ∈ S_neg, (2 : ℝ) ^ (-|j - k|)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun j ↦ j = k)
      (fun j ↦ (2 : ℝ) ^ (-|j - k|))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun j ↦ ¬ j = k))
      (fun j ↦ k < j) (fun j ↦ (2 : ℝ) ^ (-|j - k|))).symm
    have hf1 : (S.filter (fun j ↦ ¬ j = k)).filter (fun j ↦ k < j) = S_pos := by
      ext j; simp only [Finset.mem_filter, S_pos]; constructor
      · rintro ⟨⟨hj, _⟩, hkj⟩; exact ⟨hj, hkj⟩
      · rintro ⟨hj, hkj⟩; exact ⟨⟨hj, ne_of_gt hkj⟩, hkj⟩
    have hf2 : (S.filter (fun j ↦ ¬ j = k)).filter (fun j ↦ ¬ k < j) = S_neg := by
      ext j; simp only [Finset.mem_filter, S_neg]; constructor
      · rintro ⟨⟨hj, hne⟩, hnot⟩; exact ⟨hj, lt_of_le_of_ne (not_lt.mp hnot) hne⟩
      · rintro ⟨hj, hjk⟩; exact ⟨⟨hj, ne_of_lt hjk⟩, not_lt.mpr hjk.le⟩
    rw [hf1, hf2] at h2
    linarith
  have hgeom : ∀ (T : Finset ℕ), (∀ n ∈ T, 1 ≤ n) →
      ∑ n ∈ T, ((2 : ℝ) ^ n)⁻¹ ≤ 1 := fun T hT ↦ by
    let M : ℕ := T.sup id + 1
    have hsub : T ⊆ (Finset.range M).erase 0 := by
      intro n hn
      refine Finset.mem_erase.mpr ⟨by have := hT n hn; omega, Finset.mem_range.mpr ?_⟩
      have hle : n ≤ T.sup id := Finset.le_sup (f := id) hn
      omega
    have hle1 : ∑ n ∈ T, ((2 : ℝ) ^ n)⁻¹ ≤
        ∑ n ∈ (Finset.range M).erase 0, ((2 : ℝ) ^ n)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have h0mem : 0 ∈ Finset.range M := Finset.mem_range.mpr (Nat.succ_pos _)
    have hfull : ∑ n ∈ Finset.range M, ((2 : ℝ) ^ n)⁻¹ =
        ((2 : ℝ) ^ 0)⁻¹ + ∑ n ∈ (Finset.range M).erase 0, ((2 : ℝ) ^ n)⁻¹ :=
      (Finset.add_sum_erase (Finset.range M) (fun n ↦ ((2 : ℝ) ^ n)⁻¹) h0mem).symm
    have hgs : ∑ n ∈ Finset.range M, ((2 : ℝ) ^ n)⁻¹ = 2 - 2 * ((1 / 2 : ℝ) ^ M) := by
      have hrw : ∀ n : ℕ, ((2 : ℝ) ^ n)⁻¹ = (1 / 2 : ℝ) ^ n := fun n ↦ by
        rw [one_div, inv_pow]
      simp_rw [hrw]
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      ring
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
    simp only [pow_zero, inv_one] at hfull
    linarith
  have heq_le : ∑ j ∈ S_eq, (2 : ℝ) ^ (-|j - k|) ≤ 1 := by
    have hsub : S_eq ⊆ {k} := fun j hj ↦ Finset.mem_singleton.mpr (Finset.mem_filter.mp hj).2
    calc ∑ j ∈ S_eq, (2 : ℝ) ^ (-|j - k|)
        ≤ ∑ j ∈ ({k} : Finset ℤ), (2 : ℝ) ^ (-|j - k|) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 1 := by simp
  have hpos_le : ∑ j ∈ S_pos, (2 : ℝ) ^ (-|j - k|) ≤ 1 := by
    let T : Finset ℕ := S_pos.image (fun j ↦ (j - k).toNat)
    have hsum_eq : ∑ j ∈ S_pos, (2 : ℝ) ^ (-|j - k|) = ∑ n ∈ T, ((2 : ℝ) ^ n)⁻¹ := by
      symm
      refine Finset.sum_image (f := fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) ?_ |>.trans ?_
      · intro a ha b hb hab
        dsimp only at hab
        have ha' : k < a := (Finset.mem_filter.mp ha).2
        have hb' : k < b := (Finset.mem_filter.mp hb).2
        omega
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : k < j := (Finset.mem_filter.mp hj).2
        have hpos : 0 ≤ j - k := by omega
        rw [abs_of_nonneg hpos, zpow_neg]
        congr 1
        rw [← zpow_natCast, Int.toNat_of_nonneg hpos]
    rw [hsum_eq]
    refine hgeom T fun n hn ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hj' : k < j := (Finset.mem_filter.mp hj).2
    omega
  have hneg_le : ∑ j ∈ S_neg, (2 : ℝ) ^ (-|j - k|) ≤ 1 := by
    let T : Finset ℕ := S_neg.image (fun j ↦ (k - j).toNat)
    have hsum_eq : ∑ j ∈ S_neg, (2 : ℝ) ^ (-|j - k|) = ∑ n ∈ T, ((2 : ℝ) ^ n)⁻¹ := by
      symm
      refine Finset.sum_image (f := fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) ?_ |>.trans ?_
      · intro a ha b hb hab
        dsimp only at hab
        have ha' : a < k := (Finset.mem_filter.mp ha).2
        have hb' : b < k := (Finset.mem_filter.mp hb).2
        omega
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < k := (Finset.mem_filter.mp hj).2
        have hpos : 0 ≤ k - j := by omega
        have habs : |j - k| = k - j := by rw [abs_sub_comm, abs_of_nonneg hpos]
        rw [habs, zpow_neg]
        congr 1
        rw [← zpow_natCast, Int.toNat_of_nonneg hpos]
    rw [hsum_eq]
    refine hgeom T fun n hn ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hj' : j < k := (Finset.mem_filter.mp hj).2
    omega
  linarith

/-- Cancelled dyadic kernel $\widetilde{K}_k(x, y)$ supported on $x \in \Gamma$. -/
private noncomputable def cancelledKernel {N : ℕ} (d : ℕ)
    (ψ : EuclideanSpace ℝ (Fin N) → ℝ) (Γ : Set (EuclideanSpace ℝ (Fin N)))
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (k : ℤ)
    (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Γ.indicator (fun z ↦ dyadicScaledKernel d ψ k (z - y) -
    waveletAvg d ψ ν k z * (tentMass d ν k z)⁻¹ * dyadicTentKernel d k (z - y)) x

/-- Cancelled operator $\widetilde{Q}_k g(x) = \int \widetilde{K}_k(x, y) g(y) \, d\nu(y)$. -/
private noncomputable def cancelledOp {N : ℕ} (d : ℕ)
    (ψ : EuclideanSpace ℝ (Fin N) → ℝ) (Γ : Set (EuclideanSpace ℝ (Fin N)))
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (k : ℤ)
    (g : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ y, cancelledKernel d ψ Γ ν k x y * g y ∂ν

/-- Formal $L^2(\nu)$-adjoint
$\widetilde{Q}_k^* g(z) = \int \widetilde{K}_k(x, z) g(x) \, d\nu(x)$. -/
private noncomputable def cancelledOpAdj {N : ℕ} (d : ℕ)
    (ψ : EuclideanSpace ℝ (Fin N) → ℝ) (Γ : Set (EuclideanSpace ℝ (Fin N)))
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (k : ℤ)
    (g : EuclideanSpace ℝ (Fin N) → ℝ) (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ x, cancelledKernel d ψ Γ ν k x z * g x ∂ν

/-- Cross kernel $M_{k,j}(x, y) = \int \widetilde{K}_k(x, z) \widetilde{K}_j(y, z) \, d\nu(z)$. -/
private noncomputable def crossKernel {N : ℕ} (d : ℕ)
    (ψ : EuclideanSpace ℝ (Fin N) → ℝ) (Γ : Set (EuclideanSpace ℝ (Fin N)))
    (ν : Measure (EuclideanSpace ℝ (Fin N))) (k j : ℤ)
    (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ z, cancelledKernel d ψ Γ ν k x z * cancelledKernel d ψ Γ ν j y z ∂ν

/-- Uniform support, size, Lipschitz, cancellation, and $L^1$ bounds for `cancelledKernel`. -/
private structure CancelledKernelBounds {d N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin N) → ℝ) (Γ : Set (EuclideanSpace ℝ (Fin N)))
    (ν : Measure (EuclideanSpace ℝ (Fin N)))
    (R₀ C_K C_lip C_row : ℝ) : Prop where
  hR₀_pos : 0 < R₀
  hCK_pos : 0 < C_K
  hClip_pos : 0 < C_lip
  hCrow_pos : 0 < C_row
  hmeas : ∀ k : ℤ, Measurable (Function.uncurry (cancelledKernel d ψ Γ ν k))
  hsupp : ∀ (k : ℤ) (x y : EuclideanSpace ℝ (Fin N)),
    R₀ * (2 : ℝ) ^ k ≤ ‖x - y‖ → cancelledKernel d ψ Γ ν k x y = 0
  hbound : ∀ (k : ℤ) (x y : EuclideanSpace ℝ (Fin N)),
    |cancelledKernel d ψ Γ ν k x y| ≤ C_K * ((2 : ℝ) ^ (-k)) ^ d
  hlip : ∀ (k : ℤ) (x y z : EuclideanSpace ℝ (Fin N)),
    |cancelledKernel d ψ Γ ν k x y - cancelledKernel d ψ Γ ν k x z| ≤
      C_lip * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖y - z‖
  hcancel : ∀ (k : ℤ) (x : EuclideanSpace ℝ (Fin N)),
    ∫ z, cancelledKernel d ψ Γ ν k x z ∂ν = 0
  hrow : ∀ (k : ℤ) (x : EuclideanSpace ℝ (Fin N)),
    x ∈ Γ →
      ∫⁻ y, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x y| ∂ν ≤ ENNReal.ofReal C_row
  hcol : ∀ (k : ℤ) (y : EuclideanSpace ℝ (Fin N)),
    y ∈ Γ →
      ∫⁻ x, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x y| ∂ν ≤ ENNReal.ofReal C_row

/-- Build `CancelledKernelBounds` from `IsSmoothCompactOddKernel` bounds and $d$-ADR bounds. -/
private theorem mk_cancelledKernelBounds {d N : ℕ}
    {c₁ c₂ R_ψ M_ψ L_ψ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hR_pos : 0 < R_ψ) (hM_pos : 0 < M_ψ) (hL_pos : 0 < L_ψ)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : IsSmoothCompactOddKernel ψ)
    (hψ_supp : ∀ z, R_ψ ≤ ‖z‖ → ψ z = 0)
    (hψ_sup : ∀ z, |ψ z| ≤ M_ψ)
    (hψ_lip : ∀ u v, |ψ u - ψ v| ≤ L_ψ * ‖u - v‖)
    {Γ : Set (EuclideanSpace ℝ (Fin N))} {ν : Measure (EuclideanSpace ℝ (Fin N))}
    [SigmaFinite ν] (hΓ_meas : MeasurableSet Γ) (hν_supp : ν Γᶜ = 0)
    (hν_lower : ∀ x ∈ Γ, ∀ r > 0, ENNReal.ofReal (c₁ * r ^ d) ≤ ν (Metric.ball x r))
    (hν_upper : ∀ x ∈ Γ, ∀ r > 0,
      ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ d)) :
    CancelledKernelBounds (d := d) ψ Γ ν (max R_ψ 2)
      (M_ψ + 2 * (M_ψ * c₂ * R_ψ ^ d) * c₁⁻¹)
      (L_ψ + (M_ψ * c₂ * R_ψ ^ d) * c₁⁻¹)
      ((M_ψ + 2 * (M_ψ * c₂ * R_ψ ^ d) * c₁⁻¹) * c₂ * (max R_ψ 2) ^ d) := by
  set R₀ : ℝ := max R_ψ 2
  set B_sup : ℝ := M_ψ * c₂ * R_ψ ^ d
  set C_K : ℝ := M_ψ + 2 * B_sup * c₁⁻¹
  set C_lip : ℝ := L_ψ + B_sup * c₁⁻¹
  have hR₀_pos : 0 < R₀ := by positivity
  have hB_pos : 0 < B_sup := by positivity
  have hCK_pos : 0 < C_K := by positivity
  have hClip_pos : 0 < C_lip := by positivity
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
  have hψk_lip : ∀ (k : ℤ) (u v : EuclideanSpace ℝ (Fin N)),
      |dyadicScaledKernel d ψ k u - dyadicScaledKernel d ψ k v| ≤
        L_ψ * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖u - v‖ := fun k u v ↦ by
    rw [dyadicScaledKernel_apply, dyadicScaledKernel_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity)]
    calc ((2 : ℝ) ^ (-k)) ^ d * |ψ ((2 : ℝ) ^ (-k) • u) - ψ ((2 : ℝ) ^ (-k) • v)|
        ≤ ((2 : ℝ) ^ (-k)) ^ d *
            (L_ψ * ‖(2 : ℝ) ^ (-k) • u - (2 : ℝ) ^ (-k) • v‖) :=
          mul_le_mul_of_nonneg_left (hψ_lip _ _) (by positivity)
      _ = L_ψ * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖u - v‖ := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), pow_succ]; ring
  have hw_meas : ∀ k : ℤ, Measurable (tentMass d ν k) := fun k ↦
    (((continuous_dyadicTentKernel d k).comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
      ).integral_prod_right'.measurable
  have hb_meas : ∀ k : ℤ, Measurable (waveletAvg d ψ ν k) := fun k ↦
    (((hψk_cont k).comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
      ).integral_prod_right'.measurable
  have hφk_int : ∀ (k : ℤ) (x : EuclideanSpace ℝ (Fin N)),
      Integrable (fun y ↦ dyadicTentKernel d k (x - y)) ν := fun k x ↦ by
    refine ⟨((continuous_dyadicTentKernel d k).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ y, ‖dyadicTentKernel d k (x - y)‖ₑ ∂ν
        ≤ ∫⁻ _ in Metric.closedBall x (2 * (2 : ℝ) ^ k),
            ENNReal.ofReal (2 * ((2 : ℝ) ^ (-k)) ^ d) ∂ν := by
          rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ Metric.closedBall x (2 * (2 : ℝ) ^ k)
          · rw [Set.indicator_of_mem hy, Real.eNorm_eq_ofReal (dyadicTentKernel_nonneg d k _)]
            exact ENNReal.ofReal_le_ofReal (dyadicTentKernel_le d k _)
          · rw [Set.indicator_of_notMem hy]
            have hgt : 2 * (2 : ℝ) ^ k < ‖x - y‖ := by
              rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy; exact hy
            rw [dyadicTentKernel_eq_zero_of_le_norm d k hgt.le]; simp
      _ = ENNReal.ofReal (2 * ((2 : ℝ) ^ (-k)) ^ d) *
            ν (Metric.closedBall x (2 * (2 : ℝ) ^ k)) := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((measure_closedBall_le_everywhere hν_supp hν_upper x (by positivity)).trans_lt
            ENNReal.ofReal_lt_top)
  have hψk_int : ∀ (k : ℤ) (x : EuclideanSpace ℝ (Fin N)),
      Integrable (fun y ↦ dyadicScaledKernel d ψ k (x - y)) ν := fun k x ↦ by
    refine ⟨((hψk_cont k).comp (continuous_const.sub continuous_id)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ y, ‖dyadicScaledKernel d ψ k (x - y)‖ₑ ∂ν
        ≤ ∫⁻ _ in Metric.closedBall x (R_ψ * (2 : ℝ) ^ k),
            ENNReal.ofReal (M_ψ * ((2 : ℝ) ^ (-k)) ^ d) ∂ν := by
          rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ Metric.closedBall x (R_ψ * (2 : ℝ) ^ k)
          · rw [Set.indicator_of_mem hy, Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (hψk_sup k _)
          · rw [Set.indicator_of_notMem hy]
            have hgt : R_ψ * (2 : ℝ) ^ k < ‖x - y‖ := by
              rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy; exact hy
            rw [hψk_supp k _ hgt.le]; simp
      _ = ENNReal.ofReal (M_ψ * ((2 : ℝ) ^ (-k)) ^ d) *
            ν (Metric.closedBall x (R_ψ * (2 : ℝ) ^ k)) := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((measure_closedBall_le_everywhere hν_supp hν_upper x (by positivity)).trans_lt
            ENNReal.ofReal_lt_top)
  have hb_bound : ∀ (k : ℤ), ∀ x ∈ Γ, |waveletAvg d ψ ν k x| ≤ B_sup := by
    intro k x hx
    have h1 : ENNReal.ofReal |waveletAvg d ψ ν k x| ≤ ENNReal.ofReal B_sup := by
      calc ENNReal.ofReal |waveletAvg d ψ ν k x|
          ≤ ENNReal.ofReal (∫ y, |dyadicScaledKernel d ψ k (x - y)| ∂ν) :=
            ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
        _ = ∫⁻ y, ENNReal.ofReal |dyadicScaledKernel d ψ k (x - y)| ∂ν :=
            ofReal_integral_eq_lintegral_ofReal (hψk_int k x).abs
              (ae_of_all _ fun _ ↦ abs_nonneg _)
        _ ≤ ∫⁻ _ in Metric.closedBall x (R_ψ * (2 : ℝ) ^ k),
              ENNReal.ofReal (M_ψ * ((2 : ℝ) ^ (-k)) ^ d) ∂ν := by
            rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
            refine lintegral_mono fun y ↦ ?_
            by_cases hy : y ∈ Metric.closedBall x (R_ψ * (2 : ℝ) ^ k)
            · rw [Set.indicator_of_mem hy]
              exact ENNReal.ofReal_le_ofReal (hψk_sup k _)
            · rw [Set.indicator_of_notMem hy]
              have hgt : R_ψ * (2 : ℝ) ^ k < ‖x - y‖ := by
                rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy; exact hy
              rw [hψk_supp k _ hgt.le, abs_zero, ENNReal.ofReal_zero]
        _ = ENNReal.ofReal (M_ψ * ((2 : ℝ) ^ (-k)) ^ d) *
              ν (Metric.closedBall x (R_ψ * (2 : ℝ) ^ k)) := by rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal (M_ψ * ((2 : ℝ) ^ (-k)) ^ d) *
              ENNReal.ofReal (c₂ * (R_ψ * (2 : ℝ) ^ k) ^ d) :=
            mul_le_mul_right (hν_upper x hx _ (by positivity)) _
        _ = ENNReal.ofReal B_sup := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [mul_pow, zpow_neg, inv_pow]
            dsimp [B_sup]; field_simp [show ((2 : ℝ) ^ k) ^ d ≠ 0 by positivity]
    exact (ENNReal.ofReal_le_ofReal_iff hB_pos.le).mp h1
  have hsupp : ∀ (k : ℤ) (x y : EuclideanSpace ℝ (Fin N)),
      R₀ * (2 : ℝ) ^ k ≤ ‖x - y‖ →
        cancelledKernel d ψ Γ ν k x y = 0 := fun k x y hxy ↦ by
    dsimp only [cancelledKernel]
    by_cases hx : x ∈ Γ
    · rw [Set.indicator_of_mem hx]
      have h1 : R_ψ * (2 : ℝ) ^ k ≤ ‖x - y‖ :=
        (mul_le_mul_of_nonneg_right (le_max_left R_ψ 2) (by positivity)).trans hxy
      have h2 : 2 * (2 : ℝ) ^ k ≤ ‖x - y‖ :=
        (mul_le_mul_of_nonneg_right (le_max_right R_ψ 2) (by positivity)).trans hxy
      rw [hψk_supp k _ h1, dyadicTentKernel_eq_zero_of_le_norm d k h2, mul_zero, sub_zero]
    · rw [Set.indicator_of_notMem hx]
  have hbound : ∀ (k : ℤ) (x y : EuclideanSpace ℝ (Fin N)),
      |cancelledKernel d ψ Γ ν k x y| ≤ C_K * ((2 : ℝ) ^ (-k)) ^ d := fun k x y ↦ by
    dsimp only [cancelledKernel]
    by_cases hx : x ∈ Γ
    · rw [Set.indicator_of_mem hx]
      have hw_lo : c₁ ≤ tentMass d ν k x :=
        tentMass_ge_of_adr hc₁ hν_supp hν_lower hν_upper k hx
      have hw_pos : 0 < tentMass d ν k x := hc₁.trans_le hw_lo
      have hwinv : (tentMass d ν k x)⁻¹ ≤ c₁⁻¹ := (inv_le_inv₀ hw_pos hc₁).mpr hw_lo
      have hb_le : |waveletAvg d ψ ν k x| ≤ B_sup := hb_bound k x hx
      calc |dyadicScaledKernel d ψ k (x - y) -
              waveletAvg d ψ ν k x * (tentMass d ν k x)⁻¹ * dyadicTentKernel d k (x - y)|
          ≤ |dyadicScaledKernel d ψ k (x - y)| +
              |waveletAvg d ψ ν k x * (tentMass d ν k x)⁻¹ * dyadicTentKernel d k (x - y)| :=
            abs_sub _ _
        _ ≤ M_ψ * ((2 : ℝ) ^ (-k)) ^ d +
              B_sup * c₁⁻¹ * (2 * ((2 : ℝ) ^ (-k)) ^ d) := by
            refine add_le_add (hψk_sup k _) ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hw_pos.le),
              abs_of_nonneg (dyadicTentKernel_nonneg d k _)]
            exact mul_le_mul (mul_le_mul hb_le hwinv (inv_nonneg.mpr hw_pos.le) hB_pos.le)
              (dyadicTentKernel_le d k _) (dyadicTentKernel_nonneg d k _) (by positivity)
        _ = C_K * ((2 : ℝ) ^ (-k)) ^ d := by dsimp [C_K]; ring
    · rw [Set.indicator_of_notMem hx, abs_zero]; positivity
  refine ⟨hR₀_pos, hCK_pos, hClip_pos, by positivity, ?_, hsupp, hbound, ?_, ?_, ?_, ?_⟩
  · intro k
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        dyadicScaledKernel d ψ k (p.1 - p.2) -
          waveletAvg d ψ ν k p.1 * (tentMass d ν k p.1)⁻¹ *
            dyadicTentKernel d k (p.1 - p.2)) :=
      (((hψk_cont k).comp (continuous_fst.sub continuous_snd)).measurable).sub
        ((((hb_meas k).comp measurable_fst).mul (((hw_meas k).comp measurable_fst).inv)).mul
          (((continuous_dyadicTentKernel d k).comp (continuous_fst.sub continuous_snd)).measurable))
    have heq : Function.uncurry (cancelledKernel d ψ Γ ν k) =
        (Prod.fst ⁻¹' Γ).indicator
          (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
            dyadicScaledKernel d ψ k (p.1 - p.2) -
              waveletAvg d ψ ν k p.1 * (tentMass d ν k p.1)⁻¹ *
                dyadicTentKernel d k (p.1 - p.2)) := by
      ext ⟨x, y⟩; by_cases hx : x ∈ Γ <;> simp [cancelledKernel, hx]
    rw [heq]
    exact h1.indicator (hΓ_meas.preimage measurable_fst)
  · intro k x y z
    dsimp only [cancelledKernel]
    by_cases hx : x ∈ Γ
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hw_lo : c₁ ≤ tentMass d ν k x :=
        tentMass_ge_of_adr hc₁ hν_supp hν_lower hν_upper k hx
      have hw_pos : 0 < tentMass d ν k x := hc₁.trans_le hw_lo
      have hwinv : (tentMass d ν k x)⁻¹ ≤ c₁⁻¹ := (inv_le_inv₀ hw_pos hc₁).mpr hw_lo
      have hb_le : |waveletAvg d ψ ν k x| ≤ B_sup := hb_bound k x hx
      have hsub : (dyadicScaledKernel d ψ k (x - y) -
            waveletAvg d ψ ν k x * (tentMass d ν k x)⁻¹ * dyadicTentKernel d k (x - y)) -
          (dyadicScaledKernel d ψ k (x - z) -
            waveletAvg d ψ ν k x * (tentMass d ν k x)⁻¹ * dyadicTentKernel d k (x - z)) =
          (dyadicScaledKernel d ψ k (x - y) - dyadicScaledKernel d ψ k (x - z)) -
            (waveletAvg d ψ ν k x * (tentMass d ν k x)⁻¹) *
              (dyadicTentKernel d k (x - y) - dyadicTentKernel d k (x - z)) := by ring
      rw [hsub]
      have hnorm_eq : ‖(x - y) - (x - z)‖ = ‖y - z‖ := by
        rw [show (x - y) - (x - z) = -(y - z) by abel, norm_neg]
      calc |(dyadicScaledKernel d ψ k (x - y) - dyadicScaledKernel d ψ k (x - z)) -
              (waveletAvg d ψ ν k x * (tentMass d ν k x)⁻¹) *
                (dyadicTentKernel d k (x - y) - dyadicTentKernel d k (x - z))|
          ≤ |dyadicScaledKernel d ψ k (x - y) - dyadicScaledKernel d ψ k (x - z)| +
              |waveletAvg d ψ ν k x * (tentMass d ν k x)⁻¹| *
                |dyadicTentKernel d k (x - y) - dyadicTentKernel d k (x - z)| :=
            (abs_sub _ _).trans_eq (by rw [abs_mul])
        _ ≤ L_ψ * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖(x - y) - (x - z)‖ +
              (B_sup * c₁⁻¹) * (((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖(x - y) - (x - z)‖) := by
            refine add_le_add (hψk_lip k _ _) (mul_le_mul ?_ (abs_dyadicTentKernel_sub_le d k _ _)
              (abs_nonneg _) (by positivity))
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hw_pos.le)]
            exact mul_le_mul hb_le hwinv (inv_nonneg.mpr hw_pos.le) hB_pos.le
        _ = C_lip * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖y - z‖ := by
            rw [hnorm_eq]; dsimp [C_lip]; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, sub_self, abs_zero]; positivity
  · intro k x
    dsimp only [cancelledKernel]
    by_cases hx : x ∈ Γ
    · simp_rw [Set.indicator_of_mem hx]
      have hw_pos : 0 < tentMass d ν k x :=
        hc₁.trans_le (tentMass_ge_of_adr hc₁ hν_supp hν_lower hν_upper k hx)
      rw [integral_sub (hψk_int k x) ((hφk_int k x).const_mul _), integral_const_mul]
      change waveletAvg d ψ ν k x -
        waveletAvg d ψ ν k x * (tentMass d ν k x)⁻¹ * tentMass d ν k x = 0
      rw [mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one, sub_self]
    · simp_rw [Set.indicator_of_notMem hx]; exact integral_zero _ _
  · intro k x hx
    calc ∫⁻ y, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x y| ∂ν
        ≤ ∫⁻ _ in Metric.closedBall x (R₀ * (2 : ℝ) ^ k),
            ENNReal.ofReal (C_K * ((2 : ℝ) ^ (-k)) ^ d) ∂ν := by
          rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ Metric.closedBall x (R₀ * (2 : ℝ) ^ k)
          · rw [Set.indicator_of_mem hy]; exact ENNReal.ofReal_le_ofReal (hbound k x y)
          · rw [Set.indicator_of_notMem hy]
            have hgt : R₀ * (2 : ℝ) ^ k < ‖x - y‖ := by
              rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy; exact hy
            rw [hsupp k x y hgt.le, abs_zero, ENNReal.ofReal_zero]
      _ = ENNReal.ofReal (C_K * ((2 : ℝ) ^ (-k)) ^ d) *
            ν (Metric.closedBall x (R₀ * (2 : ℝ) ^ k)) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (C_K * ((2 : ℝ) ^ (-k)) ^ d) *
            ENNReal.ofReal (c₂ * (R₀ * (2 : ℝ) ^ k) ^ d) :=
          mul_le_mul_right (hν_upper x hx _ (by positivity)) _
      _ = ENNReal.ofReal (C_K * c₂ * R₀ ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_pow, zpow_neg, inv_pow]
          field_simp [show ((2 : ℝ) ^ k) ^ d ≠ 0 by positivity]
  · intro k y hy
    calc ∫⁻ x, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x y| ∂ν
        ≤ ∫⁻ _ in Metric.closedBall y (R₀ * (2 : ℝ) ^ k),
            ENNReal.ofReal (C_K * ((2 : ℝ) ^ (-k)) ^ d) ∂ν := by
          rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ Metric.closedBall y (R₀ * (2 : ℝ) ^ k)
          · rw [Set.indicator_of_mem hx]; exact ENNReal.ofReal_le_ofReal (hbound k x y)
          · rw [Set.indicator_of_notMem hx]
            have hgt : R₀ * (2 : ℝ) ^ k < ‖x - y‖ := by
              rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx; exact hx
            rw [hsupp k x y hgt.le, abs_zero, ENNReal.ofReal_zero]
      _ = ENNReal.ofReal (C_K * ((2 : ℝ) ^ (-k)) ^ d) *
            ν (Metric.closedBall y (R₀ * (2 : ℝ) ^ k)) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (C_K * ((2 : ℝ) ^ (-k)) ^ d) *
            ENNReal.ofReal (c₂ * (R₀ * (2 : ℝ) ^ k) ^ d) :=
          mul_le_mul_right (hν_upper y hy _ (by positivity)) _
      _ = ENNReal.ofReal (C_K * c₂ * R₀ ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_pow, zpow_neg, inv_pow]
          field_simp [show ((2 : ℝ) ^ k) ^ d ≠ 0 by positivity]

/-- Schur $L^2$ boundedness for `cancelledOp`. -/
private theorem memLp_cancelledOp {d N : ℕ} {R₀ C_K C_lip C_row : ℝ}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {Γ : Set (EuclideanSpace ℝ (Fin N))}
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [SigmaFinite ν]
    (hν_supp : ν Γᶜ = 0)
    (hB : CancelledKernelBounds (d := d) ψ Γ ν R₀ C_K C_lip C_row)
    (k : ℤ) {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : MemLp g 2 ν) :
    MemLp (cancelledOp d ψ Γ ν k g) 2 ν := by
  let gm := hg.aestronglyMeasurable.mk g
  have hgm_m : Measurable gm := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgm_ae : g =ᵐ[ν] gm := hg.aestronglyMeasurable.ae_eq_mk
  have hprod_m : Measurable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      cancelledKernel d ψ Γ ν k p.1 p.2 * gm p.2) :=
    (hB.hmeas k).mul (hgm_m.comp measurable_snd)
  have hQt_eq :
      cancelledOp d ψ Γ ν k g =
        fun x ↦ ∫ y, cancelledKernel d ψ Γ ν k x y * gm y ∂ν := by
    funext x; exact integral_congr_ae (hgm_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  have hQt_meas : AEStronglyMeasurable (cancelledOp d ψ Γ ν k g) ν := by
    rw [hQt_eq]; exact hprod_m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine memLp_two_of_lintegral_ofReal_sq_lt_top hQt_meas ?_
  have hschur := TauCeti.lintegral_rpow_lintegral_mul_le (p := (2 : ℝ))
    (k := fun x y ↦ ENNReal.ofReal |cancelledKernel d ψ Γ ν k x y|)
    (g := fun y ↦ ENNReal.ofReal |gm y|)
    ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hB.hmeas k))).aemeasurable)
    ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hgm_m)).aemeasurable)
    (by norm_num)
    (by
      filter_upwards [measure_mono_null (Set.Subset.refl Γᶜ) hν_supp] with x hx
      exact hB.hrow k x hx)
    (by
      filter_upwards [measure_mono_null (Set.Subset.refl Γᶜ) hν_supp] with y hy
      exact hB.hcol k y hy)
  have hle : ∫⁻ x, ENNReal.ofReal (cancelledOp d ψ Γ ν k g x ^ 2) ∂ν ≤
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x y| *
        ENNReal.ofReal |gm y| ∂ν) ^ (2 : ℝ) ∂ν := by
    refine lintegral_mono fun x ↦ ?_
    rw [hQt_eq]
    have h1 : ENNReal.ofReal |∫ y, cancelledKernel d ψ Γ ν k x y * gm y ∂ν| ≤
        ∫⁻ y, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x y| *
          ENNReal.ofReal |gm y| ∂ν := by
      calc ENNReal.ofReal |∫ y, cancelledKernel d ψ Γ ν k x y * gm y ∂ν|
          ≤ ∫⁻ y, ‖cancelledKernel d ψ Γ ν k x y * gm y‖ₑ ∂ν := by
            rw [← Real.eNorm_eq_ofReal_abs]; exact eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ y, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x y| *
              ENNReal.ofReal |gm y| ∂ν := by
            refine lintegral_congr fun y ↦ ?_
            rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    calc ENNReal.ofReal ((∫ y, cancelledKernel d ψ Γ ν k x y * gm y ∂ν) ^ 2)
        = (ENNReal.ofReal |∫ y, cancelledKernel d ψ Γ ν k x y * gm y ∂ν|) ^ (2 : ℝ) := by
          rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      _ ≤ _ := ENNReal.rpow_le_rpow h1 (by norm_num)
  refine (hle.trans hschur).trans_lt ?_
  have hgm_sq : ∫⁻ y, ENNReal.ofReal |gm y| ^ (2 : ℝ) ∂ν < ⊤ := by
    have heq : (fun y ↦ ENNReal.ofReal |gm y| ^ (2 : ℝ)) =
        fun y ↦ ENNReal.ofReal (gm y ^ 2) := by
      ext y; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [heq, lintegral_ofReal_sq_eq_ofReal_integral_sq (hg.ae_eq hgm_ae)]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top).lt_top hgm_sq

/-- Schur $L^2$ boundedness for `cancelledOpAdj`. -/
private theorem memLp_cancelledOpAdj {d N : ℕ} {R₀ C_K C_lip C_row : ℝ}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {Γ : Set (EuclideanSpace ℝ (Fin N))}
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [SigmaFinite ν]
    (hν_supp : ν Γᶜ = 0)
    (hB : CancelledKernelBounds (d := d) ψ Γ ν R₀ C_K C_lip C_row)
    (k : ℤ) {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : MemLp g 2 ν) :
    MemLp (cancelledOpAdj d ψ Γ ν k g) 2 ν := by
  let gm := hg.aestronglyMeasurable.mk g
  have hgm_m : Measurable gm := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgm_ae : g =ᵐ[ν] gm := hg.aestronglyMeasurable.ae_eq_mk
  have hprod_m : Measurable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      cancelledKernel d ψ Γ ν k p.2 p.1 * gm p.2) :=
    ((hB.hmeas k).comp measurable_swap).mul (hgm_m.comp measurable_snd)
  have hQa_eq :
      cancelledOpAdj d ψ Γ ν k g =
        fun z ↦ ∫ x, cancelledKernel d ψ Γ ν k x z * gm x ∂ν := by
    funext z; exact integral_congr_ae (hgm_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hQa_meas : AEStronglyMeasurable (cancelledOpAdj d ψ Γ ν k g) ν := by
    rw [hQa_eq]; exact hprod_m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine memLp_two_of_lintegral_ofReal_sq_lt_top hQa_meas ?_
  have hschur := TauCeti.lintegral_rpow_lintegral_mul_le (p := (2 : ℝ))
    (k := fun z x ↦ ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z|)
    (g := fun x ↦ ENNReal.ofReal |gm x|)
    ((ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hB.hmeas k).comp measurable_swap))).aemeasurable)
    ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hgm_m)).aemeasurable)
    (by norm_num)
    (by
      filter_upwards [measure_mono_null (Set.Subset.refl Γᶜ) hν_supp] with z hz
      exact hB.hcol k z hz)
    (by
      filter_upwards [measure_mono_null (Set.Subset.refl Γᶜ) hν_supp] with x hx
      exact hB.hrow k x hx)
  have hle : ∫⁻ z, ENNReal.ofReal (cancelledOpAdj d ψ Γ ν k g z ^ 2) ∂ν ≤
      ∫⁻ z, (∫⁻ x, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| *
        ENNReal.ofReal |gm x| ∂ν) ^ (2 : ℝ) ∂ν := by
    refine lintegral_mono fun z ↦ ?_
    rw [hQa_eq]
    have h1 : ENNReal.ofReal |∫ x, cancelledKernel d ψ Γ ν k x z * gm x ∂ν| ≤
        ∫⁻ x, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| *
          ENNReal.ofReal |gm x| ∂ν := by
      calc ENNReal.ofReal |∫ x, cancelledKernel d ψ Γ ν k x z * gm x ∂ν|
          ≤ ∫⁻ x, ‖cancelledKernel d ψ Γ ν k x z * gm x‖ₑ ∂ν := by
            rw [← Real.eNorm_eq_ofReal_abs]; exact eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ x, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| *
              ENNReal.ofReal |gm x| ∂ν := by
            refine lintegral_congr fun x ↦ ?_
            rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    calc ENNReal.ofReal ((∫ x, cancelledKernel d ψ Γ ν k x z * gm x ∂ν) ^ 2)
        = (ENNReal.ofReal |∫ x, cancelledKernel d ψ Γ ν k x z * gm x ∂ν|) ^ (2 : ℝ) := by
          rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      _ ≤ _ := ENNReal.rpow_le_rpow h1 (by norm_num)
  refine (hle.trans hschur).trans_lt ?_
  have hgm_sq : ∫⁻ x, ENNReal.ofReal |gm x| ^ (2 : ℝ) ∂ν < ⊤ := by
    have heq : (fun x ↦ ENNReal.ofReal |gm x| ^ (2 : ℝ)) =
        fun x ↦ ENNReal.ofReal (gm x ^ 2) := by
      ext x; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [heq, lintegral_ofReal_sq_eq_ofReal_integral_sq (hg.ae_eq hgm_ae)]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top).lt_top hgm_sq

/-- Adjoint identity $\int \widetilde{Q}_k g_1 \cdot g_2 = \int g_1 \cdot \widetilde{Q}_k^* g_2$. -/
private theorem integral_cancelledOp_mul_eq {d N : ℕ} {R₀ C_K C_lip C_row : ℝ}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {Γ : Set (EuclideanSpace ℝ (Fin N))}
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [SigmaFinite ν]
    (hν_supp : ν Γᶜ = 0)
    (hB : CancelledKernelBounds (d := d) ψ Γ ν R₀ C_K C_lip C_row)
    (k : ℤ) {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg₁ : MemLp g₁ 2 ν) (hg₂ : MemLp g₂ 2 ν) :
    ∫ x, cancelledOp d ψ Γ ν k g₁ x * g₂ x ∂ν =
      ∫ z, g₁ z * cancelledOpAdj d ψ Γ ν k g₂ z ∂ν := by
  let m₁ := hg₁.aestronglyMeasurable.mk g₁
  let m₂ := hg₂.aestronglyMeasurable.mk g₂
  have hm₁_m : Measurable m₁ := hg₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hm₂_m : Measurable m₂ := hg₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hm₁_ae : g₁ =ᵐ[ν] m₁ := hg₁.aestronglyMeasurable.ae_eq_mk
  have hm₂_ae : g₂ =ᵐ[ν] m₂ := hg₂.aestronglyMeasurable.ae_eq_mk
  have hprod_int : Integrable (Function.uncurry
      fun x z ↦ cancelledKernel d ψ Γ ν k x z * m₁ z * m₂ x) (ν.prod ν) := by
    have hmeas : Measurable
        (Function.uncurry fun x z ↦ cancelledKernel d ψ Γ ν k x z * m₁ z * m₂ x) :=
      ((hB.hmeas k).mul (hm₁_m.comp measurable_snd)).mul (hm₂_m.comp measurable_fst)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm.aemeasurable]
    have hrow_schur : ∫⁻ x, (∫⁻ z, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| *
        ENNReal.ofReal |m₁ z| ∂ν) ^ (2 : ℝ) ∂ν < ⊤ := by
      have hsch := TauCeti.lintegral_rpow_lintegral_mul_le (p := (2 : ℝ))
        (k := fun x z ↦ ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z|)
        (g := fun z ↦ ENNReal.ofReal |m₁ z|)
        ((ENNReal.measurable_ofReal.comp
          (continuous_abs.measurable.comp (hB.hmeas k))).aemeasurable)
        ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm₁_m)).aemeasurable)
        (by norm_num)
        (by
          filter_upwards [measure_mono_null (Set.Subset.refl Γᶜ) hν_supp] with x hx
          exact hB.hrow k x hx)
        (by
          filter_upwards [measure_mono_null (Set.Subset.refl Γᶜ) hν_supp] with z hz
          exact hB.hcol k z hz)
      refine hsch.trans_lt ?_
      have h1 : ∫⁻ z, ENNReal.ofReal |m₁ z| ^ (2 : ℝ) ∂ν < ⊤ := by
        have heq : (fun z ↦ ENNReal.ofReal |m₁ z| ^ (2 : ℝ)) =
            fun z ↦ ENNReal.ofReal (m₁ z ^ 2) := by
          ext z; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        rw [heq, lintegral_ofReal_sq_eq_ofReal_integral_sq (hg₁.ae_eq hm₁_ae)]
        exact ENNReal.ofReal_lt_top
      exact ENNReal.mul_lt_top
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top).lt_top h1
    have hm₂_sq : ∫⁻ x, ENNReal.ofReal |m₂ x| ^ (2 : ℝ) ∂ν < ⊤ := by
      have heq : (fun x ↦ ENNReal.ofReal |m₂ x| ^ (2 : ℝ)) =
          fun x ↦ ENNReal.ofReal (m₂ x ^ 2) := by
        ext x; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [heq, lintegral_ofReal_sq_eq_ofReal_integral_sq (hg₂.ae_eq hm₂_ae)]
      exact ENNReal.ofReal_lt_top
    have hpoint : ∀ x,
        ∫⁻ z, ‖cancelledKernel d ψ Γ ν k x z * m₁ z * m₂ x‖ₑ ∂ν ≤
          (∫⁻ z, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| *
            ENNReal.ofReal |m₁ z| ∂ν) ^ (2 : ℝ) + ENNReal.ofReal |m₂ x| ^ (2 : ℝ) := by
      intro x
      have hrw : (fun z ↦ ‖cancelledKernel d ψ Γ ν k x z * m₁ z * m₂ x‖ₑ) =
          fun z ↦ (ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| * ENNReal.ofReal |m₁ z|) *
            ENNReal.ofReal |m₂ x| := by
        ext z; rw [eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal_abs,
          Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      have hm_z : Measurable (fun z ↦
          ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| * ENNReal.ofReal |m₁ z|) :=
        (ENNReal.measurable_ofReal.comp
          (continuous_abs.measurable.comp ((hB.hmeas k).comp measurable_prodMk_left))).mul
          (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm₁_m))
      rw [hrw, lintegral_mul_const _ hm_z]
      set a := ∫⁻ z, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| *
        ENNReal.ofReal |m₁ z| ∂ν
      set c := ENNReal.ofReal |m₂ x|
      rcases le_total a c with hac | hca
      · calc a * c ≤ c * c := mul_le_mul_left hac c
          _ = c ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
          _ ≤ a ^ (2 : ℝ) + c ^ (2 : ℝ) := le_add_self
      · calc a * c ≤ a * a := mul_le_mul_right hca a
          _ = a ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
          _ ≤ a ^ (2 : ℝ) + c ^ (2 : ℝ) := le_self_add
    calc ∫⁻ x, ∫⁻ z, ‖cancelledKernel d ψ Γ ν k x z * m₁ z * m₂ x‖ₑ ∂ν ∂ν
        ≤ ∫⁻ x, ((∫⁻ z, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| *
            ENNReal.ofReal |m₁ z| ∂ν) ^ (2 : ℝ) +
            ENNReal.ofReal |m₂ x| ^ (2 : ℝ)) ∂ν :=
          lintegral_mono hpoint
      _ = (∫⁻ x, (∫⁻ z, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| *
            ENNReal.ofReal |m₁ z| ∂ν) ^ (2 : ℝ) ∂ν) +
            ∫⁻ x, ENNReal.ofReal |m₂ x| ^ (2 : ℝ) ∂ν := by
          refine lintegral_add_left ?_ _
          exact (((ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp (hB.hmeas k))).mul
            ((ENNReal.measurable_ofReal.comp
              (continuous_abs.measurable.comp hm₁_m)).comp measurable_snd)).lintegral_prod_right'
            ).pow_const 2
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hrow_schur, hm₂_sq⟩
  have hL : ∫ x, cancelledOp d ψ Γ ν k g₁ x * g₂ x ∂ν =
      ∫ x, ∫ z, cancelledKernel d ψ Γ ν k x z * m₁ z * m₂ x ∂ν ∂ν := by
    refine integral_congr_ae (hm₂_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; dsimp only [cancelledOp]; rw [← integral_mul_const]
    exact integral_congr_ae (hm₁_ae.mono fun z hz ↦ by dsimp only; rw [hz])
  have hR : ∫ z, g₁ z * cancelledOpAdj d ψ Γ ν k g₂ z ∂ν =
      ∫ z, ∫ x, cancelledKernel d ψ Γ ν k x z * m₁ z * m₂ x ∂ν ∂ν := by
    refine integral_congr_ae (hm₁_ae.mono fun z hz ↦ ?_)
    dsimp only; rw [hz]; dsimp only [cancelledOpAdj]; rw [← integral_const_mul]
    refine integral_congr_ae (hm₂_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; ring
  rw [hL, hR]
  exact integral_integral_swap hprod_int

/-- Pointwise decay of `crossKernel d ψ Γ ν k j x y` for `k ≤ j` and `x ∈ Γ`. -/
private theorem abs_crossKernel_le {d N : ℕ} {R₀ C_K C_lip C_row : ℝ}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {Γ : Set (EuclideanSpace ℝ (Fin N))}
    {ν : Measure (EuclideanSpace ℝ (Fin N))}
    (hB : CancelledKernelBounds (d := d) ψ Γ ν R₀ C_K C_lip C_row)
    (k j : ℤ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Γ)
    (y : EuclideanSpace ℝ (Fin N)) :
    |crossKernel d ψ Γ ν k j x y| ≤
      (C_row * C_lip * R₀) * (2 : ℝ) ^ (-(j - k)) * ((2 : ℝ) ^ (-j)) ^ d := by
  have hK_int_x : Integrable (fun z ↦ cancelledKernel d ψ Γ ν k x z) ν := by
    refine ⟨((hB.hmeas k).comp measurable_prodMk_left).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun z ↦ ‖cancelledKernel d ψ Γ ν k x z‖ₑ) =
        fun z ↦ ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| := by
      ext z; exact Real.eNorm_eq_ofReal_abs _
    rw [heq]
    exact (hB.hrow k x hx).trans_lt ENNReal.ofReal_lt_top
  have hprod_int_z : Integrable
      (fun z ↦ cancelledKernel d ψ Γ ν k x z * cancelledKernel d ψ Γ ν j y z) ν :=
    hK_int_x.mul_bdd (((hB.hmeas j).comp measurable_prodMk_left).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hB.hbound j y z)
  have hM_sub : crossKernel d ψ Γ ν k j x y =
      ∫ z, cancelledKernel d ψ Γ ν k x z *
        (cancelledKernel d ψ Γ ν j y z - cancelledKernel d ψ Γ ν j y x) ∂ν := by
    dsimp only [crossKernel]
    have hrw : (fun z ↦ cancelledKernel d ψ Γ ν k x z *
          (cancelledKernel d ψ Γ ν j y z - cancelledKernel d ψ Γ ν j y x)) =
        fun z ↦ cancelledKernel d ψ Γ ν k x z * cancelledKernel d ψ Γ ν j y z -
          cancelledKernel d ψ Γ ν k x z * cancelledKernel d ψ Γ ν j y x := by
      ext z; ring
    rw [hrw, integral_sub hprod_int_z (hK_int_x.mul_const _), integral_mul_const,
      hB.hcancel k x, zero_mul, sub_zero]
  rw [hM_sub]
  have hR₀ := hB.hR₀_pos
  have hClip := hB.hClip_pos
  have hCrow := hB.hCrow_pos
  have h1 : ENNReal.ofReal |∫ z, cancelledKernel d ψ Γ ν k x z *
        (cancelledKernel d ψ Γ ν j y z - cancelledKernel d ψ Γ ν j y x) ∂ν| ≤
      ENNReal.ofReal
        ((C_row * C_lip * R₀) * (2 : ℝ) ^ (-(j - k)) * ((2 : ℝ) ^ (-j)) ^ d) := by
    calc ENNReal.ofReal |∫ z, cancelledKernel d ψ Γ ν k x z *
          (cancelledKernel d ψ Γ ν j y z - cancelledKernel d ψ Γ ν j y x) ∂ν|
        ≤ ∫⁻ z, ‖cancelledKernel d ψ Γ ν k x z *
            (cancelledKernel d ψ Γ ν j y z - cancelledKernel d ψ Γ ν j y x)‖ₑ ∂ν := by
          rw [← Real.eNorm_eq_ofReal_abs]; exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ z, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| *
            ENNReal.ofReal
              (C_lip * ((2 : ℝ) ^ (-j)) ^ (d + 1) * (R₀ * (2 : ℝ) ^ k)) ∂ν := by
          refine lintegral_mono fun z ↦ ?_
          rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
          by_cases hz : R₀ * (2 : ℝ) ^ k ≤ ‖x - z‖
          · rw [hB.hsupp k x z hz, abs_zero, ENNReal.ofReal_zero, zero_mul, zero_mul]
          · push Not at hz
            refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
            calc |cancelledKernel d ψ Γ ν j y z - cancelledKernel d ψ Γ ν j y x|
                ≤ C_lip * ((2 : ℝ) ^ (-j)) ^ (d + 1) * ‖z - x‖ := hB.hlip j y z x
              _ ≤ C_lip * ((2 : ℝ) ^ (-j)) ^ (d + 1) * (R₀ * (2 : ℝ) ^ k) := by
                  rw [norm_sub_rev]
                  exact mul_le_mul_of_nonneg_left hz.le (by positivity)
      _ = (∫⁻ z, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| ∂ν) *
            ENNReal.ofReal (C_lip * ((2 : ℝ) ^ (-j)) ^ (d + 1) * (R₀ * (2 : ℝ) ^ k)) :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp ((hB.hmeas k).comp measurable_prodMk_left)))
      _ ≤ ENNReal.ofReal C_row *
            ENNReal.ofReal (C_lip * ((2 : ℝ) ^ (-j)) ^ (d + 1) * (R₀ * (2 : ℝ) ^ k)) :=
          mul_le_mul_left (hB.hrow k x hx) _
      _ = ENNReal.ofReal
            ((C_row * C_lip * R₀) * (2 : ℝ) ^ (-(j - k)) * ((2 : ℝ) ^ (-j)) ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hexp : (2 : ℝ) ^ (-j) * (2 : ℝ) ^ k = (2 : ℝ) ^ (-(j - k)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
          rw [pow_succ]
          calc C_row *
                (C_lip * (((2 : ℝ) ^ (-j)) ^ d * (2 : ℝ) ^ (-j)) * (R₀ * (2 : ℝ) ^ k))
              = C_row * C_lip * R₀ *
                  ((2 : ℝ) ^ (-j) * (2 : ℝ) ^ k) * ((2 : ℝ) ^ (-j)) ^ d := by
                ring
            _ = C_row * C_lip * R₀ *
                  (2 : ℝ) ^ (-(j - k)) * ((2 : ℝ) ^ (-j)) ^ d := by rw [hexp]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-- Almost-orthogonality of `cancelledOpAdj` for `k ≤ j`. -/
private theorem abs_integral_cancelledOpAdj_mul_le_of_le {d N : ℕ}
    {c₂ R₀ C_K C_lip C_row : ℝ} (hc₂ : 0 < c₂)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {Γ : Set (EuclideanSpace ℝ (Fin N))}
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [SigmaFinite ν]
    (hν_supp : ν Γᶜ = 0)
    (hν_upper : ∀ x ∈ Γ, ∀ r > 0,
      ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ d))
    (hB : CancelledKernelBounds (d := d) ψ Γ ν R₀ C_K C_lip C_row)
    {k j : ℤ} (hkj : k ≤ j) {g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg₁ : MemLp g₁ 2 ν) (hg₂ : MemLp g₂ 2 ν) :
    |∫ z, cancelledOpAdj d ψ Γ ν k g₁ z * cancelledOpAdj d ψ Γ ν j g₂ z ∂ν| ≤
      (C_row * C_lip * R₀ * c₂ * (2 * R₀) ^ d) * (2 : ℝ) ^ (-(j - k)) *
        Real.sqrt (∫ x, g₁ x ^ 2 ∂ν) * Real.sqrt (∫ y, g₂ y ^ 2 ∂ν) := by
  set C_M : ℝ := C_row * C_lip * R₀
  set C_ao : ℝ := C_M * c₂ * (2 * R₀) ^ d
  have hR₀ := hB.hR₀_pos
  have hCK := hB.hCK_pos
  have hClip := hB.hClip_pos
  have hCrow := hB.hCrow_pos
  have hCM_pos : 0 < C_M := by positivity
  have hCao_pos : 0 < C_ao := by positivity
  have hM_meas : Measurable (Function.uncurry (crossKernel d ψ Γ ν k j)) := by
    have h3 : Measurable (fun p :
        (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) ↦
        cancelledKernel d ψ Γ ν k p.1.1 p.2 * cancelledKernel d ψ Γ ν j p.1.2 p.2) :=
      ((hB.hmeas k).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((hB.hmeas j).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact h3.stronglyMeasurable.integral_prod_right'.measurable
  have hM_supp : ∀ x y : EuclideanSpace ℝ (Fin N),
      2 * R₀ * (2 : ℝ) ^ j ≤ ‖x - y‖ →
        crossKernel d ψ Γ ν k j x y = 0 := fun x y hxy ↦ by
    dsimp only [crossKernel]
    have hzero : ∀ z : EuclideanSpace ℝ (Fin N),
        cancelledKernel d ψ Γ ν k x z * cancelledKernel d ψ Γ ν j y z = 0 := fun z ↦ by
      by_cases h1 : R₀ * (2 : ℝ) ^ k ≤ ‖x - z‖
      · rw [hB.hsupp k x z h1, zero_mul]
      · push Not at h1
        have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkj
        have h2 : R₀ * (2 : ℝ) ^ j ≤ ‖y - z‖ := by
          have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
            simpa [norm_sub_rev y z] using norm_sub_le_norm_sub_add_norm_sub x z y
          nlinarith
        rw [hB.hsupp j y z h2, mul_zero]
    simp [hzero]
  have hM_row : ∀ x ∈ Γ, ∫⁻ y, ENNReal.ofReal |crossKernel d ψ Γ ν k j x y| ∂ν ≤
      ENNReal.ofReal (C_ao * (2 : ℝ) ^ (-(j - k))) := fun x hx ↦ by
    calc ∫⁻ y, ENNReal.ofReal |crossKernel d ψ Γ ν k j x y| ∂ν
        ≤ ∫⁻ _ in Metric.closedBall x (2 * R₀ * (2 : ℝ) ^ j),
            ENNReal.ofReal (C_M * (2 : ℝ) ^ (-(j - k)) * ((2 : ℝ) ^ (-j)) ^ d) ∂ν := by
          rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ Metric.closedBall x (2 * R₀ * (2 : ℝ) ^ j)
          · rw [Set.indicator_of_mem hy]
            exact ENNReal.ofReal_le_ofReal (abs_crossKernel_le hB k j hx y)
          · rw [Set.indicator_of_notMem hy]
            have hgt : 2 * R₀ * (2 : ℝ) ^ j < ‖x - y‖ := by
              rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy; exact hy
            rw [hM_supp x y hgt.le, abs_zero, ENNReal.ofReal_zero]
      _ = ENNReal.ofReal (C_M * (2 : ℝ) ^ (-(j - k)) * ((2 : ℝ) ^ (-j)) ^ d) *
            ν (Metric.closedBall x (2 * R₀ * (2 : ℝ) ^ j)) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (C_M * (2 : ℝ) ^ (-(j - k)) * ((2 : ℝ) ^ (-j)) ^ d) *
            ENNReal.ofReal (c₂ * (2 * R₀ * (2 : ℝ) ^ j) ^ d) :=
          mul_le_mul_right (hν_upper x hx _ (by positivity)) _
      _ = ENNReal.ofReal (C_ao * (2 : ℝ) ^ (-(j - k))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_pow, zpow_neg (2 : ℝ) j, inv_pow]
          dsimp [C_ao]; field_simp [show ((2 : ℝ) ^ j) ^ d ≠ 0 by positivity]
  have hM_col : ∀ y ∈ Γ, ∫⁻ x, ENNReal.ofReal |crossKernel d ψ Γ ν k j x y| ∂ν ≤
      ENNReal.ofReal (C_ao * (2 : ℝ) ^ (-(j - k))) := fun y hy ↦ by
    calc ∫⁻ x, ENNReal.ofReal |crossKernel d ψ Γ ν k j x y| ∂ν
        ≤ ∫⁻ _ in Metric.closedBall y (2 * R₀ * (2 : ℝ) ^ j),
            ENNReal.ofReal (C_M * (2 : ℝ) ^ (-(j - k)) * ((2 : ℝ) ^ (-j)) ^ d) ∂ν := by
          rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ Metric.closedBall y (2 * R₀ * (2 : ℝ) ^ j)
          · rw [Set.indicator_of_mem hx]
            by_cases hxΓ : x ∈ Γ
            · exact ENNReal.ofReal_le_ofReal (abs_crossKernel_le hB k j hxΓ y)
            · have hM0 : crossKernel d ψ Γ ν k j x y = 0 := by
                dsimp only [crossKernel, cancelledKernel]
                simp [Set.indicator_of_notMem hxΓ]
              rw [hM0, abs_zero, ENNReal.ofReal_zero]; exact bot_le
          · rw [Set.indicator_of_notMem hx]
            have hgt : 2 * R₀ * (2 : ℝ) ^ j < ‖x - y‖ := by
              rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx; exact hx
            rw [hM_supp x y hgt.le, abs_zero, ENNReal.ofReal_zero]
      _ = ENNReal.ofReal (C_M * (2 : ℝ) ^ (-(j - k)) * ((2 : ℝ) ^ (-j)) ^ d) *
            ν (Metric.closedBall y (2 * R₀ * (2 : ℝ) ^ j)) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (C_M * (2 : ℝ) ^ (-(j - k)) * ((2 : ℝ) ^ (-j)) ^ d) *
            ENNReal.ofReal (c₂ * (2 * R₀ * (2 : ℝ) ^ j) ^ d) :=
          mul_le_mul_right (hν_upper y hy _ (by positivity)) _
      _ = ENNReal.ofReal (C_ao * (2 : ℝ) ^ (-(j - k))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_pow, zpow_neg (2 : ℝ) j, inv_pow]
          dsimp [C_ao]; field_simp [show ((2 : ℝ) ^ j) ^ d ≠ 0 by positivity]
  let m₂ := hg₂.aestronglyMeasurable.mk g₂
  have hm₂_m : Measurable m₂ := hg₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hm₂_ae : g₂ =ᵐ[ν] m₂ := hg₂.aestronglyMeasurable.ae_eq_mk
  have hm₂_memLp : MemLp m₂ 2 ν := hg₂.ae_eq hm₂_ae
  have hswap1 :
      ∫ z, cancelledOpAdj d ψ Γ ν k g₁ z * cancelledOpAdj d ψ Γ ν j g₂ z ∂ν =
      ∫ x, g₁ x * cancelledOp d ψ Γ ν k (cancelledOpAdj d ψ Γ ν j g₂) x ∂ν := by
    have h := integral_cancelledOp_mul_eq hν_supp hB k
      (memLp_cancelledOpAdj hν_supp hB j hg₂) hg₁
    have hL : ∫ x, cancelledOp d ψ Γ ν k (cancelledOpAdj d ψ Γ ν j g₂) x * g₁ x ∂ν =
        ∫ x, g₁ x * cancelledOp d ψ Γ ν k (cancelledOpAdj d ψ Γ ν j g₂) x ∂ν :=
      integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    have hR : ∫ z, cancelledOpAdj d ψ Γ ν j g₂ z * cancelledOpAdj d ψ Γ ν k g₁ z ∂ν =
        ∫ z, cancelledOpAdj d ψ Γ ν k g₁ z * cancelledOpAdj d ψ Γ ν j g₂ z ∂ν :=
      integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _)
    linarith
  have hswap2 : ∀ x ∈ Γ,
      cancelledOp d ψ Γ ν k (cancelledOpAdj d ψ Γ ν j g₂) x =
        ∫ y, crossKernel d ψ Γ ν k j x y * m₂ y ∂ν := fun x hx ↦ by
    have hprod_int : Integrable (Function.uncurry fun z y ↦
        cancelledKernel d ψ Γ ν k x z *
          (cancelledKernel d ψ Γ ν j y z * m₂ y)) (ν.prod ν) := by
      have hmeas : Measurable (Function.uncurry fun z y ↦
          cancelledKernel d ψ Γ ν k x z * (cancelledKernel d ψ Γ ν j y z * m₂ y)) :=
        (((hB.hmeas k).comp measurable_prodMk_left).comp measurable_fst).mul
          ((((hB.hmeas j).comp measurable_swap)).mul (hm₂_m.comp measurable_snd))
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm.aemeasurable]
      have hK_sq :
          ∫⁻ z, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| ^ (2 : ℝ) ∂ν < ⊤ := by
        calc ∫⁻ z, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| ^ (2 : ℝ) ∂ν
            ≤ ∫⁻ z, ENNReal.ofReal (C_K * ((2 : ℝ) ^ (-k)) ^ d) *
                ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| ∂ν := by
              refine lintegral_mono fun z ↦ ?_
              rw [ENNReal.rpow_two, sq]
              exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hB.hbound k x z)) _
          _ = ENNReal.ofReal (C_K * ((2 : ℝ) ^ (-k)) ^ d) *
                ∫⁻ z, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| ∂ν :=
              lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
                (continuous_abs.measurable.comp ((hB.hmeas k).comp measurable_prodMk_left)))
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              ((hB.hrow k x hx).trans_lt ENNReal.ofReal_lt_top)
      have hS_sq : ∫⁻ z, (∫⁻ y, ENNReal.ofReal |cancelledKernel d ψ Γ ν j y z| *
          ENNReal.ofReal |m₂ y| ∂ν) ^ (2 : ℝ) ∂ν < ⊤ := by
        have hsch := TauCeti.lintegral_rpow_lintegral_mul_le (p := (2 : ℝ))
          (k := fun z y ↦ ENNReal.ofReal |cancelledKernel d ψ Γ ν j y z|)
          (g := fun y ↦ ENNReal.ofReal |m₂ y|)
          ((ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp ((hB.hmeas j).comp measurable_swap))).aemeasurable)
          ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm₂_m)).aemeasurable)
          (by norm_num)
          (by
            filter_upwards [measure_mono_null (Set.Subset.refl Γᶜ) hν_supp] with z hz
            exact hB.hcol j z hz)
          (by
            filter_upwards [measure_mono_null (Set.Subset.refl Γᶜ) hν_supp] with y hy
            exact hB.hrow j y hy)
        refine hsch.trans_lt ?_
        have h1 : ∫⁻ y, ENNReal.ofReal |m₂ y| ^ (2 : ℝ) ∂ν < ⊤ := by
          have heq : (fun y ↦ ENNReal.ofReal |m₂ y| ^ (2 : ℝ)) =
              fun y ↦ ENNReal.ofReal (m₂ y ^ 2) := by
            ext y; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
          rw [heq, lintegral_ofReal_sq_eq_ofReal_integral_sq hm₂_memLp]
          exact ENNReal.ofReal_lt_top
        exact ENNReal.mul_lt_top
          (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
            ENNReal.ofReal_ne_top).lt_top h1
      have hpt : ∀ z, ∫⁻ y, ‖cancelledKernel d ψ Γ ν k x z *
          (cancelledKernel d ψ Γ ν j y z * m₂ y)‖ₑ ∂ν ≤
          ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| ^ (2 : ℝ) +
            (∫⁻ y, ENNReal.ofReal |cancelledKernel d ψ Γ ν j y z| *
              ENNReal.ofReal |m₂ y| ∂ν) ^ (2 : ℝ) := fun z ↦ by
        have hrw : (fun y ↦ ‖cancelledKernel d ψ Γ ν k x z *
              (cancelledKernel d ψ Γ ν j y z * m₂ y)‖ₑ) =
            fun y ↦ ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| *
              (ENNReal.ofReal |cancelledKernel d ψ Γ ν j y z| * ENNReal.ofReal |m₂ y|) := by
          ext y; rw [eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal_abs,
            Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        have hm_y : Measurable (fun y ↦
            ENNReal.ofReal |cancelledKernel d ψ Γ ν j y z| * ENNReal.ofReal |m₂ y|) :=
          (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp
              (((hB.hmeas j).comp measurable_swap).comp measurable_prodMk_left))).mul
            (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm₂_m))
        rw [hrw, lintegral_const_mul _ hm_y]
        set a := ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z|
        set c := ∫⁻ y, ENNReal.ofReal |cancelledKernel d ψ Γ ν j y z| *
          ENNReal.ofReal |m₂ y| ∂ν
        rcases le_total a c with hac | hca
        · calc a * c ≤ c * c := mul_le_mul_left hac c
            _ = c ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
            _ ≤ a ^ (2 : ℝ) + c ^ (2 : ℝ) := le_add_self
        · calc a * c ≤ a * a := mul_le_mul_right hca a
            _ = a ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
            _ ≤ a ^ (2 : ℝ) + c ^ (2 : ℝ) := le_self_add
      calc ∫⁻ z, ∫⁻ y, ‖cancelledKernel d ψ Γ ν k x z *
            (cancelledKernel d ψ Γ ν j y z * m₂ y)‖ₑ ∂ν ∂ν
          ≤ ∫⁻ z, (ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| ^ (2 : ℝ) +
              (∫⁻ y, ENNReal.ofReal |cancelledKernel d ψ Γ ν j y z| *
                ENNReal.ofReal |m₂ y| ∂ν) ^ (2 : ℝ)) ∂ν := lintegral_mono hpt
        _ = (∫⁻ z, ENNReal.ofReal |cancelledKernel d ψ Γ ν k x z| ^ (2 : ℝ) ∂ν) +
              ∫⁻ z, (∫⁻ y, ENNReal.ofReal |cancelledKernel d ψ Γ ν j y z| *
                ENNReal.ofReal |m₂ y| ∂ν) ^ (2 : ℝ) ∂ν :=
            lintegral_add_left ((ENNReal.measurable_ofReal.comp
              (continuous_abs.measurable.comp
                ((hB.hmeas k).comp measurable_prodMk_left))).pow_const 2) _
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hK_sq, hS_sq⟩
    calc cancelledOp d ψ Γ ν k (cancelledOpAdj d ψ Γ ν j g₂) x
        = ∫ z, ∫ y, cancelledKernel d ψ Γ ν k x z *
            (cancelledKernel d ψ Γ ν j y z * m₂ y) ∂ν ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only [cancelledOpAdj]; rw [← integral_const_mul]
          exact integral_congr_ae (hm₂_ae.mono fun y hy ↦ by dsimp only; rw [hy])
      _ = ∫ y, ∫ z, cancelledKernel d ψ Γ ν k x z *
            (cancelledKernel d ψ Γ ν j y z * m₂ y) ∂ν ∂ν :=
          integral_integral_swap hprod_int
      _ = ∫ y, crossKernel d ψ Γ ν k j x y * m₂ y ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only [crossKernel]; rw [← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  let T_M : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ ∫ y, crossKernel d ψ Γ ν k j x y * m₂ y ∂ν
  have hTM_ae : cancelledOp d ψ Γ ν k (cancelledOpAdj d ψ Γ ν j g₂) =ᵐ[ν] T_M := by
    filter_upwards [measure_mono_null (Set.Subset.refl Γᶜ) hν_supp] with x hx
    exact hswap2 x hx
  have hTM_memLp : MemLp T_M 2 ν :=
    (memLp_cancelledOp hν_supp hB k (memLp_cancelledOpAdj hν_supp hB j hg₂)).ae_eq hTM_ae
  have hTM_sq : ∫ x, T_M x ^ 2 ∂ν ≤
      (C_ao * (2 : ℝ) ^ (-(j - k))) ^ 2 * ∫ y, g₂ y ^ 2 ∂ν := by
    have hsch := TauCeti.lintegral_rpow_lintegral_mul_le (p := (2 : ℝ))
      (k := fun x y ↦ ENNReal.ofReal |crossKernel d ψ Γ ν k j x y|)
      (g := fun y ↦ ENNReal.ofReal |m₂ y|)
      ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hM_meas)).aemeasurable)
      ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm₂_m)).aemeasurable)
      (by norm_num)
      (by
        filter_upwards [measure_mono_null (Set.Subset.refl Γᶜ) hν_supp] with x hx
        exact hM_row x hx)
      (by
        filter_upwards [measure_mono_null (Set.Subset.refl Γᶜ) hν_supp] with y hy
        exact hM_col y hy)
    have h1 : ENNReal.ofReal (∫ x, T_M x ^ 2 ∂ν) ≤
        ENNReal.ofReal ((C_ao * (2 : ℝ) ^ (-(j - k))) ^ 2 * ∫ y, g₂ y ^ 2 ∂ν) := by
      rw [← lintegral_ofReal_sq_eq_ofReal_integral_sq hTM_memLp]
      have hle1 : ∫⁻ x, ENNReal.ofReal (T_M x ^ 2) ∂ν ≤
          ∫⁻ x, (∫⁻ y, ENNReal.ofReal |crossKernel d ψ Γ ν k j x y| *
            ENNReal.ofReal |m₂ y| ∂ν) ^ (2 : ℝ) ∂ν := by
        refine lintegral_mono fun x ↦ ?_
        have ha : ENNReal.ofReal |T_M x| ≤
            ∫⁻ y, ENNReal.ofReal |crossKernel d ψ Γ ν k j x y| *
              ENNReal.ofReal |m₂ y| ∂ν := by
          calc ENNReal.ofReal |T_M x|
              ≤ ∫⁻ y, ‖crossKernel d ψ Γ ν k j x y * m₂ y‖ₑ ∂ν := by
                rw [← Real.eNorm_eq_ofReal_abs]; exact eNorm_integral_le_lintegral_eNorm _
            _ = ∫⁻ y, ENNReal.ofReal |crossKernel d ψ Γ ν k j x y| *
                  ENNReal.ofReal |m₂ y| ∂ν := by
                refine lintegral_congr fun y ↦ ?_
                rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        calc ENNReal.ofReal (T_M x ^ 2)
            = (ENNReal.ofReal |T_M x|) ^ (2 : ℝ) := by
              rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
          _ ≤ _ := ENNReal.rpow_le_rpow ha (by norm_num)
      refine (hle1.trans hsch).trans_eq ?_
      have hm₂_sq_eq : ∫⁻ y, ENNReal.ofReal |m₂ y| ^ (2 : ℝ) ∂ν =
          ENNReal.ofReal (∫ y, g₂ y ^ 2 ∂ν) := by
        have heq : (fun y ↦ ENNReal.ofReal |m₂ y| ^ (2 : ℝ)) =
            fun y ↦ ENNReal.ofReal (m₂ y ^ 2) := by
          ext y; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        rw [heq, lintegral_ofReal_sq_eq_ofReal_integral_sq hm₂_memLp]
        congr 1; exact integral_congr_ae (hm₂_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy])
      rw [hm₂_sq_eq, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one,
        ← ENNReal.ofReal_mul (by positivity), ← sq, ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))).mp h1
  have hTM_mul :
      ∫ x, g₁ x * cancelledOp d ψ Γ ν k (cancelledOpAdj d ψ Γ ν j g₂) x ∂ν =
      ∫ x, g₁ x * T_M x ∂ν :=
    integral_congr_ae (hTM_ae.mono fun x hx ↦ congr_arg (g₁ x * ·) hx)
  rw [hswap1, hTM_mul]
  calc |∫ x, g₁ x * T_M x ∂ν|
      ≤ Real.sqrt (∫ x, g₁ x ^ 2 ∂ν) * Real.sqrt (∫ x, T_M x ^ 2 ∂ν) :=
        abs_integral_mul_le_sqrt_mul_sqrt hg₁ hTM_memLp
    _ ≤ Real.sqrt (∫ x, g₁ x ^ 2 ∂ν) *
          Real.sqrt ((C_ao * (2 : ℝ) ^ (-(j - k))) ^ 2 * ∫ y, g₂ y ^ 2 ∂ν) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTM_sq) (Real.sqrt_nonneg _)
    _ = C_ao * (2 : ℝ) ^ (-(j - k)) *
          Real.sqrt (∫ x, g₁ x ^ 2 ∂ν) * Real.sqrt (∫ y, g₂ y ^ 2 ∂ν) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring

/-- Finite-scale cancellation bound via $L^2$ duality and almost-orthogonality. -/
private theorem cancelledOp_finset_sum_le {d N : ℕ} {c₂ R₀ C_K C_lip C_row : ℝ}
    (hc₂ : 0 < c₂) {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    {Γ : Set (EuclideanSpace ℝ (Fin N))}
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [SigmaFinite ν]
    (hν_supp : ν Γᶜ = 0)
    (hν_upper : ∀ x ∈ Γ, ∀ r > 0,
      ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ d))
    (hB : CancelledKernelBounds (d := d) ψ Γ ν R₀ C_K C_lip C_row)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : MemLp f 2 ν) (S : Finset ℤ) :
    ∑ k ∈ S, ∫⁻ x, ENNReal.ofReal (cancelledOp d ψ Γ ν k f x ^ 2) ∂ν ≤
      ENNReal.ofReal (3 * (C_row * C_lip * R₀ * c₂ * (2 * R₀) ^ d)) *
        ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ν := by
  set C_ao : ℝ := C_row * C_lip * R₀ * c₂ * (2 * R₀) ^ d
  set C_canc : ℝ := 3 * C_ao
  have hR₀ := hB.hR₀_pos
  have hClip := hB.hClip_pos
  have hCrow := hB.hCrow_pos
  have hCao_pos : 0 < C_ao := by positivity
  have hCcanc_pos : 0 < C_canc := by positivity
  have hao : ∀ (k j : ℤ) (g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ),
      MemLp g₁ 2 ν → MemLp g₂ 2 ν →
      |∫ z, cancelledOpAdj d ψ Γ ν k g₁ z * cancelledOpAdj d ψ Γ ν j g₂ z ∂ν| ≤
        C_ao * (2 : ℝ) ^ (-|j - k|) *
          Real.sqrt (∫ x, g₁ x ^ 2 ∂ν) * Real.sqrt (∫ y, g₂ y ^ 2 ∂ν) := by
    intro k j g₁ g₂ hg₁ hg₂
    rcases le_total k j with hkj | hjk
    · rw [abs_of_nonneg (sub_nonneg.mpr hkj)]
      exact abs_integral_cancelledOpAdj_mul_le_of_le hc₂ hν_supp hν_upper hB hkj hg₁ hg₂
    · have habs : |j - k| = k - j := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hjk)]
      rw [habs]
      have hcomm :
          ∫ z, cancelledOpAdj d ψ Γ ν k g₁ z * cancelledOpAdj d ψ Γ ν j g₂ z ∂ν =
          ∫ z, cancelledOpAdj d ψ Γ ν j g₂ z * cancelledOpAdj d ψ Γ ν k g₁ z ∂ν :=
        integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _)
      rw [hcomm]
      have h := abs_integral_cancelledOpAdj_mul_le_of_le hc₂ hν_supp hν_upper hB hjk hg₂ hg₁
      linarith
  set L : ℝ := ∑ k ∈ S, ∫ x, cancelledOp d ψ Γ ν k f x ^ 2 ∂ν
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hL_eq : ∑ k ∈ S, ∫⁻ x, ENNReal.ofReal (cancelledOp d ψ Γ ν k f x ^ 2) ∂ν =
      ENNReal.ofReal L := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun k _ ↦
      lintegral_ofReal_sq_eq_ofReal_integral_sq (memLp_cancelledOp hν_supp hB k hf)
  rw [hL_eq, lintegral_ofReal_sq_eq_ofReal_integral_sq hf, ← ENNReal.ofReal_mul hCcanc_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  let g : ℤ → EuclideanSpace ℝ (Fin N) → ℝ := fun k ↦ cancelledOp d ψ Γ ν k f
  have hg_mem : ∀ k : ℤ, MemLp (g k) 2 ν := fun k ↦ memLp_cancelledOp hν_supp hB k hf
  have hQa_mem : ∀ k : ℤ, MemLp (cancelledOpAdj d ψ Γ ν k (g k)) 2 ν := fun k ↦
    memLp_cancelledOpAdj hν_supp hB k (hg_mem k)
  let H : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun z ↦ ∑ k ∈ S, cancelledOpAdj d ψ Γ ν k (g k) z
  have hH_mem : MemLp H 2 ν :=
    memLp_finsetSum S fun k _ ↦ hQa_mem k
  have hL_inner : L = ∫ z, f z * H z ∂ν := by
    have h1 : ∀ k ∈ S, ∫ x, cancelledOp d ψ Γ ν k f x ^ 2 ∂ν =
        ∫ z, f z * cancelledOpAdj d ψ Γ ν k (g k) z ∂ν := fun k _ ↦ by
      have heq : (fun x ↦ cancelledOp d ψ Γ ν k f x ^ 2) =
          fun x ↦ cancelledOp d ψ Γ ν k f x * g k x := by ext x; simp [g, sq]
      rw [heq]; exact integral_cancelledOp_mul_eq hν_supp hB k hf (hg_mem k)
    calc L = ∑ k ∈ S, ∫ z, f z * cancelledOpAdj d ψ Γ ν k (g k) z ∂ν :=
            Finset.sum_congr rfl h1
      _ = ∫ z, ∑ k ∈ S, f z * cancelledOpAdj d ψ Γ ν k (g k) z ∂ν :=
          (integral_finsetSum S fun k _ ↦ hf.integrable_mul (hQa_mem k)).symm
      _ = ∫ z, f z * H z ∂ν :=
          integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [H]; rw [← Finset.mul_sum])
  have hH_sq : ∫ z, H z ^ 2 ∂ν ≤ C_canc * L := by
    have hexp : ∀ z, H z ^ 2 = ∑ k ∈ S, ∑ j ∈ S,
        cancelledOpAdj d ψ Γ ν k (g k) z * cancelledOpAdj d ψ Γ ν j (g j) z := fun z ↦ by
      dsimp [H]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
    have hint_pair : ∀ k ∈ S, ∀ j ∈ S,
        Integrable (fun z ↦ cancelledOpAdj d ψ Γ ν k (g k) z *
          cancelledOpAdj d ψ Γ ν j (g j) z) ν :=
      fun k _ j _ ↦ (hQa_mem k).integrable_mul (hQa_mem j)
    calc ∫ z, H z ^ 2 ∂ν
        = ∫ z, ∑ k ∈ S, ∑ j ∈ S,
            cancelledOpAdj d ψ Γ ν k (g k) z * cancelledOpAdj d ψ Γ ν j (g j) z ∂ν :=
          integral_congr_ae (ae_of_all _ hexp)
      _ = ∑ k ∈ S, ∫ z, ∑ j ∈ S,
            cancelledOpAdj d ψ Γ ν k (g k) z * cancelledOpAdj d ψ Γ ν j (g j) z ∂ν :=
          integral_finsetSum S fun k hk ↦
            integrable_finsetSum S fun j hj ↦ hint_pair k hk j hj
      _ = ∑ k ∈ S, ∑ j ∈ S, ∫ z,
            cancelledOpAdj d ψ Γ ν k (g k) z * cancelledOpAdj d ψ Γ ν j (g j) z ∂ν :=
          Finset.sum_congr rfl fun k hk ↦
            integral_finsetSum S fun j hj ↦ hint_pair k hk j hj
      _ ≤ ∑ k ∈ S, ∑ j ∈ S, C_ao * (2 : ℝ) ^ (-|j - k|) *
            Real.sqrt (∫ x, g k x ^ 2 ∂ν) * Real.sqrt (∫ y, g j y ^ 2 ∂ν) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦
            (le_abs_self _).trans (hao k j (g k) (g j) (hg_mem k) (hg_mem j))
      _ ≤ ∑ k ∈ S, ∑ j ∈ S, (C_ao / 2) * (2 : ℝ) ^ (-|j - k|) *
            ((∫ x, g k x ^ 2 ∂ν) + (∫ y, g j y ^ 2 ∂ν)) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          set ak := Real.sqrt (∫ x, g k x ^ 2 ∂ν)
          set aj := Real.sqrt (∫ y, g j y ^ 2 ∂ν)
          have hak : ak ^ 2 = ∫ x, g k x ^ 2 ∂ν :=
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
          have haj : aj ^ 2 = ∫ y, g j y ^ 2 ∂ν :=
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
          have hamgm : 2 * (ak * aj) ≤ ak ^ 2 + aj ^ 2 := by nlinarith [sq_nonneg (ak - aj)]
          have hcoeff : 0 ≤ C_ao * (2 : ℝ) ^ (-|j - k|) := by positivity
          rw [← hak, ← haj]; nlinarith
      _ = (C_ao / 2) *
            ∑ k ∈ S, (∫ x, g k x ^ 2 ∂ν) * (∑ j ∈ S, (2 : ℝ) ^ (-|j - k|)) +
          (C_ao / 2) *
            ∑ j ∈ S, (∫ y, g j y ^ 2 ∂ν) * (∑ k ∈ S, (2 : ℝ) ^ (-|k - j|)) := by
          have h1 : ∀ k ∈ S, ∑ j ∈ S, (C_ao / 2) * (2 : ℝ) ^ (-|j - k|) *
                ((∫ x, g k x ^ 2 ∂ν) + (∫ y, g j y ^ 2 ∂ν)) =
              (C_ao / 2) * ((∫ x, g k x ^ 2 ∂ν) * ∑ j ∈ S, (2 : ℝ) ^ (-|j - k|)) +
              (C_ao / 2) *
                ∑ j ∈ S, (2 : ℝ) ^ (-|j - k|) * (∫ y, g j y ^ 2 ∂ν) := fun k _ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, Finset.sum_comm]
          congr 2
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [abs_sub_comm]; ring
      _ ≤ (C_ao / 2) * (3 * L) + (C_ao / 2) * (3 * L) := by
          have hb1 : ∑ k ∈ S,
              (∫ x, g k x ^ 2 ∂ν) * (∑ j ∈ S, (2 : ℝ) ^ (-|j - k|)) ≤ 3 * L := by
            calc ∑ k ∈ S, (∫ x, g k x ^ 2 ∂ν) * (∑ j ∈ S, (2 : ℝ) ^ (-|j - k|))
                ≤ ∑ k ∈ S, (∫ x, g k x ^ 2 ∂ν) * 3 :=
                  Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                    (sum_two_zpow_neg_abs_sub_le_three S k) (integral_nonneg fun _ ↦ sq_nonneg _)
              _ = 3 * L := by rw [← Finset.sum_mul, mul_comm]
          nlinarith
      _ = C_canc * L := by dsimp [C_canc]; ring
  have hL_sq : L ^ 2 ≤ (∫ y, f y ^ 2 ∂ν) * (C_canc * L) := by
    have hcs : L ≤ Real.sqrt (∫ y, f y ^ 2 ∂ν) * Real.sqrt (∫ z, H z ^ 2 ∂ν) := by
      rw [hL_inner]; exact (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hf hH_mem)
    have h1 : L ^ 2 ≤ (Real.sqrt (∫ y, f y ^ 2 ∂ν) * Real.sqrt (∫ z, H z ^ 2 ∂ν)) ^ 2 :=
      pow_le_pow_left₀ hL_nn hcs 2
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hH_sq (integral_nonneg fun _ ↦ sq_nonneg _))
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · rw [← hL0]; exact mul_nonneg hCcanc_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)
  · nlinarith

end CancelledHelpers

section T1Main

/-- **standard Lean axioms Discrete $T(1)$ Square-Function Theorem for Ahlfors–David Regular
Measures.**
Let $c_1, c_2, C_{\mathrm{Carl}} > 0$, and let $\psi : \mathbb{R}^N \to \mathbb{R}$ be a smooth
compactly supported odd wavelet kernel. There exists $C_{T(1)} > 0$ depending only on
$(d, N, c_1, c_2, C_{\mathrm{Carl}}, \psi)$ such that for every measurable
$\Gamma \subseteq \mathbb{R}^N$ and measure $\nu$ with $\nu(\Gamma^c) = 0$, global
$(d, c_1, c_2)$-ADR bounds on $\Gamma$, and the Carleson packing condition for `waveletAvg d ψ ν`,
every $f \in L^2(\nu)$ satisfies
$$\sum_{k \in \mathbb{Z}} \int \Bigl(\int \psi_{d,k}(x - y) f(y) \, d\nu(y)\Bigr)^2 d\nu(x)
  \le C_{T(1)} \int f(y)^2 \, d\nu(y).$$ -/
theorem squareFunction_T1_bound {d N : ℕ}
    {c₁ c₂ C_Carl : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCarl : 0 < C_Carl)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) :
    ∃ C_T1 : ℝ, 0 < C_T1 ∧
      ∀ ⦃Γ : Set (EuclideanSpace ℝ (Fin N))⦄
        ⦃ν : Measure (EuclideanSpace ℝ (Fin N))⦄,
        MeasurableSet Γ → ν Γᶜ = 0 →
        (∀ x ∈ Γ, ∀ r > 0, ENNReal.ofReal (c₁ * r ^ d) ≤ ν (Metric.ball x r)) →
        (∀ x ∈ Γ, ∀ r > 0,
          ν (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ d)) →
        (∀ x ∈ Γ, ∀ r > 0,
          (∑' k : ℤ, if (2 : ℝ) ^ k < r then
            ∫⁻ y in Metric.ball x r, ENNReal.ofReal (waveletAvg d ψ ν k y ^ 2) ∂ν
            else 0) ≤ ENNReal.ofReal (C_Carl * r ^ d)) →
        ∀ ⦃f : EuclideanSpace ℝ (Fin N) → ℝ⦄, MemLp f 2 ν →
          (∑' k : ℤ, ∫⁻ x,
            ENNReal.ofReal ((∫ y, dyadicScaledKernel d ψ k (x - y) * f y ∂ν) ^ 2) ∂ν) ≤
          ENNReal.ofReal C_T1 * ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ν := by
  obtain ⟨R_ψ, M_ψ, L_ψ, hR_ge, hM_ge, hL_ge, hψ_supp, hψ_sup, hψ_lip⟩ :=
    hψ.exists_support_sup_lip_bounds
  have hR_pos : 0 < R_ψ := by linarith
  have hM_pos : 0 < M_ψ := by linarith
  have hL_pos : 0 < L_ψ := by linarith
  obtain ⟨C_para, hCpara_pos, hpara⟩ := tentParaproduct_bound (d := d) hc₁ hc₂ hCarl hψ
  let R₀ : ℝ := max R_ψ 2
  let B_sup : ℝ := M_ψ * c₂ * R_ψ ^ d
  let C_K : ℝ := M_ψ + 2 * B_sup * c₁⁻¹
  let C_lip : ℝ := L_ψ + B_sup * c₁⁻¹
  let C_row : ℝ := C_K * c₂ * R₀ ^ d
  let C_canc : ℝ := 3 * (C_row * C_lip * R₀ * c₂ * (2 * R₀) ^ d)
  let C_T1 : ℝ := 2 * C_canc + 2 * C_para + 1
  have hCcanc_pos : 0 < C_canc := by dsimp [C_canc, C_row, C_lip, C_K, B_sup, R₀]; positivity
  refine ⟨C_T1, by positivity,
    fun Γ ν hΓ_meas hν_supp hν_lower hν_upper hν_carl f hf ↦ ?_⟩
  have hloc : IsLocallyFiniteMeasure ν := ⟨fun x ↦ ⟨Metric.closedBall x 1,
    Metric.closedBall_mem_nhds x zero_lt_one,
    (measure_closedBall_le_everywhere hν_supp hν_upper x zero_lt_one).trans_lt
      ENNReal.ofReal_lt_top⟩⟩
  have hsf : SigmaFinite ν := inferInstance
  have hB : CancelledKernelBounds (d := d) ψ Γ ν R₀ C_K C_lip C_row :=
    mk_cancelledKernelBounds hc₁ hc₂ hR_pos hM_pos hL_pos hψ hψ_supp hψ_sup hψ_lip
      hΓ_meas hν_supp hν_lower hν_upper
  have hpartA : (∑' k : ℤ, ∫⁻ x,
      ENNReal.ofReal ((waveletAvg d ψ ν k x * tentAvg d Γ ν k f x) ^ 2) ∂ν) ≤
      ENNReal.ofReal C_para * ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ν :=
    hpara hΓ_meas hν_supp hν_lower hν_upper hν_carl hf
  have hpartB :
      (∑' k : ℤ, ∫⁻ x, ENNReal.ofReal (cancelledOp d ψ Γ ν k f x ^ 2) ∂ν) ≤
      ENNReal.ofReal C_canc * ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ν := by
    rw [tsum_eq_iSup_sum]
    exact iSup_le fun S ↦ cancelledOp_finset_sum_le hc₂ hν_supp hν_upper hB hf S
  have hψk_cont : ∀ k : ℤ, Continuous (dyadicScaledKernel d ψ k) := fun k ↦
    continuous_const.mul (hψ.contDiff.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-k))))
  have hQ_split : ∀ (k : ℤ), ∀ x ∈ Γ,
      (∫ y, dyadicScaledKernel d ψ k (x - y) * f y ∂ν) =
        cancelledOp d ψ Γ ν k f x + waveletAvg d ψ ν k x * tentAvg d Γ ν k f x := by
    intro k x hx
    have hψ_mem2 : MemLp (fun y ↦ dyadicScaledKernel d ψ k (x - y)) 2 ν := by
      refine memLp_two_of_lintegral_ofReal_sq_lt_top
        (((hψk_cont k).comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
      calc ∫⁻ y, ENNReal.ofReal (dyadicScaledKernel d ψ k (x - y) ^ 2) ∂ν
          ≤ ∫⁻ _ in Metric.closedBall x (R_ψ * (2 : ℝ) ^ k),
              ENNReal.ofReal ((M_ψ * ((2 : ℝ) ^ (-k)) ^ d) ^ 2) ∂ν := by
            rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
            refine lintegral_mono fun y ↦ ?_
            by_cases hy : y ∈ Metric.closedBall x (R_ψ * (2 : ℝ) ^ k)
            · rw [Set.indicator_of_mem hy]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← sq_abs]
              have hsup :
                  |dyadicScaledKernel d ψ k (x - y)| ≤ M_ψ * ((2 : ℝ) ^ (-k)) ^ d := by
                rw [dyadicScaledKernel_apply, abs_mul, abs_of_nonneg (by positivity), mul_comm]
                exact mul_le_mul_of_nonneg_right (hψ_sup _) (by positivity)
              exact pow_le_pow_left₀ (abs_nonneg _) hsup 2
            · rw [Set.indicator_of_notMem hy]
              have hgt : R_ψ * (2 : ℝ) ^ k < ‖x - y‖ := by
                rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy; exact hy
              have h1 : R_ψ ≤ ‖(2 : ℝ) ^ (-k) • (x - y)‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by positivity)]
                calc R_ψ = (2 : ℝ) ^ (-k) * (R_ψ * (2 : ℝ) ^ k) := by
                      rw [zpow_neg]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
                  _ ≤ (2 : ℝ) ^ (-k) * ‖x - y‖ :=
                      mul_le_mul_of_nonneg_left hgt.le (by positivity)
              rw [dyadicScaledKernel_apply, hψ_supp _ h1, mul_zero]; simp
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              ((hν_upper x hx _ (by positivity)).trans_lt ENNReal.ofReal_lt_top)
    have hφ_mem2 : MemLp (fun y ↦ dyadicTentKernel d k (x - y)) 2 ν := by
      refine memLp_two_of_lintegral_ofReal_sq_lt_top
        (((continuous_dyadicTentKernel d k).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
      calc ∫⁻ y, ENNReal.ofReal (dyadicTentKernel d k (x - y) ^ 2) ∂ν
          ≤ ∫⁻ _ in Metric.closedBall x (2 * (2 : ℝ) ^ k),
              ENNReal.ofReal ((2 * ((2 : ℝ) ^ (-k)) ^ d) ^ 2) ∂ν := by
            rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
            refine lintegral_mono fun y ↦ ?_
            by_cases hy : y ∈ Metric.closedBall x (2 * (2 : ℝ) ^ k)
            · rw [Set.indicator_of_mem hy]
              exact ENNReal.ofReal_le_ofReal
                (pow_le_pow_left₀ (dyadicTentKernel_nonneg d k _) (dyadicTentKernel_le d k _) 2)
            · rw [Set.indicator_of_notMem hy]
              have hgt : 2 * (2 : ℝ) ^ k < ‖x - y‖ := by
                rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy; exact hy
              rw [dyadicTentKernel_eq_zero_of_le_norm d k hgt.le]; simp
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              ((hν_upper x hx _ (by positivity)).trans_lt ENNReal.ofReal_lt_top)
    have hint1 : Integrable (fun y ↦ dyadicScaledKernel d ψ k (x - y) * f y) ν :=
      hψ_mem2.integrable_mul hf
    have hint2 : Integrable (fun y ↦ dyadicTentKernel d k (x - y) * f y) ν :=
      hφ_mem2.integrable_mul hf
    have htent : tentAvg d Γ ν k f x =
        (tentMass d ν k x)⁻¹ * ∫ y, dyadicTentKernel d k (x - y) * f y ∂ν := by
      change Γ.indicator
        (fun z ↦ (tentMass d ν k z)⁻¹ * ∫ y, dyadicTentKernel d k (z - y) * f y ∂ν) x = _
      exact Set.indicator_of_mem hx _
    dsimp only [cancelledOp, cancelledKernel]
    simp_rw [Set.indicator_of_mem hx]
    rw [htent]
    have hrw : (fun y ↦ (dyadicScaledKernel d ψ k (x - y) -
        waveletAvg d ψ ν k x * (tentMass d ν k x)⁻¹ * dyadicTentKernel d k (x - y)) * f y) =
        fun y ↦ dyadicScaledKernel d ψ k (x - y) * f y -
          (waveletAvg d ψ ν k x * (tentMass d ν k x)⁻¹) *
            (dyadicTentKernel d k (x - y) * f y) := by ext y; ring
    rw [hrw, integral_sub hint1 (hint2.const_mul _), integral_const_mul]
    ring
  have hmain : (∑' k : ℤ, ∫⁻ x,
      ENNReal.ofReal ((∫ y, dyadicScaledKernel d ψ k (x - y) * f y ∂ν) ^ 2) ∂ν) ≤
      (2 : ℝ≥0∞) *
        (∑' k : ℤ, ∫⁻ x, ENNReal.ofReal (cancelledOp d ψ Γ ν k f x ^ 2) ∂ν) +
      (2 : ℝ≥0∞) * (∑' k : ℤ, ∫⁻ x,
        ENNReal.ofReal ((waveletAvg d ψ ν k x * tentAvg d Γ ν k f x) ^ 2) ∂ν) := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun k ↦ ?_
    rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
      ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
      ← lintegral_add_left' ?_]
    · refine lintegral_mono_ae ?_
      filter_upwards [measure_mono_null (Set.Subset.refl Γᶜ) hν_supp] with x hx
      rw [hQ_split k x hx]
      have h2 :
          (cancelledOp d ψ Γ ν k f x + waveletAvg d ψ ν k x * tentAvg d Γ ν k f x) ^ 2 ≤
          2 * cancelledOp d ψ Γ ν k f x ^ 2 +
            2 * (waveletAvg d ψ ν k x * tentAvg d Γ ν k f x) ^ 2 := by
        nlinarith [sq_nonneg
          (cancelledOp d ψ Γ ν k f x - waveletAvg d ψ ν k x * tentAvg d Γ ν k f x)]
      calc ENNReal.ofReal
            ((cancelledOp d ψ Γ ν k f x + waveletAvg d ψ ν k x * tentAvg d Γ ν k f x) ^ 2)
          ≤ ENNReal.ofReal (2 * cancelledOp d ψ Γ ν k f x ^ 2 +
              2 * (waveletAvg d ψ ν k x * tentAvg d Γ ν k f x) ^ 2) :=
            ENNReal.ofReal_le_ofReal h2
        _ = 2 * ENNReal.ofReal (cancelledOp d ψ Γ ν k f x ^ 2) +
              2 * ENNReal.ofReal ((waveletAvg d ψ ν k x * tentAvg d Γ ν k f x) ^ 2) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat]
    · exact ((ENNReal.measurable_ofReal.comp_aemeasurable
        ((memLp_cancelledOp hν_supp hB k hf).aestronglyMeasurable.aemeasurable.pow_const 2)
        ).const_mul 2)
  calc (∑' k : ℤ, ∫⁻ x,
        ENNReal.ofReal ((∫ y, dyadicScaledKernel d ψ k (x - y) * f y ∂ν) ^ 2) ∂ν)
      ≤ (2 : ℝ≥0∞) * (ENNReal.ofReal C_canc * ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ν) +
          (2 : ℝ≥0∞) * (ENNReal.ofReal C_para * ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ν) :=
        hmain.trans (add_le_add (mul_le_mul_right hpartB _) (mul_le_mul_right hpartA _))
    _ = ENNReal.ofReal (2 * C_canc + 2 * C_para) * ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ν := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul]
        congr 1
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal C_T1 * ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ν :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (by dsimp [C_T1]; linarith)) _

end T1Main

end MeasureTheory
