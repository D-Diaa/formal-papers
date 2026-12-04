/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoPonceDiagonal

/-!
# Littlewood–Paley paraproduct estimates for the Kato–Ponce commutator

This module establishes the Fourier-support bookkeeping, band-limited Sobolev norm estimates for
high–low and diagonal paraproducts, the mollified low–high pseudodifferential commutator bound,
and the high–low remainder bound used in `KatoPonceCommutator`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter ContinuousLinearMap FourierTransform TemperedDistribution
open scoped ENNReal NNReal Real SchwartzMap BesselPotentialSpace ContDiff RealInnerProductSpace
  Pointwise Topology

namespace TauCeti

open PaperLib.Analysis.PseudodifferentialHyperbolic

/-! ### Annuli, dyadic Fourier supports, and `kpLow` sum identity -/

/-- Closed frequency annulus `{ζ | r₁ ≤ ‖ζ‖ ≤ r₂}`. -/
@[expose] def kpAnn (n : ℕ) (r₁ r₂ : ℝ) : Set (CoordinateSpace n) :=
  {ζ | r₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r₂}

theorem bessel_toLp_sum {ι : Type*} {n : ℕ} {s : ℝ} (I : Finset ι)
    (f : ι → H^{s}(CoordinateSpace n, ℂ)) :
    (∑ i ∈ I, f i).toLp = ∑ i ∈ I, (f i).toLp := by
  rw [← BesselPotentialSpace.toLpₗᵢ_apply, map_sum]
  simp_rw [BesselPotentialSpace.toLpₗᵢ_apply]

private theorem isCompact_kpAnn (n : ℕ) (r₁ r₂ : ℝ) : IsCompact (kpAnn n r₁ r₂) := by
  have hsub : kpAnn n r₁ r₂ ⊆ closedBall (0 : CoordinateSpace n) r₂ := fun ζ hζ ↦ by
    rw [mem_closedBall_zero_iff]; exact hζ.2
  have hcl : IsClosed (kpAnn n r₁ r₂) :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  exact (isCompact_closedBall (0 : CoordinateSpace n) r₂).of_isClosed_subset hcl hsub

private theorem disjoint_kpAnn_dyadic (n : ℕ) {k k' : ℕ} (hk : 4 ≤ k) (hk' : 4 ≤ k')
    (hdist : 5 ≤ Int.natAbs ((k : ℤ) - (k' : ℤ))) :
    Disjoint (kpAnn n ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 1)))
      (kpAnn n ((2 : ℝ) ^ (k' - 3)) ((2 : ℝ) ^ (k' + 1))) := by
  rw [Set.disjoint_left]
  intro ζ h1 h2
  have hcase : k + 5 ≤ k' ∨ k' + 5 ≤ k := by omega
  rcases hcase with hlt | hlt
  · have hpow : (2 : ℝ) ^ (k + 1) < (2 : ℝ) ^ (k' - 3) :=
      pow_lt_pow_right₀ one_lt_two (by omega)
    linarith [h1.2, h2.1]
  · have hpow : (2 : ℝ) ^ (k' + 1) < (2 : ℝ) ^ (k - 3) :=
      pow_lt_pow_right₀ one_lt_two (by omega)
    linarith [h2.2, h1.1]

theorem kpLow_eq_sum_kpDelta (n m : ℕ)
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    dyadicLowPass (unitDyadicBump n) m u =
      ∑ k ∈ Finset.range m, dyadicBlock (unitDyadicBump n) k u := by
  cases m with
  | zero => simp [dyadicLowPass_zero]
  | succ k =>
    apply (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).injective
    rw [map_sum]
    change (𝓕 (dyadicLowPass (unitDyadicBump n) (k + 1) u) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) =
      ∑ j ∈ Finset.range (k + 1),
        (𝓕 (dyadicBlock (unitDyadicBump n) j u) :
          Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    refine Lp.ext ?_
    filter_upwards [ae_fourier_dyadicLowPass_succ (unitDyadicBump n) k u,
      Lp.coeFn_fun_finsetSum (Finset.range (k + 1)) (fun j ↦
        (𝓕 (dyadicBlock (unitDyadicBump n) j u) :
          Lp ℂ 2 (volume : Measure (CoordinateSpace n)))),
      ae_all_iff.2 (fun j ↦ ae_fourier_dyadicBlock (unitDyadicBump n) j u)] with ζ h1 h2 h3
    rw [h1, h2]
    simp_rw [h3]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum,
      (unitDyadicBump n).sum_inhomogeneousLittlewoodPaley_range]

theorem ae_fourier_kpDelta_ball (n j : ℕ)
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    ∀ᵐ ζ, ζ ∉ closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ j) →
      (𝓕 (dyadicBlock (unitDyadicBump n) j u) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  filter_upwards [ae_fourier_dyadicBlock (unitDyadicBump n) j u] with ζ hζ hnot
  rw [mem_closedBall_zero_iff, not_le] at hnot
  rw [hζ]
  have hz := (unitDyadicBump n).inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (j := j) (ξ := ζ)
    (by have hrOut : (unitDyadicBump n).rOut = 1 := rfl; rw [hrOut, mul_one]; exact hnot.le)
  rw [hz, Complex.ofReal_zero, zero_mul]

theorem ae_fourier_kpDelta_ann (n j : ℕ) (hj : 2 ≤ j)
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    ∀ᵐ ζ, ζ ∉ kpAnn n ((2 : ℝ) ^ (j - 2)) ((2 : ℝ) ^ j) →
      (𝓕 (dyadicBlock (unitDyadicBump n) j u) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_one.2 (by omega : 0 < j)
  filter_upwards [ae_fourier_dyadicBlock (unitDyadicBump n) (j' + 1) u] with ζ hζ hnot
  rw [hζ]
  have hcases : ‖ζ‖ < (2 : ℝ) ^ (j' + 1 - 2) ∨ (2 : ℝ) ^ (j' + 1) < ‖ζ‖ := by
    simp only [kpAnn, Set.mem_ofPred_eq, not_and_or, not_le] at hnot
    exact hnot
  rcases hcases with hlo | hhi
  · have h2 : (2 : ℝ) ^ (j' + 1 - 2) = (2 : ℝ) ^ j' * (unitDyadicBump n).rIn := by
      have hrIn : (unitDyadicBump n).rIn = 1 / 2 := rfl
      rw [hrIn]
      cases j' with
      | zero => omega
      | succ k => rw [show k + 1 + 1 - 2 = k by omega, pow_succ]; ring
    have hz := (unitDyadicBump n).inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
      (j := j') (ξ := ζ) (by rw [← h2]; exact hlo.le)
    rw [hz, Complex.ofReal_zero, zero_mul]
  · have hz := (unitDyadicBump n).inhomogeneousLittlewoodPaley_eq_zero_of_le_norm
      (j := j' + 1) (ξ := ζ)
      (by have hrOut : (unitDyadicBump n).rOut = 1 := rfl; rw [hrOut, mul_one]; exact hhi.le)
    rw [hz, Complex.ofReal_zero, zero_mul]

private theorem ae_fourier_kpLow_succ_ball (n m : ℕ)
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :
    ∀ᵐ ζ, ζ ∉ closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ m) →
      (𝓕 (dyadicLowPass (unitDyadicBump n) (m + 1) u) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  filter_upwards [ae_fourier_dyadicLowPass_succ (unitDyadicBump n) m u] with ζ hζ hnot
  rw [mem_closedBall_zero_iff, not_le] at hnot
  rw [hζ]
  have hz : unitDyadicBump n (((2 : ℝ) ^ m)⁻¹ • ζ) = 0 := by
    refine (unitDyadicBump n).zero_of_le_dist ?_
    have hrOut : (unitDyadicBump n).rOut = 1 := rfl
    rw [dist_zero_right, hrOut, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact hnot.le
  rw [hz, Complex.ofReal_zero, zero_mul]

theorem ae_fourier_sum_eq_zero {ι : Type*} {n : ℕ} (s : Finset ι)
    (u : ι → Lp ℂ 2 (volume : Measure (CoordinateSpace n))) (B : Set (CoordinateSpace n))
    (hu : ∀ i ∈ s, ∀ᵐ ζ, ζ ∉ B →
      (𝓕 (u i) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0) :
    ∀ᵐ ζ, ζ ∉ B →
      (𝓕 (∑ i ∈ s, u i) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  have hfsum : (𝓕 (∑ i ∈ s, u i) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) =
      ∑ i ∈ s, (𝓕 (u i) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :=
    map_sum (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ) u s
  rw [hfsum]
  have hall : ∀ᵐ ζ, ∀ i ∈ s, ζ ∉ B →
      (𝓕 (u i) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 :=
    (ae_ball_iff s.countable_toSet).2 hu
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun i ↦
      (𝓕 (u i) : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))), hall] with ζ hsum hi hnot
  rw [hsum]
  exact Finset.sum_eq_zero fun i his ↦ hi i his hnot

private theorem ae_fourier_sub_eq_zero {n : ℕ}
    {u v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))} {B : Set (CoordinateSpace n)}
    (hu : ∀ᵐ ζ, ζ ∉ B → (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0)
    (hv : ∀ᵐ ζ, ζ ∉ B → (𝓕 v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0) :
    ∀ᵐ ζ, ζ ∉ B → (𝓕 (u - v) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  have hfsub : (𝓕 (u - v) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) =
      (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) -
        (𝓕 v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) :=
    map_sub (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ) u v
  rw [hfsub]
  filter_upwards [Lp.coeFn_sub (𝓕 u : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    (𝓕 v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))), hu, hv] with ζ hsub h1 h2 hnot
  rw [hsub, Pi.sub_apply, h1 hnot, h2 hnot, sub_self]

theorem ae_fourier_lowHigh_ann (n : ℕ) {j : ℕ} (hj : 4 ≤ j)
    (u v : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ᵐ x, ‖v x‖ ≤ M) :
    ∀ᵐ ζ, ζ ∉ kpAnn n ((2 : ℝ) ^ (j - 2) - (2 : ℝ) ^ (j - 4))
        ((2 : ℝ) ^ j + (2 : ℝ) ^ (j - 4)) →
      (𝓕 (lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) v) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hM hv)
          (dyadicBlock (unitDyadicBump n) j u)) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  have hlow_eq : j - 3 = (j - 4) + 1 := by omega
  have h1 : ∀ᵐ ζ, ζ ∉ closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ (j - 4)) →
      (𝓕 (dyadicLowPass (unitDyadicBump n) (j - 3) v) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
    rw [hlow_eq]; exact ae_fourier_kpLow_succ_ball n (j - 4) v
  have h2 := ae_fourier_kpDelta_ann n j (by omega) u
  have hmul := ae_fourier_mul_eq_zero_of_compact_support
    (coeFn_lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) v) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hM hv)
      (dyadicBlock (unitDyadicBump n) j u))
    (isCompact_closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ (j - 4)))
    (isCompact_kpAnn n ((2 : ℝ) ^ (j - 2)) ((2 : ℝ) ^ j)) h1 h2
  filter_upwards [hmul] with ζ hζ hnot
  refine hζ fun hmem ↦ hnot ?_
  rcases Set.mem_add.1 hmem with ⟨a, ha, b, hb, rfl⟩
  rw [mem_closedBall_zero_iff] at ha
  refine ⟨?_, ?_⟩
  · have htri : ‖b‖ ≤ ‖a + b‖ + ‖a‖ := by
      simpa [add_comm, add_assoc] using norm_add_le (a + b) (-a)
    linarith [hb.1]
  · exact (norm_add_le a b).trans (by linarith [hb.2])

theorem kpAnn_inner_subset_outer (n : ℕ) {j : ℕ} (hj : 4 ≤ j) :
    kpAnn n ((2 : ℝ) ^ (j - 2) - (2 : ℝ) ^ (j - 4)) ((2 : ℝ) ^ j + (2 : ℝ) ^ (j - 4)) ⊆
      kpAnn n ((2 : ℝ) ^ (j - 3)) ((2 : ℝ) ^ (j + 1)) := by
  intro ζ hζ
  have hpow1 : (2 : ℝ) ^ (j - 4) ≤ (2 : ℝ) ^ (j - 3) :=
    pow_le_pow_right₀ one_le_two (by omega)
  have hpow2 : (2 : ℝ) ^ (j - 2) = 2 * (2 : ℝ) ^ (j - 3) := by
    rw [show j - 2 = (j - 3) + 1 by omega, pow_succ']
  have hpow3 : (2 : ℝ) ^ (j - 4) ≤ (2 : ℝ) ^ j :=
    pow_le_pow_right₀ one_le_two (by omega)
  have hpow4 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := pow_succ' (2 : ℝ) j
  exact ⟨by linarith [hζ.1], by linarith [hζ.2]⟩

private theorem kpAnn_inner_add_ball_subset_outer (n : ℕ) {j : ℕ} (hj : 4 ≤ j) :
    kpAnn n ((2 : ℝ) ^ (j - 2) - (2 : ℝ) ^ (j - 4)) ((2 : ℝ) ^ j + (2 : ℝ) ^ (j - 4)) +
        closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ (j - 4)) ⊆
      kpAnn n ((2 : ℝ) ^ (j - 3)) ((2 : ℝ) ^ (j + 1)) := by
  intro ζ hζ
  rcases Set.mem_add.1 hζ with ⟨a, ha, b, hb, rfl⟩
  rw [mem_closedBall_zero_iff] at hb
  have hpow2 : (2 : ℝ) ^ (j - 2) = 4 * (2 : ℝ) ^ (j - 4) := by
    rw [show j - 2 = (j - 4) + 2 by omega, pow_add]; ring
  have hpow3 : (2 : ℝ) ^ (j - 3) = 2 * (2 : ℝ) ^ (j - 4) := by
    rw [show j - 3 = (j - 4) + 1 by omega, pow_succ']
  have hpow4 : (2 : ℝ) ^ (j - 4) ≤ (2 : ℝ) ^ (j - 1) :=
    pow_le_pow_right₀ one_le_two (by omega)
  have hpow5 : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
  have hpow6 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := pow_succ' (2 : ℝ) j
  refine ⟨?_, ?_⟩
  · have htri : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
      simpa [add_assoc] using norm_add_le (a + b) (-b)
    linarith [ha.1]
  · exact (norm_add_le a b).trans (by linarith [ha.2])

/-! ### Shared `H^s` High–Low and Diagonal Sobolev bounds -/

/-- Uniform `H^s` bound on the paraproduct `∑_{k=4}^N S_{k-3} v · Δ_k u`. -/
theorem exists_norm_highLow_le (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U : H^{s}(CoordinateSpace n, ℂ))
        (v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M : ℝ} (hM : 0 ≤ M)
        (hv : ∀ᵐ x, ‖v x‖ ≤ M) (N : ℕ),
        let u : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
          (BesselPotentialSpace.inclusion hs.le U).toLp
        let S : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
          ∑ k ∈ Finset.Ico 4 (N + 1),
            lpMulLp (dyadicLowPass (unitDyadicBump n) (k - 3) v) (Lp.aestronglyMeasurable _)
              (ae_norm_dyadicLowPass_le (unitDyadicBump n) (k - 3) hM hv)
              (dyadicBlock (unitDyadicBump n) k u)
        ∀ (hS : ∀ᵐ ζ, (2 : ℝ) ^ (N + 1) < ‖ζ‖ →
          (𝓕 S : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0),
          ‖ofBandLimited S hS s‖ ≤ C * M * ‖U‖ := by
  obtain ⟨C_lp, hC_lp_pos, hlp⟩ :=
    exists_sum_two_pow_mul_norm_dyadicBlock_sq_le (unitDyadicBump n) s
  set K₀ : ℝ :=
    Real.sqrt (10 * C_lp) * (5 : ℝ) ^ (s / 2) * dyadicKernelL1 (unitDyadicBump n) + 1
  have hK₀_pos : 0 < K₀ := by
    have := dyadicKernelL1_nonneg (unitDyadicBump n); positivity
  refine ⟨K₀, hK₀_pos, ?_⟩
  intro U v M hM hv N u S hS
  set t : ℕ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := fun k ↦
    lpMulLp (dyadicLowPass (unitDyadicBump n) (k - 3) v) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicLowPass_le (unitDyadicBump n) (k - 3) hM hv)
      (dyadicBlock (unitDyadicBump n) k u)
  have ht_ann : ∀ k ∈ Finset.Ico 4 (N + 1),
      ∀ᵐ ζ, ζ ∉ kpAnn n ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 1)) →
        (𝓕 (t k) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := fun k hk ↦ by
    have hk4 : 4 ≤ k := (Finset.mem_Ico.1 hk).1
    filter_upwards [ae_fourier_lowHigh_ann n hk4 u v hM hv] with ζ hζ hnot
    exact hζ fun hmem ↦ hnot (kpAnn_inner_subset_outer n hk4 hmem)
  have ht_hi : ∀ k ∈ Finset.Ico 4 (N + 1), ∀ᵐ ζ, (2 : ℝ) ^ (k + 1) < ‖ζ‖ →
      (𝓕 (t k) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := fun k hk ↦ by
    filter_upwards [ht_ann k hk] with ζ hζ hlt
    exact hζ fun hmem ↦ not_le_of_gt hlt hmem.2
  set W : ∀ k, k ∈ Finset.Ico 4 (N + 1) → H^{s}(CoordinateSpace n, ℂ) :=
    fun k hk ↦ ofBandLimited (t k) (ht_hi k hk) s
  have hS_eq : ofBandLimited S hS s =
      ∑ k ∈ (Finset.Ico 4 (N + 1)).attach, W k.1 k.2 := by
    refine BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq hs.le ?_
    rw [toLp_inclusion_ofBandLimited _ _ hs.le, map_sum, bessel_toLp_sum]
    have hsum_eq : ∑ k ∈ (Finset.Ico 4 (N + 1)).attach,
        (BesselPotentialSpace.inclusion hs.le (W k.1 k.2)).toLp = S := by
      simp_rw [W, toLp_inclusion_ofBandLimited _ _ hs.le]
      exact Finset.sum_attach (Finset.Ico 4 (N + 1)) t
    rw [hsum_eq]
  set w : ℕ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := fun k ↦
    if hk : k ∈ Finset.Ico 4 (N + 1) then (W k hk).toLp else 0
  have hnorm_eq : ‖ofBandLimited S hS s‖ = ‖∑ k ∈ Finset.Ico 4 (N + 1), w k‖ := by
    rw [hS_eq, ← BesselPotentialSpace.norm_toLp_eq, bessel_toLp_sum]
    congr 1
    rw [← Finset.sum_attach (Finset.Ico 4 (N + 1)) w]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [w, k.2, ↓reduceDIte]
  have hw_supp : ∀ k ∈ Finset.Ico 4 (N + 1),
      ∀ᵐ ζ, ζ ∉ kpAnn n ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 1)) →
        (𝓕 (w k) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := fun k hk ↦ by
    simp only [w, hk, ↓reduceDIte]
    have ha := ae_fourier_inclusion_toLp hs.le le_rfl (W k hk)
    rw [BesselPotentialSpace.inclusion_self, toLp_inclusion_ofBandLimited _ _ hs.le] at ha
    filter_upwards [ha, ht_ann k hk] with ζ h1 h2 hnot
    rw [h1, h2 hnot, mul_zero]
  have horth := norm_sum_sq_le_of_disjoint_fourier_support (D := 5) (Finset.Ico 4 (N + 1)) w
    (fun k ↦ kpAnn n ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 1))) hw_supp
    (fun k hk k' hk' hdist ↦
      disjoint_kpAnn_dyadic n (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk').1 hdist)
  have hwk_le : ∀ k ∈ Finset.Ico 4 (N + 1),
      ‖w k‖ ^ 2 ≤ ((5 : ℝ) ^ (s / 2) * dyadicKernelL1 (unitDyadicBump n) * M) ^ 2 *
        (((2 : ℝ) ^ k) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) k u‖ ^ 2) := fun k hk ↦ by
    simp only [w, hk, ↓reduceDIte, BesselPotentialSpace.norm_toLp_eq]
    have h1 := norm_ofBandLimited_le (t k) (ht_hi k hk) hs.le
    have h2 : ‖t k‖ ≤ dyadicKernelL1 (unitDyadicBump n) * M *
        ‖dyadicBlock (unitDyadicBump n) k u‖ :=
      norm_lpMulLp_le _ (Lp.aestronglyMeasurable _)
        (mul_nonneg (dyadicKernelL1_nonneg (unitDyadicBump n)) hM)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (k - 3) hM hv)
        (dyadicBlock (unitDyadicBump n) k u)
    have h3 : (1 + ((2 : ℝ) ^ (k + 1)) ^ 2) ^ (s / 2) ≤
        (5 : ℝ) ^ (s / 2) * ((2 : ℝ) ^ k) ^ s := by
      have hbase : 1 + ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ 5 * ((2 : ℝ) ^ k) ^ 2 := by
        have h1le : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 :=
          one_le_pow₀ (one_le_pow₀ one_le_two)
        have h2k : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' (2 : ℝ) k
        rw [h2k]
        nlinarith
      calc (1 + ((2 : ℝ) ^ (k + 1)) ^ 2) ^ (s / 2)
          ≤ (5 * ((2 : ℝ) ^ k) ^ 2) ^ (s / 2) :=
            Real.rpow_le_rpow (by positivity) hbase (by positivity)
        _ = (5 : ℝ) ^ (s / 2) * (((2 : ℝ) ^ k) ^ 2) ^ (s / 2) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (5 : ℝ) ^ (s / 2) * ((2 : ℝ) ^ k) ^ s := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ k) 2, ← Real.rpow_mul (by positivity)]
            congr 2; ring
    have hcomb : ‖W k hk‖ ≤ ((5 : ℝ) ^ (s / 2) * dyadicKernelL1 (unitDyadicBump n) * M) *
        (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k u‖) := by
      calc ‖W k hk‖
          ≤ (1 + ((2 : ℝ) ^ (k + 1)) ^ 2) ^ (s / 2) * ‖t k‖ := h1
        _ ≤ ((5 : ℝ) ^ (s / 2) * ((2 : ℝ) ^ k) ^ s) *
              (dyadicKernelL1 (unitDyadicBump n) * M * ‖dyadicBlock (unitDyadicBump n) k u‖) :=
            mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
        _ = ((5 : ℝ) ^ (s / 2) * dyadicKernelL1 (unitDyadicBump n) * M) *
              (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k u‖) := by
            ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcomb 2
    refine hsq.trans_eq ?_
    have h2s : (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k u‖) ^ 2 =
        ((2 : ℝ) ^ k) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) k u‖ ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ k) ^ s) 2,
        ← Real.rpow_mul (by positivity)]
      congr 2; ring
    rw [mul_pow, h2s]
  have hsum_le : ∑ k ∈ Finset.Ico 4 (N + 1), ‖w k‖ ^ 2 ≤
      ((5 : ℝ) ^ (s / 2) * dyadicKernelL1 (unitDyadicBump n) * M) ^ 2 * (C_lp * ‖U‖ ^ 2) := by
    calc ∑ k ∈ Finset.Ico 4 (N + 1), ‖w k‖ ^ 2
        ≤ ∑ k ∈ Finset.Ico 4 (N + 1),
            ((5 : ℝ) ^ (s / 2) * dyadicKernelL1 (unitDyadicBump n) * M) ^ 2 *
              (((2 : ℝ) ^ k) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) k u‖ ^ 2) :=
          Finset.sum_le_sum hwk_le
      _ = ((5 : ℝ) ^ (s / 2) * dyadicKernelL1 (unitDyadicBump n) * M) ^ 2 *
            ∑ k ∈ Finset.Ico 4 (N + 1),
              ((2 : ℝ) ^ k) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) k u‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ((5 : ℝ) ^ (s / 2) * dyadicKernelL1 (unitDyadicBump n) * M) ^ 2 *
            ∑ k ∈ Finset.range (N + 1),
              ((2 : ℝ) ^ k) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) k u‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦
              Finset.mem_range.2 (Finset.mem_Ico.1 hk).2) (fun _ _ _ ↦ by positivity))
            (sq_nonneg _)
      _ ≤ ((5 : ℝ) ^ (s / 2) * dyadicKernelL1 (unitDyadicBump n) * M) ^ 2 * (C_lp * ‖U‖ ^ 2) := by
          have h := hlp hs.le le_rfl U (N + 1)
          rw [BesselPotentialSpace.inclusion_self] at h
          exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hsq_all : ‖ofBandLimited S hS s‖ ^ 2 ≤ (K₀ * M * ‖U‖) ^ 2 := by
    rw [hnorm_eq]
    have hcoeff : Real.sqrt (10 * C_lp) * (5 : ℝ) ^ (s / 2) *
        dyadicKernelL1 (unitDyadicBump n) ≤ K₀ := by
      dsimp only [K₀]; linarith
    have h1 : ‖∑ k ∈ Finset.Ico 4 (N + 1), w k‖ ^ 2 ≤
        (Real.sqrt (10 * C_lp) * (5 : ℝ) ^ (s / 2) *
          dyadicKernelL1 (unitDyadicBump n) * M * ‖U‖) ^ 2 := by
      refine horth.trans ?_
      have h2 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (2 * (5 : ℕ) : ℝ))
      refine h2.trans_eq ?_
      have hsq_rt : Real.sqrt (10 * C_lp) ^ 2 = 10 * C_lp :=
        Real.sq_sqrt (by positivity)
      have hcast : (2 * (5 : ℕ) : ℝ) = 10 := by norm_num
      rw [hcast]
      simp only [mul_pow, hsq_rt]
      ring
    refine h1.trans (pow_le_pow_left₀
      (by have := dyadicKernelL1_nonneg (unitDyadicBump n); positivity) ?_ 2)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hM) (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq_all

/-- Uniform `H^s` bound on the diagonal paraproduct
`∑_{k ≤ N} ∑_{j ≤ N, |k - j| ≤ 3} Δ_j v · Δ_k u`. -/
theorem exists_norm_diag_sobolev_le (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : H^{s}(CoordinateSpace n, ℂ))
        (v : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M : ℝ} (hM : 0 ≤ M)
        (hv : ∀ᵐ x, ‖v x‖ ≤ M) (N : ℕ),
        let u : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
          (BesselPotentialSpace.inclusion hs.le F).toLp
        let S : Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
          ∑ k ∈ Finset.range (N + 1),
            ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
              lpMulLp (dyadicBlock (unitDyadicBump n) j v) (Lp.aestronglyMeasurable _)
                (ae_norm_dyadicBlock_le (unitDyadicBump n) j hM hv)
                (dyadicBlock (unitDyadicBump n) k u)
        ∀ (hS : ∀ᵐ ζ, (2 : ℝ) ^ (N + 4) < ‖ζ‖ →
          (𝓕 S : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0),
          ‖ofBandLimited S hS s‖ ≤ C * M * ‖F‖ := by
  obtain ⟨C_rec, hC_rec_pos, hrec⟩ := exists_norm_ofBandLimited_sq_le (unitDyadicBump n) s
  obtain ⟨C_lp, hC_lp_pos, hlp⟩ :=
    exists_sum_two_pow_mul_norm_dyadicBlock_sq_le (unitDyadicBump n) s
  set r : ℝ := (2 : ℝ) ^ (-s)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  set K₀ : ℝ := Real.sqrt (C_rec * C_lp) * (1 - r)⁻¹ *
    (14 * dyadicKernelL1 (unitDyadicBump n) * ((2 : ℝ) ^ (5 : ℕ)) ^ s) + 1
  have hK₀_pos : 0 < K₀ := by
    have := dyadicKernelL1_nonneg (unitDyadicBump n); positivity
  refine ⟨K₀, hK₀_pos, ?_⟩
  intro F v M hM hv N u S hS
  set t : ℕ → ℕ → Lp ℂ 2 (volume : Measure (CoordinateSpace n)) := fun k j ↦
    lpMulLp (dyadicBlock (unitDyadicBump n) j v) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicBlock_le (unitDyadicBump n) j hM hv) (dyadicBlock (unitDyadicBump n) k u)
  have ht_ball : ∀ (k j : ℕ), Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3 →
      ∀ᵐ ζ, ζ ∉ closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ (k + 4)) →
        (𝓕 (t k j) : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := fun k j hkj ↦ by
    have hmul := ae_fourier_mul_eq_zero_of_compact_support
      (coeFn_lpMulLp (dyadicBlock (unitDyadicBump n) j v) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicBlock_le (unitDyadicBump n) j hM hv) (dyadicBlock (unitDyadicBump n) k u))
      (isCompact_closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ j))
      (isCompact_closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ k))
      (ae_fourier_kpDelta_ball n j v) (ae_fourier_kpDelta_ball n k u)
    filter_upwards [hmul] with ζ hζ hnot
    refine hζ fun hmem ↦ hnot ?_
    rcases Set.mem_add.1 hmem with ⟨a, ha, b, hb, rfl⟩
    rw [mem_closedBall_zero_iff] at ha hb ⊢
    have hj_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + 3) :=
      pow_le_pow_right₀ one_le_two (by omega)
    have hk_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 3) :=
      pow_le_pow_right₀ one_le_two (by omega)
    have hpow4 : (2 : ℝ) ^ (k + 4) = 2 * (2 : ℝ) ^ (k + 3) := pow_succ' (2 : ℝ) (k + 3)
    exact (norm_add_le a b).trans (by linarith)
  have hdelta_zero : ∀ (l k j : ℕ), Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3 → k + 6 ≤ l →
      dyadicBlock (unitDyadicBump n) l (t k j) = 0 := fun l k j hkj hlk ↦ by
    apply (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).injective
    rw [map_zero]
    change (𝓕 (dyadicBlock (unitDyadicBump n) l (t k j)) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) = 0
    refine Lp.ext ?_
    filter_upwards [ae_fourier_dyadicBlock (unitDyadicBump n) l (t k j), ht_ball k j hkj,
      Lp.coeFn_zero ℂ 2 (volume : Measure (CoordinateSpace n))] with ζ h1 h2 h0
    rw [h1, h0, Pi.zero_apply]
    by_cases hle : ‖ζ‖ ≤ (2 : ℝ) ^ (k + 4)
    · obtain ⟨l', rfl⟩ := Nat.exists_eq_add_one.2 (by omega : 0 < l)
      have hpow : (2 : ℝ) ^ (k + 4) ≤ (2 : ℝ) ^ l' * (unitDyadicBump n).rIn := by
        have hrIn : (unitDyadicBump n).rIn = 1 / 2 := rfl
        rw [hrIn]
        have hlt : k + 5 ≤ l' := by omega
        have hp : (2 : ℝ) ^ (k + 5) ≤ (2 : ℝ) ^ l' := pow_le_pow_right₀ one_le_two hlt
        rw [pow_succ'] at hp; linarith
      have hz := (unitDyadicBump n).inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
        (j := l') (ξ := ζ) (hle.trans hpow)
      rw [hz, Complex.ofReal_zero, zero_mul]
    · rw [h2 (by rw [mem_closedBall_zero_iff]; exact hle), mul_zero]
  have hnorm_l : ∀ l,
      ((2 : ℝ) ^ l) ^ s * ‖dyadicBlock (unitDyadicBump n) l S‖ ≤
        (14 * dyadicKernelL1 (unitDyadicBump n) * ((2 : ℝ) ^ (5 : ℕ)) ^ s * M) *
          ∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ l ≤ k + 5),
            r ^ (k + 5 - l) * (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k u‖) :=
      fun l ↦ by
    have hsplit : dyadicBlock (unitDyadicBump n) l S =
        ∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ l ≤ k + 5),
          ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
            dyadicBlock (unitDyadicBump n) l (t k j) := by
      simp only [S, map_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rfl
      · exact Finset.sum_eq_zero fun j hj ↦
          hdelta_zero l k j (Finset.mem_filter.1 hj).2 (by omega)
    have hbd_k : ∀ k ∈ (Finset.range (N + 1)).filter (fun k ↦ l ≤ k + 5),
        ‖∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
          dyadicBlock (unitDyadicBump n) l (t k j)‖ ≤
          (14 * dyadicKernelL1 (unitDyadicBump n) * M) *
          ‖dyadicBlock (unitDyadicBump n) k u‖ := fun k _ ↦ by
      have hcard : ((Finset.range (N + 1)).filter
          (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3)).card ≤ 7 := by
        have hsub : (Finset.range (N + 1)).filter
            (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3) ⊆
            Finset.Icc (k - 3) (k + 3) := fun j hj ↦ by
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_Icc]; omega
        calc _ ≤ (Finset.Icc (k - 3) (k + 3)).card := Finset.card_le_card hsub
          _ = k + 3 + 1 - (k - 3) := Nat.card_Icc _ _
          _ ≤ 7 := by omega
      calc ‖∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
              dyadicBlock (unitDyadicBump n) l (t k j)‖
          ≤ ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
              ‖dyadicBlock (unitDyadicBump n) l (t k j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
              (2 * dyadicKernelL1 (unitDyadicBump n) * M *
                ‖dyadicBlock (unitDyadicBump n) k u‖) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            calc ‖dyadicBlock (unitDyadicBump n) l (t k j)‖
                ≤ ‖dyadicBlock (unitDyadicBump n) l‖ * ‖t k j‖ := le_opNorm _ _
              _ ≤ 1 * ‖t k j‖ := mul_le_mul_of_nonneg_right
                  (norm_dyadicBlock_le (unitDyadicBump n) l) (norm_nonneg _)
              _ = ‖t k j‖ := one_mul _
              _ ≤ 2 * dyadicKernelL1 (unitDyadicBump n) * M *
                    ‖dyadicBlock (unitDyadicBump n) k u‖ :=
                  norm_lpMulLp_le _ (Lp.aestronglyMeasurable _)
                    (by have := dyadicKernelL1_nonneg (unitDyadicBump n); positivity)
                    (ae_norm_dyadicBlock_le (unitDyadicBump n) j hM hv)
                    (dyadicBlock (unitDyadicBump n) k u)
        _ = (((Finset.range (N + 1)).filter
              (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3)).card : ℝ) *
              (2 * dyadicKernelL1 (unitDyadicBump n) * M *
                ‖dyadicBlock (unitDyadicBump n) k u‖) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (7 : ℝ) * (2 * dyadicKernelL1 (unitDyadicBump n) * M *
              ‖dyadicBlock (unitDyadicBump n) k u‖) := by
            have := dyadicKernelL1_nonneg (unitDyadicBump n)
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (14 * dyadicKernelL1 (unitDyadicBump n) * M) *
              ‖dyadicBlock (unitDyadicBump n) k u‖ := by ring
    rw [hsplit]
    calc ((2 : ℝ) ^ l) ^ s *
          ‖∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ l ≤ k + 5),
            ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3),
              dyadicBlock (unitDyadicBump n) l (t k j)‖
        ≤ ((2 : ℝ) ^ l) ^ s *
            ∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ l ≤ k + 5),
              (14 * dyadicKernelL1 (unitDyadicBump n) * M) *
                ‖dyadicBlock (unitDyadicBump n) k u‖ :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hbd_k))
            (by positivity)
      _ = (14 * dyadicKernelL1 (unitDyadicBump n) * ((2 : ℝ) ^ (5 : ℕ)) ^ s * M) *
            ∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ l ≤ k + 5),
              r ^ (k + 5 - l) * (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k u‖) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hlk : l ≤ k + 5 := (Finset.mem_filter.1 hk).2
          have hpow_eq : ((2 : ℝ) ^ l) ^ s =
              ((2 : ℝ) ^ (5 : ℕ)) ^ s * r ^ (k + 5 - l) * ((2 : ℝ) ^ k) ^ s := by
            dsimp only [r]
            rw [← Real.rpow_natCast (2 : ℝ) l, ← Real.rpow_natCast (2 : ℝ) 5,
              ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) (k + 5 - l),
              ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1
            rw [Nat.cast_sub hlk, Nat.cast_add]
            push_cast; ring
          rw [hpow_eq]; ring
  have hrec' := hrec S hS (N + 5)
    (le_of_eq (by
      have hrIn : (unitDyadicBump n).rIn = 1 / 2 := rfl
      rw [hrIn, show N + 5 = (N + 4) + 1 by omega, pow_succ']; ring))
  have hsq_all : ‖ofBandLimited S hS s‖ ^ 2 ≤ (K₀ * M * ‖F‖) ^ 2 := by
    have hcoeff_nn : 0 ≤ 14 * dyadicKernelL1 (unitDyadicBump n) * ((2 : ℝ) ^ (5 : ℕ)) ^ s * M := by
      have := dyadicKernelL1_nonneg (unitDyadicBump n); positivity
    have hsum_l : ∑ l ∈ Finset.range (N + 5 + 1),
        ((2 : ℝ) ^ l) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) l S‖ ^ 2 ≤
        ((14 * dyadicKernelL1 (unitDyadicBump n) * ((2 : ℝ) ^ (5 : ℕ)) ^ s * M) *
          (1 - r)⁻¹) ^ 2 * (C_lp * ‖F‖ ^ 2) := by
      have hschur := sum_sq_sum_geom_mul_le hr0 hr1 5 (N + 5 + 1) (N + 1)
        (fun k ↦ ((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k u‖)
      calc ∑ l ∈ Finset.range (N + 5 + 1),
            ((2 : ℝ) ^ l) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) l S‖ ^ 2
          = ∑ l ∈ Finset.range (N + 5 + 1),
              (((2 : ℝ) ^ l) ^ s * ‖dyadicBlock (unitDyadicBump n) l S‖) ^ 2 := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ l) ^ s) 2,
              ← Real.rpow_mul (by positivity)]
            congr 2; ring
        _ ≤ ∑ l ∈ Finset.range (N + 5 + 1),
              ((14 * dyadicKernelL1 (unitDyadicBump n) * ((2 : ℝ) ^ (5 : ℕ)) ^ s * M) *
                ∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ l ≤ k + 5),
                  r ^ (k + 5 - l) *
                    (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k u‖)) ^ 2 :=
            Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (by positivity) (hnorm_l l) 2
        _ = (14 * dyadicKernelL1 (unitDyadicBump n) * ((2 : ℝ) ^ (5 : ℕ)) ^ s * M) ^ 2 *
              ∑ l ∈ Finset.range (N + 5 + 1),
                (∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ l ≤ k + 5),
                  r ^ (k + 5 - l) *
                    (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k u‖)) ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
        _ ≤ (14 * dyadicKernelL1 (unitDyadicBump n) * ((2 : ℝ) ^ (5 : ℕ)) ^ s * M) ^ 2 *
              (((1 - r)⁻¹) ^ 2 *
                ∑ k ∈ Finset.range (N + 1),
                  (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k u‖) ^ 2) :=
            mul_le_mul_of_nonneg_left hschur (sq_nonneg _)
        _ = ((14 * dyadicKernelL1 (unitDyadicBump n) * ((2 : ℝ) ^ (5 : ℕ)) ^ s * M) *
              (1 - r)⁻¹) ^ 2 *
              ∑ k ∈ Finset.range (N + 1),
                ((2 : ℝ) ^ k) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) k u‖ ^ 2 := by
            rw [← mul_assoc, ← mul_pow]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ k) ^ s) 2,
              ← Real.rpow_mul (by positivity)]
            congr 2; ring
        _ ≤ ((14 * dyadicKernelL1 (unitDyadicBump n) * ((2 : ℝ) ^ (5 : ℕ)) ^ s * M) *
              (1 - r)⁻¹) ^ 2 * (C_lp * ‖F‖ ^ 2) := by
            have h := hlp hs.le le_rfl F (N + 1)
            rw [BesselPotentialSpace.inclusion_self] at h
            exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
    have hK_le : Real.sqrt (C_rec * C_lp) * (1 - r)⁻¹ *
        (14 * dyadicKernelL1 (unitDyadicBump n) * ((2 : ℝ) ^ (5 : ℕ)) ^ s) ≤ K₀ := by
      dsimp only [K₀]; linarith
    refine hrec'.trans ?_
    have h1 : C_rec * ∑ l ∈ Finset.range (N + 5 + 1),
        ((2 : ℝ) ^ l) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) l S‖ ^ 2 ≤
        (Real.sqrt (C_rec * C_lp) * (1 - r)⁻¹ *
          (14 * dyadicKernelL1 (unitDyadicBump n) * ((2 : ℝ) ^ (5 : ℕ)) ^ s) * M * ‖F‖) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hsum_l hC_rec_pos.le).trans_eq ?_
      have hsq_rt : Real.sqrt (C_rec * C_lp) ^ 2 = C_rec * C_lp :=
        Real.sq_sqrt (by positivity)
      ring_nf
      rw [hsq_rt]
      ring
    refine h1.trans (pow_le_pow_left₀
      (by have := dyadicKernelL1_nonneg (unitDyadicBump n); positivity) ?_ 2)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le hM) (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq_all

/-! ### Commutator piece bounds (`I₁`, `I_low`, `I_{5a}`) -/

private def kpCommLoTerm {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    (uF uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {M_f : ℝ} (hMf : 0 ≤ M_f) (hf_le : ∀ᵐ x, ‖uF x‖ ≤ M_f) (j : ℕ) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
  kpOpLo p hp j (j - 4)
    (lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
      (dyadicBlock (unitDyadicBump n) j uG)) -
  lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
    (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
    (kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG))

private def kpCommHiTerm {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    (uF uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {M_f : ℝ} (hMf : 0 ≤ M_f) (hf_le : ∀ᵐ x, ‖uF x‖ ≤ M_f) (j : ℕ) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
  kpOpHi p hp j (j - 4)
    (lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
      (dyadicBlock (unitDyadicBump n) j uG)) -
  lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
    (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
    (kpOpHi p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG))

private theorem ae_fourier_kpCommLoTerm {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    (uF uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {M_f : ℝ} (hMf : 0 ≤ M_f) (hf_le : ∀ᵐ x, ‖uF x‖ ≤ M_f) {j : ℕ} (hj4 : 4 ≤ j) :
    ∀ᵐ ζ, ζ ∉ kpAnn n ((2 : ℝ) ^ (j - 3)) ((2 : ℝ) ^ (j + 1)) →
      (𝓕 (kpCommLoTerm hp uF uG hMf hf_le j) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  have hterm1 : ∀ᵐ ζ, ζ ∉ kpAnn n ((2 : ℝ) ^ (j - 3)) ((2 : ℝ) ^ (j + 1)) →
      (𝓕 (kpOpLo p hp j (j - 4)
        (lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
          (dyadicBlock (unitDyadicBump n) j uG))) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
    have h := ae_fourier_kpOpLo_eq_zero hp j (j - 4)
      (isCompact_kpAnn n ((2 : ℝ) ^ (j - 2) - (2 : ℝ) ^ (j - 4))
        ((2 : ℝ) ^ j + (2 : ℝ) ^ (j - 4)))
      (ae_fourier_lowHigh_ann n hj4 uG uF hMf hf_le)
    filter_upwards [h] with ζ hζ hnot
    exact hζ fun hmem ↦ hnot (kpAnn_inner_add_ball_subset_outer n hj4 hmem)
  have hterm2 : ∀ᵐ ζ, ζ ∉ kpAnn n ((2 : ℝ) ^ (j - 3)) ((2 : ℝ) ^ (j + 1)) →
      (𝓕 (lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
        (kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG))) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
    have hlow_eq : j - 3 = (j - 4) + 1 := by omega
    have h1 : ∀ᵐ ζ, ζ ∉ closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ (j - 4)) →
        (𝓕 (dyadicLowPass (unitDyadicBump n) (j - 3) uF) :
          Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
      rw [hlow_eq]; exact ae_fourier_kpLow_succ_ball n (j - 4) uF
    have h2_raw := ae_fourier_kpOpLo_eq_zero hp j (j - 4)
      (isCompact_kpAnn n ((2 : ℝ) ^ (j - 2)) ((2 : ℝ) ^ j))
      (ae_fourier_kpDelta_ann n j (by omega) uG)
    have h2 : ∀ᵐ ζ, ζ ∉ kpAnn n ((2 : ℝ) ^ (j - 2) - (2 : ℝ) ^ (j - 4))
        ((2 : ℝ) ^ j + (2 : ℝ) ^ (j - 4)) →
        (𝓕 (kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG)) :
          Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
      filter_upwards [h2_raw] with ζ hζ hnot
      refine hζ fun hmem ↦ hnot ?_
      rcases Set.mem_add.1 hmem with ⟨a, ha, b, hb, rfl⟩
      rw [mem_closedBall_zero_iff] at hb
      refine ⟨?_, (norm_add_le a b).trans (by linarith [ha.2])⟩
      have htri : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
        simpa [add_assoc] using norm_add_le (a + b) (-b)
      linarith [ha.1]
    have hmul := ae_fourier_mul_eq_zero_of_compact_support
      (coeFn_lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
        (kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG)))
      (isCompact_closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ (j - 4)))
      (isCompact_kpAnn n ((2 : ℝ) ^ (j - 2) - (2 : ℝ) ^ (j - 4))
        ((2 : ℝ) ^ j + (2 : ℝ) ^ (j - 4))) h1 h2
    filter_upwards [hmul] with ζ hζ hnot
    refine hζ fun hmem ↦ hnot ?_
    rw [add_comm] at hmem
    exact kpAnn_inner_add_ball_subset_outer n hj4 hmem
  exact ae_fourier_sub_eq_zero hterm1 hterm2

private theorem lowHigh_comm_lo_bound {n : ℕ} {s : ℝ} (hs : 0 < s)
    {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) {C_cm C_lp : ℝ} (hC_cm : 0 < C_cm) (hC_lp : 0 < C_lp)
    (hLo_cm : ∀ (j r : ℕ) {a : CoordinateSpace n → ℂ} {L : ℝ} (_ : 0 ≤ L),
      Continuous a → (∀ x y, ‖a x - a y‖ ≤ L * ‖x - y‖) →
      ∀ {u au aw : Lp ℂ 2 (volume : Measure (CoordinateSpace n))},
        (au : CoordinateSpace n → ℂ) =ᵐ[volume] (fun x ↦ a x * u x) →
        (aw : CoordinateSpace n → ℂ) =ᵐ[volume]
          (fun x ↦ a x * kpOpLo p hp j r u x) →
        ‖kpOpLo p hp j r au - aw‖ ≤ C_cm * L * ((2 : ℝ) ^ j) ^ (s - 1) * ‖u‖)
    (F G : H^{s}(CoordinateSpace n, ℂ)) {f : CoordinateSpace n → ℂ}
    {M_f M_gradf : ℝ} (hMf : 0 ≤ M_f) (hMgf : 0 ≤ M_gradf)
    (hf_c1 : ContDiff ℝ 1 f) (hf_grad : ∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf)
    (hf_pt : ∀ x, ‖f x‖ ≤ M_f)
    (hf_ae : ((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f)
    (hf_le : ∀ᵐ x, ‖(BesselPotentialSpace.inclusion hs.le F).toLp x‖ ≤ M_f)
    (N : ℕ)
    (hsum_G : ∑ j ∈ Finset.Ico 4 (N + 1),
      ((2 : ℝ) ^ j) ^ (2 * (s - 1)) *
        ‖dyadicBlock (unitDyadicBump n) j (BesselPotentialSpace.inclusion hs.le G).toLp‖ ^ 2 ≤
      C_lp * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ ^ 2) :
    ‖∑ j ∈ Finset.Ico 4 (N + 1),
      kpCommLoTerm hp (BesselPotentialSpace.inclusion hs.le F).toLp
        (BesselPotentialSpace.inclusion hs.le G).toLp hMf hf_le j‖ ≤
      (Real.sqrt (10 * C_lp) * C_cm * dyadicKernelL1 (unitDyadicBump n)) * M_gradf *
        ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ := by
  let uF := (BesselPotentialSpace.inclusion hs.le F).toLp
  let uG := (BesselPotentialSpace.inclusion hs.le G).toLp
  have hL_nn : 0 ≤ dyadicKernelL1 (unitDyadicBump n) * M_gradf :=
    mul_nonneg (dyadicKernelL1_nonneg (unitDyadicBump n)) hMgf
  have hcLo_bd : ∀ j, ‖kpCommLoTerm hp uF uG hMf hf_le j‖ ≤
      C_cm * (dyadicKernelL1 (unitDyadicBump n) * M_gradf) * ((2 : ℝ) ^ j) ^ (s - 1) *
        ‖dyadicBlock (unitDyadicBump n) j uG‖ := fun j ↦ by
    refine hLo_cm j (j - 4) hL_nn
      (continuous_dyadicLowPassConv (unitDyadicBump n) (j - 3)
        hf_c1.continuous.aestronglyMeasurable ⟨M_f, Eventually.of_forall hf_pt⟩)
      (fun x y ↦ norm_dyadicLowPassConv_sub_le (unitDyadicBump n) (j - 3)
        hMgf hf_c1 hf_grad ⟨M_f, hf_pt⟩ y x)
      ?_ ?_
    · filter_upwards [coeFn_lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF)
            (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
            (dyadicBlock (unitDyadicBump n) j uG),
        ae_eq_dyadicLowPassConv (unitDyadicBump n) (j - 3) hf_ae] with x h1 h2
      rw [h1, h2]
    · filter_upwards [coeFn_lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF)
            (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
            (kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG)),
        ae_eq_dyadicLowPassConv (unitDyadicBump n) (j - 3) hf_ae] with x h1 h2
      rw [h1, h2]
  have horth := norm_sum_sq_le_of_disjoint_fourier_support (D := 5) (Finset.Ico 4 (N + 1))
    (fun j ↦ kpCommLoTerm hp uF uG hMf hf_le j)
    (fun j ↦ kpAnn n ((2 : ℝ) ^ (j - 3)) ((2 : ℝ) ^ (j + 1)))
    (fun j hj ↦ ae_fourier_kpCommLoTerm hp uF uG hMf hf_le (Finset.mem_Ico.1 hj).1)
    (fun j hj j' hj' hdist ↦
      disjoint_kpAnn_dyadic n (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj').1 hdist)
  have hsq : ‖∑ j ∈ Finset.Ico 4 (N + 1), kpCommLoTerm hp uF uG hMf hf_le j‖ ^ 2 ≤
      ((Real.sqrt (10 * C_lp) * C_cm * dyadicKernelL1 (unitDyadicBump n)) * M_gradf *
        ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖) ^ 2 := by
    refine horth.trans ?_
    have h1 : ∑ j ∈ Finset.Ico 4 (N + 1), ‖kpCommLoTerm hp uF uG hMf hf_le j‖ ^ 2 ≤
        (C_cm * dyadicKernelL1 (unitDyadicBump n) * M_gradf) ^ 2 *
          (C_lp * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ ^ 2) := by
      calc ∑ j ∈ Finset.Ico 4 (N + 1), ‖kpCommLoTerm hp uF uG hMf hf_le j‖ ^ 2
          ≤ ∑ j ∈ Finset.Ico 4 (N + 1),
              (C_cm * (dyadicKernelL1 (unitDyadicBump n) * M_gradf) * ((2 : ℝ) ^ j) ^ (s - 1) *
                ‖dyadicBlock (unitDyadicBump n) j uG‖) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcLo_bd j) 2
        _ = (C_cm * dyadicKernelL1 (unitDyadicBump n) * M_gradf) ^ 2 *
              ∑ j ∈ Finset.Ico 4 (N + 1),
                ((2 : ℝ) ^ j) ^ (2 * (s - 1)) * ‖dyadicBlock (unitDyadicBump n) j uG‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h2s : (((2 : ℝ) ^ j) ^ (s - 1)) ^ 2 = ((2 : ℝ) ^ j) ^ (2 * (s - 1)) := by
              rw [← Real.rpow_natCast (((2 : ℝ) ^ j) ^ (s - 1)) 2,
                ← Real.rpow_mul (by positivity)]
              congr 1; ring
            calc (C_cm * (dyadicKernelL1 (unitDyadicBump n) * M_gradf) *
                    ((2 : ℝ) ^ j) ^ (s - 1) * ‖dyadicBlock (unitDyadicBump n) j uG‖) ^ 2
                = (C_cm * dyadicKernelL1 (unitDyadicBump n) * M_gradf) ^ 2 *
                    ((((2 : ℝ) ^ j) ^ (s - 1)) ^ 2 *
                      ‖dyadicBlock (unitDyadicBump n) j uG‖ ^ 2) := by ring
              _ = (C_cm * dyadicKernelL1 (unitDyadicBump n) * M_gradf) ^ 2 *
                    (((2 : ℝ) ^ j) ^ (2 * (s - 1)) *
                      ‖dyadicBlock (unitDyadicBump n) j uG‖ ^ 2) := by rw [h2s]
        _ ≤ (C_cm * dyadicKernelL1 (unitDyadicBump n) * M_gradf) ^ 2 *
              (C_lp * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_G (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    have hcast : (2 * (5 : ℕ) : ℝ) = 10 := by norm_num
    have hsq_rt : Real.sqrt (10 * C_lp) ^ 2 = 10 * C_lp := Real.sq_sqrt (by positivity)
    rw [hcast]
    simp only [mul_pow, hsq_rt]
    ring
  exact (sq_le_sq₀ (norm_nonneg _)
    (by have := dyadicKernelL1_nonneg (unitDyadicBump n); positivity)).1 hsq

private theorem lowHigh_comm_hi_bound {n : ℕ} {s : ℝ} (hs : 0 < s)
    {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) {C_cm C_lp : ℝ} (hC_cm : 0 < C_cm) (hC_lp : 0 < C_lp)
    (hHi_cm : ∀ (j r : ℕ) {a : CoordinateSpace n → ℂ} {L : ℝ} (_ : 0 ≤ L),
      Continuous a → (∀ x y, ‖a x - a y‖ ≤ L * ‖x - y‖) →
      ∀ {u au aw : Lp ℂ 2 (volume : Measure (CoordinateSpace n))},
        (au : CoordinateSpace n → ℂ) =ᵐ[volume] (fun x ↦ a x * u x) →
        (aw : CoordinateSpace n → ℂ) =ᵐ[volume]
          (fun x ↦ a x * kpOpHi p hp j r u x) →
        ‖kpOpHi p hp j r au - aw‖ ≤
          C_cm * L * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ (s - 1) * ‖u‖)
    (F G : H^{s}(CoordinateSpace n, ℂ)) {f : CoordinateSpace n → ℂ}
    {M_f M_gradf : ℝ} (hMf : 0 ≤ M_f) (hMgf : 0 ≤ M_gradf)
    (hf_c1 : ContDiff ℝ 1 f) (hf_grad : ∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf)
    (hf_pt : ∀ x, ‖f x‖ ≤ M_f)
    (hf_ae : ((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f)
    (hf_le : ∀ᵐ x, ‖(BesselPotentialSpace.inclusion hs.le F).toLp x‖ ≤ M_f)
    (N : ℕ)
    (hsum_G : ∑ j ∈ Finset.Ico 4 (N + 1),
      ((2 : ℝ) ^ j) ^ (2 * (s - 1)) *
        ‖dyadicBlock (unitDyadicBump n) j (BesselPotentialSpace.inclusion hs.le G).toLp‖ ^ 2 ≤
      C_lp * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ ^ 2) :
    ‖∑ j ∈ Finset.Ico 4 (N + 1),
      kpCommHiTerm hp (BesselPotentialSpace.inclusion hs.le F).toLp
        (BesselPotentialSpace.inclusion hs.le G).toLp hMf hf_le j‖ ≤
      (16 * C_cm * dyadicKernelL1 (unitDyadicBump n) *
          Real.sqrt ((1 - (4 : ℝ)⁻¹)⁻¹ * C_lp)) * M_gradf *
        ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ := by
  let uF := (BesselPotentialSpace.inclusion hs.le F).toLp
  let uG := (BesselPotentialSpace.inclusion hs.le G).toLp
  have hL_nn : 0 ≤ dyadicKernelL1 (unitDyadicBump n) * M_gradf :=
    mul_nonneg (dyadicKernelL1_nonneg (unitDyadicBump n)) hMgf
  have hcHi_bd : ∀ j, 4 ≤ j → ‖kpCommHiTerm hp uF uG hMf hf_le j‖ ≤
      (16 * C_cm * dyadicKernelL1 (unitDyadicBump n) * M_gradf) * ((2 : ℝ) ^ j)⁻¹ *
        (((2 : ℝ) ^ j) ^ (s - 1) * ‖dyadicBlock (unitDyadicBump n) j uG‖) := fun j hj ↦ by
    have h0 : ‖kpCommHiTerm hp uF uG hMf hf_le j‖ ≤
        C_cm * (dyadicKernelL1 (unitDyadicBump n) * M_gradf) * ((2 : ℝ) ^ (j - 4))⁻¹ *
          ((2 : ℝ) ^ j) ^ (s - 1) * ‖dyadicBlock (unitDyadicBump n) j uG‖ := by
      refine hHi_cm j (j - 4) hL_nn
        (continuous_dyadicLowPassConv (unitDyadicBump n) (j - 3)
          hf_c1.continuous.aestronglyMeasurable ⟨M_f, Eventually.of_forall hf_pt⟩)
        (fun x y ↦ norm_dyadicLowPassConv_sub_le (unitDyadicBump n) (j - 3)
          hMgf hf_c1 hf_grad ⟨M_f, hf_pt⟩ y x)
        ?_ ?_
      · filter_upwards [coeFn_lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF)
              (Lp.aestronglyMeasurable _)
              (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
              (dyadicBlock (unitDyadicBump n) j uG),
          ae_eq_dyadicLowPassConv (unitDyadicBump n) (j - 3) hf_ae] with x h1 h2
        rw [h1, h2]
      · filter_upwards [coeFn_lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF)
              (Lp.aestronglyMeasurable _)
              (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
              (kpOpHi p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG)),
          ae_eq_dyadicLowPassConv (unitDyadicBump n) (j - 3) hf_ae] with x h1 h2
        rw [h1, h2]
    refine h0.trans_eq ?_
    have hpow : ((2 : ℝ) ^ (j - 4))⁻¹ = 16 * ((2 : ℝ) ^ j)⁻¹ := by
      have h2j : (2 : ℝ) ^ j = 16 * (2 : ℝ) ^ (j - 4) := by
        conv_lhs => rw [show j = (j - 4) + 4 by omega, pow_add]
        ring
      rw [h2j, mul_inv]; ring
    rw [hpow]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 4 (N + 1))
    (fun j ↦ ((2 : ℝ) ^ j)⁻¹)
    (fun j ↦ ((2 : ℝ) ^ j) ^ (s - 1) * ‖dyadicBlock (unitDyadicBump n) j uG‖)
  have hgeom : ∑ j ∈ Finset.Ico 4 (N + 1), (((2 : ℝ) ^ j)⁻¹) ^ 2 ≤ (1 - (4 : ℝ)⁻¹)⁻¹ := by
    have hrew : ∀ j : ℕ, (((2 : ℝ) ^ j)⁻¹) ^ 2 = ((4 : ℝ)⁻¹) ^ j := fun j ↦ by
      rw [inv_pow, inv_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
    simp_rw [hrew]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (N + 1))
      (fun j hj ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hj).2) (fun _ _ _ ↦ by positivity)).trans
      (sum_pow_range_le_inv_one_sub (by norm_num) (by norm_num) (N + 1))
  have hsum_hi_sq : (∑ j ∈ Finset.Ico 4 (N + 1),
      ((2 : ℝ) ^ j)⁻¹ * (((2 : ℝ) ^ j) ^ (s - 1) * ‖dyadicBlock (unitDyadicBump n) j uG‖)) ^ 2 ≤
      (Real.sqrt ((1 - (4 : ℝ)⁻¹)⁻¹ * C_lp) *
        ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖) ^ 2 := by
    refine hcs.trans ?_
    have h2 : ∑ j ∈ Finset.Ico 4 (N + 1),
        (((2 : ℝ) ^ j) ^ (s - 1) * ‖dyadicBlock (unitDyadicBump n) j uG‖) ^ 2 ≤
        C_lp * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ ^ 2 := by
      refine (le_of_eq ?_).trans hsum_G
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ j) ^ (s - 1)) 2,
        ← Real.rpow_mul (by positivity)]
      congr 2; ring
    refine (mul_le_mul hgeom h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by norm_num)).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hsum_hi := (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by positivity)).1 hsum_hi_sq
  calc ‖∑ j ∈ Finset.Ico 4 (N + 1), kpCommHiTerm hp uF uG hMf hf_le j‖
      ≤ ∑ j ∈ Finset.Ico 4 (N + 1), ‖kpCommHiTerm hp uF uG hMf hf_le j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Ico 4 (N + 1),
          (16 * C_cm * dyadicKernelL1 (unitDyadicBump n) * M_gradf) *
            (((2 : ℝ) ^ j)⁻¹ *
              (((2 : ℝ) ^ j) ^ (s - 1) * ‖dyadicBlock (unitDyadicBump n) j uG‖)) :=
        Finset.sum_le_sum fun j hj ↦ (hcHi_bd j (Finset.mem_Ico.1 hj).1).trans_eq (by ring)
    _ = (16 * C_cm * dyadicKernelL1 (unitDyadicBump n) * M_gradf) *
          ∑ j ∈ Finset.Ico 4 (N + 1),
            ((2 : ℝ) ^ j)⁻¹ *
              (((2 : ℝ) ^ j) ^ (s - 1) * ‖dyadicBlock (unitDyadicBump n) j uG‖) := by
        rw [← Finset.mul_sum]
    _ ≤ (16 * C_cm * dyadicKernelL1 (unitDyadicBump n) * M_gradf) *
          (Real.sqrt ((1 - (4 : ℝ)⁻¹)⁻¹ * C_lp) *
            ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖) :=
        mul_le_mul_of_nonneg_left hsum_hi
          (by have := dyadicKernelL1_nonneg (unitDyadicBump n); positivity)
    _ = (16 * C_cm * dyadicKernelL1 (unitDyadicBump n) *
          Real.sqrt ((1 - (4 : ℝ)⁻¹)⁻¹ * C_lp)) * M_gradf *
          ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ := by ring

/-- Uniform `L²` bound on the low-high commutator sum
`∑_{j=4}^N (P_j(S_{j-3} uF · Δ_j uG) - S_{j-3} uF · P_j(Δ_j uG))`. -/
theorem exists_norm_lowHigh_comm_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F G : H^{s}(CoordinateSpace n, ℂ)) {f : CoordinateSpace n → ℂ}
        {M_f M_gradf : ℝ} (hMf : 0 ≤ M_f), 0 ≤ M_gradf →
        ContDiff ℝ 1 f → (∀ x, ‖fderiv ℝ f x‖ ≤ M_gradf) →
        (∀ x, ‖f x‖ ≤ M_f) →
        (((BesselPotentialSpace.inclusion hs.le F).toLp : CoordinateSpace n → ℂ) =ᵐ[volume] f) →
        (hf_le : ∀ᵐ x, ‖(BesselPotentialSpace.inclusion hs.le F).toLp x‖ ≤ M_f) →
        ∀ N : ℕ,
          let uF := (BesselPotentialSpace.inclusion hs.le F).toLp
          let uG := (BesselPotentialSpace.inclusion hs.le G).toLp
          ‖∑ j ∈ Finset.Ico 4 (N + 1),
            ((kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
                (lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
                  (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
                  (dyadicBlock (unitDyadicBump n) j uG)) -
              lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
                (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
                ((kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
                  (dyadicBlock (unitDyadicBump n) j uG)))‖ ≤
            C * M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ := by
  obtain ⟨C_cm, hC_cm_pos, hLo_cm, hHi_cm⟩ := exists_kpOp_commutator_bounds hp
  obtain ⟨C_lp, hC_lp_pos, hlp⟩ :=
    exists_sum_two_pow_mul_norm_dyadicBlock_sq_le (unitDyadicBump n) (s - 1)
  set K_lo : ℝ := Real.sqrt (10 * C_lp) * C_cm * dyadicKernelL1 (unitDyadicBump n)
  set K_hi : ℝ := 16 * C_cm * dyadicKernelL1 (unitDyadicBump n) *
    Real.sqrt ((1 - (4 : ℝ)⁻¹)⁻¹ * C_lp)
  set K₀ : ℝ := K_lo + K_hi + 1
  have hK₀_pos : 0 < K₀ := by
    have := dyadicKernelL1_nonneg (unitDyadicBump n); positivity
  refine ⟨K₀, hK₀_pos, ?_⟩
  intro F G f M_f M_gradf hMf hMgf hf_c1 hf_grad hf_pt hf_ae hf_le N uF uG
  have hsplit : ∀ j,
      (kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
        (lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
          (dyadicBlock (unitDyadicBump n) j uG)) -
      lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
        (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
        ((kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
          (dyadicBlock (unitDyadicBump n) j uG)) =
      kpCommLoTerm hp uF uG hMf hf_le j + kpCommHiTerm hp uF uG hMf hf_le j := fun j ↦ by
    have hadd := kpOpLo_add_kpOpHi hp j (j - 4)
    let z := lpMulLp (dyadicLowPass (unitDyadicBump n) (j - 3) uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicLowPass_le (unitDyadicBump n) (j - 3) hMf hf_le)
      (dyadicBlock (unitDyadicBump n) j uG)
    have h1 : (kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j) z =
        kpOpLo p hp j (j - 4) z + kpOpHi p hp j (j - 4) z := by
      rw [← hadd]; rfl
    have h2 : (kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
        (dyadicBlock (unitDyadicBump n) j uG) =
        kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG) +
          kpOpHi p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG) := by
      rw [← hadd]; rfl
    rw [h1, h2, lpMulLp_add_right]
    dsimp only [kpCommLoTerm, kpCommHiTerm]
    abel
  have hsum_G : ∑ j ∈ Finset.Ico 4 (N + 1),
      ((2 : ℝ) ^ j) ^ (2 * (s - 1)) * ‖dyadicBlock (unitDyadicBump n) j uG‖ ^ 2 ≤
      C_lp * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (N + 1))
      (fun j hj ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
      (fun _ _ _ ↦ by positivity)).trans (hlp hs.le (by linarith) G (N + 1))
  have hlo := lowHigh_comm_lo_bound hs hp hC_cm_pos hC_lp_pos hLo_cm F G hMf hMgf hf_c1 hf_grad
    hf_pt hf_ae hf_le N hsum_G
  have hhi := lowHigh_comm_hi_bound hs hp hC_cm_pos hC_lp_pos hHi_cm F G hMf hMgf hf_c1 hf_grad
    hf_pt hf_ae hf_le N hsum_G
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  calc ‖∑ j ∈ Finset.Ico 4 (N + 1), kpCommLoTerm hp uF uG hMf hf_le j +
          ∑ j ∈ Finset.Ico 4 (N + 1), kpCommHiTerm hp uF uG hMf hf_le j‖
      ≤ ‖∑ j ∈ Finset.Ico 4 (N + 1), kpCommLoTerm hp uF uG hMf hf_le j‖ +
          ‖∑ j ∈ Finset.Ico 4 (N + 1), kpCommHiTerm hp uF uG hMf hf_le j‖ :=
        norm_add_le _ _
    _ ≤ (K_lo + K_hi) * M_gradf *
          ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ := by
        dsimp only [K_lo, K_hi]; linarith
    _ ≤ K₀ * M_gradf * ‖BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) G‖ := by
        have hle : K_lo + K_hi ≤ K₀ := by dsimp only [K₀]; linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle hMgf) (norm_nonneg _)

private def kpRemLoTerm {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    (uF uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {M_f : ℝ} (hMf : 0 ≤ M_f) (hf_le : ∀ᵐ x, ‖uF x‖ ≤ M_f) (k : ℕ) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
  ∑ j ∈ Finset.Ico 4 (k - 3),
    lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
      (kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG))

private def kpRemHiTerm {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    (uF uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {M_f : ℝ} (hMf : 0 ≤ M_f) (hf_le : ∀ᵐ x, ‖uF x‖ ≤ M_f) (k : ℕ) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace n)) :=
  ∑ j ∈ Finset.Ico 4 (k - 3),
    lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
      (kpOpHi p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG))

private theorem ae_fourier_kpRemLoTerm {n : ℕ} {s : ℝ} {p : Symbol n ℂ ℂ s} (hp : p.IsUniform)
    (uF uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {M_f : ℝ} (hMf : 0 ≤ M_f) (hf_le : ∀ᵐ x, ‖uF x‖ ≤ M_f) {k : ℕ} (hk8 : 8 ≤ k) :
    ∀ᵐ ζ, ζ ∉ kpAnn n ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 1)) →
      (𝓕 (kpRemLoTerm hp uF uG hMf hf_le k) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
  refine ae_fourier_sum_eq_zero (Finset.Ico 4 (k - 3)) _ _ fun j hj ↦ ?_
  have hj4 : 4 ≤ j := (Finset.mem_Ico.1 hj).1
  have hjk : j + 4 ≤ k := by have := (Finset.mem_Ico.1 hj).2; omega
  have hop := ae_fourier_kpOpLo_eq_zero hp j (j - 4)
    (isCompact_closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ j))
    (ae_fourier_kpDelta_ball n j uG)
  have hop_ball : ∀ᵐ ζ, ζ ∉ closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ (k - 3)) →
      (𝓕 (kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG)) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace n))) ζ = 0 := by
    filter_upwards [hop] with ζ hζ hnot
    refine hζ fun hmem ↦ hnot ?_
    rcases Set.mem_add.1 hmem with ⟨a, ha, b, hb, rfl⟩
    rw [mem_closedBall_zero_iff] at ha hb ⊢
    have hp1 : (2 : ℝ) ^ (j - 4) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two (by omega)
    have hp2 : 2 * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 3) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ one_le_two (by omega)
    exact (norm_add_le a b).trans (by linarith)
  have hmul := ae_fourier_mul_eq_zero_of_compact_support
    (coeFn_lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
      (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
      (kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG)))
    (isCompact_kpAnn n ((2 : ℝ) ^ (k - 2)) ((2 : ℝ) ^ k))
    (isCompact_closedBall (0 : CoordinateSpace n) ((2 : ℝ) ^ (k - 3)))
    (ae_fourier_kpDelta_ann n k (by omega) uF) hop_ball
  filter_upwards [hmul] with ζ hζ hnot
  refine hζ fun hmem ↦ hnot ?_
  rcases Set.mem_add.1 hmem with ⟨a, ha, b, hb, rfl⟩
  rw [mem_closedBall_zero_iff] at hb
  have hp1 : (2 : ℝ) ^ (k - 2) = 2 * (2 : ℝ) ^ (k - 3) := by
    rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']
  have hp2 : (2 : ℝ) ^ (k - 3) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two (by omega)
  have hp3 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' (2 : ℝ) k
  refine ⟨?_, (norm_add_le a b).trans (by linarith [ha.2])⟩
  have htri : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
    simpa [add_assoc] using norm_add_le (a + b) (-b)
  linarith [ha.1]

private theorem highLow_rem_lo_bound {n : ℕ} {s : ℝ} (hs : 0 < s)
    {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) {C_op C_lp : ℝ} (hC_op : 0 < C_op) (hC_lp : 0 < C_lp)
    (hLo_inf : ∀ (j r : ℕ) (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M : ℝ},
      (∀ᵐ x, ‖u x‖ ≤ M) → ∀ᵐ x, ‖kpOpLo p hp j r u x‖ ≤ C_op * ((2 : ℝ) ^ j) ^ s * M)
    (F : H^{s}(CoordinateSpace n, ℂ))
    (uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {M_f M_g : ℝ} (hMf : 0 ≤ M_f) (hMg : 0 ≤ M_g)
    (hf_le : ∀ᵐ x, ‖(BesselPotentialSpace.inclusion hs.le F).toLp x‖ ≤ M_f)
    (hg_le : ∀ᵐ x, ‖uG x‖ ≤ M_g) (N : ℕ)
    (hsum_F : ∑ k ∈ Finset.Ico 8 (N + 1),
      ((2 : ℝ) ^ k) ^ (2 * s) *
        ‖dyadicBlock (unitDyadicBump n) k (BesselPotentialSpace.inclusion hs.le F).toLp‖ ^ 2 ≤
      C_lp * ‖F‖ ^ 2) :
    ‖∑ k ∈ Finset.Ico 8 (N + 1),
      kpRemLoTerm hp (BesselPotentialSpace.inclusion hs.le F).toLp uG hMf hf_le k‖ ≤
      (Real.sqrt (10 * C_lp) *
          (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - (2 : ℝ) ^ (-s))⁻¹)) *
        ‖F‖ * M_g := by
  let uF := (BesselPotentialSpace.inclusion hs.le F).toLp
  set r_s : ℝ := (2 : ℝ) ^ (-s)
  have hrs0 : 0 ≤ r_s := by positivity
  have hrs1 : r_s < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs)
  have h1rs : 0 < 1 - r_s := sub_pos.mpr hrs1
  have hwLo_norm : ∀ k ∈ Finset.Ico 8 (N + 1),
      ‖kpRemLoTerm hp uF uG hMf hf_le k‖ ≤
        (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - r_s)⁻¹ * M_g) *
          (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖) := fun k _ ↦ by
    have hterm : ∀ j ∈ Finset.Ico 4 (k - 3),
        ‖lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
          (kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG))‖ ≤
        (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) * ((2 : ℝ) ^ j) ^ s *
          ‖dyadicBlock (unitDyadicBump n) k uF‖ := fun j _ ↦ by
      have hlinf := hLo_inf j (j - 4) (dyadicBlock (unitDyadicBump n) j uG)
        (ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg hg_le)
      have hcomm : lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
            (kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG)) =
          lpMulLp (kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG))
            (Lp.aestronglyMeasurable _) hlinf (dyadicBlock (unitDyadicBump n) k uF) := by
        refine Lp.ext ?_
        filter_upwards [coeFn_lpMulLp (dyadicBlock (unitDyadicBump n) k uF) _ _ _,
          coeFn_lpMulLp (kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG)) _ _ _]
          with x h1 h2
        rw [h1, h2, mul_comm]
      rw [hcomm]
      have hbd := norm_lpMulLp_le _ (Lp.aestronglyMeasurable _)
        (by have := dyadicKernelL1_nonneg (unitDyadicBump n); positivity) hlinf
        (dyadicBlock (unitDyadicBump n) k uF)
      exact hbd.trans_eq (by ring)
    have hgeom : ∑ j ∈ Finset.Ico 4 (k - 3), ((2 : ℝ) ^ j) ^ s ≤
        (1 - r_s)⁻¹ * ((2 : ℝ) ^ k) ^ s := by
      have hrew : ∑ j ∈ Finset.Ico 4 (k - 3), ((2 : ℝ) ^ j) ^ s =
          (∑ j ∈ Finset.Ico 4 (k - 3), r_s ^ (k - j)) * ((2 : ℝ) ^ k) ^ s := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := by have := (Finset.mem_Ico.1 hj).2; omega
        dsimp only [r_s]
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) (k - j),
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        congr 1
        rw [Nat.cast_sub hjk]; ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have himg : ∑ j ∈ Finset.Ico 4 (k - 3), r_s ^ (k - j) =
          ∑ m ∈ (Finset.Ico 4 (k - 3)).image (fun j ↦ k - j), r_s ^ m := by
        rw [Finset.sum_image]
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
        dsimp only at heq
        omega
      rw [himg]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (k + 1)) ?_
        (fun m _ _ ↦ pow_nonneg hrs0 m)).trans (sum_pow_range_le_inv_one_sub hrs0 hrs1 (k + 1))
      intro m hm
      rcases Finset.mem_image.1 hm with ⟨j, hj, rfl⟩
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]; omega
    calc ‖kpRemLoTerm hp uF uG hMf hf_le k‖
        ≤ ∑ j ∈ Finset.Ico 4 (k - 3),
            ‖lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
              (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
              (kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico 4 (k - 3),
            (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) * ((2 : ℝ) ^ j) ^ s *
              ‖dyadicBlock (unitDyadicBump n) k uF‖ :=
          Finset.sum_le_sum hterm
      _ = (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) *
            (∑ j ∈ Finset.Ico 4 (k - 3), ((2 : ℝ) ^ j) ^ s) *
              ‖dyadicBlock (unitDyadicBump n) k uF‖ := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) *
            ((1 - r_s)⁻¹ * ((2 : ℝ) ^ k) ^ s) *
              ‖dyadicBlock (unitDyadicBump n) k uF‖ := by
          have := dyadicKernelL1_nonneg (unitDyadicBump n)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgeom (by positivity)) (norm_nonneg _)
      _ = (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - r_s)⁻¹ * M_g) *
            (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖) := by ring
  have horth := norm_sum_sq_le_of_disjoint_fourier_support (D := 5) (Finset.Ico 8 (N + 1))
    (fun k ↦ kpRemLoTerm hp uF uG hMf hf_le k)
    (fun k ↦ kpAnn n ((2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k + 1)))
    (fun k hk ↦ ae_fourier_kpRemLoTerm hp uF uG hMf hf_le (Finset.mem_Ico.1 hk).1)
    (fun k hk k' hk' hdist ↦
      disjoint_kpAnn_dyadic n (by have := (Finset.mem_Ico.1 hk).1; omega)
        (by have := (Finset.mem_Ico.1 hk').1; omega) hdist)
  have hsq : ‖∑ k ∈ Finset.Ico 8 (N + 1), kpRemLoTerm hp uF uG hMf hf_le k‖ ^ 2 ≤
      (Real.sqrt (10 * C_lp) *
          (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - r_s)⁻¹) * ‖F‖ * M_g) ^ 2 := by
    refine horth.trans ?_
    have h1 : ∑ k ∈ Finset.Ico 8 (N + 1), ‖kpRemLoTerm hp uF uG hMf hf_le k‖ ^ 2 ≤
        (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - r_s)⁻¹ * M_g) ^ 2 *
          (C_lp * ‖F‖ ^ 2) := by
      calc ∑ k ∈ Finset.Ico 8 (N + 1), ‖kpRemLoTerm hp uF uG hMf hf_le k‖ ^ 2
          ≤ ∑ k ∈ Finset.Ico 8 (N + 1),
              ((2 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - r_s)⁻¹ * M_g) *
                (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖)) ^ 2 :=
            Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (norm_nonneg _) (hwLo_norm k hk) 2
        _ = (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - r_s)⁻¹ * M_g) ^ 2 *
              ∑ k ∈ Finset.Ico 8 (N + 1),
                ((2 : ℝ) ^ k) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) k uF‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have h2s : (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖) ^ 2 =
                ((2 : ℝ) ^ k) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) k uF‖ ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ k) ^ s) 2,
                ← Real.rpow_mul (by positivity)]
              congr 2; ring
            rw [mul_pow, h2s]
        _ ≤ (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - r_s)⁻¹ * M_g) ^ 2 *
              (C_lp * ‖F‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_F (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    have hcast : (2 * (5 : ℕ) : ℝ) = 10 := by norm_num
    have hsq_rt : Real.sqrt (10 * C_lp) ^ 2 = 10 * C_lp := Real.sq_sqrt (by positivity)
    rw [hcast]
    simp only [mul_pow, hsq_rt]
    ring
  exact (sq_le_sq₀ (norm_nonneg _)
    (by have := dyadicKernelL1_nonneg (unitDyadicBump n); positivity)).1 hsq

private theorem highLow_rem_hi_bound {n : ℕ} {s : ℝ} (hs : 0 < s)
    {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) {C_op C_lp : ℝ} (hC_op : 0 < C_op) (hC_lp : 0 < C_lp)
    (hHi_inf : ∀ (j r : ℕ) (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n))) {M : ℝ},
      (∀ᵐ x, ‖u x‖ ≤ M) →
      ∀ᵐ x, ‖kpOpHi p hp j r u x‖ ≤ C_op * ((2 : ℝ) ^ r)⁻¹ * ((2 : ℝ) ^ j) ^ s * M)
    (F : H^{s}(CoordinateSpace n, ℂ))
    (uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    {M_f M_g : ℝ} (hMf : 0 ≤ M_f) (hMg : 0 ≤ M_g)
    (hf_le : ∀ᵐ x, ‖(BesselPotentialSpace.inclusion hs.le F).toLp x‖ ≤ M_f)
    (hg_le : ∀ᵐ x, ‖uG x‖ ≤ M_g) (N : ℕ)
    (hsum_F : ∑ k ∈ Finset.Ico 8 (N + 1),
      ((2 : ℝ) ^ k) ^ (2 * s) *
        ‖dyadicBlock (unitDyadicBump n) k (BesselPotentialSpace.inclusion hs.le F).toLp‖ ^ 2 ≤
      C_lp * ‖F‖ ^ 2) :
    ‖∑ k ∈ Finset.Ico 8 (N + 1),
      kpRemHiTerm hp (BesselPotentialSpace.inclusion hs.le F).toLp uG hMf hf_le k‖ ≤
      (32 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
        Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * min (1 / 2) s)))⁻¹ * C_lp)) * ‖F‖ * M_g := by
  let uF := (BesselPotentialSpace.inclusion hs.le F).toLp
  set δ : ℝ := min (1 / 2) s
  have hδ_pos : 0 < δ := lt_min (by norm_num) hs
  set r_half : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hrh0 : 0 ≤ r_half := by positivity
  have hrh1 : r_half < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have h1rh : 0 < 1 - r_half := sub_pos.mpr hrh1
  set r_d : ℝ := (2 : ℝ) ^ (-(2 * δ))
  have hrd0 : 0 ≤ r_d := by positivity
  have hrd1 : r_d < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1rd : 0 < 1 - r_d := sub_pos.mpr hrd1
  have hwHi_norm : ∀ k ∈ Finset.Ico 8 (N + 1),
      ‖kpRemHiTerm hp uF uG hMf hf_le k‖ ≤
        (32 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - r_half)⁻¹ * M_g) *
          ((2 : ℝ) ^ (-δ)) ^ k *
          (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖) := fun k _ ↦ by
    have hterm : ∀ j ∈ Finset.Ico 4 (k - 3),
        ‖lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
          (kpOpHi p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG))‖ ≤
        (32 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) * r_half ^ j *
          ((2 : ℝ) ^ (-δ)) ^ k *
          (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖) := fun j hj ↦ by
      have hj4 : 4 ≤ j := (Finset.mem_Ico.1 hj).1
      have hjk : j ≤ k := by have := (Finset.mem_Ico.1 hj).2; omega
      have hlinf := hHi_inf j (j - 4) (dyadicBlock (unitDyadicBump n) j uG)
        (ae_norm_dyadicBlock_le (unitDyadicBump n) j hMg hg_le)
      have hcomm : lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
            (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
            (kpOpHi p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG)) =
          lpMulLp (kpOpHi p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG))
            (Lp.aestronglyMeasurable _) hlinf (dyadicBlock (unitDyadicBump n) k uF) := by
        refine Lp.ext ?_
        filter_upwards [coeFn_lpMulLp (dyadicBlock (unitDyadicBump n) k uF) _ _ _,
          coeFn_lpMulLp (kpOpHi p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG)) _ _ _]
          with x h1 h2
        rw [h1, h2, mul_comm]
      rw [hcomm]
      have hbd := norm_lpMulLp_le _ (Lp.aestronglyMeasurable _)
        (by have := dyadicKernelL1_nonneg (unitDyadicBump n); positivity) hlinf
        (dyadicBlock (unitDyadicBump n) k uF)
      have hpow_j : ((2 : ℝ) ^ (j - 4))⁻¹ = 16 * ((2 : ℝ) ^ j)⁻¹ := by
        have h2j : (2 : ℝ) ^ j = 16 * (2 : ℝ) ^ (j - 4) := by
          conv_lhs => rw [show j = (j - 4) + 4 by omega, pow_add]
          ring
        rw [h2j, mul_inv]; ring
      have hexp : ((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ j) ^ s ≤
          r_half ^ j * ((2 : ℝ) ^ (-δ)) ^ k * ((2 : ℝ) ^ k) ^ s := by
        dsimp only [r_half]
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_neg zero_le_two,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) j,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) k, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
        have hδ2 : δ ≤ s := min_le_right _ _
        have hkj_nn : (0 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
          have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hjk; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      calc ‖lpMulLp _ _ _ (dyadicBlock (unitDyadicBump n) k uF)‖
          ≤ C_op * ((2 : ℝ) ^ (j - 4))⁻¹ * ((2 : ℝ) ^ j) ^ s *
              (2 * dyadicKernelL1 (unitDyadicBump n) * M_g) *
              ‖dyadicBlock (unitDyadicBump n) k uF‖ := hbd
        _ = (32 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) *
              (((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ j) ^ s) *
              ‖dyadicBlock (unitDyadicBump n) k uF‖ := by rw [hpow_j]; ring
        _ ≤ (32 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) *
              (r_half ^ j * ((2 : ℝ) ^ (-δ)) ^ k * ((2 : ℝ) ^ k) ^ s) *
              ‖dyadicBlock (unitDyadicBump n) k uF‖ := by
            have := dyadicKernelL1_nonneg (unitDyadicBump n)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp (by positivity)) (norm_nonneg _)
        _ = (32 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) * r_half ^ j *
              ((2 : ℝ) ^ (-δ)) ^ k *
              (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖) := by ring
    have hgeom_j : ∑ j ∈ Finset.Ico 4 (k - 3), r_half ^ j ≤ (1 - r_half)⁻¹ :=
      (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (k - 3))
        (fun j hj ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
        (fun _ _ _ ↦ pow_nonneg hrh0 _)).trans
        (sum_pow_range_le_inv_one_sub hrh0 hrh1 (k - 3))
    calc ‖kpRemHiTerm hp uF uG hMf hf_le k‖
        ≤ ∑ j ∈ Finset.Ico 4 (k - 3),
            ‖lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
              (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
              (kpOpHi p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico 4 (k - 3),
            (32 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) * r_half ^ j *
              ((2 : ℝ) ^ (-δ)) ^ k *
              (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖) :=
          Finset.sum_le_sum hterm
      _ = (32 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) *
            (∑ j ∈ Finset.Ico 4 (k - 3), r_half ^ j) *
            ((2 : ℝ) ^ (-δ)) ^ k *
            (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      _ ≤ (32 * C_op * dyadicKernelL1 (unitDyadicBump n) * M_g) * (1 - r_half)⁻¹ *
            ((2 : ℝ) ^ (-δ)) ^ k *
            (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖) := by
          have := dyadicKernelL1_nonneg (unitDyadicBump n)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgeom_j (by positivity)) (by positivity)) (by positivity)
      _ = (32 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - r_half)⁻¹ * M_g) *
            ((2 : ℝ) ^ (-δ)) ^ k *
            (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 8 (N + 1))
    (fun k ↦ ((2 : ℝ) ^ (-δ)) ^ k)
    (fun k ↦ ((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖)
  have hgeom_k : ∑ k ∈ Finset.Ico 8 (N + 1), (((2 : ℝ) ^ (-δ)) ^ k) ^ 2 ≤ (1 - r_d)⁻¹ := by
    have hrew : ∀ k : ℕ, (((2 : ℝ) ^ (-δ)) ^ k) ^ 2 = r_d ^ k := fun k ↦ by
      dsimp only [r_d]
      rw [← pow_mul, mul_comm k 2, pow_mul]
      congr 1
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) 2, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    simp_rw [hrew]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (N + 1))
      (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
      (fun _ _ _ ↦ pow_nonneg hrd0 _)).trans (sum_pow_range_le_inv_one_sub hrd0 hrd1 (N + 1))
  have hsum_hi_sq : (∑ k ∈ Finset.Ico 8 (N + 1),
      ((2 : ℝ) ^ (-δ)) ^ k *
        (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖)) ^ 2 ≤
      (Real.sqrt ((1 - r_d)⁻¹ * C_lp) * ‖F‖) ^ 2 := by
    refine hcs.trans ?_
    have h2 : ∑ k ∈ Finset.Ico 8 (N + 1),
        (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖) ^ 2 ≤ C_lp * ‖F‖ ^ 2 := by
      refine (le_of_eq ?_).trans hsum_F
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, ← Real.rpow_natCast (((2 : ℝ) ^ k) ^ s) 2, ← Real.rpow_mul (by positivity)]
      congr 2; ring
    refine (mul_le_mul hgeom_k h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity)).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hsum_hi := (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (by positivity)).1 hsum_hi_sq
  calc ‖∑ k ∈ Finset.Ico 8 (N + 1), kpRemHiTerm hp uF uG hMf hf_le k‖
      ≤ ∑ k ∈ Finset.Ico 8 (N + 1), ‖kpRemHiTerm hp uF uG hMf hf_le k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Ico 8 (N + 1),
          (32 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - r_half)⁻¹ * M_g) *
            (((2 : ℝ) ^ (-δ)) ^ k *
              (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖)) :=
        Finset.sum_le_sum fun k hk ↦ (hwHi_norm k hk).trans_eq (by ring)
    _ = (32 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - r_half)⁻¹ * M_g) *
          ∑ k ∈ Finset.Ico 8 (N + 1),
            ((2 : ℝ) ^ (-δ)) ^ k *
              (((2 : ℝ) ^ k) ^ s * ‖dyadicBlock (unitDyadicBump n) k uF‖) := by
        rw [← Finset.mul_sum]
    _ ≤ (32 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - r_half)⁻¹ * M_g) *
          (Real.sqrt ((1 - r_d)⁻¹ * C_lp) * ‖F‖) :=
        mul_le_mul_of_nonneg_left hsum_hi
          (by have := dyadicKernelL1_nonneg (unitDyadicBump n); positivity)
    _ = (32 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - r_half)⁻¹ *
          Real.sqrt ((1 - r_d)⁻¹ * C_lp)) * ‖F‖ * M_g := by ring

/-- Uniform `L²` bound on the high–low remainder `I_{5a}`:
`∑_{k=8}^N ∑_{j=4}^{k-4} Δ_k uF · P_j(Δ_j uG)`. -/
theorem exists_norm_highLow_rem_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    {p : Symbol n ℂ ℂ s} (hp : p.IsUniform) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : H^{s}(CoordinateSpace n, ℂ))
        (uG : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
        {M_f M_g : ℝ} (hMf : 0 ≤ M_f), 0 ≤ M_g →
        (hf_le : ∀ᵐ x, ‖(BesselPotentialSpace.inclusion hs.le F).toLp x‖ ≤ M_f) →
        (∀ᵐ x, ‖uG x‖ ≤ M_g) → ∀ (N : ℕ),
        let uF := (BesselPotentialSpace.inclusion hs.le F).toLp
        ‖∑ k ∈ Finset.Ico 8 (N + 1),
          ∑ j ∈ Finset.Ico 4 (k - 3),
            lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
              (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
              ((kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
                (dyadicBlock (unitDyadicBump n) j uG))‖ ≤
          C * ‖F‖ * M_g := by
  obtain ⟨C_op, hC_op_pos, _, _, _, _, hLo_inf, hHi_inf⟩ := exists_kpOp_bounds hp
  obtain ⟨C_lp, hC_lp_pos, hlp⟩ :=
    exists_sum_two_pow_mul_norm_dyadicBlock_sq_le (unitDyadicBump n) s
  set K_lo : ℝ := Real.sqrt (10 * C_lp) *
    (2 * C_op * dyadicKernelL1 (unitDyadicBump n) * (1 - (2 : ℝ) ^ (-s))⁻¹)
  set K_hi : ℝ := 32 * C_op * dyadicKernelL1 (unitDyadicBump n) *
    (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ *
    Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * min (1 / 2) s)))⁻¹ * C_lp)
  set K₀ : ℝ := K_lo + K_hi + 1
  have h1rs : 0 < 1 - (2 : ℝ) ^ (-s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs))
  have h1rh : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  have hK₀_pos : 0 < K₀ := by
    have := dyadicKernelL1_nonneg (unitDyadicBump n); positivity
  refine ⟨K₀, hK₀_pos, ?_⟩
  intro F uG M_f M_g hMf hMg hf_le hg_le N uF
  have hsplit : ∀ k,
      ∑ j ∈ Finset.Ico 4 (k - 3),
        lpMulLp (dyadicBlock (unitDyadicBump n) k uF) (Lp.aestronglyMeasurable _)
          (ae_norm_dyadicBlock_le (unitDyadicBump n) k hMf hf_le)
          ((kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
            (dyadicBlock (unitDyadicBump n) j uG)) =
      kpRemLoTerm hp uF uG hMf hf_le k + kpRemHiTerm hp uF uG hMf hf_le k := fun k ↦ by
    dsimp only [kpRemLoTerm, kpRemHiTerm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hadd := kpOpLo_add_kpOpHi hp j (j - 4)
    have h2 : (kpPiece p j).quantizeLp 2 (by linarith) (kpPiece_isUniform hp j)
        (dyadicBlock (unitDyadicBump n) j uG) =
        kpOpLo p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG) +
          kpOpHi p hp j (j - 4) (dyadicBlock (unitDyadicBump n) j uG) := by
      rw [← hadd]; rfl
    rw [h2, lpMulLp_add_right]
  have hsum_F : ∑ k ∈ Finset.Ico 8 (N + 1),
      ((2 : ℝ) ^ k) ^ (2 * s) * ‖dyadicBlock (unitDyadicBump n) k uF‖ ^ 2 ≤ C_lp * ‖F‖ ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (N + 1))
      (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
      (fun _ _ _ ↦ by positivity)).trans ?_
    have h := hlp hs.le le_rfl F (N + 1)
    rw [BesselPotentialSpace.inclusion_self] at h
    exact h
  have hlo := highLow_rem_lo_bound hs hp hC_op_pos hC_lp_pos hLo_inf F uG hMf hMg hf_le hg_le N
    hsum_F
  have hhi := highLow_rem_hi_bound hs hp hC_op_pos hC_lp_pos hHi_inf F uG hMf hMg hf_le hg_le N
    hsum_F
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  calc ‖∑ k ∈ Finset.Ico 8 (N + 1), kpRemLoTerm hp uF uG hMf hf_le k +
          ∑ k ∈ Finset.Ico 8 (N + 1), kpRemHiTerm hp uF uG hMf hf_le k‖
      ≤ ‖∑ k ∈ Finset.Ico 8 (N + 1), kpRemLoTerm hp uF uG hMf hf_le k‖ +
          ‖∑ k ∈ Finset.Ico 8 (N + 1), kpRemHiTerm hp uF uG hMf hf_le k‖ :=
        norm_add_le _ _
    _ ≤ (K_lo + K_hi) * ‖F‖ * M_g := by dsimp only [K_lo, K_hi]; linarith
    _ ≤ K₀ * ‖F‖ * M_g := by
        have hle : K_lo + K_hi ≤ K₀ := by dsimp only [K₀]; linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) hMg

end TauCeti
