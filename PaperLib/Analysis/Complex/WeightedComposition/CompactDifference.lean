/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedComposition.Basic
public import PaperLib.Analysis.Complex.WeightedComposition.EssentiallyLinearFractional

import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic

/-!
# Bourdon's Compact Difference Theorem for Weighted Composition Operators on `H²`

This module proves Bourdon's Compact Difference Theorem (Bourdon, *J. Operator Theory* **67**
(2012), 537–560) on the boundary Hardy Hilbert space `TauCeti.HardySpace` (`H²`) of the open unit
disk `Metric.ball (0 : ℂ) 1` under standard Lean axioms: whenever `φ` is an essentially linear
fractional holomorphic self-map with interior limit `1` at `1` and `ψ ∈ H^∞(ball 0 1)` is
continuous at `1` within `insert 1 (ball 0 1)`, `W_{ψ, φ} - ψ 1 • C_φ` is compact on `H²`.
Consequently, Calkin cosets, essential norms, Fredholm essential spectra, and Weyl spectra
coincide, and under uniformly convergent iteration `φ^[n] → 1` on `ball 0 1` one obtains
`σ(W_{ψ, φ}) = σ(ψ 1 • C_φ)` whenever `σ_e(C_φ) = σ(C_φ)`.

## Main results

- `PaperLib.HardySpace.weightedCompositionOp_add`,
  `PaperLib.HardySpace.weightedCompositionOp_sub`,
  `PaperLib.HardySpace.weightedCompositionOp_smul`,
  `PaperLib.HardySpace.weightedCompositionOp_sub_smul`: weight linearity and symbol subtraction.
- `PaperLib.HardySpace.isCompactOperator_weightedCompositionOp_of_tendsto_zero`,
  `PaperLib.HardySpace.isCompactOperator_weightedCompositionOp_sub_smul`: Bourdon's Compact
  Difference Theorem via finite-rank Fourier projections and `ℓ²` geometric tail estimates.
- `PaperLib.HardySpace.calkinMk_weightedCompositionOp_eq_smul`,
  `PaperLib.HardySpace.essentialNorm_weightedCompositionOp_eq`,
  `PaperLib.HardySpace.essentialSpectrum_weightedCompositionOp_eq`,
  `PaperLib.HardySpace.weylSpectrum_weightedCompositionOp_eq`: Calkin congruence and spectral/norm
  invariance.
- `PaperLib.HardySpace.spectrum_weightedCompositionOp_eq_of_essentialSpectrum_eq`: spectral pinch
  theorem under uniformly convergent iteration `φ^[n] → 1`.
- `PaperLib.HardySpace.isCompactOperator_and_ne_zero_parabolicLinFrac`,
  `PaperLib.HardySpace.not_isCompactOperator_weightedCompositionOp_id_sub_smul`: parabolic
  non-vacuity witness and sharpness counterexample for `id`.

## References

- P. S. Bourdon, *J. Operator Theory* **67** (2012), 537–560.
- J. Moorhouse, *Compact differences of composition operators*, J. Funct. Anal. **219** (2005),
  no. 1, 70–92, `doi:10.1016/j.jfa.2004.01.012`.
- P. S. Bourdon, *Components of linear-fractional composition operators*, J. Math. Anal. Appl.
  **279** (2003), no. 1, 228–245, `doi:10.1016/s0022-247x(03)00004-0`.
- J. H. Shapiro, *Composition Operators and Classical Function Theory*, Springer, 1993,
  `doi:10.1007/978-1-4612-0887-7`.
- R. K. Singh and J. S. Manhas, *Composition Operators on Function Spaces*, North-Holland, 1993,
  `doi:10.1016/s0304-0208(08)x7086-0`.
- M. Rosenblum and J. Rovnyak, *Topics in Hardy Classes and Univalent Functions*, Birkhäuser,
  1994, `doi:10.1007/978-3-0348-8520-1`.
-/

public section

noncomputable section

open _root_.Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace PaperLib.HardySpace

open _root_.TauCeti _root_.TauCeti.HardySpace PaperLib.Complex

/-! ### 1. Weight Linearity of `weightedCompositionOp` and Finite-Section Tail Estimates -/

section WeightLinearityAndTail

/-- Additivity of `weightedCompositionOp` in the analytic weight symbol. -/
theorem weightedCompositionOp_add {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : IsBoundedHolomorphicOn (ball 0 1) ψ₁)
    (hψ₂ : IsBoundedHolomorphicOn (ball 0 1) ψ₂) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    weightedCompositionOp (ψ₁ + ψ₂) (hψ₁.add hψ₂) φ hφdiff hφmaps =
      weightedCompositionOp ψ₁ hψ₁ φ hφdiff hφmaps +
        weightedCompositionOp ψ₂ hψ₂ φ hφdiff hφmaps := by
  rw [weightedCompositionOp_def, weightedCompositionOp_def, weightedCompositionOp_def,
    analyticToeplitz_add, ContinuousLinearMap.add_comp]

/-- Subtraction of analytic weights corresponds to subtraction of weighted composition operators. -/
theorem weightedCompositionOp_sub {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : IsBoundedHolomorphicOn (ball 0 1) ψ₁)
    (hψ₂ : IsBoundedHolomorphicOn (ball 0 1) ψ₂) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    weightedCompositionOp (ψ₁ - ψ₂) (hψ₁.sub hψ₂) φ hφdiff hφmaps =
      weightedCompositionOp ψ₁ hψ₁ φ hφdiff hφmaps -
        weightedCompositionOp ψ₂ hψ₂ φ hφdiff hφmaps := by
  rw [weightedCompositionOp_def, weightedCompositionOp_def, weightedCompositionOp_def,
    analyticToeplitz_sub, ContinuousLinearMap.sub_comp]

/-- Complex scalar homogeneity of `weightedCompositionOp` in the analytic weight symbol. -/
theorem weightedCompositionOp_smul (c : ℂ) {ψ : ℂ → ℂ}
    (hψ : IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    weightedCompositionOp (c • ψ) (hψ.smul c) φ hφdiff hφmaps =
      c • weightedCompositionOp ψ hψ φ hφdiff hφmaps := by
  rw [weightedCompositionOp_def, weightedCompositionOp_def, analyticToeplitz_smul,
    ContinuousLinearMap.smul_comp]

/-- Subtracting `c • C_φ` from `W_{ψ, φ}` shifts the analytic weight symbol by `-c`. -/
theorem weightedCompositionOp_sub_smul {ψ : ℂ → ℂ}
    (hψ : IsBoundedHolomorphicOn (ball 0 1) ψ) (c : ℂ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    weightedCompositionOp ψ hψ φ hφdiff hφmaps - c • compositionOp φ hφdiff hφmaps =
      weightedCompositionOp (fun z ↦ ψ z - c)
        (hψ.sub (isBoundedHolomorphicOn_const (ball 0 1) c)) φ hφdiff hφmaps := by
  have hsub := weightedCompositionOp_sub hψ
    (isBoundedHolomorphicOn_const (ball 0 1) c) hφdiff hφmaps
  rwa [weightedCompositionOp_const, eq_comm] at hsub

private lemma isCompactOperator_comp_finiteProjection (T : HardySpace →L[ℂ] HardySpace) (n : ℕ) :
    IsCompactOperator (T.comp (hardyBasis.finiteProjection n)) := by
  rw [← hardyBasis.finiteInclusion_comp_coordinateCutoff n, ← ContinuousLinearMap.comp_assoc]
  exact ((isCompactOperator_of_locallyCompactSpace_rng
    (hardyBasis.finiteInclusion n).toContinuousLinearMap).clm_comp T).comp_clm
    (hardyBasis.coordinateCutoff n)

private lemma hardyBasis_repr_sub_finiteProjection (n : ℕ) (x : HardySpace) (i : ℕ) :
    hardyBasis.repr (x - hardyBasis.finiteProjection n x) i =
      if i < n + 1 then 0 else hardyBasis.repr x i := by
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hardyBasis.repr_finiteProjection]; split_ifs <;> simp

private lemma norm_sq_sub_finiteProjection_le (n : ℕ) (x : HardySpace) :
    ‖x - hardyBasis.finiteProjection n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  set g := x - hardyBasis.finiteProjection n x
  have hg := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyBasis.repr g)
  have hx := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyBasis.repr x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hg hx
  rw [hg, hx]
  have hg_s : Summable fun i : ℕ ↦ ‖hardyBasis.repr g i‖ ^ 2 := by
    simpa [Real.rpow_two] using (lp.memℓp (hardyBasis.repr g)).summable (by norm_num)
  have hx_s : Summable fun i : ℕ ↦ ‖hardyBasis.repr x i‖ ^ 2 := by
    simpa [Real.rpow_two] using (lp.memℓp (hardyBasis.repr x)).summable (by norm_num)
  refine hg_s.tsum_le_tsum (fun i ↦ ?_) hx_s
  rw [hardyBasis_repr_sub_finiteProjection]; split_ifs; · simp
  exact le_rfl

private lemma norm_sq_diskFunction_sub_finiteProjection_le (n : ℕ) (x : HardySpace) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖(x - hardyBasis.finiteProjection n x).diskFunction w‖ ^ 2 ≤
      (R ^ (2 * (n + 1)) / (1 - R ^ 2)) * ‖x‖ ^ 2 := by
  set g := x - hardyBasis.finiteProjection n x
  have hR2 : R ^ 2 < 1 := by nlinarith
  set rseq : ℕ → ℝ := fun i ↦ if i < n + 1 then 0 else (R ^ 2) ^ i
  have hr_sum : Summable rseq := Summable.of_nonneg_of_le
    (fun i ↦ by dsimp [rseq]; split_ifs <;> positivity)
    (fun i ↦ by dsimp [rseq]; split_ifs; · positivity
                exact le_rfl) (summable_geometric_of_lt_one (sq_nonneg R) hR2)
  have hr_tsum : ∑' i : ℕ, rseq i = R ^ (2 * (n + 1)) / (1 - R ^ 2) := by
    rw [← hr_sum.sum_add_tsum_nat_add (n + 1),
      Finset.sum_eq_zero fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi), zero_add,
      show (fun j : ℕ ↦ rseq (j + (n + 1))) = fun j ↦ R ^ (2 * (n + 1)) * (R ^ 2) ^ j from
        funext fun j ↦ by
          rw [show rseq (j + (n + 1)) = (R ^ 2) ^ (j + (n + 1)) from ite_eq_right (by omega),
            pow_add, mul_comm, ← pow_mul],
      tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg R) hR2, div_eq_mul_inv]
  let kseq : ℕ → ℂ := fun i ↦ if i < n + 1 then 0 else (starRingEnd ℂ w) ^ i
  have hk_le : ∀ i : ℕ, ‖kseq i‖ ^ 2 ≤ rseq i := fun i ↦ by
    dsimp [kseq, rseq]; split_ifs; · simp
    rw [norm_pow, _root_.Complex.norm_conj, ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg w) hw 2) i
  have hk_sum : Summable fun i : ℕ ↦ ‖kseq i‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hk_le hr_sum
  let k : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨kseq, memℓp_gen (by simpa [Real.rpow_two] using hk_sum)⟩
  have hk_norm_sq : ‖k‖ ^ 2 ≤ R ^ (2 * (n + 1)) / (1 - R ^ 2) := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) k
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [h, ← hr_tsum]; exact hk_sum.tsum_le_tsum hk_le hr_sum
  have hinner : ⟪k, hardyBasis.repr g⟫_ℂ = g.diskFunction w := by
    rw [lp.inner_eq_tsum, diskFunction_def]
    refine tsum_congr fun i ↦ ?_
    rw [← hardyBasis_repr]
    change ⟪kseq i, hardyBasis.repr g i⟫_ℂ = hardyBasis.repr g i * w ^ i
    rw [RCLike.inner_apply, hardyBasis_repr_sub_finiteProjection]; dsimp [kseq]; split_ifs; · simp
    rw [← map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have hcs : ‖g.diskFunction w‖ ≤ ‖k‖ * ‖g‖ := by
    rw [← hinner, ← LinearIsometryEquiv.norm_map hardyBasis.repr g]
    exact norm_inner_le_norm k (hardyBasis.repr g)
  exact ((pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans_eq (mul_pow _ _ 2)).trans
    (mul_le_mul hk_norm_sq (norm_sq_sub_finiteProjection_le n x) (sq_nonneg _)
      (div_nonneg (pow_nonneg hR0 _) (sub_pos.mpr hR2).le))

end WeightLinearityAndTail

/-! ### 2. Bourdon's Compact Difference Theorem and Calkin / Spectral Consequences -/

section BourdonCompactDifference

/-- **Vanishing-weight compactness for essentially linear fractional symbols**: if `φ` is an
essentially linear fractional self-map of `ball 0 1` with interior limit `1` at `1`, and
`u ∈ H^∞(ball 0 1)` has interior limit `0` at `1`, then `W_{u, φ}` is compact on `HardySpace`. -/
theorem isCompactOperator_weightedCompositionOp_of_tendsto_zero
    {φ : ℂ → ℂ} (hφ : IsEssentiallyLinearFractional φ)
    (hfix : Tendsto φ (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1))
    {u : ℂ → ℂ} (hu : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) u)
    (hu0 : Tendsto u (𝓝[ball (0 : ℂ) 1] 1) (𝓝 0)) :
    IsCompactOperator (weightedCompositionOp u hu φ hφ.differentiableOn hφ.mapsTo) := by
  set T := weightedCompositionOp u hu φ hφ.differentiableOn hφ.mapsTo
  set C := compositionOp φ hφ.differentiableOn hφ.mapsTo
  rcases hu.2 with ⟨M, _, hMb⟩
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun n : ℕ ↦ T.comp (hardyBasis.finiteProjection n)) ?_
    (Eventually.of_forall (isCompactOperator_comp_finiteProjection T))
  rw [Metric.tendsto_nhds]; intro η hη
  set ε : ℝ := η / (2 * (‖C‖ + 1))
  have hC1_pos : 0 < ‖C‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨δ, hδ, hu_δ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hu0 ε hε
  obtain ⟨R, hR1, hR0, hR_bound⟩ := exists_norm_le_lt_one_of_dist_ge hφ hfix hδ
  have hR2 : R ^ 2 < 1 := by nlinarith
  have hop_le : ∀ n : ℕ, ‖T.comp (hardyBasis.finiteProjection n) - T‖ ≤
      √(ε ^ 2 * ‖C‖ ^ 2 + M ^ 2 * (R ^ (2 * (n + 1)) / (1 - R ^ 2))) := fun n ↦ by
    rw [norm_sub_rev]
    set Kn : ℝ := M ^ 2 * (R ^ (2 * (n + 1)) / (1 - R ^ 2))
    have hKn0 : 0 ≤ Kn :=
      mul_nonneg (sq_nonneg M) (div_nonneg (pow_nonneg hR0 _) (sub_pos.mpr hR2).le)
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    set g : HardySpace := x - hardyBasis.finiteProjection n x
    rw [show (T - T.comp (hardyBasis.finiteProjection n)) x = T g by
      rw [sub_apply, ContinuousLinearMap.comp_apply, ← map_sub]]
    have hpt : ∀ z ∈ ball (0 : ℂ) 1,
        ‖(T g).diskFunction z‖ ^ 2 ≤ ε ^ 2 * ‖(C g).diskFunction z‖ ^ 2 + Kn * ‖x‖ ^ 2 :=
      fun z hz ↦ by
        rw [diskFunction_weightedCompositionOp hu hφ.differentiableOn hφ.mapsTo g hz,
          norm_mul, mul_pow]
        rcases lt_or_ge ‖z - 1‖ δ with hz_lt | hz_ge
        · have huz : ‖u z‖ ≤ ε := by
            simpa [dist_eq_norm] using (hu_δ hz (by simpa [dist_eq_norm] using hz_lt)).le
          rw [← diskFunction_compositionOp hφ.differentiableOn hφ.mapsTo g hz]
          linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) huz 2)
            (sq_nonneg ‖(C g).diskFunction z‖), mul_nonneg hKn0 (sq_nonneg ‖x‖)]
        · have hmul : ‖u z‖ ^ 2 * ‖g.diskFunction (φ z)‖ ^ 2 ≤ Kn * ‖x‖ ^ 2 :=
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hMb z hz) 2)
              (norm_sq_diskFunction_sub_finiteProjection_le n x hR0 hR1 (hR_bound z hz hz_ge))
              (sq_nonneg _) (sq_nonneg M)).trans_eq (by ring)
          linarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖(C g).diskFunction z‖)]
    have hTg_sq : ‖T g‖ ^ 2 ≤ ε ^ 2 * ‖C g‖ ^ 2 + Kn * ‖x‖ ^ 2 := by
      refine le_of_tendsto_of_tendsto (T g).tendsto_circleAverage_norm_sq_diskFunction
        (((C g).tendsto_circleAverage_norm_sq_diskFunction.const_mul (ε ^ 2)).add_const _) ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r ⟨hr0, hr1⟩
      have hsp : sphere (0 : ℂ) |r| ⊆ ball 0 1 := by
        rw [abs_of_nonneg hr0.le]; exact sphere_subset_ball hr1
      have h1_int : CircleIntegrable (fun z ↦ ‖(T g).diskFunction z‖ ^ 2) 0 r :=
        (((T g).differentiableOn_diskFunction.continuousOn.mono hsp).norm.pow 2).circleIntegrable'
      have hC_int : CircleIntegrable (fun z ↦ ε ^ 2 * ‖(C g).diskFunction z‖ ^ 2) 0 r :=
        (continuousOn_const.mul
          (((C g).differentiableOn_diskFunction.continuousOn.mono hsp).norm.pow
            2)).circleIntegrable'
      have hsmul := Real.circleAverage_fun_smul (a := ε ^ 2)
        (f := fun z ↦ ‖(C g).diskFunction z‖ ^ 2) (c := 0) (R := r)
      simp only [smul_eq_mul] at hsmul
      rw [← Real.circleAverage_const (Kn * ‖x‖ ^ 2) 0 r, ← hsmul,
        ← Real.circleAverage_fun_add hC_int continuousOn_const.circleIntegrable']
      exact Real.circleAverage_mono h1_int (hC_int.add continuousOn_const.circleIntegrable')
        fun z hz ↦ hpt z (hsp hz)
    have hCg_sq : ‖C g‖ ^ 2 ≤ ‖C‖ ^ 2 * ‖x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm g) 2).trans ((mul_pow _ _ 2).le.trans
        (mul_le_mul_of_nonneg_left (norm_sq_sub_finiteProjection_le n x) (sq_nonneg _)))
    have hsqrt := Real.sqrt_le_sqrt
      (by nlinarith [sq_nonneg ε] : ‖T g‖ ^ 2 ≤ (ε ^ 2 * ‖C‖ ^ 2 + Kn) * ‖x‖ ^ 2)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (add_nonneg (by positivity) hKn0),
      Real.sqrt_sq (norm_nonneg x)] at hsqrt
  have hpow_lim : Tendsto (fun n : ℕ ↦ R ^ (2 * (n + 1))) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg R) hR2).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ (pow_mul R 2 (n + 1)).symm
  have hB_lim : Tendsto
      (fun n : ℕ ↦ √(ε ^ 2 * ‖C‖ ^ 2 + M ^ 2 * (R ^ (2 * (n + 1)) / (1 - R ^ 2))))
      atTop (𝓝 (ε * ‖C‖)) := by
    have htail0 : Tendsto (fun n : ℕ ↦ M ^ 2 * (R ^ (2 * (n + 1)) / (1 - R ^ 2))) atTop (𝓝 0) := by
      simpa using (hpow_lim.div_const (1 - R ^ 2)).const_mul (M ^ 2)
    have hsum_lim := htail0.const_add (ε ^ 2 * ‖C‖ ^ 2); rw [add_zero] at hsum_lim
    have hsqrt_lim := (Real.continuous_sqrt.tendsto _).comp hsum_lim
    rwa [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le,
      Real.sqrt_sq (norm_nonneg C)] at hsqrt_lim
  have hεC_lt : ε * ‖C‖ < η := by
    have h1 : ε * ‖C‖ < ε * (‖C‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖C‖) hε
    have h2 : ε * (‖C‖ + 1) = η / 2 := by simp only [ε]; field_simp [hC1_pos.ne']
    linarith
  filter_upwards [hB_lim.eventually (gt_mem_nhds hεC_lt)] with n hn
  rw [dist_eq_norm]; exact (hop_le n).trans_lt hn

/-- **Bourdon's Compact Difference Theorem** (Bourdon, *J. Operator Theory* **67** (2012),
537–560): if `φ` is an essentially linear fractional holomorphic self-map of `Metric.ball (0 : ℂ) 1`
with interior limit `1` at `1`, and `ψ ∈ H^∞(Metric.ball (0 : ℂ) 1)` is continuous at `1` within
`insert 1 (Metric.ball (0 : ℂ) 1)`, then `W_{ψ, φ} - ψ 1 • C_φ` is compact on `HardySpace`. -/
theorem isCompactOperator_weightedCompositionOp_sub_smul
    {φ : ℂ → ℂ} (hφ : IsEssentiallyLinearFractional φ)
    (hfix : Filter.Tendsto φ (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 1))
    {ψ : ℂ → ℂ} (hψ : IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) ψ)
    (hcont : ContinuousWithinAt ψ (insert (1 : ℂ) (Metric.ball (0 : ℂ) 1)) 1) :
    IsCompactOperator
      (weightedCompositionOp ψ hψ φ hφ.differentiableOn hφ.mapsTo -
        ψ 1 • compositionOp φ hφ.differentiableOn hφ.mapsTo) := by
  rw [weightedCompositionOp_sub_smul hψ (ψ 1) hφ.differentiableOn hφ.mapsTo]
  refine isCompactOperator_weightedCompositionOp_of_tendsto_zero hφ hfix _ ?_
  simpa only [sub_self] using (continuousWithinAt_insert_self.mp hcont).sub_const (ψ 1)

/-- **Calkin congruence for weighted composition operators**: under the hypotheses of Bourdon's
Compact Difference Theorem, `W_{ψ, φ}` and `ψ 1 • C_φ` define the same coset in
`ContinuousLinearMap.CalkinAlgebra ℂ HardySpace`. -/
theorem calkinMk_weightedCompositionOp_eq_smul
    {φ : ℂ → ℂ} (hφ : IsEssentiallyLinearFractional φ)
    (hfix : Filter.Tendsto φ (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 1))
    {ψ : ℂ → ℂ} (hψ : IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) ψ)
    (hcont : ContinuousWithinAt ψ (insert (1 : ℂ) (Metric.ball (0 : ℂ) 1)) 1) :
    ContinuousLinearMap.calkinMk ℂ HardySpace
        (weightedCompositionOp ψ hψ φ hφ.differentiableOn hφ.mapsTo) =
      ψ 1 • ContinuousLinearMap.calkinMk ℂ HardySpace
        (compositionOp φ hφ.differentiableOn hφ.mapsTo) := by
  rw [← map_smul, ContinuousLinearMap.calkinMk_eq_iff]
  exact isCompactOperator_weightedCompositionOp_sub_smul hφ hfix hψ hcont

/-- **Essential-norm scaling for weighted composition operators**: under the hypotheses of Bourdon's
Compact Difference Theorem, `‖W_{ψ, φ}‖_ess = ‖ψ 1‖ * ‖C_φ‖_ess`. -/
theorem essentialNorm_weightedCompositionOp_eq
    {φ : ℂ → ℂ} (hφ : IsEssentiallyLinearFractional φ)
    (hfix : Filter.Tendsto φ (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 1))
    {ψ : ℂ → ℂ} (hψ : IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) ψ)
    (hcont : ContinuousWithinAt ψ (insert (1 : ℂ) (Metric.ball (0 : ℂ) 1)) 1) :
    (weightedCompositionOp ψ hψ φ hφ.differentiableOn hφ.mapsTo).essentialNorm =
      ‖ψ 1‖ * (compositionOp φ hφ.differentiableOn hφ.mapsTo).essentialNorm := by
  set W := weightedCompositionOp ψ hψ φ hφ.differentiableOn hφ.mapsTo
  set S := ψ 1 • compositionOp φ hφ.differentiableOn hφ.mapsTo
  rw [show W = S + (W - S) from (add_sub_cancel S W).symm,
    ContinuousLinearMap.essentialNorm_add_of_isCompactOperator S
      (isCompactOperator_weightedCompositionOp_sub_smul hφ hfix hψ hcont),
    ContinuousLinearMap.essentialNorm_smul]

/-- **Fredholm essential spectrum equality for weighted composition operators** (Bourdon,
*J. Operator Theory* **67** (2012), 537–560): if `φ` is essentially linear fractional with interior
limit `1` at `1` and `ψ ∈ H^∞(ball 0 1)` is continuous at `1` within `insert 1 (ball 0 1)`, then
`σ_e(W_{ψ, φ}) = σ_e(ψ 1 • C_φ)`. -/
theorem essentialSpectrum_weightedCompositionOp_eq
    {φ : ℂ → ℂ} (hφ : IsEssentiallyLinearFractional φ)
    (hfix : Filter.Tendsto φ (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 1))
    {ψ : ℂ → ℂ} (hψ : IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) ψ)
    (hcont : ContinuousWithinAt ψ (insert (1 : ℂ) (Metric.ball (0 : ℂ) 1)) 1) :
    (weightedCompositionOp ψ hψ φ hφ.differentiableOn hφ.mapsTo).essentialSpectrum ℂ =
      (ψ 1 • compositionOp φ hφ.differentiableOn hφ.mapsTo).essentialSpectrum ℂ := by
  rw [ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk,
    ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk,
    calkinMk_weightedCompositionOp_eq_smul hφ hfix hψ hcont, map_smul]

/-- **Weyl spectrum equality for weighted composition operators**: under the hypotheses of Bourdon's
Compact Difference Theorem, `σ_W(W_{ψ, φ}) = σ_W(ψ 1 • C_φ)`. -/
theorem weylSpectrum_weightedCompositionOp_eq
    {φ : ℂ → ℂ} (hφ : IsEssentiallyLinearFractional φ)
    (hfix : Filter.Tendsto φ (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 1))
    {ψ : ℂ → ℂ} (hψ : IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) ψ)
    (hcont : ContinuousWithinAt ψ (insert (1 : ℂ) (Metric.ball (0 : ℂ) 1)) 1) :
    (weightedCompositionOp ψ hψ φ hφ.differentiableOn hφ.mapsTo).weylSpectrum ℂ =
      (ψ 1 • compositionOp φ hφ.differentiableOn hφ.mapsTo).weylSpectrum ℂ := by
  set W := weightedCompositionOp ψ hψ φ hφ.differentiableOn hφ.mapsTo
  set S := ψ 1 • compositionOp φ hφ.differentiableOn hφ.mapsTo
  rw [show W = S + (W - S) from (add_sub_cancel S W).symm,
    ContinuousLinearMap.weylSpectrum_add_of_isCompactOperator S
      (isCompactOperator_weightedCompositionOp_sub_smul hφ hfix hψ hcont)]

/-- **Spectral pinch theorem under uniformly convergent iteration and essential linear
fractionality**: if `φ` is essentially linear fractional with interior limit `1` at `1`, its
iterates `φ^[n]` converge uniformly to `1` on `ball 0 1`, `ψ ∈ H^∞(ball 0 1)` is continuous at `1`
within `insert 1 (ball 0 1)`, and `σ_e(C_φ) = σ(C_φ)`, then `σ(W_{ψ, φ}) = σ(ψ 1 • C_φ)`. -/
theorem spectrum_weightedCompositionOp_eq_of_essentialSpectrum_eq
    {φ : ℂ → ℂ} (hφ : IsEssentiallyLinearFractional φ)
    (hfix : Filter.Tendsto φ (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 1))
    (huci : TendstoUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ (1 : ℂ)) atTop
      (Metric.ball (0 : ℂ) 1))
    {ψ : ℂ → ℂ} (hψ : IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) ψ)
    (hcont : ContinuousWithinAt ψ (insert (1 : ℂ) (Metric.ball (0 : ℂ) 1)) 1)
    (hess : (compositionOp φ hφ.differentiableOn hφ.mapsTo).essentialSpectrum ℂ =
      spectrum ℂ (compositionOp φ hφ.differentiableOn hφ.mapsTo)) :
    spectrum ℂ (weightedCompositionOp ψ hψ φ hφ.differentiableOn hφ.mapsTo) =
      spectrum ℂ (ψ 1 • compositionOp φ hφ.differentiableOn hφ.mapsTo) := by
  set W := weightedCompositionOp ψ hψ φ hφ.differentiableOn hφ.mapsTo
  set C := compositionOp φ hφ.differentiableOn hφ.mapsTo
  by_cases hψ1 : ψ 1 = 0
  · have : Nontrivial HardySpace := ⟨⟨hardyBasis 0, 0, fun h ↦ by
      have hn := hardyBasis.orthonormal.1 0; rw [h, norm_zero] at hn; exact zero_ne_one hn⟩⟩
    rw [spectrum_weightedCompositionOp_eq_zero_of_eq_zero hψ hφ.differentiableOn hφ.mapsTo huci
      hcont hψ1, hψ1, zero_smul, spectrum.zero_eq]
  · refine Subset.antisymm
      (spectrum_weightedCompositionOp_subset hψ hφ.differentiableOn hφ.mapsTo huci hcont) ?_
    let u : ℂˣ := Units.mk0 (ψ 1) hψ1
    calc spectrum ℂ (ψ 1 • C)
        = u • spectrum ℂ C := spectrum.unit_smul_eq_smul C u
      _ = u • spectrum ℂ (ContinuousLinearMap.calkinMk ℂ HardySpace C) := by
            rw [← hess, ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk]
      _ = spectrum ℂ (ContinuousLinearMap.calkinMk ℂ HardySpace (ψ 1 • C)) := by
            rw [← spectrum.unit_smul_eq_smul, Units.smul_def, map_smul]; rfl
      _ = W.essentialSpectrum ℂ :=
            ((ContinuousLinearMap.essentialSpectrum_eq_spectrum_calkinMk _).symm).trans
              (essentialSpectrum_weightedCompositionOp_eq hφ hfix hψ hcont).symm
      _ ⊆ spectrum ℂ W := ContinuousLinearMap.essentialSpectrum_subset_spectrum W

end BourdonCompactDifference

/-! ### 3. Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section WitnessesAndSharpness

/-- **Non-vacuity witness on parabolic linear-fractional symbols**: for every `s : ℂ` with
`0 < s.re` and `ψ(z) = z`, `W_{z, σ_s} - C_{σ_s}` is a nonzero compact operator on `HardySpace`. -/
theorem isCompactOperator_and_ne_zero_parabolicLinFrac {s : ℂ} (hs : 0 < s.re) :
    let hφ := isEssentiallyLinearFractional_parabolicLinFrac hs
    let D := weightedCompositionOp (fun z : ℂ ↦ z) isBoundedHolomorphicOn_id_ball
        (parabolicLinFrac s) hφ.differentiableOn hφ.mapsTo -
      (1 : ℂ) • compositionOp (parabolicLinFrac s) hφ.differentiableOn hφ.mapsTo
    IsCompactOperator D ∧ D ≠ 0 := by
  intro hφ D
  have hfix : Tendsto (parabolicLinFrac s) (𝓝[ball (0 : ℂ) 1] 1) (𝓝 1) := by
    have hc : ContinuousAt (parabolicLinFrac s) 1 :=
      (funext (parabolicLinFrac_def s)).symm ▸
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
          (by rw [show (s + 2) - s * (1 : ℂ) = 2 by ring]; exact two_ne_zero))
    simpa only [parabolicLinFrac_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨isCompactOperator_weightedCompositionOp_sub_smul hφ hfix
    isBoundedHolomorphicOn_id_ball continuous_id.continuousWithinAt, fun hD0 ↦ ?_⟩
  have hev := congrArg (fun x : HardySpace ↦ x.diskFunction 0)
    (DFunLike.congr_fun hD0 (hardyBasis 0))
  have hsub_eval : (D (hardyBasis 0)).diskFunction 0 = -1 := by
    dsimp only [D]
    rw [weightedCompositionOp_sub_smul _ _ hφ.differentiableOn hφ.mapsTo,
      diskFunction_weightedCompositionOp _ hφ.differentiableOn hφ.mapsTo _ (mem_ball_self one_pos),
      diskFunction_hardyBasis]; norm_num
  rw [hsub_eval, zero_apply, diskFunction_zero] at hev; norm_num at hev

/-- **Sharpness of `PaperLib.Complex.IsEssentiallyLinearFractional`**: `id` maps `ball 0 1` into
`ball 0 1` with `Tendsto id (𝓝[ball 0 1] 1) (𝓝 1)`, and `ψ(z) = z` lies in `H^∞(ball 0 1)` and is
continuous on `ℂ` with `ψ 1 = 1`, yet `W_{ψ, id} - ψ 1 • C_{id}` is **not** compact on
`HardySpace`. -/
theorem not_isCompactOperator_weightedCompositionOp_id_sub_smul :
    ¬ IsCompactOperator
      (weightedCompositionOp (fun z : ℂ ↦ z) isBoundedHolomorphicOn_id_ball
          id differentiableOn_id (mapsTo_id (ball 0 1)) -
        (1 : ℂ) • compositionOp id differentiableOn_id (mapsTo_id (ball 0 1))) := by
  intro hcomp
  have hS : weightedCompositionOp (fun z : ℂ ↦ z) isBoundedHolomorphicOn_id_ball
      id differentiableOn_id (mapsTo_id (ball 0 1)) =
      TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) := by
    rw [weightedCompositionOp_def, compositionOp_id, ContinuousLinearMap.comp_id,
      analyticToeplitz_id_eq_toeplitz_fourierLp_one]
  rw [hS, one_smul, compositionOp_id] at hcomp
  have hidx := ContinuousLinearMap.index_eq_of_calkinMk_eq
    (TauCeti.isFredholm_toeplitz_fourierLp 1) (ContinuousLinearMap.calkinMk_eq_iff.mpr hcomp)
  rw [TauCeti.index_toeplitz_fourierLp, ContinuousLinearMap.index_id] at hidx; norm_num at hidx

end WitnessesAndSharpness

end PaperLib.HardySpace
