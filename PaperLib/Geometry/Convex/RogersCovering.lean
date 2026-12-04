module

public import PaperLib.Geometry.Convex.RogersZong
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Rogers Covering Bound for Closed Balls in Normed Spaces

An explicit Rogers (1957) / Rogers–Zong (1997) covering bound for the closed unit ball and
arbitrary closed balls `closedBall c r` in an arbitrary finite-dimensional real normed space `E` of
dimension `n = Module.finrank ℝ E ≥ 8`: for every `δ > 0`, `closedBall c r` admits a finite
`δ`-cover `N ⊆ closedBall c (r + δ)` of cardinality at most
`2 * Real.exp 1 * n * Real.log n * (1 + r / δ) ^ n`.

The proof transports `closedBall (0 : E) 1` via a continuous linear equivalence
`E ≃L[ℝ] EuclideanSpace ℝ (Fin n)` to a centrally symmetric convex body `K`, applies
`Convex.exists_finset_isConvexBodyEpsNet_rogers_zong`, uses `K - δ • K = (1 + δ) • K` to evaluate
the volume ratio `volume.real (K - δ • K) / volume.real (δ • K) = (1 + 1 / δ) ^ n`, and bounds
`Convex.rogersZongFactor n ≤ 2 * Real.exp 1 * n * Real.log n` for `n ≥ 8`.

## Main declarations

- **Threshold & factor bound**: `Metric.rogersBallCoveringThreshold`,
  `Metric.rogersBallCoveringThreshold_def`, `Metric.rogersZongFactor_le_two_mul_exp_mul_log`.
- **Ball covering bounds**: `Metric.exists_finset_isCover_closedBall_rogers_zong`,
  `Metric.exists_finset_isCover_closedBall_rogers`,
  `Metric.exists_finset_isCover_closedBall_radius_rogers_zong`,
  `Metric.exists_finset_isCover_closedBall_radius_rogers`,
  `Metric.externalCoveringNumber_closedBall_radius_le_rogers_zong`,
  `Metric.externalCoveringNumber_closedBall_radius_le_rogers`,
  `Metric.eventually_exists_finset_isCover_closedBall_rogers`.
- **Concrete bounds & low-dimensional counterexamples**:
  `Metric.exists_finset_isCover_closedBall_rogers_dim_eight`,
  `Metric.exists_finset_isCover_closedBall_rogers_dim_eight_half`,
  `Metric.not_isCover_closedBall_singleton_zero_half`,
  `Metric.not_rogersZongFactor_le_two_mul_exp_mul_log_one`,
  `Metric.not_rogersZongFactor_le_two_mul_exp_mul_log_two`,
  `Metric.three_le_card_of_isCover_closedBall_real_one_third`,
  `Metric.not_exists_finset_isCover_closedBall_rogers_dim_one`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace Metric

/-! ### Dimension threshold and logarithmic bound on `rogersZongFactor` -/

/-- Minimum dimension `8` above which `Convex.rogersZongFactor n` is bounded above by
`2 * Real.exp 1 * n * Real.log n`. -/
def rogersBallCoveringThreshold : ℕ := 8

theorem rogersBallCoveringThreshold_def : rogersBallCoveringThreshold = 8 := by rfl

/-- Elementary bound comparing `Convex.rogersZongFactor n` with `2 * Real.exp 1 * n * Real.log n`
for all dimensions `n ≥ rogersBallCoveringThreshold` (`= 8`). -/
theorem rogersZongFactor_le_two_mul_exp_mul_log {n : ℕ}
    (hn : rogersBallCoveringThreshold ≤ n) :
    Convex.rogersZongFactor n ≤ 2 * Real.exp 1 * n * Real.log n := by
  rw [rogersBallCoveringThreshold_def] at hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ge : (2.07 : ℝ) < Real.log n := by
    have h8 : Real.log ((8 : ℝ)) ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hpow : Real.log ((8 : ℝ)) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlog_pos : 0 < Real.log n := by linarith
  have hll : Real.log (Real.log n) ≤ Real.log n - 1 :=
    Real.log_le_sub_one_of_pos hlog_pos
  have hexp : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hslope : (4 : ℝ) ≤ (2 * Real.exp 1 - 2) * Real.log n := by nlinarith
  rw [Convex.rogersZongFactor_def]
  nlinarith

/-! ### Covering bounds for closed balls in arbitrary finite-dimensional normed spaces -/

private theorem convex_sub_smul_eq_one_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hKc : Convex ℝ K) (hKsym : -K = K) {δ : ℝ} (hδ : 0 < δ) :
    K - δ • K = (1 + δ) • K := by
  ext y
  constructor
  · rintro ⟨a, ha, b, ⟨k, hk, rfl⟩, rfl⟩
    have h1δ : 0 < 1 + δ := by linarith
    have hk' : -k ∈ K := by
      rw [← hKsym]
      exact neg_mem_neg.mpr hk
    have hcomb : (1 / (1 + δ)) • a + (δ / (1 + δ)) • (-k) ∈ K :=
      hKc ha hk' (by positivity) (by positivity) (by field_simp [h1δ.ne'])
    refine ⟨(1 / (1 + δ)) • a + (δ / (1 + δ)) • (-k), hcomb, ?_⟩
    dsimp only
    rw [smul_add, smul_smul, smul_smul, mul_one_div, mul_div_cancel₀ _ h1δ.ne',
      div_self h1δ.ne', one_smul, smul_neg, sub_eq_add_neg]
  · rintro ⟨k, hk, rfl⟩
    have hk' : -k ∈ K := by
      rw [← hKsym]
      exact neg_mem_neg.mpr hk
    refine ⟨k, hk, δ • (-k), ⟨-k, hk', rfl⟩, ?_⟩
    dsimp only
    rw [add_smul, one_smul, smul_neg, sub_neg_eq_add]

/-- **Rogers (1957) Ball Covering Bound.** In any finite-dimensional real normed space `E` of
dimension `n = Module.finrank ℝ E ≥ rogersBallCoveringThreshold` (`= 8`), for every `δ > 0`, the
closed unit ball `closedBall (0 : E) 1` admits a finite `δ`-cover `N ⊆ closedBall (0 : E) (1 + δ)`
of cardinality at most `2 * Real.exp 1 * n * Real.log n * (1 + 1 / δ) ^ n`. -/
theorem exists_finset_isCover_closedBall_rogers {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hn : rogersBallCoveringThreshold ≤ Module.finrank ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset E, (N : Set E) ⊆ closedBall (0 : E) (1 + δ) ∧
      IsCover ⟨δ, hδ.le⟩ (closedBall (0 : E) 1) (N : Set E) ∧
      (N.card : ℝ) ≤ 2 * Real.exp 1 * (Module.finrank ℝ E : ℝ) *
        Real.log (Module.finrank ℝ E) * (1 + 1 / δ) ^ Module.finrank ℝ E := by
  classical
  set n : ℕ := Module.finrank ℝ E
  have : NeZero n := ⟨by
    have := hn
    rw [rogersBallCoveringThreshold_def] at this
    omega⟩
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let B : Set E := closedBall (0 : E) 1
  let K : Set (EuclideanSpace ℝ (Fin n)) := e '' B
  have hB_body : Convex.IsConvexBody B := Convex.isConvexBody_closedBall (0 : E) zero_lt_one
  have hK_body : Convex.IsConvexBody K := hB_body.image_affineEquiv e.toAffineEquiv
  have hK_sym : -K = K := by
    ext y
    simp only [mem_neg, K, B, mem_image, mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨x, hx, heq⟩
      refine ⟨-x, by simpa using hx, ?_⟩
      rw [map_neg, heq, neg_neg]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, by simpa using hx, by simp⟩
  obtain ⟨M, hM_net, hM_sub, hM_card⟩ :=
    Convex.exists_finset_isConvexBodyEpsNet_rogers_zong hK_body hδ
  have hdiff : K - δ • K = (1 + δ) • K :=
    convex_sub_smul_eq_one_add_smul hK_body.convex hK_sym hδ
  let N : Finset E := M.image e.symm
  refine ⟨N, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    have hm_smul : m ∈ (1 + δ) • K := hdiff ▸ hM_sub (Finset.mem_coe.mpr hm)
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hm_smul
    have hnormx : ‖x‖ ≤ 1 := by simpa [B, mem_closedBall, dist_zero_right] using hx
    have heq : e.symm ((1 + δ) • e x) = (1 + δ) • x := by
      rw [map_smul, e.symm_apply_apply]
    rw [mem_closedBall, dist_zero_right, heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  · refine isCover_iff_subset_iUnion_closedBall.mpr fun x hx ↦ ?_
    have hexK : e x ∈ K := ⟨x, hx, rfl⟩
    obtain ⟨m, hmM, _, ⟨k, hkK, rfl⟩, hcov_eq⟩ :=
      mem_iUnion₂.mp ((Convex.isConvexBodyEpsNet_iff.mp hM_net).2 hexK)
    obtain ⟨y, hyB, rfl⟩ := hkK
    have hpull : e.symm m + δ • y = x := by
      have h1 : m + δ • e y = e x := hcov_eq
      calc e.symm m + δ • y = e.symm m + δ • e.symm (e y) := by rw [e.symm_apply_apply]
        _ = e.symm (m + δ • e y) := by rw [map_add, map_smul]
        _ = e.symm (e x) := by rw [h1]
        _ = x := e.symm_apply_apply x
    refine mem_iUnion₂.mpr ⟨e.symm m, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hmM), ?_⟩
    have hnormy : ‖y‖ ≤ 1 := by simpa [B, mem_closedBall, dist_zero_right] using hyB
    rw [mem_closedBall, dist_eq_norm]
    have hsub : x - e.symm m = δ • y := by rw [← hpull, add_sub_cancel_left]
    rw [hsub, norm_smul, Real.norm_of_nonneg hδ.le]
    change δ * ‖y‖ ≤ δ
    nlinarith
  · have hvol_ratio :
        volume.real (K - δ • K) / volume.real (δ • K) = (1 + 1 / δ) ^ n := by
      rw [hdiff, Convex.volumeReal_smul_nonneg (by positivity),
        Convex.volumeReal_smul_nonneg hδ.le, finrank_euclideanSpace_fin]
      have hv : volume.real K ≠ 0 := hK_body.volumeReal_pos.ne'
      have h1δ : (1 + δ) / δ = 1 + 1 / δ := by field_simp [hδ.ne']; ring
      rw [← h1δ, div_pow]
      field_simp [hv, (pow_pos hδ n).ne']
    have hcard_le : (N.card : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast Finset.card_image_le
    have hfac := rogersZongFactor_le_two_mul_exp_mul_log hn
    have hpow_nonneg : 0 ≤ (1 + 1 / δ) ^ n := by positivity
    calc (N.card : ℝ) ≤ M.card := hcard_le
      _ ≤ Convex.rogersZongFactor n * (volume.real (K - δ • K) / volume.real (δ • K)) :=
        hM_card
      _ = Convex.rogersZongFactor n * (1 + 1 / δ) ^ n := by rw [hvol_ratio]
      _ ≤ 2 * Real.exp 1 * n * Real.log n * (1 + 1 / δ) ^ n :=
        mul_le_mul_of_nonneg_right hfac hpow_nonneg

/-- **Scaled Rogers Ball Covering Bound.** In any finite-dimensional real normed space `E` of
dimension `n = Module.finrank ℝ E ≥ rogersBallCoveringThreshold` (`= 8`), for every center `c : E`,
radius `r > 0`, and mesh `δ > 0`, `closedBall c r` admits a finite `δ`-cover
`N ⊆ closedBall c (r + δ)` of cardinality at most
`2 * Real.exp 1 * n * Real.log n * (1 + r / δ) ^ n`. -/
theorem exists_finset_isCover_closedBall_radius_rogers {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hn : rogersBallCoveringThreshold ≤ Module.finrank ℝ E)
    (c : E) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ N : Finset E, (N : Set E) ⊆ closedBall c (r + δ) ∧
      IsCover ⟨δ, hδ.le⟩ (closedBall c r) (N : Set E) ∧
      (N.card : ℝ) ≤ 2 * Real.exp 1 * (Module.finrank ℝ E : ℝ) *
        Real.log (Module.finrank ℝ E) * (1 + r / δ) ^ Module.finrank ℝ E := by
  classical
  have hδr : 0 < δ / r := div_pos hδ hr
  obtain ⟨M, hM_sub, hM_cov, hM_card⟩ := exists_finset_isCover_closedBall_rogers hn hδr
  let N : Finset E := M.image (fun u ↦ c + r • u)
  refine ⟨N, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨u, huM, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hu_norm : ‖u‖ ≤ 1 + δ / r := by
      simpa [mem_closedBall, dist_zero_right] using hM_sub (Finset.mem_coe.mpr huM)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    calc r * ‖u‖ ≤ r * (1 + δ / r) := mul_le_mul_of_nonneg_left hu_norm hr.le
      _ = r + δ := by rw [mul_add, mul_one, mul_div_cancel₀ _ hr.ne']
  · refine isCover_iff_subset_iUnion_closedBall.mpr fun y hy ↦ ?_
    have hy' : r⁻¹ • (y - c) ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      have hyc : ‖y - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hy
      calc r⁻¹ * ‖y - c‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hyc (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    obtain ⟨u, huM, hu_dist⟩ := mem_iUnion₂.mp (hM_cov.subset_iUnion_closedBall hy')
    rw [mem_closedBall, dist_eq_norm] at hu_dist
    have hu_norm : ‖r⁻¹ • (y - c) - u‖ ≤ δ / r := hu_dist
    refine mem_iUnion₂.mpr ⟨c + r • u, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ huM), ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    have hdiff : y - (c + r • u) = r • (r⁻¹ • (y - c) - u) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hr.le]
    change r * ‖r⁻¹ • (y - c) - u‖ ≤ δ
    calc r * ‖r⁻¹ • (y - c) - u‖ ≤ r * (δ / r) := mul_le_mul_of_nonneg_left hu_norm hr.le
      _ = δ := mul_div_cancel₀ _ hr.ne'
  · have hratio : 1 + 1 / (δ / r) = 1 + r / δ := by rw [one_div_div]
    have hcard_le : (N.card : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast Finset.card_image_le
    rw [hratio] at hM_card
    exact hcard_le.trans hM_card

/-- External covering number bound for closed balls `closedBall c r` when
`rogersBallCoveringThreshold ≤ Module.finrank ℝ E`. -/
theorem externalCoveringNumber_closedBall_radius_le_rogers {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hn : rogersBallCoveringThreshold ≤ Module.finrank ℝ E)
    (c : E) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    (externalCoveringNumber ⟨δ, hδ.le⟩ (closedBall c r) : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * Real.exp 1 * (Module.finrank ℝ E : ℝ) *
        Real.log (Module.finrank ℝ E) * (1 + r / δ) ^ Module.finrank ℝ E) := by
  obtain ⟨N, _, hcov, hcard⟩ := exists_finset_isCover_closedBall_radius_rogers hn c hr hδ
  have h1 : (externalCoveringNumber ⟨δ, hδ.le⟩ (closedBall c r) : ℝ≥0∞) ≤
      ((N : Set E).encard : ℝ≥0∞) :=
    ENat.toENNReal_le.mpr hcov.externalCoveringNumber_le_encard
  have h2 : ((N : Set E).encard : ℝ≥0∞) = ENNReal.ofReal (N.card : ℝ) := by
    rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.ofReal_natCast]
  exact h1.trans (h2 ▸ ENNReal.ofReal_le_ofReal hcard)

/-- Asymptotic form of the Rogers ball covering bound on `EuclideanSpace ℝ (Fin n)`. -/
theorem eventually_exists_finset_isCover_closedBall_rogers :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {δ : ℝ} (hδ : 0 < δ),
        ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
          (N : Set (EuclideanSpace ℝ (Fin n))) ⊆
            closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 + δ) ∧
          IsCover ⟨δ, hδ.le⟩ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
            (N : Set (EuclideanSpace ℝ (Fin n))) ∧
          (N.card : ℝ) ≤ 2 * Real.exp 1 * (n : ℝ) * Real.log n * (1 + 1 / δ) ^ n := by
  refine Filter.eventually_atTop.mpr ⟨rogersBallCoveringThreshold, fun n hn δ hδ ↦ ?_⟩
  have hn' : rogersBallCoveringThreshold ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  simpa [finrank_euclideanSpace_fin] using
    exists_finset_isCover_closedBall_rogers (E := EuclideanSpace ℝ (Fin n)) hn' hδ

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness at the threshold dimension `8` with mesh `δ = 1`. -/
theorem exists_finset_isCover_closedBall_rogers_dim_eight :
    ∃ N : Finset (EuclideanSpace ℝ (Fin 8)),
      (N : Set (EuclideanSpace ℝ (Fin 8))) ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin 8)) 2 ∧
      IsCover (1 : ℝ≥0) (closedBall (0 : EuclideanSpace ℝ (Fin 8)) 1)
        (N : Set (EuclideanSpace ℝ (Fin 8))) ∧
      (N.card : ℝ) ≤ 2 * Real.exp 1 * 8 * Real.log 8 * 2 ^ 8 := by
  have hn : rogersBallCoveringThreshold ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 8)) := by
    rw [rogersBallCoveringThreshold_def, finrank_euclideanSpace_fin]
  obtain ⟨N, hsub, hcov, hcard⟩ :=
    exists_finset_isCover_closedBall_rogers (E := EuclideanSpace ℝ (Fin 8)) hn zero_lt_one
  rw [show (1 + 1 : ℝ) = 2 by norm_num] at hsub
  rw [finrank_euclideanSpace_fin, show ((8 : ℕ) : ℝ) = 8 by norm_num,
    show (1 + 1 / (1 : ℝ)) ^ 8 = (2 : ℝ) ^ 8 by norm_num] at hcard
  exact ⟨N, hsub, hcov, hcard⟩

/-- Non-vacuity witness at the threshold dimension `8` with mesh `δ = 1 / 2`, where no singleton
`{0}` can cover the unit ball. -/
theorem exists_finset_isCover_closedBall_rogers_dim_eight_half :
    ∃ N : Finset (EuclideanSpace ℝ (Fin 8)),
      (N : Set (EuclideanSpace ℝ (Fin 8))) ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin 8)) (3 / 2) ∧
      IsCover ⟨1 / 2, by norm_num⟩ (closedBall (0 : EuclideanSpace ℝ (Fin 8)) 1)
        (N : Set (EuclideanSpace ℝ (Fin 8))) ∧
      (N.card : ℝ) ≤ 2 * Real.exp 1 * 8 * Real.log 8 * 3 ^ 8 := by
  have hn : rogersBallCoveringThreshold ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 8)) := by
    rw [rogersBallCoveringThreshold_def, finrank_euclideanSpace_fin]
  obtain ⟨N, hsub, hcov, hcard⟩ :=
    exists_finset_isCover_closedBall_rogers (E := EuclideanSpace ℝ (Fin 8)) hn
      (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num] at hsub
  rw [finrank_euclideanSpace_fin, show ((8 : ℕ) : ℝ) = 8 by norm_num,
    show (1 + 1 / (1 / 2 : ℝ)) ^ 8 = (3 : ℝ) ^ 8 by norm_num] at hcard
  exact ⟨N, hsub, hcov, hcard⟩

/-- Negative witness: in any nontrivial real normed space, `{0}` is not a `(1 / 2)`-cover of the
closed unit ball. -/
theorem not_isCover_closedBall_singleton_zero_half {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ¬ IsCover ⟨1 / 2, by norm_num⟩ (closedBall (0 : E) 1) ({0} : Set E) := by
  intro hcov
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have hwnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let v : E := (‖w‖)⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hwnorm]
  have hv_mem : v ∈ closedBall (0 : E) 1 := by simp [mem_closedBall, dist_zero_right, hv_norm]
  obtain ⟨u, hu, hdist⟩ := mem_iUnion₂.mp (hcov.subset_iUnion_closedBall hv_mem)
  obtain rfl : u = 0 := mem_singleton_iff.mp hu
  rw [mem_closedBall, dist_zero_right, hv_norm] at hdist
  have hle : (1 : ℝ) ≤ 1 / 2 := hdist
  norm_num at hle

/-- Sharpness witness: `Convex.rogersZongFactor n ≤ 2 * Real.exp 1 * n * Real.log n` fails at
`n = 1`, where `rogersZongFactor 1 = 5 > 0 = 2 * Real.exp 1 * 1 * Real.log 1`. -/
theorem not_rogersZongFactor_le_two_mul_exp_mul_log_one :
    ¬ (Convex.rogersZongFactor 1 ≤ 2 * Real.exp 1 * (1 : ℕ) * Real.log (1 : ℕ)) := by
  simp

/-- Sharpness witness: `Convex.rogersZongFactor n ≤ 2 * Real.exp 1 * n * Real.log n` also fails
at `n = 2`. -/
theorem not_rogersZongFactor_le_two_mul_exp_mul_log_two :
    ¬ (Convex.rogersZongFactor 2 ≤ 2 * Real.exp 1 * (2 : ℕ) * Real.log (2 : ℕ)) := by
  intro hle
  rw [Convex.rogersZongFactor_def] at hle
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.7 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hexp_lt : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hll_gt : (-0.5 : ℝ) < Real.log (Real.log 2) := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < Real.log 2))
    rw [Real.log_inv] at h1
    have hinv : (Real.log 2)⁻¹ < (1.5 : ℝ) := by
      rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
      linarith
    linarith
  push_cast at hle
  nlinarith

/-- Lower bound witness in dimension `1`: every `(1 / 3)`-cover of `[-1, 1]` requires at least
`3` points. -/
theorem three_le_card_of_isCover_closedBall_real_one_third {N : Finset ℝ}
    (hN : IsCover ⟨1 / 3, by norm_num⟩ (closedBall (0 : ℝ) 1) (N : Set ℝ)) :
    3 ≤ N.card := by
  have hmem : ∀ x ∈ ({-1, 0, 1} : Set ℝ), x ∈ closedBall (0 : ℝ) 1 := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> simp [mem_closedBall]
  have hsub := hN.subset_iUnion_closedBall
  obtain ⟨u₁, hu₁, h1⟩ := mem_iUnion₂.mp (hsub (hmem (-1) (by simp)))
  obtain ⟨u₂, hu₂, h2⟩ := mem_iUnion₂.mp (hsub (hmem 0 (by simp)))
  obtain ⟨u₃, hu₃, h3⟩ := mem_iUnion₂.mp (hsub (hmem 1 (by simp)))
  simp only [mem_closedBall, Real.dist_eq] at h1 h2 h3
  have h1' : |-1 - u₁| ≤ 1 / 3 := h1
  have h2' : |0 - u₂| ≤ 1 / 3 := h2
  have h3' : |1 - u₃| ≤ 1 / 3 := h3
  have h12 : u₁ ≠ u₂ := by
    intro heq
    subst heq
    have htri : (1 : ℝ) ≤ |-1 - u₁| + |u₁ - 0| := by
      simpa [show (-1 : ℝ) - 0 = -1 by norm_num] using abs_sub_le (-1 : ℝ) u₁ 0
    rw [abs_sub_comm u₁ 0] at htri
    linarith
  have h23 : u₂ ≠ u₃ := by
    intro heq
    subst heq
    have htri : (1 : ℝ) ≤ |0 - u₂| + |u₂ - 1| := by
      simpa [show (0 : ℝ) - 1 = -1 by norm_num] using abs_sub_le (0 : ℝ) u₂ 1
    rw [abs_sub_comm u₂ 1] at htri
    linarith
  have h13 : u₁ ≠ u₃ := by
    intro heq
    subst heq
    have htri : (2 : ℝ) ≤ |-1 - u₁| + |u₁ - 1| := by
      simpa [show (-1 : ℝ) - 1 = -2 by norm_num] using abs_sub_le (-1 : ℝ) u₁ 1
    rw [abs_sub_comm u₁ 1] at htri
    linarith
  have hsub_fin : ({u₁, u₂, u₃} : Finset ℝ) ⊆ N := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Finset.mem_coe.mp hu₁
    · rcases Finset.mem_insert.mp hu' with rfl | hu''
      · exact Finset.mem_coe.mp hu₂
      · rw [Finset.mem_singleton.mp hu'']
        exact Finset.mem_coe.mp hu₃
  have hcard3 : ({u₁, u₂, u₃} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr h23
    · simp [h12, h13]
  exact hcard3 ▸ Finset.card_le_card hsub_fin

/-- Negative / sharpness witness at `n = 1`, `δ = 1 / 3`: the dimension lower bound
`rogersBallCoveringThreshold ≤ Module.finrank ℝ E` in `exists_finset_isCover_closedBall_rogers`
cannot be relaxed to `n = 1`. -/
theorem not_exists_finset_isCover_closedBall_rogers_dim_one :
    ¬ ∃ N : Finset ℝ,
      IsCover ⟨1 / 3, by norm_num⟩ (closedBall (0 : ℝ) 1) (N : Set ℝ) ∧
      (N.card : ℝ) ≤ 2 * Real.exp 1 * (Module.finrank ℝ ℝ : ℝ) *
        Real.log (Module.finrank ℝ ℝ) * (1 + 1 / (1 / 3 : ℝ)) ^ Module.finrank ℝ ℝ := by
  rintro ⟨N, hcov, hcard⟩
  have h3 : (3 : ℝ) ≤ N.card := by
    exact_mod_cast three_le_card_of_isCover_closedBall_real_one_third hcov
  simp only [Module.finrank_self, Nat.cast_one, Real.log_one, mul_zero, zero_mul] at hcard
  linarith

end Metric
