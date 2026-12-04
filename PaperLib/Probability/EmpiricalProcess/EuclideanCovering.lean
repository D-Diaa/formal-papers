module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volumetric Covering Numbers and Metric Entropy Integrals on Euclidean Balls

This module establishes volumetric internal covering-number bounds for closed balls in
`EuclideanSpace ℝ (Fin p)` and derives explicit dimension-dependent upper bounds for both the
linear metric entropy integral
$\int_0^\infty \log N(\varepsilon, B_2^p(x_0, r))\,\mathrm{d}\varepsilon$ and the Dudley
square-root metric entropy integral
$\int_0^\infty \sqrt{\log N(\varepsilon, B_2^p(x_0, r))}\,\mathrm{d}\varepsilon$ under standard
Lean axioms (following Boucheron, Lugosi, and Massart, *Concentration Inequalities*, Oxford
University Press, 2013).

## Main declarations

- `Metric.coveringNumber_closedBall_euclidean_eq_one`,
  `Metric.coveringNumber_closedBall_euclidean_le`: exact triviality above the radius
  ($r \le \varepsilon$) and volumetric upper bound
  $N(\varepsilon, B_2^p(x_0, r)) \le (1 + 2 r / \varepsilon)^p$ via packing duality and Lebesgue
  ball volume comparison.
- `Metric.integrableOn_log_coveringNumber_closedBall_euclidean`,
  `Metric.integrableOn_sqrt_log_coveringNumber_closedBall_euclidean`,
  `Metric.integral_log_coveringNumber_closedBall_euclidean_le`,
  `Metric.integral_sqrt_log_coveringNumber_closedBall_euclidean_le`: integrability on $(0, \infty)$
  and explicit linear $(21 / 10)\,r\,p$ and square-root $(142 / 100)\,r\,\sqrt{p}$ entropy
  integral bounds.
- `Metric.integral_coveringNumber_closedBall_fin_two_pos_and_le`: non-vacuity and two-sided
  sharpness witness for the unit Euclidean disk in `EuclideanSpace ℝ (Fin 2)`.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Metric

section EuclideanBallCovering

private lemma coveringNumber_ne_top_of_totallyBounded {T : Type*} [PseudoMetricSpace T]
    {A : Set T} (hA : TotallyBounded A) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε A ≠ ⊤ := by
  obtain ⟨N, hNA, hN_fin, hN_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hε.ne' hA
  exact ((hN_cov.coveringNumber_le_encard hNA).trans_lt (Set.encard_lt_top_iff.mpr hN_fin)).ne

private lemma monotone_log_nat : Monotone (fun n : ℕ ↦ Real.log (n : ℝ)) := fun m n hmn ↦ by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)

/-- A closed ball of radius `0 ≤ r ≤ ε` in `EuclideanSpace ℝ (Fin p)` has internal covering
number `1` at scale `ε`. -/
theorem coveringNumber_closedBall_euclidean_eq_one {p : ℕ} (x₀ : EuclideanSpace ℝ (Fin p))
    {r : ℝ} (hr : 0 ≤ r) {ε : ℝ≥0} (hrε : r ≤ (ε : ℝ)) :
    Metric.coveringNumber ε (Metric.closedBall x₀ r) = 1 := by
  have hcov : Metric.IsCover ε (Metric.closedBall x₀ r) {x₀} :=
    Metric.isCover_iff_subset_iUnion_closedBall.mpr fun x hx ↦
      Set.mem_iUnion₂.mpr
        ⟨x₀, rfl, Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hx).trans hrε)⟩
  have hle : Metric.coveringNumber ε (Metric.closedBall x₀ r) ≤ 1 :=
    (hcov.coveringNumber_le_encard
      (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self hr))).trans_eq
      (Set.encard_singleton x₀)
  have hpos : 0 < Metric.coveringNumber ε (Metric.closedBall x₀ r) :=
    Metric.coveringNumber_pos_iff.mpr (Metric.nonempty_closedBall.mpr hr)
  exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr hpos.ne')

private lemma coveringNumber_closedBall_euclidean_le_of_pos {p : ℕ} (hp : 1 ≤ p)
    (x₀ : EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 < r) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) :
    ((Metric.coveringNumber ε (Metric.closedBall x₀ r)).toNat : ℝ) ≤
      (1 + 2 * r / (ε : ℝ)) ^ p := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  let B : Set (EuclideanSpace ℝ (Fin p)) := Metric.closedBall x₀ r
  have hB_cpct : IsCompact B := isCompact_closedBall x₀ r
  have hε_pos : 0 < ε := NNReal.coe_pos.mp hε
  have hpack_ne_top : Metric.packingNumber ε B ≠ ⊤ := by
    have h1 := (Metric.packingNumber_two_mul_le_externalCoveringNumber (ε / 2) B).trans
      (Metric.externalCoveringNumber_le_coveringNumber (ε / 2) B)
    rw [mul_div_cancel₀ _ two_ne_zero] at h1
    exact (h1.trans_lt (lt_top_iff_ne_top.mpr
      (coveringNumber_ne_top_of_totallyBounded hB_cpct.totallyBounded (half_pos hε_pos)))).ne
  let P : Set (EuclideanSpace ℝ (Fin p)) := Metric.maximalSeparatedSet ε B
  have hP_sub : P ⊆ B := Metric.maximalSeparatedSet_subset
  have hP_sep : Metric.IsSeparated (ε : ℝ≥0∞) P := Metric.isSeparated_maximalSeparatedSet
  have hP_fin : P.Finite := Set.encard_lt_top_iff.mp
    ((Metric.encard_maximalSeparatedSet hpack_ne_top).trans_lt
      (lt_top_iff_ne_top.mpr hpack_ne_top))
  have hcov_le_card : (Metric.coveringNumber ε B).toNat ≤ hP_fin.toFinset.card := by
    have h1 : Metric.coveringNumber ε B ≤ P.encard :=
      (Metric.coveringNumber_le_packingNumber ε B).trans_eq
        (Metric.encard_maximalSeparatedSet hpack_ne_top).symm
    rw [← Set.Finite.coe_toFinset hP_fin, Set.encard_coe_eq_coe_finsetCard] at h1
    exact (ENat.toNat_le_toNat h1 (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)
  let r_half : ℝ := (ε : ℝ) / 2
  have hr_half : 0 < r_half := half_pos hε
  have hdisj : (hP_fin.toFinset : Set (EuclideanSpace ℝ (Fin p))).PairwiseDisjoint
      (fun y ↦ Metric.ball y r_half) := by
    intro y hy z hz hyz
    refine Set.disjoint_left.mpr fun w hwy hwz ↦ ?_
    have hedist : (ε : ℝ≥0∞) < edist y z :=
      hP_sep (hP_fin.mem_toFinset.mp hy) (hP_fin.mem_toFinset.mp hz) hyz
    have hdist : (ε : ℝ) < dist y z := by
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg ε)] at hedist
      exact hedist
    have htri := dist_triangle_right y z w
    have h1 : dist w y < r_half := Metric.mem_ball.mp hwy
    have h2 : dist w z < r_half := Metric.mem_ball.mp hwz
    rw [dist_comm] at h1 h2
    dsimp only [r_half] at h1 h2; linarith
  have hunion_sub : (⋃ y ∈ hP_fin.toFinset, Metric.ball y r_half) ⊆
      Metric.closedBall x₀ (r + r_half) := by
    intro w hw; obtain ⟨y, hy, hwy⟩ := Set.mem_iUnion₂.mp hw
    have hyB : dist y x₀ ≤ r := Metric.mem_closedBall.mp (hP_sub (hP_fin.mem_toFinset.mp hy))
    have hwy' : dist w y < r_half := Metric.mem_ball.mp hwy
    exact Metric.mem_closedBall.mpr ((dist_triangle w y x₀).trans (by linarith))
  have hvol_sum : (∑ _y ∈ hP_fin.toFinset, volume (Metric.ball x₀ r_half)) ≤
      volume (Metric.closedBall x₀ (r + r_half)) := by
    calc (∑ _y ∈ hP_fin.toFinset, volume (Metric.ball x₀ r_half))
        = ∑ y ∈ hP_fin.toFinset, volume (Metric.ball y r_half) :=
          (Finset.sum_congr rfl fun y _ ↦ by
            rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]).symm
      _ = volume (⋃ y ∈ hP_fin.toFinset, Metric.ball y r_half) :=
          (measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)).symm
      _ ≤ volume (Metric.closedBall x₀ (r + r_half)) := measure_mono hunion_sub
  rw [Finset.sum_const, nsmul_eq_mul, EuclideanSpace.volume_ball,
    EuclideanSpace.volume_closedBall] at hvol_sum
  simp only [Fintype.card_fin] at hvol_sum
  let c_dim : ℝ := √Real.pi ^ p / Real.Gamma ((p : ℝ) / 2 + 1)
  have hc_pos : 0 < c_dim := div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) p)
    (Real.Gamma_pos_of_pos (by positivity))
  have hvol_real : (hP_fin.toFinset.card : ℝ) * (r_half ^ p * c_dim) ≤
      (r + r_half) ^ p * c_dim := by
    have hlhs : ((hP_fin.toFinset.card : ℝ≥0∞) *
        (ENNReal.ofReal r_half ^ p * ENNReal.ofReal c_dim)).toReal =
        (hP_fin.toFinset.card : ℝ) * (r_half ^ p * c_dim) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_half.le, ENNReal.toReal_ofReal hc_pos.le]
    have hrhs : (ENNReal.ofReal (r + r_half) ^ p * ENNReal.ofReal c_dim).toReal =
        (r + r_half) ^ p * c_dim := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal hc_pos.le]
    rw [← hlhs, ← hrhs]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) hvol_sum
  have hcard_le : (hP_fin.toFinset.card : ℝ) ≤ (1 + 2 * r / (ε : ℝ)) ^ p := by
    have hcancel : (hP_fin.toFinset.card : ℝ) * r_half ^ p ≤ (r + r_half) ^ p :=
      le_of_mul_le_mul_right (by linarith : ((hP_fin.toFinset.card : ℝ) * r_half ^ p) * c_dim ≤
        (r + r_half) ^ p * c_dim) hc_pos
    have hrat : (r + r_half) / r_half = 1 + 2 * r / (ε : ℝ) := by
      dsimp only [r_half]; field_simp [hε.ne']; ring
    rw [← hrat, div_pow, le_div_iff₀ (pow_pos hr_half p)]
    exact hcancel
  exact (Nat.cast_le.mpr hcov_le_card).trans hcard_le

/-- **Volumetric internal covering-number bound for Euclidean closed balls**: for any center
`x₀ : EuclideanSpace ℝ (Fin p)`, radius `0 < r`, and scale `0 < (ε : ℝ)`,
`((Metric.coveringNumber ε (Metric.closedBall x₀ r)).toNat : ℝ) ≤ (1 + 2 * r / ε) ^ p`. -/
theorem coveringNumber_closedBall_euclidean_le {p : ℕ} (x₀ : EuclideanSpace ℝ (Fin p))
    {r : ℝ} (hr : 0 < r) {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) :
    ((Metric.coveringNumber ε (Metric.closedBall x₀ r)).toNat : ℝ) ≤
      (1 + 2 * r / (ε : ℝ)) ^ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hsub : (Metric.closedBall x₀ r).Subsingleton := fun x _ y _ ↦ Subsingleton.elim x y
    have h1 : Metric.coveringNumber ε (Metric.closedBall x₀ r) ≤ 1 :=
      Metric.coveringNumber_le_one_of_ediam_le (by simp [hsub.ediam_eq])
    have hnat : (Metric.coveringNumber ε (Metric.closedBall x₀ r)).toNat ≤ 1 :=
      (ENat.toNat_le_toNat h1 ENat.one_ne_top).trans_eq (by simp)
    rw [pow_zero]; exact_mod_cast hnat
  · exact coveringNumber_closedBall_euclidean_le_of_pos hp x₀ hr hε

private lemma log_coveringNumber_closedBall_euclidean_le {p : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    Real.log ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ) ≤
      (p : ℝ) * Real.log (1 + 2 * r / ε) := by
  have hcov_pos :
      1 ≤ (Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat := by
    have hpos : 0 < Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r) :=
      Metric.coveringNumber_pos_iff.mpr (Metric.nonempty_closedBall.mpr hr.le)
    have htop := coveringNumber_ne_top_of_totallyBounded
      (isCompact_closedBall x₀ r).totallyBounded (Real.toNNReal_pos.mpr hε)
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦
      hpos.ne' ((ENat.natCast_toNat htop).symm.trans (by simp [h0])))
  have hcov_le := coveringNumber_closedBall_euclidean_le x₀ hr (ε := Real.toNNReal ε)
    (by rw [Real.coe_toNNReal ε hε.le]; exact hε)
  rw [Real.coe_toNNReal ε hε.le] at hcov_le
  exact (Real.log_le_log (by exact_mod_cast hcov_pos) hcov_le).trans_eq (Real.log_pow _ _)

/-! ### 2. Metric Entropy Integrability and Explicit Dimensional Bounds -/

private lemma integral_Ioc_log_one_add_two_div_eq (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ u in Set.Ioc a b, Real.log (1 + 2 / u)) =
      ((b + 2) * Real.log (b + 2) - b * Real.log b) -
        ((a + 2) * Real.log (a + 2) - a * Real.log a) := by
  let F : ℝ → ℝ := fun u ↦ (u + 2) * Real.log (u + 2) - u * Real.log u
  have hF_cont : Continuous F :=
    (Real.continuous_mul_log.comp (continuous_id.add continuous_const)).sub
      Real.continuous_mul_log
  have hF_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt F (Real.log (1 + 2 / u)) u := by
    intro u hu
    have hu_pos : 0 < u := ha.trans_lt hu.1
    have hu2 : 0 < u + 2 := by linarith
    have hd0 : HasDerivAt ((fun x : ℝ ↦ x * Real.log x) ∘ fun x : ℝ ↦ id x + 2)
        ((Real.log (u + 2) + 1) * 1) u :=
      (Real.hasDerivAt_mul_log hu2.ne').comp u ((hasDerivAt_id u).add_const 2)
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t + 2) * Real.log (t + 2)) (Real.log (u + 2) + 1) u :=
      hd0.congr_deriv (by ring)
    refine (hd1.sub (Real.hasDerivAt_mul_log hu_pos.ne')).congr_deriv ?_
    have hrat : 1 + 2 / u = (u + 2) / u := by field_simp [hu_pos.ne']
    rw [hrat, Real.log_div hu2.ne' hu_pos.ne']; ring
  have hnn : ∀ u ∈ Set.Ioo a b, 0 ≤ Real.log (1 + 2 / u) := fun u hu ↦ by
    have hu_pos : 0 < u := ha.trans_lt hu.1
    have hpos : 0 < 2 / u := by positivity
    exact Real.log_nonneg (by linarith)
  rw [← intervalIntegral.integral_of_le hab]
  exact TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    hab hF_cont.continuousOn hF_deriv hnn

private lemma integrableOn_Ioc_unit_log_one_add_two_div :
    IntegrableOn (fun u : ℝ ↦ Real.log (1 + 2 / u)) (Set.Ioc 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  by_contra hnot
  have h0 := intervalIntegral.integral_undef hnot
  have heq := integral_Ioc_log_one_add_two_div_eq 0 1 le_rfl zero_le_one
  rw [← intervalIntegral.integral_of_le zero_le_one, h0] at heq
  simp only [zero_add, Real.log_zero, mul_zero, sub_zero, Real.log_one] at heq
  have hpos : 0 < (1 + 2) * Real.log (1 + 2) - 2 * Real.log 2 := by
    have h27 : (1 + 2) * Real.log (1 + 2) - 2 * Real.log 2 = Real.log (27 / 4) := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (27 : ℝ) = 3 ^ 3 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow, Real.log_pow]; push_cast; norm_num
    rw [h27]; exact Real.log_pos (by norm_num)
  linarith

private lemma setIntegral_Ioc_scale_unit {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    (∫ u in Set.Ioc (0 : ℝ) 1, g (u * r)) = r⁻¹ * ∫ ε in Set.Ioc 0 r, g ε := by
  have hrew : ∀ (b : ℝ) (f : ℝ → ℝ),
      ∫ x in Set.Ioc 0 b, f x = ∫ x in Set.Ioi (0 : ℝ), (Set.Ioc 0 b).indicator f x :=
    fun b f ↦ by
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) b ⊆ Set.Ioi 0)]
  rw [hrew 1 (fun u ↦ g (u * r)), hrew r g]
  have hind : (Set.Ioc (0 : ℝ) 1).indicator (fun u ↦ g (u * r)) =
      fun u ↦ (Set.Ioc 0 r).indicator g (u * r) := by
    ext u; simp only [Set.indicator, Set.mem_Ioc]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      exact h2 ⟨mul_pos h1.1 hr,
        (mul_le_mul_of_nonneg_right h1.2 hr.le).trans_eq (one_mul r)⟩
    · exfalso; exact h1 ⟨pos_of_mul_pos_left h2.1 hr.le,
        (mul_le_mul_iff_left₀ hr).mp (h2.2.trans_eq (one_mul r).symm)⟩
    · rfl
  rw [hind]
  simpa using MeasureTheory.integral_comp_mul_right_Ioi ((Set.Ioc 0 r).indicator g) 0 hr

private lemma integrableOn_Ioc_scale_unit {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg_nn : ∀ ε ∈ Set.Ioc 0 r, 0 ≤ g ε)
    (hu_int : IntegrableOn (fun u : ℝ ↦ g (u * r)) (Set.Ioc 0 1)) :
    IntegrableOn g (Set.Ioc 0 r) := by
  by_cases h0 : (∫ u in Set.Ioc (0 : ℝ) 1, g (u * r)) = 0
  · have hae : (fun u : ℝ ↦ g (u * r)) =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun u hu ↦ hg_nn (u * r)
          ⟨mul_pos hu.1 hr, (mul_le_mul_of_nonneg_right hu.2 hr.le).trans_eq (one_mul r)⟩))
        hu_int).mp h0
    have hae_pred : ∀ᵐ u ∂volume.restrict (Set.Ioc 0 1), g (u * r) = 0 := hae
    have hae' : ∀ᵐ ε ∂volume.restrict (Set.Ioc 0 r), (0 : ℝ) = g ε := by
      have hae0 : ∀ᵐ ε ∂volume.restrict (Set.Ioc 0 r), g ε = 0 := by
        rw [ae_restrict_iff' measurableSet_Ioc, ae_iff] at hae_pred ⊢
        have hpre : (fun u : ℝ ↦ u * r) ⁻¹' {ε | ¬(ε ∈ Set.Ioc 0 r → g ε = 0)} =
            {u | ¬(u ∈ Set.Ioc 0 1 → g (u * r) = 0)} := by
          ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_imp, Set.mem_Ioc]
          refine and_congr_left fun _ ↦ ⟨fun h ↦ ⟨pos_of_mul_pos_left h.1 hr.le,
            (mul_le_mul_iff_left₀ hr).mp (h.2.trans_eq (one_mul r).symm)⟩,
            fun h ↦ ⟨mul_pos h.1 hr,
              (mul_le_mul_of_nonneg_right h.2 hr.le).trans_eq (one_mul r)⟩⟩
        have hv := Real.volume_preimage_mul_right hr.ne' {ε | ¬(ε ∈ Set.Ioc 0 r → g ε = 0)}
        rw [hpre, hae_pred, abs_of_pos (inv_pos.mpr hr)] at hv
        exact (mul_eq_zero.mp hv.symm).resolve_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr)).ne'
      exact hae0.mono fun _ h ↦ h.symm
    exact (integrableOn_zero (μ := volume) (s := Set.Ioc 0 r)).congr_fun_ae hae'
  · have hnn_int : 0 ≤ ∫ u in Set.Ioc (0 : ℝ) 1, g (u * r) :=
      setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hg_nn (u * r)
        ⟨mul_pos hu.1 hr, (mul_le_mul_of_nonneg_right hu.2 hr.le).trans_eq (one_mul r)⟩
    have hpos : 0 < ∫ u in Set.Ioc (0 : ℝ) 1, g (u * r) := lt_of_le_of_ne hnn_int (Ne.symm h0)
    by_contra hnot
    have h1 := integral_undef hnot
    have h2 := setIntegral_Ioc_scale_unit hr g
    rw [h1, mul_zero] at h2; linarith

/-- Integrability of `ε ↦ log N(ε, closedBall x₀ r)` on `(0, ∞)` in `EuclideanSpace ℝ (Fin p)`. -/
theorem integrableOn_log_coveringNumber_closedBall_euclidean {p : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    IntegrableOn
      (fun ε : ℝ ↦ Real.log
        ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ))
      (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun ε ↦ Real.log
    ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ)
  rcases le_or_gt r 0 with hr | hr
  · have h0 : Set.EqOn (fun _ ↦ (0 : ℝ)) g (Set.Ioi 0) := fun ε _ ↦ by
      rcases hr.eq_or_lt with rfl | hr_neg
      · simp [g, Metric.closedBall_zero, Metric.coveringNumber_singleton]
      · simp [g, Metric.closedBall_eq_empty.mpr hr_neg, Metric.coveringNumber_empty]
    exact (integrableOn_zero (μ := volume) (s := Set.Ioi 0)).congr_fun h0 measurableSet_Ioi
  · rw [← Set.Ioc_union_Ioi_eq_Ioi hr.le]
    refine IntegrableOn.union ?_ ?_
    · have hlog_oc : IntegrableOn (fun ε : ℝ ↦ Real.log (1 + 2 * r / ε)) (Set.Ioc 0 r) := by
        refine integrableOn_Ioc_scale_unit hr
          (fun ε hε ↦ Real.log_nonneg (by
            have h2r : 0 < 2 * r / ε := div_pos (mul_pos zero_lt_two hr) hε.1
            linarith))
          (integrableOn_Ioc_unit_log_one_add_two_div.congr_fun (fun u _ ↦ by
            rw [mul_div_mul_right 2 u hr.ne']) measurableSet_Ioc)
      have hanti : AntitoneOn g (Set.Ioc 0 r) := fun _ h1 _ _ hle ↦
        monotone_log_nat
          (ENat.toNat_le_toNat (Metric.coveringNumber_anti (Real.toNNReal_mono hle))
            (coveringNumber_ne_top_of_totallyBounded
              (isCompact_closedBall x₀ r).totallyBounded (Real.toNNReal_pos.mpr h1.1)))
      have hg_sub_meas : Measurable (fun x : Set.Ioc (0 : ℝ) r ↦ g x.1) :=
        Antitone.measurable fun x y hxy ↦ hanti x.2 y.2 hxy
      have hg_ext_meas : Measurable
          (Function.extend (Subtype.val : Set.Ioc (0 : ℝ) r → ℝ)
            (fun x : Set.Ioc (0 : ℝ) r ↦ g x.1) (fun _ ↦ (0 : ℝ))) :=
        (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurable_extend
          hg_sub_meas measurable_const
      have hext_eq : Function.extend (Subtype.val : Set.Ioc (0 : ℝ) r → ℝ)
          (fun x : Set.Ioc (0 : ℝ) r ↦ g x.1) (fun _ ↦ (0 : ℝ)) = (Set.Ioc 0 r).indicator g := by
        ext ε
        by_cases hε : ε ∈ Set.Ioc (0 : ℝ) r
        · rw [Set.indicator_of_mem hε]
          exact Subtype.val_injective.extend_apply
            (fun x : Set.Ioc (0 : ℝ) r ↦ g x.1) (fun _ ↦ (0 : ℝ)) ⟨ε, hε⟩
        · rw [Set.indicator_of_notMem hε, Function.extend_apply']
          rintro ⟨x, rfl⟩; exact hε x.2
      rw [hext_eq] at hg_ext_meas
      refine (integrable_indicator_iff measurableSet_Ioc).mp
        ((IntegrableOn.integrable_indicator (hlog_oc.const_mul (p : ℝ)) measurableSet_Ioc).mono'
          hg_ext_meas.aestronglyMeasurable (ae_of_all _ fun ε ↦ ?_))
      by_cases hε : ε ∈ Set.Ioc (0 : ℝ) r
      · rw [Set.indicator_of_mem hε, Set.indicator_of_mem hε,
          Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
        exact log_coveringNumber_closedBall_euclidean_le x₀ hr hε.1
      · rw [Set.indicator_of_notMem hε, Set.indicator_of_notMem hε]; simp
    · have h0 : Set.EqOn (fun _ ↦ (0 : ℝ)) g (Set.Ioi r) := fun ε (hε : r < ε) ↦ by
        have hcov := coveringNumber_closedBall_euclidean_eq_one x₀ hr.le (ε := Real.toNNReal ε)
          (by rw [Real.coe_toNNReal ε (hr.trans hε).le]; exact hε.le)
        simp [g, hcov]
      exact (integrableOn_zero (μ := volume) (s := Set.Ioi r)).congr_fun h0 measurableSet_Ioi

/-- Integrability of `ε ↦ √(log N(ε, closedBall x₀ r))` on `(0, ∞)` in
`EuclideanSpace ℝ (Fin p)`. -/
theorem integrableOn_sqrt_log_coveringNumber_closedBall_euclidean {p : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin p)) (r : ℝ) :
    IntegrableOn
      (fun ε : ℝ ↦ √(Real.log
        ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ)))
      (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun ε ↦ √(Real.log
    ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ))
  let f : ℝ → ℝ := fun ε ↦ Real.log
    ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ)
  rcases le_or_gt r 0 with hr | hr
  · have h0 : Set.EqOn (fun _ ↦ (0 : ℝ)) g (Set.Ioi 0) := fun ε _ ↦ by
      rcases hr.eq_or_lt with rfl | hr_neg
      · simp [g, Metric.closedBall_zero, Metric.coveringNumber_singleton]
      · simp [g, Metric.closedBall_eq_empty.mpr hr_neg, Metric.coveringNumber_empty]
    exact (integrableOn_zero (μ := volume) (s := Set.Ioi 0)).congr_fun h0 measurableSet_Ioi
  · have hf_int := integrableOn_log_coveringNumber_closedBall_euclidean x₀ r
    rw [← Set.Ioc_union_Ioi_eq_Ioi hr.le]
    refine IntegrableOn.union ?_ ?_
    · refine ((hf_int.mono_set Set.Ioc_subset_Ioi_self).add
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))).mono'
        (Real.continuous_sqrt.comp_aestronglyMeasurable
          (hf_int.mono_set Set.Ioc_subset_Ioi_self).aestronglyMeasurable) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun ε _ ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hnn : 0 ≤ f ε := Real.log_natCast_nonneg _
        change √(f ε) ≤ f ε + 1
        nlinarith [sq_nonneg (√(f ε) - 1), Real.sq_sqrt hnn]
    · have h0 : Set.EqOn (fun _ ↦ (0 : ℝ)) g (Set.Ioi r) := fun ε (hε : r < ε) ↦ by
        have hcov := coveringNumber_closedBall_euclidean_eq_one x₀ hr.le (ε := Real.toNNReal ε)
          (by rw [Real.coe_toNNReal ε (hr.trans hε).le]; exact hε.le)
        simp [g, hcov]
      exact (integrableOn_zero (μ := volume) (s := Set.Ioi r)).congr_fun h0 measurableSet_Ioi

/-- **Linear metric entropy integral bound for Euclidean closed balls**: for `0 ≤ r`,
`∫ ε in Set.Ioi (0 : ℝ), log N(ε, closedBall x₀ r) ≤ (21 / 10 : ℝ) * r * (p : ℝ)`. -/
theorem integral_log_coveringNumber_closedBall_euclidean_le {p : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 ≤ r) :
    (∫ ε in Set.Ioi (0 : ℝ),
        Real.log ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ)) ≤
      (21 / 10 : ℝ) * r * (p : ℝ) := by
  let g : ℝ → ℝ := fun ε ↦ Real.log
    ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ)
  rcases hr.eq_or_lt with rfl | hr_pos
  · have h0 : Set.EqOn g (fun _ ↦ 0) (Set.Ioi 0) := fun ε _ ↦ by
      simp [g, Metric.closedBall_zero, Metric.coveringNumber_singleton]
    rw [setIntegral_congr_fun measurableSet_Ioi h0]; simp
  · have hint := integrableOn_log_coveringNumber_closedBall_euclidean x₀ r
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) r) (Set.Ioi r) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
    have htail : ∫ ε in Set.Ioi r, g ε = 0 := by
      have h0 : Set.EqOn g (fun _ ↦ 0) (Set.Ioi r) := fun ε (hε : r < ε) ↦ by
        have hcov := coveringNumber_closedBall_euclidean_eq_one x₀ hr_pos.le (ε := Real.toNNReal ε)
          (by rw [Real.coe_toNNReal ε (hr_pos.trans hε).le]; exact hε.le)
        simp [g, hcov]
      rw [setIntegral_congr_fun measurableSet_Ioi h0]; simp
    rw [← Set.Ioc_union_Ioi_eq_Ioi hr_pos.le, setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hr_pos.le)),
      htail, add_zero]
    have hlog_oc : IntegrableOn (fun ε : ℝ ↦ Real.log (1 + 2 * r / ε)) (Set.Ioc 0 r) :=
      integrableOn_Ioc_scale_unit hr_pos
        (fun ε hε ↦ Real.log_nonneg (by
          have h2r : 0 < 2 * r / ε := div_pos (mul_pos zero_lt_two hr_pos) hε.1
          linarith))
        (integrableOn_Ioc_unit_log_one_add_two_div.congr_fun (fun u _ ↦ by
          rw [mul_div_mul_right 2 u hr_pos.ne']) measurableSet_Ioc)
    have hscale : (∫ u in Set.Ioc (0 : ℝ) 1, Real.log (1 + 2 / u)) =
        r⁻¹ * ∫ ε in Set.Ioc 0 r, Real.log (1 + 2 * r / ε) := by
      rw [← setIntegral_Ioc_scale_unit hr_pos (fun ε ↦ Real.log (1 + 2 * r / ε))]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
        rw [mul_div_mul_right 2 u hr_pos.ne']
    have hunit_eq : ∫ u in Set.Ioc (0 : ℝ) 1, Real.log (1 + 2 / u) = Real.log (27 / 4) := by
      rw [integral_Ioc_log_one_add_two_div_eq 0 1 le_rfl zero_le_one]
      simp only [zero_add, Real.log_zero, mul_zero, sub_zero, Real.log_one]
      rw [Real.log_div (by norm_num) (by norm_num),
        show (27 : ℝ) = 3 ^ 3 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow, Real.log_pow]; push_cast; norm_num
    have hlog_le : Real.log (27 / 4) ≤ (21 / 10 : ℝ) := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 21 / 10) 7
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hsum
      norm_num [Nat.factorial] at hsum ⊢; linarith
    calc (∫ ε in Set.Ioc 0 r, g ε)
        ≤ ∫ ε in Set.Ioc 0 r, (p : ℝ) * Real.log (1 + 2 * r / ε) :=
          setIntegral_mono_ae_restrict (hint.mono_set Set.Ioc_subset_Ioi_self)
            (hlog_oc.const_mul _) ((ae_restrict_iff' measurableSet_Ioc).mpr
              (ae_of_all _ fun ε hε ↦ log_coveringNumber_closedBall_euclidean_le x₀ hr_pos hε.1))
      _ = (p : ℝ) * (r * ∫ u in Set.Ioc (0 : ℝ) 1, Real.log (1 + 2 / u)) := by
          rw [integral_const_mul, hscale, mul_inv_cancel_left₀ hr_pos.ne']
      _ ≤ (p : ℝ) * (r * (21 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hunit_eq.trans_le hlog_le) hr_pos.le)
            (Nat.cast_nonneg p)
      _ = (21 / 10 : ℝ) * r * (p : ℝ) := by ring

private lemma log_one_add_sq_le_nineteen_div_twentyfive {t : ℝ} (ht : 63 / 20 ≤ t) :
    Real.log (1 + t ^ 2) ≤ (19 / 25 : ℝ) * t := by
  let h : ℝ → ℝ := fun x ↦ (19 / 25 : ℝ) * x - Real.log (1 + x ^ 2)
  have hh_deriv : ∀ x ∈ Set.Ici (63 / 20 : ℝ),
      HasDerivAt h ((19 / 25 : ℝ) - 2 * x / (1 + x ^ 2)) x := by
    intro x _
    have h1x : 0 < 1 + x ^ 2 := by positivity
    have h1 : HasDerivAt (fun s : ℝ ↦ (19 / 25 : ℝ) * s) (19 / 25) x := by
      simpa using (hasDerivAt_id x).const_mul (19 / 25 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    convert h1.sub (h2.log h1x.ne') using 1
  have hmono : MonotoneOn h (Set.Ici (63 / 20)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hh_deriv x (by rw [interior_Ici] at hx; exact hx.le)).differentiableAt
        |>.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx0 : 63 / 20 ≤ x := hx.le
    rw [(hh_deriv x hx0).deriv, sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x - 63 / 20)]
  have h0 : 0 ≤ h (63 / 20) := by
    dsimp only [h]; rw [sub_nonneg, Real.log_le_iff_le_exp (by norm_num)]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 25 * (63 / 20)) 9
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hsum
    norm_num [Nat.factorial] at hsum ⊢; linarith
  have hle := hmono Set.self_mem_Ici ht ht
  dsimp only [h] at h0 hle; linarith

private lemma integrableOn_and_integral_Ioc_unit_sqrt_log :
    IntegrableOn (fun u : ℝ ↦ √(Real.log (1 + 2 / u))) (Set.Ioc 0 1) ∧
      (∫ u in Set.Ioc (0 : ℝ) 1, √(Real.log (1 + 2 / u))) ≤ (142 / 100 : ℝ) := by
  have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 (1 / 5) ∪ Set.Ioc (1 / 5) 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 5)) (Set.Ioc (1 / 5) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  let c₁ : ℝ := (√19 / 5) * (2 : ℝ) ^ (1 / 4 : ℝ)
  let dom₁ : ℝ → ℝ := fun u ↦ c₁ * u ^ (-1 / 4 : ℝ)
  have hdom₁_eq : (∫ u in Set.Ioc (0 : ℝ) (1 / 5), dom₁ u) =
      c₁ * ((4 / 3 : ℝ) * (1 / 5 : ℝ) ^ (3 / 4 : ℝ)) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 5)]
    congr 1
    let F : ℝ → ℝ := fun u ↦ (4 / 3 : ℝ) * u ^ (3 / 4 : ℝ)
    have hF_cont : ContinuousOn F (Set.Icc 0 (1 / 5)) :=
      (continuous_const.mul
        (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num)))).continuousOn
    have hF_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 5),
        HasDerivAt F (u ^ (-1 / 4 : ℝ)) u := fun u hu ↦ by
      convert ((Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).const_mul (4 / 3 : ℝ)) using 1
      norm_num; ring
    rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 5) hF_cont hF_deriv (fun _ hu ↦ Real.rpow_nonneg hu.1.le _)]
    simp [F, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
  have hdom₁_int : IntegrableOn dom₁ (Set.Ioc 0 (1 / 5)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 5)]
    by_contra hnot
    have h0 := intervalIntegral.integral_undef hnot
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 5), h0] at hdom₁_eq
    have hpos : 0 < c₁ * ((4 / 3 : ℝ) * (1 / 5 : ℝ) ^ (3 / 4 : ℝ)) := by
      dsimp only [c₁]; positivity
    linarith
  have hpiece₁_bound : c₁ * ((4 / 3 : ℝ) * (1 / 5 : ℝ) ^ (3 / 4 : ℝ)) ≤ (42 / 100 : ℝ) := by
    have hpow4 : (c₁ * ((4 / 3 : ℝ) * (1 / 5 : ℝ) ^ (3 / 4 : ℝ))) ^ 4 ≤ (42 / 100 : ℝ) ^ 4 := by
      dsimp only [c₁]
      have h1 :
          ((√19 / 5) * (2 : ℝ) ^ (1 / 4 : ℝ) * ((4 / 3 : ℝ) * (1 / 5 : ℝ) ^ (3 / 4 : ℝ))) ^ 4 =
          (√19 ^ 2) ^ 2 / 5 ^ 4 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * (4 / 3 : ℝ) ^ 4 *
            ((1 / 5 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by ring
      rw [h1, Real.sq_sqrt (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((1 / 5 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) hpow4
  have hpt₁ : ∀ u ∈ Set.Ioc (0 : ℝ) (1 / 5), √(Real.log (1 + 2 / u)) ≤ dom₁ u := by
    intro u hu
    have hu_pos : 0 < u := hu.1; have hu_le : u ≤ 1 / 5 := hu.2
    have ht_ge : 63 / 20 ≤ √(2 / u) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hu_pos]; nlinarith
    have hlog := log_one_add_sq_le_nineteen_div_twentyfive ht_ge
    rw [Real.sq_sqrt (by positivity)] at hlog
    refine (Real.sqrt_le_sqrt hlog).trans_eq ?_
    have hu_pow : √(√(2 / u)) = (2 : ℝ) ^ (1 / 4 : ℝ) * u ^ (-1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        Real.div_rpow zero_le_two hu_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg_one, ← Real.rpow_mul hu_pos.le]
      norm_num
    rw [Real.sqrt_mul (by norm_num), show (19 / 25 : ℝ) = 19 / 5 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num), hu_pow]
    dsimp only [dom₁, c₁]; ring
  let dom₂ : ℝ → ℝ := fun u ↦ (2 / 5 : ℝ) * Real.log (1 + 2 / u) + 5 / 8
  have hlog_cont : ContinuousOn (fun u : ℝ ↦ Real.log (1 + 2 / u)) (Set.Icc (1 / 5) 1) := by
    refine Real.continuousOn_log.comp ?_ (fun u hu ↦ by
      have : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
      exact (by positivity : 0 < 1 + 2 / u).ne')
    exact continuousOn_const.add (continuousOn_const.div continuousOn_id fun u hu ↦
      (lt_of_lt_of_le (by norm_num) hu.1).ne')
  have hdom₂_int : IntegrableOn dom₂ (Set.Ioc (1 / 5) 1) :=
    ((hlog_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _).add
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hdom₂_eq : (∫ u in Set.Ioc (1 / 5 : ℝ) 1, dom₂ u) =
      (2 / 5 : ℝ) * (3 * Real.log 3 + 2 * Real.log 5 - (11 / 5 : ℝ) * Real.log 11) + 1 / 2 := by
    rw [integral_add ((hlog_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
      integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul,
      integral_Ioc_log_one_add_two_div_eq (1 / 5) 1 (by norm_num) (by norm_num)]
    simp only [Real.log_one, mul_zero, sub_zero]
    rw [show (1 : ℝ) + 2 = 3 by norm_num, show (1 / 5 : ℝ) + 2 = 11 / 5 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div one_ne_zero (by norm_num), Real.log_one]
    ring
  have hpiece₂_bound :
      (2 / 5 : ℝ) * (3 * Real.log 3 + 2 * Real.log 5 - (11 / 5 : ℝ) * Real.log 11) + 1 / 2 ≤
        (996 / 1000 : ℝ) := by
    have hcomb : 15 * Real.log 3 + 10 * Real.log 5 - 11 * Real.log 11 ≤ (31 / 5 : ℝ) := by
      have h1 : 15 * Real.log 3 + 10 * Real.log 5 = Real.log (3 ^ 15 * 5 ^ 10) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
      have h2 : 11 * Real.log 11 = Real.log (11 ^ 11) := by rw [Real.log_pow]; push_cast; ring
      rw [h1, h2, ← Real.log_div (by positivity) (by positivity),
        Real.log_le_iff_le_exp (by positivity)]
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 31 / 5) 16
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hsum
      norm_num [Nat.factorial] at hsum ⊢; linarith
    linarith
  have hpt₂ : ∀ u ∈ Set.Ioc (1 / 5 : ℝ) 1, √(Real.log (1 + 2 / u)) ≤ dom₂ u := by
    intro u hu
    have hu_pos : 0 < u := lt_trans (by norm_num) hu.1
    have hnn : 0 ≤ Real.log (1 + 2 / u) :=
      Real.log_nonneg (by have h2u : 0 < 2 / u := by positivity
                          linarith)
    dsimp only [dom₂]; nlinarith [sq_nonneg (√(Real.log (1 + 2 / u)) - 5 / 4), Real.sq_sqrt hnn]
  have hint1 : IntegrableOn (fun u : ℝ ↦ √(Real.log (1 + 2 / u))) (Set.Ioc 0 (1 / 5)) :=
    hdom₁_int.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
      (integrableOn_Ioc_unit_log_one_add_two_div.mono_set
        (Set.Ioc_subset_Ioc_right (by norm_num))).aestronglyMeasurable)
      (by rw [ae_restrict_iff' measurableSet_Ioc]; exact ae_of_all _ fun u hu ↦
        (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (hpt₁ u hu))
  have hint2 : IntegrableOn (fun u : ℝ ↦ √(Real.log (1 + 2 / u))) (Set.Ioc (1 / 5) 1) :=
    hdom₂_int.mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
      (integrableOn_Ioc_unit_log_one_add_two_div.mono_set
        (Set.Ioc_subset_Ioc_left (by norm_num))).aestronglyMeasurable)
      (by rw [ae_restrict_iff' measurableSet_Ioc]; exact ae_of_all _ fun u hu ↦
        (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (hpt₂ u hu))
  refine ⟨hsplit ▸ hint1.union hint2, ?_⟩
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
  have hi1 : (∫ u in Set.Ioc 0 (1 / 5), √(Real.log (1 + 2 / u))) ≤ 42 / 100 :=
    (setIntegral_mono_ae_restrict hint1 hdom₁_int
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hpt₁))).trans
      (hdom₁_eq.trans_le hpiece₁_bound)
  have hi2 : (∫ u in Set.Ioc (1 / 5) 1, √(Real.log (1 + 2 / u))) ≤ 996 / 1000 :=
    (setIntegral_mono_ae_restrict hint2 hdom₂_int
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hpt₂))).trans
      (hdom₂_eq.trans_le hpiece₂_bound)
  linarith

/-- **Square-root metric entropy integral bound for Euclidean closed balls**: for `0 ≤ r`,
`∫ ε in Set.Ioi (0 : ℝ), √(log N(ε, closedBall x₀ r)) ≤ (142 / 100 : ℝ) * r * √(p : ℝ)`. -/
theorem integral_sqrt_log_coveringNumber_closedBall_euclidean_le {p : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 ≤ r) :
    (∫ ε in Set.Ioi (0 : ℝ),
        √(Real.log
          ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ))) ≤
      (142 / 100 : ℝ) * r * √(p : ℝ) := by
  let g : ℝ → ℝ := fun ε ↦ √(Real.log
    ((Metric.coveringNumber (Real.toNNReal ε) (Metric.closedBall x₀ r)).toNat : ℝ))
  rcases hr.eq_or_lt with rfl | hr_pos
  · have h0 : Set.EqOn g (fun _ ↦ 0) (Set.Ioi 0) := fun ε _ ↦ by
      simp [g, Metric.closedBall_zero, Metric.coveringNumber_singleton]
    rw [setIntegral_congr_fun measurableSet_Ioi h0]; simp
  · have hint := integrableOn_sqrt_log_coveringNumber_closedBall_euclidean x₀ r
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) r) (Set.Ioi r) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
    have htail : ∫ ε in Set.Ioi r, g ε = 0 := by
      have h0 : Set.EqOn g (fun _ ↦ 0) (Set.Ioi r) := fun ε (hε : r < ε) ↦ by
        have hcov := coveringNumber_closedBall_euclidean_eq_one x₀ hr_pos.le (ε := Real.toNNReal ε)
          (by rw [Real.coe_toNNReal ε (hr_pos.trans hε).le]; exact hε.le)
        simp [g, hcov]
      rw [setIntegral_congr_fun measurableSet_Ioi h0]; simp
    rw [← Set.Ioc_union_Ioi_eq_Ioi hr_pos.le, setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hr_pos.le)),
      htail, add_zero]
    obtain ⟨hu_int, hu_le⟩ := integrableOn_and_integral_Ioc_unit_sqrt_log
    have hsqrt_oc : IntegrableOn (fun ε : ℝ ↦ √(Real.log (1 + 2 * r / ε))) (Set.Ioc 0 r) :=
      integrableOn_Ioc_scale_unit hr_pos (fun _ _ ↦ Real.sqrt_nonneg _)
        (hu_int.congr_fun (fun u _ ↦ by
          rw [mul_div_mul_right 2 u hr_pos.ne']) measurableSet_Ioc)
    have hscale : (∫ u in Set.Ioc (0 : ℝ) 1, √(Real.log (1 + 2 / u))) =
        r⁻¹ * ∫ ε in Set.Ioc 0 r, √(Real.log (1 + 2 * r / ε)) := by
      rw [← setIntegral_Ioc_scale_unit hr_pos (fun ε ↦ √(Real.log (1 + 2 * r / ε)))]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
        rw [mul_div_mul_right 2 u hr_pos.ne']
    calc (∫ ε in Set.Ioc 0 r, g ε)
        ≤ ∫ ε in Set.Ioc 0 r, √(p : ℝ) * √(Real.log (1 + 2 * r / ε)) :=
          setIntegral_mono_ae_restrict (hint.mono_set Set.Ioc_subset_Ioi_self)
            (hsqrt_oc.const_mul _) ((ae_restrict_iff' measurableSet_Ioc).mpr
              (ae_of_all _ fun ε hε ↦ (Real.sqrt_le_sqrt
                (log_coveringNumber_closedBall_euclidean_le x₀ hr_pos hε.1)).trans_eq
                (Real.sqrt_mul (Nat.cast_nonneg p) _)))
      _ = √(p : ℝ) * (r * ∫ u in Set.Ioc (0 : ℝ) 1, √(Real.log (1 + 2 / u))) := by
          rw [integral_const_mul, hscale, mul_inv_cancel_left₀ hr_pos.ne']
      _ ≤ √(p : ℝ) * (r * (142 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hu_le hr_pos.le) (Real.sqrt_nonneg _)
      _ = (142 / 100 : ℝ) * r * √(p : ℝ) := by ring

/-! ### 3. Two-Sided Sharpness Witness on the Planar Unit Disk -/

/-- Non-vacuity and sharpness witness for Euclidean closed balls: on `EuclideanSpace ℝ (Fin 2)`
at radius `r = 1`, the square-root covering entropy integral is strictly positive and bounded
above by `(142 / 100 : ℝ) * √2`. -/
theorem integral_coveringNumber_closedBall_fin_two_pos_and_le :
    let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    0 < (∫ ε in Set.Ioi (0 : ℝ),
          √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) B).toNat : ℝ))) ∧
      (∫ ε in Set.Ioi (0 : ℝ),
          √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) B).toNat : ℝ))) ≤
        (142 / 100 : ℝ) * √2 := by
  intro B
  refine ⟨?_, ?_⟩
  · let g : ℝ → ℝ :=
      fun ε ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) B).toNat : ℝ))
    have hint := integrableOn_sqrt_log_coveringNumber_closedBall_euclidean
      (0 : EuclideanSpace ℝ (Fin 2)) 1
    have hsub : (∫ ε in Set.Ioc (1 / 4 : ℝ) (1 / 2), g ε) ≤ ∫ ε in Set.Ioi (0 : ℝ), g ε :=
      setIntegral_mono_set hint (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
        (Filter.Eventually.of_forall fun _ hx ↦ lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hx.1)
    have hpt : ∀ ε ∈ Set.Ioc (1 / 4 : ℝ) (1 / 2), √(Real.log 2) ≤ g ε := by
      intro ε hε
      have hε_pos : 0 < ε := lt_trans (by norm_num) hε.1
      have hcov_ge2 : 2 ≤ (Metric.coveringNumber (Real.toNNReal ε) B).toNat := by
        by_contra hlt; push Not at hlt
        have htop := coveringNumber_ne_top_of_totallyBounded
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).totallyBounded
          (Real.toNNReal_pos.mpr hε_pos)
        have hpos : 0 < Metric.coveringNumber (Real.toNNReal ε) B :=
          Metric.coveringNumber_pos_iff.mpr (Metric.nonempty_closedBall.mpr zero_le_one)
        have hcov_pos : 1 ≤ (Metric.coveringNumber (Real.toNNReal ε) B).toNat :=
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦
            absurd ((ENat.natCast_toNat htop).symm.trans (by exact_mod_cast h0)) hpos.ne')
        have hcov1 : Metric.coveringNumber (Real.toNNReal ε) B = 1 :=
          (ENat.natCast_toNat htop).symm.trans
            (by exact_mod_cast
              (show (Metric.coveringNumber (Real.toNNReal ε) B).toNat = 1 by omega))
        obtain ⟨C, _, _, hcover, henc⟩ := Metric.exists_set_encard_eq_coveringNumber htop
        rw [hcov1, Set.encard_eq_one] at henc; obtain ⟨c, rfl⟩ := henc
        have he1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ B := by
          simp [B, Metric.mem_closedBall, PiLp.norm_single]
        have he2 : EuclideanSpace.single (0 : Fin 2) (-1 : ℝ) ∈ B := by
          simp [B, Metric.mem_closedBall, PiLp.norm_single]
        have hc1 : dist (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) c ≤ ε := by
          have hm := hcover.subset_iUnion_closedBall he1
          simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left, Metric.mem_closedBall,
            Real.coe_toNNReal ε hε_pos.le] at hm; exact hm
        have hc2 : dist (EuclideanSpace.single (0 : Fin 2) (-1 : ℝ)) c ≤ ε := by
          have hm := hcover.subset_iUnion_closedBall he2
          simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left, Metric.mem_closedBall,
            Real.coe_toNNReal ε hε_pos.le] at hm; exact hm
        have hdist2 : dist (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
            (EuclideanSpace.single (0 : Fin 2) (-1 : ℝ)) = 2 := by
          rw [dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single]; norm_num
        linarith [dist_triangle_right (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (EuclideanSpace.single (0 : Fin 2) (-1 : ℝ)) c, hε.2]
      exact Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by exact_mod_cast hcov_ge2))
    have hconst := setIntegral_mono_on
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := √(Real.log 2)))
      (hint.mono_set (fun _ hx ↦ lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hx.1))
      measurableSet_Ioc hpt
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul] at hconst
    dsimp only [g] at hsub
    exact (mul_pos (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 4)
      (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))).trans_le (hconst.trans hsub)
  · simpa using integral_sqrt_log_coveringNumber_closedBall_euclidean_le
      (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one

end EuclideanBallCovering
end Metric
end
