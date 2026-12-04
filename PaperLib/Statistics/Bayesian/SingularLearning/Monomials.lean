module

public import PaperLib.Statistics.Bayesian.SingularLearning.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Monomial and Normal-Crossing Singularities

This module computes the exact local learning coefficient (real log canonical threshold) and
multiplicity `(lam, m)` for the canonical building-block monomials and normal-crossing products:

1. Weighted univariate monomials `K(x) = (x 0) ^ (2 * k)` (`k ≥ 1`) with weight `|x 0| ^ h`
   (`h : ℕ`) on `Fin 1 → ℝ`, yielding `(lam, m) = ((h + 1) / (2 * k), 1)`.
2. The unweighted univariate square `K(x) = (x 0) ^ 2` on `Fin 1 → ℝ`, yielding `(1 / 2, 1)`.
3. The planar normal-crossing product `K(x) = (x 0) ^ 2 * (x 1) ^ 2` on `Fin 2 → ℝ`, yielding
   `(1 / 2, 2)`.

## Main declarations

- `PaperLib.ProbabilityTheory.lintegral_Ioo_abs_pow`
- `PaperLib.ProbabilityTheory.hasWeightedLocalRLCTAt_monomial_fin1`
- `PaperLib.ProbabilityTheory.hasLocalRLCTAt_sq_fin1`
- `PaperLib.ProbabilityTheory.hasLocalRLCTAt_prod_sq_fin2`
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

section Monomials

/-- Exact integral of `|t| ^ h` over `(-a, a)` for `a ≥ 0`:
`∫⁻ t in Ioo (-a) a, ENNReal.ofReal (|t| ^ h) = ENNReal.ofReal (2 * a ^ (h + 1) / (h + 1))`. -/
lemma lintegral_Ioo_abs_pow (h : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t : ℝ in Ioo (-a) a, ENNReal.ofReal (|t| ^ h) =
      ENNReal.ofReal (2 * a ^ (h + 1) / (h + 1 : ℝ)) := by
  have h1 : ∫⁻ t : ℝ in Ioo (-a) a, ENNReal.ofReal (|t| ^ h) =
      ENNReal.ofReal (∫ t : ℝ in Ioo (-a) a, |t| ^ h) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact (continuous_abs.pow h).continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Ioo_subset_Icc_self
    · exact Eventually.of_forall fun t ↦ by positivity
  rw [h1]
  congr 1
  rw [(MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume) (f := fun t : ℝ ↦ |t| ^ h)).symm,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := -a) (b := 0) (c := a) (f := fun t : ℝ ↦ |t| ^ h)
    ((continuous_abs.pow h).intervalIntegrable _ _)
    ((continuous_abs.pow h).intervalIntegrable _ _)).symm
  rw [hsplit]
  have hright : ∫ t in (0 : ℝ)..a, |t| ^ h = a ^ (h + 1) / (h + 1 : ℝ) := by
    calc ∫ t in (0 : ℝ)..a, |t| ^ h
        = ∫ t in (0 : ℝ)..a, t ^ h := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le ha] at ht
          rw [abs_of_nonneg ht.1]
      _ = a ^ (h + 1) / (h + 1 : ℝ) := by simp [integral_pow]
  have hleft : ∫ t in (-a)..(0 : ℝ), |t| ^ h = a ^ (h + 1) / (h + 1 : ℝ) := by
    have hneg := intervalIntegral.integral_comp_neg (f := fun t : ℝ ↦ |t| ^ h) (a := -a) (b := 0)
    simp only [abs_neg, neg_neg, neg_zero] at hneg
    rw [hneg, hright]
  rw [hleft, hright]
  ring

/-- Weighted univariate monomial RLCT: for `k ≥ 1` and `h : ℕ`, `K(x) = (x 0) ^ (2 * k)` with
weight `w(x) = |x 0| ^ h` on `Fin 1 → ℝ` has local RLCT `((h + 1) / (2 * k), 1)` at `0`. -/
theorem hasWeightedLocalRLCTAt_monomial_fin1 {k : ℕ} (hk : 1 ≤ k) (h : ℕ) :
    HasWeightedLocalRLCTAt (fun x : Fin 1 → ℝ ↦ (x 0) ^ (2 * k))
      (fun x : Fin 1 → ℝ ↦ |x 0| ^ h) 0 (((h : ℝ) + 1) / (2 * (k : ℝ))) 1 := by
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hh_pos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  set lam : ℝ := ((h : ℝ) + 1) / (2 * (k : ℝ))
  have hlam : 0 ≤ lam := div_nonneg hh_pos.le hk_pos.le
  refine hasWeightedLocalRLCTAt_of_ball hlam le_rfl one_pos fun r hr _ ↦ ?_
  have hr_pow : 0 < r ^ (2 * k) := pow_pos hr (2 * k)
  set c : ℝ := 2 / ((h : ℝ) + 1)
  have hc : 0 < c := div_pos two_pos hh_pos
  refine ⟨c, c, hc, hc, ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < r ^ (2 * k) :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hr_pow)
  let φ : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving φ volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε (hε0 : (0 : ℝ) < ε) hεr
  set a : ℝ := ε ^ ((1 : ℝ) / (2 * (k : ℝ)))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hε0 _
  have ha_pow : a ^ (2 * k) = ε := by
    rw [← Real.rpow_natCast a (2 * k), ← Real.rpow_mul hε0.le]
    push_cast
    rw [one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have ha_lt_r : a < r := by
    by_contra hge
    push Not at hge
    have : r ^ (2 * k) ≤ a ^ (2 * k) := pow_le_pow_left₀ hr.le hge (2 * k)
    linarith [ha_pow]
  have hvol : weightedSublevelVolume (fun x : Fin 1 → ℝ ↦ (x 0) ^ (2 * k))
      (fun x : Fin 1 → ℝ ↦ |x 0| ^ h) (Metric.ball 0 r) ε =
      ENNReal.ofReal (c * (ε ^ lam * (-Real.log ε) ^ (1 - 1))) := by
    rw [weightedSublevelVolume_def]
    have hset : φ '' {x ∈ Metric.ball (0 : Fin 1 → ℝ) r | (x 0) ^ (2 * k) < ε} =
        Ioo (-a) a := by
      ext t
      simp only [φ, MeasurableEquiv.funUnique, mem_image, mem_ofPred_eq, Metric.mem_ball,
        dist_pi_lt_iff hr, Fin.forall_fin_one, Pi.zero_apply, Real.dist_eq, sub_zero, mem_Ioo]
      constructor
      · rintro ⟨x, ⟨_, hxk⟩, rfl⟩
        change (x 0) ^ (2 * k) < ε at hxk
        have habs_lt : |x 0| < a := by
          by_contra hge
          push Not at hge
          have h1 : a ^ (2 * k) ≤ |x 0| ^ (2 * k) := pow_le_pow_left₀ ha_pos.le hge (2 * k)
          have h2 : |x 0| ^ (2 * k) = (x 0) ^ (2 * k) := by
            rw [pow_mul, sq_abs, ← pow_mul]
          rw [h2, ha_pow] at h1
          exact absurd hxk (not_lt.mpr h1)
        exact abs_lt.mp habs_lt
      · intro ht
        have habs : |t| < a := abs_lt.mpr ht
        refine ⟨fun _ ↦ t, ⟨habs.trans ha_lt_r, ?_⟩, rfl⟩
        calc t ^ (2 * k) = |t| ^ (2 * k) := by rw [pow_mul, ← sq_abs t, ← pow_mul]
          _ < a ^ (2 * k) := pow_lt_pow_left₀ habs (abs_nonneg t) (by omega)
          _ = ε := ha_pow
    have hpush := hmp.setLIntegral_comp_emb φ.measurableEmbedding
      (fun t : ℝ ↦ ENNReal.ofReal (|t| ^ h))
      {x ∈ Metric.ball (0 : Fin 1 → ℝ) r | (x 0) ^ (2 * k) < ε}
    rw [hset] at hpush
    calc ∫⁻ x in {x ∈ Metric.ball (0 : Fin 1 → ℝ) r | (x 0) ^ (2 * k) < ε},
          ENNReal.ofReal (|x 0| ^ h)
        = ∫⁻ t in Ioo (-a) a, ENNReal.ofReal (|t| ^ h) := hpush
      _ = ENNReal.ofReal (2 * a ^ (h + 1) / ((h : ℝ) + 1)) :=
          lintegral_Ioo_abs_pow h ha_pos.le
      _ = ENNReal.ofReal (c * (ε ^ lam * (-Real.log ε) ^ (1 - 1))) := by
          congr 1
          have ha_h : a ^ (h + 1) = ε ^ lam := by
            rw [← Real.rpow_natCast a (h + 1), ← Real.rpow_mul hε0.le]
            congr 1
            push_cast
            dsimp [lam]
            ring
          rw [ha_h, Nat.sub_self, pow_zero, mul_one]
          dsimp [c]
          ring
  exact ⟨hvol.ge, hvol.le⟩

/-- Univariate square `K(x) = (x 0) ^ 2` on `Fin 1 → ℝ` has local RLCT `(1 / 2, 1)` at `0`. -/
theorem hasLocalRLCTAt_sq_fin1 :
    HasLocalRLCTAt (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2) 0 (1 / 2) 1 := by
  rw [hasLocalRLCTAt_def]
  simpa using hasWeightedLocalRLCTAt_monomial_fin1 (k := 1) le_rfl 0

/-- Planar normal-crossing product singularity `K(x) = (x 0) ^ 2 * (x 1) ^ 2` on `Fin 2 → ℝ` has
local learning coefficient `1 / 2` and multiplicity `2` at `0`. -/
theorem hasLocalRLCTAt_prod_sq_fin2 :
    HasLocalRLCTAt (fun x : Fin 2 → ℝ ↦ (x 0) ^ 2 * (x 1) ^ 2) 0 (1 / 2) 2 := by
  refine hasLocalRLCTAt_of_ball (by norm_num) (by norm_num) one_pos fun r hr _ ↦ ?_
  let φ : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving φ volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  refine ⟨1, 4, one_pos, by norm_num, ?_⟩
  have hlt1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)
  have hltr4 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < r ^ 4 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (pow_pos hr 4))
  have hlog_big : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 4 * (|2 * Real.log r| + 1) ≤ -Real.log ε :=
    (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually
      (Filter.eventually_ge_atTop _)
  filter_upwards [self_mem_nhdsWithin, hlt1, hltr4, hlog_big] with
    ε (hε0 : (0 : ℝ) < ε) hε1 hεr4 hlog
  set s : ℝ := Real.sqrt ε
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hε0
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt hε0.le
  have hs_lt_r2 : s < r ^ 2 := by
    have h1 : s ^ 2 < (r ^ 2) ^ 2 := by rw [hs_sq]; ring_nf; exact hεr4
    nlinarith [sq_nonneg r]
  have hsr_lt_r : s / r < r := (div_lt_iff₀ hr).mpr (by nlinarith)
  have hsr_pos : 0 < s / r := div_pos hs_pos hr
  have hs_eq_rpow : s = ε ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow ε
  set E : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < r ∧ |p.2| < r ∧ p.1 ^ 2 * p.2 ^ 2 < ε}
  have hE_meas : MeasurableSet E := by
    refine ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
        (isOpen_lt ((continuous_fst.pow 2).mul (continuous_snd.pow 2))
          continuous_const))).measurableSet
  have hvol_E : sublevelVolume (fun x : Fin 2 → ℝ ↦ (x 0) ^ 2 * (x 1) ^ 2)
      (Metric.ball 0 r) ε = (volume.prod volume) E := by
    rw [sublevelVolume_def, ← hmp.measure_preimage_emb φ.measurableEmbedding]
    congr 1
    ext x
    simp only [φ, E, mem_preimage, mem_ofPred_eq, MeasurableEquiv.finTwoArrow_apply,
      Metric.mem_ball, dist_pi_lt_iff hr, Fin.forall_fin_two, Pi.zero_apply, Real.dist_eq,
      sub_zero, and_assoc]
  have hslice : ∀ u : ℝ,
      volume (Prod.mk u ⁻¹' E) =
        if |u| < r then
          if |u| ≤ s / r then ENNReal.ofReal (2 * r) else ENNReal.ofReal (2 * (s / |u|))
        else 0 := by
    intro u
    by_cases hu : |u| < r
    · simp only [hu, ↓reduceIte]
      by_cases hus : |u| ≤ s / r
      · simp only [hus, ↓reduceIte]
        have hset : Prod.mk u ⁻¹' E = Ioo (-r) r := by
          ext v
          simp only [E, mem_preimage, mem_ofPred_eq, hu, true_and, mem_Ioo]
          refine ⟨fun h ↦ abs_lt.mp h.1, fun hv ↦ ⟨abs_lt.mpr hv, ?_⟩⟩
          have hv_abs : |v| < r := abs_lt.mpr hv
          have hprod : |u| * |v| < s := by
            calc |u| * |v| ≤ (s / r) * |v| := mul_le_mul_of_nonneg_right hus (abs_nonneg v)
              _ < (s / r) * r := mul_lt_mul_of_pos_left hv_abs hsr_pos
              _ = s := div_mul_cancel₀ s hr.ne'
          calc u ^ 2 * v ^ 2 = (|u| * |v|) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
            _ < s ^ 2 := pow_lt_pow_left₀ hprod (by positivity) (by norm_num)
            _ = ε := hs_sq
        rw [hset, Real.volume_Ioo]
        congr 1; ring
      · simp only [hus, ↓reduceIte]
        push Not at hus
        have hu_pos : 0 < |u| := hsr_pos.trans hus
        have hsu_lt_r : s / |u| < r := by
          rw [div_lt_iff₀ hu_pos]
          have h1 : s < |u| * r := (div_lt_iff₀ hr).mp hus
          linarith
        have hset : Prod.mk u ⁻¹' E = Ioo (-(s / |u|)) (s / |u|) := by
          ext v
          simp only [E, mem_preimage, mem_ofPred_eq, hu, true_and, mem_Ioo]
          constructor
          · rintro ⟨_, hprod⟩
            have habs_lt : |v| < s / |u| := by
              rw [lt_div_iff₀ hu_pos]
              by_contra hge
              push Not at hge
              have h1 : s ^ 2 ≤ (|v| * |u|) ^ 2 := pow_le_pow_left₀ hs_pos.le hge 2
              rw [mul_pow, sq_abs, sq_abs, hs_sq, mul_comm (v ^ 2)] at h1
              linarith
            exact abs_lt.mp habs_lt
          · intro hv
            have hv_abs : |v| < s / |u| := abs_lt.mpr hv
            refine ⟨hv_abs.trans hsu_lt_r, ?_⟩
            have hprod : |u| * |v| < s := by
              have h1 := (lt_div_iff₀ hu_pos).mp hv_abs
              linarith
            calc u ^ 2 * v ^ 2 = (|u| * |v|) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
              _ < s ^ 2 := pow_lt_pow_left₀ hprod (by positivity) (by norm_num)
              _ = ε := hs_sq
        rw [hset, Real.volume_Ioo]
        congr 1; ring
    · simp only [hu, ↓reduceIte]
      have hset : Prod.mk u ⁻¹' E = ∅ := by
        ext v; simp [E, hu]
      simp [hset]
  have hprod_eq : (volume.prod volume) E =
      ENNReal.ofReal (4 * s * (1 + 2 * Real.log r + (1 / 2) * (-Real.log ε))) := by
    rw [Measure.prod_apply hE_meas]
    simp_rw [hslice]
    let g : ℝ → ℝ := fun u ↦ if |u| ≤ s / r then 2 * r else 2 * (s / |u|)
    have hrewrite : (∫⁻ u : ℝ,
        if |u| < r then
          if |u| ≤ s / r then ENNReal.ofReal (2 * r) else ENNReal.ofReal (2 * (s / |u|))
        else 0) = ∫⁻ u in Ioo (-r) r, ENNReal.ofReal (g u) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      congr with u
      by_cases hu : |u| < r
      · have hmem : u ∈ Ioo (-r) r := abs_lt.mp hu
        simp only [hu, ↓reduceIte, Set.indicator_of_mem hmem, g]
        split_ifs <;> rfl
      · have hnmem : u ∉ Ioo (-r) r := fun h ↦ hu (abs_lt.mpr h)
        simp only [hu, ↓reduceIte, Set.indicator_of_notMem hnmem]
    rw [hrewrite]
    have hg_cont : ContinuousOn g (Icc (-r) r) := by
      intro u _
      by_cases h1 : |u| < s / r
      · have heq : g =ᶠ[𝓝 u] fun _ ↦ 2 * r := by
          filter_upwards [(continuous_abs.continuousAt).eventually (Iio_mem_nhds h1)] with t ht
          simp only [g, ht.le, ↓reduceIte]
        exact (continuousAt_const.congr heq.symm).continuousWithinAt
      · by_cases h2 : s / r < |u|
        · have heq : g =ᶠ[𝓝 u] fun t ↦ 2 * (s / |t|) := by
            filter_upwards [(continuous_abs.continuousAt).eventually (Ioi_mem_nhds h2)] with t ht
            simp only [g, not_le.mpr ht, ↓reduceIte]
          have hc : ContinuousAt (fun t : ℝ ↦ 2 * (s / |t|)) u :=
            continuousAt_const.mul (continuousAt_const.div continuous_abs.continuousAt
              (hsr_pos.trans h2).ne')
          exact (hc.congr heq.symm).continuousWithinAt
        · have heq_sr : |u| = s / r := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
          have hmin : ∀ t : ℝ, t ≠ 0 → g t = min (2 * r) (2 * (s / |t|)) := fun t ht0 ↦ by
            have htp : 0 < |t| := abs_pos.mpr ht0
            dsimp [g]
            split_ifs with hle
            · symm; refine min_eq_left ?_
              rw [mul_le_mul_iff_right₀ two_pos, le_div_iff₀ htp]
              exact (mul_le_mul_of_nonneg_left hle hr.le).trans_eq (mul_div_cancel₀ s hr.ne')
            · push Not at hle
              symm; refine min_eq_right ?_
              rw [mul_le_mul_iff_right₀ two_pos, div_le_iff₀ htp]
              exact (mul_div_cancel₀ s hr.ne').symm.trans_le
                (mul_le_mul_of_nonneg_left hle.le hr.le)
          have hu_ne : u ≠ 0 := abs_pos.mp (heq_sr ▸ hsr_pos)
          have hca : ContinuousAt g u := by
            have hev : g =ᶠ[𝓝 u] fun t ↦ min (2 * r) (2 * (s / |t|)) := by
              filter_upwards [isOpen_ne.mem_nhds hu_ne] with t ht
              exact hmin t ht
            refine ContinuousAt.congr ?_ hev.symm
            exact continuousAt_const.min
              (continuousAt_const.mul (continuousAt_const.div continuous_abs.continuousAt
                (abs_pos.mpr hu_ne).ne'))
          exact hca.continuousWithinAt
    have hg_int : IntegrableOn g (Ioo (-r) r) volume :=
      (hg_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hg_nn : ∀ u : ℝ, 0 ≤ g u := fun u ↦ by dsimp [g]; split_ifs <;> positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)]
    congr 1
    rw [(MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume) (f := g)).symm,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hgi : ∀ a b : ℝ, a ∈ Icc (-r) r → b ∈ Icc (-r) r → IntervalIntegrable g volume a b :=
      fun a b ha hb ↦ (hg_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    have hsplit0 := (intervalIntegral.integral_add_adjacent_intervals
      (hgi (-r) 0 ⟨le_rfl, by linarith⟩ ⟨by linarith, hr.le⟩)
      (hgi 0 r ⟨by linarith, hr.le⟩ ⟨by linarith, le_rfl⟩)).symm
    have heven : ∫ u in (-r)..(0 : ℝ), g u = ∫ u in (0 : ℝ)..r, g u := by
      have hneg := intervalIntegral.integral_comp_neg (f := g) (a := -r) (b := 0)
      simp only [g, abs_neg, neg_neg, neg_zero] at hneg
      exact hneg
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hgi 0 (s / r) ⟨by linarith, hr.le⟩ ⟨by linarith, hsr_lt_r.le⟩)
      (hgi (s / r) r ⟨by linarith, hsr_lt_r.le⟩ ⟨by linarith, le_rfl⟩)).symm
    have hint1 : ∫ u in (0 : ℝ)..(s / r), g u = 2 * s := by
      have hcongr : ∫ u in (0 : ℝ)..(s / r), g u = ∫ _ in (0 : ℝ)..(s / r), 2 * r := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hsr_pos.le] at hu
        simp only [g, abs_of_nonneg hu.1, hu.2, ↓reduceIte]
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [hr.ne']
    have hint2 : ∫ u in (s / r)..r, g u = 2 * s * (Real.log r - Real.log (s / r)) := by
      have hcongr : ∫ u in (s / r)..r, g u = ∫ u in (s / r)..r, (2 * s) * u⁻¹ := by
        refine intervalIntegral.integral_congr_ae ?_
        refine Eventually.of_forall fun u hu ↦ ?_
        rw [Set.uIoc_of_le hsr_lt_r.le] at hu
        have hu_pos : 0 < u := hsr_pos.trans hu.1
        simp only [g, abs_of_pos hu_pos, not_le.mpr hu.1, ↓reduceIte]
        ring
      have hinv : ∫ u in (s / r)..r, u⁻¹ = Real.log (r / (s / r)) :=
        integral_inv_of_pos hsr_pos hr
      rw [hcongr, intervalIntegral.integral_const_mul, hinv, Real.log_div hr.ne' hsr_pos.ne']
    have hlog_sr : Real.log r - Real.log (s / r) = 2 * Real.log r + (1 / 2) * (-Real.log ε) := by
      rw [Real.log_div hs_pos.ne' hr.ne', Real.log_sqrt hε0.le]
      ring
    rw [hsplit0, heven, hsplit1, hint1, hint2, hlog_sr]
    ring
  rw [hvol_E, hprod_eq]
  have habs_logr : -|2 * Real.log r| ≤ 2 * Real.log r ∧ 2 * Real.log r ≤ |2 * Real.log r| :=
    abs_le.mp le_rfl
  simp only [← hs_eq_rpow]
  have h2sub : (2 : ℕ) - 1 = 1 := rfl
  rw [h2sub, pow_one]
  constructor
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 / 4 : ℝ) * (-Real.log ε) ≤ 1 + 2 * Real.log r + (1 / 2) * (-Real.log ε) := by
      linarith [habs_logr.1]
    nlinarith [hs_pos]
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 + 2 * Real.log r + (1 / 2) * (-Real.log ε) ≤ -Real.log ε := by
      linarith [habs_logr.2]
    nlinarith [hs_pos]

end Monomials

end PaperLib.ProbabilityTheory
