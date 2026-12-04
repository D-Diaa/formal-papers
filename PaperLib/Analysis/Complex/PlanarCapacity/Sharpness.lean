module

public import PaperLib.Analysis.Complex.PlanarCapacity.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Analysis.Complex.PlanarCapacity.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Exponent Sharpness for Planar Sobolev $q$-Capacity

Vanishing of planar Sobolev $q$-capacity on every planar ball for all exponents outside `[1, 2)`,
i.e., `q ∈ (0, 1) ∪ [2, ∞)`. For `0 < q < 1`, thin-annulus radial disk cutoffs of width `δ → 0⁺`
yield `O(δ ^ (1 - q))` energy; for `q = 2`, logarithmic cutoffs supported up to dyadic radius
`2 ^ K` yield `O(1 / K)` energy; for `q > 2`, dilation scaling already forces ball capacity to
vanish (`PaperLib.Complex.eQCapacity_ball_eq_zero_of_two_lt`).

## Main declarations

* `PaperLib.Complex.eQCapacity_ball_eq_zero_of_lt_one`: vanishing of extended ball $q$-capacity
  for `0 < q < 1`.
* `PaperLib.Complex.eQCapacity_ball_eq_zero_of_eq_two`: vanishing of extended ball $2$-capacity.
* `PaperLib.Complex.eQCapacity_ball_eq_zero_of_not_mem_Ico`,
  `PaperLib.Complex.qCapacity_ball_eq_zero_of_not_mem_Ico`: vanishing of extended and real ball
  $q$-capacity for every `q ∈ (0, 1) ∪ [2, ∞)`.
* `PaperLib.Complex.qCapacity_ball_two_eq_zero`: concrete negative/boundary witness for `q = 2`
  on the unit disk.

## References

* D. R. Adams and L. I. Hedberg, *Function Spaces and Potential Theory*, Grundlehren der
  mathematischen Wissenschaften 314, Springer, 1996, `doi:10.1007/978-3-662-03282-4`.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, CRC Press, 2015, `doi:10.1201/b18333`.
* L. I. Hedberg, *Non-linear potentials and approximation in the mean by analytic functions*,
  Mathematische Zeitschrift 129 (1972), no. 4, 299–319, `doi:10.1007/bf01181619`.
* V. Maz'ya, *Sobolev Spaces*, Springer, 2011, `doi:10.1007/978-3-642-15564-2`.
* V. G. Maz'ya and V. P. Khavin, *Non-linear Potential Theory*, Russian Mathematical Surveys 27
  (1972), 71–148, `doi:10.1070/rm1972v027n06abeh001393`.
* N. G. Meyers, *A Theory of Capacities for Potentials of Functions in Lebesgue Classes*,
  Mathematica Scandinavica (1970), `doi:10.7146/math.scand.a-10981`.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Complex

private lemma integrable_norm_fderiv_rpow_sharp {q : ℝ} (hq : 0 < q) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 1 u) (hus : HasCompactSupport u) :
    Integrable (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ q) volume :=
  ((hu.continuous_fderiv one_ne_zero).norm.rpow_const fun _ ↦
    Or.inr hq.le).integrable_of_hasCompactSupport
    ((hus.fderiv ℝ).norm.comp_left (g := (· ^ q)) (Real.zero_rpow hq.ne'))

private lemma volume_closedBall_sdiff_ball_sharp (a : ℂ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    volume (closedBall a R \ ball a r) = ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2)) := by
  have hsub : ball a r ⊆ closedBall a R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hrR)
  rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Complex.volume_closedBall, Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_pow (hr.trans hrR) 2,
    ← ENNReal.ofReal_pow hr 2, ← ENNReal.ofReal_mul (sq_nonneg R),
    ← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg r)
      Real.pi_pos.le)]
  ring_nf

/-- For `0 < q < 1`, every planar ball has extended $q$-capacity `0`. -/
theorem eQCapacity_ball_eq_zero_of_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a : ℂ) (r : ℝ) :
    eQCapacity q (ball a r) = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.mpr hr, eQCapacity_empty hq0]
  · have hunit : eQCapacity q (ball (0 : ℂ) 1) = 0 := by
      have hfin : eQCapacity q (ball (0 : ℂ) 1) < ⊤ := eQCapacity_ball_lt_top hq0 0 1
      have hdelta : ∀ δ ∈ Ioo (0 : ℝ) 1, qCapacity q (ball (0 : ℂ) 1) ≤
          3 * Real.pi * (2 * smoothTransitionDerivBound) ^ q * δ ^ (1 - q) := by
        rintro δ ⟨hδ0, hδ1⟩
        let R : ℝ := 1 + δ
        have hR : 1 < R := by linarith
        let u : ℂ → ℝ := radialDiskCutoff 0 1 R
        have hu_adm : IsQCapacityAdmissible (ball (0 : ℂ) 1) u :=
          (isQCapacityAdmissible_iff _ u).mpr
            ⟨contDiff_radialDiskCutoff 0 1 R, hasCompactSupport_radialDiskCutoff zero_le_one hR,
              fun _ hz ↦ radialDiskCutoff_eq_one_of_mem_closedBall zero_le_one hR
                (ball_subset_closedBall hz)⟩
        let s : Set ℂ := closedBall 0 R \ ball 0 1
        let K : ℝ := 2 * smoothTransitionDerivBound * R / (R ^ 2 - 1 ^ 2)
        have hs_meas : MeasurableSet s :=
          isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
        have hden : 0 < R ^ 2 - 1 ^ 2 := by dsimp [R]; nlinarith
        have hs_vol : volume s = ENNReal.ofReal (Real.pi * (R ^ 2 - 1 ^ 2)) :=
          volume_closedBall_sdiff_ball_sharp 0 zero_le_one hR.le
        have hK_nn : 0 ≤ K := div_nonneg (mul_nonneg (mul_nonneg zero_le_two
          smoothTransitionDerivBound_pos.le) (by linarith)) hden.le
        have hpt : ∀ z : ℂ, ‖fderiv ℝ u z‖ ^ q ≤ s.indicator (fun _ ↦ K ^ q) z := fun z ↦ by
          have hn := norm_fderiv_radialDiskCutoff_le 0 zero_le_one hR z
          by_cases hzs : z ∈ s
          · rw [Set.indicator_of_mem hzs] at hn ⊢
            exact Real.rpow_le_rpow (norm_nonneg _) hn hq0.le
          · rw [Set.indicator_of_notMem hzs] at hn ⊢
            rw [le_antisymm hn (norm_nonneg _), Real.zero_rpow hq0.ne']
        have hint_lhs : Integrable (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ q) volume :=
          integrable_norm_fderiv_rpow_sharp hq0 ((contDiff_radialDiskCutoff 0 1 R).of_le (by simp))
            (hasCompactSupport_radialDiskCutoff zero_le_one hR)
        have hint_rhs : Integrable (s.indicator fun _ ↦ K ^ q) volume := by
          rw [integrable_indicator_iff hs_meas]
          exact integrableOn_const (hs := by rw [hs_vol]; exact ENNReal.ofReal_lt_top.ne)
        have hint_le : ∫ z : ℂ, ‖fderiv ℝ u z‖ ^ q ∂volume ≤
            Real.pi * (R ^ 2 - 1 ^ 2) * K ^ q := by
          refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
          rw [integral_indicator hs_meas, setIntegral_const, smul_eq_mul, Measure.real_def, hs_vol,
            ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le hden.le)]
        have hvol_le : R ^ 2 - 1 ^ 2 ≤ 3 * δ := by dsimp [R]; nlinarith
        have hK_le : K ≤ 2 * smoothTransitionDerivBound / δ := by
          dsimp [K, R]
          have hfac : (1 + δ) ^ 2 - 1 ^ 2 = δ * (2 + δ) := by ring
          rw [hfac, div_le_div_iff₀ (by positivity) hδ0]
          nlinarith [smoothTransitionDerivBound_pos]
        have hKq_le : K ^ q ≤ (2 * smoothTransitionDerivBound / δ) ^ q :=
          Real.rpow_le_rpow hK_nn hK_le hq0.le
        have hmul_eq : 3 * δ * (2 * smoothTransitionDerivBound / δ) ^ q =
            3 * (2 * smoothTransitionDerivBound) ^ q * δ ^ (1 - q) := by
          rw [div_eq_mul_inv,
            Real.mul_rpow (mul_nonneg zero_le_two smoothTransitionDerivBound_pos.le)
              (inv_pos.mpr hδ0).le,
            Real.inv_rpow hδ0.le, ← Real.rpow_neg hδ0.le]
          calc 3 * δ * ((2 * smoothTransitionDerivBound) ^ q * δ ^ (-q))
              = 3 * (2 * smoothTransitionDerivBound) ^ q * (δ ^ (1 : ℝ) * δ ^ (-q)) := by
                rw [Real.rpow_one]; ring
            _ = 3 * (2 * smoothTransitionDerivBound) ^ q * δ ^ (1 - q) := by
                rw [← Real.rpow_add hδ0, sub_eq_add_neg]
        calc qCapacity q (ball (0 : ℂ) 1)
            ≤ ∫ z : ℂ, ‖fderiv ℝ u z‖ ^ q ∂volume :=
              qCapacity_le_integral_fderiv_rpow hq0 hu_adm
          _ ≤ Real.pi * (R ^ 2 - 1 ^ 2) * K ^ q := hint_le
          _ ≤ Real.pi * (3 * δ) * (2 * smoothTransitionDerivBound / δ) ^ q :=
              mul_le_mul (mul_le_mul_of_nonneg_left hvol_le Real.pi_pos.le) hKq_le
                (Real.rpow_nonneg hK_nn q) (by positivity)
          _ = 3 * Real.pi * (2 * smoothTransitionDerivBound) ^ q * δ ^ (1 - q) := by
              rw [mul_assoc Real.pi (3 * δ), hmul_eq]; ring
      have hlim : Tendsto (fun δ : ℝ ↦
          3 * Real.pi * (2 * smoothTransitionDerivBound) ^ q * δ ^ (1 - q))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hden : 0 < 1 - q := sub_pos.mpr hq1
        have h0 : Tendsto (fun δ : ℝ ↦ δ ^ (1 - q)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (1 - q))) :=
          (Real.continuousAt_rpow_const 0 (1 - q) (Or.inr hden.le)).tendsto.mono_left
            nhdsWithin_le_nhds
        rw [Real.zero_rpow hden.ne'] at h0
        simpa only [mul_zero] using h0.const_mul _
      have hle0 : qCapacity q (ball (0 : ℂ) 1) ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hlim
          (eventually_of_mem (Ioo_mem_nhdsGT one_pos) hdelta)
      have heq0 : qCapacity q (ball (0 : ℂ) 1) = 0 :=
        le_antisymm hle0 (qCapacity_nonneg q (ball (0 : ℂ) 1))
      rw [qCapacity_def, ENNReal.toReal_eq_zero_iff] at heq0
      exact heq0.resolve_right hfin.ne
    rw [eQCapacity_ball hq0 a hr, hunit, mul_zero]

private lemma mem_closedBall_two_pow_sdiff_ball {K : ℕ} (hK : 1 ≤ K) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) ((2 : ℝ) ^ K) \ ball (0 : ℂ) 1) :
    ∃ k < K, z ∈ closedBall (0 : ℂ) ((2 : ℝ) ^ (k + 1)) \ ball (0 : ℂ) ((2 : ℝ) ^ k) := by
  induction K, hK using Nat.le_induction with
  | base =>
      refine ⟨0, Nat.zero_lt_one, ?_⟩
      simpa [pow_zero, pow_one] using hz
  | succ K _ ih =>
      rcases le_or_gt ‖z‖ ((2 : ℝ) ^ K) with hle | hgt
      · obtain ⟨k, hkK, hk_mem⟩ := ih ⟨by simpa [mem_closedBall, dist_eq_norm] using hle, hz.2⟩
        exact ⟨k, hkK.trans (Nat.lt_succ_self K), hk_mem⟩
      · exact ⟨K, Nat.lt_succ_self K, hz.1, by simpa [mem_ball, dist_eq_norm] using hgt.le⟩

/-- For `q = 2`, every planar ball has extended `2`-capacity `0`. -/
theorem eQCapacity_ball_eq_zero_of_eq_two (a : ℂ) (r : ℝ) : eQCapacity 2 (ball a r) = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.mpr hr, eQCapacity_empty two_pos]
  · have hunit : eQCapacity 2 (ball (0 : ℂ) 1) = 0 := by
      have hfin : eQCapacity 2 (ball (0 : ℂ) 1) < ⊤ := eQCapacity_ball_lt_top two_pos 0 1
      let C : ℝ := 12 * Real.pi * smoothTransitionDerivBound ^ 2 / Real.log 2 ^ 2
      have hK_bound : ∀ K : ℕ, 1 ≤ K → qCapacity 2 (ball (0 : ℂ) 1) ≤ C / (K : ℝ) := by
        intro K hK
        let R : ℝ := (2 : ℝ) ^ K
        have hR_pos : 0 < R := pow_pos two_pos K
        let L : ℝ := Real.log (R ^ 2) - Real.log 2
        have hL_eq : L = ((2 * K - 1 : ℕ) : ℝ) * Real.log 2 := by
          dsimp [L, R]
          rw [← Real.log_div (pow_pos hR_pos 2).ne' two_ne_zero, ← pow_mul, mul_comm K 2]
          have hdiv : (2 : ℝ) ^ (2 * K) / 2 = (2 : ℝ) ^ (2 * K - 1) := by
            have h2k : 2 * K = (2 * K - 1) + 1 := by omega
            conv_lhs => rw [h2k, pow_succ, mul_div_cancel_right₀ _ two_ne_zero]
          rw [hdiv, Real.log_pow]
        have hKL : (K : ℝ) * Real.log 2 ≤ L := by
          rw [hL_eq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K ≤ 2 * K - 1))
            (Real.log_pos one_lt_two).le
        have hK_pos : (0 : ℝ) < K := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK
        have hL_pos : 0 < L := lt_of_lt_of_le (mul_pos hK_pos (Real.log_pos one_lt_two)) hKL
        let φ : ℂ → ℝ := fun z ↦ (Real.log (R ^ 2) - Real.log (1 + normSq z)) / L
        let v : ℂ → ℝ := fun z ↦ Real.smoothTransition (φ z)
        have h1_pos : ∀ z : ℂ, 0 < 1 + normSq z := fun z ↦ by linarith [normSq_nonneg z]
        have hv_cd : ContDiff ℝ ∞ v := by
          have hns : ContDiff ℝ ∞ normSq := by
            have hfun : normSq = fun w : ℂ ↦ ‖w‖ ^ 2 := funext normSq_eq_norm_sq
            rw [hfun]; exact contDiff_norm_sq ℝ
          exact Real.smoothTransition.contDiff.comp
            ((contDiff_const.sub ((contDiff_const.add hns).log fun z ↦ (h1_pos z).ne')).div_const L)
        have hv_one : ∀ z ∈ ball (0 : ℂ) 1, v z = 1 := fun z hz ↦ by
          have hz1 : normSq z < 1 := by
            rw [normSq_eq_norm_sq]
            have hlt : ‖z‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
            nlinarith [norm_nonneg z]
          have hlog : Real.log (1 + normSq z) < Real.log 2 :=
            Real.log_lt_log (h1_pos z) (by linarith)
          exact Real.smoothTransition.one_of_one_le
            ((one_le_div hL_pos).mpr (by dsimp [L]; linarith))
        have hv_zero : ∀ z, z ∉ ball (0 : ℂ) R → v z = 0 := fun z hz ↦ by
          have hR_ge : R ^ 2 ≤ normSq z := by
            rw [mem_ball, dist_eq_norm, sub_zero, not_lt] at hz
            rw [normSq_eq_norm_sq]
            exact sq_le_sq' (by linarith) hz
          have hlog : Real.log (R ^ 2) < Real.log (1 + normSq z) :=
            Real.log_lt_log (pow_pos hR_pos 2) (by linarith)
          exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
            hL_pos.le)
        have hv_supp : HasCompactSupport v :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
            (Function.support_subset_iff'.mpr fun z hz ↦
              hv_zero z fun hb ↦ hz (ball_subset_closedBall hb))
        let s : Set ℂ := closedBall 0 R \ ball 0 1
        let S : ℕ → Set ℂ := fun k ↦ closedBall 0 ((2 : ℝ) ^ (k + 1)) \ ball 0 ((2 : ℝ) ^ k)
        let M2 : ℝ := (2 * smoothTransitionDerivBound / L) ^ 2
        have hv_pt : ∀ z : ℂ, ‖fderiv ℝ v z‖ ^ 2 ≤
            M2 * ∑ k ∈ Finset.range K, (S k).indicator (fun _ ↦ ((2 : ℝ) ^ k)⁻¹ ^ 2) z := by
          intro z
          by_cases hzs : z ∈ s
          · have hz_ge1 : 1 ≤ ‖z‖ := by simpa [s, mem_ball, dist_eq_norm] using hzs.2
            have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz_ge1
            have h1ns : HasFDerivAt (fun w : ℂ ↦ 1 + normSq w) ((2 : ℝ) • innerSL ℝ z) z := by
              have hns_fun : (fun w : ℂ ↦ 1 + normSq w) = fun w : ℂ ↦ 1 + ‖w‖ ^ 2 :=
                funext fun w ↦ by rw [normSq_eq_norm_sq]
              have hsq := ((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq).const_add 1
              rw [ContinuousLinearMap.comp_id, ← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat] at hsq
              exact hns_fun ▸ hsq
            have hφ_has : HasFDerivAt φ
                (L⁻¹ • (-((1 + normSq z)⁻¹ • ((2 : ℝ) • innerSL ℝ z)))) z := by
              have h1 := ((h1ns.log (h1_pos z).ne').const_sub (Real.log (R ^ 2))).const_mul L⁻¹
              exact (show (fun w : ℂ ↦ L⁻¹ * (Real.log (R ^ 2) - Real.log (1 + normSq w))) = φ
                from funext fun w ↦ by simp [φ, div_eq_inv_mul]) ▸ h1
            have hnorm_le : ‖fderiv ℝ v z‖ ≤ (2 * smoothTransitionDerivBound / L) / ‖z‖ := by
              rw [show v = fun w ↦ Real.smoothTransition (φ w) from rfl,
                hφ_has.smoothTransition.fderiv]
              simp only [norm_smul, norm_neg, innerSL_apply_norm, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hL_pos), abs_of_pos (inv_pos.mpr (h1_pos z)),
                abs_of_pos (two_pos : (0 : ℝ) < 2)]
              have hdiv : (1 + normSq z)⁻¹ * (2 * ‖z‖) ≤ 2 / ‖z‖ := by
                rw [normSq_eq_norm_sq, inv_eq_one_div, div_mul_eq_mul_div, one_mul,
                  div_le_div_iff₀ (by positivity) hz_pos]
                nlinarith
              calc ‖deriv Real.smoothTransition (φ z)‖ * (L⁻¹ * ((1 + normSq z)⁻¹ * (2 * ‖z‖)))
                  ≤ smoothTransitionDerivBound * (L⁻¹ * (2 / ‖z‖)) :=
                    mul_le_mul (norm_deriv_smoothTransition_le (φ z))
                      (mul_le_mul_of_nonneg_left hdiv (inv_pos.mpr hL_pos).le)
                      (mul_nonneg (inv_pos.mpr hL_pos).le (mul_nonneg
                        (inv_pos.mpr (h1_pos z)).le (mul_nonneg zero_le_two hz_pos.le)))
                      smoothTransitionDerivBound_pos.le
                _ = (2 * smoothTransitionDerivBound / L) / ‖z‖ := by ring
            have hsq_le : ‖fderiv ℝ v z‖ ^ 2 ≤ M2 * (1 / ‖z‖ ^ 2) := by
              have hp := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
              refine hp.trans_eq ?_
              dsimp [M2]; ring
            obtain ⟨k, hk_lt, hzk⟩ := mem_closedBall_two_pow_sdiff_ball hK hzs
            have h1z : 1 / ‖z‖ ^ 2 ≤ (S k).indicator (fun _ ↦ ((2 : ℝ) ^ k)⁻¹ ^ 2) z := by
              rw [Set.indicator_of_mem hzk, one_div]
              have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
              have hge : (2 : ℝ) ^ k ≤ ‖z‖ := by simpa [S, mem_ball, dist_eq_norm] using hzk.2
              have hinv : ‖z‖⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ h2k_pos hge
              simpa [inv_pow] using pow_le_pow_left₀ (inv_pos.mpr hz_pos).le hinv 2
            have hsum_ge := Finset.single_le_sum (f := fun j ↦ (S j).indicator
              (fun _ ↦ ((2 : ℝ) ^ j)⁻¹ ^ 2) z)
              (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) z)
              (Finset.mem_range.mpr hk_lt)
            exact hsq_le.trans (mul_le_mul_of_nonneg_left (h1z.trans hsum_ge) (sq_nonneg _))
          · have hfd0 : fderiv ℝ v z = 0 := by
              by_cases hball : z ∈ ball (0 : ℂ) 1
              · have hev : v =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) :=
                  Filter.eventually_of_mem (isOpen_ball.mem_nhds hball) hv_one
                rw [hev.fderiv_eq, fderiv_const_apply]
              · have hnotcl : z ∉ closedBall (0 : ℂ) R := fun hcl ↦ hzs ⟨hcl, hball⟩
                have hev : v =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
                  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnotcl] with w hw
                  exact hv_zero w fun hb ↦ hw (ball_subset_closedBall hb)
                rw [hev.fderiv_eq, fderiv_const_apply]
            rw [hfd0, norm_zero, sq, mul_zero]
            exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦
              Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) z)
        have hint_lhs : Integrable (fun z : ℂ ↦ ‖fderiv ℝ v z‖ ^ 2) volume := by
          simpa only [Real.rpow_two] using
            integrable_norm_fderiv_rpow_sharp two_pos (hv_cd.of_le (by simp)) hv_supp
        have hSk_int : ∀ k : ℕ, Integrable ((S k).indicator fun _ ↦ ((2 : ℝ) ^ k)⁻¹ ^ 2) volume :=
          fun k ↦ by
            rw [integrable_indicator_iff
              (isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet)]
            refine integrableOn_const (hs := ?_)
            rw [volume_closedBall_sdiff_ball_sharp 0 (pow_pos (two_pos : (0 : ℝ) < 2) k).le
              (pow_le_pow_right₀ one_le_two (Nat.le_succ k))]
            exact ENNReal.ofReal_lt_top.ne
        have hSk_val : ∀ k : ℕ,
            ∫ z : ℂ, (S k).indicator (fun _ ↦ ((2 : ℝ) ^ k)⁻¹ ^ 2) z ∂volume = 3 * Real.pi :=
          fun k ↦ by
            have hmeas : MeasurableSet (S k) :=
              isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
            have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
            have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
              pow_le_pow_right₀ one_le_two (Nat.le_succ k)
            have hvol : volume (S k) =
                ENNReal.ofReal (Real.pi * (((2 : ℝ) ^ (k + 1)) ^ 2 - ((2 : ℝ) ^ k) ^ 2)) :=
              volume_closedBall_sdiff_ball_sharp 0 h2k_pos.le hle
            rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, Measure.real_def, hvol,
              ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le
                (sub_nonneg.mpr (sq_le_sq' (by linarith) hle)))]
            rw [pow_succ]; field_simp [h2k_pos.ne']; ring
        have hint_rhs : Integrable (fun z : ℂ ↦
            M2 * ∑ k ∈ Finset.range K, (S k).indicator (fun _ ↦ ((2 : ℝ) ^ k)⁻¹ ^ 2) z) volume :=
          (integrable_finsetSum _ fun k _ ↦ hSk_int k).const_mul M2
        have hsum_eq : ∫ z : ℂ, (M2 * ∑ k ∈ Finset.range K,
            (S k).indicator (fun _ ↦ ((2 : ℝ) ^ k)⁻¹ ^ 2) z) ∂volume =
            M2 * (3 * Real.pi * K) := by
          rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hSk_int k]
          simp_rw [hSk_val, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have h2M_nn : 0 ≤ 2 * smoothTransitionDerivBound :=
          mul_nonneg zero_le_two smoothTransitionDerivBound_pos.le
        have hL_sq : (2 * smoothTransitionDerivBound / L) ^ 2 ≤
            (2 * smoothTransitionDerivBound / ((K : ℝ) * Real.log 2)) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg h2M_nn hL_pos.le)
            (div_le_div_of_nonneg_left h2M_nn (mul_pos hK_pos (Real.log_pos one_lt_two)) hKL) 2
        have hv_adm : IsQCapacityAdmissible (ball (0 : ℂ) 1) v :=
          (isQCapacityAdmissible_iff _ v).mpr ⟨hv_cd, hv_supp, hv_one⟩
        calc qCapacity 2 (ball (0 : ℂ) 1)
            ≤ ∫ z : ℂ, ‖fderiv ℝ v z‖ ^ 2 ∂volume := by
              simpa only [Real.rpow_two] using qCapacity_le_integral_fderiv_rpow two_pos hv_adm
          _ ≤ M2 * (3 * Real.pi * K) := (integral_mono hint_lhs hint_rhs hv_pt).trans_eq hsum_eq
          _ ≤ (2 * smoothTransitionDerivBound / ((K : ℝ) * Real.log 2)) ^ 2 * (3 * Real.pi * K) :=
              mul_le_mul_of_nonneg_right hL_sq (by positivity)
          _ = C / (K : ℝ) := by
              dsimp [C]
              have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
              field_simp [hK_pos.ne', hl2]; ring
      have hlim : Tendsto (fun K : ℕ ↦ C / (K : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hle0 : qCapacity 2 (ball (0 : ℂ) 1) ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_atTop.mpr ⟨1, hK_bound⟩)
      have heq0 : qCapacity 2 (ball (0 : ℂ) 1) = 0 :=
        le_antisymm hle0 (qCapacity_nonneg 2 (ball (0 : ℂ) 1))
      rw [qCapacity_def, ENNReal.toReal_eq_zero_iff] at heq0
      exact heq0.resolve_right hfin.ne
    rw [eQCapacity_ball two_pos a hr, hunit, mul_zero]

/-- For every `q ∈ (0, 1) ∪ [2, ∞)`, every planar ball has extended $q$-capacity `0`. -/
theorem eQCapacity_ball_eq_zero_of_not_mem_Ico {q : ℝ} (hq : 0 < q) (hq_not : ¬(1 ≤ q ∧ q < 2))
    (a : ℂ) (r : ℝ) : eQCapacity q (ball a r) = 0 := by
  rcases lt_or_ge q 1 with hlt1 | hge1
  · exact eQCapacity_ball_eq_zero_of_lt_one hq hlt1 a r
  · have hge2 : 2 ≤ q := by
      by_contra! hlt2
      exact hq_not ⟨hge1, hlt2⟩
    rcases eq_or_lt_of_le hge2 with rfl | hgt2
    · exact eQCapacity_ball_eq_zero_of_eq_two a r
    · exact eQCapacity_ball_eq_zero_of_two_lt hgt2 a r

/-- For every `q ∈ (0, 1) ∪ [2, ∞)`, every planar ball has real $q$-capacity `0`. -/
theorem qCapacity_ball_eq_zero_of_not_mem_Ico {q : ℝ} (hq : 0 < q) (hq_not : ¬(1 ≤ q ∧ q < 2))
    (a : ℂ) (r : ℝ) : qCapacity q (ball a r) = 0 := by
  rw [qCapacity_def, eQCapacity_ball_eq_zero_of_not_mem_Ico hq hq_not a r, ENNReal.toReal_zero]

/-- Concrete witness: the unit disk has zero planar `2`-capacity. -/
theorem qCapacity_ball_two_eq_zero : qCapacity 2 (ball (0 : ℂ) 1) = 0 :=
  qCapacity_ball_eq_zero_of_not_mem_Ico two_pos (by norm_num) 0 1

end PaperLib.Complex
