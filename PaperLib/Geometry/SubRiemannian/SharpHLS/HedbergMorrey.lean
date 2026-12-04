module

public import PaperLib.Geometry.SubRiemannian.SharpHLS.SphericalRieszPairing

import PaperLib.Analysis.MetricMeasure.RieszPotential
import PaperLib.Geometry.SubRiemannian.SharpHLS.Defs

/-!
# Hedberg–Morrey Refined HLS Inequality and Non-Vanishing on the Heisenberg Group

This module establishes the refined Hedberg–Morrey Hardy–Littlewood–Sobolev (HLS) inequality on
the CR Heisenberg group `CRHeisenberg n` and its conformal non-vanishing rescaling consequence on
the unit CR sphere $S^{2n + 1} \subset \mathbb{C}^{n + 1}$, forming the concentration-compactness
input to the existence of sharp spherical Riesz maximizers (Frank–Lieb 2012, Proposition 3.1).

We define the scale-invariant Korányi Morrey seminorm
$$
  \|f\|_{M, d}
  = \sup_{a \in \mathbb{H}^n,\, r > 0}
    r^{-d / 2} \int_{B_K(a, r)} |f(\xi)| \, d\mu(\xi),
$$
bound the exterior Riesz potential on $B_K(\eta, R)^c$ by dyadic annuli in terms of
$\|f\|_{M, d}$, combine this with Hedberg's inner maximal-function estimate on $B_K(\eta, R)$
(`PaperLib.Analysis.MetricMeasure.RieszPotential`), optimize $R$, and pair in $L^{p_{n, d}}$
to obtain
$$
  \left|\int_{\mathbb{H}^n} \int_{\mathbb{H}^n}
    \frac{f(\eta)\,f(\xi)}{\|\eta^{-1}\xi\|_K^d}\,d\mu(\xi)\,d\mu(\eta)\right|
  \le C\,\|f\|_{M, d}^{\theta}\,\|f\|_{L^{p_{n, d}}}^{2 - \theta},
  \qquad \theta = \frac{(Q_n - d)\,p_{n, d}}{Q_n} \in (0, 1).
$$
Translating and dilating a near-attaining Korányi ball to $B_K(1, 1)$ and transferring back to
$S^{2n + 1}$ via the CR Cayley transform produces a unit-norm conformal rescale $\tilde{F}$ with
identical spherical Riesz pairing and a uniform positive lower bound on
$\int_{S^{2n + 1}} \tilde{F} \, d\sigma$.

All results are proved solely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.SharpHLS.heisenbergMorreyNorm`: scale-invariant Korányi Morrey seminorm on
  `CRHeisenberg n`.

## Main results

* `PaperLib.SharpHLS.heisenbergMorreyNorm_le_eLpNorm`: comparison between the Korányi Morrey
  seminorm and the critical $L^{p_{n, d}}$ norm.
* `PaperLib.SharpHLS.exists_hedbergMorrey_hls`: refined Hedberg–Morrey bilinear HLS inequality on
  `CRHeisenberg n`.
* `PaperLib.SharpHLS.exists_nonvanishing_rescale_sphere`: conformal non-vanishing rescaling on
  $S^{2n + 1}$ preserving the $L^{p_{n, d}}$ norm and spherical Riesz pairing.

## References

* R. L. Frank and E. H. Lieb, *Sharp constants in several inequalities on the Heisenberg group*,
  Ann. of Math. (2) **176** (2012), no. 1, 349–381.
* L. I. Hedberg, *On certain convolution inequalities*, Proc. Amer. Math. Soc. **36** (1972),
  505–510.
* E. H. Lieb, *Sharp constants in the Hardy–Littlewood–Sobolev and related inequalities*,
  Ann. of Math. (2) **118** (1983), no. 2, 349–374.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.SharpHLS

private lemma homogDim_cast_hm (n : ℕ) : (CRHeisenberg.homogDim n : ℝ) = 2 * ((n : ℝ) + 1) := by
  rw [CRHeisenberg.homogDim_def]; push_cast; ring

private lemma hlsExp_params_hm {n : ℕ} {d : ℝ} (hd0 : 0 < d)
    (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) :
    let Q : ℝ := (CRHeisenberg.homogDim n : ℝ)
    let p : ℝ := CRHeisenberg.hlsExp n d
    let q : ℝ := 2 * Q / d
    0 < Q ∧ 0 < Q - d ∧ 1 < p ∧ p < 2 ∧ 2 < q ∧
    p.HolderConjugate q ∧ (Q - d) * p < Q ∧ 1 / q = 1 / p - (Q - d) / Q := by
  intro Q p q
  have hQ : 0 < Q := by dsimp [Q]; rw [homogDim_cast_hm]; positivity
  have hα : 0 < Q - d := sub_pos.mpr hdQ
  have h2Qd : 0 < 2 * Q - d := by linarith
  have hp_eq : p = 2 * Q / (2 * Q - d) := CRHeisenberg.hlsExp_def n d
  have hp1 : 1 < p := CRHeisenberg.one_lt_hlsExp hd0 hdQ
  have hp2 : p < 2 := by rw [hp_eq, div_lt_iff₀ h2Qd]; linarith
  have hq2 : 2 < q := by dsimp [q]; rw [lt_div_iff₀ hd0]; linarith
  have hconj : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by
    rw [hp_eq]; dsimp [q]; field_simp [hQ.ne', hd0.ne', h2Qd.ne']; ring⟩
  have hαp : (Q - d) * p < Q := by rw [hp_eq, mul_div_assoc', div_lt_iff₀ h2Qd]; nlinarith
  have hpq : 1 / q = 1 / p - (Q - d) / Q := by
    rw [hp_eq]; dsimp [q]; field_simp [hQ.ne', hd0.ne', h2Qd.ne']; ring
  exact ⟨hQ, hα, hp1, hp2, hq2, hconj, hαp, hpq⟩

/-- Scale-invariant Korányi Morrey seminorm on `CRHeisenberg n`:
`‖f‖_{M, d} = sup_{a, r > 0} r ^ (-d / 2) * ∫⁻ ξ in ball a r, ‖f ξ‖ₑ ∂μ`. -/
noncomputable def heisenbergMorreyNorm (n : ℕ) (d : ℝ) (f : CRHeisenberg n → ℝ) : ℝ≥0∞ :=
  ⨆ (a : CRHeisenberg n) (r : ℝ) (_ : 0 < r),
    ENNReal.ofReal r ^ (-(d / 2)) *
      ∫⁻ ξ in Metric.ball a r, ‖f ξ‖ₑ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)

/-- Definitional unfolding of `heisenbergMorreyNorm`. -/
theorem heisenbergMorreyNorm_def (n : ℕ) (d : ℝ) (f : CRHeisenberg n → ℝ) :
    heisenbergMorreyNorm n d f =
      ⨆ (a : CRHeisenberg n) (r : ℝ) (_ : 0 < r),
        ENNReal.ofReal r ^ (-(d / 2)) *
          ∫⁻ ξ in Metric.ball a r, ‖f ξ‖ₑ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  unfold heisenbergMorreyNorm; rfl

/-- The Korányi Morrey seminorm is controlled by the critical $L^{p_{n, d}}$ norm ($0 < d < Q_n$).
-/
theorem heisenbergMorreyNorm_le_eLpNorm {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) (f : CRHeisenberg n → ℝ) :
    heisenbergMorreyNorm n d f ≤
      (HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball (1 : CRHeisenberg n) 1)) ^
          (d / (2 * (CRHeisenberg.homogDim n : ℝ))) *
        eLpNorm f (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
          (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  obtain ⟨hQ, _, hp1, _, _, hconj, _, _⟩ := hlsExp_params_hm hd0 hdQ
  let Q : ℝ := (CRHeisenberg.homogDim n : ℝ)
  let p : ℝ := CRHeisenberg.hlsExp n d
  let q : ℝ := 2 * Q / d
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := hconj.symm.pos
  have hinvq : 1 / q = d / (2 * Q) := by dsimp [q]; rw [one_div_div]
  rw [heisenbergMorreyNorm_def]
  refine iSup_le fun a ↦ iSup_le fun r ↦ iSup_le fun hr ↦ ?_
  by_cases hfm : AEStronglyMeasurable f μ
  · have hholder : ∫⁻ ξ in Metric.ball a r, ‖f ξ‖ₑ ∂μ ≤
        (μ (Metric.ball a r)) ^ (1 / q) * eLpNorm f (ENNReal.ofReal p) μ := by
      have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (Metric.ball a r)) hconj.symm
        (aemeasurable_const (b := (1 : ℝ≥0∞))) hfm.eNorm.restrict
      simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
        Measure.restrict_apply_univ] at hmul
      refine hmul.trans (mul_le_mul_right ?_ _)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hfm, ENNReal.toReal_ofReal hp0.le]
      exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
    have hball : (μ (Metric.ball a r)) ^ (1 / q) =
        ENNReal.ofReal r ^ (d / 2) * (μ (Metric.ball (1 : CRHeisenberg n) 1)) ^ (1 / q) := by
      rw [CRHeisenberg.haarMeasure_ball a hr, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_pow hr.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 2; rw [hinvq]; dsimp [Q]; field_simp [hQ.ne']
    have hcancel : ENNReal.ofReal r ^ (-(d / 2)) * ENNReal.ofReal r ^ (d / 2) = 1 := by
      rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
        neg_add_cancel, ENNReal.rpow_zero]
    calc ENNReal.ofReal r ^ (-(d / 2)) * ∫⁻ ξ in Metric.ball a r, ‖f ξ‖ₑ ∂μ
        ≤ ENNReal.ofReal r ^ (-(d / 2)) *
            ((μ (Metric.ball a r)) ^ (1 / q) * eLpNorm f (ENNReal.ofReal p) μ) := by gcongr
      _ = (ENNReal.ofReal r ^ (-(d / 2)) * ENNReal.ofReal r ^ (d / 2)) *
            ((μ (Metric.ball (1 : CRHeisenberg n) 1)) ^ (1 / q) *
              eLpNorm f (ENNReal.ofReal p) μ) := by rw [hball]; ring
      _ = _ := by rw [hcancel, one_mul, hinvq]
  · have hball_pos : 0 < μ (Metric.ball (1 : CRHeisenberg n) 1) :=
      Metric.isOpen_ball.measure_pos μ ⟨1, Metric.mem_ball_self zero_lt_one⟩
    have hball_ne_top : μ (Metric.ball (1 : CRHeisenberg n) 1) ≠ ⊤ :=
      ((measure_mono Metric.ball_subset_closedBall).trans_lt
        (CRHeisenberg.haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top).ne
    have hpow_ne0 : (μ (Metric.ball (1 : CRHeisenberg n) 1)) ^ (d / (2 * Q)) ≠ 0 :=
      (ENNReal.rpow_pos hball_pos hball_ne_top).ne'
    rw [eLpNorm_of_not_aestronglyMeasurable hfm, ENNReal.mul_top hpow_ne0]
    exact le_top

private lemma compl_ball_eq_iUnion_heisenberg {n : ℕ} (x : CRHeisenberg n) {R : ℝ} (hR : 0 < R) :
    (Metric.ball x R)ᶜ =
      ⋃ k : ℕ, Metric.ball x ((2 : ℝ) ^ (k + 1) * R) \ Metric.ball x ((2 : ℝ) ^ k * R) := by
  ext y; simp only [mem_compl_iff, mem_ball, not_lt, mem_iUnion, Set.mem_sdiff]
  constructor
  · intro hyR
    have hge1 : 1 ≤ dist y x / R := (one_le_div hR).mpr hyR
    have hex : ∃ m : ℕ, dist y x / R < (2 : ℝ) ^ m := pow_unbounded_of_one_lt _ one_lt_two
    let m := Nat.find hex
    have hm_spec : dist y x / R < (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hm_spec; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hmin : (2 : ℝ) ^ k ≤ dist y x / R := not_lt.mp (Nat.find_min hex (by omega : k < m))
    rw [hk] at hm_spec
    exact ⟨k, (div_lt_iff₀ hR).mp hm_spec, (le_div_iff₀ hR).mp hmin⟩
  · rintro ⟨k, -, hge⟩; exact (le_mul_of_one_le_left hR.le (one_le_pow₀ one_le_two)).trans hge

private lemma lintegral_compl_ball_koranyi_le_morrey {n : ℕ} {d R : ℝ} (hd0 : 0 < d) (hR : 0 < R)
    (f : CRHeisenberg n → ℝ) (η : CRHeisenberg n) :
    ∫⁻ ξ in (Metric.ball η R)ᶜ, ENNReal.ofReal (dist η ξ) ^ (-d) * ‖f ξ‖ₑ
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d / 2) / (1 - (2 : ℝ) ^ (-(d / 2)))) *
        ENNReal.ofReal R ^ (-(d / 2)) * heisenbergMorreyNorm n d f := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have h2d_lt1 : (2 : ℝ) ^ (-(d / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hann : ∀ k : ℕ,
      ∫⁻ ξ in Metric.ball η ((2 : ℝ) ^ (k + 1) * R) \ Metric.ball η ((2 : ℝ) ^ k * R),
        ENNReal.ofReal (dist η ξ) ^ (-d) * ‖f ξ‖ₑ ∂μ ≤
        (ENNReal.ofReal ((2 : ℝ) ^ (d / 2)) * ENNReal.ofReal R ^ (-(d / 2)) *
          heisenbergMorreyNorm n d f) * ENNReal.ofReal ((2 : ℝ) ^ (-(d / 2))) ^ k := by
    intro k
    let r : ℝ := (2 : ℝ) ^ k * R
    have hr_pos : 0 < r := mul_pos (by positivity) hR
    have h2r_pos : 0 < 2 * r := mul_pos two_pos hr_pos
    rw [show (2 : ℝ) ^ (k + 1) * R = 2 * r by dsimp only [r]; rw [pow_succ]; ring]
    have hmor : ∫⁻ ξ in Metric.ball η (2 * r), ‖f ξ‖ₑ ∂μ ≤
        ENNReal.ofReal (2 * r) ^ (d / 2) * heisenbergMorreyNorm n d f := by
      have hle : ENNReal.ofReal (2 * r) ^ (-(d / 2)) * ∫⁻ ξ in Metric.ball η (2 * r), ‖f ξ‖ₑ ∂μ ≤
          heisenbergMorreyNorm n d f :=
        le_iSup_of_le η (le_iSup_of_le (2 * r) (le_iSup_of_le h2r_pos le_rfl))
      have hcancel :
          ENNReal.ofReal (2 * r) ^ (d / 2) * ENNReal.ofReal (2 * r) ^ (-(d / 2)) = 1 := by
        rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr h2r_pos).ne' ENNReal.ofReal_ne_top,
          add_neg_cancel, ENNReal.rpow_zero]
      calc ∫⁻ ξ in Metric.ball η (2 * r), ‖f ξ‖ₑ ∂μ
          = (ENNReal.ofReal (2 * r) ^ (d / 2) * ENNReal.ofReal (2 * r) ^ (-(d / 2))) *
              ∫⁻ ξ in Metric.ball η (2 * r), ‖f ξ‖ₑ ∂μ := by rw [hcancel, one_mul]
        _ = ENNReal.ofReal (2 * r) ^ (d / 2) *
              (ENNReal.ofReal (2 * r) ^ (-(d / 2)) *
                ∫⁻ ξ in Metric.ball η (2 * r), ‖f ξ‖ₑ ∂μ) := by ring
        _ ≤ ENNReal.ofReal (2 * r) ^ (d / 2) * heisenbergMorreyNorm n d f := by gcongr
    have hpow_comb : ENNReal.ofReal r ^ (-d) * ENNReal.ofReal (2 * r) ^ (d / 2) =
        ENNReal.ofReal ((2 : ℝ) ^ (d / 2)) * ENNReal.ofReal R ^ (-(d / 2)) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(d / 2))) ^ k := by
      rw [ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_rpow_of_pos h2r_pos,
        ENNReal.ofReal_rpow_of_pos hR, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow zero_le_two hr_pos.le, mul_left_comm, ← Real.rpow_add hr_pos,
        show -d + d / 2 = -(d / 2) by ring]
      dsimp only [r]
      rw [Real.mul_rpow (by positivity) hR.le, ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul_natCast zero_le_two, mul_comm ((k : ℝ))]
      ring
    calc ∫⁻ ξ in Metric.ball η (2 * r) \ Metric.ball η r,
            ENNReal.ofReal (dist η ξ) ^ (-d) * ‖f ξ‖ₑ ∂μ
        ≤ ∫⁻ ξ in Metric.ball η (2 * r) \ Metric.ball η r,
            ENNReal.ofReal r ^ (-d) * ‖f ξ‖ₑ ∂μ := by
          refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun ξ hξ ↦ ?_
          have hdist : r ≤ dist η ξ := by rw [dist_comm]; exact not_lt.mp hξ.2
          refine mul_le_mul_left ?_ _
          rw [ENNReal.ofReal_rpow_of_pos (hr_pos.trans_le hdist), ENNReal.ofReal_rpow_of_pos hr_pos]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hr_pos hdist (by linarith))
      _ = ENNReal.ofReal r ^ (-d) * ∫⁻ ξ in Metric.ball η (2 * r) \ Metric.ball η r, ‖f ξ‖ₑ ∂μ :=
          lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hr_pos).ne'
              ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal r ^ (-d) * ∫⁻ ξ in Metric.ball η (2 * r), ‖f ξ‖ₑ ∂μ :=
          mul_le_mul_right (lintegral_mono_set sdiff_subset) _
      _ ≤ ENNReal.ofReal r ^ (-d) *
            (ENNReal.ofReal (2 * r) ^ (d / 2) * heisenbergMorreyNorm n d f) := by gcongr
      _ = _ := by rw [← mul_assoc, hpow_comb]; ring
  have hgeom : (1 - ENNReal.ofReal ((2 : ℝ) ^ (-(d / 2))))⁻¹ =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(d / 2)))⁻¹) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
      ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr h2d_lt1)]
  have hconst_mul : ENNReal.ofReal ((2 : ℝ) ^ (d / 2)) *
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(d / 2)))⁻¹) =
      ENNReal.ofReal ((2 : ℝ) ^ (d / 2) / (1 - (2 : ℝ) ^ (-(d / 2)))) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv]
  calc ∫⁻ ξ in (Metric.ball η R)ᶜ, ENNReal.ofReal (dist η ξ) ^ (-d) * ‖f ξ‖ₑ ∂μ
      = ∫⁻ ξ in ⋃ k : ℕ, Metric.ball η ((2 : ℝ) ^ (k + 1) * R) \ Metric.ball η ((2 : ℝ) ^ k * R),
          ENNReal.ofReal (dist η ξ) ^ (-d) * ‖f ξ‖ₑ ∂μ := by
        rw [compl_ball_eq_iUnion_heisenberg η hR]
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (d / 2)) * ENNReal.ofReal R ^ (-(d / 2)) *
          heisenbergMorreyNorm n d f) * ENNReal.ofReal ((2 : ℝ) ^ (-(d / 2))) ^ k :=
        (lintegral_iUnion_le _ _).trans (tsum_le_tsum hann)
    _ = (ENNReal.ofReal ((2 : ℝ) ^ (d / 2)) * ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(d / 2)))⁻¹)) *
          ENNReal.ofReal R ^ (-(d / 2)) * heisenbergMorreyNorm n d f := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hgeom]; ring
    _ = _ := by rw [hconst_mul]

private lemma metricRieszPotential_le_hedbergMorrey {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) :
    let Q : ℝ := (CRHeisenberg.homogDim n : ℝ)
    let p : ℝ := CRHeisenberg.hlsExp n d
    let θ : ℝ := (Q - d) * p / Q
    ∃ C > 0, ∀ (f : CRHeisenberg n → ℝ) (η : CRHeisenberg n),
      MeasureTheory.metricRieszPotential (HomogeneousGroup.haarMeasure (CRHeisenberg n))
          Q (Q - d) f η ≤
        ENNReal.ofReal C *
          TauCeti.maximalFunction (HomogeneousGroup.haarMeasure (CRHeisenberg n)) f η ^ (1 - θ) *
          heisenbergMorreyNorm n d f ^ θ := by
  intro Q p θ
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  obtain ⟨hQ, hα, hp1, _, _, _, hαp, _⟩ := hlsExp_params_hm hd0 hdQ
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hθ0 : 0 < θ := div_pos (mul_pos hα hp0) hQ
  have hθ1 : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hQ).mpr hαp)
  have hAhl := MeasureTheory.isAhlforsRegularWith_constants Q μ
  let C_in : ℝ := MeasureTheory.rieszInnerConst
    (MeasureTheory.upperAhlforsRegularConstant Q μ) Q (Q - d)
  let C_ext : ℝ := (2 : ℝ) ^ (d / 2) / (1 - (2 : ℝ) ^ (-(d / 2)))
  have hCin_pos : 0 < C_in := MeasureTheory.rieszInnerConst_pos hAhl.right_pos hα
  have hCext_pos : 0 < C_ext := div_pos (by positivity)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
  refine ⟨C_in + C_ext, add_pos hCin_pos hCext_pos, fun f η ↦ ?_⟩
  let C_hm : ℝ≥0∞ := ENNReal.ofReal (C_in + C_ext)
  have hC0 : C_hm ≠ 0 := (ENNReal.ofReal_pos.mpr (add_pos hCin_pos hCext_pos)).ne'
  set M : ℝ≥0∞ := TauCeti.maximalFunction μ f η
  set L : ℝ≥0∞ := heisenbergMorreyNorm n d f
  rcases eq_or_ne M 0 with hM0 | hM0
  · have huniv : (univ : Set (CRHeisenberg n)) = ⋃ m : ℕ, Metric.ball η ((m : ℝ) + 1) :=
      (iUnion_eq_univ_iff.mpr fun ξ ↦
        let ⟨m, hm⟩ := exists_nat_ge (dist ξ η); ⟨m, mem_ball.mpr (by linarith)⟩).symm
    have hzero : MeasureTheory.metricRieszPotential μ Q (Q - d) f η = 0 := le_antisymm (calc
      MeasureTheory.metricRieszPotential μ Q (Q - d) f η
          = ∫⁻ ξ in ⋃ m : ℕ, Metric.ball η ((m : ℝ) + 1),
              ENNReal.ofReal (dist η ξ) ^ ((Q - d) - Q) * ‖f ξ‖ₑ ∂μ := by
            rw [← huniv, setLIntegral_univ, MeasureTheory.metricRieszPotential_apply]
        _ ≤ ∑' m : ℕ, ENNReal.ofReal C_in * ENNReal.ofReal ((m : ℝ) + 1) ^ (Q - d) * M :=
            (lintegral_iUnion_le _ _).trans <| tsum_le_tsum fun m ↦
              MeasureTheory.lintegral_ball_rieszKernel_mul_le hAhl.isUpperAhlforsRegularWith
                hα (by linarith) (by positivity) f η
        _ = 0 := by simp [hM0]) zero_le
    rw [hzero]; exact zero_le
  have hMθ : M ^ (1 - θ) ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]; rintro (⟨hm, _⟩ | ⟨_, hneg⟩) <;> [exact hM0 hm; linarith]
  rcases eq_or_ne L ⊤ with hLtop | hLtop
  · rw [hLtop, ENNReal.top_rpow_of_pos hθ0, ENNReal.mul_top (mul_ne_zero hC0 hMθ)]; exact le_top
  rcases eq_or_ne L 0 with hL0 | hL0
  · have hnull : μ (Metric.closedBall η 0) = 0 :=
      hAhl.isUpperAhlforsRegularWith.measure_closedBall_zero_eq_zero hQ η
    have hcov : (univ : Set (CRHeisenberg n)) ⊆
        Metric.closedBall η 0 ∪ ⋃ k : ℕ, (Metric.ball η (1 / ((k : ℝ) + 1)))ᶜ := by
      intro ξ _
      by_cases h0 : dist ξ η = 0
      · exact Or.inl (Metric.mem_closedBall.mpr (le_of_eq h0))
      · right
        have hpos : 0 < dist ξ η := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / dist ξ η)
        refine mem_iUnion.mpr ⟨k, ?_⟩
        rw [mem_compl_iff, mem_ball, not_lt]
        have hk' : 1 / dist ξ η < (k : ℝ) + 1 := by linarith
        exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hpos).mp hk'])
    have hzero : MeasureTheory.metricRieszPotential μ Q (Q - d) f η = 0 := le_antisymm (calc
      MeasureTheory.metricRieszPotential μ Q (Q - d) f η
          = ∫⁻ ξ in univ, ENNReal.ofReal (dist η ξ) ^ (-d) * ‖f ξ‖ₑ ∂μ := by
            rw [MeasureTheory.metricRieszPotential_apply, setLIntegral_univ,
              show Q - d - Q = -d by ring]
        _ ≤ (∫⁻ ξ in Metric.closedBall η 0, ENNReal.ofReal (dist η ξ) ^ (-d) * ‖f ξ‖ₑ ∂μ) +
              ∫⁻ ξ in ⋃ k : ℕ, (Metric.ball η (1 / ((k : ℝ) + 1)))ᶜ,
                ENNReal.ofReal (dist η ξ) ^ (-d) * ‖f ξ‖ₑ ∂μ :=
            (lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)
        _ ≤ 0 + ∑' k : ℕ, ENNReal.ofReal C_ext *
              ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ (-(d / 2)) * L := by
            rw [setLIntegral_measure_zero _ _ hnull]
            exact add_le_add le_rfl ((lintegral_iUnion_le _ _).trans (tsum_le_tsum fun k ↦
              lintegral_compl_ball_koranyi_le_morrey hd0 (by positivity) f η))
        _ = 0 := by simp [hL0]) zero_le
    rw [hzero]; exact zero_le
  rcases eq_or_ne M ⊤ with hMtop | hMtop
  · have hLθ : L ^ θ ≠ 0 := by
      rw [Ne, ENNReal.rpow_eq_zero_iff]; rintro (⟨hl, _⟩ | ⟨_, hneg⟩) <;> [exact hL0 hl; linarith]
    rw [hMtop, ENNReal.top_rpow_of_pos hθ1, ENNReal.mul_top hC0, ENNReal.top_mul hLθ]; exact le_top
  have hMr : 0 < M.toReal := ENNReal.toReal_pos hM0 hMtop
  have hLr : 0 < L.toReal := ENNReal.toReal_pos hL0 hLtop
  set R : ℝ := (L.toReal / M.toReal) ^ (p / Q) with hR_def
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hLr hMr) _
  have hval : ENNReal.ofReal ((L.toReal / M.toReal) ^ θ * M.toReal) = M ^ (1 - θ) * L ^ θ := by
    have hreal : (L.toReal / M.toReal) ^ θ * M.toReal = M.toReal ^ (1 - θ) * L.toReal ^ θ := by
      rw [Real.div_rpow hLr.le hMr.le, Real.rpow_sub hMr, Real.rpow_one]; field_simp [hMr.ne']
    rw [hreal, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hMr.le hθ1.le,
      ← ENNReal.ofReal_rpow_of_nonneg hLr.le hθ0.le,
      ENNReal.ofReal_toReal hMtop, ENNReal.ofReal_toReal hLtop]
  have hnear : ENNReal.ofReal R ^ (Q - d) * M = M ^ (1 - θ) * L ^ θ := by
    rw [← hval, ENNReal.ofReal_rpow_of_pos hR_pos]; nth_rw 1 [← ENNReal.ofReal_toReal hMtop]
    rw [← ENNReal.ofReal_mul (by positivity), hR_def, ← Real.rpow_mul (div_nonneg hLr.le hMr.le)]
    congr 3; dsimp only [θ]; ring
  have hfar : ENNReal.ofReal R ^ (-(d / 2)) * L = M ^ (1 - θ) * L ^ θ := by
    have hexp : p / Q * (-(d / 2)) = θ - 1 := by
      dsimp only [θ, p]; rw [CRHeisenberg.hlsExp_def n d]; dsimp only [Q]
      have h2Qd : 2 * (CRHeisenberg.homogDim n : ℝ) - d ≠ 0 := by linarith
      field_simp [hQ.ne', h2Qd]; ring
    rw [← hval, ENNReal.ofReal_rpow_of_pos hR_pos]; nth_rw 1 [← ENNReal.ofReal_toReal hLtop]
    rw [← ENNReal.ofReal_mul (by positivity), hR_def, ← Real.rpow_mul (div_nonneg hLr.le hMr.le),
      hexp, Real.rpow_sub_one (div_pos hLr hMr).ne']
    congr 1; field_simp [hMr.ne', hLr.ne']
  calc MeasureTheory.metricRieszPotential μ Q (Q - d) f η
      = (∫⁻ ξ in Metric.ball η R, ENNReal.ofReal (dist η ξ) ^ ((Q - d) - Q) * ‖f ξ‖ₑ ∂μ) +
          ∫⁻ ξ in (Metric.ball η R)ᶜ, ENNReal.ofReal (dist η ξ) ^ (-d) * ‖f ξ‖ₑ ∂μ := by
        rw [MeasureTheory.metricRieszPotential_apply, ← lintegral_add_compl _ measurableSet_ball,
          show Q - d - Q = -d by ring]
    _ ≤ ENNReal.ofReal C_in * ENNReal.ofReal R ^ (Q - d) * M +
          ENNReal.ofReal C_ext * ENNReal.ofReal R ^ (-(d / 2)) * L :=
        add_le_add (MeasureTheory.lintegral_ball_rieszKernel_mul_le hAhl.isUpperAhlforsRegularWith
          hα (by linarith) hR_pos f η)
          (lintegral_compl_ball_koranyi_le_morrey hd0 hR_pos f η)
    _ = C_hm * M ^ (1 - θ) * L ^ θ := by
        rw [mul_assoc (ENNReal.ofReal C_in), hnear, mul_assoc (ENNReal.ofReal C_ext), hfar,
          ← add_mul, ← ENNReal.ofReal_add hCin_pos.le hCext_pos.le]; dsimp only [C_hm]; ring

/-- **Refined Hedberg–Morrey bilinear HLS inequality on `CRHeisenberg n`**: for $0 < d < Q_n$,
with $p = p_{n, d}$ and $\theta = \frac{(Q_n - d) p}{Q_n} \in (0, 1)$, there exists $C > 0$ such
that for every $f \in L^p(\mathbb{H}^n; \mathbb{R})$,
$$
  \left|\int_{\mathbb{H}^n} \int_{\mathbb{H}^n}
    \frac{f(\eta)\,f(\xi)}{\|\eta^{-1}\xi\|_K^d}\,d\mu(\xi)\,d\mu(\eta)\right|
  \le C\,\|f\|_{M, d}^{\theta}\,\|f\|_{L^p}^{2 - \theta}.
$$ -/
theorem exists_hedbergMorrey_hls {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) :
    let Q : ℝ := (CRHeisenberg.homogDim n : ℝ)
    let p : ℝ := CRHeisenberg.hlsExp n d
    let θ : ℝ := (Q - d) * p / Q
    ∃ C > 0, ∀ f : CRHeisenberg n → ℝ,
      MemLp f (ENNReal.ofReal p) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) →
      |∫ η, (∫ ξ, f η * f ξ / CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d
            ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)| ≤
        C * (heisenbergMorreyNorm n d f).toReal ^ θ *
          (eLpNorm f (ENNReal.ofReal p)
            (HomogeneousGroup.haarMeasure (CRHeisenberg n))).toReal ^ (2 - θ) := by
  intro Q p θ
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have : SecondCountableTopology (CRHeisenberg n) :=
    HomogeneousGroup.secondCountableTopology (CRHeisenberg n)
  obtain ⟨hQ, hα, hp1, _, _, hconj, hαp, hpq⟩ := hlsExp_params_hm hd0 hdQ
  let q : ℝ := 2 * Q / d
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := hconj.symm.pos
  have hθ0 : 0 < θ := div_pos (mul_pos hα hp0) hQ
  have hθ1 : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hQ).mpr hαp)
  have hq_theta : q * (1 - θ) = p := by
    have h1 : 1 - θ = p * (1 / q) := by
      dsimp only [θ, q]; rw [hpq]; dsimp only [p, Q]; field_simp [hQ.ne', hp0.ne']
    rw [h1]; field_simp [hq0.ne']
  have hAhl := MeasureTheory.isAhlforsRegularWith_constants Q μ
  have hdoub := hAhl.isDoublingMeasureWith
  obtain ⟨C_hm, hChm_pos, hChm⟩ := metricRieszPotential_le_hedbergMorrey (n := n) hd0 hdQ
  let K_d : ℝ≥0 := max 1 ((2 : ℝ≥0) ^ Q * MeasureTheory.upperAhlforsRegularConstant Q μ /
    MeasureTheory.lowerAhlforsRegularConstant Q μ)
  let A_max : ℝ≥0∞ := ENNReal.ofReal (p * (2 : ℝ) ^ p / (p - 1)) * (K_d : ℝ≥0∞) ^ 3
  have hAmax_pos : 0 < A_max := ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (div_pos (mul_pos hp0 (Real.rpow_pos_of_pos zero_lt_two p))
      (sub_pos.mpr hp1))).ne'
    (pow_ne_zero 3 (ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le (le_max_left _ _)).ne'))
  have hAmax_top : A_max ≠ ⊤ := by finiteness
  let K_max : ℝ≥0∞ := A_max ^ (1 / p)
  have hKmax_pos : 0 < K_max := ENNReal.rpow_pos hAmax_pos hAmax_top
  have hKmax_top : K_max ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hAmax_pos.ne' hAmax_top
  let C_enn : ℝ≥0∞ := ENNReal.ofReal C_hm * K_max ^ (1 - θ)
  have hCenn_pos : 0 < C_enn := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hChm_pos).ne'
    (ENNReal.rpow_pos hKmax_pos hKmax_top).ne'
  have hCenn_top : C_enn ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero hKmax_pos.ne' hKmax_top)
  refine ⟨C_enn.toReal, ENNReal.toReal_pos hCenn_pos.ne' hCenn_top, fun f hf ↦ ?_⟩
  have hmor_ne_top : heisenbergMorreyNorm n d f ≠ ⊤ := by
    have hball_ne_top : μ (Metric.ball (1 : CRHeisenberg n) 1) ≠ ⊤ :=
      ((measure_mono Metric.ball_subset_closedBall).trans_lt
        (CRHeisenberg.haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top).ne
    exact ((heisenbergMorreyNorm_le_eLpNorm hd0 hdQ f).trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hball_ne_top) hf.eLpNorm_lt_top)).ne
  have hpot_meas := (MeasureTheory.aemeasurable_metricRieszPotential (Q := Q) (α := Q - d)
    hf.aestronglyMeasurable.eNorm).aestronglyMeasurable
  have hM_meas := (hdoub.measurable_maximalFunction
    hf.aestronglyMeasurable.eNorm).aestronglyMeasurable (μ := μ)
  have hmax_bd : eLpNorm (TauCeti.maximalFunction μ f) (ENNReal.ofReal p) μ ≤
      K_max * eLpNorm f (ENNReal.ofReal p) μ := by
    have h1lt : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp1
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hdoub.eLpNorm_maximalFunction_le hf.aestronglyMeasurable.eNorm h1lt ENNReal.ofReal_ne_top
  have hpot_eLp : eLpNorm (MeasureTheory.metricRieszPotential μ Q (Q - d) f)
      (ENNReal.ofReal q) μ ≤
      C_enn * heisenbergMorreyNorm n d f ^ θ * eLpNorm f (ENNReal.ofReal p) μ ^ (1 - θ) := by
    let c : ℝ≥0∞ := ENNReal.ofReal C_hm * heisenbergMorreyNorm n d f ^ θ
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hpot_meas, ENNReal.toReal_ofReal hq0.le]
    have hlin_le : (∫⁻ η, ‖MeasureTheory.metricRieszPotential μ Q (Q - d) f η‖ₑ ^ q ∂μ) ^ (1 / q) ≤
        c * eLpNorm (TauCeti.maximalFunction μ f) (ENNReal.ofReal p) μ ^ (1 - θ) := by
      have hlin1 : ∫⁻ η, ‖MeasureTheory.metricRieszPotential μ Q (Q - d) f η‖ₑ ^ q ∂μ ≤
          c ^ q * ∫⁻ η, ‖TauCeti.maximalFunction μ f η‖ₑ ^ p ∂μ := by
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_ne_top_of_nonneg hθ0.le hmor_ne_top)))]
        refine lintegral_mono fun η ↦ ?_
        simp only [eNorm_eq_self]
        calc MeasureTheory.metricRieszPotential μ Q (Q - d) f η ^ q
            ≤ (c * TauCeti.maximalFunction μ f η ^ (1 - θ)) ^ q :=
              ENNReal.rpow_le_rpow ((hChm f η).trans_eq (by dsimp only [c]; ring)) hq0.le
          _ = c ^ q * TauCeti.maximalFunction μ f η ^ p := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, mul_comm (1 - θ),
                hq_theta]
      calc (∫⁻ η, ‖MeasureTheory.metricRieszPotential μ Q (Q - d) f η‖ₑ ^ q ∂μ) ^ (1 / q)
          ≤ (c ^ q * ∫⁻ η, ‖TauCeti.maximalFunction μ f η‖ₑ ^ p ∂μ) ^ (1 / q) :=
            ENNReal.rpow_le_rpow hlin1 (by positivity)
        _ = c * ((∫⁻ η, ‖TauCeti.maximalFunction μ f η‖ₑ ^ p ∂μ) ^ (1 / p)) ^ (1 - θ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hq0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
              show 1 / p * (1 - θ) = 1 / q by
                rw [← hq_theta]; field_simp [hp0.ne', hq0.ne', hθ1.ne']]
        _ = c * eLpNorm (TauCeti.maximalFunction μ f) (ENNReal.ofReal p) μ ^ (1 - θ) := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
              ENNReal.ofReal_ne_top hM_meas, ENNReal.toReal_ofReal hp0.le]
    calc (∫⁻ η, ‖MeasureTheory.metricRieszPotential μ Q (Q - d) f η‖ₑ ^ q ∂μ) ^ (1 / q)
        ≤ c * (K_max * eLpNorm f (ENNReal.ofReal p) μ) ^ (1 - θ) := hlin_le.trans (by gcongr)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hθ1.le]; dsimp only [c, C_enn]; ring
  let K : CRHeisenberg n × CRHeisenberg n → ℝ := fun z ↦
    f z.1 * f z.2 / CRHeisenberg.koranyiNorm (z.1⁻¹ * z.2) ^ d
  have hK_int : Integrable K (μ.prod μ) :=
    (CRHeisenberg.integrable_frankLiebKernel_prod hd0 hdQ hf.ofReal hf.ofReal).re.congr
      (.of_forall fun z ↦ by
        dsimp only [K, Function.comp_apply, RCLike.re_eq_complex_re]
        simp [← Complex.ofReal_mul, ← Complex.ofReal_div])
  have hholder : ∫⁻ η, ‖f η‖ₑ * ‖MeasureTheory.metricRieszPotential μ Q (Q - d) f η‖ₑ ∂μ ≤
      eLpNorm f (ENNReal.ofReal p) μ *
        eLpNorm (MeasureTheory.metricRieszPotential μ Q (Q - d) f) (ENNReal.ofReal q) μ := by
    have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hf.aestronglyMeasurable.eNorm
      hpot_meas.eNorm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top hpot_meas, ENNReal.toReal_ofReal hq0.le]
    simpa only [Pi.mul_apply] using hmul
  have hlin_K : ∫⁻ z, ‖K z‖ₑ ∂(μ.prod μ) ≤
      C_enn * heisenbergMorreyNorm n d f ^ θ * eLpNorm f (ENNReal.ofReal p) μ ^ (2 - θ) := by
    calc ∫⁻ z, ‖K z‖ₑ ∂(μ.prod μ)
        = ∫⁻ η, ∫⁻ ξ, ‖K (η, ξ)‖ₑ ∂μ ∂μ := lintegral_prod _ hK_int.aestronglyMeasurable.eNorm
      _ ≤ ∫⁻ η, ‖f η‖ₑ * ‖MeasureTheory.metricRieszPotential μ Q (Q - d) f η‖ₑ ∂μ := by
          refine lintegral_mono fun η ↦ ?_
          rw [eNorm_eq_self, MeasureTheory.metricRieszPotential_apply,
            ← lintegral_const_mul' _ _ eNorm_ne_top]
          refine lintegral_mono fun ξ ↦ ?_
          dsimp only [K]; rw [← CRHeisenberg.dist_def η ξ]
          rcases (dist_nonneg (x := η) (y := ξ)).eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow hd0.ne', div_zero, eNorm_zero]; exact zero_le
          · have hn : ‖f η * f ξ / dist η ξ ^ d‖ =
                ‖f η‖ * (dist η ξ ^ ((Q - d) - Q) * ‖f ξ‖) := by
              rw [norm_div, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg d),
                div_eq_mul_inv, show (Q - d) - Q = -d by ring, Real.rpow_neg dist_nonneg]; ring
            rw [← ofReal_norm, hn, ENNReal.ofReal_mul (norm_nonneg _),
              ENNReal.ofReal_mul (Real.rpow_nonneg dist_nonneg _), ofReal_norm, ofReal_norm,
              ENNReal.ofReal_rpow_of_pos hpos]
      _ ≤ eLpNorm f (ENNReal.ofReal p) μ *
            (C_enn * heisenbergMorreyNorm n d f ^ θ * eLpNorm f (ENNReal.ofReal p) μ ^ (1 - θ)) :=
          hholder.trans (by gcongr)
      _ = C_enn * heisenbergMorreyNorm n d f ^ θ *
            (eLpNorm f (ENNReal.ofReal p) μ ^ (1 : ℝ) *
              eLpNorm f (ENNReal.ofReal p) μ ^ (1 - θ)) := by rw [ENNReal.rpow_one]; ring
      _ = _ := by
          rw [← ENNReal.rpow_add_of_nonneg (1 : ℝ) (1 - θ) zero_le_one hθ1.le,
            show (1 : ℝ) + (1 - θ) = 2 - θ by ring]
  rw [← integral_prod K hK_int]
  calc |∫ z, K z ∂(μ.prod μ)| ≤ ∫ z, ‖K z‖ ∂(μ.prod μ) := abs_integral_le_integral_abs
    _ = (∫⁻ z, ‖K z‖ₑ ∂(μ.prod μ)).toReal :=
        (integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
          hK_int.norm.aestronglyMeasurable).trans (by simp [Real.eNorm_eq_ofReal_abs])
    _ ≤ (C_enn * heisenbergMorreyNorm n d f ^ θ *
          eLpNorm f (ENNReal.ofReal p) μ ^ (2 - θ)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top hCenn_top (ENNReal.rpow_ne_top_of_nonneg hθ0.le hmor_ne_top))
          (ENNReal.rpow_ne_top_of_nonneg (by linarith) hf.eLpNorm_lt_top.ne)) hlin_K
    _ = _ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_rpow]

/-- **Conformal non-vanishing rescaling on $S^{2n + 1}$**: given $0 < d < Q_n$ and $c > 0$, there
exists $\varepsilon > 0$ such that every nonnegative unit-norm $F \in L^{p_{n, d}}(S^{2n + 1})$
with $I_{n, d}(F, F) \ge c$ admits a nonnegative unit-norm conformal rescale $\tilde{F}$ having
the same spherical Riesz pairing and $\int_{S^{2n + 1}} \tilde{F} \, d\sigma \ge \varepsilon$. -/
theorem exists_nonvanishing_rescale_sphere {n : ℕ} {d c : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) (hc : 0 < c) :
    ∃ ε > 0, ∀ F : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ,
      (∀ ζ, 0 ≤ F ζ) →
      MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
        (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere →
      (eLpNorm F (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
        (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere).toReal = 1 →
      c ≤ sphericalRieszPairing n d F F →
      ∃ F' : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ,
        (∀ ζ, 0 ≤ F' ζ) ∧
        MemLp F' (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
          (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere ∧
        (eLpNorm F' (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
          (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere).toReal = 1 ∧
        sphericalRieszPairing n d F' F' = sphericalRieszPairing n d F F ∧
        ε ≤ ∫ ζ, F' ζ ∂(volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere
  obtain ⟨hQ, hα, hp1, _, _, _, _, _⟩ := hlsExp_params_hm hd0 hdQ
  let Q : ℝ := (CRHeisenberg.homogDim n : ℝ)
  let p : ℝ := CRHeisenberg.hlsExp n d
  let θ : ℝ := (Q - d) * p / Q
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hθ0 : 0 < θ := div_pos (mul_pos hα hp0) hQ
  have hsc : 0 < sphericalCayleyScale n d := by
    rw [sphericalCayleyScale_def]; exact Real.rpow_pos_of_pos zero_lt_two _
  obtain ⟨C, hC_pos, hC⟩ := exists_hedbergMorrey_hls (n := n) hd0 hdQ
  let ε₀ : ℝ := (c / (sphericalCayleyScale n d * C)) ^ (1 / θ) / 2
  have hε₀_pos : 0 < ε₀ :=
    div_pos (Real.rpow_pos_of_pos (div_pos hc (mul_pos hsc hC_pos)) _) two_pos
  let cJ : ℝ := ((2 : ℝ) ^ (2 * n + 1) / (5 : ℝ) ^ (n + 1)) ^ (1 - 1 / p)
  have hcJ_pos : 0 < cJ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨cJ * ε₀, mul_pos hcJ_pos hε₀_pos, fun F hF_nn hF_mem hF_norm hF_pair ↦ ?_⟩
  let f : CRHeisenberg n → ℝ := sphereToCayley n d F
  have hf_nn : ∀ η, 0 ≤ f η := fun η ↦ by
    dsimp only [f]; rw [sphereToCayley_def]
    exact mul_nonneg (Real.rpow_nonneg (CRHeisenberg.cayleyJacobian_pos η).le _) (hF_nn _)
  have hf_mem : MemLp f (ENNReal.ofReal p) μ := (memLp_sphereToCayley_iff hdQ).mpr hF_mem
  have hf_norm : (eLpNorm f (ENNReal.ofReal p) μ).toReal = 1 := by
    rw [← hF_norm, eLpNorm_sphereToCayley hdQ]
  have hpair_eq := sphericalRieszPairing_eq_heisenberg hd0 hdQ (F := F) (G := F)
  have hpair_bd := hC f hf_mem
  rw [hf_norm, Real.one_rpow, mul_one] at hpair_bd
  have hmor_gt : ENNReal.ofReal ε₀ < heisenbergMorreyNorm n d f := by
    have h1 : c / (sphericalCayleyScale n d * C) ≤ (heisenbergMorreyNorm n d f).toReal ^ θ := by
      have habs : c / sphericalCayleyScale n d ≤
          |∫ η, (∫ ξ, f η * f ξ / CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d ∂μ) ∂μ| :=
        ((div_le_iff₀ hsc).mpr (by linarith [hpair_eq])).trans (le_abs_self _)
      rw [div_mul_eq_div_div, div_le_iff₀ hC_pos]; linarith
    have h2 : (c / (sphericalCayleyScale n d * C)) ^ (1 / θ) ≤
        (heisenbergMorreyNorm n d f).toReal := by
      have h := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / θ)
      rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hθ0.ne', Real.rpow_one] at h
    have hmor_ne_top : heisenbergMorreyNorm n d f ≠ ⊤ := by
      have hball_ne_top : μ (Metric.ball (1 : CRHeisenberg n) 1) ≠ ⊤ :=
        ((measure_mono Metric.ball_subset_closedBall).trans_lt
          (CRHeisenberg.haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top).ne
      exact ((heisenbergMorreyNorm_le_eLpNorm hd0 hdQ f).trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hball_ne_top) hf_mem.eLpNorm_lt_top)).ne
    rw [← ENNReal.ofReal_toReal hmor_ne_top]
    have hpow_pos : 0 < (c / (sphericalCayleyScale n d * C)) ^ (1 / θ) :=
      Real.rpow_pos_of_pos (div_pos hc (mul_pos hsc hC_pos)) _
    exact (ENNReal.ofReal_lt_ofReal_iff (hpow_pos.trans_le h2)).mpr (by dsimp only [ε₀]; linarith)
  rw [heisenbergMorreyNorm_def, lt_iSup_iff] at hmor_gt
  obtain ⟨a, hmor_gt⟩ := hmor_gt
  rw [lt_iSup_iff] at hmor_gt
  obtain ⟨r, hmor_gt⟩ := hmor_gt
  rw [lt_iSup_iff] at hmor_gt
  obtain ⟨hr, hball_gt⟩ := hmor_gt
  let b : CRHeisenberg n := CRHeisenberg.dilation r⁻¹ a⁻¹
  have hshift (η : CRHeisenberg n) :
      CRHeisenberg.dilation r (b⁻¹ * η) = a * CRHeisenberg.dilation r η := by
    dsimp only [b]
    rw [map_mul, map_inv, map_inv, map_inv, inv_inv, CRHeisenberg.dilation_dilation,
      mul_inv_cancel₀ hr.ne', CRHeisenberg.dilation_one, MonoidHom.id_apply]
  let f' : CRHeisenberg n → ℝ := fun η ↦ r ^ (Q / p) * f (CRHeisenberg.dilation r (b⁻¹ * η))
  have hf'_nn : ∀ η, 0 ≤ f' η := fun η ↦
    mul_nonneg (Real.rpow_nonneg hr.le _) (hf_nn _)
  have hf'_eLp : eLpNorm f' (ENNReal.ofReal p) μ = eLpNorm f (ENNReal.ofReal p) μ := by
    change eLpNorm (r ^ (Q / p) • fun η ↦ f (CRHeisenberg.dilation r (b⁻¹ * η)))
      (ENNReal.ofReal p) μ = _
    rw [eLpNorm_const_smul, CRHeisenberg.eLpNorm_comp_mul_left_dilation hp0 hr b f,
      Real.eNorm_of_nonneg (Real.rpow_nonneg hr.le _), ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
      show Q / p + -Q / p = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  let F' : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → ℝ := cayleyToSphere n d f'
  have hF'_nn : ∀ ζ, 0 ≤ F' ζ := fun ζ ↦ by
    dsimp only [F']; rw [cayleyToSphere_def]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (CRHeisenberg.cayleyJacobian_pos _).le _) (hf'_nn _)
  have hF'_eLp : eLpNorm F' (ENNReal.ofReal p) σ = eLpNorm F (ENNReal.ofReal p) σ := by
    rw [eLpNorm_cayleyToSphere hdQ, hf'_eLp, eLpNorm_sphereToCayley hdQ]
  have hF'_mem : MemLp F' (ENNReal.ofReal p) σ := memLp_iff.mpr (hF'_eLp ▸ hF_mem.eLpNorm_lt_top)
  have hF'_norm : (eLpNorm F' (ENNReal.ofReal p) σ).toReal = 1 := by rw [hF'_eLp, hF_norm]
  have hF'_pair : sphericalRieszPairing n d F' F' = sphericalRieszPairing n d F F := by
    rw [sphericalRieszPairing_eq_heisenberg hd0 hdQ, sphericalRieszPairing_eq_heisenberg hd0 hdQ]
    congr 1
    have hcomp := CRHeisenberg.integral_frankLiebKernel_comp_mul_left_dilation
      d hr b (fun η ↦ (f η : ℂ)) (fun η ↦ (f η : ℂ))
    have hreal_dil :
        ∫ η, (∫ ξ, f (CRHeisenberg.dilation r (b⁻¹ * η)) * f (CRHeisenberg.dilation r (b⁻¹ * ξ)) /
              CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d ∂μ) ∂μ =
          r ^ (d - 2 * Q) *
            ∫ η, (∫ ξ, f η * f ξ / CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d ∂μ) ∂μ := by
      apply Complex.ofReal_injective
      have h1 : ∀ g : CRHeisenberg n → ℝ,
          ((∫ η, (∫ ξ, g η * g ξ / CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d ∂μ) ∂μ : ℝ) : ℂ) =
            ∫ η, (∫ ξ, starRingEnd ℂ (g η : ℂ) * (g ξ : ℂ) /
                ((CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) ∂μ) ∂μ := by
        intro g
        change (RCLike.ofReal (K := ℂ)
            (∫ η, (∫ ξ, g η * g ξ / CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d ∂μ) ∂μ)) = _
        rw [← integral_ofReal]
        refine integral_congr_ae (.of_forall fun η ↦ ?_)
        dsimp only []
        rw [← integral_ofReal]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only []
        change ((g η * g ξ / CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ) = _
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div]
      rw [h1 (fun η ↦ f (CRHeisenberg.dilation r (b⁻¹ * η))), Complex.ofReal_mul, h1 f]
      exact hcomp
    have hscale : ∀ η : CRHeisenberg n,
        ∫ ξ, f' η * f' ξ / CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d ∂μ =
          (r ^ (Q / p) * r ^ (Q / p)) *
            ∫ ξ, f (CRHeisenberg.dilation r (b⁻¹ * η)) * f (CRHeisenberg.dilation r (b⁻¹ * ξ)) /
              CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d ∂μ := by
      intro η
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only [f']; ring
    have hexp0 : Q / p + Q / p + (d - 2 * Q) = 0 := by
      dsimp only [p]; rw [CRHeisenberg.hlsExp_def n d]; dsimp only [Q]
      have h2Qd : 2 * (CRHeisenberg.homogDim n : ℝ) - d ≠ 0 := by linarith
      field_simp [hQ.ne', h2Qd]; ring
    dsimp only [F']
    simp_rw [sphereToCayley_cayleyToSphere]
    rw [show (∫ η, (∫ ξ, f' η * f' ξ / CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d ∂μ) ∂μ) =
        (r ^ (Q / p) * r ^ (Q / p)) *
          ∫ η, (∫ ξ, f (CRHeisenberg.dilation r (b⁻¹ * η)) * f (CRHeisenberg.dilation r (b⁻¹ * ξ)) /
            CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d ∂μ) ∂μ from by
      simp_rw [hscale, integral_const_mul]]
    rw [hreal_dil, ← mul_assoc, ← Real.rpow_add hr, ← Real.rpow_add hr, hexp0,
      Real.rpow_zero, one_mul]
  refine ⟨F', hF'_nn, hF'_mem, hF'_norm, hF'_pair, ?_⟩
  have hF'_int : Integrable F' σ :=
    hF'_mem.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le)
  have hF'_lin_eq : ∫ ζ, F' ζ ∂σ = (∫⁻ ζ, ENNReal.ofReal (F' ζ) ∂σ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall hF'_nn) hF'_mem.aestronglyMeasurable
  have hF'_lin_ne_top : ∫⁻ ζ, ENNReal.ofReal (F' ζ) ∂σ ≠ ⊤ := by
    have hlt := hF'_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hlt
    exact (lintegral_mono fun ζ ↦ by rw [← Real.eNorm_of_nonneg (hF'_nn ζ)]).trans_lt hlt |>.ne
  have hJ_ball : ∀ η ∈ Metric.ball (1 : CRHeisenberg n) 1,
      cJ ≤ CRHeisenberg.cayleyJacobian η ^ (1 - 1 / p) := by
    intro η hη
    rw [mem_ball, CRHeisenberg.dist_one_right] at hη
    have hh : ‖η.horiz‖ ≤ 1 := (CRHeisenberg.norm_horiz_le_koranyiNorm η).trans hη.le
    have hv : |η.vert| ≤ 1 := (CRHeisenberg.abs_vert_le_sq_koranyiNorm η).trans
      (by nlinarith [CRHeisenberg.koranyiNorm_nonneg η])
    have hrho : CRHeisenberg.cayleyRho η ≤ 5 := by
      rw [CRHeisenberg.cayleyRho_def]
      have h1 : ‖η.horiz‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg η.horiz]
      have h2 : η.vert ^ 2 ≤ 1 := by nlinarith [abs_le.mp hv]
      nlinarith
    have hJ : (2 : ℝ) ^ (2 * n + 1) / (5 : ℝ) ^ (n + 1) ≤ CRHeisenberg.cayleyJacobian η := by
      rw [CRHeisenberg.cayleyJacobian_def]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos (CRHeisenberg.cayleyRho_pos η) _)
        (pow_le_pow_left₀ (CRHeisenberg.cayleyRho_pos η).le hrho _)
    exact Real.rpow_le_rpow (by positivity) hJ (by rw [sub_nonneg, div_le_one hp0]; exact hp1.le)
  have hball_f' : ENNReal.ofReal ε₀ ≤ ∫⁻ η in Metric.ball (1 : CRHeisenberg n) 1, ‖f' η‖ₑ ∂μ := by
    let e : CRHeisenberg n ≃ₜ CRHeisenberg n :=
      (Homeomorph.mulLeft b⁻¹).trans (HomogeneousGroup.dilationHomeomorph r hr)
    have he_apply (η : CRHeisenberg n) : e η = a * CRHeisenberg.dilation r η := by
      dsimp only [e]; simp [CRHeisenberg.homogeneousGroup_dilation_eq hr.le, hshift]
    have he_map : Measure.map e μ = ENNReal.ofReal (r ^ (-Q)) • μ := by
      have h1 : Measure.map (Homeomorph.mulLeft b⁻¹) μ = μ :=
        (measurePreserving_mul_left μ b⁻¹).map_eq
      rw [show (e : CRHeisenberg n → CRHeisenberg n) =
          HomogeneousGroup.dilation r ∘ Homeomorph.mulLeft b⁻¹ from rfl,
        ← Measure.map_map (HomogeneousGroup.continuous_dilation r).measurable
          (Homeomorph.mulLeft b⁻¹).continuous.measurable,
        h1, HomogeneousGroup.map_dilation_haarMeasure hr, CRHeisenberg.homDim_eq]
    have hmem_iff (η : CRHeisenberg n) :
        η ∈ Metric.ball (1 : CRHeisenberg n) 1 ↔ e η ∈ Metric.ball a r := by
      rw [CRHeisenberg.ball_eq_left_mul_dilation a hr]
      constructor
      · intro h; exact ⟨η, h, (he_apply η).symm⟩
      · rintro ⟨w, hw, hEq⟩
        have hEq' : e w = e η := (he_apply w).trans hEq
        rwa [← e.injective hEq']
    have hchg : ∫⁻ η in Metric.ball (1 : CRHeisenberg n) 1, ‖f (e η)‖ₑ ∂μ =
        ENNReal.ofReal (r ^ (-Q)) * ∫⁻ ξ in Metric.ball a r, ‖f ξ‖ₑ ∂μ := by
      rw [← lintegral_indicator measurableSet_ball,
        show (Metric.ball (1 : CRHeisenberg n) 1).indicator (fun η ↦ ‖f (e η)‖ₑ) =
          fun η ↦ ((Metric.ball a r).indicator (fun ξ ↦ ‖f ξ‖ₑ)) (e.toMeasurableEquiv η) from
          funext fun η ↦ by
            change (Metric.ball (1 : CRHeisenberg n) 1).indicator (fun η ↦ ‖f (e η)‖ₑ) η =
              (Metric.ball a r).indicator (fun ξ ↦ ‖f ξ‖ₑ) (e η)
            by_cases h : η ∈ Metric.ball (1 : CRHeisenberg n) 1
            · rw [indicator_of_mem h, indicator_of_mem ((hmem_iff η).mp h)]
            · rw [indicator_of_notMem h, indicator_of_notMem (mt (hmem_iff η).mpr h)],
        ← lintegral_map_equiv _ e.toMeasurableEquiv,
        show (e.toMeasurableEquiv : CRHeisenberg n → CRHeisenberg n) = e from rfl,
        he_map, lintegral_smul_measure, smul_eq_mul, lintegral_indicator measurableSet_ball]
    have hf'_eq : ∫⁻ η in Metric.ball (1 : CRHeisenberg n) 1, ‖f' η‖ₑ ∂μ =
        ENNReal.ofReal r ^ (-(d / 2)) * ∫⁻ ξ in Metric.ball a r, ‖f ξ‖ₑ ∂μ := by
      have hpt (η : CRHeisenberg n) :
          ‖f' η‖ₑ = ENNReal.ofReal (r ^ (Q / p)) * ‖f (e η)‖ₑ := by
        dsimp only [f']
        rw [hshift η, ← he_apply η, eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg hr.le _)]
      simp_rw [hpt]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hchg, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
        ENNReal.ofReal_rpow_of_pos hr]
      have hexp : Q / p + -Q = -(d / 2) := by
        dsimp only [p]; rw [CRHeisenberg.hlsExp_def n d]; dsimp only [Q]
        have h2Qd : 2 * (CRHeisenberg.homogDim n : ℝ) - d ≠ 0 := by linarith
        field_simp [hQ.ne', h2Qd]; ring
      rw [hexp]
    rw [hf'_eq]; exact hball_gt.le
  have hF'_lin_ge : ENNReal.ofReal (cJ * ε₀) ≤ ∫⁻ ζ, ENNReal.ofReal (F' ζ) ∂σ := by
    rw [CRHeisenberg.lintegral_sphere_eq_lintegral_cayley]
    have hpt (η : CRHeisenberg n) :
        ENNReal.ofReal (CRHeisenberg.cayleyJacobian η) *
            ENNReal.ofReal (F' (CRHeisenberg.cayleyTransform η)) =
          ENNReal.ofReal (CRHeisenberg.cayleyJacobian η ^ (1 - 1 / p)) * ‖f' η‖ₑ := by
      dsimp only [F']
      rw [cayleyToSphere_def]
      simp only [CRHeisenberg.cayleyTransform_ne_southPole η, ↓reduceIte,
        CRHeisenberg.cayleyInv_cayleyTransform]
      rw [Real.eNorm_of_nonneg (hf'_nn η), ENNReal.ofReal_mul (Real.rpow_nonneg
        (CRHeisenberg.cayleyJacobian_pos η).le _), ← mul_assoc,
        ← ENNReal.ofReal_mul (CRHeisenberg.cayleyJacobian_pos η).le]
      congr 2
      nth_rw 1 [← Real.rpow_one (CRHeisenberg.cayleyJacobian η)]
      rw [← Real.rpow_add (CRHeisenberg.cayleyJacobian_pos η), sub_eq_add_neg]
    simp_rw [hpt]
    calc ENNReal.ofReal (cJ * ε₀)
        = ENNReal.ofReal cJ * ENNReal.ofReal ε₀ := ENNReal.ofReal_mul hcJ_pos.le
      _ ≤ ENNReal.ofReal cJ * ∫⁻ η in Metric.ball (1 : CRHeisenberg n) 1, ‖f' η‖ₑ ∂μ := by gcongr
      _ = ∫⁻ η in Metric.ball (1 : CRHeisenberg n) 1, ENNReal.ofReal cJ * ‖f' η‖ₑ ∂μ :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ η in Metric.ball (1 : CRHeisenberg n) 1,
            ENNReal.ofReal (CRHeisenberg.cayleyJacobian η ^ (1 - 1 / p)) * ‖f' η‖ₑ ∂μ :=
          setLIntegral_mono' measurableSet_ball fun η hη ↦
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (hJ_ball η hη)) _
      _ ≤ ∫⁻ η, ENNReal.ofReal (CRHeisenberg.cayleyJacobian η ^ (1 - 1 / p)) * ‖f' η‖ₑ ∂μ :=
          setLIntegral_le_lintegral _ _
  rw [hF'_lin_eq]
  exact (ENNReal.toReal_ofReal (mul_pos hcJ_pos hε₀_pos).le).symm.trans_le
    (ENNReal.toReal_mono hF'_lin_ne_top hF'_lin_ge)

end PaperLib.SharpHLS
