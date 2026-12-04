module

public import PaperLib.Analysis.Complex.BekolleBonami.GridGeometry

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Radian Grid Averaging, Geometric Averaging of $B_1$ Weights, and Dense Tile Anchors

Develops the geometric-mean averaging theory on rotated dyadic grids $\mathcal{D}(\alpha)$ built
upon `PaperLib.Analysis.Complex.BekolleBonami.GridGeometry`: quadratic-logarithmic equivalence
for bounded hyperbolic oscillation, hyperbolic diameter of Carleson top halves, full-period
normalized radian-parameter averaging and Lipschitz averaging bounds, geometric averaging of
measurable families of dyadic $B_1$ and bounded-hyperbolic-oscillation weights
(`PaperLib.Analysis.Complex.BekolleBonami.geomAvgWeight`), and uniform finite interior top-half
anchor sets for $\delta$-dense dyadic tiles
(`PaperLib.Analysis.Complex.BekolleBonami.denseDyadicTiles`,
`PaperLib.Analysis.Complex.BekolleBonami.denseDyadicDomain`).

## Main declarations

* `PaperLib.Analysis.Complex.BekolleBonami.hasBddHypOscOn_iff_quadraticHyperbolicDist`,
  `PaperLib.Analysis.Complex.BekolleBonami.hyperbolicDist_le_of_mem_carlesonTopHalf`.
* `PaperLib.Analysis.Complex.BekolleBonami.volume_enclosingDyadicLen_radian_eq_le`,
  `PaperLib.Analysis.Complex.BekolleBonami.integral_dyadicHyperbolicDist_radian_le`,
  `PaperLib.Analysis.Complex.BekolleBonami.integral_sub_le_of_dyadicHyperbolicDist`.
* `PaperLib.Analysis.Complex.BekolleBonami.geomAvgWeight`,
  `PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiB1_geomAvgWeight`,
  `PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiB1_and_hasBddHypOscOn_geomAvgWeight`.
* `PaperLib.Analysis.Complex.BekolleBonami.denseDyadicTiles`,
  `PaperLib.Analysis.Complex.BekolleBonami.denseDyadicDomain`,
  `PaperLib.Analysis.Complex.BekolleBonami.exists_finite_topHalf_anchors_hitting_denseDyadicTiles`.
-/

public section

namespace PaperLib.Analysis.Complex.BekolleBonami

open _root_.Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise Real

/-! ### Quadratic comparison, top-half hyperbolic diameter, and radian averaging -/

/-- Bounded hyperbolic oscillation on `Ω` is equivalent to bounded oscillation with respect to
`quadraticHyperbolicDist`. -/
theorem hasBddHypOscOn_iff_quadraticHyperbolicDist {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} :
    HasBddHypOscOn Ω w ↔ ∃ L : ℝ, 0 ≤ L ∧
      (∀ z ∈ Ω ∩ ball (0 : ℂ) 1, 0 < w z ∧ w z < ∞) ∧
      ∀ z ∈ Ω ∩ ball (0 : ℂ) 1, ∀ ζ ∈ Ω ∩ ball (0 : ℂ) 1,
        |Real.log (w z).toReal - Real.log (w ζ).toReal| ≤
          L * (1 + quadraticHyperbolicDist z ζ) := by
  refine ⟨fun ⟨L, hL0, hfin, hosc⟩ ↦ ⟨2 * L, by positivity, hfin, fun z hz ζ hζ ↦
      (hosc z hz ζ hζ).trans (by
        have := (quadraticHyperbolicDist_comparison hz.2 hζ.2).2.2.2; nlinarith)⟩,
    fun ⟨L, hL0, hfin, hosc⟩ ↦ ⟨2 * L, by positivity, hfin, fun z hz ζ hζ ↦
      (hosc z hz ζ hζ).trans (by
        have := (quadraticHyperbolicDist_comparison hz.2 hζ.2).2.2.1; nlinarith)⟩⟩

private lemma norm_argProj_sub_le_of_mem_circleArc {a len : ℝ} {u v : ℂ}
    (hu : u ∈ circleArc a len) (hv : v ∈ circleArc a len) :
    ‖u - v‖ ≤ 2 * Real.pi * len := by
  obtain ⟨t₁, ht₁, rfl⟩ := mem_circleArc_iff.mp hu
  obtain ⟨t₂, ht₂, rfl⟩ := mem_circleArc_iff.mp hv
  exact (norm_exp_two_pi_I_sub_le t₁ t₂).trans
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2],
      by linarith [ht₁.2, ht₂.1]⟩) (by positivity))

/-- Any two points in `carlesonTopHalf ρ a len` (`0 ≤ ρ < 1`, `0 < len ≤ 1`) have hyperbolic
distance at most `(2 + 2 * Real.pi) / (1 - ρ)`. -/
theorem hyperbolicDist_le_of_mem_carlesonTopHalf {ρ a len : ℝ} (hρ : ρ < 1) (hlen0 : 0 < len)
    {z ζ : ℂ} (hz : z ∈ carlesonTopHalf ρ a len) (hζ : ζ ∈ carlesonTopHalf ρ a len) :
    TauCeti.hyperbolicDist z ζ ≤ (2 + 2 * Real.pi) / (1 - ρ) := by
  obtain ⟨hzb, hza, hz1, hz2⟩ := mem_carlesonTopHalf_iff.mp hz
  obtain ⟨hζb, hζa, hζ1, hζ2⟩ := mem_carlesonTopHalf_iff.mp hζ
  have hzn := mem_ball_zero_iff.mp hzb; have hζn := mem_ball_zero_iff.mp hζb
  have harg := norm_argProj_sub_le_of_mem_circleArc hza hζa
  have hdiff : ‖z - ζ‖ ≤ (2 + 2 * Real.pi) * len := by linarith [norm_sub_le_via_argProj hzn hζn]
  have hrad : ∀ {w : ℂ},
      (1 - ρ) * len < 1 - ‖w‖ → ‖w‖ < 1 → (1 - ρ) * len ≤ 1 - ‖w‖ ^ 2 :=
    fun {w} hw1 hwn ↦ by nlinarith [norm_nonneg w]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hsqrt : (1 - ρ) * len ≤ Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖ζ‖ ^ 2)) := by
    rw [← Real.sqrt_sq (mul_nonneg h1ρ.le hlen0.le), sq]
    exact Real.sqrt_le_sqrt (mul_le_mul (hrad hz1 hzn) (hrad hζ1 hζn)
      (mul_nonneg h1ρ.le hlen0.le) (by nlinarith [norm_nonneg z]))
  exact (TauCeti.hyperbolicDist_le_div_sqrt hzn hζn).trans <|
    (div_le_div₀ (by positivity) hdiff (by positivity) hsqrt).trans_eq <| by
      field_simp [h1ρ.ne', hlen0.ne']

/-- **Dyadic predecessor tail-measure bound (full-period normalized radian measure on
`[0, 2π]`)**. -/
theorem volume_enclosingDyadicLen_radian_eq_le (a : ℝ) {len : ℝ} (hlen0 : 0 < len)
    (hlen1 : len ≤ 1) {N k : ℕ} (hN_hi : len < 2 * (2 : ℝ)⁻¹ ^ N) (hkN : k ≤ N) :
    (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume)
        {θ ∈ Icc (0 : ℝ) (2 * Real.pi) |
          enclosingDyadicLen (θ / (2 * Real.pi)) a len = (2 : ℝ) ^ ((k : ℤ) - N)} ≤
      ENNReal.ofReal (4 * (2 : ℝ)⁻¹ ^ k) := by
  let E := {α ∈ Icc (0 : ℝ) 1 | enclosingDyadicLen α a len = (2 : ℝ) ^ ((k : ℤ) - N)}
  have hc_pos : 0 < 2 * Real.pi := by positivity
  have hsub : {θ ∈ Icc (0 : ℝ) (2 * Real.pi) |
      enclosingDyadicLen (θ / (2 * Real.pi)) a len = (2 : ℝ) ^ ((k : ℤ) - N)} ⊆
      (2 * Real.pi) • E := fun θ ⟨⟨hθ0, hθ1⟩, heq⟩ ↦
    ⟨θ / (2 * Real.pi), ⟨⟨div_nonneg hθ0 hc_pos.le,
      (div_le_one hc_pos).mpr hθ1⟩, heq⟩,
      by dsimp only; rw [smul_eq_mul]; field_simp [Real.pi_ne_zero]⟩
  calc (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume)
        {θ ∈ Icc (0 : ℝ) (2 * Real.pi) |
          enclosingDyadicLen (θ / (2 * Real.pi)) a len = (2 : ℝ) ^ ((k : ℤ) - N)}
      ≤ ENNReal.ofReal (2 * Real.pi)⁻¹ * volume ((2 * Real.pi) • E) :=
        mul_le_mul_right (measure_mono hsub) _
    _ = ENNReal.ofReal (2 * Real.pi)⁻¹ *
          (ENNReal.ofReal |(2 * Real.pi) ^ Module.finrank ℝ ℝ| * volume E) := by
        rw [Measure.addHaar_smul volume (2 * Real.pi) E]
    _ = volume E := by
        rw [Module.finrank_self, pow_one, abs_of_pos hc_pos, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (4 * (2 : ℝ)⁻¹ ^ k) :=
        volume_enclosingDyadicLen_eq_le a hlen0 hlen1 hN_hi hkN

/-- **Averaged dyadic hyperbolic distance bound (full-period normalized radian integral on
`[0, 2π]`)**. -/
theorem integral_dyadicHyperbolicDist_radian_le {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    IntervalIntegrable (fun θ ↦ dyadicHyperbolicDist (θ / (2 * Real.pi)) z ζ)
        (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume) 0 (2 * Real.pi) ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi), dyadicHyperbolicDist (θ / (2 * Real.pi)) z ζ
          ∂(ENNReal.ofReal (2 * Real.pi)⁻¹ • volume) ≤
        (9 + 4 / Real.log 2) * (1 + TauCeti.hyperbolicDist z ζ) := by
  obtain ⟨hf_int, hle⟩ := integrableOn_and_integral_dyadicHyperbolicDist_le hz hζ
  have hc_pos : 0 < 2 * Real.pi := by positivity
  have hf_rad : IntegrableOn (fun θ ↦ dyadicHyperbolicDist (θ / (2 * Real.pi)) z ζ)
      (Icc (0 : ℝ) (2 * Real.pi)) volume :=
    Integrable.mono'
      (integrableOn_const (C := ((max (dyadicGen z) (dyadicGen ζ) : ℕ) : ℝ))
        (hs := measure_Icc_lt_top.ne))
      ((measurable_dyadicHyperbolicDist_left z ζ).comp
        (measurable_id.div_const _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (dyadicHyperbolicDist_nonneg _ z ζ), dyadicHyperbolicDist_def]
        exact_mod_cast Nat.sub_le _ _)
  have hint_vol : IntervalIntegrable (fun θ ↦ dyadicHyperbolicDist (θ / (2 * Real.pi)) z ζ)
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc_pos.le).mpr
      (hf_rad.mono_set Ioc_subset_Icc_self)
  refine ⟨⟨by simpa only [IntegrableOn, Measure.restrict_smul] using
      hint_vol.1.smul_measure ENNReal.ofReal_ne_top,
    by simpa only [IntegrableOn, Measure.restrict_smul] using
      hint_vol.2.smul_measure ENNReal.ofReal_ne_top⟩, ?_⟩
  rw [intervalIntegral.integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le),
    smul_eq_mul, intervalIntegral.integral_comp_div (f := fun α ↦ dyadicHyperbolicDist α z ζ)
      hc_pos.ne',
    zero_div, div_self hc_pos.ne', smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact hle

/-- **Averaging uniformly dyadic-quasi-Lipschitz families** over `α ∈ [0, 1]`. -/
theorem integral_sub_le_of_dyadicHyperbolicDist {f : ℝ → ℂ → ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1)
    (hint_z : IntegrableOn (fun α ↦ f α z) (Icc (0 : ℝ) 1) volume)
    (hint_ζ : IntegrableOn (fun α ↦ f α ζ) (Icc (0 : ℝ) 1) volume)
    (hlip : ∀ α ∈ Ico (0 : ℝ) 1,
      |f α z - f α ζ| ≤ L * (1 + dyadicHyperbolicDist α z ζ)) :
    ∫ α in Icc (0 : ℝ) 1, |f α z - f α ζ| ≤
        L * (10 + 4 / Real.log 2) * (1 + TauCeti.hyperbolicDist z ζ) ∧
      |(∫ α in (0 : ℝ)..1, f α z) - (∫ α in (0 : ℝ)..1, f α ζ)| ≤
        L * (10 + 4 / Real.log 2) * (1 + TauCeti.hyperbolicDist z ζ) := by
  obtain ⟨hd_int, hd_le⟩ := integrableOn_and_integral_dyadicHyperbolicDist_le hz hζ
  have hae : ∀ᵐ α ∂volume.restrict (Icc (0 : ℝ) 1),
      |f α z - f α ζ| ≤ L * (1 + dyadicHyperbolicDist α z ζ) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ α ∂volume, α ≠ (1 : ℝ) by rw [ae_iff]; simp] with
      α hα1 ⟨hα0, hα_le⟩
    exact hlip α ⟨hα0, lt_of_le_of_ne hα_le hα1⟩
  have hrhs_int : IntegrableOn (fun α ↦ L * (1 + dyadicHyperbolicDist α z ζ))
      (Icc (0 : ℝ) 1) volume := ((integrableOn_const (hs := by simp)).add hd_int).const_mul L
  have habs : ∫ α in Icc (0 : ℝ) 1, |f α z - f α ζ| ≤
      L * (10 + 4 / Real.log 2) * (1 + TauCeti.hyperbolicDist z ζ) := by
    refine (integral_mono_ae (hint_z.sub hint_ζ).abs hrhs_int hae).trans ?_
    rw [integral_const_mul, integral_add (integrableOn_const (hs := by simp)) hd_int,
      setIntegral_const, Measure.real_def, Real.volume_Icc, smul_eq_mul,
      show (ENNReal.ofReal ((1 : ℝ) - 0)).toReal = 1 by norm_num, one_mul]
    calc L * (1 + ∫ α in Icc (0 : ℝ) 1, dyadicHyperbolicDist α z ζ)
        ≤ L * (1 + (9 + 4 / Real.log 2) * (1 + TauCeti.hyperbolicDist z ζ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hL0
      _ ≤ L * (10 + 4 / Real.log 2) * (1 + TauCeti.hyperbolicDist z ζ) := by
          nlinarith [hL0, TauCeti.hyperbolicDist_nonneg z ζ]
  refine ⟨habs, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    ← integral_sub hint_z hint_ζ]
  exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans habs

/-! ### Geometric averaging of dyadic $B_1$ weights -/

/-- Geometric grid average `exp (∫ α in Icc 0 1, log (W α z).toReal)` on `ball 0 1`
(normalized to `1` outside `ball 0 1`). -/
@[expose]
noncomputable def geomAvgWeight (W : ℝ → ℂ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  @ite _ (z ∈ ball (0 : ℂ) 1) (Classical.propDecidable _)
    (ENNReal.ofReal (Real.exp (∫ α in Icc (0 : ℝ) 1, Real.log (W α z).toReal))) 1

lemma geomAvgWeight_def (W : ℝ → ℂ → ℝ≥0∞) (z : ℂ) :
    geomAvgWeight W z =
      @ite _ (z ∈ ball (0 : ℂ) 1) (Classical.propDecidable _)
        (ENNReal.ofReal (Real.exp (∫ α in Icc (0 : ℝ) 1, Real.log (W α z).toReal))) 1 := rfl

lemma geomAvgWeight_of_mem_ball (W : ℝ → ℂ → ℝ≥0∞) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : geomAvgWeight W z =
      ENNReal.ofReal (Real.exp (∫ α in Icc (0 : ℝ) 1, Real.log (W α z).toReal)) := by
  rw [geomAvgWeight_def, ite_eq_left hz]

lemma geomAvgWeight_of_notMem_ball (W : ℝ → ℂ → ℝ≥0∞) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : geomAvgWeight W z = 1 := by
  rw [geomAvgWeight_def, ite_eq_right hz]

lemma geomAvgWeight_pos_and_lt_top (W : ℝ → ℂ → ℝ≥0∞) (z : ℂ) :
    0 < geomAvgWeight W z ∧ geomAvgWeight W z < ∞ := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [geomAvgWeight_of_mem_ball W hz]
    exact ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩
  · rw [geomAvgWeight_of_notMem_ball W hz]; exact ⟨zero_lt_one, ENNReal.one_lt_top⟩

lemma log_toReal_geomAvgWeight (W : ℝ → ℂ → ℝ≥0∞) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : Real.log (geomAvgWeight W z).toReal =
      ∫ α in Icc (0 : ℝ) 1, Real.log (W α z).toReal := by
  rw [geomAvgWeight_of_mem_ball W hz, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

@[simp, grind =] lemma geomAvgWeight_const_one (z : ℂ) :
    geomAvgWeight (fun _ _ ↦ 1) z = 1 := by
  by_cases hz : z ∈ ball (0 : ℂ) 1 <;>
    simp [geomAvgWeight_of_mem_ball, geomAvgWeight_of_notMem_ball, hz]

private lemma diskArea_restrict_ball : diskArea.restrict (ball (0 : ℂ) 1) = diskArea := by
  rw [diskArea_def, Measure.restrict_smul, Measure.restrict_restrict isOpen_ball.measurableSet,
    Set.inter_self]

private lemma diskArea_ae_ball : ∀ᵐ z ∂diskArea, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, diskArea_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' isOpen_ball.measurableSet,
    show {z : ℂ | z ∉ ball (0 : ℂ) 1} ∩ ball (0 : ℂ) 1 = ∅ by ext z; simp,
    measure_empty, mul_zero]

private lemma measurable_argTurn : Measurable argTurn := by
  have hm_arg : Measurable (fun z : ℂ ↦ (argProj z).arg) :=
    Complex.measurable_arg.comp measurable_argProj
  rw [funext argTurn_def]
  exact Measurable.ite (measurableSet_lt hm_arg measurable_const)
    ((hm_arg.div_const _).add_const 1) (hm_arg.div_const _)

private lemma measurableSet_mem_dyadicSquare {n k : ℕ} (hk : k < 2 ^ n) :
    MeasurableSet {p : ℝ × ℂ | p.2 ∈ dyadicSquare p.1 n k} := by
  have heq : {p : ℝ × ℂ | p.2 ∈ dyadicSquare p.1 n k} =
      {p : ℝ × ℂ | p.2 ∈ ball (0 : ℂ) 1 ∧ 1 - ‖p.2‖ ≤ (2 : ℝ)⁻¹ ^ n ∧
        ⌊(argTurn p.2 - p.1 - ⌊argTurn p.2 - p.1⌋) * (2 : ℝ) ^ n⌋₊ = k} := by
    ext ⟨α, z⟩
    simp only [mem_ofPred_eq, dyadicSquare_def, mem_carlesonSquare_iff, ← dyadicArc_def]
    refine ⟨fun ⟨hb, ha, hr⟩ ↦ ⟨hb, hr, by_contra fun hne ↦ ?_⟩,
        fun ⟨hb, hr, hfl⟩ ↦ ⟨hb, ?_, hr⟩⟩
    · obtain ⟨hj_lt, _, _, hmem⟩ := floor_turn_idx_lt_and_mem α (argTurn z) n
      rw [exp_two_pi_I_mul_argTurn] at hmem
      exact Set.disjoint_left.mp (disjoint_dyadicArc α hj_lt hk hne) hmem ha
    · obtain ⟨_, _, _, hmem⟩ := floor_turn_idx_lt_and_mem α (argTurn z) n
      rwa [exp_two_pi_I_mul_argTurn, hfl] at hmem
  rw [heq]
  have hdiff : Measurable (fun p : ℝ × ℂ ↦ argTurn p.2 - p.1) :=
    (measurable_argTurn.comp measurable_snd).sub measurable_fst
  have hidx : Measurable (fun p : ℝ × ℂ ↦
      ⌊(argTurn p.2 - p.1 - ⌊argTurn p.2 - p.1⌋) * (2 : ℝ) ^ n⌋₊) :=
    Nat.measurable_floor.comp ((hdiff.sub
      ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
        (Int.measurable_floor.comp hdiff))).mul_const _)
  exact (isOpen_ball.measurableSet.preimage measurable_snd).inter <|
    (measurableSet_le (measurable_const.sub (measurable_norm.comp measurable_snd))
      measurable_const).inter (measurableSet_eq_fun hidx measurable_const)

private lemma measurable_dyadicBekolleBonamiMaximal {g : ℝ → ℝ} (hg : Measurable g)
    {W : ℝ → ℂ → ℝ≥0∞} (hW : Measurable (Function.uncurry W)) :
    Measurable (fun p : ℝ × ℂ ↦
      dyadicBekolleBonamiMaximal (g p.1) (ball (0 : ℂ) 1) (W p.1) p.2) := by
  have hterm : ∀ n k : ℕ, k < 2 ^ n → Measurable (fun p : ℝ × ℂ ↦
      ⨆ (_ : p.2 ∈ dyadicSquare (g p.1) n k ∩ ball (0 : ℂ) 1),
        (diskArea (dyadicSquare (g p.1) n k))⁻¹ *
          ∫⁻ u in dyadicSquare (g p.1) n k ∩ ball (0 : ℂ) 1, W p.1 u ∂diskArea) :=
    fun n k hk ↦ by
    let S : Set (ℝ × ℂ) := {q : ℝ × ℂ | q.2 ∈ dyadicSquare (g q.1) n k}
    have hS : MeasurableSet S :=
      (measurableSet_mem_dyadicSquare hk).preimage
        (hg.comp measurable_fst |>.prodMk measurable_snd)
    let c : ℝ≥0∞ :=
      (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n * (1 - (1 - (2 : ℝ)⁻¹ ^ n) ^ 2)))⁻¹
    have hint_meas :
        Measurable (fun x : ℝ ↦
          ∫⁻ u, S.indicator (Function.uncurry W) (x, u) ∂diskArea) :=
      Measurable.lintegral_prod_right' (hW.indicator hS)
    have heq : (fun p : ℝ × ℂ ↦
          ⨆ (_ : p.2 ∈ dyadicSquare (g p.1) n k ∩ ball (0 : ℂ) 1),
            (diskArea (dyadicSquare (g p.1) n k))⁻¹ *
              ∫⁻ u in dyadicSquare (g p.1) n k ∩ ball (0 : ℂ) 1, W p.1 u ∂diskArea) =
        S.indicator (fun p ↦
          c * ∫⁻ u, S.indicator (Function.uncurry W) (p.1, u) ∂diskArea) := by
      ext ⟨x, z⟩
      have hsq_ball : dyadicSquare (g x) n k ∩ ball (0 : ℂ) 1 = dyadicSquare (g x) n k :=
        Set.inter_eq_left.mpr (dyadicSquare_def (g x) n k ▸ carlesonSquare_subset_ball)
      have harea : (diskArea (dyadicSquare (g x) n k))⁻¹ = c := by
        rw [dyadicSquare_def, diskArea_carlesonSquare (by positivity)
          (pow_le_one₀ (by positivity) (by norm_num))]
      have hlint : ∫⁻ u in dyadicSquare (g x) n k, W x u ∂diskArea =
          ∫⁻ u, S.indicator (Function.uncurry W) (x, u) ∂diskArea := by
        rw [dyadicSquare_def, ← lintegral_indicator measurableSet_carlesonSquare]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ dyadicSquare (g x) n k
        · rw [dyadicSquare_def] at hu
          rw [indicator_of_mem hu,
            indicator_of_mem (show (x, u) ∈ S by
              change u ∈ dyadicSquare (g x) n k; rwa [dyadicSquare_def])]; rfl
        · have hu' : u ∉ carlesonSquare (g x + (k : ℝ) / (2 : ℝ) ^ n) ((2 : ℝ)⁻¹ ^ n) :=
            fun h ↦ hu (dyadicSquare_def (g x) n k ▸ h)
          rw [indicator_of_notMem hu',
            indicator_of_notMem (show (x, u) ∉ S from hu)]
      rw [hsq_ball, harea, hlint]
      dsimp only
      by_cases hxz : (x, z) ∈ S
      · have hxz' : z ∈ dyadicSquare (g x) n k := hxz
        rw [indicator_of_mem hxz, ciSup_pos hxz']
      · have hxz' : z ∉ dyadicSquare (g x) n k := hxz
        rw [indicator_of_notMem hxz, iSup_neg hxz', bot_eq_zero]
    rw [heq]; exact ((hint_meas.comp measurable_fst).const_mul c).indicator hS
  have hexpr : (fun p : ℝ × ℂ ↦
        dyadicBekolleBonamiMaximal (g p.1) (ball (0 : ℂ) 1) (W p.1) p.2) =
      fun p ↦ ⨆ n : ℕ, ⨆ k : ℕ, if hk : k < 2 ^ n then
        ⨆ (_ : p.2 ∈ dyadicSquare (g p.1) n k ∩ ball (0 : ℂ) 1),
          (diskArea (dyadicSquare (g p.1) n k))⁻¹ *
            ∫⁻ u in dyadicSquare (g p.1) n k ∩ ball (0 : ℂ) 1, W p.1 u ∂diskArea
      else 0 := by
    ext p; rw [dyadicBekolleBonamiMaximal_def]
    refine iSup_congr fun n ↦ iSup_congr fun k ↦ ?_
    by_cases hk : k < 2 ^ n <;> simp [hk]
  rw [hexpr]
  exact Measurable.iSup fun n ↦ Measurable.iSup fun k ↦ by
    by_cases hk : k < 2 ^ n
    · simpa [hk] using hterm n k hk
    · simp [hk, measurable_const]

private lemma ae_dyadicBekolleBonamiMaximal_le_of_char_le {α K : ℝ} (hK : 0 < K)
    {w : ℂ → ℝ≥0∞} (hb1 : IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w)
    (hchar : dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) w ≤ ENNReal.ofReal K) :
    ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞ ∧
      dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) w z ≤ ENNReal.ofReal K * w z := by
  have hae_fin : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞ := diskArea_restrict_ball ▸ hb1.1
  have hae_r : ∀ r : ℕ, ∀ᵐ z ∂diskArea,
      dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) w z ≤
        ENNReal.ofReal (K + 1 / ((r : ℝ) + 1)) * w z := fun r ↦ by
    have hlt : dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) w <
        ENNReal.ofReal (K + 1 / ((r : ℝ) + 1)) :=
      hchar.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by linarith [show (0 : ℝ) < 1 / ((r : ℝ) + 1) by positivity]))
    rw [dyadicBekolleBonamiB1Char_def, diskArea_restrict_ball, sInf_lt_iff] at hlt
    obtain ⟨C, hC_ae, hC_lt⟩ := hlt
    filter_upwards [hC_ae] with z hz using hz.trans (mul_le_mul_left hC_lt.le _)
  filter_upwards [hae_fin, ae_all_iff.mpr hae_r] with z ⟨hw0, hwtop⟩ hzr
  refine ⟨hw0, hwtop, ?_⟩
  have hM_top : dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) w z < ∞ :=
    (hzr 0).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwtop)
  rw [← ENNReal.ofReal_toReal hM_top.ne, ← ENNReal.ofReal_toReal hwtop.ne,
    ← ENNReal.ofReal_mul hK.le]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  obtain ⟨r, hr⟩ := exists_nat_gt ((w z).toReal / ε)
  have hsmall : (w z).toReal / ((r : ℝ) + 1) < ε :=
    (div_lt_iff₀ (by positivity)).mpr
      (((div_lt_iff₀ hε).mp (hr.trans (by linarith))).trans_eq (mul_comm _ _))
  have hto := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwtop).ne (hzr r)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hto
  linarith [show (K + 1 / ((r : ℝ) + 1)) * (w z).toReal =
    K * (w z).toReal + (w z).toReal / ((r : ℝ) + 1) by ring]

private lemma abs_log_add_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log (x + y)| ≤ Real.log 2 + |Real.log x| + |Real.log y| := by
  have hlo : -(|Real.log x| + |Real.log y|) ≤ Real.log (x + y) := by
    rcases le_total x y with h | h
    · linarith [Real.log_le_log hx (by linarith : x ≤ x + y), neg_le_abs (Real.log x),
        abs_nonneg (Real.log y)]
    · linarith [Real.log_le_log hy (by linarith : y ≤ x + y), neg_le_abs (Real.log y),
        abs_nonneg (Real.log x)]
  have hhi : Real.log (x + y) ≤ Real.log 2 + |Real.log x| + |Real.log y| := by
    have hlog := Real.log_le_log (by positivity)
      (by rcases le_total x y with h | h <;> simp [h] <;> linarith : x + y ≤ 2 * max x y)
    rw [Real.log_mul two_ne_zero (lt_max_of_lt_left hx).ne'] at hlog
    rcases max_choice x y with hm | hm <;> rw [hm] at hlog <;>
      linarith [le_abs_self (Real.log x), le_abs_self (Real.log y),
        abs_nonneg (Real.log x), abs_nonneg (Real.log y)]
  exact abs_le.mpr ⟨by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)], hhi⟩

private lemma isBekolleBonamiB1_geomAvgWeight_core {g : ℝ → ℝ} (hg : Measurable g)
    {B K : ℝ} (hK : 0 < K) {W : ℝ → ℂ → ℝ≥0∞}
    (hW_meas : Measurable (Function.uncurry W))
    (hB1 : ∀ x ∈ Ico (0 : ℝ) 1, IsDyadicBekolleBonamiB1 (g x) (ball (0 : ℂ) 1) (W x) ∧
      dyadicBekolleBonamiB1Char (g x) (ball (0 : ℂ) 1) (W x) ≤ ENNReal.ofReal K)
    (hlog_int : ∀ᵐ z ∂diskArea,
      IntegrableOn (fun x ↦ Real.log (W x z).toReal) (Icc (0 : ℝ) 1) volume)
    (hpred_int : ∀ a : ℝ, ∀ {len : ℝ}, 0 < len → len ≤ 1 →
      IntegrableOn (fun x ↦ Real.logb 2 (enclosingDyadicLen (g x) a len / len))
        (Icc (0 : ℝ) 1) volume ∧
        ∫ x in Icc (0 : ℝ) 1, Real.logb 2 (enclosingDyadicLen (g x) a len / len) ≤ B) :
    IsBekolleBonamiB1 (ball (0 : ℂ) 1) (geomAvgWeight W) ∧
      bekolleBonamiB1Char (ball (0 : ℂ) 1) (geomAvgWeight W) ≤
        ENNReal.ofReal (2 * Real.exp (2 * B * Real.log 2) * K) := by
  classical
  let μ₂ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hprob₂ : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hμ₂_Ico : ∀ᵐ x ∂μ₂, x ∈ Ico (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ x ∂volume, x ≠ (1 : ℝ) by rw [ae_iff]; simp] with
      x hx1 ⟨hx0, hx_le⟩
    exact ⟨hx0, lt_of_le_of_ne hx_le hx1⟩
  let Bad : Set (ℝ × ℂ) := {p : ℝ × ℂ | p.1 ∈ Ico (0 : ℝ) 1 ∧
    ¬ (0 < W p.1 p.2 ∧ W p.1 p.2 < ∞ ∧
      dyadicBekolleBonamiMaximal (g p.1) (ball (0 : ℂ) 1) (W p.1) p.2 ≤
        ENNReal.ofReal K * W p.1 p.2)}
  have hBad_meas : MeasurableSet Bad := (measurableSet_Ico.preimage measurable_fst).inter <|
    ((measurableSet_lt measurable_const hW_meas).inter <|
      (measurableSet_lt hW_meas measurable_const).inter <|
        measurableSet_le (measurable_dyadicBekolleBonamiMaximal hg hW_meas)
          (hW_meas.const_mul _)).compl
  have htonelli : ∫⁻ z, ∫⁻ x, Bad.indicator 1 (x, z) ∂μ₂ ∂diskArea = 0 := by
    rw [lintegral_lintegral_swap (f := fun z x ↦ Bad.indicator (1 : ℝ × ℂ → ℝ≥0∞) (x, z))
      ((measurable_const.indicator hBad_meas).comp measurable_swap).aemeasurable]
    refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
    by_cases hx : x ∈ Ico (0 : ℝ) 1
    · have hae := ae_dyadicBekolleBonamiMaximal_le_of_char_le hK (hB1 x hx).1 (hB1 x hx).2
      refine (lintegral_eq_zero_iff
        ((measurable_const.indicator hBad_meas).comp
          (measurable_const.prodMk measurable_id))).mpr ?_
      filter_upwards [hae] with z hz
      exact indicator_of_notMem (fun (hb : (x, z) ∈ Bad) ↦ hb.2 hz) _
    · refine (lintegral_eq_zero_iff
        ((measurable_const.indicator hBad_meas).comp
          (measurable_const.prodMk measurable_id))).mpr ?_
      exact Filter.Eventually.of_forall fun z ↦
        indicator_of_notMem (fun (hb : (x, z) ∈ Bad) ↦ hx hb.1) _
  have hae_good_z : ∀ᵐ z ∂diskArea, ∀ᵐ x ∂μ₂, x ∈ Ico (0 : ℝ) 1 ∧ 0 < W x z ∧ W x z < ∞ ∧
      dyadicBekolleBonamiMaximal (g x) (ball (0 : ℂ) 1) (W x) z ≤
        ENNReal.ofReal K * W x z := by
    have hz0 := (lintegral_eq_zero_iff
      (Measurable.lintegral_prod_left' (measurable_const.indicator hBad_meas))).mp htonelli
    filter_upwards [hz0] with z hz
    have hx0 := (lintegral_eq_zero_iff (measurable_const.indicator
      (hBad_meas.preimage (measurable_id.prodMk measurable_const)))).mp hz
    filter_upwards [hμ₂_Ico, hx0] with x hx hbad
    refine ⟨hx, ?_⟩; by_contra hnot
    exact one_ne_zero ((indicator_of_mem (⟨hx, hnot⟩ : (x, z) ∈ Bad) 1).symm.trans hbad)
  let f_base : ℂ × ℝ → ℝ := fun p ↦
    if p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ Ico (0 : ℝ) 1 ∧ 0 < W p.2 p.1 ∧ W p.2 p.1 < ∞ then
      (W p.2 p.1).toReal
    else 1
  have hf_base_meas : Measurable f_base := by
    have hW_swap : Measurable (fun p : ℂ × ℝ ↦ W p.2 p.1) := hW_meas.comp measurable_swap
    exact Measurable.ite ((isOpen_ball.measurableSet.preimage measurable_fst).inter <|
      (measurableSet_Ico.preimage measurable_snd).inter <|
        (measurableSet_lt measurable_const hW_swap).inter
          (measurableSet_lt hW_swap measurable_const))
      (ENNReal.measurable_toReal.comp hW_swap) measurable_const
  have hf_base_pos : ∀ p, 0 < f_base p := fun p ↦ by
    dsimp [f_base]; split_ifs with hp
    · exact ENNReal.toReal_pos hp.2.2.1.ne' hp.2.2.2.ne
    · exact zero_lt_one
  have hae_fbase_log : ∀ᵐ ζ ∂diskArea, Integrable (fun x ↦ Real.log (f_base (ζ, x))) μ₂ ∧
      (geomAvgWeight W ζ).toReal = Real.exp (∫ x, Real.log (f_base (ζ, x)) ∂μ₂) := by
    filter_upwards [diskArea_ae_ball, hlog_int, hae_good_z] with ζ hζb hζ_log hζ_good
    have hae_eq :
        (fun x ↦ Real.log (f_base (ζ, x))) =ᵐ[μ₂] fun x ↦ Real.log (W x ζ).toReal := by
      filter_upwards [hζ_good] with x ⟨hx, hw0, hwtop, _⟩
      dsimp only [f_base]; rw [ite_eq_left ⟨hζb, hx, hw0, hwtop⟩]
    exact ⟨hζ_log.congr_fun_ae hae_eq.symm, by
      rw [geomAvgWeight_of_mem_ball W hζb, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        integral_congr_ae hae_eq]⟩
  let C_val : ℝ := 2 * Real.exp (2 * B * Real.log 2) * K
  have hC_pos : 0 < C_val := by positivity
  have hae_max : ∀ᵐ z ∂diskArea,
      bekolleBonamiMaximal (ball (0 : ℂ) 1) (geomAvgWeight W) z ≤
        ENNReal.ofReal C_val * geomAvgWeight W z := by
    filter_upwards [diskArea_ae_ball, hlog_int, hae_good_z] with z hzb hz_log hz_good
    rw [bekolleBonamiMaximal_def]
    refine iSup₂_le fun a len ↦ iSup₂_le fun hlen0 hlen1 ↦ iSup_le fun hzS ↦ ?_
    let S := carlesonSquare a len
    have hS_pos : 0 < diskArea S := diskArea_carlesonSquare_pos hlen0 hlen1
    have hS_top : diskArea S < ∞ := measure_lt_top diskArea S
    let μ₁ : Measure ℂ := (diskArea S)⁻¹ • diskArea.restrict S
    have hprob₁ : IsProbabilityMeasure μ₁ :=
      ⟨by rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel hS_pos.ne' hS_top.ne]⟩
    have hμ₁_ac : ∀ {P : ℂ → Prop}, (∀ᵐ ζ ∂diskArea, P ζ) → ∀ᵐ ζ ∂μ₁, P ζ :=
      fun hP ↦ Measure.ae_smul_measure (ae_restrict_of_ae hP) _
    let v : ℝ → ℝ := fun x ↦ f_base (z, x)
    have hv_meas : Measurable v := hf_base_meas.comp (measurable_const.prodMk measurable_id)
    have hv_pos : ∀ x, 0 < v x := fun x ↦ hf_base_pos (z, x)
    have hv_eq : (fun x ↦ Real.log (v x)) =ᵐ[μ₂] fun x ↦ Real.log (W x z).toReal := by
      filter_upwards [hz_good] with x ⟨hx, hw0, hwtop, _⟩
      dsimp only [v, f_base]; rw [ite_eq_left ⟨hzb, hx, hw0, hwtop⟩]
    have hv_log_int : Integrable (fun x ↦ Real.log (v x)) μ₂ :=
      hz_log.congr_fun_ae hv_eq.symm
    have hf_base_int₁ : ∀ x : ℝ, Integrable (fun ζ ↦ f_base (ζ, x)) μ₁ := fun x ↦ by
      refine ⟨(hf_base_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal
          (Filter.Eventually.of_forall fun ζ ↦ (hf_base_pos (ζ, x)).le)).mpr ?_⟩
      by_cases hx : x ∈ Ico (0 : ℝ) 1
      · have hle_w : ∀ ζ, ENNReal.ofReal (f_base (ζ, x)) ≤ W x ζ + 1 := fun ζ ↦ by
          dsimp [f_base]; split_ifs with hp
          · rw [ENNReal.ofReal_toReal hp.2.2.2.ne]; exact le_self_add
          · rw [ENNReal.ofReal_one]; exact le_add_self
        refine (lintegral_mono hle_w).trans_lt ?_
        rw [lintegral_add_right _ measurable_const, lintegral_const, hprob₁.measure_univ, mul_one]
        dsimp only [μ₁]
        rw [lintegral_smul_measure]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hS_pos)
          ((lintegral_mono_set carlesonSquare_subset_ball).trans_lt (hB1 x hx).1.2.1),
          ENNReal.one_lt_top⟩
      · have h1 : (fun ζ ↦ ENNReal.ofReal (f_base (ζ, x))) = fun _ ↦ 1 := by
          ext ζ; dsimp only [f_base]; split_ifs with hp
          · exact (hx hp.2.1).elim
          · exact ENNReal.ofReal_one
        rw [h1, lintegral_const, hprob₁.measure_univ, mul_one]; exact ENNReal.one_lt_top
    have hg_base_bound : ∀ᵐ x ∂μ₂, ∫ ζ, f_base (ζ, x) ∂μ₁ ≤
        2 * (enclosingDyadicLen (g x) a len / len) ^ 2 * K * v x := by
      filter_upwards [hz_good] with x ⟨hx, hwz0, hwztop, hmax_z⟩
      have hae_w := hμ₁_ac (diskArea_restrict_ball ▸ (hB1 x hx).1.1)
      have hae_S : ∀ᵐ ζ ∂μ₁, ζ ∈ S :=
        Measure.ae_smul_measure (ae_restrict_mem measurableSet_carlesonSquare) _
      have hofReal_eq : (fun ζ ↦ ENNReal.ofReal (f_base (ζ, x))) =ᵐ[μ₁] W x := by
        filter_upwards [hae_S, hae_w] with ζ hζS ⟨hw0, hwtop⟩
        dsimp only [f_base]
        rw [ite_eq_left ⟨carlesonSquare_subset_ball hζS, hx, hw0, hwtop⟩,
          ENNReal.ofReal_toReal hwtop.ne]
      let m := enclosingDyadicGen (g x) a len; let j := enclosingDyadicIdx (g x) a len
      let Sd := dyadicSquare (g x) m j
      have hsub_Sd : S ⊆ Sd := carlesonSquare_subset_enclosingDyadicSquare (g x) a hlen1
      have hSd_pos : 0 < diskArea Sd := by
        dsimp only [Sd]; rw [dyadicSquare_def]
        exact diskArea_carlesonSquare_pos (by positivity)
          (pow_le_one₀ (by positivity) (by norm_num))
      have hSd_top : diskArea Sd < ∞ := measure_lt_top diskArea Sd
      have hmax_le : (diskArea Sd)⁻¹ * ∫⁻ ζ in Sd ∩ ball (0 : ℂ) 1, W x ζ ∂diskArea ≤
          ENNReal.ofReal K * W x z := by
        refine le_trans ?_ hmax_z
        rw [dyadicBekolleBonamiMaximal_def]
        exact le_iSup₂_of_le m j <| le_iSup_of_le (enclosingDyadicIdx_lt_two_pow (g x) a len) <|
          le_iSup_of_le ⟨hsub_Sd hzS, hzb⟩ le_rfl
      have havg_le : ∫⁻ ζ, ENNReal.ofReal (f_base (ζ, x)) ∂μ₁ ≤
          (diskArea S)⁻¹ * diskArea Sd * (ENNReal.ofReal K * W x z) := by
        rw [lintegral_congr_ae hofReal_eq, lintegral_smul_measure]
        have hsub_int : ∫⁻ ζ in S, W x ζ ∂diskArea ≤
            ∫⁻ ζ in Sd ∩ ball (0 : ℂ) 1, W x ζ ∂diskArea :=
          lintegral_mono_set fun ζ hζ ↦ ⟨hsub_Sd hζ, carlesonSquare_subset_ball hζ⟩
        calc (diskArea S)⁻¹ * ∫⁻ ζ in S, W x ζ ∂diskArea
            ≤ (diskArea S)⁻¹ * (diskArea Sd * ((diskArea Sd)⁻¹ *
                ∫⁻ ζ in Sd ∩ ball (0 : ℂ) 1, W x ζ ∂diskArea)) := by
              rw [← mul_assoc (diskArea Sd), ENNReal.mul_inv_cancel hSd_pos.ne' hSd_top.ne, one_mul]
              exact mul_le_mul_right hsub_int _
          _ ≤ (diskArea S)⁻¹ * diskArea Sd * (ENNReal.ofReal K * W x z) := by
              rw [mul_assoc]; exact mul_le_mul_right (mul_le_mul_right hmax_le _) _
      have hratio : (diskArea S)⁻¹ * diskArea Sd ≤
          ENNReal.ofReal (2 * (enclosingDyadicLen (g x) a len / len) ^ 2) := by
        have hS_ge : ENNReal.ofReal (len ^ 2) ≤ diskArea S := by
          rw [diskArea_carlesonSquare hlen0.le hlen1]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg len])
        have hSd_le :
            diskArea Sd ≤ ENNReal.ofReal (2 * enclosingDyadicLen (g x) a len ^ 2) := by
          dsimp only [Sd]
          rw [dyadicSquare_def, diskArea_carlesonSquare (by positivity)
            (pow_le_one₀ (by positivity) (by norm_num)), ← enclosingDyadicLen_def]
          exact ENNReal.ofReal_le_ofReal (by
            nlinarith [enclosingDyadicLen_pos (g x) a len,
              sq_nonneg (enclosingDyadicLen (g x) a len)])
        calc (diskArea S)⁻¹ * diskArea Sd
            ≤ (ENNReal.ofReal (len ^ 2))⁻¹ *
                ENNReal.ofReal (2 * enclosingDyadicLen (g x) a len ^ 2) :=
              mul_le_mul' (ENNReal.inv_le_inv.mpr hS_ge) hSd_le
          _ = ENNReal.ofReal (2 * (enclosingDyadicLen (g x) a len / len) ^ 2) := by
              rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hlen0),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp [hlen0.ne']
      have hcomb := havg_le.trans (mul_le_mul_left hratio _)
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_base_int₁ x)
        (Filter.Eventually.of_forall fun ζ ↦ (hf_base_pos (ζ, x)).le),
        ← ENNReal.ofReal_toReal hwztop.ne, ← ENNReal.ofReal_mul hK.le,
        ← ENNReal.ofReal_mul (by positivity)] at hcomb
      have hvx : v x = (W x z).toReal := by
        dsimp only [v, f_base]; rw [ite_eq_left ⟨hzb, hx, hwz0, hwztop⟩]
      rw [← hvx, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomb
      linarith
    obtain ⟨hlogb_int, hlogb_le⟩ := hpred_int a hlen0 hlen1
    have hfor_eps : ∀ ε : ℝ, 0 < ε →
        (diskArea S)⁻¹ * ∫⁻ u in S ∩ ball (0 : ℂ) 1, geomAvgWeight W u ∂diskArea ≤
          ENNReal.ofReal ((C_val + ε * Real.exp (2 * B * Real.log 2)) *
            (geomAvgWeight W z).toReal) := fun ε hε ↦ by
      let f_ε : ℂ × ℝ → ℝ := fun p ↦ f_base p + ε * v p.2
      have hfε_meas : Measurable f_ε :=
        hf_base_meas.add ((hv_meas.comp measurable_snd).const_mul ε)
      have hfε_pos : ∀ p, 0 < f_ε p := fun p ↦ add_pos (hf_base_pos p) (mul_pos hε (hv_pos p.2))
      have hfε_int₁ : ∀ x, Integrable (fun ζ ↦ f_ε (ζ, x)) μ₁ := fun x ↦
        show Integrable (fun ζ ↦ f_base (ζ, x) + ε * v x) μ₁ from
          (hf_base_int₁ x).add (integrable_const _)
      have hlog_fε_int₂ : ∀ᵐ ζ ∂μ₁, Integrable (fun x ↦ Real.log (f_ε (ζ, x))) μ₂ := by
        filter_upwards [hμ₁_ac hae_fbase_log] with ζ ⟨hζ_int, _⟩
        have hm : Measurable (fun x ↦ Real.log (f_ε (ζ, x))) :=
          Real.measurable_log.comp (hfε_meas.comp (measurable_const.prodMk measurable_id))
        have hdom : Integrable (fun x ↦ Real.log 2 + |Real.log (f_base (ζ, x))| +
            (|Real.log ε| + |Real.log (v x)|)) μ₂ :=
          ((integrable_const _).add hζ_int.abs).add ((integrable_const _).add hv_log_int.abs)
        refine Integrable.mono' hdom hm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        refine (abs_log_add_le (hf_base_pos (ζ, x)) (mul_pos hε (hv_pos x))).trans ?_
        rw [Real.log_mul hε.ne' (hv_pos x).ne']
        linarith [abs_add_le (Real.log ε) (Real.log (v x))]
      let g_ε : ℝ → ℝ := fun x ↦ ∫ ζ, f_ε (ζ, x) ∂μ₁
      have hgε_meas : Measurable g_ε :=
        hfε_meas.stronglyMeasurable.integral_prod_left'.measurable
      have hgε_pos : ∀ x, 0 < g_ε x := fun x ↦ by
        rw [integral_pos_iff_support_of_nonneg (fun ζ ↦ (hfε_pos (ζ, x)).le) (hfε_int₁ x),
          show Function.support (fun ζ ↦ f_ε (ζ, x)) = Set.univ from
            Set.eq_univ_of_forall fun ζ ↦ (hfε_pos (ζ, x)).ne', measure_univ]
        exact zero_lt_one
      have hgε_eq : ∀ x, g_ε x = (∫ ζ, f_base (ζ, x) ∂μ₁) + ε * v x := fun x ↦ by
        dsimp [g_ε, f_ε]; rw [integral_add (hf_base_int₁ x) (integrable_const _),
          integral_const, Measure.real_def, hprob₁.measure_univ, ENNReal.toReal_one,
          smul_eq_mul, one_mul]
      have hgε_bounds : ∀ᵐ x ∂μ₂, Real.log ε + Real.log (v x) ≤ Real.log (g_ε x) ∧
          Real.log (g_ε x) ≤ Real.log (2 * K + ε) +
            (2 * Real.log 2) * Real.logb 2 (enclosingDyadicLen (g x) a len / len) +
            Real.log (v x) := by
        filter_upwards [hg_base_bound] with x hx_ub
        have hbase_nn : 0 ≤ ∫ ζ, f_base (ζ, x) ∂μ₁ :=
          integral_nonneg fun ζ ↦ (hf_base_pos (ζ, x)).le
        have hlo : Real.log (ε * v x) ≤ Real.log (g_ε x) :=
          Real.log_le_log (mul_pos hε (hv_pos x)) (by rw [hgε_eq]; linarith)
        rw [Real.log_mul hε.ne' (hv_pos x).ne'] at hlo
        have h1_le : 1 ≤ (enclosingDyadicLen (g x) a len / len) ^ 2 :=
          one_le_pow₀ ((one_le_div hlen0).mpr (len_le_enclosingDyadicLen (g x) a hlen1))
        have hub_val :
            g_ε x ≤ (2 * K + ε) * (enclosingDyadicLen (g x) a len / len) ^ 2 * v x := by
          have hε_le : ε * v x ≤ ε * (enclosingDyadicLen (g x) a len / len) ^ 2 * v x := by
            have := mul_le_mul_of_nonneg_left h1_le hε.le
            nlinarith [hv_pos x]
          rw [hgε_eq]; linarith
        have hhi := Real.log_le_log (hgε_pos x) hub_val
        have hq_pos : 0 < enclosingDyadicLen (g x) a len / len :=
          div_pos (enclosingDyadicLen_pos (g x) a len) hlen0
        rw [Real.log_mul (mul_pos (by positivity) (sq_pos_of_pos hq_pos)).ne' (hv_pos x).ne',
          Real.log_mul (by positivity) (sq_pos_of_pos hq_pos).ne', Real.log_pow, Nat.cast_ofNat,
          show 2 * Real.log (enclosingDyadicLen (g x) a len / len) =
            2 * Real.log 2 * (Real.log (enclosingDyadicLen (g x) a len / len) / Real.log 2) by
            field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'],
          ← Real.logb] at hhi
        exact ⟨hlo, hhi⟩
      have hub_int : Integrable (fun x ↦ Real.log (2 * K + ε) +
          (2 * Real.log 2) * Real.logb 2 (enclosingDyadicLen (g x) a len / len) +
          Real.log (v x)) μ₂ :=
        ((integrable_const _).add (hlogb_int.const_mul _)).add hv_log_int
      have hlb_int : Integrable (fun x ↦ Real.log ε + Real.log (v x)) μ₂ :=
        (integrable_const _).add hv_log_int
      have hlog_g_int : Integrable (fun x ↦ Real.log (g_ε x)) μ₂ :=
        Integrable.mono' (hlb_int.abs.add hub_int.abs)
          (Real.measurable_log.comp hgε_meas).aestronglyMeasurable <| by
          filter_upwards [hgε_bounds] with x ⟨hlo, hhi⟩
          rw [Real.norm_eq_abs, Pi.add_apply]
          have h1 := neg_le_abs (Real.log ε + Real.log (v x))
          have h2 := abs_nonneg (Real.log (2 * K + ε) +
            2 * Real.log 2 * Real.logb 2 (enclosingDyadicLen (g x) a len / len) + Real.log (v x))
          have h3 := le_abs_self (Real.log (2 * K + ε) +
            2 * Real.log 2 * Real.logb 2 (enclosingDyadicLen (g x) a len / len) + Real.log (v x))
          have h4 := abs_nonneg (Real.log ε + Real.log (v x))
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hrhs_int_le : ∫ x, Real.log (g_ε x) ∂μ₂ ≤
          Real.log (2 * K + ε) + 2 * B * Real.log 2 + ∫ x, Real.log (v x) ∂μ₂ := by
        have hlogb_int' : Integrable
            (fun x ↦ Real.logb 2 (enclosingDyadicLen (g x) a len / len)) μ₂ := hlogb_int
        have h2_int : Integrable
            (fun x ↦ (2 * Real.log 2) * Real.logb 2 (enclosingDyadicLen (g x) a len / len)) μ₂ :=
          hlogb_int'.const_mul _
        have h1_int : Integrable (fun x ↦ Real.log (2 * K + ε) +
            (2 * Real.log 2) * Real.logb 2 (enclosingDyadicLen (g x) a len / len)) μ₂ :=
          (integrable_const _).add h2_int
        refine (integral_mono_ae hlog_g_int hub_int (hgε_bounds.mono fun _ h ↦ h.2)).trans ?_
        rw [integral_add h1_int hv_log_int, integral_add (integrable_const _) h2_int,
          integral_const, Measure.real_def, hprob₂.measure_univ, ENNReal.toReal_one,
          smul_eq_mul, one_mul, integral_const_mul]
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2), hlogb_le]
      have hrhs_exp : Real.exp (∫ x, Real.log (g_ε x) ∂μ₂) ≤
          (C_val + ε * Real.exp (2 * B * Real.log 2)) * (geomAvgWeight W z).toReal := by
        refine (Real.exp_le_exp.mpr hrhs_int_le).trans_eq ?_
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), integral_congr_ae hv_eq,
          geomAvgWeight_of_mem_ball W hzb, ENNReal.toReal_ofReal (Real.exp_pos _).le]
        dsimp [C_val]; ring
      let h : ℂ × ℝ → ℝ := fun p ↦ f_ε p / g_ε p.2
      have hh_meas : Measurable h := hfε_meas.div (hgε_meas.comp measurable_snd)
      have hh_pos : ∀ p, 0 < h p := fun p ↦ div_pos (hfε_pos p) (hgε_pos p.2)
      have hlint_x₁ : ∀ x, ∫⁻ ζ, ENNReal.ofReal (h (ζ, x)) ∂μ₁ = 1 := fun x ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal ((hfε_int₁ x).div_const (g_ε x))
          (Filter.Eventually.of_forall fun ζ ↦ (hh_pos (ζ, x)).le)]
        change ENNReal.ofReal (∫ ζ, f_ε (ζ, x) / g_ε x ∂μ₁) = 1
        rw [integral_div, show ∫ ζ, f_ε (ζ, x) ∂μ₁ = g_ε x from rfl,
          div_self (hgε_pos x).ne', ENNReal.ofReal_one]
      have hton_h : ∫⁻ ζ, ∫⁻ x, ENNReal.ofReal (h (ζ, x)) ∂μ₂ ∂μ₁ = 1 := by
        rw [lintegral_lintegral_swap (f := fun ζ x ↦ ENNReal.ofReal (h (ζ, x)))
          (ENNReal.measurable_ofReal.comp hh_meas).aemeasurable]
        simp [hlint_x₁]
      have hae_h_fin : ∀ᵐ ζ ∂μ₁, ∫⁻ x, ENNReal.ofReal (h (ζ, x)) ∂μ₂ < ∞ :=
        ae_lt_top (Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp hh_meas))
          (hton_h ▸ ENNReal.one_ne_top)
      have hpt_ae : ∀ᵐ ζ ∂μ₁, geomAvgWeight W ζ ≤
          ENNReal.ofReal (Real.exp (∫ x, Real.log (g_ε x) ∂μ₂)) *
            ∫⁻ x, ENNReal.ofReal (h (ζ, x)) ∂μ₂ := by
        filter_upwards [hμ₁_ac diskArea_ae_ball, hμ₁_ac hae_fbase_log, hlog_fε_int₂,
          hae_h_fin] with ζ hζb ⟨hζ_int, hζ_eq⟩ hζ_fε_int hζ_fin
        have hh_int₂ : Integrable (fun x ↦ h (ζ, x)) μ₂ :=
          ⟨(hh_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
            (hasFiniteIntegral_iff_ofReal
              (Filter.Eventually.of_forall fun x ↦ (hh_pos (ζ, x)).le)).mpr hζ_fin⟩
        have hlog_split : (fun x ↦ Real.log (h (ζ, x))) =
            fun x ↦ Real.log (f_ε (ζ, x)) - Real.log (g_ε x) :=
          funext fun x ↦ Real.log_div (hfε_pos (ζ, x)).ne' (hgε_pos x).ne'
        have hlog_h_int₂ : Integrable (fun x ↦ Real.log (h (ζ, x))) μ₂ := by
          rw [hlog_split]; exact hζ_fε_int.sub hlog_g_int
        have hjensen := convexOn_exp.map_integral_le Real.continuousOn_exp isClosed_univ
          (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hlog_h_int₂
          (by simpa [Function.comp_def, Real.exp_log (hh_pos (ζ, _))] using hh_int₂)
        have hle_exp : (geomAvgWeight W ζ).toReal ≤
            Real.exp (∫ x, Real.log (g_ε x) ∂μ₂) * ∫ x, h (ζ, x) ∂μ₂ := by
          rw [hζ_eq]
          have hlog_le :
              ∫ x, Real.log (f_base (ζ, x)) ∂μ₂ ≤ ∫ x, Real.log (f_ε (ζ, x)) ∂μ₂ :=
            integral_mono hζ_int hζ_fε_int fun x ↦ Real.log_le_log (hf_base_pos (ζ, x))
              (by dsimp [f_ε]; linarith [mul_pos hε (hv_pos x)])
          have hsplit_exp : Real.exp (∫ x, Real.log (f_ε (ζ, x)) ∂μ₂) =
              Real.exp (∫ x, Real.log (h (ζ, x)) ∂μ₂) *
                Real.exp (∫ x, Real.log (g_ε x) ∂μ₂) := by
            rw [← Real.exp_add, ← integral_add hlog_h_int₂ hlog_g_int]
            refine congrArg Real.exp (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
            have hpt := congrFun hlog_split x
            dsimp only at hpt ⊢; rw [hpt, sub_add_cancel]
          calc Real.exp (∫ x, Real.log (f_base (ζ, x)) ∂μ₂)
              ≤ Real.exp (∫ x, Real.log (f_ε (ζ, x)) ∂μ₂) := Real.exp_le_exp.mpr hlog_le
            _ = Real.exp (∫ x, Real.log (h (ζ, x)) ∂μ₂) *
                  Real.exp (∫ x, Real.log (g_ε x) ∂μ₂) := hsplit_exp
            _ ≤ (∫ x, h (ζ, x) ∂μ₂) * Real.exp (∫ x, Real.log (g_ε x) ∂μ₂) :=
                mul_le_mul_of_nonneg_right
                  (by simpa only [Function.comp_def, Real.exp_log (hh_pos (ζ, _))] using hjensen)
                  (Real.exp_pos _).le
            _ = Real.exp (∫ x, Real.log (g_ε x) ∂μ₂) * ∫ x, h (ζ, x) ∂μ₂ := mul_comm _ _
        have htop_ζ := (geomAvgWeight_pos_and_lt_top W ζ).2
        rw [← ENNReal.ofReal_toReal htop_ζ.ne, ← ofReal_integral_eq_lintegral_ofReal hh_int₂
          (Filter.Eventually.of_forall fun x ↦ (hh_pos (ζ, x)).le),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal hle_exp
      have hlint_μ₁ : ∫⁻ ζ, geomAvgWeight W ζ ∂μ₁ ≤
          ENNReal.ofReal ((C_val + ε * Real.exp (2 * B * Real.log 2)) *
            (geomAvgWeight W z).toReal) := by
        calc ∫⁻ ζ, geomAvgWeight W ζ ∂μ₁
            ≤ ∫⁻ ζ, ENNReal.ofReal (Real.exp (∫ x, Real.log (g_ε x) ∂μ₂)) *
                ∫⁻ x, ENNReal.ofReal (h (ζ, x)) ∂μ₂ ∂μ₁ := lintegral_mono_ae hpt_ae
          _ = ENNReal.ofReal (Real.exp (∫ x, Real.log (g_ε x) ∂μ₂)) *
                ∫⁻ ζ, ∫⁻ x, ENNReal.ofReal (h (ζ, x)) ∂μ₂ ∂μ₁ :=
              lintegral_const_mul _
                (Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp hh_meas))
          _ = ENNReal.ofReal (Real.exp (∫ x, Real.log (g_ε x) ∂μ₂)) := by rw [hton_h, mul_one]
          _ ≤ ENNReal.ofReal ((C_val + ε * Real.exp (2 * B * Real.log 2)) *
                (geomAvgWeight W z).toReal) := ENNReal.ofReal_le_ofReal hrhs_exp
      rw [Set.inter_eq_left.mpr carlesonSquare_subset_ball]
      dsimp only [μ₁] at hlint_μ₁
      rw [lintegral_smul_measure, smul_eq_mul] at hlint_μ₁
      exact hlint_μ₁
    have htop_z := (geomAvgWeight_pos_and_lt_top W z).2
    have hpos_z : 0 < (geomAvgWeight W z).toReal :=
      ENNReal.toReal_pos (geomAvgWeight_pos_and_lt_top W z).1.ne' htop_z.ne
    have havg_top :
        (diskArea S)⁻¹ * ∫⁻ u in S ∩ ball (0 : ℂ) 1, geomAvgWeight W u ∂diskArea < ∞ :=
      (hfor_eps 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
    rw [← ENNReal.ofReal_toReal havg_top.ne, ← ENNReal.ofReal_toReal htop_z.ne,
      ← ENNReal.ofReal_mul hC_pos.le]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_lt_add fun δ hδ ↦ ?_)
    let ε := δ / (2 * Real.exp (2 * B * Real.log 2) * (geomAvgWeight W z).toReal)
    have hε : 0 < ε := by positivity
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfor_eps ε hε)
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    have hδ_eq : ε * Real.exp (2 * B * Real.log 2) * (geomAvgWeight W z).toReal = δ / 2 := by
      dsimp [ε]; field_simp [(Real.exp_pos _).ne', hpos_z.ne']
    linarith
  have hball_ne : diskArea (ball (0 : ℂ) 1) ≠ 0 := by
    rw [← carlesonSquare_len_one 0]; exact (diskArea_carlesonSquare_pos zero_lt_one le_rfl).ne'
  have hex_z₀ : ∃ z₀, z₀ ∈ ball (0 : ℂ) 1 ∧
      bekolleBonamiMaximal (ball (0 : ℂ) 1) (geomAvgWeight W) z₀ ≤
        ENNReal.ofReal C_val * geomAvgWeight W z₀ := by
    by_contra! hnone
    exact hball_ne (measure_mono_null (fun z hz ↦ not_le.mpr (hnone z hz)) (ae_iff.mp hae_max))
  obtain ⟨z₀, hz₀b, hz₀_max⟩ := hex_z₀
  have hint_ball : ∫⁻ z in ball (0 : ℂ) 1, geomAvgWeight W z ∂diskArea < ∞ := by
    have hz₀_sq : z₀ ∈ carlesonSquare 0 1 := carlesonSquare_len_one 0 ▸ hz₀b
    have harea1 : diskArea (carlesonSquare 0 1) = 1 := by
      rw [diskArea_carlesonSquare zero_le_one le_rfl]; norm_num
    have hmax_le : ∫⁻ u in ball (0 : ℂ) 1, geomAvgWeight W u ∂diskArea ≤
        bekolleBonamiMaximal (ball (0 : ℂ) 1) (geomAvgWeight W) z₀ := by
      rw [bekolleBonamiMaximal_def]
      refine le_iSup₂_of_le 0 1 <| le_iSup₂_of_le zero_lt_one le_rfl <| le_iSup_of_le hz₀_sq ?_
      rw [harea1, inv_one, one_mul, carlesonSquare_len_one, Set.inter_self]
    exact hmax_le.trans_lt (hz₀_max.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (geomAvgWeight_pos_and_lt_top W z₀).2))
  refine ⟨⟨Filter.Eventually.of_forall fun z ↦ geomAvgWeight_pos_and_lt_top W z, hint_ball,
    C_val.toNNReal, ?_⟩, ?_⟩
  · rw [diskArea_restrict_ball]
    exact hae_max
  · rw [bekolleBonamiB1Char_def, diskArea_restrict_ball]
    exact sInf_le hae_max

/-- **Geometric-mean averaging of rotated dyadic $B_1$ weights**
(`\label{lem:geometric-average-b1}`, `\label{thm:grid-geometric-mean-averaging}`): if
`(W α)_{α ∈ [0, 1)}` is jointly measurable with uniform dyadic $B_1$ constant `K` and a.e.
log-integrable over `α ∈ [0, 1]`, then `geomAvgWeight W ∈ B_1` with
`[geomAvgWeight W]_{B_1} ≤ 2 * exp (18 * log 2) * K`. -/
theorem isBekolleBonamiB1_geomAvgWeight {K : ℝ} (hK : 0 < K) {W : ℝ → ℂ → ℝ≥0∞}
    (hW_meas : Measurable (Function.uncurry W))
    (hB1 : ∀ α ∈ Ico (0 : ℝ) 1, IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) (W α) ∧
      dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) (W α) ≤ ENNReal.ofReal K)
    (hlog_int : ∀ᵐ z ∂diskArea,
      IntegrableOn (fun α ↦ Real.log (W α z).toReal) (Icc (0 : ℝ) 1) volume) :
    IsBekolleBonamiB1 (ball (0 : ℂ) 1) (geomAvgWeight W) ∧
      bekolleBonamiB1Char (ball (0 : ℂ) 1) (geomAvgWeight W) ≤
        ENNReal.ofReal (2 * Real.exp (18 * Real.log 2) * K) := by
  simpa [show (2 : ℝ) * 9 * Real.log 2 = 18 * Real.log 2 by ring] using
    isBekolleBonamiB1_geomAvgWeight_core measurable_id hK
      hW_meas hB1 hlog_int fun a {_} hlen0 hlen1 ↦
        integral_logb_enclosingDyadicLen_le a hlen0 hlen1

/-- **Full geometric-mean averaging theorem** (`\label{thm:grid-geometric-mean-averaging}`):
if `(W α)_{α ∈ [0, 1)}` is jointly measurable with uniform dyadic $B_1$ constant `K` and uniform
dyadic bounded hyperbolic oscillation constant `L`, and `α ↦ log (W α 0).toReal` is integrable on
`[0, 1]`, then `geomAvgWeight W` belongs to `B_1` and has continuous bounded hyperbolic
oscillation on `ball 0 1` with explicit quantitative bounds. -/
theorem isBekolleBonamiB1_and_hasBddHypOscOn_geomAvgWeight {K L : ℝ} (hK : 0 < K) (hL0 : 0 ≤ L)
    {W : ℝ → ℂ → ℝ≥0∞} (hW_meas : Measurable (Function.uncurry W))
    (hB1 : ∀ α ∈ Ico (0 : ℝ) 1, IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) (W α) ∧
      dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) (W α) ≤ ENNReal.ofReal K)
    (hosc : ∀ α ∈ Ico (0 : ℝ) 1, HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L (W α))
    (hlog0 : IntegrableOn (fun α ↦ Real.log (W α 0).toReal) (Icc (0 : ℝ) 1) volume) :
    IsBekolleBonamiB1 (ball (0 : ℂ) 1) (geomAvgWeight W) ∧
      bekolleBonamiB1Char (ball (0 : ℂ) 1) (geomAvgWeight W) ≤
        ENNReal.ofReal (2 * Real.exp (18 * Real.log 2) * K) ∧
      HasBddHypOscOnWith (ball (0 : ℂ) 1) (L * (10 + 4 / Real.log 2)) (geomAvgWeight W) := by
  have hint_all : ∀ z ∈ ball (0 : ℂ) 1,
      IntegrableOn (fun α ↦ Real.log (W α z).toReal) (Icc (0 : ℝ) 1) volume := fun z hz ↦ by
    have hm : Measurable (fun α ↦ Real.log (W α z).toReal) :=
      Real.measurable_log.comp (ENNReal.measurable_toReal.comp
        (hW_meas.comp (measurable_id.prodMk measurable_const)))
    have hae : ∀ᵐ α ∂volume.restrict (Icc (0 : ℝ) 1),
        ‖Real.log (W α z).toReal‖ ≤
          |Real.log (W α 0).toReal| + L * (1 + (dyadicGen z : ℝ)) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [show ∀ᵐ α ∂volume, α ≠ (1 : ℝ) by rw [ae_iff]; simp] with
        α hα1 ⟨hα0, hα_le⟩
      have hαIco : α ∈ Ico (0 : ℝ) 1 := ⟨hα0, lt_of_le_of_ne hα_le hα1⟩
      have hbd := (hosc α hαIco).2.2 z ⟨hz, hz⟩ 0
        ⟨mem_ball_self one_pos, mem_ball_self one_pos⟩
      rw [dyadicHyperbolicDist_zero_right] at hbd
      rw [Real.norm_eq_abs]; linarith [abs_sub_abs_le_abs_sub (Real.log (W α z).toReal)
        (Real.log (W α 0).toReal)]
    exact Integrable.mono' (hlog0.abs.add (integrableOn_const (hs := by simp)))
      hm.aestronglyMeasurable hae
  obtain ⟨hb1, hchar⟩ := isBekolleBonamiB1_geomAvgWeight hK hW_meas hB1
    (diskArea_ae_ball.mono fun z hz ↦ hint_all z hz)
  refine ⟨hb1, hchar, mul_nonneg hL0 (by positivity),
    fun z hz ↦ geomAvgWeight_pos_and_lt_top W z, fun z hz ζ hζ ↦ ?_⟩
  rw [log_toReal_geomAvgWeight W hz.1, log_toReal_geomAvgWeight W hζ.1]
  have hlip : ∀ α ∈ Ico (0 : ℝ) 1,
      |Real.log (W α z).toReal - Real.log (W α ζ).toReal| ≤
        L * (1 + dyadicHyperbolicDist α z ζ) :=
    fun α hα ↦ (hosc α hα).2.2 z hz ζ hζ
  have havg := (integral_sub_le_of_dyadicHyperbolicDist
    (f := fun α w ↦ Real.log (W α w).toReal) hL0 hz.1 hζ.1
    (hint_all z hz.1) (hint_all ζ hζ.1) hlip).2
  simpa only [intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc] using havg

/-! ### Uniform finite interior top-half anchors for $\delta$-dense dyadic tiles -/

/-- Index set of `δ`-dense dyadic `1 / 2`-top halves relative to $\mathcal{D}(\alpha)$
meeting `Ω`. -/
@[expose]
def denseDyadicTiles (δ α : ℝ) (Ω : Set ℂ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.2 < 2 ^ p.1 ∧
    ENNReal.ofReal δ * diskArea (dyadicTopHalf α (1 / 2) p.1 p.2) ≤
      diskArea (dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω)}

lemma denseDyadicTiles_def (δ α : ℝ) (Ω : Set ℂ) :
    denseDyadicTiles δ α Ω = {p : ℕ × ℕ | p.2 < 2 ^ p.1 ∧
      ENNReal.ofReal δ * diskArea (dyadicTopHalf α (1 / 2) p.1 p.2) ≤
        diskArea (dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω)} := rfl

@[simp, grind =] lemma mem_denseDyadicTiles_iff {δ α : ℝ} {Ω : Set ℂ} {p : ℕ × ℕ} :
    p ∈ denseDyadicTiles δ α Ω ↔ p.2 < 2 ^ p.1 ∧
      ENNReal.ofReal δ * diskArea (dyadicTopHalf α (1 / 2) p.1 p.2) ≤
        diskArea (dyadicTopHalf α (1 / 2) p.1 p.2 ∩ Ω) := Iff.rfl

/-- Antitonicity of `denseDyadicTiles` in the density threshold `δ`. -/
lemma denseDyadicTiles_mono {δ₁ δ₂ α : ℝ} {Ω : Set ℂ} (hδ : δ₁ ≤ δ₂) :
    denseDyadicTiles δ₂ α Ω ⊆ denseDyadicTiles δ₁ α Ω :=
  fun _ ⟨hp1, hp2⟩ ↦ ⟨hp1, (mul_le_mul_left (ENNReal.ofReal_le_ofReal hδ) _).trans hp2⟩

/-- Union $\Omega_{\delta, \alpha}$ of all `δ`-dense dyadic `1 / 2`-top halves relative to
$\mathcal{D}(\alpha)$. -/
@[expose]
noncomputable def denseDyadicDomain (δ α : ℝ) (Ω : Set ℂ) : Set ℂ :=
  ⋃ p ∈ denseDyadicTiles δ α Ω, dyadicTopHalf α (1 / 2) p.1 p.2

lemma denseDyadicDomain_def (δ α : ℝ) (Ω : Set ℂ) :
    denseDyadicDomain δ α Ω =
      ⋃ p ∈ denseDyadicTiles δ α Ω, dyadicTopHalf α (1 / 2) p.1 p.2 := rfl

@[grind =] lemma mem_denseDyadicDomain_iff {δ α : ℝ} {Ω : Set ℂ} {z : ℂ} :
    z ∈ denseDyadicDomain δ α Ω ↔
      ∃ p ∈ denseDyadicTiles δ α Ω, z ∈ dyadicTopHalf α (1 / 2) p.1 p.2 := by
  simp [denseDyadicDomain_def]

/-- Antitonicity of `denseDyadicDomain` in the density threshold `δ`. -/
lemma denseDyadicDomain_mono {δ₁ δ₂ α : ℝ} {Ω : Set ℂ} (hδ : δ₁ ≤ δ₂) :
    denseDyadicDomain δ₂ α Ω ⊆ denseDyadicDomain δ₁ α Ω :=
  iUnion₂_subset fun _ hp ↦ Set.subset_biUnion_of_mem
    (u := fun p : ℕ × ℕ ↦ dyadicTopHalf α (1 / 2) p.1 p.2) (denseDyadicTiles_mono hδ hp)

/-- `denseDyadicDomain δ α Ω` is a union of dyadic top halves in $\mathcal{D}(\alpha)$. -/
lemma isUnionOfDyadicTopHalves_denseDyadicDomain (δ α : ℝ) (Ω : Set ℂ) :
    IsUnionOfDyadicTopHalves α (denseDyadicDomain δ α Ω) :=
  ⟨denseDyadicTiles δ α Ω, fun _ hp ↦ hp.1, rfl⟩

private noncomputable def dyadicTopHalfCenter (α : ℝ) (n k : ℕ) : ℂ :=
  ((1 - (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * I * ((α + ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ n : ℝ) : ℂ))

private lemma dyadicTopHalfCenter_mem {α : ℝ} {n k : ℕ} :
    dyadicTopHalfCenter α n k ∈ dyadicTopHalf α (1 / 2) n k := by
  have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hp1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hr_pos : 0 < 1 - (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n := by linarith
  have hexp : 2 * (Real.pi : ℂ) * I * ((α + ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ n : ℝ) : ℂ) =
      ((2 * Real.pi * (α + ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ n) : ℝ) : ℂ) * I := by
    push_cast; ring
  have hnorm : ‖dyadicTopHalfCenter α n k‖ = 1 - (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
    dsimp [dyadicTopHalfCenter]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hexp,
      norm_exp_ofReal_mul_I, mul_one]
  have harg : argProj (dyadicTopHalfCenter α n k) =
      Complex.exp (2 * Real.pi * I * (α + ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ n)) := by
    dsimp [dyadicTopHalfCenter]
    rw [argProj_mul_ofReal (Complex.exp_ne_zero _) hr_pos, hexp, argProj_exp_mul_I]
    congr 1; push_cast; ring
  rw [dyadicTopHalf_def, mem_carlesonTopHalf_iff, mem_ball_zero_iff, hnorm, harg]
  have hhalf : (1 / 2 : ℝ) / (2 : ℝ) ^ n < (2 : ℝ)⁻¹ ^ n := by
    rw [inv_pow, inv_eq_one_div]
    exact div_lt_div_of_pos_right (by norm_num : (1 / 2 : ℝ) < 1) (by positivity)
  have hsplit : ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ n =
      (k : ℝ) / (2 : ℝ) ^ n + (1 / 2 : ℝ) / (2 : ℝ) ^ n := by ring
  exact ⟨by linarith, mem_circleArc_iff.mpr ⟨α + ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ n,
    ⟨by linarith [hsplit, show (0 : ℝ) < (1 / 2 : ℝ) / (2 : ℝ) ^ n by positivity],
      by linarith⟩, by push_cast; ring⟩, by linarith, by linarith⟩

private lemma circleArc_subset_two_dyadicArcs {α a len : ℝ} {m : ℕ}
    (hlen : len ≤ (2 : ℝ)⁻¹ ^ m) :
    let j₀ := ⌊(a - α - ⌊a - α⌋) * (2 : ℝ) ^ m⌋₊
    circleArc a len ⊆ dyadicArc α m j₀ ∪ dyadicArc α m ((j₀ + 1) % 2 ^ m) := by
  intro j₀ ζ hζ; obtain ⟨t, ht, rfl⟩ := mem_circleArc_iff.mp hζ
  obtain ⟨hj₀_lt, hlo, hhi, _⟩ := floor_turn_idx_lt_and_mem α a m
  set q : ℤ := ⌊a - α⌋
  have hstep : α + (j₀ : ℝ) / (2 : ℝ) ^ m + (2 : ℝ)⁻¹ ^ m =
      α + ((j₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by push_cast; rw [inv_pow]; field_simp; ring
  by_cases hleft : t < α + ((j₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m + q
  · exact Or.inl (dyadicArc_def _ _ _ ▸ mem_circleArc_iff.mpr ⟨t - q,
      ⟨by linarith [ht.1], by linarith⟩, exp_two_pi_I_eq_iff.mpr ⟨q, by ring⟩⟩)
  · push Not at hleft
    rcases lt_or_eq_of_le (Nat.add_one_le_iff.mpr hj₀_lt) with hlt_pow | heq_pow
    · rw [Nat.mod_eq_of_lt hlt_pow]
      exact Or.inr (dyadicArc_def _ _ _ ▸ mem_circleArc_iff.mpr ⟨t - q,
        ⟨by linarith, by linarith [ht.2]⟩, exp_two_pi_I_eq_iff.mpr ⟨q, by ring⟩⟩)
    · have heq1 : ((j₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m = 1 := by
        rw [heq_pow]; push_cast; exact div_self (by positivity)
      rw [heq_pow, Nat.mod_self]
      exact Or.inr (dyadicArc_def _ _ _ ▸ mem_circleArc_iff.mpr ⟨t - (q + 1),
        ⟨by rw [Nat.cast_zero, zero_div]; linarith,
          by rw [Nat.cast_zero, zero_div]; linarith [ht.2]⟩,
        exp_two_pi_I_eq_iff.mpr ⟨q + 1, by push_cast; ring⟩⟩)

/-- **Uniform finite interior top-half anchor lemma**
(`\label{lem:dyadic-five-point-top-half-cover}`, `\label{thm:continuous-b1-extension}`): for every
`δ ≤ 1 / 18`, every `α : ℝ`, and every Carleson `1 / 2`-top half `carlesonTopHalf (1 / 2) a len`
(`0 < len ≤ 1`), there exists a finite set `F : Finset ℂ` with `F.card ≤ 5` (in fact `≤ 3`) and
`(F : Set ℂ) ⊆ ball 0 1`, independent of `Ω`, such that whenever
`carlesonTopHalf (1 / 2) a len ⊆ Ω`, some anchor `z ∈ F` belongs to `denseDyadicDomain δ α Ω`
and approximates every `ζ ∈ carlesonTopHalf (1 / 2) a len` within `9 + 18 * Real.pi` in
hyperbolic distance. -/
theorem exists_finite_topHalf_anchors_hitting_denseDyadicTiles {δ : ℝ} (hδ : δ ≤ 1 / 18)
    (α a : ℝ) {len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    ∃ F : Finset ℂ, F.card ≤ 5 ∧ (F : Set ℂ) ⊆ ball (0 : ℂ) 1 ∧
      ∀ Ω : Set ℂ, carlesonTopHalf (1 / 2) a len ⊆ Ω →
        ∃ z ∈ F, z ∈ denseDyadicDomain δ α Ω ∧
          ∀ ζ ∈ carlesonTopHalf (1 / 2) a len,
            TauCeti.hyperbolicDist z ζ ≤ 9 + 18 * Real.pi := by
  have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) < len :=
    (exists_pow_lt_of_lt_one hlen0 (by norm_num : (2 : ℝ)⁻¹ < 1)).imp fun m hm ↦
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ m)).trans_lt hm
  classical
  set m := Nat.find hex
  have hm_lo : (2 : ℝ)⁻¹ ^ (m + 1) < len := Nat.find_spec hex
  have hm_hi : len ≤ (2 : ℝ)⁻¹ ^ m := by
    rcases eq_or_ne m 0 with h0 | hpos
    · simpa [h0] using hlen1
    · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      simpa [hm'] using not_lt.mp (Nat.find_min hex (show m' < m by omega))
  set T := carlesonTopHalf (1 / 2) a len
  let j₀ := ⌊(a - α - ⌊a - α⌋) * (2 : ℝ) ^ m⌋₊
  let j₁ := (j₀ + 1) % 2 ^ m
  have hj₀_lt : j₀ < 2 ^ m := (floor_turn_idx_lt_and_mem α a m).1
  have hj₁_lt : j₁ < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  let j_star : ℕ :=
    if diskArea (T ∩ dyadicSquare α m j₁) ≤ diskArea (T ∩ dyadicSquare α m j₀) then j₀ else j₁
  have hj_star_lt : j_star < 2 ^ m := by dsimp [j_star]; split_ifs <;> assumption
  have hT_sub : T ⊆ dyadicSquare α m j₀ ∪ dyadicSquare α m j₁ := fun w hw ↦ by
    obtain ⟨hwb, hwa, _, hw2⟩ := mem_carlesonTopHalf_iff.mp hw
    rcases circleArc_subset_two_dyadicArcs hm_hi hwa with hL | hR
    · exact Or.inl ⟨hwb, hL, hw2.trans hm_hi⟩
    · exact Or.inr ⟨hwb, hR, hw2.trans hm_hi⟩
  have hT_area_pos : 0 < diskArea T := by
    rw [diskArea_carlesonTopHalf (by norm_num) (by norm_num) hlen0.le hlen1, ENNReal.ofReal_pos]
    have : len * ((1 - (1 - 1 / 2) * len) ^ 2 - (1 - len) ^ 2) = len ^ 2 * (1 - 3 / 4 * len) := by
      ring
    nlinarith [sq_pos_of_pos hlen0]
  have hT_half_le : diskArea T ≤ 2 * diskArea (T ∩ dyadicSquare α m j_star) := by
    have hsplit : diskArea T ≤ diskArea (T ∩ dyadicSquare α m j₀) +
        diskArea (T ∩ dyadicSquare α m j₁) :=
      (measure_mono fun w hw ↦ by
        rcases hT_sub hw with h | h <;> [exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩]).trans
        (measure_union_le _ _)
    dsimp [j_star]; split_ifs with hle
    · calc diskArea T
          ≤ diskArea (T ∩ dyadicSquare α m j₀) + diskArea (T ∩ dyadicSquare α m j₁) := hsplit
        _ ≤ diskArea (T ∩ dyadicSquare α m j₀) + diskArea (T ∩ dyadicSquare α m j₀) :=
            add_le_add le_rfl hle
        _ = 2 * diskArea (T ∩ dyadicSquare α m j₀) := (two_mul _).symm
    · have hle' := (not_le.mp hle).le
      calc diskArea T
          ≤ diskArea (T ∩ dyadicSquare α m j₀) + diskArea (T ∩ dyadicSquare α m j₁) := hsplit
        _ ≤ diskArea (T ∩ dyadicSquare α m j₁) + diskArea (T ∩ dyadicSquare α m j₁) :=
            add_le_add hle' le_rfl
        _ = 2 * diskArea (T ∩ dyadicSquare α m j₁) := (two_mul _).symm
  have hT_inter_pos : 0 < diskArea (T ∩ dyadicSquare α m j_star) := by
    by_contra! hle0
    have h0 : diskArea (T ∩ dyadicSquare α m j_star) = 0 := le_zero_iff.mp hle0
    rw [h0, mul_zero] at hT_half_le; exact hT_area_pos.not_ge hT_half_le
  have hT_ne : (T ∩ dyadicSquare α m j_star).Nonempty := by
    by_contra hmt; rw [Set.not_nonempty_iff_eq_empty.mp hmt, measure_empty] at hT_inter_pos
    exact lt_irrefl _ hT_inter_pos
  obtain ⟨w₀, hw₀_T, hw₀_sq⟩ := hT_ne
  let F : Finset ℂ := {dyadicTopHalfCenter α m j_star,
    dyadicTopHalfCenter α (m + 1) (2 * j_star),
    dyadicTopHalfCenter α (m + 1) (2 * j_star + 1)}
  refine ⟨F, (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))), ?_, ?_⟩
  · intro z hz; simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact (dyadicTopHalfCenter_mem).1
  · intro Ω hΩ
    have hcover : T ∩ dyadicSquare α m j_star ⊆
        dyadicTopHalf α (1 / 2) m j_star ∪
          dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star) ∪
          dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star + 1) := by
      intro w ⟨hwT, hwS⟩
      obtain ⟨hwb, _, hw1, _⟩ := mem_carlesonTopHalf_iff.mp hwT
      obtain ⟨_, hwa_dy, hw2⟩ := mem_carlesonSquare_iff.mp hwS
      by_cases hmid : (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ m < 1 - ‖w‖
      · exact Or.inl (Or.inl ⟨hwb, hwa_dy, hmid, hw2⟩)
      · push Not at hmid
        have hm2 : (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1) < 1 - ‖w‖ := by
          rw [show (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1) =
            (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1) by ring]
          linarith
        have hmid' : 1 - ‖w‖ ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by rw [pow_succ']; linarith
        rw [← dyadicArc_def] at hwa_dy
        rcases dyadicArc_eq_union_children α m j_star ▸ hwa_dy with hL | hR
        · exact Or.inl (Or.inr ⟨hwb, hL, hm2, hmid'⟩)
        · exact Or.inr ⟨hwb, hR, hm2, hmid'⟩
    have hsum_tile : diskArea (T ∩ dyadicSquare α m j_star) ≤
        diskArea (dyadicTopHalf α (1 / 2) m j_star ∩ Ω) +
        diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star) ∩ Ω) +
        diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star + 1) ∩ Ω) := by
      refine (measure_mono fun w hw ↦ ?_).trans
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      have hwΩ := hΩ hw.1
      rcases hcover hw with ((h1 | h2) | h3) <;>
        [exact Or.inl (Or.inl ⟨h1, hwΩ⟩); exact Or.inl (Or.inr ⟨h2, hwΩ⟩); exact Or.inr ⟨h3, hwΩ⟩]
    have h18_le : diskArea (dyadicTopHalf α (1 / 2) m j_star) +
        diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star)) +
        diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star + 1)) ≤
        18 * diskArea (T ∩ dyadicSquare α m j_star) := by
      set ℓ := (2 : ℝ)⁻¹ ^ m
      have hℓ_pos : 0 < ℓ := by positivity
      have hℓ1 : ℓ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have hℓ_next : (2 : ℝ)⁻¹ ^ (m + 1) = ℓ / 2 := by rw [pow_succ']; ring
      have ha1 : diskArea (dyadicTopHalf α (1 / 2) m j_star) =
          ENNReal.ofReal (ℓ ^ 2 * (1 - 3 / 4 * ℓ)) := by
        rw [dyadicTopHalf_def,
          diskArea_carlesonTopHalf (by norm_num) (by norm_num) hℓ_pos.le hℓ1]
        congr 1; ring
      have ha_child : ∀ k : ℕ, diskArea (dyadicTopHalf α (1 / 2) (m + 1) k) =
          ENNReal.ofReal ((ℓ / 2) ^ 2 * (1 - 3 / 8 * ℓ)) := fun k ↦ by
        rw [dyadicTopHalf_def, diskArea_carlesonTopHalf (by norm_num) (by norm_num)
          (by positivity) (pow_le_one₀ (by positivity) (by norm_num)), hℓ_next]
        congr 1; ring
      have hT_eq : diskArea T = ENNReal.ofReal (len ^ 2 * (1 - 3 / 4 * len)) := by
        rw [diskArea_carlesonTopHalf (by norm_num) (by norm_num) hlen0.le hlen1]
        congr 1; ring
      have hLHS_eq : diskArea (dyadicTopHalf α (1 / 2) m j_star) +
          diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star)) +
          diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star + 1)) =
          ENNReal.ofReal (ℓ ^ 2 * (3 / 2 - 15 / 16 * ℓ)) := by
        rw [ha1, ha_child _, ha_child _, ← ENNReal.ofReal_add (by nlinarith) (by nlinarith),
          ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
        congr 1; ring
      rw [hLHS_eq]
      rcases eq_or_ne m 0 with hm0 | hm_pos
      · have hℓ0 : ℓ = 1 := by simp [ℓ, hm0]
        have hj0 : j_star = 0 := by rw [hm0, pow_zero] at hj_star_lt; omega
        have hT0 : T ∩ dyadicSquare α m j_star = T := Set.inter_eq_left.mpr <| by
          rw [hm0, hj0, dyadicSquare_def, Nat.cast_zero, zero_div, add_zero, pow_zero,
            carlesonSquare_len_one]
          exact carlesonTopHalf_subset_carlesonSquare.trans carlesonSquare_subset_ball
        rw [hT0, hT_eq, show (18 : ℝ≥0∞) = ENNReal.ofReal 18 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlen_gt : (1 / 2 : ℝ) < len := by simpa [hm0] using hm_lo
        have hpoly : (5 / 32 : ℝ) ≤ len ^ 2 * (1 - 3 / 4 * len) := by
          have hfac_nn : 0 ≤ 3 / 16 + 5 / 8 * len * (1 - len) + 1 / 8 * (1 - len ^ 2) := by
            nlinarith
          have : len ^ 2 * (1 - 3 / 4 * len) - 5 / 32 =
              (len - 1 / 2) * (3 / 16 + 5 / 8 * len * (1 - len) + 1 / 8 * (1 - len ^ 2)) := by
            ring
          nlinarith [hfac_nn]
        nlinarith [hℓ0]
      · have hℓ_half : ℓ ≤ 1 / 2 := by
          obtain ⟨m', hm_succ⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos
          simpa [ℓ, hm_succ, pow_succ'] using mul_le_mul_of_nonneg_left
            (pow_le_one₀ (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
            (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        have hT_ge : ENNReal.ofReal (1 / 4 * ℓ ^ 2 * (1 - 3 / 8 * ℓ)) ≤
            2 * diskArea (T ∩ dyadicSquare α m j_star) := by
          refine (ENNReal.ofReal_le_ofReal ?_).trans (hT_eq ▸ hT_half_le)
          have hlo_half : ℓ / 2 < len := by linarith [hℓ_next]
          have hdiff : len ^ 2 * (1 - 3 / 4 * len) - (ℓ / 2) ^ 2 * (1 - 3 / 8 * ℓ) =
              (len - ℓ / 2) *
                ((len + ℓ / 2) - 3 / 4 * (len ^ 2 + len * (ℓ / 2) + (ℓ / 2) ^ 2)) := by ring
          have hquad : 3 / 4 * (len ^ 2 + len * (ℓ / 2) + (ℓ / 2) ^ 2) ≤ len + ℓ / 2 := by
            nlinarith [show len ≤ 1 / 2 by linarith, show ℓ / 2 ≤ 1 / 4 by linarith]
          nlinarith
        have h9_le : ENNReal.ofReal (ℓ ^ 2 * (3 / 2 - 15 / 16 * ℓ)) ≤
            9 * (2 * diskArea (T ∩ dyadicSquare α m j_star)) := by
          calc ENNReal.ofReal (ℓ ^ 2 * (3 / 2 - 15 / 16 * ℓ))
              ≤ ENNReal.ofReal (9 * (1 / 4 * ℓ ^ 2 * (1 - 3 / 8 * ℓ))) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hgap : 0 ≤ ℓ ^ 2 * (3 / 4 + 3 / 32 * ℓ) := by positivity
                linarith
            _ = 9 * ENNReal.ofReal (1 / 4 * ℓ ^ 2 * (1 - 3 / 8 * ℓ)) := by
                rw [show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num,
                  ← ENNReal.ofReal_mul (by norm_num)]
            _ ≤ 9 * (2 * diskArea (T ∩ dyadicSquare α m j_star)) :=
                mul_le_mul_right hT_ge 9
        simpa only [← mul_assoc, show (9 : ℝ≥0∞) * 2 = 18 by norm_num] using h9_le
    have hhit : (m, j_star) ∈ denseDyadicTiles (1 / 18) α Ω ∨
        (m + 1, 2 * j_star) ∈ denseDyadicTiles (1 / 18) α Ω ∨
        (m + 1, 2 * j_star + 1) ∈ denseDyadicTiles (1 / 18) α Ω := by
      by_contra hnone; push Not at hnone
      rcases hnone with ⟨h1, h2, h3⟩
      have hof18 : ENNReal.ofReal (1 / 18 : ℝ) = (1 / 18 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      have hlt1 : diskArea (dyadicTopHalf α (1 / 2) m j_star ∩ Ω) <
          (1 / 18 : ℝ≥0∞) * diskArea (dyadicTopHalf α (1 / 2) m j_star) :=
        lt_of_not_ge fun hle ↦ h1 ⟨hj_star_lt, hof18 ▸ hle⟩
      have hlt2 : diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star) ∩ Ω) <
          (1 / 18 : ℝ≥0∞) * diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star)) :=
        lt_of_not_ge fun hle ↦ h2 ⟨by rw [pow_succ']; omega, hof18 ▸ hle⟩
      have hlt3 : diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star + 1) ∩ Ω) <
          (1 / 18 : ℝ≥0∞) * diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star + 1)) :=
        lt_of_not_ge fun hle ↦ h3 ⟨by rw [pow_succ']; omega, hof18 ▸ hle⟩
      have h18_lt : 18 * diskArea (T ∩ dyadicSquare α m j_star) <
          18 * diskArea (T ∩ dyadicSquare α m j_star) :=
        calc 18 * diskArea (T ∩ dyadicSquare α m j_star)
            ≤ 18 * (diskArea (dyadicTopHalf α (1 / 2) m j_star ∩ Ω) +
                diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star) ∩ Ω) +
                diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star + 1) ∩ Ω)) :=
              mul_le_mul_right hsum_tile 18
          _ < 18 * ((1 / 18 : ℝ≥0∞) * diskArea (dyadicTopHalf α (1 / 2) m j_star) +
                (1 / 18 : ℝ≥0∞) * diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star)) +
                (1 / 18 : ℝ≥0∞) * diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star + 1))) :=
              ENNReal.mul_lt_mul_right (a := (18 : ℝ≥0∞)) (by norm_num) (by simp)
                (ENNReal.add_lt_add (ENNReal.add_lt_add hlt1 hlt2) hlt3)
          _ = diskArea (dyadicTopHalf α (1 / 2) m j_star) +
                diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star)) +
                diskArea (dyadicTopHalf α (1 / 2) (m + 1) (2 * j_star + 1)) := by
              simp_rw [mul_add, ← mul_assoc,
                show (18 : ℝ≥0∞) * (1 / 18 : ℝ≥0∞) = 1 from by
                  rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by simp)], one_mul]
          _ ≤ 18 * diskArea (T ∩ dyadicSquare α m j_star) := h18_le
      exact lt_irrefl _ h18_lt
    have hdist_of : ∀ {n k : ℕ}, (n = m ∧ k = j_star ∨
          n = m + 1 ∧ (k = 2 * j_star ∨ k = 2 * j_star + 1)) →
        ∀ ζ ∈ T,
          TauCeti.hyperbolicDist (dyadicTopHalfCenter α n k) ζ ≤ 9 + 18 * Real.pi := by
      intro n k hnk ζ hζ
      set z := dyadicTopHalfCenter α n k
      have hz_tile : z ∈ dyadicTopHalf α (1 / 2) n k := dyadicTopHalfCenter_mem
      have hz_sq : z ∈ dyadicSquare α m j_star := by
        rcases hnk with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
        · exact carlesonTopHalf_subset_carlesonSquare hz_tile
        · rw [show j_star = (2 * j_star) / 2 by omega]
          exact dyadicSquare_subset_parent α m (2 * j_star)
            (carlesonTopHalf_subset_carlesonSquare hz_tile)
        · rw [show j_star = (2 * j_star + 1) / 2 by omega]
          exact dyadicSquare_subset_parent α m (2 * j_star + 1)
            (carlesonTopHalf_subset_carlesonSquare hz_tile)
      obtain ⟨hzb, _, hz1, _⟩ := mem_carlesonTopHalf_iff.mp hz_tile
      obtain ⟨hζb, hζ_arc, hζ1, _⟩ := mem_carlesonTopHalf_iff.mp hζ
      have hzn := mem_ball_zero_iff.mp hzb; have hζn := mem_ball_zero_iff.mp hζb
      have hpow_hi : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ m := pow_le_pow_of_le_one
        (by positivity) (by norm_num) (by rcases hnk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
      have hpow_lo : (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ n := pow_le_pow_of_le_one
        (by positivity) (by norm_num) (by rcases hnk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
      have hm_lt_2len : (2 : ℝ)⁻¹ ^ m < 2 * len := by rw [pow_succ'] at hm_lo; linarith
      have harg_z : ‖argProj z - argProj ζ‖ ≤ 6 * Real.pi * len := by
        have h1 := norm_argProj_sub_le_of_mem_circleArc hz_sq.2.1 hw₀_sq.2.1
        have h2 := norm_argProj_sub_le_of_mem_circleArc
          (mem_carlesonTopHalf_iff.mp hw₀_T).2.1 hζ_arc
        have htri := norm_sub_le_norm_sub_add_norm_sub (argProj z) (argProj w₀) (argProj ζ)
        nlinarith [Real.pi_pos]
      have hz_rad_lo : len / 4 ≤ 1 - ‖z‖ := by
        have h21 : (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ 1 - ‖z‖ := hz1.le
        rw [show (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n = 1 / 2 * (2 : ℝ)⁻¹ ^ n by ring] at h21
        have : (2 : ℝ)⁻¹ ^ (m + 1) = 1 / 2 * (2 : ℝ)⁻¹ ^ m := by rw [pow_succ']; ring
        nlinarith
      have hz_rad_hi : 1 - ‖z‖ < 2 * len := by nlinarith
      have hdiff : ‖z - ζ‖ ≤ (3 + 6 * Real.pi) * len := by
        linarith [norm_sub_le_via_argProj hzn hζn]
      have hsqrt : len / 3 ≤ Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖ζ‖ ^ 2)) := by
        rw [← Real.sqrt_sq (show 0 ≤ len / 3 by positivity), sq]
        have h1z : len / 4 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
        have h1ζ : len / 2 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg len])
      exact (TauCeti.hyperbolicDist_le_div_sqrt hzn hζn).trans <|
        (div_le_div₀ (by positivity) hdiff (by positivity) hsqrt).trans_eq <| by
          field_simp [hlen0.ne']; ring
    rcases hhit with h1 | h2 | h3
    · exact ⟨dyadicTopHalfCenter α m j_star, by simp [F],
        denseDyadicDomain_mono hδ (mem_denseDyadicDomain_iff.mpr ⟨_, h1, dyadicTopHalfCenter_mem⟩),
        hdist_of (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨dyadicTopHalfCenter α (m + 1) (2 * j_star), by simp [F],
        denseDyadicDomain_mono hδ (mem_denseDyadicDomain_iff.mpr ⟨_, h2, dyadicTopHalfCenter_mem⟩),
        hdist_of (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
    · exact ⟨dyadicTopHalfCenter α (m + 1) (2 * j_star + 1), by simp [F],
        denseDyadicDomain_mono hδ (mem_denseDyadicDomain_iff.mpr ⟨_, h3, dyadicTopHalfCenter_mem⟩),
        hdist_of (Or.inr ⟨rfl, Or.inr rfl⟩)⟩

end PaperLib.Analysis.Complex.BekolleBonami
