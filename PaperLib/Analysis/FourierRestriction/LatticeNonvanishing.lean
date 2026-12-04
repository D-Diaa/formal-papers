module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young

/-!
# Evéquoz–Weth Lattice Non-Vanishing Lemma for Convolution Bilinear Forms

Lattice-covering non-vanishing estimates on `EuclideanSpace ℝ (Fin N)` showing that for `2 < p`
with Hölder conjugate `p' = p / (p - 1)` and any sequence `(v_n)` bounded in `L^{p'}(ℝ^N)` that
vanishes uniformly on balls of every fixed radius, the convolution quadratic form
`∫ conj(v_n) * (K ⋆ v_n)` tends to `0` whenever `K` is bounded and compactly supported, and more
generally whenever `K ∈ L^{p/2}(ℝ^N)`.

## Main declarations

* `MeasureTheory.tendsto_integral_conj_mul_conv_zero_of_vanishing`: Evéquoz–Weth `ℤ^N`
  lattice-covering lemma for bounded compactly supported convolution kernels.
* `MeasureTheory.tendsto_integral_conj_mul_conv_zero_of_memLp_of_vanishing`: extension to
  general kernels `K ∈ L^{p/2}(ℝ^N)` via truncation, dominated convergence, and Young's inequality.
* `MeasureTheory.not_tendsto_integral_conj_mul_conv_zero_of_nonvanishing`: sharpness witness
  showing that dropping the vanishing hypothesis fails for an indicator kernel and constant
  sequence in `L^{4/3}(ℝ)`.
* `MeasureTheory.tendsto_integral_conj_mul_conv_zero_spreading_witness`: active witness of a
  spreading sequence with constant positive `L^{4/3}(ℝ)` norm satisfying vanishing and zero limit.
-/

@[expose] public section

namespace MeasureTheory

open Filter Topology
open scoped Convolution ENNReal NNReal Pointwise

/-! ### Section 1: Lattice fundamental domain covering and Young/Hölder helpers -/

private lemma norm_le_sqrt_of_mem_fundamentalDomain {N : ℕ}
    {z : EuclideanSpace ℝ (Fin N)}
    (hz : z ∈ ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin N) ℝ).toBasis) :
    ‖z‖ ≤ Real.sqrt N := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin N, ‖z i‖ ^ 2
      ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have hi := (ZSpan.mem_fundamentalDomain _).1 hz i
        have hrepr : (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.repr z i = z i := rfl
        rw [hrepr] at hi; rw [Real.norm_of_nonneg hi.1]; nlinarith [hi.1, hi.2]
    _ = N := by simp

private lemma exists_tsum_setLIntegral_ball_lattice_le (N : ℕ) (ρ : ℝ) :
    ∃ K_ov : ℕ, ∀ (u : EuclideanSpace ℝ (Fin N) → ℝ≥0∞), AEMeasurable u volume →
      (∑' g : (Submodule.span ℤ
          (Set.range (EuclideanSpace.basisFun (Fin N) ℝ).toBasis)).toAddSubgroup,
        ∫⁻ x in Metric.ball (g : EuclideanSpace ℝ (Fin N)) ρ, u x ∂volume) ≤
      (K_ov : ℝ≥0∞) * ∫⁻ x, u x ∂volume := by
  set b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  set L_sub := Submodule.span ℤ (Set.range b)
  set L := L_sub.toAddSubgroup
  have : Countable L := inferInstanceAs (Countable L_sub)
  have hfin : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (max 0 ρ + Real.sqrt N) ∩
      (L_sub : Set (EuclideanSpace ℝ (Fin N)))).Finite :=
    ZSpan.setFinite_inter b Metric.isBounded_closedBall
  classical
  refine ⟨hfin.toFinset.card, fun u hu ↦ ?_⟩
  have hmeas_ind : ∀ g : L,
      Measurable ((Metric.ball (g : EuclideanSpace ℝ (Fin N)) ρ).indicator
        (1 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞)) :=
    fun g ↦ measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hpt_card : ∀ x : EuclideanSpace ℝ (Fin N),
      (∑' g : L, (Metric.ball (g : EuclideanSpace ℝ (Fin N)) ρ).indicator
        (1 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) x) ≤ (hfin.toFinset.card : ℝ≥0∞) := fun x ↦ by
    set g₀ : L := ZSpan.floor b x
    have hnorm_fract : ‖x - (g₀ : EuclideanSpace ℝ (Fin N))‖ ≤ Real.sqrt N :=
      norm_le_sqrt_of_mem_fundamentalDomain (ZSpan.fract_mem_fundamentalDomain b x)
    have hinj : Function.Injective (fun g : L ↦ (g : EuclideanSpace ℝ (Fin N)) - g₀) :=
      fun _ _ h ↦ Subtype.ext (sub_left_inj.1 h)
    set Sx : Finset L := hfin.toFinset.preimage (fun g : L ↦ (g : EuclideanSpace ℝ (Fin N)) - g₀)
      (hinj.injOn)
    have hsupp : ∀ g : L, g ∉ Sx →
        (Metric.ball (g : EuclideanSpace ℝ (Fin N)) ρ).indicator
          (1 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) x = 0 := by
      intro g hg
      refine Set.indicator_of_notMem (fun hx_ball ↦ hg ?_) _
      rw [Finset.mem_preimage, Set.Finite.mem_toFinset]
      refine ⟨Metric.mem_closedBall.2 ?_, (g - g₀).2⟩
      rw [dist_zero_right]
      have hxb : ‖x - (g : EuclideanSpace ℝ (Fin N))‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx_ball
      calc ‖(g : EuclideanSpace ℝ (Fin N)) - g₀‖
          = ‖(x - (g₀ : EuclideanSpace ℝ (Fin N))) - (x - (g : EuclideanSpace ℝ (Fin N)))‖ := by
            congr 1; abel
        _ ≤ ‖x - (g₀ : EuclideanSpace ℝ (Fin N))‖ + ‖x - (g : EuclideanSpace ℝ (Fin N))‖ :=
            norm_sub_le _ _
        _ ≤ Real.sqrt N + max 0 ρ := add_le_add hnorm_fract (hxb.le.trans (le_max_right _ _))
        _ = max 0 ρ + Real.sqrt N := add_comm _ _
    have hSx_card : Sx.card ≤ hfin.toFinset.card :=
      Finset.card_le_card_of_injOn (fun g : L ↦ (g : EuclideanSpace ℝ (Fin N)) - g₀)
        (fun g hg ↦ Finset.mem_coe.2 ((Finset.mem_preimage
          (f := fun g : L ↦ (g : EuclideanSpace ℝ (Fin N)) - g₀)).1 (Finset.mem_coe.1 hg)))
        hinj.injOn
    rw [tsum_eq_sum hsupp]
    calc ∑ g ∈ Sx, (Metric.ball (g : EuclideanSpace ℝ (Fin N)) ρ).indicator
            (1 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) x
        ≤ ∑ _g ∈ Sx, (1 : ℝ≥0∞) := Finset.sum_le_sum fun g _ ↦ Set.indicator_le_self' (by simp) x
      _ = (Sx.card : ℝ≥0∞) := by simp
      _ ≤ (hfin.toFinset.card : ℝ≥0∞) := by exact_mod_cast hSx_card
  calc (∑' g : L, ∫⁻ x in Metric.ball (g : EuclideanSpace ℝ (Fin N)) ρ, u x ∂volume)
      = ∑' g : L, ∫⁻ x, ((Metric.ball (g : EuclideanSpace ℝ (Fin N)) ρ).indicator
          (1 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) x) * u x ∂volume := tsum_congr fun g ↦ by
        rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
        exact lintegral_congr fun x ↦ by
          by_cases hx : x ∈ Metric.ball (g : EuclideanSpace ℝ (Fin N)) ρ <;> simp [hx]
    _ = ∫⁻ x, ∑' g : L, ((Metric.ball (g : EuclideanSpace ℝ (Fin N)) ρ).indicator
          (1 : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) x) * u x ∂volume :=
        (lintegral_tsum fun g ↦ (hmeas_ind g).aemeasurable.mul hu).symm
    _ ≤ ∫⁻ x, (hfin.toFinset.card : ℝ≥0∞) * u x ∂volume := lintegral_mono fun x ↦ by
        rw [ENNReal.tsum_mul_right]; exact mul_le_mul_of_nonneg_right (hpt_card x) bot_le
    _ = (hfin.toFinset.card : ℝ≥0∞) * ∫⁻ x, u x ∂volume := lintegral_const_mul'' _ hu

private lemma enorm_mul_real_complex_le_one : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)

private lemma memLp_of_bdd_closedBall {N : ℕ} {K : EuclideanSpace ℝ (Fin N) → ℂ}
    (hK_meas : AEStronglyMeasurable K volume) {M R : ℝ}
    (hK_bdd : ∀ x, ‖K x‖ ≤ M) (hK_supp : ∀ x, R < ‖x‖ → K x = 0)
    (r : ℝ≥0∞) : MemLp K r volume := by
  set s : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall 0 (max 0 R)
  have hK_ind : s.indicator K = K := funext fun x ↦ by
    by_cases hx : x ∈ s
    · simp [hx]
    · rw [Set.indicator_of_notMem hx]
      have hgt : max 0 R < ‖x‖ := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hx
      exact (hK_supp x ((le_max_right 0 R).trans_lt hgt)).symm
  have htop_le : eLpNorm K ∞ (volume.restrict s) ≤ ENNReal.ofReal (max 0 M) := by
    rw [eLpNorm_exponent_top hK_meas.restrict]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦ (hK_bdd x).trans (le_max_right _ _))
  rw [memLp_iff]
  calc eLpNorm K r volume
      = eLpNorm K r (volume.restrict s) := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet,
          hK_ind]
    _ ≤ eLpNorm K ∞ (volume.restrict s) *
          (volume.restrict s Set.univ) ^ (1 / r.toReal - 1 / (∞ : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top hK_meas.restrict
    _ < ∞ := by
        rw [Measure.restrict_apply_univ, ENNReal.toReal_top, div_zero, sub_zero, one_div,
          ← ENNReal.toReal_inv]
        exact ENNReal.mul_lt_top (htop_le.trans_lt ENNReal.ofReal_lt_top)
          (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg measure_closedBall_lt_top.ne)

private lemma young_exponents_half {p : ℝ} (hp : 2 < p) :
    1 ≤ ENNReal.ofReal (p / 2) ∧
    1 ≤ ENNReal.ofReal (p / (p - 1)) ∧
    (ENNReal.ofReal (p / 2))⁻¹ + (ENNReal.ofReal (p / (p - 1)))⁻¹ =
      1 + (ENNReal.ofReal p)⁻¹ ∧
    (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) := by
  have hp_pos : 0 < p := by linarith
  have hp'_pos : 0 < p / (p - 1) := div_pos hp_pos (by linarith)
  have hr_pos : 0 < p / 2 := by positivity
  refine ⟨ENNReal.one_le_ofReal.2 (by linarith),
    ENNReal.one_le_ofReal.2 (by rw [one_le_div (by linarith)]; linarith), ?_, ?_⟩
  · rw [← ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_inv_of_pos hp'_pos,
      ← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    congr 1; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring
  · refine ENNReal.holderConjugate_iff.2 ?_
    rw [← ENNReal.ofReal_inv_of_pos hp'_pos, ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
    congr 1; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring

private lemma tendsto_integral_conj_mul_conv_zero_of_nonpos_bound {N : ℕ} {p : ℝ} (hp : 2 < p)
    {K : EuclideanSpace ℝ (Fin N) → ℂ} {v : ℕ → EuclideanSpace ℝ (Fin N) → ℂ} {B : ℝ}
    (hB : B ≤ 0)
    (hv_bdd : ∀ n, eLpNorm (v n) (ENNReal.ofReal (p / (p - 1))) volume ≤ ENNReal.ofReal B) :
    Tendsto (fun n ↦ ∫ x, starRingEnd ℂ (v n x) *
      (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x) atTop (𝓝 0) := by
  have hp'_pos : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  refine tendsto_const_nhds.congr fun n ↦ ?_
  have hle0 : eLpNorm (v n) (ENNReal.ofReal (p / (p - 1))) volume = 0 :=
    le_antisymm ((hv_bdd n).trans (by rw [ENNReal.ofReal_eq_zero.2 hB])) bot_le
  have hv0 : v n =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hp'_pos).ne').1 hle0
  have hconv0 : K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n = 0 := by
    rw [convolution_congr (ContinuousLinearMap.mul ℝ ℂ) EventuallyEq.rfl hv0]; simp
  simp [hconv0]

private lemma ae_convolutionExistsAt_of_memLp_half {N : ℕ} {p : ℝ} (hp : 2 < p)
    {K g : EuclideanSpace ℝ (Fin N) → ℂ}
    (hK : MemLp K (ENNReal.ofReal (p / 2)) volume)
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) volume) :
    ∀ᵐ x ∂volume, ConvolutionExistsAt K g x (ContinuousLinearMap.mul ℝ ℂ) volume := by
  obtain ⟨hr1, hp'1, hrp, _⟩ := young_exponents_half hp
  have hp_pos : 0 < p := by linarith
  set lconv := (fun t ↦ ‖K t‖ₑ) ⋆ₗ[volume] (fun t ↦ ‖g t‖ₑ)
  have hlconv_lt : eLpNorm lconv (ENNReal.ofReal p) volume < ∞ := by
    calc eLpNorm lconv (ENNReal.ofReal p) volume
        ≤ eLpNorm (fun t ↦ ‖K t‖ₑ) (ENNReal.ofReal (p / 2)) volume *
            eLpNorm (fun t ↦ ‖g t‖ₑ) (ENNReal.ofReal (p / (p - 1))) volume :=
          eLpNorm_lconvolution_le hr1 hp'1 hrp
            hK.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm
      _ = eLpNorm K (ENNReal.ofReal (p / 2)) volume *
            eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume := by
          rw [eLpNorm_eNorm K hK.aestronglyMeasurable, eLpNorm_eNorm g hg.aestronglyMeasurable]
      _ < ∞ := ENNReal.mul_lt_top hK.eLpNorm_lt_top hg.eLpNorm_lt_top
  have hlconv_meas : AEMeasurable lconv volume :=
    aemeasurable_lconvolution hK.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp_pos).ne'
      ENNReal.ofReal_ne_top hlconv_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le] at hlconv_lt
  simp only [eNorm_eq_self] at hlconv_lt
  have hlint_lt : ∫⁻ x, lconv x ^ p ∂volume < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hp_pos)] at hlconv_lt
    exact lt_irrefl _ hlconv_lt
  filter_upwards [ae_lt_top' (hlconv_meas.pow_const p) hlint_lt.ne] with x hx
  have hx_lt : lconv x < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hx
    exact lt_irrefl _ hx
  refine ⟨(hK.aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_measurePreserving
    (volume.measurePreserving_sub_left x))), ?_⟩
  change ∫⁻ t, ‖K t * g (x - t)‖ₑ ∂volume < ∞
  refine lt_of_eq_of_lt ?_ hx_lt
  dsimp only [lconv]; rw [lconvolution_def]
  exact lintegral_congr fun t ↦ by rw [eNorm_mul, neg_add_eq_sub]

private lemma lintegral_enorm_conj_mul_conv_le {N : ℕ} {p : ℝ} (hp : 2 < p)
    {K g : EuclideanSpace ℝ (Fin N) → ℂ}
    (hK : AEStronglyMeasurable K volume) (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x, ‖starRingEnd ℂ (g x) * (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) x‖ₑ ∂volume ≤
      eLpNorm K (ENNReal.ofReal (p / 2)) volume *
        eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume ^ 2 := by
  obtain ⟨hr1, hp'1, hrp, _⟩ := young_exponents_half hp
  have hprod_meas : AEStronglyMeasurable (fun x ↦ starRingEnd ℂ (g x) *
      (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) x) volume :=
    (continuous_star.comp_aestronglyMeasurable hg).mul
      (hK.convolution (ContinuousLinearMap.mul ℝ ℂ) hg)
  have hconv_le : eLpNorm (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) (ENNReal.ofReal p) volume ≤
      eLpNorm K (ENNReal.ofReal (p / 2)) volume *
        eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume := by
    calc eLpNorm (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) (ENNReal.ofReal p) volume
        ≤ ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ * eLpNorm K (ENNReal.ofReal (p / 2)) volume *
            eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume :=
          eLpNorm_convolution_le_of_inv_add_inv_eq (ContinuousLinearMap.mul ℝ ℂ) hr1 hp'1 hrp hK hg
      _ ≤ 1 * eLpNorm K (ENNReal.ofReal (p / 2)) volume *
            eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume := by
          gcongr; exact enorm_mul_real_complex_le_one
      _ = _ := by rw [one_mul]
  calc ∫⁻ x, ‖starRingEnd ℂ (g x) * (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) x‖ₑ ∂volume
      = eLpNorm (fun x ↦ starRingEnd ℂ (g x) *
          (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) x) 1 volume :=
        (eLpNorm_one_eq_lintegral_eNorm hprod_meas).symm
    _ ≤ (1 : ℝ≥0) * eLpNorm (fun x ↦ starRingEnd ℂ (g x)) (ENNReal.ofReal (p / (p - 1))) volume *
          eLpNorm (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) (ENNReal.ofReal p) volume :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (· * ·) 1 continuous_mul
          (ae_of_all _ fun x ↦ by simp) zero_lt_one
    _ = eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume *
          eLpNorm (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) (ENNReal.ofReal p) volume := by
        rw [ENNReal.coe_one, one_mul,
          show (fun x ↦ starRingEnd ℂ (g x)) = star g from rfl, eLpNorm_star]
    _ ≤ eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume *
          (eLpNorm K (ENNReal.ofReal (p / 2)) volume *
            eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :=
        mul_le_mul_of_nonneg_left hconv_le bot_le
    _ = eLpNorm K (ENNReal.ofReal (p / 2)) volume *
          eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume ^ 2 := by ring

/-! ### Section 2: Evéquoz–Weth lattice non-vanishing theorems -/

/-- **Evéquoz–Weth Lattice Non-Vanishing Lemma**: for any dimension `N : ℕ`, `2 < p < ∞`,
`p' = p / (p - 1)`, any bounded compactly supported measurable kernel
`K : EuclideanSpace ℝ (Fin N) → ℂ`, and any sequence `(v_n)` bounded in `L^{p'}(ℝ^N)` satisfying
`⨆ y, ∫ x in Metric.ball y ρ, ‖v n x‖ ^ p' → 0` for every `ρ > 0`, we have
`∫ x, starRingEnd ℂ (v n x) * (K ⋆ v n) x → 0` as `n → ∞`. -/
theorem tendsto_integral_conj_mul_conv_zero_of_vanishing {N : ℕ}
    {p : ℝ} (hp : 2 < p)
    {K : EuclideanSpace ℝ (Fin N) → ℂ} (hK_meas : AEStronglyMeasurable K volume)
    {M R : ℝ} (hK_bdd : ∀ x, ‖K x‖ ≤ M) (hK_supp : ∀ x, R < ‖x‖ → K x = 0)
    {v : ℕ → EuclideanSpace ℝ (Fin N) → ℂ}
    {B : ℝ} (hv_bdd : ∀ n, eLpNorm (v n) (ENNReal.ofReal (p / (p - 1))) volume ≤ ENNReal.ofReal B)
    (hvan : ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun n ↦ ⨆ y : EuclideanSpace ℝ (Fin N),
        ∫ x in Metric.ball y ρ, ‖v n x‖ ^ (p / (p - 1))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, starRingEnd ℂ (v n x) *
      (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x) atTop (𝓝 0) := by
  by_cases hB_pos : B ≤ 0
  · exact tendsto_integral_conj_mul_conv_zero_of_nonpos_bound hp hB_pos hv_bdd
  push Not at hB_pos
  set p' : ℝ := p / (p - 1)
  have hp'_gt1 : 1 < p' := by dsimp [p']; rw [one_lt_div (by linarith)]; linarith
  have hp'_lt2 : p' < 2 := by dsimp [p']; rw [div_lt_iff₀ (by linarith)]; linarith
  have hp'_pos : 0 < p' := by linarith
  set pq_p' : ℝ≥0∞ := ENNReal.ofReal p'
  set pq_r : ℝ≥0∞ := ENNReal.ofReal (p / 2)
  have hv_mem : ∀ n, MemLp (v n) pq_p' volume := fun n ↦ (hv_bdd n).trans_lt ENNReal.ofReal_lt_top
  have hv_meas : ∀ n, AEStronglyMeasurable (v n) volume := fun n ↦ (hv_mem n).aestronglyMeasurable
  set R' : ℝ := max 0 R
  have hK_supp' : ∀ x, R' < ‖x‖ → K x = 0 :=
    fun x hx ↦ hK_supp x ((le_max_right 0 R).trans_lt hx)
  have hK_mem : MemLp K pq_r volume := memLp_of_bdd_closedBall hK_meas hK_bdd hK_supp pq_r
  set CK : ℝ := max 1 (eLpNorm K pq_r volume).toReal
  have hCK_pos : 0 < CK := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_norm_le : eLpNorm K pq_r volume ≤ ENNReal.ofReal CK := by
    rw [← ENNReal.ofReal_toReal hK_mem.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  set b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  set F := ZSpan.fundamentalDomain b
  set L_sub := Submodule.span ℤ (Set.range b)
  set L := L_sub.toAddSubgroup
  have : Countable L := inferInstanceAs (Countable L_sub)
  have hfund : IsAddFundamentalDomain L F volume := ZSpan.isAddFundamentalDomain' b volume
  set r₁ : ℝ := Real.sqrt N + 1
  set r₂ : ℝ := r₁ + R'
  have hr₂_pos : 0 < r₂ := by
    dsimp [r₂, r₁, R']; linarith [Real.sqrt_nonneg (N : ℝ), le_max_left (0 : ℝ) R]
  obtain ⟨K_ov, h_ov⟩ := exists_tsum_setLIntegral_ball_lattice_le N r₂
  set S : ℕ → ℝ := fun n ↦ ⨆ y : EuclideanSpace ℝ (Fin N),
    ∫ x in Metric.ball y r₂, ‖v n x‖ ^ p'
  have hint_vn : ∀ n, Integrable (fun x ↦ ‖v n x‖ ^ p') volume := fun n ↦ by
    simpa [pq_p', ENNReal.toReal_ofReal hp'_pos.le] using
      (hv_mem n).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp'_pos).ne' ENNReal.ofReal_ne_top
  have hbdd_above : ∀ n, BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin N) ↦
      ∫ x in Metric.ball y r₂, ‖v n x‖ ^ p') := fun n ↦
    ⟨∫ x, ‖v n x‖ ^ p', Set.forall_mem_range.2 fun y ↦
      setIntegral_le_integral (hint_vn n)
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)⟩
  have hS_nn : ∀ n, 0 ≤ S n := fun n ↦
    le_ciSup_of_le (hbdd_above n) 0 (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have htotal_p' : ∀ n, ∫⁻ x, ‖v n x‖ₑ ^ p' ∂volume ≤ ENNReal.ofReal (B ^ p') := fun n ↦ by
    have hle := ENNReal.rpow_le_rpow (hv_bdd n) hp'_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp'_pos).ne'
      ENNReal.ofReal_ne_top (hv_meas n), ENNReal.toReal_ofReal hp'_pos.le, one_div,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ hp'_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hB_pos.le hp'_pos.le] at hle
    exact hle
  set γ : ℝ := 2 / p' - 1
  have hγ_pos : 0 < γ := by dsimp [γ]; rw [sub_pos, lt_div_iff₀ hp'_pos]; linarith
  have hn_bound : ∀ n, ‖∫ x, starRingEnd ℂ (v n x) *
      (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x‖ ≤
      CK * K_ov * B ^ p' * (S n) ^ γ := fun n ↦ by
    have cell_le : ∀ g : L,
        ∫⁻ x in (g +ᵥ F), ‖starRingEnd ℂ (v n x) *
          (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x‖ₑ ∂volume ≤
        ENNReal.ofReal (CK * (S n) ^ γ) *
          ∫⁻ x in Metric.ball (g : EuclideanSpace ℝ (Fin N)) r₂,
            ‖v n x‖ₑ ^ p' ∂volume := fun g ↦ by
      set wg := (Metric.ball (g : EuclideanSpace ℝ (Fin N)) r₂).indicator (v n)
      have hwg_meas : AEStronglyMeasurable wg volume :=
        (hv_meas n).indicator Metric.isOpen_ball.measurableSet
      have hx_in_r₁ : ∀ x ∈ g +ᵥ F, x ∈ Metric.ball (g : EuclideanSpace ℝ (Fin N)) r₁ := by
        rintro x ⟨z, hz, rfl⟩
        dsimp only
        rw [show g +ᵥ z = (g : EuclideanSpace ℝ (Fin N)) + z from rfl, Metric.mem_ball,
          dist_self_add_left]
        exact (norm_le_sqrt_of_mem_fundamentalDomain hz).trans_lt (by dsimp [r₁]; linarith)
      have hx_in_r₂ : ∀ x ∈ g +ᵥ F, x ∈ Metric.ball (g : EuclideanSpace ℝ (Fin N)) r₂ :=
        fun x hx ↦ Metric.ball_subset_ball (by dsimp [r₂, R']; linarith [le_max_left (0 : ℝ) R])
          (hx_in_r₁ x hx)
      have hconv_loc : ∀ x ∈ g +ᵥ F,
          (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x =
            (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] wg) x := fun x hx ↦ by
        refine (convolution_indicator_eq_of_forall_sub_mem (ContinuousLinearMap.mul ℝ ℂ)
          fun t ht ↦ ?_).symm
        have ht_le : ‖t‖ ≤ R' := le_of_not_gt fun hgt ↦ ht (hK_supp' t hgt)
        have hxb : ‖x - (g : EuclideanSpace ℝ (Fin N))‖ < r₁ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hx_in_r₁ x hx
        rw [Metric.mem_ball, dist_eq_norm, show x - t - (g : EuclideanSpace ℝ (Fin N)) =
          (x - (g : EuclideanSpace ℝ (Fin N))) - t by abel]
        exact (norm_sub_le _ _).trans_lt (by dsimp [r₂]; linarith)
      have hcell_holder : ∫⁻ x in (g +ᵥ F), ‖starRingEnd ℂ (v n x) *
          (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x‖ₑ ∂volume ≤
          ENNReal.ofReal CK * eLpNorm wg pq_p' volume ^ 2 := by
        calc ∫⁻ x in (g +ᵥ F), ‖starRingEnd ℂ (v n x) *
                (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x‖ₑ ∂volume
            = ∫⁻ x, (g +ᵥ F).indicator (fun x ↦ ‖starRingEnd ℂ (v n x) *
                (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x‖ₑ) x ∂volume :=
              (lintegral_indicator₀ (hfund.nullMeasurableSet_vadd g) _).symm
          _ ≤ ∫⁻ x, ‖starRingEnd ℂ (wg x) *
                (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] wg) x‖ₑ ∂volume :=
              lintegral_mono fun x ↦ by
                by_cases hx : x ∈ g +ᵥ F
                · rw [Set.indicator_of_mem hx, hconv_loc x hx,
                    show wg x = v n x from Set.indicator_of_mem (hx_in_r₂ x hx) (v n)]
                · simp [hx]
          _ ≤ eLpNorm K pq_r volume * eLpNorm wg pq_p' volume ^ 2 :=
              lintegral_enorm_conj_mul_conv_le hp hK_meas hwg_meas
          _ ≤ ENNReal.ofReal CK * eLpNorm wg pq_p' volume ^ 2 :=
              mul_le_mul_of_nonneg_right hK_norm_le bot_le
      set Ig_e : ℝ≥0∞ :=
        ∫⁻ x in Metric.ball (g : EuclideanSpace ℝ (Fin N)) r₂, ‖v n x‖ₑ ^ p' ∂volume
      set Ig_r : ℝ :=
        ∫ x in Metric.ball (g : EuclideanSpace ℝ (Fin N)) r₂, ‖v n x‖ ^ p' ∂volume
      have hIg_nn : 0 ≤ Ig_r := integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
      have hIg_le_S : Ig_r ≤ S n := le_ciSup (hbdd_above n) g
      have hIg_eq : Ig_e = ENNReal.ofReal Ig_r := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint_vn n).integrableOn
          (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        exact lintegral_congr fun x ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'_pos.le]
      have hwg_norm : eLpNorm wg pq_p' volume = Ig_e ^ (1 / p') := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict Metric.isOpen_ball.nullMeasurableSet,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp'_pos).ne'
            ENNReal.ofReal_ne_top (hv_meas n).restrict,
          ENNReal.toReal_ofReal hp'_pos.le]
      rw [hwg_norm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hIg_eq] at hcell_holder
      refine hcell_holder.trans ?_
      rw [hIg_eq, ENNReal.ofReal_rpow_of_nonneg hIg_nn (by positivity),
        ← ENNReal.ofReal_mul hCK_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg hCK_pos.le (Real.rpow_nonneg (hS_nn n) _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_split : Ig_r ^ (1 / p' * (2 : ℕ)) = Ig_r ^ γ * Ig_r := by
        rcases eq_or_lt_of_le hIg_nn with hIg0 | hIg_pos
        · rw [← hIg0, Real.zero_rpow (by positivity), mul_zero]
        · rw [← Real.rpow_add_one hIg_pos.ne']; congr 1; dsimp [γ]; ring
      rw [hpow_split, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hIg_nn hIg_le_S hγ_pos.le) hIg_nn)
        hCK_pos.le
    have htotal_enorm : ‖∫ x, starRingEnd ℂ (v n x) *
        (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x‖ₑ ≤
        ENNReal.ofReal (CK * K_ov * B ^ p' * (S n) ^ γ) := by
      calc ‖∫ x, starRingEnd ℂ (v n x) *
              (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x‖ₑ
          ≤ ∫⁻ x, ‖starRingEnd ℂ (v n x) *
              (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x‖ₑ ∂volume :=
            eNorm_integral_le_lintegral_eNorm _
        _ = ∑' g : L, ∫⁻ x in (g +ᵥ F), ‖starRingEnd ℂ (v n x) *
              (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x‖ₑ ∂volume :=
            hfund.lintegral_eq_tsum _
        _ ≤ ∑' g : L, ENNReal.ofReal (CK * (S n) ^ γ) *
              ∫⁻ x in Metric.ball (g : EuclideanSpace ℝ (Fin N)) r₂, ‖v n x‖ₑ ^ p' ∂volume :=
            tsum_le_tsum cell_le
        _ = ENNReal.ofReal (CK * (S n) ^ γ) *
              ∑' g : L, ∫⁻ x in Metric.ball (g : EuclideanSpace ℝ (Fin N)) r₂,
                ‖v n x‖ₑ ^ p' ∂volume := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (CK * (S n) ^ γ) *
              ((K_ov : ℝ≥0∞) * ∫⁻ x, ‖v n x‖ₑ ^ p' ∂volume) :=
            mul_le_mul_of_nonneg_left (h_ov _ ((hv_meas n).eNorm.pow_const p')) bot_le
        _ ≤ ENNReal.ofReal (CK * (S n) ^ γ) *
              ((K_ov : ℝ≥0∞) * ENNReal.ofReal (B ^ p')) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (htotal_p' n) bot_le) bot_le
        _ = ENNReal.ofReal (CK * K_ov * B ^ p' * (S n) ^ γ) := by
            rw [← ENNReal.ofReal_natCast K_ov, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_mul (mul_nonneg hCK_pos.le (Real.rpow_nonneg (hS_nn n) _))]
            congr 1; ring
    rw [← ofReal_norm] at htotal_enorm
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (mul_nonneg (mul_nonneg hCK_pos.le (Nat.cast_nonneg _)) (Real.rpow_nonneg hB_pos.le _))
      (Real.rpow_nonneg (hS_nn n) _))).1 htotal_enorm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrhs_zero : Tendsto (fun n ↦ CK * K_ov * B ^ p' * (S n) ^ γ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((hvan r₂ hr₂_pos).rpow_const_nhds_zero hγ_pos).const_mul
      (CK * K_ov * B ^ p')
  exact squeeze_zero (fun n ↦ norm_nonneg _) hn_bound hrhs_zero

/-- **`L^{p/2}`-kernel Evéquoz–Weth Non-Vanishing Corollary**: for any dimension `N : ℕ`,
`2 < p < ∞`, `p' = p / (p - 1)`, any kernel `K ∈ L^{p/2}(ℝ^N)`, and any sequence `(v_n)` bounded
in `L^{p'}(ℝ^N)` satisfying `⨆ y, ∫ x in Metric.ball y ρ, ‖v n x‖ ^ p' → 0` for every `ρ > 0`,
we have `∫ x, starRingEnd ℂ (v n x) * (K ⋆ v n) x → 0` as `n → ∞`. -/
theorem tendsto_integral_conj_mul_conv_zero_of_memLp_of_vanishing {N : ℕ}
    {p : ℝ} (hp : 2 < p)
    {K : EuclideanSpace ℝ (Fin N) → ℂ} (hK : MemLp K (ENNReal.ofReal (p / 2)) volume)
    {v : ℕ → EuclideanSpace ℝ (Fin N) → ℂ}
    {B : ℝ} (hv_bdd : ∀ n, eLpNorm (v n) (ENNReal.ofReal (p / (p - 1))) volume ≤ ENNReal.ofReal B)
    (hvan : ∀ ρ : ℝ, 0 < ρ →
      Tendsto (fun n ↦ ⨆ y : EuclideanSpace ℝ (Fin N),
        ∫ x in Metric.ball y ρ, ‖v n x‖ ^ (p / (p - 1))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, starRingEnd ℂ (v n x) *
      (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x) atTop (𝓝 0) := by
  by_cases hB_pos : B ≤ 0
  · exact tendsto_integral_conj_mul_conv_zero_of_nonpos_bound hp hB_pos hv_bdd
  push Not at hB_pos
  have hr_pos : 0 < p / 2 := by positivity
  set pq_r : ℝ≥0∞ := ENNReal.ofReal (p / 2)
  set pq_p' : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
  set K₀ := hK.aestronglyMeasurable.mk K
  have hK_eq : K =ᵐ[volume] K₀ := hK.aestronglyMeasurable.ae_eq_mk
  have hK₀_meas : Measurable K₀ := hK.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hK₀_mem : MemLp K₀ pq_r volume := hK.ae_eq hK_eq
  simp_rw [convolution_congr (ContinuousLinearMap.mul ℝ ℂ) hK_eq EventuallyEq.rfl]
  set Sm : ℕ → Set (EuclideanSpace ℝ (Fin N)) :=
    fun m ↦ Metric.closedBall 0 (m : ℝ) ∩ {x | ‖K₀ x‖ ≤ (m : ℝ)}
  have hSm_meas : ∀ m, MeasurableSet (Sm m) := fun m ↦
    measurableSet_closedBall.inter (measurableSet_le hK₀_meas.norm measurable_const)
  set Km : ℕ → EuclideanSpace ℝ (Fin N) → ℂ := fun m ↦ (Sm m).indicator K₀
  have hKm_meas_m : ∀ m, Measurable (Km m) := fun m ↦ hK₀_meas.indicator (hSm_meas m)
  have hKm_meas : ∀ m, AEStronglyMeasurable (Km m) volume := fun m ↦
    (hKm_meas_m m).aestronglyMeasurable
  have hKm_bdd : ∀ (m : ℕ) x, ‖Km m x‖ ≤ (m : ℝ) := fun m x ↦ by
    dsimp only [Km]
    by_cases hx : x ∈ Sm m
    · rw [Set.indicator_of_mem hx]; exact hx.2
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact Nat.cast_nonneg m
  have hKm_supp : ∀ (m : ℕ) x, (m : ℝ) < ‖x‖ → Km m x = 0 := fun m x hx ↦
    Set.indicator_of_notMem
      (fun hm ↦ not_lt_of_ge (by simpa [Metric.mem_closedBall] using hm.1) hx) K₀
  have hdiff_le : ∀ m x, ‖(K₀ - Km m) x‖ ≤ ‖K₀ x‖ := fun m x ↦ by
    by_cases hx : x ∈ Sm m <;> simp [Km, hx]
  have hdiff_mem : ∀ m, MemLp (K₀ - Km m) pq_r volume := fun m ↦
    hK₀_mem.mono (hK₀_meas.aestronglyMeasurable.sub (hKm_meas m)) (ae_of_all _ (hdiff_le m))
  have hKm_mem : ∀ m, MemLp (Km m) pq_r volume := fun m ↦
    memLp_of_bdd_closedBall (hKm_meas m) (hKm_bdd m) (hKm_supp m) pq_r
  have hlint_K₀_ne_top : ∫⁻ x, ‖K₀ x‖ₑ ^ (p / 2) ∂volume ≠ ∞ := by
    have hlt := hK₀_mem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr_pos).ne'
      ENNReal.ofReal_ne_top hK₀_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr_pos.le] at hlt
    intro htop; rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hr_pos)] at hlt
    exact lt_irrefl _ hlt
  have hdiff_tendsto : Tendsto (fun m ↦ (eLpNorm (K₀ - Km m) pq_r volume).toReal) atTop (𝓝 0) := by
    have hlint_tendsto : Tendsto (fun m ↦ ∫⁻ x, ‖(K₀ - Km m) x‖ₑ ^ (p / 2) ∂volume)
        atTop (𝓝 0) := by
      have hzero : (0 : ℝ≥0∞) = ∫⁻ _ : EuclideanSpace ℝ (Fin N), (0 : ℝ≥0∞) ∂volume := by simp
      rw [hzero]
      refine tendsto_lintegral_of_dominated_convergence (fun x ↦ ‖K₀ x‖ₑ ^ (p / 2))
        (fun m ↦ (hK₀_meas.sub (hKm_meas_m m)).eNorm.pow_const (p / 2))
        (fun m ↦ ae_of_all _ fun x ↦ ENNReal.rpow_le_rpow
          (x := ‖(K₀ - Km m) x‖ₑ) (y := ‖K₀ x‖ₑ)
          (by rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hdiff_le m x))
          hr_pos.le)
        hlint_K₀_ne_top (ae_of_all _ fun x ↦ ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil (max ‖x‖ ‖K₀ x‖))] with m hm
      have hle_m : max ‖x‖ ‖K₀ x‖ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
      have hx : x ∈ Sm m := ⟨by simpa [Metric.mem_closedBall] using (le_max_left _ _).trans hle_m,
        (le_max_right _ _).trans hle_m⟩
      simp [Km, Set.indicator_of_mem hx, ENNReal.zero_rpow_of_pos hr_pos]
    have hnorm_tendsto : Tendsto (fun m ↦ eLpNorm (K₀ - Km m) pq_r volume) atTop (𝓝 0) := by
      have hpow :=
        ((ENNReal.continuous_rpow_const (y := 1 / (p / 2))).tendsto 0).comp hlint_tendsto
      rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hr_pos)] at hpow
      refine hpow.congr fun m ↦ ?_
      rw [Function.comp_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ENNReal.ofReal_pos.2 hr_pos).ne' ENNReal.ofReal_ne_top
        (hK₀_meas.aestronglyMeasurable.sub (hKm_meas m)), ENNReal.toReal_ofReal hr_pos.le]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hnorm_tendsto
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB_pos
  obtain ⟨m, hm⟩ :=
    (hdiff_tendsto.eventually (Iio_mem_nhds (div_pos hε (by positivity : 0 < 2 * B ^ 2)))).exists
  have hKm_zero := tendsto_integral_conj_mul_conv_zero_of_vanishing hp (hKm_meas m)
    (hKm_bdd m) (hKm_supp m) hv_bdd hvan
  rw [Metric.tendsto_atTop] at hKm_zero
  obtain ⟨N₀, hN₀⟩ := hKm_zero (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  have hvn_mem : MemLp (v n) pq_p' volume := (hv_bdd n).trans_lt ENNReal.ofReal_lt_top
  have hprod_int : ∀ {F : EuclideanSpace ℝ (Fin N) → ℂ}, MemLp F pq_r volume →
      Integrable (fun x ↦ starRingEnd ℂ (v n x) *
        (F ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x) volume := fun hF ↦
    ⟨(continuous_star.comp_aestronglyMeasurable hvn_mem.aestronglyMeasurable).mul
        (hF.aestronglyMeasurable.convolution (ContinuousLinearMap.mul ℝ ℂ)
          hvn_mem.aestronglyMeasurable),
      (lintegral_enorm_conj_mul_conv_le hp hF.aestronglyMeasurable
        hvn_mem.aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top hF.eLpNorm_lt_top (ENNReal.pow_lt_top hvn_mem.eLpNorm_lt_top))⟩
  have hsplit_ae : (K₀ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) =ᵐ[volume]
      (K₀ - Km m) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n +
        Km m ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n := by
    filter_upwards [ae_convolutionExistsAt_of_memLp_half hp (hdiff_mem m) hvn_mem,
      ae_convolutionExistsAt_of_memLp_half hp (hKm_mem m) hvn_mem] with x hx1 hx2
    have hK₀_eq : K₀ = (K₀ - Km m) + Km m := (sub_add_cancel K₀ (Km m)).symm
    conv_lhs => rw [hK₀_eq]
    simp only [convolution_def, Pi.add_apply, map_add, add_apply]
    exact integral_add hx1 hx2
  have hint_eq : ∫ x, starRingEnd ℂ (v n x) *
        (K₀ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x =
      (∫ x, starRingEnd ℂ (v n x) *
          ((K₀ - Km m) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x) +
        (∫ x, starRingEnd ℂ (v n x) *
          (Km m ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x) := by
    rw [← integral_add (hprod_int (hdiff_mem m)) (hprod_int (hKm_mem m))]
    refine integral_congr_ae ?_
    filter_upwards [hsplit_ae] with x hx
    rw [hx, Pi.add_apply, mul_add]
  have htail_norm : ‖∫ x, starRingEnd ℂ (v n x) *
      ((K₀ - Km m) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x‖ ≤
      (eLpNorm (K₀ - Km m) pq_r volume).toReal * B ^ 2 := by
    have hle : ‖∫ x, starRingEnd ℂ (v n x) *
        ((K₀ - Km m) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x‖ₑ ≤
        ENNReal.ofReal ((eLpNorm (K₀ - Km m) pq_r volume).toReal * B ^ 2) := by
      calc ‖∫ x, starRingEnd ℂ (v n x) *
              ((K₀ - Km m) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x‖ₑ
          ≤ eLpNorm (K₀ - Km m) pq_r volume * eLpNorm (v n) pq_p' volume ^ 2 :=
            (eNorm_integral_le_lintegral_eNorm _).trans
              (lintegral_enorm_conj_mul_conv_le hp (hdiff_mem m).aestronglyMeasurable
                hvn_mem.aestronglyMeasurable)
        _ ≤ eLpNorm (K₀ - Km m) pq_r volume * (ENNReal.ofReal B) ^ 2 := by
            gcongr; exact hv_bdd n
        _ = ENNReal.ofReal ((eLpNorm (K₀ - Km m) pq_r volume).toReal * B ^ 2) := by
            conv_lhs => rw [← ENNReal.ofReal_toReal (hdiff_mem m).eLpNorm_ne_top]
            rw [← ENNReal.ofReal_pow hB_pos.le 2, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    rw [← ofReal_norm] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hB2_pos.le)).1 hle
  have htail_lt : (eLpNorm (K₀ - Km m) pq_r volume).toReal * B ^ 2 < ε / 2 := by
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * B ^ 2)).1 hm]
  have hhead_lt : ‖∫ x, starRingEnd ℂ (v n x) *
      (Km m ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x‖ < ε / 2 := by
    simpa [dist_zero_right] using hN₀ n hn
  rw [hint_eq]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-! ### Section 3: Concrete non-vanishing sharpness witness and active spreading witness -/

private lemma volume_closedBall_fin1 {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r) = ENNReal.ofReal (2 * r) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_one, pow_one]
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    div_mul_eq_div_div, div_right_comm, div_self (Real.sqrt_ne_zero'.2 Real.pi_pos),
    show (1 / (1 / 2) : ℝ) = 2 by norm_num, ← ENNReal.ofReal_mul hr, mul_comm]

/-- **Sharpness witness for the vanishing hypothesis**: on `EuclideanSpace ℝ (Fin 1)` with
`p = 4` (`p' = 4/3`), the indicator kernel `K = 1_{B̄(0, 1)}` is bounded and compactly supported
(hence in `L^2`), and the constant sequence `v n = 1_{B̄(0, 1/2)}` is uniformly bounded in
`L^{4/3}`, yet fails vanishing and satisfies `∫ conj(v n) * (K ⋆ v n) = 1` for every `n`, so the
integral does not tend to `0`. -/
theorem not_tendsto_integral_conj_mul_conv_zero_of_nonvanishing :
    let K : EuclideanSpace ℝ (Fin 1) → ℂ :=
      (Metric.closedBall 0 1).indicator (fun _ ↦ (1 : ℂ))
    let v : ℕ → EuclideanSpace ℝ (Fin 1) → ℂ :=
      fun _ ↦ (Metric.closedBall 0 (1 / 2)).indicator (fun _ ↦ (1 : ℂ))
    AEStronglyMeasurable K volume ∧ (∀ x, ‖K x‖ ≤ 1) ∧ (∀ x, 1 < ‖x‖ → K x = 0) ∧
    (∀ n, eLpNorm (v n) (ENNReal.ofReal (4 / (4 - 1))) volume ≤ ENNReal.ofReal 1) ∧
    ¬ Tendsto (fun n ↦ ∫ x, starRingEnd ℂ (v n x) *
        (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x) atTop (𝓝 0) := by
  intro K v
  have hK_meas : AEStronglyMeasurable K volume :=
    aestronglyMeasurable_const.indicator measurableSet_closedBall
  have hvol_half : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) = 1 := by
    rw [volume_closedBall_fin1 (by norm_num)]; norm_num
  have hmu_ne : volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun μ : Measure _ ↦ μ Set.univ) h0
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at h1
    rw [hvol_half] at h1; exact one_ne_zero h1
  have hv_norm : ∀ n, eLpNorm (v n) (ENNReal.ofReal (4 / (4 - 1))) volume ≤ ENNReal.ofReal 1 := by
    intro n
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet,
      eLpNorm_const (1 : ℂ) (ENNReal.ofReal_pos.2 (by norm_num)).ne' hmu_ne,
      Measure.restrict_apply_univ, hvol_half]
    simp
  refine ⟨hK_meas, fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 <;> simp [K, hx],
    fun x hx ↦ Set.indicator_of_notMem (by
      simpa [Metric.mem_closedBall, dist_zero_right] using not_le.2 hx) _,
    hv_norm, ?_⟩
  have hval : ∀ n, ∫ x, starRingEnd ℂ (v n x) *
      (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x = 1 := fun n ↦ by
    have hconv_on : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
        (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x = 1 := fun x hx ↦ by
      rw [convolution_def]
      have hsub : ∫ t, K t * v n (x - t) ∂volume = ∫ y, K (x - y) * v n y ∂volume := by
        simpa [sub_sub_cancel] using
          integral_sub_left_eq_self (fun y ↦ K (x - y) * v n y) volume x
      rw [show ∫ t, (ContinuousLinearMap.mul ℝ ℂ) (K t) (v n (x - t)) ∂volume =
        ∫ t, K t * v n (x - t) ∂volume from rfl, hsub]
      have heq : (fun y ↦ K (x - y) * v n y) =
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)).indicator
            (fun _ ↦ (1 : ℂ)) := by
        ext y
        by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
        · have hxy : x - y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right] at hx hy ⊢
            exact (norm_sub_le x y).trans (by linarith)
          dsimp only [K, v]; rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hy, mul_one]
        · dsimp only [v]; rw [Set.indicator_of_notMem hy, mul_zero]
      rw [heq, integral_indicator measurableSet_closedBall, setIntegral_const, Complex.real_smul,
        mul_one, Measure.real, hvol_half, ENNReal.toReal_one, Complex.ofReal_one]
    have hprod_eq : (fun x ↦ starRingEnd ℂ (v n x) *
          (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x) =
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)).indicator
          (fun _ ↦ (1 : ℂ)) := by
      ext x
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)
      · rw [Set.indicator_of_mem hx, hconv_on x hx, mul_one]; dsimp only [v]
        rw [Set.indicator_of_mem hx, map_one]
      · dsimp only [v]; rw [Set.indicator_of_notMem hx, map_zero, zero_mul]
    rw [hprod_eq, integral_indicator measurableSet_closedBall, setIntegral_const, Complex.real_smul,
      mul_one, Measure.real, hvol_half, ENNReal.toReal_one, Complex.ofReal_one]
  intro hlim
  simp_rw [hval] at hlim
  exact one_ne_zero (tendsto_nhds_unique (f := fun _ : ℕ ↦ (1 : ℂ)) tendsto_const_nhds hlim)

/-- **Active vanishing witness with constant positive `L^{4/3}` norm**: on
`EuclideanSpace ℝ (Fin 1)` with `p = 4` (`p' = 4/3`) and `K = 1_{B̄(0, 1)}`, the spreading
sequence `v n = (n + 1)^{-3/4} 1_{B̄(0, n + 1)}` has constant `L^{4/3}` norm `2^{3/4} > 0`,
satisfies the ball-vanishing hypothesis, and has `∫ conj(v n) * (K ⋆ v n) → 0`. -/
theorem tendsto_integral_conj_mul_conv_zero_spreading_witness :
    let K : EuclideanSpace ℝ (Fin 1) → ℂ :=
      (Metric.closedBall 0 1).indicator (fun _ ↦ (1 : ℂ))
    let v : ℕ → EuclideanSpace ℝ (Fin 1) → ℂ := fun n ↦
      (Metric.closedBall 0 ((n : ℝ) + 1)).indicator
        (fun _ ↦ (((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) : ℝ))
    (∀ n, eLpNorm (v n) (ENNReal.ofReal (4 / (4 - 1))) volume =
        ENNReal.ofReal ((2 : ℝ) ^ (3 / 4 : ℝ))) ∧
    Tendsto (fun n ↦ ∫ x, starRingEnd ℂ (v n x) *
        (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] v n) x) atTop (𝓝 0) := by
  intro K v
  have hp'_eq : (4 / (4 - 1) : ℝ) = 4 / 3 := by norm_num
  have hv_norm : ∀ n, eLpNorm (v n) (ENNReal.ofReal (4 / (4 - 1))) volume =
      ENNReal.ofReal ((2 : ℝ) ^ (3 / 4 : ℝ)) := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hvol_n : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ((n : ℝ) + 1)) =
        ENNReal.ofReal (2 * ((n : ℝ) + 1)) := volume_closedBall_fin1 hn_pos.le
    have hmu_ne :
        volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ((n : ℝ) + 1)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun μ : Measure _ ↦ μ Set.univ) h0
      simp only [Measure.restrict_apply_univ, hvol_n, FunLike.coe_zero, Pi.zero_apply] at h1
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne' h1
    rw [hp'_eq, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet,
      eLpNorm_const _ (ENNReal.ofReal_pos.2 (by norm_num)).ne' hmu_ne,
      Measure.restrict_apply_univ, hvol_n, ENNReal.toReal_ofReal (by norm_num),
      show (1 / (4 / 3 : ℝ)) = 3 / 4 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow zero_le_two hn_pos.le, mul_left_comm, ← Real.rpow_add hn_pos,
      neg_add_cancel, Real.rpow_zero, mul_one]
  refine ⟨hv_norm, ?_⟩
  refine tendsto_integral_conj_mul_conv_zero_of_vanishing (p := 4) (by norm_num)
    (aestronglyMeasurable_const.indicator measurableSet_closedBall)
    (M := 1) (R := 1)
    (fun x ↦ by by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 <;> simp [hx])
    (fun x hx ↦ Set.indicator_of_notMem (by
      simpa [Metric.mem_closedBall, dist_zero_right] using not_le.2 hx) _)
    (B := (2 : ℝ) ^ (3 / 4 : ℝ)) (fun n ↦ (hv_norm n).le) ?_
  intro ρ hρ
  have hle_ball : ∀ n (y : EuclideanSpace ℝ (Fin 1)),
      ∫ x in Metric.ball y ρ, ‖v n x‖ ^ (4 / (4 - 1) : ℝ) ≤
        ((n : ℝ) + 1)⁻¹ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ρ) := by
    intro n y
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpt : ∀ x, ‖v n x‖ ^ (4 / (4 - 1) : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := fun x ↦ by
      rw [hp'_eq]; dsimp only [v]
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ((n : ℝ) + 1)
      · rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ← Real.rpow_mul hn_pos.le, show -(3 / 4 : ℝ) * (4 / 3) = -1 by norm_num,
          Real.rpow_neg_one]
      · rw [Set.indicator_of_notMem hx, norm_zero, Real.zero_rpow (by norm_num)]
        exact inv_nonneg.2 hn_pos.le
    have hvn_int : IntegrableOn (fun x ↦ ‖v n x‖ ^ (4 / (4 - 1) : ℝ)) (Metric.ball y ρ) volume := by
      have hmeas : AEStronglyMeasurable (fun x ↦ ‖v n x‖ ^ (4 / (4 - 1) : ℝ)) volume :=
        ((aestronglyMeasurable_const.indicator measurableSet_closedBall).norm.aemeasurable.pow_const
          _).aestronglyMeasurable
      exact (integrableOn_const (C := ((n : ℝ) + 1)⁻¹) (by simp [measure_ball_lt_top.ne])).mono'
        hmeas.restrict
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt x)
    calc ∫ x in Metric.ball y ρ, ‖v n x‖ ^ (4 / (4 - 1) : ℝ)
        ≤ ∫ _ in Metric.ball y ρ, ((n : ℝ) + 1)⁻¹ :=
          setIntegral_mono_on hvn_int (integrableOn_const (by simp [measure_ball_lt_top.ne]))
            Metric.isOpen_ball.measurableSet fun x _ ↦ hpt x
      _ = ((n : ℝ) + 1)⁻¹ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ρ) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, Measure.real,
            Measure.addHaar_ball_center volume y ρ]
  refine squeeze_zero (fun n ↦ le_ciSup_of_le
      ⟨((n : ℝ) + 1)⁻¹ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ρ),
        Set.forall_mem_range.2 (hle_ball n)⟩ 0
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    (fun n ↦ ciSup_le (hle_ball n)) ?_
  have hlim0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ρ)) atTop (𝓝 (0 *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ρ))) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const _
  simpa only [zero_mul] using hlim0

end MeasureTheory
