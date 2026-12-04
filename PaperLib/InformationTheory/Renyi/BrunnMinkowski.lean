module

public import PaperLib.InformationTheory.Renyi.PowerInequality

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Order-Zero Brunn–Minkowski Rényi Entropy Power Inequality

Unconditional Euclidean order-$0$ (Hartley / essential-support) Rényi entropy power inequality on
any finite-dimensional real inner product space `E`: via Besicovitch Lebesgue density points and
the Prékopa–Leindler inequality,
$$N_0\Bigl(\sum_{i \in \iota} X_i\Bigr)^{1/2} \ge \sum_{i \in \iota} N_0(X_i)^{1/2},$$
which in turn implies linear order-$0$ entropy-power superadditivity
$$N_0\Bigl(\sum_{i \in \iota} X_i\Bigr) \ge \sum_{i \in \iota} N_0(X_i).$$

## Main declarations

- `rpow_half_diffRenyiEntropyPowerMeasure_zero_add_le_conv`,
  `sum_rpow_half_diffRenyiEntropyPowerMeasure_zero_le_piMeasureConv`,
  `sum_rpow_half_diffRenyiEntropyPowerMeasure_zero_le_of_iIndepFun`: unconditional order-$0$
  Brunn–Minkowski Rényi entropy power inequality
  $\sum_{i \in \iota} N_0(\mu_i)^{1/2} \le N_0(\mathrm{piMeasureConv}\,\mu)^{1/2}$.
- `sum_le_of_sum_rpow_half_le`, `sum_diffRenyiEntropyPowerMeasure_zero_le_piMeasureConv`,
  `sum_diffRenyiEntropyPowerMeasure_zero_le_of_iIndepFun`: order-$0$ entropy-power superadditivity
  $\sum_{i \in \iota} N_0(\mu_i) \le N_0(\mathrm{piMeasureConv}\,\mu)$.
-/

@[expose] public section
open Filter MeasureTheory Real Set
open scoped Convolution ENNReal NNReal Pointwise RealInnerProductSpace Topology
noncomputable section
namespace InformationTheory

section OrderZeroEPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Measurable subset of Lebesgue density points of `A` where at least $3/4$ of every sufficiently
small ball `(k + 1)⁻¹` belongs to `A`. -/
private def highDensitySet (A : Set E) : Set E :=
  A ∩ ⋃ N : ℕ, ⋂ k ≥ N,
    {x : E | ENNReal.ofReal (3 / 4) * volume (Metric.closedBall (0 : E) ((k : ℝ) + 1)⁻¹) <
      ∫⁻ y, A.indicator 1 y * (Metric.closedBall (0 : E) ((k : ℝ) + 1)⁻¹).indicator 1 (x - y)}

private lemma mem_highDensitySet_iff {A : Set E} {x : E} :
    x ∈ highDensitySet A ↔
      x ∈ A ∧ ∃ N : ℕ, ∀ k ≥ N,
        ENNReal.ofReal (3 / 4) * volume (Metric.closedBall (0 : E) ((k : ℝ) + 1)⁻¹) <
          ∫⁻ y, A.indicator 1 y *
            (Metric.closedBall (0 : E) ((k : ℝ) + 1)⁻¹).indicator 1 (x - y) := by
  simp [highDensitySet]

private lemma measurableSet_highDensitySet {A : Set E} (hA : MeasurableSet A) :
    MeasurableSet (highDensitySet A) := by
  refine hA.inter (MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun _ ↦ ?_)
  have hker : Measurable fun p : E × E ↦
      A.indicator (1 : E → ℝ≥0∞) p.2 *
        (Metric.closedBall (0 : E) ((k : ℝ) + 1)⁻¹).indicator 1 (p.1 - p.2) :=
    ((measurable_const.indicator hA).comp measurable_snd).mul
      ((measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp
        (measurable_fst.sub measurable_snd))
  exact measurableSet_lt measurable_const hker.lintegral_prod_right'

private lemma lintegral_indicator_ball_eq_volume_inter {A : Set E} (hA : MeasurableSet A) (x : E)
    (r : ℝ) :
    (∫⁻ y, A.indicator 1 y * (Metric.closedBall (0 : E) r).indicator 1 (x - y)) =
      volume (A ∩ Metric.closedBall x r) := by
  have hcongr : (fun y : E ↦ A.indicator (1 : E → ℝ≥0∞) y *
      (Metric.closedBall (0 : E) r).indicator 1 (x - y)) =
      (A ∩ Metric.closedBall x r).indicator 1 := by
    ext y
    have hmem : x - y ∈ Metric.closedBall (0 : E) r ↔ y ∈ Metric.closedBall x r := by
      simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ Metric.closedBall x r <;>
      simp [hyA, hyB, hmem]
  rw [hcongr, lintegral_indicator_one (hA.inter Metric.isClosed_closedBall.measurableSet)]

private lemma volume_closedBall_eq_zero_center (x : E) (r : ℝ) :
    volume (Metric.closedBall x r) = volume (Metric.closedBall (0 : E) r) := by
  have hpre : (fun u : E ↦ u + (-x)) ⁻¹' Metric.closedBall (0 : E) r = Metric.closedBall x r := by
    ext u; simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg]
  rw [← hpre, measure_preimage_add_right]

private lemma volume_highDensitySet_eq {A : Set E} (hA : MeasurableSet A) :
    volume (highDensitySet A) = volume A := by
  refine le_antisymm (measure_mono inter_subset_left) ?_
  have htend_seq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop),
        Eventually.of_forall fun k ↦ inv_pos.mpr (by positivity)⟩
  have hae : ∀ᵐ x ∂volume.restrict A, x ∈ highDensitySet A := by
    filter_upwards [ae_restrict_mem hA, Besicovitch.ae_tendsto_measure_inter_div volume A]
      with x hxA hlim
    rw [mem_highDensitySet_iff]
    refine ⟨hxA, ?_⟩
    have hseq := hlim.comp htend_seq
    have hgt : ENNReal.ofReal (3 / 4) < (1 : ℝ≥0∞) := ENNReal.ofReal_lt_one.mpr (by norm_num)
    have hev := hseq.eventually (Ioi_mem_nhds hgt)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_lim : ENNReal.ofReal (3 / 4) <
        volume (A ∩ Metric.closedBall x ((k : ℝ) + 1)⁻¹) /
          volume (Metric.closedBall x ((k : ℝ) + 1)⁻¹) := hN k hk
    set rk : ℝ := ((k : ℝ) + 1)⁻¹
    have hrk_pos : 0 < rk := inv_pos.mpr (by positivity)
    rw [volume_closedBall_eq_zero_center x rk] at hk_lim
    set vk := volume (Metric.closedBall (0 : E) rk)
    have hvk_pos : 0 < vk :=
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hrk_pos⟩).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    have hvk_top : vk ≠ ⊤ := (isCompact_closedBall (0 : E) rk).measure_lt_top.ne
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hvk_pos.ne') (Or.inl hvk_top)] at hk_lim
    rwa [lintegral_indicator_ball_eq_volume_inter hA x rk]
  have hdiff_zero : volume (A \ highDensitySet A) = 0 := by
    have hr : (volume.restrict A) (highDensitySet A)ᶜ = 0 := ae_iff.mp hae
    have hset : (highDensitySet A)ᶜ ∩ A = A \ highDensitySet A := by
      ext x; simp [and_comm]
    rwa [Measure.restrict_apply (measurableSet_highDensitySet hA).compl, hset] at hr
  calc volume A ≤ volume (highDensitySet A ∪ (A \ highDensitySet A)) :=
        measure_mono fun x hx ↦ by
          by_cases hx1 : x ∈ highDensitySet A
          · exact Or.inl hx1
          · exact Or.inr ⟨hx, hx1⟩
    _ ≤ volume (highDensitySet A) + volume (A \ highDensitySet A) := measure_union_le _ _
    _ = volume (highDensitySet A) := by rw [hdiff_zero, add_zero]

private lemma pos_lintegral_conv_of_mem_highDensitySet {F₁ F₂ : E → ℝ≥0∞}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂) {x y : E}
    (hx : x ∈ highDensitySet {u : E | 0 < F₁ u})
    (hy : y ∈ highDensitySet {v : E | 0 < F₂ v}) :
    0 < ∫⁻ u, F₁ u * F₂ ((x + y) - u) := by
  set A : Set E := {u : E | 0 < F₁ u}
  set B : Set E := {v : E | 0 < F₂ v}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hF₁
  have hB : MeasurableSet B := measurableSet_lt measurable_const hF₂
  obtain ⟨_, N₁, hN₁⟩ := mem_highDensitySet_iff.mp hx
  obtain ⟨_, N₂, hN₂⟩ := mem_highDensitySet_iff.mp hy
  set k : ℕ := max N₁ N₂
  set r : ℝ := ((k : ℝ) + 1)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  set v : ℝ≥0∞ := volume (Metric.closedBall (0 : E) r)
  have hv_pos : 0 < v :=
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr_pos⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hv_top : v ≠ ⊤ := (isCompact_closedBall (0 : E) r).measure_lt_top.ne
  have hk₁ : ENNReal.ofReal (3 / 4) * v < volume (A ∩ Metric.closedBall x r) := by
    have h := hN₁ k (le_max_left N₁ N₂)
    rwa [lintegral_indicator_ball_eq_volume_inter hA x r] at h
  have hk₂ : ENNReal.ofReal (3 / 4) * v < volume (B ∩ Metric.closedBall y r) := by
    have h := hN₂ k (le_max_right N₁ N₂)
    rwa [lintegral_indicator_ball_eq_volume_inter hB y r] at h
  set S₁ : Set E := A ∩ Metric.closedBall x r
  set φ : E → E := fun u ↦ (x + y) - u
  set S₂ : Set E := φ ⁻¹' (B ∩ Metric.closedBall y r)
  have hS₂_meas : MeasurableSet S₂ :=
    (hB.inter Metric.isClosed_closedBall.measurableSet).preimage
      (measurable_const.sub measurable_id)
  have hS₂_vol : volume S₂ = volume (B ∩ Metric.closedBall y r) :=
    (Measure.measurePreserving_sub_left volume (x + y)).measure_preimage
      (hB.inter Metric.isClosed_closedBall.measurableSet).nullMeasurableSet
  have hS₁_sub : S₁ ⊆ Metric.closedBall x r := inter_subset_right
  have hS₂_sub : S₂ ⊆ Metric.closedBall x r := fun u hu ↦ by
    have hball : (x + y) - u ∈ Metric.closedBall y r := hu.2
    rw [Metric.mem_closedBall, dist_eq_norm] at hball ⊢
    have hnorm : (x + y) - u - y = x - u := by abel
    rw [hnorm, norm_sub_rev] at hball
    exact hball
  have hS₁_top : volume S₁ ≠ ⊤ :=
    ((measure_mono hS₁_sub).trans_lt
      (by rw [volume_closedBall_eq_zero_center]; exact hv_top.lt_top)).ne
  have hS₂_top : volume S₂ ≠ ⊤ :=
    ((measure_mono hS₂_sub).trans_lt
      (by rw [volume_closedBall_eq_zero_center]; exact hv_top.lt_top)).ne
  have hinter_pos : 0 < volume (S₁ ∩ S₂) := by
    by_contra! hzero
    rw [nonpos_iff_eq_zero] at hzero
    have hsum_le : volume S₁ + volume S₂ ≤ v := by
      calc volume S₁ + volume S₂
          = volume (S₁ ∪ S₂) + volume (S₁ ∩ S₂) := (measure_union_add_inter S₁ hS₂_meas).symm
        _ = volume (S₁ ∪ S₂) := by rw [hzero, add_zero]
        _ ≤ volume (Metric.closedBall x r) := measure_mono (union_subset hS₁_sub hS₂_sub)
        _ = v := volume_closedBall_eq_zero_center x r
    have hv_real_pos : 0 < v.toReal := ENNReal.toReal_pos hv_pos.ne' hv_top
    have h1_real : 3 / 4 * v.toReal < (volume S₁).toReal := by
      have h := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv_top)
        hS₁_top).mpr hk₁
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h
    have h2_real : 3 / 4 * v.toReal < (volume S₂).toReal := by
      rw [← hS₂_vol] at hk₂
      have h := (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv_top)
        hS₂_top).mpr hk₂
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h
    have hsum_real : (volume S₁).toReal + (volume S₂).toReal ≤ v.toReal := by
      rw [← ENNReal.toReal_add hS₁_top hS₂_top]
      exact ENNReal.toReal_mono hv_top hsum_le
    linarith
  have hker_meas : Measurable fun u : E ↦ F₁ u * F₂ ((x + y) - u) :=
    hF₁.mul (hF₂.comp (measurable_const.sub measurable_id))
  rw [lintegral_pos_iff_support hker_meas]
  refine hinter_pos.trans_le (measure_mono fun u hu ↦ ?_)
  rw [Function.mem_support]
  exact (ENNReal.mul_pos hu.1.1.ne' hu.2.1.ne').ne'

/-- **Unconditional binary order-$0$ Brunn–Minkowski Rényi entropy power inequality**: for any two
Borel probability measures $\mu, \nu$ on `E`,
$$N_0(\mu)^{1/2} + N_0(\nu)^{1/2} \le N_0(\mu \mathbin{\ast} \nu)^{1/2}.$$ -/
theorem rpow_half_diffRenyiEntropyPowerMeasure_zero_add_le_conv (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (diffRenyiEntropyPowerMeasure 0 μ) ^ (1 / 2 : ℝ) +
        (diffRenyiEntropyPowerMeasure 0 ν) ^ (1 / 2 : ℝ) ≤
      (diffRenyiEntropyPowerMeasure 0 (μ ∗ ν)) ^ (1 / 2 : ℝ) := by
  by_cases hd : Module.finrank ℝ E = 0
  · simp [diffRenyiEntropyPowerMeasure_def, hd]
  by_cases hμ_ac : μ ≪ volume
  · by_cases hν_ac : ν ≪ volume
    · by_cases hμ_pos : diffRenyiEntropyPowerMeasure 0 μ = 0
      · simp only [hμ_pos, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), zero_add]
        exact ENNReal.rpow_le_rpow
          (diffRenyiEntropyPowerMeasure_le_conv_left (Or.inl rfl) μ ν) (by norm_num)
      by_cases hν_pos : diffRenyiEntropyPowerMeasure 0 ν = 0
      · simp only [hν_pos, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), add_zero]
        exact ENNReal.rpow_le_rpow
          (diffRenyiEntropyPowerMeasure_le_conv_right (Or.inl rfl) μ ν) (by norm_num)
      by_cases hμ_top : diffRenyiEntropyPowerMeasure 0 μ = ⊤
      · have hconv_top : diffRenyiEntropyPowerMeasure 0 (μ ∗ ν) = ⊤ :=
          eq_top_iff.mpr (hμ_top ▸ diffRenyiEntropyPowerMeasure_le_conv_right (Or.inl rfl) μ ν)
        rw [hconv_top, ENNReal.top_rpow_of_pos (by norm_num)]
        exact le_top
      by_cases hν_top : diffRenyiEntropyPowerMeasure 0 ν = ⊤
      · have hconv_top : diffRenyiEntropyPowerMeasure 0 (μ ∗ ν) = ⊤ :=
          eq_top_iff.mpr (hν_top ▸ diffRenyiEntropyPowerMeasure_le_conv_left (Or.inl rfl) μ ν)
        rw [hconv_top, ENNReal.top_rpow_of_pos (by norm_num)]
        exact le_top
      set d : ℕ := Module.finrank ℝ E
      have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      set F₁ : E → ℝ≥0∞ := μ.rnDeriv volume
      set F₂ : E → ℝ≥0∞ := ν.rnDeriv volume
      have hF₁_meas : Measurable F₁ := μ.measurable_rnDeriv volume
      have hF₂_meas : Measurable F₂ := ν.measurable_rnDeriv volume
      have hμ_eq : μ = volume.withDensity F₁ :=
        (Measure.withDensity_rnDeriv_eq μ volume hμ_ac).symm
      have hν_eq : ν = volume.withDensity F₂ :=
        (Measure.withDensity_rnDeriv_eq ν volume hν_ac).symm
      set G : E → ℝ≥0∞ := fun z ↦ ∫⁻ u, F₁ u * F₂ (z - u)
      have : IsProbabilityMeasure (volume.withDensity F₂) := hν_eq ▸ ‹_›
      have hconv_eq : μ ∗ ν = volume.withDensity G := by
        rw [hμ_eq, hν_eq]
        exact conv_withDensity_withDensity hF₁_meas hF₂_meas
      have hG_meas : Measurable G :=
        ((hF₁_meas.comp measurable_snd).mul
          (hF₂_meas.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'
      have hac_conv : μ ∗ ν ≪ volume := hconv_eq ▸ withDensity_absolutelyContinuous _ _
      have hrn_conv : (μ ∗ ν).rnDeriv volume =ᵐ[volume] G :=
        hconv_eq ▸ Measure.rnDeriv_withDensity volume hG_meas
      have hvol_G_eq : volume {z : E | 0 < (μ ∗ ν).rnDeriv volume z} =
          volume {z : E | 0 < G z} := by
        refine measure_congr ?_
        filter_upwards [hrn_conv] with z hz
        simp [hz]
      set A : Set E := {x : E | 0 < F₁ x}
      set B : Set E := {y : E | 0 < F₂ y}
      have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hF₁_meas
      have hB_meas : MeasurableSet B := measurableSet_lt measurable_const hF₂_meas
      have hNμ_eq : (diffRenyiEntropyPowerMeasure 0 μ) ^ (1 / 2 : ℝ) =
          (volume A) ^ (1 / (d : ℝ)) := by
        rw [diffRenyiEntropyPowerMeasure_zero_of_ac hd hμ_ac, ← ENNReal.rpow_mul]
        congr 1; ring
      have hNν_eq : (diffRenyiEntropyPowerMeasure 0 ν) ^ (1 / 2 : ℝ) =
          (volume B) ^ (1 / (d : ℝ)) := by
        rw [diffRenyiEntropyPowerMeasure_zero_of_ac hd hν_ac, ← ENNReal.rpow_mul]
        congr 1; ring
      have hNconv_eq : (diffRenyiEntropyPowerMeasure 0 (μ ∗ ν)) ^ (1 / 2 : ℝ) =
          (volume {z : E | 0 < G z}) ^ (1 / (d : ℝ)) := by
        rw [diffRenyiEntropyPowerMeasure_zero_of_ac hd hac_conv, hvol_G_eq, ← ENNReal.rpow_mul]
        congr 1; ring
      have hA_pos : 0 < volume A := by
        by_contra! h0
        rw [nonpos_iff_eq_zero] at h0
        apply hμ_pos
        rw [diffRenyiEntropyPowerMeasure_zero_of_ac hd hμ_ac]
        change (volume A) ^ (2 / (d : ℝ)) = 0
        rw [h0, ENNReal.zero_rpow_of_pos (div_pos two_pos hd_pos)]
      have hB_pos : 0 < volume B := by
        by_contra! h0
        rw [nonpos_iff_eq_zero] at h0
        apply hν_pos
        rw [diffRenyiEntropyPowerMeasure_zero_of_ac hd hν_ac]
        change (volume B) ^ (2 / (d : ℝ)) = 0
        rw [h0, ENNReal.zero_rpow_of_pos (div_pos two_pos hd_pos)]
      have hA_top : volume A ≠ ⊤ := by
        intro htop
        apply hμ_top
        rw [diffRenyiEntropyPowerMeasure_zero_of_ac hd hμ_ac]
        change (volume A) ^ (2 / (d : ℝ)) = ⊤
        rw [htop, ENNReal.top_rpow_of_pos (div_pos two_pos hd_pos)]
      have hB_top : volume B ≠ ⊤ := by
        intro htop
        apply hν_top
        rw [diffRenyiEntropyPowerMeasure_zero_of_ac hd hν_ac]
        change (volume B) ^ (2 / (d : ℝ)) = ⊤
        rw [htop, ENNReal.top_rpow_of_pos (div_pos two_pos hd_pos)]
      set A₁ := highDensitySet A
      set B₁ := highDensitySet B
      have hA₁_meas : MeasurableSet A₁ := measurableSet_highDensitySet hA_meas
      have hB₁_meas : MeasurableSet B₁ := measurableSet_highDensitySet hB_meas
      have hA₁_vol : volume A₁ = volume A := volume_highDensitySet_eq hA_meas
      have hB₁_vol : volume B₁ = volume B := volume_highDensitySet_eq hB_meas
      set a : ℝ := (volume A).toReal ^ (1 / (d : ℝ))
      set b : ℝ := (volume B).toReal ^ (1 / (d : ℝ))
      have ha_pos : 0 < a := Real.rpow_pos_of_pos (ENNReal.toReal_pos hA_pos.ne' hA_top) _
      have hb_pos : 0 < b := Real.rpow_pos_of_pos (ENNReal.toReal_pos hB_pos.ne' hB_top) _
      have ha_pow : a ^ d = (volume A).toReal := by
        rw [← Real.rpow_natCast a d, ← Real.rpow_mul ENNReal.toReal_nonneg,
          one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      have hb_pow : b ^ d = (volume B).toReal := by
        rw [← Real.rpow_natCast b d, ← Real.rpow_mul ENNReal.toReal_nonneg,
          one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      set θ : ℝ := b / (a + b)
      have hθ_pos : 0 < θ := div_pos hb_pos (add_pos ha_pos hb_pos)
      have h1mθ_eq : 1 - θ = a / (a + b) := by
        dsimp only [θ]; field_simp [(add_pos ha_pos hb_pos).ne']; ring
      have h1mθ_pos : 0 < 1 - θ := h1mθ_eq ▸ div_pos ha_pos (add_pos ha_pos hb_pos)
      set f : E → ℝ≥0∞ := fun x ↦ A₁.indicator 1 ((1 - θ) • x)
      set g : E → ℝ≥0∞ := fun y ↦ B₁.indicator 1 (θ • y)
      set h : E → ℝ≥0∞ := {z : E | 0 < G z}.indicator 1
      have hf_meas : Measurable f :=
        (measurable_const.indicator hA₁_meas).comp (measurable_id.const_smul (1 - θ))
      have hg_meas : Measurable g :=
        (measurable_const.indicator hB₁_meas).comp (measurable_id.const_smul θ)
      have hh_meas : Measurable h :=
        measurable_const.indicator (measurableSet_lt measurable_const hG_meas)
      have hpt : ∀ x y : E, (f x).rpow (1 - θ) * (g y).rpow θ ≤ h ((1 - θ) • x + θ • y) := by
        intro x y
        by_cases hx1 : (1 - θ) • x ∈ A₁
        · by_cases hy1 : θ • y ∈ B₁
          · have hposG : 0 < G ((1 - θ) • x + θ • y) :=
              pos_lintegral_conv_of_mem_highDensitySet hF₁_meas hF₂_meas hx1 hy1
            simp [f, g, h, hx1, hy1, hposG, ENNReal.rpow_eq_pow]
          · simp [g, hy1, ENNReal.rpow_eq_pow, ENNReal.zero_rpow_of_pos hθ_pos]
        · simp [f, hx1, ENNReal.rpow_eq_pow, ENNReal.zero_rpow_of_pos h1mθ_pos]
      have hPL := ((Measure.hasPrekopaLeindler_def volume θ).mp
        (TauCeti.hasPrekopaLeindler_volume E hθ_pos.le (by linarith)))
        hf_meas hg_meas hh_meas hpt
      have hlint_f : ∫⁻ x, f x = ENNReal.ofReal ((a + b) ^ d) := by
        have hcongr : f = ((1 - θ)⁻¹ • A₁).indicator 1 := by
          ext x
          have hmem : (1 - θ) • x ∈ A₁ ↔ x ∈ (1 - θ)⁻¹ • A₁ := by
            rw [mem_inv_smul_set_iff₀ h1mθ_pos.ne']
          by_cases hx1 : (1 - θ) • x ∈ A₁
          · simp [f, hx1, hmem.mp hx1]
          · have hx2 : x ∉ (1 - θ)⁻¹ • A₁ := fun h ↦ hx1 (hmem.mpr h)
            simp [f, hx1, hx2]
        have hsmul_meas : MeasurableSet ((1 - θ)⁻¹ • A₁) := by
          have hpre : (1 - θ)⁻¹ • A₁ = (fun x : E ↦ (1 - θ) • x) ⁻¹' A₁ := by
            ext x; exact mem_inv_smul_set_iff₀ h1mθ_pos.ne' A₁ x
          exact hpre ▸ hA₁_meas.preimage (measurable_id.const_smul (1 - θ))
        rw [hcongr, lintegral_indicator_one hsmul_meas,
          Measure.addHaar_smul volume (1 - θ)⁻¹ A₁, abs_pow, hA₁_vol,
          abs_of_pos (inv_pos.mpr h1mθ_pos), ← ENNReal.ofReal_toReal hA_top,
          ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr h1mθ_pos.le) _)]
        congr 1
        rw [← ha_pow, h1mθ_eq, inv_div, ← mul_pow, div_mul_cancel₀ _ ha_pos.ne']
      have hlint_g : ∫⁻ y, g y = ENNReal.ofReal ((a + b) ^ d) := by
        have hcongr : g = (θ⁻¹ • B₁).indicator 1 := by
          ext y
          have hmem : θ • y ∈ B₁ ↔ y ∈ θ⁻¹ • B₁ := by
            rw [mem_inv_smul_set_iff₀ hθ_pos.ne']
          by_cases hy1 : θ • y ∈ B₁
          · simp [g, hy1, hmem.mp hy1]
          · have hy2 : y ∉ θ⁻¹ • B₁ := fun h ↦ hy1 (hmem.mpr h)
            simp [g, hy1, hy2]
        have hsmul_meas : MeasurableSet (θ⁻¹ • B₁) := by
          have hpre : θ⁻¹ • B₁ = (fun y : E ↦ θ • y) ⁻¹' B₁ := by
            ext y; exact mem_inv_smul_set_iff₀ hθ_pos.ne' B₁ y
          exact hpre ▸ hB₁_meas.preimage (measurable_id.const_smul θ)
        rw [hcongr, lintegral_indicator_one hsmul_meas,
          Measure.addHaar_smul volume θ⁻¹ B₁, abs_pow, hB₁_vol,
          abs_of_pos (inv_pos.mpr hθ_pos), ← ENNReal.ofReal_toReal hB_top,
          ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hθ_pos.le) _)]
        congr 1
        rw [← hb_pow, inv_div, ← mul_pow, div_mul_cancel₀ _ hb_pos.ne']
      have hlint_h : ∫⁻ z, h z = volume {z : E | 0 < G z} :=
        lintegral_indicator_one (measurableSet_lt measurable_const hG_meas)
      rw [hlint_f, hlint_g, hlint_h] at hPL
      rw [← ENNReal.rpow_add_of_nonneg _ _ h1mθ_pos.le hθ_pos.le, sub_add_cancel,
        ENNReal.rpow_one] at hPL
      have hrpow_PL := ENNReal.rpow_le_rpow hPL (div_nonneg zero_le_one hd_pos.le)
      rw [ENNReal.ofReal_rpow_of_pos (pow_pos (add_pos ha_pos hb_pos) d),
        ← Real.rpow_natCast (a + b) d, ← Real.rpow_mul (add_pos ha_pos hb_pos).le,
        mul_one_div_cancel hd_pos.ne', Real.rpow_one,
        ENNReal.ofReal_add ha_pos.le hb_pos.le] at hrpow_PL
      have ha_ofReal : ENNReal.ofReal a = (volume A) ^ (1 / (d : ℝ)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
          (div_nonneg zero_le_one hd_pos.le), ENNReal.ofReal_toReal hA_top]
      have hb_ofReal : ENNReal.ofReal b = (volume B) ^ (1 / (d : ℝ)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
          (div_nonneg zero_le_one hd_pos.le), ENNReal.ofReal_toReal hB_top]
      rw [hNμ_eq, hNν_eq, hNconv_eq, ← ha_ofReal, ← hb_ofReal]
      exact hrpow_PL
    · simp only [diffRenyiEntropyPowerMeasure_of_not_ac 0 hν_ac,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), add_zero]
      exact ENNReal.rpow_le_rpow
        (diffRenyiEntropyPowerMeasure_le_conv_right (Or.inl rfl) μ ν) (by norm_num)
  · simp only [diffRenyiEntropyPowerMeasure_of_not_ac 0 hμ_ac,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), zero_add]
    exact ENNReal.rpow_le_rpow
      (diffRenyiEntropyPowerMeasure_le_conv_left (Or.inl rfl) μ ν) (by norm_num)

/-- **Unconditional finite-family order-$0$ Brunn–Minkowski Rényi entropy power inequality**: for
any finite family of Borel probability measures $(\mu_i)_{i \in \iota}$ on `E`,
$$\sum_{i \in \iota} N_0(\mu_i)^{1/2} \le N_0(\mathrm{piMeasureConv}\,\mu)^{1/2}.$$ -/
theorem sum_rpow_half_diffRenyiEntropyPowerMeasure_zero_le_piMeasureConv {ι : Type*} [Fintype ι]
    (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)] :
    ∑ i, (diffRenyiEntropyPowerMeasure 0 (μ i)) ^ (1 / 2 : ℝ) ≤
      (diffRenyiEntropyPowerMeasure 0 (piMeasureConv μ)) ^ (1 / 2 : ℝ) := by
  have hfin : ∀ (n : ℕ) (ν : Fin n → Measure E) [∀ j, IsProbabilityMeasure (ν j)],
      ∑ j, (diffRenyiEntropyPowerMeasure 0 (ν j)) ^ (1 / 2 : ℝ) ≤
        (diffRenyiEntropyPowerMeasure 0 (piMeasureConv ν)) ^ (1 / 2 : ℝ) := by
    intro n
    induction n with
    | zero => intro ν _; simp
    | succ m ih =>
      intro ν hν
      cases m with
      | zero =>
        change ∑ j : Fin 1, (diffRenyiEntropyPowerMeasure 0 (ν j)) ^ (1 / 2 : ℝ) ≤
          (diffRenyiEntropyPowerMeasure 0 (piMeasureConv (fun j : Fin 1 ↦ ν j))) ^ (1 / 2 : ℝ)
        rw [Fin.sum_univ_one, piMeasureConv_unique]
        exact le_rfl
      | succ k =>
        have : ∀ j : Fin (k + 1), IsProbabilityMeasure (Fin.init ν j) :=
          fun j ↦ hν j.castSucc
        rw [Fin.sum_univ_castSucc, piMeasureConv_fin_succ_succ]
        exact (add_le_add_left (ih (Fin.init ν)) _).trans
          (rpow_half_diffRenyiEntropyPowerMeasure_zero_add_le_conv _ _)
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  rw [← e.symm.sum_comp, ← piMeasureConv_equiv e.symm (μ := μ)]
  exact hfin (Fintype.card ι) (fun j ↦ μ (e.symm j))

/-- **Mutually independent random-vector form of the order-$0$ Brunn–Minkowski Rényi entropy power
inequality**: for mutually independent `E`-valued random vectors $(X_i)_{i \in \iota}$ on a
probability space $(\Omega, P)$,
$$\sum_{i \in \iota} N_0(P.\mathrm{map}\,(X_i))^{1/2} \le
  N_0\Bigl(P.\mathrm{map}\,\Bigl(\sum_{i \in \iota} X_i\Bigr)\Bigr)^{1/2}.$$ -/
theorem sum_rpow_half_diffRenyiEntropyPowerMeasure_zero_le_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {X : ι → Ω → E}
    (hIndep : ProbabilityTheory.iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) :
    ∑ i, (diffRenyiEntropyPowerMeasure 0 (P.map (X i))) ^ (1 / 2 : ℝ) ≤
      (diffRenyiEntropyPowerMeasure 0 (P.map fun ω ↦ ∑ i, X i ω)) ^ (1 / 2 : ℝ) := by
  have hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (P.map (X i)) P :=
    fun i ↦ ⟨hX i, rfl⟩
  rw [(hasLaw_sum_of_iIndepFun hIndep hLaw).map_eq]
  exact sum_rpow_half_diffRenyiEntropyPowerMeasure_zero_le_piMeasureConv _

/-- Square-root superadditivity $\sum_i x_i^{1/2} \le y^{1/2}$ in `[0, ∞]` implies linear
superadditivity $\sum_i x_i \le y$. -/
theorem sum_le_of_sum_rpow_half_le {ι : Type*} [Fintype ι] {x : ι → ℝ≥0∞} {y : ℝ≥0∞}
    (h : ∑ i, (x i) ^ (1 / 2 : ℝ) ≤ y ^ (1 / 2 : ℝ)) :
    ∑ i, x i ≤ y := by
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, x i ≤ (∑ i ∈ s, (x i) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      set u := (x a) ^ (1 / 2 : ℝ)
      set v := ∑ i ∈ s, (x i) ^ (1 / 2 : ℝ)
      have hu2 : u ^ (2 : ℝ) = x a := by
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by ring, ENNReal.rpow_one]
      have hsq : ∀ z : ℝ≥0∞, z ^ (2 : ℝ) = z * z := fun z ↦ by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, sq]
      calc x a + ∑ i ∈ s, x i
          ≤ u ^ (2 : ℝ) + v ^ (2 : ℝ) := by rw [hu2]; exact add_le_add_right ih _
        _ ≤ (u + v) ^ (2 : ℝ) := by
            rw [hsq u, hsq v, hsq (u + v)]
            calc u * u + v * v ≤ u * u + u * v + (v * u + v * v) := by
                  refine add_le_add le_self_add ?_
                  rw [add_comm (v * u)]
                  exact le_self_add
              _ = (u + v) * (u + v) := by ring
  calc ∑ i, x i ≤ (∑ i, (x i) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := hfin Finset.univ
    _ ≤ (y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow h zero_le_two
    _ = y := by rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by ring, ENNReal.rpow_one]

/-- **Order-$0$ Rényi entropy power superadditivity** (`piMeasureConv` form):
$\sum_{i \in \iota} N_0(\mu_i) \le N_0(\mathrm{piMeasureConv}\,\mu)$. -/
theorem sum_diffRenyiEntropyPowerMeasure_zero_le_piMeasureConv {ι : Type*} [Fintype ι]
    (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)] :
    ∑ i, diffRenyiEntropyPowerMeasure 0 (μ i) ≤
      diffRenyiEntropyPowerMeasure 0 (piMeasureConv μ) :=
  sum_le_of_sum_rpow_half_le (sum_rpow_half_diffRenyiEntropyPowerMeasure_zero_le_piMeasureConv μ)

/-- **Order-$0$ Rényi entropy power superadditivity** (mutually independent random-vector form):
$\sum_{i \in \iota} N_0(P.\mathrm{map}\,(X_i)) \le
  N_0(P.\mathrm{map}\,(\sum_{i \in \iota} X_i))$. -/
theorem sum_diffRenyiEntropyPowerMeasure_zero_le_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {X : ι → Ω → E}
    (hIndep : ProbabilityTheory.iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) :
    ∑ i, diffRenyiEntropyPowerMeasure 0 (P.map (X i)) ≤
      diffRenyiEntropyPowerMeasure 0 (P.map fun ω ↦ ∑ i, X i ω) :=
  sum_le_of_sum_rpow_half_le
    (sum_rpow_half_diffRenyiEntropyPowerMeasure_zero_le_of_iIndepFun hIndep hX)

end OrderZeroEPI

end InformationTheory
end
