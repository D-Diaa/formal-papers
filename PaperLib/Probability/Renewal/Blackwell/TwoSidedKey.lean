module

public import PaperLib.Probability.Renewal.Blackwell.NonLattice
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.Probability.Renewal.DirectlyRiemannIntegrable
import PaperLib.Probability.Renewal.VectorRadon.NonLattice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Probability.Renewal.Lattice.Blackwell
import TauCeti.Probability.Renewal.Lattice.Renewal
import TauCeti.Probability.Renewal.LocalBound

/-!
# Two-Sided Key Renewal Theorem for Finitely Supported Positive Laws

This module proves exponential tail bounds, Neumann series representations, uniform continuity,
and two-sided key renewal asymptotics (non-lattice, lattice, Cesàro, and exponential-defect shift
vanishing) for finitely supported positive renewal laws `discreteRenewalLaw p α`, together with
concrete lattice, non-lattice, and renewal-equation witnesses.

## Main declarations

- `ProbabilityTheory.continuous_periodicRenewalLimit`
- `ProbabilityTheory.eq_integral_renewalMeasure_of_renewalEq`,
  `ProbabilityTheory.eq_tsum_integral_convolutionPower_of_renewalEq`,
  `ProbabilityTheory.uniformContinuous_of_renewalEq`
- `ProbabilityTheory.tendsto_of_renewalEq_nonLattice`,
  `ProbabilityTheory.tendstoUniformlyOn_periodicRenewalLimit_of_renewalEq`,
  `ProbabilityTheory.tendsto_sub_periodicRenewalLimit_of_renewalEq`,
  `ProbabilityTheory.tendsto_cesaro_of_renewalEq`,
  `ProbabilityTheory.tendsto_sub_shift_of_exp_decay_defect`
- `ProbabilityTheory.isLatticeSpan_discreteRenewalLaw_one_two`,
  `ProbabilityTheory.isGreatest_isLatticeSpan_discreteRenewalLaw_one_two`,
  `ProbabilityTheory.isLattice_discreteRenewalLaw_one_two`,
  `ProbabilityTheory.not_isLattice_discreteRenewalLaw_one_sqrt_two`,
  `ProbabilityTheory.exists_renewalEq_witness`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Exponential Tail Bounds, Series Representation, and Uniform Continuity -/

section RenewalSeries

private lemma mean_pos_of_pos {ι : Type*} [Fintype ι] [Nonempty ι] {p α : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hα : ∀ i, 0 < α i) : 0 < ∑ i : ι, p i * α i :=
  Finset.sum_pos (fun i _ ↦ mul_pos (hp i) (hα i)) Finset.univ_nonempty

private lemma renewalLaw_prob_zero_lt_one {ι : Type*} [Fintype ι] {p α : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hα : ∀ i, 0 < α i) :
    IsProbabilityMeasure (discreteRenewalLaw p α) ∧ discreteRenewalLaw p α {0} < 1 :=
  ⟨isProbabilityMeasure_discreteRenewalLaw hp hsum α,
    by rw [discreteRenewalLaw_singleton_zero_eq_zero p hα]; exact zero_lt_one⟩

/-- Continuity of `periodicRenewalLimit p α ℓ z` when `0 < ℓ`, `z` is continuous, and `z` has
two-sided exponential decay. -/
theorem continuous_periodicRenewalLimit {ι : Type*} [Fintype ι] (p α : ι → ℝ)
    {ℓ : ℝ≥0} (hℓ : 0 < ℓ) {z : ℝ → ℝ} (hz_cont : Continuous z)
    (hz_dec : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|)) :
    Continuous (periodicRenewalLimit p α ℓ z) := by
  obtain ⟨C, c, hc, hC⟩ := hz_dec
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_; set M : ℝ := |t₀| + 1
  exact ((continuousOn_tsum
    (fun _ ↦ (hz_cont.comp (continuous_id.add continuous_const)).continuousOn)
    ((summable_exp_neg_int_abs (mul_pos hc hℓ)).mul_left (max C 0 * Real.exp (c * M)))
    fun k t ht ↦ by
      rw [Real.norm_eq_abs]; exact abs_z_add_int_mul_le hc hC hℓ (abs_le.2 ht) k).continuousAt
    (Icc_mem_nhds (by dsimp only [M]; linarith [neg_abs_le t₀])
      (by dsimp only [M]; linarith [le_abs_self t₀]))).const_mul _

private lemma renewalMeasure_Icc_unit_le {F : Measure ℝ≥0} [IsProbabilityMeasure F] (x : ℝ) :
    F.renewalMeasure {u : ℝ≥0 | x ≤ (u : ℝ) ∧ (u : ℝ) ≤ x + 1} ≤
      F.renewalMeasure (Iic 1) := by
  by_cases hx : 0 ≤ x
  · let a : ℝ≥0 := ⟨x, hx⟩
    have hsub : {u : ℝ≥0 | x ≤ (u : ℝ) ∧ (u : ℝ) ≤ x + 1} ⊆ Icc a (a + 1) := fun u hu ↦
      ⟨NNReal.coe_le_coe.1 hu.1,
        NNReal.coe_le_coe.1 (by rw [NNReal.coe_add, NNReal.coe_one]; exact hu.2)⟩
    exact (measure_mono hsub).trans (F.renewalMeasure_Icc_add_le a 1)
  · push Not at hx
    exact measure_mono fun u hu ↦
      NNReal.coe_le_coe.1 (by rw [NNReal.coe_one]; linarith [hu.2])

private lemma lintegral_renewalMeasure_exp_side_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {c : ℝ} (hc : 0 < c) (t R σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∫⁻ u : ℝ≥0 in {u : ℝ≥0 | R ≤ σ * ((u : ℝ) - t)},
        ENNReal.ofReal (Real.exp (-c * |t - (u : ℝ)|)) ∂F.renewalMeasure ≤
      F.renewalMeasure (Iic 1) *
        ENNReal.ofReal (Real.exp (-c * R) / (1 - Real.exp (-c))) := by
  let S (j : ℕ) : Set ℝ≥0 :=
    {u : ℝ≥0 | R + j ≤ σ * ((u : ℝ) - t) ∧ σ * ((u : ℝ) - t) < R + j + 1}
  have hcov : {u : ℝ≥0 | R ≤ σ * ((u : ℝ) - t)} ⊆ ⋃ j : ℕ, S j := fun u hu ↦ by
    have h1 := Nat.floor_le (sub_nonneg.2 hu)
    have h2 := Nat.lt_floor_add_one (σ * ((u : ℝ) - t) - R)
    exact Set.mem_iUnion.2 ⟨⌊σ * ((u : ℝ) - t) - R⌋₊, by dsimp only [S]; constructor <;> linarith⟩
  have hterm (j : ℕ) :
      ∫⁻ u in S j, ENNReal.ofReal (Real.exp (-c * |t - (u : ℝ)|)) ∂F.renewalMeasure ≤
        F.renewalMeasure (Iic 1) * ENNReal.ofReal (Real.exp (-c * (R + j))) := by
    have hS : MeasurableSet (S j) :=
      (measurableSet_le measurable_const (measurable_const.mul
        (measurable_coe_nnreal_real.sub_const t))).inter
        (measurableSet_lt (measurable_const.mul
          (measurable_coe_nnreal_real.sub_const t)) measurable_const)
    have hle : ∀ u ∈ S j, R + j ≤ |t - (u : ℝ)| := fun u hu ↦ by
      rcases hσ with rfl | rfl
      · exact hu.1.trans (by simpa [one_mul, abs_sub_comm] using le_abs_self ((u : ℝ) - t))
      · exact hu.1.trans (by simpa [neg_one_mul, neg_sub] using le_abs_self (t - (u : ℝ)))
    have hmeas : F.renewalMeasure (S j) ≤ F.renewalMeasure (Iic 1) := by
      rcases hσ with rfl | rfl
      · exact (measure_mono fun u (hu : u ∈ S j) ↦
          show t + R + j ≤ (u : ℝ) ∧ (u : ℝ) ≤ t + R + j + 1 from
            ⟨by linarith [hu.1], by linarith [hu.2]⟩).trans (renewalMeasure_Icc_unit_le _)
      · exact (measure_mono fun u (hu : u ∈ S j) ↦
          show t - R - j - 1 ≤ (u : ℝ) ∧ (u : ℝ) ≤ t - R - j - 1 + 1 from
            ⟨by linarith [hu.2], by linarith [hu.1]⟩).trans (renewalMeasure_Icc_unit_le _)
    exact ((setLIntegral_mono' hS fun u hu ↦ ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.2
      (mul_le_mul_of_nonpos_left (hle u hu) (by linarith))).trans_eq
        (by rw [setLIntegral_const, mul_comm])).trans (by gcongr)
  have hEq : (fun j : ℕ ↦ Real.exp (-c * (R + j))) =
      fun j : ℕ ↦ Real.exp (-c * R) * (Real.exp (-c)) ^ j := by
    ext j; rw [← Real.exp_nat_mul, mul_add, Real.exp_add]; ring_nf
  have hgeom : Summable (fun j : ℕ ↦ Real.exp (-c * (R + j))) := by
    rw [hEq]; exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))).mul_left _
  calc ∫⁻ u : ℝ≥0 in {u | R ≤ σ * ((u : ℝ) - t)},
        ENNReal.ofReal (Real.exp (-c * |t - (u : ℝ)|)) ∂F.renewalMeasure
      ≤ ∑' j : ℕ, F.renewalMeasure (Iic 1) * ENNReal.ofReal (Real.exp (-c * (R + j))) :=
        ((lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)).trans (tsum_le_tsum hterm)
    _ = F.renewalMeasure (Iic 1) * ENNReal.ofReal (Real.exp (-c * R) / (1 - Real.exp (-c))) := by
        rw [ENNReal.tsum_mul_left,
          ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hgeom, hEq, tsum_mul_left,
          tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)),
          div_eq_mul_inv]

private lemma lintegral_abs_sub_renewalMeasure_tail_le {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hF : F {0} < 1) {z : ℝ → ℝ} {C c : ℝ} (hc : 0 < c)
    (hC : ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|)) (t R : ℝ) :
    ∫⁻ u : ℝ≥0 in {u : ℝ≥0 | R ≤ |t - (u : ℝ)|}, ENNReal.ofReal |z (t - (u : ℝ))|
        ∂F.renewalMeasure ≤
      ENNReal.ofReal (max C 0 * (2 * F.renewalMeasure.real (Iic 1) / (1 - Real.exp (-c))) *
        Real.exp (-c * R)) := by
  have hU_fin : F.renewalMeasure (Iic 1) ≠ ∞ := (F.renewalMeasure_Iic_lt_top hF 1).ne
  have h1mc : 0 < 1 - Real.exp (-c) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hcov : {u : ℝ≥0 | R ≤ |t - (u : ℝ)|} ⊆
      {u : ℝ≥0 | R ≤ 1 * ((u : ℝ) - t)} ∪ {u : ℝ≥0 | R ≤ -1 * ((u : ℝ) - t)} := fun u hu ↦ by
    rcases le_total t (u : ℝ) with htu | hut
    · exact Or.inl (by simpa [abs_of_nonpos (sub_nonpos.2 htu), neg_sub] using hu)
    · exact Or.inr (by simpa [abs_of_nonneg (sub_nonneg.2 hut)] using hu)
  have htail_exp : ∫⁻ u : ℝ≥0 in {u : ℝ≥0 | R ≤ |t - (u : ℝ)|},
        ENNReal.ofReal (Real.exp (-c * |t - (u : ℝ)|)) ∂F.renewalMeasure ≤
      ENNReal.ofReal
        (2 * F.renewalMeasure.real (Iic 1) / (1 - Real.exp (-c)) * Real.exp (-c * R)) := by
    calc ∫⁻ u : ℝ≥0 in {u | R ≤ |t - (u : ℝ)|},
          ENNReal.ofReal (Real.exp (-c * |t - (u : ℝ)|)) ∂F.renewalMeasure
        ≤ _ := (lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)
      _ ≤ F.renewalMeasure (Iic 1) * ENNReal.ofReal (Real.exp (-c * R) / (1 - Real.exp (-c))) +
          F.renewalMeasure (Iic 1) * ENNReal.ofReal (Real.exp (-c * R) / (1 - Real.exp (-c))) :=
          add_le_add (lintegral_renewalMeasure_exp_side_le hc t R 1 (Or.inl rfl))
            (lintegral_renewalMeasure_exp_side_le hc t R (-1) (Or.inr rfl))
      _ = ENNReal.ofReal
            (2 * F.renewalMeasure.real (Iic 1) / (1 - Real.exp (-c)) * Real.exp (-c * R)) := by
          rw [← two_mul, ← ENNReal.ofReal_toReal hU_fin, ← Measure.real_def,
            ← ENNReal.ofReal_mul (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul zero_le_two]
          congr 1; ring
  have hmono :
      ∫⁻ u : ℝ≥0 in {u | R ≤ |t - (u : ℝ)|}, ENNReal.ofReal |z (t - (u : ℝ))| ∂F.renewalMeasure ≤
      ENNReal.ofReal (max C 0) * ∫⁻ u : ℝ≥0 in {u | R ≤ |t - (u : ℝ)|},
        ENNReal.ofReal (Real.exp (-c * |t - (u : ℝ)|)) ∂F.renewalMeasure := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono' (measurableSet_le measurable_const (by fun_prop)) fun u _ ↦ ?_
    rw [← ENNReal.ofReal_mul (le_max_right C 0)]
    exact ENNReal.ofReal_le_ofReal
      ((hC _).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le))
  refine hmono.trans ((mul_le_mul_of_nonneg_left htail_exp (by simp)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (le_max_right C 0)]; congr 1; ring

private lemma integrable_sub_renewalMeasure {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hF : F {0} < 1) {z : ℝ → ℝ} (hz_cont : Continuous z)
    (hz_dec : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|)) (t : ℝ) :
    Integrable (fun u : ℝ≥0 ↦ z (t - (u : ℝ))) F.renewalMeasure := by
  obtain ⟨C, c, hc, hC⟩ := hz_dec
  refine ⟨(hz_cont.comp (continuous_const.sub NNReal.continuous_coe)).aestronglyMeasurable, ?_⟩
  have hbd := lintegral_abs_sub_renewalMeasure_tail_le hF hc hC t 0
  rw [show ({u : ℝ≥0 | (0 : ℝ) ≤ |t - (u : ℝ)|} : Set ℝ≥0) = Set.univ from by ext; simp,
    setLIntegral_univ] at hbd
  exact lt_of_le_of_lt (le_trans (lintegral_mono fun u ↦ by rw [Real.eNorm_eq_ofReal_abs]) hbd)
    ENNReal.ofReal_lt_top

private lemma setIntegral_abs_sub_renewalMeasure_tail_le {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hF : F {0} < 1) {z : ℝ → ℝ} (hz_cont : Continuous z)
    {C c : ℝ} (hc : 0 < c) (hC : ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|)) (t R : ℝ) :
    ∫ u : ℝ≥0 in {u : ℝ≥0 | R ≤ |t - (u : ℝ)|}, |z (t - (u : ℝ))| ∂F.renewalMeasure ≤
      max C 0 * (2 * F.renewalMeasure.real (Iic 1) / (1 - Real.exp (-c))) *
        Real.exp (-c * R) := by
  have hint := (integrable_sub_renewalMeasure hF hz_cont ⟨C, c, hc, hC⟩ t).abs
  have h1mc : 0 < 1 - Real.exp (-c) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
    hint.aestronglyMeasurable.restrict]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  simpa only [Real.eNorm_eq_ofReal_abs] using lintegral_abs_sub_renewalMeasure_tail_le hF hc hC t R

/-- **Exact renewal measure representation**: if `f, z : ℝ → ℝ` are continuous, `f` is bounded
on `ℝ` with `f t → 0` as `t → -∞`, `z` has two-sided exponential decay, and
`f t = z t + ∑ i, p i * f (t - α i)` for a finitely supported positive step law `(p, α)`, then
`f t = ∫ u : ℝ≥0, z (t - u) ∂(discreteRenewalLaw p α).renewalMeasure`. -/
theorem eq_integral_renewalMeasure_of_renewalEq {ι : Type*} [Fintype ι] [Nonempty ι]
    {p α : ι → ℝ} (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) (hα : ∀ i, 0 < α i)
    {f z : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ M, ∀ t, |f t| ≤ M)
    (hf_bot : Tendsto f atBot (𝓝 0)) (hz_cont : Continuous z)
    (hz_dec : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|))
    (heq : ∀ t : ℝ, f t = z t + ∑ i : ι, p i * f (t - α i)) (t : ℝ) :
    f t = ∫ u : ℝ≥0, z (t - (u : ℝ)) ∂(discreteRenewalLaw p α).renewalMeasure := by
  set ϑ := discreteRenewalLaw p α
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp i).le
  have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ (hα i).le
  obtain ⟨_, hϑ0⟩ := renewalLaw_prob_zero_lt_one hp_nn hsum hα
  obtain ⟨M, hM⟩ := hf_bdd
  have hiter (N : ℕ) : ∀ s : ℝ,
      f s = (∑ n ∈ Finset.range N, ∫ u : ℝ≥0, z (s - (u : ℝ)) ∂(ϑ.convolutionPower n)) +
        ∫ u : ℝ≥0, f (s - (u : ℝ)) ∂(ϑ.convolutionPower N) := by
    induction N with
    | zero => intro s; simp [Measure.convolutionPower_zero, integral_dirac]
    | succ N ih =>
      intro s; rw [ih s, Finset.sum_range_succ, add_assoc]; congr 1
      have hint_z := (integrable_sub_renewalMeasure hϑ0 hz_cont hz_dec s).mono_measure
        (Measure.convolutionPower_le_renewalMeasure ϑ N)
      have hint_f : Integrable (fun u : ℝ≥0 ↦ f (s - (u : ℝ))) (ϑ.convolutionPower (N + 1)) :=
        Integrable.of_bound (by fun_prop) (max M 0) (Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs]; exact (hM _).trans (le_max_left _ _))
      have hstep_conv : ∫ u : ℝ≥0, f (s - (u : ℝ)) ∂(ϑ.convolutionPower (N + 1)) =
          ∫ x : ℝ≥0, ∑ i : ι, p i * f (s - (x : ℝ) - α i) ∂(ϑ.convolutionPower N) := by
        rw [Measure.convolutionPower_succ] at hint_f ⊢; rw [integral_conv hint_f]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
        rw [integral_discreteRenewalLaw_of_nonneg hp_nn α (by fun_prop)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [NNReal.coe_add, Real.coe_toNNReal _ (hα_nn i)]; ring_nf
      have hint_sum : Integrable (fun x : ℝ≥0 ↦ ∑ i : ι, p i * f (s - (x : ℝ) - α i))
          (ϑ.convolutionPower N) :=
        integrable_finsetSum _ fun i _ ↦ Integrable.of_bound (by fun_prop)
          (|p i| * max M 0) (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _)) (abs_nonneg _))
      rw [hstep_conv, ← integral_add hint_z hint_sum]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ heq (s - (x : ℝ)))
  obtain ⟨α_min, hα_min_pos, hae_min⟩ :=
    ae_ge_nsmul_convolutionPower_discreteRenewalLaw hp_nn hsum hα
  have htail_zero :
      Tendsto (fun N : ℕ ↦ ∫ u : ℝ≥0, f (t - (u : ℝ)) ∂(ϑ.convolutionPower N)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨B, hB⟩ := eventually_atBot.1 (hf_bot.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
    obtain ⟨N, hN⟩ := exists_nat_gt ((t - B) / (α_min : ℝ))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmul : t - B < (n : ℝ) * (α_min : ℝ) :=
      (div_lt_iff₀ (NNReal.coe_pos.2 hα_min_pos)).1 (lt_of_lt_of_le hN (Nat.cast_le.2 hn))
    have hnorm : ∀ᵐ u : ℝ≥0 ∂(ϑ.convolutionPower n), ‖f (t - (u : ℝ))‖ ≤ ε / 2 := by
      filter_upwards [hae_min n] with u hu
      have huR : (n : ℝ) * (α_min : ℝ) ≤ (u : ℝ) := by exact_mod_cast (mem_Ici.1 hu)
      have hdist := hB (t - (u : ℝ)) (by linarith); rw [Real.dist_eq, sub_zero] at hdist
      rw [Real.norm_eq_abs]; exact hdist.le
    have hbd := norm_integral_le_of_norm_le_const (μ := ϑ.convolutionPower n) hnorm
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one] at hbd
    simpa only [Real.dist_eq, sub_zero, Real.norm_eq_abs] using hbd.trans_lt (half_lt_self hε)
  have hpartial_lim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      ∫ u : ℝ≥0, z (t - (u : ℝ)) ∂(ϑ.convolutionPower n)) atTop (𝓝 (f t)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := f t)).sub htail_zero).congr
      fun N ↦ by linarith [hiter N t]
  have hint_sum :
      Integrable (fun u : ℝ≥0 ↦ z (t - (u : ℝ))) (Measure.sum ϑ.convolutionPower) := by
    simpa only [← Measure.renewalMeasure_def] using
      integrable_sub_renewalMeasure hϑ0 hz_cont hz_dec t
  exact tendsto_nhds_unique hpartial_lim <| by
    rw [Measure.renewalMeasure_def]; exact (hasSum_integral_measure hint_sum).tendsto_sum_nat

/-- **Neumann series representation**: under the hypotheses of
`eq_integral_renewalMeasure_of_renewalEq`, `f t` equals the infinite convolution-power series
`∑' n : ℕ, ∫ u : ℝ≥0, z (t - u) ∂((discreteRenewalLaw p α).convolutionPower n)`. -/
theorem eq_tsum_integral_convolutionPower_of_renewalEq {ι : Type*} [Fintype ι] [Nonempty ι]
    {p α : ι → ℝ} (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) (hα : ∀ i, 0 < α i)
    {f z : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ M, ∀ t, |f t| ≤ M)
    (hf_bot : Tendsto f atBot (𝓝 0)) (hz_cont : Continuous z)
    (hz_dec : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|))
    (heq : ∀ t : ℝ, f t = z t + ∑ i : ι, p i * f (t - α i)) (t : ℝ) :
    f t = ∑' n : ℕ,
      ∫ u : ℝ≥0, z (t - (u : ℝ)) ∂((discreteRenewalLaw p α).convolutionPower n) := by
  obtain ⟨_, hϑ0⟩ := renewalLaw_prob_zero_lt_one (fun i ↦ (hp i).le) hsum hα
  have hint_U := integrable_sub_renewalMeasure hϑ0 hz_cont hz_dec t
  rw [eq_integral_renewalMeasure_of_renewalEq hp hsum hα hf_cont hf_bdd hf_bot hz_cont hz_dec
    heq t, Measure.renewalMeasure_def]
  rw [Measure.renewalMeasure_def] at hint_U; exact integral_sum_measure hint_U

/-- **Uniform continuity of bounded two-sided renewal solutions**: under the hypotheses of
`eq_integral_renewalMeasure_of_renewalEq`, `f` is uniformly continuous on `ℝ`. -/
theorem uniformContinuous_of_renewalEq {ι : Type*} [Fintype ι] [Nonempty ι]
    {p α : ι → ℝ} (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) (hα : ∀ i, 0 < α i)
    {f z : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ M, ∀ t, |f t| ≤ M)
    (hf_bot : Tendsto f atBot (𝓝 0)) (hz_cont : Continuous z)
    (hz_dec : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|))
    (heq : ∀ t : ℝ, f t = z t + ∑ i : ι, p i * f (t - α i)) :
    UniformContinuous f := by
  set ϑ := discreteRenewalLaw p α
  obtain ⟨_, hϑ0⟩ := renewalLaw_prob_zero_lt_one (fun i ↦ (hp i).le) hsum hα
  obtain ⟨C, c, hc, hC⟩ := hz_dec
  rw [Metric.uniformContinuous_iff]; intro ε hε
  set K_tail : ℝ := max C 0 * (2 * ϑ.renewalMeasure.real (Iic 1) / (1 - Real.exp (-c)))
  have h1mc : 0 < 1 - Real.exp (-c) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  obtain ⟨R, hR_pos, hR_tail⟩ :=
    exists_exp_tail_lt (by positivity : 0 ≤ K_tail) hc (by positivity : 0 < ε / 4)
  let L_win : ℝ≥0 := ⟨2 * R + 2, by positivity⟩
  set M_U : ℝ := ϑ.renewalMeasure.real (Iic L_win) + 1
  have hM_U_pos : 0 < M_U := by
    linarith [measureReal_nonneg (μ := ϑ.renewalMeasure) (s := Iic L_win)]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.1
    (uniformContinuous_of_exp_decay_abs hz_cont ⟨C, c, hc, hC⟩) (ε / (4 * M_U)) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun {t s} hts ↦ ?_⟩
  rw [Real.dist_eq] at hts ⊢
  rw [eq_integral_renewalMeasure_of_renewalEq hp hsum hα hf_cont hf_bdd hf_bot hz_cont
      ⟨C, c, hc, hC⟩ heq t,
    eq_integral_renewalMeasure_of_renewalEq hp hsum hα hf_cont hf_bdd hf_bot hz_cont
      ⟨C, c, hc, hC⟩ heq s]
  have hint_t := integrable_sub_renewalMeasure hϑ0 hz_cont ⟨C, c, hc, hC⟩ t
  have hint_s := integrable_sub_renewalMeasure hϑ0 hz_cont ⟨C, c, hc, hC⟩ s
  rw [← integral_sub hint_t hint_s]
  let A : Set ℝ≥0 := {u : ℝ≥0 | |t - (u : ℝ)| < R + 1}
  let a : ℝ≥0 := (max 0 (t - R - 1)).toNNReal
  have hA_sub : A ⊆ Icc a (a + L_win) := fun u (hu : |t - (u : ℝ)| < R + 1) ↦ by
    have habs := abs_lt.1 hu
    have ha_coe : (a : ℝ) = max 0 (t - R - 1) := Real.coe_toNNReal _ (le_max_left _ _)
    exact ⟨NNReal.coe_le_coe.1 (by rw [ha_coe]; exact max_le u.coe_nonneg (by linarith)),
      NNReal.coe_le_coe.1 (by
        rw [NNReal.coe_add, ha_coe]; change (u : ℝ) ≤ max 0 (t - R - 1) + (2 * R + 2)
        linarith [le_max_right (0 : ℝ) (t - R - 1)])⟩
  have hU_A : ϑ.renewalMeasure A ≤ ϑ.renewalMeasure (Iic L_win) :=
    (measure_mono hA_sub).trans (ϑ.renewalMeasure_Icc_add_le a L_win)
  have hU_A_fin : ϑ.renewalMeasure A ≠ ∞ :=
    ne_top_of_le_ne_top (ϑ.renewalMeasure_Iic_lt_top hϑ0 _).ne hU_A
  have hU_A_real : ϑ.renewalMeasure.real A ≤ M_U := by
    have h1 := ENNReal.toReal_mono (ϑ.renewalMeasure_Iic_lt_top hϑ0 _).ne hU_A
    change ϑ.renewalMeasure.real A ≤ ϑ.renewalMeasure.real (Iic L_win) + 1
    rw [Measure.real_def, Measure.real_def]; linarith
  have hsplit := integral_add_compl
    (measurableSet_lt (by fun_prop) measurable_const : MeasurableSet A) (hint_t.sub hint_s)
  simp only [Pi.sub_apply] at hsplit; rw [← hsplit]
  have hA_bound : |∫ u in A, (z (t - (u : ℝ)) - z (s - (u : ℝ))) ∂ϑ.renewalMeasure| ≤ ε / 4 := by
    have h1 := norm_setIntegral_le_of_norm_le_const hU_A_fin.lt_top (C := ε / (4 * M_U))
      fun u _ ↦ by
        rw [Real.norm_eq_abs]
        exact (@hδ₀ (t - (u : ℝ)) (s - (u : ℝ)) (by
          rw [Real.dist_eq, sub_sub_sub_cancel_right]; exact hts.trans_le (min_le_left _ _))).le
    rw [Real.norm_eq_abs] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left hU_A_real (by positivity))).trans_eq
      (by field_simp [hM_U_pos.ne'])
  have hAc_sub_t : Aᶜ ⊆ {u : ℝ≥0 | R ≤ |t - (u : ℝ)|} :=
    fun u (hu : ¬ |t - (u : ℝ)| < R + 1) ↦ show R ≤ |t - (u : ℝ)| from
      le_trans (by linarith) (not_lt.1 hu)
  have hAc_sub_s : Aᶜ ⊆ {u : ℝ≥0 | R ≤ |s - (u : ℝ)|} :=
    fun u (hu : ¬ |t - (u : ℝ)| < R + 1) ↦ by
      have h1 := abs_add_le (t - s) (s - (u : ℝ)); rw [sub_add_sub_cancel] at h1
      change R ≤ |s - (u : ℝ)|; linarith [not_lt.1 hu, hts.trans_le (min_le_right δ₀ 1)]
  have hAc_bound :
      |∫ u in Aᶜ, (z (t - (u : ℝ)) - z (s - (u : ℝ))) ∂ϑ.renewalMeasure| < ε / 2 := by
    have htail (w : ℝ) (hw : Integrable (fun u : ℝ≥0 ↦ z (w - (u : ℝ))) ϑ.renewalMeasure)
        (hsub : Aᶜ ⊆ {u : ℝ≥0 | R ≤ |w - (u : ℝ)|}) :
        ∫ u in Aᶜ, |z (w - (u : ℝ))| ∂ϑ.renewalMeasure < ε / 4 :=
      ((setIntegral_mono_set hw.abs.integrableOn (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hsub.eventuallySubset).trans
        (setIntegral_abs_sub_renewalMeasure_tail_le hϑ0 hz_cont hc hC w R)).trans_lt hR_tail
    have hnorm : |∫ u in Aᶜ, (z (t - (u : ℝ)) - z (s - (u : ℝ))) ∂ϑ.renewalMeasure| ≤
        ∫ u in Aᶜ, |z (t - (u : ℝ))| ∂ϑ.renewalMeasure +
          ∫ u in Aᶜ, |z (s - (u : ℝ))| ∂ϑ.renewalMeasure := by
      calc |∫ u in Aᶜ, (z (t - (u : ℝ)) - z (s - (u : ℝ))) ∂ϑ.renewalMeasure|
          ≤ ∫ u in Aᶜ, |z (t - (u : ℝ)) - z (s - (u : ℝ))| ∂ϑ.renewalMeasure := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun u : ℝ≥0 ↦ z (t - (u : ℝ)) - z (s - (u : ℝ)))
        _ ≤ ∫ u in Aᶜ, (|z (t - (u : ℝ))| + |z (s - (u : ℝ))|) ∂ϑ.renewalMeasure :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (hint_t.abs.integrableOn.add hint_s.abs.integrableOn)
              (Eventually.of_forall fun _ ↦ abs_sub _ _)
        _ = _ := integral_add hint_t.abs.integrableOn hint_s.abs.integrableOn
    linarith [htail t hint_t hAc_sub_t, htail s hint_s hAc_sub_s]
  exact (abs_add_le _ _).trans_lt (by linarith)

end RenewalSeries

/-! ### 2. Two-Sided Key Renewal Theorem: Non-Lattice, Lattice, Cesàro, and Defect Shifts -/

section TwoSidedKeyRenewal

private lemma isDirectlyRiemannIntegrable_indicator_Ioc_shift {z : ℝ → ℝ}
    (hz_cont : Continuous z) {R : ℝ} (hR : 0 < R) :
    IsDirectlyRiemannIntegrable (Set.indicator (Set.Ioc 0 (2 * R)) (fun y ↦ z (y - R))) := by
  have hg_cont : Continuous (fun y : ℝ ↦ z (y - R)) :=
    hz_cont.comp (continuous_id.sub continuous_const)
  refine ⟨fun a b ↦ ?_, ?_⟩
  · have hfr : volume (frontier (Set.Ioc (0 : ℝ) (2 * R))) = 0 := by
      rw [frontier_Ioc (by linarith)]
      exact (Set.toFinite ({0, 2 * R} : Set ℝ)).countable.measure_zero volume
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hg_cont.abs.continuousOn
    exact isRiemannIntegrableOn_indicator_of_measure_frontier_zero hfr
      ⟨B, fun x hx ↦ hB ⟨x, hx, rfl⟩⟩ (Eventually.of_forall fun _ ↦ hg_cont.continuousAt)
  · obtain ⟨B, hB⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * R)).bddAbove_image hg_cont.abs.continuousOn
    refine summableUnitIntervalSup_of_bdd_support_Icc (a := 0) (b := 2 * R) (C := max B 0)
      (fun x hx ↦ ?_)
      (fun _ hx ↦ Set.indicator_of_notMem (fun h ↦ hx (Set.Ioc_subset_Icc_self h)) _)
    by_cases hmem : x ∈ Set.Ioc (0 : ℝ) (2 * R)
    · rw [Set.indicator_of_mem hmem]; exact (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hmem, abs_zero]; exact le_max_right _ _

private lemma tendsto_setIntegral_Ioc_symm {z : ℝ → ℝ} (hz_int : Integrable z volume) :
    Tendsto (fun R : ℝ ↦ ∫ x in Set.Ioc (-R) R, z x) atTop (𝓝 (∫ x : ℝ, z x)) :=
  (tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun R x ↦ Set.indicator (Set.Ioc (-R) R) z x) (f := z) (bound := fun x ↦ |z x|)
    (Eventually.of_forall fun R ↦ hz_int.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; by_cases hx : x ∈ Set.Ioc (-R) R <;> simp [hx])
    hz_int.abs (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop |x|] with R hR
      rw [Set.indicator_of_mem (show x ∈ Set.Ioc (-R) R from
        ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩)])).congr
    fun R ↦ integral_indicator measurableSet_Ioc

/-- **Non-lattice two-sided key renewal theorem**: under the hypotheses of
`eq_integral_renewalMeasure_of_renewalEq`, if `discreteRenewalLaw p α` is non-lattice, then
`f t → (∑ i, p i * α i)⁻¹ * ∫ x, z x` as `t → ∞`. -/
theorem tendsto_of_renewalEq_nonLattice {ι : Type*} [Fintype ι] [Nonempty ι]
    {p α : ι → ℝ} (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) (hα : ∀ i, 0 < α i)
    (hnonlat : ¬ (discreteRenewalLaw p α).IsLattice)
    {f z : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ M, ∀ t, |f t| ≤ M)
    (hf_bot : Tendsto f atBot (𝓝 0)) (hz_cont : Continuous z)
    (hz_dec : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|))
    (heq : ∀ t : ℝ, f t = z t + ∑ i : ι, p i * f (t - α i)) :
    Tendsto f atTop (𝓝 ((∑ i : ι, p i * α i)⁻¹ * ∫ x : ℝ, z x)) := by
  set ϑ := discreteRenewalLaw p α
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp i).le
  have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ (hα i).le
  obtain ⟨_, hϑ0⟩ := renewalLaw_prob_zero_lt_one hp_nn hsum hα
  have hm_pos : 0 < ∑ i : ι, p i * α i := mean_pos_of_pos hp hα
  set m : ℝ := ∑ i : ι, p i * α i
  obtain ⟨C, c, hc, hC⟩ := hz_dec
  have hz_int : Integrable z volume := integrable_of_exp_decay_abs hz_cont ⟨C, c, hc, hC⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  set K_tail : ℝ := max C 0 * (2 * ϑ.renewalMeasure.real (Iic 1) / (1 - Real.exp (-c)))
  have h1mc : 0 < 1 - Real.exp (-c) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  obtain ⟨R₁, hR₁_pos, hR₁_bd⟩ :=
    exists_exp_tail_lt (by positivity : 0 ≤ K_tail) hc (by positivity : 0 < ε / 3)
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.1 (tendsto_setIntegral_Ioc_symm hz_int)
    (m * (ε / 3)) (by positivity)
  set R : ℝ := max R₁ R₂
  have hR_pos : 0 < R := lt_of_lt_of_le hR₁_pos (le_max_left _ _)
  have htail_R : K_tail * Real.exp (-c * R) < ε / 3 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [le_max_left R₁ R₂]))
      (by positivity)).trans_lt hR₁_bd
  have hIoc_R : m⁻¹ * |(∫ x in Set.Ioc (-R) R, z x) - ∫ x : ℝ, z x| < ε / 3 := by
    have h1 := hR₂ R (le_max_right _ _); rw [Real.dist_eq] at h1
    exact (mul_lt_mul_of_pos_left h1 (inv_pos.2 hm_pos)).trans_eq (by field_simp [hm_pos.ne'])
  let g_R : ℝ → ℝ := Set.indicator (Set.Ioc 0 (2 * R)) (fun y ↦ z (y - R))
  let W : Matrix Unit Unit (Measure ℝ) := fun _ _ ↦ ϑ.renewalMeasure.map ((↑) : ℝ≥0 → ℝ)
  have hU_loc : IsLocallyFiniteMeasure (ϑ.renewalMeasure.map ((↑) : ℝ≥0 → ℝ)) := by
    have := ϑ.isLocallyFiniteMeasure_renewalMeasure hϑ0
    have := ϑ.renewalMeasure.isFiniteMeasureOnCompacts_map_of_isProperMap
      NNReal.isClosedEmbedding_coe.isProperMap
    infer_instance
  have hW_lim : ∀ _ _ : Unit, ∀ h > 0,
      Tendsto (fun x : ℝ ↦ (W () ()).real (Set.Ioc x (x + h))) atTop (𝓝 (h * m⁻¹)) := by
    intro _ _ h hh; let d : ℝ≥0 := ⟨h, hh.le⟩
    have hmean_eq : ((∫⁻ u, (u : ℝ≥0∞) ∂ϑ)⁻¹).toReal = m⁻¹ := by
      rw [lintegral_coe_discreteRenewalLaw hp_nn hα_nn, ← ENNReal.ofReal_inv_of_pos hm_pos,
        ENNReal.toReal_ofReal (inv_pos.2 hm_pos).le]
    have htoNN : Tendsto Real.toNNReal atTop atTop := tendsto_atTop.2 fun b ↦
      eventually_atTop.2 ⟨(b : ℝ), fun x hx ↦
        NNReal.coe_le_coe.1 (hx.trans (Real.le_coe_toNNReal x))⟩
    have hbw' : Tendsto ((fun t ↦ ϑ.renewalMeasure.real (Ioc t (t + d))) ∘ Real.toNNReal)
        atTop (𝓝 (h * m⁻¹)) := by
      convert (ϑ.tendsto_renewalMeasure_Ioc_of_not_isLattice hnonlat d).comp htoNN using 2
      rw [hmean_eq]; change h * m⁻¹ = m⁻¹ * h; ring
    refine hbw'.congr' ?_; filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, W, Measure.real_def]
    rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Ioc]; congr 2; ext u
    simp only [Set.mem_preimage, Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
    rw [NNReal.coe_add, Real.coe_toNNReal x hx]; rfl
  have hconv_lim := tendsto_radonRenewal_nonLattice_of_blackwell (W := W) (B := fun _ _ ↦ m⁻¹)
    (fun _ _ ↦ hU_loc) hW_lim (z := fun _ ↦ g_R)
    (fun _ ↦ isDirectlyRiemannIntegrable_indicator_Ioc_shift hz_cont hR_pos)
    (fun _ ↦ (hz_cont.comp (continuous_id.sub continuous_const)).measurable.indicator
      measurableSet_Ioc)
    (fun _ y hy ↦ Set.indicator_of_notMem
      (fun hy' ↦ absurd (Set.mem_Ioc.1 hy').1 (not_lt.2 hy.le)) _) ()
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hconv_lim
  have hg_int_eq : ∫ y in Set.Ioi (0 : ℝ), g_R y = ∫ x in Set.Ioc (-R) R, z x := by
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_comm, Set.Ioc_inter_Ioi, max_self,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_comp_sub_right z R]
    simp [sub_eq_add_neg, show 2 * R + -R = R by ring]
  have hconv_lim' : Tendsto (fun t : ℝ ↦ ∫ u : ℝ≥0, g_R (t + R - (u : ℝ)) ∂ϑ.renewalMeasure)
      atTop (𝓝 (m⁻¹ * ∫ x in Set.Ioc (-R) R, z x)) := by
    have h1 := hconv_lim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := R)))
    rw [hg_int_eq] at h1; refine h1.congr fun t ↦ ?_
    dsimp only [Function.comp_apply, id_eq]; rw [matrixConvVec_apply]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, W]
    rw [NNReal.isClosedEmbedding_coe.setIntegral_map (Set.Ici 0) (f := fun y ↦ g_R (t + R - y)),
      show ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ici 0 = Set.univ from Set.eq_univ_of_forall (·.coe_nonneg),
      setIntegral_univ]
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1 hconv_lim' (ε / 3) (by linarith)
  refine ⟨max T₁ R, fun t ht ↦ ?_⟩
  have h1 := hT₁ t ((le_max_left _ _).trans ht); rw [Real.dist_eq] at h1
  have hf_eq := eq_integral_renewalMeasure_of_renewalEq hp hsum hα hf_cont hf_bdd hf_bot hz_cont
    ⟨C, c, hc, hC⟩ heq t
  have hint_zU := integrable_sub_renewalMeasure hϑ0 hz_cont ⟨C, c, hc, hC⟩ t
  let S : Set ℝ≥0 := {u : ℝ≥0 | ¬ (t - R ≤ (u : ℝ) ∧ (u : ℝ) < t + R)}
  have hS_meas : MeasurableSet S :=
    ((measurableSet_le measurable_const measurable_coe_nnreal_real).inter
      (measurableSet_lt measurable_coe_nnreal_real measurable_const)).compl
  have hS_sub : S ⊆ {u : ℝ≥0 | R ≤ |t - (u : ℝ)|} := fun u hu ↦
    not_lt.1 fun (hlt : |t - (u : ℝ)| < R) ↦
      hu (by have := abs_lt.1 hlt; exact ⟨by linarith, by linarith⟩)
  have hmem_S (u : ℝ≥0) : u ∈ S ↔ t + R - (u : ℝ) ∉ Set.Ioc (0 : ℝ) (2 * R) :=
    ⟨fun hu ⟨h1', h2'⟩ ↦ hu ⟨by linarith, by linarith⟩,
      fun h ⟨h1', h2'⟩ ↦ h ⟨by linarith, by linarith⟩⟩
  have hg_eq : (fun u : ℝ≥0 ↦ g_R (t + R - (u : ℝ))) =
      Set.indicator Sᶜ (fun u : ℝ≥0 ↦ z (t - (u : ℝ))) := by
    ext u; by_cases hu : u ∈ S <;> dsimp only [g_R]
    · simp [(hmem_S u).1 hu, notMem_compl_iff.2 hu]
    · rw [Set.indicator_of_mem (not_not.1 (mt (hmem_S u).2 hu)),
        Set.indicator_of_mem (mem_compl hu)]
      congr 1; ring
  have hint_gU : Integrable (fun u : ℝ≥0 ↦ g_R (t + R - (u : ℝ))) ϑ.renewalMeasure :=
    hg_eq ▸ hint_zU.indicator hS_meas.compl
  have hsub_ind : (fun u : ℝ≥0 ↦ z (t - (u : ℝ)) - g_R (t + R - (u : ℝ))) =
      Set.indicator S (fun u : ℝ≥0 ↦ z (t - (u : ℝ))) := by
    ext u; rw [congrFun hg_eq u]; by_cases hu : u ∈ S <;> simp [hu]
  have hdiff_tail : |f t - ∫ u : ℝ≥0, g_R (t + R - (u : ℝ)) ∂ϑ.renewalMeasure| < ε / 3 := by
    rw [hf_eq, ← integral_sub hint_zU hint_gU, hsub_ind, integral_indicator hS_meas]
    have hnorm : |∫ u in S, z (t - (u : ℝ)) ∂ϑ.renewalMeasure| ≤
        ∫ u in S, |z (t - (u : ℝ))| ∂ϑ.renewalMeasure := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := ϑ.renewalMeasure.restrict S) (fun u : ℝ≥0 ↦ z (t - (u : ℝ)))
    exact ((hnorm.trans (setIntegral_mono_set hint_zU.abs.integrableOn
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hS_sub.eventuallySubset)).trans
      (setIntegral_abs_sub_renewalMeasure_tail_le hϑ0 hz_cont hc hC t R)).trans_lt htail_R
  rw [Real.dist_eq, show f t - m⁻¹ * ∫ x : ℝ, z x =
      (f t - ∫ u : ℝ≥0, g_R (t + R - (u : ℝ)) ∂ϑ.renewalMeasure) +
      ((∫ u : ℝ≥0, g_R (t + R - (u : ℝ)) ∂ϑ.renewalMeasure) -
        m⁻¹ * ∫ x in Set.Ioc (-R) R, z x) +
      m⁻¹ * ((∫ x in Set.Ioc (-R) R, z x) - ∫ x : ℝ, z x) by ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_of_pos (inv_pos.2 hm_pos)]
  exact lt_of_le_of_lt (add_le_add (abs_add_le _ _) le_rfl) (by linarith)

private lemma tsum_int_split_le_gt {f : ℤ → ℝ} (hf : Summable f) (n : ℕ) :
    ∑' j : ℤ, f j = (∑' k : ℕ, f ((n : ℤ) - k)) + (∑' r : ℕ, f ((n : ℤ) + 1 + r)) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun k : ℕ ↦ (n : ℤ) - k) (fun r : ℕ ↦ (n : ℤ) + 1 + r)
      invFun := fun j ↦ if j ≤ n then Sum.inl (n - j).toNat else Sum.inr (j - n - 1).toNat
      left_inv := fun s ↦ by
        rcases s with k | r
        · simp
        · have hnot : ¬ (n : ℤ) + 1 + (r : ℤ) ≤ (n : ℤ) := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceIte]; congr 1; omega
      right_inv := fun j ↦ by
        by_cases hj : j ≤ (n : ℤ) <;> simp only [hj, ↓reduceIte, Sum.elim_inl, Sum.elim_inr] <;>
          rw [Int.toNat_of_nonneg (by omega)] <;> omega }
  have hcomp : Summable (f ∘ e) := hf.comp_injective e.injective
  rw [← e.tsum_eq f]
  exact (hcomp.comp_injective Sum.inl_injective).tsum_sum (hcomp.comp_injective Sum.inr_injective)

private lemma lattice_series_diff_bound {w : ℕ → ℝ} {L W_diff a M_z S_z ε : ℝ}
    (ha : 0 < a) (hM_z_nn : 0 ≤ M_z) (hW_diff_nn : 0 ≤ W_diff) (hS_z_nn : 0 ≤ S_z)
    (hε : 0 < ε) (hw_bdd : ∀ k, |w k - L| ≤ W_diff) {g : ℤ → ℝ} (hg_sum : Summable g)
    (hg_bound : ∀ j : ℤ, |g j| ≤ M_z * Real.exp (-a * |(j : ℝ)|))
    (hS_z : ∑' j : ℤ, M_z * Real.exp (-a * |(j : ℝ)|) ≤ S_z) {K n : ℕ} (hnK : K ≤ n)
    (hpart1_bd : (W_diff * K * M_z) * Real.exp (-a * ((n - K : ℕ) : ℝ)) < ε / 3)
    (hw_eps : ∀ k, K ≤ k → |w k - L| ≤ ε / (3 * (S_z + 1)))
    (hpart3_bd : (|L| * M_z / (1 - Real.exp (-a))) * Real.exp (-a * (n : ℝ)) < ε / 3)
    (hw_sum : Summable (fun k : ℕ ↦ w k * g ((n : ℤ) - k))) :
    |(∑' k : ℕ, w k * g ((n : ℤ) - k)) -
      ((∑' k : ℕ, L * g ((n : ℤ) - k)) + (∑' r : ℕ, L * g ((n : ℤ) + 1 + r)))| < ε := by
  have hsum_maj := (summable_exp_neg_int_abs ha).mul_left M_z
  have hinj1 : Function.Injective (fun k : ℕ ↦ (n : ℤ) - (k : ℤ)) :=
    fun _ _ h ↦ Int.ofNat.inj (sub_right_inj.1 h)
  have hinj2 : Function.Injective (fun k : ℕ ↦ (n : ℤ) - ((k + K : ℕ) : ℤ)) :=
    fun _ _ h ↦ Nat.add_right_cancel (Int.ofNat.inj (sub_right_inj.1 h))
  have hinj3 : Function.Injective (fun r : ℕ ↦ (n : ℤ) + 1 + (r : ℤ)) :=
    fun _ _ h ↦ Int.ofNat.inj (add_left_cancel h)
  have hL_sum : Summable (fun k : ℕ ↦ L * g ((n : ℤ) - k)) :=
    (hg_sum.comp_injective hinj1).mul_left L
  have hdiff_sum : Summable (fun k : ℕ ↦ (w k - L) * g ((n : ℤ) - k)) := by
    simpa only [sub_mul] using hw_sum.sub hL_sum
  have hsub_eq : (∑' k : ℕ, w k * g ((n : ℤ) - k)) - (∑' k : ℕ, L * g ((n : ℤ) - k)) =
      (∑ k ∈ Finset.range K, (w k - L) * g ((n : ℤ) - k)) +
        ∑' k : ℕ, (w (k + K) - L) * g ((n : ℤ) - ((k + K : ℕ) : ℤ)) := by
    have h1 := hw_sum.tsum_sub hL_sum; simp only [← sub_mul] at h1
    rw [← h1, hdiff_sum.sum_add_tsum_nat_add K]
  have hpart1 : |∑ k ∈ Finset.range K, (w k - L) * g ((n : ℤ) - k)| < ε / 3 := by
    have h1 : |∑ k ∈ Finset.range K, (w k - L) * g ((n : ℤ) - k)| ≤
        ∑ k ∈ Finset.range K, W_diff * (M_z * Real.exp (-a * ((n - K : ℕ) : ℝ))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [Finset.mem_range] at hk; rw [abs_mul]
      refine mul_le_mul (hw_bdd k) ((hg_bound _).trans <| mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ (by linarith))) hM_z_nn)
        (abs_nonneg _) hW_diff_nn
      have hpos : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := sub_nonneg.2 (by exact_mod_cast hk.le.trans hnK)
      push_cast [Nat.cast_sub hnK]; rw [abs_of_nonneg hpos]
      have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.le
      linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    exact (h1.trans_eq (by ring)).trans_lt hpart1_bd
  have hpart2 : |∑' k : ℕ, (w (k + K) - L) * g ((n : ℤ) - ((k + K : ℕ) : ℤ))| < ε / 3 := by
    have hsum2 : Summable (fun k : ℕ ↦ (w (k + K) - L) * g ((n : ℤ) - ((k + K : ℕ) : ℤ))) := by
      simpa only [Nat.cast_add] using (summable_nat_add_iff K).2 hdiff_sum
    have hle_tsum := (Summable.tsum_le_tsum (fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hw_eps (k + K) (Nat.le_add_left K k)) (hg_bound _) (abs_nonneg _)
        (by positivity)) hsum2.norm
      ((hsum_maj.comp_injective hinj2).mul_left (ε / (3 * (S_z + 1))))).trans_eq tsum_mul_left
    have hsub_S :
        ∑' k : ℕ, M_z * Real.exp (-a * |(((n : ℤ) - ((k + K : ℕ) : ℤ) : ℤ) : ℝ)|) ≤ S_z :=
      (tsum_comp_le_tsum_of_inj hsum_maj (fun _ ↦ by positivity) hinj2).trans hS_z
    have hfinal : (ε / (3 * (S_z + 1))) * S_z < ε / 3 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsum2.norm).trans_lt
      (hle_tsum.trans_lt ((mul_le_mul_of_nonneg_left hsub_S (by positivity)).trans_lt hfinal))
  have hpart3 : |∑' r : ℕ, L * g ((n : ℤ) + 1 + r)| < ε / 3 := by
    have hsum3 : Summable (fun r : ℕ ↦ L * g ((n : ℤ) + 1 + r)) :=
      (hg_sum.comp_injective hinj3).mul_left L
    have hgeom : Summable (fun r : ℕ ↦ |L| * M_z * Real.exp (-a * (n : ℝ)) * (Real.exp (-a)) ^ r) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (by linarith))).mul_left _
    have h1 : ∑' r : ℕ, ‖L * g ((n : ℤ) + 1 + r)‖ ≤
        ∑' r : ℕ, |L| * M_z * Real.exp (-a * (n : ℝ)) * (Real.exp (-a)) ^ r := by
      refine Summable.tsum_le_tsum (fun r ↦ ?_) hsum3.norm hgeom
      rw [Real.norm_eq_abs, abs_mul]
      have hpos_j : (0 : ℝ) ≤ (n : ℝ) + 1 + (r : ℝ) := by positivity
      have hle1 : |g ((n : ℤ) + 1 + r)| ≤ M_z * Real.exp (-a * (n : ℝ)) * (Real.exp (-a)) ^ r := by
        rw [show M_z * Real.exp (-a * (n : ℝ)) * (Real.exp (-a)) ^ r =
          M_z * Real.exp (-a * ((n : ℝ) + (r : ℝ))) from by
            rw [← Real.exp_nat_mul, mul_add, Real.exp_add]; ring_nf]
        refine (hg_bound _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM_z_nn)
        push_cast; rw [abs_of_nonneg hpos_j]; linarith
      exact (mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)).trans_eq (by ring)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith)), ← div_eq_mul_inv] at h1
    rw [← Real.norm_eq_abs]
    exact ((norm_tsum_le_tsum_norm hsum3.norm).trans (h1.trans_eq (by ring))).trans_lt hpart3_bd
  rw [sub_add_eq_sub_sub, hsub_eq]
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_lt (by linarith)

/-- **Lattice two-sided key renewal theorem (uniform periodic convergence on `[0, ℓ]`)**:
under the hypotheses of `eq_integral_renewalMeasure_of_renewalEq`, if `discreteRenewalLaw p α` has
greatest span `ℓ`, then `f (t + n * ℓ)` converges uniformly for `t ∈ [0, ℓ]` as `n → ∞`
to `periodicRenewalLimit p α ℓ z t`. -/
theorem tendstoUniformlyOn_periodicRenewalLimit_of_renewalEq {ι : Type*} [Fintype ι] [Nonempty ι]
    {p α : ι → ℝ} (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) (hα : ∀ i, 0 < α i)
    {ℓ : ℝ≥0} (hspan : (discreteRenewalLaw p α).IsLatticeSpan ℓ)
    (hmax : IsGreatest {b | (discreteRenewalLaw p α).IsLatticeSpan b} ℓ)
    {f z : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ M, ∀ t, |f t| ≤ M)
    (hf_bot : Tendsto f atBot (𝓝 0)) (hz_cont : Continuous z)
    (hz_dec : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|))
    (heq : ∀ t : ℝ, f t = z t + ∑ i : ι, p i * f (t - α i)) :
    TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ f (t + (n : ℝ) * (ℓ : ℝ)))
      (periodicRenewalLimit p α ℓ z) atTop (Set.Icc (0 : ℝ) (ℓ : ℝ)) := by
  set ϑ := discreteRenewalLaw p α
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp i).le
  have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ (hα i).le
  obtain ⟨_, hϑ0⟩ := renewalLaw_prob_zero_lt_one hp_nn hsum hα
  have hℓ : (0 : ℝ) < (ℓ : ℝ) := hspan.pos
  have hm_pos : 0 < ∑ i : ι, p i * α i := mean_pos_of_pos hp hα
  set L : ℝ := (ℓ : ℝ) / ∑ i : ι, p i * α i
  let w : ℕ → ℝ := fun k ↦ ϑ.renewalMeasure.real {(k : ℝ≥0) * ℓ}
  have hw_lim : Tendsto w atTop (𝓝 L) := by
    have hmean_eq : ((∫⁻ u, (u : ℝ≥0∞) ∂ϑ)⁻¹).toReal = (∑ i : ι, p i * α i)⁻¹ := by
      rw [lintegral_coe_discreteRenewalLaw hp_nn hα_nn, ← ENNReal.ofReal_inv_of_pos hm_pos,
        ENNReal.toReal_ofReal (inv_pos.2 hm_pos).le]
    simpa only [w, hmean_eq, L, div_eq_mul_inv] using hspan.tendsto_renewalMeasure_real_mul hmax
  obtain ⟨W, hW⟩ := hw_lim.bddAbove_range
  set W_diff : ℝ := max W 0 + |L|
  have hW_diff_nn : 0 ≤ W_diff := add_nonneg (le_max_right _ _) (abs_nonneg _)
  have hw_bdd : ∀ k, |w k - L| ≤ W_diff := fun k ↦ (abs_sub _ _).trans (add_le_add
    (by rw [abs_of_nonneg measureReal_nonneg]; exact (hW ⟨k, rfl⟩).trans (le_max_left _ _)) le_rfl)
  obtain ⟨C, c, hc, hC⟩ := hz_dec
  set a : ℝ := c * (ℓ : ℝ); have ha : 0 < a := mul_pos hc hℓ
  set M_z : ℝ := max C 0 * Real.exp a
  have hM_z_nn : 0 ≤ M_z := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hz_bound : ∀ t ∈ Set.Icc (0 : ℝ) (ℓ : ℝ), ∀ j : ℤ,
      |z (t + (j : ℝ) * (ℓ : ℝ))| ≤ M_z * Real.exp (-a * |(j : ℝ)|) := fun t ht j ↦
    abs_z_add_int_mul_le hc hC hℓ (abs_le.2 ⟨by linarith [ht.1, hℓ.le], ht.2⟩) j
  have hsum_maj := (summable_exp_neg_int_abs ha).mul_left M_z
  set S_z : ℝ := ∑' j : ℤ, M_z * Real.exp (-a * |(j : ℝ)|)
  have hS_z_nn : 0 ≤ S_z := tsum_nonneg fun j ↦ mul_nonneg hM_z_nn (Real.exp_pos _).le
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hw_lim (ε / (3 * (S_z + 1))) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1
    (tendsto_const_mul_exp_neg_atTop (|L| * M_z / (1 - Real.exp (-a))) ha) (ε / 3) (by linarith)
  set K : ℕ := max K₁ ⌈K₂⌉₊
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.1
    (tendsto_const_mul_exp_neg_atTop (W_diff * K * M_z) ha) (ε / 3) (by linarith)
  refine eventually_atTop.2 ⟨K + ⌈max R₀ 0⌉₊, fun n hn t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  let g_t : ℤ → ℝ := fun j ↦ z (t + (j : ℝ) * (ℓ : ℝ))
  have hg_sum : Summable g_t := Summable.of_norm_bounded hsum_maj fun j ↦ by
    rw [Real.norm_eq_abs]; exact hz_bound t ht j
  have hf_series : f (t + (n : ℝ) * (ℓ : ℝ)) = ∑' k : ℕ, w k * g_t ((n : ℤ) - k) := by
    rw [eq_integral_renewalMeasure_of_renewalEq hp hsum hα hf_cont hf_bdd hf_bot hz_cont
      ⟨C, c, hc, hC⟩ heq (t + (n : ℝ) * (ℓ : ℝ))]
    have hint :=
      integrable_sub_renewalMeasure hϑ0 hz_cont ⟨C, c, hc, hC⟩ (t + (n : ℝ) * (ℓ : ℝ))
    rw [Measure.integral_isLatticeSpan_renewalMeasure hϑ0 hspan.renewalMeasure (by fun_prop) hint]
    exact tsum_congr fun k ↦ by dsimp only [w, g_t]; congr 2; push_cast; ring
  have hper_series : periodicRenewalLimit p α ℓ z t =
      (∑' k : ℕ, L * g_t ((n : ℤ) - k)) + (∑' r : ℕ, L * g_t ((n : ℤ) + 1 + r)) := by
    rw [periodicRenewalLimit_def, ← tsum_mul_left]; exact tsum_int_split_le_gt (hg_sum.mul_left L) n
  have hw_sum : Summable (fun k : ℕ ↦ w k * g_t ((n : ℤ) - k)) := by
    have hinj1 : Function.Injective (fun k : ℕ ↦ (n : ℤ) - (k : ℤ)) :=
      fun _ _ h ↦ Int.ofNat.inj (sub_right_inj.1 h)
    refine Summable.of_norm_bounded ((hsum_maj.comp_injective hinj1).mul_left (max W 0)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul ((hW ⟨k, rfl⟩).trans (le_max_left _ _)) (hz_bound t ht _)
      (abs_nonneg _) (le_max_right _ _)
  have hnK : K ≤ n := le_trans (Nat.le_add_right _ _) hn
  have hpart1_bd : (W_diff * K * M_z) * Real.exp (-a * ((n - K : ℕ) : ℝ)) < ε / 3 := by
    have h3 := hR₀ ((n - K : ℕ) : ℝ) ((le_max_left R₀ 0).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_sub_of_add_le' hn)))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
  have hw_eps : ∀ k, K ≤ k → |w k - L| ≤ ε / (3 * (S_z + 1)) := fun k hk ↦ by
    simpa only [Real.dist_eq] using (hK₁ k ((le_max_left K₁ _).trans hk)).le
  have hpart3_bd : (|L| * M_z / (1 - Real.exp (-a))) * Real.exp (-a * (n : ℝ)) < ε / 3 := by
    have hle_K : (⌈K₂⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right K₁ ⌈K₂⌉₊
    have h3 := hK₂ (n : ℝ) ((Nat.le_ceil _).trans (hle_K.trans (by exact_mod_cast hnK)))
    have h1ma : 0 < 1 - Real.exp (-a) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
  rw [hf_series, hper_series]
  exact lattice_series_diff_bound ha hM_z_nn hW_diff_nn hS_z_nn
    hε hw_bdd hg_sum (hz_bound t ht) le_rfl hnK hpart1_bd hw_eps hpart3_bd hw_sum

/-- **Lattice two-sided key renewal theorem (pointwise asymptotic)**: under the hypotheses of
`tendstoUniformlyOn_periodicRenewalLimit_of_renewalEq`,
`f t - periodicRenewalLimit p α ℓ z t → 0` as `t → ∞`. -/
theorem tendsto_sub_periodicRenewalLimit_of_renewalEq {ι : Type*} [Fintype ι] [Nonempty ι]
    {p α : ι → ℝ} (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) (hα : ∀ i, 0 < α i)
    {ℓ : ℝ≥0} (hspan : (discreteRenewalLaw p α).IsLatticeSpan ℓ)
    (hmax : IsGreatest {b | (discreteRenewalLaw p α).IsLatticeSpan b} ℓ)
    {f z : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ M, ∀ t, |f t| ≤ M)
    (hf_bot : Tendsto f atBot (𝓝 0)) (hz_cont : Continuous z)
    (hz_dec : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|))
    (heq : ∀ t : ℝ, f t = z t + ∑ i : ι, p i * f (t - α i)) :
    Tendsto (fun t : ℝ ↦ f t - periodicRenewalLimit p α ℓ z t) atTop (𝓝 0) := by
  have hunif := Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_periodicRenewalLimit_of_renewalEq hp hsum hα hspan hmax
      hf_cont hf_bdd hf_bot hz_cont hz_dec heq)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hunif ε hε)
  have hℓ : (0 : ℝ) < (ℓ : ℝ) := hspan.pos
  refine ⟨(N : ℝ) * (ℓ : ℝ), fun t ht ↦ ?_⟩
  let n : ℕ := ⌊t / (ℓ : ℝ)⌋₊; let s : ℝ := t - (n : ℝ) * (ℓ : ℝ)
  have ht_nn : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg N) hℓ.le).trans ht
  have hs_mem : s ∈ Set.Icc (0 : ℝ) (ℓ : ℝ) :=
    ⟨sub_nonneg.2 ((le_div_iff₀ hℓ).1 (Nat.floor_le (div_nonneg ht_nn hℓ.le))),
      by linarith [(div_lt_iff₀ hℓ).1 (Nat.lt_floor_add_one (t / (ℓ : ℝ)))]⟩
  have hdist := hN n (Nat.le_floor ((le_div_iff₀ hℓ).2 ht)) s hs_mem
  have hts : s + (n : ℝ) * (ℓ : ℝ) = t := by dsimp only [s]; ring
  have hper := (periodicRenewalLimit_periodic p α ℓ z).nat_mul n s
  rw [hts] at hdist hper; rw [Real.dist_eq, sub_zero, hper]
  simpa only [Real.dist_eq, abs_sub_comm] using hdist

/-- **Cesàro key renewal theorem (lattice and non-lattice)**: under the hypotheses of
`eq_integral_renewalMeasure_of_renewalEq`, without assuming lattice or non-lattice,
`R⁻¹ * ∫ t in Set.Ioc 0 R, f t → (∑ i, p i * α i)⁻¹ * ∫ x, z x` as `R → ∞`. -/
theorem tendsto_cesaro_of_renewalEq {ι : Type*} [Fintype ι] [Nonempty ι]
    {p α : ι → ℝ} (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) (hα : ∀ i, 0 < α i)
    {f z : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ M, ∀ t, |f t| ≤ M)
    (hf_bot : Tendsto f atBot (𝓝 0)) (hz_cont : Continuous z)
    (hz_dec : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|))
    (heq : ∀ t : ℝ, f t = z t + ∑ i : ι, p i * f (t - α i)) :
    Tendsto (fun R : ℝ ↦ R⁻¹ * ∫ t in Set.Ioc 0 R, f t) atTop
      (𝓝 ((∑ i : ι, p i * α i)⁻¹ * ∫ x : ℝ, z x)) := by
  by_cases hnonlat : ¬ (discreteRenewalLaw p α).IsLattice
  · exact tendsto_cesaro_of_tendsto hf_cont hf_bdd
      (tendsto_of_renewalEq_nonLattice hp hsum hα hnonlat hf_cont hf_bdd hf_bot hz_cont hz_dec heq)
  · push Not at hnonlat
    obtain ⟨_, hϑ0⟩ := renewalLaw_prob_zero_lt_one (fun i ↦ (hp i).le) hsum hα
    obtain ⟨ℓ, hmax⟩ := hnonlat.exists_isGreatest_of_measure_zero_lt_one hϑ0
    have hspan : (discreteRenewalLaw p α).IsLatticeSpan ℓ := hmax.1
    have hℓ : (0 : ℝ) < (ℓ : ℝ) := hspan.pos
    set f_per : ℝ → ℝ := periodicRenewalLimit p α ℓ z
    have hfper_cont := continuous_periodicRenewalLimit p α hℓ hz_cont hz_dec
    have hfper_per := periodicRenewalLimit_periodic p α ℓ z
    obtain ⟨M_f, hM_f⟩ := hf_bdd; obtain ⟨M_p, hM_p⟩ := periodic_abs_bound hℓ hfper_cont hfper_per
    have hces_sub := tendsto_cesaro_of_tendsto (hf_cont.sub hfper_cont)
      ⟨M_f + M_p, fun t ↦ (abs_sub _ _).trans (add_le_add (hM_f t) (hM_p t))⟩
      (tendsto_sub_periodicRenewalLimit_of_renewalEq hp hsum hα hspan hmax hf_cont ⟨M_f, hM_f⟩
        hf_bot hz_cont hz_dec heq)
    have hces_per := tendsto_cesaro_of_periodic hℓ hfper_cont hfper_per
    rw [setIntegral_Ioc_periodicRenewalLimit hp hα hℓ hz_cont hz_dec] at hces_per
    have hsum_lim := hces_sub.add hces_per; rw [zero_add] at hsum_lim
    refine hsum_lim.congr fun R ↦ ?_
    have hI (g : ℝ → ℝ) (hg : Continuous g) : IntegrableOn g (Set.Ioc 0 R) volume :=
      (hg.continuousOn.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self
    rw [show ∫ t in Set.Ioc 0 R, (f - f_per) t =
      (∫ t in Set.Ioc 0 R, f t) - ∫ t in Set.Ioc 0 R, f_per t from
        integral_sub (hI f hf_cont) (hI f_per hfper_cont)]; ring

/-- **Shift vanishing under eventual exponential-decay defect**: if `h : ℝ → ℝ` is continuous
and bounded on `[0, ∞)` and `|h t - ∑ i, p i * h (t - α i)| ≤ C * Real.exp (-c * t)` for all
`t ≥ T₀` with `0 < c`, then `h (t - α i) - h t → 0` as `t → ∞` for every `i : ι`. -/
theorem tendsto_sub_shift_of_exp_decay_defect {ι : Type*} [Fintype ι] [Nonempty ι]
    {p α : ι → ℝ} (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1) (hα : ∀ i, 0 < α i)
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Ici 0))
    (hh_bdd : ∃ M, ∀ t ≥ 0, |h t| ≤ M) {C c T₀ : ℝ} (hc : 0 < c)
    (hdef : ∀ t ≥ T₀, |h t - ∑ i : ι, p i * h (t - α i)| ≤ C * Real.exp (-c * t)) (i₀ : ι) :
    Tendsto (fun t : ℝ ↦ h (t - α i₀) - h t) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun t ↦ min (max t 0) 1 * h (max t 0)
  let z : ℝ → ℝ := fun t ↦ f t - ∑ i : ι, p i * f (t - α i)
  have hf_cont : Continuous f :=
    ((continuous_id.max continuous_const).min continuous_const).mul
      (hh_cont.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0)
  obtain ⟨M, hM⟩ := hh_bdd
  have hf_bdd (t : ℝ) : |f t| ≤ max M 0 := by
    dsimp only [f]; rw [abs_mul, abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
    simpa only [one_mul] using mul_le_mul (min_le_right _ _)
      ((hM _ (le_max_right _ _)).trans (le_max_left _ _)) (abs_nonneg _) zero_le_one
  have hf_bot : Tendsto f atBot (𝓝 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht; simp [f, ht]
  have hz_cont : Continuous z := by dsimp only [z]; fun_prop
  set α_max : ℝ := Finset.univ.sup' Finset.univ_nonempty α
  have hα_le (i : ι) : α i ≤ α_max := Finset.le_sup' α (Finset.mem_univ i)
  have hf_eq_one : ∀ s ≥ 1, f s = h s := fun s hs ↦ by
    dsimp only [f]; rw [max_eq_left (zero_le_one.trans hs), min_eq_right hs, one_mul]
  set T₁ : ℝ := max (max T₀ (1 + α_max)) 0
  have hz_dec := abs_le_exp_decay_of_piecewise (z := z) (B := 2 * max M 0) (C := C) (T := T₁)
    (by positivity) hc
    (fun t ht0 ↦ by
      dsimp only [z, f]; rw [max_eq_right ht0, min_eq_left zero_le_one, zero_mul, zero_sub]
      exact neg_eq_zero.2 <| Finset.sum_eq_zero fun i _ ↦ by
        rw [max_eq_right (by linarith [hα i]), min_eq_left zero_le_one, zero_mul, mul_zero])
    (fun t _ _ ↦ by
      have hsum_le : |∑ i : ι, p i * f (t - α i)| ≤ max M 0 :=
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum (g := fun i ↦ p i * max M 0) fun i _ ↦ by
            rw [abs_mul, abs_of_pos (hp i)]
            exact mul_le_mul_of_nonneg_left (hf_bdd _) (hp i).le).trans_eq
            (by rw [← Finset.sum_mul, hsum, one_mul])
      dsimp only [z]; exact (abs_sub _ _).trans (by linarith [hf_bdd t]))
    (fun t ht1 ↦ by
      have h_base : 1 + α_max ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht1)
      have hz_eq : z t = h t - ∑ i : ι, p i * h (t - α i) := by
        dsimp only [z]; rw [hf_eq_one t (by linarith [hα_le i₀, hα i₀])]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hf_eq_one _ (by linarith [hα_le i])]
      rw [hz_eq]; exact hdef t ((le_max_left _ _).trans ((le_max_left _ _).trans ht1)))
  have heq : ∀ t : ℝ, f t = z t + ∑ i : ι, p i * f (t - α i) := fun t ↦ by dsimp only [z]; ring
  have hg_shift : Tendsto (fun t : ℝ ↦ f (t - α i₀) - f t) atTop (𝓝 0) := by
    by_cases hnonlat : ¬ (discreteRenewalLaw p α).IsLattice
    · have hlim := tendsto_of_renewalEq_nonLattice hp hsum hα hnonlat hf_cont ⟨max M 0, hf_bdd⟩
        hf_bot hz_cont ⟨_, c, hc, hz_dec⟩ heq
      simpa only [Function.comp_def, id_eq, ← sub_eq_add_neg, sub_self] using
        (hlim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -α i₀)))).sub hlim
    · push Not at hnonlat
      obtain ⟨_, hϑ0⟩ := renewalLaw_prob_zero_lt_one (fun i ↦ (hp i).le) hsum hα
      obtain ⟨ℓ, hmax⟩ := hnonlat.exists_isGreatest_of_measure_zero_lt_one hϑ0
      obtain ⟨k, hk⟩ :=
        (isLatticeSpan_discreteRenewalLaw_iff hp (fun i ↦ (hα i).le) hmax.1.pos).1 hmax.1 i₀
      have hlim := tendsto_sub_periodicRenewalLimit_of_renewalEq hp hsum hα hmax.1 hmax
        hf_cont ⟨max M 0, hf_bdd⟩ hf_bot hz_cont ⟨_, c, hc, hz_dec⟩ heq
      have h1 := (hlim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -α i₀)))).sub hlim
      rw [sub_self] at h1; refine h1.congr fun t ↦ ?_
      have hper : periodicRenewalLimit p α ℓ z (t - α i₀) = periodicRenewalLimit p α ℓ z t := by
        simpa only [show t - α i₀ + (k : ℝ) * (ℓ : ℝ) = t by linarith] using
          ((periodicRenewalLimit_periodic p α ℓ z).nat_mul k (t - α i₀)).symm
      simp only [Function.comp_def, id_eq, ← sub_eq_add_neg, hper]; ring
  refine hg_shift.congr' ?_; filter_upwards [eventually_ge_atTop (1 + α i₀)] with t ht
  rw [hf_eq_one (t - α i₀) (by linarith), hf_eq_one t (by linarith [hα i₀])]

end TwoSidedKeyRenewal

/-! ### 3. Concrete Lattice, Non-Lattice, and Renewal-Equation Witnesses -/

section Witnesses

/-- The two-point probability law `(1/2) δ_1 + (1/2) δ_2` has lattice span `1`. -/
theorem isLatticeSpan_discreteRenewalLaw_one_two :
    (discreteRenewalLaw (![(1 : ℝ) / 2, 1 / 2]) (![(1 : ℝ), 2])).IsLatticeSpan 1 := by
  refine (isLatticeSpan_discreteRenewalLaw_iff (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) one_pos).2 fun i ↦ ?_
  fin_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩

/-- `1` is the greatest lattice span of `(1/2) δ_1 + (1/2) δ_2`. -/
theorem isGreatest_isLatticeSpan_discreteRenewalLaw_one_two :
    IsGreatest
      {b | (discreteRenewalLaw (![(1 : ℝ) / 2, 1 / 2]) (![(1 : ℝ), 2])).IsLatticeSpan b} 1 :=
  isLatticeSpan_discreteRenewalLaw_one_two.isGreatest_of_measure_singleton_pos (by simp)

/-- `(1/2) δ_1 + (1/2) δ_2` is a lattice probability measure on `ℝ≥0`. -/
theorem isLattice_discreteRenewalLaw_one_two :
    (discreteRenewalLaw (![(1 : ℝ) / 2, 1 / 2]) (![(1 : ℝ), 2])).IsLattice :=
  isLatticeSpan_discreteRenewalLaw_one_two.isLattice

/-- `(1/2) δ_1 + (1/2) δ_{√2}` is a non-lattice probability measure on `ℝ≥0`. -/
theorem not_isLattice_discreteRenewalLaw_one_sqrt_two :
    ¬ (discreteRenewalLaw (![(1 : ℝ) / 2, 1 / 2]) (![(1 : ℝ), √2])).IsLattice := by
  rw [Measure.isLattice_iff]; rintro ⟨ℓ, hspan⟩
  have hmul := (isLatticeSpan_discreteRenewalLaw_iff (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) hspan.pos).1 hspan
  obtain ⟨k₀, hk₀⟩ := hmul 0; obtain ⟨k₁, hk₁⟩ := hmul 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hk₀ hk₁
  have hk₀_ne : k₀ ≠ 0 := by rintro rfl; norm_num at hk₀
  have hrat : √2 = (((k₁ : ℚ) / (k₀ : ℚ) : ℚ) : ℝ) := by
    have hℓ_eq : (ℓ : ℝ) = 1 / (k₀ : ℝ) := by
      have hk₀' : (k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk₀_ne; field_simp [hk₀']; linarith
    push_cast; rw [← hk₁, hℓ_eq]; ring
  exact irrational_sqrt_two ⟨(k₁ : ℚ) / (k₀ : ℚ), hrat.symm⟩

/-- Active witness demonstrating that the hypotheses of
`eq_integral_renewalMeasure_of_renewalEq` and `tendsto_of_renewalEq_nonLattice` are jointly
inhabited and yield `f t → ((1 + √2) / 2)⁻¹ * ∫ x, z x` for `f t = min (max t 0) 1`. -/
theorem exists_renewalEq_witness :
    ∃ (f z : ℝ → ℝ),
      Continuous f ∧ (∃ M, ∀ t, |f t| ≤ M) ∧ Tendsto f atBot (𝓝 0) ∧
      Continuous z ∧ (∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, |z t| ≤ C * Real.exp (-c * |t|)) ∧
      (∀ t : ℝ, f t = z t + ∑ i : Fin 2, (![(1 : ℝ) / 2, 1 / 2] i) *
        f (t - (![(1 : ℝ), √2] i))) ∧
      Tendsto f atTop (𝓝 ((∑ i : Fin 2, (![(1 : ℝ) / 2, 1 / 2] i) *
        (![(1 : ℝ), √2] i))⁻¹ * ∫ x : ℝ, z x)) := by
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let α : Fin 2 → ℝ := ![1, √2]
  let f : ℝ → ℝ := fun t ↦ min (max t 0) 1
  let z : ℝ → ℝ := fun t ↦ f t - ∑ i : Fin 2, p i * f (t - α i)
  have hf_cont : Continuous f := (continuous_id.max continuous_const).min continuous_const
  have hf_bdd (t : ℝ) : |f t| ≤ 1 := by
    dsimp only [f]; rw [abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
    exact min_le_right _ _
  have hf_bot : Tendsto f atBot (𝓝 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht; simp [f, ht]
  have hz_cont : Continuous z := by dsimp only [z]; fun_prop
  have hp : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hsum : ∑ i : Fin 2, p i = 1 := by norm_num [Fin.sum_univ_two, p]
  have hα : ∀ i : Fin 2, 0 < α i := fun i ↦ by
    fin_cases i <;> simp [α, Real.sqrt_pos.2 two_pos]
  have hsqrt1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hz_dec := abs_le_exp_decay_of_piecewise (z := z) (B := 2) (C := 0) (c := 1) (T := 1 + √2)
    zero_le_two one_pos
    (fun t ht0 ↦ by
      dsimp only [z, f]; rw [max_eq_right ht0, min_eq_left zero_le_one, zero_sub]
      exact neg_eq_zero.2 <| Finset.sum_eq_zero fun i _ ↦ by
        rw [max_eq_right (by linarith [hα i]), min_eq_left zero_le_one, mul_zero])
    (fun t _ _ ↦ by
      have h1 : |∑ i : Fin 2, p i * f (t - α i)| ≤ 1 :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_pos (hp i)]
          exact (mul_le_mul_of_nonneg_left (hf_bdd _) (hp i).le).trans_eq (mul_one _)).trans_eq hsum
      dsimp only [z]; exact (abs_sub _ _).trans (by linarith [hf_bdd t]))
    (fun t ht1 ↦ by
      have hz0 : z t = 0 := by
        dsimp only [z, f]; simp only [Fin.sum_univ_two, p, α, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [max_eq_left (by linarith), min_eq_right (by linarith),
          max_eq_left (by linarith), min_eq_right (by linarith),
          max_eq_left (by linarith), min_eq_right (by linarith)]; ring
      rw [hz0, abs_zero, zero_mul])
  refine ⟨f, z, hf_cont, ⟨1, hf_bdd⟩, hf_bot, hz_cont, ⟨_, 1, one_pos, hz_dec⟩,
    fun t ↦ by dsimp only [z]; ring,
    tendsto_of_renewalEq_nonLattice hp hsum hα not_isLattice_discreteRenewalLaw_one_sqrt_two
      hf_cont ⟨1, hf_bdd⟩ hf_bot hz_cont ⟨_, 1, one_pos, hz_dec⟩
      (fun t ↦ by dsimp only [z]; ring)⟩

end Witnesses

end ProbabilityTheory

end
