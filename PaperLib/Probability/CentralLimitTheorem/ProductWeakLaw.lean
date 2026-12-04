module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Moments

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Weak Law of Large Numbers on I.I.D. Product Measures

This module establishes the weak law of large numbers in probability for i.i.d. finite product
measures `Measure.pi (fun _ : Fin n ↦ ν)` of integrable real-valued measurable functions, together
with one-sided tail corollaries, the Gaussian Euclidean norm concentration law, coordinate-count
concentration corollaries, and a deterministic Dirac witness, all proved under standard Lean
axioms.

## Main declarations

- `ProbabilityTheory.measureReal_pi_abs_avg_sub_integral_gt_tendsto`: weak law of large numbers
  for `Measure.pi (fun _ : Fin n ↦ ν)`.
- `ProbabilityTheory.measureReal_pi_avg_gt_tendsto_zero`: upper-tail weak law above the mean.
- `ProbabilityTheory.measureReal_pi_avg_lt_tendsto_zero`: lower-tail weak law below the mean.
- `ProbabilityTheory.measureReal_pi_euclidean_norm_div_sqrt_abs_sub_one_gt_tendsto`: standard
  Gaussian Euclidean norm concentration around `√n`.
- `ProbabilityTheory.measureReal_pi_count_abs_le_lt_tendsto`: coordinate-count lower bound on
  bounded coordinates.
- `ProbabilityTheory.measureReal_pi_count_mul_abs_gt_ge_tendsto`: coordinate-count upper bound on
  shrinking rescaled coordinates.
- `ProbabilityTheory.measureReal_pi_dirac_avg_eq_zero`: exact zero-tail witness for `Measure.dirac`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-- Pushing forward the countable product measure `Measure.infinitePi (fun _ : ℕ ↦ ν)` by the
prefix projection `u ↦ (fun i : Fin n ↦ u i)` produces `Measure.pi (fun _ : Fin n ↦ ν)`. -/
private lemma infinitePi_map_fin_val {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν)).map (fun (u : ℕ → α) (i : Fin n) ↦ u i) =
      Measure.pi (fun _ : Fin n ↦ ν) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas_res : Measurable (fun (u : ℕ → α) (i : Fin n) ↦ u i) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i : ℕ)
  rw [Measure.map_apply hmeas_res (MeasurableSet.univ_pi hs)]
  let I : Finset ℕ := Finset.range n
  let t : ℕ → Set α := fun k ↦ if hk : k < n then s ⟨k, hk⟩ else univ
  have hpre : (fun (u : ℕ → α) (i : Fin n) ↦ u i) ⁻¹' Set.pi univ s =
      Set.pi (I : Set ℕ) t := by
    ext u
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range, I, t]
    constructor
    · intro h k hk
      rw [dite_eq_left hk]
      exact h ⟨k, hk⟩
    · intro h ⟨k, hk⟩
      have hk' := h k hk
      rwa [dite_eq_left hk] at hk'
  have ht_meas : ∀ k ∈ I, MeasurableSet (t k) := fun k _ ↦ by
    dsimp [t]
    split_ifs with hkn
    · exact hs ⟨k, hkn⟩
    · exact MeasurableSet.univ
  rw [hpre, Measure.infinitePi_pi _ ht_meas, ← Fin.prod_univ_eq_prod_range (fun k ↦ ν (t k)) n]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [t, i.isLt, dite_true]

/-- Weak law of large numbers in probability on finite i.i.d. product measures: for any
probability measure `ν` and measurable `ν`-integrable function `f : α → ℝ`, the probability that
the empirical mean `(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)` deviates from `∫ y, f y ∂ν` by more than
`ε > 0` tends to `0` as `n → ∞`. -/
theorem measureReal_pi_abs_avg_sub_integral_gt_tendsto
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f ν)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ ν).real
        {x : Fin n → α | ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂ν|})
      atTop (𝓝 0) := by
  set P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let X : ℕ → (ℕ → α) → ℝ := fun i u ↦ f (u i)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ hf_meas.comp (measurable_pi_apply i)
  have hindep_all : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ ↦ f) (fun _ ↦ hf_meas)
  have hindep_pair : Pairwise (Function.onFun (fun g h ↦ g ⟂ᵢ[P] h) X) :=
    fun _ _ hij ↦ hindep_all.indepFun hij
  have hmp_eval : ∀ i : ℕ, MeasurePreserving (Function.eval i) P ν :=
    fun i ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P := fun i ↦ by
    refine ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable, ?_⟩
    change (P.map (f ∘ Function.eval i)) = P.map (f ∘ Function.eval 0)
    rw [← Measure.map_map hf_meas (measurable_pi_apply i),
      ← Measure.map_map hf_meas (measurable_pi_apply 0),
      (hmp_eval i).map_eq, (hmp_eval 0).map_eq]
  have hint_X0 : Integrable (X 0) P :=
    (hmp_eval 0).integrable_comp_of_integrable hf_int
  have hmean_X0 : ∫ u, X 0 u ∂P = ∫ y, f y ∂ν := by
    rw [← (hmp_eval 0).map_eq]
    exact (integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
      hf_meas.aestronglyMeasurable).symm
  have hslln := strong_law_ae X hint_X0 hindep_pair hident
  have havg_meas : ∀ n : ℕ,
      AEStronglyMeasurable (fun u ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i u) P := fun n ↦ by
    have hm_sum : Measurable (fun u ↦ ∑ i ∈ Finset.range n, X i u) :=
      Finset.measurable_sum (Finset.range n) fun i _ ↦ hX_meas i
    exact (hm_sum.const_smul (n : ℝ)⁻¹).aestronglyMeasurable
  have htend_meas : TendstoInMeasure P
      (fun (n : ℕ) u ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i u) atTop
      (fun _ ↦ ∫ v, X 0 v ∂P) :=
    tendstoInMeasure_of_tendsto_ae havg_meas hslln
  have hprob_zero : Tendsto (fun n : ℕ ↦ P.real
      {u | ε / 2 ≤ dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i u) (∫ v, X 0 v ∂P)})
      atTop (𝓝 0) :=
    (tendstoInMeasure_iff_measureReal_dist.1 htend_meas) (ε / 2) (half_pos hε)
  have h_le : ∀ n : ℕ,
      (Measure.pi fun _ : Fin n ↦ ν).real
        {x : Fin n → α | ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂ν|} ≤
      P.real {u | ε / 2 ≤ dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i u) (∫ v, X 0 v ∂P)} :=
    fun n ↦ by
      let S : Set (Fin n → α) :=
        {x | ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂ν|}
      have havg_meas_fin : Measurable (fun x : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)) :=
        measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          hf_meas.comp (measurable_pi_apply i))
      have hS_meas : MeasurableSet S :=
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (havg_meas_fin.sub measurable_const))
      have hmeas_res : Measurable (fun (u : ℕ → α) (i : Fin n) ↦ u i) :=
        measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i : ℕ)
      have h_eq : (Measure.pi fun _ : Fin n ↦ ν).real S =
          P.real ((fun (u : ℕ → α) (i : Fin n) ↦ u i) ⁻¹' S) := by
        rw [← infinitePi_map_fin_val ν n, Measure.real, Measure.real,
          Measure.map_apply hmeas_res hS_meas]
      rw [h_eq]
      refine measureReal_mono fun u hu ↦ ?_
      simp only [mem_preimage, mem_ofPred_eq, S] at hu
      simp only [mem_ofPred_eq, Real.dist_eq, smul_eq_mul]
      rw [hmean_X0, ← Fin.sum_univ_eq_sum_range (fun k ↦ X k u) n]
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall h_le)

/-- One-sided upper-tail weak law of large numbers on `Measure.pi`: if `∫ y, f y ∂ν < c`,
then the probability that `(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) > c` tends to `0`. -/
theorem measureReal_pi_avg_gt_tendsto_zero
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f ν)
    {c : ℝ} (hc : ∫ y, f y ∂ν < c) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ ν).real
        {x : Fin n → α | c < (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)})
      atTop (𝓝 0) := by
  have hε : 0 < c - ∫ y, f y ∂ν := sub_pos.mpr hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (measureReal_pi_abs_avg_sub_integral_gt_tendsto ν hf_meas hf_int hε)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  refine measureReal_mono fun x hx ↦ ?_
  simp only [mem_ofPred_eq] at hx ⊢
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- One-sided lower-tail weak law of large numbers on `Measure.pi`: if `c < ∫ y, f y ∂ν`,
then the probability that `(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) < c` tends to `0`. -/
theorem measureReal_pi_avg_lt_tendsto_zero
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f ν)
    {c : ℝ} (hc : c < ∫ y, f y ∂ν) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ ν).real
        {x : Fin n → α | (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) < c})
      atTop (𝓝 0) := by
  have hε : 0 < ∫ y, f y ∂ν - c := sub_pos.mpr hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (measureReal_pi_abs_avg_sub_integral_gt_tendsto ν hf_meas hf_int hε)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  refine measureReal_mono fun x hx ↦ ?_
  simp only [mem_ofPred_eq] at hx ⊢
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- Concentration of the Euclidean norm of an i.i.d. standard Gaussian vector around `√n`:
for any `ε > 0`, `ℙ(|‖g‖₂ / √n - 1| > ε) → 0` as `n → ∞`. -/
theorem measureReal_pi_euclidean_norm_div_sqrt_abs_sub_one_gt_tendsto
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
        {g : Fin n → ℝ | ε < |‖WithLp.toLp 2 g‖ / √(n : ℝ) - 1|})
      atTop (𝓝 0) := by
  have hf_meas : Measurable (fun z : ℝ ↦ z ^ 2) := (continuous_pow 2).measurable
  have hf_int : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).1
      (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  have hmean : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    rw [TauCeti.Probability.integral_sq_gaussianReal 0 1]
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (measureReal_pi_abs_avg_sub_integral_gt_tendsto (gaussianReal 0 1) hf_meas hf_int hε)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Ici_mem_atTop 1] with n (hn : 1 ≤ n)
  refine measureReal_mono fun g hg ↦ ?_
  simp only [mem_ofPred_eq] at hg ⊢
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum_nn : 0 ≤ ∑ i : Fin n, g i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (g i)
  have havg_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, g i ^ 2 :=
    mul_nonneg (inv_nonneg.2 hn_pos.le) hsum_nn
  have hnorm : ‖WithLp.toLp 2 g‖ / √(n : ℝ) = √((n : ℝ)⁻¹ * ∑ i : Fin n, g i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    change √(∑ i : Fin n, g i ^ 2) / √(n : ℝ) = √((n : ℝ)⁻¹ * ∑ i : Fin n, g i ^ 2)
    rw [← Real.sqrt_div hsum_nn, div_eq_inv_mul, mul_comm]
  have hsqrt_le : |√((n : ℝ)⁻¹ * ∑ i : Fin n, g i ^ 2) - 1| ≤
      |(n : ℝ)⁻¹ * ∑ i : Fin n, g i ^ 2 - 1| := by
    set s := (n : ℝ)⁻¹ * ∑ i : Fin n, g i ^ 2
    have hfac : s - 1 = (√s - 1) * (√s + 1) := by
      nlinarith [Real.mul_self_sqrt havg_nn]
    rw [hfac, abs_mul, abs_of_nonneg (show 0 ≤ √s + 1 by positivity)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.sqrt_nonneg s])
  rw [hmean]
  exact lt_of_lt_of_le (hnorm ▸ hg) hsqrt_le

/-- Coordinate-count concentration for bounded coordinates: if `F.real {x | |x| ≤ M} > 1 - η`
with `η > 0`, then the probability that fewer than `(1 - 2 * η) * n` coordinates of `δ` satisfy
`|δ i| ≤ M` tends to `0` as `n → ∞`. -/
theorem measureReal_pi_count_abs_le_lt_tendsto
    (F : Measure ℝ) [IsProbabilityMeasure F] {M η : ℝ}
    (hη : 0 < η) (hFM : 1 - η < F.real {x : ℝ | |x| ≤ M}) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ F).real
        {δ : Fin n → ℝ |
          ((Finset.univ.filter fun i : Fin n ↦ |δ i| ≤ M).card : ℝ) <
            (1 - 2 * η) * (n : ℝ)})
      atTop (𝓝 0) := by
  let S : Set ℝ := {x : ℝ | |x| ≤ M}
  have hS_meas : MeasurableSet S := measurableSet_le continuous_abs.measurable measurable_const
  let f : ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hS_meas
  have hf_int : Integrable f F := (integrable_const (1 : ℝ)).indicator hS_meas
  have hmean : ∫ y, f y ∂F = F.real S := by
    change ∫ y, S.indicator 1 y ∂F = F.real S
    exact integral_indicator_one hS_meas
  have hc : 1 - 2 * η < ∫ y, f y ∂F := by
    rw [hmean]
    linarith
  refine (measureReal_pi_avg_lt_tendsto_zero F hf_meas hf_int hc).congr' ?_
  filter_upwards [Ici_mem_atTop 1] with n (hn : 1 ≤ n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  congr 2
  ext δ
  have hsum : ∑ i : Fin n, f (δ i) =
      ((Finset.univ.filter fun i : Fin n ↦ |δ i| ≤ M).card : ℝ) := by
    simp only [f, S, Set.indicator, mem_ofPred_eq, Finset.sum_boole]
  simp only [hsum, ← div_eq_inv_mul, div_lt_iff₀ hn_pos]

/-- Coordinate-count concentration for shrinking rescaled coordinates: if `σ n → 0`, `η > 0`,
and `δ_frac > 0`, then the probability that at least `δ_frac * n` coordinates of `z` satisfy
`|σ n * z i| > η` tends to `0` as `n → ∞`. -/
theorem measureReal_pi_count_mul_abs_gt_ge_tendsto
    (F : Measure ℝ) [IsProbabilityMeasure F] {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0))
    {η δ_frac : ℝ} (hη : 0 < η) (hδ : 0 < δ_frac) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ F).real
        {z : Fin n → ℝ |
          δ_frac * (n : ℝ) ≤
            ((Finset.univ.filter fun i : Fin n ↦ η < |σ n * z i|).card : ℝ)})
      atTop (𝓝 0) := by
  let A : ℕ → Set ℝ := fun k ↦ {z : ℝ | (k : ℝ) < |z|}
  have hA_meas : ∀ k, NullMeasurableSet (A k) F :=
    fun k ↦ (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet
  have hA_anti : Antitone A := fun k m hkm z hz ↦ by
    simp only [mem_ofPred_eq, A] at hz ⊢
    exact lt_of_le_of_lt (Nat.cast_le.2 hkm) hz
  have hA_inter : (⋂ k : ℕ, A k) = ∅ := by
    ext z
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt, A]
    obtain ⟨k, hk⟩ := exists_nat_gt |z|
    exact ⟨k, hk.le⟩
  have hA_tend : Tendsto (fun k : ℕ ↦ F.real (A k)) atTop (𝓝 0) := by
    have h_meas_tend : Tendsto (fun k : ℕ ↦ F (A k)) atTop (𝓝 (F (⋂ k : ℕ, A k))) :=
      tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top F (A 0)⟩
    rw [hA_inter, measure_empty] at h_meas_tend
    simpa only [Function.comp_def, Measure.real, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_meas_tend
  have hK_ev : ∀ᶠ k : ℕ in atTop, F.real (A k) < δ_frac / 2 :=
    hA_tend.eventually (gt_mem_nhds (half_pos hδ))
  obtain ⟨K, hK⟩ := hK_ev.exists
  have hAK_meas : MeasurableSet (A K) := measurableSet_lt measurable_const continuous_abs.measurable
  let f : ℝ → ℝ := (A K).indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hAK_meas
  have hf_int : Integrable f F := (integrable_const (1 : ℝ)).indicator hAK_meas
  have hmean : ∫ y, f y ∂F = F.real (A K) := by
    change ∫ y, (A K).indicator 1 y ∂F = F.real (A K)
    exact integral_indicator_one hAK_meas
  have hc : ∫ y, f y ∂F < δ_frac / 2 := by
    rwa [hmean]
  have hσ_mul : Tendsto (fun n : ℕ ↦ |σ n| * (K : ℝ)) atTop (𝓝 0) := by
    simpa only [abs_zero, zero_mul] using (hσ.abs).mul_const (K : ℝ)
  have hσ_ev : ∀ᶠ n : ℕ in atTop, |σ n| * (K : ℝ) ≤ η :=
    hσ_mul.eventually (ge_mem_nhds hη)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (measureReal_pi_avg_gt_tendsto_zero F hf_meas hf_int hc)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Ici_mem_atTop 1, hσ_ev] with n (hn : 1 ≤ n) hσn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine measureReal_mono fun z hz ↦ ?_
  simp only [mem_ofPred_eq] at hz ⊢
  have hsub_fin : Finset.univ.filter (fun i : Fin n ↦ η < |σ n * z i|) ⊆
      Finset.univ.filter (fun i : Fin n ↦ (K : ℝ) < |z i|) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [abs_mul] at hi
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hσn hi) (abs_nonneg (σ n))
  have hcard_le : ((Finset.univ.filter fun i : Fin n ↦ η < |σ n * z i|).card : ℝ) ≤
      ∑ i : Fin n, f (z i) := by
    have hsum : ∑ i : Fin n, f (z i) =
        ((Finset.univ.filter fun i : Fin n ↦ (K : ℝ) < |z i|).card : ℝ) := by
      simp only [f, A, Set.indicator, mem_ofPred_eq, Finset.sum_boole]
    rw [hsum]
    exact Nat.cast_le.2 (Finset.card_le_card hsub_fin)
  have hdiv : δ_frac ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f (z i) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hn_pos]
    exact le_trans hz hcard_le
  linarith

/-- Deterministic Dirac witness: for `ν = Measure.dirac a` and any `n ≠ 0`, the empirical
average equals `∫ y, f y ∂Measure.dirac a` almost surely, so every positive deviation tail
`ε > 0` has probability `0`. -/
theorem measureReal_pi_dirac_avg_eq_zero
    {α : Type*} [MeasurableSpace α] (a : α)
    {f : α → ℝ} (hf_meas : Measurable f)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : n ≠ 0) :
    (Measure.pi fun _ : Fin n ↦ Measure.dirac a).real
      {x : Fin n → α | ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂Measure.dirac a|} = 0 := by
  have hmeas_res : Measurable (fun (u : ℕ → α) (i : Fin n) ↦ u i) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i : ℕ)
  have hpi_dirac : (Measure.pi fun _ : Fin n ↦ Measure.dirac a) =
      Measure.dirac (fun _ : Fin n ↦ a) := by
    rw [← infinitePi_map_fin_val (Measure.dirac a) n,
      Measure.infinitePi_dirac (fun _ : ℕ ↦ a)]
    exact Measure.map_dirac' hmeas_res (fun _ : ℕ ↦ a)
  have hint_dirac : ∫ y, f y ∂Measure.dirac a = f a :=
    integral_dirac' f a hf_meas.stronglyMeasurable
  let S : Set (Fin n → α) :=
    {x | ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) - ∫ y, f y ∂Measure.dirac a|}
  have havg_meas : Measurable (fun x : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      hf_meas.comp (measurable_pi_apply i))
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (havg_meas.sub measurable_const))
  have hnot_mem : (fun _ : Fin n ↦ a) ∉ S := by
    simp only [mem_ofPred_eq, S, hint_dirac, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul, sub_self, abs_zero]
    exact not_lt_of_ge hε.le
  rw [hpi_dirac, Measure.real, Measure.dirac_apply' (fun _ : Fin n ↦ a) hS_meas,
    Set.indicator_of_notMem hnot_mem, ENNReal.toReal_zero]

end ProbabilityTheory
