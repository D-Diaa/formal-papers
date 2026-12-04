module

public import PaperLib.Probability.BrownianMotion.MultivariateWiener

import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.Diffusion.PolygonalTightness
import PaperLib.Probability.FunctionalLimit.Modulus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Multivariate Bounded-Increment Martingale Functional Central Limit Theorem

This module proves the multivariate bounded-increment martingale functional central limit theorem
(Brown 1971; Helland 1982) together with single-time and finite-dimensional floor-indexed
partial-sum invariance principles on `C(unitInterval, EuclideanSpace ℝ (Fin d))` in
`namespace PaperLib.ProbabilityTheory`:

1. **Single-time floor-indexed partial-sum convergence
   (`tendsto_floorSum_multivariateGaussian_of_martingaleDiff`,
   `tendsto_floorSum_multivariateGaussian_of_ae_cesaro_cov`,
   `tendsto_floorSum_sub_multivariateGaussian_of_ae_cesaro_cov`)**: under uniformly
   almost-surely bounded adapted martingale differences whose Cesàro conditional covariances
   converge in probability (or almost surely) to `S`, normalized floor-indexed partial sums
   `(√n)⁻¹ • ∑_{j < ⌊n * t⌋₊} Δ_j` converge weakly to `multivariateGaussian 0 (t • S)` for
   `t ≥ 0` and remain invariant under `O(1 / √n)` almost-surely bounded remainder perturbations.
2. **Finite-dimensional floor-indexed convergence
   (`tendsto_evalFinset_floorSum_multivariateWienerMeasure_of_martingaleDiff`,
   `tendsto_evalFinset_floorSum_multivariateWienerMeasure_of_ae_cesaro_cov`,
   `tendsto_evalFinset_floorSum_sub_multivariateWienerMeasure_of_martingaleDiff`,
   `tendsto_evalFinset_floorSum_sub_multivariateWienerMeasure_of_ae_cesaro_cov`)**: joint
   convergence over any finite `I : Finset unitInterval` to the finite-dimensional marginal of
   `PaperLib.ProbabilityTheory.multivariateWienerMeasure S hS`.
3. **Path-space tightness and invariance principle
   (`isTightMeasureSet_range_map_donskerWalk_of_martingaleDiff`,
   `tendsto_donskerWalk_multivariateWienerMeasure_of_martingaleDiff`,
   `tendsto_donskerWalk_multivariateWienerMeasure_of_ae_cesaro_cov`)**: combining Doob–Burkholder
   fourth-moment modulus tightness on grid blocks with Cramér–Wold finite-dimensional convergence
   yields weak convergence of `donskerWalk n Δ` to
   `PaperLib.ProbabilityTheory.multivariateWienerMeasure S hS`, complemented by sharpness
   counterexamples.

## Main results

* `PaperLib.ProbabilityTheory.tendsto_floorSum_multivariateGaussian_of_martingaleDiff`,
  `PaperLib.ProbabilityTheory.tendsto_floorSum_multivariateGaussian_of_ae_cesaro_cov`,
  `PaperLib.ProbabilityTheory.tendsto_floorSum_sub_multivariateGaussian_of_ae_cesaro_cov`.
* In `PaperLib.ProbabilityTheory`:
  `tendsto_evalFinset_floorSum_multivariateWienerMeasure_of_martingaleDiff`,
  `tendsto_evalFinset_floorSum_multivariateWienerMeasure_of_ae_cesaro_cov`,
  `tendsto_evalFinset_floorSum_sub_multivariateWienerMeasure_of_martingaleDiff`,
  `tendsto_evalFinset_floorSum_sub_multivariateWienerMeasure_of_ae_cesaro_cov`.
* `PaperLib.ProbabilityTheory.isTightMeasureSet_range_map_donskerWalk_of_martingaleDiff`,
  `PaperLib.ProbabilityTheory.tendsto_donskerWalk_multivariateWienerMeasure_of_martingaleDiff`,
  `PaperLib.ProbabilityTheory.tendsto_donskerWalk_multivariateWienerMeasure_of_ae_cesaro_cov`,
  `PaperLib.ProbabilityTheory.not_posDef_zero_smul_and_exists_not_tight_without_condExp_zero`.

## References

* B. M. Brown, *Martingale Central Limit Theorems*, Ann. Math. Statist. 42 (1971), 59–66,
  DOI:10.1214/aoms/1177693494.
* I. S. Helland, *Central Limit Theorems for Martingales with Discrete or Continuous Time*,
  Scand. J. Statist. 9 (1982), 79–94.
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, New York, 1999,
  DOI:10.1002/9780470316962.
* P. Hall and C. C. Heyde, *Martingale Limit Theory and its Application*, Academic Press,
  New York, 1980, DOI:10.1016/C2013-0-10818-5.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

section FlattenHelpers

private def finsetFlatten {d : ℕ} (I : Finset unitInterval)
    (y : I → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (I × Fin d) :=
  toLp 2 fun p : I × Fin d ↦ y p.1 p.2

private def finsetUnflatten {d : ℕ} (I : Finset unitInterval)
    (z : EuclideanSpace ℝ (I × Fin d)) (t : I) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 fun a : Fin d ↦ z (t, a)

private lemma continuous_finsetFlatten {d : ℕ} (I : Finset unitInterval) :
    Continuous (finsetFlatten (d := d) I) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
    (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.comp (continuous_apply p.1))

private lemma continuous_finsetUnflatten {d : ℕ} (I : Finset unitInterval) :
    Continuous (finsetUnflatten (d := d) I) :=
  continuous_pi fun t ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun a ↦ (EuclideanSpace.proj (𝕜 := ℝ) (t, a)).continuous)

private lemma finsetUnflatten_comp_finsetFlatten {d : ℕ} (I : Finset unitInterval) :
    finsetUnflatten (d := d) I ∘ finsetFlatten I = id := by
  ext y t a; simp [finsetFlatten, finsetUnflatten]

private lemma inner_finsetFlatten {d : ℕ} (I : Finset unitInterval)
    (y : I → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (I × Fin d)) :
    ⟪finsetFlatten I y, z⟫ = ∑ t : I, ⟪y t, finsetUnflatten I z t⟫ := by
  simp only [finsetFlatten, finsetUnflatten, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Fintype.sum_prod_type fun p : I × Fin d ↦ z p * y p.1 p.2

end FlattenHelpers

section Helpers

private lemma bound_nonneg_of_ae_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Type*} [SeminormedAddCommGroup E]
    {f : Ω → E} {B : ℝ} (hbdd : ∀ᵐ ω ∂P, ‖f ω‖ ≤ B) : 0 ≤ B :=
  let ⟨_, hω⟩ := hbdd.exists; (norm_nonneg _).trans hω

private lemma memLp_of_stronglyMeasurable_of_ae_norm_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E]
    (hm : m ≤ mΩ) {f : Ω → E} {B : ℝ}
    (hf : StronglyMeasurable[m] f) (hbdd : ∀ᵐ ω ∂P, ‖f ω‖ ≤ B) (p : ℝ≥0∞) : MemLp f p P :=
  (memLp_top_of_bound (hf.mono hm).aestronglyMeasurable B hbdd).mono_exponent le_top

private lemma tendstoInMeasure_const_mul_real {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (a : ℝ) {f : ℕ → Ω → ℝ} {c : ℝ}
    (h : TendstoInMeasure P f atTop (fun _ ↦ c)) :
    TendstoInMeasure P (fun n ω ↦ a * f n ω) atTop (fun _ ↦ a * c) := by
  by_cases ha : a = 0
  · subst ha; simpa using (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (.of_forall fun _ ↦ tendsto_const_nhds) :
        TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) ↦ (0 : ℝ)) atTop (fun _ ↦ (0 : ℝ)))
  · rw [tendstoInMeasure_iff_norm] at h ⊢; intro ε hε
    have ha_pos : 0 < |a| := abs_pos.mpr ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (ε / |a|) (div_pos hε ha_pos)) (fun _ ↦ by positivity) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Real.norm_eq_abs, Set.mem_ofPred_eq] at hω ⊢
    rwa [div_le_iff₀' ha_pos, ← abs_mul, mul_sub]

private lemma tendstoInMeasure_add_real {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f₁ f₂ : ℕ → Ω → ℝ} {c₁ c₂ : ℝ}
    (h₁ : TendstoInMeasure P f₁ atTop (fun _ ↦ c₁))
    (h₂ : TendstoInMeasure P f₂ atTop (fun _ ↦ c₂)) :
    TendstoInMeasure P (fun n ω ↦ f₁ n ω + f₂ n ω) atTop (fun _ ↦ c₁ + c₂) := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε)))
    (fun _ ↦ by positivity) fun n ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Real.norm_eq_abs, Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra hnot; push Not at hnot
  have htri : |f₁ n ω + f₂ n ω - (c₁ + c₂)| ≤ |f₁ n ω - c₁| + |f₂ n ω - c₂| := by
    rw [show f₁ n ω + f₂ n ω - (c₁ + c₂) = (f₁ n ω - c₁) + (f₂ n ω - c₂) by ring]
    exact abs_add_le _ _
  linarith [hnot.1, hnot.2]

private lemma tendstoInMeasure_finsetSum {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → ℕ → Ω → ℝ} {c : ι → ℝ} (K : Finset ι)
    (hX : ∀ i ∈ K, TendstoInMeasure P (X i) atTop (fun _ ↦ c i)) :
    TendstoInMeasure P (fun n ω ↦ ∑ i ∈ K, X i n ω) atTop (fun _ ↦ ∑ i ∈ K, c i) := by
  classical
  induction K using Finset.induction with
  | empty =>
    simpa using (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (.of_forall fun _ ↦ tendsto_const_nhds) :
        TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) ↦ (0 : ℝ)) atTop (fun _ ↦ (0 : ℝ)))
  | insert a K' ha ih =>
    simpa [Finset.sum_insert ha] using tendstoInMeasure_add_real
      (hX a (Finset.mem_insert_self a K')) (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))

private lemma tendstoInMeasure_floor_cesaro {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {V : ℕ → Ω → ℝ} {c t : ℝ} (ht : 0 ≤ t)
    (hcesaro : TendstoInMeasure P
      (fun (m : ℕ) ω ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, V j ω) atTop (fun _ ↦ c)) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range ⌊(n : ℝ) * t⌋₊, V j ω)
      atTop (fun _ ↦ t * c) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [tendstoInMeasure_iff_norm]
    exact fun ε hε ↦ tendsto_const_nhds.congr fun _ ↦ by simp [not_le_of_gt hε]
  · let m (n : ℕ) : ℕ := ⌊(n : ℝ) * t⌋₊
    let C_seq (k : ℕ) (ω : Ω) : ℝ := (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, V j ω
    have hm_top : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp
      (Filter.Tendsto.atTop_mul_const ht_pos tendsto_natCast_atTop_atTop)
    have hCm : TendstoInMeasure P (fun n ω ↦ C_seq (m n) ω) atTop (fun _ ↦ c) := by
      rw [tendstoInMeasure_iff_dist] at hcesaro ⊢; exact fun ε hε ↦ (hcesaro ε hε).comp hm_top
    let r (n : ℕ) : ℝ := (m n : ℝ) / (n : ℝ)
    have hr_lim : Tendsto r atTop (𝓝 t) := by
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using tendsto_const_nhds.sub hinv) tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.Ici_mem_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [le_div_iff₀ hn_pos, sub_mul, inv_mul_cancel₀ hn_pos.ne', mul_comm]
        exact (sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one ((n : ℝ) * t))).le
      · filter_upwards [Filter.Ici_mem_atTop 1] with n hn
        rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm]; exact Nat.floor_le (by positivity)
    rw [tendstoInMeasure_iff_norm]; intro ε hε
    have hCm_tail := (tendstoInMeasure_iff_norm.mp hCm) (ε / (2 * (t + 1))) (by positivity)
    have hr_close : ∀ᶠ n in atTop, |r n| ≤ t + 1 ∧ |(r n - t) * c| < ε / 2 := by
      have h1 : Tendsto (fun n ↦ |r n|) atTop (𝓝 t) := by simpa [abs_of_pos ht_pos] using hr_lim.abs
      have h2 : Tendsto (fun n ↦ |(r n - t) * c|) atTop (𝓝 0) := by
        simpa using ((hr_lim.sub_const t).mul_const c).abs
      filter_upwards [(tendsto_order.mp h1).2 (t + 1) (by linarith),
        (tendsto_order.mp h2).2 (ε / 2) (half_pos hε)] with _ hn1 hn2
      exact ⟨hn1.le, hn2⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCm_tail
      (.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hm_top.eventually_ge_atTop 1, hr_close] with n hmn ⟨hr_le, hrc_lt⟩
    refine measure_mono fun ω hω ↦ ?_
    simp only [Real.norm_eq_abs, Set.mem_ofPred_eq] at hω ⊢
    have hmn_ne : (m n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hmn).ne'
    have hrewrite : (n : ℝ)⁻¹ * (∑ j ∈ Finset.range (m n), V j ω) - t * c =
        r n * (C_seq (m n) ω - c) + (r n - t) * c := by
      dsimp only [r, C_seq]; field_simp [hmn_ne]; ring
    rw [hrewrite] at hω
    have htri := (abs_add_le (r n * (C_seq (m n) ω - c)) ((r n - t) * c)).trans_lt
      (add_lt_add_of_le_of_lt le_rfl hrc_lt)
    rw [abs_mul] at htri
    have hmul : ε / 2 ≤ (t + 1) * |C_seq (m n) ω - c| :=
      (by linarith : ε / 2 ≤ |r n| * |C_seq (m n) ω - c|).trans
        (mul_le_mul_of_nonneg_right hr_le (abs_nonneg _))
    rw [div_le_iff₀' (by positivity)]; linarith [hmul]

private lemma tendstoInMeasure_cesaro_of_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ℱ : Filtration ℕ mΩ}
    {Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (h_cov : ∀ a b : Fin d, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω)
        atTop (𝓝 (S a b))) :
    ∀ a b : Fin d, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω)
      atTop (fun _ ↦ S a b) := fun a b ↦
  tendstoInMeasure_of_tendsto_ae
    (fun _ ↦ ((Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      stronglyMeasurable_condExp.mono (ℱ.le j)).const_mul _).aestronglyMeasurable) (h_cov a b)

private lemma exists_coord_ge_div_sqrt {d : ℕ} (hd : 0 < d) {v : EuclideanSpace ℝ (Fin d)}
    {α : ℝ} (hα : 0 < α) (hv : α ≤ ‖v‖) : ∃ r : Fin d, α / √(d : ℝ) ≤ |v r| := by
  by_contra! hlt
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq_sum : ‖v‖ ^ 2 < α ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hstrict : ∑ r : Fin d, ‖v r‖ ^ 2 < ∑ _r : Fin d, (α / √(d : ℝ)) ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)) fun r _ ↦ ?_
      rw [Real.norm_eq_abs]; exact sq_lt_sq.mpr (by
        rw [abs_abs, abs_of_pos (div_pos hα (Real.sqrt_pos.mpr hd_pos))]; exact hlt r)
    refine hstrict.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      div_pow, Real.sq_sqrt hd_pos.le]
    exact mul_div_cancel₀ _ hd_pos.ne'
  exact (pow_le_pow_left₀ hα.le hv 2).not_gt hsq_sum

private lemma exists_pos_measure_modulusOfContinuity_le_aux {E : Type*} [PseudoMetricSpace E]
    (μ : Measure C(unitInterval, E)) [IsFiniteMeasure μ] {η : ℝ} (hη : 0 < η)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, μ {γ : C(unitInterval, E) | η ≤ γ.modulusOfContinuity δ} ≤ ε := by
  let s : ℕ → Set C(unitInterval, E) := fun k ↦
    {γ | η ≤ γ.modulusOfContinuity (1 / (k + 1 : ℝ))}
  have hs_meas (k : ℕ) : NullMeasurableSet (s k) μ :=
    (measurableSet_le measurable_const
      (ContinuousMap.measurable_modulusOfContinuity _)).nullMeasurableSet
  have hs_anti : Antitone s := fun _ _ hk γ hγ ↦ hγ.trans <| γ.modulusOfContinuity_mono <|
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have hs_inter : ⋂ k : ℕ, s k = ∅ := by
    ext γ; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, s, mem_ofPred_eq,
      not_le]
    have hd_nhds : Tendsto (fun k : ℕ ↦ 1 / (k + 1 : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity))
    exact ((γ.tendsto_modulusOfContinuity_nhdsWithin_zero.comp hd_nhds).eventually
      (gt_mem_nhds hη)).exists
  have hlim := tendsto_measure_iInter_atTop hs_meas hs_anti ⟨0, measure_ne_top μ _⟩
  rw [hs_inter, measure_empty] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  exact ⟨1 / (k + 1 : ℝ), by positivity, hk.le⟩

private lemma tendsto_probabilityMeasure_sub_of_norm_le_div_sqrt
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {F R : ℕ → Ω → E} {W : ProbabilityMeasure E} {C : ℝ}
    (hF_meas : ∀ n, AEMeasurable (F n) P) (hR_meas : ∀ n, AEMeasurable (R n) P)
    (hF_lim : Tendsto (β := ProbabilityMeasure E)
      (fun n ↦ ⟨P.map (F n), inferInstance⟩) atTop (𝓝 W))
    (hR_bdd : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ᵐ ω ∂P, ‖R n ω‖ ≤ C / √(n : ℝ)) :
    Tendsto (β := ProbabilityMeasure E)
      (fun n ↦ ⟨P.map (fun ω ↦ F n ω - R n ω), inferInstance⟩) atTop (𝓝 W) := by
  have hId : (⟨(W : Measure E).map (id : E → E), inferInstance⟩ : ProbabilityMeasure E) = W :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  have hF_td : TendstoInDistribution F atTop (id : E → E) (fun _ ↦ P) (W : Measure E) :=
    ⟨hF_meas, aemeasurable_id, hId.symm ▸ hF_lim⟩
  have hR_zero (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P.real {ω | ε ≤ ‖-R n ω‖}) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ max 0 C / √(n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (max 0 C)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop 1, hlim.eventually (gt_mem_nhds hε)] with n hn hlt
    have hae : {ω | ε ≤ ‖-R n ω‖} =ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [hR_bdd hn] with ω hω
      simp only [norm_neg, Set.mem_empty_iff_false]
      exact iff_false_intro <| not_le_of_gt <| (hω.trans
        (div_le_div_of_nonneg_right (le_max_right 0 C) (Real.sqrt_nonneg _))).trans_lt hlt
    exact ((measureReal_congr hae).trans measureReal_empty).symm
  have ht := (hF_td.add_of_tendstoInMeasure_zero (fun n ↦ (hR_meas n).neg) hR_zero).tendsto
  change Tendsto (β := ProbabilityMeasure E) _ atTop
    (𝓝 ⟨(W : Measure E).map (id : E → E), inferInstance⟩) at ht
  rw [hId] at ht
  exact ht.congr fun n ↦ ProbabilityMeasure.toMeasure_injective <| by
    simp only [sub_eq_add_neg]; rfl

private lemma floor_mul_min_eq_min_floor_mul (n : ℕ) {x y : ℝ} :
    ⌊(n : ℝ) * min x y⌋₊ = min ⌊(n : ℝ) * x⌋₊ ⌊(n : ℝ) * y⌋₊ :=
  Monotone.map_min fun _ _ h ↦ Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))

end Helpers

section MartingaleTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {ℱ : Filtration ℕ mΩ} {Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {B : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}

/-- **Single-time floor-indexed martingale partial-sum CLT (in-probability Cesàro form).** -/
theorem tendsto_floorSum_multivariateGaussian_of_martingaleDiff (hS : S.PosSemidef)
    (h_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Δ j))
    (h_zero : ∀ j, P[Δ j | ℱ j] =ᵐ[P] 0) (h_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Δ j ω‖ ≤ B)
    (h_cov : ∀ a b : Fin d, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω)
      atTop (fun _ ↦ S a b)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦ (√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range ⌊(n : ℝ) * t⌋₊, Δ j ω),
        inferInstance⟩)
      atTop (𝓝 ⟨multivariateGaussian 0 (t • S), inferInstance⟩) := by
  have hΔ_lp2 (j : ℕ) : MemLp (Δ j) 2 P :=
    memLp_of_stronglyMeasurable_of_ae_norm_le (ℱ.le (j + 1)) (h_adapt j) (h_bdd j) 2
  let k (n : ℕ) : ℕ := ⌊(n : ℝ) * t⌋₊
  let Ξ (n j : ℕ) : Ω → EuclideanSpace ℝ (Fin d) := (√(n : ℝ))⁻¹ • Δ j
  have hΞ_mda : IsMartingaleDiffArray Ξ (fun _ ↦ ℱ) k (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun n j _ ↦ by
      have hlp : MemLp (Ξ n j) 2 P := (hΔ_lp2 j).const_smul (√(n : ℝ))⁻¹
      refine ⟨(h_adapt j).const_smul (√(n : ℝ))⁻¹, hlp, hlp.integrable one_le_two, ?_⟩
      filter_upwards [condExp_smul (μ := P) (√(n : ℝ))⁻¹ (Δ j) (ℱ j), h_zero j] with ω h1 h2
      change P[(√(n : ℝ))⁻¹ • Δ j | ℱ j] ω = 0
      rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
  let M (n : ℕ) : ℝ := (√(n : ℝ))⁻¹ * B
  have hM_lim : Tendsto M atTop (𝓝 0) := by
    simpa [M] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const B
  have hΞ_bdd (n j : ℕ) (_ : j < k n) : ∀ᵐ ω ∂P, ‖Ξ n j ω‖ ≤ M n :=
    (h_bdd j).mono fun ω hω ↦ by
      dsimp only [Ξ, M, Pi.smul_apply]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hcov_prob (a b : Fin d) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P.real {ω | ε ≤
        |(∑ j ∈ Finset.range (k n), (P[fun ω' ↦ Ξ n j ω' a * Ξ n j ω' b | ℱ j]) ω) -
          (t • S) a b|}) atTop (𝓝 0) := by
    have hfl_real : Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
        |((n : ℝ)⁻¹ * ∑ j ∈ Finset.range (k n),
          (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω) - t * S a b|}) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs, k] using
        (tendstoInMeasure_iff_measureReal_norm.mp (tendstoInMeasure_floor_cesaro ht (h_cov a b)))
          ε hε
    refine hfl_real.congr fun n ↦ measureReal_congr ?_
    have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P,
        (P[fun ω' ↦ Ξ n j.1 ω' a * Ξ n j.1 ω' b | ℱ j.1]) ω =
          (n : ℝ)⁻¹ * (P[fun ω' ↦ Δ j.1 ω' a * Δ j.1 ω' b | ℱ j.1]) ω := fun j ↦ by
      have hpt : (fun ω' ↦ Ξ n j.1 ω' a * Ξ n j.1 ω' b) =
          (n : ℝ)⁻¹ • fun ω' ↦ Δ j.1 ω' a * Δ j.1 ω' b := by
        ext ω'; simp only [Ξ, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
        rw [show ((√(n : ℝ))⁻¹ * Δ j.1 ω' a) * ((√(n : ℝ))⁻¹ * Δ j.1 ω' b) =
          ((√(n : ℝ))⁻¹ ^ 2) * (Δ j.1 ω' a * Δ j.1 ω' b) by ring,
          inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact hpt ▸ condExp_smul (μ := P) (n : ℝ)⁻¹ _ (ℱ j.1)
    filter_upwards [eventually_all.mpr hall] with ω hω
    simp only [Matrix.smul_apply, smul_eq_mul]; rw [Finset.mul_sum]
    exact iff_of_eq <| congrArg (fun x ↦ ε ≤ |x - t * S a b|) <|
      Finset.sum_congr rfl fun j hj ↦ (hω ⟨j, Finset.mem_range.mp hj⟩).symm
  refine (hΞ_mda.tendsto_probabilityMeasure_map_sum_multivariate (hS.smul ht)
    hM_lim hΞ_bdd hcov_prob).congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change P.map (fun ω ↦ ∑ j ∈ Finset.range (k n), (√(n : ℝ))⁻¹ • Δ j ω) =
    P.map (fun ω ↦ (√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range (k n), Δ j ω)
  simp_rw [← Finset.smul_sum]

/-- **Single-time floor-indexed martingale partial-sum CLT (almost-sure Cesàro form).** -/
theorem tendsto_floorSum_multivariateGaussian_of_ae_cesaro_cov (hS : S.PosSemidef)
    (h_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Δ j))
    (h_zero : ∀ j, P[Δ j | ℱ j] =ᵐ[P] 0) (h_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Δ j ω‖ ≤ B)
    (h_cov : ∀ a b : Fin d, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω)
        atTop (𝓝 (S a b))) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦ (√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range ⌊(n : ℝ) * t⌋₊, Δ j ω),
        inferInstance⟩)
      atTop (𝓝 ⟨multivariateGaussian 0 (t • S), inferInstance⟩) :=
  tendsto_floorSum_multivariateGaussian_of_martingaleDiff hS h_adapt h_zero h_bdd
    (tendstoInMeasure_cesaro_of_ae h_cov) ht

/-- **Single-time floor-indexed martingale partial-sum CLT with `O(1 / √n)` remainder.** -/
theorem tendsto_floorSum_sub_multivariateGaussian_of_ae_cesaro_cov (hS : S.PosSemidef)
    (h_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Δ j))
    (h_zero : ∀ j, P[Δ j | ℱ j] =ᵐ[P] 0) (h_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Δ j ω‖ ≤ B)
    (h_cov : ∀ a b : Fin d, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω)
        atTop (𝓝 (S a b)))
    {R : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ} (hR_meas : ∀ n, AEMeasurable (R n) P)
    (hR_bdd : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ᵐ ω ∂P, ‖R n ω‖ ≤ C / √(n : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (fun n : ℕ ↦ ⟨P.map (fun ω ↦
          (√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range ⌊(n : ℝ) * t⌋₊, Δ j ω - R n ω),
        inferInstance⟩)
      atTop (𝓝 ⟨multivariateGaussian 0 (t • S), inferInstance⟩) :=
  tendsto_probabilityMeasure_sub_of_norm_le_div_sqrt
    (fun n ↦ (measurable_const_smul (√(n : ℝ))⁻¹).comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun j _ ↦ ((h_adapt j).mono (ℱ.le (j + 1))).aemeasurable))
    hR_meas
    (tendsto_floorSum_multivariateGaussian_of_ae_cesaro_cov hS h_adapt h_zero h_bdd h_cov ht)
    hR_bdd

/-- **Finite-dimensional floor-indexed martingale partial-sum convergence (in-probability Cesàro
form).** -/
theorem tendsto_evalFinset_floorSum_multivariateWienerMeasure_of_martingaleDiff (hS : S.PosSemidef)
    (h_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Δ j))
    (h_zero : ∀ j, P[Δ j | ℱ j] =ᵐ[P] 0) (h_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Δ j ω‖ ≤ B)
    (h_cov : ∀ a b : Fin d, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω)
      atTop (fun _ ↦ S a b)) (I : Finset unitInterval) :
    Tendsto (β := ProbabilityMeasure (I → EuclideanSpace ℝ (Fin d)))
      (fun n : ℕ ↦ ⟨P.map (fun ω (t : I) ↦
          (√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range ⌊(n : ℝ) * (t.1 : ℝ)⌋₊, Δ j ω),
        inferInstance⟩)
      atTop (𝓝 ((multivariateWienerMeasure S hS).map (ContinuousMap.evalFinset I))) := by
  have hB0 : 0 ≤ B := bound_nonneg_of_ae_norm_le (h_bdd 0)
  have hΔ_lp2 (j : ℕ) : MemLp (Δ j) 2 P :=
    memLp_of_stronglyMeasurable_of_ae_norm_le (ℱ.le (j + 1)) (h_adapt j) (h_bdd j) 2
  let F_fl (n : ℕ) (ω : Ω) (t : I) : EuclideanSpace ℝ (Fin d) :=
    (√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range ⌊(n : ℝ) * (t.1 : ℝ)⌋₊, Δ j ω
  have hF_meas (n : ℕ) : AEMeasurable (F_fl n) P := aemeasurable_pi_iff.mpr fun _ ↦
    (measurable_const_smul (√(n : ℝ))⁻¹).comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun j _ ↦ (hΔ_lp2 j).aemeasurable)
  have hφ := continuous_finsetFlatten (d := d) I
  have hψ := continuous_finsetUnflatten (d := d) I
  let μs (n : ℕ) : ProbabilityMeasure (I → EuclideanSpace ℝ (Fin d)) :=
    ⟨P.map (F_fl n), inferInstance⟩
  let μ_lim : ProbabilityMeasure (I → EuclideanSpace ℝ (Fin d)) :=
    (multivariateWienerMeasure S hS).map (ContinuousMap.evalFinset I)
  suffices hφ_tend : Tendsto (fun n ↦ (μs n).map (finsetFlatten I)) atTop
      (𝓝 (μ_lim.map (finsetFlatten I))) by
    have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hφ_tend hψ
    have h_id (ν : ProbabilityMeasure (I → EuclideanSpace ℝ (Fin d))) :
        (ν.map (finsetFlatten I)).map (finsetUnflatten I) = ν :=
      ProbabilityMeasure.toMeasure_injective <| by
        let m : Measure (I → EuclideanSpace ℝ (Fin d)) := ν
        change (m.map (finsetFlatten I)).map (finsetUnflatten I) = m
        rw [Measure.map_map hψ.measurable hφ.measurable, finsetUnflatten_comp_finsetFlatten,
          Measure.map_id]
    simpa only [h_id] using hpush
  rw [ProbabilityMeasure.tendsto_iff_forall_map_inner]; intro z
  let u : I → EuclideanSpace ℝ (Fin d) := finsetUnflatten I z
  let v_u : ℝ≥0 :=
    (∑ s : I, ∑ t : I, min (s.1 : ℝ) (t.1 : ℝ) * ⟪u s, S.toEuclideanLin (u t)⟫).toNNReal
  have hlim_law : (μ_lim.map (finsetFlatten I)).map
      (fun x : EuclideanSpace ℝ (I × Fin d) ↦ ⟪x, z⟫) = ⟨gaussianReal 0 v_u, inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    let mW : Measure C(unitInterval, EuclideanSpace ℝ (Fin d)) := multivariateWienerMeasure S hS
    have hproj_m : Measurable fun x : EuclideanSpace ℝ (I × Fin d) ↦ ⟪x, z⟫ :=
      (continuous_id.inner continuous_const).measurable
    change ((mW.map (ContinuousMap.evalFinset I)).map (finsetFlatten I)).map
      (fun x : EuclideanSpace ℝ (I × Fin d) ↦ ⟪x, z⟫) = gaussianReal 0 v_u
    rw [Measure.map_map hproj_m hφ.measurable,
      Measure.map_map (hproj_m.comp hφ.measurable) (ContinuousMap.measurable_evalFinset I)]
    have hcomp : ((fun x ↦ ⟪x, z⟫) ∘ finsetFlatten I) ∘ ContinuousMap.evalFinset I =
        fun γ : C(unitInterval, EuclideanSpace ℝ (Fin d)) ↦ ∑ t : I, ⟪γ t.1, u t⟫ := by
      ext γ; simp only [Function.comp_apply]
      simpa [ContinuousMap.evalFinset_apply] using
        inner_finsetFlatten I (ContinuousMap.evalFinset I γ) z
    rw [hcomp]; exact (hasLaw_sum_inner_eval_multivariateWienerMeasure S hS I u).map_eq
  rw [hlim_law]
  let w_vec (n j : ℕ) : EuclideanSpace ℝ (Fin d) :=
    (√(n : ℝ))⁻¹ • ∑ t : I, if j < ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ then u t else 0
  let ξ (n j : ℕ) (ω : Ω) : ℝ := ⟪Δ j ω, w_vec n j⟫
  have hΔ_mda : IsMartingaleDiffArray (fun (_ : ℕ) j ↦ Δ j) (fun _ ↦ ℱ) id (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun _ j _ ↦
      ⟨h_adapt j, hΔ_lp2 j, (hΔ_lp2 j).integrable one_le_two, h_zero j⟩
  have hξ_mda : IsMartingaleDiffArray ξ (fun _ ↦ ℱ) id (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun n j hj ↦
      isMartingaleDiffArray_iff.mp (hΔ_mda.inner_right (w_vec n j)) n j hj
  let U_sum : ℝ := ∑ t : I, ‖u t‖
  let M (n : ℕ) : ℝ := (√(n : ℝ))⁻¹ * (B * U_sum)
  have hM_lim : Tendsto M atTop (𝓝 0) := by
    simpa [M] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const (B * U_sum)
  have hξ_bdd (n j : ℕ) (_ : j < id n) : ∀ᵐ ω ∂P, |ξ n j ω| ≤ M n := by
    have hw_le : ‖w_vec n j‖ ≤ (√(n : ℝ))⁻¹ * U_sum := by
      dsimp only [w_vec, U_sum]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
      exact Finset.sum_le_sum fun t _ ↦ by
        by_cases hjt : j < ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ <;> simp [hjt]
    filter_upwards [h_bdd j] with ω hω
    calc |⟪Δ j ω, w_vec n j⟫| ≤ ‖Δ j ω‖ * ‖w_vec n j‖ := abs_real_inner_le_norm _ _
      _ ≤ B * ((√(n : ℝ))⁻¹ * U_sum) := mul_le_mul hω hw_le (norm_nonneg _) hB0
      _ = M n := by dsimp [M]; ring
  have hV_prob (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P.real {ω | ε ≤
        |rowPredictableQuadVar ξ (fun _ ↦ ℱ) id (fun _ ↦ P) n ω - (v_u : ℝ)|})
        atTop (𝓝 0) := by
    let term_n (q : (I × Fin d) × (I × Fin d)) (n : ℕ) (ω : Ω) : ℝ :=
      u q.1.1 q.1.2 * u q.2.1 q.2.2 *
        ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range ⌊(n : ℝ) * min (q.1.1.1 : ℝ) (q.2.1.1 : ℝ)⌋₊,
          (P[fun ω' ↦ Δ j ω' q.1.2 * Δ j ω' q.2.2 | ℱ j]) ω)
    let term_lim (q : (I × Fin d) × (I × Fin d)) : ℝ :=
      u q.1.1 q.1.2 * u q.2.1 q.2.2 * (min (q.1.1.1 : ℝ) (q.2.1.1 : ℝ) * S q.1.2 q.2.2)
    have hsum_tm : TendstoInMeasure P
        (fun n ω ↦ ∑ q : (I × Fin d) × (I × Fin d), term_n q n ω)
        atTop (fun _ ↦ ∑ q : (I × Fin d) × (I × Fin d), term_lim q) :=
      tendstoInMeasure_finsetSum Finset.univ fun q _ ↦
        tendstoInMeasure_const_mul_real (u q.1.1 q.1.2 * u q.2.1 q.2.2)
          (tendstoInMeasure_floor_cesaro (le_min q.1.1.1.2.1 q.2.1.1.2.1) (h_cov q.1.2 q.2.2))
    have hlim_sum_eq : (∑ q : (I × Fin d) × (I × Fin d), term_lim q) = (v_u : ℝ) := by
      rw [Real.coe_toNNReal _ (sum_min_inner_toEuclideanLin_nonneg hS I u), Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [term_lim, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hV_ae (n : ℕ) : rowPredictableQuadVar ξ (fun _ ↦ ℱ) id (fun _ ↦ P) n =ᵐ[P]
        fun ω ↦ ∑ q : (I × Fin d) × (I × Fin d), term_n q n ω := by
      have hall : ∀ j : Fin n, ∀ᵐ ω ∂P,
          (P[fun ω' ↦ ξ n j.1 ω' ^ 2 | ℱ j.1]) ω =
            ∑ a : Fin d, ∑ b : Fin d, (w_vec n j.1) a * (w_vec n j.1) b *
              (P[fun ω' ↦ Δ j.1 ω' a * Δ j.1 ω' b | ℱ j.1]) ω :=
        fun j ↦ hΔ_mda.condExp_inner_sq_ae_eq (w_vec n j.1) n j.2
      filter_upwards [eventually_all.mpr hall] with ω hω
      rw [rowPredictableQuadVar_def, id_eq]
      have hw_prod (j : ℕ) (a b : Fin d) :
          (w_vec n j) a * (w_vec n j) b = (n : ℝ)⁻¹ * ∑ s : I, ∑ t : I,
            if j < ⌊(n : ℝ) * min (s.1 : ℝ) (t.1 : ℝ)⌋₊ then u s a * u t b else 0 := by
        have hwa (c : Fin d) : (w_vec n j) c = (√(n : ℝ))⁻¹ *
            ∑ t : I, if j < ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ then u t c else 0 := by
          simp only [w_vec, PiLp.smul_apply, smul_eq_mul, ofLp_sum, Finset.sum_apply]
          congr 1; exact Finset.sum_congr rfl fun t _ ↦ by
            by_cases h : j < ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ <;> simp [h]
        rw [hwa a, hwa b]
        calc ((√(n : ℝ))⁻¹ * ∑ s : I, if j < ⌊(n : ℝ) * (s.1 : ℝ)⌋₊ then u s a else 0) *
              ((√(n : ℝ))⁻¹ * ∑ t : I, if j < ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ then u t b else 0)
            = ((√(n : ℝ))⁻¹ ^ 2) * ((∑ s : I, if j < ⌊(n : ℝ) * (s.1 : ℝ)⌋₊ then u s a else 0) *
                (∑ t : I, if j < ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ then u t b else 0)) := by ring
          _ = (n : ℝ)⁻¹ * ∑ s : I, ∑ t : I,
                if j < ⌊(n : ℝ) * min (s.1 : ℝ) (t.1 : ℝ)⌋₊ then u s a * u t b else 0 := by
              rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.sum_mul]; congr 1
              refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [floor_mul_min_eq_min_floor_mul]
              by_cases hs : j < ⌊(n : ℝ) * (s.1 : ℝ)⌋₊ <;>
                by_cases ht : j < ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ <;> simp [hs, ht]
      have hj_eq (j : ℕ) (hj : j ∈ Finset.range n) :
          (P[fun ω' ↦ ξ n j ω' ^ 2 | ℱ j]) ω =
            ∑ q : (I × Fin d) × (I × Fin d),
              if j < ⌊(n : ℝ) * min (q.1.1.1 : ℝ) (q.2.1.1 : ℝ)⌋₊ then
                u q.1.1 q.1.2 * u q.2.1 q.2.2 *
                  ((n : ℝ)⁻¹ * (P[fun ω' ↦ Δ j ω' q.1.2 * Δ j ω' q.2.2 | ℱ j]) ω)
              else 0 := by
        rw [hω ⟨j, Finset.mem_range.mp hj⟩]
        simp_rw [hw_prod, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          by_cases hjm : j < ⌊(n : ℝ) * min (s.1 : ℝ) (t.1 : ℝ)⌋₊ <;> simp [hjm]; ring
      rw [Finset.sum_congr rfl hj_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_; dsimp only [term_n]
      have hfl_le : ⌊(n : ℝ) * min (q.1.1.1 : ℝ) (q.2.1.1 : ℝ)⌋₊ ≤ n :=
        Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg n)
          ((min_le_left _ _).trans q.1.1.1.2.2))
      have hsub : (Finset.range n).filter
          (fun j ↦ j < ⌊(n : ℝ) * min (q.1.1.1 : ℝ) (q.2.1.1 : ℝ)⌋₊) =
          Finset.range ⌊(n : ℝ) * min (q.1.1.1 : ℝ) (q.2.1.1 : ℝ)⌋₊ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [← Finset.sum_filter, hsub, ← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
    have htm_real : Tendsto (fun n ↦ P.real {ω | ε ≤
        |(∑ q : (I × Fin d) × (I × Fin d), term_n q n ω) - (v_u : ℝ)|}) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs, hlim_sum_eq] using
        (tendstoInMeasure_iff_measureReal_norm.mp hsum_tm) ε hε
    refine htm_real.congr fun n ↦ measureReal_congr ?_
    filter_upwards [hV_ae n] with ω hω; rw [hω]
  refine (hξ_mda.tendsto_probabilityMeasure_map_sum hM_lim hξ_bdd hV_prob).congr fun n ↦
    ProbabilityMeasure.toMeasure_injective ?_
  have hproj_m : Measurable fun x : EuclideanSpace ℝ (I × Fin d) ↦ ⟪x, z⟫ :=
    (continuous_id.inner continuous_const).measurable
  change P.map (fun ω ↦ ∑ j ∈ Finset.range (id n), ξ n j ω) =
    ((P.map (F_fl n)).map (finsetFlatten I)).map (fun x : EuclideanSpace ℝ (I × Fin d) ↦ ⟪x, z⟫)
  rw [AEMeasurable.map_map_of_aemeasurable hφ.measurable.aemeasurable (hF_meas n),
    AEMeasurable.map_map_of_aemeasurable hproj_m.aemeasurable
      (hφ.measurable.comp_aemeasurable (hF_meas n))]
  congr 1; ext ω; simp only [Function.comp_apply, id_eq, ξ, w_vec, F_fl, inner_finsetFlatten]
  change (∑ j ∈ Finset.range n,
      ⟪Δ j ω, (√(n : ℝ))⁻¹ • ∑ t : I, if j < ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ then u t else 0⟫) =
    ∑ t : I, ⟪(√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range ⌊(n : ℝ) * (t.1 : ℝ)⌋₊, Δ j ω, u t⟫
  have hrhs : (∑ t : I, ⟪(√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range ⌊(n : ℝ) * (t.1 : ℝ)⌋₊, Δ j ω, u t⟫) =
      ∑ t : I, (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range ⌊(n : ℝ) * (t.1 : ℝ)⌋₊, ⟪Δ j ω, u t⟫ :=
    Finset.sum_congr rfl fun t _ ↦ by rw [real_inner_smul_left, sum_inner]
  have hlhs : (∑ j ∈ Finset.range n,
      ⟪Δ j ω, (√(n : ℝ))⁻¹ • ∑ t : I, if j < ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ then u t else 0⟫) =
      ∑ t : I, (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n,
        if j < ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ then ⟪Δ j ω, u t⟫ else 0 := by
    simp_rw [inner_smul_right, inner_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j < ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ <;> simp [hj]
  rw [hrhs, hlhs]; refine Finset.sum_congr rfl fun t _ ↦ congrArg ((√(n : ℝ))⁻¹ * ·) ?_
  have hfl_le : ⌊(n : ℝ) * (t.1 : ℝ)⌋₊ ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg n) t.1.2.2)
  rw [← Finset.sum_filter]; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- **Finite-dimensional floor-indexed martingale partial-sum convergence (almost-sure Cesàro
form).** -/
theorem tendsto_evalFinset_floorSum_multivariateWienerMeasure_of_ae_cesaro_cov (hS : S.PosSemidef)
    (h_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Δ j))
    (h_zero : ∀ j, P[Δ j | ℱ j] =ᵐ[P] 0) (h_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Δ j ω‖ ≤ B)
    (h_cov : ∀ a b : Fin d, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω)
        atTop (𝓝 (S a b))) (I : Finset unitInterval) :
    Tendsto (β := ProbabilityMeasure (I → EuclideanSpace ℝ (Fin d)))
      (fun n : ℕ ↦ ⟨P.map (fun ω (t : I) ↦
          (√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range ⌊(n : ℝ) * (t.1 : ℝ)⌋₊, Δ j ω),
        inferInstance⟩)
      atTop (𝓝 ((multivariateWienerMeasure S hS).map (ContinuousMap.evalFinset I))) :=
  tendsto_evalFinset_floorSum_multivariateWienerMeasure_of_martingaleDiff hS h_adapt h_zero h_bdd
    (tendstoInMeasure_cesaro_of_ae h_cov) I

/-- **Finite-dimensional floor-indexed martingale partial-sum convergence with `O(1 / √n)`
remainder (in-probability Cesàro form).** -/
theorem tendsto_evalFinset_floorSum_sub_multivariateWienerMeasure_of_martingaleDiff
    (hS : S.PosSemidef) (h_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Δ j))
    (h_zero : ∀ j, P[Δ j | ℱ j] =ᵐ[P] 0) (h_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Δ j ω‖ ≤ B)
    (h_cov : ∀ a b : Fin d, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω)
      atTop (fun _ ↦ S a b)) (I : Finset unitInterval)
    {R : ℕ → Ω → I → EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hR_meas : ∀ n (t : I), AEMeasurable (fun ω ↦ R n ω t) P)
    (hR_bdd : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ t : I, ∀ᵐ ω ∂P, ‖R n ω t‖ ≤ C / √(n : ℝ)) :
    Tendsto (β := ProbabilityMeasure (I → EuclideanSpace ℝ (Fin d)))
      (fun n : ℕ ↦ ⟨P.map (fun ω (t : I) ↦
          (√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range ⌊(n : ℝ) * (t.1 : ℝ)⌋₊, Δ j ω - R n ω t),
        inferInstance⟩)
      atTop (𝓝 ((multivariateWienerMeasure S hS).map (ContinuousMap.evalFinset I))) :=
  tendsto_probabilityMeasure_sub_of_norm_le_div_sqrt (C := max 0 C)
    (fun n ↦ aemeasurable_pi_iff.mpr fun _ ↦
      (measurable_const_smul (√(n : ℝ))⁻¹).comp_aemeasurable
        (Finset.aemeasurable_fun_sum _ fun j _ ↦ ((h_adapt j).mono (ℱ.le (j + 1))).aemeasurable))
    (fun n ↦ aemeasurable_pi_iff.mpr fun t ↦ hR_meas n t)
    (tendsto_evalFinset_floorSum_multivariateWienerMeasure_of_martingaleDiff hS h_adapt h_zero
      h_bdd h_cov I)
    fun n hn ↦ by
      filter_upwards [eventually_all.mpr (hR_bdd hn)] with ω hω
      exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun t ↦
        (hω t).trans (div_le_div_of_nonneg_right (le_max_right 0 C) (Real.sqrt_nonneg _))

/-- **Finite-dimensional floor-indexed martingale partial-sum convergence with `O(1 / √n)`
remainder (almost-sure Cesàro form).** -/
theorem tendsto_evalFinset_floorSum_sub_multivariateWienerMeasure_of_ae_cesaro_cov
    (hS : S.PosSemidef) (h_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Δ j))
    (h_zero : ∀ j, P[Δ j | ℱ j] =ᵐ[P] 0) (h_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Δ j ω‖ ≤ B)
    (h_cov : ∀ a b : Fin d, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω)
        atTop (𝓝 (S a b))) (I : Finset unitInterval)
    {R : ℕ → Ω → I → EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hR_meas : ∀ n (t : I), AEMeasurable (fun ω ↦ R n ω t) P)
    (hR_bdd : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ t : I, ∀ᵐ ω ∂P, ‖R n ω t‖ ≤ C / √(n : ℝ)) :
    Tendsto (β := ProbabilityMeasure (I → EuclideanSpace ℝ (Fin d)))
      (fun n : ℕ ↦ ⟨P.map (fun ω (t : I) ↦
          (√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range ⌊(n : ℝ) * (t.1 : ℝ)⌋₊, Δ j ω - R n ω t),
        inferInstance⟩)
      atTop (𝓝 ((multivariateWienerMeasure S hS).map (ContinuousMap.evalFinset I))) :=
  tendsto_evalFinset_floorSum_sub_multivariateWienerMeasure_of_martingaleDiff
    hS h_adapt h_zero h_bdd (tendstoInMeasure_cesaro_of_ae h_cov) I hR_meas hR_bdd

/-- **Path-space tightness of normalized broken-line walks for uniformly bounded multivariate
martingale differences.** -/
theorem isTightMeasureSet_range_map_donskerWalk_of_martingaleDiff
    (h_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Δ j))
    (h_zero : ∀ j, P[Δ j | ℱ j] =ᵐ[P] 0) (h_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Δ j ω‖ ≤ B) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦ P.map (donskerWalk n Δ)) := by
  have hΔ_meas (j : ℕ) : AEMeasurable (Δ j) P := ((h_adapt j).mono (ℱ.le (j + 1))).aemeasurable
  have hW_meas (n : ℕ) : AEMeasurable (donskerWalk n Δ) P := aemeasurable_donskerWalk hΔ_meas
  rw [MeasureTheory.isTightMeasureSet_continuousMap_unitInterval_iff_eval_zero_and_modulus]
  refine ⟨isTightMeasureSet_singleton (μ := Measure.dirac (0 : EuclideanSpace ℝ (Fin d))).subset
    ?_, fun η hη ε hε ↦ ?_⟩
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; dsimp only
    rw [Set.mem_singleton_iff,
      AEMeasurable.map_map_of_aemeasurable (ContinuousMap.measurable_eval 0).aemeasurable
        (hW_meas n)]
    have hzero : ((fun γ : C(unitInterval, EuclideanSpace ℝ (Fin d)) ↦ γ 0) ∘ donskerWalk n Δ) =
        fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d)) := by ext ω i; simp [donskerWalk_apply_zero]
    rw [hzero, Measure.map_const, measure_univ, one_smul]
  · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · refine ⟨1, zero_lt_one, ?_⟩; rintro _ ⟨n, rfl⟩
      have hemp : {γ : C(unitInterval, EuclideanSpace ℝ (Fin 0)) |
          η ≤ γ.modulusOfContinuity 1} = ∅ := by
        ext γ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have h0 : γ.modulusOfContinuity 1 ≤ 0 :=
          (γ.modulusOfContinuity_le_iff zero_le_one le_rfl).mpr fun s t _ ↦ by
            rw [Subsingleton.elim (γ s) (γ t), dist_self]
        linarith
      simp [hemp]
    · let M : ℝ := max B 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
      have hε_real : 0 < (min ε 1).toReal := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
        ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
      let ε₀ : ℝ := (min ε 1).toReal
      let η' : ℝ := η / (6 * √(d : ℝ))
      have hη' : 0 < η' := by positivity
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((88 * (d : ℝ) * M ^ 4 / η' ^ 4 + 1) / ε₀)
      let m : ℕ := m₀ + 1
      have hm : 1 ≤ m := Nat.succ_pos m₀
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hm_small : (88 * (d : ℝ) * M ^ 4 / η' ^ 4) / (m : ℝ) ≤ ε₀ := by
        have hgt : (88 * (d : ℝ) * M ^ 4 / η' ^ 4 + 1) / ε₀ < (m : ℝ) :=
          hm₀.trans (by exact_mod_cast Nat.lt_succ_self m₀)
        rw [div_le_iff₀ hm_pos]; linarith [(div_lt_iff₀ hε_real).mp hgt]
      let N₀ : ℕ := 2 * m
      have htail_large {n : ℕ} (hn : N₀ ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδm : δ ≤ 1 / (m : ℝ)) :
          (P.map (donskerWalk n Δ)) {γ | η ≤ γ.modulusOfContinuity δ} ≤ ε := by
        have hmn : m ≤ n := by omega
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hmn)
        rw [Measure.map_apply_of_aemeasurable (hW_meas n)
          (measurableSet_le measurable_const (ContinuousMap.measurable_modulusOfContinuity δ))]
        let a (j : Fin m) : ℕ := ⌊(j : ℝ) * n / m⌋₊
        let L (j : Fin m) : ℕ := min n (⌊((j : ℝ) + 1) * n / m⌋₊ + 1) - a j
        have hsub : donskerWalk n Δ ⁻¹' {γ | η ≤ γ.modulusOfContinuity δ} ⊆
            ⋃ p : Fin m × Fin d, {ω | ∃ k ≤ L p.1,
              η' ≤ |∑ i ∈ Finset.range k, (√(n : ℝ))⁻¹ * Δ (a p.1 + i) ω p.2|} := by
          intro ω hω
          rcases Set.mem_iUnion.mp
            (ContinuousMap.setOf_modulusOfContinuity_ge_subset_iUnion_unitInterval hm hδ.le hδm η
              hω) with ⟨j, t, ⟨ht₁, ht₂⟩, hdist⟩
          have hmem : (j : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 := unitInterval.div_mem
            (Nat.cast_nonneg j) (Nat.cast_nonneg m) (Nat.cast_le.mpr j.isLt.le)
          have hwalk_eq : donskerWalk n Δ ω = brokenLine n (fun i ↦ (√(n : ℝ))⁻¹ • Δ i ω) := by
            rw [donskerWalk_def, ← brokenLine_smul]; rfl
          rw [hwalk_eq] at hdist
          obtain ⟨k, hk_le, hk_dist⟩ := exists_le_sub_dist_brokenLine_le_two_mul_norm_sum_Ico
            hm hmn j.isLt (fun i ↦ (√(n : ℝ))⁻¹ • Δ i ω) hmem ht₁ ht₂
          have hnorm_ge : η / 6 ≤ ‖∑ i ∈ Finset.Ico (a j) (a j + k), (√(n : ℝ))⁻¹ • Δ i ω‖ := by
            linarith [hdist.trans hk_dist]
          obtain ⟨r, hr_ge⟩ := exists_coord_ge_div_sqrt hd_pos (by positivity : 0 < η / 6) hnorm_ge
          refine Set.mem_iUnion.mpr ⟨(j, r), k, hk_le, ?_⟩
          have hIco_eq : (∑ i ∈ Finset.Ico (a j) (a j + k), (√(n : ℝ))⁻¹ • Δ i ω) r =
              ∑ i ∈ Finset.range k, (√(n : ℝ))⁻¹ * Δ (a j + i) ω r := by
            rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ofLp_sum]; simp
          rw [← hIco_eq]
          exact (by dsimp [η']; ring_nf; exact le_rfl : η' ≤ (η / 6) / √(d : ℝ)).trans hr_ge
        have hcell_real (p : Fin m × Fin d) :
            P.real {ω | ∃ k ≤ L p.1,
              η' ≤ |∑ i ∈ Finset.range k, (√(n : ℝ))⁻¹ * Δ (a p.1 + i) ω p.2|} ≤
              (88 * M ^ 4 / (m : ℝ) ^ 2) / η' ^ 4 := by
          obtain ⟨j, r⟩ := p
          let 𝒢 : Filtration ℕ mΩ :=
            ⟨fun k ↦ ℱ (a j + k), fun _ _ hkl ↦ ℱ.mono (Nat.add_le_add_left hkl _),
              fun k ↦ ℱ.le _⟩
          let d_seq (k : ℕ) (ω : Ω) : ℝ := (√(n : ℝ))⁻¹ * Δ (a j + k) ω r
          have hd_adapt (k : ℕ) : StronglyMeasurable[𝒢 (k + 1)] (d_seq k) := by
            change StronglyMeasurable[ℱ (a j + (k + 1))] (d_seq k); rw [← Nat.add_assoc]
            exact ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp_stronglyMeasurable
              (h_adapt (a j + k))).const_mul _
          have hd_bdd (k : ℕ) : ∀ᵐ ω ∂P, |d_seq k ω| ≤ M / √(n : ℝ) := by
            filter_upwards [h_bdd (a j + k)] with ω hω
            dsimp only [d_seq]
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left
              (((PiLp.norm_apply_le (Δ (a j + k) ω) r).trans hω).trans (le_max_left B 1))
              (inv_nonneg.mpr (Real.sqrt_nonneg _))
          have hd_lp4 (k : ℕ) : MemLp (d_seq k) (4 : ℕ) P :=
            memLp_of_stronglyMeasurable_of_ae_norm_le (𝒢.le (k + 1)) (hd_adapt k)
              (hd_bdd k) (4 : ℕ)
          have hd_zero (k : ℕ) : P[d_seq k | 𝒢 k] =ᵐ[P] 0 := by
            let pr : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
              (√(n : ℝ))⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) r
            have hcomp : d_seq k = pr ∘ Δ (a j + k) := by ext ω; simp [d_seq, pr]
            have hint : Integrable (Δ (a j + k)) P :=
              (memLp_of_stronglyMeasurable_of_ae_norm_le (ℱ.le _) (h_adapt _) (h_bdd _)
                1).integrable le_rfl
            rw [hcomp]; exact (pr.comp_condExp_comm hint).symm.trans
              ((h_zero (a j + k)).mono fun _ hω ↦ by simp [Function.comp_apply, 𝒢, hω])
          have hd_sq (k : ℕ) :
              ∀ᵐ ω ∂P, (P[fun ω' ↦ d_seq k ω' ^ 2 | 𝒢 k]) ω ≤ M ^ 2 / (n : ℝ) := by
            have hpt : ∀ᵐ ω ∂P, d_seq k ω ^ 2 ≤ M ^ 2 / (n : ℝ) :=
              (hd_bdd k).mono fun ω hω ↦ by
                calc d_seq k ω ^ 2 = |d_seq k ω| ^ 2 := (sq_abs _).symm
                  _ ≤ (M / √(n : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hω 2
                  _ = M ^ 2 / (n : ℝ) := by rw [div_pow, Real.sq_sqrt hn_pos.le]
            refine (condExp_mono ((hd_lp4 k).mono_exponent (by norm_num)).integrable_sq
              (integrable_const (M ^ 2 / (n : ℝ))) hpt).trans ?_
            rw [condExp_const (𝒢.le k)]
          have hd_four (k : ℕ) : ∫ ω, d_seq k ω ^ 4 ∂P ≤ M ^ 4 / (n : ℝ) ^ 2 := by
            have h4eq (x : ℝ) : |x| ^ 4 = x ^ 4 := by
              calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
                _ = (x ^ 2) ^ 2 := by rw [sq_abs]
                _ = x ^ 4 := by ring
            have hpt : ∀ᵐ ω ∂P, d_seq k ω ^ 4 ≤ M ^ 4 / (n : ℝ) ^ 2 :=
              (hd_bdd k).mono fun ω hω ↦ by
                calc d_seq k ω ^ 4 = |d_seq k ω| ^ 4 := (h4eq _).symm
                  _ ≤ (M / √(n : ℝ)) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hω 4
                  _ = M ^ 4 / (n : ℝ) ^ 2 := by
                      rw [div_pow, show (√(n : ℝ)) ^ 4 = ((√(n : ℝ)) ^ 2) ^ 2 by ring,
                        Real.sq_sqrt hn_pos.le]
            have hint4 : Integrable (fun ω ↦ d_seq k ω ^ 4) P :=
              ((hd_lp4 k).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
                (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs, h4eq])
            exact (integral_mono_ae hint4 (integrable_const _) hpt).trans_eq (by simp)
          have hburk := measureReal_exists_le_abs_sum_ge_le_of_martingale_diff (μ := P) (ℱ := 𝒢)
            (d := d_seq) (m := L j) (A := M ^ 2 / (n : ℝ)) (B := M ^ 4 / (n : ℝ) ^ 2) (η := η')
            (by positivity) hη' (fun k _ ↦ hd_adapt k) (fun k _ ↦ hd_lp4 k)
            (fun k _ ↦ hd_zero k) (fun k _ ↦ hd_sq k) (fun k _ ↦ hd_four k)
          have hL_le : (L j : ℝ) ≤ 2 * (n : ℝ) / (m : ℝ) := by
            have ha_gt : (j : ℝ) * n / m - 1 < (a j : ℝ) := by
              linarith [Nat.lt_floor_add_one ((j : ℝ) * n / m)]
            have hb_le : ((min n (⌊((j : ℝ) + 1) * n / m⌋₊ + 1) : ℕ) : ℝ) ≤
                ((j : ℝ) + 1) * n / m + 1 := by
              have h1 : ((min n (⌊((j : ℝ) + 1) * n / m⌋₊ + 1) : ℕ) : ℝ) ≤
                  (⌊((j : ℝ) + 1) * n / m⌋₊ : ℝ) + 1 := by exact_mod_cast Nat.min_le_right _ _
              linarith [Nat.floor_le (by positivity : 0 ≤ ((j : ℝ) + 1) * n / m)]
            have ha_le_b : a j ≤ min n (⌊((j : ℝ) + 1) * n / m⌋₊ + 1) := by
              refine le_min (Nat.floor_le_of_le ?_) (Nat.le_succ_of_le (Nat.floor_mono ?_))
              · have hj1 : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast j.isLt.le
                exact (by gcongr : (j : ℝ) * n / m ≤ (m : ℝ) * n / m).trans_eq
                  (mul_div_cancel_left₀ (n : ℝ) hm_pos.ne')
              · gcongr; linarith
            rw [show (L j : ℝ) = ((min n (⌊((j : ℝ) + 1) * n / m⌋₊ + 1) : ℕ) : ℝ) - (a j : ℝ) from
              Nat.cast_sub ha_le_b]
            have hdiff : ((j : ℝ) + 1) * n / m - (j : ℝ) * n / m = (n : ℝ) / (m : ℝ) := by ring
            have h2_le : 2 ≤ (n : ℝ) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr (by exact_mod_cast hn)
            linarith [show 2 * ((n : ℝ) / (m : ℝ)) = 2 * (n : ℝ) / (m : ℝ) by ring]
          have hnum : 16 * (M ^ 2 / (n : ℝ)) ^ 2 * (L j : ℝ) ^ 2 +
              12 * (M ^ 4 / (n : ℝ) ^ 2) * (L j : ℝ) ≤ 88 * M ^ 4 / (m : ℝ) ^ 2 := by
            have hL2 : (L j : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 / (m : ℝ) ^ 2 :=
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le 2).trans_eq (by ring)
            have h1 : 16 * (M ^ 2 / (n : ℝ)) ^ 2 * (L j : ℝ) ^ 2 ≤ 64 * M ^ 4 / (m : ℝ) ^ 2 :=
              (mul_le_mul_of_nonneg_left hL2 (by positivity)).trans_eq
                (by field_simp [hn_pos.ne', hm_pos.ne']; ring)
            have hnm2 : (2 * (n : ℝ) / (m : ℝ)) / (n : ℝ) ^ 2 ≤ 2 / (m : ℝ) ^ 2 := by
              have hmn_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
              rw [show (2 * (n : ℝ) / (m : ℝ)) / (n : ℝ) ^ 2 = 2 / ((m : ℝ) * (n : ℝ)) by
                field_simp [hn_pos.ne', hm_pos.ne']]
              exact div_le_div_of_nonneg_left zero_le_two (by positivity)
                (by rw [sq]; exact mul_le_mul_of_nonneg_left hmn_le hm_pos.le)
            have h2 : 12 * (M ^ 4 / (n : ℝ) ^ 2) * (L j : ℝ) ≤ 24 * M ^ 4 / (m : ℝ) ^ 2 :=
              (mul_le_mul_of_nonneg_left hL_le (by positivity)).trans <|
                (show 12 * (M ^ 4 / (n : ℝ) ^ 2) * (2 * (n : ℝ) / (m : ℝ)) =
                  12 * M ^ 4 * ((2 * (n : ℝ) / (m : ℝ)) / (n : ℝ) ^ 2) by ring) ▸
                (mul_le_mul_of_nonneg_left hnm2 (by positivity)).trans_eq (by ring)
            exact (add_le_add h1 h2).trans_eq (by ring)
          exact hburk.trans (div_le_div_of_nonneg_right hnum (by positivity))
        have h_union : P (donskerWalk n Δ ⁻¹' {γ | η ≤ γ.modulusOfContinuity δ}) ≤
            ∑ p : Fin m × Fin d, P {ω | ∃ k ≤ L p.1,
              η' ≤ |∑ i ∈ Finset.range k, (√(n : ℝ))⁻¹ * Δ (a p.1 + i) ω p.2|} :=
          (measure_mono hsub).trans (measure_iUnion_fintype_le P _)
        have hne_top : (∑ p : Fin m × Fin d, P {ω | ∃ k ≤ L p.1,
            η' ≤ |∑ i ∈ Finset.range k, (√(n : ℝ))⁻¹ * Δ (a p.1 + i) ω p.2|}) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _
        have htot_real : P.real (donskerWalk n Δ ⁻¹' {γ | η ≤ γ.modulusOfContinuity δ}) ≤ ε₀ := by
          have h1 := ENNReal.toReal_mono hne_top h_union
          rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _] at h1
          calc P.real (donskerWalk n Δ ⁻¹' {γ | η ≤ γ.modulusOfContinuity δ})
              ≤ ∑ p : Fin m × Fin d, P.real {ω | ∃ k ≤ L p.1,
                  η' ≤ |∑ i ∈ Finset.range k, (√(n : ℝ))⁻¹ * Δ (a p.1 + i) ω p.2|} := h1
            _ ≤ ∑ _p : Fin m × Fin d, (88 * M ^ 4 / (m : ℝ) ^ 2) / η' ^ 4 :=
                Finset.sum_le_sum fun p _ ↦ hcell_real p
            _ = (88 * (d : ℝ) * M ^ 4 / η' ^ 4) / (m : ℝ) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                  nsmul_eq_mul, Nat.cast_mul]
                field_simp [hm_pos.ne']
            _ ≤ ε₀ := hm_small
        rw [← MeasureTheory.ofReal_measureReal]
        exact (ENNReal.ofReal_le_ofReal htot_real).trans
          (ENNReal.ofReal_toReal ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne ▸
            min_le_left ε 1)
      choose δ_seq hδ_pos hδ_le using fun n : ℕ ↦
        exists_pos_measure_modulusOfContinuity_le_aux (P.map (donskerWalk n Δ)) hη hε
      let S_δ : Finset ℝ := insert (1 / (m : ℝ)) ((Finset.range N₀).image δ_seq)
      let δ : ℝ := S_δ.min' (Finset.insert_nonempty _ _)
      have hδ_gt : 0 < δ := by
        rw [Finset.lt_min'_iff]; intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr_im
        · positivity
        · rcases Finset.mem_image.mp hr_im with ⟨n, -, rfl⟩; exact hδ_pos n
      refine ⟨δ, hδ_gt, ?_⟩; rintro _ ⟨n, rfl⟩
      rcases lt_or_ge n N₀ with hn_lt | hn_ge
      · have hδ_le_n : δ ≤ δ_seq n := S_δ.min'_le _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn_lt)))
        refine (measure_mono ?_).trans (hδ_le n)
        intro γ hγ; exact le_trans hγ (γ.modulusOfContinuity_mono hδ_le_n)
      · exact htail_large hn_ge hδ_gt (S_δ.min'_le _ (Finset.mem_insert_self _ _))

/-- **Multivariate Bounded-Increment Martingale Functional Central Limit Theorem** (Brown 1971;
Helland 1982; in-probability Cesàro covariance form). -/
theorem tendsto_donskerWalk_multivariateWienerMeasure_of_martingaleDiff (hS : S.PosSemidef)
    (h_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Δ j))
    (h_zero : ∀ j, P[Δ j | ℱ j] =ᵐ[P] 0) (h_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Δ j ω‖ ≤ B)
    (h_cov : ∀ a b : Fin d, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω)
      atTop (fun _ ↦ S a b)) :
    Tendsto (β := ProbabilityMeasure C(unitInterval, EuclideanSpace ℝ (Fin d)))
      (fun n : ℕ ↦ ⟨P.map (donskerWalk n Δ), inferInstance⟩)
      atTop (𝓝 (multivariateWienerMeasure S hS)) := by
  have hΔ_meas (j : ℕ) : AEMeasurable (Δ j) P := ((h_adapt j).mono (ℱ.le (j + 1))).aemeasurable
  let Ps : ℕ → ProbabilityMeasure C(unitInterval, EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ ⟨P.map (donskerWalk n Δ), inferInstance⟩
  change Tendsto Ps atTop (𝓝 (multivariateWienerMeasure S hS))
  rw [ProbabilityMeasure.tendsto_continuousMap_iff_isTightMeasureSet_and_forall_finset]
  refine ⟨isTightMeasureSet_range_map_donskerWalk_of_martingaleDiff h_adapt h_zero h_bdd,
    fun I ↦ ?_⟩
  let F_fl (n : ℕ) (ω : Ω) (t : I) : EuclideanSpace ℝ (Fin d) :=
    (√(n : ℝ))⁻¹ • ∑ j ∈ Finset.range ⌊(n : ℝ) * (t.1 : ℝ)⌋₊, Δ j ω
  let W_eval (n : ℕ) (ω : Ω) (t : I) : EuclideanSpace ℝ (Fin d) :=
    ContinuousMap.evalFinset I (donskerWalk n Δ ω) t
  let R (n : ℕ) (ω : Ω) (t : I) : EuclideanSpace ℝ (Fin d) := F_fl n ω t - W_eval n ω t
  have hF_meas (n : ℕ) (t : I) : AEMeasurable (fun ω ↦ F_fl n ω t) P :=
    (measurable_const_smul (√(n : ℝ))⁻¹).comp_aemeasurable
      (Finset.aemeasurable_fun_sum _ fun j _ ↦ hΔ_meas j)
  have hW_meas (n : ℕ) (t : I) : AEMeasurable (fun ω ↦ W_eval n ω t) P :=
    (continuous_apply t).measurable.comp_aemeasurable
      ((ContinuousMap.measurable_evalFinset I).comp_aemeasurable (aemeasurable_donskerWalk hΔ_meas))
  have hR_meas (n : ℕ) (t : I) : AEMeasurable (fun ω ↦ R n ω t) P := (hF_meas n t).sub (hW_meas n t)
  have hR_bdd : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ t : I, ∀ᵐ ω ∂P, ‖R n ω t‖ ≤ B / √(n : ℝ) := fun n _ t ↦ by
    filter_upwards [h_bdd ⌊(n : ℝ) * (t.1 : ℝ)⌋₊] with ω hω
    dsimp only [R, F_fl, W_eval]
    rw [ContinuousMap.evalFinset_apply, norm_sub_rev, donskerWalk_apply, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_brokenLine_sub_sum_range_le n (fun j ↦ Δ j ω) t.1).trans hω)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hlim := tendsto_evalFinset_floorSum_sub_multivariateWienerMeasure_of_martingaleDiff
    hS h_adapt h_zero h_bdd h_cov I hR_meas hR_bdd
  refine hlim.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  have hcomp : (fun ω (t : I) ↦ F_fl n ω t - R n ω t) =
      ContinuousMap.evalFinset I ∘ donskerWalk n Δ := by ext ω t a; simp [R, W_eval]
  change P.map (fun ω (t : I) ↦ F_fl n ω t - R n ω t) =
    (P.map (donskerWalk n Δ)).map (ContinuousMap.evalFinset I)
  rw [hcomp, AEMeasurable.map_map_of_aemeasurable
    (ContinuousMap.measurable_evalFinset I).aemeasurable (aemeasurable_donskerWalk hΔ_meas)]

/-- **Multivariate Bounded-Increment Martingale Functional Central Limit Theorem** (almost-sure
Cesàro covariance form). -/
theorem tendsto_donskerWalk_multivariateWienerMeasure_of_ae_cesaro_cov (hS : S.PosSemidef)
    (h_adapt : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Δ j))
    (h_zero : ∀ j, P[Δ j | ℱ j] =ᵐ[P] 0) (h_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Δ j ω‖ ≤ B)
    (h_cov : ∀ a b : Fin d, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω)
        atTop (𝓝 (S a b))) :
    Tendsto (β := ProbabilityMeasure C(unitInterval, EuclideanSpace ℝ (Fin d)))
      (fun n : ℕ ↦ ⟨P.map (donskerWalk n Δ), inferInstance⟩)
      atTop (𝓝 (multivariateWienerMeasure S hS)) :=
  tendsto_donskerWalk_multivariateWienerMeasure_of_martingaleDiff hS h_adapt h_zero h_bdd
    (tendstoInMeasure_cesaro_of_ae h_cov)

end MartingaleTheorems

/-! ### `[Nontrivial]` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Active `[Nontrivial]` non-vacuity witness on `ℕ → (Bool × Bool)`**: correlated Rademacher
jump martingale differences `Δ_j` with strictly positive-definite non-diagonal covariance
`S = A * Aᵀ` satisfy `tendsto_donskerWalk_multivariateWienerMeasure_of_ae_cesaro_cov` and
`posDef_smul_of_posDef`. -/
private theorem exists_correlated_rademacher_martingale_fclt_witness :
    Nontrivial (ℕ → Bool × Bool) ∧
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P : Measure (ℕ → Bool × Bool)) (_ : IsProbabilityMeasure P)
        (ℱ : Filtration ℕ inferInstance)
        (Δ : ℕ → (ℕ → Bool × Bool) → EuclideanSpace ℝ (Fin 2))
        (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef),
        S.PosDef ∧ S 0 1 ≠ 0 ∧ (∀ c > (0 : ℝ), (c • S).PosDef) ∧
        (∀ j, StronglyMeasurable[ℱ (j + 1)] (Δ j)) ∧
        (∀ j, P[Δ j | ℱ j] =ᵐ[P] 0) ∧
        (∀ j, ∀ᵐ ω ∂P, ‖Δ j ω‖ ≤ 3) ∧
        (∀ a b : Fin 2, ∀ᵐ ω ∂P,
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
            ∑ j ∈ Finset.range n, (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω)
            atTop (𝓝 (S a b))) ∧
        Tendsto (β := ProbabilityMeasure C(unitInterval, EuclideanSpace ℝ (Fin 2)))
          (fun n : ℕ ↦ ⟨P.map (donskerWalk n Δ), inferInstance⟩)
          atTop (𝓝 (multivariateWienerMeasure S hS)) := by
  let μ₀ : Measure (Bool × Bool) := (4⁻¹ : ℝ≥0∞) • Measure.count
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_prod, Fintype.card_bool, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let P : Measure (ℕ → Bool × Bool) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := A * Aᵀ
  have hS : S.PosSemidef := by
    have h1 := Matrix.PosSemidef.one.mul_mul_conjTranspose_same A
    simpa only [S, Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hS00 : S 0 0 = 1 := by
    have : S 0 0 = A 0 0 * A 0 0 + A 0 1 * A 0 1 := by
      simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    simp [this, A]
  have hS01 : S 0 1 = 1 := by
    have : S 0 1 = A 0 0 * A 1 0 + A 0 1 * A 1 1 := by
      simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    simp [this, A]
  have hS10 : S 1 0 = 1 := by
    have : S 1 0 = A 1 0 * A 0 0 + A 1 1 * A 0 1 := by
      simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    simp [this, A]
  have hS11 : S 1 1 = 2 := by
    have : S 1 1 = A 1 0 * A 1 0 + A 1 1 * A 1 1 := by
      simp [S, Matrix.mul_apply, Fin.sum_univ_two]
    simp [this, A]; norm_num
  have hS_pd : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hS.isHermitian fun x hx ↦ ?_
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h0.1; exact h0.2])
    have hq : star x ⬝ᵥ S.mulVec x = (x 0 + x 1) ^ 2 + x 1 ^ 2 := by
      simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hS00, hS01, hS10, hS11]
      ring
    rw [hq]
    rcases hx_ne with h0 | h1
    · by_cases h1' : x 1 = 0
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by simp [h0, h1'])) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1')
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  let rad (b : Bool) : ℝ := if b then 1 else -1
  let Φ (p : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
    toLp 2 fun a : Fin 2 ↦ if a = 0 then rad p.1 else rad p.1 + rad p.2
  have hΦ_cont : Continuous Φ := continuous_of_discreteTopology
  let Δ (j : ℕ) (ω : ℕ → Bool × Bool) : EuclideanSpace ℝ (Fin 2) := Φ (ω j)
  have hΔ_sm (j : ℕ) : StronglyMeasurable (Δ j) :=
    (hΦ_cont.measurable.comp (measurable_pi_apply j)).stronglyMeasurable
  have hΔ_indep : iIndepFun Δ P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₀) (X := fun _ p ↦ Φ p) fun _ ↦ hΦ_cont.measurable
  have hmp (j : ℕ) : MeasurePreserving (fun ω : ℕ → Bool × Bool ↦ ω j) P μ₀ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) j
  let ℱnat : Filtration ℕ inferInstance := Filtration.natural Δ hΔ_sm
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun j ↦ match j with | 0 => ⊥ | j + 1 => ℱnat j
      mono' := fun i j hij ↦ by
        cases i with
        | zero => exact bot_le
        | succ i => cases j with | zero => omega | succ j => exact ℱnat.mono (by omega)
      le' := fun j ↦ by cases j with | zero => exact bot_le | succ j => exact ℱnat.le j }
  have hΔ_bdd (j : ℕ) : ∀ᵐ ω ∂P, ‖Δ j ω‖ ≤ 3 := .of_forall fun ω ↦ by
    dsimp only [Δ]; obtain ⟨b₁, b₂⟩ := ω j
    have hle : (if b₁ = true then (1 : ℝ) else -1) ^ 2 +
        ((if b₁ = true then (1 : ℝ) else -1) + (if b₂ = true then 1 else -1)) ^ 2 ≤ 9 := by
      cases b₁ <;> cases b₂ <;> norm_num
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Φ, rad, Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
    exact (Real.sqrt_le_sqrt hle).trans (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq
      (by norm_num)])
  have hΔ_adapt (j : ℕ) : StronglyMeasurable[ℱ (j + 1)] (Δ j) :=
    ((comap_measurable (Δ j)).mono (le_iSup₂ (f := fun i (_ : i ≤ j) ↦
      MeasurableSpace.comap (Δ i) inferInstance) j le_rfl) le_rfl).stronglyMeasurable
  have hcond_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      (g : EuclideanSpace ℝ (Fin 2) → E) (hg : Continuous g)
      (j : ℕ) : P[fun ω ↦ g (Δ j ω) | ℱ j] =ᵐ[P] fun _ ↦ ∫ p, g (Φ p) ∂μ₀ := by
    have h_int_eq : ∫ ω, g (Δ j ω) ∂P = ∫ p, g (Φ p) ∂μ₀ := by
      have hm : ∫ p, g (Φ p) ∂P.map (fun ω ↦ ω j) = ∫ ω, g (Δ j ω) ∂P :=
        integral_map (measurable_pi_apply j).aemeasurable
          (hg.comp hΦ_cont).measurable.aestronglyMeasurable
      rw [(hmp j).map_eq] at hm; exact hm.symm
    cases j with
    | zero =>
      change P[fun ω ↦ g (Δ 0 ω) | ⊥] =ᵐ[P] _
      rw [condExp_bot, h_int_eq]
    | succ j =>
      change P[g ∘ Δ (j + 1) | ℱnat j] =ᵐ[P] _
      have hind_g : Indep (MeasurableSpace.comap (g ∘ Δ (j + 1)) inferInstance) (ℱnat j) P := by
        refine indep_of_indep_of_le_left
          (hΔ_indep.indep_comap_natural_of_lt hΔ_sm (Nat.lt_succ_self j)) ?_
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hg.measurable.comap_le
      refine (MeasureTheory.condExp_indep_eq
        (hg.measurable.comp (hΔ_sm (j + 1)).measurable).comap_le (ℱnat.le j)
        (comap_measurable (g ∘ Δ (j + 1))).stronglyMeasurable hind_g).trans ?_
      simp only [Function.comp_apply, h_int_eq]; rfl
  have hΦ_mean : ∫ p, Φ p ∂μ₀ = 0 := by
    apply PiLp.ext; intro a
    change (∫ p, Φ p ∂μ₀) a = 0
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm
      (μ := μ₀) (φ := Φ) (Integrable.of_finite)
    change ∫ p, Φ p a ∂μ₀ = (∫ p, Φ p ∂μ₀) a at hproj
    rw [← hproj, integral_smul_measure, integral_count]
    fin_cases a <;> simp [Φ, rad, Fintype.sum_prod_type]
  have hΔ_zero (j : ℕ) : P[Δ j | ℱ j] =ᵐ[P] 0 := by
    refine (hcond_eval id continuous_id j).trans ?_
    filter_upwards with _
    simp only [id_eq, hΦ_mean, Pi.zero_apply]
  have h_cov (a b : Fin 2) : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∑ j ∈ Finset.range n, (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω)
        atTop (𝓝 (S a b)) := by
    let g_ab (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x a * x b
    have hg_cont : Continuous g_ab :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) b).continuous
    have hg_mean : ∫ p, g_ab (Φ p) ∂μ₀ = S a b := by
      rw [integral_smul_measure, integral_count]
      fin_cases a <;> fin_cases b <;>
        simp [g_ab, Φ, rad, hS00, hS01, hS10, hS11, Fintype.sum_prod_type] <;> norm_num
    have hall : ∀ j : ℕ, ∀ᵐ ω ∂P,
        (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω = S a b := fun j ↦
      (hcond_eval g_ab hg_cont j).mono fun _ hω ↦ hω.trans hg_mean
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    have hev : ∀ᶠ n : ℕ in atTop,
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (P[fun ω' ↦ Δ j ω' a * Δ j ω' b | ℱ j]) ω = S a b := by
      filter_upwards [Filter.Ici_mem_atTop 1] with n hn
      rw [Finset.sum_congr rfl fun j _ ↦ hω j, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_pos.mpr hn).ne']
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact ⟨inferInstance, inferInstance, P, inferInstance, ℱ, Δ, S, hS, hS_pd, by simp [hS01],
    fun c hc ↦ posDef_smul_of_posDef hS_pd hc, hΔ_adapt, hΔ_zero, hΔ_bdd, h_cov,
    tendsto_donskerWalk_multivariateWienerMeasure_of_ae_cesaro_cov
      hS hΔ_adapt hΔ_zero hΔ_bdd h_cov⟩

/-- **Sharpness of `0 < c` and `P[Δ j | ℱ j] = 0` on `EuclideanSpace ℝ (Fin 2)`**:
`0 • S` fails `PosDef` even when `S` is `PosDef`, and omitting `P[Δ j | ℱ j] = 0` allows bounded
deterministic steps whose normalized Donsker walks fail to be tight. -/
theorem not_posDef_zero_smul_and_exists_not_tight_without_condExp_zero :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
        ¬ (((0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef)) ∧
      ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
        (ℱ : Filtration ℕ inferInstance)
        (Δ : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ j, StronglyMeasurable[ℱ (j + 1)] (Δ j)) ∧
        (∀ j, ∀ᵐ ω ∂P, ‖Δ j ω‖ ≤ 1) ∧
        ¬ IsTightMeasureSet (Set.range fun n : ℕ ↦ P.map (donskerWalk n Δ)) := by
  refine ⟨inferInstance, ⟨Matrix.PosDef.one, fun h0 ↦ ?_⟩, ?_⟩
  · have hpos := h0.dotProduct_mulVec_pos (x := fun _ : Fin 2 ↦ (1 : ℝ))
      (fun h ↦ one_ne_zero (congrFun h 0))
    simp at hpos
  · let P : Measure ℝ := Measure.dirac 0
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ) :=
      { seq := fun _ ↦ ⊥, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ bot_le }
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let Δ : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ e₀
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    refine ⟨P, inferInstance, ℱ, Δ, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ .of_forall fun _ ↦ he₀_norm.le, fun hTight ↦ ?_⟩
    obtain ⟨K, hK, hKS⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (hTight.map (continuous_eval_const (1 : unitInterval))) (1 / 2) (by norm_num)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (R ^ 2))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr
      (by exact_mod_cast ((le_max_left _ _).trans_lt hn).le : 1 ≤ n)
    have hmap_n : (P.map (donskerWalk n Δ)).map
        (fun γ : C(unitInterval, EuclideanSpace ℝ (Fin 2)) ↦ γ 1) =
        Measure.dirac (√(n : ℝ) • e₀) := by
      rw [Measure.map_map (ContinuousMap.measurable_eval 1)
        (measurable_donskerWalk fun _ ↦ measurable_const)]
      have hcomp : ((fun γ : C(unitInterval, EuclideanSpace ℝ (Fin 2)) ↦ γ 1) ∘
          donskerWalk n Δ) = fun _ : ℝ ↦ √(n : ℝ) • e₀ := by
        ext ω i
        simp only [Function.comp_apply, donskerWalk_apply_one, Δ, Finset.sum_const,
          Finset.card_range, PiLp.smul_apply, smul_eq_mul, nsmul_eq_mul]
        rw [← mul_assoc]
        calc (√(n : ℝ))⁻¹ * (n : ℝ) * e₀.ofLp i
            = ((√(n : ℝ))⁻¹ * (√(n : ℝ) * √(n : ℝ))) * e₀.ofLp i := by
              rw [Real.mul_self_sqrt hn_pos.le]
          _ = √(n : ℝ) * e₀.ofLp i := by
              rw [inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hn_pos).ne']
      rw [hcomp, Measure.map_const, measure_univ, one_smul]
    have hmemK : √(n : ℝ) • e₀ ∈ K := by
      by_contra hnotK
      have hle := hKS _ ⟨_, ⟨n, rfl⟩, rfl⟩; dsimp only at hle
      rw [hmap_n, Measure.dirac_apply_of_mem hnotK] at hle
      exact (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top).not_ge hle
    have hball := Metric.mem_closedBall.mp (hR hmemK)
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), he₀_norm, mul_one]
      at hball
    have hsq_lt : (max 0 R) ^ 2 < (n : ℝ) := by
      rcases le_total 0 R with h0R | hR0
      · rw [max_eq_right h0R]; exact (le_max_right _ _).trans_lt hn
      · rw [max_eq_left hR0]; simpa using hn_pos
    have hR_lt : max 0 R < √(n : ℝ) := by
      rw [← Real.sqrt_sq (le_max_left 0 R)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    linarith [le_max_right 0 R]

end Witnesses

end PaperLib.ProbabilityTheory
