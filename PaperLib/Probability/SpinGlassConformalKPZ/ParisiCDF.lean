module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiStrict

import Mathlib.MeasureTheory.Integral.Prod

/-!
# CDF Characterization of Parisi Measures and Dyadic Path Algebra

Proves moment uniqueness and right-continuity of `parisiCDF`, establishes strict monotonicity of
`pSpinCovDeriv` when `0 < pSpinCovSeries β 1`, and proves path-state algebraic decompositions
(`parisiOptState_eq_parisiCtrlPathState`, `parisiCtrlPathState_sub_eq_sum`, and
`parisiOptState_sub_sum_le`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section CDFCharacterization

private lemma integrable_continuous_Icc (ζ : ParisiMeasure)
    {f : Set.Icc (0 : ℝ) 1 → ℝ} (hf : Continuous f) :
    Integrable f (ζ : Measure (Set.Icc (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x ↦ hC x (Set.mem_univ x))

private lemma eq_of_forall_moment_eq_parisiMeasure {ζ₀ ζ₁ : ParisiMeasure}
    (hm : ∀ n : ℕ, (∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ζ₀ : Measure _)) =
      ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ n ∂(ζ₁ : Measure _)) : ζ₀ = ζ₁ := by
  let xMap : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let S : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
    Submodule.span ℝ (range fun n : ℕ ↦ xMap ^ n)
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := fun a ha b hb ↦ by
    refine Submodule.span_induction (fun f hf ↦ ?_) (by simp)
      (fun f₁ f₂ _ _ h₁ h₂ ↦ by rw [add_mul]; exact S.add_mem h₁ h₂)
      (fun r f _ hf ↦ by rw [smul_mul_assoc]; exact S.smul_mem r hf) ha
    obtain ⟨m, rfl⟩ := hf
    refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
      (fun g₁ g₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact S.add_mem h₁ h₂)
      (fun r g _ hg ↦ by rw [mul_smul_comm]; exact S.smul_mem r hg) hb
    obtain ⟨n, rfl⟩ := hg; exact Submodule.subset_span ⟨m + n, pow_add xMap m n⟩
  let A : Subalgebra ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
    { S with
      one_mem' := Submodule.subset_span ⟨0, pow_zero xMap⟩
      mul_mem' := fun {a b} ha hb ↦ hmul a ha b hb
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S.smul_mem r (Submodule.subset_span ⟨0, pow_zero xMap⟩) }
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A
    (fun x y hxy ↦ ⟨xMap, ⟨xMap, Submodule.subset_span ⟨1, pow_one xMap⟩, rfl⟩,
      fun h ↦ hxy (Subtype.ext h)⟩)
  have hcontInt (ζ : ParisiMeasure) :
      Continuous (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ ∫ x, g x ∂(ζ : Measure _)) := by
    refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε / 2, half_pos hε, fun {f'} hf' ↦ ?_⟩
    have i' := integrable_continuous_Icc ζ f'.continuous
    have i0 := integrable_continuous_Icc ζ f.continuous
    rw [Real.dist_eq, ← integral_sub i' i0]
    refine lt_of_le_of_lt (abs_integral_le_integral_abs.trans ?_) (half_lt_self hε)
    have hd : ‖f' - f‖ < ε / 2 := by rwa [dist_eq_norm] at hf'
    have hle : ∀ x, |f' x - f x| ≤ ε / 2 := fun x ↦
      (ContinuousMap.norm_coe_le_norm (f' - f) x).trans hd.le
    exact (integral_mono (i'.sub i0).abs (integrable_const _) hle).trans (by simp)
  have hsub : (A : Set C(Set.Icc (0 : ℝ) 1, ℝ)) ⊆
      {g | (∫ x, g x ∂(ζ₀ : Measure _)) = ∫ x, g x ∂(ζ₁ : Measure _)} := fun g hg ↦ by
    refine Submodule.span_induction (fun f ⟨n, hn⟩ ↦ hn ▸ hm n) (by simp)
      (fun f₁ f₂ _ _ h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply] at h₁ h₂ ⊢
        rw [integral_add (integrable_continuous_Icc ζ₀ f₁.continuous)
            (integrable_continuous_Icc ζ₀ f₂.continuous),
          integral_add (integrable_continuous_Icc ζ₁ f₁.continuous)
            (integrable_continuous_Icc ζ₁ f₂.continuous), h₁, h₂])
      (fun r f _ hf ↦ by
        simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul,
          integral_const_mul] at hf ⊢
        rw [hf]) hg
  have hall : ∀ f : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ,
      (∫ x, f x ∂(ζ₀ : Measure _)) = ∫ x, f x ∂(ζ₁ : Measure _) := fun f ↦
    closure_minimal hsub (isClosed_eq (hcontInt ζ₀) (hcontInt ζ₁))
      (by rw [← A.topologicalClosure_coe, htop]; trivial)
  exact tendsto_nhds_unique (f := fun _ : ℕ ↦ ζ₀) (l := atTop) tendsto_const_nhds
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ by
      simp only [hall f]; exact tendsto_const_nhds)

lemma eq_of_parisiCDF_eq_on_Ioo {ζ₀ ζ₁ : ParisiMeasure}
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, parisiCDF ζ₀ t = parisiCDF ζ₁ t) :
    ζ₀ = ζ₁ := by
  refine eq_of_forall_moment_eq_parisiMeasure fun n ↦ ?_
  rcases n with _ | k
  · simp [probReal_univ]
  · have hmom (ζ : ParisiMeasure) :
        (∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 1) ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))) =
          1 - ∫ t in Set.Ioo (0 : ℝ) 1,
            ((k + 1 : ℕ) : ℝ) * t ^ k * parisiCDF ζ t ∂volume := by
      let μ : Measure (Set.Icc (0 : ℝ) 1) := (ζ : Measure (Set.Icc (0 : ℝ) 1))
      let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
      let F : ℝ → Set.Icc (0 : ℝ) 1 → ℝ := fun t q ↦
        if t < (q : ℝ) then ((k + 1 : ℕ) : ℝ) * t ^ k else 0
      have hF_meas : Measurable (Function.uncurry F) := by
        refine Measurable.ite (measurableSet_lt measurable_fst
          (continuous_subtype_val.measurable.comp measurable_snd)) ?_ measurable_const
        exact measurable_const.mul (measurable_fst.pow_const k)
      have hν_fin : IsFiniteMeasure ν := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top
      have hfst_ae : ∀ᵐ p : ℝ × Set.Icc (0 : ℝ) 1 ∂(ν.prod μ), p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      have hF_int : Integrable (Function.uncurry F) (ν.prod μ) := by
        refine (integrable_const ((k + 1 : ℕ) : ℝ)).mono' hF_meas.aestronglyMeasurable ?_
        filter_upwards [hfst_ae] with p hp
        rw [Real.norm_eq_abs]
        dsimp only [Function.uncurry, F]
        split_ifs
        · rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (pow_nonneg hp.1.le k)]
          have hpow : p.1 ^ k ≤ 1 := pow_le_one₀ hp.1.le hp.2.le
          have hk0 : (0 : ℝ) ≤ (k + 1 : ℕ) := by positivity
          calc ((k + 1 : ℕ) : ℝ) * p.1 ^ k ≤ ((k + 1 : ℕ) : ℝ) * 1 := by gcongr
            _ = _ := mul_one _
        · rw [abs_zero]; positivity
      have hswap := integral_integral_swap hF_int
      have hlhs : (∫ q : Set.Icc (0 : ℝ) 1, (∫ t : ℝ, F t q ∂ν) ∂μ) =
          ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ (k + 1) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        have hq0 : (0 : ℝ) ≤ q := q.2.1
        have hq1 : (q : ℝ) ≤ 1 := q.2.2
        have hsub : Set.Ioo (0 : ℝ) (q : ℝ) ⊆ Set.Ioo (0 : ℝ) 1 :=
          Set.Ioo_subset_Ioo_right hq1
        have hind : (fun t : ℝ ↦ F t q) =ᵐ[ν]
            Set.indicator (Set.Ioo (0 : ℝ) (q : ℝ)) (fun t ↦ ((k + 1 : ℕ) : ℝ) * t ^ k) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          dsimp only [F, Set.indicator]
          by_cases hlt : t < (q : ℝ)
          · have htq : t ∈ Set.Ioo (0 : ℝ) (q : ℝ) := ⟨ht.1, hlt⟩
            simp only [hlt, htq, ite_true]
          · have htq : t ∉ Set.Ioo (0 : ℝ) (q : ℝ) := fun h ↦ hlt h.2
            simp only [hlt, htq, ite_false]
        dsimp only
        rw [integral_congr_ae hind]
        dsimp only [ν]
        rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr hsub, setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le hq0]
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (q : ℝ),
            HasDerivAt (fun s : ℝ ↦ s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := fun t _ ↦ by
          convert hasDerivAt_pow (k + 1) t using 1; push_cast; ring
        have hc : Continuous (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ k) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 q),
          zero_pow (Nat.succ_ne_zero k), sub_zero]
      have hrhs : (∫ t : ℝ, (∫ q : Set.Icc (0 : ℝ) 1, F t q ∂μ) ∂ν) =
          ∫ t in Set.Ioo (0 : ℝ) 1, ((k + 1 : ℕ) : ℝ) * t ^ k * (1 - parisiCDF ζ t) ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        have hconst : (fun q : Set.Icc (0 : ℝ) 1 ↦ F t q) = fun q ↦
            (((k + 1 : ℕ) : ℝ) * t ^ k) * Set.indicator {q : Set.Icc (0 : ℝ) 1 | t < (q : ℝ)}
              (fun _ ↦ (1 : ℝ)) q := by
          ext q; simp only [F, Set.indicator, Set.mem_ofPred_eq]; split_ifs <;> ring
        have hmset : MeasurableSet {q : Set.Icc (0 : ℝ) 1 | t < (q : ℝ)} :=
          measurableSet_lt measurable_const continuous_subtype_val.measurable
        rw [hconst, integral_const_mul, integral_indicator hmset, setIntegral_const, smul_eq_mul,
          mul_one]
        have hcompl : {q : Set.Icc (0 : ℝ) 1 | t < (q : ℝ)} =
            ({q : Set.Icc (0 : ℝ) 1 | (q : ℝ) ≤ t})ᶜ := by
          ext q; simp [not_le]
        have hmle : MeasurableSet {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) ≤ t} :=
          measurableSet_le continuous_subtype_val.measurable measurable_const
        rw [hcompl, measureReal_compl hmle]
        simp only [parisiCDF_def, μ, probReal_univ]
      have hint1 : Integrable (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ k) ν :=
        (by fun_prop : Continuous (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ k)).continuousOn
          |>.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hint2 : Integrable (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ k * parisiCDF ζ t) ν := by
        refine hint1.mono' (Measurable.aestronglyMeasurable ?_) ?_
        · exact (measurable_const.mul (measurable_id.pow_const k)).mul
            (parisiCDF_monoGen ζ).measurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hkt : 0 ≤ ((k + 1 : ℕ) : ℝ) * t ^ k := by
            have := ht.1.le; positivity
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkt,
            abs_of_nonneg (parisiCDF_nonnegGen ζ t)]
          exact mul_le_of_le_one_right hkt (parisiCDF_le_oneGen ζ t)
      have heval : ∫ t in Set.Ioo (0 : ℝ) 1, ((k + 1 : ℕ) : ℝ) * t ^ k ∂volume = 1 := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := fun t _ ↦ by
          convert hasDerivAt_pow (k + 1) t using 1; push_cast; ring
        have hc : Continuous (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ k) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1),
          one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
      have hsplit : (∫ t in Set.Ioo (0 : ℝ) 1,
            ((k + 1 : ℕ) : ℝ) * t ^ k * (1 - parisiCDF ζ t) ∂volume) =
          (∫ t in Set.Ioo (0 : ℝ) 1, ((k + 1 : ℕ) : ℝ) * t ^ k ∂volume) -
            (∫ t in Set.Ioo (0 : ℝ) 1, ((k + 1 : ℕ) : ℝ) * t ^ k * parisiCDF ζ t ∂volume) := by
        have hfn : (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ k * (1 - parisiCDF ζ t)) =
            fun t ↦ ((k + 1 : ℕ) : ℝ) * t ^ k - ((k + 1 : ℕ) : ℝ) * t ^ k * parisiCDF ζ t := by
          ext t; ring
        rw [hfn, integral_sub hint1 hint2]
      rw [← hlhs, ← hswap, hrhs, hsplit, heval]
    rw [hmom ζ₀, hmom ζ₁]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [h t ht]

lemma parisiCDF_rightContinuous (ζ : ParisiMeasure) (a : ℝ) :
    Tendsto (parisiCDF ζ) (𝓝[Set.Ici a] a) (𝓝 (parisiCDF ζ a)) := by
  let S : ℕ → Set (Set.Icc (0 : ℝ) 1) := fun n ↦ {q | (q : ℝ) ≤ a + 1 / ((n : ℝ) + 1)}
  have hS_meas : ∀ n, NullMeasurableSet (S n) (ζ : Measure (Set.Icc (0 : ℝ) 1)) := fun n ↦
    (measurableSet_le continuous_subtype_val.measurable measurable_const).nullMeasurableSet
  have hS_anti : Antitone S := fun m n hmn q hq ↦ by
    change (q : ℝ) ≤ a + 1 / ((n : ℝ) + 1) at hq
    change (q : ℝ) ≤ a + 1 / ((m : ℝ) + 1)
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
    linarith
  have hS_inter : (⋂ n : ℕ, S n) = {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) ≤ a} := by
    ext q
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, S]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hqn := h n
      linarith
    · intro h n
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hlim_meas : Tendsto (fun n : ℕ ↦ (ζ : Measure (Set.Icc (0 : ℝ) 1)) (S n))
      atTop (𝓝 ((ζ : Measure (Set.Icc (0 : ℝ) 1)) {q | (q : ℝ) ≤ a})) := by
    rw [← hS_inter]
    exact MeasureTheory.tendsto_measure_iInter_atTop hS_meas hS_anti
      ⟨0, measure_ne_top (ζ : Measure (Set.Icc (0 : ℝ) 1)) (S 0)⟩
  have hlim_real : Tendsto (fun n : ℕ ↦ parisiCDF ζ (a + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (parisiCDF ζ a)) := by
    simp only [parisiCDF_def, Measure.real_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim_meas
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_order.1 hlim_real).2 (parisiCDF ζ a + ε) (by linarith))
  have hn := hN₀ N₀ le_rfl
  refine ⟨1 / ((N₀ : ℝ) + 1), by positivity, fun t ht hdist ↦ ?_⟩
  have hta : a ≤ t := ht
  have htu : t ≤ a + 1 / ((N₀ : ℝ) + 1) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hta)] at hdist
    linarith
  have hm1 : parisiCDF ζ a ≤ parisiCDF ζ t := parisiCDF_monoGen ζ hta
  have hm2 : parisiCDF ζ t ≤ parisiCDF ζ (a + 1 / ((N₀ : ℝ) + 1)) := parisiCDF_monoGen ζ htu
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hm1)]
  linarith

private lemma exists_Icc_diff_ge_of_lt {ζ₀ ζ₁ : ParisiMeasure} {t₀ : ℝ}
    (ht₀0 : 0 < t₀) (ht₀1 : t₀ < 1) (hlt : parisiCDF ζ₁ t₀ < parisiCDF ζ₀ t₀) :
    ∃ qₐ q_b δ : ℝ, 0 < qₐ ∧ qₐ < q_b ∧ q_b < 1 ∧ 0 < δ ∧
      ∀ t ∈ Set.Icc qₐ q_b, δ ≤ parisiCDF ζ₀ t - parisiCDF ζ₁ t := by
  let d : ℝ := parisiCDF ζ₀ t₀ - parisiCDF ζ₁ t₀
  have hd : 0 < d := sub_pos.mpr hlt
  have hrc := Metric.tendsto_nhdsWithin_nhds.mp (parisiCDF_rightContinuous ζ₁ t₀)
    (d / 2) (by positivity)
  obtain ⟨r, hr, hrb⟩ := hrc
  let δ₁ : ℝ := min (r / 2) ((1 - t₀) / 2)
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (by linarith)
  refine ⟨t₀, t₀ + δ₁, d / 2, ht₀0, by linarith,
    by linarith [min_le_right (r / 2) ((1 - t₀) / 2)], by positivity, fun t ht ↦ ?_⟩
  have hdist : dist t t₀ < r := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2, min_le_left (r / 2) ((1 - t₀) / 2)]
  have hclose := hrb ht.1 hdist
  rw [Real.dist_eq] at hclose
  have h1le : parisiCDF ζ₁ t ≤ parisiCDF ζ₁ t₀ + d / 2 := by
    linarith [(abs_lt.mp hclose).2]
  have h0ge : parisiCDF ζ₀ t₀ ≤ parisiCDF ζ₀ t := parisiCDF_monoGen ζ₀ ht.1
  dsimp only [d] at h1le ⊢
  linarith

lemma exists_Icc_diff_ge_of_ne {ζ₀ ζ₁ : ParisiMeasure} (hne : ζ₀ ≠ ζ₁) :
    ∃ qₐ q_b δ : ℝ, 0 < qₐ ∧ qₐ < q_b ∧ q_b < 1 ∧ 0 < δ ∧
      ((∀ t ∈ Set.Icc qₐ q_b, δ ≤ parisiCDF ζ₀ t - parisiCDF ζ₁ t) ∨
        (∀ t ∈ Set.Icc qₐ q_b, δ ≤ parisiCDF ζ₁ t - parisiCDF ζ₀ t)) := by
  have hex : ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, parisiCDF ζ₀ t₀ ≠ parisiCDF ζ₁ t₀ := by
    by_contra h
    push Not at h
    exact hne (eq_of_parisiCDF_eq_on_Ioo h)
  obtain ⟨t₀, ht₀, hne_t⟩ := hex
  rcases lt_or_gt_of_ne hne_t with hlt | hgt
  · obtain ⟨qₐ, q_b, δ, h1, h2, h3, h4, h5⟩ := exists_Icc_diff_ge_of_lt ht₀.1 ht₀.2 hlt
    exact ⟨qₐ, q_b, δ, h1, h2, h3, h4, Or.inr h5⟩
  · obtain ⟨qₐ, q_b, δ, h1, h2, h3, h4, h5⟩ := exists_Icc_diff_ge_of_lt ht₀.1 ht₀.2 hgt
    exact ⟨qₐ, q_b, δ, h1, h2, h3, h4, Or.inl h5⟩

end CDFCharacterization

section PathAlgebra

lemma strictMonoOn_pSpinCovDeriv_of_pos {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hpos : 0 < pSpinCovSeries β 1) :
    StrictMonoOn (pSpinCovDeriv β) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_pSpinCovDeriv hβ |>.mono
    (Set.Icc_subset_Icc (by norm_num) le_rfl)) fun q hq ↦ ?_
  rw [interior_Icc] at hq
  have hd := hasDerivAt_pSpinCovDeriv hβ (abs_le.mpr ⟨by linarith [hq.1], hq.2.le⟩)
  rw [hd.deriv]
  exact pSpinCovSecondDeriv_pos_of_covSeries_pos hβ hpos hq.1 hq.2.le

/-- First `k` coordinates of `w : Fin m → ℝ`. -/
def finPrefix {m : ℕ} (k : ℕ) (hk : k ≤ m) (w : Fin m → ℝ) : Fin k → ℝ :=
  fun i ↦ w ⟨i, lt_of_lt_of_le i.isLt hk⟩

lemma finPrefix_def {m : ℕ} (k : ℕ) (hk : k ≤ m) (w : Fin m → ℝ) :
    finPrefix k hk w = fun (i : Fin k) ↦ w ⟨i.1, lt_of_lt_of_le i.isLt hk⟩ := rfl

lemma fin_append_apply {r k : ℕ} (z : Fin r → ℝ) (w : Fin k → ℝ) (i : Fin (r + k)) :
    Fin.append z w i =
      if h : (i : ℕ) < r then z ⟨i, h⟩ else w ⟨(i : ℕ) - r, by omega⟩ := by
  rcases lt_or_ge (i : ℕ) r with h | h
  · conv_lhs => rw [show i = Fin.castAdd k ⟨(i : ℕ), h⟩ from Fin.ext rfl]
    rw [Fin.append_left]; simp [h]
  · have hsub : (i : ℕ) - r < k := by omega
    conv_lhs => rw [show i = Fin.natAdd r ⟨(i : ℕ) - r, hsub⟩ from
      Fin.ext (by simp [Fin.natAdd]; omega)]
    rw [Fin.append_right]; simp [show ¬ (i : ℕ) < r by omega]

private lemma parisiCtrlPathState_snoc (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ)
    (U : (k : ℕ) → (Fin k → ℝ) → ℝ) :
    ∀ (m r : ℕ) (z : Fin r → ℝ) (x : ℝ) (w : Fin m → ℝ) (a : ℝ),
      parisiCtrlPathState β ζ n U (m + 1) r z x (Fin.snoc w a) =
        let prev := parisiCtrlPathState β ζ n U m r z x w
        let qR : ℝ := ((r + m : ℕ) : ℝ) / (2 : ℝ) ^ n
        let qNext : ℝ := ((r + m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
        prev + a * Real.sqrt v + parisiCDF ζ qR * v * U (r + m) (Fin.append z w) := by
  intro m
  induction m with
  | zero =>
    intro r z x w a
    have h0 : (Fin.snoc w a : Fin 1 → ℝ) 0 = a := by
      have heq : (0 : Fin 1) = Fin.last 0 := rfl
      rw [heq, Fin.snoc_last]
    have happ : U r (Fin.append z w) = U r z := by
      congr 1; ext i; simp [fin_append_apply]
    rw [parisiCtrlPathState_succ]
    simp only [Nat.add_zero, parisiCtrlPathState_zero, h0, happ]
  | succ m ih =>
    intro r z x w a
    have h0 : (Fin.snoc w a : Fin (m + 2) → ℝ) 0 = w (0 : Fin (m + 1)) := by
      have heq : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [heq, Fin.snoc_castSucc]
    have htail : Fin.tail (α := fun _ ↦ ℝ) (Fin.snoc (α := fun _ ↦ ℝ) w a) =
        Fin.snoc (Fin.tail w) a := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [Fin.tail, Fin.snoc_last]
      · simp [Fin.tail, ← Fin.castSucc_succ, Fin.snoc_castSucc]
    let x' := x + w 0 * Real.sqrt (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) +
      parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n) *
        (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) * U r z
    have hrec := ih (r + 1) (Fin.snoc z (w 0)) x' (Fin.tail w) a
    rw [parisiCtrlPathState_succ, h0, htail]
    change parisiCtrlPathState β ζ n U (m + 1) (r + 1) (Fin.snoc z (w 0)) x'
      (Fin.snoc (Fin.tail w) a) = _
    rw [hrec]
    have hidx1 : r + 1 + m = r + (m + 1) := by omega
    have hU : U (r + 1 + m) (Fin.append (Fin.snoc z (w 0)) (Fin.tail w)) =
        U (r + (m + 1)) (Fin.append z w) := by
      have hcast : ∀ {a b : ℕ} (hab : a = b) (f : Fin a → ℝ) (g : Fin b → ℝ),
          (∀ k : Fin b, f (Fin.cast hab.symm k) = g k) → U a f = U b g := by
        intro a b hab f g hfg
        subst hab
        congr 1; exact funext hfg
      refine hcast hidx1 _ _ fun k ↦ ?_
      simp only [fin_append_apply, Fin.val_cast]
      split_ifs with h1 h2
      · rw [show (⟨(k : ℕ), h1⟩ : Fin (r + 1)) = (⟨(k : ℕ), h2⟩ : Fin r).castSucc from rfl,
          Fin.snoc_castSucc]
      · have hk_eq : (k : ℕ) = r := by omega
        rw [show (⟨(k : ℕ), h1⟩ : Fin (r + 1)) = Fin.last r from Fin.ext (by simp [hk_eq]),
          Fin.snoc_last]
        congr 1; apply Fin.ext; simp only [Fin.val_zero]; omega
      · exfalso; omega
      · dsimp only [Fin.tail]; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
    have h1 : parisiCDF ζ (((r + 1 + m : ℕ) : ℝ) / (2 : ℝ) ^ n) =
        parisiCDF ζ (((r + (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by rw [hidx1]
    have h2 : pSpinCovDeriv β (((r + 1 + m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β (((r + 1 + m : ℕ) : ℝ) / (2 : ℝ) ^ n) =
        pSpinCovDeriv β (((r + (m + 1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β (((r + (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by rw [hidx1]
    dsimp only
    rw [h1, h2, hU, parisiCtrlPathState_succ]

lemma apply_zero_add_append (U : (k : ℕ) → (Fin k → ℝ) → ℝ) (r : ℕ) (z : Fin r → ℝ) :
    U (0 + r) (Fin.append (Fin.elim0 : Fin 0 → ℝ) z) = U r z := by
  have hcast : ∀ {a b : ℕ} (hab : a = b) (f : Fin a → ℝ) (g : Fin b → ℝ),
      (∀ k : Fin b, f (Fin.cast hab.symm k) = g k) → U a f = U b g := by
    intro a b hab f g hfg
    subst hab
    congr 1; exact funext hfg
  refine hcast (Nat.zero_add r) _ _ fun k ↦ ?_
  simp [fin_append_apply]

lemma parisiOptState_eq_parisiCtrlPathState (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) :
    ∀ (r : ℕ), r ≤ 2 ^ n → ∀ (z : Fin r → ℝ) (x : ℝ),
      parisiOptState β ζ n r z x =
        parisiCtrlPathState β ζ n (parisiOptCtrl β ζ n x) r 0 Fin.elim0 x z := by
  intro r
  induction r with
  | zero =>
    intro _ z x
    simp [parisiOptState_zero, parisiCtrlPathState_zero]
  | succ r ih =>
    intro hr z x
    have hr_lt : r < 2 ^ n := Nat.lt_of_succ_le hr
    have hinit : Fin.snoc (Fin.init z) (z (Fin.last r)) = z := Fin.snoc_init_self z
    conv_rhs => rw [← hinit, parisiCtrlPathState_snoc]
    conv_lhs => rw [← hinit, parisiOptState_snoc ζ n hr_lt (Fin.init z) (z (Fin.last r)) x]
    dsimp only
    rw [← ih hr_lt.le (Fin.init z) x,
      apply_zero_add_append (parisiOptCtrl β ζ n x) r (Fin.init z), Nat.zero_add]
    have hU' : parisiOptCtrl β ζ n x r (Fin.init z) =
        deriv (parisiDyadicBackward β ζ n (2 ^ n - (r + 1)))
          (parisiOptState β ζ n r (Fin.init z) x) := by
      simp only [parisiOptCtrl_def, hr_lt, ↓reduceIte]
    rw [hU']

lemma parisiCtrlPathState_sub_eq_sum (β : ℕ → ℝ) (ζ₀ ζ₁ : ParisiMeasure) (n : ℕ)
    (U : (k : ℕ) → (Fin k → ℝ) → ℝ) :
    ∀ (m r : ℕ) (_hrm : r + m ≤ 2 ^ n) (z : Fin r → ℝ) (x₀ x₁ : ℝ) (w : Fin m → ℝ),
      parisiCtrlPathState β ζ₀ n U m r z x₀ w - parisiCtrlPathState β ζ₁ n U m r z x₁ w =
        (x₀ - x₁) + ∑ i : Fin m,
          (parisiCDF ζ₀ (((r + i : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            parisiCDF ζ₁ (((r + i : ℕ) : ℝ) / (2 : ℝ) ^ n)) *
          (pSpinCovDeriv β (((r + i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β (((r + i : ℕ) : ℝ) / (2 : ℝ) ^ n)) *
          U (r + i) (Fin.append z (finPrefix i i.isLt.le w)) := by
  intro m
  induction m with
  | zero =>
    intro r _ z x₀ x₁ w
    simp [parisiCtrlPathState_zero]
  | succ m ih =>
    intro r hrm z x₀ x₁ w
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    let x₀' := x₀ + w 0 * Real.sqrt v + parisiCDF ζ₀ qR * v * U r z
    let x₁' := x₁ + w 0 * Real.sqrt v + parisiCDF ζ₁ qR * v * U r z
    have hrec := ih (r + 1) (by omega) (Fin.snoc z (w 0)) x₀' x₁' (Fin.tail w)
    change parisiCtrlPathState β ζ₀ n U m (r + 1) (Fin.snoc z (w 0)) x₀' (Fin.tail w) -
      parisiCtrlPathState β ζ₁ n U m (r + 1) (Fin.snoc z (w 0)) x₁' (Fin.tail w) = _
    rw [hrec, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero]
    have hU0 : U r (Fin.append z (finPrefix 0 (Nat.zero_le (m + 1)) w)) = U r z := by
      congr 1; ext i; simp [fin_append_apply]
    rw [hU0]
    have hsum : (∑ i : Fin m,
        (parisiCDF ζ₀ (((r + 1 + i : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ₁ (((r + 1 + i : ℕ) : ℝ) / (2 : ℝ) ^ n)) *
        (pSpinCovDeriv β (((r + 1 + i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β (((r + 1 + i : ℕ) : ℝ) / (2 : ℝ) ^ n)) *
        U (r + 1 + i) (Fin.append (Fin.snoc z (w 0)) (finPrefix i i.isLt.le (Fin.tail w)))) =
        ∑ i : Fin m,
        (parisiCDF ζ₀ (((r + (i.succ : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ₁ (((r + (i.succ : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ n)) *
        (pSpinCovDeriv β (((r + (i.succ : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β (((r + (i.succ : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ n)) *
        U (r + (i.succ : ℕ)) (Fin.append z (finPrefix i.succ i.succ.isLt.le w)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hidx1 : r + 1 + (i : ℕ) = r + (i.succ : ℕ) := by rw [Fin.val_succ]; omega
      have hU : U (r + 1 + i) (Fin.append (Fin.snoc z (w 0))
            (finPrefix i i.isLt.le (Fin.tail w))) =
          U (r + (i.succ : ℕ)) (Fin.append z (finPrefix i.succ i.succ.isLt.le w)) := by
        have hcast : ∀ {a b : ℕ} (hab : a = b) (f : Fin a → ℝ) (g : Fin b → ℝ),
            (∀ k : Fin b, f (Fin.cast hab.symm k) = g k) → U a f = U b g := by
          intro a b hab f g hfg
          subst hab
          congr 1; exact funext hfg
        refine hcast hidx1 _ _ fun k ↦ ?_
        simp only [fin_append_apply, Fin.val_cast]
        split_ifs with h1 h2
        · rw [show (⟨(k : ℕ), h1⟩ : Fin (r + 1)) = (⟨(k : ℕ), h2⟩ : Fin r).castSucc from rfl,
            Fin.snoc_castSucc]
        · have hk_eq : (k : ℕ) = r := by omega
          rw [show (⟨(k : ℕ), h1⟩ : Fin (r + 1)) = Fin.last r from Fin.ext (by simp [hk_eq]),
            Fin.snoc_last]
          simp [finPrefix, show (k : ℕ) - r = 0 by omega]
        · exfalso; omega
        · dsimp only [finPrefix, Fin.tail]
          congr 1; apply Fin.ext
          simp only [Fin.val_succ]
          omega
      have h1 : parisiCDF ζ₀ (((r + 1 + i : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            parisiCDF ζ₁ (((r + 1 + i : ℕ) : ℝ) / (2 : ℝ) ^ n) =
          parisiCDF ζ₀ (((r + (i.succ : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            parisiCDF ζ₁ (((r + (i.succ : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by rw [hidx1]
      have h2 : pSpinCovDeriv β (((r + 1 + i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β (((r + 1 + i : ℕ) : ℝ) / (2 : ℝ) ^ n) =
          pSpinCovDeriv β (((r + (i.succ : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β (((r + (i.succ : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by rw [hidx1]
      rw [h1, h2, hU]
    rw [hsum]
    dsimp only [x₀', x₁']
    ring

lemma parisiOptState_sub_sum_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) (x : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ n) (w : Fin (2 ^ n) → ℝ),
      |parisiOptState β ζ n k (finPrefix k hk w) x -
          (x + ∑ i : Fin (2 ^ n), if (i : ℕ) < k then
            w i * Real.sqrt (pSpinCovDeriv β (((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((i : ℝ) / (2 : ℝ) ^ n)) else 0)| ≤
        pSpinCovDeriv β ((k : ℝ) / (2 : ℝ) ^ n) := by
  intro k
  induction k with
  | zero =>
    intro _ w
    simp [parisiOptState_zero, pSpinCovDeriv_zero_right]
  | succ k ih =>
    intro hk w
    have hk_le : k ≤ 2 ^ n := Nat.le_of_lt hk
    have hk_lt : k < 2 ^ n := hk
    let qR : ℝ := (k : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    have hq0 : 0 ≤ qR := by positivity
    have hqle : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ k
    have hq1 : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]; exact_mod_cast hk
    have hv0 : 0 ≤ v := sub_nonneg.mpr
      (monotoneOn_pSpinCovDeriv hβ ⟨hq0, hqle.trans hq1⟩ ⟨hq0.trans hqle, hq1⟩ hqle)
    have hpref : finPrefix (k + 1) hk w = Fin.snoc (finPrefix k hk_le w) (w ⟨k, hk_lt⟩) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [finPrefix, Fin.snoc_last]
      · simp [finPrefix, Fin.snoc_castSucc]
    rw [hpref, parisiOptState_snoc ζ n hk_lt (finPrefix k hk_le w) (w ⟨k, hk_lt⟩) x]
    have hsum : (∑ i : Fin (2 ^ n), if (i : ℕ) < k + 1 then
          w i * Real.sqrt (pSpinCovDeriv β (((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((i : ℝ) / (2 : ℝ) ^ n)) else 0) =
        (∑ i : Fin (2 ^ n), if (i : ℕ) < k then
          w i * Real.sqrt (pSpinCovDeriv β (((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((i : ℝ) / (2 : ℝ) ^ n)) else 0) +
          w ⟨k, hk_lt⟩ * Real.sqrt v := by
      have hterm : ∀ i : Fin (2 ^ n),
          (if (i : ℕ) < k + 1 then
            w i * Real.sqrt (pSpinCovDeriv β (((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((i : ℝ) / (2 : ℝ) ^ n)) else 0) =
          (if (i : ℕ) < k then
            w i * Real.sqrt (pSpinCovDeriv β (((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((i : ℝ) / (2 : ℝ) ^ n)) else 0) +
          (if i = ⟨k, hk_lt⟩ then w ⟨k, hk_lt⟩ * Real.sqrt v else 0) := fun i ↦ by
        by_cases h1 : (i : ℕ) < k
        · have h2 : (i : ℕ) < k + 1 := Nat.lt_succ_of_lt h1
          have hne : i ≠ ⟨k, hk_lt⟩ := fun h ↦ by cases h; exact Nat.lt_irrefl k h1
          simp [h1, h2, hne]
        · by_cases heq : i = ⟨k, hk_lt⟩
          · subst heq; simp [qNext, qR, v]
          · have hne_val : (i : ℕ) ≠ k := fun h ↦ heq (Fin.ext h)
            have h2 : ¬ (i : ℕ) < k + 1 := fun hlt ↦ hne_val (by omega)
            simp [h1, h2, heq]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum]
    have hderiv_le : |deriv (parisiDyadicBackward β ζ n (2 ^ n - (k + 1)))
        (parisiOptState β ζ n k (finPrefix k hk_le w) x)| ≤ 1 :=
      (hasParisiBounds_parisiDyadicBackward hβ ζ n (2 ^ n - (k + 1)) (by omega)).abs_deriv_le_one _
    have hdrift : |parisiCDF ζ qR * v *
        deriv (parisiDyadicBackward β ζ n (2 ^ n - (k + 1)))
          (parisiOptState β ζ n k (finPrefix k hk_le w) x)| ≤ v := by
      rw [abs_mul, abs_mul, abs_of_nonneg (parisiCDF_nonnegGen ζ qR), abs_of_nonneg hv0]
      calc parisiCDF ζ qR * v * |deriv _ _| ≤ 1 * v * 1 := by
            gcongr; exact parisiCDF_le_oneGen ζ qR
        _ = v := by ring
    have hrec := ih hk_le w
    have htri := abs_add_le
      (parisiOptState β ζ n k (finPrefix k hk_le w) x -
        (x + ∑ i : Fin (2 ^ n), if (i : ℕ) < k then
          w i * Real.sqrt (pSpinCovDeriv β (((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((i : ℝ) / (2 : ℝ) ^ n)) else 0))
      (parisiCDF ζ qR * v * deriv (parisiDyadicBackward β ζ n (2 ^ n - (k + 1)))
        (parisiOptState β ζ n k (finPrefix k hk_le w) x))
    have hid :
        parisiOptState β ζ n k (finPrefix k hk_le w) x + w ⟨k, hk_lt⟩ * Real.sqrt v +
            parisiCDF ζ qR * v * deriv (parisiDyadicBackward β ζ n (2 ^ n - (k + 1)))
              (parisiOptState β ζ n k (finPrefix k hk_le w) x) -
          (x + ((∑ i : Fin (2 ^ n), if (i : ℕ) < k then
            w i * Real.sqrt (pSpinCovDeriv β (((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((i : ℝ) / (2 : ℝ) ^ n)) else 0) +
            w ⟨k, hk_lt⟩ * Real.sqrt v)) =
        (parisiOptState β ζ n k (finPrefix k hk_le w) x -
          (x + ∑ i : Fin (2 ^ n), if (i : ℕ) < k then
            w i * Real.sqrt (pSpinCovDeriv β (((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((i : ℝ) / (2 : ℝ) ^ n)) else 0)) +
          parisiCDF ζ qR * v * deriv (parisiDyadicBackward β ζ n (2 ^ n - (k + 1)))
            (parisiOptState β ζ n k (finPrefix k hk_le w) x) := by
      ring
    rw [hid]
    dsimp only [v, qNext, qR] at hdrift
    linarith

end PathAlgebra

end ProbabilityTheory
