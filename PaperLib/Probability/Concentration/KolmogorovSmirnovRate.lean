module

public import PaperLib.Probability.Concentration.KmtEmpiricalBridge
public import PaperLib.Probability.Concentration.StochasticLittleO
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import PaperLib.Probability.BrownianMotion.BridgeSupremum

/-!
# Universal 1D Kolmogorov–Smirnov `O_P(n^{-1/2})` Rate and Exactness

Establishes the universal distribution-free finite-sample Kolmogorov–Smirnov `1 / √m` tail bound,
the `O_P(n_k^{-1/2})` convergence rate for arbitrary Borel probability measures on `ℝ` via KMT
strong coupling and inverse transform sampling, and the exact `n^{-1/2}` sharpness lower bound
showing that `D_KS(P̂_n, uniformUnitMeasure)` is not `o_P(n^{-1/2})`.

## Main declarations

- `ProbabilityTheory.exists_kolmogorovSmirnovDist_tail_le`: distribution-free finite-sample
  Kolmogorov–Smirnov tail bound `P(D_KS(P̂_X, ν) > M / √m) ≤ ε`.
- `ProbabilityTheory.isBigOInProbability_kolmogorovSmirnovDist`: universal 1D Kolmogorov–Smirnov
  `O_P(n_k^{-1/2})` convergence rate for every Borel probability measure `ν` on `ℝ`.
- `ProbabilityTheory.not_isLittleOInProbability_kolmogorovSmirnovDist_of_uniformUnit`,
  `ProbabilityTheory.not_isLittleOInProbability_kolmogorovSmirnovDist_uniformUnit`: exactness of
  the `n^{-1/2}` Kolmogorov–Smirnov rate for i.i.d. uniform `[0, 1]` samples.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma measureReal_le_of_ae_imp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : Set Ω} {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω)
    (himp : ∀ ω, ω ∈ A → p ω → ω ∈ B) : P.real A ≤ P.real B := by
  classical
  have hnull : P.real {ω | ¬p ω} = 0 := by simp [Measure.real, ae_iff.mp hp]
  have hsub : A ⊆ B ∪ {ω | ¬p ω} := fun ω hA ↦ if h : p ω then Or.inl (himp ω hA h) else Or.inr h
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le B _).trans_eq (by rw [hnull, add_zero]))

private lemma kolmogorovSmirnovDist_quantile_le_stat {Ω : Type*} {m : ℕ} (hm : 1 ≤ m)
    (ν : Measure ℝ) {U : ℕ → Ω → ℝ} {ω : Ω} (hU : ∀ j < m, U j ω ∈ Set.Ioo (0 : ℝ) 1) :
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin m ↦ ν.quantile (U i ω)) :
        Measure ℝ) ν ≤
      kolmogorovSmirnovStat U m ω := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hbdd : BddAbove ((fun s : Set.Icc (0 : ℝ) 1 ↦
      |uniformEmpiricalCdf U m s.1 ω - s.1|) '' Set.univ) := ⟨1, by
    rintro _ ⟨s, _, rfl⟩
    exact abs_le.mpr ⟨by linarith [uniformEmpiricalCdf_nonneg U m s.1 ω, s.2.2],
      by linarith [uniformEmpiricalCdf_le_one U m s.1 ω, s.2.1]⟩⟩
  rw [kolmogorovSmirnovDist_le_iff, kolmogorovSmirnovStat_def]
  intro t
  have hemp : cdf (TauCeti.Probability.empiricalMeasureOfFintype
      (fun i : Fin m ↦ ν.quantile (U i ω)) : Measure ℝ) t =
      uniformEmpiricalCdf U m (cdf ν t) ω := by
    change empiricalCdfOfFintype (fun i : Fin m ↦ ν.quantile (U i ω)) t = _
    rw [empiricalCdfOfFintype_apply, uniformEmpiricalCdf_def, Fintype.card_fin,
      ← Fin.sum_univ_eq_sum_range]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hi := hU i.1 i.2
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, ν.quantile_le_iff hi.1 hi.2]
  rw [hemp]
  exact le_csSup hbdd ⟨⟨cdf ν t, ⟨cdf_nonneg ν t, cdf_le_one ν t⟩⟩, Set.mem_univ _, rfl⟩

/-- **Universal distribution-free finite-sample Kolmogorov–Smirnov `1 / √m` tail bound.**
For every confidence tolerance `ε > 0`, there exists a universal constant `M > 0` (independent of
both the law `ν` and the sample size `m`) such that for every Borel probability measure `ν` on
`ℝ`, every `m ≥ 1`, and every i.i.d. sample `X : Fin m → Ω → ℝ` from `ν`,
`P(|D_KS(P̂_X, ν)| > M / √m) ≤ ε`. -/
theorem exists_kolmogorovSmirnovDist_tail_le {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ν : Measure ℝ) [IsProbabilityMeasure ν] {m : ℕ} (hm : 1 ≤ m)
        {X : Fin m → Ω → ℝ},
        iIndepFun X P → (∀ i, HasLaw (X i) ν P) →
          have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
          P.real {ω | M * (Real.sqrt (m : ℝ))⁻¹ <
            kolmogorovSmirnovDist
              (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ν} ≤
            ε := by
  obtain ⟨C, hC, K, hK, lam, hlam, Ω₀, mΩ₀, P₀, hP₀, U, W, hU_indep, hU_law, hW, hkmt, _⟩ :=
    komlos_major_tusnady_kolmogorov_smirnov_coupling
  obtain ⟨M₁_raw, hM₁_raw⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp tendsto_kolmogorovSmirnovCdf_atTop) (ε / 2) (half_pos hε))
  let M₁ : ℝ := max M₁_raw 1
  have hks_tail : 1 - kolmogorovSmirnovCdf M₁ ≤ ε / 2 := by
    have hd := hM₁_raw M₁ (le_max_left _ _)
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (kolmogorovSmirnovCdf_le_one M₁))] at hd
    exact hd.le
  let x₀ : ℝ := max 0 (Real.log (2 * K / ε) / lam)
  have hx₀_nn : 0 ≤ x₀ := le_max_left _ _
  have hexp_tail : K * Real.exp (-lam * x₀) ≤ ε / 2 := by
    have hmul_le : -lam * x₀ ≤ -Real.log (2 * K / ε) := by
      have hm1 := mul_le_mul_of_nonneg_left
        (le_max_right (0 : ℝ) (Real.log (2 * K / ε) / lam)) hlam.le
      rw [mul_div_cancel₀ _ hlam.ne'] at hm1; linarith
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul_le) hK.le).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hK.ne', hε.ne'])
  let M : ℝ := M₁ + 2 * C + x₀
  refine ⟨M, by positivity, fun {Ω} _ P _ ν _ {m} hm {X} hX_indep hX_law ↦ ?_⟩
  dsimp only
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hunif_eq : uniformUnitMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    rw [uniformUnitMeasure_def, MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  let Y : Fin m → Ω₀ → ℝ := fun i ω₀ ↦ ν.quantile (U i.1 ω₀)
  have hY_law : ∀ i : Fin m, HasLaw (Y i) ν P₀ := fun i ↦
    ⟨ν.measurable_quantile.comp_aemeasurable (hU_law i.1).aemeasurable, by
      change P₀.map (ν.quantile ∘ U i.1) = ν
      rw [← AEMeasurable.map_map_of_aemeasurable ν.measurable_quantile.aemeasurable
        (hU_law i.1).aemeasurable, (hU_law i.1).map_eq, hunif_eq, ν.map_quantile_volume_Ioo]⟩
  have hpi_X := hX_indep.hasLaw_pi hX_law
  have hpi_Y :=
    ((hU_indep.comp (fun _ ↦ ν.quantile) fun _ ↦ ν.measurable_quantile).precomp
      Fin.val_injective).hasLaw_pi hY_law
  let E_set : Set (Fin m → ℝ) :=
    {x | M * (Real.sqrt (m : ℝ))⁻¹ <
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ν}
  have hE_meas : MeasurableSet E_set := measurableSet_lt measurable_const
    (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype ν)
  have hprob_eq : P.real {ω | M * (Real.sqrt (m : ℝ))⁻¹ <
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ν} =
      P₀.real {ω₀ | M * (Real.sqrt (m : ℝ))⁻¹ <
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ Y i ω₀) : Measure ℝ) ν} := by
    change P.real ((fun ω i ↦ X i ω) ⁻¹' E_set) = P₀.real ((fun ω₀ i ↦ Y i ω₀) ⁻¹' E_set)
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hpi_X.aemeasurable hE_meas, hpi_X.map_eq,
      ← Measure.map_apply_of_aemeasurable hpi_Y.aemeasurable hE_meas, hpi_Y.map_eq]
  rw [hprob_eq]
  have hae_Ioo : ∀ᵐ ω₀ ∂P₀, ∀ j < m, U j ω₀ ∈ Set.Ioo (0 : ℝ) 1 := ae_all_iff.mpr fun j ↦ by
    by_cases hj : j < m
    · filter_upwards [(ae_iff.mpr (by
          rw [(hU_law j).measure_eq (p := fun u : ℝ ↦ u ∉ Set.Ioo (0 : ℝ) 1)
            measurableSet_Ioo.compl]
          change uniformUnitMeasure ((Set.Ioo (0 : ℝ) 1)ᶜ) = 0
          rw [hunif_eq, Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self,
            measure_empty]) : ∀ᵐ ω₀ ∂P₀, U j ω₀ ∈ Set.Ioo (0 : ℝ) 1)] with ω₀ hω₀ _
      exact hω₀
    · exact Eventually.of_forall fun _ hlt ↦ absurd hlt hj
  let S_m : Ω₀ → ℝ := fun ω₀ ↦
    sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦ |brownianBridge 1 (W m) ⟨t.1, t.2.1⟩ ω₀|) '' Set.univ)
  have hrate_le : (C * Real.log (m : ℝ) + x₀) / (m : ℝ) ≤
      (2 * C + x₀) * (Real.sqrt (m : ℝ))⁻¹ := by
    have hlog : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      rw [show Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) by
        rw [Real.log_sqrt hm_pos.le]; ring]
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have hsqrt_le_m : Real.sqrt (m : ℝ) ≤ m := by
      nlinarith [Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hm), Real.mul_self_sqrt hm_pos.le]
    rw [← div_eq_mul_inv, div_le_div_iff₀ hm_pos hsqrt_pos]
    nlinarith [mul_le_mul_of_nonneg_left hlog hC.le, mul_le_mul_of_nonneg_left hsqrt_le_m hx₀_nn,
      Real.sq_sqrt hm_pos.le]
  have hsplit : {ω₀ | M * (Real.sqrt (m : ℝ))⁻¹ < kolmogorovSmirnovStat U m ω₀} ⊆
      {ω₀ | (C * Real.log (m : ℝ) + x₀) / (m : ℝ) <
        |kolmogorovSmirnovStat U m ω₀ - (Real.sqrt (m : ℝ))⁻¹ * S_m ω₀|} ∪
      {ω₀ | M₁ < S_m ω₀} := fun ω₀ hω₀ ↦ by
    by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    have h1 := (le_abs_self _).trans (hnot.1.trans hrate_le)
    have h2 := mul_le_mul_of_nonneg_left hnot.2 (inv_nonneg.mpr hsqrt_pos.le)
    have hM : M * (Real.sqrt (m : ℝ))⁻¹ = (M₁ + (2 * C + x₀)) * (Real.sqrt (m : ℝ))⁻¹ := by
      dsimp only [M]; ring
    linarith [show M * (Real.sqrt (m : ℝ))⁻¹ < kolmogorovSmirnovStat U m ω₀ from hω₀]
  have hS_tail : P₀.real {ω₀ | M₁ < S_m ω₀} = 1 - kolmogorovSmirnovCdf M₁ := by
    have hnull_S : NullMeasurableSet {ω₀ | S_m ω₀ ≤ M₁} P₀ :=
      (hW m).hasLaw_sSup_abs_brownianBridge.aemeasurable.nullMeasurable measurableSet_Iic
    rw [show {ω₀ | M₁ < S_m ω₀} = ({ω₀ | S_m ω₀ ≤ M₁})ᶜ by ext ω₀; simp [not_le],
      probReal_compl_eq_one_sub₀ hnull_S, (hW m).measureReal_sSup_abs_brownianBridge_le]
  calc P₀.real {ω₀ | M * (Real.sqrt (m : ℝ))⁻¹ <
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ Y i ω₀) : Measure ℝ) ν}
      ≤ P₀.real {ω₀ | M * (Real.sqrt (m : ℝ))⁻¹ < kolmogorovSmirnovStat U m ω₀} :=
        measureReal_le_of_ae_imp hae_Ioo fun ω₀ hgt hω₀ ↦
          lt_of_lt_of_le hgt (kolmogorovSmirnovDist_quantile_le_stat hm ν hω₀)
    _ ≤ P₀.real {ω₀ | (C * Real.log (m : ℝ) + x₀) / (m : ℝ) <
          |kolmogorovSmirnovStat U m ω₀ - (Real.sqrt (m : ℝ))⁻¹ * S_m ω₀|} +
        P₀.real {ω₀ | M₁ < S_m ω₀} :=
        (measureReal_mono hsplit).trans (measureReal_union_le _ _)
    _ ≤ K * Real.exp (-lam * x₀) + (1 - kolmogorovSmirnovCdf M₁) := by
        rw [hS_tail]; exact add_le_add (hkmt m hm x₀ hx₀_nn) le_rfl
    _ ≤ ε / 2 + ε / 2 := add_le_add hexp_tail hks_tail
    _ = ε := add_halves ε

/-- **Universal 1D Kolmogorov–Smirnov `O_P(n_k^{-1/2})` rate.**
For every Borel probability measure `ν` on `ℝ` (allowing arbitrary atoms and singular components),
the Kolmogorov–Smirnov distance between the `n_k`-sample empirical measure and `ν` satisfies
`D_KS(P̂_{X_k}, ν) = O_P(n_k^{-1/2})`. -/
theorem isBigOInProbability_kolmogorovSmirnovDist
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k)
    {X : ∀ k, Fin (n k) → Ω k → ℝ}
    (h_indep : ∀ k, iIndepFun (X k) (P k))
    (h_law : ∀ k i, HasLaw (X k i) ν (P k)) :
    IsBigOInProbability P
      (fun k ω ↦
        have : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn k)
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X k i ω) : Measure ℝ) ν)
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := exists_kolmogorovSmirnovDist_tail_le hε
  refine ⟨M, hM, fun k ↦ ?_⟩
  have hpos : 0 ≤ (Real.sqrt (n k : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  simpa only [abs_of_nonneg hpos, abs_of_nonneg (kolmogorovSmirnovDist_nonneg _ _)] using
    htail (P k) ν (hn k) (h_indep k) (h_law k)

private lemma kolmogorovSmirnovStat_le_kolmogorovSmirnovDist_uniformUnit
    {Ω : Type*} {m : ℕ} (hm : 1 ≤ m) (U : ℕ → Ω → ℝ) (ω : Ω) :
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    kolmogorovSmirnovStat U m ω ≤
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin m ↦ U i.1 ω) : Measure ℝ)
        uniformUnitMeasure := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  rw [kolmogorovSmirnovStat_def]
  refine csSup_le ⟨|uniformEmpiricalCdf U m 0 ω - 0|, ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩,
    Set.mem_univ _, rfl⟩⟩ ?_
  rintro _ ⟨t, _, rfl⟩
  have hcdf_u : cdf uniformUnitMeasure t.1 = t.1 := by
    rw [cdf_eq_real, uniformUnitMeasure_real_Iic_of_mem t.2]
  have hemp : cdf (TauCeti.Probability.empiricalMeasureOfFintype
      (fun i : Fin m ↦ U i.1 ω) : Measure ℝ) t.1 =
      uniformEmpiricalCdf U m t.1 ω := by
    change empiricalCdfOfFintype (fun i : Fin m ↦ U i.1 ω) t.1 = _
    rw [empiricalCdfOfFintype_apply, uniformEmpiricalCdf_def, Fintype.card_fin,
      ← Fin.sum_univ_eq_sum_range]
    rfl
  dsimp only
  simpa only [hemp, hcdf_u] using
    abs_cdf_sub_le_kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin m ↦ U i.1 ω) : Measure ℝ)
      uniformUnitMeasure t.1

/-- **Exact `n^{-1/2}` sharpness for i.i.d. uniform `[0, 1]` samples**: for any sequence of
i.i.d. `uniformUnitMeasure` samples with `1 ≤ n k` and `n k → ∞`, the Kolmogorov–Smirnov
distance `D_KS(P̂_{X_k}, uniformUnitMeasure)` is not `o_P(n_k^{-1/2})`. -/
theorem not_isLittleOInProbability_kolmogorovSmirnovDist_of_uniformUnit
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k)
    (hn_top : Tendsto n atTop atTop) {X : ∀ k, Fin (n k) → Ω k → ℝ}
    (h_indep : ∀ k, iIndepFun (X k) (P k))
    (h_law : ∀ k i, HasLaw (X k i) uniformUnitMeasure (P k)) :
    ¬ IsLittleOInProbability P
      (fun k ω ↦
        have : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn k)
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X k i ω) : Measure ℝ)
          uniformUnitMeasure)
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := by
  intro hlo
  obtain ⟨C, hC, K, hK, lam, hlam, Ω₀, mΩ₀, P₀, hP₀, U, W, hU_indep, hU_law, hW, hkmt, _⟩ :=
    komlos_major_tusnady_kolmogorov_smirnov_coupling
  have : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  let δ : ℝ := 1 - kolmogorovSmirnovCdf (1 / 2)
  have hδ : 0 < δ :=
    sub_pos.mpr (kolmogorovSmirnovCdf_lt_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2))
  let x₀ : ℝ := max 0 (Real.log (3 * K / δ) / lam)
  have hx₀_nn : 0 ≤ x₀ := le_max_left _ _
  have hexp_tail : K * Real.exp (-lam * x₀) ≤ δ / 3 := by
    have hmul_le : -lam * x₀ ≤ -Real.log (3 * K / δ) := by
      have hm1 := mul_le_mul_of_nonneg_left
        (le_max_right (0 : ℝ) (Real.log (3 * K / δ) / lam)) hlam.le
      rw [mul_div_cancel₀ _ hlam.ne'] at hm1; linarith
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul_le) hK.le).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hK.ne', hδ.ne'])
  let S₀ : ℝ := 16 * C + 4 * x₀ + 1
  have hS₀ : 1 ≤ S₀ := by dsimp only [S₀]; linarith
  have hev_rate : ∀ᶠ k in atTop, S₀ ^ 4 ≤ (n k : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hn_top).eventually_ge_atTop (S₀ ^ 4)
  have hev_lo : ∀ᶠ k in atTop,
      (P k).real {ω | (1 / 4 : ℝ) * |(Real.sqrt (n k : ℝ))⁻¹| <
        |(have : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn k)
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X k i ω) : Measure ℝ)
            uniformUnitMeasure)|} < δ / 3 := by
    have ht := ((isLittleOInProbability_iff _ _ _).mp hlo (1 / 4) (by norm_num)).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 3))
    exact ht.mono fun k hk ↦ hk
  obtain ⟨k, hnk_big, hk_lo⟩ := (hev_rate.and hev_lo).exists
  let m : ℕ := n k
  have hm : 1 ≤ m := hn k
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hrate_le : (C * Real.log (m : ℝ) + x₀) / (m : ℝ) ≤
      (1 / 4 : ℝ) * (Real.sqrt (m : ℝ))⁻¹ := by
    let s : ℝ := Real.sqrt (Real.sqrt (m : ℝ))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hsqrt_pos
    have hs2 : s ^ 2 = Real.sqrt (m : ℝ) := Real.sq_sqrt hsqrt_pos.le
    have hs4 : s ^ 4 = (m : ℝ) := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (m : ℝ)) ^ 2 := by rw [hs2]
        _ = (m : ℝ) := Real.sq_sqrt hm_pos.le
    have hS₀_le_s : S₀ ≤ s := by
      have hS2 : S₀ ^ 2 ≤ Real.sqrt (m : ℝ) := by
        rw [Real.le_sqrt (by positivity) hm_pos.le]
        exact (by ring : (S₀ ^ 2) ^ 2 = S₀ ^ 4).symm ▸ hnk_big
      exact Real.le_sqrt (by positivity) hsqrt_pos.le |>.mpr hS2
    have hs1 : 1 ≤ s := hS₀.trans hS₀_le_s
    have hlog : Real.log (m : ℝ) ≤ 4 * s := by
      rw [← hs4, Real.log_pow]; norm_num; linarith [Real.log_le_sub_one_of_pos hs_pos]
    have hnum : 4 * (C * Real.log (m : ℝ) + x₀) ≤ Real.sqrt (m : ℝ) := by
      have h1 : 4 * (C * Real.log (m : ℝ) + x₀) ≤ 16 * C * s + 4 * x₀ := by nlinarith
      have h2 : 16 * C * s + 4 * x₀ ≤ (16 * C + 4 * x₀) * s := by nlinarith
      have h3 : (16 * C + 4 * x₀) * s ≤ s * s := by
        exact mul_le_mul_of_nonneg_right (by dsimp only [S₀] at hS₀_le_s; linarith) hs_pos.le
      nlinarith [hs2]
    rw [← div_eq_mul_inv, div_le_div_iff₀ hm_pos hsqrt_pos]
    calc (C * Real.log (m : ℝ) + x₀) * Real.sqrt (m : ℝ)
        ≤ (Real.sqrt (m : ℝ) / 4) * Real.sqrt (m : ℝ) := by
          exact mul_le_mul_of_nonneg_right (by linarith) hsqrt_pos.le
      _ = 1 / 4 * (m : ℝ) := by
          rw [div_mul_eq_mul_div, ← sq, Real.sq_sqrt hm_pos.le]; ring
  let Y : Fin m → Ω₀ → ℝ := fun i ω₀ ↦ U i.1 ω₀
  have hpi_X := (h_indep k).hasLaw_pi (h_law k)
  have hpi_Y := (hU_indep.precomp Fin.val_injective).hasLaw_pi (fun i : Fin m ↦ hU_law i.1)
  let E_set : Set (Fin m → ℝ) :=
    {x | (1 / 4 : ℝ) * (Real.sqrt (m : ℝ))⁻¹ <
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) uniformUnitMeasure}
  have hE_meas : MeasurableSet E_set := measurableSet_lt measurable_const
    (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype uniformUnitMeasure)
  have hprob_eq : P₀.real {ω₀ | (1 / 4 : ℝ) * (Real.sqrt (m : ℝ))⁻¹ <
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin m ↦ U i.1 ω₀) :
          Measure ℝ) uniformUnitMeasure} =
      (P k).real {ω | (1 / 4 : ℝ) * (Real.sqrt (m : ℝ))⁻¹ <
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X k i ω) : Measure ℝ)
          uniformUnitMeasure} := by
    change P₀.real ((fun ω₀ i ↦ Y i ω₀) ⁻¹' E_set) = (P k).real ((fun ω i ↦ X k i ω) ⁻¹' E_set)
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hpi_Y.aemeasurable hE_meas, hpi_Y.map_eq,
      ← Measure.map_apply_of_aemeasurable hpi_X.aemeasurable hE_meas, hpi_X.map_eq]
  have hk_lo' : P₀.real {ω₀ | (1 / 4 : ℝ) * (Real.sqrt (m : ℝ))⁻¹ <
      kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin m ↦ U i.1 ω₀) :
          Measure ℝ) uniformUnitMeasure} < δ / 3 := by
    have hsqrt_nk : 0 ≤ (Real.sqrt (n k : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [hprob_eq]; dsimp only [m]
    simpa only [abs_of_nonneg hsqrt_nk, abs_of_nonneg (kolmogorovSmirnovDist_nonneg _ _)]
      using hk_lo
  let S_m : Ω₀ → ℝ := fun ω₀ ↦
    sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦ |brownianBridge 1 (W m) ⟨t.1, t.2.1⟩ ω₀|) '' Set.univ)
  have hS_tail : P₀.real {ω₀ | (1 / 2 : ℝ) < S_m ω₀} = δ := by
    have hnull_S : NullMeasurableSet {ω₀ | S_m ω₀ ≤ 1 / 2} P₀ :=
      (hW m).hasLaw_sSup_abs_brownianBridge.aemeasurable.nullMeasurable measurableSet_Iic
    rw [show {ω₀ | (1 / 2 : ℝ) < S_m ω₀} = ({ω₀ | S_m ω₀ ≤ 1 / 2})ᶜ by ext ω₀; simp [not_le],
      probReal_compl_eq_one_sub₀ hnull_S, (hW m).measureReal_sSup_abs_brownianBridge_le]
  have hsub : {ω₀ | (1 / 2 : ℝ) < S_m ω₀} ⊆
      {ω₀ | (C * Real.log (m : ℝ) + x₀) / (m : ℝ) <
        |kolmogorovSmirnovStat U m ω₀ - (Real.sqrt (m : ℝ))⁻¹ * S_m ω₀|} ∪
      {ω₀ | (1 / 4 : ℝ) * (Real.sqrt (m : ℝ))⁻¹ <
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin m ↦ U i.1 ω₀) :
            Measure ℝ) uniformUnitMeasure} := fun ω₀ hω₀ ↦ by
    by_contra hnot; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    have h1 : (Real.sqrt (m : ℝ))⁻¹ * S_m ω₀ - kolmogorovSmirnovStat U m ω₀ ≤
        (1 / 4 : ℝ) * (Real.sqrt (m : ℝ))⁻¹ :=
      (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hnot.1.trans hrate_le))
    have h2 : kolmogorovSmirnovStat U m ω₀ ≤ (1 / 4 : ℝ) * (Real.sqrt (m : ℝ))⁻¹ :=
      (kolmogorovSmirnovStat_le_kolmogorovSmirnovDist_uniformUnit hm U ω₀).trans hnot.2
    have hmul_lt : (1 / 2 : ℝ) * (Real.sqrt (m : ℝ))⁻¹ < (Real.sqrt (m : ℝ))⁻¹ * S_m ω₀ := by
      rw [mul_comm]; exact mul_lt_mul_of_pos_left hω₀ (inv_pos.mpr hsqrt_pos)
    linarith
  have hδ_le : δ ≤ K * Real.exp (-lam * x₀) +
      P₀.real {ω₀ | (1 / 4 : ℝ) * (Real.sqrt (m : ℝ))⁻¹ <
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin m ↦ U i.1 ω₀) :
            Measure ℝ) uniformUnitMeasure} := by
    rw [← hS_tail]
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      (add_le_add (hkmt m hm x₀ hx₀_nn) le_rfl)
  linarith

/-- **Exact `n^{-1/2}` sharpness on the canonical uniform `[0, 1]` product space**:
`D_KS(P̂_n, uniformUnitMeasure)` is not `o_P((n + 1)^{-1/2})`. -/
theorem not_isLittleOInProbability_kolmogorovSmirnovDist_uniformUnit :
    have : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
    ¬ IsLittleOInProbability
      (fun k ↦ Measure.pi fun _ : Fin (k + 1) ↦ uniformUnitMeasure)
      (fun k (ω : Fin (k + 1) → ℝ) ↦
        kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure ℝ)
          uniformUnitMeasure)
      (fun k ↦ (Real.sqrt (k + 1 : ℝ))⁻¹) := by
  have : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  have h := not_isLittleOInProbability_kolmogorovSmirnovDist_of_uniformUnit
    (P := fun k ↦ Measure.pi fun _ : Fin (k + 1) ↦ uniformUnitMeasure)
    (n := fun k ↦ k + 1) (fun k ↦ Nat.succ_pos k) (tendsto_add_atTop_nat 1)
    (X := fun k i (ω : Fin (k + 1) → ℝ) ↦ ω i)
    (fun k ↦ iIndepFun_pi (μ := fun _ : Fin (k + 1) ↦ uniformUnitMeasure)
      fun _ ↦ aemeasurable_id)
    (fun k i ↦ (measurePreserving_eval (fun _ : Fin (k + 1) ↦ uniformUnitMeasure) i).hasLaw)
  simpa only [Nat.cast_add, Nat.cast_one] using h

end ProbabilityTheory
