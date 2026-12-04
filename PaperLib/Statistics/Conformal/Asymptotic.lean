module

public import PaperLib.Statistics.Conformal.Portmanteau

import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Asymptotic Conformal Coverage and Tie-Sharpness Counterexamples

This module proves the asymptotic conformal coverage theorem under tie-free exchangeable weak
limits (`PaperLib.ProbabilityTheory.tendsto_conformalRegion_coverage_of_tendstoInDistribution`),
its strict-region and independent-array corollaries, double-asymptotic nominal calibration as
`n → ∞`, and a deterministic tied-limit sharpness counterexample on top of
`PaperLib.Statistics.Conformal.Portmanteau`.

## Main declarations

- `PaperLib.ProbabilityTheory.tendsto_conformalRegion_coverage_of_tendstoInDistribution`,
  `PaperLib.ProbabilityTheory.tendsto_strictConformalRegion_coverage_of_tendstoInDistribution`,
  `PaperLib.ProbabilityTheory.tendsto_conformalRegion_coverage_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.tendsto_conformalCalibration_atTop`.
- `PaperLib.ProbabilityTheory.exists_deterministic_tied_limit_conformal_counterexample`.
-/

public section

open Filter Finset MeasureTheory PaperLib.Statistics.Conformal ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Asymptotic Conformal Coverage Under Tie-Free Exchangeable Weak Limits -/

section AsymptoticCoverage

private lemma continuous_conformalScore_pi {Z : Type*} [TopologicalSpace Z] {n : ℕ}
    (Δ : Multiset Z → Z → ℝ)
    (hΔ : Continuous (fun z : Fin (n + 1) → Z ↦ conformalScore Δ z (Fin.last n))) :
    Continuous (fun (z : Fin (n + 1) → Z) (i : Fin (n + 1)) ↦ conformalScore Δ z i) := by
  refine continuous_pi fun i ↦ ?_
  have h_eq : (fun z : Fin (n + 1) → Z ↦ conformalScore Δ z i) =
      (fun z ↦ conformalScore Δ z (Fin.last n)) ∘
        (fun z j ↦ z (Equiv.swap i (Fin.last n) j)) := by
    ext z
    change conformalScore Δ z i =
      conformalScore Δ (z ∘ Equiv.swap i (Fin.last n)) (Fin.last n)
    rw [conformalScore_comp_perm, Equiv.swap_apply_right]
  rw [h_eq]
  exact hΔ.comp (continuous_pi fun j ↦ continuous_apply _)

private lemma measureReal_conformalCoverage_tendsto_of_weakLimit
    {Z Ω' : Type*} {ι : Type*} {Ω : ι → Type*} {n : ℕ}
    {mΩ : ∀ r, MeasurableSpace (Ω r)} {P : (r : ι) → Measure (Ω r)}
    [∀ r, IsProbabilityMeasure (P r)]
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace (Fin (n + 1) → Z)]
    {X : (r : ι) → Ω r → Fin (n + 1) → Z} {l : Filter ι} {X₀ : Ω' → Fin (n + 1) → Z}
    (h_conv : TendstoInDistribution X l X₀ P P')
    (Δ : Multiset Z → Z → ℝ)
    (hΔ : Continuous (fun z : Fin (n + 1) → Z ↦ conformalScore Δ z (Fin.last n)))
    (h_no_ties : ∀ i ∈ Finset.univ.erase (Fin.last n),
      ∀ᵐ ω ∂P', conformalScore Δ (X₀ ω) i ≠ conformalScore Δ (X₀ ω) (Fin.last n))
    (k : ℤ) :
    Tendsto
      (fun r ↦ (P r).real
        {ω | (fun i ↦ conformalScore Δ (X r ω) i) ∈ rankTailGeSet (n + 1) (Fin.last n) k})
      l
      (𝓝 (P'.real
        {ω | (fun i ↦ conformalScore Δ (X₀ ω) i) ∈ rankTailGeSet (n + 1) (Fin.last n) k})) := by
  let S : (Fin (n + 1) → Z) → Fin (n + 1) → ℝ := fun z i ↦ conformalScore Δ z i
  have hS_cont : Continuous S := continuous_conformalScore_pi Δ hΔ
  have hS_conv : TendstoInDistribution (fun r ↦ S ∘ X r) l (S ∘ X₀) P P' :=
    h_conv.continuous_comp hS_cont
  have h_tie_null : ∀ i ∈ Finset.univ.erase (Fin.last n),
      (P'.map (S ∘ X₀)) {s : Fin (n + 1) → ℝ | s i = s (Fin.last n)} = 0 := by
    intro i hi
    have h_meas_set : MeasurableSet {s : Fin (n + 1) → ℝ | s i = s (Fin.last n)} :=
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply (Fin.last n))
    rw [Measure.map_apply_of_aemeasurable hS_conv.aemeasurable_limit h_meas_set]
    simpa [S, ae_iff] using h_no_ties i hi
  have h_port : Tendsto
      (fun r ↦ ((P r).map (S ∘ X r)).real (rankTailGeSet (n + 1) (Fin.last n) k)) l
      (𝓝 ((P'.map (S ∘ X₀)).real (rankTailGeSet (n + 1) (Fin.last n) k))) :=
    tendsto_measureReal_rankTailGeSet (Fin.last n) k hS_conv.tendsto h_tie_null
  have h_pre_meas : MeasurableSet (rankTailGeSet (n + 1) (Fin.last n) k) :=
    (isClosed_rankTailGeSet (n + 1) (Fin.last n) k).measurableSet
  have h_lim_eq :
      (P'.map (S ∘ X₀)).real (rankTailGeSet (n + 1) (Fin.last n) k) =
        P'.real {ω | S (X₀ ω) ∈ rankTailGeSet (n + 1) (Fin.last n) k} := by
    simp only [Measure.real,
      Measure.map_apply_of_aemeasurable hS_conv.aemeasurable_limit h_pre_meas]
    rfl
  rw [h_lim_eq] at h_port
  refine h_port.congr fun r ↦ ?_
  simp only [Measure.real,
    Measure.map_apply_of_aemeasurable (hS_conv.forall_aemeasurable r) h_pre_meas]
  rfl

private lemma measureReal_strictConformalCoverage_tendsto_of_weakLimit
    {Z Ω' : Type*} {ι : Type*} {Ω : ι → Type*} {n : ℕ}
    {mΩ : ∀ r, MeasurableSpace (Ω r)} {P : (r : ι) → Measure (Ω r)}
    [∀ r, IsProbabilityMeasure (P r)]
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace (Fin (n + 1) → Z)]
    {X : (r : ι) → Ω r → Fin (n + 1) → Z} {l : Filter ι} {X₀ : Ω' → Fin (n + 1) → Z}
    (h_conv : TendstoInDistribution X l X₀ P P')
    (Δ : Multiset Z → Z → ℝ)
    (hΔ : Continuous (fun z : Fin (n + 1) → Z ↦ conformalScore Δ z (Fin.last n)))
    (h_no_ties : ∀ i ∈ Finset.univ.erase (Fin.last n),
      ∀ᵐ ω ∂P', conformalScore Δ (X₀ ω) i ≠ conformalScore Δ (X₀ ω) (Fin.last n))
    (k : ℤ) :
    Tendsto
      (fun r ↦ (P r).real
        {ω | (fun i ↦ conformalScore Δ (X r ω) i) ∈ rankTailGtSet (n + 1) (Fin.last n) k})
      l
      (𝓝 (P'.real
        {ω | (fun i ↦ conformalScore Δ (X₀ ω) i) ∈ rankTailGeSet (n + 1) (Fin.last n) k})) := by
  let S : (Fin (n + 1) → Z) → Fin (n + 1) → ℝ := fun z i ↦ conformalScore Δ z i
  have hS_cont : Continuous S := continuous_conformalScore_pi Δ hΔ
  have hS_conv : TendstoInDistribution (fun r ↦ S ∘ X r) l (S ∘ X₀) P P' :=
    h_conv.continuous_comp hS_cont
  have h_tie_null : ∀ i ∈ Finset.univ.erase (Fin.last n),
      (P'.map (S ∘ X₀)) {s : Fin (n + 1) → ℝ | s i = s (Fin.last n)} = 0 := by
    intro i hi
    have h_meas_set : MeasurableSet {s : Fin (n + 1) → ℝ | s i = s (Fin.last n)} :=
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply (Fin.last n))
    rw [Measure.map_apply_of_aemeasurable hS_conv.aemeasurable_limit h_meas_set]
    simpa [S, ae_iff] using h_no_ties i hi
  have h_port : Tendsto
      (fun r ↦ ((P r).map (S ∘ X r)).real (rankTailGtSet (n + 1) (Fin.last n) k)) l
      (𝓝 ((P'.map (S ∘ X₀)).real (rankTailGtSet (n + 1) (Fin.last n) k))) :=
    tendsto_measureReal_rankTailGtSet (Fin.last n) k hS_conv.tendsto h_tie_null
  have h_pre_gt : MeasurableSet (rankTailGtSet (n + 1) (Fin.last n) k) :=
    (isOpen_rankTailGtSet (n + 1) (Fin.last n) k).measurableSet
  have h_pre_ge : MeasurableSet (rankTailGeSet (n + 1) (Fin.last n) k) :=
    (isClosed_rankTailGeSet (n + 1) (Fin.last n) k).measurableSet
  have h_lim_eq :
      (P'.map (S ∘ X₀)).real (rankTailGtSet (n + 1) (Fin.last n) k) =
        P'.real {ω | S (X₀ ω) ∈ rankTailGeSet (n + 1) (Fin.last n) k} := by
    rw [← measureReal_rankTailGeSet_eq_rankTailGtSet (Fin.last n) k h_tie_null]
    simp only [Measure.real, Measure.map_apply_of_aemeasurable hS_conv.aemeasurable_limit h_pre_ge]
    rfl
  rw [h_lim_eq] at h_port
  refine h_port.congr fun r ↦ ?_
  simp only [Measure.real,
    Measure.map_apply_of_aemeasurable (hS_conv.forall_aemeasurable r) h_pre_gt]
  rfl

/-- **Asymptotic conformal validity under tie-free exchangeable weak limits**: if a family of
`(n + 1)`-tuples `X r` converges weakly along filter `l` to an exchangeable tuple `X₀` whose
leave-one-out scores under continuous `Δ` are almost surely pairwise distinct, then for
`αLevel ∈ Set.Icc (0 : ℝ) 1` the finite-sample coverage probability converges along `l` to
`1 - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) / ((n + 1 : ℕ) : ℝ)` (bounded below by `1 - αLevel`). -/
theorem tendsto_conformalRegion_coverage_of_tendstoInDistribution
    {Z Ω' ι : Type*} {Ω : ι → Type*} {n : ℕ}
    {mΩ : ∀ r, MeasurableSpace (Ω r)} {P : (r : ι) → Measure (Ω r)}
    [∀ r, IsProbabilityMeasure (P r)]
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace (Fin (n + 1) → Z)]
    {X : (r : ι) → Ω r → Fin (n + 1) → Z} {l : Filter ι} {X₀ : Ω' → Fin (n + 1) → Z}
    (h_conv : TendstoInDistribution X l X₀ P P')
    (hX₀_exch : IsExchangeable X₀ P')
    (Δ : Multiset Z → Z → ℝ)
    (hΔ : Continuous (fun z : Fin (n + 1) → Z ↦ conformalScore Δ z (Fin.last n)))
    (h_ne : ∀ i j : Fin (n + 1), i ≠ j →
      ∀ᵐ ω ∂P', conformalScore Δ (X₀ ω) i ≠ conformalScore Δ (X₀ ω) j)
    {αLevel : ℝ} (hα : αLevel ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto
      (fun r ↦ (P r).real
        {ω | X r ω (Fin.last n) ∈ conformalRegion Δ n αLevel (X r ω ∘ Fin.castSucc)})
      l
      (𝓝 (1 - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
  let k : ℤ := ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1
  have h_no_ties : ∀ i ∈ Finset.univ.erase (Fin.last n),
      ∀ᵐ ω ∂P', conformalScore Δ (X₀ ω) i ≠ conformalScore Δ (X₀ ω) (Fin.last n) :=
    fun i hi ↦ h_ne i (Fin.last n) (Finset.ne_of_mem_erase hi)
  have h_lim := measureReal_conformalCoverage_tendsto_of_weakLimit h_conv Δ hΔ h_no_ties k
  have h_lim_eq :
      P'.real {ω | (fun i ↦ conformalScore Δ (X₀ ω) i) ∈ rankTailGeSet (n + 1) (Fin.last n) k} =
        1 - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    have h_pre :
        {ω | (fun i ↦ conformalScore Δ (X₀ ω) i) ∈ rankTailGeSet (n + 1) (Fin.last n) k} =
          {ω | X₀ ω (Fin.last n) ∈ conformalRegion Δ n αLevel (X₀ ω ∘ Fin.castSucc)} :=
      Set.ext fun ω ↦ (mem_conformalRegion_iff_mem_rankTailGeSet Δ n αLevel (X₀ ω)).symm
    rw [h_pre]
    exact conformalRegion_coverage_eq_of_ae_pairwise_ne hX₀_exch
      h_conv.aemeasurable_limit Δ hΔ.measurable h_ne hα
  rw [h_lim_eq] at h_lim
  exact h_lim.congr fun r ↦ by
    congr 1
    exact (conformalRegion_preimage_eq_score_preimage Δ n αLevel (X r)).symm

/-- **Asymptotic coverage of strict conformal regions** under tie-free exchangeable weak limits:
converges along `l` to the exact tie-free strict limit
`1 - ((⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)`. -/
theorem tendsto_strictConformalRegion_coverage_of_tendstoInDistribution
    {Z Ω' ι : Type*} {Ω : ι → Type*} {n : ℕ}
    {mΩ : ∀ r, MeasurableSpace (Ω r)} {P : (r : ι) → Measure (Ω r)}
    [∀ r, IsProbabilityMeasure (P r)]
    {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace (Fin (n + 1) → Z)]
    {X : (r : ι) → Ω r → Fin (n + 1) → Z} {l : Filter ι} {X₀ : Ω' → Fin (n + 1) → Z}
    (h_conv : TendstoInDistribution X l X₀ P P')
    (hX₀_exch : IsExchangeable X₀ P')
    (Δ : Multiset Z → Z → ℝ)
    (hΔ : Continuous (fun z : Fin (n + 1) → Z ↦ conformalScore Δ z (Fin.last n)))
    (h_ne : ∀ i j : Fin (n + 1), i ≠ j →
      ∀ᵐ ω ∂P', conformalScore Δ (X₀ ω) i ≠ conformalScore Δ (X₀ ω) j)
    {αLevel : ℝ} (hα : αLevel ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun r ↦ (P r).real
        {ω | X r ω (Fin.last n) ∈ strictConformalRegion Δ n αLevel (X r ω ∘ Fin.castSucc)})
      l
      (𝓝 (1 - ((⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) + 1) / ((n + 1 : ℕ) : ℝ))) := by
  let k : ℤ := ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋
  have h_no_ties : ∀ i ∈ Finset.univ.erase (Fin.last n),
      ∀ᵐ ω ∂P', conformalScore Δ (X₀ ω) i ≠ conformalScore Δ (X₀ ω) (Fin.last n) :=
    fun i hi ↦ h_ne i (Fin.last n) (Finset.ne_of_mem_erase hi)
  have h_lim :=
    measureReal_strictConformalCoverage_tendsto_of_weakLimit h_conv Δ hΔ h_no_ties (k + 2)
  have hk_nonneg : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hα.1.le)
  have h_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hk_lt : k < ((n + 1 : ℕ) : ℤ) := by
    rw [Int.floor_lt]
    simpa using mul_lt_mul_of_pos_left hα.2 h_pos
  let kNat : ℕ := k.toNat
  have hkNat_eq : (kNat : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
  have hkNat_le : kNat ≤ n := by omega
  let D : Ω' → Fin (n + 1) → ℝ := fun ω i ↦ conformalScore Δ (X₀ ω) i
  have hD_exch : IsExchangeable D P' :=
    IsExchangeable.conformalScore hX₀_exch h_conv.aemeasurable_limit Δ hΔ.measurable
  have hD_meas : AEMeasurable D P' :=
    aemeasurable_conformalScore h_conv.aemeasurable_limit Δ hΔ.measurable
  let D' : Ω' → Fin (n + 1) → ℝ := hD_meas.mk D
  have hD'_meas : Measurable D' := hD_meas.measurable_mk
  have hD'_inj_ae : ∀ᵐ ω ∂P', Function.Injective (D' ω) := by
    have h_pair : ∀ i j : Fin (n + 1), ∀ᵐ ω ∂P', i ≠ j → D ω i ≠ D ω j := by
      intro i j
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h ↦ absurd hij h
      · filter_upwards [h_ne i j hij] with ω hω _
        exact hω
    have h_all : ∀ᵐ ω ∂P', ∀ i j : Fin (n + 1), i ≠ j → D ω i ≠ D ω j :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ h_pair i j
    filter_upwards [hD_meas.ae_eq_mk, h_all] with ω hω h_ne_pt i j h_eq
    by_contra hij
    exact h_ne_pt i j hij ((congr_fun hω i).trans (h_eq.trans (congr_fun hω j).symm))
  have h_lim_eq :
      P'.real {ω | D ω ∈ rankTailGeSet (n + 1) (Fin.last n) (k + 2)} =
        1 - ((k : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) := by
    have h_perm_eq : ∀ i : Fin (n + 1),
        P'.real {ω | D' ω ∈ rankTailGeSet (n + 1) i (k + 2)} =
          P'.real {ω | D ω ∈ rankTailGeSet (n + 1) (Fin.last n) (k + 2)} := by
      intro i
      have h_ae_i :
          {ω | D' ω ∈ rankTailGeSet (n + 1) i (k + 2)} =ᵐ[P']
            {ω | D ω ∈ rankTailGeSet (n + 1) i (k + 2)} := by
        filter_upwards [hD_meas.ae_eq_mk] with ω hω
        change hD_meas.mk D ω ∈ rankTailGeSet (n + 1) i (k + 2) ↔
          D ω ∈ rankTailGeSet (n + 1) i (k + 2)
        rw [← hω]
      rw [measureReal_congr h_ae_i]
      have hE : MeasurableSet (rankTailGeSet (n + 1) (Fin.last n) (k + 2)) :=
        (isClosed_rankTailGeSet (n + 1) (Fin.last n) (k + 2)).measurableSet
      have h_perm :=
        hD_exch.measureReal_preimage_comp_perm hD_meas (Equiv.swap i (Fin.last n)) hE
      have h_set_eq :
          {ω | (fun j ↦ D ω (Equiv.swap i (Fin.last n) j)) ∈
            rankTailGeSet (n + 1) (Fin.last n) (k + 2)} =
          {ω | D ω ∈ rankTailGeSet (n + 1) i (k + 2)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, mem_rankTailGeSet_iff]
        have h_bij :
            (Finset.univ.filter fun j ↦
              D ω (Equiv.swap i (Fin.last n) (Fin.last n)) ≤
                D ω (Equiv.swap i (Fin.last n) j)).card =
            (Finset.univ.filter fun j ↦ D ω i ≤ D ω j).card := by
          rw [Equiv.swap_apply_right]
          exact Finset.card_bij (fun j _ ↦ Equiv.swap i (Fin.last n) j)
            (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h ↦ (Equiv.swap i (Fin.last n)).injective h)
            fun j hj ↦ ⟨Equiv.swap i (Fin.last n) j,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by simpa using (Finset.mem_filter.mp hj).2⟩,
              Equiv.swap_apply_self _ _ _⟩
        rw [h_bij]
      rwa [h_set_eq] at h_perm
    have h_meas_i : ∀ i : Fin (n + 1),
        MeasurableSet {ω | D' ω ∈ rankTailGeSet (n + 1) i (k + 2)} :=
      fun i ↦ (isClosed_rankTailGeSet (n + 1) i (k + 2)).measurableSet.preimage hD'_meas
    have h_sum_prob :
        ((n + 1 : ℕ) : ℝ) * P'.real {ω | D ω ∈ rankTailGeSet (n + 1) (Fin.last n) (k + 2)} =
          ∫ ω, (∑ i : Fin (n + 1),
            {ω' | D' ω' ∈ rankTailGeSet (n + 1) i (k + 2)}.indicator (1 : Ω' → ℝ) ω) ∂P' := by
      calc ((n + 1 : ℕ) : ℝ) * P'.real {ω | D ω ∈ rankTailGeSet (n + 1) (Fin.last n) (k + 2)}
          = ∑ _i : Fin (n + 1),
              P'.real {ω | D ω ∈ rankTailGeSet (n + 1) (Fin.last n) (k + 2)} := by simp
        _ = ∑ i : Fin (n + 1), P'.real {ω | D' ω ∈ rankTailGeSet (n + 1) i (k + 2)} :=
            Finset.sum_congr rfl fun i _ ↦ (h_perm_eq i).symm
        _ = ∑ i : Fin (n + 1),
              ∫ ω, {ω' | D' ω' ∈ rankTailGeSet (n + 1) i (k + 2)}.indicator (1 : Ω' → ℝ) ω ∂P' :=
            Finset.sum_congr rfl fun i _ ↦ (integral_indicator_one (h_meas_i i)).symm
        _ = ∫ ω, (∑ i : Fin (n + 1),
              {ω' | D' ω' ∈ rankTailGeSet (n + 1) i (k + 2)}.indicator (1 : Ω' → ℝ) ω) ∂P' :=
            (integral_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (h_meas_i i)).symm
    have h_ae_const :
        (fun ω ↦ ∑ i : Fin (n + 1),
          {ω' | D' ω' ∈ rankTailGeSet (n + 1) i (k + 2)}.indicator (1 : Ω' → ℝ) ω) =ᵐ[P']
        fun _ ↦ ((n + 1 : ℕ) : ℝ) - ((k : ℝ) + 1) := by
      filter_upwards [hD'_inj_ae] with ω h_inj
      have h_iff : ∀ i : Fin (n + 1),
          (D' ω ∈ rankTailGeSet (n + 1) i (k + 2)) ↔
            kNat + 2 ≤ (Finset.univ.filter fun j ↦ D' ω i ≤ D' ω j).card := by
        intro i
        rw [mem_rankTailGeSet_iff, ← hkNat_eq]
        exact_mod_cast Iff.rfl
      have h_boole : (∑ i : Fin (n + 1),
          {ω' | D' ω' ∈ rankTailGeSet (n + 1) i (k + 2)}.indicator (1 : Ω' → ℝ) ω) =
          ((Finset.univ.filter fun i ↦
            kNat + 2 ≤ (Finset.univ.filter fun j ↦ D' ω i ≤ D' ω j).card).card : ℝ) := by
        classical
        have h_term : ∀ i : Fin (n + 1),
            {ω' | D' ω' ∈ rankTailGeSet (n + 1) i (k + 2)}.indicator (1 : Ω' → ℝ) ω =
              if kNat + 2 ≤ (Finset.univ.filter fun j ↦ D' ω i ≤ D' ω j).card then 1 else 0 := by
          intro i
          by_cases hi : D' ω ∈ rankTailGeSet (n + 1) i (k + 2)
          · have hi' : ω ∈ {ω' | D' ω' ∈ rankTailGeSet (n + 1) i (k + 2)} := hi
            rw [Set.indicator_of_mem hi', Pi.one_apply]
            simp [(h_iff i).mp hi]
          · have hi' : ω ∉ {ω' | D' ω' ∈ rankTailGeSet (n + 1) i (k + 2)} := hi
            rw [Set.indicator_of_notMem hi']
            simp [mt (h_iff i).mpr hi]
        simp_rw [h_term, Finset.sum_boole]
      rw [h_boole]
      have h_lt_card :=
        card_filter_count_ge_lt_eq_of_injective h_inj (k := kNat + 2) (by omega) (by omega)
      have h_disj : Disjoint
          (Finset.univ.filter fun i ↦
            kNat + 2 ≤ (Finset.univ.filter fun j ↦ D' ω i ≤ D' ω j).card)
          (Finset.univ.filter fun i ↦
            (Finset.univ.filter fun j ↦ D' ω i ≤ D' ω j).card < kNat + 2) :=
        Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ not_lt_of_ge h₁ h₂
      have h_union :
          (Finset.univ.filter fun i ↦
            kNat + 2 ≤ (Finset.univ.filter fun j ↦ D' ω i ≤ D' ω j).card) ∪
          (Finset.univ.filter fun i ↦
            (Finset.univ.filter fun j ↦ D' ω i ≤ D' ω j).card < kNat + 2) = Finset.univ := by
        ext i; simp [le_or_gt]
      have h_tot :
          (Finset.univ.filter fun i ↦
            kNat + 2 ≤ (Finset.univ.filter fun j ↦ D' ω i ≤ D' ω j).card).card +
          (Finset.univ.filter fun i ↦
            (Finset.univ.filter fun j ↦ D' ω i ≤ D' ω j).card < kNat + 2).card = n + 1 := by
        rw [← Finset.card_union_of_disjoint h_disj, h_union, Finset.card_fin]
      have h_ge_card :
          (Finset.univ.filter fun i ↦
            kNat + 2 ≤ (Finset.univ.filter fun j ↦ D' ω i ≤ D' ω j).card).card =
          n - kNat := by omega
      rw [h_ge_card]
      have h_sub_nat : ((n - kNat : ℕ) : ℝ) = (n : ℝ) - (kNat : ℝ) := Nat.cast_sub hkNat_le
      have hk_real : (kNat : ℝ) = (k : ℝ) := by exact_mod_cast hkNat_eq
      rw [h_sub_nat, hk_real]
      push_cast
      ring
    rw [integral_congr_ae h_ae_const, integral_const, probReal_univ, one_smul] at h_sum_prob
    apply mul_left_cancel₀ h_pos.ne'
    rw [h_sum_prob]
    field_simp [h_pos.ne']
  rw [h_lim_eq] at h_lim
  exact h_lim.congr fun r ↦ by
    congr 1
    ext ω
    exact (mem_strictConformalRegion_iff_mem_rankTailGtSet Δ n αLevel (X r ω)).symm

/-- **Asymptotic conformal coverage for independent triangular arrays under vanishing distribution
shift**: if for each `r`, `X r 0, ..., X r n` are mutually independent on second-countable
pseudometrizable `Z` and each coordinate converges in distribution to `X₀`, and the i.i.d. product
law `(Measure.pi fun _ ↦ P₀.map X₀)` produces almost surely pairwise distinct leave-one-out
scores under continuous `Δ`, then for `αLevel ∈ Set.Icc (0 : ℝ) 1` finite-sample coverage
converges along `l` to `1 - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) / ((n + 1 : ℕ) : ℝ)`. -/
theorem tendsto_conformalRegion_coverage_of_iIndepFun
    {Z Ω₀ ι : Type*} {Ω : ι → Type*} {n : ℕ}
    {mΩ : ∀ r, MeasurableSpace (Ω r)} {P : (r : ι) → Measure (Ω r)}
    [∀ r, IsProbabilityMeasure (P r)]
    {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    [TopologicalSpace Z] [SecondCountableTopology Z] [TopologicalSpace.PseudoMetrizableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {X : (r : ι) → Fin (n + 1) → Ω r → Z} {l : Filter ι} {X₀ : Ω₀ → Z}
    (h_indep : ∀ r, iIndepFun (fun j ω ↦ X r j ω) (P r))
    (hX : ∀ j : Fin (n + 1), TendstoInDistribution (fun r ↦ X r j) l X₀ P P₀)
    (Δ : Multiset Z → Z → ℝ)
    (hΔ : Continuous (fun z : Fin (n + 1) → Z ↦ conformalScore Δ z (Fin.last n)))
    (h_ne : ∀ i j : Fin (n + 1), i ≠ j →
      ∀ᵐ (z : Fin (n + 1) → Ω₀) ∂(Measure.pi fun _ : Fin (n + 1) ↦ P₀),
        conformalScore Δ (fun k ↦ X₀ (z k)) i ≠ conformalScore Δ (fun k ↦ X₀ (z k)) j)
    {αLevel : ℝ} (hα : αLevel ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto
      (fun r ↦ (P r).real
        {ω | X r (Fin.last n) ω ∈ conformalRegion Δ n αLevel (fun j : Fin n ↦ X r j.castSucc ω)})
      l
      (𝓝 (1 - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
  let P_pi : Measure (Fin (n + 1) → Ω₀) := Measure.pi fun _ : Fin (n + 1) ↦ P₀
  let W₀ : (Fin (n + 1) → Ω₀) → Fin (n + 1) → Z := fun z k ↦ X₀ (z k)
  have h_conv : TendstoInDistribution (fun r ω j ↦ X r j ω) l W₀ P P_pi :=
    PaperLib.MeasureTheory.TendstoInDistribution.pi_of_iIndepFun_pi h_indep hX
  have hW₀_exch : IsExchangeable W₀ P_pi := by
    rw [isExchangeable_iff]
    intro σ
    have h_comp : (fun z : Fin (n + 1) → Ω₀ ↦ fun j ↦ W₀ z (σ j)) =
        W₀ ∘ (fun z j ↦ z (σ j)) := rfl
    have h_perm_pres :
        MeasurePreserving (fun z : Fin (n + 1) → Ω₀ ↦ fun j ↦ z (σ j)) P_pi P_pi := by
      have h_equiv := (measurePreserving_piCongrLeft (fun _ : Fin (n + 1) ↦ P₀) σ).symm
      convert h_equiv using 1
      ext z j
      rfl
    rw [h_comp, ← AEMeasurable.map_map_of_aemeasurable
      (h_perm_pres.map_eq.symm ▸ h_conv.aemeasurable_limit)
      h_perm_pres.measurable.aemeasurable, h_perm_pres.map_eq]
  have h_cov := tendsto_conformalRegion_coverage_of_tendstoInDistribution
    h_conv hW₀_exch Δ hΔ h_ne hα
  exact h_cov.congr fun r ↦ rfl

/-- **Double-asymptotic nominal calibration**: for `αLevel : ℝ`, as calibration sample size
`n → atTop`, the tie-free limiting conformal coverage
`1 - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) / ((n + 1 : ℕ) : ℝ)` converges to `1 - αLevel`. -/
theorem tendsto_conformalCalibration_atTop (αLevel : ℝ) :
    Tendsto
      (fun n : ℕ ↦ 1 - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 - αLevel)) := by
  refine tendsto_const_nhds.sub ?_
  have h_lower :
      ∀ᶠ n : ℕ in atTop, αLevel - 1 / ((n + 1 : ℕ) : ℝ) ≤
        (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have h_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h_sub : ((n + 1 : ℕ) : ℝ) * αLevel - 1 < ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ :=
      Int.sub_one_lt_floor _
    have h_eq : αLevel - 1 / ((n + 1 : ℕ) : ℝ) =
        (((n + 1 : ℕ) : ℝ) * αLevel - 1) / ((n + 1 : ℕ) : ℝ) := by
      field_simp [h_pos.ne']
    rw [h_eq]
    exact div_le_div_of_nonneg_right h_sub.le h_pos.le
  have h_upper :
      ∀ᶠ n : ℕ in atTop,
        (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ αLevel := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have h_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h_le : (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * αLevel :=
      Int.floor_le _
    exact (div_le_iff₀ h_pos).mpr (by simpa [mul_comm] using h_le)
  have h_tends_lower :
      Tendsto (fun n : ℕ ↦ αLevel - 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 αLevel) := by
    have h_div : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using tendsto_const_nhds.sub h_div
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    h_tends_lower tendsto_const_nhds h_lower h_upper

end AsymptoticCoverage

/-! ### Finite-Sample and Asymptotic Sharpness Witnesses -/

section Witnesses

private noncomputable def twoPointOscillatingLaw (k : ℕ) : Measure ℝ :=
  if Even k then
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (((k + 1 : ℕ) : ℝ)⁻¹)
  else
    (3 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac (((k + 1 : ℕ) : ℝ)⁻¹)

private lemma isProbabilityMeasure_twoPointOscillatingLaw (k : ℕ) :
    IsProbabilityMeasure (twoPointOscillatingLaw k) := by
  refine ⟨?_⟩
  rw [twoPointOscillatingLaw]
  split_ifs
  · simp [smul_eq_mul, one_div, ENNReal.inv_two_add_inv_two]
  · simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    have h4 : (3 / 4 : ℝ≥0∞) + 1 / 4 = ((3 / 4 : ℝ≥0) + (1 / 4 : ℝ≥0) : ℝ≥0) := by
      push_cast; rfl
    rw [h4]
    norm_num

private lemma twoPointOscillatingLaw_singleton_zero (k : ℕ) :
    twoPointOscillatingLaw k {0} = if Even k then 1 / 2 else 3 / 4 := by
  have h_ne : ((k : ℝ) + 1)⁻¹ ≠ 0 := (inv_pos.mpr (by positivity)).ne'
  rw [twoPointOscillatingLaw]
  split_ifs <;> simp [smul_eq_mul, Pi.single_eq_of_ne h_ne]

private lemma twoPointOscillatingLaw_singleton_inv (k : ℕ) :
    twoPointOscillatingLaw k {((k + 1 : ℕ) : ℝ)⁻¹} = if Even k then 1 / 2 else 1 / 4 := by
  have h_ne : (0 : ℝ) ≠ ((k : ℝ) + 1)⁻¹ := (inv_pos.mpr (by positivity)).ne
  rw [twoPointOscillatingLaw]
  split_ifs <;> simp [smul_eq_mul, Pi.single_eq_of_ne h_ne]

/-- **Atomless i.i.d. witness**: for `Z = ℝ` with `Δ _ z := z` and independent `Unif(0, 1)`
observations, leave-one-out scores are almost surely pairwise distinct for every `n ≥ 1`,
and at `n = 1, α = 1 / 2` the finite-sample coverage equals `1 / 2`. -/
private theorem exists_iid_atomless_conformal_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → Fin 2 → ℝ) (Δ : Multiset ℝ → ℝ → ℝ),
      IsExchangeable X P ∧ AEMeasurable X P ∧
      (∀ i j : Fin 2, i ≠ j → ∀ᵐ ω ∂P, conformalScore Δ (X ω) i ≠ conformalScore Δ (X ω) j) ∧
      P.real {ω | X ω (Fin.last 1) ∈ conformalRegion Δ 1 (1 / 2) (X ω ∘ Fin.castSucc)} =
        1 / 2 := by
  let μ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let Ω := Fin 2 → ℝ
  let P : Measure Ω := Measure.pi fun _ : Fin 2 ↦ μ₀
  have hP : IsProbabilityMeasure P := inferInstance
  let X : Ω → Fin 2 → ℝ := fun ω i ↦ ω i
  let Δ : Multiset ℝ → ℝ → ℝ := fun _ z ↦ z
  have h_score : ∀ (ω : Fin 2 → ℝ) (i : Fin 2), conformalScore Δ (X ω) i = ω i :=
    fun _ _ ↦ by simp [conformalScore_def, Δ, X]
  have h_ne : ∀ i j : Fin 2, i ≠ j →
      ∀ᵐ ω ∂P, conformalScore Δ (X ω) i ≠ conformalScore Δ (X ω) j := by
    intro i j hij
    simp_rw [h_score]
    rw [ae_iff]
    simp only [Classical.not_not]
    have h_indep : IndepFun (fun ω : Fin 2 → ℝ ↦ ω i) (fun ω : Fin 2 → ℝ ↦ ω j) P :=
      (iIndepFun_pi (fun _ ↦ aemeasurable_id)).indepFun hij
    have h_law_i : HasLaw (fun ω : Fin 2 → ℝ ↦ ω i) μ₀ P :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ ↦ μ₀) i).map_eq⟩
    have h_law_j : HasLaw (fun ω : Fin 2 → ℝ ↦ ω j) μ₀ P :=
      ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval (fun _ ↦ μ₀) j).map_eq⟩
    have h_prod_map : P.map (fun ω : Fin 2 → ℝ ↦ (ω i, ω j)) = μ₀.prod μ₀ := by
      rw [h_indep.map_prod_eq_prod_map_map h_law_i.aemeasurable h_law_j.aemeasurable,
        h_law_i.map_eq, h_law_j.map_eq]
    have h_pre : {ω : Fin 2 → ℝ | ω i = ω j} =
        (fun ω : Fin 2 → ℝ ↦ (ω i, ω j)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
    have h_diag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [h_pre, ← Measure.map_apply (by fun_prop) h_diag_meas, h_prod_map,
      Measure.prod_apply h_diag_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.zero_apply]
    have h_sec : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      ext y; simp [eq_comm]
    rw [h_sec, TauCeti.Probability.uniformMeasure_apply]
    have hzero : volume (({x} : Set ℝ) ∩ Set.Ioc 0 1) = 0 :=
      measure_mono_null Set.inter_subset_left (measure_singleton x)
    rw [hzero, mul_zero]
  have hX_exch : IsExchangeable X P := by
    rw [isExchangeable_iff]
    intro σ
    have h_perm_pres : MeasurePreserving (fun ω : Fin 2 → ℝ ↦ fun j ↦ ω (σ j)) P P := by
      have h_equiv := (measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ μ₀) σ).symm
      convert h_equiv using 1
      ext z j
      rfl
    change Measure.map (fun ω : Fin 2 → ℝ ↦ fun j ↦ ω (σ j)) P = Measure.map id P
    rw [h_perm_pres.map_eq, Measure.map_id]
  have hΔ_meas : Measurable (fun z : Fin 2 → ℝ ↦ conformalScore Δ z (Fin.last 1)) := by
    have h_eq : (fun z : Fin 2 → ℝ ↦ conformalScore Δ z (Fin.last 1)) =
        fun z ↦ z (Fin.last 1) := by
      ext z; simp [conformalScore_def, Δ]
    rw [h_eq]
    exact measurable_pi_apply (Fin.last 1)
  have h_cov := conformalRegion_coverage_eq_of_ae_pairwise_ne hX_exch aemeasurable_id
    Δ hΔ_meas h_ne (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have h_floor : ⌊((1 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)⌋ = 1 := by norm_num
  have h_val : 1 - (⌊((1 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)⌋ : ℝ) / ((1 + 1 : ℕ) : ℝ) = 1 / 2 := by
    rw [h_floor]
    norm_num
  exact ⟨Ω, inferInstance, P, hP, X, Δ, hX_exch, aemeasurable_id, h_ne, h_cov.trans h_val⟩

/-- **Deterministic tied-limit sharpness witness**: with the continuous projection score
`Δ _ z := z` (`Continuous (fun z : Fin 3 → ℝ ↦ conformalScore Δ z (Fin.last 2))`), the
deterministic sequence `X k := ![0, 0, (k + 1)⁻¹]` converges weakly to the exchangeable limit
`X₀ := ![0, 0, 0]`, yet conformal coverage at `n = 2, α = 2 / 3` equals `0` for every finite `k`
whereas coverage at the tied limit `X₀` equals `1`. -/
theorem exists_deterministic_tied_limit_conformal_counterexample :
    ∃ (X : ℕ → Unit → Fin 3 → ℝ) (X₀ : Unit → Fin 3 → ℝ) (Δ : Multiset ℝ → ℝ → ℝ),
      TendstoInDistribution X atTop X₀
        (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) ∧
      IsExchangeable X₀ (Measure.dirac ()) ∧
      Continuous (fun z : Fin 3 → ℝ ↦ conformalScore Δ z (Fin.last 2)) ∧
      (∀ k : ℕ, (Measure.dirac ()).real
        {ω | X k ω (Fin.last 2) ∈ conformalRegion Δ 2 (2 / 3) (X k ω ∘ Fin.castSucc)} = 0) ∧
      (Measure.dirac ()).real
        {ω | X₀ ω (Fin.last 2) ∈ conformalRegion Δ 2 (2 / 3) (X₀ ω ∘ Fin.castSucc)} = 1 := by
  let X : ℕ → Unit → Fin 3 → ℝ := fun k _ ↦ ![0, 0, ((k + 1 : ℕ) : ℝ)⁻¹]
  let X₀ : Unit → Fin 3 → ℝ := fun _ _ ↦ 0
  let Δ : Multiset ℝ → ℝ → ℝ := fun _ z ↦ z
  have h_tends_pt : Tendsto (fun k : ℕ ↦ (![0, 0, ((k + 1 : ℕ) : ℝ)⁻¹] : Fin 3 → ℝ))
      atTop (𝓝 (X₀ ())) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · simpa [X₀] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have h_conv : TendstoInDistribution X atTop X₀ (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) :=
    tendstoInDistribution_of_ae_tendsto (fun _ ↦ measurable_const.aemeasurable)
      measurable_const.aemeasurable (Eventually.of_forall fun _ ↦ h_tends_pt)
  have hX₀_exch : IsExchangeable X₀ (Measure.dirac ()) := isExchangeable_const 0 _
  have hΔ_cont : Continuous (fun z : Fin 3 → ℝ ↦ conformalScore Δ z (Fin.last 2)) :=
    (continuous_apply (Fin.last 2)).congr fun z ↦ by simp [conformalScore_def, Δ]
  refine ⟨X, X₀, Δ, h_conv, hX₀_exch, hΔ_cont, fun k ↦ ?_, ?_⟩
  · have h_nmem : X k () (Fin.last 2) ∉
        conformalRegion Δ 2 (2 / 3) (X k () ∘ Fin.castSucc) := by
      rw [mem_conformalRegion_iff_mem_rankTailGeSet, mem_rankTailGeSet_iff]
      have h_floor : ⌊((2 + 1 : ℕ) : ℝ) * (2 / 3 : ℝ)⌋ = 2 := by norm_num
      have h_score_k : ∀ j : Fin 3, conformalScore Δ (X k ()) j = X k () j :=
        fun j ↦ by simp [conformalScore_def, Δ]
      have h_lt : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ :=
        inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
      have h_filter : (Finset.univ.filter fun i : Fin 3 ↦
          conformalScore Δ (X k ()) (Fin.last 2) ≤ conformalScore Δ (X k ()) i) =
          {Fin.last 2} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, h_score_k]
        fin_cases i <;> dsimp only
        · exact iff_of_false (not_le_of_gt h_lt) (by decide)
        · exact iff_of_false (not_le_of_gt h_lt) (by decide)
        · exact iff_of_true le_rfl rfl
      rw [h_floor, h_filter, Finset.card_singleton]
      norm_num
    have h_empty : {ω : Unit | X k ω (Fin.last 2) ∈
        conformalRegion Δ 2 (2 / 3) (X k ω ∘ Fin.castSucc)} = ∅ := by
      ext ⟨⟩
      exact iff_of_false h_nmem id
    rw [h_empty, measureReal_empty]
  · have h_mem : X₀ () (Fin.last 2) ∈ conformalRegion Δ 2 (2 / 3) (X₀ () ∘ Fin.castSucc) := by
      rw [mem_conformalRegion_iff_mem_rankTailGeSet, mem_rankTailGeSet_iff]
      have h_floor : ⌊((2 + 1 : ℕ) : ℝ) * (2 / 3 : ℝ)⌋ = 2 := by norm_num
      have h_filter : (Finset.univ.filter fun i : Fin 3 ↦
          conformalScore Δ (X₀ ()) (Fin.last 2) ≤ conformalScore Δ (X₀ ()) i) =
          Finset.univ := by
        ext i
        fin_cases i <;> simp [conformalScore_def, Δ, X₀]
      rw [h_floor, h_filter, Finset.card_fin]
      norm_num
    have h_univ : {ω : Unit | X₀ ω (Fin.last 2) ∈
        conformalRegion Δ 2 (2 / 3) (X₀ ω ∘ Fin.castSucc)} = Set.univ := by
      ext ⟨⟩
      exact iff_of_true h_mem trivial
    rw [h_univ, probReal_univ]

/-- **Oscillating i.i.d. witness at a tied weak limit**: for `Z_k,0, Z_k,1, Z_k,2` independent with
law `P_k := (1 - q_k) δ_0 + q_k δ_{1/(k+1)}` (`q_{2r} = 1/2`, `q_{2r+1} = 1/4`),
`(Z_k,0, Z_k,1, Z_k,2)` converges weakly to `(0, 0, 0)`, yet conformal coverage at
`n = 2, α = 2 / 3` equals `5 / 8` for even `k` and `49 / 64` for odd `k` (hence fails to converge
as `k → ∞`). -/
private theorem exists_iid_tied_limit_nonconvergent_conformal_witness :
    ∃ (P : ℕ → Measure (Fin 3 → ℝ)) (_ : ∀ k, IsProbabilityMeasure (P k))
      (Δ : Multiset ℝ → ℝ → ℝ),
      (∀ k : ℕ, iIndepFun (fun i (z : Fin 3 → ℝ) ↦ z i) (P k)) ∧
      (∀ (k : ℕ) (i j : Fin 3),
        IdentDistrib (fun z : Fin 3 → ℝ ↦ z i) (fun z : Fin 3 → ℝ ↦ z j) (P k) (P k)) ∧
      TendstoInDistribution (fun _ (z : Fin 3 → ℝ) ↦ z) atTop
        (fun _ : Unit ↦ (![0, 0, 0] : Fin 3 → ℝ)) P (Measure.dirac ()) ∧
      (∀ k : ℕ, Even k →
        (P k).real {z | z (Fin.last 2) ∈ conformalRegion Δ 2 (2 / 3) (z ∘ Fin.castSucc)} =
          5 / 8) ∧
      (∀ k : ℕ, Odd k →
        (P k).real {z | z (Fin.last 2) ∈ conformalRegion Δ 2 (2 / 3) (z ∘ Fin.castSucc)} =
          49 / 64) := by
  have : ∀ k, IsProbabilityMeasure (twoPointOscillatingLaw k) :=
    isProbabilityMeasure_twoPointOscillatingLaw
  let P : ℕ → Measure (Fin 3 → ℝ) := fun k ↦ Measure.pi fun _ : Fin 3 ↦ twoPointOscillatingLaw k
  have hP_prob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ inferInstance
  have hP_indep : ∀ k : ℕ, iIndepFun (fun i (z : Fin 3 → ℝ) ↦ z i) (P k) := fun k ↦
    iIndepFun_pi (μ := fun _ : Fin 3 ↦ twoPointOscillatingLaw k) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ measurable_id.aemeasurable
  have hP_ident : ∀ (k : ℕ) (i j : Fin 3),
      IdentDistrib (fun z : Fin 3 → ℝ ↦ z i) (fun z : Fin 3 → ℝ ↦ z j) (P k) (P k) :=
    fun k i j ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply j).aemeasurable, by
      rw [(measurePreserving_eval (fun _ : Fin 3 ↦ twoPointOscillatingLaw k) i).map_eq,
        (measurePreserving_eval (fun _ : Fin 3 ↦ twoPointOscillatingLaw k) j).map_eq]⟩
  let Δ : Multiset ℝ → ℝ → ℝ := fun _ z ↦ z
  have h_ae_support : ∀ k : ℕ, ∀ᵐ z ∂P k, z ∈ Set.univ.pi fun _ : Fin 3 ↦
      ({0, ((k + 1 : ℕ) : ℝ)⁻¹} : Set ℝ) := by
    intro k
    rw [ae_iff]
    have h_null_coord : ∀ j : Fin 3,
        P k {z : Fin 3 → ℝ | z j ∉ ({0, ((k + 1 : ℕ) : ℝ)⁻¹} : Set ℝ)} = 0 := by
      intro j
      have h_pres := measurePreserving_eval (fun _ : Fin 3 ↦ twoPointOscillatingLaw k) j
      have h_meas_c : MeasurableSet ({0, ((k + 1 : ℕ) : ℝ)⁻¹} : Set ℝ)ᶜ :=
        (MeasurableSet.insert (measurableSet_singleton (((k + 1 : ℕ) : ℝ)⁻¹)) (0 : ℝ)).compl
      have h_pre : {z : Fin 3 → ℝ | z j ∉ ({0, ((k + 1 : ℕ) : ℝ)⁻¹} : Set ℝ)} =
          (fun z : Fin 3 → ℝ ↦ z j) ⁻¹' ({0, ((k + 1 : ℕ) : ℝ)⁻¹} : Set ℝ)ᶜ := rfl
      rw [h_pre, ← Measure.map_apply (measurable_pi_apply j) h_meas_c, h_pres.map_eq,
        twoPointOscillatingLaw]
      split_ifs <;> simp
    have h_sub : {z : Fin 3 → ℝ | z ∉ Set.univ.pi fun _ : Fin 3 ↦
        ({0, ((k + 1 : ℕ) : ℝ)⁻¹} : Set ℝ)} ⊆
        ({z : Fin 3 → ℝ | z 0 ∉ ({0, ((k + 1 : ℕ) : ℝ)⁻¹} : Set ℝ)} ∪
          {z : Fin 3 → ℝ | z 1 ∉ ({0, ((k + 1 : ℕ) : ℝ)⁻¹} : Set ℝ)}) ∪
          {z : Fin 3 → ℝ | z 2 ∉ ({0, ((k + 1 : ℕ) : ℝ)⁻¹} : Set ℝ)} := by
      intro z hz
      rw [Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_succ, Fin.forall_fin_two] at hz
      simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hz
      rw [Set.mem_union, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      tauto
    exact measure_mono_null h_sub
      (measure_union_null (measure_union_null (h_null_coord 0) (h_null_coord 1)) (h_null_coord 2))
  have h_conv_pi :
      TendstoInDistribution (fun _ (z : Fin 3 → ℝ) ↦ z) atTop
        (fun _ : Unit ↦ (![0, 0, 0] : Fin 3 → ℝ)) P (Measure.dirac ()) := by
    change TendstoInDistribution (fun _ ↦ id) atTop
      (fun _ : Unit ↦ (![0, 0, 0] : Fin 3 → ℝ)) P (Measure.dirac ())
    rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun _ ↦ aemeasurable_id) measurable_const.aemeasurable]
    intro f
    have h_int_dirac : (∫ _ : Unit, f (![0, 0, 0] : Fin 3 → ℝ) ∂Measure.dirac ()) =
        f (![0, 0, 0] : Fin 3 → ℝ) := by simp
    rw [h_int_dirac, Metric.tendsto_nhds]
    intro ε hε
    have hf_cont : ContinuousAt f (![0, 0, 0] : Fin 3 → ℝ) := f.continuous.continuousAt
    rw [Metric.continuousAt_iff] at hf_cont
    obtain ⟨δ, hδ, hδ_lt⟩ := hf_cont (ε / 2) (half_pos hε)
    obtain ⟨K, hK⟩ := exists_nat_gt δ⁻¹
    filter_upwards [eventually_ge_atTop K] with k hk
    have hk_small : ((k + 1 : ℕ) : ℝ)⁻¹ < δ := by
      have hk_real : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have hk_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
      exact inv_lt_of_inv_lt₀ hδ (by linarith)
    have hf_int : Integrable f (P k) :=
      (integrable_const (‖f‖)).mono' f.continuous.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ f.norm_coe_le_norm z)
    have h_ae_le : ∀ᵐ z ∂P k, ‖f z - f (![0, 0, 0] : Fin 3 → ℝ)‖ ≤ ε / 2 := by
      filter_upwards [h_ae_support k] with z hz
      rw [Set.mem_univ_pi] at hz
      have h_dist : dist z (![0, 0, 0] : Fin 3 → ℝ) < δ := by
        rw [dist_pi_lt_iff hδ]
        intro i
        have h0_i : (![0, 0, 0] : Fin 3 → ℝ) i = 0 := by fin_cases i <;> rfl
        rw [h0_i]
        rcases hz i with hzi | hzi
        · simpa [hzi] using hδ
        · rw [hzi, Real.dist_eq, sub_zero,
            abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k)))]
          exact hk_small
      exact (Real.dist_eq (f z) (f (![0, 0, 0] : Fin 3 → ℝ)) ▸ hδ_lt h_dist).le
    have h_const_int : (∫ _ : Fin 3 → ℝ, f (![0, 0, 0] : Fin 3 → ℝ) ∂P k) =
        f (![0, 0, 0] : Fin 3 → ℝ) := by simp
    dsimp only [id_eq]
    rw [dist_eq_norm, ← h_const_int, ← integral_sub hf_int (integrable_const _)]
    calc ‖(∫ z, (f z - f (![0, 0, 0] : Fin 3 → ℝ)) ∂P k)‖
        ≤ ∫ z, ‖f z - f (![0, 0, 0] : Fin 3 → ℝ)‖ ∂P k := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Fin 3 → ℝ, (ε / 2) ∂P k :=
          integral_mono_ae (hf_int.sub (integrable_const _)).norm (integrable_const _) h_ae_le
      _ = ε / 2 := by simp
      _ < ε := half_lt_self hε
  have h_cov_formula : ∀ k : ℕ,
      (P k).real {z | z (Fin.last 2) ∈ conformalRegion Δ 2 (2 / 3) (z ∘ Fin.castSucc)} =
        if Even k then 5 / 8 else 49 / 64 := by
    intro k
    have h_event_eq :
        {z : Fin 3 → ℝ | z (Fin.last 2) ∈ conformalRegion Δ 2 (2 / 3) (z ∘ Fin.castSucc)} =
        {z : Fin 3 → ℝ | z 2 ≤ z 0 ∧ z 2 ≤ z 1} := by
      ext z
      simp only [Set.mem_ofPred_eq, mem_conformalRegion_iff_mem_rankTailGeSet,
        mem_rankTailGeSet_iff]
      have h_floor : ⌊((2 + 1 : ℕ) : ℝ) * (2 / 3 : ℝ)⌋ = 2 := by norm_num
      rw [h_floor]
      have h_score : ∀ i : Fin 3, conformalScore Δ z i = z i :=
        fun i ↦ by simp [conformalScore_def, Δ]
      simp_rw [h_score]
      have h_last : (Fin.last 2 : Fin 3) = 2 := rfl
      rw [h_last]
      have h_univ_eq : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      rw [h_univ_eq]
      by_cases h0 : z 2 ≤ z 0 <;> by_cases h1 : z 2 ≤ z 1
      · have h_f : (({0, 1, 2} : Finset (Fin 3)).filter fun i ↦ z 2 ≤ z i) = {0, 1, 2} := by
          ext i; fin_cases i <;> simp [h0, h1]
        have h_card : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
        rw [h_f, h_card]
        exact iff_of_true (by norm_num) ⟨h0, h1⟩
      · have h_f : (({0, 1, 2} : Finset (Fin 3)).filter fun i ↦ z 2 ≤ z i) = {0, 2} := by
          ext i; fin_cases i <;> simp [h0, h1]
        have h_card : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
        rw [h_f, h_card]
        exact iff_of_false (by norm_num) (fun h ↦ h1 h.2)
      · have h_f : (({0, 1, 2} : Finset (Fin 3)).filter fun i ↦ z 2 ≤ z i) = {1, 2} := by
          ext i; fin_cases i <;> simp [h0, h1]
        have h_card : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
        rw [h_f, h_card]
        exact iff_of_false (by norm_num) (fun h ↦ h0 h.1)
      · have h_f : (({0, 1, 2} : Finset (Fin 3)).filter fun i ↦ z 2 ≤ z i) = {2} := by
          ext i; fin_cases i <;> simp [h0, h1]
        rw [h_f, Finset.card_singleton]
        exact iff_of_false (by norm_num) (fun h ↦ h0 h.1)
    let A₀ : Set (Fin 3 → ℝ) :=
      Set.univ.pi fun i : Fin 3 ↦ if i = 2 then ({0} : Set ℝ) else Set.univ
    let A₁ : Set (Fin 3 → ℝ) :=
      Set.univ.pi fun _ : Fin 3 ↦ ({((k + 1 : ℕ) : ℝ)⁻¹} : Set ℝ)
    have h_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
    have h_same_set : {z : Fin 3 → ℝ | z 2 ≤ z 0 ∧ z 2 ≤ z 1} =ᵐ[P k] (A₀ ∪ A₁) := by
      filter_upwards [h_ae_support k] with z hz
      rw [Set.mem_univ_pi, Fin.forall_fin_succ, Fin.forall_fin_two] at hz
      simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      have h_mem_union : z ∈ A₀ ∪ A₁ ↔ z 2 = 0 ∨ (z 0 = ((k + 1 : ℕ) : ℝ)⁻¹ ∧
          z 1 = ((k + 1 : ℕ) : ℝ)⁻¹ ∧ z 2 = ((k + 1 : ℕ) : ℝ)⁻¹) := by
        simp only [A₀, A₁, Set.mem_union, Set.mem_univ_pi, Fin.forall_fin_succ, Fin.forall_fin_zero,
          Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, (by decide : (0 : Fin 3) ≠ 2),
          (by decide : (1 : Fin 3) ≠ 2), ↓reduceIte, Set.mem_singleton_iff, Set.mem_univ,
          true_and, and_true]
      change z 2 ≤ z 0 ∧ z 2 ≤ z 1 ↔ z ∈ A₀ ∪ A₁
      rw [h_mem_union]
      rcases hz.1 with h0 | h0 <;> rcases hz.2.1 with h1 | h1 <;> rcases hz.2.2 with h2 | h2 <;>
        rw [h0, h1, h2]
      · exact iff_of_true ⟨le_rfl, le_rfl⟩ (Or.inl rfl)
      · exact iff_of_false (fun h ↦ not_lt_of_ge h.1 h_pos)
          (fun h ↦ h.elim (fun hh ↦ h_pos.ne' hh) (fun hh ↦ h_pos.ne hh.1))
      · exact iff_of_true ⟨le_rfl, h_pos.le⟩ (Or.inl rfl)
      · exact iff_of_false (fun h ↦ not_lt_of_ge h.1 h_pos)
          (fun h ↦ h.elim (fun hh ↦ h_pos.ne' hh) (fun hh ↦ h_pos.ne hh.1))
      · exact iff_of_true ⟨h_pos.le, le_rfl⟩ (Or.inl rfl)
      · exact iff_of_false (fun h ↦ not_lt_of_ge h.2 h_pos)
          (fun h ↦ h.elim (fun hh ↦ h_pos.ne' hh) (fun hh ↦ h_pos.ne hh.2.1))
      · exact iff_of_true ⟨h_pos.le, h_pos.le⟩ (Or.inl rfl)
      · exact iff_of_true ⟨le_rfl, le_rfl⟩ (Or.inr ⟨rfl, rfl, rfl⟩)
    have h_disj : Disjoint A₀ A₁ := by
      rw [Set.disjoint_left]
      intro z hz₀ hz₁
      have h2₀ : z 2 = 0 := by simpa [A₀] using hz₀ 2 (Set.mem_univ 2)
      have h2₁ : z 2 = ((k + 1 : ℕ) : ℝ)⁻¹ := by simpa [A₁] using hz₁ 2 (Set.mem_univ 2)
      exact h_pos.ne (h2₀.symm.trans h2₁)
    have h_meas₁ : MeasurableSet A₁ :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
    rw [h_event_eq, measureReal_congr h_same_set, measureReal_union h_disj h_meas₁]
    simp only [A₀, A₁, P, Measure.real, Measure.pi_pi, Fin.prod_univ_three, Fin.isValue,
      (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2), ↓reduceIte, measure_univ,
      one_mul]
    rw [twoPointOscillatingLaw_singleton_zero, twoPointOscillatingLaw_singleton_inv]
    split_ifs <;> norm_num
  exact ⟨P, hP_prob, Δ, hP_indep, hP_ident, h_conv_pi,
    fun k hk ↦ (h_cov_formula k).trans (by simp [hk]),
    fun k hk ↦ (h_cov_formula k).trans (by simp [Nat.not_even_iff_odd.mpr hk])⟩

end Witnesses

end PaperLib.ProbabilityTheory
