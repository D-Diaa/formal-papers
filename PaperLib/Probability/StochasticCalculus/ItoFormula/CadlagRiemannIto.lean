module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.AccumulatedEnergy
import TauCeti.Probability.Process.Progressive

/-!
# Càdlàg Left Riemann–Itô, Lebesgue–Stieltjes, and Quadratic-Variation Convergence

Riemann–Itô, Lebesgue–Stieltjes, and pathwise quadratic-variation approximation theorems for
càdlàg adapted integrands on raw filtrations `ℱ` (without right-continuity or null-completion
hypotheses):

1. **Predictable left-sample equality & running bounds**:
   `ProbabilityTheory.predictableLeftSample_eq_leftLimProcess_of_isCadlag`,
   `ProbabilityTheory.exists_abs_le_leftLim_on_Ioc_of_isCadlag`, and
   `ProbabilityTheory.locallyBrownianIntegrable_leftLimProcess_mul`.
2. **Left Riemann–Itô convergence in `P`-probability for càdlàg integrands**:
   `TauCeti.Probability.IsFilteredPreBrownianReal`
   `.tendstoInMeasure_leftItoSum_localItoIntegral_of_isCadlag`.
3. **Pathwise Riemann-sum and quadratic-variation convergence for càdlàg integrands**:
   `ProbabilityTheory.tendsto_sum_mul_integral_Ioc_of_cadlag` and
   `ProbabilityTheory.tendsto_quadVar_cadlag_densityStieltjes`.

## Main declarations

* `ProbabilityTheory.predictableLeftSample_eq_leftLimProcess_of_isCadlag`
* `ProbabilityTheory.exists_abs_le_leftLim_on_Ioc_of_isCadlag`
* `ProbabilityTheory.locallyBrownianIntegrable_leftLimProcess_mul`
* `TauCeti.Probability.IsFilteredPreBrownianReal`
  `.tendstoInMeasure_leftItoSum_localItoIntegral_of_isCadlag`
* `ProbabilityTheory.tendsto_sum_mul_integral_Ioc_of_cadlag`
* `ProbabilityTheory.tendsto_quadVar_cadlag_densityStieltjes`

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance
open TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Càdlàg Left-Endpoint Integrability and Riemann–Itô Convergence -/

section CadlagRiemannIto

/-- On any càdlàg sample path `s ↦ H s ω` into a `T2Space`, `predictableLeftSample H s ω`
coincides identically with `leftLimProcess H s ω` for all `s : ℝ≥0`. -/
theorem ProbabilityTheory.predictableLeftSample_eq_leftLimProcess_of_isCadlag
    {Ω E : Type*} [TopologicalSpace E] [T2Space E] [Nonempty E]
    {H : ℝ≥0 → Ω → E} {ω : Ω} (hc : IsCadlag (fun s ↦ H s ω)) (s : ℝ≥0) :
    predictableLeftSample H s ω = leftLimProcess H s ω := by
  rw [predictableLeftSample_apply, leftLimProcess_apply]
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs
  · rw [show (0 : ℝ≥0) = ⊥ from rfl, leftLim_eq_of_isBot isBot_bot]
    exact (tendsto_const_nhds.congr fun _ ↦ by simp).limUnder_eq
  · have hlt (n : ℕ) : ((⌈s * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1) < s :=
      (div_lt_iff₀ (by positivity : (0 : ℝ≥0) < n + 1)).mpr
        ((Nat.ceil_eq_iff (Nat.ceil_pos.mpr (mul_pos hs (by positivity))).ne').mp rfl).1
    have hge (n : ℕ) : (s : ℝ) - 1 / ((n : ℝ) + 1) ≤
        ((((⌈s * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1) : ℝ≥0) : ℝ) := by
      have hc1 : 1 ≤ ⌈s * (n + 1)⌉₊ := Nat.one_le_ceil_iff.mpr (mul_pos hs (by positivity))
      have hle : (s : ℝ) * ((n : ℝ) + 1) ≤ (⌈s * (n + 1)⌉₊ : ℝ) := by
        exact_mod_cast ((Nat.ceil_eq_iff (by omega : ⌈s * (n + 1)⌉₊ ≠ 0)).mp rfl).2
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_natCast,
        NNReal.coe_one, Nat.cast_sub hc1, Nat.cast_one, sub_div, sub_le_sub_iff_right]
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr hle
    have hlo : Tendsto (fun n : ℕ ↦ (s : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (s : ℝ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ((hc.tendsto_nhdsLT_leftLim s).comp (tendsto_nhdsWithin_iff.mpr
      ⟨NNReal.tendsto_coe.mp (tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
        hge fun n ↦ (NNReal.coe_lt_coe.mpr (hlt n)).le), .of_forall hlt⟩)).limUnder_eq

/-- Uniform bound for a càdlàg path `f : ℝ≥0 → ℝ` and its left limits on `[0, T]` and
`(0, T]`. -/
theorem ProbabilityTheory.exists_abs_le_leftLim_on_Ioc_of_isCadlag {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (T : ℝ≥0) : ∃ M : ℝ, 0 ≤ M ∧ (∀ t ∈ Icc 0 T, |f t| ≤ M) ∧
      (∀ t ∈ Set.Ioc 0 T, |Function.leftLim f t| ≤ M) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_on_Icc_of_isCadlag hf T
  refine ⟨M, hM0, hM, fun t ht ↦ ?_⟩
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht.1⟩
  exact le_of_tendsto (hf.tendsto_nhdsLT_leftLim t).abs (eventually_nhdsWithin_iff.mpr
    (eventually_of_mem (Ioi_mem_nhds ht.1) fun s hs0 hst ↦ hM s ⟨hs0.le, hst.le.trans ht.2⟩))

/-- Multiplying `σ ∈ LocallyBrownianIntegrable ℱ P` by `leftLimProcess H` preserves
`LocallyBrownianIntegrable ℱ P` on the raw filtration `ℱ`. -/
theorem ProbabilityTheory.locallyBrownianIntegrable_leftLimProcess_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H σ : ℝ≥0 → Ω → ℝ} (hH_sa : StronglyAdapted ℱ H)
    (hH_cad : ∀ ω, IsCadlag (fun t ↦ H t ω)) (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ leftLimProcess H s ω * σ s ω) := by
  have hprod := (hH_sa.isStronglyPredictable_leftLimProcess_of_isCadlag hH_cad).mul
    hσ.isStronglyPredictable
  refine ⟨hprod, hσ.ae_memLp.mono fun ω hmem T ↦ ?_⟩
  obtain ⟨M, hM0, -, hMll⟩ := exists_abs_le_leftLim_on_Ioc_of_isCadlag (hH_cad ω) T
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hmem' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Set.Ioc 0 T)) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hmem T
  exact (hmem'.const_mul M).mono (((hprod.mono ℱ.predictable_le_prod).measurable.comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_right (hMll s hs) (abs_nonneg _))

private lemma exists_unique_grid_cell_cadlag {N : ℕ} {π : Fin (N + 1) → ℝ≥0} {T : ℝ≥0}
    (hπ : IsGridPartition T π) {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T) :
    ∃! i : Fin N, s ∈ Set.Ioc (π i.castSucc) (π i.succ) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin N, s ∈ Set.Ioc (π i.castSucc) (π i.succ) := by
    by_contra! hnone
    have hlt : ∀ j : Fin (N + 1), π j < s := Fin.induction
      (by simpa [hπ.zero_eq] using hs.1) (fun i ih ↦ lt_of_not_ge fun hge ↦ hnone i ⟨ih, hge⟩)
    exact not_lt_of_ge hs.2 (by simpa [hπ.last_eq] using hlt (Fin.last N))
  refine ⟨i₀, hi₀, fun i hi ↦ by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hi.2.trans (hπ.monotone (Fin.succ_le_castSucc_iff.mpr h))).not_gt hi₀.1
  · exact (hi₀.2.trans (hπ.monotone (Fin.succ_le_castSucc_iff.mpr h))).not_gt hi.1

private lemma cell_endpoints_tendsto_nnreal {T : ℝ≥0} {N : ℕ → ℕ}
    {π : ∀ k, Fin (N k + 1) → ℝ≥0} (hπ : ∀ k, IsGridPartition T (π k))
    (hmesh : Tendsto (fun k ↦ (partitionMesh (π k) : ℝ)) atTop (𝓝 0))
    {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T) :
    let pick := fun k ↦ (exists_unique_grid_cell_cadlag (hπ k) hs).choose
    Tendsto (fun k ↦ π k (pick k).castSucc) atTop (𝓝[<] s) ∧
      Tendsto (fun k ↦ π k (pick k).succ) atTop (𝓝[≥] s) := by
  let pick k := (exists_unique_grid_cell_cadlag (hπ k) hs).choose
  have hc k := (exists_unique_grid_cell_cadlag (hπ k) hs).choose_spec.1
  have hle k := coe_sub_coe_le_partitionMesh (hπ k).monotone (pick k)
  exact ⟨tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hmesh)
        tendsto_const_nhds (fun k ↦ by linarith [hle k, NNReal.coe_le_coe.mpr (hc k).2])
        (fun k ↦ NNReal.coe_le_coe.mpr (hc k).1.le)), .of_forall fun k ↦ (hc k).1⟩,
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hmesh)
        (fun k ↦ NNReal.coe_le_coe.mpr (hc k).2)
        (fun k ↦ by linarith [hle k, NNReal.coe_lt_coe.mpr (hc k).1])),
      .of_forall fun k ↦ (hc k).2⟩⟩

private lemma leftLimProcess_abs_le_of_bdd {Ω : Type*} {H : ℝ≥0 → Ω → ℝ}
    (hH_cad : ∀ ω, IsCadlag (fun t ↦ H t ω)) {K : ℝ} (hH_bdd : ∀ t ω, |H t ω| ≤ K)
    (s : ℝ≥0) (ω : Ω) : |leftLimProcess H s ω| ≤ K := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs
  · rw [show (0 : ℝ≥0) = ⊥ from rfl, leftLimProcess_bot]; exact hH_bdd 0 ω
  · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
    exact le_of_tendsto ((hH_cad ω).tendsto_nhdsLT_leftLim s).abs (.of_forall fun u ↦ hH_bdd u ω)

private lemma tendsto_eLpNorm_leftItoSum_itoIntegral_of_isCadlag
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H σ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH_sa : StronglyAdapted ℱ H) (hH_cad : ∀ ω, IsCadlag (fun t ↦ H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hH_bdd : ∀ t ω, |H t ω| ≤ K) (hσ : BrownianIntegrable ℱ P σ)
    (hHσ : BrownianIntegrable ℱ P (fun t ω ↦ leftLimProcess H t ω * σ t ω))
    {T : ℝ≥0} {N : ℕ → ℕ} {π : ∀ n, Fin (N n + 1) → ℝ≥0} (hπ : ∀ n, IsGridPartition T (π n))
    (hmesh : Tendsto (fun n ↦ (partitionMesh (π n) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ leftItoSum (fun s ↦ H s ω)
      (fun s ↦ hW.itoIntegral σ s ω) (π n) -
        hW.itoIntegral (fun s ω' ↦ leftLimProcess H s ω' * σ s ω') T ω) 2 P) atTop (𝓝 0) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let step n s ω : ℝ := ∑ i : Fin (N n),
    (Set.Ioc (π n i.castSucc) (π n i.succ)).indicator (fun _ ↦ H (π n i.castSucc) ω) s
  let G n s ω : ℝ := step n s ω * σ s ω
  have hstep_pred n : IsStronglyPredictable ℱ (step n) := by
    let τ k := if h : k < N n + 1 then π n ⟨k, h⟩ else T
    rw [show step n = simpleHolding τ (N n) (fun k ω ↦ H (τ k) ω) by
      ext s ω; rw [simpleHolding_def, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [τ, dite_eq_left (Nat.lt_succ_of_lt i.isLt),
          dite_eq_left (Nat.succ_lt_succ i.isLt)]; rfl]
    exact isStronglyPredictable_simpleHolding fun j _ ↦ hH_sa (τ j)
  have hstep_bdd n s ω : |step n s ω| ≤ K := by
    dsimp only [step]; by_cases hs : s ∈ Set.Ioc 0 T
    · obtain ⟨i₀, hi₀, hu⟩ := exists_unique_grid_cell_cadlag (hπ n) hs
      rw [Finset.sum_eq_single i₀ (fun i _ h ↦ indicator_of_notMem (fun hi ↦ h (hu i hi)) _)
        (fun h ↦ absurd (Finset.mem_univ i₀) h), indicator_of_mem hi₀]; exact hH_bdd _ ω
    · rw [Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun (hi : s ∈ Set.Ioc _ _) ↦
        hs ⟨zero_le.trans_lt hi.1, hi.2.trans ((hπ n).mem_Icc _).2⟩) _, abs_zero]; exact hK
  have hG_bi n : BrownianIntegrable ℱ P (G n) :=
    ⟨(hstep_pred n).mul hσ.isStronglyPredictable, fun S ↦ ((hσ.memLp S).const_mul K).mono
      (((hstep_pred n).mul hσ.isStronglyPredictable).mono
        ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ by
        change |step n p.1 p.2 * σ p.1 p.2| ≤ |K * σ p.1 p.2|
        rw [abs_mul, abs_mul, abs_of_nonneg hK]
        exact mul_le_mul_of_nonneg_right (hstep_bdd n p.1 p.2) (abs_nonneg _))⟩
  have hG_sum_ae n : hW.itoIntegral (G n) T =ᵐ[P] fun ω ↦
      leftItoSum (fun s ↦ H s ω) (fun s ↦ hW.itoIntegral σ s ω) (π n) := by
    let term (i : Fin (N n)) (s : ℝ≥0) (ω : Ω) : ℝ :=
      (Set.Ioc (π n i.castSucc) (π n i.succ)).indicator (fun _ ↦ H (π n i.castSucc) ω * σ s ω) s
    have htb (i : Fin (N n)) := brownianIntegrable_indicator_Ioc_mul (u := π n i.castSucc)
      (π n i.succ) (hH_sa _) hK (hH_bdd _) hσ
    have hG_eq : G n = fun s ω ↦ ∑ i : Fin (N n), term i s ω := by
      ext s ω; dsimp only [G, step, term]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : s ∈ Set.Ioc (π n i.castSucc) (π n i.succ) <;> simp [h]
    have hfin (s : Finset (Fin (N n))) : BrownianIntegrable ℱ P (fun u ω ↦ ∑ i ∈ s, term i u ω) ∧
        hW.itoIntegral (fun u ω ↦ ∑ i ∈ s, term i u ω) T =ᵐ[P]
          fun ω ↦ ∑ i ∈ s, hW.itoIntegral (term i) T ω := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          ⟨(brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩,
            (hW.itoIntegral_zero_indist hc).ae_eq_eval T⟩
      | insert a s ha ih =>
        rw [show (fun u ω ↦ ∑ i ∈ insert a s, term i u ω) = term a + fun u ω ↦ ∑ i ∈ s, term i u ω
          by ext u ω; simp [Finset.sum_insert ha]]; refine ⟨(htb a).add ih.1, ?_⟩
        filter_upwards [(hW.itoIntegral_add_indist hc (htb a) ih.1).ae_eq_eval T, ih.2]
          with ω h1 h2; dsimp only [Pi.add_apply] at h1; rw [h1, h2, Finset.sum_insert ha]
    filter_upwards [hG_eq ▸ (hfin Finset.univ).2, ae_all_iff.mpr fun i ↦
        hW.itoIntegral_indicator_Ioc_mul_ae_eq hc ((hπ n).monotone (Fin.castSucc_le_succ i))
          ((hπ n).mem_Icc i.succ).2 (hH_sa _) hK (hH_bdd _) hσ] with ω h1 h2
    rw [h1, leftItoSum_def]; exact Finset.sum_congr rfl fun i _ ↦ h2 i
  have hiso n : eLpNorm (fun ω ↦ leftItoSum (fun s ↦ H s ω) (fun s ↦ hW.itoIntegral σ s ω) (π n) -
      hW.itoIntegral (fun s ω' ↦ leftLimProcess H s ω' * σ s ω') T ω) 2 P =
      eLpNorm (fun p : ℝ≥0 × Ω ↦ (step n p.1 p.2 - leftLimProcess H p.1 p.2) * σ p.1 p.2) 2
        ((timeMeasure T).prod P) := by
    have hae : (fun ω ↦ leftItoSum (fun s ↦ H s ω) (fun s ↦ hW.itoIntegral σ s ω) (π n) -
        hW.itoIntegral (fun s ω' ↦ leftLimProcess H s ω' * σ s ω') T ω) =ᵐ[P]
        hW.itoIntegral (G n - fun s ω' ↦ leftLimProcess H s ω' * σ s ω') T := by
      filter_upwards [hG_sum_ae n, (hW.itoIntegral_sub_indist hc (hG_bi n) hHσ).ae_eq_eval T]
        with ω h1 h2; dsimp only [Pi.sub_apply] at h2 ⊢; rw [← h1, h2]
    rw [eLpNorm_congr_ae hae, hW.eLpNorm_itoIntegral_eq hc ((hG_bi n).sub hHσ) T]
    exact eLpNorm_congr_ae (.of_forall fun p ↦ by dsimp [Function.uncurry, G]; ring)
  have hdiff n : MemLp (fun p : ℝ≥0 × Ω ↦ (step n p.1 p.2 - leftLimProcess H p.1 p.2) * σ p.1 p.2)
      2 ((timeMeasure T).prod P) := ((hG_bi n).sub hHσ).memLp_timeMeasure T |>.ae_eq
    (.of_forall fun p ↦ by dsimp [Function.uncurry, G]; ring)
  simp_rw [hiso]; refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq hdiff ?_
  rw [← integral_zero (μ := (timeMeasure T).prod P) (ℝ≥0 × Ω) ℝ]
  refine tendsto_integral_of_dominated_convergence (fun p ↦ (2 * K) ^ 2 * (σ p.1 p.2) ^ 2)
    (fun n ↦ (hdiff n).aestronglyMeasurable.pow 2)
    ((hσ.memLp_timeMeasure T).integrable_sq.const_mul ((2 * K) ^ 2)) (fun n ↦ .of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow,
        ← sq_abs (step n p.1 p.2 - leftLimProcess H p.1 p.2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        (by linarith [hstep_bdd n p.1 p.2, leftLimProcess_abs_le_of_bdd hH_cad hH_bdd p.1 p.2]))
        2) (sq_nonneg _)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (by
      rw [timeMeasure_def, ← nnvolume_def]; exact ae_restrict_mem measurableSet_Ioc)] with p hs
  have hpt : Tendsto (fun n ↦ step n p.1 p.2) atTop (𝓝 (leftLimProcess H p.1 p.2)) := by
    rw [leftLimProcess_apply]
    refine (((hH_cad p.2).tendsto_nhdsLT_leftLim p.1).comp
      (cell_endpoints_tendsto_nnreal hπ hmesh hs).1).congr fun n ↦ ?_
    let i₀ := (exists_unique_grid_cell_cadlag (hπ n) hs).choose
    have hs0 := (exists_unique_grid_cell_cadlag (hπ n) hs).choose_spec
    dsimp only [step, Function.comp_apply]
    rw [Finset.sum_eq_single i₀ (fun i _ h ↦ indicator_of_notMem (fun hi ↦ h (hs0.2 i hi)) _)
      (fun h ↦ absurd (Finset.mem_univ i₀) h), indicator_of_mem hs0.1]
  simpa only [Pi.zero_apply, sub_self, zero_mul, zero_pow two_ne_zero] using
    ((hpt.sub (tendsto_const_nhds (x := leftLimProcess H p.1 p.2))).mul_const (σ p.1 p.2)).pow 2

end CadlagRiemannIto

namespace TauCeti.Probability.IsFilteredPreBrownianReal

/-- **Left Riemann–Itô convergence in `P`-probability for càdlàg adapted integrands**: along any
vanishing-mesh sequence of `IsGridPartition T` grids `π n`, the left Riemann–Itô sums
`leftItoSum (H · ω) (hW.localItoIntegral σ · ω) (π n)` converge in `P`-measure to
`hW.localItoIntegral (fun s ω ↦ leftLimProcess H s ω * σ s ω) T` on the raw filtration `ℱ`. -/
theorem tendstoInMeasure_leftItoSum_localItoIntegral_of_isCadlag
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H σ : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH_sa : StronglyAdapted ℱ H) (hH_cad : ∀ ω, IsCadlag (fun t ↦ H t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ)
    {T : ℝ≥0} {N : ℕ → ℕ} {π : ∀ n, Fin (N n + 1) → ℝ≥0}
    (hπ : ∀ n, IsGridPartition T (π n))
    (hmesh : Tendsto (fun n ↦ (partitionMesh (π n) : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ leftItoSum (fun s ↦ H s ω) (fun s ↦ hW.localItoIntegral σ s ω) (π n))
      atTop (hW.localItoIntegral (fun s ω ↦ leftLimProcess H s ω * σ s ω) T) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P; let hW' := hW.ambientNullAugmentation
  have hle := ℱ.le_ambientNullAugmentation P; have hσ' := locallyBrownianIntegrable_mono hle hσ
  have hH_sa' : StronglyAdapted 𝒢 H := fun t ↦ (hH_sa t).mono (hle t)
  have hHσ_loc := locallyBrownianIntegrable_leftLimProcess_mul hH_sa hH_cad hσ
  obtain ⟨τ, hτ_loc, hτ_mono, -, hτ_bi⟩ := hσ'.exists_isLocalizingSequence_brownianIntegrable
  have hrun_sa := StronglyAdapted.processRunningMax_of_isRightContinuous
    (fun t ↦ (hH_sa' t).norm) fun ω s ↦
      continuous_abs.continuousAt.comp_continuousWithinAt ((hH_cad ω).isRightContinuous s)
  let E (R : ℕ) : Set Ω :=
    {ω | processRunningMax (fun s ω' ↦ |H s ω'|) T ω ≤ (R : ℝ) + 1} ∩
      {ω | (T : WithTop ℝ≥0) < τ R ω}
  let H_R (R : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := max (-((R : ℝ) + 1)) (min ((R : ℝ) + 1) (H s ω))
  have hHR_sa R : StronglyAdapted 𝒢 (H_R R) := fun t ↦ by
    let : MeasurableSpace Ω := 𝒢 t
    exact stronglyMeasurable_const.sup (stronglyMeasurable_const.inf (hH_sa' t))
  have hHR_cad R ω : IsCadlag (fun s ↦ H_R R s ω) :=
    ⟨fun s ↦ (continuous_const.max (continuous_const.min continuous_id)).continuousAt
      |>.comp_continuousWithinAt ((hH_cad ω).isRightContinuous s),
     fun s ↦ ⟨_, (continuous_const.max (continuous_const.min continuous_id)).continuousAt.tendsto
      |>.comp ((hH_cad ω).tendsto_nhdsLT_leftLim s)⟩⟩
  have hHR_bdd R s ω : |H_R R s ω| ≤ (R : ℝ) + 1 := abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) R]) (min_le_left _ _)⟩
  let σ_R R (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ R ω then σ s ω else 0
  have hHRσ_bi R : BrownianIntegrable 𝒢 P (fun s ω ↦ leftLimProcess (H_R R) s ω * σ_R R s ω) := by
    have hp := ((hHR_sa R).isStronglyPredictable_leftLimProcess_of_isCadlag (hHR_cad R)).mul
      (hτ_bi R).isStronglyPredictable
    refine ⟨hp, fun S ↦ (((hτ_bi R).memLp S).const_mul ((R : ℝ) + 1)).mono
      (hp.mono 𝒢.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
    change |leftLimProcess (H_R R) p.1 p.2 * σ_R R p.1 p.2| ≤ |((R : ℝ) + 1) * σ_R R p.1 p.2|
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (R : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_right
      (leftLimProcess_abs_le_of_bdd (hHR_cad R) (hHR_bdd R) p.1 p.2) (abs_nonneg _)
  let L := hW.localItoIntegral (fun s ω ↦ leftLimProcess H s ω * σ s ω) T
  let FR (R n : ℕ) (ω : Ω) : ℝ :=
    leftItoSum (fun s ↦ H_R R s ω) (fun s ↦ hW'.itoIntegral (σ_R R) s ω) (π n) +
      (L ω - hW'.itoIntegral (fun s ω' ↦ leftLimProcess (H_R R) s ω' * σ_R R s ω') T ω)
  refine tendstoInMeasure_of_increasing_events (G := FR) (E := E) (fun R ↦ ?_)
    (fun R ↦ 𝒢.le T _ (((hrun_sa T).measurable measurableSet_Iic).inter
      ((hτ_loc.isStoppingTime R).measurableSet_gt T))) ?_
    (fun R₁ R₂ hR _ h ↦ ⟨le_trans (show processRunningMax _ T _ ≤ (R₁ : ℝ) + 1 from h.1)
      (by exact_mod_cast Nat.add_le_add_right hR 1), h.2.trans_le (hτ_mono hR _)⟩) fun R n ↦ ?_
  · have hprob := tendstoInMeasure_of_tendsto_eLpNorm (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)
      (tendsto_eLpNorm_leftItoSum_itoIntegral_of_isCadlag hW' hc (hHR_sa R) (hHR_cad R)
        (by positivity) (hHR_bdd R) (hτ_bi R) (hHRσ_bi R) hπ hmesh)
    rw [tendstoInMeasure_iff_norm] at hprob ⊢; intro ε hε
    exact (hprob ε hε).congr fun n ↦ congrArg P <| Set.ext fun ω ↦ by
      simp only [Set.mem_ofPred_eq]; change _ ↔ ε ≤ ‖FR R n ω - L ω‖
      rw [show FR R n ω - L ω =
        leftItoSum (fun s ↦ H_R R s ω) (fun s ↦ hW'.itoIntegral (σ_R R) s ω) (π n) -
          hW'.itoIntegral (fun s ω' ↦ leftLimProcess (H_R R) s ω' * σ_R R s ω') T ω by
        dsimp [FR]; ring]
  · filter_upwards [hτ_loc.tendsto_top] with ω htop
    obtain ⟨C, -, hC⟩ := exists_abs_le_on_Icc_of_isCadlag (hH_cad ω) T
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge C
    obtain ⟨R₁, hR₁⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
    have hcad_abs : IsCadlag (fun s ↦ |H s ω|) :=
      ⟨fun s ↦ continuous_abs.continuousAt.comp_continuousWithinAt ((hH_cad ω).isRightContinuous s),
       fun s ↦ ⟨_, continuous_abs.continuousAt.tendsto.comp ((hH_cad ω).tendsto_nhdsLT_leftLim s)⟩⟩
    exact ⟨max N₀ R₁, (processRunningMax_le_iff_of_isCadlag hcad_abs T _).mpr fun s hs ↦
      (hC s hs).trans (hN₀.trans (by exact_mod_cast (le_max_left N₀ R₁).trans (Nat.le_succ _))),
      hR₁.trans_le (hτ_mono (le_max_right N₀ R₁) ω)⟩
  · filter_upwards [hW.localItoIntegral_ambientNullAugmentation_indist hc hσ,
      hW'.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hσ'
        (hτ_loc.isStoppingTime R) (hτ_bi R),
      (hW.localItoIntegral_ambientNullAugmentation_indist hc hHσ_loc).ae_eq_eval T,
      hW'.localItoIntegral_eq_itoIntegral_on_event_ae hc
        (locallyBrownianIntegrable_mono hle hHσ_loc) (hHRσ_bi R) T]
      with ω hloc_aug hstop hL_aug hL_ev ⟨hEHω, hTτ⟩
    have hHR_eq s (hs : s ≤ T) : H_R R s ω = H s ω := by
      have hle_b := abs_le.mp <| (le_csSup (bddAbove_image_Icc_of_isCadlag
        ⟨fun t ↦ continuous_abs.continuousAt.comp_continuousWithinAt
            ((hH_cad ω).isRightContinuous t),
          fun t ↦ ⟨_, continuous_abs.continuousAt.tendsto.comp
            ((hH_cad ω).tendsto_nhdsLT_leftLim t)⟩⟩ T) ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans hEHω
      dsimp only [H_R]; rw [min_eq_right hle_b.2, max_eq_right hle_b.1]
    have hll_eq s (hs : s ≤ T) : leftLimProcess (H_R R) s ω = leftLimProcess H s ω := by
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs0
      · simpa only [show (0 : ℝ≥0) = ⊥ from rfl, leftLimProcess_bot] using hHR_eq 0 zero_le
      · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
        refine leftLim_eq_of_tendsto (((hH_cad ω).tendsto_nhdsLT_leftLim s).congr' ?_)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_iff.mpr hs0.ne')),
          self_mem_nhdsWithin] with u _ hus; exact (hHR_eq u (hus.le.trans hs)).symm
    have hI_eq s (hs : s ≤ T) : hW.localItoIntegral σ s ω = hW'.itoIntegral (σ_R R) s ω := by
      have hst := hstop s
      rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans hTτ.le)] at hst
      exact (hloc_aug s).symm.trans hst
    have hL_eq : L ω =
        hW'.itoIntegral (fun s ω' ↦ leftLimProcess (H_R R) s ω' * σ_R R s ω') T ω :=
      hL_aug.symm.trans (hL_ev fun s hs ↦ by
        dsimp only [σ_R]
        rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hTτ.le), hll_eq s hs.2])
    dsimp only [FR]; rw [hL_eq, sub_self, add_zero]; simp only [leftItoSum_def]
    exact sum_congr rfl fun k _ ↦ by
      rw [hHR_eq _ ((hπ n).mem_Icc k.castSucc).2, hI_eq _ ((hπ n).mem_Icc k.succ).2,
        hI_eq _ ((hπ n).mem_Icc k.castSucc).2]

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Section 2: Pathwise Riemann-Sum and Quadratic-Variation Convergence for Càdlàg Maps -/

section CadlagRiemannAndQuadraticVariation

private lemma nnvolume_restrict_Iic_eq_Ioc_riem (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc_riem {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc_riem]

private lemma integrableOn_Iic_iff_Ioc_riem {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Set.Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc_riem]

private lemma sum_mul_integral_Ioc_eq {N : ℕ} {π : Fin (N + 1) → ℝ≥0} {t : ℝ≥0}
    (hπ : IsGridPartition t π) {g : ℝ≥0 → ℝ} (hg : IntegrableOn g (Iic t) nnvolume)
    (w : Fin N → ℝ) :
    (∑ i : Fin N, w i * ∫ s in Set.Ioc (π i.castSucc) (π i.succ), g s ∂nnvolume) =
      ∫ s in Set.Ioc 0 t,
        (∑ i : Fin N, (Set.Ioc (π i.castSucc) (π i.succ)).indicator (fun _ ↦ w i) s) *
          g s ∂nnvolume := by
  simp_rw [Finset.sum_mul]
  rw [show (fun s ↦ ∑ i : Fin N, (Set.Ioc (π i.castSucc) (π i.succ)).indicator (fun _ ↦ w i) s *
      g s) = fun s ↦ ∑ i : Fin N, (Set.Ioc (π i.castSucc) (π i.succ)).indicator
      (fun s ↦ w i * g s) s by
    ext s; exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases h : s ∈ Set.Ioc (π i.castSucc) (π i.succ) <;> simp [h],
    integral_finsetSum Finset.univ fun i _ ↦
      (((integrableOn_Iic_iff_Ioc_riem t).mp hg).const_mul (w i)).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr
    (Ioc_subset_Ioc (hπ.mem_Icc i.castSucc).1 (hπ.mem_Icc i.succ).2), integral_const_mul,
    mul_comm (w i)]

/-- Left- or right-endpoint Riemann sum convergence for `∫ s in Iic t, φ s * g s ∂nnvolume`
when `φ` is càdlàg and `g ∈ L¹(Iic t)`. -/
theorem ProbabilityTheory.tendsto_sum_mul_integral_Ioc_of_cadlag {φ g : ℝ≥0 → ℝ} (hφ : IsCadlag φ)
    {t : ℝ≥0} (hg : IntegrableOn g (Iic t) nnvolume)
    {N : ℕ → ℕ} {π : ∀ k, Fin (N k + 1) → ℝ≥0} (hπ : ∀ k, IsGridPartition t (π k))
    (hmesh : Tendsto (fun k ↦ (partitionMesh (π k) : ℝ)) atTop (𝓝 0)) (useRight : Bool) :
    Tendsto (fun k ↦ ∑ i : Fin (N k),
      (if useRight then φ (π k i.succ) else φ (π k i.castSucc)) *
        ∫ s in Set.Ioc (π k i.castSucc) (π k i.succ), g s ∂nnvolume) atTop
      (𝓝 (∫ s in Iic t, φ s * g s ∂nnvolume)) := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_on_Icc_of_isCadlag hφ t
  let w k (i : Fin (N k)) := if useRight then φ (π k i.succ) else φ (π k i.castSucc)
  let step k s : ℝ := ∑ i : Fin (N k), (Set.Ioc (π k i.castSucc) (π k i.succ)).indicator
    (fun _ ↦ w k i) s
  have hstep_val k {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 t) :
      step k s = w k (exists_unique_grid_cell_cadlag (hπ k) hs).choose := by
    let i₀ := (exists_unique_grid_cell_cadlag (hπ k) hs).choose
    have hspec := (exists_unique_grid_cell_cadlag (hπ k) hs).choose_spec; dsimp only [step]
    rw [Finset.sum_eq_single i₀ (fun i _ h ↦ indicator_of_notMem (fun hi ↦ h (hspec.2 i hi)) _)
      (fun hc ↦ absurd (Finset.mem_univ i₀) hc), indicator_of_mem hspec.1]
  have hrew k := sum_mul_integral_Ioc_eq (hπ k) hg (w k)
  simp_rw [w] at hrew; simp_rw [hrew, integral_Iic_eq_Ioc_riem]
  have hg_ioc := (integrableOn_Iic_iff_Ioc_riem t).mp hg
  refine tendsto_integral_of_dominated_convergence (fun s ↦ M * ‖g s‖)
    (fun k ↦ (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable.mul
      hg_ioc.aestronglyMeasurable)
    (hg_ioc.norm.const_mul M) (fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]; change |step k s| * |g s| ≤ _
      rw [hstep_val k hs]; exact mul_le_mul_of_nonneg_right
        (by dsimp [w]; cases useRight <;> exact hM _ ((hπ k).mem_Icc _)) (abs_nonneg _)) ?_
  have hnull : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 t)),
      useRight = true ∨ φ s = Function.leftLim φ s := by
    cases useRight
    · exact ae_restrict_of_ae (ae_iff.mpr (measure_mono_null (fun s hs ↦ by simpa using hs)
        ((countable_jump_ne_of_isCadlag hφ).measure_zero nnvolume)))
    · exact .of_forall fun _ ↦ Or.inl rfl
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hnull] with s hs hor
  refine Tendsto.mul_const (g s) ?_; obtain ⟨hL, hR⟩ := cell_endpoints_tendsto_nnreal hπ hmesh hs
  cases useRight
  · exact ((hor.resolve_left Bool.false_ne_true ▸ (hφ.tendsto_nhdsLT_leftLim s)).comp hL).congr
      fun k ↦ by change _ = step k s; rw [hstep_val k hs]; rfl
  · exact ((continuousWithinAt_Ioi_iff_Ici.mp (hφ.isRightContinuous s)).tendsto.comp hR).congr
      fun k ↦ by change _ = step k s; rw [hstep_val k hs]; rfl

private noncomputable def rampWindow (a b c d s : ℝ) : ℝ :=
  max 0 (min 1 ((s - a) / (b - a))) - max 0 (min 1 ((s - c) / (d - c)))

private lemma rampWindow_props {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    Continuous (rampWindow a b c d) ∧ (∀ s, rampWindow a b c d s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s, (s ≤ a ∨ d ≤ s) → rampWindow a b c d s = 0) ∧
      (∀ s ∈ Set.Icc b c, rampWindow a b c d s = 1) := by
  have hr x y (hxy : x < y) : Continuous (fun s ↦ max 0 (min 1 ((s - x) / (y - x)))) ∧
      (∀ s, max 0 (min 1 ((s - x) / (y - x))) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s ≤ x, max 0 (min 1 ((s - x) / (y - x))) = 0) ∧
      (∀ s, y ≤ s → max 0 (min 1 ((s - x) / (y - x))) = 1) :=
    ⟨continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _)),
     fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
     fun _ _ ↦ max_eq_left (min_le_of_right_le
       (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))),
     fun _ _ ↦ by rw [min_eq_left ((one_le_div (sub_pos.mpr hxy)).mpr (by linarith)),
       max_eq_right zero_le_one]⟩
  obtain ⟨hc1, hb1, hz1, ho1⟩ := hr a b hab; obtain ⟨hc2, hb2, hz2, ho2⟩ := hr c d hcd
  refine ⟨hc1.sub hc2, fun s ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rcases le_total s b with h | h
    · rw [rampWindow, hz2 s (h.trans hbc), sub_zero]; exact hb1 s
    · rw [rampWindow, ho1 s h]; exact ⟨sub_nonneg.mpr (hb2 s).2, by linarith [(hb2 s).1]⟩
  · rcases hs with hsa | hds
    · rw [rampWindow, hz1 s hsa, hz2 s (by linarith), sub_self]
    · rw [rampWindow, ho1 s (by linarith), ho2 s hds, sub_self]
  · rw [rampWindow, ho1 s hs.1, hz2 s hs.2, sub_zero]

private lemma exists_step_approx_Ico_of_isCadlag {φ : ℝ≥0 → ℝ} (hφ : IsCadlag φ) (t : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (u : ℕ → ℝ≥0), StrictMonoOn u (Set.Iic m) ∧ u 0 = 0 ∧ u m = t ∧
      ∀ j < m, ∀ s ∈ Ico (u j) (u (j + 1)), |φ s - φ (u j)| ≤ ε := by
  let P y : Prop := y ≤ t ∧ ∃ (m : ℕ) (u : ℕ → ℝ≥0),
    StrictMonoOn u (Set.Iic m) ∧ u 0 = 0 ∧ u m = y ∧
    ∀ j < m, ∀ s ∈ Ico (u j) (u (j + 1)), |φ s - φ (u j)| ≤ ε
  have h0P : P 0 := ⟨zero_le, 0, fun _ ↦ 0, fun _ ha _ hb _ ↦ by
    rw [Set.mem_Iic] at ha hb; omega, rfl, rfl, fun _ h ↦ absurd h (by omega)⟩
  have happend {y z : ℝ≥0} (hy : P y) (hyz : y < z) (hz : z ≤ t)
      (hosc : ∀ s ∈ Ico y z, |φ s - φ y| ≤ ε) : P z := by
    rcases hy with ⟨-, m, u, hu_st, hu0, hul, hc_osc⟩
    refine ⟨hz, m + 1, (fun i ↦ if i ≤ m then u i else z), fun a ha b hb hab ↦ ?_,
      by simp [hu0], by simp [show ¬ m + 1 ≤ m by omega], fun j hj s hs ↦ ?_⟩
    · rw [Set.mem_Iic] at ha hb; dsimp only; split_ifs with ha1 hb1
      · exact hu_st ha1 hb1 hab
      · exact (hu_st.monotoneOn ha1 (Set.mem_Iic.mpr le_rfl) ha1).trans_lt (hul.symm ▸ hyz)
      · omega
      · omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
      · simpa [hjm.le] using hc_osc j hjm s (by simpa [hjm.le, hjm] using hs)
      · simpa [hul] using hosc s (by simpa [hul, Nat.not_succ_le_self] using hs)
  let s₀ := sSup {y | P y}; have hbdd : BddAbove {y | P y} := ⟨t, fun _ hy ↦ hy.1⟩
  have hs0_le : s₀ ≤ t := csSup_le ⟨0, h0P⟩ fun _ hy ↦ hy.1
  have hs0P : P s₀ := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s₀) with h0 | hs0_pos; · exact h0 ▸ h0P
    have : (𝓝[<] s₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0_pos⟩
    obtain ⟨δL, hδL0, hδL⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hφ.tendsto_nhdsLT_leftLim s₀) (ε / 2) (half_pos hε)
    have hto : ((s₀ : ℝ) - δL).toNNReal < s₀ := NNReal.coe_lt_coe.mp (by
      by_cases h : 0 ≤ (s₀ : ℝ) - δL
      · rw [Real.coe_toNNReal _ h]; exact sub_lt_self _ hδL0
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge h)]; exact NNReal.coe_pos.mpr hs0_pos)
    obtain ⟨y, hyP, hlt_y⟩ := exists_lt_of_lt_csSup ⟨0, h0P⟩ hto
    rcases eq_or_lt_of_le (le_csSup hbdd hyP) with rfl | hys₀; · exact hyP
    have hL (s : ℝ≥0) (hs1 : (s₀ : ℝ) - δL < s) (hs2 : s < s₀) :
        |φ s - Function.leftLim φ s₀| < ε / 2 :=
      hδL hs2 (by
        rw [NNReal.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs2))]
        linarith)
    refine happend hyP hys₀ hs0_le fun s hs ↦ ?_
    have hy_coe : (s₀ : ℝ) - δL < y := by
      by_contra hle; have hlt_y' := NNReal.coe_lt_coe.mpr hlt_y
      rw [Real.coe_toNNReal _ (by linarith [y.coe_nonneg])] at hlt_y'; linarith
    have h1 := hL s (hy_coe.trans_le (NNReal.coe_le_coe.mpr hs.1)) hs.2
    have h2 : |Function.leftLim φ s₀ - φ y| < ε / 2 := by rw [abs_sub_comm]; exact hL y hy_coe hys₀
    linarith [abs_sub_le (φ s) (Function.leftLim φ s₀) (φ y)]
  have hs0_eq : s₀ = t := le_antisymm hs0_le (le_of_not_gt fun hlt ↦ by
    obtain ⟨δR, hδR0, hδR⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_Ioi_iff_Ici.mp (hφ.isRightContinuous s₀)) ε hε
    let z : ℝ≥0 := min t (s₀ + (δR / 2).toNNReal)
    have hs0z : s₀ < z :=
      lt_min hlt (lt_add_of_pos_right s₀ (Real.toNNReal_pos.mpr (half_pos hδR0)))
    exact hs0z.not_ge (le_csSup hbdd (happend hs0P hs0z (min_le_left _ _) fun s hs ↦
      (hδR hs.1 (by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1))]
        have hltz : (s : ℝ) < (s₀ : ℝ) + δR / 2 := (NNReal.coe_lt_coe.mpr hs.2).trans_le
          ((NNReal.coe_le_coe.mpr (min_le_right _ _)).trans (by
            rw [NNReal.coe_add, Real.coe_toNNReal _ (half_pos hδR0).le]))
        linarith)).le)))
  exact (hs0_eq ▸ hs0P).2

private lemma integral_rampWindow_le (V : StieltjesFunction ℝ) {a b c d t : ℝ} (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) :
    ∫ s in Set.Ioc 0 t, rampWindow a b c d s ∂V.measure ≤ V d - V a := by
  have hp := rampWindow_props hab hbc hcd
  have : IsFiniteMeasure (V.measure.restrict (Set.Ioc 0 t)) := ⟨by simp [V.measure_Ioc]⟩
  have hle := integral_mono_ae (hp.1.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((integrable_const (1 : ℝ) (μ := V.measure.restrict (Set.Ioc 0 t))).indicator
      (measurableSet_Ioc (a := a) (b := d))) (.of_forall fun s ↦ by
      by_cases h : s ∈ Set.Ioc a d
      · rw [indicator_of_mem h]; exact (hp.2.1 s).2
      · rw [indicator_of_notMem h]; rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
        exact (hp.2.2.1 s (h.imp id le_of_lt)).le)
  rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one] at hle
  refine hle.trans (ENNReal.toReal_mono (by rw [V.measure_Ioc]; exact ENNReal.ofReal_ne_top)
    (measure_mono Set.inter_subset_right) |>.trans_eq ?_)
  rw [V.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (V.mono (by linarith)))]

/-- Pathwise quadratic-variation convergence against a càdlàg weight `φ : ℝ≥0 → ℝ` when `X` has
continuous `densityStieltjes` bracket `⟨X⟩_t = ∫_0^t g s ds`. -/
theorem ProbabilityTheory.tendsto_quadVar_cadlag_densityStieltjes {X : ℝ → ℝ} {g : ℝ≥0 → ℝ}
    (hg_nn : ∀ s, 0 ≤ g s) (hg_int : ∀ S : ℝ≥0, IntegrableOn g (Set.Ioc 0 S) nnvolume)
    {t : ℝ≥0} {N : ℕ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X (densityStieltjes hg_nn hg_int) 0 (t : ℝ) atTop τ)
    {φ : ℝ≥0 → ℝ} (hφ : IsCadlag φ) :
    Tendsto (fun k ↦ ∑ i : Fin (N k),
      φ (τ k i.castSucc).toNNReal * (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2)
      atTop (𝓝 (∫ s in Set.Ioc 0 t, φ s * g s ∂nnvolume)) := by
  classical
  obtain ⟨-, -, ⟨hτ1, hτ2, hτ3⟩, -, hqv⟩ := hasPathwiseQuadVarAlong_iff.mp hX
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · rw [Set.Ioc_self, setIntegral_empty]
    have hτ0 k j : τ k j = 0 := le_antisymm
      ((hτ1 k (Fin.le_last j)).trans_eq (by simpa using hτ3 k))
      ((by simpa using (hτ2 k).symm : (0 : ℝ) = τ k 0).trans_le (hτ1 k (Fin.zero_le j)))
    exact tendsto_const_nhds.congr fun k ↦
      (Finset.sum_eq_zero fun i _ ↦ by simp [hτ0 k i.succ, hτ0 k i.castSucc]).symm
  let V := densityStieltjes hg_nn hg_int
  have htot := hX.tendsto_covariationSum_self (NNReal.coe_nonneg t)
  let L : ℝ := ∫ s in Set.Ioc 0 t, g s ∂nnvolume + 1
  have hL_pos : 0 < L := by
    linarith [setIntegral_nonneg (μ := nnvolume) (s := Set.Ioc 0 t)
      measurableSet_Ioc fun s _ ↦ hg_nn s]
  obtain ⟨M, hM0, hM_val⟩ := exists_abs_le_on_Icc_of_isCadlag hφ t
  have hφ_int : IntegrableOn (fun s ↦ φ s * g s) (Set.Ioc 0 t) nnvolume :=
    ((hg_int t).const_mul M).mono' ((measurable_of_isRightContinuous
      hφ.isRightContinuous).aestronglyMeasurable.mul (hg_int t).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn s)]
        exact mul_le_mul_of_nonneg_right (hM_val s ⟨hs.1.le, hs.2⟩) (hg_nn s))
  rw [Metric.tendsto_nhds]; intro ε hε
  let η : ℝ := ε / (7 * L); have hη : 0 < η := by positivity
  obtain ⟨m, u, hu_st, hu0, hum, hosc⟩ := exists_step_approx_Ico_of_isCadlag hφ t hη
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ ht.ne' (by simpa [hm0, hu0] using hum.symm)
  have hu_le {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) (hab : a ≤ b) : u a ≤ u b :=
    hu_st.monotoneOn (Set.mem_Iic.mpr ha) (Set.mem_Iic.mpr hb) hab
  obtain ⟨δ₀, hδ₀, hVu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (-1 : ℝ)) (b := (t : ℝ) + 1)).uniformContinuousOn_of_continuous
      (continuous_densityStieltjes hg_nn hg_int).continuousOn)
    (ε / (14 * (M + 1) * (m + 1))) (by positivity)
  have hrm : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm_pos⟩
  let δ := min (min (δ₀ / 5) (1 / 4))
    ((Finset.range m).inf' hrm fun j ↦ ((u (j + 1) : ℝ) - u j) / 4)
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity))
    ((Finset.lt_inf'_iff _).mpr fun j hj ↦ by
      have hjm := Finset.mem_range.mp hj
      linarith [NNReal.coe_lt_coe.mpr
        (hu_st (Set.mem_Iic.mpr hjm.le) (Set.mem_Iic.mpr hjm) (Nat.lt_succ_self j))])
  have hδ_min : δ ≤ min (δ₀ / 5) (1 / 4) := min_le_left _ _
  have hδ_gap {j : ℕ} (hj : j < m) : 4 * δ ≤ (u (j + 1) : ℝ) - u j := by
    have hle : δ ≤ ((u (j + 1) : ℝ) - u j) / 4 :=
      (min_le_right (min (δ₀ / 5) (1 / 4)) _).trans (Finset.inf'_le
        (f := fun j ↦ ((u (j + 1) : ℝ) - u j) / 4) (Finset.mem_range.mpr hj))
    linarith
  let χ j s := rampWindow (u j) (u j + δ) (u (j + 1) - δ) (u (j + 1)) s
  have hχ_p {j : ℕ} (hj : j < m) := rampWindow_props (a := (u j : ℝ)) (b := u j + δ)
    (c := u (j + 1) - δ) (d := u (j + 1)) (by linarith) (by linarith [hδ_gap hj]) (by linarith)
  let ψ s : ℝ := ∑ j ∈ Finset.range m, φ (u j) * χ j s
  have hψ_cont : Continuous ψ := continuous_finsetSum _
    fun j hj ↦ continuous_const.mul (hχ_p (Finset.mem_range.mp hj)).1
  have hχ_sum s : ∑ j ∈ Finset.range m, χ j s ≤ 1 := by
    by_cases hex : ∃ j ∈ Finset.range m, (u j : ℝ) < s ∧ s < u (j + 1)
    · obtain ⟨j₀, hj₀, h1, h2⟩ := hex; have hjm := Finset.mem_range.mp hj₀
      rw [Finset.sum_eq_single j₀ (fun j hj hne ↦ by
        have hjp := Finset.mem_range.mp hj; rcases lt_or_gt_of_ne hne with h | h
        · exact (hχ_p hjp).2.2.1 s (Or.inr
            ((NNReal.coe_le_coe.mpr (hu_le (Nat.succ_le_of_lt hjp) hjm.le
              (Nat.succ_le_of_lt h))).trans h1.le))
        · exact (hχ_p hjp).2.2.1 s (Or.inl (h2.le.trans (NNReal.coe_le_coe.mpr
            (hu_le (Nat.succ_le_of_lt hjm) hjp.le (Nat.succ_le_of_lt h))))))
        (fun hc ↦ absurd hj₀ hc)]
      exact ((hχ_p hjm).2.1 s).2
    · push Not at hex
      exact (Finset.sum_eq_zero fun j hj ↦ by
        have hjp := Finset.mem_range.mp hj; rcases le_or_gt s (u j) with h | h
        · exact (hχ_p hjp).2.2.1 s (Or.inl h)
        · exact (hχ_p hjp).2.2.1 s (Or.inr (hex j hj h))).le.trans zero_le_one
  have hψ_bd s : |ψ s| ≤ M := (abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun j ↦ M * χ j s) fun j hj ↦ by
      have hjm := Finset.mem_range.mp hj
      rw [abs_mul, abs_of_nonneg ((hχ_p hjm).2.1 s).1]
      exact mul_le_mul_of_nonneg_right
        (hM_val _ ⟨zero_le, hum ▸ hu_le hjm.le le_rfl hjm.le⟩) ((hχ_p hjm).2.1 s).1).trans
    (by rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hχ_sum s) hM0).trans_eq (mul_one _))
  let b j s := rampWindow (u j - 2 * δ) (u j - δ) (u j + δ) (u j + 2 * δ) s
  have hb_p j := rampWindow_props (a := (u j : ℝ) - 2 * δ) (b := u j - δ)
    (c := u j + δ) (d := u j + 2 * δ) (by linarith) (by linarith) (by linarith)
  let bump s : ℝ := ∑ j ∈ Finset.range (m + 1), b j s
  have hbp_cont : Continuous bump := continuous_finsetSum _ fun j _ ↦ (hb_p j).1
  have hbp_nn s : 0 ≤ bump s := Finset.sum_nonneg fun j _ ↦ ((hb_p j).2.1 s).1
  have hpt_bd s (hs : s ∈ Icc 0 (t : ℝ)) : |φ s.toNNReal - ψ s| ≤ η + 2 * M * bump s := by
    by_cases hnear : ∃ j ∈ Finset.range (m + 1), s ∈ Icc ((u j : ℝ) - δ) (u j + δ)
    · obtain ⟨j, hj, hm⟩ := hnear
      have hbp1 : 1 ≤ bump s := ((hb_p j).2.2.2 s hm).symm.le.trans
        (Finset.single_le_sum (fun i _ ↦ ((hb_p i).2.1 s).1) hj)
      have h2M : 2 * M ≤ 2 * M * bump s := le_mul_of_one_le_right (by positivity) hbp1
      linarith [abs_sub (φ s.toNNReal) (ψ s),
        hM_val _ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩, hψ_bd s]
    · push Not at hnear
      have hs_lt : s.toNNReal < t := by
        have hm := hnear m (Finset.mem_range.mpr (Nat.lt_succ_self m))
        exact NNReal.coe_lt_coe.mp (by
          rw [Real.coe_toNNReal s hs.1]; by_contra hge
          exact hm ⟨by rw [hum]; linarith, by rw [hum]; linarith [hs.2]⟩)
      let S := (Finset.range m).filter (fun j ↦ u j ≤ s.toNNReal)
      have hS_ne : S.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos, hu0 ▸ zero_le⟩⟩
      let j₀ := S.max' hS_ne; have hj₀_m := Finset.mem_filter.mp (S.max'_mem hS_ne)
      have hj₀ : j₀ < m := Finset.mem_range.mp hj₀_m.1
      have hmem : s.toNNReal ∈ Ico (u j₀) (u (j₀ + 1)) := ⟨hj₀_m.2, by
        rcases (Nat.succ_le_of_lt hj₀).eq_or_lt with heq | hlt
        · rw [Nat.succ_eq_add_one] at heq; rw [heq, hum]; exact hs_lt
        · exact not_le.mp fun hle ↦ (Nat.lt_succ_self j₀).not_ge (S.le_max' (j₀ + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle⟩))⟩
      have hge_s : (u j₀ : ℝ) ≤ s := by
        rw [← Real.coe_toNNReal s hs.1]; exact NNReal.coe_le_coe.mpr hmem.1
      have hlt_s : s < (u (j₀ + 1) : ℝ) := by
        rw [← Real.coe_toNNReal s hs.1]; exact NNReal.coe_lt_coe.mpr hmem.2
      have hj0_lo : (u j₀ : ℝ) + δ ≤ s := by
        by_contra hlt; exact hnear j₀ (Finset.mem_range.mpr (by omega)) ⟨by linarith, by linarith⟩
      have hj0_hi : s ≤ (u (j₀ + 1) : ℝ) - δ := by
        by_contra hlt
        exact hnear (j₀ + 1) (Finset.mem_range.mpr (by omega)) ⟨by linarith, by linarith⟩
      rw [show ψ s = φ (u j₀) by
        rw [show ψ s = ∑ j ∈ Finset.range m, φ (u j) * χ j s from rfl, Finset.sum_eq_single j₀
          (fun j hj hne ↦ by
            have hjm := Finset.mem_range.mp hj; dsimp only [χ]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [(hχ_p hjm).2.2.1 s (Or.inr
                ((NNReal.coe_le_coe.mpr (hu_le hjm (by omega) hlt)).trans (by linarith))), mul_zero]
            · rw [(hχ_p hjm).2.2.1 s (Or.inl (by
                linarith [NNReal.coe_le_coe.mpr (hu_le (by omega) hjm.le hgt)])), mul_zero])
          (fun hc ↦ absurd (Finset.mem_range.mpr hj₀) hc)]; dsimp only [χ]
        rw [(hχ_p hj₀).2.2.2 s ⟨hj0_lo, hj0_hi⟩, mul_one]]
      exact (hosc j₀ hj₀ s.toNNReal hmem).trans
        (by linarith [mul_nonneg (mul_nonneg zero_le_two hM0) (hbp_nn s)])
  have hbp_int : ∫ s in Set.Ioc 0 (t : ℝ), bump s ∂V.measure < ε / (14 * (M + 1)) := by
    have : IsFiniteMeasure (V.measure.restrict (Set.Ioc 0 (t : ℝ))) := ⟨by simp [V.measure_Ioc]⟩
    have hbd j (hj : j ∈ Finset.range (m + 1)) :
        ∫ s in Set.Ioc 0 (t : ℝ), b j s ∂V.measure < ε / (14 * (M + 1) * (m + 1)) := by
      have hu_t : u j ≤ t := hum ▸ hu_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) le_rfl
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hδ1 := hδ_min.trans (min_le_right _ _)
      have hd := hVu (u j + 2 * δ)
        ⟨by linarith [(u j).coe_nonneg], by linarith [NNReal.coe_le_coe.mpr hu_t]⟩
        (u j - 2 * δ) ⟨by linarith [(u j).coe_nonneg], by linarith [NNReal.coe_le_coe.mpr hu_t]⟩
        (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]
            linarith [hδ_min.trans (min_le_left _ _)])
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (V.mono (by linarith)))] at hd
      exact (integral_rampWindow_le V (by linarith) (by linarith) (by linarith)).trans_lt hd
    rw [show (fun s ↦ bump s) = fun s ↦ ∑ j ∈ Finset.range (m + 1), b j s from rfl,
      integral_finsetSum _ fun j _ ↦ (hb_p j).1.continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self]
    refine (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
      hbd).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]; field_simp
  have hV_int_diff :
      |∫ s in Set.Ioc 0 t, φ s * g s ∂nnvolume - ∫ s in Set.Ioc 0 (t : ℝ), ψ s ∂V.measure| ≤
      2 * (ε / 7) := by
    have hint_c {q : ℝ → ℝ} (hqc : Continuous q) {B : ℝ} (hqb : ∀ s, |q s| ≤ B) :
        IntegrableOn (fun s : ℝ≥0 ↦ q (s : ℝ) * g s) (Set.Ioc 0 t) nnvolume :=
      ((hg_int t).const_mul B).mono' ((hqc.comp NNReal.continuous_coe).measurable
        |>.aestronglyMeasurable.mul (hg_int t).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn s)]
          exact mul_le_mul_of_nonneg_right (hqb _) (hg_nn s))
    have hψi := hint_c hψ_cont hψ_bd
    have hbi := hint_c hbp_cont (B := (m : ℝ) + 1) fun s ↦ by
      rw [abs_of_nonneg (hbp_nn s)]
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.range (m + 1)) fun j _ ↦ ((hb_p j).2.1 s).2
    rw [setIntegral_densityStieltjes_eq hg_nn hg_int t hψ_cont.continuousOn,
      ← integral_sub hφ_int hψi, ← Real.norm_eq_abs]
    have hmono := (norm_integral_le_integral_norm _).trans (integral_mono_ae (hφ_int.sub hψi).norm
      (((hg_int t).const_mul η).add (hbi.const_mul (2 * M)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply]
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hg_nn s)]
        have h1 := hpt_bd (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
        rw [Real.toNNReal_coe] at h1
        exact (mul_le_mul_of_nonneg_right h1 (hg_nn s)).trans_eq (by ring)))
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add ((hg_int t).const_mul η) (hbi.const_mul (2 * M)), integral_const_mul,
      integral_const_mul, ← setIntegral_densityStieltjes_eq hg_nn hg_int t hbp_cont.continuousOn]
      at hmono
    have hη_le : η * ∫ s in Set.Ioc 0 t, g s ∂nnvolume ≤ ε / 7 :=
      (mul_le_mul_of_nonneg_left (show ∫ s in Set.Ioc 0 t, g s ∂nnvolume ≤ L by dsimp [L]; linarith)
        hη.le).trans_eq (by dsimp [η]; field_simp [hL_pos.ne'])
    have hbp_le : 2 * M * ∫ s in Set.Ioc 0 (t : ℝ), bump s ∂V.measure ≤ ε / 7 :=
      (mul_le_mul (by linarith) hbp_int.le
        (setIntegral_nonneg (μ := V.measure) measurableSet_Ioc fun s _ ↦ hbp_nn s)
        (by positivity) : _ ≤ 2 * (M + 1) * (ε / (14 * (M + 1)))).trans_eq (by field_simp; ring)
    exact hmono.trans (by linarith)
  have hVL : V (t : ℝ) - V 0 < L := by
    dsimp [V, L]
    simp only [Real.toNNReal_coe, Real.toNNReal_zero, lt_self_iff_false, not_false_eq_true,
      Set.Ioc_eq_empty, Measure.restrict_empty, integral_zero_measure, sub_zero, lt_add_one]
  filter_upwards [htot.eventually (Iio_mem_nhds hVL),
    Metric.tendsto_nhds.mp (hqv ψ hψ_cont.continuousOn) (ε / 7) (by positivity),
    Metric.tendsto_nhds.mp (hqv bump hbp_cont.continuousOn) (ε / (14 * (M + 1))) (by positivity)]
    with k htot_k hk_ψ hk_bp
  have hsum_diff : |∑ i : Fin (N k), φ (τ k i.castSucc).toNNReal *
      (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 -
      ∑ i : Fin (N k), ψ (τ k i.castSucc) * (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2| ≤
      3 * (ε / 7) := by
    rw [← sum_sub_distrib]; simp_rw [← sub_mul]
    have hle1 : |∑ i : Fin (N k), (φ (τ k i.castSucc).toNNReal - ψ (τ k i.castSucc)) *
        (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2| ≤ η * covariationSum X X (τ k) +
        2 * M * ∑ i : Fin (N k), bump (τ k i.castSucc) *
          (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun i ↦
        (η + 2 * M * bump (τ k i.castSucc)) * (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2)
        fun i _ ↦ ?_).trans_eq ?_)
      · have hsq : |(X (τ k i.succ) - X (τ k i.castSucc)) ^ 2| =
            (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2 := abs_of_nonneg (sq_nonneg _)
        rw [abs_mul, hsq]
        exact mul_le_mul_of_nonneg_right (hpt_bd _ ⟨hτ2 k ▸ hτ1 k (Fin.zero_le _),
          hτ3 k ▸ hτ1 k (Fin.le_last _)⟩) (sq_nonneg _)
      · simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, covariationSum_self]
    rw [Real.dist_eq] at hk_bp; have hk_bp2 := (abs_lt.mp hk_bp).2
    have hη_k : η * covariationSum X X (τ k) ≤ ε / 7 :=
      (mul_le_mul_of_nonneg_left (show covariationSum X X (τ k) ≤ L from htot_k.le)
        hη.le).trans_eq (by dsimp [η]; field_simp [hL_pos.ne'])
    have hbp_k : 2 * M * (∑ i : Fin (N k), bump (τ k i.castSucc) *
        (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2) ≤ 2 * (ε / 7) :=
      (mul_le_mul (by linarith) (by linarith [hbp_int]) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hbp_nn _) (sq_nonneg _)) (by positivity) :
        _ ≤ 2 * (M + 1) * (ε / (14 * (M + 1)) + ε / (14 * (M + 1)))).trans_eq (by field_simp; ring)
    linarith
  rw [Real.dist_eq] at hk_ψ ⊢; dsimp only [V] at hV_int_diff
  have h1 := abs_sub_le
    (∑ i : Fin (N k), φ (τ k i.castSucc).toNNReal * (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2)
    (∑ i : Fin (N k), ψ (τ k i.castSucc) * (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2)
    (∫ s in Set.Ioc 0 t, φ s * g s ∂nnvolume)
  have h2 := abs_sub_le
    (∑ i : Fin (N k), ψ (τ k i.castSucc) * (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2)
    (∫ s in Set.Ioc 0 (t : ℝ), ψ s ∂(densityStieltjes hg_nn hg_int).measure)
    (∫ s in Set.Ioc 0 t, φ s * g s ∂nnvolume)
  rw [abs_sub_comm (∫ s in Set.Ioc 0 t, φ s * g s ∂nnvolume)] at hV_int_diff; linarith

end CadlagRiemannAndQuadraticVariation

end
end
