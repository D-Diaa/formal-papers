module

public import PaperLib.LinearAlgebra.Matrix.PerronPrimitive
public import PaperLib.Probability.BranchingProcess.MultitypeLimit

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Atomlessness Criterion for Supercritical Multitype Branching Limits

Builds on `PaperLib.Probability.BranchingProcess.MultitypeLimit` and
`PaperLib.LinearAlgebra.Matrix.PerronPrimitive` to establish an atomlessness criterion for
supercritical branching limit laws via self-convolution inequalities, together with one-step and
additive law decompositions for `canonicalSubstProcess` and a concrete `Fin 2` witness:

1. **Atomlessness criterion**: `measure_singleton_eq_zero_of_branching_le` proves that any
   probability measure `ν` on `(0, ∞)` satisfying the supercritical self-convolution inequality
   `ν.real {x} ≤ (1 - q) * sSup_y ν.real {y} + q * (ν^{*k}).real {ρ * x}` with `0 < ρ < k`
   and `0 < q` is atomless, and `measure_substLimit_singleton_eq_zero` specializes this to
   `substLimit α r ρ`.
2. **Canonical law decompositions & `Fin 2` witness**: `canonicalSubst_step1_law`,
   `canonicalSubst_map_add`, and `witness_fin2_atomless_criterion`.

## Main declarations

- `ProbabilityTheory.measure_singleton_eq_zero_of_branching_le`,
  `ProbabilityTheory.measure_substLimit_singleton_eq_zero`
- `ProbabilityTheory.canonicalSubst_step1_law`, `ProbabilityTheory.canonicalSubst_map_add`
- `ProbabilityTheory.witness_fin2_atomless_criterion`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Atomlessness criterion for supercritical branching laws -/

section Atomlessness

/-- **Atomlessness criterion for supercritical branching laws**: if a probability measure `ν` on
`ℝ` is supported on `(0, ∞)` and satisfies the self-convolution bound
`ν.real {x} ≤ (1 - q) * sSup_y ν.real {y} + q * (ν^{*k}).real {ρ * x}` with `0 < ρ < k` and
`0 < q`, then `ν` has no atoms (`ν {x} = 0` for all `x : ℝ`). -/
theorem measure_singleton_eq_zero_of_branching_le
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsupp : ν (Set.Iic 0) = 0)
    {ρ : ℝ} (hρ : 0 < ρ) {k : ℕ} (hk : ρ < (k : ℝ)) {q : ℝ} (hq : 0 < q)
    (hle : ∀ x : ℝ, ν.real {x} ≤ (1 - q) * sSup (Set.range fun y : ℝ ↦ ν.real {y}) +
      q * (Measure.pi fun _ : Fin k ↦ ν).real {v : Fin k → ℝ | ∑ i, v i = ρ * x}) :
    ∀ x : ℝ, ν {x} = 0 := by
  let M : ℝ := sSup (Set.range fun y : ℝ ↦ ν.real {y})
  have hbdd : BddAbove (Set.range fun y : ℝ ↦ ν.real {y}) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; exact measureReal_le_one⟩
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg.trans (le_csSup hbdd ⟨0, rfl⟩)
  by_cases hM0 : M = 0
  · intro x
    refine (measureReal_eq_zero_iff (measure_ne_top ν {x})).mp ?_
    exact le_antisymm ((le_csSup hbdd ⟨x, rfl⟩).trans_eq hM0) ENNReal.toReal_nonneg
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
  let S : Set ℝ := {y : ℝ | M / 2 < ν.real {y}}
  have hS_ne : S.Nonempty := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
      exists_lt_of_lt_csSup (Set.range_nonempty _) (by linarith : M / 2 < M)
    exact ⟨y, hy⟩
  have hS_fin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Nat.floor (2 / M) + 1)
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    have hsum1 : (F.card : ℝ) * (M / 2) < ∑ y ∈ F, ν.real {y} := by
      calc (F.card : ℝ) * (M / 2) = ∑ _ ∈ F, (M / 2) := by simp [nsmul_eq_mul]
        _ < ∑ y ∈ F, ν.real {y} := Finset.sum_lt_sum (fun y hy ↦ (hFS hy).le)
            ⟨hFne.choose, hFne.choose_spec, hFS hFne.choose_spec⟩
    have hsum2 : ∑ y ∈ F, ν.real {y} ≤ 1 := by
      rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        fun _ _ ↦ measurableSet_singleton _]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
    have h1 : 1 < (F.card : ℝ) * (M / 2) := by
      have hgt : 2 / M < (F.card : ℝ) := by
        rw [hFcard]; push_cast; exact Nat.lt_floor_add_one (2 / M)
      have := mul_lt_mul_of_pos_right hgt (half_pos hM_pos)
      rwa [div_mul_div_cancel₀ hM_pos.ne', div_self two_ne_zero] at this
    linarith
  obtain ⟨x₀, hx₀S, hx₀_max⟩ := hS_fin.toFinset.exists_max_image (fun y ↦ ν.real {y})
    ⟨hS_ne.some, hS_fin.mem_toFinset.mpr hS_ne.some_mem⟩
  have hx₀M : ν.real {x₀} = M := by
    refine le_antisymm (le_csSup hbdd ⟨x₀, rfl⟩) (csSup_le (Set.range_nonempty _) ?_)
    rintro _ ⟨y, rfl⟩
    by_cases hy : y ∈ S
    · exact hx₀_max y (hS_fin.mem_toFinset.mpr hy)
    · have hyS : ν.real {y} ≤ M / 2 := not_lt.mp hy
      have hxS : M / 2 < ν.real {x₀} := hS_fin.mem_toFinset.mp hx₀S
      linarith
  have hx₀_pos : 0 < x₀ := by
    by_contra hx0; push Not at hx0
    have h0 : ν {x₀} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hx0)).trans hsupp.le) bot_le
    have : M = 0 := by simp [← hx₀M, Measure.real, h0]
    exact hM_pos.ne' this
  obtain ⟨m, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by rintro rfl; push_cast at hk; linarith)
  have hstep (x : ℝ) (hx : ν.real {x} = M) : ν.real {ρ * x - (m : ℝ) * x₀} = M := by
    let μm : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ ν
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    let E : Set (Fin (m + 1) → ℝ) := {v | ∑ i, v i = ρ * x}
    have hEm : MeasurableSet E :=
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) (measurableSet_singleton _)
    have hE_eq : e.symm ⁻¹' E = {p : ℝ × (Fin m → ℝ) | p.1 + ∑ j, p.2 j = ρ * x} := by
      ext ⟨a, w⟩
      simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, e,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.sum_univ_succ, Fin.insertNth_apply_same]
      simp_rw [← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
    have hm_pre : MeasurableSet (e.symm ⁻¹' E) := e.symm.measurable hEm
    have hpi_eq : (Measure.pi fun _ : Fin (m + 1) ↦ ν) E = (ν.prod μm) (e.symm ⁻¹' E) := by
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0).symm
      simpa [μm, e] using (hmp.measure_preimage hEm.nullMeasurableSet).symm
    let φ : (Fin m → ℝ) → ℝ := fun w ↦ ν.real {ρ * x - ∑ j, w j}
    have hφ_eq (w : Fin m → ℝ) :
        φ w = (ν ((fun a ↦ (a, w)) ⁻¹' (e.symm ⁻¹' E))).toReal := by
      have hs : (fun a ↦ (a, w)) ⁻¹' (e.symm ⁻¹' E) = {ρ * x - ∑ j, w j} := by
        ext a; simp only [hE_eq, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ by rw [h]; ring⟩
      simp [φ, Measure.real, hs]
    have hφ_meas : Measurable φ := by
      simpa only [← funext hφ_eq] using
        (measurable_measure_prodMk_right (μ := ν) hm_pre).ennreal_toReal
    have hφ_bd (w : Fin m → ℝ) : φ w ≤ M := le_csSup hbdd ⟨_, rfl⟩
    have hφ_int : Integrable φ μm :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable 1
        (.of_forall fun w ↦ by
          dsimp only [φ]
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hI_eq : ∫ w, φ w ∂μm = (Measure.pi fun _ : Fin (m + 1) ↦ ν).real E := by
      have hof :
          ENNReal.ofReal (∫ w, φ w ∂μm) = (Measure.pi fun _ : Fin (m + 1) ↦ ν) E := by
        rw [ofReal_integral_eq_lintegral_ofReal hφ_int (.of_forall fun _ ↦ measureReal_nonneg)]
        rw [hpi_eq, Measure.prod_apply_symm hm_pre]
        refine lintegral_congr fun w ↦ ?_
        rw [hφ_eq w, ENNReal.ofReal_toReal (measure_ne_top ν _)]
      rw [Measure.real, ← hof,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
    have hM_le_I : M ≤ ∫ w, φ w ∂μm := by
      have h := hle x
      rw [hx, ← hI_eq] at h
      change M ≤ (1 - q) * M + q * ∫ w, φ w ∂μm at h
      nlinarith
    have hdiff0 : ∫ w, (M - φ w) ∂μm = 0 := by
      rw [integral_sub (integrable_const M) hφ_int, integral_const, smul_eq_mul,
        Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
      linarith [integral_mono hφ_int (integrable_const M) hφ_bd |>.trans_eq
        (by rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
          one_mul])]
    have hae_M : ∀ᵐ w ∂μm, φ w = M := by
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun w ↦ sub_nonneg.mpr (hφ_bd w))
        ((integrable_const M).sub hφ_int)).mp hdiff0
      filter_upwards [hae0] with w hw
      rw [Pi.zero_apply] at hw
      linarith
    have hpt_pos : μm {fun _ : Fin m ↦ x₀} ≠ 0 := by
      rw [show ({fun _ : Fin m ↦ x₀} : Set (Fin m → ℝ)) = Set.univ.pi fun _ ↦ {x₀} by
        ext w; simp [funext_iff]]
      rw [Measure.pi_pi]
      refine Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ?_
      intro h0
      have : M = 0 := by simp [← hx₀M, Measure.real, h0]
      exact hM_pos.ne' this
    have hw₀ : φ (fun _ ↦ x₀) = M := by
      by_contra hne
      have hnull : μm {w | φ w ≠ M} = 0 := ae_iff.mp hae_M
      exact hpt_pos (measure_mono_null (Set.singleton_subset_iff.mpr hne) hnull)
    simpa [φ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hw₀
  by_cases hm0 : m = 0
  · subst hm0
    have hρ1 : ρ < 1 := by simpa using hk
    let xseq : ℕ → ℝ := fun n ↦ ρ ^ n * x₀
    have hseq_M (n : ℕ) : ν.real {xseq n} = M := by
      induction n with
      | zero => simpa [xseq] using hx₀M
      | succ n ih =>
        have h := hstep (xseq n) ih
        simpa [xseq, pow_succ, mul_assoc, mul_comm ρ] using h
    have hanti : StrictAnti xseq := fun a b hab ↦
      mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hρ hρ1 hab) hx₀_pos
    let N : ℕ := Nat.floor (1 / M) + 1
    have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint fun n ↦ ({xseq n} : Set ℝ) :=
      fun a _ b _ hab ↦ Set.disjoint_singleton.mpr (fun h ↦ hab (hanti.injective h))
    have hsum_le : ∑ n ∈ Finset.range N, ν.real {xseq n} ≤ 1 := by
      rw [← measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
    have hsum_gt : 1 < ∑ n ∈ Finset.range N, ν.real {xseq n} := by
      simp_rw [hseq_M]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hgt : 1 / M < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one (1 / M)
      have := mul_lt_mul_of_pos_right hgt hM_pos
      rwa [one_div_mul_cancel hM_pos.ne'] at this
    linarith
  · by_cases hρm : ρ ≤ (m : ℝ)
    · have h1 := hstep x₀ hx₀M
      have hle0 : ρ * x₀ - (m : ℝ) * x₀ ≤ 0 := by nlinarith
      have hnull : ν {ρ * x₀ - (m : ℝ) * x₀} = 0 :=
        le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hle0)).trans hsupp.le) bot_le
      have hM0' : M = 0 := by simp [← h1, Measure.real, hnull]
      exact (hM_pos.ne' hM0').elim
    · have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm0)
      have hρ1 : 1 < ρ := hm_ge1.trans_lt (not_le.mp hρm)
      let d : ℝ := ((m : ℝ) + 1 - ρ) * x₀
      have hd_pos : 0 < d := mul_pos (by push_cast at hk; linarith) hx₀_pos
      let xseq : ℕ → ℝ := Nat.rec x₀ fun _ y ↦ ρ * y - (m : ℝ) * x₀
      have hseq_M (n : ℕ) : ν.real {xseq n} = M := by
        induction n with
        | zero => exact hx₀M
        | succ n ih => exact hstep (xseq n) ih
      have hseq_eq (n : ℕ) : xseq n = x₀ - (∑ j ∈ Finset.range n, ρ ^ j) * d := by
        induction n with
        | zero => simp [xseq]
        | succ n ih =>
          rw [show xseq (n + 1) = ρ * xseq n - (m : ℝ) * x₀ from rfl, ih,
            Finset.sum_range_succ']
          simp_rw [pow_succ', ← Finset.mul_sum]
          simp only [d]; ring
      obtain ⟨N, hN⟩ := exists_nat_gt (x₀ / d)
      have hxN_le : xseq N ≤ 0 := by
        rw [hseq_eq N]
        have hsum_ge : (N : ℝ) ≤ ∑ j ∈ Finset.range N, ρ ^ j := by
          calc (N : ℝ) = ∑ _ ∈ Finset.range N, (1 : ℝ) := by simp [nsmul_eq_mul]
            _ ≤ ∑ j ∈ Finset.range N, ρ ^ j :=
              Finset.sum_le_sum fun j _ ↦ one_le_pow₀ hρ1.le
        have hNd : x₀ < (N : ℝ) * d := (div_lt_iff₀ hd_pos).mp hN
        nlinarith
      have hnull : ν {xseq N} = 0 :=
        le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hxN_le)).trans hsupp.le) bot_le
      have hM0' : M = 0 := by simp [← hseq_M N, Measure.real, hnull]
      exact (hM_pos.ne' hM0').elim

/-- Atomlessness of `substLimit α r ρ` whenever its law satisfies a supercritical
self-convolution bound with `ρ < k` and `0 < q`. -/
theorem measure_substLimit_singleton_eq_zero {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (ι → ℕ)}
    {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : offspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (hnoext : ∀ i (k : κ i), p i k ≠ 0 → ∃ j, 0 < offspring i k j)
    (hpos0 : ∀ᵐ ω ∂μ, ∃ i, 0 < α 0 ω i)
    {k : ℕ} (hk : ρ < (k : ℝ)) {q : ℝ} (hq : 0 < q)
    (hle : ∀ x : ℝ, (μ.map (substLimit α r ρ)).real {x} ≤
      (1 - q) * sSup (Set.range fun y : ℝ ↦ (μ.map (substLimit α r ρ)).real {y}) +
        q * (Measure.pi fun _ : Fin k ↦ μ.map (substLimit α r ρ)).real
          {v : Fin k → ℝ | ∑ i, v i = ρ * x}) :
    ∀ x : ℝ, μ (substLimit α r ρ ⁻¹' {x}) = 0 := by
  have hm_lim : Measurable (substLimit α r ρ) :=
    measurable_substLimit (fun t ↦ (hproc.adapted t).mono (ℱ.le t) le_rfl) r ρ
  have : IsProbabilityMeasure (μ.map (substLimit α r ρ)) :=
    ⟨by rw [Measure.map_apply hm_lim MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsupp : (μ.map (substLimit α r ρ)) (Set.Iic 0) = 0 := by
    rw [Measure.map_apply hm_lim measurableSet_Iic]
    have hae : ∀ᵐ ω ∂μ, 0 < substLimit α r ρ ω := by
      filter_upwards [ae_substLimit_pos hproc hr hρ hM hnoext, hpos0] with ω h1 h2
      exact h1 h2
    exact measure_mono_null (fun ω hω ↦ not_lt.mpr hω) (ae_iff.mp hae)
  intro x
  rw [← Measure.map_apply hm_lim (measurableSet_singleton x)]
  exact measure_singleton_eq_zero_of_branching_le (μ.map (substLimit α r ρ)) hsupp
    (zero_lt_one.trans hρ) hk hq hle x

end Atomlessness

/-! ### 2. Canonical law decompositions and concrete Fin 2 witness -/

section CanonicalLaws

/-- One-step law decomposition for `substLimit` of `canonicalSubstProcess` starting from
configuration `m`: the distribution splits over the finite support of `branchStepPMF p offspring m`
with scaling factor `ρ⁻¹`. -/
theorem canonicalSubst_step1_law {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Finite (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) (r : ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (m : ι → ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    (canonicalSubstMeasure p) {ω | substLimit (canonicalSubstProcess offspring m) r ρ ω ∈ E} =
      ∑ y ∈ (finite_support_branchStepPMF p offspring m).toFinset,
        branchStepPMF p offspring m y *
          (canonicalSubstMeasure p)
            {ω | ρ⁻¹ * substLimit (canonicalSubstProcess offspring y) r ρ ω ∈ E} := by
  classical
  let ν := canonicalSubstMeasure p
  let βm := canonicalSubstProcess offspring m
  have hcanm := isStochasticSubstitutionProcess_canonicalSubstProcess p offspring m
  let S := (finite_support_branchStepPMF p offspring m).toFinset
  have hae_supp : ∀ᵐ ω ∂ν, βm 1 ω ∈ (branchStepPMF p offspring m).support := by
    filter_upwards [ae_mem_support_branchStepPMF hcanm 0] with ω hω
    simpa [βm, canonicalSubstProcess_zero] using hω
  have hU : {ω | substLimit βm r ρ ω ∈ E} =ᵐ[ν]
      ⋃ y ∈ S, ({ω | βm 1 ω = y} ∩ {ω | substLimit βm r ρ ω ∈ E}) := by
    filter_upwards [hae_supp] with ω hω
    refine ⟨fun h ↦ Set.mem_iUnion₂.mpr ⟨βm 1 ω,
      (Set.Finite.mem_toFinset _).mpr hω, rfl, h⟩,
      fun h ↦ by rcases Set.mem_iUnion₂.mp h with ⟨_, _, _, h0⟩; exact h0⟩
  rw [measure_congr hU, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy0 : branchStepPMF p offspring m y = 0
    · have hb : ν {ω | βm 1 ω = y} = 0 := by
        simpa [βm, canonicalSubstProcess_zero, hy0] using hcanm.branch_law 0 Set.univ .univ m y
      rw [hy0, zero_mul, measure_mono_null Set.inter_subset_left hb]
    · have hb : ν {ω | βm 1 ω = y} = branchStepPMF p offspring m y := by
        simpa [βm, canonicalSubstProcess_zero] using hcanm.branch_law 0 Set.univ .univ m y
      let A : Set (CanonicalSubstSample ι κ) := {ω | βm 1 ω = y}
      have hAm1 : MeasurableSet[(canonicalSubstFiltration κ) 1] A :=
        measurableSet_eq_const_of_measurable (hcanm.adapted 1) y
      have hshift_cond :=
        isStochasticSubstitutionProcess_cond (isStochasticSubstitutionProcess_shift hcanm) hAm1
      let νy := (ν A)⁻¹ • ν.restrict A
      have : IsProbabilityMeasure νy := ⟨by
        simp only [νy, smul_apply, smul_eq_mul, Measure.restrict_apply .univ, Set.univ_inter]
        exact ENNReal.inv_mul_cancel (by rwa [hb]) (measure_ne_top ν A)⟩
      have hinit_y : ∀ᵐ ω ∂νy, βm (0 + 1) ω = y := by
        rw [ae_iff]
        have hsub : {a | ¬βm 1 a = y} ∩ A = ∅ := by ext ω; simp [A]
        simp [νy, Measure.restrict_apply' ((canonicalSubstFiltration κ).le 1 A hAm1), hsub]
      have hmap_y := substLimit_comp_eq_canonical hshift_cond hinit_y r ρ
      have hm_eq :=
        congrArg (fun m0 : Measure ℝ ↦ m0 ((fun z : ℝ ↦ ρ⁻¹ * z) ⁻¹' E)) hmap_y
      have hm_pre : MeasurableSet ((fun z : ℝ ↦ ρ⁻¹ * z) ⁻¹' E) :=
        (measurable_const.mul measurable_id) hE
      have hmβ_y : Measurable (substLimit (canonicalSubstProcess offspring y) r ρ) :=
        measurable_substLimit (fun s ↦ ((isStochasticSubstitutionProcess_canonicalSubstProcess
          p offspring y).adapted s).mono ((canonicalSubstFiltration κ).le s) le_rfl) r ρ
      have hmβ_s : Measurable (substLimit (fun s ↦ βm (s + 1)) r ρ) :=
        measurable_substLimit (fun s ↦ (hcanm.adapted (s + 1)).mono
          ((canonicalSubstFiltration κ).le (s + 1)) le_rfl) r ρ
      rw [Measure.map_apply hmβ_s hm_pre, Measure.map_apply hmβ_y hm_pre] at hm_eq
      have hset_shift :
          substLimit (fun s ↦ βm (s + 1)) r ρ ⁻¹' ((fun z : ℝ ↦ ρ⁻¹ * z) ⁻¹' E) =
            {ω | substLimit βm r ρ ω ∈ E} := by
        ext ω; simp [Set.mem_preimage, substLimit_shift βm r hρ.ne', hρ.ne']
      rw [hset_shift] at hm_eq
      simp only [smul_apply, smul_eq_mul,
        Measure.restrict_apply' ((canonicalSubstFiltration κ).le 1 A hAm1),
        Set.inter_comm _ A] at hm_eq
      have hmul := congrArg (ν A * ·) hm_eq
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by rwa [hb]) (measure_ne_top ν A), one_mul, hb]
        at hmul
      exact hmul
  · intro y₁ _ y₂ _ hne; dsimp [Function.onFun]; rw [Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨h2, _⟩; exact hne (h1.symm.trans h2)
  · intro y _
    exact (measurableSet_eq_const_of_measurable ((hcanm.adapted 1).mono
      ((canonicalSubstFiltration κ).le 1) le_rfl) y).inter
      ((measurable_substLimit (fun s ↦ (hcanm.adapted s).mono
        ((canonicalSubstFiltration κ).le s) le_rfl) r ρ) hE)

/-- Additive convolution property of the canonical Kesten–Stigum limit law: starting from
`m₁ + m₂` gives the independent sum of the limit laws starting from `m₁` and `m₂`. -/
theorem canonicalSubst_map_add {ι : Type*} [Fintype ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    {ρ : ℝ} (hρ : 1 < ρ) (hM : offspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (m₁ m₂ : ι → ℕ) :
    (canonicalSubstMeasure p).map
        (substLimit (canonicalSubstProcess offspring (m₁ + m₂)) r ρ) =
      (((canonicalSubstMeasure p).map
          (substLimit (canonicalSubstProcess offspring m₁) r ρ)).prod
        ((canonicalSubstMeasure p).map
          (substLimit (canonicalSubstProcess offspring m₂) r ρ))).map
        (fun q : ℝ × ℝ ↦ q.1 + q.2) := by
  classical
  let ν := canonicalSubstMeasure p
  let β₁ := canonicalSubstProcess offspring m₁
  let β₂ := canonicalSubstProcess offspring m₂
  let ℱc := canonicalSubstFiltration κ
  have hcan₁ := isStochasticSubstitutionProcess_canonicalSubstProcess p offspring m₁
  have hcan₂ := isStochasticSubstitutionProcess_canonicalSubstProcess p offspring m₂
  have hsum := sum_isStochasticSubstitutionProcess hcan₁ hcan₂
  let α := fun t (ω : CanonicalSubstSample ι κ × CanonicalSubstSample ι κ) ↦
    β₁ t ω.1 + β₂ t ω.2
  have hinit : ∀ᵐ ω ∂(ν.prod ν), α 0 ω = m₁ + m₂ :=
    Filter.Eventually.of_forall fun ω ↦ by simp [α, β₁, β₂, canonicalSubstProcess_zero]
  have hmap := substLimit_comp_eq_canonical hsum hinit r ρ
  have hm₁ : Measurable (substLimit β₁ r ρ) :=
    measurable_substLimit (fun t ↦ (hcan₁.adapted t).mono (ℱc.le t) le_rfl) r ρ
  have hm₂ : Measurable (substLimit β₂ r ρ) :=
    measurable_substLimit (fun t ↦ (hcan₂.adapted t).mono (ℱc.le t) le_rfl) r ρ
  have hae_sum : ∀ᵐ ω ∂(ν.prod ν),
      substLimit α r ρ ω = substLimit β₁ r ρ ω.1 + substLimit β₂ r ρ ω.2 := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae
      (ae_tendsto_substLimit hcan₁ hr hρ hM)
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae
      (ae_tendsto_substLimit hcan₂ hr hρ hM)
    filter_upwards [h1, h2] with ω hω₁ hω₂
    have hadd_t (t : ℕ) :
        substMartingale α r ρ t ω =
          substMartingale β₁ r ρ t ω.1 + substMartingale β₂ r ρ t ω.2 := by
      simp [substMartingale_def, α, add_mul, Finset.sum_add_distrib, add_div]
    exact substLimit_eq_of_tendsto (by simpa only [hadd_t] using hω₁.add hω₂)
  have hmadd : Measurable (fun q : ℝ × ℝ ↦ q.1 + q.2) := measurable_fst.add measurable_snd
  rw [← hmap, Measure.map_congr hae_sum,
    Measure.map_prod_map (μa := ν) (μc := ν) (hf := hm₁) (hg := hm₂),
    Measure.map_map hmadd (hm₁.prodMap hm₂)]
  rfl

end CanonicalLaws

section Fin2Witnesses

private def fin2LimitProbs : ∀ _ : Fin 2, PMF (Fin 2) := fun _ ↦
  PMF.ofFintype ![((1 / 2 : NNReal) : ℝ≥0∞), ((1 / 2 : NNReal) : ℝ≥0∞)] (by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj, ← NNReal.coe_inj]
    push_cast; norm_num)

private def fin2LimitOffspring : ∀ _ : Fin 2, Fin 2 → (Fin 2 → ℕ)
  | _, 0 => ![2, 0]
  | _, 1 => ![2, 2]

private lemma fin2Limit_props :
    let M := offspringMeanMatrix fin2LimitProbs fin2LimitOffspring
    let r : Fin 2 → ℝ := ![1, 1]
    let l : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    M.IsPrimitive ∧ Matrix.perronRoot M = 3 ∧
      (∀ i, 0 < r i) ∧ (∀ i, 0 < l i) ∧ l ⬝ᵥ r = 1 ∧
      M *ᵥ r = (3 : ℝ) • r ∧ l ᵥ* M = (3 : ℝ) • l ∧
      (∀ i k, fin2LimitProbs i k ≠ 0 → ∃ j, 0 < fin2LimitOffspring i k j) := by
  intro M r l
  have hM_entry (i j : Fin 2) : M i j = if j = 0 then 2 else 1 := by
    fin_cases j
    · simp [M, offspringMeanMatrix_apply, fin2LimitProbs, fin2LimitOffspring, Fin.sum_univ_two]
      norm_num
    · simp [M, offspringMeanMatrix_apply, fin2LimitProbs, fin2LimitOffspring, Fin.sum_univ_two]
  have hprim : M.IsPrimitive := by
    refine ⟨fun i j ↦ ?_, ⟨1, one_pos, fun i j ↦ ?_⟩⟩
    · rw [hM_entry]; split_ifs <;> positivity
    · rw [pow_one, hM_entry]; split_ifs <;> positivity
  have hMr : M *ᵥ r = (3 : ℝ) • r := by
    ext i; fin_cases i <;>
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM_entry, r]; norm_num
  have hlM : l ᵥ* M = (3 : ℝ) • l := by
    ext j; fin_cases j <;>
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hM_entry, l]; norm_num
  have hr_pos : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hl_pos : ∀ i, 0 < l i := fun i ↦ by fin_cases i <;> norm_num [l]
  have hlr : l ⬝ᵥ r = 1 := by simp [dotProduct, Fin.sum_univ_two, l, r]; norm_num
  have hroot : Matrix.perronRoot M = 3 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hprim.isIrreducible (by norm_num) hr_pos hMr
  have hnoext : ∀ i k, fin2LimitProbs i k ≠ 0 → ∃ j, 0 < fin2LimitOffspring i k j := by
    intro i k _; fin_cases k <;> exact ⟨0, by simp [fin2LimitOffspring]⟩
  exact ⟨hprim, hroot, hr_pos, hl_pos, hlr, hMr, hlM, hnoext⟩

private lemma nontrivial_canonicalSubstSample_fin2Limit :
    Nontrivial (CanonicalSubstSample (Fin 2) (fun _ ↦ Fin 2)) :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ zero_ne_one (congrFun (congrFun h (0, 0, 0)) 0)⟩

/-- Non-vacuity witness on `Fin 2` demonstrating atomlessness of `substLimit` via
`measure_substLimit_singleton_eq_zero` with `ρ = 3 < 4` and `q = 1 / 2`. -/
theorem witness_fin2_atomless_criterion :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (p : ∀ _ : Fin 2, PMF (Fin 2))
      (offspring : ∀ _ : Fin 2, Fin 2 → (Fin 2 → ℕ)) (α : ℕ → Ω → (Fin 2 → ℕ))
      (r : Fin 2 → ℝ) (ρ : ℝ),
      IsStochasticSubstitutionProcess ℱ μ p offspring α ∧
      (offspringMeanMatrix p offspring).IsPrimitive ∧ 1 < ρ ∧
      (∀ i, 0 < r i) ∧ offspringMeanMatrix p offspring *ᵥ r = ρ • r ∧
      (∀ᵐ ω ∂μ, 0 < substLimit α r ρ ω) ∧
      ∀ x : ℝ, μ (substLimit α r ρ ⁻¹' {x}) = 0 := by
  let r : Fin 2 → ℝ := ![1, 1]
  let ν := canonicalSubstMeasure fin2LimitProbs
  let α := canonicalSubstProcess fin2LimitOffspring ![1, 0]
  let law (m : Fin 2 → ℕ) : Measure ℝ :=
    ν.map (substLimit (canonicalSubstProcess fin2LimitOffspring m) r 3)
  have hproc := isStochasticSubstitutionProcess_canonicalSubstProcess
    fin2LimitProbs fin2LimitOffspring ![1, 0]
  obtain ⟨hprim, _, hr, _, _, hMr, _, hnoext⟩ := fin2Limit_props
  have hρ : (1 : ℝ) < 3 := by norm_num
  have hρ0 : (0 : ℝ) < 3 := by norm_num
  have hm_law (m : Fin 2 → ℕ) :
      Measurable (substLimit (canonicalSubstProcess fin2LimitOffspring m) r 3) :=
    measurable_substLimit (fun t ↦
      ((isStochasticSubstitutionProcess_canonicalSubstProcess
        fin2LimitProbs fin2LimitOffspring m).adapted t).mono
          ((canonicalSubstFiltration _).le t) le_rfl) r 3
  have hprob (m : Fin 2 → ℕ) : IsProbabilityMeasure (law m) :=
    ⟨by dsimp only [law]; rw [Measure.map_apply (hm_law m) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hbranch_unit (i : Fin 2) :
      branchStepPMF fin2LimitProbs fin2LimitOffspring (Pi.single i 1) =
        (fin2LimitProbs 0).map (fin2LimitOffspring 0) := by
    have hb : ∀ (j : Fin 2), branchStepPMF fin2LimitProbs fin2LimitOffspring (Pi.single j 1) =
        (fin2LimitProbs j).map (fin2LimitOffspring j) := fun j ↦ by
      rw [branchStepPMF_def, show (Finset.univ : Finset (Fin 2)) = {0, 1} from by decide,
        Finset.fold_insert (by decide), Finset.fold_singleton]
      fin_cases j <;> simp
    rw [hb i]
    have hp : fin2LimitProbs 1 = fin2LimitProbs 0 := rfl
    have ho : fin2LimitOffspring 1 = fin2LimitOffspring 0 := by ext k j; fin_cases k <;> rfl
    fin_cases i
    · rfl
    · simp only [Fin.mk_one, Fin.isValue] at *; rw [hp, ho]
  have hstep1 (m : Fin 2 → ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
      law m E =
        ∑ y ∈ (finite_support_branchStepPMF fin2LimitProbs fin2LimitOffspring m).toFinset,
          branchStepPMF fin2LimitProbs fin2LimitOffspring m y *
            law y ((fun z ↦ (3 : ℝ)⁻¹ * z) ⁻¹' E) := by
    dsimp only [law, ν]; rw [Measure.map_apply (hm_law m) hE]
    refine (canonicalSubst_step1_law fin2LimitProbs fin2LimitOffspring r hρ0 m hE).trans ?_
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hmul3 : Measurable (fun z : ℝ ↦ (3 : ℝ)⁻¹ * z) :=
      measurable_const.mul measurable_id
    rw [Measure.map_apply (hm_law y) (hmul3 hE)]; rfl
  have hlaw01 : law ![0, 1] = law ![1, 0] := by
    ext E hE
    have h0 : (![0, 1] : Fin 2 → ℕ) = Pi.single 1 1 := by ext i; fin_cases i <;> rfl
    have h1 : (![1, 0] : Fin 2 → ℕ) = Pi.single 0 1 := by ext i; fin_cases i <;> rfl
    have hbr : branchStepPMF fin2LimitProbs fin2LimitOffspring ![0, 1] =
        branchStepPMF fin2LimitProbs fin2LimitOffspring ![1, 0] := by
      rw [h0, h1, hbranch_unit 1, hbranch_unit 0]
    rw [hstep1 ![0, 1] hE, hstep1 ![1, 0] hE]
    simp_rw [hbr]
  have hsupp10 :
      (finite_support_branchStepPMF fin2LimitProbs fin2LimitOffspring ![1, 0]).toFinset =
        {![2, 0], ![2, 2]} := by
    have h1 : (![1, 0] : Fin 2 → ℕ) = Pi.single 0 1 := by ext i; fin_cases i <;> rfl
    ext y
    rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, h1, hbranch_unit 0, PMF.map_apply,
      tsum_fintype, Fin.sum_univ_two]
    simp only [fin2LimitProbs, fin2LimitOffspring, PMF.ofFintype_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hne
      by_cases hy0 : y = ![2, 0]
      · exact Or.inl hy0
      · by_cases hy1 : y = ![2, 2]
        · exact Or.inr hy1
        · exfalso; apply hne; simp [hy0, hy1]
    · rintro (rfl | rfl) <;> simp [Ne.symm (by decide : ![2, 0] ≠ (![2, 2] : Fin 2 → ℕ))]
  have hpmf10_20 : branchStepPMF fin2LimitProbs fin2LimitOffspring ![1, 0] ![2, 0] = 1 / 2 := by
    have h1 : (![1, 0] : Fin 2 → ℕ) = Pi.single 0 1 := by ext i; fin_cases i <;> rfl
    rw [h1, hbranch_unit 0, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
    simp [fin2LimitProbs, fin2LimitOffspring, show ![2, 0] ≠ (![2, 2] : Fin 2 → ℕ) by decide]
  have hpmf10_22 : branchStepPMF fin2LimitProbs fin2LimitOffspring ![1, 0] ![2, 2] = 1 / 2 := by
    have h1 : (![1, 0] : Fin 2 → ℕ) = Pi.single 0 1 := by ext i; fin_cases i <;> rfl
    rw [h1, hbranch_unit 0, PMF.map_apply, tsum_fintype, Fin.sum_univ_two]
    simp [fin2LimitProbs, fin2LimitOffspring, show ![2, 2] ≠ (![2, 0] : Fin 2 → ℕ) by decide]
  have hlaw_add (m₁ m₂ : Fin 2 → ℕ) :
      law (m₁ + m₂) = ((law m₁).prod (law m₂)).map (fun q : ℝ × ℝ ↦ q.1 + q.2) :=
    canonicalSubst_map_add fin2LimitProbs fin2LimitOffspring hr hρ hMr m₁ m₂
  let sumLaw (k : ℕ) : Measure ℝ :=
    (Measure.pi fun _ : Fin k ↦ law ![1, 0]).map (fun v ↦ ∑ i, v i)
  have hmadd : Measurable (fun q : ℝ × ℝ ↦ q.1 + q.2) := measurable_fst.add measurable_snd
  have : IsProbabilityMeasure (law ![1, 0]) := hprob ![1, 0]
  have hsumLaw_succ (k : ℕ) :
      sumLaw (k + 1) = ((law ![1, 0]).prod (sumLaw k)).map (fun q : ℝ × ℝ ↦ q.1 + q.2) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ law ![1, 0]) 0).symm
    have hm1 : Measurable (fun v : Fin (k + 1) → ℝ ↦ ∑ i, v i) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have hm2 : Measurable (fun v : Fin k → ℝ ↦ ∑ i, v i) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    dsimp only [sumLaw]
    rw [← hmp.map_eq, Measure.map_map hm1 e.symm.measurable,
      show (law ![1, 0]).prod
          ((Measure.pi fun _ : Fin k ↦ law ![1, 0]).map fun v ↦ ∑ i, v i) =
        ((law ![1, 0]).map id).prod
          ((Measure.pi fun _ : Fin k ↦ law ![1, 0]).map fun v ↦ ∑ i, v i)
        by rw [Measure.map_id],
      Measure.map_prod_map (μa := law ![1, 0]) (μc := Measure.pi fun _ : Fin k ↦ law ![1, 0])
        (hf := measurable_id) (hg := hm2),
      Measure.map_map hmadd (measurable_id.prodMap hm2)]
    congr 1; ext ⟨a, w⟩
    simp only [Function.comp_apply, Prod.map_apply, id_eq, e,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.sum_univ_succ, Fin.insertNth_apply_same]
    simp_rw [← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
  have hlaw20_bd (z : ℝ) :
      (law ![2, 0]).real {z} ≤ sSup (Set.range fun y : ℝ ↦ (law ![1, 0]).real {y}) := by
    have h20 : (![2, 0] : Fin 2 → ℕ) = ![1, 0] + ![1, 0] := by ext i; fin_cases i <;> decide
    rw [h20, hlaw_add, Measure.real, Measure.map_apply hmadd (measurableSet_singleton z)]
    have hmS : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 = z} := hmadd (measurableSet_singleton z)
    change (((law ![1, 0]).prod (law ![1, 0])) {q : ℝ × ℝ | q.1 + q.2 = z}).toReal ≤ _
    rw [Measure.prod_apply hmS]
    let M := sSup (Set.range fun y : ℝ ↦ (law ![1, 0]).real {y})
    have hbdd : BddAbove (Set.range fun y : ℝ ↦ (law ![1, 0]).real {y}) :=
      ⟨1, by rintro _ ⟨y, rfl⟩; exact measureReal_le_one⟩
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg.trans (le_csSup hbdd ⟨0, rfl⟩)
    have hle_M :
        ∫⁻ a, law ![1, 0] ((Prod.mk a) ⁻¹' {q : ℝ × ℝ | q.1 + q.2 = z})
          ∂law ![1, 0] ≤ ENNReal.ofReal M := by
      calc
        ∫⁻ a, law ![1, 0] ((Prod.mk a) ⁻¹' {q : ℝ × ℝ | q.1 + q.2 = z}) ∂law ![1, 0]
          ≤ ∫⁻ _, ENNReal.ofReal M ∂law ![1, 0] := by
            refine lintegral_mono fun a ↦ ?_
            have hs : (Prod.mk a) ⁻¹' {q : ℝ × ℝ | q.1 + q.2 = z} = {z - a} := by
              ext b; simp [eq_sub_iff_add_eq']
            rw [hs, ← ENNReal.ofReal_toReal (measure_ne_top (law ![1, 0]) _)]
            exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨z - a, rfl⟩)
        _ = ENNReal.ofReal M := by simp [(hprob ![1, 0]).measure_univ]
    exact ENNReal.toReal_le_of_le_ofReal hM_nn hle_M
  have hlaw22_eq : law ![2, 2] = sumLaw 4 := by
    have h22 : (![2, 2] : Fin 2 → ℕ) = ![0, 1] + (![0, 1] + (![1, 0] + ![1, 0])) := by
      ext i; fin_cases i <;> decide
    have hsum0 : sumLaw 0 = Measure.dirac 0 := by
      dsimp only [sumLaw]
      rw [show (fun v : Fin 0 → ℝ ↦ ∑ i, v i) = fun _ ↦ 0 from funext fun _ ↦ by simp,
        Measure.map_const]
      simp
    have hsum1 : sumLaw 1 = law ![1, 0] := by
      have hm0 : Measurable (fun a : ℝ ↦ (a, (0 : ℝ))) :=
        measurable_id.prodMk measurable_const
      rw [hsumLaw_succ 0, hsum0, Measure.prod_dirac, Measure.map_map hmadd hm0,
        show ((fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ fun a ↦ (a, 0)) = id by ext a; simp,
        Measure.map_id]
    have hsum2 :
        sumLaw 2 = ((law ![1, 0]).prod (law ![1, 0])).map (fun q : ℝ × ℝ ↦ q.1 + q.2) := by
      rw [hsumLaw_succ 1, hsum1]
    have hsum3 :
        sumLaw 3 = ((law ![1, 0]).prod (sumLaw 2)).map (fun q : ℝ × ℝ ↦ q.1 + q.2) :=
      hsumLaw_succ 2
    have hsum4 :
        sumLaw 4 = ((law ![1, 0]).prod (sumLaw 3)).map (fun q : ℝ × ℝ ↦ q.1 + q.2) :=
      hsumLaw_succ 3
    rw [h22, hlaw_add, hlaw_add, hlaw_add, hlaw01, ← hsum2, ← hsum3, ← hsum4]
  have hle_atom (x : ℝ) :
      (law ![1, 0]).real {x} ≤
        (1 - (1 / 2 : ℝ)) * sSup (Set.range fun y : ℝ ↦ (law ![1, 0]).real {y}) +
          (1 / 2 : ℝ) * (Measure.pi fun _ : Fin 4 ↦ law ![1, 0]).real
            {v : Fin 4 → ℝ | ∑ i, v i = 3 * x} := by
    have h1 := hstep1 ![1, 0] (measurableSet_singleton x)
    rw [hsupp10, Finset.sum_pair (by decide : ![2, 0] ≠ (![2, 2] : Fin 2 → ℕ)),
      hpmf10_20, hpmf10_22] at h1
    have hpre : (fun z : ℝ ↦ (3 : ℝ)⁻¹ * z) ⁻¹' {x} = {3 * x} := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h]; ring⟩
    rw [hpre] at h1
    have hreal := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hhalf] at hreal
    have h22_real : (law ![2, 2]).real {3 * x} =
        (Measure.pi fun _ : Fin 4 ↦ law ![1, 0]).real
          {v : Fin 4 → ℝ | ∑ i, v i = 3 * x} := by
      rw [hlaw22_eq]; dsimp only [sumLaw]
      rw [Measure.real, Measure.real,
        Measure.map_apply (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
          (measurableSet_singleton _)]
      rfl
    have hbd20 := hlaw20_bd (3 * x)
    change (law ![1, 0]).real {x} =
      (1 / 2 : ℝ) * (law ![2, 0]).real {3 * x} +
        (1 / 2 : ℝ) * (law ![2, 2]).real {3 * x} at hreal
    rw [hreal, h22_real]
    linarith
  have hpos0 : ∀ᵐ ω ∂ν, ∃ i, 0 < α 0 ω i :=
    .of_forall fun _ ↦ ⟨0, by simp [α, canonicalSubstProcess_zero]⟩
  have hpos :=
    (ae_substLimit_pos hproc hr hρ hMr hnoext).and hpos0 |>.mono fun ω ⟨h1, h2⟩ ↦ h1 h2
  have hatom := measure_substLimit_singleton_eq_zero hproc hr hρ hMr hnoext hpos0
    (by norm_num : (3 : ℝ) < (4 : ℕ)) (by norm_num : (0 : ℝ) < 1 / 2) hle_atom
  exact ⟨CanonicalSubstSample (Fin 2) (fun _ ↦ Fin 2),
    nontrivial_canonicalSubstSample_fin2Limit,
    inferInstance, canonicalSubstFiltration _, ν, inferInstance,
    fin2LimitProbs, fin2LimitOffspring, α, r, 3,
    hproc, hprim, hρ, hr, hMr, hpos, hatom⟩

end Fin2Witnesses

end ProbabilityTheory
