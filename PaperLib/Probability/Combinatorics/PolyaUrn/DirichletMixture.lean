module

public import PaperLib.Probability.Combinatorics.PolyaUrn.Basic
public import PaperLib.Probability.RandomMeasure.DirichletProcess
public import TauCeti.Probability.DeFinetti.ViaL2.ConditionallyIID

import PaperLib.Probability.RandomMeasure.StickBreaking
import TauCeti.Probability.DeFinetti.Theorem
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Exchangeability.ConditionallyIID.Construct
import TauCeti.Probability.Exchangeability.ConditionallyIID.Implications
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Dirichlet Process Characterization and Partition Mixture Priors

This module formalizes Dirichlet process and partition mixture prior characterizations for
measure-valued Pólya urn sequences:

1. **Path-law uniqueness for MVPS** (`PaperLib.ProbabilityTheory.prefixLaw_eq_of_isMVPS`,
   `PaperLib.ProbabilityTheory.pathLaw_eq_of_isMVPS`): any two processes satisfying
   `IsMVPS P X θ ν R` for common `(θ, ν, R)` have identical finite-prefix laws and hence identical
   path laws.
2. **Blackwell--MacQueen / Lo characterization**
   (`PaperLib.ProbabilityTheory.isDirichletProcess_of_conditionallyIIDWith_diracMVPS`,
   `PaperLib.ProbabilityTheory.exists_conditionallyIIDWith_isDirichletProcess_of_diracMVPS`,
   `PaperLib.ProbabilityTheory.isDirichletProcess_tailConditionalProbabilityMeasure_of_diracMVPS`):
   any directing measure of an exchangeable Dirac-kernel
   `IsMVPS P X θ ν (Kernel.deterministic id _)` is a Dirichlet process with base measure
   `ENNReal.ofReal θ • ν`.
3. **Countable-partition mixture prior** (`PaperLib.ProbabilityTheory.partitionCondKernel`,
   `PaperLib.ProbabilityTheory.coarsenPartitionMeasure`,
   `PaperLib.ProbabilityTheory.coarsenPartitionProba`,
   `PaperLib.ProbabilityTheory.isMVPS_of_conditionallyIIDWith_coarsenPartition`,
   `PaperLib.ProbabilityTheory.exists_dirichletMixture_isMVPS_and_pathLaw_eq`):
   for a countable measurable partition `(D_k)` of positive `ν`-mass, conditionally i.i.d. sampling
   from `∑_k Ptilde(D_k) • ν[|D_k]` with `Ptilde ~ DP(θ ν)` produces an exchangeable
   `IsMVPS P' X' θ ν (partitionCondKernel ν D hD_meas)`, and every `IsMVPS` with this kernel shares
   its path law.

## Main declarations

- `PaperLib.ProbabilityTheory.prefixLaw_eq_of_isMVPS`,
  `PaperLib.ProbabilityTheory.pathLaw_eq_of_isMVPS`
- `PaperLib.ProbabilityTheory.isDirichletProcess_of_conditionallyIIDWith_diracMVPS`,
  `PaperLib.ProbabilityTheory.exists_conditionallyIIDWith_isDirichletProcess_of_diracMVPS`,
  `PaperLib.ProbabilityTheory.isDirichletProcess_tailConditionalProbabilityMeasure_of_diracMVPS`
- `PaperLib.ProbabilityTheory.partitionCondKernel`,
  `PaperLib.ProbabilityTheory.partitionCondKernel_def`,
  `PaperLib.ProbabilityTheory.partitionCondKernel_apply_of_mem`,
  `PaperLib.ProbabilityTheory.isMarkovKernel_partitionCondKernel`
- `PaperLib.ProbabilityTheory.coarsenPartitionMeasure`,
  `PaperLib.ProbabilityTheory.coarsenPartitionProba`,
  `PaperLib.ProbabilityTheory.coarsenPartitionProba_coe`,
  `PaperLib.ProbabilityTheory.measurable_coarsenPartitionMeasure`,
  `PaperLib.ProbabilityTheory.measurable_coarsenPartitionProba`
- `PaperLib.ProbabilityTheory.isMVPS_of_conditionallyIIDWith_coarsenPartition`,
  `PaperLib.ProbabilityTheory.exists_dirichletMixture_isMVPS_and_pathLaw_eq`
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Finset ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Path-law uniqueness for MVPS -/

section PathLawUniqueness

private lemma measurable_prefixSnoc {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (fun p : (Fin n → α) × α ↦ Fin.snoc (α := fun _ ↦ α) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  cases i using Fin.lastCases with
  | cast j =>
    have h : (fun p : (Fin n → α) × α ↦ Fin.snoc (α := fun _ ↦ α) p.1 p.2 j.castSucc) =
        (fun x : Fin n → α ↦ x j) ∘ Prod.fst := by
      funext p
      simp
    rw [h]
    exact (measurable_pi_apply j).comp measurable_fst
  | last =>
    have h : (fun p : (Fin n → α) × α ↦ Fin.snoc (α := fun _ ↦ α) p.1 p.2 (Fin.last n)) =
        Prod.snd := by
      funext p
      simp
    rw [h]
    exact measurable_snd

private def prefixSnocEquiv (α : Type*) [MeasurableSpace α] (n : ℕ) :
    ((Fin n → α) × α) ≃ᵐ (Fin (n + 1) → α) where
  toFun p := Fin.snoc (α := fun _ ↦ α) p.1 p.2
  invFun x := (fun i : Fin n ↦ x i.castSucc, x (Fin.last n))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv x := by
    ext i
    cases i using Fin.lastCases with
    | cast j => simp
    | last => simp
  measurable_toFun := measurable_prefixSnoc n
  measurable_invFun :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply _)

private lemma prefixSnocEquiv_apply {α : Type*} [MeasurableSpace α] (n : ℕ)
    (p : (Fin n → α) × α) :
    prefixSnocEquiv α n p = Fin.snoc p.1 p.2 :=
  rfl

private lemma prefixSnocEquiv_comp_prefix_last {Ω α : Type*} [MeasurableSpace α]
    (X : ℕ → Ω → α) (n : ℕ) :
    (fun ω ↦ prefixSnocEquiv α n (fun i : Fin n ↦ X i.val ω, X n ω)) =
      fun ω (i : Fin (n + 1)) ↦ X i.val ω := by
  ext ω i
  rw [prefixSnocEquiv_apply]
  cases i using Fin.lastCases with
  | cast j => simp
  | last => simp

private lemma prefixLaw_one_map_funUnique {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α} {R : Kernel α α}
    (h : IsMVPS P X θ ν R) :
    (TauCeti.Probability.prefixLaw P X 1).map (MeasurableEquiv.funUnique (Fin 1) α) = ν := by
  let e₁ : (Fin 1 → α) ≃ᵐ α := MeasurableEquiv.funUnique (Fin 1) α
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    AEMeasurable.map_map_of_aemeasurable e₁.measurable.aemeasurable
      (AEMeasurable.of_eval fun i ↦ h.aemeasurable i.val)]
  have hcomp : (⇑e₁ ∘ fun ω (i : Fin 1) ↦ X i.val ω) = X 0 := rfl
  rw [hcomp, h.hasLaw_zero.map_eq]

private lemma prefixLaw_succ_eq_compProd {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α} {R : Kernel α α}
    (h : IsMVPS P X θ ν R) {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.Probability.prefixLaw P X (n + 1) =
      ((TauCeti.Probability.prefixLaw P X n) ⊗ₘ mvpsPredictiveKernel n θ ν R).map
        (prefixSnocEquiv α n) := by
  have hcd := h.hasCondDistrib hn
  have hZ : AEMeasurable (fun ω (i : Fin n) ↦ X i.val ω) P :=
    AEMeasurable.of_eval fun i ↦ h.aemeasurable i.val
  have h_eq : P.map (fun ω ↦ (fun i : Fin n ↦ X i.val ω, X n ω)) =
      (TauCeti.Probability.prefixLaw P X n) ⊗ₘ mvpsPredictiveKernel n θ ν R := by
    simpa [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def] using hcd.map_eq
  have h_push := congrArg (Measure.map (prefixSnocEquiv α n)) h_eq
  rw [AEMeasurable.map_map_of_aemeasurable (prefixSnocEquiv α n).measurable.aemeasurable
    (hZ.prodMk (h.aemeasurable n))] at h_push
  change P.map (fun ω ↦ prefixSnocEquiv α n (fun i : Fin n ↦ X i.val ω, X n ω)) = _ at h_push
  rwa [prefixSnocEquiv_comp_prefix_last X n, ← TauCeti.Probability.blockLaw_def,
    ← TauCeti.Probability.prefixLaw_def] at h_push

/-- **Prefix-law uniqueness for MVPS**: any two processes satisfying `IsMVPS P₁ X₁ θ ν R` and
`IsMVPS P₂ X₂ θ ν R` with common parameters `(θ, ν, R)` have identical finite-prefix laws
`prefixLaw P₁ X₁ n = prefixLaw P₂ X₂ n` for every `n : ℕ`. -/
theorem prefixLaw_eq_of_isMVPS {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℕ → Ω₁ → α} {X₂ : ℕ → Ω₂ → α} {θ : ℝ} {ν : Measure α} {R : Kernel α α}
    (h₁ : IsMVPS P₁ X₁ θ ν R) (h₂ : IsMVPS P₂ X₂ θ ν R) (n : ℕ) :
    TauCeti.Probability.prefixLaw P₁ X₁ n = TauCeti.Probability.prefixLaw P₂ X₂ n := by
  have hP₁ : IsProbabilityMeasure P₁ := h₁.isProbabilityMeasure
  have hP₂ : IsProbabilityMeasure P₂ := h₂.isProbabilityMeasure
  induction n with
  | zero =>
    have hprob₁ : IsProbabilityMeasure (TauCeti.Probability.prefixLaw P₁ X₁ 0) := ⟨by
      have hae₁ : AEMeasurable (fun ω (i : Fin 0) ↦ X₁ i.val ω) P₁ :=
        AEMeasurable.of_eval fun i ↦ h₁.aemeasurable i.val
      rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
        Measure.map_apply_of_aemeasurable hae₁ MeasurableSet.univ]
      simp⟩
    have hprob₂ : IsProbabilityMeasure (TauCeti.Probability.prefixLaw P₂ X₂ 0) := ⟨by
      have hae₂ : AEMeasurable (fun ω (i : Fin 0) ↦ X₂ i.val ω) P₂ :=
        AEMeasurable.of_eval fun i ↦ h₂.aemeasurable i.val
      rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
        Measure.map_apply_of_aemeasurable hae₂ MeasurableSet.univ]
      simp⟩
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
      rw [hs, measure_univ, measure_univ]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · let e₁ : (Fin 1 → α) ≃ᵐ α := MeasurableEquiv.funUnique (Fin 1) α
      have h_eq : (TauCeti.Probability.prefixLaw P₁ X₁ 1).map e₁ =
          (TauCeti.Probability.prefixLaw P₂ X₂ 1).map e₁ :=
        (prefixLaw_one_map_funUnique h₁).trans (prefixLaw_one_map_funUnique h₂).symm
      have h_back := congrArg (Measure.map e₁.symm) h_eq
      simpa [Measure.map_map e₁.symm.measurable e₁.measurable] using h_back
    · rw [prefixLaw_succ_eq_compProd h₁ hn, prefixLaw_succ_eq_compProd h₂ hn, ih]

/-- **Path-law uniqueness for MVPS**: any two processes satisfying `IsMVPS P₁ X₁ θ ν R` and
`IsMVPS P₂ X₂ θ ν R` with common parameters `(θ, ν, R)` have identical path laws
`pathLaw P₁ X₁ = pathLaw P₂ X₂`. -/
theorem pathLaw_eq_of_isMVPS {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℕ → Ω₁ → α} {X₂ : ℕ → Ω₂ → α} {θ : ℝ} {ν : Measure α} {R : Kernel α α}
    (h₁ : IsMVPS P₁ X₁ θ ν R) (h₂ : IsMVPS P₂ X₂ θ ν R) :
    TauCeti.Probability.pathLaw P₁ X₁ = TauCeti.Probability.pathLaw P₂ X₂ := by
  have hP₁ : IsProbabilityMeasure P₁ := h₁.isProbabilityMeasure
  have hfin : IsFiniteMeasure (TauCeti.Probability.pathLaw P₁ X₁) := by
    rw [TauCeti.Probability.pathLaw_def]
    infer_instance
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun n ↦ ?_
  rw [TauCeti.Probability.map_prefixProj_pathLaw P₁ (AEMeasurable.of_eval h₁.aemeasurable) n,
    TauCeti.Probability.map_prefixProj_pathLaw P₂ (AEMeasurable.of_eval h₂.aemeasurable) n]
  exact prefixLaw_eq_of_isMVPS h₁ h₂ n

end PathLawUniqueness

/-! ### 2. Blackwell--MacQueen / Lo Dirichlet process characterization -/

section BlackwellMacQueen

private lemma gamma_add_natCast_div {z : ℝ} (hz : 0 < z) (n : ℕ) :
    Real.Gamma (z + n) / Real.Gamma z = ∏ r ∈ Finset.range n, (z + r) := by
  induction n with
  | zero =>
    simp [(Real.Gamma_pos_of_pos hz).ne']
  | succ n ih =>
    have hzn : z + (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hzn, mul_div_assoc, ih,
      Finset.prod_range_succ, mul_comm]

private lemma dirichletMeasure_prod_pow_risingFactorial {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {θ : ℝ} (hθ_sum : ∑ i, a i = θ) (m : ι → ℕ) :
    ∫ x, (∏ i : ι, x i ^ m i) ∂TauCeti.Probability.dirichletMeasure a =
      (∏ i : ι, ∏ r ∈ Finset.range (m i), (a i + r)) /
        (∏ s ∈ Finset.range (∑ i, m i), (θ + s)) := by
  have hθ_pos : 0 < θ := hθ_sum ▸ Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  rw [TauCeti.Probability.integral_prod_pow_dirichletMeasure ha m, hθ_sum]
  have hsum_cast : (∑ i : ι, (m i : ℝ)) = ((∑ i : ι, m i : ℕ) : ℝ) := by
    simp
  rw [hsum_cast]
  have hden : Real.Gamma θ / Real.Gamma (θ + ((∑ i : ι, m i : ℕ) : ℝ)) =
      (∏ s ∈ Finset.range (∑ i, m i), (θ + s))⁻¹ := by
    rw [← gamma_add_natCast_div hθ_pos (∑ i, m i), inv_div]
  have hnum : (∏ i : ι, Real.Gamma (a i + m i) / Real.Gamma (a i)) =
      ∏ i : ι, ∏ r ∈ Finset.range (m i), (a i + r) :=
    Finset.prod_congr rfl fun i _ ↦ gamma_add_natCast_div (ha i) (m i)
  rw [hden, hnum, inv_mul_eq_div]

private lemma diracMVPS_real_cylinder_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α}
    (hmvps : IsMVPS P X θ ν (Kernel.deterministic id measurable_id))
    {k : ℕ} {A : Fin k → Set α} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) :
    ∀ (M : ℕ) (idx : Fin M → Fin k),
      P.real {ω | ∀ j : Fin M, X j.val ω ∈ A (idx j)} =
        (∏ i : Fin k,
            ∏ r ∈ Finset.range (Finset.univ.filter fun j : Fin M ↦ idx j = i).card,
              ((ENNReal.ofReal θ • ν).real (A i) + r)) /
          (∏ s ∈ Finset.range M, (θ + s)) := by
  classical
  have hP := hmvps.isProbabilityMeasure
  have hθ := hmvps.pos
  have hν := hmvps.isProbabilityMeasure_base
  have ha_eq (i : Fin k) : (ENNReal.ofReal θ • ν).real (A i) = θ * ν.real (A i) := by
    simp [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ.le]
  intro M
  induction M with
  | zero =>
    intro idx
    have hset : {ω | ∀ j : Fin 0, X j.val ω ∈ A (idx j)} = Set.univ := by
      ext ω
      simp
    rw [hset, probReal_univ]
    simp
  | succ n ih =>
    intro idx
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hset : {ω | ∀ j : Fin 1, X j.val ω ∈ A (idx j)} = X 0 ⁻¹' A (idx 0) := by
        ext ω
        simp [Fin.forall_fin_one]
      have hcard : ∀ i : Fin k,
          (Finset.univ.filter fun j : Fin 1 ↦ idx j = i).card = if i = idx 0 then 1 else 0 := by
        intro i
        by_cases hi : i = idx 0
        · rw [ite_eq_left hi, Finset.filter_true_of_mem (fun j _ ↦ by rw [Fin.eq_zero j, hi]),
            Finset.card_univ, Fintype.card_fin]
        · simp [hi, Ne.symm hi]
      have h_lhs : P.real {ω | ∀ j : Fin 1, X j.val ω ∈ A (idx j)} = ν.real (A (idx 0)) := by
        rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable (hmvps.aemeasurable 0)
          (hA (idx 0)), hmvps.hasLaw_zero.map_eq, ← measureReal_def]
      rw [h_lhs]
      simp_rw [hcard]
      have hprod : (∏ i : Fin k,
          ∏ r ∈ Finset.range (if i = idx 0 then 1 else 0),
            ((ENNReal.ofReal θ • ν).real (A i) + r)) =
          (ENNReal.ofReal θ • ν).real (A (idx 0)) := by
        rw [Finset.prod_eq_single (idx 0)
          (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      rw [hprod, ha_eq (idx 0), Finset.prod_range_one, Nat.cast_zero, add_zero,
        mul_div_cancel_left₀ _ hθ.ne']
    · let idx' : Fin n → Fin k := fun j ↦ idx j.castSucc
      let l : Fin k := idx (Fin.last n)
      let S : Set (Fin n → α) := Set.univ.pi fun j : Fin n ↦ A (idx' j)
      have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun j ↦ hA (idx' j)
      let Z : Ω → Fin n → α := fun ω j ↦ X j.val ω
      have hZ_ae : AEMeasurable Z P := AEMeasurable.of_eval fun j ↦ hmvps.aemeasurable j.val
      have hcd := hmvps.hasCondDistrib hn
      have hset_pre : {ω | ∀ j : Fin (n + 1), X j.val ω ∈ A (idx j)} =
          (fun ω ↦ (Z ω, X n ω)) ⁻¹' (S ×ˢ A l) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, S, Set.mem_univ_pi, Z, l,
          idx']
        constructor
        · intro h
          exact ⟨fun j ↦ h j.castSucc, h (Fin.last n)⟩
        · rintro ⟨h1, h2⟩ j
          cases j using Fin.lastCases with
          | cast i => exact h1 i
          | last => exact h2
      have h_step_ennreal :
          P {ω | ∀ j : Fin (n + 1), X j.val ω ∈ A (idx j)} =
            ∫⁻ x in S,
              mvpsPredictiveKernel n θ ν (Kernel.deterministic id measurable_id) x (A l)
                ∂(P.map Z) := by
        have : IsMarkovKernel
            (mvpsPredictiveKernel n θ ν (Kernel.deterministic id measurable_id)) :=
          isMarkovKernel_mvpsPredictiveKernel n hθ ν _ (fun _ ↦ measure_lt_top _ _)
        rw [hset_pre, ← Measure.map_apply_of_aemeasurable (hZ_ae.prodMk (hmvps.aemeasurable n))
          (hS_meas.prod (hA l)), hcd.map_eq, Measure.compProd_apply_prod hS_meas (hA l)]
      let c : Fin k → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin n ↦ idx' j = i).card
      have h_ker_const : ∀ x ∈ S,
          mvpsPredictiveKernel n θ ν (Kernel.deterministic id measurable_id) x (A l) =
            ENNReal.ofReal (((ENNReal.ofReal θ • ν).real (A l) + (c l : ℝ)) / (θ + n)) := by
        intro x hx
        have hx' : ∀ j : Fin n, x j ∈ A (idx' j) := fun j ↦ hx j (Set.mem_univ j)
        rw [mvpsPredictiveKernel_apply_set]
        have h_univ :
            ∑ j : Fin n,
                (Kernel.deterministic id measurable_id : Kernel α α) (x j) Set.univ =
              (n : ℝ≥0∞) := by
          simp [Kernel.deterministic_apply]
        have h_sum_ind :
            ∑ j : Fin n,
                (Kernel.deterministic id measurable_id : Kernel α α) (x j) (A l) =
              (c l : ℝ≥0∞) := by
          have h_each : ∀ j : Fin n,
              (Kernel.deterministic id measurable_id : Kernel α α) (x j) (A l) =
                if idx' j = l then 1 else 0 := fun j ↦ by
            rw [Kernel.deterministic_apply, id_eq, Measure.dirac_apply' _ (hA l)]
            by_cases hj : idx' j = l
            · simp [hj, Set.indicator_of_mem (hj ▸ hx' j)]
            · have hnot : x j ∉ A l := Set.disjoint_left.mp (hd hj) (hx' j)
              simp [hj, hnot]
          simp_rw [h_each, Finset.sum_boole, c]
        have hden_pos : 0 < θ + (n : ℝ) := by positivity
        rw [h_univ, h_sum_ind, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_add hθ.le
          (Nat.cast_nonneg n), ← ENNReal.ofReal_inv_of_pos hden_pos,
          ← ENNReal.ofReal_natCast (c l)]
        have hν_eq : ENNReal.ofReal θ * ν (A l) =
            ENNReal.ofReal ((ENNReal.ofReal θ • ν).real (A l)) := by
          rw [ha_eq l, ENNReal.ofReal_mul hθ.le, ofReal_measureReal]
        rw [hν_eq, ← ENNReal.ofReal_add measureReal_nonneg (Nat.cast_nonneg (c l)),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le), div_eq_inv_mul]
      have h_setL :
          ∫⁻ x in S,
            mvpsPredictiveKernel n θ ν (Kernel.deterministic id measurable_id) x (A l)
              ∂(P.map Z) =
            ENNReal.ofReal (((ENNReal.ofReal θ • ν).real (A l) + (c l : ℝ)) / (θ + n)) *
              P {ω | ∀ j : Fin n, X j.val ω ∈ A (idx' j)} := by
        have hpre_S : Z ⁻¹' S = {ω | ∀ j : Fin n, X j.val ω ∈ A (idx' j)} := by
          ext ω
          simp [S, Z]
        rw [setLIntegral_congr_fun hS_meas (fun x hx ↦ h_ker_const x hx), setLIntegral_const,
          Measure.map_apply_of_aemeasurable hZ_ae hS_meas, hpre_S]
      have h_real : P.real {ω | ∀ j : Fin (n + 1), X j.val ω ∈ A (idx j)} =
          (((ENNReal.ofReal θ • ν).real (A l) + (c l : ℝ)) / (θ + n)) *
            P.real {ω | ∀ j : Fin n, X j.val ω ∈ A (idx' j)} := by
        rw [measureReal_def, h_step_ennreal, h_setL, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
      rw [h_real, ih idx']
      have hc_succ : ∀ i : Fin k,
          (Finset.univ.filter fun j : Fin (n + 1) ↦ idx j = i).card =
            c i + if i = l then 1 else 0 := fun i ↦ by
        simp_rw [Finset.card_filter, Fin.sum_univ_castSucc]
        have h_last : (if idx (Fin.last n) = i then 1 else 0) = if i = l then 1 else 0 := by
          by_cases hi : i = l <;> simp [l, hi, eq_comm]
        simp only [c, Finset.card_filter, idx', h_last]
      simp_rw [hc_succ]
      have hnum_split :
          (∏ i : Fin k, ∏ r ∈ Finset.range (c i + if i = l then 1 else 0),
              ((ENNReal.ofReal θ • ν).real (A i) + r)) =
            ((ENNReal.ofReal θ • ν).real (A l) + (c l : ℝ)) *
              ∏ i : Fin k, ∏ r ∈ Finset.range (c i),
                ((ENNReal.ofReal θ • ν).real (A i) + r) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
          ← Finset.mul_prod_erase Finset.univ
            (fun i : Fin k ↦ ∏ r ∈ Finset.range (c i),
              ((ENNReal.ofReal θ • ν).real (A i) + r))
            (Finset.mem_univ l)]
        have h_erase :
            (∏ i ∈ Finset.univ.erase l,
                ∏ r ∈ Finset.range (c i + if i = l then 1 else 0),
                  ((ENNReal.ofReal θ • ν).real (A i) + r)) =
              ∏ i ∈ Finset.univ.erase l,
                ∏ r ∈ Finset.range (c i),
                  ((ENNReal.ofReal θ • ν).real (A i) + r) :=
          Finset.prod_congr rfl fun i hi ↦ by
            rw [ite_eq_right (Finset.ne_of_mem_erase hi), add_zero]
        rw [ite_eq_left rfl, Finset.prod_range_succ, h_erase]
        ring
      have hden_ne : (∏ s ∈ Finset.range n, (θ + s)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s _ ↦ by positivity
      have hθn_ne : θ + (n : ℝ) ≠ 0 := by positivity
      dsimp only [c] at hnum_split ⊢
      rw [hnum_split, Finset.prod_range_succ]
      field_simp [hden_ne, hθn_ne]

private lemma exists_index_fiber_card {k : ℕ} (m : Fin k → ℕ) :
    ∃ idx : Fin (∑ i, m i) → Fin k,
      (∀ i : Fin k, (Finset.univ.filter fun j : Fin (∑ i, m i) ↦ idx j = i).card = m i) ∧
        ∀ {M : Type*} [CommMonoid M] (f : Fin k → M),
          (∏ j : Fin (∑ i, m i), f (idx j)) = ∏ i : Fin k, f i ^ m i := by
  classical
  let σ := Σ i : Fin k, Fin (m i)
  have hcard : Fintype.card σ = ∑ i : Fin k, m i := by simp [σ]
  let e : Fin (∑ i, m i) ≃ σ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun j ↦ (e j).1, fun i ↦ ?_, fun {M} _ f ↦ ?_⟩
  · have heq : (Finset.univ.filter fun j : Fin (∑ i, m i) ↦ (e j).1 = i).card =
        (Finset.univ.filter fun p : σ ↦ p.1 = i).card := by
      refine Finset.card_bij (fun j _ ↦ e j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ e.injective h)
        (fun p hp ↦ ⟨e.symm p, ?_, by simp⟩)
      · simpa using hj
      · simpa using hp
    rw [heq]
    have hsigma : (Finset.univ.filter fun p : σ ↦ p.1 = i).card = Fintype.card (Fin (m i)) := by
      refine Finset.card_bij (fun p hp ↦ cast (by rw [(Finset.mem_filter.mp hp).2]) p.2)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · rintro ⟨i₁, a₁⟩ h₁ ⟨i₂, a₂⟩ h₂ hcast
        have hi₁ : i₁ = i := (Finset.mem_filter.mp h₁).2
        have hi₂ : i₂ = i := (Finset.mem_filter.mp h₂).2
        subst hi₁; subst hi₂
        have ha : a₁ = a₂ := by simpa using hcast
        subst ha
        rfl
      · intro a _
        exact ⟨⟨i, a⟩, by simp, rfl⟩
    simpa using hsigma
  · rw [Fintype.prod_equiv e (fun j ↦ f (e j).1) (fun p ↦ f p.1) (fun _ ↦ rfl),
      Fintype.prod_sigma]
    simp

/-- **Blackwell--MacQueen / Lo characterization (named directing measure)**: if
$(X_n)_{n \ge 0}$ is a Dirac-kernel $\mathrm{MVPS}(\theta, \nu, \delta)$ that is conditionally
i.i.d. with directing probability measure $D : \Omega \to \mathcal{P}(\alpha)$, then
$\omega \mapsto (D(\omega) : \mathrm{Measure}\,\alpha)$ is a Dirichlet process with base measure
$\theta\,\nu$. -/
theorem isDirichletProcess_of_conditionallyIIDWith_diracMVPS {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} {X : ℕ → Ω → α}
    {θ : ℝ} {ν : Measure α} {D : Ω → ProbabilityMeasure α}
    (hmvps : IsMVPS P X θ ν (Kernel.deterministic id measurable_id))
    (hD : TauCeti.Probability.ConditionallyIIDWith P X D) :
    IsDirichletProcess P (fun ω ↦ (D ω : Measure α)) (ENNReal.ofReal θ • ν) := by
  classical
  have hP := hmvps.isProbabilityMeasure
  have hθ := hmvps.pos
  have hν := hmvps.isProbabilityMeasure_base
  have hm_D : Measurable fun ω ↦ (D ω : Measure α) :=
    measurable_subtype_coe.comp hD.measurable_directing
  have hbase_ne : (ENNReal.ofReal θ • ν) Set.univ ≠ 0 := by
    simp [(ENNReal.ofReal_pos.mpr hθ).ne']
  have hbase_fin : (ENNReal.ofReal θ • ν) Set.univ < ∞ := by
    simp [ENNReal.ofReal_lt_top]
  refine ⟨hP, hm_D, ⟨hbase_ne, hbase_fin⟩, .of_forall fun _ ↦ inferInstance, ?_, ?_⟩
  · intro B hB hnull
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at hnull
    have hνB : ν B = 0 := hnull.resolve_left (ENNReal.ofReal_pos.mpr hθ).ne'
    have hmix := (mixedIIDWith_of_conditionallyIIDWith hD).blockLaw_univ_pi
      (fun _ : Fin 1 ↦ 0) (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ B) (fun _ ↦ hB)
    have hlint : ∫⁻ ω, (D ω : Measure α) B ∂P = 0 := by
      have h_lhs : TauCeti.Probability.blockLaw P X (fun _ : Fin 1 ↦ 0) (Set.univ.pi fun _ ↦ B) =
          ν B := by
        rw [TauCeti.Probability.blockLaw_apply_rectangle P X (fun _ : Fin 1 ↦ 0)
          (fun _ ↦ hmvps.aemeasurable 0) (fun _ ↦ B) (fun _ ↦ hB)]
        have hpre : {ω | ∀ _ : Fin 1, X 0 ω ∈ B} = X 0 ⁻¹' B := by
          ext ω
          simp
        rw [hpre, ← Measure.map_apply_of_aemeasurable (hmvps.aemeasurable 0) hB,
          hmvps.hasLaw_zero.map_eq]
      have h_rhs : ∫⁻ ω, ∏ _ : Fin 1, (D ω : Measure α) B ∂P = ∫⁻ ω, (D ω : Measure α) B ∂P := by
        simp
      rw [← h_rhs, ← hmix, h_lhs, hνB]
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe hB).comp hm_D)).mp hlint
  · intro k hk A hA hd hu hpos
    have hfin_base : IsFiniteMeasure (ENNReal.ofReal θ • ν) := ⟨hbase_fin⟩
    let a : Fin k → ℝ := fun i ↦ (ENNReal.ofReal θ • ν).real (A i)
    have ha_sum : ∑ i : Fin k, a i = θ := by
      have h_all : ∑ i : Fin k, (ENNReal.ofReal θ • ν).real (A i) =
          (ENNReal.ofReal θ • ν).real Set.univ := by
        rw [← hu, measureReal_iUnion_fintype hd hA (fun i ↦ measure_ne_top _ _)]
      rw [h_all, measureReal_def, smul_apply, smul_eq_mul, measure_univ, mul_one,
        ENNReal.toReal_ofReal hθ.le]
    let Y : Ω → EuclideanSpace ℝ (Fin k) :=
      fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ (D ω : Measure α).real (A i)
    have hY_meas : Measurable Y :=
      (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp
        (Measurable.of_eval fun i ↦
          ENNReal.measurable_toReal.comp ((Measure.measurable_coe (hA i)).comp hm_D))
    let e : EuclideanSpace ℝ (Fin k) ≃ᵐ (Fin k → ℝ) :=
      (EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph.toMeasurableEquiv
    have hprob_dir : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure a) :=
      TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hpos
    refine ⟨hY_meas.aemeasurable, ?_⟩
    suffices h_push : (P.map Y).map e = (TauCeti.Probability.dirichletMeasure a).map e by
      have h_back := congrArg (Measure.map e.symm) h_push
      have he_comp : (⇑e.symm ∘ ⇑e) = id := funext fun x ↦ e.symm_apply_apply x
      rw [Measure.map_map e.symm.measurable e.measurable,
        Measure.map_map e.symm.measurable e.measurable, he_comp, Measure.map_id,
        Measure.map_id] at h_back
      exact h_back
    let K : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1
    have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsupp₁ : ((P.map Y).map e) Kᶜ = 0 := by
      rw [Measure.map_map e.measurable hY_meas, Measure.map_apply (e.measurable.comp hY_meas)
        hK_compact.measurableSet.compl]
      have hempty : (e ∘ Y) ⁻¹' Kᶜ = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω ↦ hω fun i _ ↦ ?_
        change (D ω : Measure α).real (A i) ∈ Set.Icc (0 : ℝ) 1
        exact ⟨measureReal_nonneg, measureReal_le_one⟩
      rw [hempty, measure_empty]
    have hsupp₂ : ((TauCeti.Probability.dirichletMeasure a).map e) Kᶜ = 0 := by
      rw [Measure.map_apply e.measurable hK_compact.measurableSet.compl,
        show (⇑e ⁻¹' Kᶜ) = {x : EuclideanSpace ℝ (Fin k) | ¬ e x ∈ K} from rfl, ← ae_iff]
      filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a),
        TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := a)] with x hxpos hxsum
      intro i _
      change x i ∈ Set.Icc (0 : ℝ) 1
      refine ⟨(hxpos i).le, ?_⟩
      calc
        x i ≤ ∑ j : Fin k, x j :=
          Finset.single_le_sum (fun j _ ↦ (hxpos j).le) (Finset.mem_univ i)
        _ = 1 := hxsum
    refine TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support hK_compact hsupp₁ hsupp₂
      fun m ↦ ?_
    have hmono_meas : Measurable fun x : Fin k → ℝ ↦ ∏ i : Fin k, x i ^ m i :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const (m i)
    have hm_rhs :
        ∫ x, (∏ i : Fin k, x i ^ m i) ∂((TauCeti.Probability.dirichletMeasure a).map e) =
          (∏ i : Fin k, ∏ r ∈ Finset.range (m i), (a i + r)) /
            (∏ s ∈ Finset.range (∑ i, m i), (θ + s)) := by
      rw [integral_map e.measurable.aemeasurable hmono_meas.aestronglyMeasurable]
      have hcomp_eq : (fun x : EuclideanSpace ℝ (Fin k) ↦ ∏ i : Fin k, (e x i) ^ m i) =
          fun x ↦ ∏ i : Fin k, x i ^ m i :=
        funext fun x ↦ Finset.prod_congr rfl fun i _ ↦ rfl
      change (∫ x : EuclideanSpace ℝ (Fin k), ∏ i : Fin k, (e x i) ^ m i
        ∂TauCeti.Probability.dirichletMeasure a) = _
      rw [hcomp_eq]
      exact dirichletMeasure_prod_pow_risingFactorial hpos ha_sum m
    have hm_lhs :
        ∫ x, (∏ i : Fin k, x i ^ m i) ∂((P.map Y).map e) =
          (∏ i : Fin k, ∏ r ∈ Finset.range (m i), (a i + r)) /
            (∏ s ∈ Finset.range (∑ i, m i), (θ + s)) := by
      rw [Measure.map_map e.measurable hY_meas,
        integral_map (e.measurable.comp hY_meas).aemeasurable hmono_meas.aestronglyMeasurable]
      have heval_eq : (fun ω ↦ ∏ i : Fin k, (e (Y ω) i) ^ m i) =
          fun ω ↦ ∏ i : Fin k, ((D ω : Measure α).real (A i)) ^ m i := by
        funext ω
        rfl
      simp only [Function.comp_def] at heval_eq ⊢
      rw [heval_eq]
      let f : Ω → ℝ := fun ω ↦ ∏ i : Fin k, ((D ω : Measure α).real (A i)) ^ m i
      have hf_meas : Measurable f :=
        Finset.measurable_prod Finset.univ fun i _ ↦
          (ENNReal.measurable_toReal.comp ((Measure.measurable_coe (hA i)).comp hm_D)).pow_const _
      have hf_nn : 0 ≤ᵐ[P] f := Eventually.of_forall fun ω ↦
        Finset.prod_nonneg fun i _ ↦ pow_nonneg measureReal_nonneg _
      have hf_ofReal : (fun ω ↦ ENNReal.ofReal (f ω)) =
          fun ω ↦ ∏ i : Fin k, ((D ω : Measure α) (A i)) ^ m i := by
        funext ω
        dsimp only [f]
        rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ pow_nonneg measureReal_nonneg _)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [ENNReal.ofReal_pow measureReal_nonneg, ofReal_measureReal]
      have hf_int_eq : ∫ ω, f ω ∂P =
          (∫⁻ ω, ∏ i : Fin k, ((D ω : Measure α) (A i)) ^ m i ∂P).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas.aestronglyMeasurable, hf_ofReal]
      rw [show (∫ ω, ∏ i : Fin k, ((D ω : Measure α).real (A i)) ^ m i ∂P) = ∫ ω, f ω ∂P from rfl,
        hf_int_eq]
      obtain ⟨idx, hidx_card, hidx_prod⟩ := exists_index_fiber_card m
      have hmix := (mixedIIDWith_of_conditionallyIIDWith hD).blockLaw_univ_pi
        (fun j : Fin (∑ i, m i) ↦ j.val) Fin.val_injective (fun j ↦ A (idx j))
        (fun j ↦ hA (idx j))
      rw [TauCeti.Probability.blockLaw_apply_rectangle P X (fun j : Fin (∑ i, m i) ↦ j.val)
        (fun j ↦ hmvps.aemeasurable j.val) (fun j ↦ A (idx j)) (fun j ↦ hA (idx j))] at hmix
      have hprod_eq : (fun ω ↦ ∏ i : Fin k, ((D ω : Measure α) (A i)) ^ m i) =
          fun ω ↦ ∏ j : Fin (∑ i, m i), (D ω : Measure α) (A (idx j)) := by
        funext ω
        exact (hidx_prod fun i ↦ (D ω : Measure α) (A i)).symm
      rw [hprod_eq, ← hmix, ← measureReal_def,
        diracMVPS_real_cylinder_eq hmvps hA hd (∑ i, m i) idx]
      simp_rw [hidx_card, a]
    exact hm_lhs.trans hm_rhs.symm

/-- **Blackwell--MacQueen / Lo characterization (existential form)**: on a standard Borel space,
any exchangeable Dirac-kernel `IsMVPS P X θ ν (Kernel.deterministic id measurable_id)` admits a
directing probability measure `D : Ω → ProbabilityMeasure α` witnessing `ConditionallyIIDWith P X D`
and `IsDirichletProcess P (fun ω ↦ (D ω : Measure α)) (ENNReal.ofReal θ • ν)`. -/
theorem exists_conditionallyIIDWith_isDirichletProcess_of_diracMVPS {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α]
    {P : Measure Ω} {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α}
    (hExch : TauCeti.Probability.Exchangeable P X)
    (hmvps : IsMVPS P X θ ν (Kernel.deterministic id measurable_id)) :
    ∃ D : Ω → ProbabilityMeasure α,
      TauCeti.Probability.ConditionallyIIDWith P X D ∧
        IsDirichletProcess P (fun ω ↦ (D ω : Measure α)) (ENNReal.ofReal θ • ν) := by
  have hP : IsProbabilityMeasure P := hmvps.isProbabilityMeasure
  obtain ⟨D, hD⟩ := (TauCeti.Probability.deFinetti hmvps.aemeasurable hExch).exists_directing
  exact ⟨D, hD, isDirichletProcess_of_conditionallyIIDWith_diracMVPS hmvps hD⟩

/-- **Blackwell--MacQueen / Lo characterization (canonical tail conditional law)**: on a nonempty
standard Borel space, for any measurable exchangeable Dirac-kernel
`IsMVPS P X θ ν (Kernel.deterministic id measurable_id)`, the canonical de Finetti directing measure
`tailConditionalProbabilityMeasure P X` is a Dirichlet process with base measure
`ENNReal.ofReal θ • ν`. -/
theorem isDirichletProcess_tailConditionalProbabilityMeasure_of_diracMVPS {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → α} {θ : ℝ} {ν : Measure α}
    (hExch : TauCeti.Probability.Exchangeable P X) (hX_meas : ∀ n, Measurable (X n))
    (hmvps : IsMVPS P X θ ν (Kernel.deterministic id measurable_id)) :
    IsDirichletProcess P
      (fun ω ↦ (TauCeti.Probability.tailConditionalProbabilityMeasure P X ω : Measure α))
      (ENNReal.ofReal θ • ν) := by
  have hD : TauCeti.Probability.ConditionallyIIDWith P X
      (TauCeti.Probability.tailConditionalProbabilityMeasure P X) :=
    (hExch.contractable fun n ↦ (hX_meas n).aemeasurable)
      |>.conditionallyIIDWith_directingProbabilityMeasure hX_meas
  exact isDirichletProcess_of_conditionallyIIDWith_diracMVPS hmvps hD

end BlackwellMacQueen

/-! ### 3. Countable-partition mixture priors -/

section PartitionMixture

variable {α : Type*} [MeasurableSpace α]

/-- The **partition conditional kernel** `R x = ∑ k, 1_{D k}(x) • ν[|D k]` associated with a
sequence of measurable sets `D : ℕ → Set α`. When `(D k)` is a measurable partition of `α` with
positive `ν`-mass on each cell, `partitionCondKernel ν D hD_meas` is a Markov kernel sending each
`x ∈ D k` to the conditional probability measure `ν[|D k]`. -/
noncomputable def partitionCondKernel (ν : Measure α) (D : ℕ → Set α)
    (hD_meas : ∀ k, MeasurableSet (D k)) : Kernel α α where
  toFun x := Measure.sum fun k : ℕ ↦ ((D k).indicator (1 : α → ℝ≥0∞) x) • ν[|D k]
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have h_eq : (fun x : α ↦
        (Measure.sum fun k : ℕ ↦ ((D k).indicator (1 : α → ℝ≥0∞) x) • ν[|D k]) B) =
        fun x ↦ ∑' k : ℕ, ((D k).indicator (1 : α → ℝ≥0∞) x) * ν[|D k] B := by
      ext x
      simp [Measure.sum_apply _ hB]
    rw [h_eq]
    exact Measurable.tsum fun k ↦
      (measurable_one.indicator (hD_meas k)).mul measurable_const

/-- Unfolding identity for `PaperLib.ProbabilityTheory.partitionCondKernel`. -/
lemma partitionCondKernel_def (ν : Measure α) (D : ℕ → Set α)
    (hD_meas : ∀ k, MeasurableSet (D k)) :
    ⇑(partitionCondKernel ν D hD_meas) =
      fun x ↦ Measure.sum fun k : ℕ ↦ ((D k).indicator (1 : α → ℝ≥0∞) x) • ν[|D k] := by
  rfl

/-- Pointwise measure evaluation of `PaperLib.ProbabilityTheory.partitionCondKernel`. -/
lemma partitionCondKernel_apply (ν : Measure α) (D : ℕ → Set α)
    (hD_meas : ∀ k, MeasurableSet (D k)) (x : α) :
    partitionCondKernel ν D hD_meas x =
      Measure.sum fun k : ℕ ↦ ((D k).indicator (1 : α → ℝ≥0∞) x) • ν[|D k] := by
  rfl

/-- When `D` is pairwise disjoint and `x ∈ D k`, `partitionCondKernel ν D hD_meas x` equals
`ν[|D k]`. -/
theorem partitionCondKernel_apply_of_mem (ν : Measure α) {D : ℕ → Set α}
    (hD_meas : ∀ k, MeasurableSet (D k)) (hD_disj : Pairwise (Disjoint on D))
    {x : α} {k : ℕ} (hx : x ∈ D k) :
    partitionCondKernel ν D hD_meas x = ν[|D k] := by
  ext B hB
  rw [partitionCondKernel_apply, Measure.sum_apply _ hB]
  simp only [smul_apply, smul_eq_mul]
  rw [tsum_eq_single k]
  · simp [hx]
  · intro j hjk
    have hnot : x ∉ D j := Set.disjoint_right.mp (hD_disj hjk) hx
    simp [hnot]

/-- When `ν` is a probability measure and `(D k)` is a measurable partition of `α` with
`∀ k, ν (D k) ≠ 0`, `partitionCondKernel ν D hD_meas` is a Markov kernel. -/
theorem isMarkovKernel_partitionCondKernel (ν : Measure α) [IsProbabilityMeasure ν]
    {D : ℕ → Set α} (hD_meas : ∀ k, MeasurableSet (D k))
    (hD_disj : Pairwise (Disjoint on D)) (hD_univ : (⋃ k, D k) = Set.univ)
    (hD_pos : ∀ k, ν (D k) ≠ 0) :
    IsMarkovKernel (partitionCondKernel ν D hD_meas) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hD_univ.symm ▸ Set.mem_univ x)
  rw [partitionCondKernel_apply_of_mem ν hD_meas hD_disj hxk]
  exact cond_isProbabilityMeasure (hD_pos k)

/-- The **partition-coarsened measure** `∑ k, μ (D k) • ν[|D k]` obtained by redistributing the
cell masses `μ (D k)` inside each cell `D k` according to `ν[|D k]`. -/
noncomputable def coarsenPartitionMeasure (ν : Measure α) (D : ℕ → Set α) (μ : Measure α) :
    Measure α :=
  Measure.sum fun k : ℕ ↦ μ (D k) • ν[|D k]

/-- Defining identity for `PaperLib.ProbabilityTheory.coarsenPartitionMeasure`. -/
lemma coarsenPartitionMeasure_def (ν : Measure α) (D : ℕ → Set α) (μ : Measure α) :
    coarsenPartitionMeasure ν D μ = Measure.sum fun k : ℕ ↦ μ (D k) • ν[|D k] := by
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.coarsenPartitionMeasure` on a measurable set `B`. -/
@[simp, grind =]
theorem coarsenPartitionMeasure_apply (ν : Measure α) (D : ℕ → Set α) (μ : Measure α)
    {B : Set α} (hB : MeasurableSet B) :
    coarsenPartitionMeasure ν D μ B = ∑' k : ℕ, μ (D k) * ν[|D k] B := by
  simp [coarsenPartitionMeasure_def, Measure.sum_apply _ hB]

/-- Giry measurability of `μ ↦ coarsenPartitionMeasure ν D μ` when every cell `D k` is
measurable. -/
@[fun_prop]
theorem measurable_coarsenPartitionMeasure (ν : Measure α) (D : ℕ → Set α)
    (hD_meas : ∀ k, MeasurableSet (D k)) :
    Measurable (coarsenPartitionMeasure ν D) := by
  refine Measure.measurable_measure.mpr fun B hB ↦ ?_
  simp_rw [coarsenPartitionMeasure_apply ν D _ hB]
  exact Measurable.tsum fun k ↦ (Measure.measurable_coe (hD_meas k)).mul measurable_const

/-- When `ν` and `μ` are probability measures and `(D k)` is a measurable partition of `α` with
`∀ k, ν (D k) ≠ 0`, `coarsenPartitionMeasure ν D μ` is a probability measure. -/
theorem isProbabilityMeasure_coarsenPartitionMeasure (ν : Measure α) [IsProbabilityMeasure ν]
    {D : ℕ → Set α} (hD_meas : ∀ k, MeasurableSet (D k))
    (hD_disj : Pairwise (Disjoint on D)) (hD_univ : (⋃ k, D k) = Set.univ)
    (hD_pos : ∀ k, ν (D k) ≠ 0) (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (coarsenPartitionMeasure ν D μ) := by
  refine ⟨?_⟩
  rw [coarsenPartitionMeasure_apply ν D μ MeasurableSet.univ]
  have hterm : ∀ k : ℕ, μ (D k) * ν[|D k] Set.univ = μ (D k) := fun k ↦ by
    have : IsProbabilityMeasure ν[|D k] := cond_isProbabilityMeasure (hD_pos k)
    simp
  simp_rw [hterm, ← measure_iUnion hD_disj hD_meas, hD_univ, measure_univ]

/-- The probability-measure wrapper for `PaperLib.ProbabilityTheory.coarsenPartitionMeasure`,
returning `⟨coarsenPartitionMeasure ν D μ, _⟩` when it is a probability measure and `⟨ν, _⟩`
otherwise. -/
noncomputable def coarsenPartitionProba (ν : Measure α) [IsProbabilityMeasure ν]
    (D : ℕ → Set α) (μ : Measure α) : ProbabilityMeasure α :=
  ⟨@ite (Measure α) (IsProbabilityMeasure (coarsenPartitionMeasure ν D μ))
    (Classical.propDecidable _) (coarsenPartitionMeasure ν D μ) ν, by
    by_cases h : IsProbabilityMeasure (coarsenPartitionMeasure ν D μ)
    · rwa [ite_eq_left h]
    · rw [ite_eq_right h]; infer_instance⟩

/-- Underlying measure coercion of `PaperLib.ProbabilityTheory.coarsenPartitionProba` when
`coarsenPartitionMeasure ν D μ` is a probability measure. -/
theorem coarsenPartitionProba_coe_of_isProbabilityMeasure (ν : Measure α) [IsProbabilityMeasure ν]
    (D : ℕ → Set α) (μ : Measure α) (h : IsProbabilityMeasure (coarsenPartitionMeasure ν D μ)) :
    (coarsenPartitionProba ν D μ : Measure α) = coarsenPartitionMeasure ν D μ := by
  dsimp only [coarsenPartitionProba]
  exact ite_eq_left h

/-- Underlying measure coercion of `PaperLib.ProbabilityTheory.coarsenPartitionProba` for a
probability measure `μ` and a positive-mass measurable partition `(D k)`. -/
@[simp]
theorem coarsenPartitionProba_coe (ν : Measure α) [IsProbabilityMeasure ν]
    {D : ℕ → Set α} (hD_meas : ∀ k, MeasurableSet (D k))
    (hD_disj : Pairwise (Disjoint on D)) (hD_univ : (⋃ k, D k) = Set.univ)
    (hD_pos : ∀ k, ν (D k) ≠ 0) (μ : Measure α) [IsProbabilityMeasure μ] :
    (coarsenPartitionProba ν D μ : Measure α) = coarsenPartitionMeasure ν D μ :=
  coarsenPartitionProba_coe_of_isProbabilityMeasure ν D μ
    (isProbabilityMeasure_coarsenPartitionMeasure ν hD_meas hD_disj hD_univ hD_pos μ)

/-- Giry measurability of `μ ↦ coarsenPartitionProba ν D μ` when every cell `D k` is measurable. -/
@[fun_prop]
theorem measurable_coarsenPartitionProba (ν : Measure α) [IsProbabilityMeasure ν]
    (D : ℕ → Set α) (hD_meas : ∀ k, MeasurableSet (D k)) :
    Measurable (coarsenPartitionProba ν D) := by
  have h_eq : (fun μ : Measure α ↦ (coarsenPartitionProba ν D μ : Measure α)) =
      fun μ ↦ @ite (Measure α) (IsProbabilityMeasure (coarsenPartitionMeasure ν D μ))
        (Classical.propDecidable _) (coarsenPartitionMeasure ν D μ) ν :=
    rfl
  refine Measurable.subtype_mk (h_eq ▸ ?_)
  exact Measurable.ite
    (measurableSet_isProbabilityMeasure.preimage (measurable_coarsenPartitionMeasure ν D hD_meas))
    (measurable_coarsenPartitionMeasure ν D hD_meas) measurable_const

private lemma coarsenPartitionMeasure_apply_inter_cell {ν : Measure α}
    {D : ℕ → Set α} (hD_meas : ∀ k, MeasurableSet (D k))
    (hD_disj : Pairwise (Disjoint on D)) (μ : Measure α)
    {E : Set α} (hE : MeasurableSet E) (m : ℕ) :
    coarsenPartitionMeasure ν D μ (E ∩ D m) = μ (D m) * ν[|D m] E := by
  rw [coarsenPartitionMeasure_apply ν D μ (hE.inter (hD_meas m)), tsum_eq_single m]
  · congr 1
    rw [cond_apply (hD_meas m), cond_apply (hD_meas m), Set.inter_comm E (D m),
      ← Set.inter_assoc, Set.inter_self]
  · intro j hjm
    have h_empty : D j ∩ (E ∩ D m) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x ⟨hxj, _, hxm⟩ ↦ ?_
      exact Set.disjoint_left.mp (hD_disj hjm) hxj hxm
    rw [cond_apply (hD_meas j), h_empty, measure_empty, mul_zero, mul_zero]

private lemma ofReal_integral_prod_cell_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Ptilde : Ω → Measure α} (hP_meas : Measurable Ptilde)
    (hae_prob : ∀ᵐ ω ∂P, IsProbabilityMeasure (Ptilde ω)) {D : ℕ → Set α}
    (hD_meas : ∀ k, MeasurableSet (D k)) {m : ℕ} (g : Fin m → ℕ) :
    ENNReal.ofReal (∫ ω, (∏ i : Fin m, (Ptilde ω).real (D (g i))) ∂P) =
      ∫⁻ ω, ∏ i : Fin m, Ptilde ω (D (g i)) ∂P := by
  have hm_f : Measurable fun ω ↦ ∏ i : Fin m, (Ptilde ω).real (D (g i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      ENNReal.measurable_toReal.comp ((Measure.measurable_coe (hD_meas (g i))).comp hP_meas)
  have h_ae : (fun ω ↦ ENNReal.ofReal (∏ i : Fin m, (Ptilde ω).real (D (g i)))) =ᵐ[P]
      fun ω ↦ ∏ i : Fin m, Ptilde ω (D (g i)) := by
    filter_upwards [hae_prob] with ω hω
    let _ := hω
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
    exact Finset.prod_congr rfl fun i _ ↦ ofReal_measureReal
  have h_le :
      ∫⁻ ω, ENNReal.ofReal (∏ i : Fin m, (Ptilde ω).real (D (g i))) ∂P ≤ ∫⁻ _ : Ω, 1 ∂P := by
    rw [lintegral_congr_ae h_ae]
    refine lintegral_mono_ae (hae_prob.mono fun ω hω ↦ ?_)
    let _ := hω
    exact Finset.prod_le_one fun i _ ↦ prob_le_one
  have h_ne_top :
      ∫⁻ ω, ENNReal.ofReal (∏ i : Fin m, (Ptilde ω).real (D (g i))) ∂P ≠ ⊤ :=
    (h_le.trans_lt (by
      have h_fin : ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P = P Set.univ := by simp
      rw [h_fin]
      exact measure_lt_top P Set.univ)).ne
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
      hm_f.aestronglyMeasurable,
    ENNReal.ofReal_toReal h_ne_top, lintegral_congr_ae h_ae]

private lemma optionPartition_props {θ : ℝ} (hθ : 0 < θ) (ν : Measure α) [IsProbabilityMeasure ν]
    {D : ℕ → Set α} (hD_meas : ∀ k, MeasurableSet (D k)) (hD_disj : Pairwise (Disjoint on D))
    (hD_pos : ∀ k, 0 < ν (D k)) (K : Finset ℕ) :
    let C : Option K → Set α := fun o ↦ Option.elim o (⋃ j ∈ K, D j)ᶜ fun j ↦ D j.1
    (∀ o, MeasurableSet (C o)) ∧ Pairwise (Disjoint on C) ∧ (⋃ o, C o) = Set.univ ∧
      ∀ o, 0 < (ENNReal.ofReal θ • ν).real (C o) := by
  intro C
  have hfin_base : IsFiniteMeasure (ENNReal.ofReal θ • ν) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  refine ⟨fun o ↦ ?_, fun o₁ o₂ hne ↦ ?_, ?_, fun o ↦ ?_⟩
  · cases o with
    | none => exact (Finset.measurableSet_biUnion K fun j _ ↦ hD_meas j).compl
    | some j => exact hD_meas j.1
  · rw [Function.onFun]
    dsimp only [C]
    cases o₁ with
    | none =>
      cases o₂ with
      | none => exact False.elim (hne rfl)
      | some j₂ =>
        exact Disjoint.mono_right (fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨j₂.1, j₂.2, hx⟩)
          disjoint_compl_left
    | some j₁ =>
      cases o₂ with
      | none =>
        exact Disjoint.mono_left (fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨j₁.1, j₁.2, hx⟩)
          disjoint_compl_right
      | some j₂ =>
        exact hD_disj fun hval ↦ hne (congrArg some (Subtype.ext hval))
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    by_cases hx : x ∈ ⋃ j ∈ K, D j
    · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion.mpr ⟨some ⟨j, hj⟩, hxj⟩
    · exact Set.mem_iUnion.mpr ⟨none, hx⟩
  · have hcell_pos : ∀ {m : ℕ}, 0 < (ENNReal.ofReal θ • ν).real (D m) := fun {m} ↦ by
      rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hθ.le]
      exact mul_pos hθ (ENNReal.toReal_pos (hD_pos m).ne' (measure_ne_top ν _))
    cases o with
    | some j => exact hcell_pos
    | none =>
      obtain ⟨m₀, hm₀⟩ := Infinite.exists_notMem_finset K
      have hsub : D m₀ ⊆ C none := fun x hxm₀ hxU ↦ by
        obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hxU
        have hne : m₀ ≠ j := fun h ↦ hm₀ (h ▸ hj)
        exact Set.disjoint_left.mp (hD_disj hne) hxm₀ hxj
      exact lt_of_lt_of_le (hcell_pos (m := m₀)) (measureReal_mono hsub (measure_ne_top _ _))

private lemma dirichletProcess_cell_moment_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Ptilde : Ω → Measure α} {θ : ℝ} (hθ : 0 < θ)
    (ν : Measure α) [IsProbabilityMeasure ν] {D : ℕ → Set α}
    (hD_meas : ∀ k, MeasurableSet (D k)) (hD_disj : Pairwise (Disjoint on D))
    (hD_pos : ∀ k, 0 < ν (D k))
    (hDP : IsDirichletProcess P Ptilde (ENNReal.ofReal θ • ν))
    (n : ℕ) (f : Fin n → ℕ) (k₀ : ℕ) :
    ∫⁻ ω, (∏ i : Fin n, Ptilde ω (D (f i))) * Ptilde ω (D k₀) ∂P =
      ((ENNReal.ofReal θ + (n : ℝ≥0∞))⁻¹ *
        (ENNReal.ofReal θ * ν (D k₀) +
          ((Finset.univ.filter fun i : Fin n ↦ f i = k₀).card : ℝ≥0∞))) *
        ∫⁻ ω, ∏ i : Fin n, Ptilde ω (D (f i)) ∂P := by
  classical
  have hP := hDP.isProbabilityMeasure
  have hfin_base : IsFiniteMeasure (ENNReal.ofReal θ • ν) := hDP.isFiniteMeasure_base
  let K : Finset ℕ := (Finset.univ.image f) ∪ {k₀}
  let C : Option K → Set α := fun o ↦ Option.elim o (⋃ j ∈ K, D j)ᶜ fun j ↦ D j.1
  obtain ⟨hC_meas, hC_disj, hC_univ, hC_pos⟩ :=
    optionPartition_props hθ ν hD_meas hD_disj hD_pos K
  have hlaw := hDP.hasLaw_partition hC_meas hC_disj hC_univ hC_pos
  let b : Option K → ℝ := fun o ↦ (ENNReal.ofReal θ • ν).real (C o)
  have hb_sum : ∑ o : Option K, b o = θ := by
    have h_all : ∑ o : Option K, b o = (ENNReal.ofReal θ • ν).real Set.univ := by
      rw [← hC_univ, measureReal_iUnion_fintype hC_disj hC_meas (fun _ ↦ measure_ne_top _ _)]
    rw [h_all, measureReal_def, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.toReal_ofReal hθ.le]
  let c : K → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin n ↦ f i = j.1).card
  let m : Option K → ℕ := fun o ↦ Option.elim o 0 c
  let k₀' : K := ⟨k₀, Finset.mem_union_right _ (Finset.mem_singleton_self k₀)⟩
  let m' : Option K → ℕ := fun o ↦ m o + if o = some k₀' then 1 else 0
  let Y : Ω → EuclideanSpace ℝ (Option K) :=
    fun ω ↦ (EuclideanSpace.equiv (Option K) ℝ).symm fun o ↦ (Ptilde ω).real (C o)
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), f i ∈ K := fun i _ ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  have hm_sum : ∑ o : Option K, m o = n := by
    rw [Fintype.sum_option, show m none = 0 from rfl, zero_add]
    have h_part := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := K) hmaps
    rw [Finset.card_univ, Fintype.card_fin] at h_part
    rw [h_part, ← Finset.sum_coe_sort K]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [m, c]
  have hm'_sum : ∑ o : Option K, m' o = n + 1 := by
    simp_rw [m', Finset.sum_add_distrib, hm_sum]; simp
  have hprod_eval (ω : Ω) :
      (∏ i : Fin n, (Ptilde ω).real (D (f i))) = ∏ o : Option K, (Y ω o) ^ m o := by
    rw [Fintype.prod_option, show (Y ω none) ^ m none = 1 by simp [m], one_mul]
    have hfib := Finset.prod_fiberwise_of_maps_to' hmaps (fun y ↦ (Ptilde ω).real (D y))
    simp_rw [Finset.prod_const] at hfib
    rw [← hfib, ← Finset.prod_coe_sort K]
    exact Finset.prod_congr rfl fun j _ ↦ rfl
  have hprod_eval' (ω : Ω) :
      (∏ i : Fin n, (Ptilde ω).real (D (f i))) * (Ptilde ω).real (D k₀) =
        ∏ o : Option K, (Y ω o) ^ m' o := by
    rw [hprod_eval ω]
    have hsplit : (∏ o : Option K, (Y ω o) ^ m' o) =
        Y ω (some k₀') * ∏ o : Option K, (Y ω o) ^ m o := by
      simp_rw [m', pow_add, Finset.prod_mul_distrib]
      have h_single : (∏ o : Option K, (Y ω o) ^ (if o = some k₀' then 1 else 0)) =
          Y ω (some k₀') := by
        rw [Finset.prod_eq_single (some k₀') (fun o _ ho ↦ by simp [ho])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      rw [h_single, mul_comm]
    have hk₀_eq : Y ω (some k₀') = (Ptilde ω).real (D k₀) := rfl
    rw [hsplit, hk₀_eq, mul_comm]
  have h_mono_meas (p : Option K → ℕ) :
      Measurable fun x : EuclideanSpace ℝ (Option K) ↦ ∏ o : Option K, x o ^ p o :=
    Finset.measurable_prod Finset.univ fun o _ ↦
      ((EuclideanSpace.proj o).continuous.measurable).pow_const (p o)
  have h_int_p {G : Ω → ℝ} {p : Option K → ℕ} (hG : ∀ ω, G ω = ∏ o : Option K, (Y ω o) ^ p o) :
      ∫ ω, G ω ∂P =
        (∏ o : Option K, ∏ r ∈ Finset.range (p o), (b o + r)) /
          (∏ s ∈ Finset.range (∑ o, p o), (θ + s)) := by
    have hlaw_int := hlaw.integral_comp (h_mono_meas p).aestronglyMeasurable
    have h_l : ∫ ω, G ω ∂P =
        ∫ ω, ((fun x : EuclideanSpace ℝ (Option K) ↦ ∏ o : Option K, x o ^ p o) ∘ Y) ω ∂P :=
      integral_congr_ae (.of_forall hG)
    rw [h_l]
    dsimp only [Y] at hlaw_int
    rw [hlaw_int]
    exact dirichletMeasure_prod_pow_risingFactorial hC_pos hb_sum p
  have hInt₁ := h_int_p hprod_eval
  have hInt₂ := h_int_p hprod_eval'
  rw [hm_sum] at hInt₁
  rw [hm'_sum] at hInt₂
  have hratio_real :
      ∫ ω, ((∏ i : Fin n, (Ptilde ω).real (D (f i))) * (Ptilde ω).real (D k₀)) ∂P =
        ((b (some k₀') + (m (some k₀') : ℝ)) / (θ + (n : ℝ))) *
          ∫ ω, (∏ i : Fin n, (Ptilde ω).real (D (f i))) ∂P := by
    rw [hInt₁, hInt₂]
    have hnum_split :
        (∏ o : Option K, ∏ r ∈ Finset.range (m' o), (b o + r)) =
          (b (some k₀') + (m (some k₀') : ℝ)) *
            ∏ o : Option K, ∏ r ∈ Finset.range (m o), (b o + r) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (some k₀')),
        ← Finset.mul_prod_erase Finset.univ
          (fun o ↦ ∏ r ∈ Finset.range (m o), (b o + r)) (Finset.mem_univ (some k₀'))]
      have h_erase :
          (∏ o ∈ Finset.univ.erase (some k₀'), ∏ r ∈ Finset.range (m' o), (b o + r)) =
            ∏ o ∈ Finset.univ.erase (some k₀'), ∏ r ∈ Finset.range (m o), (b o + r) :=
        Finset.prod_congr rfl fun o ho ↦ by simp [m', ite_eq_right (Finset.ne_of_mem_erase ho)]
      rw [h_erase]
      simp [m', Finset.prod_range_succ]
      ring
    have hden_ne : (∏ s ∈ Finset.range n, (θ + s)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ ↦ by positivity
    have hθn_ne : θ + (n : ℝ) ≠ 0 := by positivity
    rw [hnum_split, Finset.prod_range_succ]
    field_simp [hden_ne, hθn_ne]
  have h_lInt₁ := ofReal_integral_prod_cell_eq hDP.measurable hDP.ae_isProbabilityMeasure hD_meas f
  have h_lInt₂ :
      ENNReal.ofReal
          (∫ ω, ((∏ i : Fin n, (Ptilde ω).real (D (f i))) * (Ptilde ω).real (D k₀)) ∂P) =
        ∫⁻ ω, (∏ i : Fin n, Ptilde ω (D (f i))) * Ptilde ω (D k₀) ∂P := by
    have h_snoc := ofReal_integral_prod_cell_eq hDP.measurable hDP.ae_isProbabilityMeasure hD_meas
      (Fin.snoc (α := fun _ ↦ ℕ) f k₀)
    have h_eq1 :
        (fun ω ↦ ∏ i : Fin (n + 1), (Ptilde ω).real (D (Fin.snoc (α := fun _ ↦ ℕ) f k₀ i))) =
          fun ω ↦ (∏ i : Fin n, (Ptilde ω).real (D (f i))) * (Ptilde ω).real (D k₀) := by
      funext ω
      rw [Fin.prod_univ_castSucc]
      simp
    have h_eq2 :
        (fun ω ↦ ∏ i : Fin (n + 1), Ptilde ω (D (Fin.snoc (α := fun _ ↦ ℕ) f k₀ i))) =
          fun ω ↦ (∏ i : Fin n, Ptilde ω (D (f i))) * Ptilde ω (D k₀) := by
      funext ω
      rw [Fin.prod_univ_castSucc]
      simp
    rwa [h_eq1, h_eq2] at h_snoc
  have h_coeff : ENNReal.ofReal ((b (some k₀') + (m (some k₀') : ℝ)) / (θ + (n : ℝ))) =
      (ENNReal.ofReal θ + (n : ℝ≥0∞))⁻¹ *
        (ENNReal.ofReal θ * ν (D k₀) +
          ((Finset.univ.filter fun i : Fin n ↦ f i = k₀).card : ℝ≥0∞)) := by
    have hb_k₀ : ENNReal.ofReal (b (some k₀')) = ENNReal.ofReal θ * ν (D k₀) := by
      dsimp only [b, C, k₀']
      simp only [Option.elim_some]
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), smul_apply, smul_eq_mul]
    have hm_k₀ : ENNReal.ofReal (m (some k₀') : ℝ) =
        ((Finset.univ.filter fun i : Fin n ↦ f i = k₀).card : ℝ≥0∞) := by
      simp [m, c, k₀']
    have hden_pos : 0 < θ + (n : ℝ) := by positivity
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le),
      ENNReal.ofReal_inv_of_pos hden_pos, ENNReal.ofReal_add hθ.le (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast, ENNReal.ofReal_add measureReal_nonneg (Nat.cast_nonneg _),
      hb_k₀, hm_k₀]
  have h_ofReal := congrArg ENNReal.ofReal hratio_real
  rw [h_lInt₂, ENNReal.ofReal_mul (div_nonneg
      (add_nonneg measureReal_nonneg (Nat.cast_nonneg _)) (by positivity)),
    h_coeff, h_lInt₁] at h_ofReal
  exact h_ofReal

private lemma hasLaw_zero_of_conditionallyIIDWith_coarsenPartition {Ω : Type*}
    [MeasurableSpace Ω] {θ : ℝ} (hθ : 0 < θ) (ν : Measure α) [IsProbabilityMeasure ν]
    {D : ℕ → Set α} (hD_meas : ∀ k, MeasurableSet (D k))
    (hD_disj : Pairwise (Disjoint on D)) (hD_univ : (⋃ k, D k) = Set.univ)
    (hD_pos : ∀ k, 0 < ν (D k))
    {PtildeLaw : Measure Ω} {Ptilde : Ω → Measure α} {X' : ℕ → Ω → α}
    (hDP : IsDirichletProcess PtildeLaw Ptilde (ENNReal.ofReal θ • ν))
    (hX' : TauCeti.Probability.ConditionallyIIDWith PtildeLaw X'
      (fun ω ↦ coarsenPartitionProba ν D (Ptilde ω))) :
    HasLaw (X' 0) ν PtildeLaw := by
  have hD_ne : ∀ k, ν (D k) ≠ 0 := fun k ↦ (hD_pos k).ne'
  let Q : Ω → ProbabilityMeasure α := fun ω ↦ coarsenPartitionProba ν D (Ptilde ω)
  have hQ_ae : ∀ᵐ ω ∂PtildeLaw, (Q ω : Measure α) = coarsenPartitionMeasure ν D (Ptilde ω) :=
    hDP.ae_isProbabilityMeasure.mono fun ω hω ↦ by
      let _ := hω
      exact coarsenPartitionProba_coe ν hD_meas hD_disj hD_univ hD_ne (Ptilde ω)
  have hDP_bind : PtildeLaw.bind Ptilde = ν := by
    have huniv : (ENNReal.ofReal θ • ν) Set.univ = ENNReal.ofReal θ := by simp
    rw [hDP.bind_eq, huniv]
    ext B _
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hθ).ne' ENNReal.ofReal_ne_top, one_mul]
  refine ⟨hX'.aemeasurable 0, ?_⟩
  ext B hB
  rw [Measure.map_apply_of_aemeasurable (hX'.aemeasurable 0) hB]
  have hmix := (mixedIIDWith_of_conditionallyIIDWith hX').blockLaw_univ_pi
    (fun _ : Fin 1 ↦ 0) (fun a b _ ↦ Subsingleton.elim a b) (fun _ ↦ B) (fun _ ↦ hB)
  rw [TauCeti.Probability.blockLaw_apply_rectangle PtildeLaw X' (fun _ : Fin 1 ↦ 0)
    (fun _ ↦ hX'.aemeasurable 0) (fun _ ↦ B) (fun _ ↦ hB)] at hmix
  have hpre : {ω | ∀ _ : Fin 1, X' 0 ω ∈ B} = X' 0 ⁻¹' B := by ext ω; simp
  have hprod : (fun ω ↦ ∏ _ : Fin 1, (Q ω : Measure α) B) = fun ω ↦ (Q ω : Measure α) B := by
    funext ω; simp
  rw [hpre] at hmix
  rw [hmix, hprod]
  have h_ae_sum : (fun ω ↦ (Q ω : Measure α) B) =ᵐ[PtildeLaw]
      fun ω ↦ ∑' k : ℕ, Ptilde ω (D k) * ν[|D k] B :=
    hQ_ae.mono fun ω hω ↦ by
      dsimp only
      rw [hω, coarsenPartitionMeasure_apply ν D (Ptilde ω) hB]
  have h_summand_meas : ∀ k : ℕ,
      AEMeasurable (fun ω ↦ Ptilde ω (D k) * ν[|D k] B) PtildeLaw := fun k ↦
    (((Measure.measurable_coe (hD_meas k)).comp hDP.measurable).mul measurable_const).aemeasurable
  rw [lintegral_congr_ae h_ae_sum, lintegral_tsum h_summand_meas]
  have hterm : ∀ k : ℕ,
      ∫⁻ ω, Ptilde ω (D k) * ν[|D k] B ∂PtildeLaw = ν (B ∩ D k) := fun k ↦ by
    have hm_k : Measurable fun ω ↦ Ptilde ω (D k) :=
      (Measure.measurable_coe (hD_meas k)).comp hDP.measurable
    rw [lintegral_mul_const _ hm_k,
      ← Measure.bind_apply (hD_meas k) hDP.measurable.aemeasurable, hDP_bind,
      mul_comm, cond_mul_eq_inter (hD_meas k) B ν, Set.inter_comm (D k) B]
  simp_rw [hterm]
  have hdisj_B : Pairwise (Disjoint on fun k : ℕ ↦ B ∩ D k) := fun i j hij ↦
    (hD_disj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hunion_B : (⋃ k : ℕ, B ∩ D k) = B := by rw [← Set.inter_iUnion, hD_univ, Set.inter_univ]
  rw [← measure_iUnion hdisj_B (fun k ↦ hB.inter (hD_meas k)), hunion_B]

private lemma cellBox_prod_eq_of_coarsenPartition {Ω : Type*} [MeasurableSpace Ω]
    {θ : ℝ} (hθ : 0 < θ) (ν : Measure α) [IsProbabilityMeasure ν]
    {D : ℕ → Set α} (hD_meas : ∀ k, MeasurableSet (D k))
    (hD_disj : Pairwise (Disjoint on D)) (hD_univ : (⋃ k, D k) = Set.univ)
    (hD_pos : ∀ k, 0 < ν (D k))
    {PtildeLaw : Measure Ω} {Ptilde : Ω → Measure α} {X' : ℕ → Ω → α}
    (hDP : IsDirichletProcess PtildeLaw Ptilde (ENNReal.ofReal θ • ν))
    (hX' : TauCeti.Probability.ConditionallyIIDWith PtildeLaw X'
      (fun ω ↦ coarsenPartitionProba ν D (Ptilde ω)))
    (n : ℕ) {A : Fin n → Set α} (hA : ∀ i, MeasurableSet (A i))
    {B : Set α} (hB : MeasurableSet B) (f : Fin n → ℕ) (kₙ : ℕ) :
    (PtildeLaw.map fun ω ↦ (fun i : Fin n ↦ X' i.val ω, X' n ω))
        ((Set.univ.pi fun i ↦ A i ∩ D (f i)) ×ˢ (B ∩ D kₙ)) =
      ((PtildeLaw.map fun ω (i : Fin n) ↦ X' i.val ω) ⊗ₘ
          mvpsPredictiveKernel n θ ν (partitionCondKernel ν D hD_meas))
        ((Set.univ.pi fun i ↦ A i ∩ D (f i)) ×ˢ (B ∩ D kₙ)) := by
  classical
  have hP := hDP.isProbabilityMeasure
  have hD_ne : ∀ k, ν (D k) ≠ 0 := fun k ↦ (hD_pos k).ne'
  let R := partitionCondKernel ν D hD_meas
  have hR_markov : IsMarkovKernel R :=
    isMarkovKernel_partitionCondKernel ν hD_meas hD_disj hD_univ hD_ne
  have : IsMarkovKernel (mvpsPredictiveKernel n θ ν R) :=
    isMarkovKernel_mvpsPredictiveKernel n hθ ν R (fun x ↦ measure_lt_top (R x) Set.univ)
  let Q : Ω → ProbabilityMeasure α := fun ω ↦ coarsenPartitionProba ν D (Ptilde ω)
  have hQ_ae_inter : ∀ (E : Set α), MeasurableSet E → ∀ (m : ℕ),
      (fun ω ↦ (Q ω : Measure α) (E ∩ D m)) =ᵐ[PtildeLaw]
        fun ω ↦ Ptilde ω (D m) * ν[|D m] E := fun E hE m ↦
    hDP.ae_isProbabilityMeasure.mono fun ω hω ↦ by
      let _ := hω
      dsimp only [Q]
      rw [coarsenPartitionProba_coe ν hD_meas hD_disj hD_univ hD_ne (Ptilde ω),
        coarsenPartitionMeasure_apply_inter_cell hD_meas hD_disj (Ptilde ω) hE m]
  let Z : Ω → Fin n → α := fun ω i ↦ X' i.val ω
  have hZ_ae : AEMeasurable Z PtildeLaw := AEMeasurable.of_eval fun i ↦ hX'.aemeasurable i.val
  let A' : Fin n → Set α := fun i ↦ A i ∩ D (f i)
  let B' : Set α := B ∩ D kₙ
  let C' : Fin (n + 1) → Set α := Fin.snoc (α := fun _ ↦ Set α) A' B'
  have hA'_meas : ∀ i, MeasurableSet (A' i) := fun i ↦ (hA i).inter (hD_meas (f i))
  have hB'_meas : MeasurableSet B' := hB.inter (hD_meas kₙ)
  have h_lhs_term :
      (PtildeLaw.map fun ω ↦ (Z ω, X' n ω)) ((Set.univ.pi A') ×ˢ B') =
        ((∏ i : Fin n, ν[|D (f i)] (A i)) * ν[|D kₙ] B) *
          ∫⁻ ω, (∏ i : Fin n, Ptilde ω (D (f i))) * Ptilde ω (D kₙ) ∂PtildeLaw := by
    rw [Measure.map_apply_of_aemeasurable (hZ_ae.prodMk (hX'.aemeasurable n))
        ((MeasurableSet.univ_pi hA'_meas).prod hB'_meas)]
    have hpre : (fun ω ↦ (Z ω, X' n ω)) ⁻¹' ((Set.univ.pi A') ×ˢ B') =
        {ω | ∀ j : Fin (n + 1), X' j.val ω ∈ C' j} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, Set.mem_ofPred_eq, Z, C']
      constructor
      · rintro ⟨h1, h2⟩ j
        cases j using Fin.lastCases with
        | cast i => simpa using h1 i
        | last => simpa using h2
      · intro h
        exact ⟨fun i ↦ by simpa using h i.castSucc, by simpa using h (Fin.last n)⟩
    have hsnoc_meas : ∀ j : Fin (n + 1), MeasurableSet (C' j) := fun j ↦ by
      dsimp only [C']
      cases j using Fin.lastCases with
      | cast i => simpa using hA'_meas i
      | last => simpa using hB'_meas
    have hmix := (mixedIIDWith_of_conditionallyIIDWith hX').blockLaw_univ_pi
      (fun j : Fin (n + 1) ↦ j.val) Fin.val_injective C' hsnoc_meas
    rw [TauCeti.Probability.blockLaw_apply_rectangle PtildeLaw X' (fun j : Fin (n + 1) ↦ j.val)
      (fun j ↦ hX'.aemeasurable j.val) C' hsnoc_meas] at hmix
    rw [hpre, hmix]
    have h_ae_prod :
        (fun ω ↦ ∏ j : Fin (n + 1), (Q ω : Measure α) (C' j)) =ᵐ[PtildeLaw]
          fun ω ↦ ((∏ i : Fin n, ν[|D (f i)] (A i)) * ν[|D kₙ] B) *
            ((∏ i : Fin n, Ptilde ω (D (f i))) * Ptilde ω (D kₙ)) := by
      have h_all : ∀ᵐ ω ∂PtildeLaw,
          (∀ i : Fin n, (Q ω : Measure α) (A' i) = Ptilde ω (D (f i)) * ν[|D (f i)] (A i)) ∧
            (Q ω : Measure α) B' = Ptilde ω (D kₙ) * ν[|D kₙ] B :=
        (ae_all_iff.mpr fun i ↦ hQ_ae_inter (A i) (hA i) (f i)).and
          (hQ_ae_inter B hB kₙ)
      filter_upwards [h_all] with ω ⟨h1, h2⟩
      dsimp only [C']
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [h2, Finset.prod_congr rfl fun i _ ↦ h1 i, Finset.prod_mul_distrib]
      ring
    have h_meas_prod : Measurable fun ω ↦
        (∏ i : Fin n, Ptilde ω (D (f i))) * Ptilde ω (D kₙ) :=
      (Finset.measurable_prod Finset.univ fun i _ ↦
        (Measure.measurable_coe (hD_meas (f i))).comp hDP.measurable).mul
        ((Measure.measurable_coe (hD_meas kₙ)).comp hDP.measurable)
    rw [lintegral_congr_ae h_ae_prod]
    exact lintegral_const_mul _ h_meas_prod
  have h_rhs_term :
      ((PtildeLaw.map Z) ⊗ₘ mvpsPredictiveKernel n θ ν R) ((Set.univ.pi A') ×ˢ B') =
        ((∏ i : Fin n, ν[|D (f i)] (A i)) * ν[|D kₙ] B) *
          (((ENNReal.ofReal θ + (n : ℝ≥0∞))⁻¹ *
            (ENNReal.ofReal θ * ν (D kₙ) +
              ((Finset.univ.filter fun i : Fin n ↦ f i = kₙ).card : ℝ≥0∞))) *
            ∫⁻ ω, ∏ i : Fin n, Ptilde ω (D (f i)) ∂PtildeLaw) := by
    rw [Measure.compProd_apply_prod (MeasurableSet.univ_pi hA'_meas) hB'_meas]
    have h_ker_const : ∀ x ∈ Set.univ.pi A',
        mvpsPredictiveKernel n θ ν R x B' =
          ν[|D kₙ] B *
            ((ENNReal.ofReal θ + (n : ℝ≥0∞))⁻¹ *
              (ENNReal.ofReal θ * ν (D kₙ) +
                ((Finset.univ.filter fun i : Fin n ↦ f i = kₙ).card : ℝ≥0∞))) := by
      intro x hx
      have hx_mem : ∀ i : Fin n, x i ∈ D (f i) := fun i ↦ (hx i (Set.mem_univ i)).2
      rw [mvpsPredictiveKernel_apply_set]
      have h_univ : ∑ i : Fin n, R (x i) Set.univ = (n : ℝ≥0∞) := by simp [measure_univ]
      have h_sum_B' : ∑ i : Fin n, R (x i) B' =
          ((Finset.univ.filter fun i : Fin n ↦ f i = kₙ).card : ℝ≥0∞) * ν[|D kₙ] B := by
        have h_each : ∀ i : Fin n,
            R (x i) B' = if f i = kₙ then ν[|D kₙ] B else 0 := fun i ↦ by
          rw [partitionCondKernel_apply_of_mem ν hD_meas hD_disj (hx_mem i)]
          by_cases hik : f i = kₙ
          · rw [ite_eq_left hik, cond_apply (hD_meas (f i)), cond_apply (hD_meas kₙ), hik]
            congr 1; dsimp only [B']
            rw [Set.inter_comm B (D kₙ), ← Set.inter_assoc, Set.inter_self]
          · rw [ite_eq_right hik, cond_apply (hD_meas (f i))]
            have h_empty : D (f i) ∩ B' = ∅ := Set.eq_empty_of_forall_notMem
              fun z ⟨hz1, _, hz2⟩ ↦ Set.disjoint_left.mp (hD_disj hik) hz1 hz2
            rw [h_empty, measure_empty, mul_zero]
        simp_rw [h_each, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul]
      have hν_B' : ν B' = ν (D kₙ) * ν[|D kₙ] B := by
        dsimp only [B']
        rw [Set.inter_comm, ← cond_mul_eq_inter (hD_meas kₙ) B ν, mul_comm]
      rw [h_univ, h_sum_B', hν_B']
      ring
    rw [setLIntegral_congr_fun (MeasurableSet.univ_pi hA'_meas) h_ker_const, setLIntegral_const]
    have h_prefix_mass : (PtildeLaw.map Z) (Set.univ.pi A') =
        (∏ i : Fin n, ν[|D (f i)] (A i)) *
          ∫⁻ ω, ∏ i : Fin n, Ptilde ω (D (f i)) ∂PtildeLaw := by
      have hmix := (mixedIIDWith_of_conditionallyIIDWith hX').blockLaw_univ_pi
        (fun i : Fin n ↦ i.val) Fin.val_injective A' hA'_meas
      rw [TauCeti.Probability.blockLaw_apply_rectangle PtildeLaw X' (fun i : Fin n ↦ i.val)
        (fun i ↦ hX'.aemeasurable i.val) A' hA'_meas] at hmix
      have hpre_Z : Z ⁻¹' (Set.univ.pi A') = {ω | ∀ i : Fin n, X' i.val ω ∈ A' i} := by
        ext ω; simp [Z]
      rw [Measure.map_apply_of_aemeasurable hZ_ae (MeasurableSet.univ_pi hA'_meas), hpre_Z, hmix]
      have h_ae_prod : (fun ω ↦ ∏ i : Fin n, (Q ω : Measure α) (A' i)) =ᵐ[PtildeLaw]
          fun ω ↦ (∏ i : Fin n, ν[|D (f i)] (A i)) * ∏ i : Fin n, Ptilde ω (D (f i)) := by
        filter_upwards [ae_all_iff.mpr fun i ↦ hQ_ae_inter (A i) (hA i) (f i)] with ω h1
        rw [Finset.prod_congr rfl fun i _ ↦ h1 i, Finset.prod_mul_distrib]
        ring
      have h_meas_prod' : Measurable fun ω ↦ ∏ i : Fin n, Ptilde ω (D (f i)) :=
        Finset.measurable_prod Finset.univ fun i _ ↦
          (Measure.measurable_coe (hD_meas (f i))).comp hDP.measurable
      rw [lintegral_congr_ae h_ae_prod]
      exact lintegral_const_mul _ h_meas_prod'
    rw [h_prefix_mass]
    ring
  rw [h_lhs_term, h_rhs_term, dirichletProcess_cell_moment_ratio hθ ν hD_meas hD_disj hD_pos hDP
    n f kₙ]

/-- **Countable-partition mixture prior (Part (b), forward direction)**: given a Dirichlet process
`Ptilde ~ DP(θ ν)` (`0 < θ`, `[IsProbabilityMeasure ν]`), a countable measurable partition
`D : ℕ → Set α` with `∀ k, 0 < ν (D k)`, and a sequence `X'` conditionally i.i.d. given
`ω ↦ coarsenPartitionProba ν D (Ptilde ω)`, the sequence `X'` is exchangeable and satisfies
`IsMVPS PtildeLaw X' θ ν (partitionCondKernel ν D hD_meas)`. -/
theorem isMVPS_of_conditionallyIIDWith_coarsenPartition {Ω : Type*} [MeasurableSpace Ω]
    {θ : ℝ} (hθ : 0 < θ) (ν : Measure α) [IsProbabilityMeasure ν]
    {D : ℕ → Set α} (hD_meas : ∀ k, MeasurableSet (D k))
    (hD_disj : Pairwise (Disjoint on D)) (hD_univ : (⋃ k, D k) = Set.univ)
    (hD_pos : ∀ k, 0 < ν (D k))
    {PtildeLaw : Measure Ω} {Ptilde : Ω → Measure α} {X' : ℕ → Ω → α}
    (hDP : IsDirichletProcess PtildeLaw Ptilde (ENNReal.ofReal θ • ν))
    (hX' : TauCeti.Probability.ConditionallyIIDWith PtildeLaw X'
      (fun ω ↦ coarsenPartitionProba ν D (Ptilde ω))) :
    TauCeti.Probability.Exchangeable PtildeLaw X' ∧
      IsMVPS PtildeLaw X' θ ν (partitionCondKernel ν D hD_meas) := by
  classical
  have hP := hDP.isProbabilityMeasure
  let R := partitionCondKernel ν D hD_meas
  have hR_markov : IsMarkovKernel R :=
    isMarkovKernel_partitionCondKernel ν hD_meas hD_disj hD_univ (fun k ↦ (hD_pos k).ne')
  have hX0_law : HasLaw (X' 0) ν PtildeLaw :=
    hasLaw_zero_of_conditionallyIIDWith_coarsenPartition hθ ν hD_meas hD_disj hD_univ hD_pos
      hDP hX'
  refine ⟨hX'.exchangeable, hP, hθ, inferInstance, fun x ↦ measure_lt_top (R x) Set.univ,
    hX0_law, fun n _ ↦ ?_⟩
  have : IsMarkovKernel (mvpsPredictiveKernel n θ ν R) :=
    isMarkovKernel_mvpsPredictiveKernel n hθ ν R (fun x ↦ measure_lt_top (R x) Set.univ)
  let Z : Ω → Fin n → α := fun ω i ↦ X' i.val ω
  have hZ_ae : AEMeasurable Z PtildeLaw := AEMeasurable.of_eval fun i ↦ hX'.aemeasurable i.val
  refine ⟨hZ_ae.prodMk (hX'.aemeasurable n), Measure.ext_prod fun {S} {B} hS hB ↦ ?_⟩
  let M₁ : Measure (Fin n → α) :=
    ((PtildeLaw.map fun ω ↦ (Z ω, X' n ω)).restrict (Set.univ ×ˢ B)).map Prod.fst
  let M₂ : Measure (Fin n → α) :=
    (((PtildeLaw.map Z) ⊗ₘ mvpsPredictiveKernel n θ ν R).restrict (Set.univ ×ˢ B)).map Prod.fst
  have hM₁_eval : ∀ {T : Set (Fin n → α)}, MeasurableSet T →
      M₁ T = (PtildeLaw.map fun ω ↦ (Z ω, X' n ω)) (T ×ˢ B) := fun {T} hT ↦ by
    rw [Measure.map_apply measurable_fst hT, Measure.restrict_apply (measurable_fst hT)]
    congr 1; ext ⟨x, y⟩; simp [and_comm]
  have hM₂_eval : ∀ {T : Set (Fin n → α)}, MeasurableSet T →
      M₂ T = ((PtildeLaw.map Z) ⊗ₘ mvpsPredictiveKernel n θ ν R) (T ×ˢ B) := fun {T} hT ↦ by
    rw [Measure.map_apply measurable_fst hT, Measure.restrict_apply (measurable_fst hT)]
    congr 1; ext ⟨x, y⟩; simp [and_comm]
  suffices hM_eq : M₁ = M₂ by
    have hS_eq := congrArg (fun m : Measure (Fin n → α) ↦ m S) hM_eq
    rwa [hM₁_eval hS, hM₂_eval hS] at hS_eq
  have hM₁_fin : IsFiniteMeasure M₁ := inferInstance
  refine Measure.ext_pi fun A hA ↦ ?_
  rw [hM₁_eval (MeasurableSet.univ_pi hA), hM₂_eval (MeasurableSet.univ_pi hA)]
  let cellBox : (Fin n → ℕ) → ℕ → Set ((Fin n → α) × α) :=
    fun f k ↦ (Set.univ.pi fun i ↦ A i ∩ D (f i)) ×ˢ (B ∩ D k)
  have hcell_meas : ∀ (f : Fin n → ℕ) (k : ℕ), MeasurableSet (cellBox f k) := fun f k ↦
    (MeasurableSet.univ_pi fun i ↦ (hA i).inter (hD_meas (f i))).prod (hB.inter (hD_meas k))
  have hcell_disj : Pairwise (Disjoint on fun p : (Fin n → ℕ) × ℕ ↦ cellBox p.1 p.2) := by
    rintro ⟨f₁, k₁⟩ ⟨f₂, k₂⟩ hne
    rw [Function.onFun]
    by_cases hf : f₁ = f₂
    · have hk : k₁ ≠ k₂ := fun h ↦ hne (Prod.ext hf h)
      refine Set.disjoint_left.mpr fun ⟨x, y⟩ ⟨_, hy₁⟩ ⟨_, hy₂⟩ ↦ ?_
      exact Set.disjoint_left.mp (hD_disj hk) hy₁.2 hy₂.2
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
      refine Set.disjoint_left.mpr fun ⟨x, y⟩ ⟨hx₁, _⟩ ⟨hx₂, _⟩ ↦ ?_
      exact Set.disjoint_left.mp (hD_disj hi) (hx₁ i (Set.mem_univ i)).2 (hx₂ i (Set.mem_univ i)).2
  have hcell_union : (⋃ p : (Fin n → ℕ) × ℕ, cellBox p.1 p.2) = (Set.univ.pi A) ×ˢ B := by
    ext ⟨x, y⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ_pi, Set.mem_inter_iff, cellBox]
    constructor
    · rintro ⟨⟨f, k⟩, h1, hyB, _⟩; exact ⟨fun i ↦ (h1 i).1, hyB⟩
    · rintro ⟨hx, hyB⟩
      have hf_ex : ∀ i : Fin n, ∃ m, x i ∈ D m := fun i ↦
        Set.mem_iUnion.mp (hD_univ.symm ▸ Set.mem_univ (x i))
      choose f hf using hf_ex
      obtain ⟨k, hyk⟩ := Set.mem_iUnion.mp (hD_univ.symm ▸ Set.mem_univ y)
      exact ⟨⟨f, k⟩, fun i ↦ ⟨hx i, hf i⟩, hyB, hyk⟩
  rw [← hcell_union, measure_iUnion hcell_disj (fun p ↦ hcell_meas p.1 p.2),
    measure_iUnion hcell_disj (fun p ↦ hcell_meas p.1 p.2)]
  refine tsum_congr fun ⟨f, kₙ⟩ ↦ ?_
  exact cellBox_prod_eq_of_coarsenPartition hθ ν hD_meas hD_disj hD_univ hD_pos hDP hX' n hA hB f
    kₙ

end PartitionMixture

private lemma map_block_eq_map_pathLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (X : ℕ → Ω → α) (hX : ∀ n, AEMeasurable (X n) P) {n : ℕ}
    (g : Fin n → ℕ) :
    P.map (fun ω i ↦ X (g i) ω) =
      (TauCeti.Probability.pathLaw P X).map (fun x i ↦ x (g i)) := by
  have hae : AEMeasurable (fun ω k ↦ X k ω) P := AEMeasurable.of_eval hX
  rw [TauCeti.Probability.pathLaw_def, AEMeasurable.map_map_of_aemeasurable
    (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (g i)).aemeasurable hae]
  rfl

private lemma exchangeable_of_pathLaw_eq {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace α] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℕ → Ω₁ → α} {X₂ : ℕ → Ω₂ → α} (h₁ : ∀ n, AEMeasurable (X₁ n) P₁)
    (h₂ : ∀ n, AEMeasurable (X₂ n) P₂)
    (hpath : TauCeti.Probability.pathLaw P₁ X₁ = TauCeti.Probability.pathLaw P₂ X₂)
    (hExch₂ : TauCeti.Probability.Exchangeable P₂ X₂) :
    TauCeti.Probability.Exchangeable P₁ X₁ := by
  intro n σ
  have hExch₂_n := hExch₂ n σ
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.prefixLaw_def,
    TauCeti.Probability.blockLaw_def] at hExch₂_n ⊢
  rw [map_block_eq_map_pathLaw P₁ X₁ h₁ (fun i ↦ (σ i).val),
    map_block_eq_map_pathLaw P₁ X₁ h₁ (fun i ↦ i.val), hpath,
    ← map_block_eq_map_pathLaw P₂ X₂ h₂ (fun i ↦ (σ i).val),
    ← map_block_eq_map_pathLaw P₂ X₂ h₂ (fun i ↦ i.val), hExch₂_n]

/-- **Countable-partition mixture prior (existence and path-law uniqueness)**: given `0 < θ`, a
probability measure `ν`, and a measurable partition `D : ℕ → Set α` with `∀ k, 0 < ν (D k)`,
there exists a probability space `(Ω', P')`, a Dirichlet process `Ptilde ~ DP(θ ν)`, and a sequence
`X' : ℕ → Ω' → α` conditionally i.i.d. given `coarsenPartitionProba ν D ∘ Ptilde` such that `X'` is
exchangeable and satisfies `IsMVPS P' X' θ ν (partitionCondKernel ν D hD_meas)`, and any process `X`
on any measurable space satisfying `IsMVPS P X θ ν (partitionCondKernel ν D hD_meas)` is
exchangeable and shares the exact path law `pathLaw P X = pathLaw P' X'`. -/
theorem exists_dirichletMixture_isMVPS_and_pathLaw_eq.{u, v} {α : Type u} [MeasurableSpace α]
    {θ : ℝ} (hθ : 0 < θ) (ν : Measure α) [IsProbabilityMeasure ν]
    (D : ℕ → Set α) (hD_meas : ∀ k, MeasurableSet (D k))
    (hD_disj : Pairwise (Disjoint on D)) (hD_univ : (⋃ k, D k) = Set.univ)
    (hD_pos : ∀ k, 0 < ν (D k)) :
    ∃ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (P' : @Measure Ω' mΩ')
      (Ptilde : Ω' → Measure α) (X' : ℕ → Ω' → α),
      IsProbabilityMeasure P' ∧
      IsDirichletProcess P' Ptilde (ENNReal.ofReal θ • ν) ∧
      TauCeti.Probability.ConditionallyIIDWith P' X'
        (fun ω' ↦ coarsenPartitionProba ν D (Ptilde ω')) ∧
      TauCeti.Probability.Exchangeable P' X' ∧
      IsMVPS P' X' θ ν (partitionCondKernel ν D hD_meas) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → α},
        IsMVPS P X θ ν (partitionCondKernel ν D hD_meas) →
          TauCeti.Probability.Exchangeable P X ∧
            TauCeti.Probability.pathLaw P X = TauCeti.Probability.pathLaw P' X' := by
  have hα0 : (ENNReal.ofReal θ • ν) Set.univ ≠ 0 := by
    simp [(ENNReal.ofReal_pos.mpr hθ).ne']
  have hαfin : (ENNReal.ofReal θ • ν) Set.univ < ∞ := by
    simp [ENNReal.ofReal_lt_top]
  obtain ⟨Ω₀, mΩ₀, P₀, Ptilde₀, hDP₀, -, -⟩ := exists_isDirichletProcess hα0 hαfin
  have hP₀ : IsProbabilityMeasure P₀ := hDP₀.isProbabilityMeasure
  let Q₀ : Ω₀ → ProbabilityMeasure α := fun ω₀ ↦ coarsenPartitionProba ν D (Ptilde₀ ω₀)
  have hQ₀ : Measurable Q₀ := (measurable_coarsenPartitionProba ν D hD_meas).comp hDP₀.measurable
  let P' : Measure (Ω₀ × (ℕ → α)) := TauCeti.Probability.iidMixtureLaw P₀ Q₀
  have hP' : IsProbabilityMeasure P' := TauCeti.Probability.isProbabilityMeasure_iidMixtureLaw hQ₀
  let Ptilde : Ω₀ × (ℕ → α) → Measure α := fun q ↦ Ptilde₀ q.1
  let X' : ℕ → Ω₀ × (ℕ → α) → α := fun n q ↦ q.2 n
  have hPtilde_meas : Measurable Ptilde := hDP₀.measurable.comp measurable_fst
  have hIdent : IdentDistrib Ptilde₀ Ptilde P₀ P' := by
    refine ⟨hDP₀.measurable.aemeasurable, hPtilde_meas.aemeasurable, ?_⟩
    rw [show Ptilde = Ptilde₀ ∘ Prod.fst from rfl,
      ← Measure.map_map hDP₀.measurable measurable_fst,
      TauCeti.Probability.iidMixtureLaw_map_fst hQ₀]
  have hDP' : IsDirichletProcess P' Ptilde (ENNReal.ofReal θ • ν) :=
    hDP₀.of_identDistrib hPtilde_meas hIdent
  have hCIID' : TauCeti.Probability.ConditionallyIIDWith P' X'
      (fun q ↦ coarsenPartitionProba ν D (Ptilde q)) := by
    simpa only [Q₀, Ptilde] using TauCeti.Probability.conditionallyIIDWith_iidMixtureLaw hQ₀
  obtain ⟨hExch', hMVPS'⟩ := isMVPS_of_conditionallyIIDWith_coarsenPartition hθ ν hD_meas hD_disj
    hD_univ hD_pos hDP' hCIID'
  refine ⟨Ω₀ × (ℕ → α), inferInstance, P', Ptilde, X', hP', hDP', hCIID', hExch', hMVPS',
    fun {Ω} _ {P} {X} hMVPS ↦ ?_⟩
  have hpath := pathLaw_eq_of_isMVPS hMVPS hMVPS'
  exact ⟨exchangeable_of_pathLaw_eq hMVPS.aemeasurable hMVPS'.aemeasurable hpath hExch', hpath⟩

end PaperLib.ProbabilityTheory
