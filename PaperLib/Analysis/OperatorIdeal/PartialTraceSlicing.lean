module

public import PaperLib.Analysis.OperatorIdeal.PartialTrace
public import PaperLib.Analysis.OperatorIdeal.TraceDuality

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Operator-Level Partial Trace Slicing on Trace-Class Bipartite Operators

This module lifts the bipartite state partial trace `ContinuousLinearMap.partialTraceSnd` to a
contractive `ℂ`-linear operator
`PaperLib.ContinuousLinearMap.partialTraceSndOp :`
`PaperLib.OperatorIdeal.TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) →L[ℂ]`
`PaperLib.OperatorIdeal.TraceClassEnd H₁`
(`I ⊗ Tr`), establishing:

1. **Rank-one evaluation and contractivity**: `partialTraceSndOp` sends `|Ψ⟩⟨Φ|` to
   `Tr_{H₂}(|Ψ⟩⟨Φ|)` (`PaperLib.ContinuousLinearMap.partialTraceSndOp_traceClassRankOne`),
   evaluates on pure-tensor rank-one operators as
   `(I ⊗ Tr)(|u₁ ⊗ v₁⟩⟨u₂ ⊗ v₂|) = ⟪v₂, v₁⟫_ℂ • |u₁⟩⟨u₂|`
   (`PaperLib.ContinuousLinearMap.partialTraceSndOp_traceClassRankOne_tmul`), and is contractive:
   `‖partialTraceSndOp R‖ ≤ ‖R‖` (`PaperLib.ContinuousLinearMap.norm_partialTraceSndOp_le`).
2. **Trace slicing duality (`Tr(C (I ⊗ Tr)(R)) = Tr((C ⊗ I) R)`)**: for every bounded operator
   `C : H₁ →L[ℂ] H₁` and trace-class operator `R` on `UniformSpace.Completion (H₁ ⊗[ℂ] H₂)`,
   `TauCeti.traceClassTraceCLM ℂ H₁ (PaperLib.OperatorIdeal.mulLeftCLM C (partialTraceSndOp R)) =`
   `TauCeti.traceClassTraceCLM ℂ _ (PaperLib.OperatorIdeal.mulLeftCLM ((C.rTensor H₂).completion)`
   `R)` (`PaperLib.ContinuousLinearMap.traceClassTraceCLM_mulLeft_partialTraceSndOp`).
3. **Total trace preservation (`Tr((I ⊗ Tr)(R)) = Tr(R)`)**: specializing trace slicing duality
   to the identity operator gives `TauCeti.traceClassTraceCLM ℂ H₁ (partialTraceSndOp R) =`
   `TauCeti.traceClassTraceCLM ℂ _ R`
   (`PaperLib.ContinuousLinearMap.traceClassTraceCLM_partialTraceSndOp`).

## Main declarations

- `PaperLib.ContinuousLinearMap.traceClassPartialSnd`: rank-one partial trace `Tr_{H₂}(|Ψ⟩⟨Φ|)`
  packaged in `PaperLib.OperatorIdeal.TraceClassEnd H₁`.
- `PaperLib.ContinuousLinearMap.partialTraceSndOp`: contractive `ℂ`-linear operator
  `PaperLib.OperatorIdeal.TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) →L[ℂ]`
  `PaperLib.OperatorIdeal.TraceClassEnd H₁`.
- `PaperLib.ContinuousLinearMap.partialTraceSndOp_traceClassRankOne`,
  `PaperLib.ContinuousLinearMap.partialTraceSndOp_traceClassRankOne_tmul`,
  `PaperLib.ContinuousLinearMap.norm_partialTraceSndOp_le`: evaluation and contractivity
  properties.
- `PaperLib.ContinuousLinearMap.traceClassTraceCLM_mulLeft_partialTraceSndOp`,
  `PaperLib.ContinuousLinearMap.traceClassTraceCLM_partialTraceSndOp`: cyclic trace duality
  `Tr(C (I ⊗ Tr)(R)) = Tr((C ⊗ I) R)` and total trace preservation `Tr((I ⊗ Tr)(R)) = Tr(R)`.

## References

- B. Simon, *Trace Ideals and Their Applications*, 2nd ed., Mathematical Surveys and Monographs
  **120**, American Mathematical Society (2010), doi:10.1090/surv/120.
- V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press (2003),
  doi:10.1017/cbo9780511546631.
- A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Mem. Amer. Math. Soc.
  **16** (1955), doi:10.1090/memo/0016.
-/

public section

open Filter Topology InnerProductSpace PaperLib.OperatorIdeal UniformSpace
open _root_.ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace TensorProduct

namespace PaperLib.ContinuousLinearMap

section PartialTraceSlicing

universe v w

variable {H₁ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  {H₂ : Type w} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Rank-one partial trace `Tr_{H₂}(|Ψ⟩⟨Φ|)` packaged as an element of
`PaperLib.OperatorIdeal.TraceClassEnd H₁`. -/
noncomputable def traceClassPartialSnd
    (Ψ Φ : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) : TraceClassEnd H₁ :=
  ⟨partialTraceSnd Ψ Φ, partialTraceSnd_mem_traceClass Ψ Φ⟩

/-- Definitional characterization of `PaperLib.ContinuousLinearMap.traceClassPartialSnd`. -/
theorem traceClassPartialSnd_def (Ψ Φ : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :
    traceClassPartialSnd Ψ Φ = ⟨partialTraceSnd Ψ Φ, partialTraceSnd_mem_traceClass Ψ Φ⟩ := (rfl)

@[simp, grind =]
theorem toContinuousLinearMap_traceClassPartialSnd
    (Ψ Φ : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :
    (traceClassPartialSnd Ψ Φ).toContinuousLinearMap = partialTraceSnd Ψ Φ := (rfl)

/-- Trace-norm bound `‖traceClassPartialSnd Ψ Φ‖ ≤ ‖Ψ‖ * ‖Φ‖`. -/
theorem norm_traceClassPartialSnd_le (Ψ Φ : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :
    ‖traceClassPartialSnd Ψ Φ‖ ≤ ‖Ψ‖ * ‖Φ‖ := by
  rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, toContinuousLinearMap_traceClassPartialSnd]
  have h := nuclearENorm_partialTraceSnd_le (𝕜 := ℂ) Ψ Φ
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg Ψ) (norm_nonneg Φ)))

/-- Trace duality identity on rank-one bipartite states:
`traceDual C (traceClassPartialSnd Ψ Φ) = traceDual ((C.rTensor H₂).completion) (|Ψ⟩⟨Φ|)`. -/
private theorem traceDual_traceClassPartialSnd (C : H₁ →L[ℂ] H₁)
    (Ψ Φ : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :
    traceDual C (traceClassPartialSnd Ψ Φ) =
      traceDual ((C.rTensor H₂).completion) (traceClassRankOne Ψ Φ) := by
  rw [traceDual_apply, TauCeti.traceClassTraceCLM_apply, traceDual_traceClassRankOne,
    mulLeftCLM_def]
  exact operatorTrace_comp_partialTraceSnd C Ψ Φ

/-- Existence of a unique trace-class image `S : TraceClassEnd H₁` with `‖S‖ ≤ ‖R‖` and
`traceDual C S = traceDual ((C.rTensor H₂).completion) R` for all `C : H₁ →L[ℂ] H₁`. -/
private theorem exists_partialTraceSnd_of_traceClass
    (R : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    ∃ S : TraceClassEnd H₁,
      ‖S‖ ≤ ‖R‖ ∧
      ∀ C : H₁ →L[ℂ] H₁,
        traceDual C S = traceDual ((C.rTensor H₂).completion) R := by
  have hfin : R.toContinuousLinearMap.nuclearENorm ≠ ∞ := by
    have h1 := R.gauge_lt_top.ne
    rwa [TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at h1
  obtain ⟨ι, e, u, σ, hcount, he, hu, hσ_pos, hσ_null, hsum, hsing⟩ :=
    (R.toContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top
      hfin).exists_orthonormal_hasSum_rankOne
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hσ_sum : Summable σ :=
    (TauCeti.summable_decreasingRearrangement_iff hσ₀ hσ_null).1 <| by
      simpa only [hsing] using
        NNReal.summable_coe.2 ((R.toContinuousLinearMap.nuclearENorm_ne_top_iff_summable).1 hfin)
  have hσ_tsum : (∑' i : ι, σ i) = ‖R‖ := by
    rw [← TauCeti.tsum_decreasingRearrangement hσ₀ hσ_null]
    simp_rw [← hsing]
    rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, nuclearENorm_def,
      ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
    rfl
  have : Countable ι := hcount
  let enc : Encodable ι := Encodable.ofCountable ι
  let dec : ℕ → Option ι := @Encodable.decode₂ ι enc
  classical
  let decodeFinset : ℕ → Finset ι := fun k ↦ Option.toFinset (dec k)
  let stepBound : ℕ → ℝ := fun k ↦
    match dec k with
    | none => 0
    | some i => σ i
  have hstepBound_nonneg (k : ℕ) : 0 ≤ stepBound k := by
    dsimp [stepBound]
    cases dec k with
    | none => exact le_rfl
    | some i => exact hσ₀ i
  have hstepBound_eq_sum (k : ℕ) : stepBound k = ∑ i ∈ decodeFinset k, σ i := by
    dsimp [stepBound, decodeFinset]
    cases dec k <;> simp
  have hdisj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → Disjoint (decodeFinset k₁) (decodeFinset k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    dsimp [decodeFinset] at hi₁ hi₂
    cases h₁ : dec k₁ with
    | none => simp [h₁] at hi₁
    | some a₁ =>
      cases h₂ : dec k₂ with
      | none => simp [h₂] at hi₂
      | some a₂ =>
        rw [h₁, Option.toFinset_some, Finset.mem_singleton] at hi₁
        rw [h₂, Option.toFinset_some, Finset.mem_singleton] at hi₂
        subst hi₁ hi₂
        have hk₁ : enc.encode i = k₁ := (@Encodable.decode₂_eq_some ι enc k₁ i).mp h₁
        have hk₂ : enc.encode i = k₂ := (@Encodable.decode₂_eq_some ι enc k₂ i).mp h₂
        exact hne (hk₁.symm.trans hk₂)
  have hfin_bound : ∀ F : Finset ℕ, ∑ k ∈ F, stepBound k ≤ ∑' i : ι, σ i := by
    intro F
    have hsum_bi : ∑ k ∈ F, stepBound k = ∑ i ∈ F.biUnion decodeFinset, σ i := by
      rw [Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne)]
      exact Finset.sum_congr rfl fun k _ ↦ hstepBound_eq_sum k
    rw [hsum_bi]
    exact hσ_sum.sum_le_tsum _ fun i _ ↦ hσ₀ i
  have hstep_sum : Summable stepBound := summable_of_sum_le hstepBound_nonneg hfin_bound
  have hstep_tsum : (∑' k : ℕ, stepBound k) ≤ ∑' i : ι, σ i :=
    Real.tsum_le_of_sum_le hstepBound_nonneg hfin_bound
  let termS : ι → TraceClassEnd H₁ :=
    fun i ↦ (σ i : ℂ) • traceClassPartialSnd (u i) (e i)
  have htermS_norm (i : ι) : ‖termS i‖ ≤ σ i := by
    calc
      ‖(σ i : ℂ) • traceClassPartialSnd (u i) (e i)‖
          = σ i * ‖traceClassPartialSnd (u i) (e i)‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hσ₀ i)]
      _ ≤ σ i * (‖u i‖ * ‖e i‖) :=
            mul_le_mul_of_nonneg_left (norm_traceClassPartialSnd_le (u i) (e i)) (hσ₀ i)
      _ = σ i := by rw [hu.1 i, he.1 i, mul_one, mul_one]
  let partialS : ℕ → TraceClassEnd H₁ := fun n ↦
    Nat.rec 0 (fun k acc ↦
      acc + match dec k with
            | none => 0
            | some i => termS i) n
  have hS_step (k : ℕ) : ‖partialS (k + 1) - partialS k‖ ≤ stepBound k := by
    dsimp [partialS, stepBound]
    cases dec k with
    | none => simp
    | some i =>
      rw [add_sub_cancel_left]
      exact htermS_norm i
  have hS_norm_le (n : ℕ) : ‖partialS n‖ ≤ ∑ k ∈ Finset.range n, stepBound k := by
    induction n with
    | zero => simp [partialS]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      calc
        ‖partialS (k + 1)‖ = ‖partialS k + (partialS (k + 1) - partialS k)‖ := by
          rw [add_sub_cancel]
        _ ≤ ‖partialS k‖ + ‖partialS (k + 1) - partialS k‖ := norm_add_le _ _
        _ ≤ (∑ j ∈ Finset.range k, stepBound j) + stepBound k := add_le_add ih (hS_step k)
  have hcauchyS : CauchySeq partialS :=
    cauchySeq_of_summable_dist
      (hstep_sum.of_nonneg_of_le (fun _ ↦ dist_nonneg) fun k ↦ by
        rw [dist_comm, dist_eq_norm]
        exact hS_step k)
  obtain ⟨S, hS_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchyS
  let termR : ι → TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :=
    fun i ↦ (σ i : ℂ) • traceClassRankOne (u i) (e i)
  have htermR_norm (i : ι) : ‖termR i‖ = σ i := by
    simp [termR, norm_smul, abs_of_nonneg (hσ₀ i), he.1 i, hu.1 i]
  let partialR : ℕ → TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) := fun n ↦
    Nat.rec 0 (fun k acc ↦
      acc + match dec k with
            | none => 0
            | some i => termR i) n
  have hR_step (k : ℕ) : ‖partialR (k + 1) - partialR k‖ ≤ stepBound k := by
    dsimp [partialR, stepBound]
    cases dec k with
    | none => simp
    | some i =>
      rw [add_sub_cancel_left, htermR_norm i]
  have hcauchyR : CauchySeq partialR :=
    cauchySeq_of_summable_dist
      (hstep_sum.of_nonneg_of_le (fun _ ↦ dist_nonneg) fun k ↦ by
        rw [dist_comm, dist_eq_norm]
        exact hR_step k)
  obtain ⟨R', hR'_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchyR
  have hR_coe (n : ℕ) :
      (partialR n).toContinuousLinearMap =
        ∑ i ∈ (Finset.range n).biUnion decodeFinset, (σ i : ℂ) • rankOne ℂ (u i) (e i) := by
    induction n with
    | zero => simp [partialR]
    | succ k ih =>
      have hbi : ((Finset.range (k + 1)).biUnion decodeFinset) =
          ((Finset.range k).biUnion decodeFinset) ∪ decodeFinset k := by
        rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
      have hdisj_k : Disjoint ((Finset.range k).biUnion decodeFinset) (decodeFinset k) := by
        rw [Finset.disjoint_biUnion_left]
        intro j hj
        rw [Finset.mem_range] at hj
        exact hdisj j k (Nat.ne_of_lt hj)
      rw [hbi, Finset.sum_union hdisj_k]
      change (partialR k + match dec k with
            | none => 0
            | some i => termR i).toContinuousLinearMap = _
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, ih]
      congr 1
      dsimp [decodeFinset, termR]
      cases dec k with
      | none => simp
      | some i =>
        simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
          toContinuousLinearMap_traceClassRankOne]
  have hR_tendsto_coe :
      Tendsto (fun n ↦ (partialR n).toContinuousLinearMap) atTop
        (𝓝 R.toContinuousLinearMap) := by
    have hnet : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, (σ i : ℂ) • rankOne ℂ (u i) (e i))
        atTop (𝓝 R.toContinuousLinearMap) := by
      simpa [HasSum, SummationFilter.unconditional_filter] using hsum
    have hmon : Tendsto (fun n : ℕ ↦ (Finset.range n).biUnion decodeFinset) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro s₀
      refine ⟨(s₀.image enc.encode).sup id + 1, fun n hn i hi ↦ ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨enc.encode i, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : enc.encode i ≤ (s₀.image enc.encode).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hi)
        omega
      · simp [decodeFinset, dec, @Encodable.decode₂_encode ι enc]
    exact (hnet.comp hmon).congr fun n ↦ (hR_coe n).symm
  have hR'_eq : R' = R := by
    apply TauCeti.OperatorGauge.Carrier.ext
    have hsub : Continuous
        (fun T : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) ↦
          T.toContinuousLinearMap) :=
      Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ hd ↦ by
        rw [dist_eq_norm] at hd
        rw [dist_eq_norm, ← TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub]
        exact (TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le _).trans_lt hd⟩
    exact tendsto_nhds_unique ((hsub.tendsto R').comp hR'_tendsto) hR_tendsto_coe
  have hR_tendsto : Tendsto partialR atTop (𝓝 R) := hR'_eq ▸ hR'_tendsto
  refine ⟨S, ?_, fun C ↦ ?_⟩
  · have hlim_norm : Tendsto (fun n ↦ ‖partialS n‖) atTop (𝓝 ‖S‖) :=
      (continuous_norm.tendsto S).comp hS_tendsto
    have hlim_sum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, stepBound k) atTop
        (𝓝 (∑' k : ℕ, stepBound k)) :=
      hstep_sum.hasSum.tendsto_sum_nat
    have hle_tsum : ‖S‖ ≤ ∑' k : ℕ, stepBound k :=
      le_of_tendsto_of_tendsto hlim_norm hlim_sum (Eventually.of_forall hS_norm_le)
    exact hle_tsum.trans (hstep_tsum.trans hσ_tsum.le)
  · have hpair (n : ℕ) :
        traceDual C (partialS n) = traceDual ((C.rTensor H₂).completion) (partialR n) := by
      induction n with
      | zero => simp [partialS, partialR]
      | succ k ih =>
        change traceDual C (partialS k + match dec k with
              | none => 0
              | some i => termS i) =
            traceDual ((C.rTensor H₂).completion) (partialR k + match dec k with
              | none => 0
              | some i => termR i)
        rw [map_add, map_add, ih]
        congr 1
        cases dec k with
        | none => simp
        | some i =>
          change traceDual C ((σ i : ℂ) • traceClassPartialSnd (u i) (e i)) =
            traceDual ((C.rTensor H₂).completion)
              ((σ i : ℂ) • traceClassRankOne (u i) (e i))
          rw [map_smul (traceDual C) (σ i : ℂ),
            map_smul (traceDual ((C.rTensor H₂).completion)) (σ i : ℂ),
            traceDual_traceClassPartialSnd]
    have hL : Tendsto (fun n ↦ traceDual C (partialS n)) atTop (𝓝 (traceDual C S)) :=
      ((traceDual C).continuous.tendsto S).comp hS_tendsto
    have hR : Tendsto (fun n ↦ traceDual ((C.rTensor H₂).completion) (partialR n)) atTop
        (𝓝 (traceDual ((C.rTensor H₂).completion) R)) :=
      ((traceDual ((C.rTensor H₂).completion)).continuous.tendsto R).comp hR_tendsto
    simp_rw [hpair] at hL
    exact tendsto_nhds_unique hL hR

private theorem traceDual_rankOne_left (x y : H₁) (T : TraceClassEnd H₁) :
    traceDual (rankOne ℂ x y) T = ⟪y, T.toContinuousLinearMap x⟫_ℂ := by
  rw [traceDual_apply, TauCeti.traceClassTraceCLM_apply]
  have hcomp : (mulLeftCLM (rankOne ℂ x y) T).toContinuousLinearMap =
      rankOne ℂ x (adjoint T.toContinuousLinearMap y) := by
    ext z
    simp [mulLeftCLM_def, rankOne_apply, adjoint_inner_left]
  rw [hcomp, operatorTrace_rankOne, adjoint_inner_left]

private theorem ext_of_traceDual {T₁ T₂ : TraceClassEnd H₁}
    (h : ∀ C : H₁ →L[ℂ] H₁, traceDual C T₁ = traceDual C T₂) : T₁ = T₂ := by
  apply TauCeti.OperatorGauge.Carrier.ext
  ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  have h1 := h (rankOne ℂ x y)
  rwa [traceDual_rankOne_left, traceDual_rankOne_left] at h1

private noncomputable def partialTraceSndFun
    (R : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    TraceClassEnd H₁ :=
  (exists_partialTraceSnd_of_traceClass (H₁ := H₁) (H₂ := H₂) R).choose

private theorem partialTraceSndFun_norm_le
    (R : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    ‖partialTraceSndFun (H₁ := H₁) (H₂ := H₂) R‖ ≤ ‖R‖ :=
  (exists_partialTraceSnd_of_traceClass (H₁ := H₁) (H₂ := H₂) R).choose_spec.1

private theorem partialTraceSndFun_traceDual (C : H₁ →L[ℂ] H₁)
    (R : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    traceDual C (partialTraceSndFun (H₁ := H₁) (H₂ := H₂) R) =
      traceDual ((C.rTensor H₂).completion) R :=
  (exists_partialTraceSnd_of_traceClass (H₁ := H₁) (H₂ := H₂) R).choose_spec.2 C

private theorem partialTraceSndFun_add
    (R₁ R₂ : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    partialTraceSndFun (H₁ := H₁) (H₂ := H₂) (R₁ + R₂) =
      partialTraceSndFun (H₁ := H₁) (H₂ := H₂) R₁ +
        partialTraceSndFun (H₁ := H₁) (H₂ := H₂) R₂ := by
  refine ext_of_traceDual fun C ↦ ?_
  rw [partialTraceSndFun_traceDual (H₁ := H₁) (H₂ := H₂) C (R₁ + R₂),
    map_add,
    map_add (traceDual C),
    partialTraceSndFun_traceDual (H₁ := H₁) (H₂ := H₂) C R₁,
    partialTraceSndFun_traceDual (H₁ := H₁) (H₂ := H₂) C R₂]

private theorem partialTraceSndFun_smul (c : ℂ)
    (R : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    partialTraceSndFun (H₁ := H₁) (H₂ := H₂) (c • R) =
      c • partialTraceSndFun (H₁ := H₁) (H₂ := H₂) R := by
  refine ext_of_traceDual fun C ↦ ?_
  rw [partialTraceSndFun_traceDual (H₁ := H₁) (H₂ := H₂) C (c • R),
    map_smul,
    map_smul (traceDual C),
    partialTraceSndFun_traceDual (H₁ := H₁) (H₂ := H₂) C R]

/-- **Operator-level partial trace over the second factor (`I ⊗ Tr`)**:
contractive `ℂ`-linear map
`TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) →L[ℂ] TraceClassEnd H₁`. -/
noncomputable def partialTraceSndOp :
    TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) →L[ℂ] TraceClassEnd H₁ :=
  LinearMap.mkContinuous
    { toFun := partialTraceSndFun (H₁ := H₁) (H₂ := H₂)
      map_add' := partialTraceSndFun_add (H₁ := H₁) (H₂ := H₂)
      map_smul' := partialTraceSndFun_smul (H₁ := H₁) (H₂ := H₂) }
    1 fun R ↦ by
      rw [one_mul]
      exact partialTraceSndFun_norm_le (H₁ := H₁) (H₂ := H₂) R

/-- **Trace slicing duality (`Tr(C (I ⊗ Tr)(R)) = Tr((C ⊗ I) R)`)**: for every bounded operator
`C : H₁ →L[ℂ] H₁` and trace-class bipartite operator `R`, slicing in the second variable commutes
with left multiplication by `C`. -/
theorem traceClassTraceCLM_mulLeft_partialTraceSndOp (C : H₁ →L[ℂ] H₁)
    (R : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    TauCeti.traceClassTraceCLM ℂ H₁ (mulLeftCLM C (partialTraceSndOp R)) =
      TauCeti.traceClassTraceCLM ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
        (mulLeftCLM ((C.rTensor H₂).completion) R) := by
  rw [← traceDual_apply, ← traceDual_apply]
  exact partialTraceSndFun_traceDual (H₁ := H₁) (H₂ := H₂) C R

/-- Contractivity `‖partialTraceSndOp R‖ ≤ ‖R‖`. -/
theorem norm_partialTraceSndOp_le
    (R : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    ‖partialTraceSndOp R‖ ≤ ‖R‖ :=
  partialTraceSndFun_norm_le (H₁ := H₁) (H₂ := H₂) R

/-- Operator norm bound `‖partialTraceSndOp‖ ≤ 1`. -/
theorem opNorm_partialTraceSndOp_le :
    ‖(partialTraceSndOp : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) →L[ℂ]
        TraceClassEnd H₁)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- On rank-one operators `|Ψ⟩⟨Φ|`, `partialTraceSndOp (|Ψ⟩⟨Φ|) = traceClassPartialSnd Ψ Φ`. -/
@[simp, grind =]
theorem partialTraceSndOp_traceClassRankOne
    (Ψ Φ : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) :
    partialTraceSndOp (traceClassRankOne Ψ Φ) = traceClassPartialSnd Ψ Φ := by
  refine ext_of_traceDual fun C ↦ ?_
  rw [traceDual_apply, traceClassTraceCLM_mulLeft_partialTraceSndOp,
    ← traceDual_apply, traceDual_traceClassPartialSnd]

/-- On pure-tensor states `|u₁ ⊗ v₁⟩⟨u₂ ⊗ v₂|`,
`traceClassPartialSnd ↑(u₁ ⊗ v₁) ↑(u₂ ⊗ v₂) = ⟪v₂, v₁⟫_ℂ • |u₁⟩⟨u₂|`. -/
@[simp, grind =]
theorem traceClassPartialSnd_coe_tmul (u₁ u₂ : H₁) (v₁ v₂ : H₂) :
    traceClassPartialSnd
        ((u₁ ⊗ₜ[ℂ] v₁ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
        ((u₂ ⊗ₜ[ℂ] v₂ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) =
      ⟪v₂, v₁⟫_ℂ • traceClassRankOne u₁ u₂ := by
  apply TauCeti.OperatorGauge.Carrier.ext
  ext x
  simp [toContinuousLinearMap_traceClassPartialSnd, partialTraceSnd_coe_tmul, rankOne_apply]

/-- On pure-tensor rank-one operators `|u₁ ⊗ v₁⟩⟨u₂ ⊗ v₂|`,
`partialTraceSndOp (|u₁ ⊗ v₁⟩⟨u₂ ⊗ v₂|) = ⟪v₂, v₁⟫_ℂ • |u₁⟩⟨u₂|`. -/
@[grind =]
theorem partialTraceSndOp_traceClassRankOne_tmul (u₁ u₂ : H₁) (v₁ v₂ : H₂) :
    partialTraceSndOp
        (traceClassRankOne
          ((u₁ ⊗ₜ[ℂ] v₁ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))
          ((u₂ ⊗ₜ[ℂ] v₂ : H₁ ⊗[ℂ] H₂) : UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) =
      ⟪v₂, v₁⟫_ℂ • traceClassRankOne u₁ u₂ := by
  rw [partialTraceSndOp_traceClassRankOne, traceClassPartialSnd_coe_tmul]

/-- Total trace preservation `Tr((I ⊗ Tr)(R)) = Tr(R)`. -/
theorem traceClassTraceCLM_partialTraceSndOp
    (R : TraceClassEnd (UniformSpace.Completion (H₁ ⊗[ℂ] H₂))) :
    TauCeti.traceClassTraceCLM ℂ H₁ (partialTraceSndOp R) =
      TauCeti.traceClassTraceCLM ℂ (UniformSpace.Completion (H₁ ⊗[ℂ] H₂)) R := by
  have h1 : mulLeftCLM (_root_.ContinuousLinearMap.id ℂ H₁) (partialTraceSndOp R) =
      partialTraceSndOp R := by
    apply TauCeti.OperatorGauge.Carrier.ext
    ext x
    rw [mulLeftCLM_def, comp_apply, id_apply]
  have h2 : mulLeftCLM
      (((_root_.ContinuousLinearMap.id ℂ H₁).rTensor H₂).completion) R = R := by
    apply TauCeti.OperatorGauge.Carrier.ext
    ext Ψ
    rw [mulLeftCLM_def, comp_apply]
    induction (R.toContinuousLinearMap Ψ) using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq ((_root_.ContinuousLinearMap.id ℂ H₁).rTensor H₂).completion.continuous
        continuous_id
    | ih x => rw [completion_apply_coe, rTensor_id, id_apply]
  have h := traceClassTraceCLM_mulLeft_partialTraceSndOp (_root_.ContinuousLinearMap.id ℂ H₁) R
  rwa [h1, h2] at h

end PartialTraceSlicing

end PaperLib.ContinuousLinearMap
