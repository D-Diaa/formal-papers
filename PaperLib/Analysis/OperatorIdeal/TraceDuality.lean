module

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.Bimodule
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.RieszLemma
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Trace-Class Duality `ℬ(H) ≃ₗᵢ 𝒮₁(H)*` and Weak-Star Operator Measurability

This module establishes the isometric trace duality
`(H →L[ℂ] H) ≃ₗᵢ[ℂ] StrongDual ℂ (TraceClassEnd H)`
for an arbitrary complete complex Hilbert space `H`, separability of `TraceClassEnd H` for separable
`H`, and Pettis strong measurability of products `ω ↦ mulLeftCLM (V ω) (F ω)` and
`ω ↦ mulRightCLM (V ω) (F ω)` when `F : Ω → TraceClassEnd H` is almost-everywhere strongly
measurable and `V : Ω → H →L[ℂ] H` is weak-operator measurable.

## Main declarations

- `PaperLib.ContinuousLinearMap.traceDual`, `PaperLib.ContinuousLinearMap.traceDualEquiv`:
  canonical `ℂ`-linear isometric isomorphism
  `(H →L[ℂ] H) ≃ₗᵢ[ℂ] StrongDual ℂ (PaperLib.OperatorIdeal.TraceClassEnd H)` defined by
  `B ↦ (T ↦ Tr(B T))`.
- `PaperLib.ContinuousLinearMap.separableSpace_traceClassEnd`: separability of
  `PaperLib.OperatorIdeal.TraceClassEnd H` when `H` is separable.
- `PaperLib.ContinuousLinearMap.aestronglyMeasurable_of_forall_strongDual`: Pettis strong
  measurability criterion for functions into a separable complex Banach space.
- `PaperLib.ContinuousLinearMap.aestronglyMeasurable_mulLeftCLM`,
  `PaperLib.ContinuousLinearMap.aestronglyMeasurable_mulRightCLM`: almost-everywhere strong
  measurability of `ω ↦ PaperLib.OperatorIdeal.mulLeftCLM (V ω) (F ω)` and
  `ω ↦ PaperLib.OperatorIdeal.mulRightCLM (V ω) (F ω)` for separable `H`.

## References

- B. Simon, *Trace Ideals and Their Applications*, 2nd ed., Mathematical Surveys and Monographs
  **120**, American Mathematical Society (2010), doi:10.1090/surv/120.
- A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Mem. Amer. Math. Soc.
  **16** (1955), doi:10.1090/memo/0016.
-/

public section

open Filter InnerProductSpace MeasureTheory PaperLib.OperatorIdeal Set Submodule
  TopologicalSpace Topology
open _root_.ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.ContinuousLinearMap

/-! ### Isometric duality `(H →L[ℂ] H) ≃ₗᵢ[ℂ] StrongDual ℂ (TraceClassEnd H)` -/

section TraceDual

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem norm_le_tsum_of_hasSum_rankOne (S : TraceClassEnd H)
    {α : Type*} {e u : α → H} {σ : α → ℝ} (he : ∀ i, ‖e i‖ = 1) (hu : ∀ i, ‖u i‖ = 1)
    (hσ₀ : ∀ i, 0 ≤ σ i) (hσ_sum : Summable σ)
    (hsum : HasSum (fun i : α ↦ (σ i : ℂ) • rankOne ℂ (u i) (e i)) S.toContinuousLinearMap) :
    ‖S‖ ≤ ∑' i : α, σ i := by
  let f : α → StrongDual ℂ H := fun i ↦ (σ i : ℂ) • innerSL ℂ (e i)
  have hpoint (x : H) : HasSum (fun i : α ↦ f i x • u i) (S.toContinuousLinearMap x) :=
    (hsum.mapL (apply ℂ H x)).congr_fun fun i ↦ by
      change ((σ i : ℂ) * ⟪e i, x⟫_ℂ) • u i = (σ i : ℂ) • (⟪e i, x⟫_ℂ • u i)
      exact (smul_smul (σ i : ℂ) ⟪e i, x⟫_ℂ (u i)).symm
  have hcost (i : α) : ‖f i‖ₑ * ‖u i‖ₑ = ENNReal.ofReal (σ i) := by
    rw [← ofReal_norm, ← ofReal_norm, hu i, ENNReal.ofReal_one, mul_one]
    simp [f, norm_smul, abs_of_nonneg (hσ₀ i), innerSL_apply_norm, he i]
  have hgauge : TauCeti.nuclearGauge ℂ H H S.toContinuousLinearMap ≤
      ENNReal.ofReal (∑' i : α, σ i) := by
    calc
      TauCeti.nuclearGauge ℂ H H S.toContinuousLinearMap
          ≤ ∑' i : α, ‖f i‖ₑ * ‖u i‖ₑ := TauCeti.nuclearGauge_le_tsum_of_hasSum hpoint
      _ = ∑' i : α, ENNReal.ofReal (σ i) := by simp_rw [hcost]
      _ = ENNReal.ofReal (∑' i : α, σ i) := (ENNReal.ofReal_tsum_of_nonneg hσ₀ hσ_sum).symm
  rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  have hgauge' : S.toContinuousLinearMap.nuclearENorm ≤ ENNReal.ofReal (∑' i : α, σ i) := by
    simpa only [TauCeti.nuclearGauge_eq_nuclearENorm] using hgauge
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgauge').trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg hσ₀))

private noncomputable def rankOneListSum {ι : Type*} (u e : ι → H) (σ : ι → ℝ) :
    List ι → TraceClassEnd H
  | [] => 0
  | i :: l => (σ i : ℂ) • traceClassRankOne (u i) (e i) + rankOneListSum u e σ l

private theorem rankOneListSum_mem_span {ι : Type*} (u e : ι → H) (σ : ι → ℝ) (l : List ι) :
    rankOneListSum u e σ l ∈
      span ℂ {T : TraceClassEnd H | ∃ v u : H, T = traceClassRankOne v u} := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons i l ih =>
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u i, e i, rfl⟩)) ih

private theorem toContinuousLinearMap_rankOneListSum {ι : Type*} (u e : ι → H) (σ : ι → ℝ)
    (l : List ι) :
    (rankOneListSum u e σ l).toContinuousLinearMap =
      (l.map fun i ↦ (σ i : ℂ) • rankOne ℂ (u i) (e i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [rankOneListSum, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      toContinuousLinearMap_traceClassRankOne, List.map_cons, List.sum_cons, ih]

private theorem exists_finset_rankOne_norm_sub_lt (T : TraceClassEnd H)
    {ι : Type*} {e u : ι → H} {σ : ι → ℝ} (he : ∀ i, ‖e i‖ = 1) (hu : ∀ i, ‖u i‖ = 1)
    (hσ₀ : ∀ i, 0 ≤ σ i) (hσ_sum : Summable σ)
    (hsum : HasSum (fun i : ι ↦ (σ i : ℂ) • rankOne ℂ (u i) (e i)) T.toContinuousLinearMap)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : Finset ι, ∀ s ⊇ s₀,
      ‖T - rankOneListSum u e σ s.toList‖ < ε := by
  classical
  have hσ_tendsto : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, σ i) atTop (𝓝 (∑' i : ι, σ i)) := by
    simpa [HasSum, SummationFilter.unconditional_filter] using hσ_sum.hasSum
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hσ_tendsto ε hε
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hrem_sum :
      HasSum (fun j : (((s : Set ι)ᶜ : Set ι)) ↦ (σ j.1 : ℂ) • rankOne ℂ (u j.1) (e j.1))
        (T - rankOneListSum u e σ s.toList).toContinuousLinearMap := by
    have hsplit := hsum.summable.sum_add_tsum_compl (s := s)
    rw [hsum.tsum_eq] at hsplit
    have hsum_coe : (rankOneListSum u e σ s.toList).toContinuousLinearMap =
        ∑ i ∈ s, (σ i : ℂ) • rankOne ℂ (u i) (e i) := by
      simp [toContinuousLinearMap_rankOneListSum]
    have heq : (T - rankOneListSum u e σ s.toList).toContinuousLinearMap =
        ∑' j : (((s : Set ι)ᶜ : Set ι)), (σ j.1 : ℂ) • rankOne ℂ (u j.1) (e j.1) := by
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub, hsum_coe]
      refine sub_eq_of_eq_add ?_
      rw [add_comm]
      exact hsplit.symm
    rw [heq]
    exact (hsum.summable.subtype _).hasSum
  have hrem_le : ‖T - rankOneListSum u e σ s.toList‖ ≤ ∑' j : (((s : Set ι)ᶜ : Set ι)), σ j.1 :=
    norm_le_tsum_of_hasSum_rankOne (T - rankOneListSum u e σ s.toList)
      (fun j ↦ he j.1) (fun j ↦ hu j.1) (fun j ↦ hσ₀ j.1)
      (hσ_sum.subtype _) hrem_sum
  have hs_lt : ∑' j : (((s : Set ι)ᶜ : Set ι)), σ j.1 < ε := by
    have hsplit := hσ_sum.sum_add_tsum_compl (s := s)
    have hdist := hs₀ s hs
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hσ_sum.sum_le_tsum s fun i _ ↦ hσ₀ i))] at hdist
    linarith only [hsplit, hdist]
  exact hrem_le.trans_lt hs_lt

/-- Every trace-class endomorphism `T : PaperLib.OperatorIdeal.TraceClassEnd H` is the norm limit in
`TraceClassEnd H` of finite linear combinations of rank-one operators. -/
theorem denseRange_span_traceClassRankOne :
    Dense (span ℂ {T : TraceClassEnd H | ∃ v u : H, T = traceClassRankOne v u} :
      Set (TraceClassEnd H)) := by
  rw [Metric.dense_iff]
  intro T ε hε
  have hfin : T.toContinuousLinearMap.nuclearENorm ≠ ∞ := by
    have h1 := T.gauge_lt_top.ne
    rwa [TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at h1
  obtain ⟨ι, e, u, σ, _, he, hu, hσ_pos, hσ_null, hsum, hsing⟩ :=
    (T.toContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top
      hfin).exists_orthonormal_hasSum_rankOne
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hσ_sum : Summable σ :=
    (TauCeti.summable_decreasingRearrangement_iff hσ₀ hσ_null).1 <| by
      simpa only [hsing] using
        NNReal.summable_coe.2
          ((T.toContinuousLinearMap.nuclearENorm_ne_top_iff_summable).1 hfin)
  obtain ⟨s, hs⟩ := exists_finset_rankOne_norm_sub_lt T he.1 hu.1 hσ₀ hσ_sum hsum hε
  refine ⟨rankOneListSum u e σ s.toList, ?_, rankOneListSum_mem_span u e σ s.toList⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  exact hs s le_rfl

/-- Continuous `ℂ`-linear trace pairing `B ↦ (T ↦ Tr(B T))` from `H →L[ℂ] H` into
`StrongDual ℂ (PaperLib.OperatorIdeal.TraceClassEnd H)`. -/
noncomputable def traceDual : (H →L[ℂ] H) →L[ℂ] StrongDual ℂ (TraceClassEnd H) :=
  LinearMap.mkContinuous
    { toFun B := (TauCeti.traceClassTraceCLM ℂ H).comp (mulLeftCLM B)
      map_add' B₁ B₂ := by
        ext T
        have hadd : mulLeftCLM (B₁ + B₂) T = mulLeftCLM B₁ T + mulLeftCLM B₂ T := by
          apply TauCeti.OperatorGauge.Carrier.ext
          ext x
          simp [mulLeftCLM_def]
        simp only [add_apply, comp_apply, hadd, map_add]
      map_smul' c B := by
        ext T
        have hsmul : mulLeftCLM (c • B) T = c • mulLeftCLM B T := by
          apply TauCeti.OperatorGauge.Carrier.ext
          ext x
          simp [mulLeftCLM_def]
        simp only [smul_apply, RingHom.id_apply, comp_apply, hsmul, map_smul] }
    1 fun B ↦ by
      rw [one_mul, opNorm_le_iff (norm_nonneg B)]
      intro T
      calc
        ‖(TauCeti.traceClassTraceCLM ℂ H) ((mulLeftCLM B) T)‖
            ≤ ‖TauCeti.traceClassTraceCLM ℂ H‖ * ‖(mulLeftCLM B) T‖ :=
              le_opNorm (TauCeti.traceClassTraceCLM ℂ H) _
        _ ≤ 1 * (‖B‖ * ‖T‖) := by
            refine mul_le_mul TauCeti.norm_traceClassTraceCLM_le ?_ (norm_nonneg _) zero_le_one
            exact (le_opNorm (mulLeftCLM B) T).trans
              (mul_le_mul_of_nonneg_right (norm_mulLeftCLM_le B) (norm_nonneg T))
        _ = ‖B‖ * ‖T‖ := one_mul _

/-- Evaluation of `PaperLib.ContinuousLinearMap.traceDual B` on
`T : PaperLib.OperatorIdeal.TraceClassEnd H`. -/
@[grind =]
theorem traceDual_apply (B : H →L[ℂ] H) (T : TraceClassEnd H) :
    traceDual B T = TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM B T) := (rfl)

/-- On rank-one operators `|v⟩⟨u|`, `traceDual B (|v⟩⟨u|) = ⟪u, B v⟫_ℂ`. -/
@[simp, grind =]
theorem traceDual_traceClassRankOne (B : H →L[ℂ] H) (v u : H) :
    traceDual B (traceClassRankOne v u) = ⟪u, B v⟫_ℂ := by
  rw [traceDual_apply, TauCeti.traceClassTraceCLM_apply]
  have hcomp : (mulLeftCLM B (traceClassRankOne v u)).toContinuousLinearMap =
      rankOne ℂ (B v) u := by
    ext x
    simp [mulLeftCLM_def, rankOne_apply]
  rw [hcomp, operatorTrace_rankOne]

/-- `traceDual` is norm-preserving: `‖traceDual B‖ = ‖B‖`. -/
theorem norm_traceDual (B : H →L[ℂ] H) : ‖traceDual B‖ = ‖B‖ := by
  refine le_antisymm ?_ ?_
  · have hnorm : ‖(traceDual : (H →L[ℂ] H) →L[ℂ] StrongDual ℂ (TraceClassEnd H))‖ ≤ 1 :=
      LinearMap.mkContinuous_norm_le _ zero_le_one _
    calc
      ‖traceDual B‖
          ≤ ‖(traceDual : (H →L[ℂ] H) →L[ℂ] StrongDual ℂ (TraceClassEnd H))‖ * ‖B‖ :=
            le_opNorm traceDual B
      _ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg B)
      _ = ‖B‖ := one_mul ‖B‖
  · rw [opNorm_le_iff (norm_nonneg _)]
    intro v
    by_cases hv : B v = 0
    · simp [hv, mul_nonneg (norm_nonneg _) (norm_nonneg _)]
    · have hBv_pos : 0 < ‖B v‖ := norm_pos_iff.mpr hv
      let u : H := ((‖B v‖⁻¹ : ℝ) : ℂ) • B v
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hBv_pos.ne']
      have hrk : ‖traceClassRankOne v u‖ = ‖v‖ := by
        rw [norm_traceClassRankOne, hu_norm, mul_one]
      have hinner : ⟪u, B v⟫_ℂ = (‖B v‖ : ℂ) := by
        calc
          ⟪u, B v⟫_ℂ = starRingEnd ℂ ((‖B v‖⁻¹ : ℝ) : ℂ) * ⟪B v, B v⟫_ℂ := inner_smul_left _ _ _
          _ = ((‖B v‖⁻¹ : ℝ) : ℂ) * ((‖B v‖ : ℂ) * (‖B v‖ : ℂ)) := by
                rw [inner_self_eq_norm_sq_to_K, Complex.conj_ofReal, sq]
                rfl
          _ = (‖B v‖ : ℂ) := by
                norm_cast
                rw [← mul_assoc, inv_mul_cancel₀ hBv_pos.ne', one_mul]
      calc
        ‖B v‖ = ‖(‖B v‖ : ℂ)‖ := by simp
        _ = ‖⟪u, B v⟫_ℂ‖ := by rw [hinner]
        _ = ‖traceDual B (traceClassRankOne v u)‖ := by rw [traceDual_traceClassRankOne]
        _ ≤ ‖traceDual B‖ * ‖traceClassRankOne v u‖ := le_opNorm _ _
        _ = ‖traceDual B‖ * ‖v‖ := by rw [hrk]

/-- **Trace duality isometric isomorphism** `(H →L[ℂ] H) ≃ₗᵢ[ℂ] StrongDual ℂ (TraceClassEnd H)`. -/
noncomputable def traceDualEquiv :
    (H →L[ℂ] H) ≃ₗᵢ[ℂ] StrongDual ℂ (TraceClassEnd H) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := traceDual.toLinearMap
      norm_map' := norm_traceDual }
    fun φ ↦ by
      let sesqFn (v : H) : StrongDual ℂ H :=
        LinearMap.mkContinuous
          { toFun u := starRingEnd ℂ (φ (traceClassRankOne v u))
            map_add' u₁ u₂ := by
              have hadd : traceClassRankOne v (u₁ + u₂) =
                  traceClassRankOne v u₁ + traceClassRankOne v u₂ := by
                apply TauCeti.OperatorGauge.Carrier.ext
                ext x
                simp [rankOne_apply]
              rw [hadd, map_add, map_add]
            map_smul' c u := by
              have hsmul : traceClassRankOne v (c • u) =
                  starRingEnd ℂ c • traceClassRankOne v u := by
                apply TauCeti.OperatorGauge.Carrier.ext
                ext x
                simp [rankOne_apply]
              rw [hsmul, map_smul, smul_eq_mul, map_mul, RingHomCompTriple.comp_apply,
                RingHom.id_apply]
              simp [smul_eq_mul] }
          (‖φ‖ * ‖v‖) fun u ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, RCLike.norm_conj]
            calc
              ‖φ (traceClassRankOne v u)‖
                  ≤ ‖φ‖ * ‖traceClassRankOne v u‖ := le_opNorm _ _
              _ = ‖φ‖ * ‖v‖ * ‖u‖ := by
                  rw [norm_traceClassRankOne, mul_assoc]
      have hsesqFn_norm (v : H) : ‖sesqFn v‖ ≤ ‖φ‖ * ‖v‖ :=
        LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg φ) (norm_nonneg v)) _
      let sesq : H →ₗ⋆[ℂ] StrongDual ℂ H :=
        { toFun := sesqFn
          map_add' v₁ v₂ := by
            ext u
            have hadd : traceClassRankOne (v₁ + v₂) u =
                traceClassRankOne v₁ u + traceClassRankOne v₂ u := by
              apply TauCeti.OperatorGauge.Carrier.ext
              ext x
              simp [rankOne_apply]
            simp [sesqFn, hadd]
          map_smul' c v := by
            ext u
            have hsmul : traceClassRankOne (c • v) u =
                c • traceClassRankOne v u := by
              apply TauCeti.OperatorGauge.Carrier.ext
              ext x
              simp only [toContinuousLinearMap_traceClassRankOne,
                TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
                smul_apply, rankOne_apply]
              exact smul_comm _ _ _
            simp [sesqFn, hsmul] }
      let B0 : H →ₗ[ℂ] H :=
        { toFun v := (InnerProductSpace.toDual ℂ H).symm (sesq v)
          map_add' v₁ v₂ := by simp
          map_smul' c v := by
            simp only [map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply] }
      let B : H →L[ℂ] H :=
        LinearMap.mkContinuous B0 ‖φ‖ fun v ↦ by
          change ‖(InnerProductSpace.toDual ℂ H).symm (sesq v)‖ ≤ ‖φ‖ * ‖v‖
          rw [LinearIsometryEquiv.norm_map]
          exact hsesqFn_norm v
      refine ⟨B, ?_⟩
      have heq_rankOne : ∀ v u : H,
          traceDual B (traceClassRankOne v u) = φ (traceClassRankOne v u) := by
        intro v u
        rw [traceDual_traceClassRankOne]
        have h1 : (InnerProductSpace.toDual ℂ H (B v)) u = sesq v u := by
          change (InnerProductSpace.toDual ℂ H ((InnerProductSpace.toDual ℂ H).symm (sesq v))) u = _
          rw [LinearIsometryEquiv.apply_symm_apply]
        rw [InnerProductSpace.toDual_apply_apply] at h1
        have h2 := congrArg (starRingEnd ℂ) h1
        simpa [sesq, sesqFn] using h2
      ext T
      have hker : ∀ S ∈ span ℂ
          {T : TraceClassEnd H | ∃ v u : H, T = traceClassRankOne v u},
          traceDual B S = φ S := by
        intro S hS
        induction hS using Submodule.span_induction with
        | mem _ h => obtain ⟨v, u, rfl⟩ := h; exact heq_rankOne v u
        | zero => simp
        | add _ _ _ _ h1 h2 => simp [map_add, h1, h2]
        | smul c _ _ h1 => simp [map_smul, h1]
      exact (isClosed_eq (traceDual B).continuous φ.continuous).closure_subset_iff.mpr
        hker (denseRange_span_traceClassRankOne (H := H) T)

@[simp, grind =]
theorem traceDualEquiv_apply (B : H →L[ℂ] H) :
    traceDualEquiv B = traceDual B := (rfl)

end TraceDual

/-! ### Separability and Pettis strong measurability on `TraceClassEnd H` -/

section SeparabilityAndPettis

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `H` is a separable complex Hilbert space, then `PaperLib.OperatorIdeal.TraceClassEnd H` is
a separable Banach space. -/
theorem separableSpace_traceClassEnd [SeparableSpace H] :
    SeparableSpace (TraceClassEnd H) := by
  obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense H
  let R₀ : Set (TraceClassEnd H) :=
    {T | ∃ v ∈ S, ∃ u ∈ S, T = traceClassRankOne v u}
  have hR₀_count : R₀.Countable := by
    refine ((hS_count.prod hS_count).image fun p : H × H ↦
      traceClassRankOne p.1 p.2).mono ?_
    rintro _ ⟨v, hv, u, hu, rfl⟩
    exact ⟨(v, u), ⟨hv, hu⟩, rfl⟩
  have hR₀_dense : Dense (span ℂ R₀ : Set (TraceClassEnd H)) := by
    rw [Metric.dense_iff]
    intro T ε hε
    obtain ⟨U, hU_ball, hU_mem⟩ := Metric.dense_iff.mp denseRange_span_traceClassRankOne T (ε / 2)
      (half_pos hε)
    have hclose : ∀ W ∈ span ℂ
        {T : TraceClassEnd H | ∃ v u : H, T = traceClassRankOne v u},
        ∀ η > 0, ∃ W' ∈ span ℂ R₀, dist W W' < η := by
      intro W hW
      induction hW using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨v, u, rfl⟩ := h
        intro η hη
        let δ : ℝ := min 1 (η / (‖v‖ + ‖u‖ + 2))
        have hδ : 0 < δ := lt_min zero_lt_one (div_pos hη (by positivity))
        obtain ⟨v', hv'S, hvv'⟩ := Metric.mem_closure_iff.mp (hS_dense v) δ hδ
        obtain ⟨u', hu'S, huu'⟩ := Metric.mem_closure_iff.mp (hS_dense u) δ hδ
        refine ⟨traceClassRankOne v' u',
          Submodule.subset_span ⟨v', hv'S, u', hu'S, rfl⟩, ?_⟩
        have hsplit : traceClassRankOne v u - traceClassRankOne v' u' =
            traceClassRankOne (v - v') u + traceClassRankOne v' (u - u') := by
          apply TauCeti.OperatorGauge.Carrier.ext
          ext x
          simp [rankOne_apply]
        have hv'_norm : ‖v'‖ ≤ ‖v‖ + 1 := by
          have h1 : dist v' v < 1 := (dist_comm v' v ▸ hvv').trans_le (min_le_left _ _)
          rw [dist_eq_norm] at h1
          linarith [norm_sub_norm_le v' v]
        rw [dist_eq_norm, hsplit]
        calc
          ‖traceClassRankOne (v - v') u + traceClassRankOne v' (u - u')‖
              ≤ ‖traceClassRankOne (v - v') u‖ + ‖traceClassRankOne v' (u - u')‖ :=
                norm_add_le _ _
          _ = ‖v - v'‖ * ‖u‖ + ‖v'‖ * ‖u - u'‖ := by
                rw [norm_traceClassRankOne, norm_traceClassRankOne]
          _ ≤ δ * ‖u‖ + (‖v‖ + 1) * δ := by
                refine add_le_add
                  (mul_le_mul_of_nonneg_right (dist_eq_norm v v' ▸ hvv'.le) (norm_nonneg _))
                  (mul_le_mul hv'_norm (dist_eq_norm u u' ▸ huu'.le)
                    (norm_nonneg _) (by positivity))
          _ = δ * (‖v‖ + ‖u‖ + 1) := by ring
          _ ≤ (η / (‖v‖ + ‖u‖ + 2)) * (‖v‖ + ‖u‖ + 1) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ < η := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                nlinarith
      | zero =>
        intro η hη
        exact ⟨0, Submodule.zero_mem _, by simp [hη]⟩
      | add x y _ _ ihx ihy =>
        intro η hη
        obtain ⟨x', hx', hxx'⟩ := ihx (η / 2) (half_pos hη)
        obtain ⟨y', hy', hyy'⟩ := ihy (η / 2) (half_pos hη)
        refine ⟨x' + y', Submodule.add_mem _ hx' hy', ?_⟩
        calc
          dist (x + y) (x' + y') ≤ dist x x' + dist y y' := dist_add_add_le x y x' y'
          _ < η / 2 + η / 2 := add_lt_add hxx' hyy'
          _ = η := add_halves η
      | smul c x _ ihx =>
        intro η hη
        by_cases hc : c = 0
        · subst hc
          exact ⟨0, Submodule.zero_mem _, by simp [hη]⟩
        · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
          obtain ⟨x', hx', hxx'⟩ := ihx (η / ‖c‖) (div_pos hη hc_pos)
          refine ⟨c • x', Submodule.smul_mem _ c hx', ?_⟩
          rw [dist_eq_norm, ← smul_sub, norm_smul]
          calc
            ‖c‖ * ‖x - x'‖ < ‖c‖ * (η / ‖c‖) :=
              mul_lt_mul_of_pos_left (dist_eq_norm x x' ▸ hxx') hc_pos
            _ = η := mul_div_cancel₀ η hc_pos.ne'
    obtain ⟨W', hW'_mem, hUW'⟩ := hclose U hU_mem (ε / 2) (half_pos hε)
    refine ⟨W', Metric.mem_ball.mpr ?_, hW'_mem⟩
    calc
      dist W' T = dist T W' := dist_comm _ _
      _ ≤ dist T U + dist U W' := dist_triangle T U W'
      _ < ε / 2 + ε / 2 := add_lt_add (dist_comm T U ▸ Metric.mem_ball.mp hU_ball) hUW'
      _ = ε := add_halves ε
  obtain ⟨Q, hQ_count, hQ_dense⟩ := TopologicalSpace.exists_countable_dense ℂ
  let D : Set (TraceClassEnd H) :=
    ⋃ (k : ℕ), (fun p : (Fin k → ℂ) × (Fin k → TraceClassEnd H) ↦
      ∑ i : Fin k, p.1 i • p.2 i) ''
      ({f : Fin k → ℂ | ∀ i, f i ∈ Q} ×ˢ {g : Fin k → TraceClassEnd H | ∀ i, g i ∈ R₀})
  have hD_count : D.Countable := by
    refine Set.countable_iUnion fun k ↦ Set.Countable.image ?_ _
    exact (Set.countable_pi fun _ ↦ hQ_count).prod (Set.countable_pi fun _ ↦ hR₀_count)
  have hspan_sub : (span ℂ R₀ : Set (TraceClassEnd H)) ⊆ closure D := by
    intro W hW
    change W ∈ span ℂ R₀ at hW
    rw [Submodule.mem_span_set'] at hW
    obtain ⟨k, c, v, rfl⟩ := hW
    rw [Metric.mem_closure_iff]
    intro ε hε
    let M : ℝ := 1 + ∑ i : Fin k, ‖(v i : TraceClassEnd H)‖
    have hM_pos : 0 < M := by
      have hsum_nn : 0 ≤ ∑ i : Fin k, ‖(v i : TraceClassEnd H)‖ :=
        Finset.sum_nonneg fun i _ ↦ norm_nonneg _
      linarith
    let δ : ℝ := ε / ((k + 2 : ℝ) * M)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hex_c : ∀ i : Fin k, ∃ q ∈ Q, dist (c i) q < δ := fun i ↦
      Metric.mem_closure_iff.mp (hQ_dense (c i)) δ hδ
    choose q hq_mem hcq using hex_c
    refine ⟨∑ i : Fin k, q i • (v i : TraceClassEnd H),
      Set.mem_iUnion.mpr ⟨k, ⟨(q, fun i ↦ (v i : TraceClassEnd H)),
        ⟨fun i ↦ hq_mem i, fun i ↦ (v i).2⟩, rfl⟩⟩, ?_⟩
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc
      ‖∑ i : Fin k, (c i • (v i : TraceClassEnd H) -
          q i • (v i : TraceClassEnd H))‖
          ≤ ∑ i : Fin k, ‖c i • (v i : TraceClassEnd H) -
              q i • (v i : TraceClassEnd H)‖ := norm_sum_le _ _
      _ = ∑ i : Fin k, ‖c i - q i‖ * ‖(v i : TraceClassEnd H)‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← sub_smul, norm_smul]
      _ ≤ ∑ i : Fin k, δ * ‖(v i : TraceClassEnd H)‖ :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (dist_eq_norm (c i) (q i) ▸ (hcq i).le) (norm_nonneg _)
      _ = δ * ∑ i : Fin k, ‖(v i : TraceClassEnd H)‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ δ * M := mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hδ.le
      _ = ε / (k + 2 : ℝ) := by
            dsimp [δ]
            field_simp [hM_pos.ne']
      _ < ε := div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine ⟨D, hD_count, ?_⟩
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_univ_subset
  rw [← hR₀_dense.closure_eq]
  exact closure_minimal hspan_sub isClosed_closure

/-- **Pettis strong measurability in a separable complex Banach space**: a function `X : Ω → E`
into a separable complex Banach space `E` is `AEStronglyMeasurable X μ` whenever `ω ↦ φ (X ω)` is
`AEMeasurable _ μ` for every `φ : StrongDual ℂ E`. -/
theorem aestronglyMeasurable_of_forall_strongDual {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SeparableSpace E]
    {X : Ω → E} (hX : ∀ φ : StrongDual ℂ E, AEMeasurable (fun ω ↦ φ (X ω)) μ) :
    AEStronglyMeasurable X μ := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  have hex_dual :
      ∀ n k : ℕ, ∃ φ : StrongDual ℂ E, ‖φ‖ ≤ 1 ∧ φ (d n - d k) = (‖d n - d k‖ : ℂ) := by
    intro n k
    by_cases hnk : d n - d k = 0
    · refine ⟨0, by simp, ?_⟩
      simp [hnk]
    · obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector ℂ (d n - d k) (norm_ne_zero_iff.mpr hnk)
      exact ⟨φ, hφ_norm.le, hφ_eq⟩
  choose φ hφ_norm hφ_eq using hex_dual
  have hball_nullMeas :
      ∀ (n m : ℕ), NullMeasurableSet {ω : Ω | ‖X ω - d n‖ ≤ (1 : ℝ) / (m + 1)} μ := by
    intro n m
    have heq : {ω : Ω | ‖X ω - d n‖ ≤ (1 : ℝ) / (m + 1)} =
        ⋂ k : ℕ, {ω : Ω | ‖φ n k (X ω - d n)‖ ≤ (1 : ℝ) / (m + 1)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
      · calc
          ‖φ n k (X ω - d n)‖ ≤ ‖φ n k‖ * ‖X ω - d n‖ := le_opNorm _ _
          _ ≤ 1 * ((1 : ℝ) / (m + 1)) :=
              mul_le_mul (hφ_norm n k) h (norm_nonneg _) zero_le_one
          _ = (1 : ℝ) / (m + 1) := one_mul _
      · by_contra hgt
        push Not at hgt
        let δ : ℝ := (‖X ω - d n‖ - (1 : ℝ) / (m + 1)) / 3
        have hδ : 0 < δ := by dsimp [δ]; linarith
        obtain ⟨k₀, hk₀⟩ := Metric.denseRange_iff.mp hd (X ω) δ hδ
        rw [dist_eq_norm, norm_sub_rev] at hk₀
        have h1 : ‖X ω - d n‖ - δ ≤ ‖d n - d k₀‖ := by
          have htri : ‖X ω - d n‖ ≤ ‖d k₀ - X ω‖ + ‖d n - d k₀‖ := by
            have : X ω - d n = -(d k₀ - X ω) - (d n - d k₀) := by abel
            rw [this]
            calc
              ‖-(d k₀ - X ω) - (d n - d k₀)‖ ≤ ‖-(d k₀ - X ω)‖ + ‖d n - d k₀‖ := norm_sub_le _ _
              _ = ‖d k₀ - X ω‖ + ‖d n - d k₀‖ := by rw [norm_neg]
          linarith
        have h2 : ‖φ n k₀ (X ω - d n)‖ ≥ ‖d n - d k₀‖ - δ := by
          have hsplit : φ n k₀ (d n - X ω) =
              φ n k₀ (d n - d k₀) - φ n k₀ (X ω - d k₀) := by
            rw [← map_sub]; congr 1; abel
          have hsub : ‖φ n k₀ (d n - d k₀)‖ - ‖φ n k₀ (X ω - d k₀)‖ ≤
              ‖φ n k₀ (d n - X ω)‖ := by
            rw [hsplit]
            simpa using norm_sub_norm_le (φ n k₀ (d n - d k₀)) (φ n k₀ (X ω - d k₀))
          have hneg : ‖φ n k₀ (d n - X ω)‖ = ‖φ n k₀ (X ω - d n)‖ := by
            rw [← neg_sub, map_neg, norm_neg]
          have h3 : ‖φ n k₀ (d n - d k₀)‖ = ‖d n - d k₀‖ := by
            rw [hφ_eq n k₀]; simp
          have h4 : ‖φ n k₀ (X ω - d k₀)‖ ≤ δ := by
            calc
              ‖φ n k₀ (X ω - d k₀)‖ ≤ ‖φ n k₀‖ * ‖X ω - d k₀‖ := le_opNorm _ _
              _ ≤ 1 * δ := mul_le_mul (hφ_norm n k₀) (by rw [norm_sub_rev]; exact hk₀.le)
                  (norm_nonneg _) zero_le_one
              _ = δ := one_mul _
          linarith
        have hk₀_le := h k₀
        dsimp [δ] at h1 h2
        linarith
    rw [heq]
    refine NullMeasurableSet.iInter fun k ↦ ?_
    have hm' : AEMeasurable (fun ω ↦ ‖φ n k (X ω) - φ n k (d n)‖) μ :=
      ((hX (φ n k)).sub_const _).norm
    have hm : AEMeasurable (fun ω ↦ ‖φ n k (X ω - d n)‖) μ := by
      simpa only [map_sub] using hm'
    exact hm.nullMeasurable measurableSet_Iic
  have hcover : ∀ (m : ℕ) (ω : Ω), ∃ n : ℕ, ω ∈ {ω | ‖X ω - d n‖ ≤ (1 : ℝ) / (m + 1)} := by
    intro m ω
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hd (X ω) ((1 : ℝ) / (m + 1)) (by positivity)
    exact ⟨n, by rw [dist_eq_norm] at hn; exact hn.le⟩
  classical
  let idx : ℕ → Ω → ℕ := fun m ω ↦ Nat.find (hcover m ω)
  have hidx_meas : ∀ m : ℕ, NullMeasurable (idx m) μ := by
    intro m S _
    have hpre_eq : idx m ⁻¹' S = ⋃ n ∈ S, idx m ⁻¹' {n} := by
      ext ω; simp
    rw [hpre_eq]
    refine NullMeasurableSet.biUnion (S.to_countable) fun n _ ↦ ?_
    have hpre : idx m ⁻¹' {n} =
        {ω | ‖X ω - d n‖ ≤ (1 : ℝ) / (m + 1)} \
          ⋃ k < n, {ω | ‖X ω - d k‖ ≤ (1 : ℝ) / (m + 1)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, idx, Nat.find_eq_iff,
        Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and]
    rw [hpre]
    exact (hball_nullMeas n m).diff
      (NullMeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ hball_nullMeas k m)
  let approx : ℕ → Ω → E := fun m ω ↦ d (idx m ω)
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have happrox_meas : ∀ m : ℕ, AEStronglyMeasurable (approx m) μ := by
    intro m
    change AEStronglyMeasurable (d ∘ idx m) μ
    exact (Measurable.comp_aemeasurable measurable_from_top
      (hidx_meas m).aemeasurable).aestronglyMeasurable
  have happrox_tendsto : ∀ ω : Ω, Tendsto (fun m ↦ approx m ω) atTop (𝓝 (X ω)) := by
    intro ω
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hspec : ‖X ω - d (idx m ω)‖ ≤ (1 : ℝ) / (m + 1) := Nat.find_spec (hcover m ω)
    rwa [norm_sub_rev] at hspec
  exact aestronglyMeasurable_of_tendsto_ae atTop happrox_meas (Eventually.of_forall happrox_tendsto)

/-- **Measurability of weak-operator measurable multiplier on `TraceClassEnd H` (left)**:
if `H` is a separable complete complex Hilbert space,
`F : Ω → PaperLib.OperatorIdeal.TraceClassEnd H` is almost-everywhere strongly measurable,
and `V : Ω → H →L[ℂ] H` has `AEMeasurable` matrix coefficients `ω ↦ ⟪y, V ω x⟫_ℂ` for all
`x, y : H`, then `ω ↦ PaperLib.OperatorIdeal.mulLeftCLM (V ω) (F ω)` is almost-everywhere
strongly measurable. -/
theorem aestronglyMeasurable_mulLeftCLM [SeparableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → TraceClassEnd H} (hF : AEStronglyMeasurable F μ)
    {V : Ω → H →L[ℂ] H} (hV : ∀ x y : H, AEMeasurable (fun ω ↦ ⟪y, V ω x⟫_ℂ) μ) :
    AEStronglyMeasurable (fun ω ↦ mulLeftCLM (V ω) (F ω)) μ := by
  have hconst : ∀ T : TraceClassEnd H,
      AEStronglyMeasurable (fun ω ↦ mulLeftCLM (V ω) T) μ := by
    intro T
    have : SeparableSpace (TraceClassEnd H) := separableSpace_traceClassEnd
    refine aestronglyMeasurable_of_forall_strongDual fun φ ↦ ?_
    obtain ⟨B, rfl⟩ := traceDualEquiv.surjective φ
    have hfin : T.toContinuousLinearMap.nuclearENorm ≠ ∞ := by
      have h1 := T.gauge_lt_top.ne
      rwa [TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass] at h1
    obtain ⟨ι, e, u, σ, _, he, hu, hσ_pos, hσ_null, hsum, hsing⟩ :=
      (T.toContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top
        hfin).exists_orthonormal_hasSum_rankOne
    have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
    have hσ_sum : Summable σ :=
      (TauCeti.summable_decreasingRearrangement_iff hσ₀ hσ_null).1 <| by
        simpa only [hsing] using
          NNReal.summable_coe.2
            ((T.toContinuousLinearMap.nuclearENorm_ne_top_iff_summable).1 hfin)
    have hcount : Countable {i : ι | σ i ≠ 0} := hσ_sum.countable_support
    let term : ι → TraceClassEnd H :=
      fun i ↦ (σ i : ℂ) • traceClassRankOne (u i) (e i)
    have hseries : ∀ ω : Ω,
        traceDualEquiv B (mulLeftCLM (V ω) T) =
          ∑' i : {i : ι | σ i ≠ 0}, (σ i.1 : ℂ) * ⟪adjoint B (e i.1), V ω (u i.1)⟫_ℂ := by
      intro ω
      rw [traceDualEquiv_apply]
      have hterm_val : ∀ i : ι,
          traceDual B (mulLeftCLM (V ω) (term i)) =
            (σ i : ℂ) * ⟪adjoint B (e i), V ω (u i)⟫_ℂ := by
        intro i
        have hcomp : mulLeftCLM (V ω) (term i) =
            (σ i : ℂ) • traceClassRankOne (V ω (u i)) (e i) := by
          apply TauCeti.OperatorGauge.Carrier.ext
          ext x
          simp [term, mulLeftCLM_def, rankOne_apply]
        rw [hcomp, map_smul, traceDual_traceClassRankOne,
          adjoint_inner_left, smul_eq_mul]
      have hhasSum :
          HasSum (fun i : ι ↦ (σ i : ℂ) * ⟪adjoint B (e i), V ω (u i)⟫_ℂ)
            (traceDual B (mulLeftCLM (V ω) T)) := by
        classical
        rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
        intro η hη
        let C : ℝ := ‖B‖ * ‖V ω‖ + 1
        have hC_pos : 0 < C := by positivity
        obtain ⟨s₀, hs₀⟩ :=
          exists_finset_rankOne_norm_sub_lt T he.1 hu.1 hσ₀ hσ_sum hsum (div_pos hη hC_pos)
        refine ⟨s₀, fun s hs ↦ ?_⟩
        have hsum_eq :
            (∑ i ∈ s, (σ i : ℂ) * ⟪adjoint B (e i), V ω (u i)⟫_ℂ) =
              traceDual B (mulLeftCLM (V ω) (rankOneListSum u e σ s.toList)) := by
          simp only [← Finset.sum_map_toList]
          induction s.toList with
          | nil => simp [rankOneListSum]
          | cons a l ih =>
            simp only [List.map_cons, List.sum_cons, rankOneListSum, map_add, hterm_val, term, ih]
        rw [dist_eq_norm, hsum_eq, ← map_sub, ← map_sub]
        calc
          ‖traceDual B (mulLeftCLM (V ω) (rankOneListSum u e σ s.toList - T))‖
              ≤ ‖traceDual B‖ * ‖mulLeftCLM (V ω) (rankOneListSum u e σ s.toList - T)‖ :=
                le_opNorm _ _
          _ ≤ ‖B‖ * (‖V ω‖ * ‖rankOneListSum u e σ s.toList - T‖) := by
                rw [norm_traceDual]
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
                exact (le_opNorm (mulLeftCLM (V ω)) _).trans
                  (mul_le_mul_of_nonneg_right (norm_mulLeftCLM_le (V ω)) (norm_nonneg _))
          _ = (‖B‖ * ‖V ω‖) * ‖T - rankOneListSum u e σ s.toList‖ := by rw [norm_sub_rev]; ring
          _ ≤ C * ‖T - rankOneListSum u e σ s.toList‖ :=
                mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
          _ < C * (η / C) := mul_lt_mul_of_pos_left (hs₀ s hs) hC_pos
          _ = η := mul_div_cancel₀ η hC_pos.ne'
      rw [← hhasSum.tsum_eq]
      refine (tsum_subtype_eq_of_support_subset fun i hi ↦ ?_).symm
      rw [Function.mem_support] at hi
      simp only [Set.mem_ofPred_eq, ne_eq]
      intro h0
      exact hi (by simp [h0])
    rw [funext hseries]
    have : Countable {i : ι | σ i ≠ 0} := hcount
    exact AEMeasurable.tsum fun i ↦
      aemeasurable_const.mul (hV (u i.1) (adjoint B (e i.1)))
  obtain ⟨s, hs_meas, hs_ae⟩ := hF
  obtain ⟨f, hf_tendsto⟩ := hs_meas
  refine aestronglyMeasurable_of_tendsto_ae
    (f := fun n ω ↦ mulLeftCLM (V ω) (f n ω)) atTop (fun n ↦ ?_) ?_
  · have hsimp : (fun ω ↦ mulLeftCLM (V ω) (f n ω)) =
        ∑ T ∈ (f n).range, ((f n) ⁻¹' {T}).indicator
          (fun ω' ↦ mulLeftCLM (V ω') T) := by
      ext ω : 1
      rw [Finset.sum_apply]
      symm
      rw [Finset.sum_eq_single (M := TraceClassEnd H) (f n ω)]
      · exact Set.indicator_of_mem rfl _
      · intro T _ hne
        exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
      · intro hnot
        exact False.elim (hnot ((f n).mem_range_self ω))
    rw [hsimp]
    exact Finset.aestronglyMeasurable_sum (f n).range fun T _ ↦
      (hconst T).indicator ((f n).measurableSet_fiber T)
  · filter_upwards [hs_ae] with ω hω
    rw [hω]
    exact ((mulLeftCLM (V ω)).continuous.tendsto (s ω)).comp (hf_tendsto ω)

/-- **Measurability of weak-operator measurable multiplier on `TraceClassEnd H` (right)**:
if `H` is a separable complete complex Hilbert space,
`F : Ω → PaperLib.OperatorIdeal.TraceClassEnd H` is almost-everywhere strongly measurable,
and `V : Ω → H →L[ℂ] H` has `AEMeasurable` matrix coefficients `ω ↦ ⟪y, V ω x⟫_ℂ` for all
`x, y : H`, then `ω ↦ PaperLib.OperatorIdeal.mulRightCLM (V ω) (F ω)` is almost-everywhere
strongly measurable. -/
theorem aestronglyMeasurable_mulRightCLM [SeparableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → TraceClassEnd H} (hF : AEStronglyMeasurable F μ)
    {V : Ω → H →L[ℂ] H} (hV : ∀ x y : H, AEMeasurable (fun ω ↦ ⟪y, V ω x⟫_ℂ) μ) :
    AEStronglyMeasurable (fun ω ↦ mulRightCLM (V ω) (F ω)) μ := by
  have hF_adj : AEStronglyMeasurable (fun ω ↦ traceClassAdjointLIE (F ω)) μ :=
    traceClassAdjointLIE.continuous.comp_aestronglyMeasurable hF
  have hV_adj : ∀ x y : H, AEMeasurable (fun ω ↦ ⟪y, adjoint (V ω) x⟫_ℂ) μ := by
    intro x y
    have heq : (fun ω ↦ ⟪y, adjoint (V ω) x⟫_ℂ) = fun ω ↦ starRingEnd ℂ ⟪x, V ω y⟫_ℂ := by
      ext ω
      rw [adjoint_inner_right, inner_conj_symm]
    rw [heq]
    exact RCLike.continuous_conj.measurable.comp_aemeasurable (hV y x)
  have hleft := aestronglyMeasurable_mulLeftCLM hF_adj hV_adj
  refine (traceClassAdjointLIE.continuous.comp_aestronglyMeasurable hleft).congr
    (Eventually.of_forall fun ω ↦ ?_)
  apply TauCeti.OperatorGauge.Carrier.ext
  ext x
  simp [mulRightCLM_def, mulLeftCLM_def,
    toContinuousLinearMap_traceClassAdjointLIE, adjoint_comp, adjoint_adjoint]

end SeparabilityAndPettis

end PaperLib.ContinuousLinearMap
