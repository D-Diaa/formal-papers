module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.SideInformation
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Information Bottleneck Coarse-Graining and Two-Singleton Merge Costs

Conditional fiber probability mass functions, the exact Kullback–Leibler coarse-graining identity
for deterministic cluster merges, weighted Jensen–Shannon divergence, and the two-singleton
symmetric merge cost decomposition.

## Main declarations

- `PaperLib.InformationTheory.condFiberPMF`, `PaperLib.InformationTheory.condFiberPMF_def`,
  `PaperLib.InformationTheory.condFiberPMF_apply_of_ne_zero`,
  `PaperLib.InformationTheory.condFiberPMF_pure`,
  `PaperLib.InformationTheory.condFiberPMF_toReal_mul`.
- `PaperLib.InformationTheory.condMutualInfoRVReal_sub_map_eq`,
  `PaperLib.InformationTheory.condMutualInfoRVBase2_sub_map_eq`,
  `PaperLib.InformationTheory.condMutualInfoRVReal_map_le`,
  `PaperLib.InformationTheory.condMutualInfoRVBase2_map_le`.
- `PaperLib.InformationTheory.weightedJensenShannonDiv`,
  `PaperLib.InformationTheory.weightedJensenShannonDiv_def`,
  `PaperLib.InformationTheory.weightedJensenShannonDiv_zero_one`,
  `PaperLib.InformationTheory.weightedJensenShannonDiv_one_zero`,
  `PaperLib.InformationTheory.weightedJensenShannonDiv_self`,
  `PaperLib.InformationTheory.weightedJensenShannonDiv_comm`,
  `PaperLib.InformationTheory.weightedJensenShannonDiv_half_half`.
- `PaperLib.InformationTheory.twoMergeMap`, `PaperLib.InformationTheory.twoMergeMap_some_some`,
  `PaperLib.InformationTheory.twoMergeMap_some_none`, `PaperLib.InformationTheory.twoMergeMap_none`,
  `PaperLib.InformationTheory.mergedTwoClusterPMF`,
  `PaperLib.InformationTheory.mergedTwoClusterPMF_def`,
  `PaperLib.InformationTheory.mergedTwoClusterPMF_self`.
- `PaperLib.InformationTheory.singletonMergeCost`,
  `PaperLib.InformationTheory.singletonMergeCost_def`,
  `PaperLib.InformationTheory.singletonMergeCost_self`,
  `PaperLib.InformationTheory.singletonMergeCost_nonneg`,
  `PaperLib.InformationTheory.singletonMergeCost_eq_mul_jensenShannonDiv`,
  `PaperLib.InformationTheory.condMutualInfoRVReal_sub_twoMergeMap_eq`,
  `PaperLib.InformationTheory.condMutualInfoRVBase2_sub_twoMergeMap_eq`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory

/-! ### Coarse-graining Kullback–Leibler loss identity -/

section CoarseGrainingIdentity

variable {X Y T' T S : Type*}

/-- Conditional distribution of the first coordinate `X` given `y : Y` under a joint `PMF`
`P : PMF (X × Y)`, defaulting to the uniform distribution on `X` when `P.map Prod.snd y`
vanishes. -/
def condFiberPMF [Fintype X] [Finite Y] (P : PMF (X × Y)) (y : Y) : PMF X :=
  if hy : P.map Prod.snd y ≠ 0 then
    PMF.ofFintype (fun x ↦ P (x, y) * (P.map Prod.snd y)⁻¹) (by
      let _ : Fintype Y := Fintype.ofFinite Y
      rw [← Finset.sum_mul, ← PMF.map_snd_apply_fintype,
        ENNReal.mul_inv_cancel hy ((P.map Prod.snd).apply_ne_top y)])
  else @PMF.uniformFintype X _ ⟨P.support_nonempty.some.1⟩

/-- Definitional unfolding of `condFiberPMF`. -/
lemma condFiberPMF_def [Fintype X] [Finite Y] (P : PMF (X × Y)) (y : Y) :
    condFiberPMF P y =
      if hy : P.map Prod.snd y ≠ 0 then
        PMF.ofFintype (fun x ↦ P (x, y) * (P.map Prod.snd y)⁻¹) (by
          let _ : Fintype Y := Fintype.ofFinite Y
          rw [← Finset.sum_mul, ← PMF.map_snd_apply_fintype,
            ENNReal.mul_inv_cancel hy ((P.map Prod.snd).apply_ne_top y)])
      else @PMF.uniformFintype X _ ⟨P.support_nonempty.some.1⟩ := by rfl

/-- Pointwise evaluation of `condFiberPMF P y` on fibers of nonzero marginal probability. -/
lemma condFiberPMF_apply_of_ne_zero [Fintype X] [Finite Y] (P : PMF (X × Y)) {y : Y}
    (hy : P.map Prod.snd y ≠ 0) (x : X) :
    condFiberPMF P y x = P (x, y) * (P.map Prod.snd y)⁻¹ := by
  rw [condFiberPMF_def, dite_eq_left hy, PMF.ofFintype_apply]

/-- Conditioning on a point mass `(x₀, y₀)` recovers `PMF.pure x₀`. -/
@[simp]
theorem condFiberPMF_pure [Fintype X] [Finite Y] (x₀ : X) (y₀ : Y) :
    condFiberPMF (PMF.pure (x₀, y₀)) y₀ = PMF.pure x₀ := by
  classical
  have hmarg : (PMF.pure (x₀, y₀)).map Prod.snd = PMF.pure y₀ := PMF.pure_map Prod.snd (x₀, y₀)
  have hy : (PMF.pure (x₀, y₀)).map Prod.snd y₀ ≠ 0 := by rw [hmarg]; simp
  ext x; rw [condFiberPMF_apply_of_ne_zero _ hy, hmarg]
  by_cases hx : x = x₀ <;> simp [PMF.pure_apply, hx]

private lemma pmf_apply_le_map_snd [Finite X] [Finite Y] (P : PMF (X × Y)) (x : X) (y : Y) :
    P (x, y) ≤ P.map Prod.snd y := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  rw [PMF.map_snd_apply_fintype]
  exact Finset.single_le_sum (f := fun x' : X ↦ P (x', y)) (fun _ _ ↦ by positivity)
    (Finset.mem_univ x)

/-- Multiplication identity
`(P.map Prod.snd y).toReal * (condFiberPMF P y x).toReal = (P (x, y)).toReal`
holding unconditionally for all `y : Y` and `x : X`. -/
lemma condFiberPMF_toReal_mul [Fintype X] [Finite Y] (P : PMF (X × Y)) (y : Y) (x : X) :
    (P.map Prod.snd y).toReal * (condFiberPMF P y x).toReal = (P (x, y)).toReal := by
  by_cases hy : P.map Prod.snd y = 0
  · simp [hy, le_antisymm ((pmf_apply_le_map_snd P x y).trans_eq hy) (by positivity)]
  · rw [condFiberPMF_apply_of_ne_zero P hy, ENNReal.toReal_mul, ENNReal.toReal_inv]
    have hpos : (P.map Prod.snd y).toReal ≠ 0 :=
      (ENNReal.toReal_pos hy ((P.map Prod.snd).apply_ne_top y)).ne'
    rw [mul_comm (P (x, y)).toReal, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]

private lemma condEntropyReal_toMeasure_eq [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (R : PMF (X × Y)) :
    condEntropyReal R.toMeasure =
      ∑ y : Y, (R.map Prod.snd y).toReal * pmfShannonEntropyReal (condFiberPMF R y) := by
  rw [condEntropyReal_def, Measure.snd, PMF.toMeasure_map Prod.snd R measurable_snd]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    pmfShannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hy : R.map Prod.snd y = 0
  · simp [hy, le_antisymm ((pmf_apply_le_map_snd R x y).trans_eq hy) (by positivity)]
  · by_cases hxy : R (x, y) = 0
    · simp [hxy,
        show condFiberPMF R y x = 0 by rw [condFiberPMF_apply_of_ne_zero R hy, hxy, zero_mul]]
    · have hy_pos := ENNReal.toReal_pos hy ((R.map Prod.snd).apply_ne_top y)
      have hxy_pos := ENNReal.toReal_pos hxy (R.apply_ne_top (x, y))
      rw [show (condFiberPMF R y x).toReal = (R (x, y)).toReal / (R.map Prod.snd y).toReal by
          rw [condFiberPMF_apply_of_ne_zero R hy, ENNReal.toReal_mul, ENNReal.toReal_inv,
            div_eq_mul_inv],
        Real.negMulLog, Real.log_div hxy_pos.ne' hy_pos.ne',
        Real.log_div hy_pos.ne' hxy_pos.ne']
      have hyne := hy_pos.ne'
      field_simp
      ring

private lemma map_prod_map_apply [Finite X] [Fintype T'] [Finite S] [DecidableEq T]
    (P : PMF (X × T' × S)) (f : T' → T) (x : X) (t : T) (s : S) :
    P.map (Prod.map id (Prod.map f id)) (x, t, s) =
      ∑ t' : T', if f t' = t then P (x, t', s) else 0 := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype S := Fintype.ofFinite S
  rw [PMF.map_apply, tsum_fintype]; simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x _ (by simp), Finset.sum_comm, Finset.sum_eq_single s _ (by simp)]
  · refine Finset.sum_congr rfl fun t' _ ↦ ?_
    by_cases ht : f t' = t
    · simp [Prod.map, ht]
    · simp [Prod.map, ht, Ne.symm ht]
  · intro s' _ hs'; exact Finset.sum_eq_zero fun t' _ ↦ by simp [Prod.map, Ne.symm hs']
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun t' _ ↦ Finset.sum_eq_zero fun s' _ ↦ by
      simp [Prod.map, Ne.symm hx']

private lemma map_prod_map_snd_apply [Finite X] [Fintype T'] [Finite S] [DecidableEq T]
    (P : PMF (X × T' × S)) (f : T' → T) (t : T) (s : S) :
    (P.map (Prod.map id (Prod.map f id))).map Prod.snd (t, s) =
      ∑ t' : T', if f t' = t then P.map Prod.snd (t', s) else 0 := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype S := Fintype.ofFinite S
  rw [PMF.map_snd_apply_fintype]; simp_rw [map_prod_map_apply P f _ t s]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ ↦ ?_
  by_cases ht : f t' = t
  · simp only [ht, ↓reduceIte, PMF.map_snd_apply_fintype]
  · simp only [ht, ↓reduceIte, Finset.sum_const_zero]

private lemma condFiberPMF_support_subset_map [Fintype X] [Finite T'] [Finite T] [Finite S]
    (P : PMF (X × T' × S)) (f : T' → T) {t' : T'} {t : T} (ht : f t' = t) (s : S)
    (hpt' : P.map Prod.snd (t', s) ≠ 0) :
    (condFiberPMF P (t', s)).support ⊆
      (condFiberPMF (P.map (Prod.map id (Prod.map f id))) (t, s)).support := by
  classical
  let _ : Fintype T' := Fintype.ofFinite T'
  let Q := P.map (Prod.map id (Prod.map f id))
  have hqt : Q.map Prod.snd (t, s) ≠ 0 := fun h0 ↦ hpt' <| le_antisymm ((by
    dsimp [Q]; rw [map_prod_map_snd_apply]
    simpa [ht] using Finset.single_le_sum
      (f := fun u : T' ↦ if f u = t then P.map Prod.snd (u, s) else 0)
      (fun _ _ ↦ by positivity) (Finset.mem_univ t') :
      P.map Prod.snd (t', s) ≤ Q.map Prod.snd (t, s)).trans_eq h0) (by positivity)
  intro x hx
  rw [PMF.mem_support_iff, condFiberPMF_apply_of_ne_zero P hpt', mul_ne_zero_iff] at hx
  rw [PMF.mem_support_iff, condFiberPMF_apply_of_ne_zero Q hqt]
  refine mul_ne_zero (fun h0 ↦ hx.1 <| le_antisymm ((by
    dsimp [Q]; rw [map_prod_map_apply]
    simpa [ht] using Finset.single_le_sum
      (f := fun u : T' ↦ if f u = t then P (x, u, s) else 0)
      (fun _ _ ↦ by positivity) (Finset.mem_univ t') :
      P (x, t', s) ≤ Q (x, t, s)).trans_eq h0) (by positivity))
    (ENNReal.inv_ne_zero.2 ((Q.map Prod.snd).apply_ne_top (t, s)))

private lemma klDiv_condFiberPMF_map_fiber [Fintype X] [Finite T'] [Finite T] [Finite S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : PMF (X × T' × S)) (f : T' → T) {t' : T'} {t : T} (ht : f t' = t) (s : S) :
    (P.map Prod.snd (t', s)).toReal *
      (klDiv (condFiberPMF P (t', s)).toMeasure
        (condFiberPMF (P.map (Prod.map id (Prod.map f id))) (t, s)).toMeasure).toReal =
    -(P.map Prod.snd (t', s)).toReal * pmfShannonEntropyReal (condFiberPMF P (t', s)) +
      ∑ x : X, (P (x, t', s)).toReal *
        (-Real.log (condFiberPMF (P.map (Prod.map id (Prod.map f id))) (t, s) x).toReal) := by
  let Q := P.map (Prod.map id (Prod.map f id))
  by_cases hpt' : P.map Prod.snd (t', s) = 0
  · simp [hpt',
      fun x ↦ le_antisymm ((pmf_apply_le_map_snd P x (t', s)).trans_eq hpt') (by positivity)]
  · have hsupp := condFiberPMF_support_subset_map P f ht s hpt'
    rw [toReal_klDiv_pmf_eq_sum_log hsupp, Finset.mul_sum, pmfShannonEntropyReal_def,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← condFiberPMF_toReal_mul P (t', s) x]
    set a := (condFiberPMF P (t', s) x).toReal; set b := (condFiberPMF Q (t, s) x).toReal
    by_cases ha : a = 0
    · simp [ha, Real.negMulLog]
    · have hax : x ∈ (condFiberPMF P (t', s)).support := by
        rw [PMF.mem_support_iff]; intro h0; exact ha (by simp [a, h0])
      have hb : b ≠ 0 := fun h0 ↦ (PMF.mem_support_iff _ _).1 (hsupp hax)
        (((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right
          ((condFiberPMF Q (t, s)).apply_ne_top x))
      rw [Real.log_div ha hb, Real.negMulLog]; ring

section CoarseGrainingTheorems

variable [Fintype X] [Fintype T'] [Fintype T] [Fintype S] [MeasurableSpace X]
  [MeasurableSingletonClass X] [MeasurableSpace T'] [MeasurableSingletonClass T']
  [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Coarse-graining KL loss identity**: for any joint distribution `P` on `X × T' × S` and any
deterministic cluster-merging map `f : T' → T`, the conditional mutual information loss
$I(X; T' \mid S) - I(X; f(T') \mid S)$ equals the $P(t', s)$-weighted sum of
$\mathrm{KL}(P(X \mid t', s) \Vert P_f(X \mid f(t'), s))$. -/
theorem condMutualInfoRVReal_sub_map_eq (P : PMF (X × T' × S)) (f : T' → T) :
    condMutualInfoRVReal Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P.toMeasure -
      condMutualInfoRVReal Prod.fst (f ∘ Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P.toMeasure =
      ∑ s : S, ∑ t' : T', (P.map Prod.snd (t', s)).toReal *
        (klDiv (condFiberPMF P (t', s)).toMeasure
          (condFiberPMF (P.map (Prod.map id (Prod.map f id))) (f t', s)).toMeasure).toReal := by
  classical
  let Q : PMF (X × T × S) := P.map (Prod.map id (Prod.map f id))
  have hf : Measurable f := Measurable.of_discrete
  have hsub_ent :
      condMutualInfoRVReal Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P.toMeasure -
        condMutualInfoRVReal Prod.fst (f ∘ Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd)
          P.toMeasure = condEntropyReal Q.toMeasure - condEntropyReal P.toMeasure := by
    have h1 := condMutualInfoRVReal_eq_cond_sub (P := P.toMeasure) measurable_fst.aemeasurable
      (measurable_fst.comp measurable_snd).aemeasurable
      (measurable_snd.comp measurable_snd).aemeasurable
    have h2 := condMutualInfoRVReal_eq_cond_sub (P := P.toMeasure) measurable_fst.aemeasurable
      (hf.comp (measurable_fst.comp measurable_snd)).aemeasurable
      (measurable_snd.comp measurable_snd).aemeasurable
    have hP_id : condEntropyRVReal Prod.fst (fun ω : X × T' × S ↦ (ω.2.1, ω.2.2)) P.toMeasure =
        condEntropyReal P.toMeasure := by rw [condEntropyRVReal_def]; congr 1; exact Measure.map_id
    have hQ_map : condEntropyRVReal Prod.fst
        (fun ω : X × T' × S ↦ ((f ∘ Prod.fst ∘ Prod.snd) ω, (Prod.snd ∘ Prod.snd) ω))
        P.toMeasure = condEntropyReal Q.toMeasure := by
      rw [condEntropyRVReal_def, PMF.toMeasure_map _ P
        (measurable_fst.prodMk ((hf.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))]; rfl
    change condMutualInfoRVReal Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P.toMeasure =
      condEntropyRVReal Prod.fst (Prod.snd ∘ Prod.snd) P.toMeasure -
        condEntropyRVReal Prod.fst (fun ω : X × T' × S ↦ (ω.2.1, ω.2.2)) P.toMeasure at h1
    rw [hP_id] at h1; rw [hQ_map] at h2; linarith
  rw [hsub_ent, condEntropyReal_toMeasure_eq Q, condEntropyReal_toMeasure_eq P,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsum_t : ∀ t : T,
      (∑ t' ∈ Finset.univ.filter (fun u : T' ↦ f u = t), (P.map Prod.snd (t', s)).toReal *
        (klDiv (condFiberPMF P (t', s)).toMeasure (condFiberPMF Q (t, s)).toMeasure).toReal) =
      (Q.map Prod.snd (t, s)).toReal * pmfShannonEntropyReal (condFiberPMF Q (t, s)) -
        ∑ t' ∈ Finset.univ.filter (fun u : T' ↦ f u = t), (P.map Prod.snd (t', s)).toReal *
          pmfShannonEntropyReal (condFiberPMF P (t', s)) := fun t ↦ by
    rw [Finset.sum_congr rfl fun t' (ht' : t' ∈ Finset.univ.filter (fun u ↦ f u = t)) ↦
        klDiv_condFiberPMF_map_fiber P f (Finset.mem_filter.1 ht').2 s,
      Finset.sum_add_distrib, Finset.sum_comm]
    have hq_term : (∑ x : X, ∑ t' ∈ Finset.univ.filter (fun u : T' ↦ f u = t),
        (P (x, t', s)).toReal * (-Real.log (condFiberPMF Q (t, s) x).toReal)) =
        (Q.map Prod.snd (t, s)).toReal * pmfShannonEntropyReal (condFiberPMF Q (t, s)) := by
      rw [pmfShannonEntropyReal_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hQx : (Q (x, t, s)).toReal =
          ∑ t' ∈ Finset.univ.filter (fun u : T' ↦ f u = t), (P (x, t', s)).toReal := by
        dsimp [Q]
        rw [map_prod_map_apply, ENNReal.toReal_sum fun t' _ ↦
          by by_cases ht : f t' = t <;> simp [ht, P.apply_ne_top], Finset.sum_filter]
        exact Finset.sum_congr rfl fun t' _ ↦ by by_cases ht : f t' = t <;> simp [ht]
      rw [← Finset.sum_mul, ← hQx, ← condFiberPMF_toReal_mul Q (t, s) x, Real.negMulLog]; ring
    rw [hq_term, add_comm]; simp_rw [neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  let g : T' → ℝ := fun t' ↦ (P.map Prod.snd (t', s)).toReal *
    (klDiv (condFiberPMF P (t', s)).toMeasure (condFiberPMF Q (f t', s)).toMeasure).toReal
  have hfib_rhs : (∑ t' : T', g t') = ∑ t : T, ∑ t' ∈ Finset.univ.filter (fun u : T' ↦ f u = t),
      (P.map Prod.snd (t', s)).toReal *
        (klDiv (condFiberPMF P (t', s)).toMeasure (condFiberPMF Q (t, s)).toMeasure).toReal :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
      (fun _ _ ↦ Finset.mem_univ _) g).symm.trans (Finset.sum_congr rfl fun t _ ↦
        Finset.sum_congr rfl fun t' ht' ↦ by dsimp [g]; rw [(Finset.mem_filter.1 ht').2])
  have hfib_P := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
    (fun _ _ ↦ Finset.mem_univ _) (fun t' ↦ (P.map Prod.snd (t', s)).toReal *
      pmfShannonEntropyReal (condFiberPMF P (t', s)))).symm
  rw [show (∑ t' : T', (P.map Prod.snd (t', s)).toReal *
      (klDiv (condFiberPMF P (t', s)).toMeasure (condFiberPMF Q (f t', s)).toMeasure).toReal) =
    ∑ t' : T', g t' from rfl, hfib_rhs]
  simp_rw [hsum_t, Finset.sum_sub_distrib, hfib_P]

/-- **Base-2 coarse-graining KL loss identity**:
$I_{P,2}(X; T' \mid S) - I_{P,2}(X; f(T') \mid S) =
\sum_{s, t'} P(t', s) \, D_{\mathrm{KL},2}(P(X \mid t', s) \Vert P_f(X \mid f(t'), s))$. -/
theorem condMutualInfoRVBase2_sub_map_eq (P : PMF (X × T' × S)) (f : T' → T) :
    condMutualInfoRVBase2 Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P.toMeasure -
      condMutualInfoRVBase2 Prod.fst (f ∘ Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P.toMeasure =
      ∑ s : S, ∑ t' : T', (P.map Prod.snd (t', s)).toReal *
        pmfKLDivBase2 (condFiberPMF P (t', s))
          (condFiberPMF (P.map (Prod.map id (Prod.map f id))) (f t', s)) := by
  rw [condMutualInfoRVBase2_def, condMutualInfoRVBase2_def, ← sub_div,
    condMutualInfoRVReal_sub_map_eq P f, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ (Finset.sum_div _ _ _).trans
    (Finset.sum_congr rfl fun t' _ ↦ ?_)
  by_cases hpt' : P.map Prod.snd (t', s) = 0
  · simp [hpt']
  · rw [pmfKLDivBase2_eq_toReal_klDiv_div (condFiberPMF_support_subset_map P f rfl s hpt'),
      mul_div_assoc]

/-- Deterministic coarse-graining cannot increase conditional mutual information given $S$:
$I_P(X; f(T') \mid S) \le I_P(X; T' \mid S)$. -/
theorem condMutualInfoRVReal_map_le (P : PMF (X × T' × S)) (f : T' → T) :
    condMutualInfoRVReal Prod.fst (f ∘ Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P.toMeasure ≤
      condMutualInfoRVReal Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P.toMeasure := by
  have hnonneg : 0 ≤ ∑ s : S, ∑ t' : T', (P.map Prod.snd (t', s)).toReal *
      (klDiv (condFiberPMF P (t', s)).toMeasure
        (condFiberPMF (P.map (Prod.map id (Prod.map f id))) (f t', s)).toMeasure).toReal :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  linarith [condMutualInfoRVReal_sub_map_eq P f]

/-- Base-2 deterministic coarse-graining cannot increase conditional mutual information given $S$:
$I_{P,2}(X; f(T') \mid S) \le I_{P,2}(X; T' \mid S)$. -/
theorem condMutualInfoRVBase2_map_le (P : PMF (X × T' × S)) (f : T' → T) :
    condMutualInfoRVBase2 Prod.fst (f ∘ Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P.toMeasure ≤
      condMutualInfoRVBase2 Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P.toMeasure :=
  div_le_div_of_nonneg_right (condMutualInfoRVReal_map_le P f) (Real.log_pos (by norm_num)).le

end CoarseGrainingTheorems

end CoarseGrainingIdentity

/-! ### Two-singleton symmetric merge cost decomposition and Jensen–Shannon bridge -/

section TwoSingletonMergeCost

variable {X T' T S : Type*}

/-- Weighted Jensen–Shannon divergence
$D_{\mathrm{JS}}^{(w_1, w_2)}(\mu, \nu) =
w_1 D(\mu \Vert w_1 \mu + w_2 \nu) + w_2 D(\nu \Vert w_1 \mu + w_2 \nu)$ in $[0, \infty]$. -/
def weightedJensenShannonDiv {α : Type*} [MeasurableSpace α]
    (w₁ w₂ : ℝ≥0) (μ ν : Measure α) : ℝ≥0∞ :=
  w₁ * klDiv μ (w₁ • μ + w₂ • ν) + w₂ * klDiv ν (w₁ • μ + w₂ • ν)

/-- Definitional unfolding of `weightedJensenShannonDiv`. -/
lemma weightedJensenShannonDiv_def {α : Type*} [MeasurableSpace α]
    (w₁ w₂ : ℝ≥0) (μ ν : Measure α) :
    weightedJensenShannonDiv w₁ w₂ μ ν =
      w₁ * klDiv μ (w₁ • μ + w₂ • ν) + w₂ * klDiv ν (w₁ • μ + w₂ • ν) := by rfl

/-- Weighted Jensen–Shannon divergence with weights `(0, 1)` vanishes. -/
@[simp, grind =]
theorem weightedJensenShannonDiv_zero_one {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SigmaFinite ν] : weightedJensenShannonDiv 0 1 μ ν = 0 := by
  simp [weightedJensenShannonDiv_def]

/-- Weighted Jensen–Shannon divergence with weights `(1, 0)` vanishes. -/
@[simp, grind =]
theorem weightedJensenShannonDiv_one_zero {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SigmaFinite μ] : weightedJensenShannonDiv 1 0 μ ν = 0 := by
  simp [weightedJensenShannonDiv_def]

/-- Weighted Jensen–Shannon divergence of any `σ`-finite measure with itself for normalized weights
`w₁ + w₂ = 1` vanishes. -/
@[simp, grind =]
theorem weightedJensenShannonDiv_self {α : Type*} [MeasurableSpace α]
    {w₁ w₂ : ℝ≥0} (hw : w₁ + w₂ = 1) (μ : Measure α) [SigmaFinite μ] :
    weightedJensenShannonDiv w₁ w₂ μ μ = 0 := by
  rw [weightedJensenShannonDiv_def, ← add_smul, hw, one_smul, klDiv_self]; simp

/-- Skew-symmetry of weighted Jensen–Shannon divergence:
`weightedJensenShannonDiv w₁ w₂ μ ν = weightedJensenShannonDiv w₂ w₁ ν μ`. -/
theorem weightedJensenShannonDiv_comm {α : Type*} [MeasurableSpace α]
    (w₁ w₂ : ℝ≥0) (μ ν : Measure α) :
    weightedJensenShannonDiv w₁ w₂ μ ν = weightedJensenShannonDiv w₂ w₁ ν μ := by
  rw [weightedJensenShannonDiv_def, weightedJensenShannonDiv_def,
    add_comm (w₂ • ν) (w₁ • μ), add_comm]

/-- At equal weights `(2⁻¹, 2⁻¹)`, `weightedJensenShannonDiv` coincides with `jensenShannonDiv`. -/
theorem weightedJensenShannonDiv_half_half {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) : weightedJensenShannonDiv 2⁻¹ 2⁻¹ μ ν = jensenShannonDiv μ ν := by
  rw [weightedJensenShannonDiv_def, jensenShannonDiv_def]

/-- Deterministic two-singleton merge map on `Option (Option T)`, fixing `some (some t) ↦ t` while
sending `some none ↦ c₁` and `none ↦ c₂`. -/
@[expose]
def twoMergeMap (c₁ c₂ : T) : Option (Option T) → T
  | some (some t) => t
  | some none => c₁
  | none => c₂

/-- Evaluation of `twoMergeMap` on `some (some t)`. -/
@[simp, grind =]
theorem twoMergeMap_some_some (c₁ c₂ t : T) : twoMergeMap c₁ c₂ (some (some t)) = t := rfl

/-- Evaluation of `twoMergeMap` on `some none`. -/
@[simp, grind =]
theorem twoMergeMap_some_none (c₁ c₂ : T) : twoMergeMap c₁ c₂ (some none) = c₁ := rfl

/-- Evaluation of `twoMergeMap` on `none`. -/
@[simp, grind =]
theorem twoMergeMap_none (c₁ c₂ : T) : twoMergeMap c₁ c₂ none = c₂ := rfl

/-- Conditional distribution of `X` given that the cluster lies in `{t₁, t₂}` and side information
equals `s`, defaulting to the uniform distribution on `X` when the joint fiber mass vanishes. -/
def mergedTwoClusterPMF [Fintype X] [Fintype T'] [Fintype S] [DecidableEq T']
    (P : PMF (X × T' × S)) (t₁ t₂ : T') (s : S) : PMF X :=
  if hW : (∑ x : X, ∑ t' ∈ ({t₁, t₂} : Finset T'), P (x, t', s)) ≠ 0 then
    PMF.ofFintype (fun x ↦ (∑ t' ∈ ({t₁, t₂} : Finset T'), P (x, t', s)) *
      (∑ x' : X, ∑ t' ∈ ({t₁, t₂} : Finset T'), P (x', t', s))⁻¹) (by
      rw [← Finset.sum_mul]
      refine ENNReal.mul_inv_cancel hW (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
      calc (∑ x : X, ∑ t' ∈ ({t₁, t₂} : Finset T'), P (x, t', s))
          ≤ ∑ x : X, ∑ t' : T', P (x, t', s) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ ≤ ∑ x : X, ∑ t' : T', ∑ s' : S, P (x, t', s') := Finset.sum_le_sum fun x _ ↦
            Finset.sum_le_sum fun t' _ ↦
              Finset.single_le_sum (f := fun s' : S ↦ P (x, t', s'))
                (fun _ _ ↦ by positivity) (Finset.mem_univ s)
        _ = ∑ x : X, ∑ p : T' × S, P (x, p) :=
            Finset.sum_congr rfl fun x _ ↦ (Fintype.sum_prod_type fun p : T' × S ↦ P (x, p)).symm
        _ = ∑ z : X × T' × S, P z := (Fintype.sum_prod_type P).symm
        _ = 1 := by simpa [tsum_fintype] using P.tsum_coe)
  else @PMF.uniformFintype X _ ⟨P.support_nonempty.some.1⟩

/-- Definitional unfolding of `mergedTwoClusterPMF`. -/
lemma mergedTwoClusterPMF_def [Fintype X] [Fintype T'] [Fintype S] [DecidableEq T']
    (P : PMF (X × T' × S)) (t₁ t₂ : T') (s : S) :
    mergedTwoClusterPMF P t₁ t₂ s =
      if hW : (∑ x : X, ∑ t' ∈ ({t₁, t₂} : Finset T'), P (x, t', s)) ≠ 0 then
        PMF.ofFintype (fun x ↦ (∑ t' ∈ ({t₁, t₂} : Finset T'), P (x, t', s)) *
          (∑ x' : X, ∑ t' ∈ ({t₁, t₂} : Finset T'), P (x', t', s))⁻¹) (by
          rw [← Finset.sum_mul]
          refine ENNReal.mul_inv_cancel hW (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
          calc (∑ x : X, ∑ t' ∈ ({t₁, t₂} : Finset T'), P (x, t', s))
              ≤ ∑ x : X, ∑ t' : T', P (x, t', s) :=
                Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            _ ≤ ∑ x : X, ∑ t' : T', ∑ s' : S, P (x, t', s') := Finset.sum_le_sum fun x _ ↦
                Finset.sum_le_sum fun t' _ ↦
                  Finset.single_le_sum (f := fun s' : S ↦ P (x, t', s'))
                    (fun _ _ ↦ by positivity) (Finset.mem_univ s)
            _ = ∑ x : X, ∑ p : T' × S, P (x, p) := Finset.sum_congr rfl fun x _ ↦
                (Fintype.sum_prod_type fun p : T' × S ↦ P (x, p)).symm
            _ = ∑ z : X × T' × S, P z := (Fintype.sum_prod_type P).symm
            _ = 1 := by simpa [tsum_fintype] using P.tsum_coe)
      else @PMF.uniformFintype X _ ⟨P.support_nonempty.some.1⟩ := by rfl

/-- Merging a cluster `t₁` with itself recovers `condFiberPMF P (t₁, s)`. -/
@[simp]
theorem mergedTwoClusterPMF_self [Fintype X] [Fintype T'] [Fintype S] [DecidableEq T']
    (P : PMF (X × T' × S)) (t₁ : T') (s : S) :
    mergedTwoClusterPMF P t₁ t₁ s = condFiberPMF P (t₁, s) := by
  rw [mergedTwoClusterPMF_def, condFiberPMF_def]
  have hW : (∑ x : X, ∑ t' ∈ ({t₁, t₁} : Finset T'), P (x, t', s)) = P.map Prod.snd (t₁, s) := by
    simp only [Finset.pair_eq_singleton, Finset.sum_singleton, PMF.map_snd_apply_fintype]
  by_cases hy : P.map Prod.snd (t₁, s) = 0
  · have hW0 : ¬ (∑ x : X, ∑ t' ∈ ({t₁, t₁} : Finset T'), P (x, t', s)) ≠ 0 := by
      rw [not_ne_iff, hW, hy]
    rw [dite_eq_right hW0, dite_eq_right (not_not.mpr hy)]
  · have hW' : (∑ x : X, ∑ t' ∈ ({t₁, t₁} : Finset T'), P (x, t', s)) ≠ 0 := by rw [hW]; exact hy
    rw [dite_eq_left hW', dite_eq_left hy]; ext x
    simp only [PMF.ofFintype_apply, Finset.pair_eq_singleton, Finset.sum_singleton,
      PMF.map_snd_apply_fintype]

private lemma mergedTwoClusterPMF_apply_of_ne [Fintype X] [Fintype T'] [Fintype S] [DecidableEq T']
    (P : PMF (X × T' × S)) {t₁ t₂ : T'} (ht : t₁ ≠ t₂) (s : S)
    (hW : P.map Prod.snd (t₁, s) + P.map Prod.snd (t₂, s) ≠ 0) (x : X) :
    mergedTwoClusterPMF P t₁ t₂ s x =
      (P (x, t₁, s) + P (x, t₂, s)) * (P.map Prod.snd (t₁, s) + P.map Prod.snd (t₂, s))⁻¹ := by
  rw [mergedTwoClusterPMF_def]
  have hW_eq : (∑ x' : X, ∑ t' ∈ ({t₁, t₂} : Finset T'), P (x', t', s)) =
      P.map Prod.snd (t₁, s) + P.map Prod.snd (t₂, s) := by
    simp_rw [Finset.sum_pair ht, Finset.sum_add_distrib, ← PMF.map_snd_apply_fintype]
  have hW' : (∑ x' : X, ∑ t' ∈ ({t₁, t₂} : Finset T'), P (x', t', s)) ≠ 0 := by
    rw [hW_eq]; exact hW
  rw [dite_eq_left hW', PMF.ofFintype_apply, Finset.sum_pair ht, hW_eq]

private lemma mergedTwoClusterPMF_eq_condFiberPMF [Fintype X] [Fintype T'] [Finite T] [Fintype S]
    [DecidableEq T'] (P : PMF (X × T' × S)) (f : T' → T) (t : T) (t₁ t₂ : T')
    (ht : t₁ ≠ t₂) (hf : ∀ t' : T', f t' = t ↔ t' = t₁ ∨ t' = t₂) (s : S) :
    condFiberPMF (P.map (Prod.map id (Prod.map f id))) (t, s) =
      mergedTwoClusterPMF P t₁ t₂ s := by
  classical
  let Q := P.map (Prod.map id (Prod.map f id))
  have hQx : ∀ x : X, Q (x, t, s) = P (x, t₁, s) + P (x, t₂, s) := fun x ↦ by
    dsimp [Q]; rw [map_prod_map_apply]
    have hfilt : Finset.univ.filter (fun t' : T' ↦ f t' = t) = {t₁, t₂} := by
      ext t'; simp [hf]
    rw [← Finset.sum_filter (p := fun t' : T' ↦ f t' = t), hfilt, Finset.sum_pair ht]
  have hQm : Q.map Prod.snd (t, s) = P.map Prod.snd (t₁, s) + P.map Prod.snd (t₂, s) := by
    rw [PMF.map_snd_apply_fintype]
    simp_rw [hQx]
    rw [Finset.sum_add_distrib, ← PMF.map_snd_apply_fintype, ← PMF.map_snd_apply_fintype]
  by_cases hW : P.map Prod.snd (t₁, s) + P.map Prod.snd (t₂, s) = 0
  · have hW0 : ¬ (∑ x : X, ∑ t' ∈ ({t₁, t₂} : Finset T'), P (x, t', s)) ≠ 0 := by
      rw [not_ne_iff]
      simp_rw [Finset.sum_pair ht]
      rw [Finset.sum_add_distrib, ← PMF.map_snd_apply_fintype, ← PMF.map_snd_apply_fintype]
      exact hW
    have hQm0 : Q.map Prod.snd (t, s) = 0 := by rw [hQm]; exact hW
    rw [condFiberPMF_def, mergedTwoClusterPMF_def, dite_eq_right (not_not.mpr hQm0),
      dite_eq_right hW0]
  · ext x; rw [condFiberPMF_apply_of_ne_zero Q (by rwa [hQm]),
      mergedTwoClusterPMF_apply_of_ne P ht s hW, hQx, hQm]

private lemma ennreal_ratio_coe_toNNReal {a b s : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    (hs : 0 < s.toReal) (hw : 0 < a.toReal / s.toReal + b.toReal / s.toReal) :
    ((Real.toNNReal ((a.toReal / s.toReal) / (a.toReal / s.toReal + b.toReal / s.toReal)) : ℝ≥0) :
      ℝ≥0∞) = a * (a + b)⁻¹ := by
  rw [← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hw.le),
    ← add_div, div_div_div_cancel_right₀ hs.ne']
  have hab_ne : a + b ≠ 0 := fun h0 ↦ by
    have h0' : (a + b).toReal = 0 := by simp [h0]
    rw [ENNReal.toReal_add ha hb] at h0'
    have ha0 : a.toReal = 0 :=
      le_antisymm (by linarith [ENNReal.toReal_nonneg (a := b)]) ENNReal.toReal_nonneg
    have hb0 : b.toReal = 0 :=
      le_antisymm (by linarith [ENNReal.toReal_nonneg (a := a)]) ENNReal.toReal_nonneg
    simp [ha0, hb0] at hw
  rw [← ENNReal.toReal_add ha hb, ← ENNReal.toReal_div,
    ENNReal.ofReal_toReal (ENNReal.div_ne_top ha hab_ne), div_eq_mul_inv]

private lemma smul_klDiv_ne_top_left [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (lam₁ lam₂ : ℝ≥0) (μ₁ μ₂ : Measure X) [IsFiniteMeasure μ₁] :
    (lam₁ : ℝ≥0∞) * klDiv μ₁ (lam₁ • μ₁ + lam₂ • μ₂) ≠ ∞ := by
  let _ : Fintype X := Fintype.ofFinite X
  by_cases h0 : lam₁ = 0
  · simp [h0]
  · have hac : μ₁ ≪ lam₁ • μ₁ + lam₂ • μ₂ :=
      (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 h0)).trans
        (Measure.absolutelyContinuous_of_le fun A ↦ by
          rw [add_apply, Measure.coe_nnreal_smul]; exact le_self_add)
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (klDiv_ne_top hac Integrable.of_finite)

private lemma smul_klDiv_toReal_eq [MeasurableSpace X] {p w : ℝ} (hw : 0 < w)
    (lam₁ lam₂ : ℝ≥0) (hlam : (lam₁ : ℝ) = p / w) (μ₁ μ₂ : Measure X) :
    ((lam₁ : ℝ≥0∞) * klDiv μ₁ (lam₁ • μ₁ + lam₂ • μ₂)).toReal =
      (p / w) * (klDiv μ₁ (lam₁ • μ₁ + lam₂ • μ₂)).toReal := by
  by_cases h0 : lam₁ = 0
  · have hp0 : p = 0 := by
      have : (lam₁ : ℝ) = 0 := by simp [h0]
      rw [hlam, div_eq_zero_iff] at this; exact this.resolve_right hw.ne'
    simp [h0, hp0]
  · rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hlam]

section SingletonMergeCostSection

variable [Fintype X] [Fintype T] [Fintype S] [DecidableEq T] [MeasurableSpace X]

/-- Two-term Kullback–Leibler merging cost
$C(\star, c \mid s) = p(\ddot{T} = c \mid s) D_{\mathrm{KL}}(p(x \mid \ddot{T} = c, s) \Vert
p_{\mathrm{merged}}(x \mid c, s)) + p(\ddot{T} = \star \mid s)
D_{\mathrm{KL}}(p(x \mid \ddot{T} = \star, s) \Vert p_{\mathrm{merged}}(x \mid c, s))$
of merging singleton cluster `star` into cluster `c` conditioned on side information `s`. -/
def singletonMergeCost (P : PMF (X × Option (Option T) × S))
    (star : Option (Option T)) (c : T) (s : S) : ℝ :=
  let pS := (P.map (Prod.snd ∘ Prod.snd) s).toReal
  let pC := (P.map Prod.snd (some (some c), s)).toReal / pS
  let pStar := (P.map Prod.snd (star, s)).toReal / pS
  let merged := mergedTwoClusterPMF P (some (some c)) star s
  pC * (klDiv (condFiberPMF P (some (some c), s)).toMeasure merged.toMeasure).toReal +
    pStar * (klDiv (condFiberPMF P (star, s)).toMeasure merged.toMeasure).toReal

/-- Definitional unfolding of `singletonMergeCost`. -/
lemma singletonMergeCost_def (P : PMF (X × Option (Option T) × S))
    (star : Option (Option T)) (c : T) (s : S) :
    singletonMergeCost P star c s =
      let pS := (P.map (Prod.snd ∘ Prod.snd) s).toReal
      let pC := (P.map Prod.snd (some (some c), s)).toReal / pS
      let pStar := (P.map Prod.snd (star, s)).toReal / pS
      let merged := mergedTwoClusterPMF P (some (some c)) star s
      pC * (klDiv (condFiberPMF P (some (some c), s)).toMeasure merged.toMeasure).toReal +
        pStar * (klDiv (condFiberPMF P (star, s)).toMeasure merged.toMeasure).toReal := by rfl

/-- Merging `some (some c)` with itself incurs zero merge cost. -/
@[simp, grind =]
theorem singletonMergeCost_self (P : PMF (X × Option (Option T) × S)) (c : T) (s : S) :
    singletonMergeCost P (some (some c)) c s = 0 := by
  rw [singletonMergeCost_def]; simp

/-- Nonnegativity of the individual singleton merge cost: `0 ≤ singletonMergeCost P star c s`. -/
theorem singletonMergeCost_nonneg (P : PMF (X × Option (Option T) × S))
    (star : Option (Option T)) (c : T) (s : S) :
    0 ≤ singletonMergeCost P star c s := by rw [singletonMergeCost_def]; positivity

/-- **Weighted Jensen–Shannon representation of `singletonMergeCost`**: for any distinct singleton
`star ≠ some (some c)`, `singletonMergeCost P star c s` equals the total conditional cluster weight
$w = p(\ddot{T} = c \mid s) + p(\ddot{T} = \star \mid s)$ multiplied by the
$(p(\ddot{T} = c \mid s)/w, p(\ddot{T} = \star \mid s)/w)$-weighted Jensen–Shannon divergence
between $p(\cdot \mid \ddot{T} = c, s)$ and $p(\cdot \mid \ddot{T} = \star, s)$. -/
theorem singletonMergeCost_eq_mul_jensenShannonDiv [MeasurableSingletonClass X]
    (P : PMF (X × Option (Option T) × S))
    {star : Option (Option T)} {c : T} (hstar : star ≠ some (some c)) (s : S) :
    let pS := (P.map (Prod.snd ∘ Prod.snd) s).toReal
    let p₁ := (P.map Prod.snd (some (some c), s)).toReal / pS
    let p₂ := (P.map Prod.snd (star, s)).toReal / pS
    let w := p₁ + p₂
    let lam₁ := Real.toNNReal (p₁ / w)
    let lam₂ := Real.toNNReal (p₂ / w)
    singletonMergeCost P star c s =
      w * (weightedJensenShannonDiv lam₁ lam₂
        (condFiberPMF P (some (some c), s)).toMeasure
        (condFiberPMF P (star, s)).toMeasure).toReal := by
  intro pS p₁ p₂ w lam₁ lam₂
  have hp₁_nn : 0 ≤ p₁ := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hp₂_nn : 0 ≤ p₂ := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rcases (add_nonneg hp₁_nn hp₂_nn).eq_or_lt with hw0 | hw_pos
  · have hw0' : w = 0 := hw0.symm
    have hp1 : p₁ = 0 := by linarith
    have hp2 : p₂ = 0 := by linarith
    rw [singletonMergeCost_def]
    change p₁ * _ + p₂ * _ = w * _
    rw [hp1, hp2, hw0']
    simp
  · have hpS_pos : 0 < pS := by
      by_contra hle; push Not at hle
      have hw0 : w = 0 := by simp [w, p₁, p₂, le_antisymm hle ENNReal.toReal_nonneg]
      linarith
    have hlam₁_coe : (lam₁ : ℝ) = p₁ / w := Real.coe_toNNReal _ (div_nonneg hp₁_nn hw_pos.le)
    have hlam₂_coe : (lam₂ : ℝ) = p₂ / w := Real.coe_toNNReal _ (div_nonneg hp₂_nn hw_pos.le)
    have hlam₁_eq := ennreal_ratio_coe_toNNReal ((P.map Prod.snd).apply_ne_top (some (some c), s))
      ((P.map Prod.snd).apply_ne_top (star, s)) hpS_pos hw_pos
    have hlam₂_eq : (lam₂ : ℝ≥0∞) = P.map Prod.snd (star, s) *
        (P.map Prod.snd (some (some c), s) + P.map Prod.snd (star, s))⁻¹ := by
      rw [add_comm (P.map Prod.snd (some (some c), s)) (P.map Prod.snd (star, s))]
      have h := ennreal_ratio_coe_toNNReal ((P.map Prod.snd).apply_ne_top (star, s))
        ((P.map Prod.snd).apply_ne_top (some (some c), s)) hpS_pos (by linarith)
      have hsw : (p₂ / (p₂ + p₁)).toNNReal = lam₂ := by dsimp [lam₂, w]; rw [add_comm p₁ p₂]
      rwa [hsw] at h
    have hW_ne : P.map Prod.snd (some (some c), s) + P.map Prod.snd (star, s) ≠ 0 := fun h0 ↦ by
      have hw0 : w = 0 := by simp [w, p₁, p₂, (add_eq_zero.1 h0).1, (add_eq_zero.1 h0).2]
      linarith
    have hmul_fiber : ∀ (t' : Option (Option T)) (x : X),
        P.map Prod.snd (t', s) * condFiberPMF P (t', s) x = P (x, t', s) := fun t' x ↦ by
      by_cases ht0 : P.map Prod.snd (t', s) = 0
      · simp [ht0, le_antisymm ((pmf_apply_le_map_snd P x (t', s)).trans_eq ht0) (by positivity)]
      · rw [condFiberPMF_apply_of_ne_zero P ht0, mul_comm (P (x, t', s)), ← mul_assoc,
          ENNReal.mul_inv_cancel ht0 ((P.map Prod.snd).apply_ne_top _), one_mul]
    have hmix_meas : (mergedTwoClusterPMF P (some (some c)) star s).toMeasure =
        lam₁ • (condFiberPMF P (some (some c), s)).toMeasure +
          lam₂ • (condFiberPMF P (star, s)).toMeasure := by
      ext A hA
      rw [(mergedTwoClusterPMF P (some (some c)) star s).toMeasure_apply hA,
        add_apply, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def,
        smul_eq_mul, smul_eq_mul,
        (condFiberPMF P (some (some c), s)).toMeasure_apply hA,
        (condFiberPMF P (star, s)).toMeasure_apply hA,
        ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
      refine tsum_congr fun x ↦ ?_
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
          mergedTwoClusterPMF_apply_of_ne P hstar.symm s hW_ne x, hlam₁_eq, hlam₂_eq,
          ← hmul_fiber (some (some c)) x, ← hmul_fiber star x]
        ring
      · simp [hx]
    set μ₁ := (condFiberPMF P (some (some c), s)).toMeasure
    set μ₂ := (condFiberPMF P (star, s)).toMeasure
    rw [weightedJensenShannonDiv_def, ENNReal.toReal_add (smul_klDiv_ne_top_left lam₁ lam₂ μ₁ μ₂)
        (by rw [add_comm]; exact smul_klDiv_ne_top_left lam₂ lam₁ μ₂ μ₁),
      smul_klDiv_toReal_eq hw_pos lam₁ lam₂ hlam₁_coe μ₁ μ₂,
      show ((lam₂ : ℝ≥0∞) * klDiv μ₂ (lam₁ • μ₁ + lam₂ • μ₂)).toReal =
        (p₂ / w) * (klDiv μ₂ (lam₁ • μ₁ + lam₂ • μ₂)).toReal by
        rw [add_comm (lam₁ • μ₁)]; exact smul_klDiv_toReal_eq hw_pos lam₂ lam₁ hlam₂_coe μ₂ μ₁,
      singletonMergeCost_def, ← hmix_meas]
    change p₁ * _ + p₂ * _ = w * _
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hw_pos.ne',
      ← mul_assoc, mul_div_cancel₀ _ hw_pos.ne']

end SingletonMergeCostSection

private lemma twoMergeMap_eq_iff_c₁ {c₁ c₂ : T} (hc : c₁ ≠ c₂) (t' : Option (Option T)) :
    twoMergeMap c₁ c₂ t' = c₁ ↔ t' = some (some c₁) ∨ t' = some none := by
  rcases t' with _ | (_ | t) <;> simp [hc.symm, eq_comm]

private lemma twoMergeMap_eq_iff_c₂ {c₁ c₂ : T} (hc : c₁ ≠ c₂) (t' : Option (Option T)) :
    twoMergeMap c₁ c₂ t' = c₂ ↔ t' = some (some c₂) ∨ t' = none := by
  rcases t' with _ | (_ | t) <;> simp [hc, eq_comm]

private lemma twoMergeMap_eq_iff_of_ne {c₁ c₂ t : T} (h₁ : t ≠ c₁) (h₂ : t ≠ c₂)
    (t' : Option (Option T)) : twoMergeMap c₁ c₂ t' = t ↔ t' = some (some t) := by
  rcases t' with _ | (_ | u) <;> simp [h₁.symm, h₂.symm, eq_comm]

private lemma measurableSingletonClass_option {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] : MeasurableSingletonClass (Option α) where
  measurableSet_singleton
    | none => Option.measurableSet_none
    | some a => by
        rw [← Set.image_singleton]
        exact Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton a)

section TwoMergeMapDecomposition

variable [Fintype X] [Fintype T] [Fintype S] [DecidableEq T] [MeasurableSpace X]
  [MeasurableSingletonClass X] [MeasurableSpace T] [MeasurableSingletonClass T]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Two-singleton symmetric merge cost decomposition**: for `T' = Option (Option T)` extending `T`
with two distinct singleton clusters `some none` and `none`, and `twoMergeMap c₁ c₂` merging
`some none ↦ c₁` and `none ↦ c₂` into distinct clusters `c₁ ≠ c₂`, the conditional mutual
information loss equals
$\sum_{s \in S} P_S(s)\bigl(C(\star_1, c_1 \mid s) + C(\star_2, c_2 \mid s)\bigr)$. -/
theorem condMutualInfoRVReal_sub_twoMergeMap_eq (P : PMF (X × Option (Option T) × S))
    {c₁ c₂ : T} (hc : c₁ ≠ c₂) :
    condMutualInfoRVReal Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P.toMeasure -
      condMutualInfoRVReal Prod.fst (twoMergeMap c₁ c₂ ∘ Prod.fst ∘ Prod.snd)
        (Prod.snd ∘ Prod.snd) P.toMeasure =
      ∑ s : S, (P.map (Prod.snd ∘ Prod.snd) s).toReal *
        (singletonMergeCost P (some none) c₁ s + singletonMergeCost P none c₂ s) := by
  have _ : MeasurableSingletonClass (Option T) := measurableSingletonClass_option
  have _ : MeasurableSingletonClass (Option (Option T)) := measurableSingletonClass_option
  let f := twoMergeMap c₁ c₂; let Q := P.map (Prod.map id (Prod.map f id))
  rw [condMutualInfoRVReal_sub_map_eq P f]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hQ₁ := mergedTwoClusterPMF_eq_condFiberPMF P f c₁ (some (some c₁)) (some none) (by simp)
    (twoMergeMap_eq_iff_c₁ hc) s
  have hQ₂ := mergedTwoClusterPMF_eq_condFiberPMF P f c₂ (some (some c₂)) none (by simp)
    (twoMergeMap_eq_iff_c₂ hc) s
  have hQ_other : ∀ t : T, t ≠ c₁ → t ≠ c₂ →
      condFiberPMF Q (t, s) = condFiberPMF P (some (some t), s) := fun t ht₁ ht₂ ↦ by
    have hQx : ∀ x : X, Q (x, t, s) = P (x, some (some t), s) := fun x ↦ by
      dsimp [Q]; rw [map_prod_map_apply]
      rw [Finset.sum_eq_single (some (some t))
        (fun u _ hu ↦ ite_eq_right (fun h ↦ hu ((twoMergeMap_eq_iff_of_ne ht₁ ht₂ u).1 h)))
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
      simp
    have hQm : Q.map Prod.snd (t, s) = P.map Prod.snd (some (some t), s) := by
      rw [PMF.map_snd_apply_fintype, PMF.map_snd_apply_fintype]
      exact Finset.sum_congr rfl fun x _ ↦ hQx x
    by_cases h0 : P.map Prod.snd (some (some t), s) = 0
    · rw [condFiberPMF_def, condFiberPMF_def, dite_eq_right (not_not.mpr (by rw [hQm]; exact h0)),
        dite_eq_right (not_not.mpr h0)]
    · ext x; rw [condFiberPMF_apply_of_ne_zero Q (by rwa [hQm]),
        condFiberPMF_apply_of_ne_zero P h0, hQx, hQm]
  let term : Option (Option T) → ℝ := fun t' ↦ (P.map Prod.snd (t', s)).toReal *
    (klDiv (condFiberPMF P (t', s)).toMeasure (condFiberPMF Q (f t', s)).toMeasure).toReal
  change (∑ t' : Option (Option T), term t') = _; rw [Fintype.sum_option, Fintype.sum_option]
  have hsum_T : (∑ t : T, term (some (some t))) =
      term (some (some c₁)) + term (some (some c₂)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun t ↦ term (some (some t))) (Finset.mem_univ c₁),
      ← Finset.add_sum_erase (Finset.univ.erase c₁) (fun t ↦ term (some (some t)))
        (Finset.mem_erase.2 ⟨hc.symm, Finset.mem_univ c₂⟩),
      Finset.sum_eq_zero (fun t ht ↦ by
        simp [term, f, hQ_other t (Finset.mem_erase.1 (Finset.mem_erase.1 ht).2).1
          (Finset.mem_erase.1 ht).1]), add_zero]
  have hpS_mul : ∀ t' : Option (Option T), (P.map (Prod.snd ∘ Prod.snd) s).toReal *
      ((P.map Prod.snd (t', s)).toReal / (P.map (Prod.snd ∘ Prod.snd) s).toReal) =
      (P.map Prod.snd (t', s)).toReal := fun t' ↦ by
    by_cases hs0 : P.map (Prod.snd ∘ Prod.snd) s = 0
    · have ht'0 : P.map Prod.snd (t', s) = 0 := le_antisymm (by
        have hle : P.map Prod.snd (t', s) ≤ P.map (Prod.snd ∘ Prod.snd) s := by
          simp only [PMF.map_apply]
          exact Summable.tsum_le_tsum (fun z ↦ by
            by_cases h1 : (t', s) = z.2
            · simp [← h1]
            · simp [h1]) CompleteLattice.summable CompleteLattice.summable
        exact hle.trans_eq hs0) (by positivity)
      simp [hs0, ht'0]
    · exact mul_div_cancel₀ _ (ENNReal.toReal_pos hs0 ((P.map _).apply_ne_top s)).ne'
  rw [hsum_T, singletonMergeCost_def, singletonMergeCost_def, ← hQ₁, ← hQ₂]
  dsimp only [term, f]; simp only [twoMergeMap_some_some, twoMergeMap_some_none, twoMergeMap_none]
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    hpS_mul (some (some c₁)), hpS_mul (some none), hpS_mul (some (some c₂)), hpS_mul none]
  ring

/-- **Base-2 two-singleton symmetric merge cost decomposition**:
$I_{P,2}(X; \ddot{T} \mid S) - I_{P,2}(X; f(\ddot{T}) \mid S) =
\bigl(\sum_{s \in S} P_S(s)(C(\star_1, c_1 \mid s) + C(\star_2, c_2 \mid s))\bigr) / \ln 2$. -/
theorem condMutualInfoRVBase2_sub_twoMergeMap_eq (P : PMF (X × Option (Option T) × S))
    {c₁ c₂ : T} (hc : c₁ ≠ c₂) :
    condMutualInfoRVBase2 Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) P.toMeasure -
      condMutualInfoRVBase2 Prod.fst (twoMergeMap c₁ c₂ ∘ Prod.fst ∘ Prod.snd)
        (Prod.snd ∘ Prod.snd) P.toMeasure =
      (∑ s : S, (P.map (Prod.snd ∘ Prod.snd) s).toReal *
        (singletonMergeCost P (some none) c₁ s + singletonMergeCost P none c₂ s)) /
        Real.log 2 := by
  rw [condMutualInfoRVBase2_def, condMutualInfoRVBase2_def, ← sub_div,
    condMutualInfoRVReal_sub_twoMergeMap_eq P hc]

end TwoMergeMapDecomposition

end TwoSingletonMergeCost

end PaperLib.InformationTheory
end
