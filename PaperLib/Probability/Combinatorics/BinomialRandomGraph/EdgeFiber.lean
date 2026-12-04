module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Distributions.Binomial

import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Disjoint-Edge-Block Conditioning and Exact Binomial Laws in `G(V, p)`

This module develops general disjoint-edge-block independence and conditioning invariance for the
binomial Erdős–Rényi random graph `SimpleGraph.binomialRandomMeasure V p` and `G(V, p)`, exact
binomial counting laws over edge blocks and disjoint two-sided edge cylinders, and canonical edge
partitions (`edgesWithin`, `edgesIncident`, `edgesBetween`).

## Main declarations

- Disjoint-block independence and conditioning:
  `ProbabilityTheory.iIndepFun_inter_setBernoulli`, `ProbabilityTheory.hasLaw_inter_setBernoulli`,
  `ProbabilityTheory.HasLaw.cond_of_indepFun`, `ProbabilityTheory.iIndepFun.cond_of_indepFun`,
  `SimpleGraph.measurable_edgeSet_inter`,
  `SimpleGraph.hasLaw_edgeSet_inter_binomialRandomMeasure`,
  `SimpleGraph.hasLaw_edgeSet_inter_binomialRandom`,
  `SimpleGraph.indepFun_edgeSet_inter_binomialRandomMeasure`,
  `SimpleGraph.indepFun_edgeSet_inter_binomialRandom`,
  `SimpleGraph.iIndepFun_edgeSet_inter_binomialRandomMeasure`,
  `SimpleGraph.iIndepFun_edgeSet_inter_binomialRandom`,
  `SimpleGraph.hasLaw_edgeSet_inter_cond_binomialRandomMeasure`,
  `SimpleGraph.hasLaw_edgeSet_inter_cond_binomialRandom`,
  `SimpleGraph.iIndepFun_edgeSet_inter_cond_binomialRandomMeasure`,
  `SimpleGraph.iIndepFun_edgeSet_inter_cond_binomialRandom`,
  `SimpleGraph.exists_preimage_edgeSet_inter_of_determined`,
  `SimpleGraph.hasLaw_comp_edgeSet_inter_cond_binomialRandom`,
  `SimpleGraph.hasLaw_comp_edgeSet_inter_cond_binomialRandom_of_determined`.
- Exact binomial counting over edge blocks and disjoint cylinders:
  `SimpleGraph.hasLaw_ncard_edgeSet_inter_binomialRandomMeasure`,
  `SimpleGraph.hasLaw_ncard_edgeSet_inter_binomialRandom`,
  `SimpleGraph.hasLaw_ncard_edgeSet_inter_cond_binomialRandomMeasure`,
  `SimpleGraph.hasLaw_ncard_edgeSet_inter_cond_binomialRandom`,
  `SimpleGraph.hasLaw_card_filter_mem_edgeSet_binomialRandom`,
  `SimpleGraph.hasLaw_card_filter_mem_edgeSet_cond_binomialRandom`,
  `SimpleGraph.hasLaw_ncard_filter_cylinder_binomialRandomMeasure`,
  `SimpleGraph.hasLaw_ncard_filter_cylinder_binomialRandom`,
  `SimpleGraph.hasLaw_ncard_filter_cylinder_cond_binomialRandom`.
- Canonical edge blocks and determination lemmas:
  `SimpleGraph.edgesWithin`, `SimpleGraph.edgesWithin_def`, `SimpleGraph.mem_edgesWithin_iff`,
  `SimpleGraph.mk_mem_edgesWithin_iff`,
  `SimpleGraph.edgesIncident`, `SimpleGraph.edgesIncident_def`,
  `SimpleGraph.mem_edgesIncident_iff`, `SimpleGraph.mk_mem_edgesIncident_iff`,
  `SimpleGraph.edgesBetween`, `SimpleGraph.edgesBetween_def`, `SimpleGraph.mem_edgesBetween_iff`,
  `SimpleGraph.mk_mem_edgesBetween_iff`,
  `SimpleGraph.disjoint_edgesIncident_edgesWithin_of_disjoint`,
  `SimpleGraph.disjoint_edgesIncident_edgesWithin_compl`,
  `SimpleGraph.disjoint_edgesIncident_edgesBetween`,
  `SimpleGraph.disjoint_edgesWithin_edgesBetween_left`,
  `SimpleGraph.disjoint_edgesWithin_edgesBetween_right`,
  `SimpleGraph.disjoint_edgesWithin_edgesWithin`,
  `SimpleGraph.adj_eq_of_edgeSet_inter_edgesIncident`,
  `SimpleGraph.neighborFinset_eq_of_edgeSet_inter_edgesIncident`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory

section DisjointBlocks

private lemma setBernoulli_iInter_inter_eq_prod {ι κ : Type*} (u : Set ι) (p : unitInterval)
    {v : κ → Set ι} (hv : Pairwise (Function.onFun Disjoint v))
    (s : Finset κ) (sets : κ → Set (Set ι)) (hsets : ∀ k ∈ s, MeasurableSet (sets k)) :
    setBer(u, p) (⋂ k ∈ s, (fun S : Set ι ↦ S ∩ v k) ⁻¹' sets k) =
      ∏ k ∈ s, setBer(u, p) ((fun S : Set ι ↦ S ∩ v k) ⁻¹' sets k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha]
    let W : Set ι := ⋃ k ∈ t, v k
    have hdisj : Disjoint (v a) W := by
      rw [Set.disjoint_iUnion₂_right]
      intro k hk
      exact hv (fun heq ↦ ha (heq ▸ hk))
    have hind := indepFun_inter_setBernoulli u p hdisj
    have hpre₁ : (fun S : Set ι ↦ S ∩ v a) ⁻¹' sets a =
        (fun S : Set ι ↦ S ∩ v a) ⁻¹' ((fun S : Set ι ↦ S ∩ v a) ⁻¹' sets a) := by
      ext S; simp
    have hpre₂ : (⋂ k ∈ t, (fun S : Set ι ↦ S ∩ v k) ⁻¹' sets k) =
        (fun S : Set ι ↦ S ∩ W) ⁻¹' (⋂ k ∈ t, (fun S : Set ι ↦ S ∩ v k) ⁻¹' sets k) := by
      ext S
      simp only [Set.mem_iInter, Set.mem_preimage]
      refine forall₂_congr fun k hk ↦ ?_
      have hsub : v k ⊆ W := Set.subset_biUnion_of_mem hk
      rw [Set.inter_assoc, Set.inter_eq_right.mpr hsub]
    have hm₁ : MeasurableSet ((fun S : Set ι ↦ S ∩ v a) ⁻¹' sets a) :=
      (measurable_inter_const (v a)) (hsets a (Finset.mem_insert_self a t))
    have hm₂ : MeasurableSet (⋂ k ∈ t, (fun S : Set ι ↦ S ∩ v k) ⁻¹' sets k) :=
      t.measurableSet_biInter fun k hk ↦
        (measurable_inter_const (v k)) (hsets k (Finset.mem_insert_of_mem hk))
    rw [hpre₁, hpre₂, hind.measure_inter_preimage_eq_mul _ _ hm₁ hm₂, ← hpre₁, ← hpre₂,
      ih fun k hk ↦ hsets k (Finset.mem_insert_of_mem hk)]

/-- Any family of restrictions `S ↦ S ∩ v k` onto pairwise disjoint subsets `v k ⊆ ι` is mutually
independent (`iIndepFun`) under `setBer(u, p)`. -/
theorem iIndepFun_inter_setBernoulli {ι κ : Type*} (u : Set ι) (p : unitInterval)
    {v : κ → Set ι} (hv : Pairwise (Function.onFun Disjoint v)) :
    iIndepFun (fun k (S : Set ι) ↦ S ∩ v k) setBer(u, p) :=
  iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s sets hs ↦
    setBernoulli_iInter_inter_eq_prod u p hv s sets hs

/-- Intersecting `setBer(u, p)` with a fixed region `v` has exact law `setBer(u ∩ v, p)`. -/
theorem hasLaw_inter_setBernoulli {ι : Type*} (u v : Set ι) (p : unitInterval) :
    HasLaw (fun S : Set ι ↦ S ∩ v) setBer(u ∩ v, p) setBer(u, p) where
  aemeasurable := (measurable_inter_const v).aemeasurable
  map_eq := map_inter_setBernoulli u v p

/-- Conditioning a probability measure on an event `Y ⁻¹' S` of positive measure preserves the law
of any random variable `X` independent of `Y`. -/
theorem HasLaw.cond_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β} {X : Ω → α}
    {μ : Measure α} (hY : Measurable Y) (hind : IndepFun Y X P) {S : Set β}
    (hS : MeasurableSet S) (hpos : P (Y ⁻¹' S) ≠ 0) (hX : HasLaw X μ P) :
    HasLaw X μ P[|Y ⁻¹' S] where
  aemeasurable := hX.aemeasurable.mono_ac cond_absolutelyContinuous
  map_eq := by
    ext T hT
    rw [Measure.map_apply_of_aemeasurable
        (hX.aemeasurable.mono_ac cond_absolutelyContinuous) hT,
      cond_apply (hY hS),
      hind.measure_inter_preimage_eq_mul S T hS hT,
      ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top P _), one_mul,
      ← Measure.map_apply_of_aemeasurable hX.aemeasurable hT, hX.map_eq]

/-- Conditioning a probability measure on an event `Y ⁻¹' S` of positive measure preserves mutual
independence of a family `X : κ → Ω → α` jointly independent of `Y`. -/
theorem iIndepFun.cond_of_indepFun {Ω κ α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → β}
    {X : κ → Ω → α} (hY : Measurable Y) (hX : ∀ k, Measurable (X k))
    (hXi : iIndepFun X P) (hind : IndepFun Y (fun ω k ↦ X k ω) P)
    {S : Set β} (hS : MeasurableSet S) (hpos : P (Y ⁻¹' S) ≠ 0) :
    iIndepFun X P[|Y ⁻¹' S] := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hs
  have hm_pi : MeasurableSet (Set.pi (s : Set κ) sets) :=
    MeasurableSet.pi s.countable_toSet fun k hk ↦ hs k hk
  have hpi : (⋂ k ∈ s, X k ⁻¹' sets k) = (fun ω k ↦ X k ω) ⁻¹' Set.pi (s : Set κ) sets := by
    ext ω; simp
  have hsing (k : κ) (hk : k ∈ s) :
      P[|Y ⁻¹' S] (X k ⁻¹' sets k) = P (X k ⁻¹' sets k) := by
    have hind_k : IndepFun Y (X k) P :=
      hind.comp measurable_id (measurable_pi_apply k)
    have hlaw_k : HasLaw (X k) (P.map (X k)) P := ⟨(hX k).aemeasurable, rfl⟩
    have hcond_k := hlaw_k.cond_of_indepFun hY hind_k hS hpos
    rw [← Measure.map_apply (hX k) (hs k hk), hcond_k.map_eq,
      Measure.map_apply (hX k) (hs k hk)]
  rw [cond_apply (hY hS), hpi, hind.measure_inter_preimage_eq_mul S _ hS hm_pi,
    ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top P _), one_mul, ← hpi,
    hXi.measure_inter_preimage_eq_mul s hs]
  exact Finset.prod_congr rfl fun k hk ↦ (hsing k hk).symm

end DisjointBlocks

end ProbabilityTheory

namespace SimpleGraph

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Disjoint Edge-Block Independence and Conditioning in `G(V, p)` -/

section EdgeBlockConditioning

/-- Restricting `G.edgeSet` to a fixed subset `E : Set (Sym2 V)` is measurable for arbitrary `V`. -/
theorem measurable_edgeSet_inter {V : Type*} (E : Set (Sym2 V)) :
    Measurable (fun G : SimpleGraph V ↦ G.edgeSet ∩ E) :=
  (measurable_inter_const E).comp measurable_edgeSet

private lemma edgeSet_inter_comp_fromEdgeSet {V : Type*} (E : Set (Sym2 V)) :
    (fun G : SimpleGraph V ↦ G.edgeSet ∩ E) ∘ fromEdgeSet =
      fun S : Set (Sym2 V) ↦ S ∩ (Sym2.diagSetᶜ ∩ E) := by
  ext S e
  simp [edgeSet_fromEdgeSet, Set.sdiff_eq, Set.inter_assoc]

/-- Under `binomialRandomMeasure V p`, restricting `G.edgeSet` to `E : Set (Sym2 V)` has exact law
`setBer(Sym2.diagSetᶜ ∩ E, p)`. -/
theorem hasLaw_edgeSet_inter_binomialRandomMeasure (V : Type*) (p : unitInterval)
    (E : Set (Sym2 V)) :
    HasLaw (fun G : SimpleGraph V ↦ G.edgeSet ∩ E)
      setBer(Sym2.diagSetᶜ ∩ E, p) (binomialRandomMeasure V p) where
  aemeasurable := (measurable_edgeSet_inter E).aemeasurable
  map_eq := by
    rw [binomialRandomMeasure_def,
      Measure.map_map (measurable_edgeSet_inter E) measurable_fromEdgeSet,
      edgeSet_inter_comp_fromEdgeSet]
    convert map_inter_setBernoulli (Sym2.diagSetᶜ) (Sym2.diagSetᶜ ∩ E) p using 2
    ext e; simp

/-- Under `G(V, p)` on countable `V`, restricting `G.edgeSet` to `E : Set (Sym2 V)` has exact law
`setBer(Sym2.diagSetᶜ ∩ E, p)`. -/
theorem hasLaw_edgeSet_inter_binomialRandom (V : Type*) [Countable V] (p : unitInterval)
    (E : Set (Sym2 V)) :
    HasLaw (fun G : SimpleGraph V ↦ G.edgeSet ∩ E) setBer(Sym2.diagSetᶜ ∩ E, p) G(V, p) := by
  rw [← binomialRandomMeasure_eq_binomialRandom]
  exact hasLaw_edgeSet_inter_binomialRandomMeasure V p E

/-- Under `binomialRandomMeasure V p`, edge restrictions onto disjoint regions `E₁, E₂` are
independent (`IndepFun`). -/
theorem indepFun_edgeSet_inter_binomialRandomMeasure {V : Type*} (p : unitInterval)
    {E₁ E₂ : Set (Sym2 V)} (hdisj : Disjoint E₁ E₂) :
    IndepFun (fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁)
      (fun G : SimpleGraph V ↦ G.edgeSet ∩ E₂) (binomialRandomMeasure V p) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hind := indepFun_inter_setBernoulli (Sym2.diagSetᶜ) p
    (v₁ := Sym2.diagSetᶜ ∩ E₁) (v₂ := Sym2.diagSetᶜ ∩ E₂)
    (hdisj.mono Set.inter_subset_right Set.inter_subset_right)
  rw [binomialRandomMeasure_apply p ((measurable_edgeSet_inter E₁ hs).inter
      (measurable_edgeSet_inter E₂ ht)),
    binomialRandomMeasure_apply p (measurable_edgeSet_inter E₁ hs),
    binomialRandomMeasure_apply p (measurable_edgeSet_inter E₂ ht)]
  have hpre (E : Set (Sym2 V)) (u : Set (Set (Sym2 V))) :
      fromEdgeSet ⁻¹' ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E) ⁻¹' u) =
        (fun S : Set (Sym2 V) ↦ S ∩ (Sym2.diagSetᶜ ∩ E)) ⁻¹' u := by
    ext S; simp [edgeSet_fromEdgeSet, Set.sdiff_eq, Set.inter_assoc]
  rw [Set.preimage_inter, hpre E₁ s, hpre E₂ t]
  exact hind.measure_inter_preimage_eq_mul s t hs ht

/-- Under `G(V, p)` on countable `V`, edge restrictions onto disjoint regions `E₁, E₂` are
independent (`IndepFun`). -/
theorem indepFun_edgeSet_inter_binomialRandom {V : Type*} [Countable V] (p : unitInterval)
    {E₁ E₂ : Set (Sym2 V)} (hdisj : Disjoint E₁ E₂) :
    IndepFun (fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁)
      (fun G : SimpleGraph V ↦ G.edgeSet ∩ E₂) G(V, p) := by
  rw [← binomialRandomMeasure_eq_binomialRandom]
  exact indepFun_edgeSet_inter_binomialRandomMeasure p hdisj

/-- Under `binomialRandomMeasure V p`, edge restrictions onto pairwise disjoint regions `E k` are
mutually independent (`iIndepFun`). -/
theorem iIndepFun_edgeSet_inter_binomialRandomMeasure {V κ : Type*} (p : unitInterval)
    {E : κ → Set (Sym2 V)} (hdisj : Pairwise (Function.onFun Disjoint E)) :
    iIndepFun (fun k (G : SimpleGraph V) ↦ G.edgeSet ∩ E k) (binomialRandomMeasure V p) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hs
  have hdisj' : Pairwise (Function.onFun Disjoint fun k ↦ Sym2.diagSetᶜ ∩ E k) :=
    fun i j hij ↦ (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hind := iIndepFun_inter_setBernoulli (Sym2.diagSetᶜ) p hdisj'
  have hm : MeasurableSet (⋂ k ∈ s, (fun G : SimpleGraph V ↦ G.edgeSet ∩ E k) ⁻¹' sets k) :=
    s.measurableSet_biInter fun k hk ↦ measurable_edgeSet_inter (E k) (hs k hk)
  rw [binomialRandomMeasure_apply p hm]
  have hpre (k : κ) :
      fromEdgeSet ⁻¹' ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E k) ⁻¹' sets k) =
        (fun S : Set (Sym2 V) ↦ S ∩ (Sym2.diagSetᶜ ∩ E k)) ⁻¹' sets k := by
    ext S; simp [edgeSet_fromEdgeSet, Set.sdiff_eq, Set.inter_assoc]
  rw [Set.preimage_iInter₂]
  simp_rw [hpre]
  rw [hind.measure_inter_preimage_eq_mul s hs]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [binomialRandomMeasure_apply p (measurable_edgeSet_inter (E k) (hs k hk)), hpre k]

/-- Under `G(V, p)` on countable `V`, edge restrictions onto pairwise disjoint regions `E k` are
mutually independent (`iIndepFun`). -/
theorem iIndepFun_edgeSet_inter_binomialRandom {V κ : Type*} [Countable V] (p : unitInterval)
    {E : κ → Set (Sym2 V)} (hdisj : Pairwise (Function.onFun Disjoint E)) :
    iIndepFun (fun k (G : SimpleGraph V) ↦ G.edgeSet ∩ E k) G(V, p) := by
  rw [← binomialRandomMeasure_eq_binomialRandom]
  exact iIndepFun_edgeSet_inter_binomialRandomMeasure p hdisj

private lemma indepFun_edgeSet_inter_fun_binomialRandomMeasure {V κ : Type*} (p : unitInterval)
    {E₁ : Set (Sym2 V)} {E₂ : κ → Set (Sym2 V)} (hdisj : ∀ k, Disjoint E₁ (E₂ k)) :
    IndepFun (fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁)
      (fun G k ↦ G.edgeSet ∩ E₂ k) (binomialRandomMeasure V p) := by
  let U : Set (Sym2 V) := ⋃ k, E₂ k
  have hU : Disjoint E₁ U := Set.disjoint_iUnion_right.mpr hdisj
  have hind := indepFun_edgeSet_inter_binomialRandomMeasure (V := V) p hU
  have hmeas : Measurable (fun (T : Set (Sym2 V)) (k : κ) ↦ T ∩ E₂ k) :=
    measurable_pi_iff.mpr fun k ↦ measurable_inter_const (E₂ k)
  have hcomp : (fun (G : SimpleGraph V) k ↦ G.edgeSet ∩ E₂ k) =
      (fun (T : Set (Sym2 V)) k ↦ T ∩ E₂ k) ∘ (fun G ↦ G.edgeSet ∩ U) := by
    ext G k e
    simp only [Function.comp_apply, Set.mem_inter_iff, Set.mem_iUnion, U]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, ⟨k, h2⟩⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [hcomp]
  exact hind.comp measurable_id hmeas

/-- **Conditioning invariance for single edge blocks (`binomialRandomMeasure`)**: conditioning on
any event `A = (fun G ↦ G.edgeSet ∩ E₁) ⁻¹' S` of positive measure preserves the law
`setBer(Sym2.diagSetᶜ ∩ E₂, p)` of `G ↦ G.edgeSet ∩ E₂` whenever `Disjoint E₁ E₂`. -/
theorem hasLaw_edgeSet_inter_cond_binomialRandomMeasure {V : Type*} (p : unitInterval)
    {E₁ E₂ : Set (Sym2 V)} (hdisj : Disjoint E₁ E₂) {S : Set (Set (Sym2 V))}
    (hS : MeasurableSet S)
    (hpos : binomialRandomMeasure V p ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ G.edgeSet ∩ E₂) setBer(Sym2.diagSetᶜ ∩ E₂, p)
      ((binomialRandomMeasure V p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S]) :=
  (hasLaw_edgeSet_inter_binomialRandomMeasure V p E₂).cond_of_indepFun
    (measurable_edgeSet_inter E₁) (indepFun_edgeSet_inter_binomialRandomMeasure p hdisj) hS hpos

/-- **Conditioning invariance for single edge blocks (`G(V, p)`)**: conditioning on any event
`A = (fun G ↦ G.edgeSet ∩ E₁) ⁻¹' S` of positive measure preserves the law
`setBer(Sym2.diagSetᶜ ∩ E₂, p)` of `G ↦ G.edgeSet ∩ E₂` whenever `Disjoint E₁ E₂`. -/
theorem hasLaw_edgeSet_inter_cond_binomialRandom {V : Type*} [Countable V] (p : unitInterval)
    {E₁ E₂ : Set (Sym2 V)} (hdisj : Disjoint E₁ E₂) {S : Set (Set (Sym2 V))}
    (hS : MeasurableSet S)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ G.edgeSet ∩ E₂) setBer(Sym2.diagSetᶜ ∩ E₂, p)
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S]) := by
  rw [← binomialRandomMeasure_eq_binomialRandom] at hpos ⊢
  exact hasLaw_edgeSet_inter_cond_binomialRandomMeasure p hdisj hS hpos

/-- **Conditioning invariance for families of edge blocks (`binomialRandomMeasure`)**: conditioning
on an `E₁`-determined event of positive measure preserves mutual independence of edge restrictions
onto pairwise disjoint regions `E k` disjoint from `E₁`. -/
theorem iIndepFun_edgeSet_inter_cond_binomialRandomMeasure {V κ : Type*} (p : unitInterval)
    {E₁ : Set (Sym2 V)} {E : κ → Set (Sym2 V)}
    (hdisjE : ∀ k, Disjoint E₁ (E k)) (hdisj : Pairwise (Function.onFun Disjoint E))
    {S : Set (Set (Sym2 V))} (hS : MeasurableSet S)
    (hpos : binomialRandomMeasure V p ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S) ≠ 0) :
    iIndepFun (fun k (G : SimpleGraph V) ↦ G.edgeSet ∩ E k)
      ((binomialRandomMeasure V p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S]) :=
  (iIndepFun_edgeSet_inter_binomialRandomMeasure p hdisj).cond_of_indepFun
    (measurable_edgeSet_inter E₁) (fun k ↦ measurable_edgeSet_inter (E k))
    (indepFun_edgeSet_inter_fun_binomialRandomMeasure p hdisjE) hS hpos

/-- **Conditioning invariance for families of edge blocks (`G(V, p)`)**: conditioning on an
`E₁`-determined event of positive measure preserves mutual independence of edge restrictions onto
pairwise disjoint regions `E k` disjoint from `E₁`. -/
theorem iIndepFun_edgeSet_inter_cond_binomialRandom {V κ : Type*} [Countable V] (p : unitInterval)
    {E₁ : Set (Sym2 V)} {E : κ → Set (Sym2 V)}
    (hdisjE : ∀ k, Disjoint E₁ (E k)) (hdisj : Pairwise (Function.onFun Disjoint E))
    {S : Set (Set (Sym2 V))} (hS : MeasurableSet S)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S) ≠ 0) :
    iIndepFun (fun k (G : SimpleGraph V) ↦ G.edgeSet ∩ E k)
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S]) := by
  rw [← binomialRandomMeasure_eq_binomialRandom] at hpos ⊢
  exact iIndepFun_edgeSet_inter_cond_binomialRandomMeasure p hdisjE hdisj hS hpos

/-- On a finite vertex type `V`, any event `A : Set (SimpleGraph V)` determined purely by
`G.edgeSet ∩ E₁` is a measurable preimage `(fun G ↦ G.edgeSet ∩ E₁) ⁻¹' S`. -/
theorem exists_preimage_edgeSet_inter_of_determined {V : Type*} [Finite V]
    {E₁ : Set (Sym2 V)} {A : Set (SimpleGraph V)}
    (hA : ∀ G₁ G₂ : SimpleGraph V, G₁.edgeSet ∩ E₁ = G₂.edgeSet ∩ E₁ → (G₁ ∈ A ↔ G₂ ∈ A)) :
    ∃ S : Set (Set (Sym2 V)),
      MeasurableSet S ∧ A = (fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S := by
  classical
  refine ⟨(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) '' A, (Set.toFinite _).measurableSet, ?_⟩
  ext G
  simp only [Set.mem_preimage, Set.mem_image]
  exact ⟨fun hG ↦ ⟨G, hG, rfl⟩, fun ⟨G', hG', hEq⟩ ↦ (hA G' G hEq).mp hG'⟩

/-- Conditioning on an `E₁`-measurable positive-probability event preserves the law of any
measurable observable depending only on `G.edgeSet ∩ E₂` when `Disjoint E₁ E₂`. -/
theorem hasLaw_comp_edgeSet_inter_cond_binomialRandom {V α : Type*} [Countable V]
    [MeasurableSpace α] (p : unitInterval) {E₁ E₂ : Set (Sym2 V)} (hdisj : Disjoint E₁ E₂)
    {f : Set (Sym2 V) → α} (hf : Measurable f) {μ : Measure α}
    (hlaw : HasLaw (fun G : SimpleGraph V ↦ f (G.edgeSet ∩ E₂)) μ G(V, p))
    {S : Set (Set (Sym2 V))} (hS : MeasurableSet S)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ f (G.edgeSet ∩ E₂)) μ
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S]) := by
  refine ⟨hlaw.aemeasurable.mono_ac cond_absolutelyContinuous, ?_⟩
  have hcond := hasLaw_edgeSet_inter_cond_binomialRandom p hdisj hS hpos
  have huncond := hasLaw_edgeSet_inter_binomialRandom V p E₂
  have hcomp : (fun G : SimpleGraph V ↦ f (G.edgeSet ∩ E₂)) =
      f ∘ (fun G : SimpleGraph V ↦ G.edgeSet ∩ E₂) := rfl
  rw [hcomp, ← Measure.map_map hf (measurable_edgeSet_inter E₂), hcond.map_eq, ← huncond.map_eq,
    Measure.map_map hf (measurable_edgeSet_inter E₂), ← hcomp, hlaw.map_eq]

/-- Finite-vertex extensional conditioning invariance: if `A : Set (SimpleGraph V)` is determined
by `G.edgeSet ∩ E₁`, has positive probability under `G(V, p)`, and `Disjoint E₁ E₂`, then
conditioning on `A` preserves the law of any measurable function of `G.edgeSet ∩ E₂`. -/
theorem hasLaw_comp_edgeSet_inter_cond_binomialRandom_of_determined {V α : Type*} [Finite V]
    [MeasurableSpace α] (p : unitInterval) {E₁ E₂ : Set (Sym2 V)} (hdisj : Disjoint E₁ E₂)
    {f : Set (Sym2 V) → α} (hf : Measurable f) {μ : Measure α}
    (hlaw : HasLaw (fun G : SimpleGraph V ↦ f (G.edgeSet ∩ E₂)) μ G(V, p))
    {A : Set (SimpleGraph V)}
    (hA : ∀ G₁ G₂ : SimpleGraph V, G₁.edgeSet ∩ E₁ = G₂.edgeSet ∩ E₁ → (G₁ ∈ A ↔ G₂ ∈ A))
    (hpos : G(V, p) A ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ f (G.edgeSet ∩ E₂)) μ (G(V, p)[|A]) := by
  obtain ⟨S, hS, rfl⟩ := exists_preimage_edgeSet_inter_of_determined hA
  exact hasLaw_comp_edgeSet_inter_cond_binomialRandom p hdisj hf hlaw hS hpos

end EdgeBlockConditioning

/-! ### 2. Exact Binomial Laws on Edge Blocks and Disjoint Two-Sided Cylinders -/

section ExactEdgeBinomialLaws

private lemma hasLaw_bernoulli_of_hasLaw_setBernoulli {V : Type*} {P : Measure (SimpleGraph V)}
    {u : Set (Sym2 V)} (p : unitInterval)
    (hlaw : HasLaw (fun G : SimpleGraph V ↦ G.edgeSet ∩ u) setBer(u, p) P)
    {e : Sym2 V} (he : e ∈ u) :
    HasLaw (fun G : SimpleGraph V ↦ by classical exact if e ∈ G.edgeSet ∩ u then (1 : ℕ) else 0)
      Ber((1 : ℕ), 0, p) P := by
  classical
  let f : Set (Sym2 V) → ℕ := fun S ↦ if e ∈ S then 1 else 0
  have hf : Measurable f :=
    Measurable.ite (measurableSet_mem e) measurable_const measurable_const
  have hf_law : HasLaw f Ber((1 : ℕ), 0, p) setBer(u, p) := by
    refine ⟨hf.aemeasurable, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
    rw [measureReal_def, Measure.map_apply hf (measurableSet_singleton k), ← measureReal_def,
      ← binomial_one_eq_bernoulliMeasure, binomial_real_singleton]
    rcases k with _ | _ | k
    · have hpre : f ⁻¹' {0} =
          {S : Set (Sym2 V) | Disjoint (({e} : Finset (Sym2 V)) : Set (Sym2 V)) S} := by
        ext S; simp [f]
      rw [hpre, setBernoulli_real_disjoint_finset p (by simpa using he)]
      simp
    · have hpre : f ⁻¹' {1} =
          {S : Set (Sym2 V) | (({e} : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ S} := by
        ext S; simp [f]
      rw [hpre, setBernoulli_real_subset_finset p (by simpa using he)]
      simp
    · have hpre : f ⁻¹' {k + 2} = ∅ := by
        ext S
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, f]
        split_ifs <;> simp
      rw [hpre, measureReal_empty, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  simpa [Function.comp_def, f] using hf_law.comp hlaw

private lemma hasLaw_ncard_edgeSet_inter_of_indep {V : Type*} {P : Measure (SimpleGraph V)}
    (p : unitInterval) {T : Finset (Sym2 V)}
    (hind : iIndepFun (fun (e : T) (G : SimpleGraph V) ↦ G.edgeSet ∩ ({e.1} : Set (Sym2 V))) P)
    (hlaw : ∀ e : T, HasLaw (fun G : SimpleGraph V ↦ G.edgeSet ∩ ({e.1} : Set (Sym2 V)))
      setBer(({e.1} : Set (Sym2 V)), p) P) :
    HasLaw (fun G : SimpleGraph V ↦ (G.edgeSet ∩ (T : Set (Sym2 V))).ncard) Bin(#T, p) P := by
  classical
  let f : T → Set (Sym2 V) → ℕ := fun e S ↦ if e.1 ∈ S then 1 else 0
  have hf (e : T) : Measurable (f e) :=
    Measurable.ite (measurableSet_mem e.1) measurable_const measurable_const
  have hind' : iIndepFun (fun (e : T) (G : SimpleGraph V) ↦
      f e (G.edgeSet ∩ ({e.1} : Set (Sym2 V)))) P :=
    hind.comp f hf
  have hber (e : T) :
      HasLaw (fun G : SimpleGraph V ↦ f e (G.edgeSet ∩ ({e.1} : Set (Sym2 V))))
        Ber((1 : ℕ), 0, p) P := by
    simpa [f] using hasLaw_bernoulli_of_hasLaw_setBernoulli p (hlaw e) (Set.mem_singleton e.1)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind' hber
  have heq : (fun G : SimpleGraph V ↦ ∑ e : T, f e (G.edgeSet ∩ ({e.1} : Set (Sym2 V)))) =
      fun G ↦ (G.edgeSet ∩ (T : Set (Sym2 V))).ncard := by
    funext G
    have hset : G.edgeSet ∩ (T : Set (Sym2 V)) =
        ((T.filter (· ∈ G.edgeSet) : Finset (Sym2 V)) : Set (Sym2 V)) := by
      ext x; simp [and_comm]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter,
      ← Finset.sum_coe_sort T (fun e ↦ if e ∈ G.edgeSet then 1 else 0)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [f]
  have hcard : Fintype.card T = #T := Fintype.card_coe T
  rw [hcard] at hsum
  rwa [← heq]

/-- For any finite set `T : Finset (Sym2 V)` of non-diagonal edges, the number of edges of
`G ~ binomialRandomMeasure V p` lying in `T` has exact law `Bin(#T, p)`. -/
theorem hasLaw_ncard_edgeSet_inter_binomialRandomMeasure {V : Type*} (p : unitInterval)
    {T : Finset (Sym2 V)} (hT : ∀ e ∈ T, ¬ e.IsDiag) :
    HasLaw (fun G : SimpleGraph V ↦ (G.edgeSet ∩ (T : Set (Sym2 V))).ncard)
      Bin(#T, p) (binomialRandomMeasure V p) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun e : T ↦ ({e.1} : Set (Sym2 V))) := by
    intro a b hab
    simp [Function.onFun, Subtype.coe_ne_coe.mpr hab]
  refine hasLaw_ncard_edgeSet_inter_of_indep p
    (iIndepFun_edgeSet_inter_binomialRandomMeasure p hdisj) fun e ↦ ?_
  have he := hasLaw_edgeSet_inter_binomialRandomMeasure V p ({e.1} : Set (Sym2 V))
  rwa [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (hT e.1 e.2))] at he

/-- For any finite set `T : Finset (Sym2 V)` of non-diagonal edges on countable `V`, the number of
edges of `G ~ G(V, p)` lying in `T` has exact law `Bin(#T, p)`. -/
theorem hasLaw_ncard_edgeSet_inter_binomialRandom {V : Type*} [Countable V] (p : unitInterval)
    {T : Finset (Sym2 V)} (hT : ∀ e ∈ T, ¬ e.IsDiag) :
    HasLaw (fun G : SimpleGraph V ↦ (G.edgeSet ∩ (T : Set (Sym2 V))).ncard) Bin(#T, p) G(V, p) := by
  rw [← binomialRandomMeasure_eq_binomialRandom]
  exact hasLaw_ncard_edgeSet_inter_binomialRandomMeasure p hT

/-- Conditioning `binomialRandomMeasure V p` on an `E₁`-determined positive-probability event
preserves the exact `Bin(#T, p)` law of `(G.edgeSet ∩ T).ncard` whenever `Disjoint ↑T E₁` and all
edges in `T` are non-diagonal. -/
theorem hasLaw_ncard_edgeSet_inter_cond_binomialRandomMeasure {V : Type*} (p : unitInterval)
    {E₁ : Set (Sym2 V)} {T : Finset (Sym2 V)} (hT : ∀ e ∈ T, ¬ e.IsDiag)
    (hdisjT : Disjoint (T : Set (Sym2 V)) E₁) {S : Set (Set (Sym2 V))} (hS : MeasurableSet S)
    (hpos : binomialRandomMeasure V p ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ (G.edgeSet ∩ (T : Set (Sym2 V))).ncard) Bin(#T, p)
      ((binomialRandomMeasure V p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S]) := by
  have _ : IsProbabilityMeasure
      ((binomialRandomMeasure V p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S]) :=
    cond_isProbabilityMeasure hpos
  have hdisj : Pairwise (Function.onFun Disjoint fun e : T ↦ ({e.1} : Set (Sym2 V))) := by
    intro a b hab
    simp [Function.onFun, Subtype.coe_ne_coe.mpr hab]
  have hdisjE : ∀ e : T, Disjoint E₁ ({e.1} : Set (Sym2 V)) := fun e ↦
    hdisjT.symm.mono_right (Set.singleton_subset_iff.mpr e.2)
  refine hasLaw_ncard_edgeSet_inter_of_indep p
    (iIndepFun_edgeSet_inter_cond_binomialRandomMeasure p hdisjE hdisj hS hpos) fun e ↦ ?_
  have he := hasLaw_edgeSet_inter_cond_binomialRandomMeasure p (hdisjE e) hS hpos
  rwa [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (hT e.1 e.2))] at he

/-- Conditioning `G(V, p)` on an `E₁`-determined positive-probability event preserves the exact
`Bin(#T, p)` law of `(G.edgeSet ∩ T).ncard` whenever `Disjoint ↑T E₁` and all edges in `T` are
non-diagonal. -/
theorem hasLaw_ncard_edgeSet_inter_cond_binomialRandom {V : Type*} [Countable V] (p : unitInterval)
    {E₁ : Set (Sym2 V)} {T : Finset (Sym2 V)} (hT : ∀ e ∈ T, ¬ e.IsDiag)
    (hdisjT : Disjoint (T : Set (Sym2 V)) E₁) {S : Set (Set (Sym2 V))} (hS : MeasurableSet S)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ (G.edgeSet ∩ (T : Set (Sym2 V))).ncard) Bin(#T, p)
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S]) := by
  rw [← binomialRandomMeasure_eq_binomialRandom] at hpos ⊢
  exact hasLaw_ncard_edgeSet_inter_cond_binomialRandomMeasure p hT hdisjT hS hpos

/-- Classical decidability of adjacency on `SimpleGraph V`. -/
noncomputable local instance instDecidableRelEdgeFiber {V : Type*} (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel G.Adj

private lemma card_filter_mem_edgeSet_eq {V : Type*} (T : Finset (Sym2 V)) (G : SimpleGraph V) :
    #(T.filter fun e ↦ e ∈ G.edgeSet) = (G.edgeSet ∩ (T : Set (Sym2 V))).ncard := by
  have hset : G.edgeSet ∩ (T : Set (Sym2 V)) =
      ((T.filter fun e ↦ e ∈ G.edgeSet : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext e; simp [and_comm]
  rw [hset, Set.ncard_coe_finset]

/-- Finset-filter version of `hasLaw_ncard_edgeSet_inter_binomialRandom` on countable `V`. -/
theorem hasLaw_card_filter_mem_edgeSet_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) {T : Finset (Sym2 V)} (hT : ∀ e ∈ T, ¬ e.IsDiag) :
    HasLaw (fun G : SimpleGraph V ↦ #(T.filter fun e ↦ e ∈ G.edgeSet)) Bin(#T, p) G(V, p) := by
  simp_rw [card_filter_mem_edgeSet_eq]
  exact hasLaw_ncard_edgeSet_inter_binomialRandom p hT

/-- Conditioned finset-filter version of `hasLaw_ncard_edgeSet_inter_cond_binomialRandom`. -/
theorem hasLaw_card_filter_mem_edgeSet_cond_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) {E₁ : Set (Sym2 V)} {T : Finset (Sym2 V)} (hT : ∀ e ∈ T, ¬ e.IsDiag)
    (hdisjT : Disjoint (T : Set (Sym2 V)) E₁) {S : Set (Set (Sym2 V))} (hS : MeasurableSet S)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ #(T.filter fun e ↦ e ∈ G.edgeSet)) Bin(#T, p)
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' S]) := by
  simp_rw [card_filter_mem_edgeSet_eq]
  exact hasLaw_ncard_edgeSet_inter_cond_binomialRandom p hT hdisjT hS hpos

private lemma hasLaw_bernoulli_cylinder_of_hasLaw_setBernoulli {V : Type*}
    {P : Measure (SimpleGraph V)} (p : unitInterval) {B C : Finset (Sym2 V)} {b c : ℕ}
    (hBC : Disjoint B C) (hb : #B = b) (hc : #C = c)
    (hlaw : HasLaw (fun G : SimpleGraph V ↦
        G.edgeSet ∩ ((B : Set (Sym2 V)) ∪ (C : Set (Sym2 V))))
      setBer(((B : Set (Sym2 V)) ∪ (C : Set (Sym2 V))), p) P) :
    HasLaw (fun G : SimpleGraph V ↦ by
      classical
      exact if (B : Set (Sym2 V)) ⊆ G.edgeSet ∩ ((B : Set (Sym2 V)) ∪ (C : Set (Sym2 V))) ∧
          Disjoint (C : Set (Sym2 V))
            (G.edgeSet ∩ ((B : Set (Sym2 V)) ∪ (C : Set (Sym2 V))))
      then (1 : ℕ) else 0) Ber((1 : ℕ), 0, p ^ b * (σ p) ^ c) P := by
  classical
  let U : Set (Sym2 V) := (B : Set (Sym2 V)) ∪ (C : Set (Sym2 V))
  let f : Set (Sym2 V) → ℕ := fun T ↦
    if (B : Set (Sym2 V)) ⊆ T ∧ Disjoint (C : Set (Sym2 V)) T then 1 else 0
  have hf : Measurable f :=
    Measurable.ite ((measurableSet_subset_finset B).inter (measurableSet_disjoint_finset C))
      measurable_const measurable_const
  have hBu : (B : Set (Sym2 V)) ⊆ U := Set.subset_union_left
  have hCu : (C : Set (Sym2 V)) ⊆ U := Set.subset_union_right
  let q : unitInterval := p ^ b * (σ p) ^ c
  have hf_law : HasLaw f Ber((1 : ℕ), 0, q) setBer(U, p) := by
    refine ⟨hf.aemeasurable, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
    rw [measureReal_def, Measure.map_apply hf (measurableSet_singleton k), ← measureReal_def,
      ← binomial_one_eq_bernoulliMeasure, binomial_real_singleton]
    rcases k with _ | _ | k
    · have hpre : f ⁻¹' {0} =
          ({T : Set (Sym2 V) | (B : Set (Sym2 V)) ⊆ T ∧ Disjoint (C : Set (Sym2 V)) T})ᶜ := by
        ext T; simp [f]
      have hm : MeasurableSet
          {T : Set (Sym2 V) | (B : Set (Sym2 V)) ⊆ T ∧ Disjoint (C : Set (Sym2 V)) T} :=
        (measurableSet_subset_finset B).inter (measurableSet_disjoint_finset C)
      rw [hpre, probReal_compl_eq_one_sub hm,
        setBernoulli_real_subset_inter_disjoint_finset p hBu hCu hBC, hb, hc]
      simp [q]
    · have hpre : f ⁻¹' {1} =
          {T : Set (Sym2 V) | (B : Set (Sym2 V)) ⊆ T ∧ Disjoint (C : Set (Sym2 V)) T} := by
        ext T; simp [f]
      rw [hpre, setBernoulli_real_subset_inter_disjoint_finset p hBu hCu hBC, hb, hc]
      simp [q]
    · have hpre : f ⁻¹' {k + 2} = ∅ := by
        ext T
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, f]
        split_ifs <;> simp
      rw [hpre, measureReal_empty, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  simpa [Function.comp_def, f, U] using hf_law.comp hlaw

private lemma hasLaw_ncard_filter_cylinder_of_indep {V α : Type*}
    {P : Measure (SimpleGraph V)}
    (p : unitInterval) (S : Finset α) (B C : α → Finset (Sym2 V)) (b c : ℕ)
    (hBC : ∀ a ∈ S, Disjoint (B a) (C a))
    (hcard : ∀ a ∈ S, #(B a) = b ∧ #(C a) = c)
    (hind : iIndepFun (fun (a : S) (G : SimpleGraph V) ↦
      G.edgeSet ∩ ((B a.1 : Set (Sym2 V)) ∪ (C a.1 : Set (Sym2 V)))) P)
    (hlaw : ∀ a : S, HasLaw (fun G : SimpleGraph V ↦
        G.edgeSet ∩ ((B a.1 : Set (Sym2 V)) ∪ (C a.1 : Set (Sym2 V))))
      setBer(((B a.1 : Set (Sym2 V)) ∪ (C a.1 : Set (Sym2 V))), p) P) :
    HasLaw (fun G : SimpleGraph V ↦
      ({a ∈ (S : Set α) |
        (B a : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (C a : Set (Sym2 V)) G.edgeSet}).ncard)
      Bin(#S, p ^ b * (σ p) ^ c) P := by
  classical
  let f : S → Set (Sym2 V) → ℕ := fun a T ↦
    if (B a.1 : Set (Sym2 V)) ⊆ T ∧ Disjoint (C a.1 : Set (Sym2 V)) T then 1 else 0
  have hf (a : S) : Measurable (f a) :=
    Measurable.ite ((measurableSet_subset_finset (B a.1)).inter
      (measurableSet_disjoint_finset (C a.1))) measurable_const measurable_const
  have hind' : iIndepFun (fun (a : S) (G : SimpleGraph V) ↦
      f a (G.edgeSet ∩ ((B a.1 : Set (Sym2 V)) ∪ (C a.1 : Set (Sym2 V))))) P :=
    hind.comp f hf
  have hber (a : S) :
      HasLaw (fun G : SimpleGraph V ↦
        f a (G.edgeSet ∩ ((B a.1 : Set (Sym2 V)) ∪ (C a.1 : Set (Sym2 V)))))
        Ber((1 : ℕ), 0, p ^ b * (σ p) ^ c) P := by
    simpa [f] using hasLaw_bernoulli_cylinder_of_hasLaw_setBernoulli p (hBC a.1 a.2)
      (hcard a.1 a.2).1 (hcard a.1 a.2).2 (hlaw a)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind' hber
  have heq : (fun G : SimpleGraph V ↦
      ∑ a : S, f a (G.edgeSet ∩ ((B a.1 : Set (Sym2 V)) ∪ (C a.1 : Set (Sym2 V))))) =
      fun G ↦ ({a ∈ (S : Set α) |
        (B a : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (C a : Set (Sym2 V)) G.edgeSet}).ncard := by
    funext G
    let F := S.filter fun a ↦
      (B a : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (C a : Set (Sym2 V)) G.edgeSet
    have hset : {a ∈ (S : Set α) |
        (B a : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (C a : Set (Sym2 V)) G.edgeSet} =
        (F : Set α) := by
      ext a; simp [F]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter,
      ← Finset.sum_coe_sort S (fun a ↦ if (B a : Set (Sym2 V)) ⊆ G.edgeSet ∧
        Disjoint (C a : Set (Sym2 V)) G.edgeSet then 1 else 0)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hiff : ((B a.1 : Set (Sym2 V)) ⊆
          G.edgeSet ∩ ((B a.1 : Set (Sym2 V)) ∪ (C a.1 : Set (Sym2 V))) ∧
        Disjoint (C a.1 : Set (Sym2 V))
          (G.edgeSet ∩ ((B a.1 : Set (Sym2 V)) ∪ (C a.1 : Set (Sym2 V))))) ↔
        ((B a.1 : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (C a.1 : Set (Sym2 V)) G.edgeSet) := by
      simp only [Set.subset_inter_iff, Set.subset_union_left, and_true,
        Set.disjoint_left, Set.mem_inter_iff, Set.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun e heC heG ↦ h2 heC ⟨heG, Or.inr heC⟩⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun e heC ⟨heG, _⟩ ↦ h2 heC heG⟩⟩
    simp only [f, hiff]
  have hcardS : Fintype.card S = #S := Fintype.card_coe S
  rw [hcardS] at hsum
  rwa [← heq]

/-- **Conditioned disjoint two-sided edge-cylinder counting law (`binomialRandomMeasure`)**:
conditioning on an `E₁`-determined positive-probability event disjoint from every `B a ∪ C a`
(`a ∈ S`) yields `Bin(#S, p ^ b * (σ p) ^ c)`. -/
theorem hasLaw_ncard_filter_cylinder_cond_binomialRandomMeasure {V α : Type*} (p : unitInterval)
    {E₁ : Set (Sym2 V)} (S : Finset α) (B C : α → Finset (Sym2 V)) (b c : ℕ)
    (hdiag : ∀ a ∈ S, (∀ e ∈ B a, ¬ e.IsDiag) ∧ (∀ e ∈ C a, ¬ e.IsDiag))
    (hBC : ∀ a ∈ S, Disjoint (B a) (C a))
    (hdisj : (S : Set α).Pairwise (Function.onFun Disjoint fun a ↦
      ((B a : Set (Sym2 V)) ∪ (C a : Set (Sym2 V)))))
    (hcard : ∀ a ∈ S, #(B a) = b ∧ #(C a) = c)
    (hdisjE : ∀ a ∈ S, Disjoint ((B a : Set (Sym2 V)) ∪ (C a : Set (Sym2 V))) E₁)
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : binomialRandomMeasure V p ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦
      ({a ∈ (S : Set α) |
        (B a : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (C a : Set (Sym2 V)) G.edgeSet}).ncard)
      Bin(#S, p ^ b * (σ p) ^ c)
      ((binomialRandomMeasure V p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) := by
  have _ : IsProbabilityMeasure
      ((binomialRandomMeasure V p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) :=
    cond_isProbabilityMeasure hpos
  have hdisj' : Pairwise (Function.onFun Disjoint fun a : S ↦
      ((B a.1 : Set (Sym2 V)) ∪ (C a.1 : Set (Sym2 V)))) :=
    fun x y hxy ↦ hdisj x.2 y.2 (fun h ↦ hxy (Subtype.ext h))
  have hdisjE' : ∀ a : S,
      Disjoint E₁ ((B a.1 : Set (Sym2 V)) ∪ (C a.1 : Set (Sym2 V))) :=
    fun a ↦ (hdisjE a.1 a.2).symm
  refine hasLaw_ncard_filter_cylinder_of_indep p S B C b c hBC hcard
    (iIndepFun_edgeSet_inter_cond_binomialRandomMeasure p hdisjE' hdisj' hT hpos) fun a ↦ ?_
  have ha := hasLaw_edgeSet_inter_cond_binomialRandomMeasure p (hdisjE' a) hT hpos
  have hsub : (B a.1 : Set (Sym2 V)) ∪ (C a.1 : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
    rintro e (he | he)
    · exact (hdiag a.1 a.2).1 e he
    · exact (hdiag a.1 a.2).2 e he
  rwa [Set.inter_eq_right.mpr hsub] at ha

/-- **Disjoint two-sided edge-cylinder counting law (`binomialRandomMeasure`)**. -/
theorem hasLaw_ncard_filter_cylinder_binomialRandomMeasure {V α : Type*} (p : unitInterval)
    (S : Finset α) (B C : α → Finset (Sym2 V)) (b c : ℕ)
    (hdiag : ∀ a ∈ S, (∀ e ∈ B a, ¬ e.IsDiag) ∧ (∀ e ∈ C a, ¬ e.IsDiag))
    (hBC : ∀ a ∈ S, Disjoint (B a) (C a))
    (hdisj : (S : Set α).Pairwise (Function.onFun Disjoint fun a ↦
      ((B a : Set (Sym2 V)) ∪ (C a : Set (Sym2 V)))))
    (hcard : ∀ a ∈ S, #(B a) = b ∧ #(C a) = c) :
    HasLaw (fun G : SimpleGraph V ↦
      ({a ∈ (S : Set α) |
        (B a : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (C a : Set (Sym2 V)) G.edgeSet}).ncard)
      Bin(#S, p ^ b * (σ p) ^ c) (binomialRandomMeasure V p) := by
  have hdisjE : ∀ a ∈ S, Disjoint ((B a : Set (Sym2 V)) ∪ (C a : Set (Sym2 V))) ∅ :=
    fun _ _ ↦ disjoint_bot_right
  have hpre : (fun G : SimpleGraph V ↦ G.edgeSet ∩ ∅) ⁻¹' Set.univ = Set.univ := rfl
  have hpos : binomialRandomMeasure V p ((fun G : SimpleGraph V ↦ G.edgeSet ∩ ∅) ⁻¹' Set.univ) ≠
      0 := by
    rw [hpre, measure_univ]; exact one_ne_zero
  have hcond := hasLaw_ncard_filter_cylinder_cond_binomialRandomMeasure p S B C b c hdiag hBC
    hdisj hcard hdisjE MeasurableSet.univ hpos
  rwa [hpre, cond_univ] at hcond

/-- **Disjoint two-sided edge-cylinder counting law (`G(V, p)`)** on countable `V`. -/
theorem hasLaw_ncard_filter_cylinder_binomialRandom {V α : Type*} [Countable V] (p : unitInterval)
    (S : Finset α) (B C : α → Finset (Sym2 V)) (b c : ℕ)
    (hdiag : ∀ a ∈ S, (∀ e ∈ B a, ¬ e.IsDiag) ∧ (∀ e ∈ C a, ¬ e.IsDiag))
    (hBC : ∀ a ∈ S, Disjoint (B a) (C a))
    (hdisj : (S : Set α).Pairwise (Function.onFun Disjoint fun a ↦
      ((B a : Set (Sym2 V)) ∪ (C a : Set (Sym2 V)))))
    (hcard : ∀ a ∈ S, #(B a) = b ∧ #(C a) = c) :
    HasLaw (fun G : SimpleGraph V ↦
      ({a ∈ (S : Set α) |
        (B a : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (C a : Set (Sym2 V)) G.edgeSet}).ncard)
      Bin(#S, p ^ b * (σ p) ^ c) G(V, p) := by
  rw [← binomialRandomMeasure_eq_binomialRandom]
  exact hasLaw_ncard_filter_cylinder_binomialRandomMeasure p S B C b c hdiag hBC hdisj hcard

/-- **Conditioned disjoint two-sided edge-cylinder counting law (`G(V, p)`)** on countable `V`. -/
theorem hasLaw_ncard_filter_cylinder_cond_binomialRandom {V α : Type*} [Countable V]
    (p : unitInterval) {E₁ : Set (Sym2 V)} (S : Finset α) (B C : α → Finset (Sym2 V)) (b c : ℕ)
    (hdiag : ∀ a ∈ S, (∀ e ∈ B a, ¬ e.IsDiag) ∧ (∀ e ∈ C a, ¬ e.IsDiag))
    (hBC : ∀ a ∈ S, Disjoint (B a) (C a))
    (hdisj : (S : Set α).Pairwise (Function.onFun Disjoint fun a ↦
      ((B a : Set (Sym2 V)) ∪ (C a : Set (Sym2 V)))))
    (hcard : ∀ a ∈ S, #(B a) = b ∧ #(C a) = c)
    (hdisjE : ∀ a ∈ S, Disjoint ((B a : Set (Sym2 V)) ∪ (C a : Set (Sym2 V))) E₁)
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦
      ({a ∈ (S : Set α) |
        (B a : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (C a : Set (Sym2 V)) G.edgeSet}).ncard)
      Bin(#S, p ^ b * (σ p) ^ c)
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) := by
  rw [← binomialRandomMeasure_eq_binomialRandom] at hpos ⊢
  exact hasLaw_ncard_filter_cylinder_cond_binomialRandomMeasure p S B C b c hdiag hBC hdisj
    hcard hdisjE hT hpos

end ExactEdgeBinomialLaws

/-! ### 3. Canonical Edge Blocks and Determination Lemmas -/

section CanonicalEdgeBlocks

/-- Unordered pairs with both endpoints in `U : Set V`. -/
def edgesWithin {V : Type*} (U : Set V) : Set (Sym2 V) :=
  {e | ∀ v ∈ e, v ∈ U}

/-- Definitional unfolding of `SimpleGraph.edgesWithin`. -/
theorem edgesWithin_def {V : Type*} (U : Set V) :
    edgesWithin U = {e | ∀ v ∈ e, v ∈ U} := rfl

/-- Membership characterization of `SimpleGraph.edgesWithin`. -/
@[simp, grind =]
theorem mem_edgesWithin_iff {V : Type*} {U : Set V} {e : Sym2 V} :
    e ∈ edgesWithin U ↔ ∀ v ∈ e, v ∈ U := Iff.rfl

/-- Endpoint characterization of `SimpleGraph.edgesWithin` on unordered pairs `s(u, v)`. -/
theorem mk_mem_edgesWithin_iff {V : Type*} {U : Set V} {u v : V} :
    s(u, v) ∈ edgesWithin U ↔ u ∈ U ∧ v ∈ U := by
  simp [edgesWithin]

/-- Unordered pairs with at least one endpoint in `U : Set V`. -/
def edgesIncident {V : Type*} (U : Set V) : Set (Sym2 V) :=
  {e | ∃ v ∈ e, v ∈ U}

/-- Definitional unfolding of `SimpleGraph.edgesIncident`. -/
theorem edgesIncident_def {V : Type*} (U : Set V) :
    edgesIncident U = {e | ∃ v ∈ e, v ∈ U} := rfl

/-- Membership characterization of `SimpleGraph.edgesIncident`. -/
@[simp, grind =]
theorem mem_edgesIncident_iff {V : Type*} {U : Set V} {e : Sym2 V} :
    e ∈ edgesIncident U ↔ ∃ v ∈ e, v ∈ U := Iff.rfl

/-- Endpoint characterization of `SimpleGraph.edgesIncident` on unordered pairs `s(u, v)`. -/
theorem mk_mem_edgesIncident_iff {V : Type*} {U : Set V} {u v : V} :
    s(u, v) ∈ edgesIncident U ↔ u ∈ U ∨ v ∈ U := by
  simp [edgesIncident]

/-- Unordered pairs having one endpoint in `A : Set V` and one endpoint in `B : Set V`. -/
def edgesBetween {V : Type*} (A B : Set V) : Set (Sym2 V) :=
  {e | ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)}

/-- Definitional unfolding of `SimpleGraph.edgesBetween`. -/
theorem edgesBetween_def {V : Type*} (A B : Set V) :
    edgesBetween A B = {e | ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)} := rfl

/-- Membership characterization of `SimpleGraph.edgesBetween`. -/
@[simp, grind =]
theorem mem_edgesBetween_iff {V : Type*} {A B : Set V} {e : Sym2 V} :
    e ∈ edgesBetween A B ↔ ∃ a ∈ A, ∃ b ∈ B, e = s(a, b) := Iff.rfl

/-- Endpoint characterization of `SimpleGraph.edgesBetween` on unordered pairs `s(u, v)`. -/
theorem mk_mem_edgesBetween_iff {V : Type*} {A B : Set V} {u v : V} :
    s(u, v) ∈ edgesBetween A B ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  simp only [mem_edgesBetween_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨u, hu, v, hv, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, hv, u, hu, Or.inr ⟨rfl, rfl⟩⟩

/-- Disjointness of `edgesIncident U` and `edgesWithin W` when `Disjoint U W`. -/
theorem disjoint_edgesIncident_edgesWithin_of_disjoint {V : Type*} {U W : Set V}
    (h : Disjoint U W) : Disjoint (edgesIncident U) (edgesWithin W) := by
  rw [Set.disjoint_left]
  rintro e ⟨v, hve, hvU⟩ hW
  exact Set.disjoint_left.mp h hvU (hW v hve)

/-- Disjointness of `edgesIncident U` and `edgesWithin Uᶜ`. -/
theorem disjoint_edgesIncident_edgesWithin_compl {V : Type*} (U : Set V) :
    Disjoint (edgesIncident U) (edgesWithin Uᶜ) :=
  disjoint_edgesIncident_edgesWithin_of_disjoint disjoint_compl_right

/-- Disjointness of `edgesIncident U` and `edgesBetween A B` when `Disjoint U A` and
`Disjoint U B`. -/
theorem disjoint_edgesIncident_edgesBetween {V : Type*} {U A B : Set V}
    (hA : Disjoint U A) (hB : Disjoint U B) : Disjoint (edgesIncident U) (edgesBetween A B) := by
  rw [Set.disjoint_left]
  rintro e ⟨v, hve, hvU⟩ ⟨a, ha, b, hb, rfl⟩
  simp only [Sym2.mem_iff] at hve
  rcases hve with rfl | rfl
  · exact Set.disjoint_left.mp hA hvU ha
  · exact Set.disjoint_left.mp hB hvU hb

/-- Disjointness of `edgesWithin U` and `edgesBetween A B` when `Disjoint U A`. -/
theorem disjoint_edgesWithin_edgesBetween_left {V : Type*} {U A B : Set V}
    (hA : Disjoint U A) : Disjoint (edgesWithin U) (edgesBetween A B) := by
  rw [Set.disjoint_left]
  rintro e hU ⟨a, ha, b, hb, rfl⟩
  exact Set.disjoint_left.mp hA (hU a (by simp)) ha

/-- Disjointness of `edgesWithin U` and `edgesBetween A B` when `Disjoint U B`. -/
theorem disjoint_edgesWithin_edgesBetween_right {V : Type*} {U A B : Set V}
    (hB : Disjoint U B) : Disjoint (edgesWithin U) (edgesBetween A B) := by
  rw [Set.disjoint_left]
  rintro e hU ⟨a, ha, b, hb, rfl⟩
  exact Set.disjoint_left.mp hB (hU b (by simp)) hb

/-- Disjointness of `edgesWithin A` and `edgesWithin B` when `Disjoint A B`. -/
theorem disjoint_edgesWithin_edgesWithin {V : Type*} {A B : Set V}
    (h : Disjoint A B) : Disjoint (edgesWithin A) (edgesWithin B) := by
  rw [Set.disjoint_left]
  intro e hA hB
  induction e using Sym2.ind with | _ u v =>
  exact Set.disjoint_left.mp h (hA u (by simp)) (hB u (by simp))

/-- Agreement on `edgesIncident U` preserves adjacency from any vertex `u ∈ U`. -/
theorem adj_eq_of_edgeSet_inter_edgesIncident {V : Type*} {U : Set V}
    {G₁ G₂ : SimpleGraph V} (h : G₁.edgeSet ∩ edgesIncident U = G₂.edgeSet ∩ edgesIncident U)
    {u : V} (hu : u ∈ U) (w : V) : G₁.Adj u w ↔ G₂.Adj u w := by
  have hm : s(u, w) ∈ edgesIncident U := mk_mem_edgesIncident_iff.mpr (Or.inl hu)
  have hiff : s(u, w) ∈ G₁.edgeSet ∩ edgesIncident U ↔
      s(u, w) ∈ G₂.edgeSet ∩ edgesIncident U := h ▸ Iff.rfl
  simpa [hm] using hiff

/-- Agreement on `edgesIncident {v}` preserves `neighborFinset v`. -/
theorem neighborFinset_eq_of_edgeSet_inter_edgesIncident {V : Type*} [Fintype V]
    {v : V} {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁.edgeSet ∩ edgesIncident ({v} : Set V) = G₂.edgeSet ∩ edgesIncident ({v} : Set V)) :
    G₁.neighborFinset v = G₂.neighborFinset v := by
  ext w
  simpa [mem_neighborFinset] using adj_eq_of_edgeSet_inter_edgesIncident h (Set.mem_singleton v) w

end CanonicalEdgeBlocks

end SimpleGraph
