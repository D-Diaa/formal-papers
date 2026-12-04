module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeFiber

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.Distributions.BinomialDomination
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Pair-Exclusion Conditioning and Fixed-Endpoint Edge Reveal in `G(V, p)`

This module establishes pair-exclusion conditioning `¬(u ~ z ∧ v ~ z)` with exact parameter
`exclAdjProb p = p / (1 + p) = p(1 - p) / (1 - p^2) ≤ p`, stochastic domination and Chernoff tail
bounds under pair-exclusion conditioning, general star-cylinder binomial laws, and fixed-endpoint
edge-reveal laws in `G(V, p)`.

## Main declarations

- Pair-exclusion parameter and conditioning:
  `SimpleGraph.exclAdjProb`, `SimpleGraph.exclAdjProb_def`, `SimpleGraph.coe_exclAdjProb`,
  `SimpleGraph.exclAdjProb_le`, `SimpleGraph.half_mul_le_exclAdjProb`,
  `SimpleGraph.exclAdjProb_eq_mul_div`, `SimpleGraph.binomialRandom_inter_pairExclusion_ne_zero`,
  `SimpleGraph.hasLaw_card_adj_cond_pairExclusion_binomialRandom`,
  `SimpleGraph.hasLaw_card_exclusiveNeighbor_cond_pairExclusion_binomialRandom`,
  `SimpleGraph.binomialRandom_real_cond_pairExclusion_adj_ge_le_binomial`,
  `SimpleGraph.binomialRandom_real_cond_pairExclusion_adj_ge_le_exp`.
- Star-cylinder and fixed-endpoint edge-reveal laws:
  `SimpleGraph.hasLaw_card_starCylinder_cond_binomialRandom`,
  `SimpleGraph.hasLaw_card_starCylinder_binomialRandom`,
  `SimpleGraph.hasLaw_card_fixedEndpointAdj_cond_binomialRandom`,
  `SimpleGraph.hasLaw_card_fixedEndpointAdj_binomialRandom`,
  `SimpleGraph.binomialRandom_real_cond_fixedEndpointAdj_ge_le_exp`,
  `SimpleGraph.binomialRandom_real_cond_fixedEndpointAdj_le_le_exp`,
  `SimpleGraph.hasLaw_card_fixedEndpointAdj_cond_pairExclusion_binomialRandom`.
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory

section PairExclusionConditioning

private lemma card_filter_eq_ncard {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] : #(S.filter P) = ({a ∈ (S : Set α) | P a}).ncard := by
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  rfl

/-- Conditioned probability parameter `p(1 - p)/(1 - p^2) = p/(1 + p)` for a single edge
incident to `u` at `z` under pair-exclusion `¬(G.Adj u z ∧ G.Adj v z)`. -/
noncomputable def exclAdjProb (p : unitInterval) : unitInterval :=
  ⟨(p : ℝ) / (1 + (p : ℝ)), by
    have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
    have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
    exact ⟨div_nonneg hp0 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩⟩

/-- Definitional unfolding of `SimpleGraph.exclAdjProb`. -/
theorem exclAdjProb_def (p : unitInterval) :
    (exclAdjProb p : ℝ) = (p : ℝ) / (1 + (p : ℝ)) := rfl

/-- Real-coercion simp lemma for `SimpleGraph.exclAdjProb`. -/
@[simp]
theorem coe_exclAdjProb (p : unitInterval) :
    (exclAdjProb p : ℝ) = (p : ℝ) / (1 + (p : ℝ)) := rfl

/-- Pair-exclusion reduces the conditional edge probability: `exclAdjProb p ≤ p`. -/
theorem exclAdjProb_le (p : unitInterval) : exclAdjProb p ≤ p := by
  change (exclAdjProb p : ℝ) ≤ (p : ℝ)
  exact div_le_self (unitInterval.nonneg p) (by linarith [unitInterval.nonneg p])

/-- Lower bound `p / 2 ≤ exclAdjProb p`. -/
theorem half_mul_le_exclAdjProb (p : unitInterval) : (p : ℝ) / 2 ≤ (exclAdjProb p : ℝ) := by
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
  rw [coe_exclAdjProb]
  exact div_le_div_of_nonneg_left hp0 (by linarith) (by linarith)

/-- Exact algebraic form `p * (1 - p) / (1 - p ^ 2)` of `exclAdjProb p` for `p < 1`. -/
theorem exclAdjProb_eq_mul_div (p : unitInterval) (hp : (p : ℝ) < 1) :
    (exclAdjProb p : ℝ) = (p : ℝ) * (1 - (p : ℝ)) / (1 - (p : ℝ) ^ 2) := by
  rw [coe_exclAdjProb]
  have h1 : 1 - (p : ℝ) ≠ 0 := by linarith
  have h2 : 1 + (p : ℝ) ≠ 0 := by linarith [unitInterval.nonneg p]
  have h3 : 1 - (p : ℝ) ^ 2 ≠ 0 := by nlinarith [unitInterval.nonneg p]
  have hsq : 1 - (p : ℝ) ^ 2 = (1 - (p : ℝ)) * (1 + (p : ℝ)) := by ring
  rw [hsq]
  field_simp

private lemma pairExclusion_block_disjoint {V : Type*} {u v : V} (huv : u ≠ v) {S : Finset V}
    (huS : u ∉ S) (hvS : v ∉ S) {E₁ : Set (Sym2 V)}
    (hdisjE : ∀ z ∈ S, s(u, z) ∉ E₁ ∧ s(v, z) ∉ E₁) :
    Pairwise (Function.onFun Disjoint
      (fun o : Option S ↦
        Option.elim o E₁ (fun z : S ↦ ({s(u, z.1), s(v, z.1)} : Set (Sym2 V))))) := by
  rintro (a | a) (b | b) hab
  · exact (hab rfl).elim
  · simp only [Function.onFun, Option.elim_none, Option.elim_some, Set.disjoint_right,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro e (rfl | rfl)
    · exact (hdisjE b.1 b.2).1
    · exact (hdisjE b.1 b.2).2
  · simp only [Function.onFun, Option.elim_none, Option.elim_some, Set.disjoint_left,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro e (rfl | rfl)
    · exact (hdisjE a.1 a.2).1
    · exact (hdisjE a.1 a.2).2
  · simp only [Function.onFun, Option.elim_some, Set.disjoint_left, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    have hne : a.1 ≠ b.1 := fun h ↦ hab (congrArg Option.some (Subtype.ext h))
    rintro e (rfl | rfl) (he | he)
    · rcases Sym2.eq_iff.mp he with ⟨_, hz⟩ | ⟨h1, _⟩
      · exact hne hz
      · exact huS (h1 ▸ b.2)
    · rcases Sym2.eq_iff.mp he with ⟨huv', _⟩ | ⟨h1, _⟩
      · exact huv huv'
      · exact huS (h1 ▸ b.2)
    · rcases Sym2.eq_iff.mp he with ⟨hvu', _⟩ | ⟨h1, _⟩
      · exact huv hvu'.symm
      · exact hvS (h1 ▸ b.2)
    · rcases Sym2.eq_iff.mp he with ⟨_, hz⟩ | ⟨h1, _⟩
      · exact hne hz
      · exact hvS (h1 ▸ b.2)

private lemma pairExclusion_single_probs {V : Type*} [Countable V] (p : unitInterval)
    {u v z : V} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) :
    let Uz : Set (SimpleGraph V) := {G | ¬ (G.Adj u z ∧ G.Adj v z)}
    let Az : Set (SimpleGraph V) := {G | G.Adj u z}
    (G(V, p)).real Uz = 1 - (p : ℝ) ^ 2 ∧
      (G(V, p)).real (Uz ∩ Az) = (p : ℝ) * (1 - (p : ℝ)) ∧
      (G(V, p)).real (Uz ∩ Azᶜ) = 1 - (p : ℝ) := by
  intro Uz Az
  have hne : s(u, z) ≠ s(v, z) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact huv h1
    · exact hvz h2.symm
  have hUz_compl : Uzᶜ = {G : SimpleGraph V | G.Adj u z ∧ G.Adj v z} := by ext G; simp [Uz]
  have hmU : MeasurableSet Uz := by
    have heq : Uz = {G : SimpleGraph V | ¬ (s(u, z) ∈ G.edgeSet ∧ s(v, z) ∈ G.edgeSet)} := by
      ext G; simp [Uz]
    rw [heq]
    exact ((measurableSet_mem s(u, z) |>.preimage measurable_edgeSet).inter
      (measurableSet_mem s(v, z) |>.preimage measurable_edgeSet)).compl
  let Hu : SimpleGraph V := fromEdgeSet ({s(u, z)} : Set (Sym2 V))
  let Hv : SimpleGraph V := fromEdgeSet ({s(v, z)} : Set (Sym2 V))
  let Huv : SimpleGraph V := fromEdgeSet ({s(u, z), s(v, z)} : Set (Sym2 V))
  have hHu : Hu.edgeSet = ({s(u, z)} : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet]
    exact Disjoint.sdiff_eq_left
      (Set.disjoint_singleton_left.mpr (by simpa [Sym2.mk_isDiag_iff] using huz))
  have hHv : Hv.edgeSet = ({s(v, z)} : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet]
    exact Disjoint.sdiff_eq_left
      (Set.disjoint_singleton_left.mpr (by simpa [Sym2.mk_isDiag_iff] using hvz))
  have hHuv : Huv.edgeSet = ({s(u, z), s(v, z)} : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet]
    refine Disjoint.sdiff_eq_left ?_
    rw [Set.disjoint_left]
    rintro e (rfl | rfl) <;> simp [Sym2.mk_isDiag_iff, huz, hvz]
  have hfin_u : Hu.edgeSet.Finite := by rw [hHu]; exact Set.finite_singleton _
  have hfin_v : Hv.edgeSet.Finite := by rw [hHv]; exact Set.finite_singleton _
  have hfin_uv : Huv.edgeSet.Finite := by rw [hHuv]; exact (Set.finite_singleton _).insert _
  have hdisj_uv : Disjoint Hu.edgeSet Hv.edgeSet := by
    rw [hHu, hHv, Set.disjoint_singleton]; exact hne
  refine ⟨?_, ?_, ?_⟩
  · have hcompl_eq : Uzᶜ = {G : SimpleGraph V | Huv ≤ G} := by
      ext G
      rw [hUz_compl, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← edgeSet_subset_edgeSet, hHuv]
      simp [Set.insert_subset_iff]
    have h1 : (G(V, p)).real Uz = 1 - (G(V, p)).real Uzᶜ := by
      linarith [probReal_compl_eq_one_sub (μ := G(V, p)) hmU]
    rw [h1, hcompl_eq, binomialRandom_real_le p hfin_uv, hHuv, Set.ncard_pair hne]
  · have heq : Uz ∩ Az = {G : SimpleGraph V | Hu ≤ G ∧ Disjoint Hv.edgeSet G.edgeSet} := by
      ext G
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ← edgeSet_subset_edgeSet, hHu, hHv,
        Set.singleton_subset_iff, Set.disjoint_singleton_left, mem_edgeSet, Uz, Az]
      tauto
    rw [heq, binomialRandom_real_le_inter_disjoint p hfin_u hfin_v hdisj_uv, hHu, hHv,
      Set.ncard_singleton, Set.ncard_singleton, pow_one, pow_one]
  · have heq : Uz ∩ Azᶜ = {G : SimpleGraph V | Disjoint Hu G} := by
      ext G
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
        ← SimpleGraph.disjoint_edgeSet, hHu, Set.disjoint_singleton_left, mem_edgeSet, Uz, Az]
      tauto
    rw [heq, binomialRandom_real_disjoint p hfin_u, hHu, Set.ncard_singleton, pow_one]

/-- Whenever `(p : ℝ) < 1` and `G(V, p) A ≠ 0` for an `E₁`-determined event `A` avoiding
`{s(u, z), s(v, z) | z ∈ S}`, intersecting `A` with the pair-exclusion event
`{G | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}` has nonzero measure. -/
theorem binomialRandom_inter_pairExclusion_ne_zero {V : Type*} [Countable V] (p : unitInterval)
    (hp : (p : ℝ) < 1) {u v : V} (huv : u ≠ v) {S : Finset V} (huS : u ∉ S) (hvS : v ∉ S)
    {E₁ : Set (Sym2 V)} (hdisjE : ∀ z ∈ S, s(u, z) ∉ E₁ ∧ s(v, z) ∉ E₁)
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0) :
    G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩
      {G : SimpleGraph V | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}) ≠ 0 := by
  classical
  let Eopt : Option S → Set (Sym2 V) :=
    fun o ↦ Option.elim o E₁ (fun z : S ↦ ({s(u, z.1), s(v, z.1)} : Set (Sym2 V)))
  have hdisj := pairExclusion_block_disjoint huv huS hvS hdisjE
  have hind := iIndepFun_edgeSet_inter_binomialRandom (V := V) p hdisj
  let idx : Finset (Option S) := insert none (Finset.univ.image Option.some)
  let sets : Option S → Set (Set (Sym2 V)) := fun o ↦ match o with
    | none => T
    | some z => {K : Set (Sym2 V) | ¬ (s(u, z.1) ∈ K ∧ s(v, z.1) ∈ K)}
  have hsets : ∀ o ∈ idx, MeasurableSet (sets o) := by
    rintro (z | z) _
    · exact hT
    · exact ((measurableSet_mem s(u, z.1)).inter (measurableSet_mem s(v, z.1))).compl
  have hinter : ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩
      {G : SimpleGraph V | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}) =
      ⋂ o ∈ idx, (fun G : SimpleGraph V ↦ G.edgeSet ∩ Eopt o) ⁻¹' sets o := by
    ext G
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter,
      Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, idx]
    constructor
    · rintro ⟨hA, hP⟩ (z | z) _
      · exact hA
      · simpa [sets, Eopt, not_and] using hP z.1 z.2
    · intro h
      refine ⟨h none (Or.inl rfl), fun z hz ↦ ?_⟩
      simpa [sets, Eopt] using h (some ⟨z, hz⟩) (Or.inr ⟨⟨z, hz⟩, rfl⟩)
  rw [hinter, hind.measure_inter_preimage_eq_mul idx hsets, Finset.prod_insert (by simp),
    ne_eq, mul_eq_zero]
  push Not
  refine ⟨hpos, ?_⟩
  rw [Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h), Finset.prod_ne_zero_iff]
  intro z _
  have huz : u ≠ z.1 := fun h ↦ huS (h ▸ z.2)
  have hvz : v ≠ z.1 := fun h ↦ hvS (h ▸ z.2)
  have hprob := (pairExclusion_single_probs (V := V) p huv huz hvz).1
  have hpre : (fun G : SimpleGraph V ↦ G.edgeSet ∩ Eopt (some z)) ⁻¹' sets (some z) =
      {G : SimpleGraph V | ¬ (G.Adj u z.1 ∧ G.Adj v z.1)} := by ext G; simp [sets, Eopt]
  rw [hpre]
  intro h0
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hprob
  have : 0 < 1 - (p : ℝ) ^ 2 := by nlinarith [unitInterval.nonneg p, hp]
  linarith

/-- Classical decidability of adjacency on `SimpleGraph V`. -/
noncomputable local instance instDecidableRelPairExclusionFiber {V : Type*} (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel G.Adj

/-- **Pair-exclusion conditioning law (`p(1-p)/(1-p^2) ≤ p`)**: conditioning `G(V, p)` on an
`E₁`-determined event `A` intersected with `{G | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}`
(`u ≠ v`, `u ∉ S`, `v ∉ S`, `E₁` avoiding `s(u, z), s(v, z)` for `z ∈ S`), whenever this
intersection has positive probability, gives exact law `Bin(#S, exclAdjProb p)` to
`#{z ∈ S | G.Adj u z}`. -/
theorem hasLaw_card_adj_cond_pairExclusion_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) {u v : V} (huv : u ≠ v)
    {S : Finset V} (huS : u ∉ S) (hvS : v ∉ S) {E₁ : Set (Sym2 V)}
    (hdisjE : ∀ z ∈ S, s(u, z) ∉ E₁ ∧ s(v, z) ∉ E₁) {T : Set (Set (Sym2 V))}
    (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩
      {G : SimpleGraph V | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ #(S.filter fun z ↦ G.Adj u z)) Bin(#S, exclAdjProb p)
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩
        {G : SimpleGraph V | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}]) := by
  classical
  let B : Set (SimpleGraph V) := (fun G ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩
    {G : SimpleGraph V | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}
  have _ : IsProbabilityMeasure (G(V, p)[|B]) := cond_isProbabilityMeasure hpos
  let Eopt : Option S → Set (Sym2 V) :=
    fun o ↦ Option.elim o E₁ (fun z : S ↦ ({s(u, z.1), s(v, z.1)} : Set (Sym2 V)))
  have hdisj := pairExclusion_block_disjoint huv huS hvS hdisjE
  have hind := iIndepFun_edgeSet_inter_binomialRandom (V := V) p hdisj
  let X : S → SimpleGraph V → ℕ := fun z G ↦ if G.Adj u z.1 then 1 else 0
  have hXm (z : S) : Measurable (X z) :=
    Measurable.ite ((measurableSet_mem s(u, z.1)).preimage measurable_edgeSet)
      measurable_const measurable_const
  let idx : Finset (Option S) := insert none (Finset.univ.image Option.some)
  let setsB : Option S → Set (Set (Sym2 V)) := fun o ↦ match o with
    | none => T
    | some z => {K : Set (Sym2 V) | ¬ (s(u, z.1) ∈ K ∧ s(v, z.1) ∈ K)}
  have hsetsB : ∀ o ∈ idx, MeasurableSet (setsB o) := by
    rintro (z | z) _
    · exact hT
    · exact ((measurableSet_mem s(u, z.1)).inter (measurableSet_mem s(v, z.1))).compl
  have hBm : MeasurableSet B := by
    have hpre : B = ⋂ o ∈ idx, (fun G : SimpleGraph V ↦ G.edgeSet ∩ Eopt o) ⁻¹' setsB o := by
      ext G
      simp only [B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter,
        Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, idx]
      constructor
      · rintro ⟨hA, hP⟩ (z | z) _
        · exact hA
        · simpa [setsB, Eopt, not_and] using hP z.1 z.2
      · intro h
        refine ⟨h none (Or.inl rfl), fun z hz ↦ ?_⟩
        simpa [setsB, Eopt] using h (some ⟨z, hz⟩) (Or.inr ⟨⟨z, hz⟩, rfl⟩)
    rw [hpre]
    exact idx.measurableSet_biInter fun o ho ↦ measurable_edgeSet_inter (Eopt o) (hsetsB o ho)
  have hfactor (s : Finset S) (sets : S → Set ℕ) :
      G(V, p) (B ∩ ⋂ z ∈ s, X z ⁻¹' sets z) =
        G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) *
          ∏ z : S, G(V, p) ({G : SimpleGraph V | ¬ (G.Adj u z.1 ∧ G.Adj v z.1)} ∩
            (if z ∈ s then X z ⁻¹' sets z else Set.univ)) := by
    let sets' : Option S → Set (Set (Sym2 V)) := fun o ↦ match o with
      | none => T
      | some z => {K : Set (Sym2 V) | ¬ (s(u, z.1) ∈ K ∧ s(v, z.1) ∈ K)} ∩
          (if z ∈ s then {K : Set (Sym2 V) | (if s(u, z.1) ∈ K then 1 else 0) ∈ sets z}
            else Set.univ)
    have hsets' : ∀ o ∈ idx, MeasurableSet (sets' o) := by
      rintro (z | z) _
      · exact hT
      · refine ((measurableSet_mem s(u, z.1)).inter (measurableSet_mem s(v, z.1))).compl.inter ?_
        split_ifs
        · exact (Measurable.ite (measurableSet_mem s(u, z.1)) measurable_const measurable_const)
            (.of_discrete)
        · exact MeasurableSet.univ
    have hinter : B ∩ ⋂ z ∈ s, X z ⁻¹' sets z =
        ⋂ o ∈ idx, (fun G : SimpleGraph V ↦ G.edgeSet ∩ Eopt o) ⁻¹' sets' o := by
      ext G
      simp only [B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter,
        Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, idx]
      constructor
      · rintro ⟨⟨hA, hP⟩, hS⟩ (z | z) _
        · exact hA
        · refine ⟨by simpa [Eopt, not_and] using hP z.1 z.2, ?_⟩
          split_ifs with hzs
          · simpa [Eopt, X] using hS z hzs
          · trivial
      · intro h
        refine ⟨⟨h none (Or.inl rfl), fun z hz ↦ ?_⟩, fun z hzs ↦ ?_⟩
        · simpa [Eopt] using (h (some ⟨z, hz⟩) (Or.inr ⟨⟨z, hz⟩, rfl⟩)).1
        · have hz' := (h (some ⟨z, z.2⟩) (Or.inr ⟨⟨z, z.2⟩, rfl⟩)).2
          simp only [hzs, ↓reduceIte, Set.mem_ofPred_eq, Eopt, Set.mem_inter_iff,
            mem_edgeSet] at hz'
          simpa [X] using hz'
    rw [hinter, hind.measure_inter_preimage_eq_mul idx hsets', Finset.prod_insert (by simp),
      Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    congr 1
    refine Finset.prod_congr rfl fun z _ ↦ ?_
    congr 1; ext G
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, sets']
    split_ifs <;> simp [X]
  have hB_eq : G(V, p) B =
      G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) *
        ∏ z : S, G(V, p) {G : SimpleGraph V | ¬ (G.Adj u z.1 ∧ G.Adj v z.1)} := by
    simpa using hfactor ∅ (fun _ ↦ Set.univ)
  have hA_ne : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0 := fun h0 ↦
    hpos (by rw [h0, zero_mul] at hB_eq; exact hB_eq)
  have hUz_ne (z : S) : G(V, p) {G : SimpleGraph V | ¬ (G.Adj u z.1 ∧ G.Adj v z.1)} ≠ 0 := by
    intro h0
    have hprod : ∏ z' : S, G(V, p) {G : SimpleGraph V | ¬ (G.Adj u z'.1 ∧ G.Adj v z'.1)} = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ z) h0
    exact hpos (by rw [hprod, mul_zero] at hB_eq; exact hB_eq)
  have hlt1 (z : S) : (p : ℝ) < 1 := by
    have huz : u ≠ z.1 := fun h ↦ huS (h ▸ z.2)
    have hvz : v ≠ z.1 := fun h ↦ hvS (h ▸ z.2)
    have hprob := (pairExclusion_single_probs (V := V) p huv huz hvz).1
    by_contra! hp1
    have hp_eq : (p : ℝ) = 1 := le_antisymm (unitInterval.le_one p) hp1
    rw [hp_eq] at hprob
    have h0 : (G(V, p)).real {G : SimpleGraph V | ¬ (G.Adj u z.1 ∧ G.Adj v z.1)} = 0 := by
      linarith
    exact hUz_ne z ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _))
  have hcond_prod (s : Finset S) (sets : S → Set ℕ) :
      (G(V, p)[|B]) (⋂ z ∈ s, X z ⁻¹' sets z) =
        ∏ z ∈ s, (G(V, p) {G : SimpleGraph V | ¬ (G.Adj u z.1 ∧ G.Adj v z.1)})⁻¹ *
          G(V, p) ({G : SimpleGraph V | ¬ (G.Adj u z.1 ∧ G.Adj v z.1)} ∩ X z ⁻¹' sets z) := by
    let Uz : S → Set (SimpleGraph V) := fun z ↦ {G | ¬ (G.Adj u z.1 ∧ G.Adj v z.1)}
    let g : S → ℝ≥0∞ := fun z ↦
      (G(V, p) (Uz z))⁻¹ * G(V, p) (Uz z ∩ (if z ∈ s then X z ⁻¹' sets z else Set.univ))
    have hprod_eq :
        (G(V, p) B)⁻¹ * G(V, p) (B ∩ ⋂ z ∈ s, X z ⁻¹' sets z) = ∏ z : S, g z := by
      rw [hB_eq, hfactor s sets,
        ENNReal.mul_inv (Or.inl hA_ne) (Or.inl (measure_ne_top _ _)),
        ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦ Or.inr (measure_ne_top _ _))]
      have hassoc :
          ((G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T))⁻¹ *
            ∏ z : S, (G(V, p) (Uz z))⁻¹) *
            (G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) *
              ∏ z : S, G(V, p) (Uz z ∩ (if z ∈ s then X z ⁻¹' sets z else Set.univ))) =
            ((G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T))⁻¹ *
              G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T)) *
              ∏ z : S, g z := by
        calc
          ((G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T))⁻¹ *
              ∏ z : S, (G(V, p) (Uz z))⁻¹) *
              (G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) *
                ∏ z : S, G(V, p) (Uz z ∩ (if z ∈ s then X z ⁻¹' sets z else Set.univ)))
            = ((G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T))⁻¹ *
                G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T)) *
                ((∏ z : S, (G(V, p) (Uz z))⁻¹) *
                  ∏ z : S, G(V, p) (Uz z ∩ (if z ∈ s then X z ⁻¹' sets z else Set.univ))) := by
              ring
          _ = ((G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T))⁻¹ *
                G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T)) *
                ∏ z : S, g z := by
              rw [← Finset.prod_mul_distrib]
      rw [hassoc, ENNReal.inv_mul_cancel hA_ne (measure_ne_top _ _), one_mul]
    rw [cond_apply hBm, hprod_eq]
    have hsplit : ∏ z : S, g z = (∏ z ∈ s, g z) * ∏ z ∈ Finset.univ \ s, g z := by
      rw [← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ s)]
    have htail : ∏ z ∈ Finset.univ \ s, g z = 1 := by
      refine Finset.prod_eq_one fun z hz ↦ ?_
      have hzs : z ∉ s := (Finset.mem_sdiff.mp hz).2
      simp only [g, hzs, ↓reduceIte, Set.inter_univ]
      exact ENNReal.inv_mul_cancel (hUz_ne z) (measure_ne_top _ _)
    rw [hsplit, htail, mul_one]
    exact Finset.prod_congr rfl fun z hz ↦ by simp [g, hz, Uz]
  have hcond_single (z : S) (W : Set ℕ) :
      (G(V, p)[|B]) (X z ⁻¹' W) =
        (G(V, p) {G : SimpleGraph V | ¬ (G.Adj u z.1 ∧ G.Adj v z.1)})⁻¹ *
          G(V, p) ({G : SimpleGraph V | ¬ (G.Adj u z.1 ∧ G.Adj v z.1)} ∩ X z ⁻¹' W) := by
    simpa using hcond_prod {z} (fun _ ↦ W)
  have hXi : iIndepFun X (G(V, p)[|B]) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    rw [hcond_prod s sets]
    exact Finset.prod_congr rfl fun z _ ↦ (hcond_single z (sets z)).symm
  have hber (z : S) : HasLaw (X z) Ber((1 : ℕ), 0, exclAdjProb p) (G(V, p)[|B]) := by
    refine ⟨(hXm z).aemeasurable, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
    rw [measureReal_def, Measure.map_apply (hXm z) (measurableSet_singleton k), ← measureReal_def,
      ← binomial_one_eq_bernoulliMeasure, binomial_real_singleton]
    have huz : u ≠ z.1 := fun h ↦ huS (h ▸ z.2)
    have hvz : v ≠ z.1 := fun h ↦ hvS (h ▸ z.2)
    have hprobs := pairExclusion_single_probs (V := V) p huv huz hvz
    have hp1 : (p : ℝ) < 1 := hlt1 z
    have h1mp : 1 - (p : ℝ) ≠ 0 := by linarith
    have h1pp : 1 + (p : ℝ) ≠ 0 := by linarith [unitInterval.nonneg p]
    have h1p2' : 1 - (p : ℝ) ^ 2 = (1 - (p : ℝ)) * (1 + (p : ℝ)) := by ring
    have hratio (W : Set ℕ) :
        (G(V, p)[|B]).real (X z ⁻¹' W) =
          (G(V, p)).real ({G : SimpleGraph V | ¬ (G.Adj u z.1 ∧ G.Adj v z.1)} ∩ X z ⁻¹' W) /
            (G(V, p)).real {G : SimpleGraph V | ¬ (G.Adj u z.1 ∧ G.Adj v z.1)} := by
      rw [measureReal_def, hcond_single z W, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
    rcases k with _ | _ | k
    · have hpre : X z ⁻¹' {0} = ({G : SimpleGraph V | G.Adj u z.1})ᶜ := by ext G; simp [X]
      rw [hratio, hpre, hprobs.2.2, hprobs.1, h1p2']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, pow_one,
        coe_exclAdjProb]
      rw [div_mul_eq_div_div, div_self h1mp, sub_div' h1pp, one_mul, add_sub_cancel_right]
    · have hpre : X z ⁻¹' {1} = {G : SimpleGraph V | G.Adj u z.1} := by ext G; simp [X]
      rw [hratio, hpre, hprobs.2.1, hprobs.1, h1p2']
      simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, pow_one,
        mul_one, one_mul, coe_exclAdjProb]
      rw [mul_comm (1 - (p : ℝ)) (1 + (p : ℝ)), mul_div_mul_right _ _ h1mp]
    · have hpre : X z ⁻¹' {k + 2} = ∅ := by
        ext G; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, X]; split_ifs <;> simp
      rw [hpre, measureReal_empty, Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hXi hber
  have heq : (fun G : SimpleGraph V ↦ ∑ z : S, X z G) =
      fun G ↦ #(S.filter fun z ↦ G.Adj u z) := by
    funext G
    rw [Finset.card_filter, ← Finset.sum_coe_sort S (fun z ↦ if G.Adj u z then 1 else 0)]
  have hcardS : Fintype.card S = #S := Fintype.card_coe S
  rw [hcardS] at hsum
  rwa [← heq]

/-- Under pair-exclusion conditioning `∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)`, the exclusive
neighbors `#{z ∈ S | G.Adj u z ∧ ¬ G.Adj v z}` also follow `Bin(#S, exclAdjProb p)`. -/
theorem hasLaw_card_exclusiveNeighbor_cond_pairExclusion_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) {u v : V} (huv : u ≠ v)
    {S : Finset V} (huS : u ∉ S) (hvS : v ∉ S) {E₁ : Set (Sym2 V)}
    (hdisjE : ∀ z ∈ S, s(u, z) ∉ E₁ ∧ s(v, z) ∉ E₁) {T : Set (Set (Sym2 V))}
    (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩
      {G : SimpleGraph V | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ #(S.filter fun z ↦ G.Adj u z ∧ ¬ G.Adj v z))
      Bin(#S, exclAdjProb p)
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩
        {G : SimpleGraph V | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}]) := by
  let B : Set (SimpleGraph V) := (fun G ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩
    {G : SimpleGraph V | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}
  have _ : IsProbabilityMeasure (G(V, p)[|B]) := cond_isProbabilityMeasure hpos
  have hbase := hasLaw_card_adj_cond_pairExclusion_binomialRandom p huv huS hvS hdisjE hT hpos
  have hae : (fun G : SimpleGraph V ↦ #(S.filter fun z ↦ G.Adj u z ∧ ¬ G.Adj v z)) =ᵐ[G(V, p)[|B]]
      fun G ↦ #(S.filter fun z ↦ G.Adj u z) := by
    have hm : MeasurableSet {G : SimpleGraph V | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)} := by
      have heq : {G : SimpleGraph V | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)} =
          ⋂ z ∈ S, ({G : SimpleGraph V | s(u, z) ∈ G.edgeSet} ∩
            {G : SimpleGraph V | s(v, z) ∈ G.edgeSet})ᶜ := by ext G; simp [imp_iff_not_or]
      rw [heq]
      exact S.measurableSet_biInter fun z _ ↦
        ((measurableSet_mem s(u, z) |>.preimage measurable_edgeSet).inter
          (measurableSet_mem s(v, z) |>.preimage measurable_edgeSet)).compl
    refine (ae_cond_mem ((measurable_edgeSet_inter E₁ hT).inter hm)).mono fun G hG ↦ ?_
    refine congrArg Finset.card (Finset.filter_congr fun z hz ↦ ?_)
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hv ↦ hG.2 z hz ⟨h, hv⟩⟩⟩
  refine ⟨hbase.aemeasurable.congr hae.symm, ?_⟩
  rw [Measure.map_congr hae, hbase.map_eq]

/-- **Upper-tail stochastic domination under pair-exclusion (`p(1-p)/(1-p^2) ≤ p`)**: conditioned
on `A ∩ {G | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}`, `#{z ∈ S | G.Adj u z}` is upper-tail dominated
by `Bin(#S, p)`. -/
theorem binomialRandom_real_cond_pairExclusion_adj_ge_le_binomial {V : Type*} [Countable V]
    (p : unitInterval) {u v : V} (huv : u ≠ v)
    {S : Finset V} (huS : u ∉ S) (hvS : v ∉ S) {E₁ : Set (Sym2 V)}
    (hdisjE : ∀ z ∈ S, s(u, z) ∉ E₁ ∧ s(v, z) ∉ E₁) {T : Set (Set (Sym2 V))}
    (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩
      {G : SimpleGraph V | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}) ≠ 0)
    (t : ℕ) :
    (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩
      {G : SimpleGraph V | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}]).real
        {G : SimpleGraph V | t ≤ #(S.filter fun z ↦ G.Adj u z)} ≤
      Bin(#S, p).real (Set.Ici t) := by
  have hlaw := hasLaw_card_adj_cond_pairExclusion_binomialRandom p huv huS hvS hdisjE hT hpos
  rw [hlaw.measureReal_eq measurableSet_Ici]
  exact binomial_real_Ici_monotone_prob (#S) (exclAdjProb_le p) t

/-- **Chernoff upper-tail bound under pair-exclusion (`p(1-p)/(1-p^2) ≤ p`)**: for `δ ∈ [0, 1]`,
conditioned on `A ∩ {G | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}`, the probability that
`#{z ∈ S | G.Adj u z} ≥ (1 + δ) * p * #S` is at most `exp (-p * #S * δ^2 / 3)`. -/
theorem binomialRandom_real_cond_pairExclusion_adj_ge_le_exp {V : Type*} [Countable V]
    (p : unitInterval) {u v : V} (huv : u ≠ v)
    {S : Finset V} (huS : u ∉ S) (hvS : v ∉ S) {E₁ : Set (Sym2 V)}
    (hdisjE : ∀ z ∈ S, s(u, z) ∉ E₁ ∧ s(v, z) ∉ E₁) {T : Set (Set (Sym2 V))}
    (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩
      {G : SimpleGraph V | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}) ≠ 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩
      {G : SimpleGraph V | ∀ z ∈ S, ¬ (G.Adj u z ∧ G.Adj v z)}]).real
        {G : SimpleGraph V |
          (1 + δ) * ((p : ℝ) * #S) ≤ (#(S.filter fun z ↦ G.Adj u z) : ℝ)} ≤
      Real.exp (-((p : ℝ) * #S) * δ ^ 2 / 3) := by
  have hlaw := hasLaw_card_adj_cond_pairExclusion_binomialRandom p huv huS hvS hdisjE hT hpos
  rw [hlaw.measureReal_eq (p := fun k : ℕ ↦ (1 + δ) * ((p : ℝ) * #S) ≤ (k : ℝ)) (.of_discrete)]
  exact (binomial_real_cast_le_mono le_rfl (exclAdjProb_le p) _).trans
    (binomial_real_ge_one_add_mul_le_exp_div_three (#S) p hδ0 hδ1)

/-- **Bipartite star-cylinder binomial law (conditioned)**: for pairwise disjoint `Q, W, S` and
an `E₁`-determined positive-probability event disjoint from `{s(x, w) | x ∈ Q ∪ W, w ∈ S}`,
`#{w ∈ S | (∀ q ∈ Q, G.Adj q w) ∧ (∀ z ∈ W, ¬ G.Adj z w)}` has exact law
`Bin(#S, p ^ #Q * (σ p) ^ #W)`. -/
theorem hasLaw_card_starCylinder_cond_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) {Q W S : Finset V}
    (hQW : Disjoint Q W) (hQS : Disjoint Q S) (hWS : Disjoint W S)
    {E₁ : Set (Sym2 V)}
    (hdisjE : ∀ w ∈ S, (∀ q ∈ Q, s(q, w) ∉ E₁) ∧ (∀ z ∈ W, s(z, w) ∉ E₁))
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦
        #(S.filter fun w ↦ (∀ q ∈ Q, G.Adj q w) ∧ (∀ z ∈ W, ¬ G.Adj z w)))
      Bin(#S, p ^ #Q * (σ p) ^ #W)
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) := by
  classical
  let B : V → Finset (Sym2 V) := fun w ↦ Q.image (fun q ↦ s(q, w))
  let C : V → Finset (Sym2 V) := fun w ↦ W.image (fun z ↦ s(z, w))
  have hdiag : ∀ w ∈ S, (∀ e ∈ B w, ¬ e.IsDiag) ∧ (∀ e ∈ C w, ¬ e.IsDiag) := by
    intro w hw
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp he
      exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ Finset.disjoint_left.mp hQS hqQ (h ▸ hw)
    · obtain ⟨z, hzW, rfl⟩ := Finset.mem_image.mp he
      exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ Finset.disjoint_left.mp hWS hzW (h ▸ hw)
  have hBC : ∀ w ∈ S, Disjoint (B w) (C w) := by
    intro w hw
    rw [Finset.disjoint_left]
    intro e heB heC
    obtain ⟨q, hqQ, rfl⟩ := Finset.mem_image.mp heB
    obtain ⟨z, hzW, heq⟩ := Finset.mem_image.mp heC
    rcases Sym2.eq_iff.mp heq with ⟨hqz, _⟩ | ⟨_, hzq⟩
    · exact Finset.disjoint_left.mp hQW hqQ (hqz ▸ hzW)
    · exact Finset.disjoint_left.mp hQS hqQ (hzq.symm ▸ hw)
  have hdisj : (S : Set V).Pairwise (Function.onFun Disjoint fun w ↦
      ((B w : Set (Sym2 V)) ∪ (C w : Set (Sym2 V)))) := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro e hea heb
    have mem_end : ∀ w ∈ S, ∀ e ∈ (B w : Set (Sym2 V)) ∪ (C w : Set (Sym2 V)),
        ∃ x ∈ Q ∪ W, e = s(x, w) := by
      rintro w _ e (heB | heC)
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp heB
        exact ⟨q, Finset.mem_union_left W hq, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp heC
        exact ⟨z, Finset.mem_union_right Q hz, rfl⟩
    obtain ⟨x₁, hx₁, rfl⟩ := mem_end a ha e hea
    obtain ⟨x₂, _, heq⟩ := mem_end b hb s(x₁, a) heb
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
    · exact hab h
    · rcases Finset.mem_union.mp hx₁ with hx₁Q | hx₁W
      · exact Finset.disjoint_left.mp hQS hx₁Q (h1 ▸ hb)
      · exact Finset.disjoint_left.mp hWS hx₁W (h1 ▸ hb)
  have hcard : ∀ w ∈ S, #(B w) = #Q ∧ #(C w) = #W := by
    intro w hw
    refine ⟨Finset.card_image_of_injOn ?_, Finset.card_image_of_injOn ?_⟩
    · intro x₁ hx₁ x₂ hx₂ h
      rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨hx₁w, _⟩
      · rfl
      · exfalso; exact Finset.disjoint_left.mp hQS hx₁ (hx₁w ▸ hw)
    · intro x₁ hx₁ x₂ hx₂ h
      rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨hx₁w, _⟩
      · rfl
      · exfalso; exact Finset.disjoint_left.mp hWS hx₁ (hx₁w ▸ hw)
  have hdisjE' : ∀ w ∈ S, Disjoint ((B w : Set (Sym2 V)) ∪ (C w : Set (Sym2 V))) E₁ := by
    intro w hw
    rw [Set.disjoint_left]
    rintro e (heB | heC) heE
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp heB
      exact (hdisjE w hw).1 q hq heE
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp heC
      exact (hdisjE w hw).2 z hz heE
  have hlaw := hasLaw_ncard_filter_cylinder_cond_binomialRandom p S B C #Q #W hdiag hBC hdisj
    hcard hdisjE' hT hpos
  have heq : (fun G : SimpleGraph V ↦
      ({w ∈ (S : Set V) | (B w : Set (Sym2 V)) ⊆ G.edgeSet ∧
        Disjoint (C w : Set (Sym2 V)) G.edgeSet}).ncard) =
      fun G ↦ #(S.filter fun w ↦ (∀ q ∈ Q, G.Adj q w) ∧ (∀ z ∈ W, ¬ G.Adj z w)) := by
    funext G
    rw [card_filter_eq_ncard]
    congr 1; ext w
    simp [B, C, Set.subset_def, Set.disjoint_left]
  rw [← heq]
  exact hlaw

/-- **Bipartite star-cylinder binomial law (unconditional)** for pairwise disjoint `Q, W, S`. -/
theorem hasLaw_card_starCylinder_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) {Q W S : Finset V}
    (hQW : Disjoint Q W) (hQS : Disjoint Q S) (hWS : Disjoint W S) :
    HasLaw (fun G : SimpleGraph V ↦
        #(S.filter fun w ↦ (∀ q ∈ Q, G.Adj q w) ∧ (∀ z ∈ W, ¬ G.Adj z w)))
      Bin(#S, p ^ #Q * (σ p) ^ #W) G(V, p) := by
  have hpre : (fun G : SimpleGraph V ↦ G.edgeSet ∩ ∅) ⁻¹' Set.univ = Set.univ := rfl
  have hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ ∅) ⁻¹' Set.univ) ≠ 0 := by
    rw [hpre, measure_univ]; exact one_ne_zero
  have hcond := hasLaw_card_starCylinder_cond_binomialRandom p hQW hQS hWS
    (E₁ := ∅) (fun _ _ ↦ ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩) MeasurableSet.univ hpos
  rwa [hpre, cond_univ] at hcond

/-- **Fixed-endpoint edge-reveal law (conditioned)**: conditioning `G(V, p)` on any
`E₁`-determined positive-probability event disjoint from `{s(w, z) | z ∈ S}` (`w ∉ S`) preserves
the exact `Bin(#S, p)` law of `#{z ∈ S | G.Adj w z}`. -/
theorem hasLaw_card_fixedEndpointAdj_cond_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) (w : V) {S : Finset V}
    (hw : w ∉ S) {E₁ : Set (Sym2 V)} (hdisjE : ∀ z ∈ S, s(w, z) ∉ E₁)
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ #(S.filter fun z ↦ G.Adj w z)) Bin(#S, p)
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) := by
  have hdisjE' : ∀ z ∈ S,
      (∀ q ∈ ({w} : Finset V), s(q, z) ∉ E₁) ∧ (∀ x ∈ (∅ : Finset V), s(x, z) ∉ E₁) := by
    intro z hz
    refine ⟨fun q hq ↦ ?_, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
    rw [Finset.mem_singleton] at hq
    exact hq ▸ hdisjE z hz
  have hlaw := hasLaw_card_starCylinder_cond_binomialRandom (Q := {w}) (W := ∅) p
    (Finset.disjoint_empty_right {w}) (Finset.disjoint_singleton_left.mpr hw)
    (Finset.disjoint_empty_left S) hdisjE' hT hpos
  simpa using hlaw

/-- **Fixed-endpoint edge-reveal law (unconditional)**: for `w ∉ S`, the number of neighbors of `w`
in `S` under `G(V, p)` has exact law `Bin(#S, p)`. -/
theorem hasLaw_card_fixedEndpointAdj_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) (w : V) {S : Finset V}
    (hw : w ∉ S) :
    HasLaw (fun G : SimpleGraph V ↦ #(S.filter fun z ↦ G.Adj w z)) Bin(#S, p) G(V, p) := by
  have hpre : (fun G : SimpleGraph V ↦ G.edgeSet ∩ ∅) ⁻¹' Set.univ = Set.univ := rfl
  have hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ ∅) ⁻¹' Set.univ) ≠ 0 := by
    rw [hpre, measure_univ]; exact one_ne_zero
  have hcond := hasLaw_card_fixedEndpointAdj_cond_binomialRandom p w hw
    (E₁ := ∅) (fun _ _ h ↦ h) MeasurableSet.univ hpos
  rwa [hpre, cond_univ] at hcond

/-- Fixed-endpoint edge-reveal Chernoff upper-tail bound under `E₁`-conditioning. -/
theorem binomialRandom_real_cond_fixedEndpointAdj_ge_le_exp {V : Type*} [Countable V]
    (p : unitInterval) (w : V) {S : Finset V}
    (hw : w ∉ S) {E₁ : Set (Sym2 V)} (hdisjE : ∀ z ∈ S, s(w, z) ∉ E₁)
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]).real
        {G : SimpleGraph V | (1 + δ) * ((p : ℝ) * #S) ≤ (#(S.filter fun z ↦ G.Adj w z) : ℝ)} ≤
      Real.exp (-((p : ℝ) * #S) * δ ^ 2 / 3) := by
  have _ : IsProbabilityMeasure
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) :=
    cond_isProbabilityMeasure hpos
  exact measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
    (hasLaw_card_fixedEndpointAdj_cond_binomialRandom p w hw hdisjE hT hpos) hδ0 hδ1

/-- Fixed-endpoint edge-reveal Chernoff lower-tail bound under `E₁`-conditioning. -/
theorem binomialRandom_real_cond_fixedEndpointAdj_le_le_exp {V : Type*} [Countable V]
    (p : unitInterval) (w : V) {S : Finset V}
    (hw : w ∉ S) {E₁ : Set (Sym2 V)} (hdisjE : ∀ z ∈ S, s(w, z) ∉ E₁)
    {T : Set (Set (Sym2 V))} (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T) ≠ 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]).real
        {G : SimpleGraph V | (#(S.filter fun z ↦ G.Adj w z) : ℝ) ≤ (1 - δ) * ((p : ℝ) * #S)} ≤
      Real.exp (-((p : ℝ) * #S) * δ ^ 2 / 2) := by
  have _ : IsProbabilityMeasure
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T]) :=
    cond_isProbabilityMeasure hpos
  exact measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
    (hasLaw_card_fixedEndpointAdj_cond_binomialRandom p w hw hdisjE hT hpos) hδ0

/-- **Fixed third-endpoint reveal under pair-exclusion conditioning**: if `w ∉ {u, v}`, `w ∉ T'`,
and `w ∉ S`, conditioning on an `E₁`-event intersected with
`{G | ∀ z ∈ T', ¬(G.Adj u z ∧ G.Adj v z)}` (`E₁` avoiding `{s(w, z) | z ∈ S}`) preserves the exact
`Bin(#S, p)` law of `#{z ∈ S | G.Adj w z}`. -/
theorem hasLaw_card_fixedEndpointAdj_cond_pairExclusion_binomialRandom {V : Type*} [Countable V]
    (p : unitInterval) {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) {S T' : Finset V} (hwS : w ∉ S) (hwT : w ∉ T')
    {E₁ : Set (Sym2 V)} (hdisjE : ∀ z ∈ S, s(w, z) ∉ E₁) {T : Set (Set (Sym2 V))}
    (hT : MeasurableSet T)
    (hpos : G(V, p) ((fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩
      {G : SimpleGraph V | ∀ z ∈ T', ¬ (G.Adj u z ∧ G.Adj v z)}) ≠ 0) :
    HasLaw (fun G : SimpleGraph V ↦ #(S.filter fun z ↦ G.Adj w z)) Bin(#S, p)
      (G(V, p)[|(fun G : SimpleGraph V ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩
        {G : SimpleGraph V | ∀ z ∈ T', ¬ (G.Adj u z ∧ G.Adj v z)}]) := by
  classical
  let E_excl : Set (Sym2 V) := ⋃ z ∈ T', ({s(u, z), s(v, z)} : Set (Sym2 V))
  let E' : Set (Sym2 V) := E₁ ∪ E_excl
  have hdisj' : ∀ z ∈ S, s(w, z) ∉ E' := by
    rintro z hz (h1 | h2)
    · exact hdisjE z hz h1
    · simp only [E_excl, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      obtain ⟨z', hz', hz'eq⟩ := h2
      rcases hz'eq with h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hwu h1
      · exact hwT (h1 ▸ hz')
      · exact hwv h1
      · exact hwT (h1 ▸ hz')
  let P_ev : Set (SimpleGraph V) :=
    (fun G ↦ G.edgeSet ∩ E₁) ⁻¹' T ∩ {G | ∀ z ∈ T', ¬ (G.Adj u z ∧ G.Adj v z)}
  let S' : Set (Set (Sym2 V)) :=
    {K : Set (Sym2 V) | K ∩ E₁ ∈ T ∧ ∀ z ∈ T', ¬ (s(u, z) ∈ K ∧ s(v, z) ∈ K)}
  have hSm : MeasurableSet S' := by
    have h1 : MeasurableSet {K : Set (Sym2 V) | K ∩ E₁ ∈ T} :=
      (measurable_inter_const E₁) hT
    have h2 : MeasurableSet {K : Set (Sym2 V) | ∀ z ∈ T', ¬ (s(u, z) ∈ K ∧ s(v, z) ∈ K)} := by
      have heq : {K : Set (Sym2 V) | ∀ z ∈ T', ¬ (s(u, z) ∈ K ∧ s(v, z) ∈ K)} =
          ⋂ z ∈ T', ({K : Set (Sym2 V) | s(u, z) ∈ K} ∩
            {K : Set (Sym2 V) | s(v, z) ∈ K})ᶜ := by ext K; simp [imp_iff_not_or]
      rw [heq]
      exact T'.measurableSet_biInter fun z _ ↦
        ((measurableSet_mem s(u, z)).inter (measurableSet_mem s(v, z))).compl
    exact h1.inter h2
  have hpre : P_ev = (fun G : SimpleGraph V ↦ G.edgeSet ∩ E') ⁻¹' S' := by
    ext G
    simp only [P_ev, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, S']
    have hinter : G.edgeSet ∩ E' ∩ E₁ = G.edgeSet ∩ E₁ := by
      ext e; simp [E', and_comm]; tauto
    rw [hinter]
    refine and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ ?_
    have hsu : s(u, z) ∈ E' := Or.inr (Set.mem_biUnion hz (Set.mem_insert _ _))
    have hsv : s(v, z) ∈ E' := Or.inr (Set.mem_biUnion hz (Set.mem_insert_of_mem _ rfl))
    simp [hsu, hsv]
  change G(V, p) P_ev ≠ 0 at hpos
  change HasLaw _ _ (G(V, p)[|P_ev])
  rw [hpre] at hpos ⊢
  exact hasLaw_card_fixedEndpointAdj_cond_binomialRandom p w hwS hdisj' hSm hpos

end PairExclusionConditioning

end SimpleGraph
