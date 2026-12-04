module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Moments.Variance

import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Data.Sym.Card
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Subgraph Variance Lower Bounds and Connected Quadruple Moment Bounds in `G(V, p)`

Combinatorial lower bounds on the variance of non-induced subgraph copy counts `G.copyCount G₀` in
Mathlib's binomial random graph `G(V, p)` in terms of Ruciński's minimum subgraph expectation `Ψ`,
together with `Setoid`-quotient upper bounds for sums over edge-connected 4-tuples of embeddings
`W ↪ V`.

## Main definitions

* `PaperLib.SimpleGraph.edgeCoords`: image in `ℕ` of the edges of `G₀` under a vertex embedding
  `f : W ↪ V` and an edge-coordinate embedding `φ`.
* `PaperLib.SimpleGraph.IsConnectedQuadruple`: predicate asserting that a 4-tuple of embeddings
  `f : Fin 4 → (W ↪ V)` cannot be partitioned into two nonempty edge-disjoint subcollections.

## Main results

* `PaperLib.SimpleGraph.copyCount_mul_card_aut_eq_sum_ite`: expresses `copyCount` weighted by
  `|Aut(G₀)|` as the sum of subgraph-containment indicators over vertex embeddings `W ↪ V`.
* `PaperLib.SimpleGraph.binomialRandom_real_subset_edgeSet`: exact probability `(p : ℝ) ^ #S` that
  `G(V, p)` contains all edges in a finset `S` of non-diagonal pairs.
* `PaperLib.SimpleGraph.cov_indicator_map_le_binomialRandom`: exact covariance formula for two
  subgraph-containment indicators under `G(V, p)`, with nonnegativity and overlap lower bounds.
* `PaperLib.SimpleGraph.exists_variance_copyCount_ge`: Janson–Łuczak–Ruciński variance lower bound
  `Var[copyCount G₀; G(V, p)] ≥ c(G₀) * (1 - p) * (n^{v₀} p^{e₀})^2 / Ψ` across all `|W| ≤ |V|`
  and `p ∈ (0, 1)`.
* `PaperLib.SimpleGraph.exists_connected_quadruple_sum_le`: connected 4-tuple diagram bound
  `∑_{connected f} p^{|⋃ i, E(f_i)|} ≤ C(G₀) * (n^{v₀} p^{e₀})^4 / Ψ^3`.

## References

* A. Ruciński (1988), "When are small subgraphs of a random graph normally distributed?",
  *Probab. Theory Related Fields* 78, 1–10, doi:10.1007/BF00718031.
* S. Janson, T. Łuczak, and A. Ruciński (2000), *Random Graphs*, Wiley, Ch. 3,
  ISBN:978-0-471-17541-4.
-/

public section

noncomputable section

open Finset Function MeasureTheory ProbabilityTheory SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Edge coordinates -/

/-- Edge coordinates in `ℕ` associated to an embedding `f : W ↪ V` of a finite pattern graph `G₀`
with respect to an edge-coordinate injection `φ`. -/
def edgeCoords {V W : Type*} [Finite W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ)
    (G₀ : SimpleGraph W) (f : W ↪ V) : Finset ℕ := by
  classical
  exact (Set.toFinite G₀.edgeSet).toFinset.attach.image fun ⟨e, he⟩ ↦
    φ ⟨Sym2.map f e, by
      induction e using Sym2.ind with | _ u v =>
      simp [Sym2.mk_isDiag_iff, f.injective.ne (G₀.ne_of_adj ((Set.Finite.mem_toFinset _).mp he))]⟩

/-- A 4-tuple of embeddings `f : Fin 4 → (W ↪ V)` is edge-connected if every nonempty proper
subset of `Fin 4` shares at least one edge coordinate with its complement. -/
def IsConnectedQuadruple {V W : Type*} [Finite W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ)
    (G₀ : SimpleGraph W) (f : Fin 4 → (W ↪ V)) : Prop :=
  ∀ T : Finset (Fin 4), T.Nonempty → T ≠ Finset.univ →
    ∃ i ∈ T, ∃ j ∉ T, ¬ Disjoint (edgeCoords φ G₀ (f i)) (edgeCoords φ G₀ (f j))

/-- Decidability of `IsConnectedQuadruple` from finiteness of `Fin 4`. -/
instance instDecidableIsConnectedQuadruple {V W : Type*} [Finite W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (G₀ : SimpleGraph W) (f : Fin 4 → (W ↪ V)) :
    Decidable (IsConnectedQuadruple φ G₀ f) :=
  inferInstanceAs (Decidable (∀ T : Finset (Fin 4), T.Nonempty → T ≠ Finset.univ →
    ∃ i ∈ T, ∃ j ∉ T, ¬ Disjoint (edgeCoords φ G₀ (f i)) (edgeCoords φ G₀ (f j))))

/-- Expansion of `IsConnectedQuadruple`. -/
theorem isConnectedQuadruple_iff {V W : Type*} [Finite W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (G₀ : SimpleGraph W) (f : Fin 4 → (W ↪ V)) :
    IsConnectedQuadruple φ G₀ f ↔
      ∀ T : Finset (Fin 4), T.Nonempty → T ≠ Finset.univ →
        ∃ i ∈ T, ∃ j ∉ T, ¬ Disjoint (edgeCoords φ G₀ (f i)) (edgeCoords φ G₀ (f j)) :=
  Iff.rfl

/-- Membership characterization for `edgeCoords`. -/
theorem mem_edgeCoords {V W : Type*} [Finite W] {φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ}
    {G₀ : SimpleGraph W} {f : W ↪ V} {k : ℕ} :
    k ∈ edgeCoords φ G₀ f ↔
      ∃ e ∈ G₀.edgeSet, ∃ h : ¬ (Sym2.map f e).IsDiag, φ ⟨Sym2.map f e, h⟩ = k := by
  classical
  constructor
  · intro hk; rw [edgeCoords, Finset.mem_image] at hk
    obtain ⟨⟨e, he⟩, _, rfl⟩ := hk; exact ⟨e, (Set.Finite.mem_toFinset _).mp he, _, rfl⟩
  · rintro ⟨e, he, _, rfl⟩; rw [edgeCoords, Finset.mem_image]
    exact ⟨⟨e, (Set.Finite.mem_toFinset _).mpr he⟩, Finset.mem_attach _ _, rfl⟩

/-- The number of edge coordinates of an embedding `f : W ↪ V` equals `G₀.edgeSet.ncard`. -/
theorem card_edgeCoords {V W : Type*} [Finite W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ)
    (G₀ : SimpleGraph W) (f : W ↪ V) :
    (edgeCoords φ G₀ f).card = G₀.edgeSet.ncard := by
  classical
  rw [edgeCoords, Finset.card_image_of_injOn, Finset.card_attach, ← Set.ncard_eq_toFinset_card]
  rintro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h
  exact Subtype.ext (Sym2.map.injective f.injective (congrArg Subtype.val (φ.injective h)))

/-- If `G₀` has at least one edge, then `edgeCoords φ G₀ f` is nonempty. -/
theorem edgeCoords_nonempty {V W : Type*} [Finite W] (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ)
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) (f : W ↪ V) :
    (edgeCoords φ G₀ f).Nonempty := by
  obtain ⟨e, he⟩ := SimpleGraph.edgeSet_nonempty.mpr hG₀
  have hnd : ¬ (Sym2.map f e).IsDiag := by
    induction e using Sym2.ind with | _ u v =>
    simp [Sym2.mk_isDiag_iff, f.injective.ne (G₀.ne_of_adj he)]
  exact ⟨φ ⟨Sym2.map f e, hnd⟩, mem_edgeCoords.mpr ⟨e, he, hnd, rfl⟩⟩

/-! ### Subgraph copy counts and `G(V, p)` probability identities -/

private def mappedEdgePairs {V W : Type*} [Finite W] (G₀ : SimpleGraph W) (f : W ↪ V) :
    Finset {e : Sym2 V // ¬ e.IsDiag} := by
  classical
  exact (Set.toFinite G₀.edgeSet).toFinset.attach.image fun ⟨e, he⟩ ↦
    ⟨Sym2.map f e, by
      induction e using Sym2.ind with | _ u v =>
      simp [Sym2.mk_isDiag_iff, f.injective.ne (G₀.ne_of_adj ((Set.Finite.mem_toFinset _).mp he))]⟩

private lemma mem_mappedEdgePairs {V W : Type*} [Finite W] {G₀ : SimpleGraph W} {f : W ↪ V}
    {x : {e : Sym2 V // ¬ e.IsDiag}} :
    x ∈ mappedEdgePairs G₀ f ↔ x.1 ∈ (G₀.map f).edgeSet := by
  classical
  rw [mappedEdgePairs, Finset.mem_image, SimpleGraph.edgeSet_map]
  exact ⟨fun ⟨⟨e, he⟩, _, hx⟩ ↦ ⟨e, (Set.Finite.mem_toFinset _).mp he, congrArg Subtype.val hx⟩,
    fun ⟨e, he, heq⟩ ↦ ⟨⟨e, (Set.Finite.mem_toFinset _).mpr he⟩, Finset.mem_attach _ _,
      Subtype.ext heq⟩⟩

private lemma card_mappedEdgePairs {V W : Type*} [Finite W] (G₀ : SimpleGraph W) (f : W ↪ V) :
    (mappedEdgePairs G₀ f).card = G₀.edgeSet.ncard := by
  classical
  rw [mappedEdgePairs, Finset.card_image_of_injOn, Finset.card_attach,
    ← Set.ncard_eq_toFinset_card]
  rintro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h
  exact Subtype.ext (Sym2.map.injective f.injective (congrArg Subtype.val h))

private lemma map_le_iff_forall_mappedEdgePairs {V W : Type*} [Finite W]
    (G₀ : SimpleGraph W) (f : W ↪ V) (G : SimpleGraph V) :
    G₀.map f ≤ G ↔ ∀ e ∈ mappedEdgePairs G₀ f, e.1 ∈ G.edgeSet := by
  rw [← SimpleGraph.edgeSet_subset_edgeSet]
  exact ⟨fun hsub _ he ↦ hsub (mem_mappedEdgePairs.mp he),
    fun h e he ↦ h ⟨e, (G₀.map f).not_isDiag_of_mem_edgeSet he⟩ (mem_mappedEdgePairs.mpr he)⟩

private lemma card_inter_mappedEdgePairs {V W : Type*} [Finite W] [DecidableEq V]
    (G₀ : SimpleGraph W) (f g : W ↪ V) :
    (mappedEdgePairs G₀ f ∩ mappedEdgePairs G₀ g).card =
      ((G₀.map f).edgeSet ∩ (G₀.map g).edgeSet).ncard := by
  have himg : (Subtype.val '' ((mappedEdgePairs G₀ f ∩ mappedEdgePairs G₀ g :
      Finset {e : Sym2 V // ¬ e.IsDiag}) : Set {e : Sym2 V // ¬ e.IsDiag})) =
      (G₀.map f).edgeSet ∩ (G₀.map g).edgeSet := by
    ext e
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_inter, Subtype.exists, mem_mappedEdgePairs]
    exact ⟨fun ⟨_, _, h, heq⟩ ↦ heq ▸ h,
      fun ⟨hf, hg⟩ ↦ ⟨e, (G₀.map f).not_isDiag_of_mem_edgeSet hf, ⟨hf, hg⟩, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

private lemma card_union_mappedEdgePairs {V W : Type*} [Finite W] [DecidableEq V]
    (G₀ : SimpleGraph W) (f g : W ↪ V) :
    (mappedEdgePairs G₀ f ∪ mappedEdgePairs G₀ g).card =
      2 * G₀.edgeSet.ncard - ((G₀.map f).edgeSet ∩ (G₀.map g).edgeSet).ncard := by
  have h := Finset.card_union_add_card_inter (mappedEdgePairs G₀ f) (mappedEdgePairs G₀ g)
  rw [card_mappedEdgePairs, card_mappedEdgePairs, card_inter_mappedEdgePairs] at h; omega

private lemma ncard_inter_mapped_le {V W : Type*} [Finite W] (G₀ : SimpleGraph W) (f g : W ↪ V) :
    ((G₀.map f).edgeSet ∩ (G₀.map g).edgeSet).ncard ≤ G₀.edgeSet.ncard := by
  classical
  rw [← card_inter_mappedEdgePairs, ← card_mappedEdgePairs G₀ f]
  exact Finset.card_le_card Finset.inter_subset_left

/-- The unlabelled copy count `G.copyCount G₀` multiplied by `|Aut(G₀)|` equals the sum over
embeddings `f : W ↪ V` of the indicator of `G₀.map f ≤ G`. -/
theorem copyCount_mul_card_aut_eq_sum_ite {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (G₀ : SimpleGraph W) [DecidablePred fun f : W ↪ V ↦ G₀.map f ≤ G] :
    (G.copyCount G₀ : ℝ) * (Nat.card (G₀ ≃g G₀) : ℝ) =
      ∑ f : W ↪ V, if G₀.map f ≤ G then (1 : ℝ) else 0 := by
  classical
  have hnat : G.copyCount G₀ * Nat.card (G₀ ≃g G₀) =
      ∑ f : W ↪ V, if G₀.map f ≤ G then 1 else 0 := by
    rw [SimpleGraph.copyCount_mul_card_aut, ← SimpleGraph.card_injective_hom_eq_labelledCopyCount,
      SimpleGraph.card_injective_hom_eq_sum_map_le]
    exact Finset.sum_congr rfl fun f _ ↦ by by_cases h : G₀.map f ≤ G <;> simp [h]
  exact_mod_cast hnat

private lemma measurableSet_forall_edgeSet {V : Type*} (S : Finset {e : Sym2 V // ¬ e.IsDiag}) :
    MeasurableSet {G : SimpleGraph V | ∀ e ∈ S, e.1 ∈ G.edgeSet} := by
  rw [show {G : SimpleGraph V | ∀ e ∈ S, e.1 ∈ G.edgeSet} =
      ⋂ e ∈ S, {G : SimpleGraph V | e.1 ∈ G.edgeSet} from by ext G; simp]
  refine Finset.measurableSet_biInter S fun ⟨e, _⟩ _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  rw [show {G : SimpleGraph V | s(u, v) ∈ G.edgeSet} =
      (fun G : SimpleGraph V ↦ G.Adj u v) ⁻¹' {True} from by ext G; simp]
  exact (measurableSet_singleton True).preimage
    ((measurable_pi_apply v).comp ((measurable_pi_apply u).comp SimpleGraph.measurable_adj))

/-- In `G(V, p)`, the probability that every edge in a finset `S` of non-diagonal pairs is
present equals `(p : ℝ) ^ S.card`. -/
theorem binomialRandom_real_subset_edgeSet {V : Type*} [Finite V] (p : unitInterval)
    (S : Finset {e : Sym2 V // ¬ e.IsDiag}) :
    (G(V, p)).real {G : SimpleGraph V | ∀ e ∈ S, e.1 ∈ G.edgeSet} = (p : ℝ) ^ S.card := by
  classical
  cases nonempty_fintype V
  let gOf (T : Finset {e : Sym2 V // ¬ e.IsDiag}) : SimpleGraph V :=
    SimpleGraph.fromEdgeSet (Subtype.val '' ((S ∪ T : Finset {e : Sym2 V // ¬ e.IsDiag}) :
      Set {e : Sym2 V // ¬ e.IsDiag}))
  have hedge : ∀ T, (gOf T).edgeSet =
      Subtype.val '' ((S ∪ T : Finset {e : Sym2 V // ¬ e.IsDiag}) :
        Set {e : Sym2 V // ¬ e.IsDiag}) := fun T ↦ by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
    exact Set.disjoint_left.mpr fun _ ⟨⟨_, hnd⟩, _, rfl⟩ ↦ hnd
  have hpart : {G : SimpleGraph V | ∀ e ∈ S, e.1 ∈ G.edgeSet} =
      ⋃ T ∈ Sᶜ.powerset, ({gOf T} : Set (SimpleGraph V)) := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powerset,
      Finset.subset_compl_iff_disjoint_left, Set.mem_singleton_iff]
    constructor
    · intro hG
      refine ⟨Sᶜ.filter (fun e ↦ e.1 ∈ G.edgeSet), Finset.disjoint_left.mpr fun e he hm ↦
        Finset.mem_compl.mp (Finset.mem_filter.mp hm).1 he, ?_⟩
      rw [← SimpleGraph.edgeSet_inj, hedge]; ext e
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_union, Finset.mem_filter,
        Finset.mem_compl, Subtype.exists]
      constructor
      · intro he; have hnd := G.not_isDiag_of_mem_edgeSet he
        by_cases hs : ⟨e, hnd⟩ ∈ S
        · exact ⟨e, hnd, Or.inl hs, rfl⟩
        · exact ⟨e, hnd, Or.inr ⟨hs, he⟩, rfl⟩
      · rintro ⟨e', hnd, (hs | ⟨_, he⟩), rfl⟩ <;> [exact hG ⟨e', hnd⟩ hs; exact he]
    · rintro ⟨T, _, rfl⟩ e he; rw [hedge]
      exact ⟨e, Finset.mem_coe.mpr (Finset.mem_union_left T he), rfl⟩
  have hdisj : Set.PairwiseDisjoint (Sᶜ.powerset : Set (Finset {e : Sym2 V // ¬ e.IsDiag}))
      fun T ↦ ({gOf T} : Set (SimpleGraph V)) := by
    intro T₁ hT₁ T₂ hT₂ hne
    change Disjoint ({gOf T₁} : Set (SimpleGraph V)) {gOf T₂}
    rw [Set.disjoint_singleton]; intro heq; apply hne
    have h₁ := Finset.subset_compl_iff_disjoint_left.mp (Finset.mem_powerset.mp hT₁)
    have h₂ := Finset.subset_compl_iff_disjoint_left.mp (Finset.mem_powerset.mp hT₂)
    have hfin : S ∪ T₁ = S ∪ T₂ := Finset.coe_inj.mp (Set.image_injective.mpr Subtype.val_injective
      (by simpa [hedge] using congrArg SimpleGraph.edgeSet heq))
    rw [← (by simp [h₁.sdiff_eq_right] : (S ∪ T₁) \ S = T₁),
      ← (by simp [h₂.sdiff_eq_right] : (S ∪ T₂) \ S = T₂), hfin]
  have hcard_compl : (Nat.card V).choose 2 = S.card + Sᶜ.card := by
    rw [Nat.card_eq_fintype_card, ← Sym2.card_subtype_not_diag, Finset.card_add_card_compl]
  rw [hpart, MeasureTheory.measureReal_biUnion_finset hdisj fun T _ ↦ by
    rw [show ({gOf T} : Set (SimpleGraph V)) = SimpleGraph.Adj ⁻¹' {(gOf T).Adj} from by
      ext G'; rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff,
        SimpleGraph.ext_iff]]
    exact (measurableSet_singleton _).preimage SimpleGraph.measurable_adj]
  calc ∑ T ∈ Sᶜ.powerset, (G(V, p)).real {gOf T}
      = ∑ T ∈ Sᶜ.powerset, (p : ℝ) ^ (S.card + T.card) * (1 - (p : ℝ)) ^ (Sᶜ.card - T.card) :=
        Finset.sum_congr rfl fun T hT ↦ by
          have hncard : (gOf T).edgeSet.ncard = S.card + T.card := by
            rw [hedge, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
              Finset.card_union_of_disjoint
                (Finset.subset_compl_iff_disjoint_left.mp (Finset.mem_powerset.mp hT))]
          rw [MeasureTheory.measureReal_def, SimpleGraph.binomialRandom_singleton,
            ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal,
            ENNReal.coe_toReal, unitInterval.coe_toNNReal, unitInterval.coe_toNNReal,
            unitInterval.coe_symm_eq, hncard, hcard_compl]
          congr 2; omega
    _ = (p : ℝ) ^ S.card *
          ∑ T ∈ Sᶜ.powerset, (p : ℝ) ^ T.card * (1 - (p : ℝ)) ^ (Sᶜ.card - T.card) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ ↦ by rw [pow_add, mul_assoc]
    _ = (p : ℝ) ^ S.card := by rw [Finset.sum_pow_mul_eq_add_pow]; simp

private lemma indicator_mappedEdgePairs_eq_ite {V W : Type*} [Finite W]
    (G₀ : SimpleGraph W) (f : W ↪ V) [DecidablePred fun G : SimpleGraph V ↦ G₀.map f ≤ G] :
    {G : SimpleGraph V | ∀ e ∈ mappedEdgePairs G₀ f, e.1 ∈ G.edgeSet}.indicator
        (1 : SimpleGraph V → ℝ) =
      fun G : SimpleGraph V ↦ if G₀.map f ≤ G then (1 : ℝ) else 0 := by
  classical
  ext G
  by_cases h : G₀.map f ≤ G
  · rw [Set.indicator_of_mem ((map_le_iff_forall_mappedEdgePairs G₀ f G).mp h)]
    simp [h]
  · rw [Set.indicator_of_notMem (mt (map_le_iff_forall_mappedEdgePairs G₀ f G).mpr h)]
    simp [h]

private lemma memLp_indicator_map_le {V W : Type*} [Finite V] [Finite W]
    (G₀ : SimpleGraph W) (p : unitInterval) (f : W ↪ V)
    [DecidablePred fun G : SimpleGraph V ↦ G₀.map f ≤ G] :
    MemLp (fun G : SimpleGraph V ↦ if G₀.map f ≤ G then (1 : ℝ) else 0) 2 G(V, p) := by
  classical
  have hasm : AEStronglyMeasurable
      (fun G : SimpleGraph V ↦ if G₀.map f ≤ G then (1 : ℝ) else 0) G(V, p) := by
    rw [← indicator_mappedEdgePairs_eq_ite]
    exact aestronglyMeasurable_const.indicator (measurableSet_forall_edgeSet _)
  refine MemLp.of_bound hasm 1 (Filter.Eventually.of_forall fun G ↦ ?_)
  by_cases h : G₀.map f ≤ G <;> simp [h]

/-- Expectation of `G.copyCount G₀` under `G(V, p)`. -/
theorem integral_copyCount_binomialRandom {V W : Type*} [Fintype V] [Fintype W]
    (G₀ : SimpleGraph W) (p : unitInterval) :
    ∫ G : SimpleGraph V, (G.copyCount G₀ : ℝ) ∂G(V, p) =
      ((Fintype.card V).descFactorial (Fintype.card W) : ℝ) * (p : ℝ) ^ G₀.edgeSet.ncard /
        (Nat.card (G₀ ≃g G₀) : ℝ) := by
  classical
  have haut_pos : 0 < Nat.card (G₀ ≃g G₀) :=
    Nat.card_pos_iff.mpr ⟨⟨Iso.refl⟩, Finite.of_injective _ DFunLike.coe_injective⟩
  have hsum :
      ∫ G : SimpleGraph V, ((G.copyCount G₀ : ℝ) * (Nat.card (G₀ ≃g G₀) : ℝ)) ∂G(V, p) =
        ((Fintype.card V).descFactorial (Fintype.card W) : ℝ) * (p : ℝ) ^ G₀.edgeSet.ncard := by
    rw [show (fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ) * (Nat.card (G₀ ≃g G₀) : ℝ)) =
        fun G : SimpleGraph V ↦ ∑ f : W ↪ V, if G₀.map f ≤ G then (1 : ℝ) else 0 from
        funext fun G ↦ copyCount_mul_card_aut_eq_sum_ite G G₀,
      MeasureTheory.integral_finsetSum _ fun f _ ↦
        (memLp_indicator_map_le G₀ p f).integrable one_le_two]
    calc ∑ f : W ↪ V, ∫ G : SimpleGraph V, (if G₀.map f ≤ G then (1 : ℝ) else 0) ∂G(V, p)
        = ∑ _ : W ↪ V, (p : ℝ) ^ G₀.edgeSet.ncard := Finset.sum_congr rfl fun f _ ↦ by
          rw [← indicator_mappedEdgePairs_eq_ite,
            MeasureTheory.integral_indicator_one (measurableSet_forall_edgeSet _),
            binomialRandom_real_subset_edgeSet, card_mappedEdgePairs]
      _ = ((Fintype.card V).descFactorial (Fintype.card W) : ℝ) * (p : ℝ) ^ G₀.edgeSet.ncard := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, nsmul_eq_mul]
  rw [integral_mul_const] at hsum
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr haut_pos.ne') hsum

/-- Exact covariance of two subgraph-containment indicators under `G(V, p)`. -/
theorem cov_indicator_map_le_binomialRandom {V W : Type*} [Finite V] [Finite W]
    (G₀ : SimpleGraph W) (p : unitInterval) (f g : W ↪ V)
    [DecidablePred fun G : SimpleGraph V ↦ G₀.map f ≤ G]
    [DecidablePred fun G : SimpleGraph V ↦ G₀.map g ≤ G] :
    cov[fun G : SimpleGraph V ↦ if G₀.map f ≤ G then (1 : ℝ) else 0,
        fun G : SimpleGraph V ↦ if G₀.map g ≤ G then (1 : ℝ) else 0; G(V, p)] =
      (p : ℝ) ^ (2 * G₀.edgeSet.ncard - ((G₀.map f).edgeSet ∩ (G₀.map g).edgeSet).ncard) *
        (1 - (p : ℝ) ^ ((G₀.map f).edgeSet ∩ (G₀.map g).edgeSet).ncard) := by
  classical
  rw [ProbabilityTheory.covariance_eq_sub
    (memLp_indicator_map_le G₀ p f) (memLp_indicator_map_le G₀ p g)]
  have hprod : ((fun G : SimpleGraph V ↦ if G₀.map f ≤ G then (1 : ℝ) else 0) *
        fun G : SimpleGraph V ↦ if G₀.map g ≤ G then (1 : ℝ) else 0) =
      {G : SimpleGraph V |
          ∀ e ∈ mappedEdgePairs G₀ f ∪ mappedEdgePairs G₀ g, e.1 ∈ G.edgeSet}.indicator
        (1 : SimpleGraph V → ℝ) := by
    ext G
    have hand : G ∈ {G : SimpleGraph V |
          ∀ e ∈ mappedEdgePairs G₀ f ∪ mappedEdgePairs G₀ g, e.1 ∈ G.edgeSet} ↔
        G₀.map f ≤ G ∧ G₀.map g ≤ G := by
      change (∀ e ∈ mappedEdgePairs G₀ f ∪ mappedEdgePairs G₀ g, e.1 ∈ G.edgeSet) ↔ _
      simp only [Finset.mem_union, map_le_iff_forall_mappedEdgePairs]
      exact ⟨fun h ↦ ⟨fun e he ↦ h e (.inl he), fun e he ↦ h e (.inr he)⟩,
        fun ⟨hf, hg⟩ e he ↦ he.elim (hf e) (hg e)⟩
    by_cases hf : G₀.map f ≤ G <;> by_cases hg : G₀.map g ≤ G
    · rw [Set.indicator_of_mem (hand.mpr ⟨hf, hg⟩)]; simp [hf, hg]
    · rw [Set.indicator_of_notMem (mt hand.mp fun ⟨_, h⟩ ↦ hg h)]; simp [hf, hg]
    · rw [Set.indicator_of_notMem (mt hand.mp fun ⟨h, _⟩ ↦ hf h)]; simp [hf, hg]
    · rw [Set.indicator_of_notMem (mt hand.mp fun ⟨h, _⟩ ↦ hf h)]; simp [hf, hg]
  have hxy : ∫ G : SimpleGraph V, ((fun G ↦ if G₀.map f ≤ G then (1 : ℝ) else 0) *
        fun G ↦ if G₀.map g ≤ G then (1 : ℝ) else 0) G ∂G(V, p) =
      (p : ℝ) ^ (2 * G₀.edgeSet.ncard - ((G₀.map f).edgeSet ∩ (G₀.map g).edgeSet).ncard) := by
    rw [hprod, MeasureTheory.integral_indicator_one (measurableSet_forall_edgeSet _),
      binomialRandom_real_subset_edgeSet, card_union_mappedEdgePairs]
  have hsingle : ∀ (h : W ↪ V) [DecidablePred fun G : SimpleGraph V ↦ G₀.map h ≤ G],
      ∫ G : SimpleGraph V, (if G₀.map h ≤ G then (1 : ℝ) else 0) ∂G(V, p) =
        (p : ℝ) ^ G₀.edgeSet.ncard := fun h _ ↦ by
    rw [← indicator_mappedEdgePairs_eq_ite,
      MeasureTheory.integral_indicator_one (measurableSet_forall_edgeSet _),
      binomialRandom_real_subset_edgeSet, card_mappedEdgePairs]
  rw [hxy, hsingle f, hsingle g, ← pow_add]
  have hm_le := (ncard_inter_mapped_le G₀ f g).trans (by omega : G₀.edgeSet.ncard ≤
    2 * G₀.edgeSet.ncard)
  rw [show G₀.edgeSet.ncard + G₀.edgeSet.ncard =
      (2 * G₀.edgeSet.ncard - ((G₀.map f).edgeSet ∩ (G₀.map g).edgeSet).ncard) +
        ((G₀.map f).edgeSet ∩ (G₀.map g).edgeSet).ncard by omega, pow_add]
  ring

/-- Every pair of subgraph-containment indicators has nonnegative covariance in `G(V, p)`. -/
theorem cov_indicator_map_le_binomialRandom_nonneg {V W : Type*} [Finite V] [Finite W]
    (G₀ : SimpleGraph W) (p : unitInterval) (f g : W ↪ V)
    [DecidablePred fun G : SimpleGraph V ↦ G₀.map f ≤ G]
    [DecidablePred fun G : SimpleGraph V ↦ G₀.map g ≤ G] :
    0 ≤ cov[fun G : SimpleGraph V ↦ if G₀.map f ≤ G then (1 : ℝ) else 0,
      fun G : SimpleGraph V ↦ if G₀.map g ≤ G then (1 : ℝ) else 0; G(V, p)] := by
  rw [cov_indicator_map_le_binomialRandom]
  exact mul_nonneg (pow_nonneg p.2.1 _) (sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2))

/-- Lower bound on the covariance of two subgraph-containment indicators sharing at least
`e_sub ≥ 1` edges. -/
theorem le_cov_indicator_map_le_binomialRandom {V W : Type*} [Finite V] [Finite W]
    (G₀ : SimpleGraph W) (p : unitInterval) (f g : W ↪ V)
    [DecidablePred fun G : SimpleGraph V ↦ G₀.map f ≤ G]
    [DecidablePred fun G : SimpleGraph V ↦ G₀.map g ≤ G] {e_sub : ℕ}
    (he₁ : 1 ≤ e_sub) (he₂ : e_sub ≤ ((G₀.map f).edgeSet ∩ (G₀.map g).edgeSet).ncard) :
    (1 - (p : ℝ)) * (p : ℝ) ^ (2 * G₀.edgeSet.ncard - e_sub) ≤
      cov[fun G : SimpleGraph V ↦ if G₀.map f ≤ G then (1 : ℝ) else 0,
        fun G : SimpleGraph V ↦ if G₀.map g ≤ G then (1 : ℝ) else 0; G(V, p)] := by
  rw [cov_indicator_map_le_binomialRandom, mul_comm (1 - (p : ℝ))]
  set m := ((G₀.map f).edgeSet ∩ (G₀.map g).edgeSet).ncard
  have h1 : 1 - (p : ℝ) ≤ 1 - (p : ℝ) ^ m := by
    have hpm : (p : ℝ) ^ m ≤ (p : ℝ) ^ 1 := pow_le_pow_of_le_one p.2.1 p.2.2 (he₁.trans he₂)
    linarith [pow_one (p : ℝ)]
  exact mul_le_mul (pow_le_pow_of_le_one p.2.1 p.2.2
    (Nat.sub_le_sub_left he₂ (2 * G₀.edgeSet.ncard))) h1 (sub_nonneg.mpr p.2.2) (pow_nonneg p.2.1 _)

/-! ### Ruciński's minimum subgraph expectation `Ψ` and variance lower bound -/

section MainBounds

universe u v

private lemma exists_min_subgraph_weight {W : Type v} [Finite W]
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) :
    let S := {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard}
    let f : G₀.Subgraph → ℝ := fun H ↦ (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard
    ∃ H₀ ∈ S, sInf (f '' S) = f H₀ ∧ 0 < sInf (f '' S) ∧ ∀ H ∈ S, sInf (f '' S) ≤ f H := by
  intro S f
  have hne : S.Nonempty := ⟨⊤, by
    change 1 ≤ (⊤ : G₀.Subgraph).edgeSet.ncard; rw [Subgraph.edgeSet_top]
    exact (Set.ncard_pos (Set.toFinite _)).mpr (SimpleGraph.edgeSet_nonempty.mpr hG₀)⟩
  have hfin : S.Finite := Set.toFinite S
  obtain ⟨H₀, hH₀_mem, hH₀_min⟩ := Finset.exists_min_image hfin.toFinset f
    (let ⟨H, hH⟩ := hne; ⟨H, hfin.mem_toFinset.mpr hH⟩)
  have hH₀ : H₀ ∈ S := hfin.mem_toFinset.mp hH₀_mem
  have hle : ∀ H ∈ S, f H₀ ≤ f H := fun H hH ↦ hH₀_min H (hfin.mem_toFinset.mpr hH)
  have hsInf : sInf (f '' S) = f H₀ :=
    le_antisymm (csInf_le (hfin.image f).bddBelow (Set.mem_image_of_mem f hH₀))
      (le_csInf (hne.image f) (by rintro y ⟨H, hH, rfl⟩; exact hle H hH))
  have hpos : 0 < sInf (f '' S) := by
    rw [hsInf]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
  exact ⟨H₀, hH₀, hsInf, hpos, fun H hH ↦ hsInf ▸ hle H hH⟩

private def extendPair {V : Type u} {W : Type v} {G₀ : SimpleGraph W} (H : G₀.Subgraph)
    (h : {w : W // w ∈ H.verts} ↪ V)
    (f_ext : {w : W // w ∉ H.verts} ↪ {v : V // v ∉ Set.range h}) : W ↪ V where
  toFun w := by classical exact if hw : w ∈ H.verts then h ⟨w, hw⟩ else (f_ext ⟨w, hw⟩).1
  inj' w₁ w₂ hw := by
    classical dsimp only at hw
    split_ifs at hw with hw₁ hw₂ hw₂
    · exact congrArg Subtype.val (h.injective hw)
    · exact ((f_ext ⟨w₂, hw₂⟩).2 ⟨⟨w₁, hw₁⟩, hw⟩).elim
    · exact ((f_ext ⟨w₁, hw₁⟩).2 ⟨⟨w₂, hw₂⟩, hw.symm⟩).elim
    · exact congrArg Subtype.val (f_ext.injective (Subtype.ext hw))

private lemma extendPair_mem {V : Type u} {W : Type v} {G₀ : SimpleGraph W} (H : G₀.Subgraph)
    (h : {w : W // w ∈ H.verts} ↪ V) (f_ext : {w : W // w ∉ H.verts} ↪ {v : V // v ∉ Set.range h})
    {w : W} (hw : w ∈ H.verts) : extendPair H h f_ext w = h ⟨w, hw⟩ := by
  classical dsimp only [extendPair, DFunLike.coe]; split_ifs; rfl

private lemma extendPair_notMem {V : Type u} {W : Type v} {G₀ : SimpleGraph W} (H : G₀.Subgraph)
    (h : {w : W // w ∈ H.verts} ↪ V) (f_ext : {w : W // w ∉ H.verts} ↪ {v : V // v ∉ Set.range h})
    {w : W} (hw : w ∉ H.verts) : extendPair H h f_ext w = (f_ext ⟨w, hw⟩).1 := by
  classical dsimp only [extendPair, DFunLike.coe]; split_ifs; rfl

private def tripleToPair {V : Type u} {W : Type v} {G₀ : SimpleGraph W} (H : G₀.Subgraph)
    (x : Σ h : {w : W // w ∈ H.verts} ↪ V,
      ({w : W // w ∉ H.verts} ↪ {v : V // v ∉ Set.range h}) ×
        ({w : W // w ∉ H.verts} ↪ {v : V // v ∉ Set.range h})) : (W ↪ V) × (W ↪ V) :=
  (extendPair H x.1 x.2.1, extendPair H x.1 x.2.2)

private lemma tripleToPair_injective {V : Type u} {W : Type v} {G₀ : SimpleGraph W}
    (H : G₀.Subgraph) : Function.Injective (tripleToPair (V := V) (W := W) H) := by
  rintro ⟨h₁, f₁, g₁⟩ ⟨h₂, f₂, g₂⟩ hpair
  have hf := congrArg Prod.fst hpair; have hg := congrArg Prod.snd hpair
  have hh : h₁ = h₂ := by
    ext ⟨w, hw⟩; simpa [tripleToPair, extendPair_mem _ _ _ hw] using congrArg (· w) hf
  subst hh
  have hf' : f₁ = f₂ := by
    ext ⟨w, hw⟩; simpa [tripleToPair, extendPair_notMem _ _ _ hw] using congrArg (· w) hf
  have hg' : g₁ = g₂ := by
    ext ⟨w, hw⟩; simpa [tripleToPair, extendPair_notMem _ _ _ hw] using congrArg (· w) hg
  simp [hf', hg']

private lemma ncard_edgeSet_inter_ge_of_triple {V : Type u} {W : Type v} [Finite V]
    {G₀ : SimpleGraph W} (H : G₀.Subgraph)
    (x : Σ h : {w : W // w ∈ H.verts} ↪ V,
      ({w : W // w ∉ H.verts} ↪ {v : V // v ∉ Set.range h}) ×
        ({w : W // w ∉ H.verts} ↪ {v : V // v ∉ Set.range h})) :
    H.edgeSet.ncard ≤
      ((G₀.map (tripleToPair H x).1).edgeSet ∩ (G₀.map (tripleToPair H x).2).edgeSet).ncard := by
  rcases x with ⟨h, f_ext, g_ext⟩
  let f := extendPair H h f_ext; let g := extendPair H h g_ext
  have hsub : Sym2.map f '' H.edgeSet ⊆ (G₀.map f).edgeSet ∩ (G₀.map g).edgeSet := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with | _ u v =>
    rw [Subgraph.mem_edgeSet] at he
    have hfu : f u = g u := by simp only [f, g, extendPair_mem H h _ he.fst_mem]
    have hfv : f v = g v := by simp only [f, g, extendPair_mem H h _ he.snd_mem]
    refine ⟨by rw [SimpleGraph.edgeSet_map]; exact ⟨s(u, v), he.adj_sub, rfl⟩,
      by rw [SimpleGraph.edgeSet_map]; exact ⟨s(u, v), he.adj_sub, by
        rw [g.sym2Map_apply, Sym2.map_mk, ← hfu, ← hfv]; rfl⟩⟩
  rw [← Set.ncard_image_of_injective H.edgeSet (Sym2.map.injective f.injective)]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma card_triple_type {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G₀ : SimpleGraph W} (H : G₀.Subgraph) :
    Nat.card (Σ h : {w : W // w ∈ H.verts} ↪ V,
        ({w : W // w ∉ H.verts} ↪ {v : V // v ∉ Set.range h}) ×
          ({w : W // w ∉ H.verts} ↪ {v : V // v ∉ Set.range h})) =
      (Fintype.card V).descFactorial H.verts.ncard *
        ((Fintype.card V - H.verts.ncard).descFactorial (Fintype.card W - H.verts.ncard)) ^ 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hv : Fintype.card {w : W // w ∈ H.verts} = H.verts.ncard := Set.fintypeCard_eq_ncard _
  have hvc : Fintype.card {w : W // w ∉ H.verts} = Fintype.card W - H.verts.ncard := by
    have := Fintype.card_subtype_compl (fun w : W ↦ w ∈ H.verts); omega
  have hterm : ∀ h : {w : W // w ∈ H.verts} ↪ V,
      Fintype.card (({w : W // w ∉ H.verts} ↪ {v : V // v ∉ Set.range h}) ×
          ({w : W // w ∉ H.verts} ↪ {v : V // v ∉ Set.range h})) =
        ((Fintype.card V - H.verts.ncard).descFactorial (Fintype.card W - H.verts.ncard)) ^ 2 :=
    fun h ↦ by
      have hcompl : Fintype.card {v : V // v ∉ Set.range h} = Fintype.card V - H.verts.ncard := by
        rw [Fintype.card_subtype_compl (fun v : V ↦ v ∈ Set.range h),
          Fintype.card_congr (Equiv.ofInjective h h.injective).symm, hv]
      rw [Fintype.card_prod, Fintype.card_embedding_eq, hcompl, hvc, sq]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, hv, smul_eq_mul]

private lemma pow_le_two_pow_mul_descFactorial_sub (n m j k : ℕ) (hjk : j + k ≤ m)
    (h2m : 2 * m ≤ n) :
    (n : ℝ) ^ k ≤ (2 : ℝ) ^ k * ((n - j).descFactorial k : ℝ) := by
  have hp1 : (n : ℝ) ^ k ≤ ((2 : ℝ) * (((n - j) + 1 - k : ℕ) : ℝ)) ^ k := by
    exact_mod_cast Nat.pow_le_pow_left (by omega : n ≤ 2 * ((n - j) + 1 - k)) k
  have hp2 : (((n - j) + 1 - k : ℕ) ^ k : ℝ) ≤ ((n - j).descFactorial k : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial (n - j) k
  exact hp1.trans ((mul_pow _ _ _).le.trans (by gcongr))

/-- **Janson–Łuczak–Ruciński variance lower bound**: for any nonempty finite graph `G₀`, there is
`c > 0` (depending only on `G₀`) such that whenever `|W| ≤ |V|` and `p ∈ (0, 1)`,
`Var[copyCount G₀; G(V, p)] ≥ c * (1 - p) * (n^{v₀} p^{e₀})^2 / Ψ`. -/
theorem exists_variance_copyCount_ge {W : Type v} [Fintype W]
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) :
    ∃ c > 0, ∀ (V : Type u) [Fintype V], Fintype.card W ≤ Fintype.card V →
      ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
        let Ψ : ℝ := sInf ((fun H : G₀.Subgraph ↦
          (Fintype.card V : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard) ''
          {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard})
        c * (1 - (p : ℝ)) *
            (((Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ G₀.edgeSet.ncard) ^ 2 / Ψ) ≤
          Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)] := by
  classical
  have hv₀_pos : 1 ≤ Fintype.card W := by
    obtain ⟨e, _⟩ := SimpleGraph.edgeSet_nonempty.mpr hG₀
    induction e using Sym2.ind with | _ u _ => exact Fintype.card_pos_iff.mpr ⟨u⟩
  have he₀_pos : 1 ≤ G₀.edgeSet.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (SimpleGraph.edgeSet_nonempty.mpr hG₀)
  have haut_pos : 0 < Nat.card (G₀ ≃g G₀) :=
    Nat.card_pos_iff.mpr ⟨⟨Iso.refl⟩, Finite.of_injective _ DFunLike.coe_injective⟩
  let v₀ := Fintype.card W; let e₀ := G₀.edgeSet.ncard
  let a : ℝ := (Nat.card (G₀ ≃g G₀) : ℝ); have ha_pos : 0 < a := Nat.cast_pos.mpr haut_pos
  let K : ℝ := (2 * (v₀ : ℝ)) ^ (2 * v₀); have hK_pos : 0 < K := by positivity
  refine ⟨(K * a ^ 2)⁻¹, by positivity, ?_⟩
  intro V _ hnV p hp0 hp1; dsimp only
  set n := Fintype.card V; have hn_pos : 1 ≤ n := hv₀_pos.trans hnV
  set Ψ : ℝ := sInf ((fun H : G₀.Subgraph ↦
    (n : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard) ''
    {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard})
  obtain ⟨H₀, hH₀_mem, hΨ_eq, hΨ_pos, _⟩ := exists_min_subgraph_weight hG₀ n hn_pos hp0
  let I (f : W ↪ V) (G : SimpleGraph V) : ℝ := if G₀.map f ≤ G then 1 else 0
  have hvar_eq : a ^ 2 * Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)] =
      ∑ f : W ↪ V, ∑ g : W ↪ V, cov[I f, I g; G(V, p)] := by
    rw [← ProbabilityTheory.variance_const_mul a _ G(V, p),
      show (fun G : SimpleGraph V ↦ a * (G.copyCount G₀ : ℝ)) =
          fun G : SimpleGraph V ↦ ∑ f : W ↪ V, I f G from
        funext fun G ↦ by rw [mul_comm, copyCount_mul_card_aut_eq_sum_ite],
      ProbabilityTheory.variance_fun_sum (fun f ↦ memLp_indicator_map_le G₀ p f)]
  suffices hgoal : K⁻¹ * (1 - (p : ℝ)) * (((n : ℝ) ^ v₀ * (p : ℝ) ^ e₀) ^ 2 / Ψ) ≤
      ∑ f : W ↪ V, ∑ g : W ↪ V, cov[I f, I g; G(V, p)] by
    rw [← hvar_eq] at hgoal
    calc (K * a ^ 2)⁻¹ * (1 - (p : ℝ)) * (((n : ℝ) ^ v₀ * (p : ℝ) ^ e₀) ^ 2 / Ψ)
        = (a ^ 2)⁻¹ * (K⁻¹ * (1 - (p : ℝ)) * (((n : ℝ) ^ v₀ * (p : ℝ) ^ e₀) ^ 2 / Ψ)) := by
          rw [mul_inv_rev]; ring
      _ ≤ (a ^ 2)⁻¹ * (a ^ 2 * Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)]) :=
          mul_le_mul_of_nonneg_left hgoal (inv_nonneg.mpr (sq_nonneg a))
      _ = Var[fun G : SimpleGraph V ↦ (G.copyCount G₀ : ℝ); G(V, p)] := by
          field_simp [pow_ne_zero 2 ha_pos.ne']
  have hcov_nonneg := cov_indicator_map_le_binomialRandom_nonneg (V := V) G₀ p
  by_cases hreg : 2 * v₀ ≤ n
  · set v_star := H₀.verts.ncard; set e_star := H₀.edgeSet.ncard
    have hv_le : v_star ≤ v₀ := by
      simpa [Set.ncard_univ, v₀] using
        Set.ncard_le_ncard (Set.subset_univ H₀.verts) (Set.toFinite _)
    have he_le : e_star ≤ e₀ := Set.ncard_le_ncard (Subgraph.edgeSet_subset H₀) (Set.toFinite _)
    let img := Finset.univ.image (tripleToPair (V := V) (W := W) H₀)
    have hsum_ge : (img.card : ℝ) * ((1 - (p : ℝ)) * (p : ℝ) ^ (2 * e₀ - e_star)) ≤
        ∑ f : W ↪ V, ∑ g : W ↪ V, cov[I f, I g; G(V, p)] := by
      rw [← Fintype.sum_prod_type']
      calc (img.card : ℝ) * ((1 - (p : ℝ)) * (p : ℝ) ^ (2 * e₀ - e_star))
          = ∑ _ ∈ img, (1 - (p : ℝ)) * (p : ℝ) ^ (2 * e₀ - e_star) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ fg ∈ img, cov[I fg.1, I fg.2; G(V, p)] := Finset.sum_le_sum fun fg hfg ↦ by
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hfg
            exact le_cov_indicator_map_le_binomialRandom G₀ p _ _ hH₀_mem
              (ncard_edgeSet_inter_ge_of_triple H₀ x)
        _ ≤ ∑ fg : (W ↪ V) × (W ↪ V), cov[I fg.1, I fg.2; G(V, p)] :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ img)
              (fun fg _ _ ↦ hcov_nonneg fg.1 fg.2)
    have himg_card : (img.card : ℝ) =
        (n.descFactorial v_star : ℝ) * ((n - v_star).descFactorial (v₀ - v_star) : ℝ) ^ 2 := by
      rw [Finset.card_image_of_injective _ (tripleToPair_injective H₀), Finset.card_univ,
        ← Nat.card_eq_fintype_card, card_triple_type]; push_cast; rfl
    have hpow_n : (n : ℝ) ^ (2 * v₀ - v_star) ≤ K * (img.card : ℝ) := by
      have hexp : 2 * v₀ - v_star = v_star + 2 * (v₀ - v_star) := by omega
      have hdesc₁ := pow_le_two_pow_mul_descFactorial_sub n v₀ 0 v_star (by omega) hreg
      have hdesc₂ := pow_le_two_pow_mul_descFactorial_sub n v₀ v_star (v₀ - v_star) (by omega) hreg
      have h2le : (2 : ℝ) ^ (2 * v₀ - v_star) ≤ K :=
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)).trans (pow_le_pow_left₀ (by norm_num)
          (by exact_mod_cast Nat.le_mul_of_pos_right 2 hv₀_pos : (2 : ℝ) ≤ 2 * (v₀ : ℝ)) _)
      calc (n : ℝ) ^ (2 * v₀ - v_star)
          = (n : ℝ) ^ v_star * ((n : ℝ) ^ (v₀ - v_star)) ^ 2 := by
            rw [hexp, pow_add, mul_comm 2 (v₀ - v_star), pow_mul]
        _ ≤ ((2 : ℝ) ^ v_star * (n.descFactorial v_star : ℝ)) *
              ((2 : ℝ) ^ (v₀ - v_star) * ((n - v_star).descFactorial (v₀ - v_star) : ℝ)) ^ 2 := by
            simp only [Nat.sub_zero] at hdesc₁; gcongr
        _ = (2 : ℝ) ^ (2 * v₀ - v_star) * (img.card : ℝ) := by
            rw [himg_card, hexp, pow_add, mul_pow, ← pow_mul, mul_comm (v₀ - v_star) 2]; ring
        _ ≤ K * (img.card : ℝ) := by gcongr
    have hdiv_eq : ((n : ℝ) ^ v₀ * (p : ℝ) ^ e₀) ^ 2 / Ψ =
        (n : ℝ) ^ (2 * v₀ - v_star) * (p : ℝ) ^ (2 * e₀ - e_star) := by
      dsimp only [Ψ]
      rw [hΨ_eq, mul_pow, ← pow_mul, ← pow_mul, show v₀ * 2 = (2 * v₀ - v_star) + v_star by omega,
        show e₀ * 2 = (2 * e₀ - e_star) + e_star by omega, pow_add, pow_add]
      simp only [v_star, e_star]
      field_simp [pow_ne_zero v_star (by positivity : (n : ℝ) ≠ 0), pow_ne_zero e_star hp0.ne']
    have hK_inv : K⁻¹ * (n : ℝ) ^ (2 * v₀ - v_star) ≤ (img.card : ℝ) := by
      simpa [← mul_assoc, hK_pos.ne'] using
        mul_le_mul_of_nonneg_left hpow_n (inv_nonneg.mpr hK_pos.le)
    refine le_trans ?_ hsum_ge
    rw [hdiv_eq, show K⁻¹ * (1 - (p : ℝ)) * ((n : ℝ) ^ (2 * v₀ - v_star) *
        (p : ℝ) ^ (2 * e₀ - e_star)) =
      (K⁻¹ * (n : ℝ) ^ (2 * v₀ - v_star)) * ((1 - (p : ℝ)) * (p : ℝ) ^ (2 * e₀ - e_star)) by ring]
    gcongr
  · have hlt : n < 2 * v₀ := Nat.lt_of_not_le hreg
    have hcard_emb : (1 : ℝ) ≤ (Fintype.card (W ↪ V) : ℝ) := by
      exact_mod_cast (by rw [Fintype.card_embedding_eq]; exact Nat.descFactorial_pos.mpr hnV :
        1 ≤ Fintype.card (W ↪ V))
    have hdiag_ge : (1 - (p : ℝ)) * (p : ℝ) ^ e₀ ≤
        ∑ f : W ↪ V, ∑ g : W ↪ V, cov[I f, I g; G(V, p)] := calc
      (1 - (p : ℝ)) * (p : ℝ) ^ e₀
          ≤ (Fintype.card (W ↪ V) : ℝ) * ((1 - (p : ℝ)) * (p : ℝ) ^ (2 * e₀ - e₀)) := by
            rw [show 2 * e₀ - e₀ = e₀ by omega]
            exact le_mul_of_one_le_left (mul_nonneg (by linarith) (pow_nonneg hp0.le _)) hcard_emb
        _ = ∑ _ : W ↪ V, (1 - (p : ℝ)) * (p : ℝ) ^ (2 * e₀ - e₀) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ f : W ↪ V, cov[I f, I f; G(V, p)] := Finset.sum_le_sum fun f _ ↦
            le_cov_indicator_map_le_binomialRandom G₀ p f f he₀_pos (by
              rw [Set.inter_self, SimpleGraph.edgeSet_map,
                Set.ncard_image_of_injective _ f.sym2Map.injective])
        _ ≤ ∑ f : W ↪ V, ∑ g : W ↪ V, cov[I f, I g; G(V, p)] := Finset.sum_le_sum fun f _ ↦
            Finset.single_le_sum (fun g _ ↦ hcov_nonneg f g) (Finset.mem_univ f)
    have hpe₀_le_Ψ : (p : ℝ) ^ e₀ ≤ Ψ := by
      dsimp only [Ψ]; rw [hΨ_eq]
      simpa using mul_le_mul (one_le_pow₀ (by exact_mod_cast hn_pos))
        (pow_le_pow_of_le_one hp0.le hp1.le
          (Set.ncard_le_ncard (Subgraph.edgeSet_subset H₀) (Set.toFinite _)))
        (pow_nonneg hp0.le _) (by positivity)
    have hp_pow_pos : 0 < (p : ℝ) ^ e₀ := pow_pos hp0 e₀
    have hdiv_le : ((n : ℝ) ^ v₀ * (p : ℝ) ^ e₀) ^ 2 / Ψ ≤ K * (p : ℝ) ^ e₀ :=
      ((div_le_div_of_nonneg_left (sq_nonneg _) hp_pow_pos hpe₀_le_Ψ).trans_eq (by
        rw [mul_pow, ← pow_mul, mul_comm v₀ 2]; field_simp [hp_pow_pos.ne'])).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlt.le) _)
          hp_pow_pos.le)
    refine le_trans ?_ hdiag_ge
    calc K⁻¹ * (1 - (p : ℝ)) * (((n : ℝ) ^ v₀ * (p : ℝ) ^ e₀) ^ 2 / Ψ)
        = (1 - (p : ℝ)) * (K⁻¹ * (((n : ℝ) ^ v₀ * (p : ℝ) ^ e₀) ^ 2 / Ψ)) := by ring
      _ ≤ (1 - (p : ℝ)) * (K⁻¹ * (K * (p : ℝ) ^ e₀)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdiv_le (inv_nonneg.mpr hK_pos.le)) (by linarith)
      _ = (1 - (p : ℝ)) * (p : ℝ) ^ e₀ := by
          have := inv_mul_cancel₀ hK_pos.ne'
          linear_combination (1 - (p : ℝ)) * (p : ℝ) ^ e₀ * this

/-! ### Intersection patterns and connected 4-tuple bound -/

private def IsEmbPattern {W : Type v} (r : (Fin 4 × W) → (Fin 4 × W) → Bool) : Prop :=
  Equivalence (fun a b ↦ r a b = true) ∧
    ∀ (i : Fin 4) (w₁ w₂ : W), r (i, w₁) (i, w₂) = true → w₁ = w₂

private abbrev Pattern (W : Type v) := {r : (Fin 4 × W) → (Fin 4 × W) → Bool // IsEmbPattern r}

private def patternOf {V : Type u} {W : Type v} (f : Fin 4 → (W ↪ V)) : Pattern W where
  val a b := by classical exact decide (f a.1 a.2 = f b.1 b.2)
  property := by
    classical
    refine ⟨⟨fun _ ↦ by simp, fun hab ↦ ?_, fun hab hbc ↦ ?_⟩, fun i w₁ w₂ h ↦ ?_⟩
    · simp only [decide_eq_true_eq] at hab ⊢; exact hab.symm
    · simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc
    · simp only [decide_eq_true_eq] at h; exact (f i).injective h

private def patternSetoid {W : Type v} (r : Pattern W) : Setoid (Fin 4 × W) where
  r a b := r.1 a b = true
  iseqv := r.2.1

private abbrev PatternQuot {W : Type v} (r : Pattern W) : Type v := Quotient (patternSetoid r)

private def quotEmb {W : Type v} (r : Pattern W) (i : Fin 4) : W ↪ PatternQuot r where
  toFun w := Quotient.mk (patternSetoid r) (i, w)
  inj' w₁ w₂ h := r.2.2 i w₁ w₂ (Quotient.exact h)

private def liftFromPattern {V : Type u} {W : Type v} {r : Pattern W}
    (f : Fin 4 → (W ↪ V)) (hf : patternOf f = r) : PatternQuot r ↪ V where
  toFun := Quotient.lift (fun a : Fin 4 × W ↦ f a.1 a.2) fun a b hab ↦ by
    classical have hab' : (patternOf f).1 a b = true := hf ▸ hab; simpa [patternOf] using hab'
  inj' := Quotient.ind₂ fun a b h ↦ by
    classical apply Quotient.sound
    exact hf ▸ (by simpa [patternOf] using h : (patternOf f).1 a b = true)

private lemma liftFromPattern_apply {V : Type u} {W : Type v} {r : Pattern W}
    (f : Fin 4 → (W ↪ V)) (hf : patternOf f = r) (i : Fin 4) (w : W) :
    liftFromPattern f hf (quotEmb r i w) = f i w := rfl

private lemma liftFromPattern_injective {V : Type u} {W : Type v} (r : Pattern W) :
    Function.Injective (fun x : {f : Fin 4 → (W ↪ V) // patternOf f = r} ↦
      liftFromPattern x.1 x.2) := by
  rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ h; ext i w
  simpa [liftFromPattern_apply] using congrArg (fun ι : PatternQuot r ↪ V ↦ ι (quotEmb r i w)) h

private lemma card_patternFiber_le {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (r : Pattern W) [Fintype (PatternQuot r)]
    [DecidablePred fun f : Fin 4 → (W ↪ V) ↦ patternOf f = r] :
    ((Finset.univ.filter fun f : Fin 4 → (W ↪ V) ↦ patternOf f = r).card : ℝ) ≤
      (Fintype.card V : ℝ) ^ Fintype.card (PatternQuot r) := by
  classical
  exact_mod_cast (show (Finset.univ.filter fun f : Fin 4 → (W ↪ V) ↦ patternOf f = r).card ≤
      (Fintype.card V) ^ Fintype.card (PatternQuot r) from by
    calc (Finset.univ.filter fun f : Fin 4 → (W ↪ V) ↦ patternOf f = r).card
        ≤ Fintype.card (PatternQuot r ↪ V) := by
          rw [← Fintype.card_subtype]
          exact Fintype.card_le_of_injective _ (liftFromPattern_injective r)
      _ = (Fintype.card V).descFactorial (Fintype.card (PatternQuot r)) := Fintype.card_embedding_eq
      _ ≤ (Fintype.card V) ^ Fintype.card (PatternQuot r) := Nat.descFactorial_le_pow _ _)

private def patternComponentEdges {W : Type v} [Finite W]
    (G₀ : SimpleGraph W) (r : Pattern W) [DecidableEq (PatternQuot r)] (i : Fin 4) :
    Finset (Sym2 (PatternQuot r)) := by
  classical exact (Set.toFinite G₀.edgeSet).toFinset.image (Sym2.map (quotEmb r i))

private lemma card_patternComponentEdges {W : Type v} [Finite W]
    (G₀ : SimpleGraph W) (r : Pattern W) [DecidableEq (PatternQuot r)] (i : Fin 4) :
    (patternComponentEdges G₀ r i).card = G₀.edgeSet.ncard := by
  classical
  rw [patternComponentEdges, Finset.card_image_of_injective _
    (Sym2.map.injective (quotEmb r i).injective), ← Set.ncard_eq_toFinset_card]

private def patternUnionEdges {W : Type v} [Finite W]
    (G₀ : SimpleGraph W) (r : Pattern W) [DecidableEq (PatternQuot r)] :
    Finset (Sym2 (PatternQuot r)) := by
  classical exact Finset.univ.biUnion (patternComponentEdges G₀ r)

private def IsConnectedPattern {W : Type v} [Finite W]
    (G₀ : SimpleGraph W) (r : Pattern W) [DecidableEq (PatternQuot r)] : Prop :=
  ∀ T : Finset (Fin 4), T.Nonempty → T ≠ Finset.univ →
    ∃ i ∈ T, ∃ j ∉ T, ¬ Disjoint (patternComponentEdges G₀ r i) (patternComponentEdges G₀ r j)

private lemma not_isDiag_lift_of_mem_component {V : Type u} {W : Type v} [Finite W]
    {G₀ : SimpleGraph W} {r : Pattern W} [DecidableEq (PatternQuot r)]
    {f : Fin 4 → (W ↪ V)} (hf : patternOf f = r) {i : Fin 4} {e : Sym2 (PatternQuot r)}
    (he : e ∈ patternComponentEdges G₀ r i) :
    ¬ (Sym2.map (liftFromPattern f hf) e).IsDiag := by
  classical
  rw [patternComponentEdges, Finset.mem_image] at he; obtain ⟨e₀, he₀, rfl⟩ := he
  induction e₀ using Sym2.ind with | _ u v =>
  simpa [Sym2.mk_isDiag_iff, liftFromPattern_apply] using
    (f i).injective.ne (G₀.ne_of_adj ((Set.Finite.mem_toFinset _).mp he₀))

private lemma mem_edgeCoords_iff_mem_patternComponentEdges {V : Type u} {W : Type v} [Finite W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (G₀ : SimpleGraph W) {r : Pattern W}
    [DecidableEq (PatternQuot r)] {f : Fin 4 → (W ↪ V)} (hf : patternOf f = r)
    (i : Fin 4) (k : ℕ) :
    k ∈ edgeCoords φ G₀ (f i) ↔
      ∃ e ∈ patternComponentEdges G₀ r i,
        ∃ h : ¬ (Sym2.map (liftFromPattern f hf) e).IsDiag,
          φ ⟨Sym2.map (liftFromPattern f hf) e, h⟩ = k := by
  classical
  have hcomp : ((liftFromPattern f hf : PatternQuot r ↪ V) : PatternQuot r → V) ∘
      quotEmb r i = f i := by ext w; exact liftFromPattern_apply f hf i w
  rw [mem_edgeCoords]
  constructor
  · rintro ⟨e₀, he₀, hnd, rfl⟩
    refine ⟨Sym2.map (quotEmb r i) e₀,
      Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr he₀), ?_, ?_⟩
    · rwa [Sym2.map_map, hcomp]
    · congr 1; apply Subtype.ext; dsimp only; rw [Sym2.map_map, hcomp]
  · rintro ⟨e, he, hnd, rfl⟩; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    refine ⟨e₀, (Set.Finite.mem_toFinset _).mp he₀, ?_, ?_⟩
    · rwa [Sym2.map_map, hcomp] at hnd
    · congr 1; apply Subtype.ext; dsimp only; rw [Sym2.map_map, hcomp]

private lemma isConnectedQuadruple_iff_isConnectedPattern {V : Type u} {W : Type v} [Finite W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (G₀ : SimpleGraph W) {r : Pattern W}
    [DecidableEq (PatternQuot r)] {f : Fin 4 → (W ↪ V)} (hf : patternOf f = r) :
    IsConnectedQuadruple φ G₀ f ↔ IsConnectedPattern G₀ r := by
  classical
  have hdisj_iff : ∀ i j : Fin 4,
      Disjoint (edgeCoords φ G₀ (f i)) (edgeCoords φ G₀ (f j)) ↔
        Disjoint (patternComponentEdges G₀ r i) (patternComponentEdges G₀ r j) := by
    intro i j; rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h e hei hej; have hnd := not_isDiag_lift_of_mem_component hf hei
      exact h ((mem_edgeCoords_iff_mem_patternComponentEdges φ G₀ hf i _).mpr ⟨e, hei, hnd, rfl⟩)
        ((mem_edgeCoords_iff_mem_patternComponentEdges φ G₀ hf j _).mpr ⟨e, hej, hnd, rfl⟩)
    · intro h k hki hkj
      obtain ⟨e₁, he₁, _, rfl⟩ := (mem_edgeCoords_iff_mem_patternComponentEdges φ G₀ hf i k).mp hki
      obtain ⟨e₂, he₂, _, heq⟩ := (mem_edgeCoords_iff_mem_patternComponentEdges φ G₀ hf j _).mp hkj
      exact h he₁ ((Sym2.map.injective (liftFromPattern f hf).injective
        (congrArg Subtype.val (φ.injective heq))) ▸ he₂)
  exact ⟨fun h T hTne hTun ↦ let ⟨i, hiT, j, hjT, hnd⟩ := h T hTne hTun
      ⟨i, hiT, j, hjT, fun hd ↦ hnd ((hdisj_iff i j).mpr hd)⟩,
    fun h T hTne hTun ↦ let ⟨i, hiT, j, hjT, hnd⟩ := h T hTne hTun
      ⟨i, hiT, j, hjT, fun hd ↦ hnd ((hdisj_iff i j).mp hd)⟩⟩

private lemma card_biUnion_edgeCoords_eq {V : Type u} {W : Type v} [Finite W]
    (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (G₀ : SimpleGraph W) {r : Pattern W}
    [DecidableEq (PatternQuot r)] {f : Fin 4 → (W ↪ V)} (hf : patternOf f = r) :
    (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (f i)).card = (patternUnionEdges G₀ r).card := by
  classical
  have hnd_union : ∀ e ∈ patternUnionEdges G₀ r,
      ¬ (Sym2.map (liftFromPattern f hf) e).IsDiag := fun e he ↦ by
    obtain ⟨_, _, hei⟩ := Finset.mem_biUnion.mp he; exact not_isDiag_lift_of_mem_component hf hei
  have himg :
      Finset.univ.biUnion (fun i ↦ edgeCoords φ G₀ (f i)) =
        (patternUnionEdges G₀ r).attach.image fun ⟨e, he⟩ ↦
          φ ⟨Sym2.map (liftFromPattern f hf) e, hnd_union e he⟩ := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists]
    constructor
    · rintro ⟨i, hki⟩
      obtain ⟨e, hei, _, rfl⟩ := (mem_edgeCoords_iff_mem_patternComponentEdges φ G₀ hf i k).mp hki
      exact ⟨e, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hei⟩, rfl⟩
    · rintro ⟨e, heu, rfl⟩; obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp heu
      exact ⟨i, (mem_edgeCoords_iff_mem_patternComponentEdges φ G₀ hf i _).mpr
        ⟨e, hei, hnd_union e heu, rfl⟩⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_attach]
  rintro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h
  exact Subtype.ext (Sym2.map.injective (liftFromPattern f hf).injective
    (congrArg Subtype.val (φ.injective h)))

private lemma step_pattern_bound {W : Type v} [Fintype W] {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥)
    (r : Pattern W) [DecidableEq (PatternQuot r)] (V_prev : Finset (PatternQuot r))
    (E_prev : Finset (Sym2 (PatternQuot r))) (hinv : ∀ e ∈ E_prev, ∀ z ∈ e, z ∈ V_prev)
    (i : Fin 4) (hne : ¬ Disjoint (patternComponentEdges G₀ r i) E_prev)
    (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) :
    let V_next := V_prev ∪ Finset.univ.image (quotEmb r i)
    let E_next := E_prev ∪ patternComponentEdges G₀ r i
    let Ψ : ℝ := sInf ((fun H : G₀.Subgraph ↦
      (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard) ''
      {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard})
    (∀ e ∈ E_next, ∀ z ∈ e, z ∈ V_next) ∧
      (n : ℝ) ^ V_next.card * p ^ E_next.card ≤
        ((n : ℝ) ^ V_prev.card * p ^ E_prev.card) *
          ((n : ℝ) ^ Fintype.card W * p ^ G₀.edgeSet.ncard) / Ψ := by
  classical
  intro V_next E_next Ψ
  refine ⟨fun e he z hz ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp he with heP | heI
    · exact Finset.mem_union_left _ (hinv e heP z hz)
    · obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp heI
      induction e₀ using Sym2.ind with | _ u v =>
      simp only [Sym2.map_mk, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;>
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · let H : G₀.Subgraph :=
      { verts := {w : W | quotEmb r i w ∈ V_prev}
        Adj := fun u v ↦ G₀.Adj u v ∧ Sym2.map (quotEmb r i) s(u, v) ∈ E_prev
        adj_sub := fun h ↦ h.1
        edge_vert := fun {u v} h ↦
          hinv (Sym2.map (quotEmb r i) s(u, v)) h.2 (quotEmb r i u) (by simp)
        symm := ⟨fun {u v} h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩ }
    have hH_edge : 1 ≤ H.edgeSet.ncard := by
      obtain ⟨_, heI, heP⟩ := Finset.not_disjoint_iff.mp hne
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp heI
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨e₀, by
        induction e₀ using Sym2.ind with | _ u v => exact ⟨(Set.Finite.mem_toFinset _).mp he₀, heP⟩⟩
    have hV_inter : (V_prev ∩ Finset.univ.image (quotEmb r i)).card = H.verts.ncard := by
      rw [show V_prev ∩ Finset.univ.image (quotEmb r i) =
          (Finset.univ.filter fun w : W ↦ quotEmb r i w ∈ V_prev).image (quotEmb r i) from by
          ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_inter]
          exact ⟨fun ⟨hz, w, heq⟩ ↦ ⟨w, heq ▸ hz, heq⟩, fun ⟨w, hw, heq⟩ ↦ heq ▸ ⟨hw, w, rfl⟩⟩,
        Finset.card_image_of_injective _ (quotEmb r i).injective, ← Set.ncard_coe_finset]
      congr; ext w; simp [H]
    have hE_inter : (E_prev ∩ patternComponentEdges G₀ r i).card = H.edgeSet.ncard := by
      have himg : Sym2.map (quotEmb r i) '' H.edgeSet =
          (E_prev ∩ patternComponentEdges G₀ r i : Finset _) := by
        ext e; simp only [Finset.mem_coe, Finset.mem_inter, Set.mem_image]
        constructor
        · rintro ⟨e₀, he₀, rfl⟩; induction e₀ using Sym2.ind with | _ u v =>
          rw [Subgraph.mem_edgeSet] at he₀
          exact ⟨he₀.2, Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr he₀.1)⟩
        · rintro ⟨heP, heI⟩; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp heI
          exact ⟨e₀, by induction e₀ using Sym2.ind with | _ u v =>
            exact ⟨(Set.Finite.mem_toFinset _).mp he₀, heP⟩, rfl⟩
      rw [← Set.ncard_coe_finset, ← himg,
        Set.ncard_image_of_injective _ (Sym2.map.injective (quotEmb r i).injective)]
    have hV_sum : V_next.card + H.verts.ncard = V_prev.card + Fintype.card W := by
      have h := Finset.card_union_add_card_inter V_prev (Finset.univ.image (quotEmb r i))
      rwa [Finset.card_image_of_injective _ (quotEmb r i).injective, Finset.card_univ,
        hV_inter] at h
    have hE_sum : E_next.card + H.edgeSet.ncard = E_prev.card + G₀.edgeSet.ncard := by
      have h := Finset.card_union_add_card_inter E_prev (patternComponentEdges G₀ r i)
      rwa [card_patternComponentEdges, hE_inter] at h
    obtain ⟨_, _, _, hΨ_pos, hΨ_le⟩ := exists_min_subgraph_weight hG₀ n hn hp0
    have hΨ_H := hΨ_le H hH_edge
    refine (le_div_iff₀ hΨ_pos).mpr ?_
    calc (n : ℝ) ^ V_next.card * p ^ E_next.card * Ψ
        ≤ (n : ℝ) ^ V_next.card * p ^ E_next.card *
            ((n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard) := by gcongr
      _ = (n : ℝ) ^ (V_next.card + H.verts.ncard) * p ^ (E_next.card + H.edgeSet.ncard) := by
          rw [pow_add, pow_add]; ring
      _ = (n : ℝ) ^ (V_prev.card + Fintype.card W) * p ^ (E_prev.card + G₀.edgeSet.ncard) := by
          rw [hV_sum, hE_sum]
      _ = (n : ℝ) ^ V_prev.card * p ^ E_prev.card *
            ((n : ℝ) ^ Fintype.card W * p ^ G₀.edgeSet.ncard) := by
          rw [pow_add, pow_add]; ring

private lemma connected_pattern_bound {W : Type v} [Fintype W] {G₀ : SimpleGraph W}
    (hG₀ : G₀ ≠ ⊥) {r : Pattern W} [DecidableEq (PatternQuot r)] [Fintype (PatternQuot r)]
    (hr : IsConnectedPattern G₀ r) (n : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) :
    let Ψ : ℝ := sInf ((fun H : G₀.Subgraph ↦
      (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard) ''
      {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard})
    (n : ℝ) ^ Fintype.card (PatternQuot r) * p ^ (patternUnionEdges G₀ r).card ≤
      ((n : ℝ) ^ Fintype.card W * p ^ G₀.edgeSet.ncard) ^ 4 / Ψ ^ 3 := by
  classical
  intro Ψ
  obtain ⟨_, _, _, hΨ_pos, _⟩ := exists_min_subgraph_weight hG₀ n hn hp0
  let i₀ : Fin 4 := 0; let T₀ : Finset (Fin 4) := {i₀}
  obtain ⟨j₀, hj₀, i₁, hi₁, hnd₁⟩ :=
    hr T₀ (Finset.singleton_nonempty i₀) (fun h ↦ by simpa [T₀] using congrArg Finset.card h)
  let T₁ : Finset (Fin 4) := insert i₁ T₀
  have hT₁_card : T₁.card = 2 := by simp [T₁, T₀, hi₁]
  obtain ⟨j₁, hj₁, i₂, hi₂, hnd₂⟩ := hr T₁ ⟨i₀, by simp [T₁, T₀]⟩
    (fun h ↦ by simpa [hT₁_card] using congrArg Finset.card h)
  let T₂ : Finset (Fin 4) := insert i₂ T₁
  have hT₂_card : T₂.card = 3 := by simp [T₂, hT₁_card, hi₂]
  obtain ⟨j₂, hj₂, i₃, hi₃, hnd₃⟩ := hr T₂ (Finset.insert_nonempty _ _)
    (fun h ↦ by simpa [hT₂_card] using congrArg Finset.card h)
  have hT₃_univ : insert i₃ T₂ = Finset.univ := Finset.eq_univ_of_card _ (by simp [hT₂_card, hi₃])
  let V₀ := Finset.univ.image (quotEmb r i₀); let E₀ := patternComponentEdges G₀ r i₀
  have hinv₀ : ∀ e ∈ E₀, ∀ z ∈ e, z ∈ V₀ := fun e he z hz ↦ by
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp he
    induction e₀ using Sym2.ind with | _ u v =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hbase : (n : ℝ) ^ V₀.card * p ^ E₀.card =
      (n : ℝ) ^ Fintype.card W * p ^ G₀.edgeSet.ncard := by
    rw [Finset.card_image_of_injective _ (quotEmb r i₀).injective, Finset.card_univ,
      card_patternComponentEdges]
  have hdisj₁ : ¬ Disjoint (patternComponentEdges G₀ r i₁) E₀ := by
    rw [Finset.mem_singleton] at hj₀; subst hj₀; exact fun hd ↦ hnd₁ hd.symm
  obtain ⟨hinv₁, hstep₁⟩ := step_pattern_bound hG₀ r V₀ E₀ hinv₀ i₁ hdisj₁ n hn hp0
  let V₁ := V₀ ∪ Finset.univ.image (quotEmb r i₁); let E₁ := E₀ ∪ patternComponentEdges G₀ r i₁
  have hdisj₂ : ¬ Disjoint (patternComponentEdges G₀ r i₂) E₁ := fun hd ↦ hnd₂ <| by
    rcases (by simpa [T₁, T₀] using hj₁ : j₁ = i₁ ∨ j₁ = i₀) with rfl | rfl <;>
      [exact (hd.mono_right Finset.subset_union_right).symm;
        exact (hd.mono_right Finset.subset_union_left).symm]
  obtain ⟨hinv₂, hstep₂⟩ := step_pattern_bound hG₀ r V₁ E₁ hinv₁ i₂ hdisj₂ n hn hp0
  let V₂ := V₁ ∪ Finset.univ.image (quotEmb r i₂); let E₂ := E₁ ∪ patternComponentEdges G₀ r i₂
  have hdisj₃ : ¬ Disjoint (patternComponentEdges G₀ r i₃) E₂ := fun hd ↦ hnd₃ <| by
    rcases (by simpa [T₂, T₁, T₀] using hj₂ : j₂ = i₂ ∨ j₂ = i₁ ∨ j₂ = i₀) with rfl | rfl | rfl
    · exact (hd.mono_right Finset.subset_union_right).symm
    · exact (hd.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)).symm
    · exact (hd.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)).symm
  obtain ⟨_, hstep₃⟩ := step_pattern_bound hG₀ r V₂ E₂ hinv₂ i₃ hdisj₃ n hn hp0
  let V₃ := V₂ ∪ Finset.univ.image (quotEmb r i₃); let E₃ := E₂ ∪ patternComponentEdges G₀ r i₃
  have hV₃ : V₃ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun q ↦ by
    induction q using Quotient.ind with | _ a =>
    rcases a with ⟨i, w⟩
    rcases by simpa [T₂, T₁, T₀] using (hT₃_univ ▸ Finset.mem_univ i : i ∈ insert i₃ T₂) with
      rfl | rfl | rfl | rfl
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ w))))
  have hE₃ : E₃ = patternUnionEdges G₀ r := by
    ext e; simp only [E₃, E₂, E₁, E₀, patternUnionEdges, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    refine ⟨fun h ↦ by rcases h with (((h | h) | h) | h) <;> exact ⟨_, h⟩, fun ⟨i, he⟩ ↦ ?_⟩
    rcases by simpa [T₂, T₁, T₀] using (hT₃_univ ▸ Finset.mem_univ i : i ∈ insert i₃ T₂) with
      rfl | rfl | rfl | rfl <;> simp [he]
  set B := (n : ℝ) ^ Fintype.card W * p ^ G₀.edgeSet.ncard
  have h1 : (n : ℝ) ^ V₁.card * p ^ E₁.card ≤ B ^ 2 / Ψ := hstep₁.trans_eq (by rw [hbase, sq])
  have h2 : (n : ℝ) ^ V₂.card * p ^ E₂.card ≤ B ^ 3 / Ψ ^ 2 := by
    calc (n : ℝ) ^ V₂.card * p ^ E₂.card ≤ ((n : ℝ) ^ V₁.card * p ^ E₁.card) * B / Ψ := hstep₂
      _ ≤ (B ^ 2 / Ψ) * B / Ψ := by gcongr
      _ = B ^ 3 / Ψ ^ 2 := by ring
  calc (n : ℝ) ^ Fintype.card (PatternQuot r) * p ^ (patternUnionEdges G₀ r).card
      = (n : ℝ) ^ V₃.card * p ^ E₃.card := by rw [hV₃, hE₃, Finset.card_univ]
    _ ≤ ((n : ℝ) ^ V₂.card * p ^ E₂.card) * B / Ψ := hstep₃
    _ ≤ (B ^ 3 / Ψ ^ 2) * B / Ψ := by gcongr
    _ = B ^ 4 / Ψ ^ 3 := by ring

/-- **Connected 4-tuple diagram bound**: for any nonempty finite graph `G₀`, there is `C > 0`
(depending only on `G₀`) such that whenever `|W| ≤ |V|`, `φ` is an edge-coordinate injection, and
`0 < p < 1`, the sum of `p ^ |⋃ i, edgeCoords φ G₀ (f i)|` over edge-connected 4-tuples `f`
is at most `C * (n^{v₀} p^{e₀})^4 / Ψ^3`. -/
theorem exists_connected_quadruple_sum_le {W : Type v} [Fintype W]
    {G₀ : SimpleGraph W} (hG₀ : G₀ ≠ ⊥) :
    ∃ C > 0, ∀ (V : Type u) [Fintype V], Fintype.card W ≤ Fintype.card V →
      ∀ (φ : {e : Sym2 V // ¬ e.IsDiag} ↪ ℕ) (p : ℝ), 0 < p → p < 1 →
        let Ψ : ℝ := sInf ((fun H : G₀.Subgraph ↦
          (Fintype.card V : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard) ''
          {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard})
        ∑ f : Fin 4 → (W ↪ V),
          (if IsConnectedQuadruple φ G₀ f then
            p ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (f i)).card
          else 0) ≤
          C * ((Fintype.card V : ℝ) ^ Fintype.card W * p ^ G₀.edgeSet.ncard) ^ 4 / Ψ ^ 3 := by
  classical
  have hv₀_pos : 1 ≤ Fintype.card W := by
    obtain ⟨e, _⟩ := SimpleGraph.edgeSet_nonempty.mpr hG₀
    induction e using Sym2.ind with | _ u _ => exact Fintype.card_pos_iff.mpr ⟨u⟩
  let P_conn : Finset (Pattern W) := Finset.univ.filter (fun r ↦ IsConnectedPattern G₀ r)
  refine ⟨(P_conn.card : ℝ) + 1, by positivity, ?_⟩
  intro V _ hnV φ p hp0 hp1; dsimp only
  set n := Fintype.card V; have hn_pos : 1 ≤ n := hv₀_pos.trans hnV
  set Ψ : ℝ := sInf ((fun H : G₀.Subgraph ↦
    (n : ℝ) ^ H.verts.ncard * p ^ H.edgeSet.ncard) ''
    {H : G₀.Subgraph | 1 ≤ H.edgeSet.ncard})
  obtain ⟨_, _, _, hΨ_pos, _⟩ := exists_min_subgraph_weight hG₀ n hn_pos hp0
  have hsplit :
      ∑ f : Fin 4 → (W ↪ V),
          (if IsConnectedQuadruple φ G₀ f then
            p ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (f i)).card
          else 0) =
        ∑ r ∈ P_conn, ∑ f ∈ (Finset.univ : Finset (Fin 4 → (W ↪ V))) with patternOf f = r,
          p ^ (patternUnionEdges G₀ r).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Pattern W)))
      (g := patternOf (V := V)) (fun _ _ ↦ Finset.mem_univ _)]
    calc ∑ r : Pattern W, ∑ f ∈ Finset.univ with patternOf f = r,
            (if IsConnectedQuadruple φ G₀ f then
              p ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (f i)).card
            else 0)
        = ∑ r ∈ P_conn, ∑ f ∈ (Finset.univ : Finset (Fin 4 → (W ↪ V))) with patternOf f = r,
            (if IsConnectedQuadruple φ G₀ f then
              p ^ (Finset.univ.biUnion fun i ↦ edgeCoords φ G₀ (f i)).card
            else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ P_conn) fun r _ hr ↦ Finset.sum_eq_zero
            fun f hf ↦ ite_eq_right_iff.mpr fun hc ↦ absurd
              ((isConnectedQuadruple_iff_isConnectedPattern φ G₀ (Finset.mem_filter.mp hf).2).mp hc)
              fun hcp ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hcp⟩)
      _ = ∑ r ∈ P_conn, ∑ f ∈ (Finset.univ : Finset (Fin 4 → (W ↪ V))) with patternOf f = r,
            p ^ (patternUnionEdges G₀ r).card :=
          Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun f hf ↦ by
            have hpat : patternOf f = r := (Finset.mem_filter.mp hf).2
            have hconn := (isConnectedQuadruple_iff_isConnectedPattern φ G₀ hpat).mpr
              (Finset.mem_filter.mp hr).2
            rw [ite_eq_left_iff.mpr fun h ↦ (h hconn).elim, card_biUnion_edgeCoords_eq φ G₀ hpat]
  rw [hsplit]
  set M := ((n : ℝ) ^ Fintype.card W * p ^ G₀.edgeSet.ncard) ^ 4 / Ψ ^ 3
  have hM_nn : 0 ≤ M := by positivity
  calc ∑ r ∈ P_conn, ∑ f ∈ (Finset.univ : Finset (Fin 4 → (W ↪ V))) with patternOf f = r,
        p ^ (patternUnionEdges G₀ r).card
      = ∑ r ∈ P_conn,
          ((Finset.univ.filter fun f : Fin 4 → (W ↪ V) ↦ patternOf f = r).card : ℝ) *
            p ^ (patternUnionEdges G₀ r).card :=
        Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ P_conn, (n : ℝ) ^ Fintype.card (PatternQuot r) * p ^ (patternUnionEdges G₀ r).card :=
        Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_right (card_patternFiber_le r) (pow_nonneg hp0.le _)
    _ ≤ ∑ _ ∈ P_conn, M := Finset.sum_le_sum fun r hr ↦
        connected_pattern_bound hG₀ (Finset.mem_filter.mp hr).2 n hn_pos hp0
    _ = (P_conn.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((P_conn.card : ℝ) + 1) * M :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM_nn
    _ = ((P_conn.card : ℝ) +
          1) * ((n : ℝ) ^ Fintype.card W * p ^ G₀.edgeSet.ncard) ^ 4 / Ψ ^ 3 := by
        simp only [M]; ring

end MainBounds

end PaperLib.SimpleGraph

end
