module

public import PaperLib.Combinatorics.SimpleGraph.DistinguishingColoring.Basic

import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Andersen–Thomassen Infinite Regular Subtrees and Spanning Trees

Transfinite constructions under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of infinite cardinal-regular tree subgraphs and spanning trees in simple graphs,
formalizing the theorems of Andersen and Thomassen (1980):

1. **Pointed infinite regular subtrees**: every simple graph whose vertices all have cardinal
   degree at least an infinite cardinal `δ` ($\aleph_0 \le \delta$) contains a `δ`-cardinal-regular
   tree subgraph passing through any prescribed vertex `v₀`.
2. **Infinite regular spanning trees and forests**: every connected `α`-cardinal-regular simple
   graph of infinite degree ($\aleph_0 \le \alpha$) admits an `α`-cardinal-regular spanning tree,
   constructed by transfinite recursion over the initial ordinal of `α` interleaving finite walk
   absorptions with fresh leaf attachments; consequently, every (not necessarily connected)
   `α`-cardinal-regular graph with $\aleph_0 \le \alpha$ admits an `α`-cardinal-regular spanning
   forest.
3. **Positive and hypothesis-sharpness witnesses**: existence of an $\aleph_0$-cardinal-regular
   spanning tree in the countable complete graph `⊤ : SimpleGraph ℕ`, together with counterexamples
   demonstrating sharpness of both the infinite-degree hypothesis (on $K_3$) and the connectedness
   hypothesis (on $K_{\aleph_0} \sqcup K_{\aleph_0}$).

## Main results

- **Pointed infinite regular subtrees**:
  `PaperLib.SimpleGraph.exists_isTree_subgraph_isCardinalRegular_mem`,
  `PaperLib.SimpleGraph.exists_isTree_subgraph_isCardinalRegular`,
  `PaperLib.SimpleGraph.exists_isTree_subgraph_isCardinalRegular_minCardinalDegree_mem`,
  `PaperLib.SimpleGraph.exists_isTree_subgraph_isCardinalRegular_minCardinalDegree`.
- **Infinite regular spanning trees and spanning forests**:
  `PaperLib.SimpleGraph.Connected.exists_isSpanning_isTree_subgraph_isCardinalRegular`,
  `PaperLib.SimpleGraph.Connected.exists_spanning_isTree_isCardinalRegular`,
  `PaperLib.SimpleGraph.IsCardinalRegular.exists_spanning_isAcyclic_isCardinalRegular`.
- **Benchmark and sharpness witnesses**:
  `PaperLib.SimpleGraph.exists_spanning_isTree_isCardinalRegular_top_nat`,
  `PaperLib.SimpleGraph.not_exists_spanning_isTree_isCardinalRegular_two_top_fin_three`,
  `PaperLib.SimpleGraph.not_exists_isTree_subgraph_isCardinalRegular_two_top_fin_three`,
  `PaperLib.SimpleGraph.isCardinalRegular_sigmaGraph_bool_top_nat`,
  `PaperLib.SimpleGraph.not_exists_spanning_isTree_sigmaGraph_bool_top_nat`.

## References

- L. D. Andersen and C. Thomassen, *The cover-index of infinite graphs*, Aequationes Mathematicae
  **20** (1980), no. 1, 244–251, DOI: `10.1007/bf02190516`.
- W. Imrich, S. Klavžar, and V. Trofimov, *Distinguishing Infinite Graphs*, Electronic Journal of
  Combinatorics **14** (2007), no. 1, DOI: `10.37236/954`.
- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics **173**, Springer, 2017,
  DOI: `10.1007/978-3-662-53622-3`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped Cardinal

universe u

/-! ### 1. Pointed Andersen–Thomassen Infinite Regular Subtree Theorem -/

section PointedSubtree

private lemma mk_Iio_ord_toType_lt {δ : Cardinal.{u}} (ξ : δ.ord.ToType) :
    #(Set.Iio ξ) < δ := by
  have h := Cardinal.mk_Iio_lt ξ (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  rwa [Cardinal.mk_ord_toType] at h

private lemma mk_Iic_ord_toType_lt {δ : Cardinal.{u}} (hδ : Cardinal.aleph0 ≤ δ)
    (ξ : δ.ord.ToType) : #(Set.Iic ξ) < δ := by
  have hsub : Set.Iic ξ ⊆ insert ξ (Set.Iio ξ) := fun _ hη ↦ (eq_or_lt_of_le hη).elim Or.inl Or.inr
  calc
    #(Set.Iic ξ) ≤ #(insert ξ (Set.Iio ξ) : Set δ.ord.ToType) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #(Set.Iio ξ) + 1 := Cardinal.mk_insert_le
    _ < δ := Cardinal.add_lt_of_lt hδ (mk_Iio_ord_toType_lt ξ) (Cardinal.one_lt_aleph0.trans_le hδ)

private def withBotEquivSumPUnit (α : Type u) : WithBot α ≃ α ⊕ PUnit.{u + 1} where
  toFun x := WithBot.recBotCoe (Sum.inr PUnit.unit) Sum.inl x
  invFun s := Sum.elim (fun a : α ↦ (a : WithBot α)) (fun _ : PUnit.{u + 1} ↦ (⊥ : WithBot α)) s
  left_inv x := by cases x <;> rfl
  right_inv s := by cases s <;> rfl

private lemma mk_withBot_prod_ord_toType_eq {δ : Cardinal.{u}} (hδ : Cardinal.aleph0 ≤ δ) :
    #(WithBot δ.ord.ToType × δ.ord.ToType) = #δ.ord.ToType := by
  have hwb : #(WithBot δ.ord.ToType) = δ :=
    (Cardinal.mk_congr (withBotEquivSumPUnit δ.ord.ToType)).trans
      ((by simp : #(δ.ord.ToType ⊕ PUnit.{u + 1}) = δ + 1).trans
        (Cardinal.add_eq_left hδ (Cardinal.one_le_aleph0.trans hδ)))
  simp [hwb, Cardinal.mul_eq_self hδ]

private noncomputable def parentIdx {μ : Type u} [LinearOrder μ] (ψ : μ ≃ WithBot μ × μ)
    (ξ : μ) : Option {η : μ // η < ξ} := by
  classical
  exact match (ψ ξ).1 with
  | ⊥ => none
  | (η : μ) => if h : η < ξ then some ⟨η, h⟩ else none

private noncomputable def parentVal {μ : Type u} [LinearOrder μ] (ψ : μ ≃ WithBot μ × μ)
    (ξ : μ) : WithBot μ :=
  match parentIdx ψ ξ with | none => ⊥ | some p => (p.1 : WithBot μ)

private lemma parentVal_lt {μ : Type u} [LinearOrder μ] (ψ : μ ≃ WithBot μ × μ) (ξ : μ) :
    parentVal ψ ξ < (ξ : WithBot μ) := by
  dsimp only [parentVal]
  cases parentIdx ψ ξ with
  | none => exact WithBot.bot_lt_coe ξ
  | some p => exact WithBot.coe_lt_coe.mpr p.2

private lemma mk_fiber_parentVal {δ : Cardinal.{u}} (hδ : Cardinal.aleph0 ≤ δ)
    (ψ : δ.ord.ToType ≃ WithBot δ.ord.ToType × δ.ord.ToType) (a : WithBot δ.ord.ToType) :
    #({ξ : δ.ord.ToType | parentVal ψ ξ = a} : Set δ.ord.ToType) = δ := by
  refine le_antisymm ((Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType δ)) ?_
  cases a with
  | bot =>
    let f : δ.ord.ToType → {ξ : δ.ord.ToType | parentVal ψ ξ = ⊥} :=
      fun ζ ↦ ⟨ψ.symm (⊥, ζ), by dsimp only [parentVal, parentIdx]; simp⟩
    have hf : Function.Injective f := fun _ _ h ↦
      (Prod.mk.inj (ψ.symm.injective (congrArg Subtype.val h))).2
    exact (Cardinal.mk_ord_toType δ).symm.trans_le (Cardinal.mk_le_of_injective hf)
  | coe η =>
    let S : Set δ.ord.ToType := Set.range fun ζ : δ.ord.ToType ↦ ψ.symm ((η : WithBot _), ζ)
    have hS_inj : Function.Injective (fun ζ : δ.ord.ToType ↦
        (⟨ψ.symm ((η : WithBot _), ζ), ζ, rfl⟩ : S)) :=
      fun _ _ h ↦ (Prod.mk.inj (ψ.symm.injective (congrArg Subtype.val h))).2
    have hS_mk : #S = δ := le_antisymm ((Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType δ))
      ((Cardinal.mk_ord_toType δ).symm.trans_le (Cardinal.mk_le_of_injective hS_inj))
    have hdiff_mk : δ ≤ #(S \ Set.Iic η : Set δ.ord.ToType) := by
      by_contra! hlt
      have hle := hS_mk ▸ Cardinal.le_mk_sdiff_add_mk S (Set.Iic η)
      exact (Cardinal.add_lt_of_lt hδ hlt (mk_Iic_ord_toType_lt hδ η)).not_ge hle
    have hsub : S \ Set.Iic η ⊆ {ξ : δ.ord.ToType | parentVal ψ ξ = (η : WithBot _)} := by
      rintro _ ⟨⟨ζ, rfl⟩, hnot_le⟩
      have hlt : η < ψ.symm ((η : WithBot _), ζ) := lt_of_not_ge hnot_le
      dsimp only [Set.mem_ofPred_eq, parentVal, parentIdx]; simp [hlt]
    exact hdiff_mk.trans (Cardinal.mk_le_mk_of_subset hsub)

private def modelTree {μ : Type u} [LinearOrder μ] (ψ : μ ≃ WithBot μ × μ) :
    SimpleGraph (WithBot μ) where
  Adj a b := (∃ ξ : μ, a = parentVal ψ ξ ∧ b = (ξ : WithBot μ)) ∨
    (∃ ξ : μ, b = parentVal ψ ξ ∧ a = (ξ : WithBot μ))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨ξ, rfl, h2⟩ | ⟨ξ, rfl, h2⟩ <;> exact (parentVal_lt ψ ξ).ne h2⟩

private lemma isTree_modelTree {μ : Type u} [LinearOrder μ] [WellFoundedLT μ]
    (ψ : μ ≃ WithBot μ × μ) : (modelTree ψ).IsTree := by
  refine ⟨?_, isAcyclic_of_forall_adj_le_eq (id : WithBot μ → WithBot μ) fun v u w hvu hvw huv hwv ↦
    ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨⊥, fun a ↦ ?_⟩
    cases a with
    | bot => exact Reachable.refl ⊥
    | coe ξ =>
      refine wellFounded_lt.induction
        (C := fun ζ : μ ↦ (modelTree ψ).Reachable ⊥ (ζ : WithBot μ)) ξ fun ξ ih ↦ ?_
      have hadj : (modelTree ψ).Adj (parentVal ψ ξ) (ξ : WithBot μ) := Or.inl ⟨ξ, rfl, rfl⟩
      cases hp : parentVal ψ ξ with
      | bot => rw [hp] at hadj; exact hadj.reachable
      | coe η =>
        have hlt : η < ξ := WithBot.coe_lt_coe.mp (hp ▸ parentVal_lt ψ ξ)
        rw [hp] at hadj; exact (ih η hlt).trans hadj.reachable
  · have hparent : ∀ {x : WithBot μ}, (modelTree ψ).Adj v x → x ≤ v →
        ∃ ξ : μ, v = (ξ : WithBot μ) ∧ x = parentVal ψ ξ := fun hvx hxv ↦ by
      rcases hvx with ⟨ξ, rfl, rfl⟩ | ⟨ξ, rfl, rfl⟩
      · exact absurd (parentVal_lt ψ ξ) (not_lt_of_ge hxv)
      · exact ⟨ξ, rfl, rfl⟩
    obtain ⟨ξ₁, hv₁, rfl⟩ := hparent hvu huv
    obtain ⟨ξ₂, hv₂, rfl⟩ := hparent hvw hwv
    obtain rfl : ξ₁ = ξ₂ := WithBot.coe_inj.mp (hv₁.symm.trans hv₂)
    rfl

private lemma isCardinalRegular_modelTree {δ : Cardinal.{u}} (hδ : Cardinal.aleph0 ≤ δ)
    (ψ : δ.ord.ToType ≃ WithBot δ.ord.ToType × δ.ord.ToType) :
    IsCardinalRegular (modelTree ψ) δ := by
  intro a; rw [cardinalDegree_def]
  let C : Set (WithBot δ.ord.ToType) :=
    (fun ξ : δ.ord.ToType ↦ (ξ : WithBot δ.ord.ToType)) '' {ξ | parentVal ψ ξ = a}
  have hC_mk : #C = δ :=
    (Cardinal.mk_image_eq WithBot.coe_injective).trans (mk_fiber_parentVal hδ ψ a)
  cases a with
  | bot =>
    have heq : (modelTree ψ).neighborSet ⊥ = C := by
      ext b; simp only [mem_neighborSet, modelTree, C, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨?_, fun ⟨ξ, hπ, hb⟩ ↦ Or.inl ⟨ξ, hπ.symm, hb.symm⟩⟩
      rintro (⟨ξ, hπ, rfl⟩ | ⟨_, _, hbot⟩)
      · exact ⟨ξ, hπ.symm, rfl⟩
      · exact absurd hbot.symm WithBot.coe_ne_bot
    rw [heq, hC_mk]
  | coe η =>
    have hsub₁ : C ⊆ (modelTree ψ).neighborSet (η : WithBot δ.ord.ToType) := by
      rintro _ ⟨ξ, hπ, rfl⟩; exact Or.inl ⟨ξ, hπ.symm, rfl⟩
    have hsub₂ : (modelTree ψ).neighborSet (η : WithBot δ.ord.ToType) ⊆
        insert (parentVal ψ η) C := by
      rintro b (⟨ξ, hπ, rfl⟩ | ⟨ξ, rfl, hcoe⟩)
      · exact Set.mem_insert_of_mem _ ⟨ξ, hπ.symm, rfl⟩
      · obtain rfl : ξ = η := WithBot.coe_inj.mp hcoe.symm; exact Set.mem_insert _ _
    refine le_antisymm ?_ (hC_mk.symm.trans_le (Cardinal.mk_le_mk_of_subset hsub₁))
    calc
      #((modelTree ψ).neighborSet (η : WithBot δ.ord.ToType))
        ≤ #(insert (parentVal ψ η) C : Set (WithBot δ.ord.ToType)) :=
          Cardinal.mk_le_mk_of_subset hsub₂
      _ ≤ #C + 1 := Cardinal.mk_insert_le
      _ = δ := (congrArg (· + 1) hC_mk).trans
          (Cardinal.add_eq_left hδ (Cardinal.one_le_aleph0.trans hδ))

private lemma embedUsed_mk_lt {V : Type u} {G : SimpleGraph V} {δ : Cardinal.{u}}
    (hδ : Cardinal.aleph0 ≤ δ) (hdeg : ∀ v : V, δ ≤ cardinalDegree G v) (v₀ p : V)
    (ξ : δ.ord.ToType) (f : ∀ η : δ.ord.ToType, η < ξ → V) :
    #(insert v₀ (Set.range fun q : Set.Iio ξ ↦ f q.1 q.2) : Set V) < #(G.neighborSet p) := by
  calc
    #(insert v₀ (Set.range fun q : Set.Iio ξ ↦ f q.1 q.2) : Set V)
      ≤ #(Set.range fun q : Set.Iio ξ ↦ f q.1 q.2) + 1 := Cardinal.mk_insert_le
    _ ≤ #(Set.Iio ξ) + 1 := add_le_add Cardinal.mk_range_le le_rfl
    _ < δ := Cardinal.add_lt_of_lt hδ (mk_Iio_ord_toType_lt ξ) (Cardinal.one_lt_aleph0.trans_le hδ)
    _ ≤ #(G.neighborSet p) := hdeg p

private noncomputable def embedStep {V : Type u} {G : SimpleGraph V} {δ : Cardinal.{u}}
    (hδ : Cardinal.aleph0 ≤ δ) (hdeg : ∀ v : V, δ ≤ cardinalDegree G v) (v₀ : V)
    (ψ : δ.ord.ToType ≃ WithBot δ.ord.ToType × δ.ord.ToType) (ξ : δ.ord.ToType)
    (f : ∀ η : δ.ord.ToType, η < ξ → V) : V :=
  let p : V := match parentIdx ψ ξ with | none => v₀ | some q => f q.1 q.2
  (Cardinal.sdiff_nonempty_of_mk_lt_mk (embedUsed_mk_lt hδ hdeg v₀ p ξ f)).some

private noncomputable def embedLeaf {V : Type u} {G : SimpleGraph V} {δ : Cardinal.{u}}
    (hδ : Cardinal.aleph0 ≤ δ) (hdeg : ∀ v : V, δ ≤ cardinalDegree G v) (v₀ : V)
    (ψ : δ.ord.ToType ≃ WithBot δ.ord.ToType × δ.ord.ToType) : δ.ord.ToType → V :=
  WellFounded.fix wellFounded_lt (embedStep hδ hdeg v₀ ψ)

private noncomputable def embedVert {V : Type u} {G : SimpleGraph V} {δ : Cardinal.{u}}
    (hδ : Cardinal.aleph0 ≤ δ) (hdeg : ∀ v : V, δ ≤ cardinalDegree G v) (v₀ : V)
    (ψ : δ.ord.ToType ≃ WithBot δ.ord.ToType × δ.ord.ToType) : WithBot δ.ord.ToType → V :=
  WithBot.recBotCoe v₀ (embedLeaf hδ hdeg v₀ ψ)

private lemma embedLeaf_mem_sdiff {V : Type u} {G : SimpleGraph V} {δ : Cardinal.{u}}
    (hδ : Cardinal.aleph0 ≤ δ) (hdeg : ∀ v : V, δ ≤ cardinalDegree G v) (v₀ : V)
    (ψ : δ.ord.ToType ≃ WithBot δ.ord.ToType × δ.ord.ToType) (ξ : δ.ord.ToType) :
    embedLeaf hδ hdeg v₀ ψ ξ ∈
      G.neighborSet (embedVert hδ hdeg v₀ ψ (parentVal ψ ξ)) \
        insert v₀ (Set.range fun q : Set.Iio ξ ↦ embedLeaf hδ hdeg v₀ ψ q.1) := by
  have hfix := WellFounded.fix_eq wellFounded_lt (embedStep hδ hdeg v₀ ψ) ξ
  dsimp only [embedLeaf] at hfix ⊢; rw [hfix]
  have hp : (match parentIdx ψ ξ with
      | none => v₀
      | some q => WellFounded.fix wellFounded_lt (embedStep hδ hdeg v₀ ψ) q.1) =
      embedVert hδ hdeg v₀ ψ (parentVal ψ ξ) := by
    dsimp only [parentVal, embedVert, embedLeaf]; cases parentIdx ψ ξ <;> rfl
  have hmem := (Cardinal.sdiff_nonempty_of_mk_lt_mk (embedUsed_mk_lt hδ hdeg v₀
    (match parentIdx ψ ξ with
      | none => v₀
      | some q => WellFounded.fix wellFounded_lt (embedStep hδ hdeg v₀ ψ) q.1)
    ξ (fun η _ ↦ WellFounded.fix wellFounded_lt (embedStep hδ hdeg v₀ ψ) η))).some_mem
  simpa only [embedStep, hp] using hmem

private lemma embedVert_injective {V : Type u} {G : SimpleGraph V} {δ : Cardinal.{u}}
    (hδ : Cardinal.aleph0 ≤ δ) (hdeg : ∀ v : V, δ ≤ cardinalDegree G v) (v₀ : V)
    (ψ : δ.ord.ToType ≃ WithBot δ.ord.ToType × δ.ord.ToType) :
    Function.Injective (embedVert hδ hdeg v₀ ψ) := by
  have hne_root : ∀ ξ : δ.ord.ToType, embedLeaf hδ hdeg v₀ ψ ξ ≠ v₀ := fun ξ h ↦
    (embedLeaf_mem_sdiff hδ hdeg v₀ ψ ξ).2 (Set.mem_insert_iff.mpr (Or.inl h))
  have hne_lt : ∀ {η ξ : δ.ord.ToType}, η < ξ →
      embedLeaf hδ hdeg v₀ ψ η ≠ embedLeaf hδ hdeg v₀ ψ ξ := fun hlt h ↦
    (embedLeaf_mem_sdiff hδ hdeg v₀ ψ _).2 (Set.mem_insert_of_mem _ ⟨⟨_, hlt⟩, h⟩)
  intro a b hab
  cases a with
  | bot => cases b with | bot => rfl | coe ξ => exact absurd hab.symm (hne_root ξ)
  | coe ξ₁ =>
    cases b with
    | bot => exact absurd hab (hne_root ξ₁)
    | coe ξ₂ =>
      rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
      · exact absurd hab (hne_lt hlt)
      · rfl
      · exact absurd hab.symm (hne_lt hgt)

/-- **Andersen–Thomassen Pointed Infinite Regular Subtree Theorem**: if `δ` is an infinite
cardinal ($\aleph_0 \le \delta$) and every vertex of `G` has cardinal degree at least `δ`, then for
every vertex `v₀ : V` there exists a tree subgraph `T : G.Subgraph` containing `v₀` that is
`δ`-cardinal-regular. -/
theorem exists_isTree_subgraph_isCardinalRegular_mem {V : Type u} {G : SimpleGraph V}
    {δ : Cardinal.{u}} (hδ : Cardinal.aleph0 ≤ δ)
    (hdeg : ∀ v : V, δ ≤ cardinalDegree G v) (v₀ : V) :
    ∃ T : G.Subgraph, v₀ ∈ T.verts ∧ T.coe.IsTree ∧ IsCardinalRegular T.coe δ := by
  let ψ := Classical.choice (Cardinal.eq.mp (mk_withBot_prod_ord_toType_eq hδ).symm)
  let u := embedVert hδ hdeg v₀ ψ
  have hu_inj : Function.Injective u := embedVert_injective hδ hdeg v₀ ψ
  have hu_adj : ∀ ξ : δ.ord.ToType, G.Adj (u (parentVal ψ ξ)) (u (ξ : WithBot _)) :=
    fun ξ ↦ (embedLeaf_mem_sdiff hδ hdeg v₀ ψ ξ).1
  let H := modelTree ψ
  let T : G.Subgraph :=
    { verts := Set.range u
      Adj := fun x y ↦ ∃ a b : WithBot δ.ord.ToType, u a = x ∧ u b = y ∧ H.Adj a b
      adj_sub := fun ⟨_, _, ha, hb, hab⟩ ↦ by
        subst ha; subst hb
        rcases hab with ⟨ξ, rfl, rfl⟩ | ⟨ξ, rfl, rfl⟩
        · exact hu_adj ξ
        · exact (hu_adj ξ).symm
      edge_vert := fun ⟨a, _, ha, _, _⟩ ↦ ⟨a, ha⟩
      symm := ⟨fun _ _ ⟨a, b, ha, hb, hab⟩ ↦ ⟨b, a, hb, ha, hab.symm⟩⟩ }
  let iso : H ≃g T.coe :=
    { toEquiv := Equiv.ofInjective u hu_inj
      map_rel_iff' := fun {a b} ↦ by
        dsimp only [T, Subgraph.coe_adj, Equiv.ofInjective_apply]
        refine ⟨fun ⟨_, _, ha, hb, hab⟩ ↦ hu_inj ha ▸ hu_inj hb ▸ hab,
          fun h ↦ ⟨a, b, rfl, rfl, h⟩⟩ }
  exact ⟨T, ⟨⊥, rfl⟩, iso.isTree_iff.mp (isTree_modelTree ψ),
    (Iso.isCardinalRegular_iff iso).mp (isCardinalRegular_modelTree hδ ψ)⟩

/-- Unpointed form of the Andersen–Thomassen infinite regular subtree theorem on a nonempty
graph whose vertices all have cardinal degree at least an infinite cardinal `δ`. -/
theorem exists_isTree_subgraph_isCardinalRegular {V : Type u} [Nonempty V] {G : SimpleGraph V}
    {δ : Cardinal.{u}} (hδ : Cardinal.aleph0 ≤ δ)
    (hdeg : ∀ v : V, δ ≤ cardinalDegree G v) :
    ∃ T : G.Subgraph, T.coe.IsTree ∧ IsCardinalRegular T.coe δ :=
  let ⟨v₀⟩ := ‹Nonempty V›
  let ⟨T, _, htree, hreg⟩ := exists_isTree_subgraph_isCardinalRegular_mem hδ hdeg v₀
  ⟨T, htree, hreg⟩

/-- If `G` has infinite minimum cardinal degree ($\aleph_0 \le \delta(G)$), then through every
vertex `v₀ : V` there passes a `minCardinalDegree G`-cardinal-regular tree subgraph of `G`. -/
theorem exists_isTree_subgraph_isCardinalRegular_minCardinalDegree_mem
    {V : Type u} {G : SimpleGraph V} (hδ : Cardinal.aleph0 ≤ minCardinalDegree G) (v₀ : V) :
    ∃ T : G.Subgraph,
      v₀ ∈ T.verts ∧ T.coe.IsTree ∧ IsCardinalRegular T.coe (minCardinalDegree G) :=
  exists_isTree_subgraph_isCardinalRegular_mem hδ (minCardinalDegree_le_cardinalDegree G) v₀

/-- Every simple graph `G` with infinite minimum cardinal degree ($\aleph_0 \le \delta(G)$)
contains a `minCardinalDegree G`-cardinal-regular tree subgraph. -/
theorem exists_isTree_subgraph_isCardinalRegular_minCardinalDegree
    {V : Type u} {G : SimpleGraph V} (hδ : Cardinal.aleph0 ≤ minCardinalDegree G) :
    ∃ T : G.Subgraph, T.coe.IsTree ∧ IsCardinalRegular T.coe (minCardinalDegree G) :=
  let ⟨⟨v₀⟩, _⟩ := aleph0_le_minCardinalDegree_iff.mp hδ
  let ⟨T, _, htree, hreg⟩ := exists_isTree_subgraph_isCardinalRegular_minCardinalDegree_mem hδ v₀
  ⟨T, htree, hreg⟩

end PointedSubtree

/-! ### 2. Andersen–Thomassen Infinite Regular Spanning Tree Theorem -/

section SpanningTree

section SubgraphHelpers

variable {V : Type u} {G : SimpleGraph V}

private lemma isTree_coe_sup_subgraphOfAdj {S : G.Subgraph} (hS : S.coe.IsTree)
    {u w : V} (hu : u ∈ S.verts) (hw : w ∉ S.verts) (hadj : G.Adj u w) :
    (S ⊔ G.subgraphOfAdj hadj).coe.IsTree := by
  classical
  let S' := S ⊔ G.subgraphOfAdj hadj
  have hu' : u ∈ S'.verts := Set.mem_union_left _ hu
  have hw' : w ∈ S'.verts := Set.mem_union_right _ (by simp)
  have hadj' : S'.coe.Adj ⟨u, hu'⟩ ⟨w, hw'⟩ :=
    Subgraph.sup_adj.mpr (Or.inr (subgraphOfAdj_adj_self hadj))
  refine ⟨?_, ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨u, hu'⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    rcases hx with hxS | hxw
    · exact (hS.connected ⟨u, hu⟩ ⟨x, hxS⟩).map (Subgraph.inclusion le_sup_left)
    · simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxw
      rcases hxw with rfl | rfl
      · exact Reachable.refl _
      · exact hadj'.reachable
  · intro z c hc
    by_cases hmem : (⟨w, hw'⟩ : S'.verts) ∈ c.support
    · have hc_rot := hc.rotate hmem
      let c' := c.rotate ⟨w, hw'⟩ hmem
      have huniq_nbr : ∀ y : S'.verts, S'.coe.Adj ⟨w, hw'⟩ y → y = ⟨u, hu'⟩ := fun y hwy ↦ by
        change S'.Adj w y.1 at hwy
        rcases Subgraph.sup_adj.mp hwy with hwS | hw_edge
        · exact absurd (S.edge_vert hwS) hw
        · rw [subgraphOfAdj_adj, Sym2.eq_iff] at hw_edge
          rcases hw_edge with ⟨huw, _⟩ | ⟨huy, _⟩
          · rw [huw] at hu; exact absurd hu hw
          · exact Subtype.ext huy.symm
      exact hc_rot.snd_ne_penultimate ((huniq_nbr _ (c'.adj_snd hc_rot.not_nil)).trans
        (huniq_nbr _ (c'.adj_penultimate hc_rot.not_nil).symm).symm)
    · let A : Set S'.verts := {x | x.1 ∈ S.verts}
      have hsupp : ∀ x ∈ c.support, x ∈ A := fun x hx ↦ by
        rcases x.2 with hxS | hxw
        · exact hxS
        · simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxw
          rcases hxw with hxu | hxw'
          · change x.1 ∈ S.verts; rw [hxu]; exact hu
          · have hx_eq : x = ⟨w, hw'⟩ := Subtype.ext hxw'
            rw [hx_eq] at hx; exact absurd hx hmem
      let f : S'.coe.induce A →g S.coe :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          map_rel' := fun {x y} hxy ↦ by
            change S'.Adj x.1.1 y.1.1 at hxy
            rcases Subgraph.sup_adj.mp hxy with hS_xy | hedge
            · exact hS_xy
            · rw [subgraphOfAdj_adj, Sym2.eq_iff] at hedge
              rcases hedge with ⟨_, hwy⟩ | ⟨_, hwx⟩
              · have hyS : y.1.1 ∈ S.verts := y.2; rw [← hwy] at hyS; exact absurd hyS hw
              · have hxS : x.1.1 ∈ S.verts := x.2; rw [← hwx] at hxS; exact absurd hxS hw }
      have hf_inj : Function.Injective f := fun _ _ h ↦
        Subtype.ext (Subtype.ext (congrArg Subtype.val h : (f _).1 = (f _).1))
      let cA := c.induce A hsupp
      have hcA : cA.IsCycle := Walk.IsCycle.of_map (f := (Embedding.induce A).toHom)
        (by rwa [Walk.map_induce])
      exact hS.isAcyclic (cA.map f) (hcA.map hf_inj)

private lemma sdiff_verts_sup_subgraphOfAdj_finite (S : G.Subgraph) {u w : V}
    (hu : u ∈ S.verts) (hadj : G.Adj u w) :
    ((S ⊔ G.subgraphOfAdj hadj).verts \ S.verts).Finite := by
  refine (Set.finite_singleton w).subset fun x ⟨hx_sup, hx_not⟩ ↦ ?_
  rcases hx_sup with hxS | hxw
  · exact absurd hxS hx_not
  · simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxw
    rcases hxw with rfl | rfl
    · exact absurd hu hx_not
    · exact Set.mem_singleton _

private lemma exists_isTree_le_mem_finite_sdiff_of_walk {u v : V} (p : G.Walk u v)
    {S : G.Subgraph} (hS : S.coe.IsTree) (hu : u ∈ S.verts) :
    ∃ S' : G.Subgraph, S ≤ S' ∧ v ∈ S'.verts ∧ (S'.verts \ S.verts).Finite ∧ S'.coe.IsTree := by
  induction p generalizing S with
  | nil => exact ⟨S, le_rfl, hu, by simp, hS⟩
  | @cons u x v hux q ih =>
    by_cases hx : x ∈ S.verts
    · exact ih hS hx
    · let S₁ := S ⊔ G.subgraphOfAdj hux
      obtain ⟨S', hle, hv, hfin, htree⟩ := ih (isTree_coe_sup_subgraphOfAdj hS hu hx hux)
        (Set.mem_union_right _ (by simp))
      have hsub : S'.verts \ S.verts ⊆ (S'.verts \ S₁.verts) ∪ (S₁.verts \ S.verts) :=
        fun z hz ↦ (em (z ∈ S₁.verts)).elim (fun hz₁ ↦ Or.inr ⟨hz₁, hz.2⟩)
          (fun hz₁ ↦ Or.inl ⟨hz.1, hz₁⟩)
      exact ⟨S', le_sup_left.trans hle, hv,
        (hfin.union (sdiff_verts_sup_subgraphOfAdj_finite S hu hux)).subset hsub, htree⟩

private lemma exists_isTree_le_mem_finite_sdiff (hconn : G.Connected) {S : G.Subgraph}
    (hS : S.coe.IsTree) (v : V) :
    ∃ S' : G.Subgraph, S ≤ S' ∧ v ∈ S'.verts ∧ (S'.verts \ S.verts).Finite ∧ S'.coe.IsTree := by
  obtain ⟨⟨u, hu⟩⟩ := hS.connected.nonempty
  obtain ⟨p⟩ := hconn.preconnected u v
  exact exists_isTree_le_mem_finite_sdiff_of_walk p hS hu

private lemma exists_step_extension (hconn : G.Connected) {α : Cardinal.{u}}
    (hα : Cardinal.aleph0 ≤ α) (hreg : IsCardinalRegular G α) {S : G.Subgraph}
    (hS : S.coe.IsTree) (hlt : #S.verts < α) (v : V) :
    ∃ (S' : G.Subgraph) (w : V),
      S ≤ S' ∧ v ∈ S'.verts ∧ w ∈ S'.verts ∧ w ∉ S.verts ∧
        S'.Adj v w ∧ (S'.verts \ S.verts).Finite ∧ S'.coe.IsTree := by
  obtain ⟨M, hSM, hvM, hfinM, htreeM⟩ := exists_isTree_le_mem_finite_sdiff hconn hS v
  have hM_lt : #M.verts < α :=
    (Cardinal.le_mk_sdiff_add_mk M.verts S.verts).trans_lt
      (Cardinal.add_lt_of_lt hα ((Cardinal.lt_aleph0_iff_subtype_finite.mpr hfinM).trans_le hα) hlt)
  obtain ⟨w, hvw, hw_not_M⟩ :=
    Cardinal.sdiff_nonempty_of_mk_lt_mk (hM_lt.trans_eq (hreg v).symm)
  rw [mem_neighborSet] at hvw
  let S' := M ⊔ G.subgraphOfAdj hvw
  have hsub : S'.verts \ S.verts ⊆ (S'.verts \ M.verts) ∪ (M.verts \ S.verts) :=
    fun z hz ↦ (em (z ∈ M.verts)).elim (fun hzM ↦ Or.inr ⟨hzM, hz.2⟩)
      (fun hzM ↦ Or.inl ⟨hz.1, hzM⟩)
  exact ⟨S', w, hSM.trans le_sup_left, Set.mem_union_left _ hvM,
    Set.mem_union_right _ (by simp), fun hwS ↦ hw_not_M (hSM.1 hwS),
    Subgraph.sup_adj.mpr (Or.inr (subgraphOfAdj_adj_self hvw)),
    ((sdiff_verts_sup_subgraphOfAdj_finite M hvM hvw).union hfinM).subset hsub,
    isTree_coe_sup_subgraphOfAdj htreeM hvM hw_not_M hvw⟩

private lemma lift_walk_of_monotone {ι : Type*} [LinearOrder ι] {F : ι → G.Subgraph}
    (hmono : Monotone F) {v₀ : V}
    {x y : (G.singletonSubgraph v₀ ⊔ ⨆ i : ι, F i).verts}
    (q : (G.singletonSubgraph v₀ ⊔ ⨆ i : ι, F i).coe.Walk x y)
    (hex : ∃ i₀ : ι, x.1 ∈ (F i₀).verts) :
    ∃ (k : ι) (hx : x.1 ∈ (F k).verts) (hy : y.1 ∈ (F k).verts)
      (q' : (F k).coe.Walk ⟨x.1, hx⟩ ⟨y.1, hy⟩),
      q'.map (Subgraph.inclusion ((le_iSup F k).trans le_sup_right)) = q := by
  induction q with
  | nil => obtain ⟨i₀, hx₀⟩ := hex; exact ⟨i₀, hx₀, hx₀, .nil, rfl⟩
  | @cons x w y hadj p ih =>
    have hadj' : ∃ i : ι, (F i).Adj x.1 w.1 := by
      simpa [Subgraph.sup_adj, Subgraph.iSup_adj] using hadj
    obtain ⟨i₁, hi₁⟩ := hadj'
    have hw₁ : w.1 ∈ (F i₁).verts := (F i₁).edge_vert hi₁.symm
    obtain ⟨i₂, hw₂, hy₂, p₂, hp₂⟩ := ih ⟨i₁, hw₁⟩
    let k := max i₁ i₂
    have hle₁ : F i₁ ≤ F k := hmono (le_max_left i₁ i₂)
    have hle₂ : F i₂ ≤ F k := hmono (le_max_right i₁ i₂)
    have hadj_k : (F k).Adj x.1 w.1 := hle₁.2 hi₁
    have hx_k : x.1 ∈ (F k).verts := (F k).edge_vert hadj_k
    have hadj_coe : (F k).coe.Adj ⟨x.1, hx_k⟩ ⟨w.1, hle₂.1 hw₂⟩ := hadj_k
    refine ⟨k, hx_k, hle₂.1 hy₂, .cons hadj_coe (p₂.map (Subgraph.inclusion hle₂)), ?_⟩
    change Walk.cons hadj ((p₂.map (Subgraph.inclusion hle₂)).map (Subgraph.inclusion _)) =
      Walk.cons hadj p
    rw [Walk.map_map, ← hp₂]; rfl

private lemma isTree_coe_singletonSubgraph_sup_iSup_of_monotone {ι : Type*} [LinearOrder ι]
    {F : ι → G.Subgraph} (hmono : Monotone F) {v₀ : V}
    (hv₀ : ∀ i : ι, v₀ ∈ (F i).verts) (htree : ∀ i : ι, (F i).coe.IsTree) :
    (G.singletonSubgraph v₀ ⊔ ⨆ i : ι, F i).coe.IsTree := by
  let U := G.singletonSubgraph v₀ ⊔ ⨆ i : ι, F i
  have hv₀U : v₀ ∈ U.verts := Set.mem_union_left _ (by simp)
  refine ⟨?_, ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨v₀, hv₀U⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    rcases hx with hx₀ | hxi
    · simp only [singletonSubgraph_verts, Set.mem_singleton_iff] at hx₀
      subst hx₀; exact Reachable.refl _
    · simp only [Subgraph.verts_iSup, Set.mem_iUnion] at hxi
      obtain ⟨i, hxi⟩ := hxi
      exact ((htree i).connected ⟨v₀, hv₀ i⟩ ⟨x, hxi⟩).map
        (Subgraph.inclusion ((le_iSup F i).trans le_sup_right))
  · intro z c hc
    have hadj_snd : U.Adj z.1 c.snd.1 := c.adj_snd hc.not_nil
    have hex : ∃ i₀ : ι, (F i₀).Adj z.1 c.snd.1 := by
      simpa [U, Subgraph.sup_adj, Subgraph.iSup_adj] using hadj_snd
    obtain ⟨i₀, hi₀⟩ := hex
    obtain ⟨k, _, _, c', hc'⟩ := lift_walk_of_monotone hmono c ⟨i₀, (F i₀).edge_vert hi₀⟩
    exact (htree k).isAcyclic c' (Walk.IsCycle.of_map (hc'.symm ▸ hc))

end SubgraphHelpers

section TransfiniteSpanning

variable {V : Type u} {G : SimpleGraph V} {α : Cardinal.{u}}

private noncomputable def spanStepAux (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α)
    (hreg : IsCardinalRegular G α) (v₀ : V) (g : α.ord.ToType ≃ V)
    (ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType) (ξ : α.ord.ToType)
    (f : ∀ η : α.ord.ToType, η < ξ → G.Subgraph × V) : G.Subgraph × V := by
  classical
  let pre : G.Subgraph := G.singletonSubgraph v₀ ⊔ ⨆ p : Set.Iio ξ, (f p.1 p.2).1
  exact if h : pre.coe.IsTree ∧ #pre.verts < α then
    let hex := exists_step_extension hconn hα hreg h.1 h.2 (g (ψ ξ).1)
    (hex.choose, hex.choose_spec.choose)
  else (pre, v₀)

private noncomputable def spanData (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α)
    (hreg : IsCardinalRegular G α) (v₀ : V) (g : α.ord.ToType ≃ V)
    (ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType) : α.ord.ToType → G.Subgraph × V :=
  WellFounded.fix wellFounded_lt (spanStepAux hconn hα hreg v₀ g ψ)

private noncomputable def spanStep (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α)
    (hreg : IsCardinalRegular G α) (v₀ : V) (g : α.ord.ToType ≃ V)
    (ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType) (ξ : α.ord.ToType) : G.Subgraph :=
  (spanData hconn hα hreg v₀ g ψ ξ).1

private noncomputable def spanLeaf (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α)
    (hreg : IsCardinalRegular G α) (v₀ : V) (g : α.ord.ToType ≃ V)
    (ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType) (ξ : α.ord.ToType) : V :=
  (spanData hconn hα hreg v₀ g ψ ξ).2

private noncomputable def spanPre (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α)
    (hreg : IsCardinalRegular G α) (v₀ : V) (g : α.ord.ToType ≃ V)
    (ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType) (ξ : α.ord.ToType) : G.Subgraph :=
  G.singletonSubgraph v₀ ⊔ ⨆ p : Set.Iio ξ, spanStep hconn hα hreg v₀ g ψ p.1

private lemma spanData_eq (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α)
    (hreg : IsCardinalRegular G α) (v₀ : V) (g : α.ord.ToType ≃ V)
    (ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType) (ξ : α.ord.ToType) :
    spanData hconn hα hreg v₀ g ψ ξ = by
      classical
      exact if h : (spanPre hconn hα hreg v₀ g ψ ξ).coe.IsTree ∧
          #(spanPre hconn hα hreg v₀ g ψ ξ).verts < α then
        let hex := exists_step_extension hconn hα hreg h.1 h.2 (g (ψ ξ).1)
        (hex.choose, hex.choose_spec.choose)
      else (spanPre hconn hα hreg v₀ g ψ ξ, v₀) :=
  WellFounded.fix_eq wellFounded_lt (spanStepAux hconn hα hreg v₀ g ψ) ξ

private lemma spanData_eq_of_ok (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α)
    (hreg : IsCardinalRegular G α) (v₀ : V) (g : α.ord.ToType ≃ V)
    (ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType) {ξ : α.ord.ToType}
    (hok : (spanPre hconn hα hreg v₀ g ψ ξ).coe.IsTree ∧
      #(spanPre hconn hα hreg v₀ g ψ ξ).verts < α) :
    spanData hconn hα hreg v₀ g ψ ξ =
      let hex := exists_step_extension hconn hα hreg hok.1 hok.2 (g (ψ ξ).1)
      (hex.choose, hex.choose_spec.choose) := by
  classical
  rw [spanData_eq]; split_ifs; rfl

private lemma spanPre_le_and_finite_sdiff (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α)
    (hreg : IsCardinalRegular G α) (v₀ : V) (g : α.ord.ToType ≃ V)
    (ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType) (ξ : α.ord.ToType) :
    spanPre hconn hα hreg v₀ g ψ ξ ≤ spanStep hconn hα hreg v₀ g ψ ξ ∧
      ((spanStep hconn hα hreg v₀ g ψ ξ).verts \
        (spanPre hconn hα hreg v₀ g ψ ξ).verts).Finite := by
  classical
  dsimp only [spanStep]; rw [spanData_eq]; split_ifs with h
  · have hs := (exists_step_extension hconn hα hreg h.1 h.2 (g (ψ ξ).1)).choose_spec.choose_spec
    exact ⟨hs.1, hs.2.2.2.2.2.1⟩
  · exact ⟨le_rfl, by simp⟩

private lemma spanStep_le_spanPre_of_lt (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α)
    (hreg : IsCardinalRegular G α) (v₀ : V) (g : α.ord.ToType ≃ V)
    (ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType) {η ξ : α.ord.ToType} (hlt : η < ξ) :
    spanStep hconn hα hreg v₀ g ψ η ≤ spanPre hconn hα hreg v₀ g ψ ξ :=
  (le_iSup (fun p : Set.Iio ξ ↦ spanStep hconn hα hreg v₀ g ψ p.1) ⟨η, hlt⟩).trans le_sup_right

private lemma monotone_spanStep (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α)
    (hreg : IsCardinalRegular G α) (v₀ : V) (g : α.ord.ToType ≃ V)
    (ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType) :
    Monotone (spanStep hconn hα hreg v₀ g ψ) := fun _ _ hle ↦
  (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    (spanStep_le_spanPre_of_lt hconn hα hreg v₀ g ψ hlt).trans
      (spanPre_le_and_finite_sdiff hconn hα hreg v₀ g ψ _).1

private lemma verts_spanPre_eq_insert_iUnion_sdiff (hconn : G.Connected)
    (hα : Cardinal.aleph0 ≤ α) (hreg : IsCardinalRegular G α) (v₀ : V)
    (g : α.ord.ToType ≃ V) (ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType)
    (ξ : α.ord.ToType) :
    (spanPre hconn hα hreg v₀ g ψ ξ).verts =
      insert v₀ (⋃ p : Set.Iio ξ,
        (spanStep hconn hα hreg v₀ g ψ p.1).verts \
          (spanPre hconn hα hreg v₀ g ψ p.1).verts) := by
  ext x
  simp only [spanPre, Subgraph.verts_sup, singletonSubgraph_verts, Subgraph.verts_iSup,
    Set.singleton_union, Set.mem_insert_iff, Set.mem_iUnion]
  refine ⟨?_, fun h ↦ h.elim Or.inl fun ⟨p, hx, _⟩ ↦ Or.inr ⟨p, hx⟩⟩
  rintro (rfl | ⟨⟨η, hη⟩, hxη⟩)
  · exact Or.inl rfl
  · by_cases hxv₀ : x = v₀
    · exact Or.inl hxv₀
    · obtain ⟨η₀, ⟨hη₀_lt, hx_η₀⟩, hmin⟩ :=
        wellFounded_lt.has_min {ζ | ζ < ξ ∧ x ∈ (spanStep hconn hα hreg v₀ g ψ ζ).verts}
          ⟨η, hη, hxη⟩
      refine Or.inr ⟨⟨η₀, hη₀_lt⟩, hx_η₀, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_iUnion, not_or, not_exists]
      exact ⟨hxv₀, fun ⟨ζ, hζ_lt⟩ hx_ζ ↦ hmin ζ ⟨hζ_lt.trans hη₀_lt, hx_ζ⟩ hζ_lt⟩

private lemma mk_verts_spanPre_lt (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α)
    (hreg : IsCardinalRegular G α) (v₀ : V) (g : α.ord.ToType ≃ V)
    (ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType) (ξ : α.ord.ToType) :
    #(spanPre hconn hα hreg v₀ g ψ ξ).verts < α := by
  let Δ : Set.Iio ξ → Set V := fun p ↦
    (spanStep hconn hα hreg v₀ g ψ p.1).verts \ (spanPre hconn hα hreg v₀ g ψ p.1).verts
  have hΔ_fin : ∀ p : Set.Iio ξ, (Δ p).Finite := fun p ↦
    (spanPre_le_and_finite_sdiff hconn hα hreg v₀ g ψ p.1).2
  rw [verts_spanPre_eq_insert_iUnion_sdiff]
  rcases finite_or_infinite (Set.Iio ξ) with hfin_idx | hinf_idx
  · exact (Cardinal.lt_aleph0_iff_subtype_finite.mpr
      ((Set.finite_iUnion hΔ_fin).insert v₀)).trans_le hα
  · have h_aleph_idx : Cardinal.aleph0 ≤ #(Set.Iio ξ) := Cardinal.aleph0_le_mk_iff.mpr hinf_idx
    have hsup_le : (⨆ p : Set.Iio ξ, #(Δ p)) ≤ Cardinal.aleph0 :=
      ciSup_le fun p ↦ (Cardinal.lt_aleph0_iff_subtype_finite.mpr (hΔ_fin p)).le
    have hunion_lt : #(⋃ p : Set.Iio ξ, Δ p) < α := by
      calc
        #(⋃ p : Set.Iio ξ, Δ p) ≤ #(Set.Iio ξ) * ⨆ p : Set.Iio ξ, #(Δ p) := Cardinal.mk_iUnion_le Δ
        _ ≤ #(Set.Iio ξ) * Cardinal.aleph0 := mul_le_mul' le_rfl hsup_le
        _ = #(Set.Iio ξ) := (mul_comm _ _).trans (Cardinal.aleph0_mul_eq h_aleph_idx)
        _ < α := mk_Iio_ord_toType_lt ξ
    exact Cardinal.mk_insert_le.trans_lt
      (Cardinal.add_lt_of_lt hα hunion_lt (Cardinal.one_lt_aleph0.trans_le hα))

private lemma isTree_spanPre_and_spanStep (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α)
    (hreg : IsCardinalRegular G α) (v₀ : V) (g : α.ord.ToType ≃ V)
    (ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType) (ξ : α.ord.ToType) :
    (spanPre hconn hα hreg v₀ g ψ ξ).coe.IsTree ∧
      (spanStep hconn hα hreg v₀ g ψ ξ).coe.IsTree := by
  refine wellFounded_lt.induction
    (C := fun ζ : α.ord.ToType ↦ (spanPre hconn hα hreg v₀ g ψ ζ).coe.IsTree ∧
      (spanStep hconn hα hreg v₀ g ψ ζ).coe.IsTree) ξ fun ξ ih ↦ ?_
  have hpre_tree : (spanPre hconn hα hreg v₀ g ψ ξ).coe.IsTree :=
    isTree_coe_singletonSubgraph_sup_iSup_of_monotone
      (F := fun p : Set.Iio ξ ↦ spanStep hconn hα hreg v₀ g ψ p.1)
      (fun _ _ hp ↦ monotone_spanStep hconn hα hreg v₀ g ψ hp)
      (fun p ↦ (spanPre_le_and_finite_sdiff hconn hα hreg v₀ g ψ p.1).1.1
        (Set.mem_union_left _ (by simp)))
      (fun p ↦ (ih p.1 (Set.mem_Iio.mp p.2)).2)
  have hok : (spanPre hconn hα hreg v₀ g ψ ξ).coe.IsTree ∧
      #(spanPre hconn hα hreg v₀ g ψ ξ).verts < α :=
    ⟨hpre_tree, mk_verts_spanPre_lt hconn hα hreg v₀ g ψ ξ⟩
  refine ⟨hpre_tree, ?_⟩
  dsimp only [spanStep]; rw [spanData_eq_of_ok hconn hα hreg v₀ g ψ hok]
  exact (exists_step_extension hconn hα hreg hok.1 hok.2
    (g (ψ ξ).1)).choose_spec.choose_spec.2.2.2.2.2.2

private lemma spanStep_spec (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α)
    (hreg : IsCardinalRegular G α) (v₀ : V) (g : α.ord.ToType ≃ V)
    (ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType) (ξ : α.ord.ToType) :
    g (ψ ξ).1 ∈ (spanStep hconn hα hreg v₀ g ψ ξ).verts ∧
      spanLeaf hconn hα hreg v₀ g ψ ξ ∈ (spanStep hconn hα hreg v₀ g ψ ξ).verts ∧
      spanLeaf hconn hα hreg v₀ g ψ ξ ∉ (spanPre hconn hα hreg v₀ g ψ ξ).verts ∧
      (spanStep hconn hα hreg v₀ g ψ ξ).Adj (g (ψ ξ).1)
        (spanLeaf hconn hα hreg v₀ g ψ ξ) := by
  have hok : (spanPre hconn hα hreg v₀ g ψ ξ).coe.IsTree ∧
      #(spanPre hconn hα hreg v₀ g ψ ξ).verts < α :=
    ⟨(isTree_spanPre_and_spanStep hconn hα hreg v₀ g ψ ξ).1,
      mk_verts_spanPre_lt hconn hα hreg v₀ g ψ ξ⟩
  dsimp only [spanStep, spanLeaf]; rw [spanData_eq_of_ok hconn hα hreg v₀ g ψ hok]
  have hspec :=
    (exists_step_extension hconn hα hreg hok.1 hok.2 (g (ψ ξ).1)).choose_spec.choose_spec
  exact ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1⟩

/-- **Andersen–Thomassen Infinite Regular Spanning Subgraph Theorem**: every connected
`α`-cardinal-regular simple graph of infinite degree ($\aleph_0 \le \alpha$) contains a spanning
tree subgraph `T : G.Subgraph` whose coerced graph `T.coe` is `α`-cardinal-regular. -/
theorem Connected.exists_isSpanning_isTree_subgraph_isCardinalRegular
    (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α) (hreg : IsCardinalRegular G α) :
    ∃ T : G.Subgraph, T.IsSpanning ∧ T.coe.IsTree ∧ IsCardinalRegular T.coe α := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hmk_mu : #α.ord.ToType = α := Cardinal.mk_ord_toType α
  let g : α.ord.ToType ≃ V := Classical.choice
    (Cardinal.eq.mp (hmk_mu.trans (Connected.mk_eq_of_isCardinalRegular hconn hα hreg).symm))
  have hmk_prod : #(α.ord.ToType × α.ord.ToType) = #α.ord.ToType := by
    simp [Cardinal.mul_eq_self hα]
  let ψ : α.ord.ToType ≃ α.ord.ToType × α.ord.ToType :=
    Classical.choice (Cardinal.eq.mp hmk_prod.symm)
  let ζ₀ : α.ord.ToType :=
    (Cardinal.nonempty_ord_toType (Cardinal.aleph0_pos.trans_le hα).ne').some
  let step := spanStep hconn hα hreg v₀ g ψ
  let leaf := spanLeaf hconn hα hreg v₀ g ψ
  let T : G.Subgraph := G.singletonSubgraph v₀ ⊔ ⨆ ξ : α.ord.ToType, step ξ
  have hT_tree : T.coe.IsTree :=
    isTree_coe_singletonSubgraph_sup_iSup_of_monotone
      (monotone_spanStep hconn hα hreg v₀ g ψ)
      (fun ξ ↦ (spanPre_le_and_finite_sdiff hconn hα hreg v₀ g ψ ξ).1.1
        (Set.mem_union_left _ (by simp)))
      (fun ξ ↦ (isTree_spanPre_and_spanStep hconn hα hreg v₀ g ψ ξ).2)
  have hT_span : T.IsSpanning := fun x ↦ by
    let ξ := ψ.symm (g.symm x, ζ₀)
    have hx_step : x ∈ (step ξ).verts := by
      simpa [step, ξ] using (spanStep_spec hconn hα hreg v₀ g ψ ξ).1
    exact ((le_iSup step ξ).trans le_sup_right).1 hx_step
  have hT_reg_span : IsCardinalRegular T.spanningCoe α := fun v ↦ by
    refine le_antisymm ((cardinalDegree_mono T.spanningCoe_le v).trans_eq (hreg v)) ?_
    rw [cardinalDegree_def]
    let idx : α.ord.ToType → α.ord.ToType := fun k ↦ ψ.symm (g.symm v, k)
    have hidx_adj : ∀ k : α.ord.ToType, T.spanningCoe.Adj v (leaf (idx k)) := fun k ↦ by
      have hadj : (step (idx k)).Adj v (leaf (idx k)) := by
        simpa [step, leaf, idx] using (spanStep_spec hconn hα hreg v₀ g ψ (idx k)).2.2.2
      exact ((le_iSup step (idx k)).trans le_sup_right).2 hadj
    let emb : α.ord.ToType → T.spanningCoe.neighborSet v := fun k ↦ ⟨leaf (idx k), hidx_adj k⟩
    have hemb_inj : Function.Injective emb := fun k₁ k₂ hk ↦ by
      have hleaf_eq : spanLeaf hconn hα hreg v₀ g ψ (idx k₁) =
          spanLeaf hconn hα hreg v₀ g ψ (idx k₂) := congrArg Subtype.val hk
      by_contra hk_ne
      have hidx_ne : idx k₁ ≠ idx k₂ := fun h ↦ hk_ne (Prod.mk.inj (ψ.symm.injective h)).2
      rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
      · have hmem₁ := (spanStep_le_spanPre_of_lt hconn hα hreg v₀ g ψ hlt).1
          (spanStep_spec hconn hα hreg v₀ g ψ (idx k₁)).2.1
        rw [hleaf_eq] at hmem₁
        exact (spanStep_spec hconn hα hreg v₀ g ψ (idx k₂)).2.2.1 hmem₁
      · have hmem₂ := (spanStep_le_spanPre_of_lt hconn hα hreg v₀ g ψ hgt).1
          (spanStep_spec hconn hα hreg v₀ g ψ (idx k₂)).2.1
        rw [← hleaf_eq] at hmem₂
        exact (spanStep_spec hconn hα hreg v₀ g ψ (idx k₁)).2.2.1 hmem₂
    exact hmk_mu.symm.trans_le (Cardinal.mk_le_of_injective hemb_inj)
  exact ⟨T, hT_span, hT_tree,
    (Iso.isCardinalRegular_iff (T.spanningCoeEquivCoeOfSpanning hT_span)).mp hT_reg_span⟩

/-- **Andersen–Thomassen Infinite Regular Spanning Tree Theorem**: every connected
`α`-cardinal-regular simple graph of infinite degree ($\aleph_0 \le \alpha$) admits a spanning tree
`T ≤ G` that is `α`-cardinal-regular. -/
theorem Connected.exists_spanning_isTree_isCardinalRegular
    (hconn : G.Connected) (hα : Cardinal.aleph0 ≤ α) (hreg : IsCardinalRegular G α) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ IsCardinalRegular T α := by
  obtain ⟨T_sub, hspan, htree, hreg_sub⟩ :=
    Connected.exists_isSpanning_isTree_subgraph_isCardinalRegular hconn hα hreg
  let iso := T_sub.spanningCoeEquivCoeOfSpanning hspan
  exact ⟨T_sub.spanningCoe, T_sub.spanningCoe_le, iso.isTree_iff.mpr htree,
    (Iso.isCardinalRegular_iff iso).mpr hreg_sub⟩

/-- Applying the Andersen–Thomassen spanning tree theorem on each connected component shows that
every (not necessarily connected) `α`-cardinal-regular simple graph with $\aleph_0 \le \alpha$
admits an `α`-cardinal-regular spanning forest `F ≤ G`. -/
theorem IsCardinalRegular.exists_spanning_isAcyclic_isCardinalRegular
    (hα : Cardinal.aleph0 ≤ α) (hreg : IsCardinalRegular G α) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.IsAcyclic ∧ IsCardinalRegular F α := by
  have hex : ∀ c : G.ConnectedComponent,
      ∃ Tc : SimpleGraph c, Tc ≤ c.toSimpleGraph ∧ Tc.IsTree ∧ IsCardinalRegular Tc α :=
    fun c ↦ Connected.exists_spanning_isTree_isCardinalRegular c.connected_toSimpleGraph hα
      (ConnectedComponent.isCardinalRegular_toSimpleGraph hreg c)
  choose Tc hTc_le hTc_tree hTc_reg using hex
  let F : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ (c : G.ConnectedComponent) (hu : u ∈ c) (hv : v ∈ c),
        (Tc c).Adj ⟨u, hu⟩ ⟨v, hv⟩
      symm := ⟨fun _ _ ⟨c, hu, hv, h⟩ ↦ ⟨c, hv, hu, h.symm⟩⟩
      loopless := ⟨fun _ ⟨c, _, _, h⟩ ↦ (Tc c).ne_of_adj h rfl⟩ }
  have hFG : F ≤ G := fun _ _ ⟨c, _, _, h⟩ ↦ hTc_le c h
  have hcomp_eq : ∀ {c : G.ConnectedComponent} {x : V}, x ∈ c → c = G.connectedComponentMk x :=
    fun hx ↦ ((_root_.SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hx).symm
  have hF_acyc : F.IsAcyclic := by
    intro z p hp
    let c₀ := G.connectedComponentMk z
    have hsupp : ∀ x ∈ p.support, x ∈ c₀ := fun x hx ↦
      let ⟨q, _, _⟩ := Walk.mem_support_iff_exists_append.mp hx
      _root_.SimpleGraph.ConnectedComponent.sound (q.mapLe hFG).reachable.symm
    let φ : F.induce {x : V | x ∈ c₀} →g Tc c₀ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        map_rel' := fun {x _} ⟨c, hx, _, hadj⟩ ↦ by
          have hc : c = c₀ := (hcomp_eq hx).trans (hcomp_eq x.2).symm
          subst hc; exact hadj }
    have hφ_inj : Function.Injective φ := fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h)
    let p₀ := p.induce {x : V | x ∈ c₀} hsupp
    have hp₀ : p₀.IsCycle := Walk.IsCycle.of_map (f := (Embedding.induce _).toHom)
      (by rwa [Walk.map_induce])
    exact (hTc_tree c₀).isAcyclic (p₀.map φ) (hp₀.map hφ_inj)
  have hF_reg : IsCardinalRegular F α := fun u ↦ by
    let c₀ := G.connectedComponentMk u
    have hu₀ : u ∈ c₀ := _root_.SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    let e : F.neighborSet u ≃ (Tc c₀).neighborSet ⟨u, hu₀⟩ :=
      { toFun := fun w ↦ ⟨⟨w.1, by
          obtain ⟨c, hu, hw, _⟩ := w.2
          have hc : c = c₀ := hcomp_eq hu; exact hc ▸ hw⟩, by
          obtain ⟨c, hu, _, hadj⟩ := w.2
          have hc : c = c₀ := hcomp_eq hu; subst hc; exact hadj⟩
        invFun := fun w ↦ ⟨w.1.1, c₀, hu₀, w.1.2, w.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [cardinalDegree_def]
    exact (Cardinal.mk_congr e).trans (hTc_reg c₀ ⟨u, hu₀⟩)
  exact ⟨F, hFG, hF_acyc, hF_reg⟩

end TransfiniteSpanning

end SpanningTree

/-! ### 3. Concrete Positive and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma isCardinalRegular_top_nat :
    IsCardinalRegular (⊤ : SimpleGraph ℕ) Cardinal.aleph0 := fun n ↦ by
  rw [cardinalDegree_def]
  refine le_antisymm ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_nat) ?_
  let f : ℕ → (⊤ : SimpleGraph ℕ).neighborSet n := fun k ↦
    ⟨if k < n then k else k + 1, by rw [mem_neighborSet, top_adj]; split_ifs <;> omega⟩
  have hf : Function.Injective f := fun a b h ↦ by
    have hv := congrArg Subtype.val h; dsimp only [f] at hv; split_ifs at hv <;> omega
  exact Cardinal.mk_nat.symm.trans_le (Cardinal.mk_le_of_injective hf)

/-- Positive witness: the countable complete graph `⊤ : SimpleGraph ℕ` admits an
$\aleph_0$-cardinal-regular spanning tree. -/
theorem exists_spanning_isTree_isCardinalRegular_top_nat :
    ∃ T : SimpleGraph ℕ, T ≤ ⊤ ∧ T.IsTree ∧ IsCardinalRegular T Cardinal.aleph0 :=
  Connected.exists_spanning_isTree_isCardinalRegular connected_top le_rfl isCardinalRegular_top_nat

/-- Finite-degree sharpness witness for spanning regular trees: the $2$-regular finite complete
graph $K_3$ (`⊤ : SimpleGraph (Fin 3)`) admits no $2$-cardinal-regular spanning tree. -/
theorem not_exists_spanning_isTree_isCardinalRegular_two_top_fin_three :
    ¬∃ T : SimpleGraph (Fin 3), T ≤ ⊤ ∧ T.IsTree ∧ IsCardinalRegular T 2 := by
  classical
  rintro ⟨T, _, htree, hreg⟩
  have hreg_nat : T.IsRegularOfDegree 2 :=
    (isCardinalRegular_natCast_iff (G := T) (d := 2)).mp (by simpa using hreg)
  exact absurd (htree.isAcyclic.degree_le_one_of_isRegularOfDegree hreg_nat) (by omega)

/-- Finite-degree sharpness witness for regular subtrees: the $2$-regular finite complete graph
$K_3$ (`⊤ : SimpleGraph (Fin 3)`) contains no $2$-cardinal-regular tree subgraph. -/
theorem not_exists_isTree_subgraph_isCardinalRegular_two_top_fin_three :
    ¬∃ T : (⊤ : SimpleGraph (Fin 3)).Subgraph, T.coe.IsTree ∧ IsCardinalRegular T.coe 2 := by
  classical
  rintro ⟨T, htree, hreg⟩
  have hne : Nonempty T.verts := htree.connected.nonempty
  obtain ⟨v, hv⟩ := htree.isAcyclic.exists_degree_le_one
  have hv' : T.coe.degree v ≤ 1 := by convert hv
  have hcard : cardinalDegree T.coe v ≤ 1 :=
    (cardinalDegree_eq_natCast_degree T.coe v).trans_le (Nat.cast_le.mpr hv')
  rw [hreg v] at hcard
  norm_num at hcard

/-- Two disjoint copies of $K_{\aleph_0}$ (`sigmaGraph fun _ : Bool ↦ (⊤ : SimpleGraph ℕ)`) form
an $\aleph_0$-cardinal-regular graph. -/
theorem isCardinalRegular_sigmaGraph_bool_top_nat :
    IsCardinalRegular (sigmaGraph fun _ : Bool ↦ (⊤ : SimpleGraph ℕ)) Cardinal.aleph0 := by
  rintro ⟨b, n⟩
  let F : Bool → SimpleGraph ℕ := fun _ ↦ ⊤
  let e : (sigmaGraph F).neighborSet ⟨b, n⟩ ≃ (⊤ : SimpleGraph ℕ).neighborSet n :=
    { toFun := fun ⟨⟨_, m⟩, hw⟩ ↦ ⟨m, by
        obtain ⟨hb, hadj⟩ := (sigmaGraph_adj_iff F _ _).mp hw; cases hb; exact hadj⟩
      invFun := fun m ↦ ⟨⟨b, m.1⟩, (sigmaGraph_adj_mk_mk F n m.1).mpr m.2⟩
      left_inv := fun ⟨⟨_, _⟩, hw⟩ ↦ by
        obtain ⟨hb, _⟩ := (sigmaGraph_adj_iff F _ _).mp hw; cases hb; rfl
      right_inv := fun _ ↦ rfl }
  rw [cardinalDegree_def]
  exact (Cardinal.mk_congr e).trans (isCardinalRegular_top_nat n)

/-- Connectedness sharpness witness: although `sigmaGraph fun _ : Bool ↦ (⊤ : SimpleGraph ℕ)` is
$\aleph_0$-cardinal-regular, it admits no spanning tree because its two fibers are disconnected. -/
theorem not_exists_spanning_isTree_sigmaGraph_bool_top_nat :
    ¬∃ T : SimpleGraph (Σ _ : Bool, ℕ),
      T ≤ sigmaGraph (fun _ : Bool ↦ (⊤ : SimpleGraph ℕ)) ∧ T.IsTree := by
  rintro ⟨T, hle, htree⟩
  obtain ⟨p⟩ := htree.connected.preconnected ⟨false, 0⟩ ⟨true, 0⟩
  have hp : ∀ {x y : Σ _ : Bool, ℕ},
      (sigmaGraph fun _ : Bool ↦ (⊤ : SimpleGraph ℕ)).Walk x y → x.1 = y.1 := by
    intro _ _ q; induction q with
    | nil => rfl
    | cons hadj _ ih => exact ((sigmaGraph_adj_iff _ _ _).mp hadj).1.trans ih
  exact Bool.false_ne_true (hp (p.mapLe hle))

end Witnesses

end PaperLib.SimpleGraph
