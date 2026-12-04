module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.Enumerative.OrderedTuplePartition.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Abstract Polymer Models, Ursell Functions, and Mayer's Partition Identity

Foundational combinatorial framework for abstract polymer models realized directly on a
`SimpleGraph P` (the incompatibility relation on polymers `P`) and a weight function `w : P → ℝ`.
This module defines connected spanning subgraphs, the Ursell function `φ(H)` and its unnormalized
integer numerator `φ̃(H)`, polymer incompatibility graphs `H_Γ` on ordered tuples `Γ : Fin k → P`,
polymer clusters, cluster weights, and the partition function `Ξ_M`.

We prove the basic properties of the Ursell function (isomorphism invariance, vanishing on empty or
disconnected graphs, and exact evaluation on `K₁` and `K₂`), Mayer's alternating edge-subset
identity and ordered-tuple expansion for `Ξ_M`, and the connected-component factorization of
spanning subgraphs into finite tuples of polymer clusters.

## Main declarations

- **Connected spanning subgraphs & Ursell functions**:
  `PaperLib.SimpleGraph.connectedSpanningSubgraphs`,
  `PaperLib.SimpleGraph.connectedSpanningSubgraphs_def`,
  `PaperLib.SimpleGraph.mem_connectedSpanningSubgraphs`, `PaperLib.SimpleGraph.ursellSum`,
  `PaperLib.SimpleGraph.ursellSum_def`, `PaperLib.SimpleGraph.ursell`,
  `PaperLib.SimpleGraph.ursell_def`.
- **Properties of Ursell functions**:
  `PaperLib.SimpleGraph.Iso.connectedSpanningSubgraphsEquiv`,
  `PaperLib.SimpleGraph.Iso.ursellSum_eq`, `PaperLib.SimpleGraph.Iso.ursell_eq`,
  `PaperLib.SimpleGraph.ursellSum_eq_zero_of_not_connected`,
  `PaperLib.SimpleGraph.ursell_eq_zero_of_not_connected`,
  `PaperLib.SimpleGraph.ursellSum_of_isEmpty`, `PaperLib.SimpleGraph.ursell_of_isEmpty`,
  `PaperLib.SimpleGraph.ursellSum_of_unique`, `PaperLib.SimpleGraph.ursell_of_unique`,
  `PaperLib.SimpleGraph.ursellSum_top_fin_two`, `PaperLib.SimpleGraph.ursell_top_fin_two`,
  `PaperLib.SimpleGraph.ursellSum_of_card_eq_two_connected`,
  `PaperLib.SimpleGraph.ursell_of_card_eq_two_connected`.
- **Compatibility graphs & polymer partition function**:
  `PaperLib.SimpleGraph.ofCompat`, `PaperLib.SimpleGraph.ofCompat_adj`,
  `PaperLib.SimpleGraph.isIndepSet_ofCompat_iff`, `PaperLib.SimpleGraph.compatibleFinsets`,
  `PaperLib.SimpleGraph.compatibleFinsets_def`, `PaperLib.SimpleGraph.mem_compatibleFinsets`,
  `PaperLib.SimpleGraph.empty_mem_compatibleFinsets`,
  `PaperLib.SimpleGraph.singleton_mem_compatibleFinsets`,
  `PaperLib.SimpleGraph.polymerPartitionFun`, `PaperLib.SimpleGraph.polymerPartitionFun_def`,
  `PaperLib.SimpleGraph.one_le_polymerPartitionFun`,
  `PaperLib.SimpleGraph.polymerPartitionFun_pos`.
- **Ordered polymer tuples, clusters & cluster weights**:
  `PaperLib.SimpleGraph.incompGraph`, `PaperLib.SimpleGraph.incompGraph_adj`,
  `PaperLib.SimpleGraph.incompGraph_ofCompat_adj`, `PaperLib.SimpleGraph.incompGraphPermIso`,
  `PaperLib.SimpleGraph.IsPolymerCluster`, `PaperLib.SimpleGraph.isPolymerCluster_def`,
  `PaperLib.SimpleGraph.isPolymerCluster_iff`,
  `PaperLib.SimpleGraph.IsPolymerCluster.one_le_length`,
  `PaperLib.SimpleGraph.not_isPolymerCluster_zero`, `PaperLib.SimpleGraph.PolymerCluster`,
  `PaperLib.SimpleGraph.PolymerCluster.length`, `PaperLib.SimpleGraph.PolymerCluster.tuple`,
  `PaperLib.SimpleGraph.PolymerCluster.isCluster`,
  `PaperLib.SimpleGraph.PolymerCluster.one_le_length`, `PaperLib.SimpleGraph.PolymerCluster.size`,
  `PaperLib.SimpleGraph.PolymerCluster.size_def`,
  `PaperLib.SimpleGraph.PolymerCluster.length_le_size`, `PaperLib.SimpleGraph.tupleClusterWeight`,
  `PaperLib.SimpleGraph.tupleClusterWeight_def`,
  `PaperLib.SimpleGraph.tupleClusterWeight_eq_zero_of_not_isPolymerCluster`,
  `PaperLib.SimpleGraph.clusterWeight`, `PaperLib.SimpleGraph.clusterWeight_def`,
  `PaperLib.SimpleGraph.ClusterIncompatWith`, `PaperLib.SimpleGraph.clusterIncompatWith_iff`,
  `PaperLib.SimpleGraph.clusterIncompatWith_ofCompat_iff`,
  `PaperLib.SimpleGraph.clusterIncompatWith_tuple_zero`.
- **Mayer's identity & connected-component factorization**:
  `PaperLib.SimpleGraph.sum_le_neg_one_pow_ncard_edgeSet`,
  `PaperLib.SimpleGraph.sum_le_incompGraph_eq_ite`,
  `PaperLib.SimpleGraph.mayer_ordered_tuple_sum`,
  `PaperLib.SimpleGraph.polymerPartitionFun_eq_one_add_sum_mayer`,
  `PaperLib.SimpleGraph.finite_polymerCluster_length_le`,
  `PaperLib.SimpleGraph.finite_pi_polymerCluster_sum_length_eq`,
  `PaperLib.SimpleGraph.component_factorization_sum_eq_mayer`,
  `PaperLib.SimpleGraph.component_factorization_sum_eq_indep`.
-/

public section

open scoped Nat

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Connected Spanning Subgraphs and Ursell Functions -/

section UrsellDefs

variable {V : Type*}

/-- The finite set of all connected spanning subgraphs `F ≤ H` on `V`. -/
noncomputable def connectedSpanningSubgraphs [Fintype V] (H : SimpleGraph V) :
    Finset (SimpleGraph V) := by
  classical
  exact @Finset.filter _ (fun F : SimpleGraph V ↦ F ≤ H ∧ F.Connected) (Classical.decPred _)
    Finset.univ

theorem connectedSpanningSubgraphs_def [Fintype V] (H : SimpleGraph V) :
    connectedSpanningSubgraphs H = by
      classical
      exact @Finset.filter _ (fun F : SimpleGraph V ↦ F ≤ H ∧ F.Connected) (Classical.decPred _)
        Finset.univ := by
  classical
  rfl

@[simp, grind =]
theorem mem_connectedSpanningSubgraphs [Fintype V] {H F : SimpleGraph V} :
    F ∈ connectedSpanningSubgraphs H ↔ F ≤ H ∧ F.Connected := by
  classical
  simp [connectedSpanningSubgraphs]

/-- The integer connected spanning alternating sum
`φ̃(H) = ∑_{F ≤ H connected} (-1) ^ |E(F)|`. -/
noncomputable def ursellSum [Fintype V] (H : SimpleGraph V) : ℤ :=
  ∑ F ∈ connectedSpanningSubgraphs H, (-1 : ℤ) ^ F.edgeSet.ncard

theorem ursellSum_def [Fintype V] (H : SimpleGraph V) :
    ursellSum H = ∑ F ∈ connectedSpanningSubgraphs H, (-1 : ℤ) ^ F.edgeSet.ncard := by
  rfl

/-- The Ursell function `φ(H) = φ̃(H) / |V|!` of a finite simple graph `H`. -/
noncomputable def ursell [Fintype V] (H : SimpleGraph V) : ℝ :=
  (ursellSum H : ℝ) / ((Fintype.card V).factorial : ℝ)

theorem ursell_def [Fintype V] (H : SimpleGraph V) :
    ursell H = (ursellSum H : ℝ) / ((Fintype.card V).factorial : ℝ) := by
  rfl

/-- Relating `F.edgeSet.ncard` to the cardinality of `F.edgeFinset` for any `DecidableRel F.Adj`. -/
private theorem ncard_edgeSet_eq_card_edgeFinset [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] :
    F.edgeSet.ncard = F.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card' F.edgeSet]
  rfl

end UrsellDefs

/-! ### 2. Basic Properties of the Ursell Function -/

namespace Iso

variable {V W : Type*} {H : SimpleGraph V} {H' : SimpleGraph W}

private lemma comap_symm_le_iff (φ : H ≃g H') (F : SimpleGraph V) :
    F.comap φ.symm.toEquiv ≤ H' ↔ F ≤ H := by
  refine ⟨fun h u v huv ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have h' : (F.comap φ.symm.toEquiv).Adj (φ u) (φ v) := by
      simpa using huv
    exact φ.map_rel_iff.mp (h h')
  · exact (φ.symm.map_rel_iff).mp (h (by simpa using hxy))

private lemma comap_symm_connected_iff (φ : H ≃g H') (F : SimpleGraph V) :
    (F.comap φ.symm.toEquiv).Connected ↔ F.Connected := by
  let ψ : F ≃g F.comap φ.symm.toEquiv :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {a b} ↦ by simp }
  exact ψ.connected_iff.symm

private lemma ncard_edgeSet_comap_equiv (e : V ≃ W) (F : SimpleGraph V) :
    (F.comap e.symm).edgeSet.ncard = F.edgeSet.ncard := by
  let ψ : F ≃g F.comap e.symm :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by simp }
  exact (Nat.card_congr ψ.mapEdgeSet).symm

/-- A graph isomorphism `φ : H ≃g H'` induces a bijection between connected spanning subgraphs
of `H` and of `H'`. -/
noncomputable def connectedSpanningSubgraphsEquiv [Fintype V] [Fintype W] (φ : H ≃g H') :
    connectedSpanningSubgraphs H ≃ connectedSpanningSubgraphs H' where
  toFun F :=
    ⟨F.1.comap φ.symm.toEquiv, by
      obtain ⟨hle, hconn⟩ := mem_connectedSpanningSubgraphs.mp F.2
      exact mem_connectedSpanningSubgraphs.mpr
        ⟨(comap_symm_le_iff φ F.1).mpr hle, (comap_symm_connected_iff φ F.1).mpr hconn⟩⟩
  invFun G :=
    ⟨G.1.comap φ.toEquiv, by
      obtain ⟨hle, hconn⟩ := mem_connectedSpanningSubgraphs.mp G.2
      exact mem_connectedSpanningSubgraphs.mpr
        ⟨(comap_symm_le_iff φ.symm G.1).mpr hle, (comap_symm_connected_iff φ.symm G.1).mpr hconn⟩⟩
  left_inv F := Subtype.ext (by ext u v; simp)
  right_inv G := Subtype.ext (by ext x y; simp)

@[simp]
theorem connectedSpanningSubgraphsEquiv_apply [Fintype V] [Fintype W] (φ : H ≃g H')
    (F : connectedSpanningSubgraphs H) :
    (connectedSpanningSubgraphsEquiv φ F).1 = F.1.comap φ.symm.toEquiv := by
  rfl

@[simp]
theorem connectedSpanningSubgraphsEquiv_symm_apply [Fintype V] [Fintype W] (φ : H ≃g H')
    (G : connectedSpanningSubgraphs H') :
    ((connectedSpanningSubgraphsEquiv φ).symm G).1 = G.1.comap φ.toEquiv := by
  rfl

/-- Isomorphic graphs have equal connected spanning alternating sums `φ̃(H) = φ̃(H')`. -/
theorem ursellSum_eq [Fintype V] [Fintype W] (φ : H ≃g H') : ursellSum H = ursellSum H' := by
  simp only [ursellSum_def]
  refine Finset.sum_bij (fun F hF ↦ (connectedSpanningSubgraphsEquiv φ ⟨F, hF⟩).1)
    (fun F hF ↦ (connectedSpanningSubgraphsEquiv φ ⟨F, hF⟩).2) ?_ ?_ ?_
  · intro F₁ hF₁ F₂ hF₂ hEq
    exact congr_arg Subtype.val
      ((connectedSpanningSubgraphsEquiv φ).injective (Subtype.ext hEq))
  · intro G hG
    refine ⟨((connectedSpanningSubgraphsEquiv φ).symm ⟨G, hG⟩).1,
      ((connectedSpanningSubgraphsEquiv φ).symm ⟨G, hG⟩).2, ?_⟩
    exact congr_arg Subtype.val
      ((connectedSpanningSubgraphsEquiv φ).apply_symm_apply ⟨G, hG⟩)
  · intro F _
    change (-1 : ℤ) ^ F.edgeSet.ncard =
      (-1 : ℤ) ^ (F.comap φ.symm.toEquiv).edgeSet.ncard
    exact congrArg ((-1 : ℤ) ^ ·) (ncard_edgeSet_comap_equiv φ.toEquiv F).symm

/-- Isomorphic graphs have equal Ursell functions `φ(H) = φ(H')`. -/
theorem ursell_eq [Fintype V] [Fintype W] (φ : H ≃g H') : ursell H = ursell H' := by
  simp only [ursell_def, ursellSum_eq φ, Fintype.card_congr φ.toEquiv]

end Iso

section UrsellProps

variable {V : Type*} [Fintype V]

/-- If `H` is not connected, no spanning subgraph `F ≤ H` is connected, so `φ̃(H) = 0`. -/
theorem ursellSum_eq_zero_of_not_connected {H : SimpleGraph V} (h : ¬ H.Connected) :
    ursellSum H = 0 := by
  have hemp : connectedSpanningSubgraphs H = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun F hF ↦ ?_
    obtain ⟨hle, hconn⟩ := mem_connectedSpanningSubgraphs.mp hF
    exact h (hconn.mono hle)
  simp [ursellSum_def, hemp]

/-- If `H` is not connected, then `φ(H) = 0`. -/
theorem ursell_eq_zero_of_not_connected {H : SimpleGraph V} (h : ¬ H.Connected) :
    ursell H = 0 := by
  simp [ursell_def, ursellSum_eq_zero_of_not_connected h]

/-- On an empty vertex type, `φ̃(H) = 0`. -/
@[simp]
theorem ursellSum_of_isEmpty [IsEmpty V] (H : SimpleGraph V) : ursellSum H = 0 :=
  ursellSum_eq_zero_of_not_connected fun hc ↦ IsEmpty.false hc.nonempty.some

/-- On an empty vertex type, `φ(H) = 0`. -/
@[simp]
theorem ursell_of_isEmpty [IsEmpty V] (H : SimpleGraph V) : ursell H = 0 := by
  simp [ursell_def]

/-- On a single-vertex type `[Unique V]`, `φ̃(H) = 1`. -/
@[simp]
theorem ursellSum_of_unique [Unique V] (H : SimpleGraph V) : ursellSum H = 1 := by
  have hbot : H = ⊥ := by
    ext u v
    simp [Subsingleton.elim u v]
  have hsub : connectedSpanningSubgraphs H = {⊥} := by
    ext F
    simp only [mem_connectedSpanningSubgraphs, Finset.mem_singleton]
    refine ⟨fun _ ↦ by ext u v; simp [Subsingleton.elim u v], fun hF ↦ ?_⟩
    subst hF
    exact ⟨hbot ▸ le_rfl, Connected.of_subsingleton⟩
  simp [ursellSum_def, hsub]

/-- On a single-vertex type `[Unique V]`, `φ(H) = 1`. -/
@[simp]
theorem ursell_of_unique [Unique V] (H : SimpleGraph V) : ursell H = 1 := by
  simp [ursell_def, Fintype.card_unique]

/-- On `K₂ = (⊤ : SimpleGraph (Fin 2))`, `φ̃(K₂) = -1`. -/
@[simp]
theorem ursellSum_top_fin_two : ursellSum (⊤ : SimpleGraph (Fin 2)) = -1 := by
  have hsub : connectedSpanningSubgraphs (⊤ : SimpleGraph (Fin 2)) = {⊤} := by
    ext F
    simp only [mem_connectedSpanningSubgraphs, Finset.mem_singleton, le_top, true_and]
    refine ⟨fun hconn ↦ ?_, fun hF ↦ hF ▸ connected_top⟩
    obtain ⟨w, hw⟩ := hconn.preconnected.exists_adj_of_nontrivial (0 : Fin 2)
    have hw1 : w = 1 := by
      fin_cases w
      · exact (hw.ne rfl).elim
      · rfl
    have h01 : F.Adj 0 1 := hw1 ▸ hw
    ext u v
    fin_cases u <;> fin_cases v
    · simp
    · simp [h01]
    · simp [h01.symm]
    · simp
  have he : ((⊤ : SimpleGraph (Fin 2)).edgeSet).ncard = 1 := by
    classical
    rw [ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
    decide
  rw [ursellSum_def, hsub, Finset.sum_singleton, he]
  norm_num

/-- On `K₂ = (⊤ : SimpleGraph (Fin 2))`, `φ(K₂) = -1 / 2`. -/
@[simp]
theorem ursell_top_fin_two : ursell (⊤ : SimpleGraph (Fin 2)) = -1 / 2 := by
  rw [ursell_def, ursellSum_top_fin_two, Fintype.card_fin]
  norm_num

/-- Any connected simple graph on `2` vertices is isomorphic to `K₂` and has `φ̃(H) = -1`. -/
theorem ursellSum_of_card_eq_two_connected {H : SimpleGraph V}
    (hcard : Fintype.card V = 2) (hconn : H.Connected) : ursellSum H = -1 := by
  let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  have htop : H = ⊤ := by
    ext u v
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    have hne' : u ≠ v := hne
    have hnt : Nontrivial V := ⟨⟨u, v, hne'⟩⟩
    obtain ⟨w, hw⟩ := hconn.preconnected.exists_adj_of_nontrivial u
    have hwu : w = v := by
      have huw : w ≠ u := hw.ne.symm
      by_contra hne_wv
      have h3 : 3 ≤ Fintype.card V := by
        classical
        have huv : u ∉ ({v, w} : Finset V) := by
          simp [hne', huw.symm]
        have hvw : v ≠ w := Ne.symm hne_wv
        have hcard3 : ({u, v, w} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem huv, Finset.card_pair hvw]
        exact hcard3 ▸ Finset.card_le_univ _
      omega
    exact hwu ▸ hw
  let φ : H ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        rw [htop]
        simp [e.injective.eq_iff] }
  rw [Iso.ursellSum_eq φ, ursellSum_top_fin_two]

/-- Any connected simple graph on `2` vertices has Ursell function `φ(H) = -1 / 2`. -/
theorem ursell_of_card_eq_two_connected {H : SimpleGraph V}
    (hcard : Fintype.card V = 2) (hconn : H.Connected) : ursell H = -1 / 2 := by
  rw [ursell_def, ursellSum_of_card_eq_two_connected hcard hconn, hcard]
  norm_num

end UrsellProps

/-! ### 3. Compatibility Graphs, Partition Functions, Ordered Tuples, and Clusters -/

section PolymerModelDefs

variable {P : Type*}

/-- Construct the incompatibility graph on polymers `P` from a symmetric compatibility relation
`compat : P → P → Prop`: distinct polymers `γ ≠ γ'` are incompatible when `¬ compat γ γ'`. -/
def ofCompat (compat : P → P → Prop) (hsym : Std.Symm compat) : SimpleGraph P where
  Adj γ γ' := γ ≠ γ' ∧ ¬ compat γ γ'
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hc ↦ h.2 (hsym.symm _ _ hc)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem ofCompat_adj (compat : P → P → Prop) (hsym : Std.Symm compat) (γ γ' : P) :
    (ofCompat compat hsym).Adj γ γ' ↔ γ ≠ γ' ∧ ¬ compat γ γ' :=
  Iff.rfl

/-- A subset `S : Set P` is independent in `ofCompat compat hsym` if and only if its elements
are pairwise compatible. -/
theorem isIndepSet_ofCompat_iff (compat : P → P → Prop) (hsym : Std.Symm compat) (S : Set P) :
    (ofCompat compat hsym).IsIndepSet S ↔ S.Pairwise compat := by
  simp only [isIndepSet_iff, Set.Pairwise, ofCompat_adj, not_and, not_not]
  exact ⟨fun h x hx y hy hxy ↦ h hx hy hxy hxy, fun h x hx y hy hxy _ ↦ h hx hy hxy⟩

section PartitionFun

variable [Fintype P]

/-- The finite family of compatible (independent) subsets of polymers `S : Finset P`. -/
noncomputable def compatibleFinsets (G : SimpleGraph P) : Finset (Finset P) :=
  @Finset.filter _ (fun S : Finset P ↦ G.IsIndepSet (S : Set P)) (Classical.decPred _) Finset.univ

theorem compatibleFinsets_def (G : SimpleGraph P) :
    compatibleFinsets G =
      @Finset.filter _ (fun S : Finset P ↦ G.IsIndepSet (S : Set P))
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_compatibleFinsets {G : SimpleGraph P} {S : Finset P} :
    S ∈ compatibleFinsets G ↔ G.IsIndepSet (S : Set P) := by
  simp [compatibleFinsets_def]

/-- The empty set of polymers is always compatible (`∅ ∈ compatibleFinsets G`). -/
theorem empty_mem_compatibleFinsets (G : SimpleGraph P) : (∅ : Finset P) ∈ compatibleFinsets G := by
  simp [IsIndepSet]

/-- Every singleton `{γ}` of polymers is compatible (`{γ} ∈ compatibleFinsets G`). -/
theorem singleton_mem_compatibleFinsets (G : SimpleGraph P) (γ : P) :
    ({γ} : Finset P) ∈ compatibleFinsets G := by
  simp [IsIndepSet]

/-- The partition function `Ξ_{G, w} = ∑_{S independent} ∏_{γ ∈ S} w(γ)` of an abstract polymer
model `(G, w)` on finite polymer set `P`. -/
noncomputable def polymerPartitionFun (G : SimpleGraph P) (w : P → ℝ) : ℝ :=
  ∑ S ∈ compatibleFinsets G, ∏ γ ∈ S, w γ

theorem polymerPartitionFun_def (G : SimpleGraph P) (w : P → ℝ) :
    polymerPartitionFun G w = ∑ S ∈ compatibleFinsets G, ∏ γ ∈ S, w γ := by
  rfl

/-- For nonnegative weights `w : P → ℝ`, the partition function satisfies `1 ≤ Ξ_{G, w}`. -/
theorem one_le_polymerPartitionFun (G : SimpleGraph P) {w : P → ℝ} (hw : ∀ γ, 0 ≤ w γ) :
    1 ≤ polymerPartitionFun G w := by
  rw [polymerPartitionFun_def]
  have hle := Finset.single_le_sum (f := fun S : Finset P ↦ ∏ γ ∈ S, w γ)
    (fun S _ ↦ Finset.prod_nonneg fun γ _ ↦ hw γ) (empty_mem_compatibleFinsets G)
  simpa using hle

/-- For nonnegative weights `w : P → ℝ`, the partition function is strictly positive. -/
theorem polymerPartitionFun_pos (G : SimpleGraph P) {w : P → ℝ} (hw : ∀ γ, 0 ≤ w γ) :
    0 < polymerPartitionFun G w :=
  lt_of_lt_of_le zero_lt_one (one_le_polymerPartitionFun G hw)

end PartitionFun

section Clusters

/-- The incompatibility graph `H_Γ` on `Fin k` associated to an ordered polymer tuple
`Γ : Fin k → P`: distinct indices `i ≠ j` are adjacent iff `Γ i = Γ j ∨ G.Adj (Γ i) (Γ j)`. -/
def incompGraph (G : SimpleGraph P) {k : ℕ} (Γ : Fin k → P) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ (Γ i = Γ j ∨ G.Adj (Γ i) (Γ j))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun h' ↦ Or.inl h'.symm) (fun h' ↦ Or.inr h'.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem incompGraph_adj (G : SimpleGraph P) {k : ℕ} (Γ : Fin k → P) (i j : Fin k) :
    (incompGraph G Γ).Adj i j ↔ i ≠ j ∧ (Γ i = Γ j ∨ G.Adj (Γ i) (Γ j)) :=
  Iff.rfl

/-- When `G = ofCompat compat hsym` for an irreflexive compatibility relation `compat`, distinct
indices `i ≠ j` are adjacent in `H_Γ` iff `¬ compat (Γ i) (Γ j)`. -/
theorem incompGraph_ofCompat_adj (compat : P → P → Prop) (hsym : Std.Symm compat)
    (hirr : Std.Irrefl compat) {k : ℕ} (Γ : Fin k → P) (i j : Fin k) :
    (incompGraph (ofCompat compat hsym) Γ).Adj i j ↔ i ≠ j ∧ ¬ compat (Γ i) (Γ j) := by
  simp only [incompGraph_adj, ofCompat_adj]
  refine and_congr_right fun _ ↦ ⟨?_, fun hnc ↦ ?_⟩
  · rintro (heq | ⟨_, hnc⟩)
    · rw [heq]; exact hirr.irrefl _
    · exact hnc
  · by_cases heq : Γ i = Γ j
    · exact Or.inl heq
    · exact Or.inr ⟨heq, hnc⟩

/-- Permuting the coordinates of `Γ : Fin k → P` induces an isomorphism of incompatibility
graphs `H_{Γ ∘ σ} ≃g H_Γ`. -/
def incompGraphPermIso (G : SimpleGraph P) {k : ℕ} (Γ : Fin k → P) (σ : Equiv.Perm (Fin k)) :
    incompGraph G (Γ ∘ σ) ≃g incompGraph G Γ where
  toEquiv := σ
  map_rel_iff' := by
    intro i j
    simp [incompGraph_adj, σ.injective.eq_iff]

/-- An ordered polymer tuple `Γ : Fin k → P` is a cluster if its incompatibility graph `H_Γ` is
connected (which automatically forces `1 ≤ k`). -/
def IsPolymerCluster (G : SimpleGraph P) {k : ℕ} (Γ : Fin k → P) : Prop :=
  (incompGraph G Γ).Connected

theorem isPolymerCluster_def (G : SimpleGraph P) {k : ℕ} (Γ : Fin k → P) :
    IsPolymerCluster G Γ = (incompGraph G Γ).Connected := by
  rfl

@[simp, grind =]
theorem isPolymerCluster_iff {G : SimpleGraph P} {k : ℕ} {Γ : Fin k → P} :
    IsPolymerCluster G Γ ↔ (incompGraph G Γ).Connected :=
  Iff.rfl

/-- Every polymer cluster has length at least `1`. -/
theorem IsPolymerCluster.one_le_length {G : SimpleGraph P} {k : ℕ} {Γ : Fin k → P}
    (h : IsPolymerCluster G Γ) : 1 ≤ k := by
  obtain ⟨i⟩ := h.nonempty
  exact Nat.pos_of_ne_zero fun hk ↦ Fin.elim0 (hk ▸ i)

/-- No `0`-tuple is a polymer cluster. -/
theorem not_isPolymerCluster_zero (G : SimpleGraph P) (Γ : Fin 0 → P) :
    ¬ IsPolymerCluster G Γ :=
  fun h ↦ Fin.elim0 h.nonempty.some

/-- The type `𝒞_G` of all polymer clusters of `G`, i.e., pairs `(k, Γ)` with `Γ : Fin k → P` a
connected tuple. -/
abbrev PolymerCluster (G : SimpleGraph P) : Type _ :=
  Σ k : ℕ, {Γ : Fin k → P // IsPolymerCluster G Γ}

namespace PolymerCluster

/-- The length `|Γ| = k` of a polymer cluster `Γ : PolymerCluster G`. -/
@[expose] def length {G : SimpleGraph P} (Γ : PolymerCluster G) : ℕ :=
  Γ.1

theorem length_def {G : SimpleGraph P} (Γ : PolymerCluster G) : Γ.length = Γ.1 :=
  rfl

/-- The underlying ordered polymer tuple `Fin Γ.length → P` of a cluster `Γ`. -/
@[expose] def tuple {G : SimpleGraph P} (Γ : PolymerCluster G) : Fin Γ.length → P :=
  Γ.2.1

theorem tuple_def {G : SimpleGraph P} (Γ : PolymerCluster G) : Γ.tuple = Γ.2.1 :=
  rfl

/-- Every `Γ : PolymerCluster G` satisfies `IsPolymerCluster G Γ.tuple`. -/
theorem isCluster {G : SimpleGraph P} (Γ : PolymerCluster G) : IsPolymerCluster G Γ.tuple :=
  Γ.2.2

/-- Every polymer cluster `Γ` has length at least `1`. -/
theorem one_le_length {G : SimpleGraph P} (Γ : PolymerCluster G) : 1 ≤ Γ.length :=
  Γ.isCluster.one_le_length

/-- The `ord`-weighted size `‖Γ‖_{ord} = ∑ i, ord (Γ_i)` of a polymer cluster. -/
def size {G : SimpleGraph P} (ord : P → ℕ) (Γ : PolymerCluster G) : ℕ :=
  ∑ i : Fin Γ.length, ord (Γ.tuple i)

theorem size_def {G : SimpleGraph P} (ord : P → ℕ) (Γ : PolymerCluster G) :
    Γ.size ord = ∑ i : Fin Γ.length, ord (Γ.tuple i) := by
  rfl

/-- If `1 ≤ ord γ` for every polymer `γ`, then `|Γ| ≤ ‖Γ‖_{ord}` for every cluster `Γ`. -/
theorem length_le_size {G : SimpleGraph P} {ord : P → ℕ} (hord : ∀ γ, 1 ≤ ord γ)
    (Γ : PolymerCluster G) : Γ.length ≤ Γ.size ord := by
  calc
    Γ.length = ∑ _i : Fin Γ.length, 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, length_def]
    _ ≤ ∑ i : Fin Γ.length, ord (Γ.tuple i) :=
      Finset.sum_le_sum fun i _ ↦ hord (Γ.tuple i)
    _ = Γ.size ord := rfl

end PolymerCluster

/-- The cluster weight `φ(H_Γ) ∏ i, w (Γ i)` defined on any ordered tuple `Γ : Fin k → P`. -/
noncomputable def tupleClusterWeight (G : SimpleGraph P) (w : P → ℝ) {k : ℕ} (Γ : Fin k → P) :
    ℝ :=
  ursell (incompGraph G Γ) * ∏ i : Fin k, w (Γ i)

theorem tupleClusterWeight_def (G : SimpleGraph P) (w : P → ℝ) {k : ℕ} (Γ : Fin k → P) :
    tupleClusterWeight G w Γ = ursell (incompGraph G Γ) * ∏ i : Fin k, w (Γ i) := by
  rfl

/-- If `Γ : Fin k → P` is not a cluster, its tuple cluster weight vanishes. -/
theorem tupleClusterWeight_eq_zero_of_not_isPolymerCluster (G : SimpleGraph P) (w : P → ℝ)
    {k : ℕ} {Γ : Fin k → P} (h : ¬ IsPolymerCluster G Γ) :
    tupleClusterWeight G w Γ = 0 := by
  rw [tupleClusterWeight_def, ursell_eq_zero_of_not_connected h, zero_mul]

/-- The cluster weight `w(Γ) = φ(H_Γ) ∏ i, w (Γ_i)` of a polymer cluster `Γ : PolymerCluster G`. -/
noncomputable def clusterWeight (G : SimpleGraph P) (w : P → ℝ) (Γ : PolymerCluster G) : ℝ :=
  tupleClusterWeight G w Γ.tuple

theorem clusterWeight_def (G : SimpleGraph P) (w : P → ℝ) (Γ : PolymerCluster G) :
    clusterWeight G w Γ = tupleClusterWeight G w Γ.tuple := by
  rfl

/-- A cluster `Γ` is incompatible with a polymer `γ₀` (`Γ ≁ γ₀`) if some coordinate `Γ_i` is
equal or adjacent to `γ₀` in `G`. -/
def ClusterIncompatWith (G : SimpleGraph P) (Γ : PolymerCluster G) (γ₀ : P) : Prop :=
  ∃ i : Fin Γ.length, Γ.tuple i = γ₀ ∨ G.Adj (Γ.tuple i) γ₀

theorem clusterIncompatWith_def (G : SimpleGraph P) (Γ : PolymerCluster G) (γ₀ : P) :
    ClusterIncompatWith G Γ γ₀ = ∃ i : Fin Γ.length, Γ.tuple i = γ₀ ∨ G.Adj (Γ.tuple i) γ₀ := by
  rfl

@[grind =]
theorem clusterIncompatWith_iff {G : SimpleGraph P} {Γ : PolymerCluster G} {γ₀ : P} :
    ClusterIncompatWith G Γ γ₀ ↔ ∃ i : Fin Γ.length, Γ.tuple i = γ₀ ∨ G.Adj (Γ.tuple i) γ₀ :=
  Iff.rfl

/-- Specialization of `ClusterIncompatWith` to `ofCompat compat hsym` for irreflexive `compat`. -/
theorem clusterIncompatWith_ofCompat_iff (compat : P → P → Prop) (hsym : Std.Symm compat)
    (hirr : Std.Irrefl compat) (Γ : PolymerCluster (ofCompat compat hsym)) (γ₀ : P) :
    ClusterIncompatWith (ofCompat compat hsym) Γ γ₀ ↔
      ∃ i : Fin Γ.length, ¬ compat (Γ.tuple i) γ₀ := by
  simp only [clusterIncompatWith_iff, ofCompat_adj]
  refine exists_congr fun i ↦ ⟨?_, fun hnc ↦ ?_⟩
  · rintro (heq | ⟨_, hnc⟩)
    · rw [heq]; exact hirr.irrefl _
    · exact hnc
  · by_cases heq : Γ.tuple i = γ₀
    · exact Or.inl heq
    · exact Or.inr ⟨heq, hnc⟩

/-- Every cluster `Γ` is incompatible with its own initial coordinate `Γ_0`. -/
theorem clusterIncompatWith_tuple_zero (G : SimpleGraph P) (Γ : PolymerCluster G) :
    ClusterIncompatWith G Γ (Γ.tuple ⟨0, Γ.one_le_length⟩) :=
  ⟨⟨0, Γ.one_le_length⟩, Or.inl rfl⟩

end Clusters

end PolymerModelDefs

/-! ### 4. Mayer's Alternating Edge-Subset Identity and Ordered-Tuple Expansion -/

section MayerIdentity

private noncomputable def subgraphsEquivPowersetEdgeFinset {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    {G : SimpleGraph V // G ≤ H} ≃ H.edgeFinset.powerset := by
  classical
  refine
    { toFun := fun G ↦ ⟨G.1.edgeFinset, Finset.mem_powerset.mpr fun e he ↦ by
        rw [mem_edgeFinset] at he ⊢; exact edgeSet_mono G.2 he⟩
      invFun := fun A ↦ ⟨fromEdgeSet (A.1 : Set (Sym2 V)), fun u v huv ↦ by
        rw [fromEdgeSet_adj] at huv
        exact mem_edgeFinset.mp (Finset.mem_powerset.mp A.2 (Finset.mem_coe.mp huv.1))⟩
      left_inv := fun _ ↦ Subtype.ext (by ext u v; simp)
      right_inv := fun A ↦ Subtype.ext (by
        ext e; induction e using Sym2.ind with | _ u v =>
        simp only [mem_edgeFinset, mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
        exact ⟨fun ⟨hmem, _⟩ ↦ hmem, fun hmem ↦
          ⟨hmem, H.ne_of_adj (mem_edgeFinset.mp (Finset.mem_powerset.mp A.2 hmem))⟩⟩) }

/-- Mayer's alternating edge-subset sum: for any finite graph `H : SimpleGraph V`,
`∑_{G ≤ H} (-1)^{|E(G)|}` equals `1` when `H = ⊥` and `0` otherwise. -/
theorem sum_le_neg_one_pow_ncard_edgeSet {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) :
    (∑ G ∈ @Finset.filter _ (fun G : SimpleGraph V ↦ G ≤ H) (Classical.decPred _) Finset.univ,
        (-1 : ℤ) ^ G.edgeSet.ncard) =
      @ite _ (H = ⊥) (Classical.propDecidable _) 1 0 := by
  classical
  let s : Finset (SimpleGraph V) :=
    @Finset.filter _ (fun G : SimpleGraph V ↦ G ≤ H) (Classical.decPred _) Finset.univ
  have hsum1 : (∑ G ∈ s, (-1 : ℤ) ^ G.edgeSet.ncard) =
      ∑ G : {G : SimpleGraph V // G ≤ H}, (-1 : ℤ) ^ G.1.edgeSet.ncard := by
    rw [← Finset.sum_coe_sort s]
    exact Finset.sum_bij (fun G _ ↦ ⟨G.1, (Finset.mem_filter.mp G.2).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congr_arg (fun x : {G : SimpleGraph V // G ≤ H} ↦ x.1) h))
      (fun G _ ↦ ⟨⟨G.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.2⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum1]
  have hsum2 : (∑ G : {G : SimpleGraph V // G ≤ H}, (-1 : ℤ) ^ G.1.edgeSet.ncard) =
      ∑ A ∈ H.edgeFinset.powerset, (-1 : ℤ) ^ A.card := by
    rw [← Finset.sum_coe_sort H.edgeFinset.powerset]
    refine Finset.sum_equiv (subgraphsEquivPowersetEdgeFinset H) (fun _ ↦ by simp) fun G _ ↦ ?_
    simp [subgraphsEquivPowersetEdgeFinset, ncard_edgeSet_eq_card_edgeFinset]
  rw [hsum2, Finset.sum_powerset_neg_one_pow_card]
  by_cases h1 : H.edgeFinset = ∅ <;> by_cases h2 : H = ⊥
  · simp [h1, h2]
  · exfalso; exact h2 (edgeFinset_eq_empty.mp h1)
  · exfalso; exact h1 (edgeFinset_eq_empty.mpr h2)
  · simp [h1, h2]

/-- Specialization of Mayer's alternating edge-subset sum to the incompatibility graph `H_Γ`:
the sum equals `1` if `Γ` is pairwise distinct and compatible in `G`, and `0` otherwise. -/
theorem sum_le_incompGraph_eq_ite {P : Type*} (G : SimpleGraph P) {k : ℕ} (Γ : Fin k → P) :
    (∑ H ∈ @Finset.filter _ (fun H : SimpleGraph (Fin k) ↦ H ≤ incompGraph G Γ)
        (Classical.decPred _) Finset.univ, (-1 : ℝ) ^ H.edgeSet.ncard) =
      @ite _ (Function.Injective Γ ∧ G.IsIndepSet (Set.range Γ))
        (Classical.propDecidable _) 1 0 := by
  classical
  have hcast :
      (∑ H ∈ @Finset.filter _ (fun H : SimpleGraph (Fin k) ↦ H ≤ incompGraph G Γ)
          (Classical.decPred _) Finset.univ, (-1 : ℝ) ^ H.edgeSet.ncard) =
        ((∑ H ∈ @Finset.filter _ (fun H : SimpleGraph (Fin k) ↦ H ≤ incompGraph G Γ)
            (Classical.decPred _) Finset.univ, (-1 : ℤ) ^ H.edgeSet.ncard : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, sum_le_neg_one_pow_ncard_edgeSet]
  have hbot : incompGraph G Γ = ⊥ ↔ Function.Injective Γ ∧ G.IsIndepSet (Set.range Γ) := by
    rw [_root_.SimpleGraph.ext_iff, funext_iff]
    simp only [funext_iff, incompGraph_adj, bot_adj, eq_iff_iff, iff_false, not_and, not_or]
    refine ⟨fun h ↦ ⟨fun i j hij ↦ by_contra fun hne ↦ (h i j hne).1 hij, ?_⟩,
      fun ⟨hinj, hind⟩ i j hne ↦ ⟨fun heq ↦ hne (hinj heq), ?_⟩⟩
    · intro x hx y hy hxy
      obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
      exact (h i j (fun h' ↦ hxy (congr_arg Γ h'))).2
    · exact hind ⟨i, rfl⟩ ⟨j, rfl⟩ (fun heq ↦ hne (hinj heq))
  by_cases h1 : incompGraph G Γ = ⊥ <;>
      by_cases h2 : Function.Injective Γ ∧ G.IsIndepSet (Set.range Γ)
  · simp [h1, h2]
  · exfalso; exact h2 (hbot.mp h1)
  · exfalso; exact h1 (hbot.mpr h2)
  · simp [h1, h2]

private lemma prod_comp_inj {P : Type*} [DecidableEq P] (w : P → ℝ) {k : ℕ} (Γ : Fin k → P)
    (hΓ : Function.Injective Γ) :
    (∏ i : Fin k, w (Γ i)) = ∏ γ ∈ Finset.univ.image Γ, w γ :=
  (Finset.prod_image fun _ _ _ _ hij ↦ hΓ hij).symm

private noncomputable def tupleToBijFinsetEquiv {P : Type*} [DecidableEq P] {k : ℕ}
    (S : Finset P) :
    {Γ : Fin k → P // Function.Injective Γ ∧ Finset.univ.image Γ = S} ≃ (Fin k ≃ S) where
  toFun Γ := Equiv.ofBijective
    (fun i ↦ ⟨Γ.1 i, by
      rcases Γ with ⟨f, _, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ hij ↦ Γ.2.1 (Subtype.ext_iff.mp hij), fun ⟨_, hx⟩ ↦ by
      rcases Γ with ⟨f, _, rfl⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx; exact ⟨i, Subtype.ext hi⟩⟩
  invFun e := ⟨fun i ↦ (e i).1, fun _ _ hij ↦ e.injective (Subtype.ext hij), by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Equiv.ext fun _ ↦ Subtype.ext rfl

private lemma card_tuples_of_image_eq {P : Type*} [Fintype P] [DecidableEq P] {k : ℕ}
    (S : Finset P) (hS : S.card = k) :
    (Finset.univ.filter fun Γ : Fin k → P ↦
        Function.Injective Γ ∧ Finset.univ.image Γ = S).card = k ! := by
  have heq : (Finset.univ.filter fun Γ : Fin k → P ↦
        Function.Injective Γ ∧ Finset.univ.image Γ = S).card =
      Fintype.card {Γ : Fin k → P // Function.Injective Γ ∧ Finset.univ.image Γ = S} := by
    rw [Fintype.card_subtype]
  rw [heq, Fintype.card_congr (tupleToBijFinsetEquiv S)]
  let e : S ≃ Fin k := Fintype.equivFinOfCardEq (by simp [hS])
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) e),
    Fintype.card_perm, Fintype.card_fin]

/-- Mayer's ordered-tuple identity for fixed length `k`: averaging
`∏ w(Γ_i) ∑_{H ≤ H_Γ} (-1)^|E(H)|` over `Fin k → P` with `1 / k!` yields the partition function
contribution of `k`-element compatible polymer sets. -/
theorem mayer_ordered_tuple_sum {P : Type*} [Fintype P] (G : SimpleGraph P) (w : P → ℝ)
    (k : ℕ) :
    (1 / (k ! : ℝ)) * ∑ Γ : Fin k → P, (∏ i : Fin k, w (Γ i)) *
        (∑ H ∈ @Finset.filter _ (fun H : SimpleGraph (Fin k) ↦ H ≤ incompGraph G Γ)
            (Classical.decPred _) Finset.univ, (-1 : ℝ) ^ H.edgeSet.ncard) =
      ∑ S ∈ (compatibleFinsets G).filter (fun S ↦ S.card = k), ∏ γ ∈ S, w γ := by
  classical
  simp_rw [sum_le_incompGraph_eq_ite]
  have hsum : (∑ Γ : Fin k → P, (∏ i : Fin k, w (Γ i)) *
        @ite ℝ (Function.Injective Γ ∧ G.IsIndepSet (Set.range Γ))
          (Classical.propDecidable _) 1 0) =
      ∑ Γ ∈ Finset.univ.filter (fun Γ : Fin k → P ↦
          Function.Injective Γ ∧ G.IsIndepSet (Set.range Γ)), ∏ i : Fin k, w (Γ i) := by
    simp [Finset.sum_filter]
  rw [hsum]
  let Pset : Finset (Fin k → P) := Finset.univ.filter (fun Γ : Fin k → P ↦
    Function.Injective Γ ∧ G.IsIndepSet (Set.range Γ))
  have hfib : (∑ Γ ∈ Pset, ∏ i : Fin k, w (Γ i)) =
      ∑ S ∈ (compatibleFinsets G).filter (fun S ↦ S.card = k),
        ∑ Γ ∈ Pset with Finset.univ.image Γ = S, ∏ i : Fin k, w (Γ i) := by
    refine (Finset.sum_fiberwise_of_maps_to (s := Pset)
      (t := (compatibleFinsets G).filter (fun S ↦ S.card = k)) (g := fun Γ ↦ Finset.univ.image Γ)
      (fun Γ hΓ ↦ ?_) (fun Γ : Fin k → P ↦ ∏ i : Fin k, w (Γ i))).symm
    obtain ⟨hinj, hind⟩ := (Finset.mem_filter.mp hΓ).2
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [mem_compatibleFinsets, Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hind
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [hfib]
  have hcongr : (∑ S ∈ (compatibleFinsets G).filter (fun S ↦ S.card = k),
        ∑ Γ ∈ Pset with Finset.univ.image Γ = S, ∏ i : Fin k, w (Γ i)) =
      ∑ S ∈ (compatibleFinsets G).filter (fun S ↦ S.card = k), (k ! : ℝ) * ∏ γ ∈ S, w γ := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨hSind, hScard⟩ := Finset.mem_filter.mp hS
    have hfilt_eq : Pset.filter (fun Γ ↦ Finset.univ.image Γ = S) =
        Finset.univ.filter (fun Γ : Fin k → P ↦
          Function.Injective Γ ∧ Finset.univ.image Γ = S) := by
      ext Γ; simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨hinj, _⟩, himg⟩ ↦ ⟨hinj, himg⟩, fun ⟨hinj, himg⟩ ↦ ⟨⟨hinj, ?_⟩, himg⟩⟩
      rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, himg]
      exact mem_compatibleFinsets.mp hSind
    have hprod : ∑ Γ ∈ Pset.filter (fun Γ ↦ Finset.univ.image Γ = S), ∏ i : Fin k, w (Γ i) =
        ∑ _Γ ∈ Pset.filter (fun Γ ↦ Finset.univ.image Γ = S), ∏ γ ∈ S, w γ := by
      refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
      have hmem := Finset.mem_filter.mp hΓ
      rw [prod_comp_inj w Γ (Finset.mem_filter.mp hmem.1).2.1, hmem.2]
    rw [hprod, Finset.sum_const, nsmul_eq_mul, hfilt_eq, card_tuples_of_image_eq S hScard]
  rw [hcongr, ← Finset.mul_sum, ← mul_assoc, one_div, inv_mul_cancel₀, one_mul]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)

/-- If `Fintype.card P < k`, the `k`-tuple Mayer sum vanishes. -/
theorem mayer_ordered_tuple_sum_eq_zero_of_lt {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w : P → ℝ) {k : ℕ} (hk : Fintype.card P < k) :
    (1 / (k ! : ℝ)) * ∑ Γ : Fin k → P, (∏ i : Fin k, w (Γ i)) *
        (∑ H ∈ @Finset.filter _ (fun H : SimpleGraph (Fin k) ↦ H ≤ incompGraph G Γ)
            (Classical.decPred _) Finset.univ, (-1 : ℝ) ^ H.edgeSet.ncard) = 0 := by
  rw [mayer_ordered_tuple_sum]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard := (Finset.mem_filter.mp hS).2
  have hle : S.card ≤ Fintype.card P := Finset.card_le_univ S
  omega

/-- Mayer's full ordered-tuple expansion of the partition function:
`Ξ_{G, w} = 1 + ∑_{k = 1}^{|P|} (1 / k!) ∑_{Γ ∈ P^k} (∏ w(Γ_i)) ∑_{H ≤ H_Γ} (-1)^{|E(H)|}`. -/
theorem polymerPartitionFun_eq_one_add_sum_mayer {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w : P → ℝ) :
    polymerPartitionFun G w =
      1 + ∑ k ∈ Finset.Icc 1 (Fintype.card P),
        (1 / (k ! : ℝ)) * ∑ Γ : Fin k → P, (∏ i : Fin k, w (Γ i)) *
          (∑ H ∈ @Finset.filter _ (fun H : SimpleGraph (Fin k) ↦ H ≤ incompGraph G Γ)
              (Classical.decPred _) Finset.univ, (-1 : ℝ) ^ H.edgeSet.ncard) := by
  classical
  simp_rw [mayer_ordered_tuple_sum]
  rw [polymerPartitionFun_def]
  have hfib : ∑ S ∈ compatibleFinsets G, ∏ γ ∈ S, w γ =
      ∑ k ∈ Finset.range (Fintype.card P + 1),
        ∑ S ∈ (compatibleFinsets G).filter (fun S ↦ S.card = k), ∏ γ ∈ S, w γ := by
    refine (Finset.sum_fiberwise_of_maps_to (fun S _ ↦ ?_) _).symm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))
  rw [hfib]
  have hsplit : Finset.range (Fintype.card P + 1) =
      insert 0 (Finset.Icc 1 (Fintype.card P)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 (Fintype.card P) := by simp
  rw [hsplit, Finset.sum_insert h0]
  have hzero : (∑ S ∈ (compatibleFinsets G).filter (fun S ↦ S.card = 0), ∏ γ ∈ S, w γ) = 1 := by
    have hfilt : (compatibleFinsets G).filter (fun S ↦ S.card = 0) = {∅} := by
      ext S
      simp only [Finset.mem_filter, mem_compatibleFinsets, Finset.card_eq_zero,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ by simp [IsIndepSet], h⟩⟩
    rw [hfilt, Finset.sum_singleton, Finset.prod_empty]
  rw [hzero]

end MayerIdentity

/-! ### 5. Finiteness of Bounded-Length Cluster Fibers & Connected-Component Factorization -/

section ComponentFactorization

/-- For finite `P`, there are only finitely many clusters of length at most `N`. -/
theorem finite_polymerCluster_length_le {P : Type*} [Finite P] (G : SimpleGraph P) (N : ℕ) :
    {Γ : PolymerCluster G | Γ.length ≤ N}.Finite := by
  classical
  let f : PolymerCluster G → Fin (N + 1) × (Fin N → P) :=
    fun Γ ↦ if h : Γ.length ≤ N then
      ⟨⟨Γ.length, Nat.lt_succ_of_le h⟩, fun i ↦
        if hi : i.1 < Γ.length then Γ.tuple ⟨i.1, hi⟩ else Γ.tuple ⟨0, Γ.one_le_length⟩⟩
    else ⟨⟨0, Nat.zero_lt_succ N⟩, fun _ ↦ Γ.tuple ⟨0, Γ.one_le_length⟩⟩
  refine Set.Finite.of_finite_image (f := f) (Set.finite_univ.subset (Set.subset_univ _)) ?_
  intro Γ₁ h₁ Γ₂ h₂ hEq
  change Γ₁.length ≤ N at h₁; change Γ₂.length ≤ N at h₂
  have hf1 : f Γ₁ = ⟨⟨Γ₁.length, Nat.lt_succ_of_le h₁⟩, fun i : Fin N ↦
      if hi : i.1 < Γ₁.length then Γ₁.tuple ⟨i.1, hi⟩ else Γ₁.tuple ⟨0, Γ₁.one_le_length⟩⟩ :=
    dite_eq_left h₁
  have hf2 : f Γ₂ = ⟨⟨Γ₂.length, Nat.lt_succ_of_le h₂⟩, fun i : Fin N ↦
      if hi : i.1 < Γ₂.length then Γ₂.tuple ⟨i.1, hi⟩ else Γ₂.tuple ⟨0, Γ₂.one_le_length⟩⟩ :=
    dite_eq_left h₂
  rw [hf1, hf2] at hEq
  rcases Γ₁ with ⟨k₁, ⟨t₁, hc₁⟩⟩; rcases Γ₂ with ⟨k₂, ⟨t₂, hc₂⟩⟩
  have hk : k₁ = k₂ := Fin.val_eq_of_eq (congr_arg Prod.fst hEq); subst hk
  have htups : t₁ = t₂ := funext fun i ↦ by
    have hval := congr_fun (congr_arg Prod.snd hEq) ⟨i.1, Nat.lt_of_lt_of_le i.isLt h₁⟩
    simpa [PolymerCluster.length_def, PolymerCluster.tuple_def, dite_eq_left i.isLt] using hval
  subst htups; rfl

/-- For finite `P`, the fiber `{Γs : Fin r → PolymerCluster G | ∑ m, (Γs m).length = k}` of
`r`-tuples of clusters with total length `k` is finite. -/
theorem finite_pi_polymerCluster_sum_length_eq {P : Type*} [Finite P] (G : SimpleGraph P)
    (r k : ℕ) :
    {Γs : Fin r → PolymerCluster G | ∑ m : Fin r, (Γs m).length = k}.Finite := by
  refine (Set.Finite.pi fun _ ↦ finite_polymerCluster_length_le G k).subset fun Γs hΓs m _ ↦ ?_
  change (Γs m).length ≤ k
  rw [← hΓs]
  exact Finset.single_le_sum (f := fun m : Fin r ↦ (Γs m).length)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)

/-- Given a partition `I` of `Fin k` into `r` nonempty blocks of sizes `μ m`, the union graph
combining spanning subgraphs `F m` on `Fin (μ m)` onto `Fin k`. -/
private def assembleGraph {k r : ℕ} {μ : Fin r → ℕ}
    (I : OrderedTuplePartition k r μ) (F : (m : Fin r) → SimpleGraph (Fin (μ m))) :
    SimpleGraph (Fin k) where
  Adj i j := ∃ (m : Fin r) (hi : i ∈ I.parts m) (hj : j ∈ I.parts m),
    (F m).Adj ((I.partOrderIso m).symm ⟨i, hi⟩) ((I.partOrderIso m).symm ⟨j, hj⟩)
  symm := ⟨fun _ _ ⟨m, hi, hj, hadj⟩ ↦ ⟨m, hj, hi, hadj.symm⟩⟩
  loopless := ⟨fun i ⟨m, hi, hj, hadj⟩ ↦ by
    have heq : (⟨i, hi⟩ : I.parts m) = ⟨i, hj⟩ := Subtype.ext rfl
    rw [heq] at hadj; exact hadj.ne rfl⟩

private lemma sortedPartElem_symm_partOrderIso {k r : ℕ} {μ : Fin r → ℕ}
    (I : OrderedTuplePartition k r μ) {m : Fin r} {i : Fin k} (hi : i ∈ I.parts m) :
    I.sortedPartElem m ((I.partOrderIso m).symm ⟨i, hi⟩) = i := by
  rw [← I.coe_partOrderIso]
  exact congr_arg Subtype.val ((I.partOrderIso m).apply_symm_apply ⟨i, hi⟩)

private lemma symm_partOrderIso_sortedPartElem {k r : ℕ} {μ : Fin r → ℕ}
    (I : OrderedTuplePartition k r μ) (m : Fin r) (a : Fin (μ m))
    (ha : I.sortedPartElem m a ∈ I.parts m) :
    (I.partOrderIso m).symm ⟨I.sortedPartElem m a, ha⟩ = a := by
  have heq : (⟨I.sortedPartElem m a, ha⟩ : I.parts m) = I.partOrderIso m a :=
    Subtype.ext (I.coe_partOrderIso m a).symm
  rw [heq, (I.partOrderIso m).symm_apply_apply]

private lemma assembleGraph_adj_parts {k r : ℕ} {μ : Fin r → ℕ}
    (I : OrderedTuplePartition k r μ) (F : (m : Fin r) → SimpleGraph (Fin (μ m)))
    (m : Fin r) (a b : Fin (μ m)) :
    (assembleGraph I F).Adj (I.sortedPartElem m a) (I.sortedPartElem m b) ↔ (F m).Adj a b := by
  refine ⟨fun ⟨m', hi', hj', hadj⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · have hm : m' = m := by
      have hc := I.colorOf_sortedPartElem m a; rwa [I.mem_parts_iff.mp hi'] at hc
    cases hm
    rwa [symm_partOrderIso_sortedPartElem I m a hi',
      symm_partOrderIso_sortedPartElem I m b hj'] at hadj
  · refine ⟨m, I.sortedPartElem_mem_parts m a, I.sortedPartElem_mem_parts m b, ?_⟩
    rwa [symm_partOrderIso_sortedPartElem I m a (I.sortedPartElem_mem_parts m a),
      symm_partOrderIso_sortedPartElem I m b (I.sortedPartElem_mem_parts m b)]

private lemma assembleGraph_connectedComponent_supp {k r : ℕ} {μ : Fin r → ℕ}
    (hpos : ∀ m, 1 ≤ μ m) (I : OrderedTuplePartition k r μ)
    (F : (m : Fin r) → SimpleGraph (Fin (μ m))) (hconn : ∀ m, (F m).Connected) (m : Fin r) :
    ((assembleGraph I F).connectedComponentMk
        (I.sortedPartElem m ⟨0, hpos m⟩)).supp = (I.parts m : Set (Fin k)) := by
  ext j
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Finset.mem_coe]
  refine ⟨fun ⟨p⟩ ↦ ?_, fun hj ↦ ?_⟩
  · have hsame : ∀ {u v : Fin k}, (assembleGraph I F).Walk u v → I.colorOf u = I.colorOf v := by
      intro u v q; induction q with
      | nil => rfl
      | cons hadj _ ih =>
        rcases hadj with ⟨m', hi', hj', _⟩
        rw [I.mem_parts_iff.mp hi', ← I.mem_parts_iff.mp hj', ih]
    have hcol := hsame p
    rw [I.colorOf_sortedPartElem] at hcol
    exact I.mem_parts_iff.mpr hcol
  · obtain ⟨q⟩ := (hconn m) ⟨0, hpos m⟩ ((I.partOrderIso m).symm ⟨j, hj⟩)
    let φ : F m →g assembleGraph I F :=
      { toFun := I.sortedPartElem m
        map_rel' := fun hadj ↦ (assembleGraph_adj_parts I F m _ _).mpr hadj }
    have hb : I.sortedPartElem m ((I.partOrderIso m).symm ⟨j, hj⟩) = j :=
      sortedPartElem_symm_partOrderIso I hj
    exact (hb ▸ ⟨q.map φ⟩ : (assembleGraph I F).Reachable _ j).symm

private lemma assembleGraph_card_connectedComponent {k r : ℕ} {μ : Fin r → ℕ}
    (hpos : ∀ m, 1 ≤ μ m) (I : OrderedTuplePartition k r μ)
    (F : (m : Fin r) → SimpleGraph (Fin (μ m))) (hconn : ∀ m, (F m).Connected) :
    Nat.card (assembleGraph I F).ConnectedComponent = r := by
  let f : Fin r → (assembleGraph I F).ConnectedComponent :=
    fun m ↦ (assembleGraph I F).connectedComponentMk (I.sortedPartElem m ⟨0, hpos m⟩)
  have hbij : Function.Bijective f := by
    refine ⟨fun m₁ m₂ hEq ↦ ?_, fun c ↦ ?_⟩
    · have hsupp := congr_arg ConnectedComponent.supp hEq
      rw [assembleGraph_connectedComponent_supp hpos I F hconn m₁,
        assembleGraph_connectedComponent_supp hpos I F hconn m₂] at hsupp
      have hmem : I.sortedPartElem m₁ ⟨0, hpos m₁⟩ ∈ I.parts m₂ := by
        rw [← Finset.mem_coe, ← hsupp]; exact I.sortedPartElem_mem_parts m₁ ⟨0, hpos m₁⟩
      exact (I.colorOf_sortedPartElem m₁ _).symm.trans (I.mem_parts_iff.mp hmem)
    · obtain ⟨j, rfl⟩ := Quot.exists_rep c
      refine ⟨I.colorOf j, ?_⟩
      change f (I.colorOf j) = (assembleGraph I F).connectedComponentMk j
      rw [eq_comm, ← ConnectedComponent.mem_supp_iff,
        assembleGraph_connectedComponent_supp hpos I F hconn]
      exact I.mem_parts_colorOf j
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm.trans (Nat.card_fin r)

private lemma assembleGraph_ncard_edgeSet {k r : ℕ} {μ : Fin r → ℕ}
    (I : OrderedTuplePartition k r μ) (F : (m : Fin r) → SimpleGraph (Fin (μ m))) :
    (assembleGraph I F).edgeSet.ncard = ∑ m : Fin r, (F m).edgeSet.ncard := by
  let φ : (Σ m : Fin r, (F m).edgeSet) → (assembleGraph I F).edgeSet :=
    fun ⟨m, e⟩ ↦ ⟨e.1.map (I.sortedPartElem m), by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b => rw [Sym2.map_mk, mem_edgeSet, assembleGraph_adj_parts]; exact he⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨m₁, ⟨e₁, he₁⟩⟩ ⟨m₂, ⟨e₂, he₂⟩⟩ hEq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · induction e₁ using Sym2.ind with | _ a₁ b₁ => induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      have hpair : s(I.sortedPartElem m₁ a₁, I.sortedPartElem m₁ b₁) =
          s(I.sortedPartElem m₂ a₂, I.sortedPartElem m₂ b₂) := by
        simpa [φ, Sym2.map_mk] using congr_arg Subtype.val hEq
      have hm : m₁ = m₂ := by
        have hmem : I.sortedPartElem m₁ a₁ ∈
            s(I.sortedPartElem m₂ a₂, I.sortedPartElem m₂ b₂) := hpair ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hmem with h | h <;>
          rw [← I.colorOf_sortedPartElem m₁ a₁, h, I.colorOf_sortedPartElem]
      subst hm
      have hinj := I.sortedPartElem_injective m₁
      have hsym2 : s(a₁, b₁) = s(a₂, b₂) := by
        rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [hinj ha, hinj hb]
        · rw [hinj ha, hinj hb, Sym2.eq_swap]
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hsym2))
    · induction e using Sym2.ind with | _ u v =>
      have hadj' : (assembleGraph I F).Adj u v := he
      rcases hadj' with ⟨m, hu, hv, hadj⟩
      refine ⟨⟨m, ⟨s((I.partOrderIso m).symm ⟨u, hu⟩, (I.partOrderIso m).symm ⟨v, hv⟩),
        hadj⟩⟩, Subtype.ext ?_⟩
      simp [φ, Sym2.map_mk, sortedPartElem_symm_partOrderIso I hu,
        sortedPartElem_symm_partOrderIso I hv]
  change Nat.card (assembleGraph I F).edgeSet = ∑ m : Fin r, Nat.card (F m).edgeSet
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_sigma]

private noncomputable def orderedComponentPartition {k r : ℕ} {Fsub : SimpleGraph (Fin k)}
    (cMap : Fin r ≃ Fsub.ConnectedComponent) :
    Σ μ : {μ : Fin r → ℕ // (∀ m, 1 ≤ μ m) ∧ ∑ m, μ m = k}, OrderedTuplePartition k r μ.1 := by
  classical
  let partFin : Fin r → Finset (Fin k) := fun m ↦
    Finset.univ.filter fun j : Fin k ↦ Fsub.connectedComponentMk j = cMap m
  have hpos : ∀ m, 1 ≤ (partFin m).card := fun m ↦ by
    obtain ⟨j, hj⟩ := Quot.exists_rep (cMap m)
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint partFin) := fun _ _ hm ↦
    Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ hm (cMap.injective (h1.symm.trans h2))
  have hcov : Finset.univ.biUnion partFin = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true, partFin]
    exact ⟨cMap.symm (Fsub.connectedComponentMk j), by simp⟩
  have hsum : ∑ m : Fin r, (partFin m).card = k := by
    have hc := congr_arg Finset.card hcov
    rwa [Finset.card_biUnion fun _ _ _ _ h ↦ hdisj h, Finset.card_univ, Fintype.card_fin] at hc
  exact ⟨⟨fun m ↦ (partFin m).card, hpos, hsum⟩,
    { parts := partFin, pairwiseDisjoint := hdisj, biUnion_eq_univ := hcov,
      card_parts := fun _ ↦ rfl }⟩

private lemma mem_orderedComponentPartition_parts {k r : ℕ} {Fsub : SimpleGraph (Fin k)}
    (cMap : Fin r ≃ Fsub.ConnectedComponent) (m : Fin r) (j : Fin k) :
    j ∈ (orderedComponentPartition cMap).2.parts m ↔ Fsub.connectedComponentMk j = cMap m := by
  classical
  change j ∈ @Finset.filter _ (fun j' : Fin k ↦ Fsub.connectedComponentMk j' = cMap m)
      (Classical.decPred _) Finset.univ ↔ _
  simp

private noncomputable def orderedComponentBlocks {P : Type*} {G : SimpleGraph P} {k r : ℕ}
    {Γ : Fin k → P} {Fsub : SimpleGraph (Fin k)} (hle : Fsub ≤ incompGraph G Γ)
    (cMap : Fin r ≃ Fsub.ConnectedComponent) :
    (m : Fin r) →
      {F : SimpleGraph (Fin ((orderedComponentPartition cMap).1.1 m)) //
        F ≤ incompGraph G (Γ ∘ (orderedComponentPartition cMap).2.sortedPartElem m) ∧
          F.Connected} := fun m ↦
  let I := (orderedComponentPartition cMap).2
  let Fm : SimpleGraph (Fin ((orderedComponentPartition cMap).1.1 m)) :=
    Fsub.comap (I.sortedPartElem m)
  have hFm_le : Fm ≤ incompGraph G (Γ ∘ I.sortedPartElem m) := fun _ _ hab ↦ by
    have hadj := hle hab; simp only [incompGraph_adj, Function.comp_apply] at hadj ⊢
    exact ⟨fun heq ↦ hadj.1 (congr_arg (I.sortedPartElem m) heq), hadj.2⟩
  have hFm_conn : Fm.Connected := by
    have hsupp : (cMap m).supp = (I.parts m : Set (Fin k)) := by
      ext j
      rw [ConnectedComponent.mem_supp_iff, Finset.mem_coe, mem_orderedComponentPartition_parts]
    let ψ : (cMap m).toSimpleGraph ≃g Fm :=
      { toEquiv :=
          { toFun := fun x ↦ (I.partOrderIso m).symm
              ⟨x.1, by rw [← Finset.mem_coe, ← hsupp]; exact x.2⟩
            invFun := fun a ↦ ⟨I.sortedPartElem m a, by
              change I.sortedPartElem m a ∈ (cMap m).supp
              rw [hsupp]; exact I.sortedPartElem_mem_parts m a⟩
            left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (sortedPartElem_symm_partOrderIso I _)
            right_inv := fun a ↦ symm_partOrderIso_sortedPartElem I m a
              (I.sortedPartElem_mem_parts m a) }
        map_rel_iff' := by
          intro x y
          simp [Fm, ConnectedComponent.toSimpleGraph, sortedPartElem_symm_partOrderIso] }
    exact ψ.connected_iff.mp (cMap m).connected_toSimpleGraph
  ⟨Fm, hFm_le, hFm_conn⟩

private noncomputable def orderedComponentInvEquiv {k r : ℕ}
    {μ : Fin r → ℕ} (hpos : ∀ m, 1 ≤ μ m) (I : OrderedTuplePartition k r μ)
    (F : (m : Fin r) → SimpleGraph (Fin (μ m))) (hconn : ∀ m, (F m).Connected) :
    Fin r ≃ (assembleGraph I F).ConnectedComponent :=
  Equiv.ofBijective
    (fun m ↦ (assembleGraph I F).connectedComponentMk (I.sortedPartElem m ⟨0, hpos m⟩))
    ⟨fun m₁ m₂ hEq ↦ by
      have hsupp := congr_arg ConnectedComponent.supp hEq
      rw [assembleGraph_connectedComponent_supp hpos I F hconn m₁,
        assembleGraph_connectedComponent_supp hpos I F hconn m₂] at hsupp
      have hmem : I.sortedPartElem m₁ ⟨0, hpos m₁⟩ ∈ I.parts m₂ := by
        rw [← Finset.mem_coe, ← hsupp]; exact I.sortedPartElem_mem_parts m₁ ⟨0, hpos m₁⟩
      exact (I.colorOf_sortedPartElem m₁ _).symm.trans (I.mem_parts_iff.mp hmem),
     fun c ↦ by
      obtain ⟨j, rfl⟩ := Quot.exists_rep c
      refine ⟨I.colorOf j, ?_⟩
      change (assembleGraph I F).connectedComponentMk (I.sortedPartElem (I.colorOf j) _) =
        (assembleGraph I F).connectedComponentMk j
      rw [eq_comm, ← ConnectedComponent.mem_supp_iff,
        assembleGraph_connectedComponent_supp hpos I F hconn]
      exact I.mem_parts_colorOf j⟩

private noncomputable def orderedComponentGraphEquiv {P : Type*} (G : SimpleGraph P)
    {k r : ℕ} (Γ : Fin k → P) :
    (Σ Fsub : {Fsub : SimpleGraph (Fin k) //
        Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r},
        (Fin r ≃ Fsub.1.ConnectedComponent)) ≃
      Σ (μ : {μ : Fin r → ℕ // (∀ m, 1 ≤ μ m) ∧ ∑ m, μ m = k})
        (I : OrderedTuplePartition k r μ.1),
        (m : Fin r) → {F : SimpleGraph (Fin (μ.1 m)) //
            F ≤ incompGraph G (Γ ∘ I.sortedPartElem m) ∧ F.Connected} where
  toFun p :=
    ⟨(orderedComponentPartition p.2).1, (orderedComponentPartition p.2).2,
      orderedComponentBlocks p.1.2.1 p.2⟩
  invFun q :=
    ⟨⟨assembleGraph q.2.1 (fun m ↦ (q.2.2 m).1), fun i j ⟨m, hi, hj, hab⟩ ↦ by
        have hadj := (q.2.2 m).2.1 hab
        simp only [incompGraph_adj, Function.comp_apply] at hadj ⊢
        rw [sortedPartElem_symm_partOrderIso q.2.1 hi,
          sortedPartElem_symm_partOrderIso q.2.1 hj] at hadj
        exact ⟨fun heq ↦ hadj.1 (by subst heq; rfl), hadj.2⟩,
      assembleGraph_card_connectedComponent q.1.2.1 q.2.1 _ fun m ↦ (q.2.2 m).2.2⟩,
      orderedComponentInvEquiv q.1.2.1 q.2.1 _ fun m ↦ (q.2.2 m).2.2⟩
  left_inv p := by
    rcases p with ⟨⟨Fsub, hle, hcard⟩, cMap⟩
    let res := orderedComponentPartition cMap
    let Fblocks := orderedComponentBlocks hle cMap
    have hF : assembleGraph res.2 (fun m ↦ (Fblocks m).1) = Fsub := by
      ext i j
      refine ⟨fun ⟨m, hi, hj, hadj⟩ ↦ ?_, fun hadj ↦ ?_⟩
      · change Fsub.Adj (res.2.sortedPartElem m ((res.2.partOrderIso m).symm ⟨i, hi⟩))
          (res.2.sortedPartElem m ((res.2.partOrderIso m).symm ⟨j, hj⟩)) at hadj
        rwa [sortedPartElem_symm_partOrderIso _ hi,
          sortedPartElem_symm_partOrderIso _ hj] at hadj
      · obtain ⟨m, hm⟩ := cMap.surjective (Fsub.connectedComponentMk i)
        have hi : i ∈ res.2.parts m := (mem_orderedComponentPartition_parts cMap m i).mpr hm.symm
        have hj : j ∈ res.2.parts m := (mem_orderedComponentPartition_parts cMap m j).mpr
          ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hm.symm)
        refine ⟨m, hi, hj, ?_⟩
        change Fsub.Adj (res.2.sortedPartElem m ((res.2.partOrderIso m).symm ⟨i, hi⟩))
          (res.2.sortedPartElem m ((res.2.partOrderIso m).symm ⟨j, hj⟩))
        rwa [sortedPartElem_symm_partOrderIso _ hi, sortedPartElem_symm_partOrderIso _ hj]
    have hSigma : ∀ (F₁ F₂ : {Fsub : SimpleGraph (Fin k) //
          Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r}), F₁.1 = F₂.1 →
        ∀ (e₁ : Fin r ≃ F₁.1.ConnectedComponent) (e₂ : Fin r ≃ F₂.1.ConnectedComponent),
        (∀ m v, F₁.1.connectedComponentMk v = e₁ m ↔ F₂.1.connectedComponentMk v = e₂ m) →
        (⟨F₁, e₁⟩ : Σ Fsub : {Fsub : SimpleGraph (Fin k) //
            Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r},
            (Fin r ≃ Fsub.1.ConnectedComponent)) = ⟨F₂, e₂⟩ := by
      rintro ⟨F₁, _, _⟩ ⟨F₂, _, _⟩ hF' e₁ e₂ hcompat
      subst hF'; refine Sigma.ext rfl (heq_of_eq (Equiv.ext fun m ↦ ?_))
      obtain ⟨v, hv⟩ := Quot.exists_rep (e₁ m); have hv' : F₁.connectedComponentMk v = e₁ m := hv
      rw [← hv', (hcompat m v).mp hv']
    refine hSigma _ _ hF _ _ fun m v ↦ ?_
    have hsupp1 : ((assembleGraph res.2 (fun m ↦ (Fblocks m).1)).connectedComponentMk
        (res.2.sortedPartElem m ⟨0, res.1.2.1 m⟩)).supp = (res.2.parts m : Set (Fin k)) :=
      assembleGraph_connectedComponent_supp res.1.2.1 res.2 _ (fun m' ↦ (Fblocks m').2.2) m
    have hv1 : (assembleGraph res.2 (fun m ↦ (Fblocks m).1)).connectedComponentMk v =
        (assembleGraph res.2 (fun m ↦ (Fblocks m).1)).connectedComponentMk
          (res.2.sortedPartElem m ⟨0, res.1.2.1 m⟩) ↔ v ∈ res.2.parts m := by
      rw [← ConnectedComponent.mem_supp_iff, hsupp1, Finset.mem_coe]
    exact hv1.trans (mem_orderedComponentPartition_parts cMap m v)
  right_inv q := by
    rcases q with ⟨⟨μ, hpos, hsum⟩, I, Fblocks⟩
    let Fsub := assembleGraph I (fun m ↦ (Fblocks m).1)
    let cMap := orderedComponentInvEquiv hpos I (fun m ↦ (Fblocks m).1) (fun m ↦ (Fblocks m).2.2)
    let lhs := orderedComponentPartition cMap
    have hparts : ∀ m, lhs.2.parts m = I.parts m := fun m ↦ by
      ext j; rw [mem_orderedComponentPartition_parts]
      change Fsub.connectedComponentMk j =
        Fsub.connectedComponentMk (I.sortedPartElem m ⟨0, hpos m⟩) ↔ j ∈ I.parts m
      rw [← ConnectedComponent.mem_supp_iff,
        assembleGraph_connectedComponent_supp hpos I _ (fun m' ↦ (Fblocks m').2.2) m,
        Finset.mem_coe]
    have hμ : lhs.1 = ⟨μ, hpos, hsum⟩ := by
      apply Subtype.ext; funext m
      change (lhs.2.parts m).card = μ m; rw [hparts m, I.card_parts m]
    have hcast : ∀ (μ₁ μ₂ : {μ : Fin r → ℕ // (∀ m, 1 ≤ μ m) ∧ ∑ m, μ m = k}), μ₁ = μ₂ →
        ∀ (I₁ : OrderedTuplePartition k r μ₁.1) (I₂ : OrderedTuplePartition k r μ₂.1),
        (∀ m, I₁.parts m = I₂.parts m) →
        ∀ (B₁ : (m : Fin r) → {F : SimpleGraph (Fin (μ₁.1 m)) //
            F ≤ incompGraph G (Γ ∘ I₁.sortedPartElem m) ∧ F.Connected})
        (B₂ : (m : Fin r) → {F : SimpleGraph (Fin (μ₂.1 m)) //
            F ≤ incompGraph G (Γ ∘ I₂.sortedPartElem m) ∧ F.Connected}),
        (∀ m, HEq (B₁ m).1 (B₂ m).1) →
        (⟨μ₁, I₁, B₁⟩ : Σ (μ : {μ : Fin r → ℕ // (∀ m, 1 ≤ μ m) ∧ ∑ m, μ m = k})
            (I : OrderedTuplePartition k r μ.1), (m : Fin r) → {F : SimpleGraph (Fin (μ.1 m)) //
                F ≤ incompGraph G (Γ ∘ I.sortedPartElem m) ∧ F.Connected}) =
          ⟨μ₂, I₂, B₂⟩ := by
      rintro μ₁ μ₂ rfl I₁ I₂ hI' B₁ B₂ hB'
      have hIeq : I₁ = I₂ := OrderedTuplePartition.ext (funext hI')
      subst hIeq; have hBeq : B₁ = B₂ := funext fun m ↦ Subtype.ext (eq_of_heq (hB' m))
      subst hBeq; rfl
    refine hcast _ _ hμ _ _ hparts _ _ fun m ↦ ?_
    have hμm : lhs.1.1 m = μ m := congr_fun (congr_arg Subtype.val hμ) m
    have hsorted : ∀ a : Fin (lhs.1.1 m),
        lhs.2.sortedPartElem m a = I.sortedPartElem m (a.cast hμm) := fun a ↦ by
      have huniq := Finset.orderEmbOfFin_unique (lhs.2.card_parts m)
        (fun b ↦ hparts m ▸ I.sortedPartElem_mem_parts m (b.cast hμm))
        (fun _ _ h12 ↦ I.sortedPartElem_strictMono m h12)
      rw [lhs.2.sortedPartElem_def]
      exact (congr_fun huniq a).symm
    have hheq : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (G₁ : SimpleGraph (Fin n₁))
        (G₂ : SimpleGraph (Fin n₂)),
        (∀ a b : Fin n₁, G₁.Adj a b ↔ G₂.Adj (a.cast hn) (b.cast hn)) → HEq G₁ G₂ := by
      rintro n₁ _ rfl G₁ G₂ hadj; refine heq_of_eq ?_; ext a b; exact hadj a b
    refine hheq hμm _ _ fun a b ↦ ?_
    change Fsub.Adj (lhs.2.sortedPartElem m a) (lhs.2.sortedPartElem m b) ↔
      (Fblocks m).1.Adj (a.cast hμm) (b.cast hμm)
    rw [hsorted a, hsorted b]; exact assembleGraph_adj_parts I (fun m' ↦ (Fblocks m').1) m _ _

private lemma sum_neg_one_pow_ncard_edgeSet_of_componentCount {P : Type*} (G : SimpleGraph P)
    {k r : ℕ} (Γ : Fin k → P) :
    (r ! : ℝ) * ∑ Fsub ∈ @Finset.filter _ (fun Fsub : SimpleGraph (Fin k) ↦
          Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r)
        (Classical.decPred _) Finset.univ, (-1 : ℝ) ^ Fsub.edgeSet.ncard =
      ∑ μ : {μ : Fin r → Fin (k + 1) // (∀ m, 1 ≤ (μ m).1) ∧ ∑ m, (μ m).1 = k},
        ∑ I : OrderedTuplePartition k r (fun m ↦ (μ.1 m).1),
          ∏ m : Fin r, (ursellSum (incompGraph G (Γ ∘ I.sortedPartElem m)) : ℝ) := by
  classical
  let eDom : (Σ (μ : {μ : Fin r → ℕ // (∀ m, 1 ≤ μ m) ∧ ∑ m, μ m = k})
        (I : OrderedTuplePartition k r μ.1), (m : Fin r) → {F : SimpleGraph (Fin (μ.1 m)) //
            F ≤ incompGraph G (Γ ∘ I.sortedPartElem m) ∧ F.Connected}) ≃
      (Σ (μ : {μ : Fin r → Fin (k + 1) // (∀ m, 1 ≤ (μ m).1) ∧ ∑ m, (μ m).1 = k})
        (I : OrderedTuplePartition k r (fun m ↦ (μ.1 m).1)), (m : Fin r) →
          {F : SimpleGraph (Fin (μ.1 m).1) //
            F ≤ incompGraph G (Γ ∘ I.sortedPartElem m) ∧ F.Connected}) :=
    { toFun := fun ⟨⟨μ, h1, h2⟩, I, F⟩ ↦ ⟨⟨fun m ↦ ⟨μ m, Nat.lt_succ_of_le (h2 ▸
        Finset.single_le_sum (f := μ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m))⟩,
        h1, h2⟩, I, F⟩
      invFun := fun ⟨⟨μ, h1, h2⟩, I, F⟩ ↦ ⟨⟨fun m ↦ (μ m).1, h1, h2⟩, I, F⟩
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨⟨_, _, _⟩, _, _⟩ ↦ rfl }
  let eTot := (orderedComponentGraphEquiv G Γ).trans eDom
  let _instF : ∀ Fsub : SimpleGraph (Fin k), Fintype Fsub.ConnectedComponent := fun _ ↦
    Fintype.ofFinite _
  let s := @Finset.filter _ (fun Fsub : SimpleGraph (Fin k) ↦
      Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r)
    (Classical.decPred _) Finset.univ
  have hs_mem : ∀ Fsub : SimpleGraph (Fin k),
      Fsub ∈ s ↔ Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r := fun Fsub ↦ by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  have hL : (r ! : ℝ) * ∑ Fsub ∈ s, (-1 : ℝ) ^ Fsub.edgeSet.ncard =
      ∑ p : (Σ Fsub : {Fsub : SimpleGraph (Fin k) //
          Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r},
          (Fin r ≃ Fsub.1.ConnectedComponent)), (-1 : ℝ) ^ p.1.1.edgeSet.ncard := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ Fsub : {Fsub : SimpleGraph (Fin k) //
          Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r},
        (∑ _e : Fin r ≃ Fsub.1.ConnectedComponent, (-1 : ℝ) ^ Fsub.1.edgeSet.ncard) =
          (r ! : ℝ) * (-1 : ℝ) ^ Fsub.1.edgeSet.ncard := fun Fsub ↦ by
      let eC : Fsub.1.ConnectedComponent ≃ Fin r :=
        Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Fsub.2.2])
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin r)) eC),
        Fintype.card_perm, Fintype.card_fin]
    simp_rw [hinner, ← Finset.mul_sum]; congr 1; rw [← Finset.sum_coe_sort s]
    exact Finset.sum_bij (fun Fsub _ ↦ ⟨Fsub.1, (hs_mem Fsub.1).mp Fsub.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : {Fsub : SimpleGraph (Fin k) //
        Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r} ↦ x.1) h))
      (fun Fsub _ ↦ ⟨⟨Fsub.1, (hs_mem Fsub.1).mpr Fsub.2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  change (r ! : ℝ) * ∑ Fsub ∈ s, (-1 : ℝ) ^ Fsub.edgeSet.ncard = _
  rw [hL, Fintype.sum_equiv eTot (fun p ↦ (-1 : ℝ) ^ p.1.1.edgeSet.ncard)
    (fun q ↦ ∏ m : Fin r, (-1 : ℝ) ^ (q.2.2 m).1.edgeSet.ncard) ?_]
  · simp only [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
    refine (Fintype.prod_sum (fun m (F : {F : SimpleGraph (Fin (μ.1 m).1) //
        F ≤ incompGraph G (Γ ∘ I.sortedPartElem m) ∧ F.Connected}) ↦
        (-1 : ℝ) ^ F.1.edgeSet.ncard)).symm.trans (Finset.prod_congr rfl fun m _ ↦ ?_)
    rw [ursellSum_def]; push_cast
    let H := incompGraph G (Γ ∘ I.sortedPartElem m)
    rw [← Finset.sum_coe_sort (connectedSpanningSubgraphs H)]
    exact Finset.sum_bij (fun F _ ↦ (⟨F.1, mem_connectedSpanningSubgraphs.mpr F.2⟩ :
        connectedSpanningSubgraphs H)) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : connectedSpanningSubgraphs H ↦ x.1) h))
      (fun F _ ↦ ⟨⟨F.1, mem_connectedSpanningSubgraphs.mp F.2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  · intro p
    have heq : p.1.1 = (eTot.symm (eTot p)).1.1 :=
      congrArg (fun x ↦ x.1.1) (eTot.symm_apply_apply p).symm
    rw [heq]; rcases eTot p with ⟨⟨μ, h1, h2⟩, I, Fblocks⟩
    have hF1 : (eTot.symm ⟨⟨μ, h1, h2⟩, I, Fblocks⟩).1.1 =
        assembleGraph I (fun m ↦ (Fblocks m).1) := rfl
    rw [hF1, assembleGraph_ncard_edgeSet, ← Finset.prod_pow_eq_pow_sum]

private lemma prod_orderedTuplePartition_eq_prod {k r : ℕ} {μ : Fin r → ℕ}
    (I : OrderedTuplePartition k r μ) (f : Fin k → ℝ) :
    (∏ i : Fin k, f i) = ∏ m : Fin r, ∏ a : Fin (μ m), f (I.sortedPartElem m a) := by
  have heq : (Finset.univ : Finset (Fin k)) = Finset.univ.biUnion I.parts := I.biUnion_eq_univ.symm
  rw [heq, Finset.prod_biUnion (fun _ _ _ _ h ↦ I.pairwiseDisjoint h)]
  refine Finset.prod_congr rfl fun m _ ↦ ?_; symm
  exact Finset.prod_bij (fun a _ ↦ I.sortedPartElem m a)
    (fun a _ ↦ I.sortedPartElem_mem_parts m a) (fun _ _ _ _ h ↦ I.sortedPartElem_injective m h)
    (fun i hi ↦ ⟨(I.partOrderIso m).symm ⟨i, hi⟩, Finset.mem_univ _,
      sortedPartElem_symm_partOrderIso I hi⟩) (fun _ _ ↦ rfl)

private lemma tupleConcatEquiv_sum {P : Type*} [Fintype P] {k r : ℕ}
    (μ : Fin r → ℕ) (I : OrderedTuplePartition k r μ)
    (f : ((m : Fin r) → (Fin (μ m) → P)) → ℝ) :
    (∑ Γ : Fin k → P, f (fun m a ↦ Γ (I.sortedPartElem m a))) =
      ∑ Δ : (m : Fin r) → (Fin (μ m) → P), f Δ := by
  let e : (Fin k → P) ≃ ((m : Fin r) → (Fin (μ m) → P)) :=
    { toFun := fun Γ m a ↦ Γ (I.sortedPartElem m a)
      invFun := fun Δ j ↦
        Δ (I.colorOf j) ((I.partOrderIso (I.colorOf j)).symm ⟨j, I.mem_parts_colorOf j⟩)
      left_inv := fun Γ ↦ by funext j; simp [sortedPartElem_symm_partOrderIso]
      right_inv := fun Δ ↦ by
        funext m a; dsimp only
        have hinv : ∀ {m₁ m₂ : Fin r} (hm : m₁ = m₂) (j : Fin k) (hj : j ∈ I.parts m₁),
            Δ m₁ ((I.partOrderIso m₁).symm ⟨j, hj⟩) =
              Δ m₂ ((I.partOrderIso m₂).symm ⟨j, hm ▸ hj⟩) := by rintro m₁ _ rfl j hj; rfl
        rw [hinv (I.colorOf_sortedPartElem m a) (I.sortedPartElem m a) (I.mem_parts_colorOf _),
          symm_partOrderIso_sortedPartElem] }
  exact Fintype.sum_equiv e _ f fun _ ↦ rfl

private lemma mayer_component_inner_eq {P : Type*} (G : SimpleGraph P)
    (w : P → ℝ) {k r : ℕ} (Γ : Fin k → P) :
    (1 / (k ! : ℝ)) * ((∏ i : Fin k, w (Γ i)) *
        ∑ Fsub ∈ @Finset.filter _ (fun Fsub : SimpleGraph (Fin k) ↦
              Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r)
            (Classical.decPred _) Finset.univ, (-1 : ℝ) ^ Fsub.edgeSet.ncard) =
      (1 / (r ! : ℝ)) * ((1 / (k ! : ℝ)) *
        ∑ μ : {μ : Fin r → Fin (k + 1) // (∀ m, 1 ≤ (μ m).1) ∧ ∑ m, (μ m).1 = k},
          ∑ I : OrderedTuplePartition k r (fun m ↦ (μ.1 m).1),
            ∏ m : Fin r, (ursellSum (incompGraph G (Γ ∘ I.sortedPartElem m)) : ℝ) *
              ∏ a : Fin (μ.1 m).1, w (Γ (I.sortedPartElem m a))) := by
  have hr_fact : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hmul : (∑ Fsub ∈ @Finset.filter _ (fun Fsub : SimpleGraph (Fin k) ↦
          Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r)
        (Classical.decPred _) Finset.univ, (-1 : ℝ) ^ Fsub.edgeSet.ncard) =
      (1 / (r ! : ℝ)) * ((r ! : ℝ) * ∑ Fsub ∈ @Finset.filter _ (fun Fsub : SimpleGraph (Fin k) ↦
            Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r)
          (Classical.decPred _) Finset.univ, (-1 : ℝ) ^ Fsub.edgeSet.ncard) := by field_simp
  rw [hmul, sum_neg_one_pow_ncard_edgeSet_of_componentCount]
  have hprod_sum : (∏ i : Fin k, w (Γ i)) *
        ∑ μ : {μ : Fin r → Fin (k + 1) // (∀ m, 1 ≤ (μ m).1) ∧ ∑ m, (μ m).1 = k},
          ∑ I : OrderedTuplePartition k r (fun m ↦ (μ.1 m).1),
            ∏ m : Fin r, (ursellSum (incompGraph G (Γ ∘ I.sortedPartElem m)) : ℝ) =
        ∑ μ : {μ : Fin r → Fin (k + 1) // (∀ m, 1 ≤ (μ m).1) ∧ ∑ m, (μ m).1 = k},
          ∑ I : OrderedTuplePartition k r (fun m ↦ (μ.1 m).1),
            ∏ m : Fin r, (ursellSum (incompGraph G (Γ ∘ I.sortedPartElem m)) : ℝ) *
              ∏ a : Fin (μ.1 m).1, w (Γ (I.sortedPartElem m a)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [prod_orderedTuplePartition_eq_prod I (fun i ↦ w (Γ i)), mul_comm, ← Finset.prod_mul_distrib]
  rw [← hprod_sum]; ring

private lemma mayer_component_sum_mu_eq {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w : P → ℝ) (k r : ℕ) :
    (1 / (k ! : ℝ)) *
      (∑ μ : {μ : Fin r → Fin (k + 1) // (∀ m, 1 ≤ (μ m).1) ∧ ∑ m, (μ m).1 = k},
        ∑ Γ : Fin k → P, ∑ I : OrderedTuplePartition k r (fun m ↦ (μ.1 m).1),
          ∏ m : Fin r, (ursellSum (incompGraph G (Γ ∘ I.sortedPartElem m)) : ℝ) *
            ∏ a : Fin (μ.1 m).1, w (Γ (I.sortedPartElem m a))) =
      ∑ᶠ Γs ∈ {Γs : Fin r → PolymerCluster G | ∑ m : Fin r, (Γs m).length = k},
        ∏ m : Fin r, clusterWeight G w (Γs m) := by
  classical
  have hk_fact : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsum_I :
      (∑ μ : {μ : Fin r → Fin (k + 1) // (∀ m, 1 ≤ (μ m).1) ∧ ∑ m, (μ m).1 = k},
        ∑ Γ : Fin k → P, ∑ I : OrderedTuplePartition k r (fun m ↦ (μ.1 m).1),
          ∏ m : Fin r, (ursellSum (incompGraph G (Γ ∘ I.sortedPartElem m)) : ℝ) *
            ∏ a : Fin (μ.1 m).1, w (Γ (I.sortedPartElem m a))) =
      ∑ μ : {μ : Fin r → Fin (k + 1) // (∀ m, 1 ≤ (μ m).1) ∧ ∑ m, (μ m).1 = k},
        ((k ! : ℝ) / ∏ m : Fin r, (((μ.1 m).1)! : ℝ)) *
          ∑ Δ : (m : Fin r) → (Fin (μ.1 m).1 → P), ∏ m : Fin r,
            (ursellSum (incompGraph G (Δ m)) : ℝ) * ∏ a : Fin (μ.1 m).1, w (Δ m a) := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [Finset.sum_comm]
    have hconst : ∀ I : OrderedTuplePartition k r (fun m ↦ (μ.1 m).1),
        ∑ Γ : Fin k → P, ∏ m : Fin r,
          (ursellSum (incompGraph G (Γ ∘ I.sortedPartElem m)) : ℝ) *
            ∏ a : Fin (μ.1 m).1, w (Γ (I.sortedPartElem m a)) =
        ∑ Δ : (m : Fin r) → (Fin (μ.1 m).1 → P), ∏ m : Fin r,
          (ursellSum (incompGraph G (Δ m)) : ℝ) * ∏ a : Fin (μ.1 m).1, w (Δ m a) :=
      fun I ↦ tupleConcatEquiv_sum (fun m ↦ (μ.1 m).1) I (fun Δ ↦ ∏ m : Fin r,
        (ursellSum (incompGraph G (Δ m)) : ℝ) * ∏ a : Fin (μ.1 m).1, w (Δ m a))
    simp_rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      OrderedTuplePartition.card_orderedTuplePartition μ.2.2]
    congr 1
    have hspec := Nat.multinomial_spec Finset.univ (fun m ↦ (μ.1 m).1); rw [μ.2.2] at hspec
    have hprod_ne : (∏ m : Fin r, (((μ.1 m).1)! : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hspecR : (∏ m : Fin r, (((μ.1 m).1)! : ℝ)) *
        ((Nat.multinomial Finset.univ (fun m ↦ (μ.1 m).1) : ℕ) : ℝ) = (k ! : ℝ) := by
      exact_mod_cast hspec
    exact (eq_div_iff hprod_ne).mpr (by linarith)
  rw [hsum_I, Finset.mul_sum]
  have hfactor : ∀ μ : {μ : Fin r → Fin (k + 1) // (∀ m, 1 ≤ (μ m).1) ∧ ∑ m, (μ m).1 = k},
      (1 / (k ! : ℝ)) * (((k ! : ℝ) / ∏ m : Fin r, (((μ.1 m).1)! : ℝ)) *
        ∑ Δ : (m : Fin r) → (Fin (μ.1 m).1 → P), ∏ m : Fin r,
          (ursellSum (incompGraph G (Δ m)) : ℝ) * ∏ a : Fin (μ.1 m).1, w (Δ m a)) =
        ∑ Δ : (m : Fin r) → (Fin (μ.1 m).1 → P), ∏ m : Fin r, tupleClusterWeight G w (Δ m) := by
    intro μ
    have hprod_ne : (∏ m : Fin r, (((μ.1 m).1)! : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdiv : (1 / (k ! : ℝ)) * ((k ! : ℝ) / ∏ m : Fin r, (((μ.1 m).1)! : ℝ)) =
        1 / ∏ m : Fin r, (((μ.1 m).1)! : ℝ) := by field_simp
    rw [← mul_assoc, hdiv, Finset.mul_sum]; refine Finset.sum_congr rfl fun Δ _ ↦ ?_
    have hinv : (1 / ∏ m : Fin r, (((μ.1 m).1)! : ℝ)) =
        ∏ m : Fin r, (1 / (((μ.1 m).1)! : ℝ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hinv, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [tupleClusterWeight_def, ursell_def, Fintype.card_fin]; ring
  simp_rw [hfactor]
  let fiber := {Γs : Fin r → PolymerCluster G | ∑ m : Fin r, (Γs m).length = k}
  have hfin : fiber.Finite := finite_pi_polymerCluster_sum_length_eq G r k
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hvanish :
      (∑ μ : {μ : Fin r → Fin (k + 1) // (∀ m, 1 ≤ (μ m).1) ∧ ∑ m, (μ m).1 = k},
        ∑ Δ : (m : Fin r) → (Fin (μ.1 m).1 → P), ∏ m : Fin r, tupleClusterWeight G w (Δ m)) =
      ∑ μ : {μ : Fin r → Fin (k + 1) // (∀ m, 1 ≤ (μ m).1) ∧ ∑ m, (μ m).1 = k},
        ∑ Δ ∈ Finset.univ.filter (fun Δ : (m : Fin r) → (Fin (μ.1 m).1 → P) ↦
          ∀ m, IsPolymerCluster G (Δ m)), ∏ m : Fin r, tupleClusterWeight G w (Δ m) := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Δ _ ↦ ?_
    by_cases hclust : ∀ m, IsPolymerCluster G (Δ m)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hclust h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hclust]
      push Not at hclust; obtain ⟨m, hm⟩ := hclust
      rw [Finset.prod_eq_zero (Finset.mem_univ m)
        (tupleClusterWeight_eq_zero_of_not_isPolymerCluster G w hm)]
  rw [hvanish]
  let SigmaDom := Σ μ : {μ : Fin r → Fin (k + 1) // (∀ m, 1 ≤ (μ m).1) ∧ ∑ m, (μ m).1 = k},
    {Δ : (m : Fin r) → (Fin (μ.1 m).1 → P) // ∀ m, IsPolymerCluster G (Δ m)}
  have hLHS :
      (∑ μ : {μ : Fin r → Fin (k + 1) // (∀ m, 1 ≤ (μ m).1) ∧ ∑ m, (μ m).1 = k},
        ∑ Δ ∈ Finset.univ.filter (fun Δ : (m : Fin r) → (Fin (μ.1 m).1 → P) ↦
          ∀ m, IsPolymerCluster G (Δ m)), ∏ m : Fin r, tupleClusterWeight G w (Δ m)) =
      ∑ x : SigmaDom, ∏ m : Fin r, tupleClusterWeight G w (x.2.1 m) := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Finset.sum_coe_sort (Finset.univ.filter _)]
    exact Finset.sum_bij (fun Δ _ ↦ ⟨Δ.1, (Finset.mem_filter.mp Δ.2).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : {Δ : (m : Fin r) → (Fin (μ.1 m).1 → P) //
        ∀ m, IsPolymerCluster G (Δ m)} ↦ x.1) h))
      (fun Δ _ ↦ ⟨⟨Δ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Δ.2⟩⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hLHS, ← Finset.sum_coe_sort hfin.toFinset]
  let eFib : SigmaDom ≃ hfin.toFinset :=
    { toFun := fun ⟨μ, Δ, hΔ⟩ ↦
        ⟨fun m ↦ ⟨(μ.1 m).1, ⟨Δ m, hΔ m⟩⟩, hfin.mem_toFinset.mpr μ.2.2⟩
      invFun := fun ⟨Γs, hΓs⟩ ↦
        let hsum_eq : ∑ m : Fin r, (Γs m).length = k := hfin.mem_toFinset.mp hΓs
        let μ : {μ : Fin r → Fin (k + 1) // (∀ m, 1 ≤ (μ m).1) ∧ ∑ m, (μ m).1 = k} :=
          ⟨fun m ↦ ⟨(Γs m).length, Nat.lt_succ_of_le (hsum_eq ▸ Finset.single_le_sum
            (f := fun m ↦ (Γs m).length) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m))⟩,
            fun m ↦ (Γs m).one_le_length, hsum_eq⟩
        ⟨μ, ⟨fun m ↦ (Γs m).tuple, fun m ↦ (Γs m).isCluster⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨Γs, _⟩ ↦ Subtype.ext (funext fun m ↦ by rcases Γs m with ⟨_, _, _⟩; rfl) }
  exact Fintype.sum_equiv eFib _ _ fun _ ↦ rfl

/-- Connected-component factorization of the `k`-tuple Mayer sum (`k ≥ 1`):
`(1 / k!) ∑_{Γ : Fin k → P} (∏ w(Γ_i)) ∑_{H ≤ H_Γ} (-1)^{|E(H)|}` equals
`∑_{r = 1}^k (1 / r!) ∑'_{Γ_1, …, Γ_r ∈ 𝒞_G, ∑ |Γ_m| = k} ∏_{m=1}^r w(Γ_m)`. -/
theorem component_factorization_sum_eq_mayer {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w : P → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (1 / (k ! : ℝ)) * ∑ Γ : Fin k → P, (∏ i : Fin k, w (Γ i)) *
        (∑ H ∈ @Finset.filter _ (fun H : SimpleGraph (Fin k) ↦ H ≤ incompGraph G Γ)
            (Classical.decPred _) Finset.univ, (-1 : ℝ) ^ H.edgeSet.ncard) =
      ∑ r ∈ Finset.Icc 1 k, (1 / (r ! : ℝ)) *
        ∑ᶠ Γs ∈ {Γs : Fin r → PolymerCluster G | ∑ m : Fin r, (Γs m).length = k},
          ∏ m : Fin r, clusterWeight G w (Γs m) := by
  classical
  have hcard_le : ∀ Fsub : SimpleGraph (Fin k),
      Nat.card Fsub.ConnectedComponent ∈ Finset.Icc 1 k := fun Fsub ↦ by
    have hnonempty : Nonempty Fsub.ConnectedComponent := ⟨Fsub.connectedComponentMk ⟨0, hk⟩⟩
    have hle : Nat.card Fsub.ConnectedComponent ≤ Nat.card (Fin k) :=
      Nat.card_le_card_of_surjective Fsub.connectedComponentMk Quot.exists_rep
    rw [Nat.card_fin] at hle; exact Finset.mem_Icc.mpr ⟨Nat.card_pos, hle⟩
  have hfib : ∀ Γ : Fin k → P,
      (∑ H ∈ @Finset.filter _ (fun H : SimpleGraph (Fin k) ↦ H ≤ incompGraph G Γ)
          (Classical.decPred _) Finset.univ, (-1 : ℝ) ^ H.edgeSet.ncard) =
        ∑ r ∈ Finset.Icc 1 k, ∑ Fsub ∈ @Finset.filter _
            (fun Fsub : SimpleGraph (Fin k) ↦
              Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r)
            (Classical.decPred _) Finset.univ, (-1 : ℝ) ^ Fsub.edgeSet.ncard := fun Γ ↦ by
    let s := @Finset.filter _ (fun H : SimpleGraph (Fin k) ↦ H ≤ incompGraph G Γ)
      (Classical.decPred _) Finset.univ
    have hs := (Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.Icc 1 k)
      (g := fun H : SimpleGraph (Fin k) ↦ Nat.card H.ConnectedComponent)
      (fun H _ ↦ hcard_le H) (fun H : SimpleGraph (Fin k) ↦ (-1 : ℝ) ^ H.edgeSet.ncard)).symm
    refine hs.trans (Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext H; simp [s, and_comm]
  simp_rw [hfib, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hL1 :
      (∑ Γ : Fin k → P, ∑ Fsub ∈ @Finset.filter _
          (fun Fsub : SimpleGraph (Fin k) ↦
            Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r)
          (Classical.decPred _) Finset.univ,
          (1 / (k ! : ℝ)) * ((∏ i : Fin k, w (Γ i)) * (-1 : ℝ) ^ Fsub.edgeSet.ncard)) =
        ∑ Γ : Fin k → P, (1 / (k ! : ℝ)) * ((∏ i : Fin k, w (Γ i)) *
          ∑ Fsub ∈ @Finset.filter _
              (fun Fsub : SimpleGraph (Fin k) ↦
                Fsub ≤ incompGraph G Γ ∧ Nat.card Fsub.ConnectedComponent = r)
              (Classical.decPred _) Finset.univ, (-1 : ℝ) ^ Fsub.edgeSet.ncard) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.mul_sum]
  rw [hL1]; simp_rw [mayer_component_inner_eq, ← Finset.mul_sum]
  rw [Finset.sum_comm, mayer_component_sum_mu_eq]

/-- Connected-component factorization of the full polymer partition function:
`Ξ_{G, w} = 1 + ∑_{k=1}^{|P|} ∑_{r=1}^k (1/r!) ∑'_{Γs : Fin r → 𝒞_G, ∑ |Γ_m| = k} ∏_m w(Γ_m)`. -/
theorem component_factorization_sum_eq_indep {P : Type*} [Fintype P] (G : SimpleGraph P)
    (w : P → ℝ) :
    polymerPartitionFun G w =
      1 + ∑ k ∈ Finset.Icc 1 (Fintype.card P),
        ∑ r ∈ Finset.Icc 1 k, (1 / (r ! : ℝ)) *
          ∑ᶠ Γs ∈ {Γs : Fin r → PolymerCluster G | ∑ m : Fin r, (Γs m).length = k},
            ∏ m : Fin r, clusterWeight G w (Γs m) := by
  rw [polymerPartitionFun_eq_one_add_sum_mayer]
  congr 1; exact Finset.sum_congr rfl fun k hk ↦
    component_factorization_sum_eq_mayer G w (Finset.mem_Icc.mp hk).1

end ComponentFactorization

end PaperLib.SimpleGraph
