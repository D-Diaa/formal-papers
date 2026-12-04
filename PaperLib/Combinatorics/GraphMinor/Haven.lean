module

public import PaperLib.Combinatorics.GraphMinor.SeymourThomasDuality
public import PaperLib.Combinatorics.ElectricalNetwork.Platonic

import PaperLib.Combinatorics.GraphMinor.ThomassenMenger
import PaperLib.Combinatorics.SimpleGraph.TreeGluing

/-!
# Havens, Strong Bramble–Treewidth Duality, and the Octahedron Graph

This module develops Seymour–Thomas havens, the Bellenbaum–Diestel proof of strong
bramble–treewidth duality, the Seymour–Thomas haven characterization of treewidth, and the exact
bramble number and treewidth of the regular octahedron graph under standard Lean axioms:

1. **Havens (`SimpleGraph.IsHavenOfOrder`, `SimpleGraph.HasHavenOfOrder`)**: order-$k$ havens on
   arbitrary (finite or infinite) simple graphs formulated with extended cardinality
   `X.encard < k`, finite-graph `Set.ncard` equivalence, component connectedness and disjointness
   accessors, order monotonicity, minor lifting, and isomorphism invariance.
2. **Bramble-to-haven construction and tree-orientation lower bound**: every bramble `ℬ` on a
   finite graph induces a haven of order `brambleOrder ℬ`
   (`SimpleGraph.IsBramble.hasHavenOfOrder`), and every haven of order `k` forces
   `k ≤ G.treewidth + 1` via direct orientation of any finite tree decomposition
   (`SimpleGraph.HasHavenOfOrder.le_treewidth_add_one`).
3. **Strong bramble and haven duality**: Bellenbaum and Diestel's Menger-path induction
   (`SimpleGraph.hasTreewidthLe_of_brambleNumber_le`) establishes the exact identity
   `G.treewidth = G.brambleNumber - 1` (`SimpleGraph.treewidth_eq_brambleNumber_sub_one`) and the
   equivalence `G.HasHavenOfOrder (k + 1) ↔ k ≤ G.treewidth`
   (`SimpleGraph.hasHavenOfOrder_succ_iff_le_treewidth`) on every nonempty finite simple graph.
4. **Octahedron bramble number and treewidth**: exact evaluations
   `octahedronGraph.brambleNumber = 5` and `octahedronGraph.treewidth = 4` on the $1$-skeleton of
   the regular octahedron (`K_{2, 2, 2}`).

## Main declarations

* `SimpleGraph.IsHavenOfOrder`, `SimpleGraph.isHavenOfOrder_def`,
  `SimpleGraph.isHavenOfOrder_iff`, `SimpleGraph.isHavenOfOrder_iff_ncard`,
  `SimpleGraph.IsHavenOfOrder.exists_connectedComponent`, `SimpleGraph.IsHavenOfOrder.nonempty`,
  `SimpleGraph.IsHavenOfOrder.subset_compl`, `SimpleGraph.IsHavenOfOrder.disjoint_left`,
  `SimpleGraph.IsHavenOfOrder.connected_induce`, `SimpleGraph.IsHavenOfOrder.anti`,
  `SimpleGraph.IsHavenOfOrder.mono_order`, `SimpleGraph.isHavenOfOrder_zero`
* `SimpleGraph.HasHavenOfOrder`, `SimpleGraph.hasHavenOfOrder_def`,
  `SimpleGraph.hasHavenOfOrder_iff`, `SimpleGraph.hasHavenOfOrder_zero`,
  `SimpleGraph.HasHavenOfOrder.nonempty_vertex`, `SimpleGraph.HasHavenOfOrder.mono`,
  `SimpleGraph.IsMinor.hasHavenOfOrder`, `SimpleGraph.Iso.hasHavenOfOrder_iff`
* `SimpleGraph.IsBramble.hasHavenOfOrder`, `SimpleGraph.HasHavenOfOrder.le_treewidth_add_one`,
  `SimpleGraph.HasHavenOfOrder.sub_one_le_treewidth`
* `SimpleGraph.hasTreewidthLe_of_brambleNumber_le`,
  `SimpleGraph.hasTreewidthLe_iff_brambleNumber_le`,
  `SimpleGraph.hasHavenOfOrder_iff_le_treewidth`,
  `SimpleGraph.hasHavenOfOrder_succ_iff_le_treewidth`
* `SimpleGraph.brambleNumber_octahedronGraph`, `SimpleGraph.treewidth_octahedronGraph`
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph.Bramble (Touches IsBramble IsBrambleCover brambleOrder brambleNumber
  one_le_brambleNumber exists_isBramble_brambleOrder_eq_brambleNumber
  brambleNumber_le_treewidth_add_one)

/-! ### Private walk and induced-component helpers -/

section PrivateHelpers

variable {V W : Type*}

private lemma walk_exists_adj_of_pred {G : SimpleGraph V} {P : V → Prop} {u v : V}
    (p : G.Walk u v) (hu : P u) (hv : ¬ P v) :
    ∃ a b : V, s(a, b) ∈ p.edges ∧ G.Adj a b ∧ P a ∧ ¬ P b := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y _ hadj q ih =>
    by_cases hy : P y
    · obtain ⟨a, b, hab, hadj', ha, hb⟩ := ih hy hv
      exact ⟨a, b, List.mem_cons_of_mem _ hab, hadj', ha, hb⟩
    · exact ⟨x, y, List.mem_cons_self, hadj, hu, hy⟩

private lemma connected_induce_image_supp {G : SimpleGraph V} {S : Set V}
    (C : (G.induce S).ConnectedComponent) :
    (G.induce (Subtype.val '' C.supp)).Connected := by
  classical
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  rw [connected_iff]
  refine ⟨fun ⟨a, x, hx, ha⟩ ⟨b, y, hy, hb⟩ ↦ ?_, ⟨⟨x₀.1, x₀, hx₀, rfl⟩⟩⟩
  subst ha hb
  have hreach : (G.induce S).Reachable x y :=
    ConnectedComponent.exact (((C.mem_supp_iff x).mp hx).trans ((C.mem_supp_iff y).mp hy).symm)
  obtain ⟨p⟩ := hreach
  have hp_mem : ∀ z ∈ (p.map (Embedding.induce S).toHom).support,
      z ∈ Subtype.val '' C.supp := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    refine ⟨w, (C.mem_supp_iff w).mpr ?_, rfl⟩
    exact (ConnectedComponent.sound (p.takeUntil w hw).reachable).symm.trans
      ((C.mem_supp_iff x).mp hx)
  exact ⟨liftWalkInduce (p.map (Embedding.induce S).toHom) hp_mem⟩

private lemma subset_image_supp_of_connected {G : SimpleGraph V} {S A : Set V}
    (hconn : (G.induce A).Preconnected) (hAS : A ⊆ S) {v : V} (hvA : v ∈ A)
    (C : (G.induce S).ConnectedComponent) (hvC : v ∈ Subtype.val '' C.supp) :
    A ⊆ Subtype.val '' C.supp := by
  obtain ⟨x₀, hx₀C, hx₀v⟩ := hvC
  intro a haA
  obtain ⟨p⟩ := hconn ⟨v, hvA⟩ ⟨a, haA⟩
  have hpS : ∀ z ∈ (p.map (Embedding.induce A).toHom).support, z ∈ S := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact hAS w.2
  let q := liftWalkInduce (p.map (Embedding.induce A).toHom) hpS
  have hxeq : (⟨v, hAS hvA⟩ : S) = x₀ := Subtype.ext hx₀v.symm
  refine ⟨⟨a, hAS haA⟩, (C.mem_supp_iff _).mpr ?_, rfl⟩
  exact (ConnectedComponent.sound q.reachable).symm.trans
    (hxeq ▸ (C.mem_supp_iff x₀).mp hx₀C)

private lemma encard_lt_coe_iff_ncard_lt [Finite V] {X : Set V} {k : ℕ} :
    X.encard < (k : ℕ∞) ↔ X.ncard < k := by
  rw [← (Set.toFinite X).cast_ncard_eq, Nat.cast_lt]

private lemma isTree_pathGraph_two : (pathGraph 2).IsTree := by
  have hadj : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩, isAcyclic_pathGraph 2⟩
  fin_cases a <;> fin_cases b
  · exact .refl _
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact .refl _

private lemma preconnected_induce_pathGraph_two (S : Set (Fin 2)) :
    ((pathGraph 2).induce S).Preconnected := by
  rintro ⟨a, _⟩ ⟨b, _⟩
  fin_cases a <;> fin_cases b
  · exact .refl _
  · exact Adj.reachable (by simp [pathGraph_adj] : (pathGraph 2).Adj 0 1)
  · exact Adj.reachable (by simp [pathGraph_adj] : (pathGraph 2).Adj 1 0)
  · exact .refl _

end PrivateHelpers

/-! ### Havens of order `k` -/

section Havens

variable {V W : Type*}

/-- A *haven of order `k`* in a simple graph `G` (`SimpleGraph.IsHavenOfOrder G k φ`) is a map
`φ : Set V → Set V` assigning to every vertex subset `X ⊆ V` of extended cardinality `< k` the
vertex set of a connected component of `G - X` (`G.induce Xᶜ`) such that `φ X₂ ⊆ φ X₁` whenever
`X₁ ⊆ X₂` and `X₂.encard < k`. -/
def IsHavenOfOrder (G : SimpleGraph V) (k : ℕ) (φ : Set V → Set V) : Prop :=
  (∀ X : Set V, X.encard < k →
    ∃ C : (G.induce Xᶜ).ConnectedComponent, φ X = Subtype.val '' C.supp) ∧
  ∀ ⦃X₁ X₂ : Set V⦄, X₁ ⊆ X₂ → X₂.encard < k → φ X₂ ⊆ φ X₁

/-- Definitional expansion of `SimpleGraph.IsHavenOfOrder`. -/
theorem isHavenOfOrder_def (G : SimpleGraph V) (k : ℕ) (φ : Set V → Set V) :
    G.IsHavenOfOrder k φ =
      ((∀ X : Set V, X.encard < k →
        ∃ C : (G.induce Xᶜ).ConnectedComponent, φ X = Subtype.val '' C.supp) ∧
      ∀ ⦃X₁ X₂ : Set V⦄, X₁ ⊆ X₂ → X₂.encard < k → φ X₂ ⊆ φ X₁) :=
  propext Iff.rfl

@[simp, grind =]
theorem isHavenOfOrder_iff {G : SimpleGraph V} {k : ℕ} {φ : Set V → Set V} :
    G.IsHavenOfOrder k φ ↔
      (∀ X : Set V, X.encard < k →
        ∃ C : (G.induce Xᶜ).ConnectedComponent, φ X = Subtype.val '' C.supp) ∧
      ∀ ⦃X₁ X₂ : Set V⦄, X₁ ⊆ X₂ → X₂.encard < k → φ X₂ ⊆ φ X₁ := Iff.rfl

/-- On a finite vertex type `V`, `SimpleGraph.IsHavenOfOrder` is equivalent to the formulation
with `Set.ncard < k`. -/
theorem isHavenOfOrder_iff_ncard [Finite V] {G : SimpleGraph V} {k : ℕ} {φ : Set V → Set V} :
    G.IsHavenOfOrder k φ ↔
      (∀ X : Set V, X.ncard < k →
        ∃ C : (G.induce Xᶜ).ConnectedComponent, φ X = Subtype.val '' C.supp) ∧
      ∀ ⦃X₁ X₂ : Set V⦄, X₁ ⊆ X₂ → X₂.ncard < k → φ X₂ ⊆ φ X₁ := by
  simp only [isHavenOfOrder_iff, encard_lt_coe_iff_ncard_lt]

/-- Every haven of order `k` maps each subset `X` with `X.encard < k` to the vertex support of a
connected component of `G.induce Xᶜ`. -/
theorem IsHavenOfOrder.exists_connectedComponent {G : SimpleGraph V} {k : ℕ}
    {φ : Set V → Set V} (h : G.IsHavenOfOrder k φ) {X : Set V} (hX : X.encard < k) :
    ∃ C : (G.induce Xᶜ).ConnectedComponent, φ X = Subtype.val '' C.supp :=
  h.1 X hX

/-- Every haven value `φ X` on a subset `X` with `X.encard < k` is nonempty. -/
theorem IsHavenOfOrder.nonempty {G : SimpleGraph V} {k : ℕ} {φ : Set V → Set V}
    (h : G.IsHavenOfOrder k φ) {X : Set V} (hX : X.encard < k) : (φ X).Nonempty := by
  obtain ⟨C, hC⟩ := h.exists_connectedComponent hX
  rw [hC]
  exact C.nonempty_supp.image Subtype.val

/-- Every haven value `φ X` on `X` with `X.encard < k` is contained in `Xᶜ`. -/
theorem IsHavenOfOrder.subset_compl {G : SimpleGraph V} {k : ℕ} {φ : Set V → Set V}
    (h : G.IsHavenOfOrder k φ) {X : Set V} (hX : X.encard < k) : φ X ⊆ Xᶜ := by
  obtain ⟨C, hC⟩ := h.exists_connectedComponent hX
  rw [hC]
  rintro _ ⟨x, -, rfl⟩
  exact x.2

/-- Every haven value `φ X` on `X` with `X.encard < k` is disjoint from `X`. -/
theorem IsHavenOfOrder.disjoint_left {G : SimpleGraph V} {k : ℕ} {φ : Set V → Set V}
    (h : G.IsHavenOfOrder k φ) {X : Set V} (hX : X.encard < k) : Disjoint X (φ X) :=
  Set.disjoint_left.mpr fun _ hxX hxφ ↦ h.subset_compl hX hxφ hxX

/-- Every haven value `φ X` on `X` with `X.encard < k` induces a connected subgraph of `G`. -/
theorem IsHavenOfOrder.connected_induce {G : SimpleGraph V} {k : ℕ} {φ : Set V → Set V}
    (h : G.IsHavenOfOrder k φ) {X : Set V} (hX : X.encard < k) :
    (G.induce (φ X)).Connected := by
  obtain ⟨C, hC⟩ := h.exists_connectedComponent hX
  rw [hC]
  exact connected_induce_image_supp C

/-- Anti-monotonicity of a haven: if `X₁ ⊆ X₂` and `X₂.encard < k`, then `φ X₂ ⊆ φ X₁`. -/
theorem IsHavenOfOrder.anti {G : SimpleGraph V} {k : ℕ} {φ : Set V → Set V}
    (h : G.IsHavenOfOrder k φ) {X₁ X₂ : Set V} (hsub : X₁ ⊆ X₂) (hX₂ : X₂.encard < k) :
    φ X₂ ⊆ φ X₁ :=
  h.2 hsub hX₂

/-- Order monotonicity: a haven of order `k₂` is also a haven of any order `k₁ ≤ k₂`. -/
theorem IsHavenOfOrder.mono_order {G : SimpleGraph V} {k₁ k₂ : ℕ} {φ : Set V → Set V}
    (hle : k₁ ≤ k₂) (h : G.IsHavenOfOrder k₂ φ) : G.IsHavenOfOrder k₁ φ :=
  ⟨fun X hX ↦ h.1 X (lt_of_lt_of_le hX (Nat.cast_le.mpr hle)),
   fun _ _ hsub hX₂ ↦ h.2 hsub (lt_of_lt_of_le hX₂ (Nat.cast_le.mpr hle))⟩

/-- Every map `φ : Set V → Set V` is vacuously a haven of order `0`. -/
theorem isHavenOfOrder_zero (G : SimpleGraph V) (φ : Set V → Set V) :
    G.IsHavenOfOrder 0 φ :=
  ⟨fun _ h ↦ (not_lt_zero h).elim, fun _ _ _ h ↦ (not_lt_zero h).elim⟩

/-- A simple graph `G` *has a haven of order `k`* (`SimpleGraph.HasHavenOfOrder G k`) if there
exists `φ : Set V → Set V` satisfying `G.IsHavenOfOrder k φ`. -/
def HasHavenOfOrder (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ φ : Set V → Set V, G.IsHavenOfOrder k φ

/-- Definitional expansion of `SimpleGraph.HasHavenOfOrder`. -/
theorem hasHavenOfOrder_def (G : SimpleGraph V) (k : ℕ) :
    G.HasHavenOfOrder k = ∃ φ : Set V → Set V, G.IsHavenOfOrder k φ :=
  propext Iff.rfl

@[simp, grind =]
theorem hasHavenOfOrder_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasHavenOfOrder k ↔ ∃ φ : Set V → Set V, G.IsHavenOfOrder k φ := Iff.rfl

/-- Every simple graph admits a haven of order `0`. -/
theorem hasHavenOfOrder_zero (G : SimpleGraph V) : G.HasHavenOfOrder 0 :=
  ⟨fun _ ↦ ∅, G.isHavenOfOrder_zero _⟩

/-- Any graph admitting a haven of positive order `k ≥ 1` has a nonempty vertex type. -/
theorem HasHavenOfOrder.nonempty_vertex {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : G.HasHavenOfOrder k) : Nonempty V := by
  obtain ⟨φ, hφ⟩ := h
  have hlt : (∅ : Set V).encard < k := by
    simpa using (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)) : (0 : ℕ∞) < k)
  obtain ⟨v, -⟩ := hφ.nonempty hlt
  exact ⟨v⟩

/-- Order monotonicity for `SimpleGraph.HasHavenOfOrder`. -/
theorem HasHavenOfOrder.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : G.HasHavenOfOrder k₂) : G.HasHavenOfOrder k₁ :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ.mono_order hle⟩

/-- Lifting a haven of order `k` along a graph minor: if `IsMinor H G` and `H.HasHavenOfOrder k`,
then `G.HasHavenOfOrder k`. -/
theorem IsMinor.hasHavenOfOrder {H : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
    (hHG : IsMinor H G) (h : H.HasHavenOfOrder k) : G.HasHavenOfOrder k := by
  classical
  obtain ⟨M, hM⟩ := (isMinor_iff H G).mp hHG
  obtain ⟨φ, hφ⟩ := h
  let proj : Set V → Set W := fun X ↦ {w : W | (X ∩ M w).Nonempty}
  have hproj_encard : ∀ X : Set V, (proj X).encard ≤ X.encard := by
    intro X
    let pick : W → V := fun w ↦
      if hw : (X ∩ M w).Nonempty then hw.some else (hM.nonempty w).some
    have hpick {w : W} (hw : (X ∩ M w).Nonempty) : pick w = hw.some := by
      simp only [pick, hw, ↓reduceDIte]
    have hinj : Set.InjOn pick (proj X) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
      by_contra hne
      have h1 : pick w₁ ∈ M w₁ := by rw [hpick hw₁]; exact hw₁.some_mem.2
      have h2 : pick w₁ ∈ M w₂ := by rw [heq, hpick hw₂]; exact hw₂.some_mem.2
      exact Set.disjoint_left.mp (hM.disjoint hne) h1 h2
    have hmaps : Set.MapsTo pick (proj X) X := fun w hw ↦ by
      rw [hpick hw]; exact hw.some_mem.1
    exact hinj.encard_image ▸ Set.encard_mono hmaps.image_subset
  let liftSet : Set V → Set V := fun X ↦ ⋃ w ∈ φ (proj X), M w
  have hlift_sub : ∀ {X : Set V}, X.encard < k → liftSet X ⊆ Xᶜ := by
    intro X hX v hv hxX
    obtain ⟨w, hwφ, hvw⟩ := Set.mem_iUnion₂.mp hv
    exact Set.disjoint_left.mp
      (hφ.disjoint_left (lt_of_le_of_lt (hproj_encard X) hX)) ⟨v, hxX, hvw⟩ hwφ
  have hlift_ne : ∀ {X : Set V}, X.encard < k → (liftSet X).Nonempty := by
    intro X hX
    obtain ⟨w, hw⟩ := hφ.nonempty (lt_of_le_of_lt (hproj_encard X) hX)
    obtain ⟨v, hv⟩ := hM.nonempty w
    exact ⟨v, Set.mem_biUnion hw hv⟩
  let ψ : Set V → Set V := fun X ↦
    if hX : X.encard < k then
      Subtype.val '' ((G.induce Xᶜ).connectedComponentMk
        ⟨(hlift_ne hX).some, hlift_sub hX (hlift_ne hX).some_mem⟩).supp
    else ∅
  refine ⟨ψ, ⟨fun X hX ↦ ⟨_, by simp only [ψ, hX, ↓reduceDIte]; rfl⟩,
    fun X₁ X₂ hsub hX₂ ↦ ?_⟩⟩
  have hX₁ : X₁.encard < k := lt_of_le_of_lt (Set.encard_mono hsub) hX₂
  have hproj_sub : proj X₁ ⊆ proj X₂ := fun w ⟨v, hvX₁, hvw⟩ ↦ ⟨v, hsub hvX₁, hvw⟩
  have hφ_sub : φ (proj X₂) ⊆ φ (proj X₁) :=
    hφ.anti hproj_sub (lt_of_le_of_lt (hproj_encard X₂) hX₂)
  have hlift_mono : liftSet X₂ ⊆ liftSet X₁ :=
    Set.biUnion_mono hφ_sub fun _ _ ↦ Set.Subset.rfl
  let C₁ := (G.induce X₁ᶜ).connectedComponentMk
    ⟨(hlift_ne hX₁).some, hlift_sub hX₁ (hlift_ne hX₁).some_mem⟩
  let C₂ := (G.induce X₂ᶜ).connectedComponentMk
    ⟨(hlift_ne hX₂).some, hlift_sub hX₂ (hlift_ne hX₂).some_mem⟩
  have hψ₁ : ψ X₁ = Subtype.val '' C₁.supp := by simp only [ψ, hX₁, ↓reduceDIte]; rfl
  have hψ₂ : ψ X₂ = Subtype.val '' C₂.supp := by simp only [ψ, hX₂, ↓reduceDIte]; rfl
  rw [hψ₁, hψ₂]
  have hconn₁ : (G.induce (liftSet X₁)).Connected :=
    hM.connected_biUnion (hφ.connected_induce (lt_of_le_of_lt (hproj_encard X₁) hX₁))
  have hL₁_sub : liftSet X₁ ⊆ Subtype.val '' C₁.supp :=
    subset_image_supp_of_connected hconn₁.preconnected (hlift_sub hX₁)
      (hlift_ne hX₁).some_mem C₁ ⟨_, (C₁.mem_supp_iff _).mpr rfl, rfl⟩
  have hv₀_mem : (hlift_ne hX₂).some ∈ Subtype.val '' C₁.supp :=
    hL₁_sub (hlift_mono (hlift_ne hX₂).some_mem)
  exact subset_image_supp_of_connected (connected_induce_image_supp C₂).preconnected
    ((Subtype.coe_image_subset _ _).trans (Set.compl_subset_compl.mpr hsub))
    ⟨_, (C₂.mem_supp_iff _).mpr rfl, rfl⟩ C₁ hv₀_mem

/-- Graph isomorphism invariance of `SimpleGraph.HasHavenOfOrder`. -/
theorem Iso.hasHavenOfOrder_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasHavenOfOrder k ↔ H.HasHavenOfOrder k :=
  ⟨(IsMinor.of_injective_of_adj e.injective fun _ _ h ↦ e.map_rel_iff.mpr h).hasHavenOfOrder,
   (IsMinor.of_injective_of_adj e.symm.injective
     fun _ _ h ↦ e.symm.map_rel_iff.mpr h).hasHavenOfOrder⟩

end Havens

/-! ### Bramble-to-haven construction and direct tree-orientation lower bound -/

section BrambleToHavenAndLowerBound

variable {V I : Type*}

/-- Every bramble `ℬ` in a finite simple graph `G` induces a haven of order `brambleOrder ℬ`. -/
theorem IsBramble.hasHavenOfOrder [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) : G.HasHavenOfOrder (brambleOrder ℬ) := by
  classical
  have hex_disj : ∀ {X : Set V}, X.ncard < brambleOrder ℬ → ∃ B ∈ ℬ, B ⊆ Xᶜ := by
    intro X hX
    by_contra hno
    push Not at hno
    have hcov : IsBrambleCover ℬ X := fun B hB ↦ by
      obtain ⟨v, hvB, hvX⟩ := Set.not_subset.mp (hno B hB)
      exact ⟨v, Set.notMem_compl_iff.mp hvX, hvB⟩
    exact not_le_of_gt hX hcov.brambleOrder_le_ncard
  have hsame_comp : ∀ {X : Set V} {B₁ B₂ : Set V} (h₁ : B₁ ∈ ℬ) (h₂ : B₂ ∈ ℬ)
      (hsub₁ : B₁ ⊆ Xᶜ) (hsub₂ : B₂ ⊆ Xᶜ) {x₁ x₂ : V} (hx₁ : x₁ ∈ B₁) (hx₂ : x₂ ∈ B₂),
      (G.induce Xᶜ).connectedComponentMk ⟨x₁, hsub₁ hx₁⟩ =
        (G.induce Xᶜ).connectedComponentMk ⟨x₂, hsub₂ hx₂⟩ := by
    intro X B₁ B₂ h₁ h₂ hsub₁ hsub₂ x₁ x₂ hx₁ hx₂
    have reach_in : ∀ {B : Set V} (hB : B ∈ ℬ) (hsub : B ⊆ Xᶜ) {u v : V}
        (hu : u ∈ B) (hv : v ∈ B),
        (G.induce Xᶜ).Reachable ⟨u, hsub hu⟩ ⟨v, hsub hv⟩ := by
      intro B hB hsub u v hu hv
      let ι : G.induce B →g G.induce Xᶜ :=
        { toFun := fun z ↦ ⟨z.1, hsub z.2⟩, map_rel' := id }
      exact ((hℬ.connected_of_mem hB).preconnected ⟨u, hu⟩ ⟨v, hv⟩).map ι
    rcases hℬ.touches h₁ h₂ with ⟨z, hz₁, hz₂⟩ | ⟨u, hu₁, v, hv₂, hadj⟩
    · exact ConnectedComponent.sound
        ((reach_in h₁ hsub₁ hx₁ hz₁).trans (reach_in h₂ hsub₂ hz₂ hx₂))
    · have hadj' : (G.induce Xᶜ).Adj ⟨u, hsub₁ hu₁⟩ ⟨v, hsub₂ hv₂⟩ := hadj
      exact ConnectedComponent.sound
        ((reach_in h₁ hsub₁ hx₁ hu₁).trans
          (hadj'.reachable.trans (reach_in h₂ hsub₂ hv₂ hx₂)))
  let φ : Set V → Set V := fun X ↦
    if hX : ∃ B ∈ ℬ, B ⊆ Xᶜ then
      let B₀ := hX.choose
      let hB₀ := hX.choose_spec.1
      let hsub₀ := hX.choose_spec.2
      let v₀ := (hℬ.nonempty_of_mem hB₀).some
      Subtype.val '' ((G.induce Xᶜ).connectedComponentMk
        ⟨v₀, hsub₀ (hℬ.nonempty_of_mem hB₀).some_mem⟩).supp
    else ∅
  refine ⟨φ, isHavenOfOrder_iff_ncard.mpr ⟨fun X hX ↦ ?_, fun X₁ X₂ hsub hX₂ ↦ ?_⟩⟩
  · have hex := hex_disj hX
    exact ⟨_, by simp only [φ, hex, ↓reduceDIte]; rfl⟩
  · obtain ⟨B₀, hB₀, hB₀X₂⟩ := hex_disj hX₂
    have hB₀X₁ : B₀ ⊆ X₁ᶜ := hB₀X₂.trans (Set.compl_subset_compl.mpr hsub)
    obtain ⟨b₀, hb₀⟩ := hℬ.nonempty_of_mem hB₀
    have hex₁ : ∃ B ∈ ℬ, B ⊆ X₁ᶜ := ⟨B₀, hB₀, hB₀X₁⟩
    have hex₂ : ∃ B ∈ ℬ, B ⊆ X₂ᶜ := ⟨B₀, hB₀, hB₀X₂⟩
    let C₁ := (G.induce X₁ᶜ).connectedComponentMk ⟨b₀, hB₀X₁ hb₀⟩
    let C₂ := (G.induce X₂ᶜ).connectedComponentMk ⟨b₀, hB₀X₂ hb₀⟩
    have hφ₁ : φ X₁ = Subtype.val '' C₁.supp := by
      simp only [φ, hex₁, ↓reduceDIte]
      congr 2
      exact hsame_comp hex₁.choose_spec.1 hB₀ hex₁.choose_spec.2 hB₀X₁
        (hℬ.nonempty_of_mem hex₁.choose_spec.1).some_mem hb₀
    have hφ₂ : φ X₂ = Subtype.val '' C₂.supp := by
      simp only [φ, hex₂, ↓reduceDIte]
      congr 2
      exact hsame_comp hex₂.choose_spec.1 hB₀ hex₂.choose_spec.2 hB₀X₂
        (hℬ.nonempty_of_mem hex₂.choose_spec.1).some_mem hb₀
    rw [hφ₁, hφ₂]
    exact subset_image_supp_of_connected
      (connected_induce_image_supp C₂).preconnected
      ((Subtype.coe_image_subset _ _).trans (Set.compl_subset_compl.mpr hsub))
      ⟨_, (C₂.mem_supp_iff _).mpr rfl, rfl⟩ C₁ ⟨_, (C₁.mem_supp_iff _).mpr rfl, rfl⟩

private def walkIter {T : SimpleGraph I} (next : I → I) (hadj : ∀ x, T.Adj x (next x)) :
    (m : ℕ) → (x : I) → T.Walk x (next^[m] x)
  | 0, _ => .nil
  | m + 1, x => .cons (hadj x) (walkIter next hadj m (next x))

private lemma walkIter_length {T : SimpleGraph I} (next : I → I) (hadj : ∀ x, T.Adj x (next x))
    (m : ℕ) (x : I) : (walkIter next hadj m x).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [walkIter, ih]

private lemma walkIter_isPath {T : SimpleGraph I} (hT : T.IsTree) (next : I → I)
    (hadj : ∀ x, T.Adj x (next x)) (hne_two : ∀ x, next (next x) ≠ x) :
    ∀ (m : ℕ) (x : I), (walkIter next hadj m x).IsPath
  | 0, _ => Walk.IsPath.nil
  | 1, x => (Walk.cons_isPath_iff _ _).mpr
      ⟨Walk.IsPath.nil, fun hx ↦ (hadj x).ne (List.mem_singleton.mp hx)⟩
  | m + 2, x => by
      classical
      have hp : (walkIter next hadj (m + 1) (next x)).IsPath :=
        walkIter_isPath hT next hadj hne_two (m + 1) (next x)
      refine (Walk.cons_isPath_iff _ _).mpr ⟨hp, fun hx_mem ↦ ?_⟩
      let y := next x
      let u := next y
      let q₀ := (Walk.cons (hadj y) (walkIter next hadj m u)).takeUntil x hx_mem
      have hq₀_path : q₀.IsPath := hp.takeUntil hx_mem
      have hs_not_in : s(x, y) ∉ q₀.edges := by
        intro hs
        have hsub : q₀.edges ⊆ s(y, u) :: (walkIter next hadj m u).edges :=
          Walk.edges_takeUntil_subset_edges _ hx_mem
        rcases List.mem_cons.mp (hsub hs) with hhead | htail
        · rcases Sym2.eq_iff.mp hhead with ⟨hxy, -⟩ | ⟨hxu, -⟩
          · exact (hadj x).ne hxy
          · exact hne_two x hxu.symm
        · exact ((Walk.cons_isPath_iff _ _).mp hp).2
            (Walk.snd_mem_support_of_mem_edges _ htail)
      have hc : (Walk.cons (hadj x) q₀).IsCycle :=
        { edges_nodup := List.nodup_cons.mpr ⟨hs_not_in, hq₀_path.edges_nodup⟩
          ne_nil := by rintro ⟨⟩
          support_nodup := hq₀_path.support_nodup }
      exact hT.isAcyclic _ hc

private lemma exists_sink_of_isTree_fin {n : ℕ} [Nonempty (Fin n)] {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) {dir : Fin n → Fin n → Prop}
    (hadj : ∀ ⦃s t⦄, dir s t → T.Adj s t)
    (hasym : ∀ ⦃s t⦄, dir s t → ¬ dir t s) :
    ∃ t₀ : Fin n, ∀ s : Fin n, ¬ dir t₀ s := by
  classical
  by_contra hall
  push Not at hall
  let next : Fin n → Fin n := fun t ↦ (hall t).choose
  have hdir : ∀ t : Fin n, dir t (next t) := fun t ↦ (hall t).choose_spec
  have hne_two : ∀ x : Fin n, next (next x) ≠ x := fun x heq ↦ by
    have h2 := hdir (next x)
    rw [heq] at h2
    exact hasym (hdir x) h2
  obtain ⟨t₀⟩ := ‹Nonempty (Fin n)›
  have hpath_n := walkIter_isPath hT next (fun x ↦ hadj (hdir x)) hne_two n t₀
  have hcard := hpath_n.support_nodup.length_le_card
  rw [Walk.length_support, walkIter_length, Fintype.card_fin] at hcard
  omega

private lemma not_both_splitSide_bagFiber {G : SimpleGraph V} {T : SimpleGraph I}
    {W : I → Set V} (hTD : G.IsTreeDecomposition T W) {s t : I} (hadj : T.Adj s t)
    {C : Set V} (hconn : (G.induce C).Connected) (hdisj : Disjoint (W s ∩ W t) C)
    (ht : (bagFiber W C ∩ hTD.isTree.splitSide t s).Nonempty)
    (hs : (bagFiber W C ∩ hTD.isTree.splitSide s t).Nonempty) : False := by
  let hT := hTD.isTree
  let Us : Set V := ⋃ u ∈ hT.splitSide s t, W u
  let Ut : Set V := ⋃ u ∈ hT.splitSide t s, W u
  have hinter : Us ∩ Ut ⊆ W s ∩ W t := by
    rintro z ⟨hzs, hzt⟩
    obtain ⟨u₁, hu₁, hzu₁⟩ := Set.mem_iUnion₂.mp hzs
    obtain ⟨u₂, hu₂, hzu₂⟩ := Set.mem_iUnion₂.mp hzt
    obtain ⟨p⟩ := hTD.preconnected_fiber z ⟨u₁, hzu₁⟩ ⟨u₂, hzu₂⟩
    have hp_not : u₂ ∉ hT.splitSide s t :=
      Set.disjoint_left.mp (hT.disjoint_splitSide hadj).symm hu₂
    obtain ⟨a, b, -, hab, ha_s, hb_not⟩ :=
      walk_exists_adj_of_pred (P := fun x : {u : I | z ∈ W u} ↦ x.1 ∈ hT.splitSide s t)
        p hu₁ hp_not
    have hb_t : b.1 ∈ hT.splitSide t s := by rwa [← hT.compl_splitSide hadj]
    obtain ⟨heq_s, heq_t⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hadj hab ha_s hb_t
    exact ⟨heq_s ▸ a.2, heq_t ▸ b.2⟩
  obtain ⟨u₁, ⟨v₁, hv₁u₁, hv₁C⟩, hu₁s⟩ := hs
  obtain ⟨u₂, ⟨v₂, hv₂u₂, hv₂C⟩, hu₂t⟩ := ht
  have hv₁Us : v₁ ∈ Us := Set.mem_biUnion hu₁s hv₁u₁
  have hv₂Ut : v₂ ∈ Ut := Set.mem_biUnion hu₂t hv₂u₂
  have hv₂_not : v₂ ∉ Us := fun hv₂Us ↦
    Set.disjoint_left.mp hdisj (hinter ⟨hv₂Us, hv₂Ut⟩) hv₂C
  obtain ⟨q⟩ := hconn.preconnected ⟨v₁, hv₁C⟩ ⟨v₂, hv₂C⟩
  obtain ⟨a, b, -, hab, haUs, hb_not⟩ :=
    walk_exists_adj_of_pred (P := fun x : C ↦ x.1 ∈ Us) q hv₁Us hv₂_not
  obtain ⟨u, hau, hbu⟩ := hTD.exists_bag_of_adj hab
  have hu_t : u ∈ hT.splitSide t s := by
    rw [← hT.compl_splitSide hadj]
    exact fun hu_s ↦ hb_not (Set.mem_biUnion hu_s hbu)
  exact Set.disjoint_left.mp hdisj (hinter ⟨haUs, Set.mem_biUnion hu_t hau⟩) a.2

/-- **Haven Lower Bound on Treewidth**: if a finite simple graph `G` admits a haven of order `k`,
then `k ≤ G.treewidth + 1`. -/
theorem HasHavenOfOrder.le_treewidth_add_one [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasHavenOfOrder k) : k ≤ G.treewidth + 1 := by
  by_cases hk : k = 0
  · omega
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
  have : Nonempty V := h.nonempty_vertex hk1
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨n, T, W, hTD, hbags⟩ := G.hasTreewidthLe_treewidth
  by_contra hgt
  have hW_lt : ∀ t : Fin n, (W t).encard < k := fun t ↦
    encard_lt_coe_iff_ncard_lt.mpr (lt_of_le_of_lt (hbags t).2 (by omega))
  obtain ⟨v_any⟩ := ‹Nonempty V›
  obtain ⟨t_any, -⟩ := hTD.exists_mem_of_vertex v_any
  have : Nonempty (Fin n) := ⟨t_any⟩
  let hT := hTD.isTree
  let dir : Fin n → Fin n → Prop := fun s t ↦
    T.Adj s t ∧ (bagFiber W (φ (W s ∩ W t)) ∩ hT.splitSide t s).Nonempty
  have hasym : ∀ ⦃s t : Fin n⦄, dir s t → ¬ dir t s := by
    rintro s t ⟨hadj, ht⟩ ⟨-, hs⟩
    have hlt : (W s ∩ W t).encard < k :=
      lt_of_le_of_lt (Set.encard_mono Set.inter_subset_left) (hW_lt s)
    rw [Set.inter_comm (W t) (W s)] at hs
    exact not_both_splitSide_bagFiber hTD hadj (hφ.connected_induce hlt)
      (hφ.disjoint_left hlt) ht hs
  obtain ⟨t₀, hsink⟩ := exists_sink_of_isTree_fin hT (fun _ _ hd ↦ hd.1) hasym
  obtain ⟨v, hv⟩ := hφ.nonempty (hW_lt t₀)
  have hv_not : v ∉ W t₀ := fun hvW ↦
    Set.disjoint_left.mp (hφ.disjoint_left (hW_lt t₀)) hvW hv
  obtain ⟨u, hvu⟩ := hTD.exists_mem_of_vertex v
  have hut₀ : t₀ ≠ u := fun heq ↦ hv_not (heq ▸ hvu)
  obtain ⟨p, hp⟩ := (hT.connected.preconnected t₀ u).exists_isPath
  cases p with
  | nil => exact hut₀ rfl
  | @cons _ s _ hadj p' =>
    have ht₀_not : t₀ ∉ p'.support := ((Walk.cons_isPath_iff _ _).mp hp).2
    have hu_side : u ∈ hT.splitSide s t₀ := by
      by_contra hu_not
      obtain ⟨a, b, hab_mem, hab, ha_s, hb_not⟩ :=
        walk_exists_adj_of_pred (P := fun x ↦ x ∈ hT.splitSide s t₀) p'
          (hT.self_mem_splitSide s t₀) hu_not
      have hb_t₀ : b ∈ hT.splitSide t₀ s := by rwa [← hT.compl_splitSide hadj.symm]
      obtain ⟨-, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hadj.symm hab ha_s hb_t₀
      exact ht₀_not (Walk.snd_mem_support_of_mem_edges p' hab_mem)
    have hv_inter : v ∈ φ (W t₀ ∩ W s) :=
      hφ.anti Set.inter_subset_left (hW_lt t₀) hv
    exact hsink s ⟨hadj, ⟨u, ⟨v, hvu, hv_inter⟩, hu_side⟩⟩

/-- Subtraction form of the haven lower bound: if `G.HasHavenOfOrder k`, then
`k - 1 ≤ G.treewidth`. -/
theorem HasHavenOfOrder.sub_one_le_treewidth [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasHavenOfOrder k) : k - 1 ≤ G.treewidth :=
  Nat.sub_le_iff_le_add.mpr h.le_treewidth_add_one

end BrambleToHavenAndLowerBound

/-! ### Strong bramble and haven duality -/

section StrongBrambleDuality

variable {V : Type*}

/-- **Bellenbaum–Diestel Strong Bramble Duality**: if `1 ≤ k` and every bramble in a finite
simple graph `G` has hitting order at most `k` (`brambleNumber G ≤ k`), then `G` admits a tree
decomposition of width at most `k - 1` (`G.HasTreewidthLe (k - 1)`). -/
theorem hasTreewidthLe_of_brambleNumber_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (h : brambleNumber G ≤ k) : G.HasTreewidthLe (k - 1) :=
  hasTreewidthLe_of_forall_brambleOrder_le fun _ hℬ ↦
    (hℬ.brambleOrder_le_brambleNumber.trans h).trans (by omega)

/-- Characterization of `G.HasTreewidthLe k` via `brambleNumber G ≤ k + 1` on any nonempty
finite simple graph `G`. -/
theorem hasTreewidthLe_iff_brambleNumber_le [Finite V] [Nonempty V] {G : SimpleGraph V}
    {k : ℕ} : G.HasTreewidthLe k ↔ brambleNumber G ≤ k + 1 := by
  rw [← G.treewidth_le_iff, G.treewidth_eq_brambleNumber_sub_one]
  have hpos := one_le_brambleNumber G
  omega

/-- **Seymour–Thomas Haven Duality**: for every nonempty finite simple graph `G` and `1 ≤ k`, `G`
admits a haven of order `k` if and only if `k - 1 ≤ G.treewidth`. -/
theorem hasHavenOfOrder_iff_le_treewidth [Finite V] [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) : G.HasHavenOfOrder k ↔ k - 1 ≤ G.treewidth := by
  constructor
  · exact HasHavenOfOrder.sub_one_le_treewidth
  · intro hle
    have hbn : k ≤ brambleNumber G := by
      have heq := G.treewidth_eq_brambleNumber_sub_one
      have hpos := one_le_brambleNumber G
      omega
    obtain ⟨ℬ, hℬ, hord⟩ := exists_isBramble_brambleOrder_eq_brambleNumber G
    exact (hord ▸ SimpleGraph.IsBramble.hasHavenOfOrder hℬ).mono hbn

/-- Successor form of Seymour–Thomas haven duality: on any nonempty finite simple graph `G`,
`G.HasHavenOfOrder (k + 1) ↔ k ≤ G.treewidth`. -/
theorem hasHavenOfOrder_succ_iff_le_treewidth [Finite V] [Nonempty V] {G : SimpleGraph V}
    {k : ℕ} : G.HasHavenOfOrder (k + 1) ↔ k ≤ G.treewidth :=
  hasHavenOfOrder_iff_le_treewidth (Nat.succ_pos k)

end StrongBrambleDuality

/-! ### Exact bramble number and treewidth of the regular octahedron graph -/

section OctahedronTreewidth

private lemma octahedron_vertex_touches_pair :
    ∀ w u v : Fin 6, u ≠ v →
      w = u ∨ w = v ∨ octahedronGraph.Adj w u ∨ octahedronGraph.Adj w v := by
  decide

private def octahedronBramble : Set (Set (Fin 6)) :=
  {{(3 : Fin 6)}, {4}, {5}} ∪ {B | ∃ u v : Fin 6, octahedronGraph.Adj u v ∧ B = {u, v}}

private lemma isBramble_octahedronBramble : IsBramble octahedronGraph octahedronBramble := by
  have hconn_single : ∀ w : Fin 6, (octahedronGraph.induce ({w} : Set (Fin 6))).Connected :=
    fun w ↦ (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨w, rfl⟩⟩⟩
  have hconn_pair : ∀ {u v : Fin 6}, octahedronGraph.Adj u v →
      (octahedronGraph.induce ({u, v} : Set (Fin 6))).Connected := by
    intro u v hadj
    rw [connected_iff]
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨u, Set.mem_insert _ _⟩⟩⟩
    have he : (octahedronGraph.induce ({u, v} : Set (Fin 6))).Adj
        ⟨u, Set.mem_insert _ _⟩ ⟨v, Set.mem_insert_of_mem _ rfl⟩ := hadj
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact .refl _
    · exact he.reachable
    · exact he.symm.reachable
    · exact .refl _
  have htouch_single_pair : ∀ (w : Fin 6) {u v : Fin 6}, u ≠ v →
      Touches octahedronGraph {w} {u, v} := by
    intro w u v hne
    rcases octahedron_vertex_touches_pair w u v hne with rfl | rfl | hadj_u | hadj_v
    · exact Or.inl ⟨w, rfl, Set.mem_insert _ _⟩
    · exact Or.inl ⟨w, rfl, Set.mem_insert_of_mem _ rfl⟩
    · exact Or.inr ⟨w, rfl, u, Set.mem_insert _ _, hadj_u⟩
    · exact Or.inr ⟨w, rfl, v, Set.mem_insert_of_mem _ rfl, hadj_v⟩
  refine ⟨?_, ?_⟩
  · rintro B ((rfl | rfl | h5) | ⟨u, v, hadj, rfl⟩)
    · exact hconn_single 3
    · exact hconn_single 4
    · rw [Set.mem_singleton_iff] at h5; subst h5; exact hconn_single 5
    · exact hconn_pair hadj
  · rintro B₁ (h₁ | ⟨u₁, v₁, hadj₁, rfl⟩) B₂ (h₂ | ⟨u₂, v₂, hadj₂, rfl⟩)
    · rcases h₁ with rfl | rfl | h5₁ <;> rcases h₂ with rfl | rfl | h5₂
      · exact Or.inl ⟨3, rfl, rfl⟩
      · exact Or.inr ⟨3, rfl, 4, rfl, by decide⟩
      · rw [Set.mem_singleton_iff] at h5₂; subst h5₂
        exact Or.inr ⟨3, rfl, 5, rfl, by decide⟩
      · exact Or.inr ⟨4, rfl, 3, rfl, by decide⟩
      · exact Or.inl ⟨4, rfl, rfl⟩
      · rw [Set.mem_singleton_iff] at h5₂; subst h5₂
        exact Or.inr ⟨4, rfl, 5, rfl, by decide⟩
      · rw [Set.mem_singleton_iff] at h5₁; subst h5₁
        exact Or.inr ⟨5, rfl, 3, rfl, by decide⟩
      · rw [Set.mem_singleton_iff] at h5₁; subst h5₁
        exact Or.inr ⟨5, rfl, 4, rfl, by decide⟩
      · rw [Set.mem_singleton_iff] at h5₁ h5₂; subst h5₁ h5₂
        exact Or.inl ⟨5, rfl, rfl⟩
    · rcases h₁ with rfl | rfl | h5₁
      · exact htouch_single_pair 3 hadj₂.ne
      · exact htouch_single_pair 4 hadj₂.ne
      · rw [Set.mem_singleton_iff] at h5₁; subst h5₁
        exact htouch_single_pair 5 hadj₂.ne
    · rcases h₂ with rfl | rfl | h5₂
      · exact (htouch_single_pair 3 hadj₁.ne).symm
      · exact (htouch_single_pair 4 hadj₁.ne).symm
      · rw [Set.mem_singleton_iff] at h5₂; subst h5₂
        exact (htouch_single_pair 5 hadj₁.ne).symm
    · exact (htouch_single_pair u₁ hadj₂.ne).mono
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) Set.Subset.rfl

private lemma five_le_brambleNumber_octahedronGraph : 5 ≤ brambleNumber octahedronGraph := by
  obtain ⟨S, hcov, hcard⟩ := isBramble_octahedronBramble.exists_isBrambleCover_ncard_eq
  have hmem_single : ∀ w : Fin 6, ({w} : Set (Fin 6)) ∈ octahedronBramble → w ∈ S := by
    intro w hw
    obtain ⟨z, hzS, hzw⟩ := hcov {w} hw
    exact Set.mem_singleton_iff.mp hzw ▸ hzS
  have h3 : (3 : Fin 6) ∈ S := hmem_single 3 (Or.inl (Or.inl rfl))
  have h4 : (4 : Fin 6) ∈ S := hmem_single 4 (Or.inl (Or.inr (Or.inl rfl)))
  have h5 : (5 : Fin 6) ∈ S := hmem_single 5 (Or.inl (Or.inr (Or.inr rfl)))
  have hmem_pair : ∀ u v : Fin 6, octahedronGraph.Adj u v → u ∈ S ∨ v ∈ S := by
    intro u v hadj
    obtain ⟨z, hzS, hzv⟩ := hcov {u, v} (Or.inr ⟨u, v, hadj, rfl⟩)
    rcases hzv with rfl | rfl
    · exact Or.inl hzS
    · exact Or.inr hzS
  have h01 : (0 : Fin 6) ∈ S ∨ (1 : Fin 6) ∈ S := hmem_pair 0 1 (by decide)
  have h02 : (0 : Fin 6) ∈ S ∨ (2 : Fin 6) ∈ S := hmem_pair 0 2 (by decide)
  have h12 : (1 : Fin 6) ∈ S ∨ (2 : Fin 6) ∈ S := hmem_pair 1 2 (by decide)
  have hge5 : 5 ≤ S.ncard := by
    have compl_ncard : ∀ a : Fin 6, ({a}ᶜ : Set (Fin 6)).ncard = 5 := by
      intro a
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
    by_cases h0 : (0 : Fin 6) ∈ S
    · by_cases h1 : (1 : Fin 6) ∈ S
      · have hsub : ({(2 : Fin 6)}ᶜ : Set (Fin 6)) ⊆ S := by
          intro x hx; fin_cases x <;> simp_all
        exact (compl_ncard 2) ▸ Set.ncard_le_ncard hsub (Set.toFinite S)
      · have h2 : (2 : Fin 6) ∈ S := h12.resolve_left h1
        have hsub : ({(1 : Fin 6)}ᶜ : Set (Fin 6)) ⊆ S := by
          intro x hx; fin_cases x <;> simp_all
        exact (compl_ncard 1) ▸ Set.ncard_le_ncard hsub (Set.toFinite S)
    · have h1 : (1 : Fin 6) ∈ S := h01.resolve_left h0
      have h2 : (2 : Fin 6) ∈ S := h02.resolve_left h0
      have hsub : ({(0 : Fin 6)}ᶜ : Set (Fin 6)) ⊆ S := by
        intro x hx; fin_cases x <;> simp_all
      exact (compl_ncard 0) ▸ Set.ncard_le_ncard hsub (Set.toFinite S)
  exact (hcard ▸ hge5).trans isBramble_octahedronBramble.brambleOrder_le_brambleNumber

private lemma treewidth_octahedronGraph_le_four : octahedronGraph.treewidth ≤ 4 := by
  rw [treewidth_le_iff]
  let W : Fin 2 → Set (Fin 6) := fun
    | 0 => ({(5 : Fin 6)}ᶜ : Set (Fin 6))
    | 1 => ({(0 : Fin 6)}ᶜ : Set (Fin 6))
  refine ⟨2, pathGraph 2, W, ⟨isTree_pathGraph_two, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hv : v = 5
    · exact ⟨1, by simp [W, hv]⟩
    · exact ⟨0, hv⟩
  · intro u v hadj
    rw [octahedronGraph_adj] at hadj
    by_cases h5 : u = 5 ∨ v = 5
    · refine ⟨1, ?_, ?_⟩ <;> intro h0 <;> rcases h5 with rfl | rfl <;> simp_all
    · push Not at h5
      exact ⟨0, h5.1, h5.2⟩
  · exact fun v ↦ preconnected_induce_pathGraph_two _
  · refine ⟨Set.toFinite _, ?_⟩
    fin_cases t <;> simp [W, Set.ncard_compl]

/-- Exact bramble number of the regular octahedron graph: `brambleNumber octahedronGraph = 5`. -/
theorem brambleNumber_octahedronGraph : brambleNumber octahedronGraph = 5 := by
  have hge := five_le_brambleNumber_octahedronGraph
  have hweak := brambleNumber_le_treewidth_add_one octahedronGraph
  have htw := treewidth_octahedronGraph_le_four
  omega

/-- Exact treewidth of the regular octahedron graph: `octahedronGraph.treewidth = 4`. -/
theorem treewidth_octahedronGraph : octahedronGraph.treewidth = 4 := by
  have hge := five_le_brambleNumber_octahedronGraph
  have hweak := brambleNumber_le_treewidth_add_one octahedronGraph
  have htw := treewidth_octahedronGraph_le_four
  omega

end OctahedronTreewidth

end SimpleGraph
