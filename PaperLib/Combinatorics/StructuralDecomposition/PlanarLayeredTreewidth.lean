module

public import PaperLib.Combinatorics.StructuralDecomposition.LayeredTreeDecomp
public import PaperLib.Combinatorics.StructuralDecomposition.TwinWidth
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import PaperLib.Combinatorics.StructuralDecomposition.LayeredTwinWidth
import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTwoSum
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Layered Treewidth and Bounded Twin-Width of Planar Graphs

This module proves under standard Lean axioms that every finite Wagner-planar simple graph admits
a finite layered tree decomposition of layered width at most `3` (following the dual-spanning-tree
argument of Dujmović, Morin, and Wood, 2017) and consequently has twin-width at most `3081`.

## Main results

* `PaperLib.SimpleGraph.exists_layeredTreeDecomp_of_isWagnerPlanar`: every finite Wagner-planar
  simple graph admits a finite layered tree decomposition of layered width at most `3`.
* `PaperLib.SimpleGraph.hasTwinWidthLe_of_isWagnerPlanar`: every finite Wagner-planar simple graph
  has twin-width at most `3081`.
* `PaperLib.SimpleGraph.exists_twinWidth_bound_of_isWagnerPlanar`: there exists a universal
  constant `d : ℕ` (namely `3081`) such that every finite Wagner-planar simple graph has
  twin-width at most `d`.

## References

* V. Dujmović, P. Morin, and D. R. Wood, "Layered Separators in Minor-Closed Graph Classes with
  Applications", *J. Combin. Theory Ser. B* **127** (2017), 111–147, Theorem 12,
  `doi:10.1016/j.jctb.2017.05.006`.
* É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking",
  *J. ACM* **69**:1 (2022), Article 3, Theorem 6.3, `doi:10.1145/3486655`.
-/

public section

namespace PaperLib.SimpleGraph

open Equiv Equiv.Perm

/-! ### 1. General Tree, Permutation-Orbit, and Reindexing Helpers -/

private lemma ncard_range_le {α β : Type*} [Finite α] (f : α → β) :
    (Set.range f).ncard ≤ Nat.card α := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans (by rw [Set.ncard_univ])

private lemma pow_mod_of_pow_eq {α : Type*} (σ : Perm α) {m : ℕ} {x : α} (hper : (σ ^ m) x = x)
    (k : ℕ) : (σ ^ (k % m)) x = (σ ^ k) x := by
  have hmul : ∀ q : ℕ, (σ ^ (m * q)) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Perm.mul_apply, hper, ih]
  conv_rhs => rw [← Nat.div_add_mod k m]
  rw [Nat.add_comm, pow_add, Perm.mul_apply, hmul]

private lemma subtypePerm_zpow_coe {α : Type*} {p : α → Prop} (σ : Perm α)
    (hp : ∀ x, p (σ x) ↔ p x) (k : ℤ) (a : {x // p x}) :
    ((σ.subtypePerm hp ^ k) a).1 = (σ ^ k) a.1 := by
  have hinv_coe : ∀ b : {x // p x}, ((σ.subtypePerm hp)⁻¹ b).1 = σ⁻¹ b.1 := by
    intro b
    apply σ.injective
    have h1 : σ (((σ.subtypePerm hp)⁻¹ b).1) = b.1 := by
      change ((σ.subtypePerm hp * (σ.subtypePerm hp)⁻¹) b).1 = b.1
      rw [mul_inv_cancel]; rfl
    have h2 : σ (σ⁻¹ b.1) = b.1 := by
      change (σ * σ⁻¹) b.1 = b.1
      rw [mul_inv_cancel]; rfl
    exact h1.trans h2.symm
  induction k using Int.induction_on generalizing a with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, ih]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, ih, hinv_coe]

private def reindexTree {V ι ι' : Type*} {G : _root_.SimpleGraph V} {w : ℕ}
    (e : ι ≃ ι') (D : LayeredTreeDecomp G ι w) : LayeredTreeDecomp G ι' w := by
  let T' : _root_.SimpleGraph ι' := D.tree.comap e.symm
  let hIso : D.tree ≃g T' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change D.tree.Adj (e.symm (e a)) (e.symm (e b)) ↔ D.tree.Adj a b
        simp }
  have hne' : Nonempty ι' := ⟨e D.isTree.connected.nonempty.some⟩
  refine
    { tree := T'
      isTree := by
        refine ⟨⟨fun x y ↦ ?_⟩, fun v p hp ↦ ?_⟩
        · obtain ⟨q⟩ := D.isTree.connected.preconnected (e.symm x) (e.symm y)
          have hq : T'.Reachable (hIso (e.symm x)) (hIso (e.symm y)) := ⟨q.map hIso.toHom⟩
          have hx : hIso (e.symm x) = x := e.apply_symm_apply x
          have hy : hIso (e.symm y) = y := e.apply_symm_apply y
          rwa [hx, hy] at hq
        · exact D.isTree.isAcyclic (p.map hIso.symm.toHom) (hp.map hIso.symm.injective)
      bag := fun t' ↦ D.bag (e.symm t')
      layer := D.layer
      adj_layer := D.adj_layer
      cover_vert := fun v ↦ by
        obtain ⟨t, ht⟩ := D.cover_vert v
        exact ⟨e t, by simpa using ht⟩
      cover_edge := fun u v huv ↦ by
        obtain ⟨t, hu, hv⟩ := D.cover_edge huv
        exact ⟨e t, by simpa using hu, by simpa using hv⟩
      running_inter := fun v x y ↦ by
        let f : (D.tree.induce {t : ι | v ∈ D.bag t}) →g
            (T'.induce {t' : ι' | v ∈ D.bag (e.symm t')}) :=
          ⟨fun a ↦ ⟨e a.1, by
              change v ∈ D.bag (e.symm (e a.1))
              rw [e.symm_apply_apply]; exact a.2⟩,
            fun {a b} hab ↦ by
              change D.tree.Adj (e.symm (e a.1)) (e.symm (e b.1))
              simpa using hab⟩
        have hreach := (D.running_inter v ⟨e.symm x.1, x.2⟩ ⟨e.symm y.1, y.2⟩).map f
        have hx : f ⟨e.symm x.1, x.2⟩ = x := Subtype.ext (e.apply_symm_apply x.1)
        have hy : f ⟨e.symm y.1, y.2⟩ = y := Subtype.ext (e.apply_symm_apply y.1)
        rwa [hx, hy] at hreach
      layered_width := fun t' ℓ ↦ D.layered_width (e.symm t') ℓ }

private lemma reindexTree_layer {V ι ι' : Type*} {G : _root_.SimpleGraph V} {w : ℕ}
    (e : ι ≃ ι') (D : LayeredTreeDecomp G ι w) (v : V) :
    (reindexTree e D).layer v = D.layer v := rfl

private lemma isTree_of_connected_of_ncard_edgeSet_le {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (hconn : G.Connected)
    (hedge : G.edgeSet.ncard + 1 ≤ Nat.card V) : G.IsTree := by
  obtain ⟨S, hSG, hStree⟩ := hconn.exists_isTree_le
  have hScard : S.edgeSet.ncard + 1 = Nat.card V := hStree.ncard_edgeSet_add_one
  have hsub : S.edgeSet ⊆ G.edgeSet := _root_.SimpleGraph.edgeSet_mono hSG
  have heq : S.edgeSet = G.edgeSet :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  have hSG_eq : S = G := _root_.SimpleGraph.edgeSet_inj.mp heq
  exact hSG_eq ▸ hStree

private lemma permCongr_zpow {α β : Type*} (e : α ≃ β) (σ : Perm α) (k : ℤ) :
    (e.permCongr σ) ^ k = e.permCongr (σ ^ k) := by
  let φ : Perm α →* Perm β :=
    { toFun := e.permCongr
      map_one' := Equiv.ext fun x ↦ by simp
      map_mul' := fun a b ↦ Equiv.ext fun x ↦ by simp }
  exact (map_zpow φ σ k).symm

private lemma sameCycle_permCongr_iff {α β : Type*} (e : α ≃ β) (σ : Perm α) (x y : α) :
    (e.permCongr σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, e.injective ?_⟩
    rw [permCongr_zpow] at hk
    simpa using hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [permCongr_zpow]
    simpa using congrArg e hk

private lemma orbitCount_permCongr {α β : Type*}
    (e : α ≃ β) (σ : Perm α) :
    TauCeti.orbitCount (e.permCongr σ) = TauCeti.orbitCount σ := by
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  let f : Quotient (SameCycle.setoid σ) → Quotient (SameCycle.setoid (e.permCongr σ)) :=
    Quotient.lift (fun x ↦ Quotient.mk _ (e x)) fun x y h ↦
      Quotient.sound ((sameCycle_permCongr_iff e σ x y).mpr h)
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn with | _ x =>
      induction q₂ using Quotient.inductionOn with | _ y =>
      exact Quotient.sound ((sameCycle_permCongr_iff e σ x y).mp (Quotient.exact h))
    · intro q
      induction q using Quotient.inductionOn with | _ y =>
      exact ⟨Quotient.mk _ (e.symm y), by simp [f]⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

private lemma orbitCount_mul_comm {α : Type*} (σ τ : Perm α) :
    TauCeti.orbitCount (σ * τ) = TauCeti.orbitCount (τ * σ) := by
  have hconj : σ.permCongr (τ * σ) = σ * τ := by
    ext x
    simp
  rw [← hconj]
  exact orbitCount_permCongr σ (τ * σ)

private lemma card_dart_eq_two_mul_ncard_edgeSet {V : Type*} [Finite V]
    (G : _root_.SimpleGraph V) :
    Nat.card G.Dart = 2 * G.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have hdart_sigma : G.Dart ≃ Σ v : V, G.neighborSet v :=
    { toFun := fun d ↦ ⟨d.fst, ⟨d.snd, d.adj⟩⟩
      invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun d ↦ by cases d with | mk p h => cases p; rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hcard_dart : Fintype.card G.Dart = ∑ v : V, G.degree v := by
    rw [Fintype.card_congr hdart_sigma, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← G.card_neighborSet_eq_degree]
  rw [Nat.card_eq_fintype_card, hcard_dart, G.sum_degrees_eq_twice_card_edges,
    ← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma orbitCount_dartSymmPerm_eq_ncard_edgeSet {V : Type*}
    (G : _root_.SimpleGraph V) :
    TauCeti.orbitCount G.dartSymmPerm = G.edgeSet.ncard := by
  have hsymm_inv : G.dartSymmPerm⁻¹ = G.dartSymmPerm := by
    apply Equiv.ext; intro x
    apply G.dartSymmPerm.injective
    have h1 : G.dartSymmPerm (G.dartSymmPerm⁻¹ x) = x := by
      change (G.dartSymmPerm * G.dartSymmPerm⁻¹) x = x
      rw [mul_inv_cancel]; rfl
    exact h1.trans (G.involutive_dartSymmPerm x).symm
  have hinv : ∀ (k : ℤ) (d : G.Dart),
      ((G.dartSymmPerm ^ k) d = d ∨ (G.dartSymmPerm ^ k) d = d.symm) := by
    intro k
    refine Int.induction_on k (fun d ↦ Or.inl (by simp)) ?_ ?_
    · intro n ih d
      rw [zpow_add_one, Perm.mul_apply]
      rcases ih (G.dartSymmPerm d) with h | h
      · exact Or.inr h
      · exact Or.inl (h.trans d.symm_symm)
    · intro n ih d
      rw [zpow_sub_one, Perm.mul_apply, hsymm_inv]
      rcases ih (G.dartSymmPerm d) with h | h
      · exact Or.inr h
      · exact Or.inl (h.trans d.symm_symm)
  let φ : Quotient (SameCycle.setoid G.dartSymmPerm) → G.edgeSet :=
    Quotient.lift (fun d : G.Dart ↦ ⟨s(d.fst, d.snd), d.adj⟩) fun d₁ d₂ ⟨k, hk⟩ ↦ by
      apply Subtype.ext
      rcases hinv k d₁ with h | h
      · rw [← hk, h]
      · rw [← hk, h]; exact Sym2.eq_swap
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      have he : s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : d₁ = d₂ := by apply _root_.SimpleGraph.Dart.ext; exact Prod.ext h1 h2
        subst hd; rfl
      · have hd : G.dartSymmPerm d₁ = d₂ := by
          apply _root_.SimpleGraph.Dart.ext; exact Prod.ext h2 h1
        exact Quotient.sound ⟨1, by simpa using hd⟩
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      exact ⟨Quotient.mk _ ⟨(u, v), he⟩, rfl⟩
  rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ hbij), Set.ncard_def,
    Nat.card_coe_set_eq]
  rfl

/-! ### 2. Full Plane Triangulation via Double Near-Triangulation -/

private lemma sameFace_not_symm_of_twoConnected {V : Type*} [Finite V] {G : _root_.SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : _root_.SimpleGraph.PlanarMap G) (d : G.Dart) :
    ¬ M.SameFace d d.symm := by
  intro hsf
  obtain ⟨m, hm3, _, _, hc_inj, _, hsame⟩ := M.exists_faceCycle_enum h2 d
  obtain ⟨⟨j, hj⟩, hj_eq⟩ := (hsame d.symm).mp hsf
  have hj1 : (⟨j, hj⟩ : Fin m) = ⟨1, by omega⟩ := hc_inj (by
    change ((M.facePerm ^ j) d).fst = (M.facePerm d).fst
    rw [hj_eq, M.facePerm_fst]; rfl)
  have hj_val : j = 1 := congrArg Fin.val hj1
  subst hj_val
  have hfp : M.facePerm d = d.symm := by simpa using hj_eq
  have h2_eq : (⟨2, by omega⟩ : Fin m) = ⟨0, by omega⟩ := hc_inj (by
    change ((M.facePerm ^ 2) d).fst = ((M.facePerm ^ 0) d).fst
    rw [pow_two, Perm.mul_apply, hfp, M.facePerm_fst]; simp)
  have : (2 : ℕ) = 0 := congrArg Fin.val h2_eq
  omega

private lemma exists_triangulated_planarMap {V : Type*} [Finite V] {G : _root_.SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : _root_.SimpleGraph.PlanarMap G) :
    ∃ (T : _root_.SimpleGraph V) (MT : _root_.SimpleGraph.PlanarMap T),
      G ≤ T ∧ T.IsVertexConnected 2 ∧ ∀ d : T.Dart, (MT.facePerm ^ 3) d = d := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨v₀⟩ := (h2.connected (by decide)).nonempty
  have hdeg₀ : 2 ≤ G.degree v₀ := h2.two_le_degree_of_two v₀
  obtain ⟨w₀, hw₀⟩ := (G.degree_pos_iff_exists_adj v₀).mp (by omega)
  let d₀ : G.Dart := ⟨(v₀, w₀), hw₀⟩
  obtain ⟨H₁, M₁, d₁, hGH₁, h2₁, _, _, _, htri₁⟩ :=
    _root_.SimpleGraph.exists_nearTriangulation h2 M d₀
  have hnot_sf₁ : ¬ M₁.SameFace d₁.symm d₁ := fun h ↦
    sameFace_not_symm_of_twoConnected h2₁ M₁ d₁ h.symm
  have hper_symm₁ : (M₁.facePerm ^ 3) d₁.symm = d₁.symm := htri₁ d₁.symm hnot_sf₁
  have houter_card₁ : ({v : V | _root_.SimpleGraph.onOuter M₁ d₁.symm v}).ncard ≤ 3 := by
    have hsub : {v : V | _root_.SimpleGraph.onOuter M₁ d₁.symm v} ⊆
        Set.range (fun i : Fin 3 ↦ ((M₁.facePerm ^ i.1) d₁.symm).fst) := by
      intro v ⟨d, hsf, hfst⟩
      obtain ⟨k, hk⟩ := hsf.exists_nat_pow_eq
      refine ⟨⟨k % 3, Nat.mod_lt k (by omega)⟩, ?_⟩
      change ((M₁.facePerm ^ (k % 3)) d₁.symm).fst = v
      rw [pow_mod_of_pow_eq M₁.facePerm hper_symm₁ k, hk, hfst]
    calc ({v : V | _root_.SimpleGraph.onOuter M₁ d₁.symm v}).ncard
        ≤ (Set.range (fun i : Fin 3 ↦ ((M₁.facePerm ^ i.1) d₁.symm).fst)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ Nat.card (Fin 3) := ncard_range_le _
      _ = 3 := by simp
  obtain ⟨T, MT, d₂, hH₁T, h2T, _, _, houter₂, htri₂⟩ :=
    _root_.SimpleGraph.exists_nearTriangulation h2₁ M₁ d₁.symm
  refine ⟨T, MT, hGH₁.trans hH₁T, h2T, fun d ↦ ?_⟩
  by_cases hsf : MT.SameFace d d₂
  · obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := MT.exists_faceCycle_enum h2T d₂
    have hm_le : m ≤ 3 := by
      let f : Fin m → V := fun i ↦ ((MT.facePerm ^ i.1) d₂).fst
      have hsub : Set.range f ⊆ {v : V | _root_.SimpleGraph.onOuter M₁ d₁.symm v} := by
        rintro _ ⟨i, rfl⟩
        exact (houter₂ _).mp ⟨(MT.facePerm ^ i.1) d₂, ⟨(i.1 : ℤ), by simp⟩, rfl⟩
      have hcard_range : (Set.range f).ncard = m := by
        rw [Set.ncard_range_of_injective hc_inj]; simp
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    have hm_eq : m = 3 := by omega
    subst hm_eq
    obtain ⟨k, hk⟩ := hsf.symm.exists_nat_pow_eq
    rw [← hk, ← Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Perm.mul_apply, hper]
  · exact htri₂ d hsf

/-! ### 3. BFS Spanning Tree and Single-Cycle Rotation-Swap Gluing -/

section BFSDualTree

variable {V : Type*}

private lemma exists_bfs_pred {T : _root_.SimpleGraph V} (hconn : T.Connected) {r v : V}
    (hne : v ≠ r) :
    ∃ u : V, T.Adj v u ∧ T.dist r u + 1 = T.dist r v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r v
  let q : T.Walk v r := p.reverse
  have hq : q.length = T.dist r v := by rw [_root_.SimpleGraph.Walk.length_reverse, hp]
  cases hq_eq : q with
  | nil => exact (hne rfl).elim
  | @cons _ u _ hvu rest =>
    refine ⟨u, hvu, ?_⟩
    have hrest_ge : T.dist r u ≤ rest.length := by
      have h1 := T.dist_le rest.reverse
      rwa [_root_.SimpleGraph.Walk.length_reverse] at h1
    have htri : T.dist r v ≤ T.dist r u + 1 := by
      obtain ⟨p', hp'⟩ := hconn.exists_walk_length_eq_dist r u
      have hle := T.dist_le (p'.concat hvu.symm)
      rw [_root_.SimpleGraph.Walk.length_concat, hp'] at hle
      exact hle
    have hqlen : rest.length + 1 = T.dist r v := by
      rw [hq_eq, _root_.SimpleGraph.Walk.length_cons] at hq
      exact hq
    omega

/-- BFS spanning tree structure rooted at `r` in a connected graph `T`. -/
private structure BFSTree (T : _root_.SimpleGraph V) (r : V) where
  parent : V → V
  parent_root : parent r = r
  parent_adj : ∀ v : V, v ≠ r → T.Adj v (parent v)
  parent_dist : ∀ v : V, v ≠ r → T.dist r (parent v) + 1 = T.dist r v

private noncomputable def mkBFSTree {T : _root_.SimpleGraph V} (hconn : T.Connected) (r : V) :
    BFSTree T r := by
  classical
  refine
    { parent := fun v ↦ if h : v = r then r else (exists_bfs_pred hconn h).choose
      parent_root := by simp
      parent_adj := fun v hv ↦ by
        simp only [dite_eq_right hv]
        exact (exists_bfs_pred hconn hv).choose_spec.1
      parent_dist := fun v hv ↦ by
        simp only [dite_eq_right hv]
        exact (exists_bfs_pred hconn hv).choose_spec.2 }

private def BFSTree.graph {T : _root_.SimpleGraph V} {r : V} (B : BFSTree T r) :
    _root_.SimpleGraph V where
  Adj u v := (u ≠ r ∧ B.parent u = v) ∨ (v ≠ r ∧ B.parent v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩
    · exact (B.parent_adj u hu).ne heq.symm
    · exact (B.parent_adj u hu).ne heq.symm⟩

private lemma BFSTree.graph_le {T : _root_.SimpleGraph V} {r : V} (B : BFSTree T r) :
    B.graph ≤ T := by
  intro u v h
  rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · exact B.parent_adj u hu
  · exact (B.parent_adj v hv).symm

private lemma BFSTree.iter_dist {T : _root_.SimpleGraph V} {r : V}
    (B : BFSTree T r) (v : V) :
    ∀ k ≤ T.dist r v, T.dist r (B.parent^[k] v) = T.dist r v - k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hprev : T.dist r (B.parent^[k] v) = T.dist r v - k := ih (by omega)
    have hne : B.parent^[k] v ≠ r := by
      intro heq
      rw [heq, _root_.SimpleGraph.dist_self] at hprev
      omega
    rw [Function.iterate_succ_apply']
    have hstep := B.parent_dist (B.parent^[k] v) hne
    omega

private lemma BFSTree.reachable_root {T : _root_.SimpleGraph V} {r : V} (hconn : T.Connected)
    (B : BFSTree T r) (v : V) :
    B.graph.Reachable v r := by
  suffices h : ∀ d : ℕ, ∀ u : V, T.dist r u = d → B.graph.Reachable u r from h (T.dist r v) v rfl
  intro d
  induction d with
  | zero =>
    intro u hu
    have hur : u = r := ((hconn.dist_eq_zero_iff).mp hu).symm
    subst hur; exact .refl _
  | succ d ih =>
    intro u hu
    have hne : u ≠ r := by
      intro heq; subst heq; simp at hu
    have hpd : T.dist r (B.parent u) = d := by
      have := B.parent_dist u hne; omega
    have hadj : B.graph.Adj u (B.parent u) := Or.inl ⟨hne, rfl⟩
    exact hadj.reachable.trans (ih (B.parent u) hpd)

private lemma BFSTree.isTree [Finite V] {T : _root_.SimpleGraph V} {r : V} (hconn : T.Connected)
    (B : BFSTree T r) :
    B.graph.IsTree := by
  classical
  let _ := Fintype.ofFinite V
  have : Nonempty V := ⟨r⟩
  have hBconn : B.graph.Connected :=
    ⟨fun u v ↦ (B.reachable_root hconn u).trans (B.reachable_root hconn v).symm⟩
  apply isTree_of_connected_of_ncard_edgeSet_le hBconn
  have hsub : B.graph.edgeSet ⊆
      Set.range (fun u : {u : V // u ≠ r} ↦ s(u.1, B.parent u.1)) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rcases he with ⟨hu, heq⟩ | ⟨hv, heq⟩
    · exact ⟨⟨u, hu⟩, by dsimp only; rw [heq]⟩
    · exact ⟨⟨v, hv⟩, by dsimp only; rw [heq, Sym2.eq_swap]⟩
  have hle1 : B.graph.edgeSet.ncard ≤ Nat.card {u : V // u ≠ r} :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_range_le _)
  have hcard_ne : Nat.card {u : V // u ≠ r} + 1 = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h : Fintype.card {u : V // u ≠ r} = Fintype.card V - Fintype.card {u : V // u = r} :=
      Fintype.card_subtype_compl (fun u : V ↦ u = r)
    have h1 : Fintype.card {u : V // u = r} = 1 := Fintype.card_unique
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  omega

/-- Vertices on the unique BFS tree path from `v` to `r`. -/
private def BFSTree.rootAnc {T : _root_.SimpleGraph V} {r : V} (B : BFSTree T r) (v : V) : Set V :=
  {u : V | ∃ k ≤ T.dist r v, B.parent^[k] v = u}

private lemma BFSTree.self_mem_rootAnc {T : _root_.SimpleGraph V} {r : V} (B : BFSTree T r)
    (v : V) : v ∈ B.rootAnc v :=
  ⟨0, Nat.zero_le _, rfl⟩

private lemma BFSTree.mem_rootAnc_iff {T : _root_.SimpleGraph V} {r : V}
    (B : BFSTree T r) (u v : V) :
    u ∈ B.rootAnc v ↔ v = u ∨ (v ≠ r ∧ u ∈ B.rootAnc (B.parent v)) := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      have hne : v ≠ r := by
        intro heq; subst heq; simp at hk
      have hpd := B.parent_dist v hne
      refine Or.inr ⟨hne, k, by omega, ?_⟩
      exact (Function.iterate_succ_apply B.parent k v).symm
  · rintro (rfl | ⟨hne, k, hk, rfl⟩)
    · exact B.self_mem_rootAnc v
    · have hpd := B.parent_dist v hne
      exact ⟨k + 1, by omega, Function.iterate_succ_apply B.parent k v⟩

private lemma BFSTree.rootAnc_layer_subsingleton {T : _root_.SimpleGraph V} {r : V}
    (B : BFSTree T r) (v : V) (ℓ : ℕ) :
    ({u : V | u ∈ B.rootAnc v ∧ T.dist r u = ℓ}).ncard ≤ 1 := by
  set S := {u : V | u ∈ B.rootAnc v ∧ T.dist r u = ℓ}
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hsub : S ⊆ {x} := by
      intro y hy
      rcases hx with ⟨⟨k₁, hk₁, rfl⟩, hx'⟩
      rcases hy with ⟨⟨k₂, hk₂, rfl⟩, hy'⟩
      have hd₁ := B.iter_dist v k₁ hk₁
      have hd₂ := B.iter_dist v k₂ hk₂
      have hk : k₁ = k₂ := by omega
      subst hk; rfl
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton x)).trans (by simp)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma BFSTree.dist_le_of_mem_rootAnc {T : _root_.SimpleGraph V} {r : V}
    (B : BFSTree T r) {u v : V} (h : u ∈ B.rootAnc v) :
    T.dist r u ≤ T.dist r v ∧ (u ≠ v → T.dist r u < T.dist r v) := by
  obtain ⟨k, hk, rfl⟩ := h
  have hd := B.iter_dist v k hk
  refine ⟨by omega, fun hne ↦ ?_⟩
  have hkpos : 0 < k := by
    cases k with
    | zero => exact (hne rfl).elim
    | succ _ => exact Nat.succ_pos _
  omega

/-- Subtree of the BFS tree rooted at `v`: all vertices whose tree path to `r` contains `v`. -/
private noncomputable def BFSTree.subtreeFinset [Fintype V] {T : _root_.SimpleGraph V} {r : V}
    (B : BFSTree T r) (v : V) : Finset V :=
  by classical exact Finset.univ.filter (fun u ↦ v ∈ B.rootAnc u)

private lemma BFSTree.mem_subtreeFinset [Fintype V] {T : _root_.SimpleGraph V} {r : V}
    (B : BFSTree T r) (v u : V) :
    u ∈ B.subtreeFinset v ↔ v ∈ B.rootAnc u := by
  classical
  simp [BFSTree.subtreeFinset]

private lemma BFSTree.subtree_parent_closed [Fintype V] {T : _root_.SimpleGraph V} {r : V}
    (B : BFSTree T r) (v u : V)
    (hu : u ∈ B.subtreeFinset v) (hne : u ≠ v) :
    u ≠ r ∧ B.parent u ∈ B.subtreeFinset v := by
  rw [B.mem_subtreeFinset] at hu ⊢
  rcases (B.mem_rootAnc_iff v u).mp hu with rfl | h
  · exact (hne rfl).elim
  · exact h

private lemma BFSTree.subtree_boundary [Fintype V] {T : _root_.SimpleGraph V} {r : V}
    (B : BFSTree T r) (v u w : V)
    (hu : u ∈ B.subtreeFinset v) (hw : w ∉ B.subtreeFinset v) (hadj : B.graph.Adj u w) :
    u = v ∧ v ≠ r ∧ w = B.parent v := by
  rcases hadj with ⟨hur, rfl⟩ | ⟨hwr, rfl⟩
  · by_cases huv : u = v
    · subst huv; exact ⟨rfl, hur, rfl⟩
    · exact (hw (B.subtree_parent_closed v u hu huv).2).elim
  · rw [B.mem_subtreeFinset] at hu hw
    exact (hw ((B.mem_rootAnc_iff v w).mpr (Or.inr ⟨hwr, hu⟩))).elim

/-- Darts whose tail belongs to a vertex subset `S`. -/
private abbrev DartsIn {T : _root_.SimpleGraph V} (S : Finset V) :=
  {d : T.Dart // d.fst ∈ S}

/-- Restriction of the vertex-rotation permutation `M.rot` to darts starting in `S`. -/
private def rotOn {T : _root_.SimpleGraph V} (M : _root_.SimpleGraph.PlanarMap T) (S : Finset V) :
    Perm (DartsIn (T := T) S) :=
  M.rot.subtypePerm fun d ↦ by rw [M.rot_fst]

/-- Involution on `DartsIn S` reversing every `B`-tree dart whose both endpoints lie in `S`. -/
private noncomputable def treeSwapOn {T : _root_.SimpleGraph V} {r : V} (B : BFSTree T r)
    (S : Finset V) : Perm (DartsIn (T := T) S) := by
  classical
  let f : DartsIn (T := T) S → DartsIn (T := T) S := fun a ↦
    if h : B.graph.Adj a.1.fst a.1.snd ∧ a.1.snd ∈ S then ⟨a.1.symm, h.2⟩ else a
  have hinv : Function.Involutive f := by
    intro a
    by_cases h₁ : B.graph.Adj a.1.fst a.1.snd ∧ a.1.snd ∈ S
    · have h₂ : B.graph.Adj a.1.symm.fst a.1.symm.snd ∧ a.1.symm.snd ∈ S := ⟨h₁.1.symm, a.2⟩
      dsimp only [f]
      rw [dite_eq_left h₁, dite_eq_left h₂]
      exact Subtype.ext a.1.symm_symm
    · dsimp only [f]
      rw [dite_eq_right h₁, dite_eq_right h₁]
  exact hinv.toPerm f

private lemma treeSwapOn_apply_of_adj {T : _root_.SimpleGraph V} {r : V} (B : BFSTree T r)
    (S : Finset V) (a : DartsIn (T := T) S) (hadj : B.graph.Adj a.1.fst a.1.snd)
    (hsnd : a.1.snd ∈ S) :
    treeSwapOn B S a = ⟨a.1.symm, hsnd⟩ := by
  classical
  change (if h : B.graph.Adj a.1.fst a.1.snd ∧ a.1.snd ∈ S then ⟨a.1.symm, h.2⟩ else a) = _
  rw [dite_eq_left ⟨hadj, hsnd⟩]

private lemma treeSwapOn_apply_of_not {T : _root_.SimpleGraph V} {r : V} (B : BFSTree T r)
    (S : Finset V) (a : DartsIn (T := T) S)
    (h : ¬ (B.graph.Adj a.1.fst a.1.snd ∧ a.1.snd ∈ S)) :
    treeSwapOn B S a = a := by
  classical
  change (if h : B.graph.Adj a.1.fst a.1.snd ∧ a.1.snd ∈ S then ⟨a.1.symm, h.2⟩ else a) = _
  rw [dite_eq_right h]

/-- Single-cycle tree-gluing lemma: for any nonempty `parent`-closed subtree `S` rooted at `v₀`,
the permutation `rotOn M S * treeSwapOn B S` acts as a single cycle on all darts starting in `S`. -/
private lemma singleCycle_rot_mul_treeSwap [Finite V] {T : _root_.SimpleGraph V} {r : V}
    (M : _root_.SimpleGraph.PlanarMap T) (B : BFSTree T r) :
    ∀ (n : ℕ) (S : Finset V) (v₀ : V),
      S.card = n →
      v₀ ∈ S →
      (∀ u ∈ S, u ≠ v₀ → T.dist r v₀ < T.dist r u) →
      (∀ u ∈ S, u ≠ v₀ → u ≠ r ∧ B.parent u ∈ S) →
      ∀ a b : DartsIn (T := T) S, (rotOn M S * treeSwapOn B S).SameCycle a b := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Finite T.Dart := M.finite_dart
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S v₀ hcard hv₀ hdist_gt hclosed
    by_cases hsing : ∀ u ∈ S, u = v₀
    · have hswap_id : treeSwapOn B S = 1 := by
        apply Equiv.ext; intro a
        rw [treeSwapOn_apply_of_not]
        · rfl
        · rintro ⟨hadj, hsnd⟩
          have h1 : a.1.fst = v₀ := hsing a.1.fst a.2
          have h2 : a.1.snd = v₀ := hsing a.1.snd hsnd
          rw [h1, h2] at hadj
          exact B.graph.loopless.irrefl v₀ hadj
      rw [hswap_id, mul_one]
      intro a b
      have hfst : a.1.fst = b.1.fst := (hsing _ a.2).trans (hsing _ b.2).symm
      obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq a.1 b.1 hfst
      refine ⟨k, Subtype.ext ?_⟩
      rw [rotOn, subtypePerm_zpow_coe, hk]
    · push Not at hsing
      obtain ⟨y₀, hy₀S, hy₀_ne⟩ := hsing
      obtain ⟨x, hxS, hx_max⟩ := Finset.exists_max_image S (fun u ↦ T.dist r u) ⟨v₀, hv₀⟩
      have hx_ne : x ≠ v₀ := by
        intro hxv
        have hlt := hdist_gt y₀ hy₀S hy₀_ne
        have hle := hx_max y₀ hy₀S
        rw [hxv] at hle
        omega
      obtain ⟨hxr, hpS⟩ := hclosed x hxS hx_ne
      set p := B.parent x
      have hBxp : B.graph.Adj x p := Or.inl ⟨hxr, rfl⟩
      have hTxp : T.Adj x p := B.graph_le hBxp
      have hpx_ne : p ≠ x := hTxp.ne'
      have hx_uniq_B : ∀ y ∈ S, B.graph.Adj x y → y = p := by
        intro y hyS hadj
        rcases hadj with ⟨_, rfl⟩ | ⟨hyr, hpy⟩
        · rfl
        · have hpd := B.parent_dist y hyr
          rw [hpy] at hpd
          have hle := hx_max y hyS
          omega
      let S' : Finset V := S.erase x
      have hS'_card : S'.card < n := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hxS
      have hv₀S' : v₀ ∈ S' := Finset.mem_erase.mpr ⟨hx_ne.symm, hv₀⟩
      have hclosed' : ∀ u ∈ S', u ≠ v₀ → u ≠ r ∧ B.parent u ∈ S' := by
        intro u huS' hune
        have huS : u ∈ S := Finset.mem_of_mem_erase huS'
        obtain ⟨hur, hpuS⟩ := hclosed u huS hune
        refine ⟨hur, Finset.mem_erase.mpr ⟨?_, hpuS⟩⟩
        intro hpu_eq
        have hpd := B.parent_dist u hur
        rw [hpu_eq] at hpd
        have hle := hx_max u huS
        omega
      have hih := ih S'.card hS'_card S' v₀ rfl hv₀S'
        (fun u hu hne ↦ hdist_gt u (Finset.mem_of_mem_erase hu) hne) hclosed'
      let _ : Finite (DartsIn (T := T) S) := Finite.of_injective Subtype.val Subtype.val_injective
      let _ : Finite (DartsIn (T := T) S') := Finite.of_injective Subtype.val Subtype.val_injective
      let _ : Finite {d : T.Dart // d.fst = x} :=
        Finite.of_injective Subtype.val Subtype.val_injective
      let e_xp : DartsIn (T := T) S := ⟨⟨(x, p), hTxp⟩, hxS⟩
      let e_px : DartsIn (T := T) S := ⟨⟨(p, x), hTxp.symm⟩, hpS⟩
      let swap' : Perm (DartsIn (T := T) S) := treeSwapOn B S * Equiv.swap e_xp e_px
      have hpsi_eq : rotOn M S * treeSwapOn B S = (rotOn M S * swap') * Equiv.swap e_xp e_px := by
        dsimp only [swap']
        rw [mul_assoc, mul_assoc]
        simp
      let e_split : DartsIn (T := T) S ≃ DartsIn (T := T) S' ⊕ {d : T.Dart // d.fst = x} :=
        { toFun := fun a ↦
            if h : a.1.fst = x then Sum.inr ⟨a.1, h⟩
            else Sum.inl ⟨a.1, Finset.mem_erase.mpr ⟨h, a.2⟩⟩
          invFun := fun s ↦
            match s with
            | Sum.inl a => ⟨a.1, Finset.mem_of_mem_erase a.2⟩
            | Sum.inr a => ⟨a.1, by rw [a.2]; exact hxS⟩
          left_inv := fun a ↦ by
            by_cases h : a.1.fst = x <;> simp [h]
          right_inv := fun s ↦ by
            rcases s with ⟨d, hd⟩ | ⟨d, hd⟩
            · have hne : d.fst ≠ x := (Finset.mem_erase.mp hd).1
              simp [hne]
            · simp [hd] }
      let rotX : Perm {d : T.Dart // d.fst = x} := M.rot.subtypePerm fun d ↦ by rw [M.rot_fst]
      have hconj : e_split.permCongr (rotOn M S * swap') =
          (rotOn M S' * treeSwapOn B S').sumCongr rotX := by
        ext s
        rcases s with ⟨d, hdS'⟩ | ⟨d, hdx⟩
        · have hd_ne : d.fst ≠ x := (Finset.mem_erase.mp hdS').1
          have hdS : d.fst ∈ S := Finset.mem_of_mem_erase hdS'
          let a : DartsIn (T := T) S := ⟨d, hdS⟩
          have ha_ne_xp : a ≠ e_xp := fun h ↦
            hd_ne (congrArg (fun z : DartsIn (T := T) S ↦ z.1.fst) h)
          change e_split ((rotOn M S * swap') a) =
            Sum.inl ((rotOn M S' * treeSwapOn B S') ⟨d, hdS'⟩)
          by_cases ha_px : a = e_px
          · have hds : d.snd = x := congrArg (fun z : DartsIn (T := T) S ↦ z.1.snd) ha_px
            have hsw : swap' a = a := by
              rw [ha_px]
              change treeSwapOn B S (Equiv.swap e_xp e_px e_px) = e_px
              rw [Equiv.swap_apply_right, treeSwapOn_apply_of_adj B S e_xp hBxp hpS]
              rfl
            have hsw' : treeSwapOn B S' ⟨d, hdS'⟩ = ⟨d, hdS'⟩ := by
              apply treeSwapOn_apply_of_not
              intro h; exact (Finset.mem_erase.mp h.2).1 hds
            simp [Perm.mul_apply, hsw, hsw', e_split, rotOn, M.rot_fst, a, hd_ne]
          · have hsw_eq : swap' a = treeSwapOn B S a := by
              change treeSwapOn B S (Equiv.swap e_xp e_px a) = treeSwapOn B S a
              rw [Equiv.swap_apply_of_ne_of_ne ha_ne_xp ha_px]
            by_cases hcond : B.graph.Adj d.fst d.snd ∧ d.snd ∈ S
            · have hsnd_ne : d.snd ≠ x := by
                intro hds
                have hfst_p : d.fst = p := hx_uniq_B d.fst hdS (hds ▸ hcond.1.symm)
                apply ha_px
                apply Subtype.ext
                apply _root_.SimpleGraph.Dart.ext
                exact Prod.ext hfst_p hds
              have hsndS' : d.snd ∈ S' := Finset.mem_erase.mpr ⟨hsnd_ne, hcond.2⟩
              have h1 : swap' a = ⟨d.symm, hcond.2⟩ := by
                rw [hsw_eq]; exact treeSwapOn_apply_of_adj B S a hcond.1 hcond.2
              have h2 : treeSwapOn B S' ⟨d, hdS'⟩ = ⟨d.symm, hsndS'⟩ :=
                treeSwapOn_apply_of_adj B S' ⟨d, hdS'⟩ hcond.1 hsndS'
              simp [Perm.mul_apply, h1, h2, e_split, rotOn, M.rot_fst, hsnd_ne]
            · have hcond' : ¬ (B.graph.Adj d.fst d.snd ∧ d.snd ∈ S') := fun h ↦
                hcond ⟨h.1, Finset.mem_of_mem_erase h.2⟩
              have h1 : swap' a = a := by
                rw [hsw_eq]; exact treeSwapOn_apply_of_not B S a hcond
              have h2 : treeSwapOn B S' ⟨d, hdS'⟩ = ⟨d, hdS'⟩ :=
                treeSwapOn_apply_of_not B S' ⟨d, hdS'⟩ hcond'
              simp [Perm.mul_apply, h1, h2, e_split, rotOn, M.rot_fst, a, hd_ne]
        · let a : DartsIn (T := T) S := ⟨d, by rw [hdx]; exact hxS⟩
          have ha_ne_px : a ≠ e_px := fun h ↦
            hpx_ne (hdx.symm.trans (congrArg (fun z : DartsIn (T := T) S ↦ z.1.fst) h)).symm
          change e_split ((rotOn M S * swap') a) = Sum.inr (rotX ⟨d, hdx⟩)
          have hsw : swap' a = a := by
            by_cases ha_xp : a = e_xp
            · rw [ha_xp]
              change treeSwapOn B S (Equiv.swap e_xp e_px e_xp) = e_xp
              rw [Equiv.swap_apply_left, treeSwapOn_apply_of_adj B S e_px hBxp.symm hxS]
              rfl
            · change treeSwapOn B S (Equiv.swap e_xp e_px a) = a
              rw [Equiv.swap_apply_of_ne_of_ne ha_xp ha_ne_px]
              apply treeSwapOn_apply_of_not
              rintro ⟨hadj, hsnd⟩
              have hds : d.snd = p := hx_uniq_B d.snd hsnd (hdx ▸ hadj)
              apply ha_xp
              apply Subtype.ext
              apply _root_.SimpleGraph.Dart.ext
              exact Prod.ext hdx hds
          simp [Perm.mul_apply, hsw, e_split, rotOn, rotX, M.rot_fst, a, hdx]
      have horb_S' : TauCeti.orbitCount (rotOn M S' * treeSwapOn B S') = 1 := by
        have hle : TauCeti.orbitCount (rotOn M S' * treeSwapOn B S') ≤ 1 :=
          TauCeti.orbitCount_le_one_iff.mpr hih
        have hpos : 0 < TauCeti.orbitCount (rotOn M S' * treeSwapOn B S') := by
          rw [TauCeti.orbitCount_def]
          have : Nonempty (Quotient (SameCycle.setoid (rotOn M S' * treeSwapOn B S'))) :=
            ⟨Quotient.mk _ ⟨⟨(p, x), hTxp.symm⟩, Finset.mem_erase.mpr ⟨hpx_ne, hpS⟩⟩⟩
          exact Nat.card_pos
        omega
      have horb_X : TauCeti.orbitCount rotX = 1 := by
        have hle : TauCeti.orbitCount rotX ≤ 1 := by
          rw [TauCeti.orbitCount_le_one_iff]
          intro a b
          obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq a.1 b.1 (a.2.trans b.2.symm)
          refine ⟨k, Subtype.ext ?_⟩
          exact (subtypePerm_zpow_coe M.rot _ k a).trans hk
        have hpos : 0 < TauCeti.orbitCount rotX := by
          rw [TauCeti.orbitCount_def]
          have : Nonempty (Quotient (SameCycle.setoid rotX)) :=
            ⟨Quotient.mk _ ⟨⟨(x, p), hTxp⟩, rfl⟩⟩
          exact Nat.card_pos
        omega
      have horb_psi0 : TauCeti.orbitCount (rotOn M S * swap') = 2 := by
        rw [← orbitCount_permCongr e_split, hconj, _root_.SimpleGraph.orbitCount_sumCongr,
          horb_S', horb_X]
      have hnot_sc : ¬ (rotOn M S * swap').SameCycle e_xp e_px := by
        intro hsc
        have hsc' := (sameCycle_permCongr_iff e_split (rotOn M S * swap') e_xp e_px).mpr hsc
        rw [hconj] at hsc'
        have h1 : e_split e_xp = Sum.inr ⟨⟨(x, p), hTxp⟩, rfl⟩ := by simp [e_split, e_xp]
        have h2 : e_split e_px =
            Sum.inl ⟨⟨(p, x), hTxp.symm⟩, Finset.mem_erase.mpr ⟨hpx_ne, hpS⟩⟩ := by
          simp [e_split, e_px, hpx_ne]
        rw [h1, h2] at hsc'
        exact _root_.SimpleGraph.not_sameCycle_sumCongr_inl_inr _ _ _ _ hsc'.symm
      have horb_psi : TauCeti.orbitCount (rotOn M S * treeSwapOn B S) = 1 := by
        have hm := TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle hnot_sc
        rw [← hpsi_eq, horb_psi0] at hm
        omega
      exact TauCeti.orbitCount_le_one_iff.mp (by omega)

/-! ### 4. Dual Spanning Tree Layered Tree Decomposition of Plane Triangulations -/

private lemma exists_layeredTreeDecomp_of_triangulation.{u} {V : Type u} [Finite V]
    {T : _root_.SimpleGraph V} (h2 : T.IsVertexConnected 2)
    (M : _root_.SimpleGraph.PlanarMap T)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (r : V) :
    ∃ (F : Type u) (_ : Finite F) (D : LayeredTreeDecomp T F 3), D.layer r = 0 := by
  classical
  let _ := Fintype.ofFinite V
  have hconn : T.Connected := h2.connected (by decide)
  have hnoiso : ∀ v : V, ∃ w : V, T.Adj v w := fun v ↦
    (T.degree_pos_iff_exists_adj v).mp (by have := h2.two_le_degree_of_two v; omega)
  let B := mkBFSTree hconn r
  have hBtree : B.graph.IsTree := B.isTree hconn
  have hBle : B.graph ≤ T := B.graph_le
  let F : Type u := Quotient (SameCycle.setoid M.facePerm)
  let _ : Finite T.Dart := M.finite_dart
  let _ : Finite F := Quotient.finite _
  obtain ⟨w₀, hw₀⟩ := hnoiso r
  let f₀ : F := Quotient.mk (SameCycle.setoid M.facePerm) ⟨(r, w₀), hw₀⟩
  let Tdual : _root_.SimpleGraph F :=
    { Adj := fun f₁ f₂ ↦ f₁ ≠ f₂ ∧
        ∃ d : T.Dart, ¬ B.graph.Adj d.fst d.snd ∧
          Quotient.mk (SameCycle.setoid M.facePerm) d = f₁ ∧
          Quotient.mk (SameCycle.setoid M.facePerm) d.symm = f₂
      symm := ⟨fun _ _ ⟨hne, d, hnb, h1, h2⟩ ↦
        ⟨hne.symm, d.symm, fun h ↦ hnb h.symm, h2, by simpa using h1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  -- Helper: applying `rotOn M S * treeSwapOn B S` stays in the same face or crosses a `Tdual` edge
  -- whenever the dart is not a `B`-edge leaving `S`.
  have hstep_face : ∀ (S : Finset V) (a : DartsIn (T := T) S),
      ¬ (B.graph.Adj a.1.fst a.1.snd ∧ a.1.snd ∉ S) →
      Quotient.mk (SameCycle.setoid M.facePerm) a.1 =
        Quotient.mk (SameCycle.setoid M.facePerm) ((rotOn M S * treeSwapOn B S) a).1 ∨
      Tdual.Adj (Quotient.mk (SameCycle.setoid M.facePerm) a.1)
        (Quotient.mk (SameCycle.setoid M.facePerm) ((rotOn M S * treeSwapOn B S) a).1) := by
    intro S a hnot_leave
    by_cases hB : B.graph.Adj a.1.fst a.1.snd
    · have hsnd : a.1.snd ∈ S := by
        by_contra hn; exact hnot_leave ⟨hB, hn⟩
      have hsw : treeSwapOn B S a = ⟨a.1.symm, hsnd⟩ := treeSwapOn_apply_of_adj B S a hB hsnd
      have hval : ((rotOn M S * treeSwapOn B S) a).1 = M.facePerm a.1 := by
        change M.rot (treeSwapOn B S a).1 = M.rot a.1.symm
        rw [hsw]
      rw [hval]
      exact Or.inl (Quotient.sound (show M.facePerm.SameCycle a.1 (M.facePerm a.1) from
        ⟨1, by simp⟩))
    · have hsw : treeSwapOn B S a = a :=
        treeSwapOn_apply_of_not B S a (fun h ↦ hB h.1)
      have hval : ((rotOn M S * treeSwapOn B S) a).1 = M.facePerm a.1.symm := by
        change M.rot (treeSwapOn B S a).1 = M.rot a.1.symm.symm
        rw [hsw, _root_.SimpleGraph.Dart.symm_symm]
      have hq : Quotient.mk (SameCycle.setoid M.facePerm) ((rotOn M S * treeSwapOn B S) a).1 =
          Quotient.mk (SameCycle.setoid M.facePerm) a.1.symm := by
        rw [hval]
        exact (Quotient.sound (show M.facePerm.SameCycle a.1.symm (M.facePerm a.1.symm) from
          ⟨1, by simp⟩)).symm
      rw [hq]
      by_cases heq : Quotient.mk (SameCycle.setoid M.facePerm) a.1 =
          Quotient.mk (SameCycle.setoid M.facePerm) a.1.symm
      · exact Or.inl heq
      · exact Or.inr ⟨heq, a.1, hB, rfl, rfl⟩
  -- Connectedness of `Tdual` from `singleCycle_rot_mul_treeSwap` on `Finset.univ`
  have hTdual_conn : Tdual.Connected := by
    have hψ_univ := singleCycle_rot_mul_treeSwap M B Finset.univ.card Finset.univ r
      rfl (Finset.mem_univ r)
      (fun u _ hne ↦ by rw [_root_.SimpleGraph.dist_self]; exact hconn.pos_dist_of_ne hne.symm)
      (fun u _ hne ↦ ⟨hne, Finset.mem_univ _⟩)
    have : Nonempty F := ⟨f₀⟩
    refine ⟨fun f₁ f₂ ↦ ?_⟩
    induction f₁ using Quotient.inductionOn with | _ d₁ =>
    induction f₂ using Quotient.inductionOn with | _ d₂ =>
    let a₁ : DartsIn (T := T) Finset.univ := ⟨d₁, Finset.mem_univ _⟩
    let a₂ : DartsIn (T := T) Finset.univ := ⟨d₂, Finset.mem_univ _⟩
    obtain ⟨k, hk⟩ := (hψ_univ a₁ a₂).exists_nat_pow_eq
    have hreach : ∀ j : ℕ,
        Tdual.Reachable (Quotient.mk (SameCycle.setoid M.facePerm) a₁.1)
          (Quotient.mk (SameCycle.setoid M.facePerm)
            (((rotOn M Finset.univ * treeSwapOn B Finset.univ) ^ j) a₁).1) := by
      intro j
      induction j with
      | zero => exact .refl _
      | succ j ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases hstep_face Finset.univ _ (fun h ↦ h.2 (Finset.mem_univ _)) with heq | hadj
        · exact heq ▸ ih
        · exact ih.trans hadj.reachable
    simpa [hk] using hreach k
  -- Edge count of `Tdual` via Euler's formula `M.euler_eq_two`
  have hTdual_tree : Tdual.IsTree := by
    apply isTree_of_connected_of_ncard_edgeSet_le hTdual_conn
    have hF_card : Nat.card F = TauCeti.orbitCount (T.dartSymmPerm * M.rot) := by
      rw [← orbitCount_mul_comm M.rot T.dartSymmPerm, ← M.facePerm_def, TauCeti.orbitCount_def]
    have hrot_card : TauCeti.orbitCount M.rot = Fintype.card V := M.orbitCount_rot_eq_card hnoiso
    have hdart_card : Nat.card T.Dart = 2 * T.edgeSet.ncard := card_dart_eq_two_mul_ncard_edgeSet T
    have hsymm_card : TauCeti.orbitCount T.dartSymmPerm = T.edgeSet.ncard :=
      orbitCount_dartSymmPerm_eq_ncard_edgeSet T
    have hB_card : B.graph.edgeSet.ncard + 1 = Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using hBtree.ncard_edgeSet_add_one
    have heuler := M.euler_eq_two
    rw [hrot_card, hsymm_card, ← hF_card, hdart_card] at heuler
    -- Surject `(T.edgeSet \ B.graph.edgeSet)` onto `Tdual.edgeSet`
    let φ : ↑(T.edgeSet \ B.graph.edgeSet) → Sym2 F := fun e ↦
      e.1.lift ⟨fun u v ↦
        if h : T.Adj u v then
          s(Quotient.mk (SameCycle.setoid M.facePerm) (⟨(u, v), h⟩ : T.Dart),
            Quotient.mk (SameCycle.setoid M.facePerm) (⟨(v, u), h.symm⟩ : T.Dart))
        else s(f₀, f₀), fun u v ↦ by
        by_cases h : T.Adj u v
        · simp [h, h.symm, Sym2.eq_swap]
        · have h' : ¬ T.Adj v u := fun hv ↦ h hv.symm
          simp [h, h']⟩
    have hsub : Tdual.edgeSet ⊆ Set.range φ := by
      intro e he
      induction e using Sym2.ind with | _ f₁ f₂ =>
      obtain ⟨_, d, hnb, rfl, rfl⟩ := he
      have hmem : s(d.fst, d.snd) ∈ T.edgeSet \ B.graph.edgeSet := ⟨d.adj, hnb⟩
      refine ⟨⟨s(d.fst, d.snd), hmem⟩, ?_⟩
      change (if h : T.Adj d.fst d.snd then
        s(Quotient.mk (SameCycle.setoid M.facePerm) (⟨(d.fst, d.snd), h⟩ : T.Dart),
          Quotient.mk (SameCycle.setoid M.facePerm) (⟨(d.snd, d.fst), h.symm⟩ : T.Dart))
        else s(f₀, f₀)) = _
      have hd1 : (⟨(d.fst, d.snd), d.adj⟩ : T.Dart) = d := by cases d; rfl
      have hd2 : (⟨(d.snd, d.fst), d.adj.symm⟩ : T.Dart) = d.symm := by cases d; rfl
      rw [dite_eq_left d.adj, hd1, hd2]
    have hle_diff : Tdual.edgeSet.ncard ≤ (T.edgeSet \ B.graph.edgeSet).ncard := by
      calc Tdual.edgeSet.ncard
          ≤ (Set.range φ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ Nat.card ↑(T.edgeSet \ B.graph.edgeSet) := ncard_range_le φ
        _ = (T.edgeSet \ B.graph.edgeSet).ncard := by rw [Set.ncard_def, Nat.card_coe_set_eq]; rfl
    have hdiff_eq : (T.edgeSet \ B.graph.edgeSet).ncard + B.graph.edgeSet.ncard =
        T.edgeSet.ncard := by
      rw [Set.ncard_sdiff_add_ncard_of_subset (_root_.SimpleGraph.edgeSet_mono hBle)
        (Set.toFinite _)]
    omega
  -- Define bags and verify all `LayeredTreeDecomp T F 3` axioms
  let bag : F → Set V := fun f ↦
    {x : V | ∃ d : T.Dart, Quotient.mk (SameCycle.setoid M.facePerm) d = f ∧ x ∈ B.rootAnc d.fst}
  refine ⟨F, inferInstance,
    { tree := Tdual
      isTree := hTdual_tree
      bag := bag
      layer := fun v ↦ T.dist r v
      adj_layer := fun u v huv ↦ by
        have h1 : T.dist r u ≤ T.dist r v + 1 := by
          obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r v
          have := T.dist_le (p.concat huv.symm)
          rw [_root_.SimpleGraph.Walk.length_concat, hp] at this; exact this
        have h2 : T.dist r v ≤ T.dist r u + 1 := by
          obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r u
          have := T.dist_le (p.concat huv)
          rw [_root_.SimpleGraph.Walk.length_concat, hp] at this; exact this
        exact ⟨h1, h2⟩
      cover_vert := fun v ↦ by
        obtain ⟨w, hw⟩ := hnoiso v
        exact ⟨Quotient.mk _ ⟨(v, w), hw⟩, ⟨(v, w), hw⟩, rfl, B.self_mem_rootAnc v⟩
      cover_edge := fun u v huv ↦ by
        let d : T.Dart := ⟨(u, v), huv⟩
        refine ⟨Quotient.mk (SameCycle.setoid M.facePerm) d, ⟨d, rfl, B.self_mem_rootAnc u⟩,
          ⟨M.facePerm d, (Quotient.sound (show M.facePerm.SameCycle d (M.facePerm d) from
            ⟨1, by simp⟩)).symm, ?_⟩⟩
        rw [M.facePerm_fst]; exact B.self_mem_rootAnc v
      running_inter := fun v x y ↦ ?_
      layered_width := fun f ℓ ↦ ?_ }, _root_.SimpleGraph.dist_self⟩
  · -- Running intersection via `singleCycle_rot_mul_treeSwap` on `B.subtreeFinset v`
    let S := B.subtreeFinset v
    have hvS : v ∈ S := (B.mem_subtreeFinset v v).mpr (B.self_mem_rootAnc v)
    have hψ_S := singleCycle_rot_mul_treeSwap M B S.card S v rfl hvS
      (fun u hu hne ↦ (B.dist_le_of_mem_rootAnc ((B.mem_subtreeFinset v u).mp hu)).2 hne.symm)
      (fun u hu hne ↦ B.subtree_parent_closed v u hu hne)
    let ψ := rotOn M S * treeSwapOn B S
    let Gv := Tdual.induce {f : F | v ∈ bag f}
    have hmem_bag : ∀ a : DartsIn (T := T) S,
        v ∈ bag (Quotient.mk (SameCycle.setoid M.facePerm) a.1) := fun a ↦
      ⟨a.1, rfl, (B.mem_subtreeFinset v a.1.fst).mp a.2⟩
    let qOf : DartsIn (T := T) S → {f : F | v ∈ bag f} := fun a ↦
      ⟨Quotient.mk (SameCycle.setoid M.facePerm) a.1, hmem_bag a⟩
    have hstep_ind : ∀ a : DartsIn (T := T) S,
        ¬ (B.graph.Adj a.1.fst a.1.snd ∧ a.1.snd ∉ S) →
        Gv.Reachable (qOf a) (qOf (ψ a)) := by
      intro a hnl
      rcases hstep_face S a hnl with heq | hadj
      · have hqeq : qOf a = qOf (ψ a) := Subtype.ext heq
        rw [hqeq]
      · exact (_root_.SimpleGraph.Adj.reachable (show Gv.Adj (qOf a) (qOf (ψ a)) from hadj))
    -- Find darts `ax, ay : DartsIn S` realizing `x` and `y`
    obtain ⟨dx, hdx_q, hdx_anc⟩ := x.2
    obtain ⟨dy, hdy_q, hdy_anc⟩ := y.2
    let ax : DartsIn (T := T) S := ⟨dx, (B.mem_subtreeFinset v dx.fst).mpr hdx_anc⟩
    let ay : DartsIn (T := T) S := ⟨dy, (B.mem_subtreeFinset v dy.fst).mpr hdy_anc⟩
    have hqx : qOf ax = x := Subtype.ext hdx_q
    have hqy : qOf ay = y := Subtype.ext hdy_q
    rw [← hqx, ← hqy]
    by_cases hvr : v = r
    · -- No `B`-edge leaves `S = Sub_B r` because `r` has no parent edge
      obtain ⟨k, hk⟩ := (hψ_S ax ay).exists_nat_pow_eq
      suffices h : ∀ j : ℕ, Gv.Reachable (qOf ax) (qOf ((ψ ^ j) ax)) by
        rw [← hk]; exact h k
      intro j
      induction j with
      | zero => exact .refl _
      | succ j ih =>
        rw [pow_succ', Perm.mul_apply]
        refine ih.trans (hstep_ind _ ?_)
        rintro ⟨hadj, hsnd⟩
        obtain ⟨_, hne_r, _⟩ := B.subtree_boundary v _ _ ((ψ ^ j) ax).2 hsnd hadj
        exact hne_r hvr
    · -- Unique leaving dart `e_v = (v, B.parent v)`; start the single cycle right after `e_v`
      let e_v : DartsIn (T := T) S := ⟨⟨(v, B.parent v), B.parent_adj v hvr⟩, hvS⟩
      let s₀ : DartsIn (T := T) S := ψ e_v
      let _ : Finite (DartsIn (T := T) S) := Finite.of_injective Subtype.val Subtype.val_injective
      let m := Function.minimalPeriod ψ s₀
      have hm_pos : 0 < m :=
        Function.minimalPeriod_pos_of_mem_periodicPts (ψ.injective.mem_periodicPts s₀)
      have hper : (ψ ^ m) s₀ = s₀ := by
        rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
      have hne_ev : ∀ j : ℕ, j < m - 1 → (ψ ^ j) s₀ ≠ e_v := by
        intro j hj heq
        have hstep1 : (ψ ^ (j + 1)) s₀ = s₀ := by
          rw [pow_succ', Perm.mul_apply, heq]
        have hper_pt : Function.IsPeriodicPt ψ (j + 1) s₀ := by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hstep1
        have hle := hper_pt.minimalPeriod_le (Nat.succ_pos j)
        omega
      have hreach_s₀ : ∀ j : ℕ, j < m → Gv.Reachable (qOf s₀) (qOf ((ψ ^ j) s₀)) := by
        intro j
        induction j with
        | zero => intro _; exact .refl _
        | succ j ih =>
          intro hj
          rw [pow_succ', Perm.mul_apply]
          refine (ih (by omega)).trans (hstep_ind _ ?_)
          rintro ⟨hadj, hsnd⟩
          obtain ⟨hfst, _, hsnd_eq⟩ := B.subtree_boundary v _ _ ((ψ ^ j) s₀).2 hsnd hadj
          apply hne_ev j (by omega)
          apply Subtype.ext
          apply _root_.SimpleGraph.Dart.ext
          exact Prod.ext hfst hsnd_eq
      have hreach_any : ∀ a : DartsIn (T := T) S, Gv.Reachable (qOf s₀) (qOf a) := by
        intro a
        obtain ⟨k, hk⟩ := (hψ_S s₀ a).exists_nat_pow_eq
        have hpow_mod : (ψ ^ (k % m)) s₀ = a := by
          rw [pow_mod_of_pow_eq ψ hper k, hk]
        rw [← hpow_mod]
        exact hreach_s₀ (k % m) (Nat.mod_lt k hm_pos)
      exact (hreach_any ax).symm.trans (hreach_any ay)
  · -- Layered width at most `3`: every face has at most `3` darts
    induction f using Quotient.inductionOn with | _ d₀ =>
    have hsub : {v : V | v ∈ bag (Quotient.mk _ d₀) ∧ T.dist r v = ℓ} ⊆
        ⋃ i : Fin 3, {v : V | v ∈ B.rootAnc ((M.facePerm ^ i.1) d₀).fst ∧ T.dist r v = ℓ} := by
      rintro v ⟨⟨d, hdq, hv_anc⟩, hdist⟩
      have hsc : M.facePerm.SameCycle d₀ d := (Quotient.exact hdq).symm
      obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
      have hpow_mod : (M.facePerm ^ (k % 3)) d₀ = d := by
        rw [pow_mod_of_pow_eq M.facePerm (htri d₀) k, hk]
      refine Set.mem_iUnion.mpr ⟨⟨k % 3, Nat.mod_lt k (by omega)⟩, ?_⟩
      exact ⟨hpow_mod.symm ▸ hv_anc, hdist⟩
    have hbi : (⋃ i : Fin 3,
        {v : V | v ∈ B.rootAnc ((M.facePerm ^ i.1) d₀).fst ∧ T.dist r v = ℓ}).ncard ≤ 3 := by
      let S_i : Fin 3 → Set V := fun i ↦
        {v : V | v ∈ B.rootAnc ((M.facePerm ^ i.1) d₀).fst ∧ T.dist r v = ℓ}
      have hunion : (⋃ i : Fin 3, S_i i) = S_i 0 ∪ (S_i 1 ∪ S_i 2) := by
        ext v; simp only [Set.mem_iUnion, Set.mem_union]
        constructor
        · rintro ⟨i, hi⟩; fin_cases i
          · exact Or.inl hi
          · exact Or.inr (Or.inl hi)
          · exact Or.inr (Or.inr hi)
        · rintro (h | h | h)
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
      rw [show (⋃ i : Fin 3, {v : V | v ∈ B.rootAnc ((M.facePerm ^ i.1) d₀).fst ∧ T.dist r v = ℓ}) =
          S_i 0 ∪ (S_i 1 ∪ S_i 2) from hunion]
      have h0 : (S_i 0).ncard ≤ 1 := B.rootAnc_layer_subsingleton _ ℓ
      have h1 : (S_i 1).ncard ≤ 1 := B.rootAnc_layer_subsingleton _ ℓ
      have h2' : (S_i 2).ncard ≤ 1 := B.rootAnc_layer_subsingleton _ ℓ
      calc (S_i 0 ∪ (S_i 1 ∪ S_i 2)).ncard
          ≤ (S_i 0).ncard + (S_i 1 ∪ S_i 2).ncard := Set.ncard_union_le _ _
        _ ≤ (S_i 0).ncard + ((S_i 1).ncard + (S_i 2).ncard) :=
            Nat.add_le_add_left (Set.ncard_union_le _ _) _
        _ ≤ 3 := by omega
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hbi

end BFSDualTree

/-! ### 5. Cut-Vertex (`1`-Sum) and Connected-Component Induction for All Planar Graphs -/

private lemma isWagnerPlanar_induce {V : Type*} {G : _root_.SimpleGraph V}
    (hW : G.IsWagnerPlanar) (S : Set V) : (G.induce S).IsWagnerPlanar :=
  hW.of_isMinor (_root_.SimpleGraph.IsMinor.of_injective_of_adj Subtype.val_injective
    (fun _ _ h ↦ h))

/-- In a connected graph `G`, if `S` is a union of connected components of `G - w` together with
`w`, then `G.induce S` is connected. -/
private lemma connected_induce_of_cutVertex_union {V : Type*} {G : _root_.SimpleGraph V}
    (hconn : G.Connected) {w : V} {S : Set V} (hw : w ∈ S)
    (hclosed : ∀ u v : V, u ∈ S → u ≠ w → v ≠ w → G.Adj u v → v ∈ S) :
    (G.induce S).Connected := by
  have hreach_w : ∀ {u z : V} (p : G.Walk u z) (hz : z = w) (hu : u ∈ S),
      (G.induce S).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro u z p
    induction p with
    | nil =>
      intro hz hu; subst hz; exact .refl _
    | @cons x y z hxy rest ih =>
      intro hz hxS
      by_cases hxw : x = w
      · subst hxw; exact .refl _
      · by_cases hyw : y = w
        · subst hyw
          exact _root_.SimpleGraph.Adj.reachable
            (show (G.induce S).Adj ⟨x, hxS⟩ ⟨y, hw⟩ from hxy)
        · have hyS : y ∈ S := hclosed x y hxS hxw hyw hxy
          exact (_root_.SimpleGraph.Adj.reachable
            (show (G.induce S).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from hxy)).trans (ih hz hyS)
  have : Nonempty S := ⟨⟨w, hw⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨pa⟩ := hconn.preconnected a.1 w
  obtain ⟨pb⟩ := hconn.preconnected b.1 w
  exact (hreach_w pa rfl a.2).trans (hreach_w pb rfl b.2).symm

private lemma exists_layeredTreeDecomp_connected_of_isWagnerPlanar.{u} :
    ∀ (n : ℕ) (V : Type u) [Finite V] (G : _root_.SimpleGraph V),
      Nat.card V = n → G.Connected → G.IsWagnerPlanar → ∀ r : V,
      ∃ (ι : Type u) (_ : Finite ι) (D : LayeredTreeDecomp G ι 3), D.layer r = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hconn hW r
    by_cases hle2 : Nat.card V ≤ 2
    · let D0 : LayeredTreeDecomp G PUnit 3 :=
        LayeredTreeDecomp.mono (by omega : 1 ≤ 3) (LayeredTreeDecomp.ofCardLeTwo G hle2 r)
      let e : PUnit ≃ ULift.{u} PUnit := Equiv.ulift.symm
      refine ⟨ULift.{u} PUnit, inferInstance, reindexTree e D0, ?_⟩
      rw [reindexTree_layer, LayeredTreeDecomp.mono_layer]
      exact LayeredTreeDecomp.ofCardLeTwo_layer_root G hle2 r
    · classical
      let _ := Fintype.ofFinite V
      have hfc : Fintype.card V = n := by rwa [← Nat.card_eq_fintype_card]
      by_cases h2 : G.IsVertexConnected 2
      · obtain ⟨H, hGH, _, h2H, ⟨MH⟩⟩ :=
          _root_.SimpleGraph.exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected h2 hW
        obtain ⟨T, MT, hHT, h2T, htri⟩ := exists_triangulated_planarMap h2H MH
        obtain ⟨F, hFfin, DT, hDr⟩ := exists_layeredTreeDecomp_of_triangulation h2T MT htri r
        exact ⟨F, hFfin, DT.ofLe (hGH.trans hHT), by rw [LayeredTreeDecomp.ofLe_layer]; exact hDr⟩
      · have hex_cut : ∃ w : V, ¬ (G.induce ({w}ᶜ : Set V)).Connected := by
          by_contra hall
          push Not at hall
          exact h2 ((_root_.SimpleGraph.isVertexConnected_two_iff_card G).mpr ⟨by omega, hall⟩)
        obtain ⟨w, hnot_conn⟩ := hex_cut
        let Gw := G.induce ({w}ᶜ : Set V)
        have hcompl_ne : ({w}ᶜ : Set V).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hsub : Set.univ ⊆ ({w} : Set V) := fun x _ ↦ by
            by_contra hxw; exact Set.notMem_empty x (hemp ▸ hxw)
          have hle1 : Nat.card V ≤ 1 := by
            rw [← Set.ncard_univ]
            exact (Set.ncard_le_ncard hsub (Set.finite_singleton w)).trans (by simp)
          omega
        have : Nonempty ({w}ᶜ : Set V) := hcompl_ne.to_subtype
        have hex_pair : ∃ x₀ y₀ : ({w}ᶜ : Set V), ¬ Gw.Reachable x₀ y₀ ∧ (r ≠ w → x₀.1 = r) := by
          by_cases hrw : r = w
          · have hnot_pre : ¬ Gw.Preconnected := fun hpre ↦ hnot_conn ⟨hpre⟩
            unfold _root_.SimpleGraph.Preconnected at hnot_pre
            push Not at hnot_pre
            obtain ⟨x₀, y₀, hnr⟩ := hnot_pre
            exact ⟨x₀, y₀, hnr, fun h ↦ (h hrw).elim⟩
          · let x₀ : ({w}ᶜ : Set V) := ⟨r, hrw⟩
            have hex_y : ∃ y₀ : ({w}ᶜ : Set V), ¬ Gw.Reachable x₀ y₀ := by
              by_contra hall
              push Not at hall
              exact hnot_conn ⟨fun a b ↦ (hall a).symm.trans (hall b)⟩
            obtain ⟨y₀, hy₀⟩ := hex_y
            exact ⟨x₀, y₀, hy₀, fun _ ↦ rfl⟩
        obtain ⟨x₀, y₀, hnr, hx₀r⟩ := hex_pair
        let C := Gw.connectedComponentMk x₀
        let V₁ : Set V := {u : V | u = w ∨ ∃ hu : u ≠ w, Gw.connectedComponentMk ⟨u, hu⟩ = C}
        let V₂ : Set V := {u : V | u = w ∨ ∃ hu : u ≠ w, Gw.connectedComponentMk ⟨u, hu⟩ ≠ C}
        have hw₁ : w ∈ V₁ := Or.inl rfl
        have hw₂ : w ∈ V₂ := Or.inl rfl
        have hr₁ : r ∈ V₁ := by
          by_cases hrw : r = w
          · exact Or.inl hrw
          · refine Or.inr ⟨hrw, ?_⟩
            have hxr : (⟨r, hrw⟩ : ({w}ᶜ : Set V)) = x₀ := Subtype.ext (hx₀r hrw).symm
            rw [hxr]
        have hcov : V₁ ∪ V₂ = Set.univ := by
          ext u
          simp only [Set.mem_union, Set.mem_univ, iff_true, V₁, V₂, Set.mem_ofPred_eq]
          by_cases huw : u = w
          · exact Or.inl (Or.inl huw)
          · by_cases hC : Gw.connectedComponentMk ⟨u, huw⟩ = C
            · exact Or.inl (Or.inr ⟨huw, hC⟩)
            · exact Or.inr (Or.inr ⟨huw, hC⟩)
        have hinter : V₁ ∩ V₂ = {w} := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, V₁, V₂, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h1 | ⟨_, h1⟩, h2 | ⟨_, h2⟩⟩
            · exact h1
            · exact h1
            · exact h2
            · exact (h2 h1).elim
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        have hno_cross : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂) := by
          intro u v huv
          by_cases huw : u = w
          · subst huw
            rcases (hcov ▸ Set.mem_univ v) with hv1 | hv2
            · exact Or.inl ⟨hw₁, hv1⟩
            · exact Or.inr ⟨hw₂, hv2⟩
          · by_cases hvw : v = w
            · subst hvw
              rcases (hcov ▸ Set.mem_univ u) with hu1 | hu2
              · exact Or.inl ⟨hu1, hw₁⟩
              · exact Or.inr ⟨hu2, hw₂⟩
            · have heqC : Gw.connectedComponentMk ⟨u, huw⟩ = Gw.connectedComponentMk ⟨v, hvw⟩ :=
                _root_.SimpleGraph.ConnectedComponent.eq.mpr
                  (_root_.SimpleGraph.Adj.reachable (show Gw.Adj ⟨u, huw⟩ ⟨v, hvw⟩ from huv))
              by_cases hC : Gw.connectedComponentMk ⟨u, huw⟩ = C
              · exact Or.inl ⟨Or.inr ⟨huw, hC⟩, Or.inr ⟨hvw, heqC.symm.trans hC⟩⟩
              · exact Or.inr ⟨Or.inr ⟨huw, hC⟩, Or.inr ⟨hvw, heqC.symm ▸ hC⟩⟩
        have hV₁_conn : (G.induce V₁).Connected := by
          refine connected_induce_of_cutVertex_union hconn hw₁ (fun u v hu huw hvw huv ↦ ?_)
          rcases hu with rfl | ⟨_, hC⟩
          · exact (huw rfl).elim
          · have heqC : Gw.connectedComponentMk ⟨u, huw⟩ = Gw.connectedComponentMk ⟨v, hvw⟩ :=
              _root_.SimpleGraph.ConnectedComponent.eq.mpr
                (_root_.SimpleGraph.Adj.reachable (show Gw.Adj ⟨u, huw⟩ ⟨v, hvw⟩ from huv))
            exact Or.inr ⟨hvw, heqC.symm.trans hC⟩
        have hV₂_conn : (G.induce V₂).Connected := by
          refine connected_induce_of_cutVertex_union hconn hw₂ (fun u v hu huw hvw huv ↦ ?_)
          rcases hu with rfl | ⟨_, hC⟩
          · exact (huw rfl).elim
          · have heqC : Gw.connectedComponentMk ⟨u, huw⟩ = Gw.connectedComponentMk ⟨v, hvw⟩ :=
              _root_.SimpleGraph.ConnectedComponent.eq.mpr
                (_root_.SimpleGraph.Adj.reachable (show Gw.Adj ⟨u, huw⟩ ⟨v, hvw⟩ from huv))
            exact Or.inr ⟨hvw, heqC.symm ▸ hC⟩
        have hy₀_not_V₁ : y₀.1 ∉ V₁ := by
          rintro (hyw | ⟨hyw, hC⟩)
          · exact y₀.2 hyw
          · exact hnr (_root_.SimpleGraph.ConnectedComponent.eq.mp hC).symm
        have hx₀_not_V₂ : x₀.1 ∉ V₂ := by
          rintro (hxw | ⟨hxw, hC⟩)
          · exact x₀.2 hxw
          · exact hC rfl
        have hcard₁ : Nat.card V₁ < n := by
          rw [← hcard, Nat.card_coe_set_eq, ← Set.ncard_univ]
          exact Set.ncard_lt_ncard
            (Set.ssubset_univ_iff.mpr fun h ↦ hy₀_not_V₁ (h ▸ Set.mem_univ _))
            (Set.toFinite _)
        have hcard₂ : Nat.card V₂ < n := by
          rw [← hcard, Nat.card_coe_set_eq, ← Set.ncard_univ]
          exact Set.ncard_lt_ncard
            (Set.ssubset_univ_iff.mpr fun h ↦ hx₀_not_V₂ (h ▸ Set.mem_univ _))
            (Set.toFinite _)
        obtain ⟨ι₁, hfin₁, D₁, hD₁r⟩ :=
          ih (Nat.card V₁) hcard₁ V₁ (G.induce V₁) rfl hV₁_conn (isWagnerPlanar_induce hW V₁)
            ⟨r, hr₁⟩
        obtain ⟨ι₂, hfin₂, D₂, hD₂w⟩ :=
          ih (Nat.card V₂) hcard₂ V₂ (G.induce V₂) rfl hV₂_conn (isWagnerPlanar_induce hW V₂)
            ⟨w, hw₂⟩
        let D := LayeredTreeDecomp.glueAtVertex hw₁ hw₂ hcov hinter hno_cross D₁ D₂ hD₂w
        refine ⟨ι₁ ⊕ ι₂, inferInstance, D, ?_⟩
        rw [LayeredTreeDecomp.glueAtVertex_layer_left hw₁ hw₂ hcov hinter hno_cross D₁ D₂ hD₂w
          hr₁, hD₁r]

/-- Every finite Wagner-planar simple graph admits a finite layered tree decomposition of layered
width at most `3` (Dujmović–Morin–Wood 2017, Theorem 12). -/
theorem exists_layeredTreeDecomp_of_isWagnerPlanar.{u} {V : Type u} [Finite V]
    {G : _root_.SimpleGraph V} (hW : G.IsWagnerPlanar) :
    ∃ (ι : Type u) (_ : Finite ι), Nonempty (LayeredTreeDecomp G ι 3) := by
  suffices h : ∀ (n : ℕ) (W : Type u) [Finite W] (H : _root_.SimpleGraph W),
      Nat.card W = n → H.IsWagnerPlanar →
      ∃ (ι : Type u) (_ : Finite ι), Nonempty (LayeredTreeDecomp H ι 3) from
    h (Nat.card V) V G rfl hW
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hcard hWH
    by_cases hne : Nonempty W
    · classical
      obtain ⟨v₀⟩ := hne
      have : Nonempty W := ⟨v₀⟩
      let V₁ : Set W := (H.connectedComponentMk v₀).supp
      let V₂ : Set W := V₁ᶜ
      have hmemV₁ : ∀ x : W, x ∈ V₁ ↔ H.Reachable x v₀ := fun x ↦ by
        change H.connectedComponentMk x = H.connectedComponentMk v₀ ↔ H.Reachable x v₀
        exact _root_.SimpleGraph.ConnectedComponent.eq
      by_cases hV₂ : V₂ = ∅
      · have hconn : H.Connected := ⟨fun a b ↦ by
          have ha : a ∈ V₁ := by
            by_contra hna; exact Set.notMem_empty a (hV₂ ▸ hna)
          have hb : b ∈ V₁ := by
            by_contra hnb; exact Set.notMem_empty b (hV₂ ▸ hnb)
          exact ((hmemV₁ a).mp ha).trans ((hmemV₁ b).mp hb).symm⟩
        obtain ⟨ι, hfin, D, _⟩ :=
          exists_layeredTreeDecomp_connected_of_isWagnerPlanar n W H hcard hconn hWH v₀
        exact ⟨ι, hfin, ⟨D⟩⟩
      · have hV₂_ne : V₂.Nonempty := Set.nonempty_iff_ne_empty.mpr hV₂
        obtain ⟨y₀, hy₀⟩ := hV₂_ne
        have hv₀ : v₀ ∈ V₁ := (hmemV₁ v₀).mpr (.refl _)
        have hV₁_conn : (H.induce V₁).Connected := by
          have : Nonempty V₁ := ⟨⟨v₀, hv₀⟩⟩
          refine ⟨fun a b ↦ ?_⟩
          have hab : H.Reachable a.1 b.1 :=
            ((hmemV₁ a.1).mp a.2).trans ((hmemV₁ b.1).mp b.2).symm
          obtain ⟨p⟩ := hab
          exact ⟨p.induce V₁ fun z hz ↦ by
            have hza : H.Reachable z a.1 := ⟨(p.takeUntil z hz).reverse⟩
            exact (hmemV₁ z).mpr (hza.trans ((hmemV₁ a.1).mp a.2))⟩
        have hcard₁ : Nat.card V₁ < n := by
          rw [← hcard, Nat.card_coe_set_eq, ← Set.ncard_univ]
          exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun h ↦ hy₀ (h ▸ Set.mem_univ _))
            (Set.toFinite _)
        have hcard₂ : Nat.card V₂ < n := by
          rw [← hcard, Nat.card_coe_set_eq, ← Set.ncard_univ]
          exact Set.ncard_lt_ncard
            (Set.ssubset_univ_iff.mpr fun h ↦ (h ▸ Set.mem_univ v₀) hv₀) (Set.toFinite _)
        obtain ⟨ι₁, hfin₁, D₁, _⟩ :=
          exists_layeredTreeDecomp_connected_of_isWagnerPlanar (Nat.card V₁) V₁ (H.induce V₁) rfl
            hV₁_conn (isWagnerPlanar_induce hWH V₁) ⟨v₀, hv₀⟩
        obtain ⟨ι₂, hfin₂, ⟨D₂⟩⟩ :=
          ih (Nat.card V₂) hcard₂ V₂ (H.induce V₂) rfl (isWagnerPlanar_induce hWH V₂)
        have hno_cross : ∀ ⦃u v : W⦄, H.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂) := by
          intro u v huv
          have heq : H.connectedComponentMk u = H.connectedComponentMk v :=
            _root_.SimpleGraph.ConnectedComponent.eq.mpr huv.reachable
          by_cases hu : u ∈ V₁
          · exact Or.inl ⟨hu, by
              change H.connectedComponentMk v = H.connectedComponentMk v₀
              rw [← heq]; exact hu⟩
          · refine Or.inr ⟨hu, fun hv ↦ hu ?_⟩
            change H.connectedComponentMk u = H.connectedComponentMk v₀
            rw [heq]; exact hv
        exact ⟨ι₁ ⊕ ι₂, inferInstance,
          ⟨LayeredTreeDecomp.disjointUnion (Set.union_compl_self V₁) disjoint_compl_right
            hno_cross D₁ D₂⟩⟩
    · refine ⟨ULift.{u} PUnit, inferInstance, ⟨?_⟩⟩
      exact
        { tree := (⊥ : _root_.SimpleGraph (ULift.{u} PUnit))
          isTree := ⟨⟨fun a b ↦ by cases a; cases b; exact .refl _⟩, fun _ p hp ↦ by
            cases p with
            | nil => exact hp.ne_nil rfl
            | cons h _ => cases h⟩
          bag := fun _ ↦ ∅
          layer := fun w ↦ (hne ⟨w⟩).elim
          adj_layer := fun u _ _ ↦ (hne ⟨u⟩).elim
          cover_vert := fun w ↦ (hne ⟨w⟩).elim
          cover_edge := fun u _ _ ↦ (hne ⟨u⟩).elim
          running_inter := fun w _ _ ↦ (hne ⟨w⟩).elim
          layered_width := fun _ _ ↦ by simp }

/-- Every finite Wagner-planar simple graph has twin-width at most `3081`. -/
theorem hasTwinWidthLe_of_isWagnerPlanar {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (hW : G.IsWagnerPlanar) :
    G.HasTwinWidthLe 3081 := by
  let _ := Fintype.ofFinite V
  obtain ⟨ι, _, ⟨D⟩⟩ := exists_layeredTreeDecomp_of_isWagnerPlanar hW
  exact hasTwinWidthLe_of_layeredTreeDecomp D

/-- **Bounded twin-width of planar graphs** (Bonnet–Kim–Thomassé–Watrigant, *J. ACM* 2022,
Theorem 6.3): there exists a universal constant `d : ℕ` such that every finite Wagner-planar
simple graph has twin-width at most `d`. -/
theorem exists_twinWidth_bound_of_isWagnerPlanar :
    ∃ d : ℕ, ∀ {V : Type*} [Fintype V] (G : _root_.SimpleGraph V),
      G.IsWagnerPlanar → G.HasTwinWidthLe d :=
  ⟨3081, fun _ hW ↦ hasTwinWidthLe_of_isWagnerPlanar hW⟩

end PaperLib.SimpleGraph
