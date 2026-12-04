module

public import PaperLib.Combinatorics.Enumerative.OrderedTuplePartition.Basic
public import PaperLib.Combinatorics.SimpleGraph.PolymerModel.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Pinned Spanning-Tree Decomposition Equivalence

Combinatorial bijection between rooted spanning trees on `Fin (m + 1)` with `d` components
after deleting vertex `0`, and `d`-tuple decompositions of `Fin m` into vertex-disjoint
subtrees adjacent to `0`.

## Main declarations

- **Incompatible polymer neighborhoods**: `PaperLib.SimpleGraph.incompatFinset`,
  `PaperLib.SimpleGraph.incompatFinset_def`, `PaperLib.SimpleGraph.mem_incompatFinset`,
  `PaperLib.SimpleGraph.self_mem_incompatFinset`, `PaperLib.SimpleGraph.incompatFinset_symm`,
  `PaperLib.SimpleGraph.mem_incompatFinset_ofCompat`.
- **Tree-splitting decomposition**: `PaperLib.SimpleGraph.treeDeleteZeroGraph`,
  `PaperLib.SimpleGraph.treeDeleteZeroGraph_adj`, `PaperLib.PolymerModel.rootSwapEquiv`,
  `PaperLib.PolymerModel.rootSwapEquiv_def`, `PaperLib.PolymerModel.rootSwapEquiv_zero`,
  `PaperLib.SimpleGraph.spanningTreeComponentEquiv`.
-/

public section

open scoped Nat BigOperators

namespace PaperLib.PolymerModel

/-- Relabeling `Fin n` that swaps `0` and `a₀`. -/
def rootSwapEquiv {n : ℕ} (hn : 1 ≤ n) (a₀ : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, hn⟩ a₀

/-- Definitional unfolding of `rootSwapEquiv`. -/
lemma rootSwapEquiv_def {n : ℕ} (hn : 1 ≤ n) (a₀ : Fin n) :
    rootSwapEquiv hn a₀ = Equiv.swap ⟨0, hn⟩ a₀ := by rfl

@[simp]
theorem rootSwapEquiv_zero {n : ℕ} (hn : 1 ≤ n) (a₀ : Fin n) :
    rootSwapEquiv hn a₀ ⟨0, hn⟩ = a₀ := by
  simp [rootSwapEquiv]

end PaperLib.PolymerModel

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph PaperLib.PolymerModel

/-! ### 1. Incompatible Polymer Neighborhoods -/

section IncompatFinset

variable {P : Type*}

/-- Finite neighborhood of polymers incompatible with `γ` in `G` (including `γ` itself). -/
noncomputable def incompatFinset [Fintype P] (G : SimpleGraph P) (γ : P) : Finset P :=
  @Finset.filter P (fun γ' ↦ γ' = γ ∨ G.Adj γ' γ) (Classical.decPred _) Finset.univ

theorem incompatFinset_def [Fintype P] (G : SimpleGraph P) (γ : P) :
    incompatFinset G γ =
      @Finset.filter P (fun γ' ↦ γ' = γ ∨ G.Adj γ' γ) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_incompatFinset [Fintype P] {G : SimpleGraph P} {γ γ' : P} :
    γ' ∈ incompatFinset G γ ↔ γ' = γ ∨ G.Adj γ' γ := by
  simp [incompatFinset_def]

theorem self_mem_incompatFinset [Fintype P] (G : SimpleGraph P) (γ : P) :
    γ ∈ incompatFinset G γ :=
  mem_incompatFinset.mpr (Or.inl rfl)

theorem incompatFinset_symm [Fintype P] (G : SimpleGraph P) {γ γ' : P} :
    γ' ∈ incompatFinset G γ ↔ γ ∈ incompatFinset G γ' := by
  simp only [mem_incompatFinset, eq_comm, G.adj_comm]

theorem mem_incompatFinset_ofCompat [Fintype P] (compat : P → P → Prop) (hsym : Std.Symm compat)
    (hirr : Std.Irrefl compat) (γ γ' : P) :
    γ' ∈ incompatFinset (ofCompat compat hsym) γ ↔ ¬ compat γ' γ := by
  simp only [mem_incompatFinset, ofCompat_adj]
  refine ⟨?_, fun hnc ↦ ?_⟩
  · rintro (rfl | ⟨_, hnc⟩)
    · exact hirr.irrefl _
    · exact hnc
  · by_cases heq : γ' = γ
    · exact Or.inl heq
    · exact Or.inr ⟨heq, hnc⟩

end IncompatFinset

/-! ### 2. Spanning-Tree Decomposition Equivalence -/

section TreeDecomposition

/-- The induced graph on `Fin m` obtained by deleting vertex `0` from
`T : SimpleGraph (Fin (m + 1))`. -/
noncomputable def treeDeleteZeroGraph {m : ℕ} (T : SimpleGraph (Fin (m + 1))) :
    SimpleGraph (Fin m) :=
  T.comap Fin.succ

@[simp]
theorem treeDeleteZeroGraph_adj {m : ℕ} (T : SimpleGraph (Fin (m + 1))) (a b : Fin m) :
    (treeDeleteZeroGraph T).Adj a b ↔ T.Adj a.succ b.succ := by
  rfl

private lemma treeDeleteZero_isAcyclic {m : ℕ} {T : SimpleGraph (Fin (m + 1))} (hT : T.IsTree) :
    (treeDeleteZeroGraph T).IsAcyclic :=
  hT.isAcyclic.comap { toFun := Fin.succ, map_rel' := fun h ↦ h } (Fin.succ_injective m)

private lemma treeDeleteZero_existsUnique_adj_zero {m : ℕ} {T : SimpleGraph (Fin (m + 1))}
    (hT : T.IsTree) (c : (treeDeleteZeroGraph T).ConnectedComponent) :
    ∃! r : Fin m, (treeDeleteZeroGraph T).connectedComponentMk r = c ∧ T.Adj 0 r.succ := by
  classical
  obtain ⟨v₀, hv₀⟩ := Quot.exists_rep c
  obtain ⟨p, hp_path, _⟩ := (hT.connected 0 v₀.succ).exists_path_of_dist
  cases hp : p with
  | @cons _ w _ hadj0w q =>
    have hw0 : w ≠ 0 := (T.ne_of_adj hadj0w).symm
    obtain ⟨r₀, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hw0
    have h0_notin_q : (0 : Fin (m + 1)) ∉ q.support := by
      have hnd := (hp ▸ hp_path).support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hreach_succ : ∀ {a b : Fin (m + 1)} (w : T.Walk a b) (ha : Fin m) (hb : Fin m),
        a = ha.succ → b = hb.succ → (0 : Fin (m + 1)) ∉ w.support →
        (treeDeleteZeroGraph T).Reachable ha hb := by
      intro a b w
      induction w with
      | nil =>
        intro ha hb hae hbe _
        cases Fin.succ_injective m (hae.symm.trans hbe)
        exact Reachable.refl ha
      | @cons u v z huv w' ih =>
        intro ha hb hae hbe hw0'
        have hv0 : v ≠ 0 := by
          intro h
          apply hw0'
          rw [Walk.support_cons, List.mem_cons]
          exact Or.inr (h ▸ Walk.start_mem_support w')
        obtain ⟨v', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hv0
        have hw'0 : (0 : Fin (m + 1)) ∉ w'.support := by
          intro h; apply hw0'; rw [Walk.support_cons, List.mem_cons]; exact Or.inr h
        have hadj_ha : (treeDeleteZeroGraph T).Adj ha v' := by
          rw [treeDeleteZeroGraph_adj, ← hae]; exact huv
        exact hadj_ha.reachable.trans (ih v' hb rfl hbe hw'0)
    have hreach_c : (treeDeleteZeroGraph T).Reachable r₀ v₀ :=
      hreach_succ q r₀ v₀ rfl rfl h0_notin_q
    have hc_r₀ : (treeDeleteZeroGraph T).connectedComponentMk r₀ = c := by
      rw [← hv₀]; exact ConnectedComponent.eq.mpr hreach_c
    refine ⟨r₀, ⟨hc_r₀, hadj0w⟩, fun r ⟨hrc, hadj0r⟩ ↦ ?_⟩
    by_contra hrr₀
    obtain ⟨w, hw_path⟩ := (ConnectedComponent.eq.mp (hrc.trans hc_r₀.symm)).exists_isPath
    let φ : treeDeleteZeroGraph T →g T := { toFun := Fin.succ, map_rel' := fun h ↦ h }
    have h0_notin_map : (0 : Fin (m + 1)) ∉ (w.map φ).support := by
      intro hmem; rw [Walk.support_map, List.mem_map] at hmem
      rcases hmem with ⟨x, _, hx⟩; exact Fin.succ_ne_zero x hx
    have hconcat_path : ((w.map φ).concat hadj0w.symm).IsPath :=
      (hw_path.map (Fin.succ_injective m)).concat h0_notin_map hadj0w.symm
    have hnotmem : s((0 : Fin (m + 1)), r.succ) ∉ ((w.map φ).concat hadj0w.symm).edges := by
      intro hmem
      rw [Walk.edges_concat, List.concat_eq_append] at hmem
      rcases List.mem_append.mp hmem with hmem | heq
      · rw [Walk.edges_map, List.mem_map] at hmem
        rcases hmem with ⟨e, _, he⟩
        induction e using Sym2.ind with | _ x y =>
        have h0_in : (0 : Fin (m + 1)) ∈ s(x.succ, y.succ) := by
          change s(x.succ, y.succ) = s(0, r.succ) at he; rw [he]; exact Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp h0_in with h | h <;> exact Fin.succ_ne_zero _ h.symm
      · rw [List.mem_singleton] at heq
        have hr_in : r.succ ∈ s(φ r₀, (0 : Fin (m + 1))) := by
          rw [← heq]; exact Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.mp hr_in with h | h
        · exact hrr₀ (Fin.succ_injective m h)
        · exact Fin.succ_ne_zero r h
    exact hT.isAcyclic _
      ((Walk.cons_isCycle_iff ((w.map φ).concat hadj0w.symm) hadj0r).mpr ⟨hconcat_path, hnotmem⟩)

private lemma sortedPartElem_symm_partOrderIso {n N : ℕ} {w : Fin N → ℕ}
    (I : OrderedTuplePartition n N w) {l : Fin N} {j : Fin n} (hj : j ∈ I.parts l) :
    I.sortedPartElem l ((I.partOrderIso l).symm ⟨j, hj⟩) = j := by
  rw [← I.coe_partOrderIso]
  exact congr_arg Subtype.val ((I.partOrderIso l).apply_symm_apply ⟨j, hj⟩)

private lemma symm_partOrderIso_sortedPartElem {n N : ℕ} {w : Fin N → ℕ}
    (I : OrderedTuplePartition n N w) (l : Fin N) (a : Fin (w l))
    (ha : I.sortedPartElem l a ∈ I.parts l) :
    (I.partOrderIso l).symm ⟨I.sortedPartElem l a, ha⟩ = a := by
  have heq : (⟨I.sortedPartElem l a, ha⟩ : I.parts l) = I.partOrderIso l a :=
    Subtype.ext (I.coe_partOrderIso l a).symm
  rw [heq, (I.partOrderIso l).symm_apply_apply]

private def assembleTree {m d : ℕ} {μ : Fin d → ℕ} (hpos : ∀ c, 1 ≤ μ c)
    (I : OrderedTuplePartition m d μ) (a : (c : Fin d) → Fin (μ c))
    (Tblock : (c : Fin d) → SimpleGraph (Fin (μ c))) :
    SimpleGraph (Fin (m + 1)) where
  Adj u v :=
    (∃ (j : Fin m) (c : Fin d), u = 0 ∧ v = j.succ ∧ j = I.sortedPartElem c (a c)) ∨
    (∃ (i : Fin m) (c : Fin d), u = i.succ ∧ v = 0 ∧ i = I.sortedPartElem c (a c)) ∨
    (∃ (i j : Fin m) (c : Fin d) (hi : i ∈ I.parts c) (hj : j ∈ I.parts c),
      u = i.succ ∧ v = j.succ ∧
      (Tblock c).Adj ((rootSwapEquiv (hpos c) (a c)).symm ((I.partOrderIso c).symm ⟨i, hi⟩))
        ((rootSwapEquiv (hpos c) (a c)).symm ((I.partOrderIso c).symm ⟨j, hj⟩)))
  symm := ⟨by
    rintro u v (⟨j, c, rfl, rfl, hj⟩ | ⟨i, c, rfl, rfl, hi⟩ |
      ⟨i, j, c, hi, hj, rfl, rfl, hadj⟩)
    · exact Or.inr (Or.inl ⟨j, c, rfl, rfl, hj⟩)
    · exact Or.inl ⟨i, c, rfl, rfl, hi⟩
    · exact Or.inr (Or.inr ⟨j, i, c, hj, hi, rfl, rfl, hadj.symm⟩)⟩
  loopless := ⟨by
    rintro u (⟨j, _, rfl, h0, _⟩ | ⟨i, _, h0, hv, _⟩ | ⟨i, j, c, hi, hj, hu, hv, hadj⟩)
    · exact Fin.succ_ne_zero j h0.symm
    · exact Fin.succ_ne_zero i (h0.symm.trans hv)
    · have hij : i = j := Fin.succ_injective m (hu.symm.trans hv)
      subst hij; exact hadj.ne rfl⟩

private lemma assembleTree_adj_zero_succ {m d : ℕ} {μ : Fin d → ℕ} (hpos : ∀ c, 1 ≤ μ c)
    (I : OrderedTuplePartition m d μ) (a : (c : Fin d) → Fin (μ c))
    (Tblock : (c : Fin d) → SimpleGraph (Fin (μ c))) (j : Fin m) :
    (assembleTree hpos I a Tblock).Adj 0 j.succ ↔ ∃ c : Fin d, j = I.sortedPartElem c (a c) := by
  refine ⟨?_, fun ⟨c, hc⟩ ↦ Or.inl ⟨j, c, rfl, rfl, hc⟩⟩
  rintro (⟨j', c, _, hj, hc⟩ | ⟨i, _, h0, _, _⟩ | ⟨i, _, _, _, _, h0, _, _⟩)
  · exact ⟨c, (Fin.succ_injective m hj).symm ▸ hc⟩
  · exact absurd h0.symm (Fin.succ_ne_zero i)
  · exact absurd h0.symm (Fin.succ_ne_zero i)

private lemma assembleTree_adj_succ_succ {m d : ℕ} {μ : Fin d → ℕ} (hpos : ∀ c, 1 ≤ μ c)
    (I : OrderedTuplePartition m d μ) (a : (c : Fin d) → Fin (μ c))
    (Tblock : (c : Fin d) → SimpleGraph (Fin (μ c))) (i j : Fin m) :
    (assembleTree hpos I a Tblock).Adj i.succ j.succ ↔
      ∃ (c : Fin d) (hi : i ∈ I.parts c) (hj : j ∈ I.parts c),
        (Tblock c).Adj ((rootSwapEquiv (hpos c) (a c)).symm ((I.partOrderIso c).symm ⟨i, hi⟩))
          ((rootSwapEquiv (hpos c) (a c)).symm ((I.partOrderIso c).symm ⟨j, hj⟩)) := by
  refine ⟨?_, fun ⟨c, hi, hj, h⟩ ↦ Or.inr (Or.inr ⟨i, j, c, hi, hj, rfl, rfl, h⟩)⟩
  rintro (⟨_, _, h0, _, _⟩ | ⟨_, _, _, h0, _⟩ | ⟨i', j', c, hi', hj', hi, hj, hadj⟩)
  · exact absurd h0 (Fin.succ_ne_zero i)
  · exact absurd h0 (Fin.succ_ne_zero j)
  · cases Fin.succ_injective m hi; cases Fin.succ_injective m hj
    exact ⟨c, hi', hj', hadj⟩

private lemma assembleTree_adj_parts {m d : ℕ} {μ : Fin d → ℕ} (hpos : ∀ c, 1 ≤ μ c)
    (I : OrderedTuplePartition m d μ) (a : (c : Fin d) → Fin (μ c))
    (Tblock : (c : Fin d) → SimpleGraph (Fin (μ c))) (c : Fin d) (x y : Fin (μ c)) :
    (assembleTree hpos I a Tblock).Adj
        (I.sortedPartElem c (rootSwapEquiv (hpos c) (a c) x)).succ
        (I.sortedPartElem c (rootSwapEquiv (hpos c) (a c) y)).succ ↔
      (Tblock c).Adj x y := by
  rw [assembleTree_adj_succ_succ]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨c', hi, hj, hadj⟩
    have hc : c' = c := by
      have h1 := I.colorOf_sortedPartElem c (rootSwapEquiv (hpos c) (a c) x)
      rw [I.mem_parts_iff.mp hi] at h1; exact h1
    subst hc
    rwa [symm_partOrderIso_sortedPartElem, symm_partOrderIso_sortedPartElem,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hadj
  · refine ⟨c, I.sortedPartElem_mem_parts c _, I.sortedPartElem_mem_parts c _, ?_⟩
    rwa [symm_partOrderIso_sortedPartElem, symm_partOrderIso_sortedPartElem,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma assembleTree_connected {m d : ℕ} {μ : Fin d → ℕ} (hpos : ∀ c, 1 ≤ μ c)
    (I : OrderedTuplePartition m d μ) (a : (c : Fin d) → Fin (μ c))
    (Tblock : (c : Fin d) → SimpleGraph (Fin (μ c)))
    (hconn : ∀ c, (Tblock c).Connected) :
    (assembleTree hpos I a Tblock).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  induction v using Fin.cases with
  | zero => exact Reachable.refl 0
  | succ j =>
    let c := I.colorOf j
    have hj_mem : j ∈ I.parts c := I.mem_parts_colorOf j
    let x := (rootSwapEquiv (hpos c) (a c)).symm ((I.partOrderIso c).symm ⟨j, hj_mem⟩)
    let x₀ := (rootSwapEquiv (hpos c) (a c)).symm (a c)
    obtain ⟨w⟩ := hconn c x₀ x
    let φ : Tblock c →g assembleTree hpos I a Tblock :=
      { toFun := fun y ↦ (I.sortedPartElem c (rootSwapEquiv (hpos c) (a c) y)).succ
        map_rel' := fun hadj ↦ (assembleTree_adj_parts hpos I a Tblock c _ _).mpr hadj }
    have h0r : (assembleTree hpos I a Tblock).Adj 0 (φ x₀) := by
      change (assembleTree hpos I a Tblock).Adj 0
        (I.sortedPartElem c (rootSwapEquiv (hpos c) (a c)
          ((rootSwapEquiv (hpos c) (a c)).symm (a c)))).succ
      rw [Equiv.apply_symm_apply, assembleTree_adj_zero_succ]; exact ⟨c, rfl⟩
    have hxj : φ x = j.succ := by
      change (I.sortedPartElem c (rootSwapEquiv (hpos c) (a c)
        ((rootSwapEquiv (hpos c) (a c)).symm ((I.partOrderIso c).symm ⟨j, hj_mem⟩)))).succ = _
      rw [Equiv.apply_symm_apply, sortedPartElem_symm_partOrderIso I hj_mem]
    exact h0r.reachable.trans (hxj ▸ ⟨w.map φ⟩)

private lemma assembleTree_ncard_edgeSet {m d : ℕ} {μ : Fin d → ℕ} (hpos : ∀ c, 1 ≤ μ c)
    (I : OrderedTuplePartition m d μ) (a : (c : Fin d) → Fin (μ c))
    (Tblock : (c : Fin d) → SimpleGraph (Fin (μ c))) :
    (assembleTree hpos I a Tblock).edgeSet.ncard =
      d + ∑ c : Fin d, (Tblock c).edgeSet.ncard := by
  let f : Fin d ⊕ (Σ c : Fin d, (Tblock c).edgeSet) →
      (assembleTree hpos I a Tblock).edgeSet :=
    Sum.elim
      (fun c ↦ ⟨s(0, (I.sortedPartElem c (a c)).succ), by
        rw [mem_edgeSet, assembleTree_adj_zero_succ]; exact ⟨c, rfl⟩⟩)
      (fun ⟨c, ⟨e, he⟩⟩ ↦
        ⟨e.map (fun x ↦ (I.sortedPartElem c (rootSwapEquiv (hpos c) (a c) x)).succ), by
          induction e using Sym2.ind with | _ x y =>
          rw [Sym2.map_mk, mem_edgeSet, assembleTree_adj_parts]; exact he⟩)
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (c₁ | ⟨c₁, ⟨e₁, he₁⟩⟩) (c₂ | ⟨c₂, ⟨e₂, he₂⟩⟩) hEq
      · have hpair : s((0 : Fin (m + 1)), (I.sortedPartElem c₁ (a c₁)).succ) =
            s(0, (I.sortedPartElem c₂ (a c₂)).succ) := congr_arg Subtype.val hEq
        rcases Sym2.mem_iff.mp (hpair ▸ Sym2.mem_mk_right _ _) with h0 | h1
        · exact absurd h0 (Fin.succ_ne_zero _)
        · have hc := I.colorOf_sortedPartElem c₁ (a c₁)
          rw [Fin.succ_injective m h1, I.colorOf_sortedPartElem] at hc
          exact congr_arg Sum.inl hc.symm
      · induction e₂ using Sym2.ind with | _ x y =>
        have hpair : s((0 : Fin (m + 1)), (I.sortedPartElem c₁ (a c₁)).succ) =
            s((I.sortedPartElem c₂ (rootSwapEquiv (hpos c₂) (a c₂) x)).succ,
              (I.sortedPartElem c₂ (rootSwapEquiv (hpos c₂) (a c₂) y)).succ) := by
          simpa [f, Sym2.map_mk] using congr_arg Subtype.val hEq
        have h0 : (0 : Fin (m + 1)) ∈
            s((I.sortedPartElem c₂ (rootSwapEquiv (hpos c₂) (a c₂) x)).succ,
              (I.sortedPartElem c₂ (rootSwapEquiv (hpos c₂) (a c₂) y)).succ) :=
          hpair ▸ Sym2.mem_mk_left _ _
        exfalso; rcases Sym2.mem_iff.mp h0 with h | h <;> exact Fin.succ_ne_zero _ h.symm
      · induction e₁ using Sym2.ind with | _ x y =>
        have hpair : s((I.sortedPartElem c₁ (rootSwapEquiv (hpos c₁) (a c₁) x)).succ,
              (I.sortedPartElem c₁ (rootSwapEquiv (hpos c₁) (a c₁) y)).succ) =
            s((0 : Fin (m + 1)), (I.sortedPartElem c₂ (a c₂)).succ) := by
          simpa [f, Sym2.map_mk] using congr_arg Subtype.val hEq
        have h0 : (0 : Fin (m + 1)) ∈
            s((I.sortedPartElem c₁ (rootSwapEquiv (hpos c₁) (a c₁) x)).succ,
              (I.sortedPartElem c₁ (rootSwapEquiv (hpos c₁) (a c₁) y)).succ) :=
          hpair.symm ▸ Sym2.mem_mk_left _ _
        exfalso; rcases Sym2.mem_iff.mp h0 with h | h <;> exact Fin.succ_ne_zero _ h.symm
      · induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        have hpair :
            s((I.sortedPartElem c₁ (rootSwapEquiv (hpos c₁) (a c₁) x₁)).succ,
              (I.sortedPartElem c₁ (rootSwapEquiv (hpos c₁) (a c₁) y₁)).succ) =
            s((I.sortedPartElem c₂ (rootSwapEquiv (hpos c₂) (a c₂) x₂)).succ,
              (I.sortedPartElem c₂ (rootSwapEquiv (hpos c₂) (a c₂) y₂)).succ) := by
          simpa [f, Sym2.map_mk] using congr_arg Subtype.val hEq
        have hmem := hpair ▸ Sym2.mem_mk_left
          (I.sortedPartElem c₁ (rootSwapEquiv (hpos c₁) (a c₁) x₁)).succ
          (I.sortedPartElem c₁ (rootSwapEquiv (hpos c₁) (a c₁) y₁)).succ
        have hc : c₁ = c₂ := by
          rcases Sym2.mem_iff.mp hmem with h | h <;>
          · have h1 := Fin.succ_injective m h
            have hc1 := I.colorOf_sortedPartElem c₁ (rootSwapEquiv (hpos c₁) (a c₁) x₁)
            exact hc1.symm.trans (by rw [h1, I.colorOf_sortedPartElem])
        subst hc
        have hinj : Function.Injective (fun x : Fin (μ c₁) ↦
            (I.sortedPartElem c₁ (rootSwapEquiv (hpos c₁) (a c₁) x)).succ) :=
          (Fin.succ_injective m).comp ((I.sortedPartElem_injective c₁).comp
            (rootSwapEquiv (hpos c₁) (a c₁)).injective)
        have hsym2 : s(x₁, y₁) = s(x₂, y₂) := by
          rcases Sym2.eq_iff.mp hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [hinj hx, hinj hy]
          · rw [hinj hx, hinj hy, Sym2.eq_swap]
        exact congr_arg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext hsym2)))
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      rcases (by exact he : (assembleTree hpos I a Tblock).Adj u v) with
        ⟨j, c, rfl, rfl, rfl⟩ | ⟨i, c, rfl, rfl, rfl⟩ |
        ⟨i, j, c, hi, hj, rfl, rfl, hadj⟩
      · exact ⟨Sum.inl c, rfl⟩
      · exact ⟨Sum.inl c, Subtype.ext Sym2.eq_swap⟩
      · refine ⟨Sum.inr ⟨c, ⟨s(
          (rootSwapEquiv (hpos c) (a c)).symm ((I.partOrderIso c).symm ⟨i, hi⟩),
          (rootSwapEquiv (hpos c) (a c)).symm ((I.partOrderIso c).symm ⟨j, hj⟩)), hadj⟩⟩,
          Subtype.ext ?_⟩
        simp [f, Sym2.map_mk, sortedPartElem_symm_partOrderIso I hi,
          sortedPartElem_symm_partOrderIso I hj]
  change Nat.card (assembleTree hpos I a Tblock).edgeSet =
    d + ∑ c : Fin d, Nat.card (Tblock c).edgeSet
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sum, Nat.card_fin, Nat.card_sigma]

private lemma assembleTree_isTree {m d : ℕ} {μ : Fin d → ℕ} (hpos : ∀ c, 1 ≤ μ c)
    (hsum : ∑ c : Fin d, μ c = m) (I : OrderedTuplePartition m d μ)
    (a : (c : Fin d) → Fin (μ c)) (Tblock : (c : Fin d) → SimpleGraph (Fin (μ c)))
    (htree : ∀ c, (Tblock c).IsTree) :
    (assembleTree hpos I a Tblock).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨assembleTree_connected hpos I a Tblock fun c ↦ (htree c).connected, ?_⟩
  have hnc := assembleTree_ncard_edgeSet hpos I a Tblock
  have hedge : ∀ c : Fin d, (Tblock c).edgeSet.ncard + 1 = μ c := fun c ↦ by
    have hc := (htree c).ncard_edgeSet_add_one; rwa [Nat.card_fin] at hc
  have hsum_edge : (∑ c : Fin d, (Tblock c).edgeSet.ncard) + d = m := by
    calc (∑ c : Fin d, (Tblock c).edgeSet.ncard) + d
        = ∑ c : Fin d, ((Tblock c).edgeSet.ncard + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
      _ = ∑ c : Fin d, μ c := Finset.sum_congr rfl fun c _ ↦ hedge c
      _ = m := hsum
  change (assembleTree hpos I a Tblock).edgeSet.ncard + 1 = Nat.card (Fin (m + 1))
  rw [hnc, Nat.card_fin]; omega

private noncomputable def treeDeleteZeroPartition {m d : ℕ} {T : SimpleGraph (Fin (m + 1))}
    (cMap : Fin d ≃ (treeDeleteZeroGraph T).ConnectedComponent) :
    Σ μ : {μ : Fin d → ℕ // (∀ c, 1 ≤ μ c) ∧ ∑ c, μ c = m}, OrderedTuplePartition m d μ.1 := by
  classical
  let partFin : Fin d → Finset (Fin m) := fun c ↦
    Finset.univ.filter fun j : Fin m ↦ (treeDeleteZeroGraph T).connectedComponentMk j = cMap c
  have hpos : ∀ c, 1 ≤ (partFin c).card := fun c ↦ by
    obtain ⟨j, hj⟩ := Quot.exists_rep (cMap c)
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint partFin) := fun _ _ hc ↦
    Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ hc (cMap.injective (h1.symm.trans h2))
  have hcov : Finset.univ.biUnion partFin = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true, partFin]
    exact ⟨cMap.symm ((treeDeleteZeroGraph T).connectedComponentMk j), by simp⟩
  have hsum : ∑ c : Fin d, (partFin c).card = m := by
    have hc := congr_arg Finset.card hcov
    rwa [Finset.card_biUnion fun _ _ _ _ h ↦ hdisj h, Finset.card_univ, Fintype.card_fin] at hc
  exact ⟨⟨fun c ↦ (partFin c).card, hpos, hsum⟩,
    { parts := partFin, pairwiseDisjoint := hdisj, biUnion_eq_univ := hcov,
      card_parts := fun _ ↦ rfl }⟩

private lemma mem_treeDeleteZeroPartition_parts {m d : ℕ} {T : SimpleGraph (Fin (m + 1))}
    (cMap : Fin d ≃ (treeDeleteZeroGraph T).ConnectedComponent) (c : Fin d) (j : Fin m) :
    j ∈ (treeDeleteZeroPartition cMap).2.parts c ↔
      (treeDeleteZeroGraph T).connectedComponentMk j = cMap c := by
  classical
  change j ∈ @Finset.filter _ (fun j' : Fin m ↦
      (treeDeleteZeroGraph T).connectedComponentMk j' = cMap c)
      (Classical.decPred _) Finset.univ ↔ _
  simp

private noncomputable def treeDeleteZeroRoot {m d : ℕ} {T : SimpleGraph (Fin (m + 1))}
    (hT : T.IsTree) (cMap : Fin d ≃ (treeDeleteZeroGraph T).ConnectedComponent) (c : Fin d) :
    Fin ((treeDeleteZeroPartition cMap).1.1 c) :=
  let r := Classical.choose (treeDeleteZero_existsUnique_adj_zero hT (cMap c))
  let hr := (Classical.choose_spec (treeDeleteZero_existsUnique_adj_zero hT (cMap c))).1
  ((treeDeleteZeroPartition cMap).2.partOrderIso c).symm
    ⟨r, (mem_treeDeleteZeroPartition_parts cMap c r).mpr hr.1⟩

private lemma sortedPartElem_treeDeleteZeroRoot_adj {m d : ℕ} {T : SimpleGraph (Fin (m + 1))}
    (hT : T.IsTree) (cMap : Fin d ≃ (treeDeleteZeroGraph T).ConnectedComponent) (c : Fin d) :
    T.Adj 0 ((treeDeleteZeroPartition cMap).2.sortedPartElem c
      (treeDeleteZeroRoot hT cMap c)).succ := by
  let r := Classical.choose (treeDeleteZero_existsUnique_adj_zero hT (cMap c))
  have hr := (Classical.choose_spec (treeDeleteZero_existsUnique_adj_zero hT (cMap c))).1
  have hmem : r ∈ (treeDeleteZeroPartition cMap).2.parts c :=
    (mem_treeDeleteZeroPartition_parts cMap c r).mpr hr.1
  change T.Adj 0 ((treeDeleteZeroPartition cMap).2.sortedPartElem c
    (((treeDeleteZeroPartition cMap).2.partOrderIso c).symm ⟨r, hmem⟩)).succ
  rw [sortedPartElem_symm_partOrderIso _ hmem]; exact hr.2

private lemma treeDeleteZero_block_isTree {m d : ℕ} {T : SimpleGraph (Fin (m + 1))}
    (hT : T.IsTree) (cMap : Fin d ≃ (treeDeleteZeroGraph T).ConnectedComponent) (c : Fin d) :
    ((treeDeleteZeroGraph T).comap (fun x : Fin ((treeDeleteZeroPartition cMap).1.1 c) ↦
      (treeDeleteZeroPartition cMap).2.sortedPartElem c
        (rootSwapEquiv ((treeDeleteZeroPartition cMap).1.2.1 c)
          (treeDeleteZeroRoot hT cMap c) x))).IsTree := by
  let I := (treeDeleteZeroPartition cMap).2
  let μ := (treeDeleteZeroPartition cMap).1
  let σ : Fin (μ.1 c) → Fin m := fun x ↦
    I.sortedPartElem c (rootSwapEquiv (μ.2.1 c) (treeDeleteZeroRoot hT cMap c) x)
  have hsupp : (cMap c).supp = (I.parts c : Set (Fin m)) := by
    ext j; rw [ConnectedComponent.mem_supp_iff, Finset.mem_coe, mem_treeDeleteZeroPartition_parts]
  let ψ : (cMap c).toSimpleGraph ≃g ((treeDeleteZeroGraph T).comap σ) :=
    { toEquiv :=
        { toFun := fun x ↦ (rootSwapEquiv (μ.2.1 c) (treeDeleteZeroRoot hT cMap c)).symm
            ((I.partOrderIso c).symm ⟨x.1, by rw [← Finset.mem_coe, ← hsupp]; exact x.2⟩)
          invFun := fun a ↦ ⟨σ a, by
            change σ a ∈ (cMap c).supp; rw [hsupp]; exact I.sortedPartElem_mem_parts c _⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by
            dsimp only [σ]; rw [Equiv.apply_symm_apply, sortedPartElem_symm_partOrderIso])
          right_inv := fun a ↦ by
            dsimp only [σ]
            rw [symm_partOrderIso_sortedPartElem I c _ (I.sortedPartElem_mem_parts c _),
              Equiv.symm_apply_apply] }
      map_rel_iff' := by
        intro x y; simp only [comap_adj, Equiv.coe_fn_mk, ConnectedComponent.toSimpleGraph]
        change (treeDeleteZeroGraph T).Adj (σ _) (σ _) ↔ (treeDeleteZeroGraph T).Adj x.1 y.1
        dsimp only [σ]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          sortedPartElem_symm_partOrderIso I _, sortedPartElem_symm_partOrderIso I _] }
  exact ψ.isTree_iff.mp ((treeDeleteZero_isAcyclic hT).isTree_connectedComponent (cMap c))

private lemma treeDeleteZero_block_le {P : Type*} {G : SimpleGraph P} {m d : ℕ}
    {Γ : Fin (m + 1) → P} {T : SimpleGraph (Fin (m + 1))} (hTG : T ≤ incompGraph G Γ)
    (hTtree : T.IsTree) (cMap : Fin d ≃ (treeDeleteZeroGraph T).ConnectedComponent) (c : Fin d) :
    (treeDeleteZeroGraph T).comap (fun x ↦ (treeDeleteZeroPartition cMap).2.sortedPartElem c
      (rootSwapEquiv ((treeDeleteZeroPartition cMap).1.2.1 c)
        (treeDeleteZeroRoot hTtree cMap c) x)) ≤
      incompGraph G (fun x ↦ Γ ((treeDeleteZeroPartition cMap).2.sortedPartElem c
        (rootSwapEquiv ((treeDeleteZeroPartition cMap).1.2.1 c)
          (treeDeleteZeroRoot hTtree cMap c) x)).succ) := by
  intro x y hadj; have hG := hTG hadj; simp only [incompGraph_adj] at hG ⊢
  refine ⟨fun heq ↦ hG.1 ?_, hG.2⟩
  exact congr_arg (fun z ↦ ((treeDeleteZeroPartition cMap).2.sortedPartElem c
    (rootSwapEquiv ((treeDeleteZeroPartition cMap).1.2.1 c)
      (treeDeleteZeroRoot hTtree cMap c) z)).succ) heq

private lemma assembleTree_le_incompGraph {P : Type*} {G : SimpleGraph P} {m d : ℕ}
    {Γ : Fin (m + 1) → P} {μ : Fin d → ℕ} (hpos : ∀ c, 1 ≤ μ c)
    (I : OrderedTuplePartition m d μ) (a : (c : Fin d) → Fin (μ c))
    (Tblock : (c : Fin d) → SimpleGraph (Fin (μ c)))
    (hadj0 : ∀ c, (incompGraph G Γ).Adj 0 (I.sortedPartElem c (a c)).succ)
    (hle : ∀ c, Tblock c ≤ incompGraph G
      (fun x ↦ Γ (I.sortedPartElem c (rootSwapEquiv (hpos c) (a c) x)).succ)) :
    assembleTree hpos I a Tblock ≤ incompGraph G Γ := by
  intro u v huv
  rcases huv with ⟨j, c, rfl, rfl, rfl⟩ | ⟨i, c, rfl, rfl, rfl⟩ |
    ⟨i, j, c, hi, hj, rfl, rfl, hadj⟩
  · exact hadj0 c
  · exact (hadj0 c).symm
  · have hG := (hle c) hadj
    simp only [incompGraph_adj, sortedPartElem_symm_partOrderIso I hi,
      sortedPartElem_symm_partOrderIso I hj, Equiv.apply_symm_apply] at hG ⊢
    refine ⟨fun heq ↦ hG.1 ?_, hG.2⟩
    have h1 := Equiv.injective (rootSwapEquiv (hpos c) (a c))
    have h2 := I.sortedPartElem_injective c
    have h3 := Fin.succ_injective m heq
    have h4 : I.sortedPartElem c (rootSwapEquiv (hpos c) (a c)
        ((rootSwapEquiv (hpos c) (a c)).symm ((I.partOrderIso c).symm ⟨i, hi⟩))) =
        I.sortedPartElem c (rootSwapEquiv (hpos c) (a c)
        ((rootSwapEquiv (hpos c) (a c)).symm ((I.partOrderIso c).symm ⟨j, hj⟩))) := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        sortedPartElem_symm_partOrderIso I hi, sortedPartElem_symm_partOrderIso I hj]
      exact h3
    exact h1 (h2 h4)

private lemma assembleTree_component_supp {m d : ℕ} {μ : Fin d → ℕ} (hpos : ∀ c, 1 ≤ μ c)
    (I : OrderedTuplePartition m d μ) (a : (c : Fin d) → Fin (μ c))
    (Tblock : (c : Fin d) → SimpleGraph (Fin (μ c)))
    (hconn : ∀ c, (Tblock c).Connected) (j : Fin m) :
    ((treeDeleteZeroGraph (assembleTree hpos I a Tblock)).connectedComponentMk j).supp =
      (I.parts (I.colorOf j) : Set (Fin m)) := by
  ext i
  simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Finset.mem_coe,
    I.mem_parts_iff]
  refine ⟨fun ⟨w⟩ ↦ ?_, fun hcol ↦ ?_⟩
  · have hsame : ∀ {x y : Fin m},
        (treeDeleteZeroGraph (assembleTree hpos I a Tblock)).Walk x y →
        I.colorOf x = I.colorOf y := by
      intro x y q; induction q with
      | nil => rfl
      | cons hadj _ ih =>
        rw [treeDeleteZeroGraph_adj, assembleTree_adj_succ_succ] at hadj
        rcases hadj with ⟨c', hi', hj', _⟩
        rw [I.mem_parts_iff.mp hi', ← I.mem_parts_iff.mp hj', ih]
    exact hsame w
  · let c := I.colorOf j
    have hi : i ∈ I.parts c := I.mem_parts_iff.mpr hcol
    have hj : j ∈ I.parts c := I.mem_parts_colorOf j
    let xi := (rootSwapEquiv (hpos c) (a c)).symm ((I.partOrderIso c).symm ⟨i, hi⟩)
    let xj := (rootSwapEquiv (hpos c) (a c)).symm ((I.partOrderIso c).symm ⟨j, hj⟩)
    obtain ⟨q⟩ := hconn c xj xi
    let φ : Tblock c →g treeDeleteZeroGraph (assembleTree hpos I a Tblock) :=
      { toFun := fun x ↦ I.sortedPartElem c (rootSwapEquiv (hpos c) (a c) x)
        map_rel' := fun hadj ↦ by
          rw [treeDeleteZeroGraph_adj]
          exact (assembleTree_adj_parts hpos I a Tblock c _ _).mpr hadj }
    have hqi : φ xi = i := by
      change I.sortedPartElem c (rootSwapEquiv (hpos c) (a c) xi) = i
      dsimp only [xi]; rw [Equiv.apply_symm_apply, sortedPartElem_symm_partOrderIso I hi]
    have hqj : φ xj = j := by
      change I.sortedPartElem c (rootSwapEquiv (hpos c) (a c) xj) = j
      dsimp only [xj]; rw [Equiv.apply_symm_apply, sortedPartElem_symm_partOrderIso I hj]
    have hreach : (treeDeleteZeroGraph (assembleTree hpos I a Tblock)).Reachable j i := by
      rw [← hqi, ← hqj]; exact ⟨q.map φ⟩
    exact hreach.symm

private noncomputable def assembleTreeComponentEquiv {m d : ℕ} {μ : Fin d → ℕ}
    (hpos : ∀ c, 1 ≤ μ c) (I : OrderedTuplePartition m d μ) (a : (c : Fin d) → Fin (μ c))
    (Tblock : (c : Fin d) → SimpleGraph (Fin (μ c))) (hconn : ∀ c, (Tblock c).Connected) :
    Fin d ≃ (treeDeleteZeroGraph (assembleTree hpos I a Tblock)).ConnectedComponent :=
  Equiv.ofBijective
    (fun c ↦ (treeDeleteZeroGraph (assembleTree hpos I a Tblock)).connectedComponentMk
      (I.sortedPartElem c (a c)))
    ⟨fun c₁ c₂ hEq ↦ by
      have hsupp := congr_arg ConnectedComponent.supp hEq
      rw [assembleTree_component_supp hpos I a Tblock hconn,
        assembleTree_component_supp hpos I a Tblock hconn,
        I.colorOf_sortedPartElem, I.colorOf_sortedPartElem] at hsupp
      have hmem : I.sortedPartElem c₁ (a c₁) ∈ I.parts c₂ := by
        rw [← Finset.mem_coe, ← hsupp]; exact I.sortedPartElem_mem_parts c₁ (a c₁)
      exact (I.colorOf_sortedPartElem c₁ (a c₁)).symm.trans (I.mem_parts_iff.mp hmem),
    fun comp ↦ by
      obtain ⟨j, rfl⟩ := Quot.exists_rep comp; refine ⟨I.colorOf j, ?_⟩
      change (treeDeleteZeroGraph (assembleTree hpos I a Tblock)).connectedComponentMk
          (I.sortedPartElem (I.colorOf j) (a (I.colorOf j))) =
        (treeDeleteZeroGraph (assembleTree hpos I a Tblock)).connectedComponentMk j
      rw [eq_comm, ← ConnectedComponent.mem_supp_iff,
        assembleTree_component_supp hpos I a Tblock hconn, I.colorOf_sortedPartElem]
      exact I.mem_parts_colorOf j⟩

private lemma assembleTree_treeDeleteZeroPartition_eq {m d : ℕ} {T : SimpleGraph (Fin (m + 1))}
    (hT : T.IsTree) (cMap : Fin d ≃ (treeDeleteZeroGraph T).ConnectedComponent) :
    assembleTree (treeDeleteZeroPartition cMap).1.2.1 (treeDeleteZeroPartition cMap).2
      (treeDeleteZeroRoot hT cMap)
      (fun c ↦ (treeDeleteZeroGraph T).comap (fun x ↦
        (treeDeleteZeroPartition cMap).2.sortedPartElem c
          (rootSwapEquiv ((treeDeleteZeroPartition cMap).1.2.1 c)
            (treeDeleteZeroRoot hT cMap c) x))) = T := by
  ext u v
  refine Fin.cases (fun v ↦ ?_) (fun i v ↦ ?_) u v
  · refine Fin.cases ?_ (fun j ↦ ?_) v
    · simp only [_root_.SimpleGraph.irrefl]
    · rw [assembleTree_adj_zero_succ]; refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h0j ↦ ?_⟩
      · rw [hc]; exact sortedPartElem_treeDeleteZeroRoot_adj hT cMap c
      · let c := cMap.symm ((treeDeleteZeroGraph T).connectedComponentMk j)
        have hj_c : (treeDeleteZeroGraph T).connectedComponentMk j = cMap c := by simp [c]
        have hr_eq : j = Classical.choose (treeDeleteZero_existsUnique_adj_zero hT (cMap c)) :=
          (Classical.choose_spec (treeDeleteZero_existsUnique_adj_zero hT (cMap c))).2 j ⟨hj_c, h0j⟩
        refine ⟨c, ?_⟩
        change j = (treeDeleteZeroPartition cMap).2.sortedPartElem c
          (((treeDeleteZeroPartition cMap).2.partOrderIso c).symm
            ⟨Classical.choose (treeDeleteZero_existsUnique_adj_zero hT (cMap c)), _⟩)
        rw [sortedPartElem_symm_partOrderIso, hr_eq]
  · refine Fin.cases ?_ (fun j ↦ ?_) v
    · rw [adj_comm, assembleTree_adj_zero_succ, T.adj_comm]
      refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h0i ↦ ?_⟩
      · rw [hc]; exact sortedPartElem_treeDeleteZeroRoot_adj hT cMap c
      · let c := cMap.symm ((treeDeleteZeroGraph T).connectedComponentMk i)
        have hi_c : (treeDeleteZeroGraph T).connectedComponentMk i = cMap c := by simp [c]
        have hr_eq : i = Classical.choose (treeDeleteZero_existsUnique_adj_zero hT (cMap c)) :=
          (Classical.choose_spec (treeDeleteZero_existsUnique_adj_zero hT (cMap c))).2 i ⟨hi_c, h0i⟩
        refine ⟨c, ?_⟩
        change i = (treeDeleteZeroPartition cMap).2.sortedPartElem c
          (((treeDeleteZeroPartition cMap).2.partOrderIso c).symm
            ⟨Classical.choose (treeDeleteZero_existsUnique_adj_zero hT (cMap c)), _⟩)
        rw [sortedPartElem_symm_partOrderIso, hr_eq]
    · rw [assembleTree_adj_succ_succ]
      refine ⟨fun ⟨c, hi, hj, hadj⟩ ↦ ?_, fun hij ↦ ?_⟩
      · simp only [comap_adj, Equiv.apply_symm_apply, sortedPartElem_symm_partOrderIso,
          treeDeleteZeroGraph_adj] at hadj
        exact hadj
      · have hreach : (treeDeleteZeroGraph T).Reachable i j := Adj.reachable hij
        let c := cMap.symm ((treeDeleteZeroGraph T).connectedComponentMk i)
        have hi : i ∈ (treeDeleteZeroPartition cMap).2.parts c := by
          rw [mem_treeDeleteZeroPartition_parts]; simp [c]
        have hj : j ∈ (treeDeleteZeroPartition cMap).2.parts c := by
          rw [mem_treeDeleteZeroPartition_parts, ConnectedComponent.eq.mpr hreach.symm]; simp [c]
        refine ⟨c, hi, hj, ?_⟩
        simpa only [comap_adj, Equiv.apply_symm_apply, sortedPartElem_symm_partOrderIso,
          treeDeleteZeroGraph_adj] using hij

private lemma spanningTreeComponentEquiv_left_inv {P : Type*} (G : SimpleGraph P)
    {m d : ℕ} (Γ : Fin (m + 1) → P)
    (p : Σ T : {T : SimpleGraph (Fin (m + 1)) //
        T ≤ incompGraph G Γ ∧ T.IsTree ∧
        Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d},
      (Fin d ≃ (treeDeleteZeroGraph T.1).ConnectedComponent)) :
    let part := treeDeleteZeroPartition p.2
    let a := treeDeleteZeroRoot p.1.2.2.1 p.2
    let Tblock : (c : Fin d) → SimpleGraph (Fin (part.1.1 c)) := fun c ↦
      (treeDeleteZeroGraph p.1.1).comap (fun x ↦ part.2.sortedPartElem c
        (rootSwapEquiv (part.1.2.1 c) (a c) x))
    let T' := assembleTree part.1.2.1 part.2 a Tblock
    let hT'le := assembleTree_le_incompGraph part.1.2.1 part.2 a Tblock
      (fun c ↦ p.1.2.1 (sortedPartElem_treeDeleteZeroRoot_adj p.1.2.2.1 p.2 c))
      (fun c ↦ treeDeleteZero_block_le p.1.2.1 p.1.2.2.1 p.2 c)
    let hT'tree := assembleTree_isTree part.1.2.1 part.1.2.2 part.2 a Tblock
      fun c ↦ treeDeleteZero_block_isTree p.1.2.2.1 p.2 c
    let cMap' := assembleTreeComponentEquiv part.1.2.1 part.2 a Tblock
      fun c ↦ (treeDeleteZero_block_isTree p.1.2.2.1 p.2 c).connected
    (⟨⟨T', hT'le, hT'tree, (Nat.card_congr cMap').symm.trans (Nat.card_fin d)⟩, cMap'⟩ :
      Σ T : {T : SimpleGraph (Fin (m + 1)) //
          T ≤ incompGraph G Γ ∧ T.IsTree ∧
          Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d},
        (Fin d ≃ (treeDeleteZeroGraph T.1).ConnectedComponent)) = p := by
  rcases p with ⟨⟨T, hTG, hTtree, hTcard⟩, cMap⟩
  dsimp only
  have hTeq : assembleTree (treeDeleteZeroPartition cMap).1.2.1 (treeDeleteZeroPartition cMap).2
      (treeDeleteZeroRoot hTtree cMap)
      (fun c ↦ (treeDeleteZeroGraph T).comap (fun x ↦
        (treeDeleteZeroPartition cMap).2.sortedPartElem c
          (rootSwapEquiv ((treeDeleteZeroPartition cMap).1.2.1 c)
            (treeDeleteZeroRoot hTtree cMap c) x))) = T :=
    assembleTree_treeDeleteZeroPartition_eq hTtree cMap
  refine Sigma.ext (Subtype.ext hTeq) ?_
  have heqv : ∀ {T₁ T₂ : SimpleGraph (Fin (m + 1))}, T₁ = T₂ →
      ∀ (f₁ : Fin d ≃ (treeDeleteZeroGraph T₁).ConnectedComponent)
      (f₂ : Fin d ≃ (treeDeleteZeroGraph T₂).ConnectedComponent),
      (∀ c, (f₁ c).supp = (f₂ c).supp) → HEq f₁ f₂ := by
    rintro T₁ _ rfl f₁ f₂ hs
    exact heq_of_eq (Equiv.ext fun c ↦ ConnectedComponent.supp_injective (hs c))
  refine heqv hTeq _ cMap fun c ↦ ?_
  have hsupp1 :
      ((assembleTreeComponentEquiv (treeDeleteZeroPartition cMap).1.2.1
        (treeDeleteZeroPartition cMap).2 (treeDeleteZeroRoot hTtree cMap)
        (fun c' ↦ (treeDeleteZeroGraph T).comap (fun x ↦
          (treeDeleteZeroPartition cMap).2.sortedPartElem c'
            (rootSwapEquiv ((treeDeleteZeroPartition cMap).1.2.1 c')
              (treeDeleteZeroRoot hTtree cMap c') x)))
        (fun c' ↦ (treeDeleteZero_block_isTree hTtree cMap c').connected) c).supp) =
      ((treeDeleteZeroPartition cMap).2.parts c : Set (Fin m)) := by
    change ((treeDeleteZeroGraph _).connectedComponentMk
      ((treeDeleteZeroPartition cMap).2.sortedPartElem c
        (treeDeleteZeroRoot hTtree cMap c))).supp = _
    rw [assembleTree_component_supp _ _ _ _
      (fun c' ↦ (treeDeleteZero_block_isTree hTtree cMap c').connected),
      (treeDeleteZeroPartition cMap).2.colorOf_sortedPartElem]
  have hsupp2 : (cMap c).supp = ((treeDeleteZeroPartition cMap).2.parts c : Set (Fin m)) := by
    ext j; rw [ConnectedComponent.mem_supp_iff, Finset.mem_coe, mem_treeDeleteZeroPartition_parts]
  exact hsupp1.trans hsupp2.symm

private lemma sigma_block_heq {P : Type*} (G : SimpleGraph P) {m d : ℕ} (Γ : Fin (m + 1) → P)
    {μ₁ μ₂ : {μ : Fin d → ℕ // (∀ c, 1 ≤ μ c) ∧ ∑ c, μ c = m}} (hμ : μ₁ = μ₂)
    {I₁ : OrderedTuplePartition m d μ₁.1} {I₂ : OrderedTuplePartition m d μ₂.1}
    (hparts : ∀ c, I₁.parts c = I₂.parts c)
    {a₁ : (c : Fin d) → Fin (μ₁.1 c)} {a₂ : (c : Fin d) → Fin (μ₂.1 c)}
    (ha_elem : ∀ c, I₁.sortedPartElem c (a₁ c) = I₂.sortedPartElem c (a₂ c))
    (Tb₁ : {Tb : (c : Fin d) → SimpleGraph (Fin (μ₁.1 c)) //
      ∀ c, (incompGraph G Γ).Adj 0 (I₁.sortedPartElem c (a₁ c)).succ ∧
        Tb c ≤ incompGraph G (fun x ↦ Γ (I₁.sortedPartElem c
          (rootSwapEquiv (μ₁.2.1 c) (a₁ c) x)).succ) ∧ (Tb c).IsTree})
    (Tb₂ : {Tb : (c : Fin d) → SimpleGraph (Fin (μ₂.1 c)) //
      ∀ c, (incompGraph G Γ).Adj 0 (I₂.sortedPartElem c (a₂ c)).succ ∧
        Tb c ≤ incompGraph G (fun x ↦ Γ (I₂.sortedPartElem c
          (rootSwapEquiv (μ₂.2.1 c) (a₂ c) x)).succ) ∧ (Tb c).IsTree})
    (hadj : ∀ c (x y : Fin (μ₁.1 c)), (Tb₁.1 c).Adj x y ↔
      (Tb₂.1 c).Adj (x.cast (congr_fun (congr_arg Subtype.val hμ) c))
        (y.cast (congr_fun (congr_arg Subtype.val hμ) c))) :
    (⟨μ₁, I₁, a₁, Tb₁⟩ :
      Σ μ : {μ : Fin d → ℕ // (∀ c, 1 ≤ μ c) ∧ ∑ c, μ c = m},
        Σ I : OrderedTuplePartition m d μ.1,
          Σ a : (c : Fin d) → Fin (μ.1 c),
            {Tblock : (c : Fin d) → SimpleGraph (Fin (μ.1 c)) //
              ∀ c, (incompGraph G Γ).Adj 0 (I.sortedPartElem c (a c)).succ ∧
                Tblock c ≤ incompGraph G (fun x ↦ Γ (I.sortedPartElem c
                  (rootSwapEquiv (μ.2.1 c) (a c) x)).succ) ∧ (Tblock c).IsTree}) =
      ⟨μ₂, I₂, a₂, Tb₂⟩ := by
  subst hμ
  have hI : I₁ = I₂ := by ext c j; simp [hparts c]
  subst hI
  have ha : a₁ = a₂ := funext fun c ↦ I₁.sortedPartElem_injective c (ha_elem c)
  subst ha
  have hTb : Tb₁ = Tb₂ := Subtype.ext (funext fun c ↦ by ext x y; exact hadj c x y)
  subst hTb; rfl

private lemma spanningTreeComponentEquiv_right_inv {P : Type*} (G : SimpleGraph P)
    {m d : ℕ} (Γ : Fin (m + 1) → P)
    (q : Σ μ : {μ : Fin d → ℕ // (∀ c, 1 ≤ μ c) ∧ ∑ c, μ c = m},
      Σ I : OrderedTuplePartition m d μ.1,
        Σ a : (c : Fin d) → Fin (μ.1 c),
          {Tblock : (c : Fin d) → SimpleGraph (Fin (μ.1 c)) //
            ∀ c, (incompGraph G Γ).Adj 0 (I.sortedPartElem c (a c)).succ ∧
              Tblock c ≤ incompGraph G (fun x ↦ Γ (I.sortedPartElem c
                (rootSwapEquiv (μ.2.1 c) (a c) x)).succ) ∧
              (Tblock c).IsTree}) :
    let T := assembleTree q.1.2.1 q.2.1 q.2.2.1 q.2.2.2.1
    let hTle := assembleTree_le_incompGraph q.1.2.1 q.2.1 q.2.2.1 q.2.2.2.1
      (fun c ↦ (q.2.2.2.2 c).1) (fun c ↦ (q.2.2.2.2 c).2.1)
    let hTtree := assembleTree_isTree q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2.1
      fun c ↦ (q.2.2.2.2 c).2.2
    let cMap := assembleTreeComponentEquiv q.1.2.1 q.2.1 q.2.2.1 q.2.2.2.1
      fun c ↦ (q.2.2.2.2 c).2.2.connected
    let part := treeDeleteZeroPartition cMap
    let a' := treeDeleteZeroRoot hTtree cMap
    let Tblock' : (c : Fin d) → SimpleGraph (Fin (part.1.1 c)) := fun c ↦
      (treeDeleteZeroGraph T).comap (fun x ↦ part.2.sortedPartElem c
        (rootSwapEquiv (part.1.2.1 c) (a' c) x))
    (⟨part.1, part.2, a', ⟨Tblock', fun c ↦
      ⟨hTle (sortedPartElem_treeDeleteZeroRoot_adj hTtree cMap c),
       treeDeleteZero_block_le hTle hTtree cMap c,
       treeDeleteZero_block_isTree hTtree cMap c⟩⟩⟩ :
      Σ μ : {μ : Fin d → ℕ // (∀ c, 1 ≤ μ c) ∧ ∑ c, μ c = m},
        Σ I : OrderedTuplePartition m d μ.1,
          Σ a : (c : Fin d) → Fin (μ.1 c),
            {Tblock : (c : Fin d) → SimpleGraph (Fin (μ.1 c)) //
              ∀ c, (incompGraph G Γ).Adj 0 (I.sortedPartElem c (a c)).succ ∧
                Tblock c ≤ incompGraph G (fun x ↦ Γ (I.sortedPartElem c
                  (rootSwapEquiv (μ.2.1 c) (a c) x)).succ) ∧
                (Tblock c).IsTree}) = q := by
  rcases q with ⟨μ, I, a, ⟨Tblock, hTblock⟩⟩
  dsimp only
  let T := assembleTree μ.2.1 I a Tblock
  let cMap := assembleTreeComponentEquiv μ.2.1 I a Tblock fun c ↦ (hTblock c).2.2.connected
  have hparts : ∀ c : Fin d, (treeDeleteZeroPartition cMap).2.parts c = I.parts c := fun c ↦ by
    ext j; rw [mem_treeDeleteZeroPartition_parts, ← ConnectedComponent.mem_supp_iff]
    have hsupp : (cMap c).supp = (I.parts c : Set (Fin m)) := by
      change ((treeDeleteZeroGraph T).connectedComponentMk (I.sortedPartElem c (a c))).supp = _
      rw [assembleTree_component_supp μ.2.1 I a Tblock (fun c' ↦ (hTblock c').2.2.connected),
        I.colorOf_sortedPartElem]
    rw [hsupp, Finset.mem_coe]
  have hμ : (treeDeleteZeroPartition cMap).1 = μ := Subtype.ext (funext fun c ↦ by
    change ((treeDeleteZeroPartition cMap).2.parts c).card = μ.1 c
    rw [hparts c, I.card_parts c])
  have hTtree : T.IsTree := assembleTree_isTree μ.2.1 μ.2.2 I a Tblock fun c ↦ (hTblock c).2.2
  have ha_elem : ∀ c : Fin d,
      (treeDeleteZeroPartition cMap).2.sortedPartElem c (treeDeleteZeroRoot hTtree cMap c) =
        I.sortedPartElem c (a c) := fun c ↦ by
    have hr_eq : Classical.choose (treeDeleteZero_existsUnique_adj_zero hTtree (cMap c)) =
        I.sortedPartElem c (a c) := by
      have hspec := Classical.choose_spec (treeDeleteZero_existsUnique_adj_zero hTtree (cMap c))
      exact (hspec.2 (I.sortedPartElem c (a c))
        ⟨rfl, (assembleTree_adj_zero_succ μ.2.1 I a Tblock _).mpr ⟨c, rfl⟩⟩).symm
    change (treeDeleteZeroPartition cMap).2.sortedPartElem c (treeDeleteZeroRoot hTtree cMap c) = _
    dsimp only [treeDeleteZeroRoot]; rw [sortedPartElem_symm_partOrderIso, hr_eq]
  refine sigma_block_heq G Γ hμ hparts ha_elem _ ⟨Tblock, hTblock⟩ fun c x y ↦ ?_
  change (treeDeleteZeroGraph T).Adj
    ((treeDeleteZeroPartition cMap).2.sortedPartElem c
      (rootSwapEquiv _ (treeDeleteZeroRoot hTtree cMap c) x))
    ((treeDeleteZeroPartition cMap).2.sortedPartElem c
      (rootSwapEquiv _ (treeDeleteZeroRoot hTtree cMap c) y)) ↔ _
  rw [treeDeleteZeroGraph_adj]
  have hswap : ∀ {μ₁ μ₂ : {μ : Fin d → ℕ // (∀ c, 1 ≤ μ c) ∧ ∑ c, μ c = m}} (hμ : μ₁ = μ₂)
      {I₁ : OrderedTuplePartition m d μ₁.1} {I₂ : OrderedTuplePartition m d μ₂.1},
      (∀ c, I₁.parts c = I₂.parts c) → ∀ {a₁ : (c : Fin d) → Fin (μ₁.1 c)}
      {a₂ : (c : Fin d) → Fin (μ₂.1 c)},
      (∀ c, I₁.sortedPartElem c (a₁ c) = I₂.sortedPartElem c (a₂ c)) →
      ∀ (c : Fin d) (z : Fin (μ₁.1 c)),
      I₁.sortedPartElem c (rootSwapEquiv (μ₁.2.1 c) (a₁ c) z) =
        I₂.sortedPartElem c (rootSwapEquiv (μ₂.2.1 c) (a₂ c)
          (z.cast (congr_fun (congr_arg Subtype.val hμ) c))) := by
    rintro μ₁ _ rfl I₁ I₂ hp a₁ a₂ ha c z
    have hI : I₁ = I₂ := by ext c' j; simp [hp c']
    subst hI
    have ha' : a₁ = a₂ := funext fun c' ↦ I₁.sortedPartElem_injective c' (ha c')
    subst ha'; rfl
  rw [hswap hμ hparts ha_elem c x, hswap hμ hparts ha_elem c y, assembleTree_adj_parts]

end TreeDecomposition

section ExposedEquiv

/-- Equivalence decomposing a spanning tree `T ≤ incompGraph G Γ` with `d` components after
deleting `0` (with a component labeling
`Fin d ≃ (treeDeleteZeroGraph T).ConnectedComponent`)
into an ordered partition `I`, root choices `a`, and block spanning trees `Tblock`. -/
noncomputable def spanningTreeComponentEquiv {P : Type*} (G : SimpleGraph P)
    {m d : ℕ} (Γ : Fin (m + 1) → P) :
    (Σ T : {T : SimpleGraph (Fin (m + 1)) //
        T ≤ incompGraph G Γ ∧ T.IsTree ∧
        Nat.card (treeDeleteZeroGraph T).ConnectedComponent = d},
      (Fin d ≃ (treeDeleteZeroGraph T.1).ConnectedComponent)) ≃
    Σ μ : {μ : Fin d → ℕ // (∀ c, 1 ≤ μ c) ∧ ∑ c, μ c = m},
      Σ I : OrderedTuplePartition m d μ.1,
        Σ a : (c : Fin d) → Fin (μ.1 c),
          {Tblock : (c : Fin d) → SimpleGraph (Fin (μ.1 c)) //
            ∀ c, (incompGraph G Γ).Adj 0 (I.sortedPartElem c (a c)).succ ∧
              Tblock c ≤ incompGraph G (fun x ↦ Γ (I.sortedPartElem c
                (rootSwapEquiv (μ.2.1 c) (a c) x)).succ) ∧
              (Tblock c).IsTree} where
  toFun p :=
    let part := treeDeleteZeroPartition p.2
    let a := treeDeleteZeroRoot p.1.2.2.1 p.2
    let Tblock : (c : Fin d) → SimpleGraph (Fin (part.1.1 c)) := fun c ↦
      (treeDeleteZeroGraph p.1.1).comap (fun x ↦ part.2.sortedPartElem c
        (rootSwapEquiv (part.1.2.1 c) (a c) x))
    ⟨part.1, part.2, a, ⟨Tblock, fun c ↦
      ⟨p.1.2.1 (sortedPartElem_treeDeleteZeroRoot_adj p.1.2.2.1 p.2 c),
       treeDeleteZero_block_le p.1.2.1 p.1.2.2.1 p.2 c,
       treeDeleteZero_block_isTree p.1.2.2.1 p.2 c⟩⟩⟩
  invFun q :=
    let T := assembleTree q.1.2.1 q.2.1 q.2.2.1 q.2.2.2.1
    let cMap := assembleTreeComponentEquiv q.1.2.1 q.2.1 q.2.2.1 q.2.2.2.1
      fun c ↦ (q.2.2.2.2 c).2.2.connected
    ⟨⟨T, assembleTree_le_incompGraph q.1.2.1 q.2.1 q.2.2.1 q.2.2.2.1
        (fun c ↦ (q.2.2.2.2 c).1) (fun c ↦ (q.2.2.2.2 c).2.1),
      assembleTree_isTree q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2.1 fun c ↦ (q.2.2.2.2 c).2.2,
      (Nat.card_congr cMap).symm.trans (Nat.card_fin d)⟩, cMap⟩
  left_inv := spanningTreeComponentEquiv_left_inv G Γ
  right_inv := spanningTreeComponentEquiv_right_inv G Γ

end ExposedEquiv

end PaperLib.SimpleGraph
