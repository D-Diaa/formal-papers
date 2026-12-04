module

public import PaperLib.Combinatorics.StructuralDecomposition.ConnectivitySystem.BranchDecomposition

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Empty-Leaf Pruning, Branch-Width Existence and Attainment, and Rooted Exact Shifts

Leaf-pruning reductions, cardinality formulas, existence and attainment of
`Connectivity.branchWidth`, and rooted exact-shift decompositions on ternary trees under standard
Lean axioms:

1. **Empty-leaf pruning (`Connectivity`)**: leaf-atom covering
   (`IsPreDecomposition.exists_leafAtom_mem`, `IsPreDecomposition.biUnion_leafAtom_eq_univ`),
   empty-leaf pruning (`IsDecomposition.exists_prune_empty_leaf`), and reduction to branch
   decompositions (`IsDecomposition.exists_branchDecomposition_of_card_le_one`).
2. **Existence, counting, and attainment (`Connectivity`)**: caterpillar branch decompositions
   (`exists_branchDecomposition_of_two_le`), `Fintype.card I + 2 = 2 * T.leaves.card`
   (`IsTernaryTree.card_eq_two_mul_leaves`), leaf and vertex counts
   (`IsBranchDecomposition.card_leaves_eq`, `IsBranchDecomposition.card_eq`), attainment of
   `branchWidth` (`isLeast_branchWidth_of_two_le`), and `branchWidth_eq_top_of_card_le_one`.
3. **Rooted exact-shift builder (`Connectivity`)**: converting pre-decompositions into exact
   decompositions (`IsPreDecomposition.exists_decomposition_of_closed_sdiff`).
4. **Concrete witnesses (`Connectivity`)**: `exists_branchDecomposition_fin_two`,
   `exists_branchDecomposition_fin_three`, and `exists_prune_empty_leaf_witness`.
-/

public section

namespace Connectivity

open SimpleGraph

/-! ### 1. Empty-Leaf Pruning and Reduction to Branch Decompositions -/

section LeafPruning

variable {U I : Type*}

private lemma eq_of_ncard_neighborSet_eq_one {T : SimpleGraph I} {ℓ s w : I}
    (hℓ : (T.neighborSet ℓ).ncard = 1) (hℓs : T.Adj ℓ s) (hℓw : T.Adj ℓ w) : w = s := by
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hℓ
  have h1 : w ∈ T.neighborSet ℓ := hℓw; have h2 : s ∈ T.neighborSet ℓ := hℓs
  rw [hu, Set.mem_singleton_iff] at h1 h2; exact h1.trans h2.symm

private lemma splitSide_subset_of_adj_ne {T : SimpleGraph I} (hT : T.IsTree) {s t u : I}
    (hst : T.Adj s t) (htu : T.Adj t u) (hus : u ≠ s) :
    hT.splitSide u t ⊆ hT.splitSide t s := by
  rw [← hT.compl_splitSide hst, Set.subset_compl_iff_disjoint_left, hT.splitSide_def,
    hT.splitSide_def]
  exact hT.disjoint_sector_of_isChild_ne ⟨hst.symm, hT.isAncestor_root t s⟩
    ⟨htu, hT.isAncestor_root t u⟩ hus.symm

private lemma ncard_splitSide_lt [Finite I] {T : SimpleGraph I} (hT : T.IsTree)
    {s t u : I} (hst : T.Adj s t) (htu : T.Adj t u) (hus : u ≠ s) :
    (hT.splitSide u t).ncard < (hT.splitSide t s).ncard :=
  Set.ncard_lt_ncard ⟨splitSide_subset_of_adj_ne hT hst htu hus, fun heq ↦
    hT.notMem_splitSide_of_adj htu.symm (heq (hT.self_mem_splitSide t s))⟩ (Set.toFinite _)

private lemma exists_two_other_adj {T : SimpleGraph I} (hT : T.IsTernaryTree) {s ℓ : I}
    (hs : (T.neighborSet s).ncard = 3) (hℓs : T.Adj s ℓ) :
    ∃ a b : I, a ≠ ℓ ∧ b ≠ ℓ ∧ a ≠ b ∧ T.Adj s a ∧ T.Adj s b ∧
      ∀ w : I, T.Adj s w → w = ℓ ∨ w = a ∨ w = b := by
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, ha1, ha2, ha3, hall⟩ := hT.exists_three_adj hs
  rcases hall ℓ hℓs with rfl | rfl | rfl
  exacts [⟨u₂, u₃, h12.symm, h13.symm, h23, ha2, ha3, hall⟩,
    ⟨u₁, u₃, h12, h23.symm, h13, ha1, ha3, fun w hw ↦ by rcases hall w hw <;> tauto⟩,
    ⟨u₁, u₂, h13, h23, h12, ha1, ha2, fun w hw ↦ by rcases hall w hw <;> tauto⟩]

private lemma exists_leafAtom_splitSide_of_isPreDecomposition [Fintype U] [DecidableEq U]
    {T : SimpleGraph I} {γ : I → I → Finset U} (hP : IsPreDecomposition T γ) :
    ∀ (n : ℕ) {s t : I}, T.Adj s t → (hP.isTernaryTree.isTree.splitSide t s).ncard ≤ n →
      ∀ x ∈ γ s t, ∃ ℓ : I, (T.neighborSet ℓ).ncard = 1 ∧
        ℓ ∈ hP.isTernaryTree.isTree.splitSide t s ∧ x ∈ leafAtom T γ ℓ := by
  have : Finite I := hP.isTernaryTree.finite; intro n; induction n with
  | zero =>
    intro s t _ hle _ _; have := (Set.ncard_pos (Set.toFinite _)).mpr
      ⟨t, hP.isTernaryTree.isTree.self_mem_splitSide t s⟩; omega
  | succ n ih =>
    intro s t hadj hle x hx; let hT := hP.isTernaryTree; let hTr := hT.isTree
    rcases hT.ncard_neighborSet t with ht1 | ht3
    · exact ⟨t, ht1, hTr.self_mem_splitSide t s, (leafAtom_eq_of_adj ht1 hadj.symm) ▸ hx⟩
    · obtain ⟨a, b, has, hbs, hab, hta, htb, _⟩ := exists_two_other_adj hT ht3 hadj.symm
      have hca := Nat.lt_succ_iff.mp ((ncard_splitSide_lt hTr hadj hta has).trans_le hle)
      have hcb := Nat.lt_succ_iff.mp ((ncard_splitSide_lt hTr hadj htb hbs).trans_le hle)
      have hnot : x ∉ γ t s := by rw [hP.compl_adj hadj, Finset.mem_compl]; exact not_not.mpr hx
      have hcov := hP.union_eq_univ ht3 has.symm hbs.symm hab hadj.symm hta htb
      rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ x) with h1 | hxb
      · rcases Finset.mem_union.mp h1 with hxs | hxa
        · exact (hnot hxs).elim
        · obtain ⟨ℓ, hℓ, hℓa, hxℓ⟩ := ih hta hca x hxa
          exact ⟨ℓ, hℓ, splitSide_subset_of_adj_ne hTr hadj hta has hℓa, hxℓ⟩
      · obtain ⟨ℓ, hℓ, hℓb, hxℓ⟩ := ih htb hcb x hxb
        exact ⟨ℓ, hℓ, splitSide_subset_of_adj_ne hTr hadj htb hbs hℓb, hxℓ⟩

/-- Every element of `U` lies in `leafAtom T γ ℓ` for some leaf `ℓ` of any pre-decomposition
`(T, γ)`. -/
theorem IsPreDecomposition.exists_leafAtom_mem [Fintype U] [DecidableEq U]
    {T : SimpleGraph I} {γ : I → I → Finset U} (hP : IsPreDecomposition T γ) (x : U) :
    ∃ ℓ : I, (T.neighborSet ℓ).ncard = 1 ∧ x ∈ leafAtom T γ ℓ := by
  have : Finite I := hP.isTernaryTree.finite; obtain ⟨s, t, hst⟩ := hP.isTernaryTree.exists_adj
  by_cases hx : x ∈ γ s t
  · obtain ⟨ℓ, hℓ, _, hm⟩ := exists_leafAtom_splitSide_of_isPreDecomposition hP _ hst le_rfl x hx
    exact ⟨ℓ, hℓ, hm⟩
  · have hx' : x ∈ γ t s := by rw [hP.compl_adj hst, Finset.mem_compl]; exact hx
    obtain ⟨ℓ, hℓ, _, hm⟩ :=
      exists_leafAtom_splitSide_of_isPreDecomposition hP _ hst.symm le_rfl x hx'
    exact ⟨ℓ, hℓ, hm⟩

/-- The union of `leafAtom T γ ℓ` over all leaves `ℓ` of a pre-decomposition `(T, γ)` is
`Finset.univ`. -/
theorem IsPreDecomposition.biUnion_leafAtom_eq_univ [Fintype U] [DecidableEq U] [Fintype I]
    {T : SimpleGraph I} [DecidableRel T.Adj] {γ : I → I → Finset U}
    (hP : IsPreDecomposition T γ) : T.leaves.biUnion (leafAtom T γ) = Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, mem_leaves_iff_ncard_eq_one, Finset.mem_univ, iff_true]
  exact hP.exists_leafAtom_mem x

private def pruneGraph (T : SimpleGraph I) (ℓ s a b : I) (hab : a ≠ b) :
    SimpleGraph {v : I // v ≠ ℓ ∧ v ≠ s} where
  Adj x y := T.Adj x.1 y.1 ∨ (x.1 = a ∧ y.1 = b) ∨ (x.1 = b ∧ y.1 = a)
  symm := ⟨fun _ _ h ↦ by rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [T.loopless.irrefl x.1 h, hab (h1.symm.trans h2), hab (h2.symm.trans h1)]⟩

private lemma isTree_pruneGraph {T : SimpleGraph I} (hT : T.IsTernaryTree) {ℓ s a b : I}
    (hℓ : (T.neighborSet ℓ).ncard = 1) (hℓs : T.Adj ℓ s) (haℓ : a ≠ ℓ) (hbℓ : b ≠ ℓ)
    (hab : a ≠ b) (hsa : T.Adj s a) (hsb : T.Adj s b)
    (hs_all : ∀ w : I, T.Adj s w → w = ℓ ∨ w = a ∨ w = b) :
    (pruneGraph T ℓ s a b hab).IsTree := by
  let hTr := hT.isTree; let I' := {v : I // v ≠ ℓ ∧ v ≠ s}; let T' := pruneGraph T ℓ s a b hab
  have liftWalk : ∀ {u v : I} (q : T.Walk u v), (∀ z ∈ q.support, z ≠ ℓ ∧ z ≠ s) →
      ∀ (hu : u ≠ ℓ ∧ u ≠ s) (hv : v ≠ ℓ ∧ v ≠ s), T'.Walk ⟨u, hu.1, hu.2⟩ ⟨v, hv.1, hv.2⟩ := by
    intro u v q hq hu hv; induction q with
    | nil => exact .nil
    | @cons _ y _ hxy q ih => exact .cons (Or.inl hxy) (ih (fun w hw ↦
        hq w (List.mem_cons_of_mem _ hw)) (hq y (List.mem_cons_of_mem _ q.start_mem_support)) hv)
  have hno_ℓ_aux : ∀ w : I, w ≠ ℓ → ℓ ∉ (hTr.uniquePath s w).support := fun w hw ↦ by
    have hw_side : w ∈ hTr.splitSide s ℓ := by
      rwa [← hTr.compl_splitSide hℓs, Set.mem_compl_iff, mem_splitSide_of_leaf hTr hℓs.symm hℓ]
    simpa [← hTr.uniquePath_reverse s w, Walk.support_reverse] using
      (reachable_deleteEdges_iff_notMem_uniquePath_support hTr hℓs w).mp
        ((reachable_deleteEdges_iff_mem_splitSide hTr hℓs).mpr hw_side)
  have hreach_a : ∀ u : I', T'.Reachable ⟨a, haℓ, hsa.ne'⟩ u := fun u ↦ by
    let p := hTr.uniquePath s u.1; have hp := hTr.uniquePath_isPath s u.1
    have hp_nil : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm u.2.2)
    let x := p.snd; have hx_adj : T.Adj s x := p.adj_snd hp_nil
    have hno_ℓ : ℓ ∉ p.support := hno_ℓ_aux u.1 u.2.1
    have hx_ne_ℓ : x ≠ ℓ := fun h ↦
      hno_ℓ (Eq.mp (congrArg (fun t ↦ t ∈ p.support) h) (p.getVert_mem_support 1))
    have hq_cons : Walk.cons hx_adj p.tail = p := Walk.cons_tail_eq p hp_nil
    have hp_nodup : p.support.Nodup := hp.support_nodup
    rw [← hq_cons, Walk.support_cons, List.nodup_cons] at hp_nodup
    have hw_tail : T'.Reachable ⟨x, hx_ne_ℓ, hx_adj.ne'⟩ u := ⟨liftWalk p.tail (fun z hz ↦
      ⟨fun h ↦ hno_ℓ (by rw [← hq_cons, Walk.support_cons]; subst h; exact .tail _ hz),
       fun h ↦ hp_nodup.1 (by subst h; exact hz)⟩) ⟨hx_ne_ℓ, hx_adj.ne'⟩ u.2⟩
    rcases hs_all x hx_adj with h1 | h1 | h1
    exacts [(hx_ne_ℓ h1).elim,
      (Subtype.ext h1.symm : (⟨a, haℓ, hsa.ne'⟩ : I') = ⟨x, hx_ne_ℓ, hx_adj.ne'⟩) ▸ hw_tail,
      (Adj.reachable (Or.inr (Or.inl ⟨rfl, h1⟩))).trans hw_tail]
  have hconn : T'.Connected :=
    (connected_iff _).mpr ⟨fun u v ↦ (hreach_a u).symm.trans (hreach_a v), ⟨⟨a, haℓ, hsa.ne'⟩⟩⟩
  have hbridge_ab : ∀ {x y : I'}, (x.1 = a ∧ y.1 = b) ∨ (x.1 = b ∧ y.1 = a) →
      T'.IsBridge s(x, y) := fun {x y} hxy ↦ by
    rw [isBridge_iff]; rintro ⟨p⟩
    have hb_not : b ∉ hTr.splitSide a s := Set.disjoint_left.mp
      (hTr.disjoint_splitSide hsa) (hTr.mem_splitSide_of_adj_ne hsa hsb hab.symm)
    have hinv : ∀ {c d : I'} (q : (T'.deleteEdges {s(x, y)}).Walk c d),
        c.1 ∈ hTr.splitSide a s → d.1 ∈ hTr.splitSide a s := fun q hc ↦ by
      induction q with | nil => exact hc | @cons _ d _ hcd _ ih =>
        refine ih ?_; by_contra hd
        have hd' : d.1 ∈ hTr.splitSide s a := by rwa [← hTr.compl_splitSide hsa.symm]
        rw [deleteEdges_adj] at hcd; rcases hcd.1 with hcd_T | ⟨hca, hdb⟩ | ⟨hcb, _⟩
        · exact d.2.2 (hTr.eq_endpoints_of_adj_of_mem_splitSide hsa.symm hcd_T hc hd').2
        · refine hcd.2 (Set.mem_singleton_iff.mpr ?_)
          rcases hxy with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
          · rw [Subtype.ext (hca.trans hxa.symm), Subtype.ext (hdb.trans hyb.symm)]
          · rw [Subtype.ext (hca.trans hya.symm), Subtype.ext (hdb.trans hxb.symm), Sym2.eq_swap]
        · exact hb_not (hcb ▸ hc)
    rcases hxy with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    exacts [hb_not (hyb ▸ hinv p (hxa ▸ hTr.self_mem_splitSide a s)),
      hb_not (hxb ▸ hinv p.reverse (hya ▸ hTr.self_mem_splitSide a s))]
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun x y hxy ↦ ?_⟩
  rcases hxy with hxy_T | h_ab
  · rw [isBridge_iff]; rintro ⟨p⟩
    have hproj : ∀ {c d : I'} (q : (T'.deleteEdges {s(x, y)}).Walk c d),
        (T.deleteEdges {s(x.1, y.1)}).Reachable c.1 d.1 := fun q ↦ by
      induction q with | nil => exact Reachable.rfl | @cons c d _ hcd _ ih =>
        refine Reachable.trans ?_ ih; rw [deleteEdges_adj] at hcd; rcases hcd.1 with hcd_T | hcab
        · refine Adj.reachable (deleteEdges_adj.mpr ⟨hcd_T, fun h ↦ hcd.2 ?_⟩)
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Set.mem_singleton_iff.mpr (by rw [Subtype.ext h1, Subtype.ext h2])
          · exact Set.mem_singleton_iff.mpr (by rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap])
        · have hne_s : ∀ z : I, s(z, s) ≠ s(x.1, y.1) := fun z h ↦ by
            rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_right z s) with h1 | h2
            exacts [x.2.2 h1.symm, y.2.2 h2.symm]
          have hcs : T.Adj c.1 s := by rcases hcab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
          have hsd : T.Adj s d.1 := by rcases hcab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
          exact (Adj.reachable (deleteEdges_adj.mpr ⟨hcs, fun h ↦ hne_s c.1
            (Set.mem_singleton_iff.mp h)⟩)).trans (Adj.reachable (deleteEdges_adj.mpr ⟨hsd,
              fun h ↦ hne_s d.1 (Sym2.eq_swap.trans (Set.mem_singleton_iff.mp h))⟩))
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hTr.isAcyclic hxy_T) (hproj p)
  · exact hbridge_ab h_ab

private noncomputable def pruneNbrEquiv {T : SimpleGraph I} (hT : T.IsTernaryTree) {ℓ s a b : I}
    (hℓ : (T.neighborSet ℓ).ncard = 1) (hℓs : T.Adj ℓ s) (haℓ : a ≠ ℓ) (hbℓ : b ≠ ℓ)
    (hab : a ≠ b) (hsa : T.Adj s a) (hsb : T.Adj s b)
    (hs_all : ∀ w : I, T.Adj s w → w = ℓ ∨ w = a ∨ w = b) (v : {v : I // v ≠ ℓ ∧ v ≠ s}) :
    (pruneGraph T ℓ s a b hab).neighborSet v ≃ T.neighborSet v.1 := by
  classical
  have hno_ab : ¬T.Adj a b := fun hadj ↦ by
    have h1 : (T.deleteEdges {s(s, b)}).Adj s a := deleteEdges_adj.mpr ⟨hsa, fun h ↦ by
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
        [exact hab h2; exact hsb.ne h1]⟩
    have h2 : (T.deleteEdges {s(s, b)}).Adj a b := deleteEdges_adj.mpr ⟨hadj, fun h ↦ by
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        [exact hsa.ne h1.symm; exact hab h1]⟩
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isTree.isAcyclic hsb)
      (h1.reachable.trans h2.reachable)
  have hv_ab : ∀ {z : T.neighborSet v.1}, z.1 = s → v.1 = a ∨ v.1 = b := fun {z} hzs ↦ by
    rcases hs_all v.1 (Eq.mp (congrArg (fun t ↦ T.Adj t v.1) hzs) z.2.symm) with h1 | h2 | h3
    exacts [(v.2.1 h1).elim, Or.inl h2, Or.inr h3]
  let toFun : (pruneGraph T ℓ s a b hab).neighborSet v → T.neighborSet v.1 := fun w ↦
    ⟨if (v.1 = a ∧ w.1.1 = b) ∨ (v.1 = b ∧ w.1.1 = a) then s else w.1.1, by
      have hw : T.Adj v.1 w.1.1 ∨ (v.1 = a ∧ w.1.1 = b) ∨ (v.1 = b ∧ w.1.1 = a) := w.2
      split_ifs with hc
      · rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hsa.symm; exact hsb.symm]
      · exact hw.resolve_right hc⟩
  let invFun : T.neighborSet v.1 → (pruneGraph T ℓ s a b hab).neighborSet v := fun z ↦
    ⟨if h : z.1 = s then if v.1 = a then ⟨b, hbℓ, hsb.ne'⟩ else ⟨a, haℓ, hsa.ne'⟩
     else ⟨z.1, fun hzℓ ↦ v.2.2 (eq_of_ncard_neighborSet_eq_one hℓ hℓs
       (Eq.mp (congrArg (fun t ↦ T.Adj t v.1) hzℓ) z.2.symm)), h⟩, by
      change T.Adj v.1 _ ∨ (v.1 = a ∧ _ = b) ∨ (v.1 = b ∧ _ = a)
      by_cases hzs : z.1 = s
      · simp only [hzs, ↓reduceDIte]; split_ifs with hva
        exacts [Or.inr (Or.inl ⟨hva, rfl⟩), Or.inr (Or.inr ⟨(hv_ab hzs).resolve_left hva, rfl⟩)]
      · simp only [hzs, ↓reduceDIte]; exact Or.inl z.2⟩
  refine ⟨toFun, invFun, fun w ↦ Subtype.ext (Subtype.ext ?_), fun z ↦ Subtype.ext ?_⟩
  · dsimp only [toFun, invFun]; by_cases hc : (v.1 = a ∧ w.1.1 = b) ∨ (v.1 = b ∧ w.1.1 = a)
    · simp only [hc, ↓reduceIte, ↓reduceDIte]
      rcases hc with ⟨hva, hwb⟩ | ⟨hvb, hwa⟩ <;> [simp [hva, hwb]; simp [hvb, hwa, hab.symm]]
    · simp only [hc, ↓reduceIte, w.1.2.2, ↓reduceDIte]
  · dsimp only [toFun, invFun]; by_cases hzs : z.1 = s
    · by_cases hva : v.1 = a <;> simp [hzs, hva, (hv_ab hzs).resolve_left, hab.symm]
    · simp only [hzs, ↓reduceDIte]; split_ifs with hc
      · rcases hc with ⟨hva, hzb⟩ | ⟨hvb, hza⟩
        exacts [(hno_ab (by rw [← hva, ← hzb]; exact z.2)).elim,
          (hno_ab (by rw [← hvb, ← hza]; exact z.2.symm)).elim]
      · rfl

/-- Pruning an empty leaf `ℓ` and its internal neighbor `s` from a decomposition `(T, γ)` on
at least `3` vertices yields a strictly smaller decomposition `(T', γ')` on
`{v : I // v ≠ ℓ ∧ v ≠ s}` preserving every remaining leaf atom and never increasing width. -/
theorem IsDecomposition.exists_prune_empty_leaf [Fintype U] [DecidableEq U]
    {T : SimpleGraph I} {γ : I → I → Finset U} (hD : IsDecomposition T γ)
    {ℓ : I} (hℓ : (T.neighborSet ℓ).ncard = 1) (hempty : leafAtom T γ ℓ = ∅)
    (hcard : 3 ≤ Nat.card I) :
    ∃ s : I, T.Adj ℓ s ∧ (T.neighborSet s).ncard = 3 ∧
      ∃ (T' : SimpleGraph {v : I // v ≠ ℓ ∧ v ≠ s})
        (γ' : {v : I // v ≠ ℓ ∧ v ≠ s} → {v : I // v ≠ ℓ ∧ v ≠ s} → Finset U),
        IsDecomposition T' γ' ∧ Nat.card {v : I // v ≠ ℓ ∧ v ≠ s} < Nat.card I ∧
          atomSet T' γ' ⊆ atomSet T γ ∧
          (∀ v : {v : I // v ≠ ℓ ∧ v ≠ s},
            ((T'.neighborSet v).ncard = 1 ↔ (T.neighborSet v.1).ncard = 1) ∧
            ((T'.neighborSet v).ncard = 1 → leafAtom T' γ' v = leafAtom T γ v.1)) ∧
          (∀ ⦃x y : {v : I // v ≠ ℓ ∧ v ≠ s}⦄, T'.Adj x y →
            ∃ u w : I, T.Adj u w ∧ γ' x y = γ u w) ∧
          (∀ κ : Finset U → ℝ, decompWidth κ T' γ' ≤ decompWidth κ T γ) := by
  classical
  have hfinI : Finite I := hD.isTernaryTree.finite; let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨s, hℓs, hatomℓ⟩ := exists_adj_leafAtom_eq (γ := γ) hℓ
  have hs3 : (T.neighborSet s).ncard = 3 := by
    rcases hD.isTernaryTree.ncard_neighborSet s with hs1 | hs3
    · exfalso; have hle2 : Nat.card I ≤ 2 := by
        rw [Nat.card_eq_fintype_card]; refine (Finset.card_le_card (t := ({ℓ, s} : Finset I))
          fun w _ ↦ by
            by_cases hwℓ : w = ℓ; · simp [hwℓ]
            · have hws : w ∈ hD.isTernaryTree.isTree.splitSide s ℓ := by
                rwa [← hD.isTernaryTree.isTree.compl_splitSide hℓs, Set.mem_compl_iff,
                  mem_splitSide_of_leaf hD.isTernaryTree.isTree hℓs.symm hℓ]
              rw [mem_splitSide_of_leaf hD.isTernaryTree.isTree hℓs hs1] at hws; simp [hws]).trans
          Finset.card_le_two
      omega
    · exact hs3
  obtain ⟨a, b, haℓ, hbℓ, hab, hsa, hsb, hs_all⟩ :=
    exists_two_other_adj hD.isTernaryTree hs3 hℓs.symm
  let I' := {v : I // v ≠ ℓ ∧ v ≠ s}; let T' := pruneGraph T ℓ s a b hab
  let γ' : I' → I' → Finset U := fun x y ↦
    if x.1 = a ∧ y.1 = b then γ a s else if x.1 = b ∧ y.1 = a then γ b s else γ x.1 y.1
  have hT'_tree := isTree_pruneGraph hD.isTernaryTree hℓ hℓs haℓ hbℓ hab hsa hsb hs_all
  let hnbr := pruneNbrEquiv hD.isTernaryTree hℓ hℓs haℓ hbℓ hab hsa hsb hs_all
  have hncard_eq : ∀ v : I', (T'.neighborSet v).ncard = (T.neighborSet v.1).ncard := fun v ↦ by
    have hc := Fintype.card_congr (hnbr v); simp only [Set.fintypeCard_eq_ncard] at hc; exact hc
  have hT'_tern : T'.IsTernaryTree := isTernaryTree_iff.mpr ⟨Subtype.finite, hT'_tree, fun v ↦ by
    rw [hncard_eq v]; exact hD.isTernaryTree.ncard_neighborSet v.1⟩
  have hγ_cov_s : γ s a ∪ γ s b = Finset.univ := by
    have hcov := hD.isPreDecomposition.union_eq_univ hs3 haℓ.symm hbℓ.symm hab hℓs.symm hsa hsb
    simpa [show γ s ℓ = ∅ by rw [← hatomℓ, hempty]] using hcov
  have hγ_disj_s : Disjoint (γ s a) (γ s b) := (hD.isExactAt hs3).disjoint hsa hsb hab
  have hγ_swap : ∀ {u w : I}, T.Adj s u → γ s u ∪ γ s w = Finset.univ →
      Disjoint (γ s u) (γ s w) → γ u s = γ s w := fun {u w} hsu hcov hd ↦ by
    rw [hD.compl_adj hsu]; ext x; have h1 := Finset.mem_union.mp (hcov ▸ Finset.mem_univ x)
    have h2 : ¬(x ∈ γ s u ∧ x ∈ γ s w) := fun ⟨ha, hb⟩ ↦ Finset.disjoint_left.mp hd ha hb
    simp only [Finset.mem_compl]; tauto
  have hγ_ab := hγ_swap hsa hγ_cov_s hγ_disj_s
  have hγ_ba := hγ_swap hsb (by rw [Finset.union_comm]; exact hγ_cov_s) hγ_disj_s.symm
  have hγ_edge_eq : ∀ (v : I') (w : T'.neighborSet v),
      γ' v w.1 = γ v.1 (hnbr v w).1 ∧ γ' w.1 v = γ (hnbr v w).1 v.1 := fun v w ↦ by
    dsimp only [γ', hnbr, pruneNbrEquiv, Equiv.coe_fn_mk]
    by_cases h1 : v.1 = a ∧ w.1.1 = b
    · rcases h1 with ⟨hva, hwb⟩; simp [hva, hwb, hab.symm, hγ_ba]
    · by_cases h2 : v.1 = b ∧ w.1.1 = a
      · rcases h2 with ⟨hvb, hwa⟩; simp [hvb, hwa, hab.symm, hγ_ab]
      · simp [h1, h2, show ¬(w.1.1 = a ∧ v.1 = b) from fun h ↦ h2 ⟨h.2, h.1⟩,
          show ¬(w.1.1 = b ∧ v.1 = a) from fun h ↦ h1 ⟨h.2, h.1⟩]
  have hD' : IsDecomposition T' γ' := by
    refine isDecomposition_iff.mpr ⟨isPreDecomposition_iff.mpr ⟨hT'_tern, fun x y hxy ↦ ?_,
      fun v hv u₁ u₂ u₃ h12 h13 h23 a1 a2 a3 ↦ ?_⟩, fun v hv ↦ isExactAt_iff.mpr
      fun u₁ u₂ a1 a2 h12 ↦ ?_⟩
    · rw [(hγ_edge_eq x ⟨y, hxy⟩).1, (hγ_edge_eq x ⟨y, hxy⟩).2]
      exact hD.compl_adj (hnbr x ⟨y, hxy⟩).2
    · have hinj := fun {a b : T'.neighborSet v} (hab : a ≠ b) h ↦
        hab (Subtype.ext (congrArg Subtype.val ((hnbr v).injective (Subtype.ext h))))
      rw [(hγ_edge_eq v ⟨u₁, a1⟩).1, (hγ_edge_eq v ⟨u₂, a2⟩).1, (hγ_edge_eq v ⟨u₃, a3⟩).1]
      exact hD.isPreDecomposition.union_eq_univ (hncard_eq v ▸ hv)
        (hinj (fun h ↦ h12 (congrArg Subtype.val h))) (hinj fun h ↦ h13 (congrArg Subtype.val h))
        (hinj fun h ↦ h23 (congrArg Subtype.val h))
        (hnbr v ⟨u₁, a1⟩).2 (hnbr v ⟨u₂, a2⟩).2 (hnbr v ⟨u₃, a3⟩).2
    · have hinj : (hnbr v ⟨u₁, a1⟩).1 ≠ (hnbr v ⟨u₂, a2⟩).1 := fun h ↦
        h12 (congrArg Subtype.val ((hnbr v).injective (Subtype.ext h)))
      rw [(hγ_edge_eq v ⟨u₁, a1⟩).1, (hγ_edge_eq v ⟨u₂, a2⟩).1]
      exact (hD.isExactAt (hncard_eq v ▸ hv)).disjoint
        (hnbr v ⟨u₁, a1⟩).2 (hnbr v ⟨u₂, a2⟩).2 hinj
  have hleaf : ∀ v : I', ((T'.neighborSet v).ncard = 1 ↔ (T.neighborSet v.1).ncard = 1) ∧
      ((T'.neighborSet v).ncard = 1 → leafAtom T' γ' v = leafAtom T γ v.1) := fun v ↦
    ⟨by rw [hncard_eq v], fun hv ↦ by
      obtain ⟨w, hw, hatom'⟩ := exists_adj_leafAtom_eq (γ := γ') hv
      rw [hatom', (hγ_edge_eq v ⟨w, hw⟩).2]
      exact (leafAtom_eq_of_adj ((hncard_eq v).symm.trans hv) (hnbr v ⟨w, hw⟩).2).symm⟩
  have hcard_lt : Nat.card I' < Nat.card I := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_of_notMem
      (f := Subtype.val) Subtype.val_injective (b := ℓ) (by rintro ⟨x, hx⟩; exact x.2.1 hx)
  refine ⟨s, hℓs, hs3, T', γ', hD', hcard_lt, ?_, hleaf, ?_, fun κ ↦ ?_⟩
  · intro X hX; rcases mem_atomSet_iff.mp hX with ⟨v, hv, rfl⟩
    rw [(hleaf v).2 hv]; exact leafAtom_mem_atomSet ((hleaf v).1.mp hv)
  · exact fun x y hxy ↦ ⟨x.1, (hnbr x ⟨y, hxy⟩).1, (hnbr x ⟨y, hxy⟩).2, (hγ_edge_eq x ⟨y, hxy⟩).1⟩
  · refine (decompWidth_le_iff_of_isTernaryTree hT'_tern).mpr fun x y hxy ↦ ?_
    rw [(hγ_edge_eq x ⟨y, hxy⟩).1]
    exact apply_le_decompWidth_of_isTernaryTree hD.isTernaryTree (hnbr x ⟨y, hxy⟩).2

private lemma exists_complete_decomposition_of_card_le_one.{u, v}
    {U : Type u} [Fintype U] [DecidableEq U] (hU : 2 ≤ Fintype.card U) :
    ∀ (n : ℕ) {I : Type v} {T : SimpleGraph I} {γ : I → I → Finset U},
      Nat.card I ≤ n → IsDecomposition T γ →
      (∀ ℓ : I, (T.neighborSet ℓ).ncard = 1 → (leafAtom T γ ℓ).card ≤ 1) →
      ∃ (I' : Type v) (T' : SimpleGraph I') (γ' : I' → I' → Finset U),
        IsBranchDecomposition T' γ' ∧ atomSet T' γ' ⊆ atomSet T γ ∧
          ∀ κ : Finset U → ℝ, decompWidth κ T' γ' ≤ decompWidth κ T γ := by
  intro n; induction n with
  | zero => intro I T γ hle hD _; have := hD.isTernaryTree.two_le_card; omega
  | succ n ih =>
    intro I T γ hle hD hleaf; classical
    by_cases hcomp : IsComplete T γ
    · exact ⟨I, T, γ, isBranchDecomposition_iff.mpr ⟨hD, hcomp⟩, Set.Subset.rfl, fun _ ↦ le_rfl⟩
    · rw [isComplete_iff] at hcomp; push Not at hcomp; obtain ⟨ℓ, hℓ, hne1⟩ := hcomp
      have hempty : leafAtom T γ ℓ = ∅ := by have := hleaf ℓ hℓ; rw [← Finset.card_eq_zero]; omega
      have h3 : 3 ≤ Nat.card I := by
        by_contra hlt; have hfin : Finite I := hD.isTernaryTree.finite
        let _ : Fintype I := Fintype.ofFinite I
        obtain ⟨s, hℓs, _⟩ := exists_adj_leafAtom_eq (γ := γ) hℓ
        have hall_two : ∀ w : I, w = ℓ ∨ w = s := fun w ↦ by
          by_contra hnot; push Not at hnot
          have hsub : ({ℓ, s, w} : Finset I).card ≤ Fintype.card I := Finset.card_le_univ _
          rw [Finset.card_insert_of_notMem (by simp [hℓs.ne, hnot.1.symm]),
            Finset.card_pair hnot.2.symm, ← Nat.card_eq_fintype_card] at hsub; omega
        have hs1 : (T.neighborSet s).ncard = 1 := by
          rw [show T.neighborSet s = {ℓ} from Set.ext fun z ↦
            ⟨fun hz ↦ (hall_two z).resolve_right fun h ↦ T.loopless.irrefl _ (h ▸ hz),
             fun hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hℓs.symm⟩, Set.ncard_singleton]
        have huniv_sub : (Finset.univ : Finset U) ⊆ leafAtom T γ s := fun x _ ↦ by
          obtain ⟨w, _, hx⟩ := hD.exists_leafAtom_mem x; rcases hall_two w with rfl | rfl
          exacts [(Finset.notMem_empty x (hempty ▸ hx)).elim, hx]
        have := Finset.card_le_card huniv_sub; rw [Finset.card_univ] at this
        have := hleaf s hs1; omega
      obtain ⟨s, -, -, T₁, γ₁, hD₁, hlt₁, hsub₁, hleaf₁, _, hwd₁⟩ :=
        hD.exists_prune_empty_leaf hℓ hempty h3
      obtain ⟨I₂, T₂, γ₂, hB₂, hsub₂, hwd₂⟩ := ih (by omega) hD₁ fun v hv ↦ by
        rw [(hleaf₁ v).2 hv]; exact hleaf v.1 ((hleaf₁ v).1.mp hv)
      exact ⟨I₂, T₂, γ₂, hB₂, hsub₂.trans hsub₁, fun κ ↦ (hwd₂ κ).trans (hwd₁ κ)⟩

/-- Any decomposition `(T, γ)` of a finite set `U` with `2 ≤ Fintype.card U` whose leaf atoms
all have cardinality at most `1` reduces to a branch decomposition without increasing width or
introducing new leaf atoms. -/
theorem IsDecomposition.exists_branchDecomposition_of_card_le_one [Fintype U] [DecidableEq U]
    {T : SimpleGraph I} {γ : I → I → Finset U} (hD : IsDecomposition T γ)
    (hU : 2 ≤ Fintype.card U)
    (hcard : ∀ ℓ : I, (T.neighborSet ℓ).ncard = 1 → (leafAtom T γ ℓ).card ≤ 1) :
    ∃ (m : ℕ) (T' : SimpleGraph (Fin m)) (γ' : Fin m → Fin m → Finset U),
      IsBranchDecomposition T' γ' ∧ atomSet T' γ' ⊆ atomSet T γ ∧
        ∀ κ : Finset U → ℝ, decompWidth κ T' γ' ≤ decompWidth κ T γ := by
  have : Finite I := hD.isTernaryTree.finite
  obtain ⟨I', T', γ', hB', hsub', hwd'⟩ :=
    exists_complete_decomposition_of_card_le_one hU (Nat.card I) le_rfl hD hcard
  obtain ⟨m, T'', γ'', _, hB'', _, hatom'', hwd''⟩ := hB'.exists_fin_iso
  exact ⟨m, T'', γ'', hB'', fun X hX ↦ hsub' (hatom'' ▸ hX), fun κ ↦ hwd'' κ ▸ hwd' κ⟩

end LeafPruning

/-! ### 2. Existence, Leaf Counting, Attainment, and Triviality of `branchWidth` -/

section ExistenceAndAttainment

variable {U I : Type*}

private lemma isDecomposition_of_leafMap [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
    {T : SimpleGraph I} [DecidableRel T.Adj] (hT : T.IsTernaryTree) (f : I → Finset U)
    (hdisj : (T.leaves : Set I).PairwiseDisjoint f) (hcov : T.leaves.biUnion f = Finset.univ) :
    let γ : I → I → Finset U := fun s t ↦
      (T.leaves.filter fun ℓ ↦ s ∉ (hT.isTree.uniquePath ℓ t).support).biUnion f
    IsDecomposition T γ ∧ ∀ ℓ : I, (T.neighborSet ℓ).ncard = 1 → leafAtom T γ ℓ = f ℓ := by
  classical
  let hTr := hT.isTree; let γ : I → I → Finset U := fun s t ↦
    (T.leaves.filter fun ℓ ↦ s ∉ (hTr.uniquePath ℓ t).support).biUnion f
  have hγ_side : ∀ {s t : I}, T.Adj s t →
      γ s t = (T.leaves.filter fun ℓ ↦ ℓ ∈ hTr.splitSide t s).biUnion f := fun {s t} hst ↦ by
    dsimp only [γ]; congr 1; ext ℓ; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    rw [← reachable_deleteEdges_iff_notMem_uniquePath_support hTr hst ℓ,
      reachable_deleteEdges_iff_mem_splitSide hTr hst]
  have hcompl : ∀ ⦃s t : I⦄, T.Adj s t → γ t s = (γ s t)ᶜ := fun s t hst ↦ by
    rw [hγ_side hst, hγ_side hst.symm]; ext x
    simp only [Finset.mem_compl, Finset.mem_biUnion, Finset.mem_filter]; constructor
    · rintro ⟨ℓ, ⟨hℓ, hℓ_s⟩, hx⟩ ⟨ℓ', ⟨hℓ', hℓ'_t⟩, hx'⟩
      have hne : ℓ ≠ ℓ' := fun h ↦ by
        subst h; rw [← hTr.compl_splitSide hst.symm] at hℓ_s; exact hℓ_s hℓ'_t
      exact Finset.disjoint_left.mp (hdisj hℓ hℓ' hne) hx hx'
    · intro hnot; obtain ⟨ℓ, hℓ, hxℓ⟩ := Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ x)
      by_cases hℓ_t : ℓ ∈ hTr.splitSide t s
      · exact (hnot ⟨ℓ, ⟨hℓ, hℓ_t⟩, hxℓ⟩).elim
      · exact ⟨ℓ, ⟨hℓ, by rwa [← hTr.compl_splitSide hst.symm]⟩, hxℓ⟩
  have hpart : ∀ s : I, (T.neighborSet s).ncard = 3 →
      ∀ u₁ u₂ u₃ : I, u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ → T.Adj s u₁ → T.Adj s u₂ → T.Adj s u₃ →
      γ s u₁ ∪ γ s u₂ ∪ γ s u₃ = Finset.univ := fun s hs u₁ u₂ u₃ h12 h13 h23 a1 a2 a3 ↦ by
    have hset : ({u₁, u₂, u₃} : Finset I) = T.neighborFinset s := by
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ (T.mem_neighborFinset s z).mpr ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [T.card_neighborFinset_eq_degree, ← T.card_neighborSet_eq_degree,
          Set.fintypeCard_eq_ncard, hs, Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_pair h23]
    rw [hγ_side a1, hγ_side a2, hγ_side a3]; ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, iff_true]
    obtain ⟨ℓ, hℓ, hxℓ⟩ := Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ x)
    have hℓ_deg : (T.neighborSet ℓ).ncard = 1 := mem_leaves_iff_ncard_eq_one.mp hℓ
    have hℓs : ℓ ≠ s := fun h ↦ by subst h; omega
    have hsub := mem_splitSide_uniquePath_snd hTr (Ne.symm hℓs)
    have hsnd : (hTr.uniquePath s ℓ).snd ∈ T.neighborFinset s := (T.mem_neighborFinset s _).mpr
      ((hTr.uniquePath s ℓ).adj_snd (Walk.not_nil_of_ne (Ne.symm hℓs)))
    rw [← hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hsnd
    rcases hsnd with hu1 | hu2 | hu3
    exacts [Or.inl (Or.inl ⟨ℓ, ⟨hℓ, hu1 ▸ hsub⟩, hxℓ⟩),
      Or.inl (Or.inr ⟨ℓ, ⟨hℓ, hu2 ▸ hsub⟩, hxℓ⟩), Or.inr ⟨ℓ, ⟨hℓ, hu3 ▸ hsub⟩, hxℓ⟩]
  have hex : ∀ s : I, (T.neighborSet s).ncard = 3 → IsExactAt T γ s := fun s _ ↦
    isExactAt_iff.mpr fun u₁ u₂ ha1 ha2 hne ↦ by
      rw [hγ_side ha1, hγ_side ha2, Finset.disjoint_left]; rintro x hx1 hx2
      obtain ⟨ℓ₁, hℓ₁, hxℓ₁⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨ℓ₂, hℓ₂, hxℓ₂⟩ := Finset.mem_biUnion.mp hx2
      simp only [Finset.mem_filter] at hℓ₁ hℓ₂
      have hne_ℓ : ℓ₁ ≠ ℓ₂ := fun heq ↦ Set.disjoint_left.mp
        (hTr.disjoint_sector_of_isChild_ne ⟨ha1, hTr.isAncestor_root s u₁⟩
          ⟨ha2, hTr.isAncestor_root s u₂⟩ hne)
        ((hTr.splitSide_def u₁ s) ▸ hℓ₁.2) ((hTr.splitSide_def u₂ s) ▸ (heq ▸ hℓ₂.2))
      exact Finset.disjoint_left.mp (hdisj hℓ₁.1 hℓ₂.1 hne_ℓ) hxℓ₁ hxℓ₂
  refine ⟨isDecomposition_iff.mpr ⟨isPreDecomposition_iff.mpr ⟨hT, hcompl, hpart⟩, hex⟩,
    fun ℓ hℓ ↦ ?_⟩
  obtain ⟨u, hu, hatom⟩ := exists_adj_leafAtom_eq (γ := γ) hℓ; rw [hatom, hγ_side hu.symm]
  have hfilt : (T.leaves.filter fun w ↦ w ∈ hTr.splitSide ℓ u) = {ℓ} := by
    ext w; simp only [Finset.mem_filter, mem_leaves_iff_ncard_eq_one, Finset.mem_singleton]
    exact ⟨fun ⟨_, hw⟩ ↦ (mem_splitSide_of_leaf hTr hu.symm hℓ).mp hw,
      fun hw ↦ hw.symm ▸ ⟨hℓ, hTr.self_mem_splitSide ℓ u⟩⟩
  rw [hfilt, Finset.singleton_biUnion]

/-- Every finite universe `U` with `2 ≤ Fintype.card U` admits a branch decomposition, built
explicitly on `SimpleGraph.IsTernaryTree.caterpillar (Fintype.card U)`. -/
theorem exists_branchDecomposition_of_two_le [Fintype U] [DecidableEq U]
    (hU : 2 ≤ Fintype.card U) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (γ : Fin m → Fin m → Finset U),
      IsBranchDecomposition T γ := by
  classical
  let n := Fintype.card U; let T := IsTernaryTree.caterpillar n
  have hT : T.IsTernaryTree := IsTernaryTree.isTernaryTree_caterpillar hU
  let e : T.leaves ≃ U :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, IsTernaryTree.card_leaves_caterpillar hU])
  let f : Fin (2 * n - 2) → Finset U := fun ℓ ↦ if h : ℓ ∈ T.leaves then {e ⟨ℓ, h⟩} else ∅
  have hdisj : (T.leaves : Set (Fin (2 * n - 2))).PairwiseDisjoint f := fun ℓ₁ h1 ℓ₂ h2 hne ↦ by
    have h1' : ℓ₁ ∈ T.leaves := h1; have h2' : ℓ₂ ∈ T.leaves := h2
    dsimp only [Function.onFun, f]; split_ifs; rw [Finset.disjoint_singleton]
    exact fun heq ↦ hne (congrArg Subtype.val (e.injective heq))
  have hcov : T.leaves.biUnion f = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    have hx : (e.symm x).1 ∈ T.leaves := (e.symm x).2
    refine ⟨(e.symm x).1, hx, ?_⟩; dsimp only [f]; split_ifs; simp
  obtain ⟨hD, hleaf⟩ := isDecomposition_of_leafMap hT f hdisj hcov
  refine ⟨2 * n - 2, T, _, isBranchDecomposition_iff.mpr ⟨hD, isComplete_iff.mpr fun ℓ hℓ ↦ ?_⟩⟩
  rw [hleaf ℓ hℓ]; have hmem : ℓ ∈ T.leaves := mem_leaves_iff_ncard_eq_one.mpr hℓ
  dsimp only [f]; split_ifs; exact Finset.card_singleton _

/-- In any finite ternary tree `T : SimpleGraph I`, `Fintype.card I + 2 = 2 * T.leaves.card`. -/
theorem IsTernaryTree.card_eq_two_mul_leaves [Fintype I] {T : SimpleGraph I}
    [DecidableRel T.Adj] (hT : T.IsTernaryTree) : Fintype.card I + 2 = 2 * T.leaves.card := by
  classical
  have hsum := T.sum_degrees_eq_twice_card_edges; have hedges := hT.isTree.card_edgeFinset
  have hsplit := card_leaves_add_card_internalNodes (G := T)
  have hdisj : Disjoint T.leaves T.internalNodes := Finset.disjoint_left.mpr fun v h1 h2 ↦
    (mem_internalNodes_iff.mp h2) (mem_leaves_iff.mp h1)
  have hunion : T.leaves ∪ T.internalNodes = Finset.univ := by
    ext v; simp [mem_leaves_iff, mem_internalNodes_iff, em]
  have hsum_split : ∑ v : I, T.degree v = T.leaves.card + 3 * T.internalNodes.card := by
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl fun v hv ↦ mem_leaves_iff.mp hv, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.sum_congr rfl fun v hv ↦ (hT.degree_eq_one_or_three v).resolve_left
        (mem_internalNodes_iff.mp hv), Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Every branch decomposition `(T, γ)` of `U` on a finite index type `I` has exactly
`Fintype.card U` leaves. -/
theorem IsBranchDecomposition.card_leaves_eq [Fintype U] [DecidableEq U] [Fintype I]
    {T : SimpleGraph I} [DecidableRel T.Adj] {γ : I → I → Finset U}
    (hB : IsBranchDecomposition T γ) : T.leaves.card = Fintype.card U := by
  have hU : Fintype.card U = ∑ ℓ ∈ T.leaves, (leafAtom T γ ℓ).card := by
    rw [← Finset.card_univ, ← hB.isDecomposition.biUnion_leafAtom_eq_univ,
      Finset.card_biUnion hB.isDecomposition.pairwiseDisjoint_leafAtom]
  have hsum : ∑ ℓ ∈ T.leaves, (leafAtom T γ ℓ).card = T.leaves.card := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_congr rfl fun ℓ hℓ ↦
      hB.isComplete.card_leafAtom_eq_one (mem_leaves_iff_ncard_eq_one.mp hℓ)
  exact (hU.trans hsum).symm

/-- Every branch decomposition `(T, γ)` of `U` on a finite index type `I` has exactly
`2 * Fintype.card U - 2` vertices. -/
theorem IsBranchDecomposition.card_eq [Fintype U] [DecidableEq U] [Fintype I]
    {T : SimpleGraph I} {γ : I → I → Finset U} (hB : IsBranchDecomposition T γ) :
    Fintype.card I = 2 * Fintype.card U - 2 := by
  classical
  have h1 := IsTernaryTree.card_eq_two_mul_leaves hB.isTernaryTree
  have h2 := hB.card_leaves_eq; have h3 := hB.isTernaryTree.two_le_card_leaves; omega

/-- Whenever `2 ≤ Fintype.card U`, `branchWidth κ` is attained as the least element of the set of
widths of all branch decompositions of `U`. -/
theorem isLeast_branchWidth_of_two_le [Fintype U] [DecidableEq U] (κ : Finset U → ℝ)
    (hU : 2 ≤ Fintype.card U) :
    IsLeast {w : WithTop ℝ | ∃ (m : ℕ) (T : SimpleGraph (Fin m))
      (γ : Fin m → Fin m → Finset U),
      IsBranchDecomposition T γ ∧ (decompWidth κ T γ : WithTop ℝ) = w} (branchWidth κ) := by
  classical
  let m := 2 * Fintype.card U - 2
  let Cand := {p : SimpleGraph (Fin m) × (Fin m → Fin m → Finset U) //
    IsBranchDecomposition p.1 p.2}
  have : Finite (SimpleGraph (Fin m)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin m) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  have : Finite Cand := Subtype.finite; let _ : Fintype Cand := Fintype.ofFinite Cand
  have hne : (Finset.univ : Finset Cand).Nonempty := by
    obtain ⟨k, T, γ, hB⟩ := exists_branchDecomposition_of_two_le (U := U) hU
    have hk : Fintype.card (Fin k) = m := hB.card_eq
    rw [Fintype.card_fin] at hk; subst hk; exact ⟨⟨(T, γ), hB⟩, Finset.mem_univ _⟩
  obtain ⟨p₀, -, hp₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset Cand) (fun p ↦ decompWidth κ p.1.1 p.1.2) hne
  have hlb : ∀ ⦃k : ℕ⦄ ⦃T : SimpleGraph (Fin k)⦄ ⦃γ : Fin k → Fin k → Finset U⦄,
      IsBranchDecomposition T γ →
      (decompWidth κ p₀.1.1 p₀.1.2 : WithTop ℝ) ≤ (decompWidth κ T γ : WithTop ℝ) := by
    intro k T γ hB; have hk : Fintype.card (Fin k) = m := hB.card_eq
    rw [Fintype.card_fin] at hk; subst hk
    exact WithTop.coe_le_coe.mpr (hp₀_min ⟨(T, γ), hB⟩ (Finset.mem_univ _))
  have hbw_eq : branchWidth κ = (decompWidth κ p₀.1.1 p₀.1.2 : WithTop ℝ) :=
    le_antisymm (branchWidth_le p₀.2) (le_branchWidth hlb)
  refine ⟨⟨m, p₀.1.1, p₀.1.2, p₀.2, hbw_eq.symm⟩, ?_⟩
  rintro _ ⟨k, T, γ, hB, rfl⟩; rw [hbw_eq]; exact hlb hB

/-- If `Fintype.card U ≤ 1`, no branch decomposition of `U` exists and `branchWidth κ = ⊤`. -/
theorem branchWidth_eq_top_of_card_le_one [Fintype U] [DecidableEq U] (κ : Finset U → ℝ)
    (hU : Fintype.card U ≤ 1) : branchWidth κ = ⊤ := by
  classical
  refine top_le_iff.mp (le_branchWidth fun {m} T γ hB ↦ ?_); exfalso
  have h1 := hB.isTernaryTree.two_le_card_leaves; have h2 := hB.card_leaves_eq; omega

end ExistenceAndAttainment

/-! ### 3. Rooted Exact-Shift Decomposition Builder -/

section ClosedSdiff

variable {U I : Type*}

private noncomputable def rootedShiftDown [Fintype U] [DecidableEq U] [DecidableEq I]
    {T : SimpleGraph I} (hT : T.IsTernaryTree) (r : I) (γ : I → I → Finset U) :
    ℕ → I → Finset U
  | 0, _ => ∅
  | n + 1, v =>
    let p := hT.isTree.treeParent r v; let c := hT.treeChildren r p
    if v = r then ∅ else if p = r then γ r v else
      let X := (rootedShiftDown hT r γ n p)ᶜ
      if v = c.1 then (γ p c.1 \ X) \ (γ p c.2 \ X) else γ p c.2 \ X

private lemma rootedShiftDown_succ_ne [Fintype U] [DecidableEq U] [DecidableEq I]
    {T : SimpleGraph I} (hT : T.IsTernaryTree) (r : I) (γ : I → I → Finset U)
    (n : ℕ) {v : I} (hv : v ≠ r) :
    let p := hT.isTree.treeParent r v; let c := hT.treeChildren r p
    let X := (rootedShiftDown hT r γ n p)ᶜ
    rootedShiftDown hT r γ (n + 1) v = if p = r then γ r v else
      if v = c.1 then (γ p c.1 \ X) \ (γ p c.2 \ X) else γ p c.2 \ X := by
  dsimp only [rootedShiftDown]; rw [ite_eq_right_iff.mpr fun h ↦ (hv h).elim]

/-- Given a pre-decomposition `(T, γ)` whose edge labels satisfy a predicate `P` closed under
complement and set difference, there exists a decomposition `(T, γ')` on `T` whose edge labels
still satisfy `P` and whose leaf atoms are subsets of the original leaf atoms. -/
theorem IsPreDecomposition.exists_decomposition_of_closed_sdiff [Fintype U] [DecidableEq U]
    {T : SimpleGraph I} {γ : I → I → Finset U} (hP : IsPreDecomposition T γ)
    (P : Finset U → Prop) (hcompl : ∀ X : Finset U, P X → P Xᶜ)
    (hsdiff : ∀ A B : Finset U, P A → P B → P (A \ B))
    (hinit : ∀ ⦃u v : I⦄, T.Adj u v → P (γ u v)) :
    ∃ γ' : I → I → Finset U, IsDecomposition T γ' ∧ (∀ ⦃u v : I⦄, T.Adj u v → P (γ' u v)) ∧
      (∀ ℓ : I, (T.neighborSet ℓ).ncard = 1 → leafAtom T γ' ℓ ⊆ leafAtom T γ ℓ) := by
  classical
  let hT := hP.isTernaryTree; let hTr := hT.isTree; obtain ⟨r, hr⟩ := hT.exists_leaf
  let down : I → Finset U := fun v ↦ rootedShiftDown hT r γ (T.vertexLength r v) v
  have hdown_eq : ∀ {v : I} (hv : v ≠ r),
      let p := hTr.treeParent r v; let c := hT.treeChildren r p
      down v = if p = r then γ r v else if v = c.1 then
        (γ p c.1 \ (down p)ᶜ) \ (γ p c.2 \ (down p)ᶜ) else γ p c.2 \ (down p)ᶜ := fun hv ↦ by
    dsimp only [down]; rw [← hTr.vertexLength_treeParent_add_one hv]
    exact rootedShiftDown_succ_ne hT r γ _ hv
  have hdown_children : ∀ {s : I} (hs : (T.neighborSet s).ncard = 3),
      let c := hT.treeChildren r s; let X := (down s)ᶜ
      down c.1 = (γ s c.1 \ X) \ (γ s c.2 \ X) ∧ down c.2 = γ s c.2 \ X := fun {s} hs ↦ by
    obtain ⟨hc12, _, _, hc1, hc2, _⟩ := hT.treeChildren_spec hr hs
    have hsr : s ≠ r := fun h ↦ by subst h; omega
    exact ⟨by simp only [hdown_eq hc1.ne_root, hTr.isAncestor_treeParent_of_isChild hc1, hsr,
        ↓reduceIte], by simp only [hdown_eq hc2.ne_root,
        hTr.isAncestor_treeParent_of_isChild hc2, hsr, hc12.symm, ↓reduceIte]⟩
  have hdown_sub : ∀ {v : I}, v ≠ r → down v ⊆ γ (hTr.treeParent r v) v := fun {v} hv ↦ by
    rw [hdown_eq hv]; generalize hpar : hTr.treeParent r v = s; split_ifs with hs hc
    · rw [hs]
    · exact (Finset.sdiff_subset.trans Finset.sdiff_subset).trans (by rw [hc])
    · obtain ⟨_, _, _, _, _, hall⟩ :=
        hT.treeChildren_spec hr (hpar ▸ hT.ncard_eq_three_of_treeParent_ne hv (hpar ▸ hs))
      have hv_pp : v ≠ hTr.treeParent r s := fun h ↦ by
        have h1 := hTr.vertexLength_treeParent_add_one hv
        have h2 := hTr.vertexLength_treeParent_add_one (hpar ▸ hs)
        rw [hpar] at h1 h2; rw [← h] at h2; omega
      have hvc2 : v = (hT.treeChildren r s).2 := by
        rcases hall v (hpar ▸ hTr.adj_treeParent hv) with h1 | h2 | h3
        exacts [(hv_pp h1).elim, (hc h2).elim, h3]
      rw [hvc2]; exact Finset.sdiff_subset
  let γ' : I → I → Finset U := fun a b ↦
    if hTr.IsChild r a b then down b else if hTr.IsChild r b a then (down a)ᶜ else γ a b
  have hγ'_child : ∀ {a b : I}, hTr.IsChild r a b → γ' a b = down b ∧ γ' b a = (down b)ᶜ :=
    fun {a b} hab ↦ by
      have hnot : ¬hTr.IsChild r b a := fun hba ↦ by
        have := hab.vertexLength_eq; have := hba.vertexLength_eq; omega
      simp only [γ', hab, hnot, ↓reduceIte, and_self]
  have hcompl' : ∀ ⦃a b : I⦄, T.Adj a b → γ' b a = (γ' a b)ᶜ := fun a b hab ↦ by
    rcases (hTr.adj_iff_isChild_or_isChild (o := r)).mp hab with h1 | h2
    · obtain ⟨e1, e2⟩ := hγ'_child h1; rw [e1, e2]
    · obtain ⟨e1, e2⟩ := hγ'_child h2; rw [e1, e2, compl_compl]
  have hP_down : ∀ n : ℕ, ∀ v : I, T.vertexLength r v ≤ n → v ≠ r → P (down v) := by
    intro n; induction n with
    | zero => intro v _ hv; have := hTr.vertexLength_pos_of_ne hv; omega
    | succ n ih =>
      intro v hle hv; rw [hdown_eq hv]; by_cases hs : hTr.treeParent r v = r
      · simp only [hs, ↓reduceIte]; exact hinit (hs ▸ hTr.adj_treeParent hv)
      · obtain ⟨_, _, _, hc1, hc2, _⟩ :=
          hT.treeChildren_spec hr (hT.ncard_eq_three_of_treeParent_ne hv hs)
        have hlen : T.vertexLength r (hTr.treeParent r v) ≤ n := by
          have := hTr.vertexLength_treeParent_add_one hv; omega
        have hPX := hcompl _ (ih _ hlen hs)
        simp only [hs, ↓reduceIte]; split_ifs
        exacts [hsdiff _ _ (hsdiff _ _ (hinit hc1.adj) hPX) (hsdiff _ _ (hinit hc2.adj) hPX),
          hsdiff _ _ (hinit hc2.adj) hPX]
  have hP' : ∀ ⦃u v : I⦄, T.Adj u v → P (γ' u v) := fun u v huv ↦ by
    rcases (hTr.adj_iff_isChild_or_isChild (o := r)).mp huv with h1 | h2
    · rw [(hγ'_child h1).1]; exact hP_down _ v le_rfl h1.ne_root
    · rw [(hγ'_child h2).2]; exact hcompl _ (hP_down _ u le_rfl h2.ne_root)
  have hnode_triples : ∀ (s : I) (hs : (T.neighborSet s).ncard = 3),
      let p := hTr.treeParent r s; let c := hT.treeChildren r s
      γ' s p ∪ γ' s c.1 ∪ γ' s c.2 = Finset.univ ∧ Disjoint (γ' s p) (γ' s c.1) ∧
        Disjoint (γ' s p) (γ' s c.2) ∧ Disjoint (γ' s c.1) (γ' s c.2) := fun s hs ↦ by
    have hsr : s ≠ r := fun h ↦ by subst h; omega
    obtain ⟨hc12, hc1p, hc2p, hc1, hc2, _⟩ := hT.treeChildren_spec hr hs
    set p := hTr.treeParent r s; set c := hT.treeChildren r s
    have hpar : hTr.IsChild r p s := hTr.isChild_treeParent hsr
    have hp_eq : γ' s p = (down s)ᶜ := (hγ'_child hpar).2
    have hc1_eq : γ' s c.1 = (γ s c.1 \ (down s)ᶜ) \ (γ s c.2 \ (down s)ᶜ) := by
      rw [(hγ'_child hc1).1, (hdown_children hs).1]
    have hc2_eq : γ' s c.2 = γ s c.2 \ (down s)ᶜ := by
      rw [(hγ'_child hc2).1, (hdown_children hs).2]
    have hsub_p : γ s p ⊆ (down s)ᶜ := fun x hx ↦ Finset.mem_compl.mpr fun hxd ↦ by
      have hx' := hdown_sub hsr hxd; rw [hP.compl_adj hpar.adj, Finset.mem_compl] at hx
      exact hx hx'
    have hcov_orig := hP.union_eq_univ hs hc1p.symm hc2p.symm hc12 hpar.adj.symm hc1.adj hc2.adj
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hp_eq, hc1_eq, hc2_eq]; ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_univ, iff_true]
      by_cases hx : x ∈ down s
      · have hnp : x ∉ γ s p := fun hxp ↦ Finset.mem_compl.mp (hsub_p hxp) hx
        rcases Finset.mem_union.mp (hcov_orig ▸ Finset.mem_univ x) with h1 | h2
        · rcases Finset.mem_union.mp h1 with hp_m | hc1_m; · exact (hnp hp_m).elim
          by_cases hx2 : x ∈ γ s c.2
          exacts [Or.inr ⟨hx2, not_not.mpr hx⟩,
            Or.inl (Or.inr ⟨⟨hc1_m, not_not.mpr hx⟩, fun h ↦ hx2 h.1⟩)]
        · exact Or.inr ⟨h2, not_not.mpr hx⟩
      · exact Or.inl (Or.inl hx)
    · rw [hp_eq, hc1_eq, Finset.disjoint_left]
      exact fun x hxp hxc1 ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxc1).1).2 hxp
    · rw [hp_eq, hc2_eq, Finset.disjoint_left]
      exact fun x hxp hxc2 ↦ (Finset.mem_sdiff.mp hxc2).2 hxp
    · rw [hc1_eq, hc2_eq, Finset.disjoint_left]
      exact fun x hxc1 hxc2 ↦ (Finset.mem_sdiff.mp hxc1).2 hxc2
  have hcov' : ∀ s : I, (T.neighborSet s).ncard = 3 → ∀ u₁ u₂ u₃ : I,
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ → T.Adj s u₁ → T.Adj s u₂ → T.Adj s u₃ →
      γ' s u₁ ∪ γ' s u₂ ∪ γ' s u₃ = Finset.univ := fun s hs u₁ u₂ u₃ h12 h13 h23 a1 a2 a3 ↦ by
    obtain ⟨_, _, _, _, _, hall⟩ := hT.treeChildren_spec hr hs
    rcases hall u₁ a1 with rfl | rfl | rfl <;> rcases hall u₂ a2 with rfl | rfl | rfl <;>
      rcases hall u₃ a3 with rfl | rfl | rfl
    all_goals first | exact (h12 rfl).elim | exact (h13 rfl).elim | exact (h23 rfl).elim |
      (refine Eq.trans ?_ (hnode_triples s hs).1; ac_rfl)
  have hex' : ∀ s : I, (T.neighborSet s).ncard = 3 → IsExactAt T γ' s := fun s hs ↦
    isExactAt_iff.mpr fun u₁ u₂ ha1 ha2 h12 ↦ by
      obtain ⟨_, _, _, _, _, hall⟩ := hT.treeChildren_spec hr hs
      obtain ⟨_, hd1, hd2, hd3⟩ := hnode_triples s hs
      rcases hall u₁ ha1 with rfl | rfl | rfl <;> rcases hall u₂ ha2 with rfl | rfl | rfl
      all_goals first | exact (h12 rfl).elim | exact hd1 | exact hd2 | exact hd3 |
        exact hd1.symm | exact hd2.symm | exact hd3.symm
  refine ⟨γ', isDecomposition_iff.mpr ⟨isPreDecomposition_iff.mpr ⟨hT, hcompl', hcov'⟩, hex'⟩,
    hP', fun ℓ hℓ ↦ ?_⟩
  obtain ⟨w, hw, hatom'⟩ := exists_adj_leafAtom_eq (γ := γ') hℓ
  rw [hatom', leafAtom_eq_of_adj hℓ hw]
  by_cases hℓr : ℓ = r
  · subst hℓr; have hrc : hTr.IsChild ℓ ℓ w := ⟨hw, hTr.isAncestor_root ℓ w⟩
    rw [(hγ'_child hrc).2, hdown_eq hrc.ne_root, hTr.isAncestor_treeParent_of_isChild hrc]
    simp only [↓reduceIte, ← hP.compl_adj hw]; exact Finset.Subset.rfl
  · have hw_eq : w = hTr.treeParent r ℓ :=
      eq_of_ncard_neighborSet_eq_one hℓ (hTr.adj_treeParent hℓr).symm hw
    rw [(hγ'_child (hw_eq ▸ hTr.isChild_treeParent hℓr)).1, hw_eq]; exact hdown_sub hℓr

end ClosedSdiff

/-! ### 4. Concrete Branch-Decomposition and Pruning Witnesses -/

section Witnesses

private lemma isDecomposition_clawThree {U : Type*} [Fintype U] [DecidableEq U]
    (f : Fin 3 → Finset U) (hcov : f 0 ∪ f 1 ∪ f 2 = Finset.univ)
    (hd01 : Disjoint (f 0) (f 1)) (hd02 : Disjoint (f 0) (f 2)) (hd12 : Disjoint (f 1) (f 2)) :
    let γ : Option (Fin 3) → Option (Fin 3) → Finset U
      | none, some i => f i | some i, none => (f i)ᶜ | _, _ => ∅
    IsDecomposition (clawGraph 3) γ := by
  let γ : Option (Fin 3) → Option (Fin 3) → Finset U
    | none, some i => f i | some i, none => (f i)ᶜ | _, _ => ∅
  have hs : ∀ i : Fin 3, ((clawGraph 3).neighborSet (some i)).ncard ≠ 3 := fun i h ↦ by
    rw [← Set.fintypeCard_eq_ncard, (clawGraph 3).card_neighborSet_eq_degree,
      degree_clawGraph_some] at h; omega
  refine isDecomposition_iff.mpr ⟨isPreDecomposition_iff.mpr ⟨isTernaryTree_clawGraph_three,
    fun s t hst ↦ by rcases s with _ | i <;> rcases t with _ | j <;> simp at hst ⊢,
    fun s h u₁ u₂ u₃ h12 h13 h23 a1 a2 a3 ↦ ?_⟩,
    fun s h ↦ isExactAt_iff.mpr fun u₁ u₂ a1 a2 h12 ↦ ?_⟩
  · rcases s with _ | i
    · rcases u₁ with _ | i₁ <;> rcases u₂ with _ | i₂ <;> rcases u₃ with _ | i₃ <;>
        try (simp at a1 a2 a3; done)
      dsimp only [γ]; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃
      all_goals first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23 |
        (rw [← hcov]; ac_rfl)
    · exact (hs i h).elim
  · rcases s with _ | i
    · rcases u₁ with _ | i₁ <;> rcases u₂ with _ | i₂ <;> try (simp at a1 a2; done)
      dsimp only [γ]; fin_cases i₁ <;> fin_cases i₂
      all_goals first | exact absurd rfl h12 | exact hd01 | exact hd02 | exact hd12 |
        exact hd01.symm | exact hd02.symm | exact hd12.symm
    · exact (hs i h).elim

/-- Explicit branch decomposition of `Fin 2` on `pathGraph 2`. -/
theorem exists_branchDecomposition_fin_two :
    ∃ γ : Fin 2 → Fin 2 → Finset (Fin 2),
      IsBranchDecomposition (pathGraph 2) γ ∧
        leafAtom (pathGraph 2) γ 0 = {0} ∧ leafAtom (pathGraph 2) γ 1 = {1} := by
  let γ : Fin 2 → Fin 2 → Finset (Fin 2) := fun _ t ↦ {t}
  have hdeg : ∀ i : Fin 2, ((pathGraph 2).neighborSet i).ncard = 1 := fun i ↦ by
    rw [← Set.fintypeCard_eq_ncard, (pathGraph 2).card_neighborSet_eq_degree]
    fin_cases i <;> decide
  have h01 : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  have ha0 := leafAtom_eq_of_adj (γ := γ) (hdeg 0) h01
  have ha1 := leafAtom_eq_of_adj (γ := γ) (hdeg 1) h01.symm
  have hne3 : ∀ s : Fin 2, ((pathGraph 2).neighborSet s).ncard ≠ 3 := fun s h ↦ by
    have := hdeg s; omega
  refine ⟨γ, isBranchDecomposition_iff.mpr ⟨isDecomposition_iff.mpr
    ⟨isPreDecomposition_iff.mpr ⟨isTernaryTree_pathGraph_two, fun s t hst ↦ ?_,
      fun s h ↦ (hne3 s h).elim⟩, fun s h ↦ (hne3 s h).elim⟩,
    isComplete_iff.mpr fun ℓ _ ↦ ?_⟩, ha0, ha1⟩
  · fin_cases s <;> fin_cases t <;> simp [pathGraph_adj] at hst <;> decide
  · fin_cases ℓ
    · change (leafAtom (pathGraph 2) γ 0).card = 1; rw [ha0]; decide
    · change (leafAtom (pathGraph 2) γ 1).card = 1; rw [ha1]; decide

/-- Explicit branch decomposition of `Fin 3` on `clawGraph 3`. -/
theorem exists_branchDecomposition_fin_three :
    ∃ γ : Option (Fin 3) → Option (Fin 3) → Finset (Fin 3),
      IsBranchDecomposition (clawGraph 3) γ ∧
        ∀ i : Fin 3, leafAtom (clawGraph 3) γ (some i) = {i} := by
  let f : Fin 3 → Finset (Fin 3) := fun i ↦ {i}
  let γ : Option (Fin 3) → Option (Fin 3) → Finset (Fin 3)
    | none, some i => f i | some i, none => (f i)ᶜ | _, _ => ∅
  have ha : ∀ i : Fin 3, leafAtom (clawGraph 3) γ (some i) = {i} := fun i ↦
    leafAtom_eq_of_adj (u := none) (by rw [← Set.fintypeCard_eq_ncard,
      (clawGraph 3).card_neighborSet_eq_degree, degree_clawGraph_some]) (by simp)
  refine ⟨γ, isBranchDecomposition_iff.mpr
    ⟨isDecomposition_clawThree f (by decide) (by decide) (by decide) (by decide),
      isComplete_iff.mpr fun ℓ hℓ ↦ ?_⟩, ha⟩
  rcases ℓ with _ | i
  · exfalso; rw [← Set.fintypeCard_eq_ncard, (clawGraph 3).card_neighborSet_eq_degree,
      degree_clawGraph_none] at hℓ; omega
  · rw [ha i]; exact Finset.card_singleton i

/-- Concrete witness of empty-leaf pruning: on `Fin 2`, `clawGraph 3` admits a decomposition `γ`
with empty leaf `some 2`, and pruning `some 2` yields a branch decomposition `(T', γ')` on
`{v : Option (Fin 3) // v ≠ some 2 ∧ v ≠ none}` with atom set `{{0}, {1}}` and width bounded by
`(clawGraph 3, γ)`. -/
theorem exists_prune_empty_leaf_witness :
    ∃ γ : Option (Fin 3) → Option (Fin 3) → Finset (Fin 2),
      IsDecomposition (clawGraph 3) γ ∧ ((clawGraph 3).neighborSet (some 2)).ncard = 1 ∧
        leafAtom (clawGraph 3) γ (some 2) = ∅ ∧ ¬ IsBranchDecomposition (clawGraph 3) γ ∧
        ∃ (T' : SimpleGraph {v : Option (Fin 3) // v ≠ some 2 ∧ v ≠ none})
          (γ' : {v : Option (Fin 3) // v ≠ some 2 ∧ v ≠ none} →
            {v : Option (Fin 3) // v ≠ some 2 ∧ v ≠ none} → Finset (Fin 2)),
          IsBranchDecomposition T' γ' ∧ atomSet T' γ' = {{0}, {1}} ∧
            ∀ κ : Finset (Fin 2) → ℝ, decompWidth κ T' γ' ≤ decompWidth κ (clawGraph 3) γ := by
  let f : Fin 3 → Finset (Fin 2) | 0 => {0} | 1 => {1} | 2 => ∅
  let γ : Option (Fin 3) → Option (Fin 3) → Finset (Fin 2)
    | none, some i => f i | some i, none => (f i)ᶜ | _, _ => ∅
  have hdeg : ∀ i : Fin 3, ((clawGraph 3).neighborSet (some i)).ncard = 1 := fun i ↦ by
    rw [← Set.fintypeCard_eq_ncard, (clawGraph 3).card_neighborSet_eq_degree,
      degree_clawGraph_some]
  have ha : ∀ i : Fin 3, leafAtom (clawGraph 3) γ (some i) = f i :=
    fun i ↦ leafAtom_eq_of_adj (u := none) (hdeg i) (by simp)
  have hD := isDecomposition_clawThree f (by decide) (by decide) (by decide) (by decide)
  have hempty : leafAtom (clawGraph 3) γ (some 2) = ∅ := ha 2
  have hnotB : ¬ IsBranchDecomposition (clawGraph 3) γ := fun hB ↦ by
    have := hB.isComplete.card_leafAtom_eq_one (hdeg 2); rw [hempty, Finset.card_empty] at this
    omega
  have hcard : 3 ≤ Nat.card (Option (Fin 3)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]; omega
  obtain ⟨s, h2s, _, T', γ', hD', _, _, hleaf', _, hwd'⟩ :=
    hD.exists_prune_empty_leaf (hdeg 2) hempty hcard
  have hs_eq : s = none := by rcases s with _ | i <;> [rfl; simp at h2s]
  subst hs_eq
  have hcomp' : IsComplete T' γ' := isComplete_iff.mpr fun v hv ↦ by
    rcases v with ⟨_ | i, h2, hn⟩; · exact (hn rfl).elim
    rw [(hleaf' ⟨some i, h2, hn⟩).2 hv, ha i]
    fin_cases i <;> [decide; decide; exact (h2 rfl).elim]
  have hatom' : atomSet T' γ' = {{0}, {1}} := by
    ext X; simp only [mem_atomSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨⟨_ | i, h2, hn⟩, hv, rfl⟩; · exact (hn rfl).elim
      rw [(hleaf' ⟨some i, h2, hn⟩).2 hv, ha i]
      fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl; exact (h2 rfl).elim]
    · rintro (rfl | rfl)
      · have h0 := (hleaf' ⟨some 0, by decide, by decide⟩).1.mpr (hdeg 0)
        exact ⟨_, h0, by rw [(hleaf' ⟨some 0, by decide, by decide⟩).2 h0, ha 0]⟩
      · have h1 := (hleaf' ⟨some 1, by decide, by decide⟩).1.mpr (hdeg 1)
        exact ⟨_, h1, by rw [(hleaf' ⟨some 1, by decide, by decide⟩).2 h1, ha 1]⟩
  exact ⟨γ, hD, hdeg 2, hempty, hnotB, T', γ',
    isBranchDecomposition_iff.mpr ⟨hD', hcomp'⟩, hatom', hwd'⟩

end Witnesses

end Connectivity
