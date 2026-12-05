module

public import PaperLib.Combinatorics.PhylogeneticTree.RootedTriple

/-!
# Finite-Parent Phylogenetic Trees, Canonical Four-Leaf Trees, and Four-Leaf Inference Rules

This module constructs rooted phylogenetic trees from finite parent maps equipped with a strict
level function (`PhylogeneticTree.treeOfFinParent`), defines the five canonical four-leaf Newick
tree topologies (`fourStarTree`, `cherryTwoLeavesTree`, `doubleCherryTree`, `fanOverLeafTree`,
`caterpillarFourTree`) together with their clade, triple, and fan characterizations, and proves the
complete Dekker–Bryant four-leaf inference rules `(i)–(vi)` (`PhylogeneticTree.fourLeaf_inference_i`
through `PhylogeneticTree.fourLeaf_inference_vi`).

## Main declarations

- **Finite parent tree construction**: `PhylogeneticTree.treeOfFinParent`,
  `PhylogeneticTree.reachParBool`, `PhylogeneticTree.treeOfFinParent_isAncestor_iff`,
  `PhylogeneticTree.treeOfFinParent_cladeOf_eq`, `PhylogeneticTree.treeOfFinParent_lca_eq`.
- **Canonical four-leaf Newick trees**: `PhylogeneticTree.fourStarTree`,
  `PhylogeneticTree.cherryTwoLeavesTree`, `PhylogeneticTree.doubleCherryTree`,
  `PhylogeneticTree.fanOverLeafTree`, `PhylogeneticTree.caterpillarFourTree`.
- **Four-leaf inference rules**: `PhylogeneticTree.fourLeaf_inference_i`,
  `PhylogeneticTree.fourLeaf_inference_ii`, `PhylogeneticTree.fourLeaf_inference_iii`,
  `PhylogeneticTree.fourLeaf_inference_iv`, `PhylogeneticTree.fourLeaf_inference_v`,
  `PhylogeneticTree.fourLeaf_inference_vi`.
-/

public section

namespace PhylogeneticTree

universe u v

/-! ### 1. Finite Parent-Map Phylogenetic Trees -/

section FinParentTree

/-- Boolean reachability along a finite parent map bounded by `level v`. -/
def reachParBool {m : ℕ} (par : Fin m → Fin m) (level : Fin m → ℕ) (u v : Fin m) : Bool :=
  (List.range (level v + 1)).any fun k ↦ par^[k] v == u

theorem reachParBool_def {m : ℕ} (par : Fin m → Fin m) (level : Fin m → ℕ) (u v : Fin m) :
    reachParBool par level u v = (List.range (level v + 1)).any (fun k ↦ par^[k] v == u) := by
  simp [reachParBool]

private lemma reachParBool_iff {m : ℕ} (par : Fin m → Fin m) (level : Fin m → ℕ) (u v : Fin m) :
    reachParBool par level u v = true ↔ ∃ k ≤ level v, par^[k] v = u := by
  rw [reachParBool_def, List.any_eq_true]
  simp only [List.mem_range, beq_iff_eq, Nat.lt_succ_iff]

@[simp]
theorem reachParBool_self {m : ℕ} (par : Fin m → Fin m) (level : Fin m → ℕ) (v : Fin m) :
    reachParBool par level v v = true :=
  (reachParBool_iff par level v v).mpr ⟨0, Nat.zero_le _, rfl⟩

private lemma level_iter_par_le {m : ℕ} {root : Fin m} {par : Fin m → Fin m} {level : Fin m → ℕ}
    (hroot : par root = root) (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v) :
    ∀ k (x : Fin m), level (par^[k] x) ≤ level x
  | 0, _ => le_rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply]
    have hx : level (par x) ≤ level x := by
      rcases eq_or_ne x root with rfl | hx
      · rw [hroot]
      · exact (hle x hx).le
    exact (level_iter_par_le hroot hle k (par x)).trans hx

private lemma iter_par_root {m : ℕ} {root : Fin m} {par : Fin m → Fin m}
    (hroot : par root = root) : ∀ k, par^[k] root = root
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, hroot, iter_par_root hroot k]

private lemma level_add_step_le {m : ℕ} {root : Fin m} {par : Fin m → Fin m} {level : Fin m → ℕ}
    (hroot : par root = root) (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v) :
    ∀ (t : ℕ) (x : Fin m), (∀ i < t, par^[i] x ≠ root) → level (par^[t] x) + t ≤ level x
  | 0, x, _ => by simp
  | t + 1, x, ht => by
    have hprev := level_add_step_le hroot hle t x fun i hi ↦ ht i (Nat.lt_succ_of_lt hi)
    have hne : par^[t] x ≠ root := ht t (Nat.lt_succ_self t)
    have hstep := hle (par^[t] x) hne
    rw [Function.iterate_succ_apply']
    omega

private lemma exists_le_level_iter_par_eq {m : ℕ} {root : Fin m} {par : Fin m → Fin m}
    {level : Fin m → ℕ} (hroot : par root = root)
    (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v)
    (x u : Fin m) {k : ℕ} (hk : par^[k] x = u) :
    ∃ j ≤ level x, par^[j] x = u := by
  by_cases hle_k : k ≤ level x
  · exact ⟨k, hle_k, hk⟩
  · have hhit : ∃ j < level x + 1, par^[j] x = root := by
      by_contra hnone
      push Not at hnone
      have hbad := level_add_step_le hroot hle (level x + 1) x hnone
      omega
    obtain ⟨j, hjlt, hj⟩ := hhit
    have hjle : j ≤ level x := Nat.lt_succ_iff.mp hjlt
    have hk_eq : k = (k - j) + j := by omega
    refine ⟨j, hjle, ?_⟩
    rw [← hk, hk_eq, Function.iterate_add_apply, hj, iter_par_root hroot]

private lemma reachParBool_not_par {m : ℕ} {root : Fin m} {par : Fin m → Fin m}
    {level : Fin m → ℕ} (hroot : par root = root)
    (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v) {v : Fin m} (hv : v ≠ root) :
    reachParBool par level v (par v) = false := by
  rw [Bool.eq_false_iff, ne_eq, reachParBool_iff]
  rintro ⟨k, _, hk⟩
  have h1 := level_iter_par_le hroot hle k (par v)
  have h2 := hle v hv
  rw [hk] at h1
  omega

private lemma reachParBool_step {m : ℕ} {root : Fin m} {par : Fin m → Fin m} {level : Fin m → ℕ}
    (hroot : par root = root) (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v)
    (u v : Fin m) :
    reachParBool par level u v = true ↔
      u = v ∨ (v ≠ root ∧ reachParBool par level u (par v) = true) := by
  rw [reachParBool_iff, reachParBool_iff]
  constructor
  · rintro ⟨k, _, rfl⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      rcases eq_or_ne v root with rfl | hv
      · exact Or.inl (iter_par_root hroot (k + 1))
      · refine Or.inr ⟨hv, ?_⟩
        exact exists_le_level_iter_par_eq hroot hle (par v) (par^[k + 1] v)
          (Function.iterate_succ_apply par k v).symm
  · rintro (rfl | ⟨hv, k, hkle, hk⟩)
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · have := hle v hv
      exact ⟨k + 1, by omega, by rw [Function.iterate_succ_apply, hk]⟩

private def graphOfFinParent {m : ℕ} (root : Fin m) (par : Fin m → Fin m)
    (level : Fin m → ℕ) (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v) :
    SimpleGraph (Fin m) where
  Adj u v := (u ≠ root ∧ v = par u) ∨ (v ≠ root ∧ u = par v)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun v h ↦ h.elim
    (fun ⟨hv, heq⟩ ↦ (hle v hv).ne (congrArg level heq).symm)
    (fun ⟨hv, heq⟩ ↦ (hle v hv).ne (congrArg level heq).symm)⟩

private noncomputable def finParentEdgeEquiv {m : ℕ} (root : Fin m) (par : Fin m → Fin m)
    (level : Fin m → ℕ) (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v) :
    {v : Fin m // v ≠ root} ≃ (graphOfFinParent root par level hle).edgeSet :=
  Equiv.ofBijective (fun v ↦ ⟨s(v.1, par v.1), Or.inl ⟨v.2, rfl⟩⟩) ⟨fun v₁ v₂ heq ↦ by
    rcases Sym2.eq_iff.mp (Subtype.mk.inj heq) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · have := hle v₁.1 v₁.2
      have := hle v₂.1 v₂.2
      rw [h1, h2] at *
      omega,
    fun ⟨s, hs⟩ ↦ Sym2.ind (fun u w hs ↦ by
      have hs' : (graphOfFinParent root par level hle).Adj u w := hs
      rcases hs' with ⟨hu, rfl⟩ | ⟨hw, rfl⟩
      · exact ⟨⟨u, hu⟩, rfl⟩
      · exact ⟨⟨w, hw⟩, Subtype.ext Sym2.eq_swap⟩) s hs⟩

private lemma graphOfFinParent_isTree {m : ℕ} (root : Fin m) (par : Fin m → Fin m)
    (level : Fin m → ℕ) (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v) :
    (graphOfFinParent root par level hle).IsTree := by
  have hreach : ∀ v : Fin m, (graphOfFinParent root par level hle).Reachable v root := fun v ↦ by
    obtain ⟨k, hk⟩ : ∃ k, level v = k := ⟨_, rfl⟩
    induction k using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      rcases eq_or_ne v root with rfl | hv
      · rfl
      · exact (SimpleGraph.Adj.reachable (Or.inl ⟨hv, rfl⟩)).trans
          (ih (level (par v)) (hk ▸ hle v hv) (par v) rfl)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨{ preconnected := fun u v ↦ (hreach u).trans (hreach v).symm
            nonempty := ⟨root⟩ }, ?_⟩
  rw [← Nat.card_congr (finParentEdgeEquiv root par level hle), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  have heq : Fintype.card {v : Fin m // v ≠ root} =
      ((Finset.univ : Finset (Fin m)).erase root).card := by
    rw [← Fintype.card_coe ((Finset.univ : Finset (Fin m)).erase root)]
    exact Fintype.card_congr
      ⟨fun v ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩,
        fun v ↦ ⟨v.1, (Finset.mem_erase.mp v.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have : 0 < Fintype.card (Fin m) := Fintype.card_pos_iff.mpr ⟨root⟩
  omega

private lemma graphOfFinParent_child_and_isAncestor {m : ℕ} (root : Fin m) (par : Fin m → Fin m)
    (level : Fin m → ℕ) (hroot : par root = root)
    (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v) (v : Fin m) :
    (v ≠ root → (graphOfFinParent_isTree root par level hle).IsChild root (par v) v) ∧
    (∀ u : Fin m, (graphOfFinParent_isTree root par level hle).IsAncestor root u v ↔
      reachParBool par level u v = true) := by
  obtain ⟨k, hk⟩ : ∃ k, level v = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases hv : v = root
    · subst v
      refine ⟨fun h ↦ absurd rfl h, fun u ↦ ?_⟩
      rw [(graphOfFinParent_isTree root par level hle).isAncestor_root_iff, reachParBool_iff]
      refine ⟨fun h ↦ ⟨0, Nat.zero_le _, h.symm⟩, fun ⟨j, _, hj⟩ ↦ ?_⟩
      rw [iter_par_root hroot j] at hj
      exact hj.symm
    · have ih_par := ih (level (par v)) (hk ▸ hle v hv) (par v) rfl
      have hchild : (graphOfFinParent_isTree root par level hle).IsChild root (par v) v :=
        (((graphOfFinParent_isTree root par level hle).adj_iff_isChild_or_isChild
            (o := root)).mp (Or.inr ⟨hv, rfl⟩)).resolve_right fun hvp ↦ by
          have h1 := (ih_par.2 v).mp hvp.isAncestor
          rw [reachParBool_not_par hroot hle hv] at h1
          simp at h1
      refine ⟨fun _ ↦ hchild, fun u ↦ ?_⟩
      rw [(graphOfFinParent_isTree root par level hle).isAncestor_iff_eq_or_isAncestor_treeParent
          hv,
        (graphOfFinParent_isTree root par level hle).isAncestor_treeParent_of_isChild hchild,
        ih_par.2 u, reachParBool_step hroot hle u v]
      simp only [hv, ne_eq, not_false_eq_true, true_and]

/-- Constructs a `PhylogeneticTreeGraph (Fin n) (Fin m)` from an explicit finite parent map `par`
and strict level function `level : Fin m → ℕ`. -/
def treeOfFinParent {n m : ℕ} (root : Fin m) (par : Fin m → Fin m) (level : Fin m → ℕ)
    (leaf : Fin n ↪ Fin m) (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v)
    (hroot_not_leaf : ∀ i : Fin n, leaf i ≠ root)
    (hleaf : ∀ i : Fin n, ∀ v : Fin m, v = root ∨ par v ≠ leaf i)
    (hnonleaf : ∀ v : Fin m, (∀ i : Fin n, leaf i ≠ v) →
      ∃ c₁ c₂ : Fin m, c₁ ≠ c₂ ∧ c₁ ≠ root ∧ par c₁ = v ∧ c₂ ≠ root ∧ par c₂ = v) :
    PhylogeneticTreeGraph (Fin n) (Fin m) where
  graph := graphOfFinParent root par level hle
  isTree := graphOfFinParent_isTree root par level hle
  finite_verts := inferInstance
  root := root
  leaf := leaf
  leaf_ncard_le_one i := by
    refine (Set.ncard_le_ncard (t := {par (leaf i)}) (fun w hw ↦ ?_)
      (Set.finite_singleton _)).trans (by simp)
    rcases hw with ⟨_, rfl⟩ | ⟨hw_root, hpar⟩
    · rfl
    · exact absurd hpar.symm ((hleaf i w).resolve_left hw_root)
  no_nonroot_ncard_two v hv := by
    rcases em (∃ i : Fin n, leaf i = v) with ⟨i, rfl⟩ | hnl
    · have hle1 : ((graphOfFinParent root par level hle).neighborSet (leaf i)).ncard ≤ 1 := by
        refine (Set.ncard_le_ncard (t := {par (leaf i)}) (fun w hw ↦ ?_)
          (Set.finite_singleton _)).trans (by simp)
        rcases hw with ⟨_, rfl⟩ | ⟨hw_root, hpar⟩
        · rfl
        · exact absurd hpar.symm ((hleaf i w).resolve_left hw_root)
      omega
    · push Not at hnl
      obtain ⟨c₁, c₂, h12, hc₁r, hc₁p, hc₂r, hc₂p⟩ := hnonleaf v fun i h ↦ hnl i h
      have hltp := hle v hv
      have hlt1 := hle c₁ hc₁r
      have hlt2 := hle c₂ hc₂r
      rw [hc₁p] at hlt1; rw [hc₂p] at hlt2
      have hp1 : par v ≠ c₁ := fun h ↦ by rw [h] at hltp; omega
      have hp2 : par v ≠ c₂ := fun h ↦ by rw [h] at hltp; omega
      let S : Finset (Fin m) := {par v, c₁, c₂}
      have hsub : (S : Set (Fin m)) ⊆ (graphOfFinParent root par level hle).neighborSet v := by
        intro x hx
        simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inl ⟨hv, rfl⟩
        · exact Or.inr ⟨hc₁r, hc₁p.symm⟩
        · exact Or.inr ⟨hc₂r, hc₂p.symm⟩
      have hcard : S.card = 3 := by
        simp [S, Finset.card_insert_of_notMem, hp1, hp2, Finset.card_pair h12]
      have hncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, hcard] at hncard
      omega
  leaves_cover_ncard_le_one v hv hle1 := by
    by_contra hnl
    simp only [Set.mem_range, not_exists] at hnl
    obtain ⟨c₁, c₂, h12, hc₁r, hc₁p, hc₂r, hc₂p⟩ := hnonleaf v hnl
    have hltp := hle v hv
    have hlt1 := hle c₁ hc₁r
    have hlt2 := hle c₂ hc₂r
    rw [hc₁p] at hlt1; rw [hc₂p] at hlt2
    have hp1 : par v ≠ c₁ := fun h ↦ by rw [h] at hltp; omega
    have hp2 : par v ≠ c₂ := fun h ↦ by rw [h] at hltp; omega
    let S : Finset (Fin m) := {par v, c₁, c₂}
    have hsub : (S : Set (Fin m)) ⊆ (graphOfFinParent root par level hle).neighborSet v := by
      intro x hx
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl ⟨hv, rfl⟩
      · exact Or.inr ⟨hc₁r, hc₁p.symm⟩
      · exact Or.inr ⟨hc₂r, hc₂p.symm⟩
    have hcard : S.card = 3 := by
      simp [S, Finset.card_insert_of_notMem, hp1, hp2, Finset.card_pair h12]
    have hncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, hcard] at hncard
    omega
  root_ncard_ne_one := by
    obtain ⟨c₁, c₂, h12, hc₁r, hc₁p, hc₂r, hc₂p⟩ := hnonleaf root hroot_not_leaf
    let S : Finset (Fin m) := {c₁, c₂}
    have hsub : (S : Set (Fin m)) ⊆ (graphOfFinParent root par level hle).neighborSet root := by
      intro x hx
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inr ⟨hc₁r, hc₁p.symm⟩
      · exact Or.inr ⟨hc₂r, hc₂p.symm⟩
    have hncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_pair h12] at hncard
    omega

@[simp]
theorem treeOfFinParent_root {n m : ℕ} (root : Fin m) (par : Fin m → Fin m) (level : Fin m → ℕ)
    (leaf : Fin n ↪ Fin m) (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v)
    (hroot_not_leaf : ∀ i : Fin n, leaf i ≠ root)
    (hleaf : ∀ i : Fin n, ∀ v : Fin m, v = root ∨ par v ≠ leaf i)
    (hnonleaf : ∀ v : Fin m, (∀ i : Fin n, leaf i ≠ v) →
      ∃ c₁ c₂ : Fin m, c₁ ≠ c₂ ∧ c₁ ≠ root ∧ par c₁ = v ∧ c₂ ≠ root ∧ par c₂ = v) :
    (treeOfFinParent root par level leaf hle hroot_not_leaf hleaf hnonleaf).root = root := by
  simp [treeOfFinParent]

@[simp]
theorem treeOfFinParent_leaf {n m : ℕ} (root : Fin m) (par : Fin m → Fin m) (level : Fin m → ℕ)
    (leaf : Fin n ↪ Fin m) (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v)
    (hroot_not_leaf : ∀ i : Fin n, leaf i ≠ root)
    (hleaf : ∀ i : Fin n, ∀ v : Fin m, v = root ∨ par v ≠ leaf i)
    (hnonleaf : ∀ v : Fin m, (∀ i : Fin n, leaf i ≠ v) →
      ∃ c₁ c₂ : Fin m, c₁ ≠ c₂ ∧ c₁ ≠ root ∧ par c₁ = v ∧ c₂ ≠ root ∧ par c₂ = v)
    (i : Fin n) :
    (treeOfFinParent root par level leaf hle hroot_not_leaf hleaf hnonleaf).leaf i = leaf i := by
  simp [treeOfFinParent]

@[simp]
theorem treeOfFinParent_adj {n m : ℕ} (root : Fin m) (par : Fin m → Fin m) (level : Fin m → ℕ)
    (leaf : Fin n ↪ Fin m) (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v)
    (hroot_not_leaf : ∀ i : Fin n, leaf i ≠ root)
    (hleaf : ∀ i : Fin n, ∀ v : Fin m, v = root ∨ par v ≠ leaf i)
    (hnonleaf : ∀ v : Fin m, (∀ i : Fin n, leaf i ≠ v) →
      ∃ c₁ c₂ : Fin m, c₁ ≠ c₂ ∧ c₁ ≠ root ∧ par c₁ = v ∧ c₂ ≠ root ∧ par c₂ = v)
    (u v : Fin m) :
    (treeOfFinParent root par level leaf hle hroot_not_leaf hleaf hnonleaf).graph.Adj u v ↔
      (u ≠ root ∧ v = par u) ∨ (v ≠ root ∧ u = par v) := by
  simp [treeOfFinParent, graphOfFinParent]

theorem treeOfFinParent_isAncestor_iff {n m : ℕ} (root : Fin m) (par : Fin m → Fin m)
    (level : Fin m → ℕ) (leaf : Fin n ↪ Fin m) (hroot : par root = root)
    (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v)
    (hroot_not_leaf : ∀ i : Fin n, leaf i ≠ root)
    (hleaf : ∀ i : Fin n, ∀ v : Fin m, v = root ∨ par v ≠ leaf i)
    (hnonleaf : ∀ v : Fin m, (∀ i : Fin n, leaf i ≠ v) →
      ∃ c₁ c₂ : Fin m, c₁ ≠ c₂ ∧ c₁ ≠ root ∧ par c₁ = v ∧ c₂ ≠ root ∧ par c₂ = v)
    (u v : Fin m) :
    (treeOfFinParent root par level leaf hle hroot_not_leaf hleaf hnonleaf).isTree.IsAncestor
      (treeOfFinParent root par level leaf hle hroot_not_leaf hleaf hnonleaf).root u v ↔
      reachParBool par level u v = true :=
  (graphOfFinParent_child_and_isAncestor root par level hroot hle v).2 u

theorem treeOfFinParent_cladeOf_eq {n m : ℕ} (root : Fin m) (par : Fin m → Fin m)
    (level : Fin m → ℕ) (leaf : Fin n ↪ Fin m) (hroot : par root = root)
    (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v)
    (hroot_not_leaf : ∀ i : Fin n, leaf i ≠ root)
    (hleaf : ∀ i : Fin n, ∀ v : Fin m, v = root ∨ par v ≠ leaf i)
    (hnonleaf : ∀ v : Fin m, (∀ i : Fin n, leaf i ≠ v) →
      ∃ c₁ c₂ : Fin m, c₁ ≠ c₂ ∧ c₁ ≠ root ∧ par c₁ = v ∧ c₂ ≠ root ∧ par c₂ = v)
    (v : Fin m) :
    (treeOfFinParent root par level leaf hle hroot_not_leaf hleaf hnonleaf).cladeOf v =
      Finset.univ.filter fun i : Fin n ↦ reachParBool par level v (leaf i) = true := by
  ext i
  rw [PhylogeneticTreeGraph.mem_cladeOf_iff_isAncestor, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact treeOfFinParent_isAncestor_iff root par level leaf hroot hle hroot_not_leaf hleaf hnonleaf
    v (leaf i)

/-- Evaluates the lowest common ancestor of two leaves in `treeOfFinParent` via `reachParBool`. -/
theorem treeOfFinParent_lca_eq {n m : ℕ} (root : Fin m) (par : Fin m → Fin m)
    (level : Fin m → ℕ) (leaf : Fin n ↪ Fin m) (hroot : par root = root)
    (hle : ∀ v : Fin m, v ≠ root → level (par v) < level v)
    (hroot_not_leaf : ∀ i : Fin n, leaf i ≠ root)
    (hleaf : ∀ i : Fin n, ∀ v : Fin m, v = root ∨ par v ≠ leaf i)
    (hnonleaf : ∀ v : Fin m, (∀ i : Fin n, leaf i ≠ v) →
      ∃ c₁ c₂ : Fin m, c₁ ≠ c₂ ∧ c₁ ≠ root ∧ par c₁ = v ∧ c₂ ≠ root ∧ par c₂ = v)
    (i j : Fin n) (u : Fin m)
    (hu : reachParBool par level u (leaf i) = true ∧
      reachParBool par level u (leaf j) = true ∧
      ∀ w : Fin m, reachParBool par level w (leaf i) = true →
        reachParBool par level w (leaf j) = true → reachParBool par level w u = true) :
    (treeOfFinParent root par level leaf hle hroot_not_leaf hleaf hnonleaf).lca i j = u := by
  let T := treeOfFinParent root par level leaf hle hroot_not_leaf hleaf hnonleaf
  refine T.isTree.isAncestor_antisymm (o := T.root) ?_ ?_
  · dsimp only [T]
    rw [treeOfFinParent_isAncestor_iff root par level leaf hroot hle hroot_not_leaf hleaf hnonleaf]
    exact hu.2.2 (T.lca i j)
      ((treeOfFinParent_isAncestor_iff root par level leaf hroot hle hroot_not_leaf hleaf
        hnonleaf _ _).mp (T.lca_isAncestor_left i j))
      ((treeOfFinParent_isAncestor_iff root par level leaf hroot hle hroot_not_leaf hleaf
        hnonleaf _ _).mp (T.lca_isAncestor_right i j))
  · dsimp only [T]
    rw [(treeOfFinParent root par level leaf hle hroot_not_leaf hleaf
        hnonleaf).isAncestor_lca_iff_isAncestor,
      treeOfFinParent_isAncestor_iff root par level leaf hroot hle hroot_not_leaf hleaf hnonleaf,
      treeOfFinParent_isAncestor_iff root par level leaf hroot hle hroot_not_leaf hleaf hnonleaf]
    exact ⟨hu.1, hu.2.1⟩

end FinParentTree

/-! ### 2. Canonical Four-Leaf Newick Trees -/

section FourLeafTrees

private def fin4Cast {m : ℕ} (hm : 4 ≤ m) : Fin 4 ↪ Fin m :=
  ⟨Fin.castLE hm, Fin.castLE_injective hm⟩

/-- The four-leaf star tree `(0, 1, 2, 3)`. -/
def fourStarTree : PhylogeneticTreeGraph (Fin 4) (Fin 5) :=
  treeOfFinParent 4 ![4, 4, 4, 4, 4] ![1, 1, 1, 1, 0] (fin4Cast (by omega))
    (by decide) (by decide) (by decide) (by decide)

@[simp] theorem fourStarTree_root : fourStarTree.root = 4 := by
  simp [fourStarTree]

@[simp] theorem fourStarTree_leaf (i : Fin 4) :
    fourStarTree.leaf i = Fin.castLE (by decide) i := by
  simp [fourStarTree, treeOfFinParent, fin4Cast]

/-- The four-leaf tree `((0, 1), 2, 3)` with one cherry `{0, 1}` and two pendant leaves. -/
def cherryTwoLeavesTree : PhylogeneticTreeGraph (Fin 4) (Fin 6) :=
  treeOfFinParent 4 ![5, 5, 4, 4, 4, 4] ![2, 2, 1, 1, 0, 1] (fin4Cast (by omega))
    (by decide) (by decide) (by decide) (by decide)

@[simp] theorem cherryTwoLeavesTree_root : cherryTwoLeavesTree.root = 4 := by
  simp [cherryTwoLeavesTree]

@[simp] theorem cherryTwoLeavesTree_leaf (i : Fin 4) :
    cherryTwoLeavesTree.leaf i = Fin.castLE (by decide) i := by
  simp [cherryTwoLeavesTree, treeOfFinParent, fin4Cast]

/-- The four-leaf double-cherry tree `((0, 1), (2, 3))`. -/
def doubleCherryTree : PhylogeneticTreeGraph (Fin 4) (Fin 7) :=
  treeOfFinParent 4 ![5, 5, 6, 6, 4, 4, 4] ![2, 2, 2, 2, 0, 1, 1] (fin4Cast (by omega))
    (by decide) (by decide) (by decide) (by decide)

@[simp] theorem doubleCherryTree_root : doubleCherryTree.root = 4 := by
  simp [doubleCherryTree]

@[simp] theorem doubleCherryTree_leaf (i : Fin 4) :
    doubleCherryTree.leaf i = Fin.castLE (by decide) i := by
  simp [doubleCherryTree, treeOfFinParent, fin4Cast]

/-- The four-leaf tree `((0, 1, 2), 3)` with a 3-leaf fan over a single outgroup leaf. -/
def fanOverLeafTree : PhylogeneticTreeGraph (Fin 4) (Fin 6) :=
  treeOfFinParent 4 ![5, 5, 5, 4, 4, 4] ![2, 2, 2, 1, 0, 1] (fin4Cast (by omega))
    (by decide) (by decide) (by decide) (by decide)

@[simp] theorem fanOverLeafTree_root : fanOverLeafTree.root = 4 := by
  simp [fanOverLeafTree]

@[simp] theorem fanOverLeafTree_leaf (i : Fin 4) :
    fanOverLeafTree.leaf i = Fin.castLE (by decide) i := by
  simp [fanOverLeafTree, treeOfFinParent, fin4Cast]

/-- The four-leaf caterpillar tree `(((0, 1), 2), 3)`. -/
def caterpillarFourTree : PhylogeneticTreeGraph (Fin 4) (Fin 7) :=
  treeOfFinParent 4 ![6, 6, 5, 4, 4, 4, 5] ![3, 3, 2, 1, 0, 1, 2] (fin4Cast (by omega))
    (by decide) (by decide) (by decide) (by decide)

@[simp] theorem caterpillarFourTree_root : caterpillarFourTree.root = 4 := by
  simp [caterpillarFourTree]

@[simp] theorem caterpillarFourTree_leaf (i : Fin 4) :
    caterpillarFourTree.leaf i = Fin.castLE (by decide) i := by
  simp [caterpillarFourTree, treeOfFinParent, fin4Cast]

theorem fourStarTree_range_cladeOf :
    Set.range fourStarTree.cladeOf = {({0} : Finset (Fin 4)), {1}, {2}, {3}, {0, 1, 2, 3}} := by
  have hcl (v : Fin 5) : fourStarTree.cladeOf v =
      Finset.univ.filter fun i : Fin 4 ↦
        reachParBool ![4, 4, 4, 4, 4] ![1, 1, 1, 1, 0] v (fin4Cast (by omega) i) = true := by
    refine treeOfFinParent_cladeOf_eq _ _ _ _ ?_ _ _ _ _ v
    decide
  ext C
  simp only [hcl, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, rfl⟩; fin_cases v <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩

theorem cherryTwoLeavesTree_range_cladeOf :
    Set.range cherryTwoLeavesTree.cladeOf =
      {({0} : Finset (Fin 4)), {1}, {2}, {3}, {0, 1}, {0, 1, 2, 3}} := by
  have hcl (v : Fin 6) : cherryTwoLeavesTree.cladeOf v =
      Finset.univ.filter fun i : Fin 4 ↦
        reachParBool ![5, 5, 4, 4, 4, 4] ![2, 2, 1, 1, 0, 1] v (fin4Cast (by omega) i) = true := by
    refine treeOfFinParent_cladeOf_eq _ _ _ _ ?_ _ _ _ _ v
    decide
  ext C
  simp only [hcl, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, rfl⟩; fin_cases v <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨4, by decide⟩

theorem doubleCherryTree_range_cladeOf :
    Set.range doubleCherryTree.cladeOf =
      {({0} : Finset (Fin 4)), {1}, {2}, {3}, {0, 1}, {2, 3}, {0, 1, 2, 3}} := by
  have hcl (v : Fin 7) : doubleCherryTree.cladeOf v =
      Finset.univ.filter fun i : Fin 4 ↦
        reachParBool ![5, 5, 6, 6, 4, 4, 4] ![2, 2, 2, 2, 0, 1, 1] v
          (fin4Cast (by omega) i) = true := by
    refine treeOfFinParent_cladeOf_eq _ _ _ _ ?_ _ _ _ _ v
    decide
  ext C
  simp only [hcl, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, rfl⟩; fin_cases v <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨6, by decide⟩
    · exact ⟨4, by decide⟩

theorem fanOverLeafTree_range_cladeOf :
    Set.range fanOverLeafTree.cladeOf =
      {({0} : Finset (Fin 4)), {1}, {2}, {3}, {0, 1, 2}, {0, 1, 2, 3}} := by
  have hcl (v : Fin 6) : fanOverLeafTree.cladeOf v =
      Finset.univ.filter fun i : Fin 4 ↦
        reachParBool ![5, 5, 5, 4, 4, 4] ![2, 2, 2, 1, 0, 1] v (fin4Cast (by omega) i) = true := by
    refine treeOfFinParent_cladeOf_eq _ _ _ _ ?_ _ _ _ _ v
    decide
  ext C
  simp only [hcl, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, rfl⟩; fin_cases v <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨4, by decide⟩

theorem caterpillarFourTree_range_cladeOf :
    Set.range caterpillarFourTree.cladeOf =
      {({0} : Finset (Fin 4)), {1}, {2}, {3}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}} := by
  have hcl (v : Fin 7) : caterpillarFourTree.cladeOf v =
      Finset.univ.filter fun i : Fin 4 ↦
        reachParBool ![6, 6, 5, 4, 4, 4, 5] ![3, 3, 2, 1, 0, 1, 2] v
          (fin4Cast (by omega) i) = true := by
    refine treeOfFinParent_cladeOf_eq _ _ _ _ ?_ _ _ _ _ v
    decide
  ext C
  simp only [hcl, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, rfl⟩; fin_cases v <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨6, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨4, by decide⟩

theorem fourStarTree_displaysFan_012 :
    fourStarTree.DisplaysFan (FanTriple.mk' 0 1 2 (by decide) (by decide) (by decide)) := by
  rw [PhylogeneticTreeGraph.displaysFan_mk']
  have h01 : fourStarTree.lca 0 1 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 0 1 4 (by decide)
  have h02 : fourStarTree.lca 0 2 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 0 2 4 (by decide)
  have h12 : fourStarTree.lca 1 2 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 1 2 4 (by decide)
  rw [h01, h02, h12]; exact ⟨rfl, rfl⟩

theorem cherryTwoLeavesTree_displaysTriple_012 :
    cherryTwoLeavesTree.DisplaysTriple
      (RootedTriple.mk' 0 1 2 (by decide) (by decide) (by decide)) := by
  rw [PhylogeneticTreeGraph.displaysTriple_mk']
  have h01 : cherryTwoLeavesTree.lca 0 1 = 5 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 0 1 5 (by decide)
  have h02 : cherryTwoLeavesTree.lca 0 2 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 0 2 4 (by decide)
  have h12 : cherryTwoLeavesTree.lca 1 2 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 1 2 4 (by decide)
  rw [h01, h02, h12]
  refine ⟨?_, by decide, rfl⟩
  rw [cherryTwoLeavesTree, treeOfFinParent_isAncestor_iff (hroot := by decide)]
  decide

theorem cherryTwoLeavesTree_displaysFan_123 :
    cherryTwoLeavesTree.DisplaysFan
      (FanTriple.mk' 1 2 3 (by decide) (by decide) (by decide)) := by
  rw [PhylogeneticTreeGraph.displaysFan_mk']
  have h12 : cherryTwoLeavesTree.lca 1 2 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 1 2 4 (by decide)
  have h13 : cherryTwoLeavesTree.lca 1 3 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 1 3 4 (by decide)
  have h23 : cherryTwoLeavesTree.lca 2 3 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 2 3 4 (by decide)
  rw [h12, h13, h23]; exact ⟨rfl, rfl⟩

theorem doubleCherryTree_displaysTriple_012 :
    doubleCherryTree.DisplaysTriple
      (RootedTriple.mk' 0 1 2 (by decide) (by decide) (by decide)) := by
  rw [PhylogeneticTreeGraph.displaysTriple_mk']
  have h01 : doubleCherryTree.lca 0 1 = 5 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 0 1 5 (by decide)
  have h02 : doubleCherryTree.lca 0 2 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 0 2 4 (by decide)
  have h12 : doubleCherryTree.lca 1 2 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 1 2 4 (by decide)
  rw [h01, h02, h12]
  refine ⟨?_, by decide, rfl⟩
  rw [doubleCherryTree, treeOfFinParent_isAncestor_iff (hroot := by decide)]
  decide

theorem doubleCherryTree_displaysTriple_230 :
    doubleCherryTree.DisplaysTriple
      (RootedTriple.mk' 2 3 0 (by decide) (by decide) (by decide)) := by
  rw [PhylogeneticTreeGraph.displaysTriple_mk']
  have h23 : doubleCherryTree.lca 2 3 = 6 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 2 3 6 (by decide)
  have h20 : doubleCherryTree.lca 2 0 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 2 0 4 (by decide)
  have h30 : doubleCherryTree.lca 3 0 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 3 0 4 (by decide)
  rw [h23, h20, h30]
  refine ⟨?_, by decide, rfl⟩
  rw [doubleCherryTree, treeOfFinParent_isAncestor_iff (hroot := by decide)]
  decide

theorem fanOverLeafTree_displaysTriple_013 :
    fanOverLeafTree.DisplaysTriple
      (RootedTriple.mk' 0 1 3 (by decide) (by decide) (by decide)) := by
  rw [PhylogeneticTreeGraph.displaysTriple_mk']
  have h01 : fanOverLeafTree.lca 0 1 = 5 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 0 1 5 (by decide)
  have h03 : fanOverLeafTree.lca 0 3 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 0 3 4 (by decide)
  have h13 : fanOverLeafTree.lca 1 3 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 1 3 4 (by decide)
  rw [h01, h03, h13]
  refine ⟨?_, by decide, rfl⟩
  rw [fanOverLeafTree, treeOfFinParent_isAncestor_iff (hroot := by decide)]
  decide

theorem fanOverLeafTree_displaysFan_012 :
    fanOverLeafTree.DisplaysFan
      (FanTriple.mk' 0 1 2 (by decide) (by decide) (by decide)) := by
  rw [PhylogeneticTreeGraph.displaysFan_mk']
  have h01 : fanOverLeafTree.lca 0 1 = 5 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 0 1 5 (by decide)
  have h02 : fanOverLeafTree.lca 0 2 = 5 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 0 2 5 (by decide)
  have h12 : fanOverLeafTree.lca 1 2 = 5 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 1 2 5 (by decide)
  rw [h01, h02, h12]; exact ⟨rfl, rfl⟩

theorem caterpillarFourTree_displaysTriple_012 :
    caterpillarFourTree.DisplaysTriple
      (RootedTriple.mk' 0 1 2 (by decide) (by decide) (by decide)) := by
  rw [PhylogeneticTreeGraph.displaysTriple_mk']
  have h01 : caterpillarFourTree.lca 0 1 = 6 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 0 1 6 (by decide)
  have h02 : caterpillarFourTree.lca 0 2 = 5 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 0 2 5 (by decide)
  have h12 : caterpillarFourTree.lca 1 2 = 5 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 1 2 5 (by decide)
  rw [h01, h02, h12]
  refine ⟨?_, by decide, rfl⟩
  rw [caterpillarFourTree, treeOfFinParent_isAncestor_iff (hroot := by decide)]
  decide

theorem caterpillarFourTree_displaysTriple_023 :
    caterpillarFourTree.DisplaysTriple
      (RootedTriple.mk' 0 2 3 (by decide) (by decide) (by decide)) := by
  rw [PhylogeneticTreeGraph.displaysTriple_mk']
  have h02 : caterpillarFourTree.lca 0 2 = 5 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 0 2 5 (by decide)
  have h03 : caterpillarFourTree.lca 0 3 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 0 3 4 (by decide)
  have h23 : caterpillarFourTree.lca 2 3 = 4 :=
    treeOfFinParent_lca_eq _ _ _ _ (by decide) _ _ _ _ 2 3 4 (by decide)
  rw [h02, h03, h23]
  refine ⟨?_, by decide, rfl⟩
  rw [caterpillarFourTree, treeOfFinParent_isAncestor_iff (hroot := by decide)]
  decide

end FourLeafTrees

/-! ### 3. Four-Leaf Inference Rules `(i)–(vi)` -/

section FourLeafInferenceRules

variable {ι : Type u} {V : Type v}

private noncomputable def fin4Clade (T : PhylogeneticTreeGraph ι V) (f : Fin 4 ↪ ι) (u : V) :
    Finset (Fin 4) := by
  classical
  exact Finset.univ.filter fun k : Fin 4 ↦ T.isTree.IsAncestor T.root u (T.leaf (f k))

private lemma mem_fin4Clade (T : PhylogeneticTreeGraph ι V) (f : Fin 4 ↪ ι) (u : V) (k : Fin 4) :
    k ∈ fin4Clade T f u ↔ T.isTree.IsAncestor T.root u (T.leaf (f k)) := by
  classical
  unfold fin4Clade
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma cladeOf_lca_fin4_eq (T : PhylogeneticTreeGraph ι V)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let f := PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd
    Set.range (T.restrict f).cladeOf =
      {(({0} : Finset (Fin 4))), ({1}), ({2}), ({3}),
        (T.restrict f).cladeOf ((T.restrict f).lca 0 1),
        (T.restrict f).cladeOf ((T.restrict f).lca 0 2),
        (T.restrict f).cladeOf ((T.restrict f).lca 0 3),
        (T.restrict f).cladeOf ((T.restrict f).lca 1 2),
        (T.restrict f).cladeOf ((T.restrict f).lca 1 3),
        (T.restrict f).cladeOf ((T.restrict f).lca 2 3)} := by
  intro f
  ext C
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hleaf : ∀ i : Fin 4, (T.restrict f).cladeOf ((T.restrict f).lca i i) = {i} := fun i ↦ by
    rw [(T.restrict f).lca_self, (T.restrict f).cladeOf_leaf]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨i, j, hu⟩ := u.2
    have hu_eq : u = (T.restrict f).lca i j :=
      Subtype.ext (hu.trans (T.restrict_lca f i j).symm)
    rw [hu_eq]
    fin_cases i <;> fin_cases j
    · exact Or.inl (hleaf 0)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · rw [(T.restrict f).lca_comm]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inl (hleaf 1))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    · rw [(T.restrict f).lca_comm]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · rw [(T.restrict f).lca_comm]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · exact Or.inr (Or.inr (Or.inl (hleaf 2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
    · rw [(T.restrict f).lca_comm]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · rw [(T.restrict f).lca_comm]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    · rw [(T.restrict f).lca_comm]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hleaf 3))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨(T.restrict f).lca 0 0, hleaf 0⟩
    · exact ⟨(T.restrict f).lca 1 1, hleaf 1⟩
    · exact ⟨(T.restrict f).lca 2 2, hleaf 2⟩
    · exact ⟨(T.restrict f).lca 3 3, hleaf 3⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

private lemma cladeOf_restrict_fin4_pair (T : PhylogeneticTreeGraph ι V)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (i j : Fin 4) :
    let f := PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd
    (T.restrict f).cladeOf ((T.restrict f).lca i j) = fin4Clade T f (T.lca (f i) (f j)) := by
  intro f
  ext k
  simp only [PhylogeneticTreeGraph.mem_cladeOf_iff_isAncestor, mem_fin4Clade,
    PhylogeneticTreeGraph.restrict_isAncestor_iff, PhylogeneticTreeGraph.restrict_lca,
    PhylogeneticTreeGraph.restrict_leaf]

private lemma not_isAncestor_leaf_of_lca_lt {T : PhylogeneticTreeGraph ι V} {x y z : ι}
    (hanc : T.isTree.IsAncestor T.root (T.lca x z) (T.lca x y))
    (hne : T.lca x z ≠ T.lca x y) :
    ¬ T.isTree.IsAncestor T.root (T.lca x y) (T.leaf z) := fun hz ↦ by
  have hle : T.isTree.IsAncestor T.root (T.lca x y) (T.lca x z) :=
    (T.isAncestor_lca_iff_isAncestor).mpr ⟨T.lca_isAncestor_left x y, hz⟩
  exact hne (T.isTree.isAncestor_antisymm hanc hle)

private lemma lca_eq_of_lca_lt_left {T : PhylogeneticTreeGraph ι V} {a b d : ι} {r : V}
    (hanc_ab : T.isTree.IsAncestor T.root r (T.lca a b))
    (hr_b : T.isTree.IsAncestor T.root r (T.leaf b))
    (hr_d : T.isTree.IsAncestor T.root r (T.leaf d))
    (heq_ad : T.lca a d = r) (hne : r ≠ T.lca a b) :
    T.lca b d = r := by
  refine T.isTree.isAncestor_antisymm ?_ ((T.isAncestor_lca_iff_isAncestor).mpr ⟨hr_b, hr_d⟩)
  rcases PhylogeneticTreeGraph.isAncestor_linear_of_isAncestor T.isTree
      (T.lca_isAncestor_right a b) (T.lca_isAncestor_left b d) with h | h
  · have hanc_ad : T.isTree.IsAncestor T.root (T.lca a b) (T.leaf d) :=
      T.isTree.isAncestor_trans h (T.lca_isAncestor_right b d)
    have hr_le : T.isTree.IsAncestor T.root (T.lca a b) r :=
      heq_ad ▸ (T.isAncestor_lca_iff_isAncestor).mpr ⟨T.lca_isAncestor_left a b, hanc_ad⟩
    exact (hne (T.isTree.isAncestor_antisymm hanc_ab hr_le)).elim
  · exact heq_ad ▸ (T.isAncestor_lca_iff_isAncestor).mpr
      ⟨T.isTree.isAncestor_trans h (T.lca_isAncestor_left a b), T.lca_isAncestor_right b d⟩

private lemma fin4_filter_all {T : PhylogeneticTreeGraph ι V}
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {u : V}
    (ha : T.isTree.IsAncestor T.root u (T.leaf a))
    (hb : T.isTree.IsAncestor T.root u (T.leaf b))
    (hc : T.isTree.IsAncestor T.root u (T.leaf c))
    (hd : T.isTree.IsAncestor T.root u (T.leaf d)) :
    fin4Clade T (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd) u =
      {0, 1, 2, 3} := by
  ext k; rw [mem_fin4Clade]; fin_cases k <;> simp [ha, hb, hc, hd]

private lemma fin4_filter_pair {T : PhylogeneticTreeGraph ι V}
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {u : V}
    (ha : T.isTree.IsAncestor T.root u (T.leaf a))
    (hb : T.isTree.IsAncestor T.root u (T.leaf b))
    (hc : ¬ T.isTree.IsAncestor T.root u (T.leaf c))
    (hd : ¬ T.isTree.IsAncestor T.root u (T.leaf d)) :
    fin4Clade T (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd) u =
      {0, 1} := by
  ext k; rw [mem_fin4Clade]; fin_cases k <;> simp [ha, hb, hc, hd]

private lemma fin4_filter_pair_23 {T : PhylogeneticTreeGraph ι V}
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {u : V}
    (ha : ¬ T.isTree.IsAncestor T.root u (T.leaf a))
    (hb : ¬ T.isTree.IsAncestor T.root u (T.leaf b))
    (hc : T.isTree.IsAncestor T.root u (T.leaf c))
    (hd : T.isTree.IsAncestor T.root u (T.leaf d)) :
    fin4Clade T (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd) u =
      {2, 3} := by
  ext k; rw [mem_fin4Clade]; fin_cases k <;> simp [ha, hb, hc, hd]

private lemma fin4_filter_triple {T : PhylogeneticTreeGraph ι V}
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {u : V}
    (ha : T.isTree.IsAncestor T.root u (T.leaf a))
    (hb : T.isTree.IsAncestor T.root u (T.leaf b))
    (hc : T.isTree.IsAncestor T.root u (T.leaf c))
    (hd : ¬ T.isTree.IsAncestor T.root u (T.leaf d)) :
    fin4Clade T (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd) u =
      {0, 1, 2} := by
  ext k; rw [mem_fin4Clade]; fin_cases k <;> simp [ha, hb, hc, hd]

private lemma displaysTree_fin4_of_clade_lca_eq {V' : Type*} {T : PhylogeneticTreeGraph ι V}
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {M : PhylogeneticTreeGraph (Fin 4) V'}
    {S : Set (Finset (Fin 4))} (hM : Set.range M.cladeOf = S)
    {C01 C02 C03 C12 C13 C23 : Finset (Fin 4)}
    (hc01 : fin4Clade T (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd)
      (T.lca a b) = C01)
    (hc02 : fin4Clade T (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd)
      (T.lca a c) = C02)
    (hc03 : fin4Clade T (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd)
      (T.lca a d) = C03)
    (hc12 : fin4Clade T (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd)
      (T.lca b c) = C12)
    (hc13 : fin4Clade T (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd)
      (T.lca b d) = C13)
    (hc23 : fin4Clade T (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd)
      (T.lca c d) = C23)
    (hset : S = {({0} : Finset (Fin 4)), {1}, {2}, {3}, C01, C02, C03, C12, C13, C23}) :
    T.DisplaysTree (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd) M := by
  have := T.finite_verts; have := M.finite_verts
  rw [PhylogeneticTreeGraph.displaysTree_def,
    PhylogeneticTreeGraph.nonempty_iso_iff_range_cladeOf_eq]
  rw [hM, hset, cladeOf_lca_fin4_eq]
  rw [cladeOf_restrict_fin4_pair, cladeOf_restrict_fin4_pair, cladeOf_restrict_fin4_pair,
    cladeOf_restrict_fin4_pair, cladeOf_restrict_fin4_pair, cladeOf_restrict_fin4_pair]
  simp only [PhylogeneticTreeGraph.fin4Emb_zero, PhylogeneticTreeGraph.fin4Emb_one,
    PhylogeneticTreeGraph.fin4Emb_two, PhylogeneticTreeGraph.fin4Emb_three]
  rw [hc01, hc02, hc03, hc12, hc13, hc23]

/-- **Four-leaf inference rule `(i)`**: if `T` displays `ab|c` and `cd|a`, then
`T|_{abcd} = ((a, b), (c, d))`. -/
theorem fourLeaf_inference_i (T : PhylogeneticTreeGraph ι V)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : T.DisplaysTriple (RootedTriple.mk' a b c hab hac hbc))
    (h2 : T.DisplaysTriple (RootedTriple.mk' c d a hcd hac.symm had.symm)) :
    T.DisplaysTree (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd)
      doubleCherryTree := by
  rw [PhylogeneticTreeGraph.displaysTriple_mk'] at h1 h2
  rcases h1 with ⟨hab_ac, hab_ne, hac_bc⟩
  rcases h2 with ⟨hcd_ca, hcd_ne, hca_da⟩
  have hca_ac : T.lca c a = T.lca a c := T.lca_comm c a
  have hda_ad : T.lca d a = T.lca a d := T.lca_comm d a
  have had_ac : T.lca a d = T.lca a c := by rw [← hda_ad, ← hca_da, hca_ac]
  have hbd_ac : T.lca b d = T.lca a c :=
    lca_eq_of_lca_lt_left hab_ac (hac_bc ▸ T.lca_isAncestor_left b c)
      (had_ac ▸ T.lca_isAncestor_right a d) had_ac hab_ne
  have hra : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf a) := T.lca_isAncestor_left a c
  have hrb : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf b) := by
    rw [hac_bc]; exact T.lca_isAncestor_left b c
  have hrc : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf c) := T.lca_isAncestor_right a c
  have hrd : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf d) := by
    rw [← had_ac]; exact T.lca_isAncestor_right a d
  have hnot_ab_c : ¬ T.isTree.IsAncestor T.root (T.lca a b) (T.leaf c) :=
    not_isAncestor_leaf_of_lca_lt hab_ac hab_ne
  have hnot_ab_d : ¬ T.isTree.IsAncestor T.root (T.lca a b) (T.leaf d) :=
    not_isAncestor_leaf_of_lca_lt (had_ac ▸ hab_ac) (had_ac ▸ hab_ne)
  have hnot_cd_a : ¬ T.isTree.IsAncestor T.root (T.lca c d) (T.leaf a) :=
    not_isAncestor_leaf_of_lca_lt hcd_ca hcd_ne
  have hnot_cd_b : ¬ T.isTree.IsAncestor T.root (T.lca c d) (T.leaf b) := by
    have hcd_cb : T.isTree.IsAncestor T.root (T.lca c b) (T.lca c d) := by
      rw [T.lca_comm c b, ← hac_bc, ← hca_ac]; exact hcd_ca
    have hne' : T.lca c b ≠ T.lca c d := by
      rw [T.lca_comm c b, ← hac_bc, ← hca_ac]; exact hcd_ne
    exact not_isAncestor_leaf_of_lca_lt hcd_cb hne'
  have hc01 := fin4_filter_pair hab hac had hbc hbd hcd
    (T.lca_isAncestor_left a b) (T.lca_isAncestor_right a b) hnot_ab_c hnot_ab_d
  have hc23 := fin4_filter_pair_23 hab hac had hbc hbd hcd
    hnot_cd_a hnot_cd_b (T.lca_isAncestor_left c d) (T.lca_isAncestor_right c d)
  have hc02 := fin4_filter_all hab hac had hbc hbd hcd hra hrb hrc hrd
  exact displaysTree_fin4_of_clade_lca_eq hab hac had hbc hbd hcd doubleCherryTree_range_cladeOf
    hc01 hc02 (had_ac.symm ▸ hc02) (hac_bc.symm ▸ hc02) (hbd_ac.symm ▸ hc02) hc23
    (by ext C; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

/-- **Four-leaf inference rule `(ii)`**: if `T` displays `ab|c` and `ac|d`, then
`T|_{abcd} = (((a, b), c), d)`. -/
theorem fourLeaf_inference_ii (T : PhylogeneticTreeGraph ι V)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : T.DisplaysTriple (RootedTriple.mk' a b c hab hac hbc))
    (h2 : T.DisplaysTriple (RootedTriple.mk' a c d hac had hcd)) :
    T.DisplaysTree (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd)
      caterpillarFourTree := by
  rw [PhylogeneticTreeGraph.displaysTriple_mk'] at h1 h2
  rcases h1 with ⟨hab_ac, hab_ne, hac_bc⟩
  rcases h2 with ⟨hac_ad, hac_ne, had_cd⟩
  have hab_ad : T.isTree.IsAncestor T.root (T.lca a d) (T.lca a b) :=
    T.isTree.isAncestor_trans hac_ad hab_ac
  have hab_ad_ne : T.lca a d ≠ T.lca a b := fun heq ↦ hac_ne
    (T.isTree.isAncestor_antisymm hac_ad (heq ▸ hab_ac))
  have hbd_ad : T.lca b d = T.lca a d :=
    lca_eq_of_lca_lt_left hab_ad
      (T.isTree.isAncestor_trans hac_ad (hac_bc ▸ T.lca_isAncestor_left b c))
      (T.lca_isAncestor_right a d) rfl hab_ad_ne
  have hxa : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf a) := T.lca_isAncestor_left a c
  have hxb : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf b) := by
    rw [hac_bc]; exact T.lca_isAncestor_left b c
  have hxc : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf c) := T.lca_isAncestor_right a c
  have hx_not_d : ¬ T.isTree.IsAncestor T.root (T.lca a c) (T.leaf d) :=
    not_isAncestor_leaf_of_lca_lt hac_ad hac_ne
  have hra : T.isTree.IsAncestor T.root (T.lca a d) (T.leaf a) := T.lca_isAncestor_left a d
  have hrb : T.isTree.IsAncestor T.root (T.lca a d) (T.leaf b) := by
    rw [← hbd_ad]; exact T.lca_isAncestor_left b d
  have hrc : T.isTree.IsAncestor T.root (T.lca a d) (T.leaf c) := by
    rw [had_cd]; exact T.lca_isAncestor_left c d
  have hrd : T.isTree.IsAncestor T.root (T.lca a d) (T.leaf d) := T.lca_isAncestor_right a d
  have hnot_ab_c : ¬ T.isTree.IsAncestor T.root (T.lca a b) (T.leaf c) :=
    not_isAncestor_leaf_of_lca_lt hab_ac hab_ne
  have hnot_ab_d : ¬ T.isTree.IsAncestor T.root (T.lca a b) (T.leaf d) :=
    not_isAncestor_leaf_of_lca_lt hab_ad hab_ad_ne
  have hc01 := fin4_filter_pair hab hac had hbc hbd hcd
    (T.lca_isAncestor_left a b) (T.lca_isAncestor_right a b) hnot_ab_c hnot_ab_d
  have hc02 := fin4_filter_triple hab hac had hbc hbd hcd hxa hxb hxc hx_not_d
  have hc03 := fin4_filter_all hab hac had hbc hbd hcd hra hrb hrc hrd
  exact displaysTree_fin4_of_clade_lca_eq hab hac had hbc hbd hcd
    caterpillarFourTree_range_cladeOf hc01 hc02 hc03 (hac_bc.symm ▸ hc02)
    (hbd_ad.symm ▸ hc03) (had_cd.symm ▸ hc03)
    (by ext C; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

/-- **Four-leaf inference rule `(iii)`**: if `T` displays `ab|c` and `ad|c`, then
`T` displays `bd|c` and `T|_{abcd}` is one of `(((a, d), b), c)`, `(((b, d), a), c)`,
`(((a, b), d), c)`, or `((a, b, d), c)`. -/
theorem fourLeaf_inference_iii (T : PhylogeneticTreeGraph ι V)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : T.DisplaysTriple (RootedTriple.mk' a b c hab hac hbc))
    (h2 : T.DisplaysTriple (RootedTriple.mk' a d c had hac hcd.symm)) :
    T.DisplaysTriple (RootedTriple.mk' b d c hbd hbc hcd.symm) ∧
      (T.DisplaysTree (PhylogeneticTreeGraph.fin4Emb a d b c had hab hac hbd.symm hcd.symm hbc)
          caterpillarFourTree ∨
       T.DisplaysTree
          (PhylogeneticTreeGraph.fin4Emb b d a c hbd hab.symm hbc had.symm hcd.symm hac)
          caterpillarFourTree ∨
       T.DisplaysTree (PhylogeneticTreeGraph.fin4Emb a b d c hab had hac hbd hbc hcd.symm)
          caterpillarFourTree ∨
       T.DisplaysTree (PhylogeneticTreeGraph.fin4Emb a b d c hab had hac hbd hbc hcd.symm)
          fanOverLeafTree) := by
  have h1' := (PhylogeneticTreeGraph.displaysTriple_mk' T a b c hab hac hbc).mp h1
  have h2' := (PhylogeneticTreeGraph.displaysTriple_mk' T a d c had hac hcd.symm).mp h2
  rcases h1' with ⟨hab_ac, hab_ne, hac_bc⟩
  rcases h2' with ⟨had_ac, had_ne, hac_dc⟩
  have hbdc : T.DisplaysTriple (RootedTriple.mk' b d c hbd hbc hcd.symm) := by
    rw [PhylogeneticTreeGraph.displaysTriple_mk']
    have hbd_ac : T.isTree.IsAncestor T.root (T.lca a c) (T.lca b d) ∧ T.lca a c ≠ T.lca b d := by
      rcases PhylogeneticTreeGraph.isAncestor_linear_of_isAncestor T.isTree
          (T.lca_isAncestor_left a b) (T.lca_isAncestor_left a d) with h | h
      · have hanc : T.isTree.IsAncestor T.root (T.lca a b) (T.lca b d) :=
          (T.isAncestor_lca_iff_isAncestor).mpr
            ⟨T.lca_isAncestor_right a b, T.isTree.isAncestor_trans h (T.lca_isAncestor_right a d)⟩
        exact ⟨T.isTree.isAncestor_trans hab_ac hanc,
          fun heq ↦ hab_ne (T.isTree.isAncestor_antisymm hab_ac (heq ▸ hanc))⟩
      · have hanc : T.isTree.IsAncestor T.root (T.lca a d) (T.lca b d) :=
          (T.isAncestor_lca_iff_isAncestor).mpr
            ⟨T.isTree.isAncestor_trans h (T.lca_isAncestor_right a b), T.lca_isAncestor_right a d⟩
        exact ⟨T.isTree.isAncestor_trans had_ac hanc,
          fun heq ↦ had_ne (T.isTree.isAncestor_antisymm had_ac (heq ▸ hanc))⟩
    rw [hac_bc] at hbd_ac
    exact ⟨hbd_ac.1, hbd_ac.2, hac_bc.symm.trans hac_dc⟩
  refine ⟨hbdc, ?_⟩
  by_cases heq : T.lca a b = T.lca a d
  · by_cases hbd_eq : T.lca b d = T.lca a b
    · refine Or.inr (Or.inr (Or.inr ?_))
      have hua : T.isTree.IsAncestor T.root (T.lca a b) (T.leaf a) := T.lca_isAncestor_left a b
      have hub : T.isTree.IsAncestor T.root (T.lca a b) (T.leaf b) := T.lca_isAncestor_right a b
      have hud : T.isTree.IsAncestor T.root (T.lca a b) (T.leaf d) := by
        rw [heq]; exact T.lca_isAncestor_right a d
      have hu_not_c : ¬ T.isTree.IsAncestor T.root (T.lca a b) (T.leaf c) :=
        not_isAncestor_leaf_of_lca_lt hab_ac hab_ne
      have hra : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf a) := T.lca_isAncestor_left a c
      have hrb : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf b) := by
        rw [hac_bc]; exact T.lca_isAncestor_left b c
      have hrd : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf d) := by
        rw [hac_dc]; exact T.lca_isAncestor_left d c
      have hrc : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf c) := T.lca_isAncestor_right a c
      have hc01 := fin4_filter_triple hab had hac hbd hbc hcd.symm hua hub hud hu_not_c
      have hc03 := fin4_filter_all hab had hac hbd hbc hcd.symm hra hrb hrd hrc
      exact displaysTree_fin4_of_clade_lca_eq hab had hac hbd hbc hcd.symm
        fanOverLeafTree_range_cladeOf hc01 (heq ▸ hc01) hc03 (hbd_eq.symm ▸ hc01)
        (hac_bc.symm ▸ hc03) (hac_dc.symm ▸ hc03)
        (by ext C; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
    · refine Or.inr (Or.inl ?_)
      have hbd_u : T.isTree.IsAncestor T.root (T.lca a b) (T.lca b d) :=
        (T.isAncestor_lca_iff_isAncestor).mpr
          ⟨T.lca_isAncestor_right a b, by rw [heq]; exact T.lca_isAncestor_right a d⟩
      have hbd_a : T.DisplaysTriple (RootedTriple.mk' b d a hbd hab.symm had.symm) := by
        rw [PhylogeneticTreeGraph.displaysTriple_mk', T.lca_comm b a, T.lca_comm d a, ← heq]
        exact ⟨hbd_u, Ne.symm hbd_eq, rfl⟩
      have hba_c : T.DisplaysTriple (RootedTriple.mk' b a c hab.symm hbc hac) := by
        rw [PhylogeneticTreeGraph.displaysTriple_mk', T.lca_comm b a, ← hac_bc]
        exact ⟨hab_ac, hab_ne, rfl⟩
      exact fourLeaf_inference_ii T hbd hab.symm hbc had.symm hcd.symm hac hbd_a hba_c
  · rcases PhylogeneticTreeGraph.isAncestor_linear_of_isAncestor T.isTree
        (T.lca_isAncestor_left a b) (T.lca_isAncestor_left a d) with h_ab_ad | h_ad_ab
    · refine Or.inl ?_
      have had_b : T.DisplaysTriple (RootedTriple.mk' a d b had hab hbd.symm) := by
        rw [PhylogeneticTreeGraph.displaysTriple_mk']
        refine ⟨h_ab_ad, heq, ?_⟩
        exact (lca_eq_of_lca_lt_left h_ab_ad
          (T.isTree.isAncestor_trans h_ab_ad (T.lca_isAncestor_right a d))
          (T.lca_isAncestor_right a b) rfl heq).symm
      exact fourLeaf_inference_ii T had hab hac hbd.symm hcd.symm hbc had_b h1
    · refine Or.inr (Or.inr (Or.inl ?_))
      have hab_d : T.DisplaysTriple (RootedTriple.mk' a b d hab had hbd) := by
        rw [PhylogeneticTreeGraph.displaysTriple_mk']
        refine ⟨h_ad_ab, Ne.symm heq, ?_⟩
        exact (lca_eq_of_lca_lt_left h_ad_ab
          (T.isTree.isAncestor_trans h_ad_ab (T.lca_isAncestor_right a b))
          (T.lca_isAncestor_right a d) rfl (Ne.symm heq)).symm
      exact fourLeaf_inference_ii T hab had hac hbd hbc hcd.symm hab_d h2

/-- **Four-leaf inference rule `(iv)` (`obs:triples`)**: if `T` displays `ab|c` and `ab|d`, then
`T|_{abcd}` is one of `(((a, b), c), d)`, `(((a, b), d), c)`, `((a, b), c, d)`, or
`((a, b), (c, d))`. -/
theorem fourLeaf_inference_iv (T : PhylogeneticTreeGraph ι V)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : T.DisplaysTriple (RootedTriple.mk' a b c hab hac hbc))
    (h2 : T.DisplaysTriple (RootedTriple.mk' a b d hab had hbd)) :
    T.DisplaysTree (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd)
        caterpillarFourTree ∨
      T.DisplaysTree (PhylogeneticTreeGraph.fin4Emb a b d c hab had hac hbd hbc hcd.symm)
        caterpillarFourTree ∨
      T.DisplaysTree (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd)
        cherryTwoLeavesTree ∨
      T.DisplaysTree (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd)
        doubleCherryTree := by
  have h1' := (PhylogeneticTreeGraph.displaysTriple_mk' T a b c hab hac hbc).mp h1
  have h2' := (PhylogeneticTreeGraph.displaysTriple_mk' T a b d hab had hbd).mp h2
  rcases h1' with ⟨hab_ac, hab_ne_c, hac_bc⟩
  rcases h2' with ⟨hab_ad, hab_ne_d, had_bd⟩
  by_cases heq : T.lca a c = T.lca a d
  · by_cases hcd_eq : T.lca c d = T.lca a c
    · refine Or.inr (Or.inr (Or.inl ?_))
      have hra : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf a) := T.lca_isAncestor_left a c
      have hrb : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf b) := by
        rw [hac_bc]; exact T.lca_isAncestor_left b c
      have hrc : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf c) := T.lca_isAncestor_right a c
      have hrd : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf d) := by
        rw [heq]; exact T.lca_isAncestor_right a d
      have hnot_c : ¬ T.isTree.IsAncestor T.root (T.lca a b) (T.leaf c) :=
        not_isAncestor_leaf_of_lca_lt hab_ac hab_ne_c
      have hnot_d : ¬ T.isTree.IsAncestor T.root (T.lca a b) (T.leaf d) :=
        not_isAncestor_leaf_of_lca_lt hab_ad hab_ne_d
      have hc01 := fin4_filter_pair hab hac had hbc hbd hcd
        (T.lca_isAncestor_left a b) (T.lca_isAncestor_right a b) hnot_c hnot_d
      have hc02 := fin4_filter_all hab hac had hbc hbd hcd hra hrb hrc hrd
      exact displaysTree_fin4_of_clade_lca_eq hab hac had hbc hbd hcd
        cherryTwoLeavesTree_range_cladeOf hc01 hc02 (heq ▸ hc02) (hac_bc.symm ▸ hc02)
        ((heq.trans had_bd).symm ▸ hc02) (hcd_eq.symm ▸ hc02)
        (by ext C; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
    · refine Or.inr (Or.inr (Or.inr ?_))
      have hcd_a : T.DisplaysTriple (RootedTriple.mk' c d a hcd hac.symm had.symm) := by
        rw [PhylogeneticTreeGraph.displaysTriple_mk', T.lca_comm c a, T.lca_comm d a, ← heq]
        refine ⟨(T.isAncestor_lca_iff_isAncestor).mpr
          ⟨T.lca_isAncestor_right a c, heq ▸ T.lca_isAncestor_right a d⟩, Ne.symm hcd_eq, rfl⟩
      exact fourLeaf_inference_i T hab hac had hbc hbd hcd h1 hcd_a
  · rcases PhylogeneticTreeGraph.isAncestor_linear_of_isAncestor T.isTree
        (T.lca_isAncestor_left a c) (T.lca_isAncestor_left a d) with h_ac_ad | h_ad_ac
    · refine Or.inr (Or.inl ?_)
      have had_c : T.DisplaysTriple (RootedTriple.mk' a d c had hac hcd.symm) := by
        rw [PhylogeneticTreeGraph.displaysTriple_mk']
        refine ⟨h_ac_ad, heq, ?_⟩
        exact (lca_eq_of_lca_lt_left h_ac_ad
          (T.isTree.isAncestor_trans h_ac_ad (T.lca_isAncestor_right a d))
          (T.lca_isAncestor_right a c) rfl heq).symm
      exact fourLeaf_inference_ii T hab had hac hbd hbc hcd.symm h2 had_c
    · refine Or.inl ?_
      have hac_d : T.DisplaysTriple (RootedTriple.mk' a c d hac had hcd) := by
        rw [PhylogeneticTreeGraph.displaysTriple_mk']
        refine ⟨h_ad_ac, Ne.symm heq, ?_⟩
        exact (lca_eq_of_lca_lt_left h_ad_ac
          (T.isTree.isAncestor_trans h_ad_ac (T.lca_isAncestor_right a c))
          (T.lca_isAncestor_right a d) rfl (Ne.symm heq)).symm
      exact fourLeaf_inference_ii T hab hac had hbc hbd hcd h1 hac_d

/-- **Four-leaf inference rule `(v)` (`obs:triples`)**: if `T` displays `ab|c` and the fan triple
`b|c|d`, then `T|_{abcd} = ((a, b), c, d)`. -/
theorem fourLeaf_inference_v (T : PhylogeneticTreeGraph ι V)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : T.DisplaysTriple (RootedTriple.mk' a b c hab hac hbc))
    (h2 : T.DisplaysFan (FanTriple.mk' b c d hbc hbd hcd)) :
    T.DisplaysTree (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd)
      cherryTwoLeavesTree := by
  rw [PhylogeneticTreeGraph.displaysTriple_mk'] at h1
  rw [PhylogeneticTreeGraph.displaysFan_mk'] at h2
  rcases h1 with ⟨hab_ac, hab_ne, hac_bc⟩
  rcases h2 with ⟨hbc_bd, hbd_cd⟩
  have hrbc : T.lca b c = T.lca a c := hac_bc.symm
  have hrbd : T.lca b d = T.lca a c := hbc_bd.symm.trans hrbc
  have hrcd : T.lca c d = T.lca a c := hbd_cd.symm.trans hrbd
  have hra : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf a) := T.lca_isAncestor_left a c
  have hrb : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf b) := by
    rw [← hrbc]; exact T.lca_isAncestor_left b c
  have hrc : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf c) := T.lca_isAncestor_right a c
  have hrd : T.isTree.IsAncestor T.root (T.lca a c) (T.leaf d) := by
    rw [← hrbd]; exact T.lca_isAncestor_right b d
  have hrad : T.lca a d = T.lca a c :=
    lca_eq_of_lca_lt_left (by rw [T.lca_comm b a]; exact hab_ac)
      hra hrd hrbd (by rw [T.lca_comm b a]; exact hab_ne)
  have hnot_c : ¬ T.isTree.IsAncestor T.root (T.lca a b) (T.leaf c) :=
    not_isAncestor_leaf_of_lca_lt hab_ac hab_ne
  have hnot_d : ¬ T.isTree.IsAncestor T.root (T.lca a b) (T.leaf d) :=
    not_isAncestor_leaf_of_lca_lt (hrad ▸ hab_ac) (hrad ▸ hab_ne)
  have hc01 := fin4_filter_pair hab hac had hbc hbd hcd
    (T.lca_isAncestor_left a b) (T.lca_isAncestor_right a b) hnot_c hnot_d
  have hc02 := fin4_filter_all hab hac had hbc hbd hcd hra hrb hrc hrd
  exact displaysTree_fin4_of_clade_lca_eq hab hac had hbc hbd hcd
    cherryTwoLeavesTree_range_cladeOf hc01 hc02 (hrad.symm ▸ hc02) (hrbc.symm ▸ hc02)
    (hrbd.symm ▸ hc02) (hrcd.symm ▸ hc02)
    (by ext C; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

/-- **Four-leaf inference rule `(vi)` (`obs:triples`)**: if `T` displays both fan triples
`a|b|c` and `b|c|d`, then `T|_{abcd} = (a, b, c, d)` or `T|_{abcd} = ((a, d), b, c)`. -/
theorem fourLeaf_inference_vi (T : PhylogeneticTreeGraph ι V)
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : T.DisplaysFan (FanTriple.mk' a b c hab hac hbc))
    (h2 : T.DisplaysFan (FanTriple.mk' b c d hbc hbd hcd)) :
    T.DisplaysTree (PhylogeneticTreeGraph.fin4Emb a b c d hab hac had hbc hbd hcd) fourStarTree ∨
      T.DisplaysTree (PhylogeneticTreeGraph.fin4Emb a d b c had hab hac hbd.symm hcd.symm hbc)
        cherryTwoLeavesTree := by
  have h1' := (PhylogeneticTreeGraph.displaysFan_mk' T a b c hab hac hbc).mp h1
  have h2' := (PhylogeneticTreeGraph.displaysFan_mk' T b c d hbc hbd hcd).mp h2
  rcases h1' with ⟨hab_ac, hac_bc⟩
  rcases h2' with ⟨hbc_bd, hbd_cd⟩
  have hrac : T.lca a c = T.lca a b := hab_ac.symm
  have hrbc : T.lca b c = T.lca a b := hac_bc.symm.trans hrac
  have hrbd : T.lca b d = T.lca a b := hbc_bd.symm.trans hrbc
  have hrcd : T.lca c d = T.lca a b := hbd_cd.symm.trans hrbd
  have hra : T.isTree.IsAncestor T.root (T.lca a b) (T.leaf a) := T.lca_isAncestor_left a b
  have hrb : T.isTree.IsAncestor T.root (T.lca a b) (T.leaf b) := T.lca_isAncestor_right a b
  have hrc : T.isTree.IsAncestor T.root (T.lca a b) (T.leaf c) := by
    rw [← hrac]; exact T.lca_isAncestor_right a c
  have hrd : T.isTree.IsAncestor T.root (T.lca a b) (T.leaf d) := by
    rw [← hrbd]; exact T.lca_isAncestor_right b d
  by_cases hrad : T.lca a d = T.lca a b
  · have hc01 := fin4_filter_all hab hac had hbc hbd hcd hra hrb hrc hrd
    exact Or.inl (displaysTree_fin4_of_clade_lca_eq hab hac had hbc hbd hcd
      fourStarTree_range_cladeOf hc01 (hrac.symm ▸ hc01) (hrad.symm ▸ hc01)
      (hrbc.symm ▸ hc01) (hrbd.symm ▸ hc01) (hrcd.symm ▸ hc01)
      (by ext C; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
  · refine Or.inr ?_
    have had_b : T.DisplaysTriple (RootedTriple.mk' a d b had hab hbd.symm) := by
      rw [PhylogeneticTreeGraph.displaysTriple_mk', T.lca_comm d b, hrbd]
      exact ⟨(T.isAncestor_lca_iff_isAncestor).mpr ⟨hra, hrd⟩, fun h ↦ hrad h.symm, rfl⟩
    have hdbc : T.DisplaysFan (FanTriple.mk' d b c hbd.symm hcd.symm hbc) := by
      rw [PhylogeneticTreeGraph.displaysFan_mk', T.lca_comm d b, T.lca_comm d c, hrbd, hrcd, hrbc]
      exact ⟨rfl, rfl⟩
    exact fourLeaf_inference_v T had hab hac hbd.symm hcd.symm hbc had_b hdbc

end FourLeafInferenceRules

end PhylogeneticTree

