module

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import TauCeti.Combinatorics.SimpleGraph.PathGraph
import Mathlib.Data.Finset.Sort

/-!
# Clique Paths of Simple Graphs

This module defines clique paths of simple graphs and proves the Fulkerson–Gross characterization
of finite interval graphs: a finite simple graph is an interval graph if and only if its
inclusion-maximal cliques can be linearly ordered as a clique path.

## Main Definitions

* `SimpleGraph.IsCliquePath`: `(n, bag)` is a clique path of `G` when `(pathGraph n, bag)` is a
  junction tree of `G`.

## Main Results

* `SimpleGraph.IsCliquePath.mem_bag_of_le_of_le`: Linear running-intersection property of a
  clique path.
* `SimpleGraph.IsCliquePath.isIntervalGraph`: Every graph admitting a clique path is an interval
  graph.
* `SimpleGraph.IsIntervalGraph.exists_isCliquePath`: Every finite interval graph admits a clique
  path.
* `SimpleGraph.isIntervalGraph_iff_exists_isCliquePath`: A finite simple graph is an interval
  graph if and only if it admits a clique path.

All results are proved under standard Lean axioms.

## References

* D. R. Fulkerson and O. A. Gross, *Incidence matrices and interval graphs*, Pacific J. Math.
  **15** (1965), 835–855.
* J. R. S. Blair and B. W. Peyton, *An introduction to chordal graphs and clique trees*, in
  *Graph Theory and Sparse Matrix Computation*, IMA Vol. Math. Appl. **56**, Springer, 1993, 1–29.
-/

public section

namespace SimpleGraph

open PaperLib.Combinatorics.IntervalGraph (IsIntervalGraph IsClosedIntervalRepr
  isIntervalGraph_iff_exists_isClosedIntervalRepr)

variable {V : Type*} {G : SimpleGraph V}

/-- `(n, bag)` is a *clique path* of `G` if `bag : Fin n → Set V` linearly orders the
inclusion-maximal cliques of `G` so that `(pathGraph n, bag)` is a junction tree of `G`. -/
@[expose]
def IsCliquePath (G : SimpleGraph V) (n : ℕ) (bag : Fin n → Set V) : Prop :=
  G.IsJunctionTree (pathGraph n) bag

/-- Unapplied definitional equality for `IsCliquePath`. -/
theorem isCliquePath_def (G : SimpleGraph V) (n : ℕ) (bag : Fin n → Set V) :
    G.IsCliquePath n bag = G.IsJunctionTree (pathGraph n) bag := rfl

/-- Characterization of a clique path as a junction tree over `pathGraph n`. -/
@[simp, grind =]
theorem isCliquePath_iff {n : ℕ} {bag : Fin n → Set V} :
    G.IsCliquePath n bag ↔ G.IsJunctionTree (pathGraph n) bag := Iff.rfl

/-- Every clique path is a junction tree over `pathGraph n`. -/
theorem IsCliquePath.isJunctionTree {n : ℕ} {bag : Fin n → Set V} (h : G.IsCliquePath n bag) :
    G.IsJunctionTree (pathGraph n) bag := h

/-- Every clique path is a tree decomposition over `pathGraph n`. -/
theorem IsCliquePath.isTreeDecomposition {n : ℕ} {bag : Fin n → Set V} (h : G.IsCliquePath n bag) :
    G.IsTreeDecomposition (pathGraph n) bag := h.1

/-- The index path graph of a clique path is a tree (in particular, `n ≠ 0`). -/
theorem IsCliquePath.isTree {n : ℕ} {bag : Fin n → Set V} (h : G.IsCliquePath n bag) :
    (pathGraph n).IsTree := h.1.isTree

/-- The bags of a clique path are pairwise distinct. -/
theorem IsCliquePath.bag_injective {n : ℕ} {bag : Fin n → Set V} (h : G.IsCliquePath n bag) :
    Function.Injective bag := h.2.1

/-- Every bag of a clique path is an inclusion-maximal clique of `G`. -/
theorem IsCliquePath.bag_maximal_isClique {n : ℕ} {bag : Fin n → Set V} (h : G.IsCliquePath n bag)
    (i : Fin n) : Maximal G.IsClique (bag i) := h.2.2.1 i

/-- Every bag of a clique path is a clique of `G`. -/
theorem IsCliquePath.bag_isClique {n : ℕ} {bag : Fin n → Set V} (h : G.IsCliquePath n bag)
    (i : Fin n) : G.IsClique (bag i) := (h.bag_maximal_isClique i).prop

/-- Every inclusion-maximal clique of `G` appears as a bag of any clique path. -/
theorem IsCliquePath.exists_bag_eq_of_maximal_isClique {n : ℕ} {bag : Fin n → Set V}
    (h : G.IsCliquePath n bag) {C : Set V} (hC : Maximal G.IsClique C) :
    ∃ i : Fin n, bag i = C := h.2.2.2 C hC

private lemma exists_isPath_pathGraph_of_le {n : ℕ} {i k : Fin n} (hik : i ≤ k) :
    ∃ p : (pathGraph n).Walk i k,
      p.IsPath ∧ (∀ x ∈ p.support, i ≤ x ∧ x ≤ k) ∧
        ∀ j : Fin n, i ≤ j → j ≤ k → j ∈ p.support := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hik
  induction d generalizing i with
  | zero =>
    have hki : k = i := Fin.ext (by omega)
    clear hd hik; subst hki
    refine ⟨.nil, Walk.IsPath.nil, fun x hx ↦ ?_, fun j hij hjk ↦ ?_⟩
    · simp only [Walk.support_nil, List.mem_singleton] at hx
      exact ⟨hx ▸ le_rfl, hx ▸ le_rfl⟩
    · exact (le_antisymm hjk hij) ▸ Walk.start_mem_support _
  | succ d ih =>
    have hi1_lt : i.1 + 1 < n := by omega
    let i' : Fin n := ⟨i.1 + 1, hi1_lt⟩
    have hii' : i < i' := Fin.lt_def.mpr (by dsimp [i']; omega)
    have hadj : (pathGraph n).Adj i i' := pathGraph_adj.mpr (.inl rfl)
    obtain ⟨p, hp_path, hp_bnd, hp_mem⟩ :=
      ih (i := i') (Fin.le_def.mpr (by dsimp [i']; omega)) (by dsimp [i']; omega)
    have hi_not : i ∉ p.support := fun hmem ↦ (not_lt_of_ge (hp_bnd i hmem).1) hii'
    refine ⟨.cons hadj p, (Walk.cons_isPath_iff hadj p).mpr ⟨hp_path, hi_not⟩, fun x hx ↦ ?_,
      fun j hij hjk ↦ ?_⟩
    · rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨le_rfl, hik⟩
      · exact ⟨le_trans hii'.le (hp_bnd x hx).1, (hp_bnd x hx).2⟩
    · rw [Walk.support_cons, List.mem_cons]
      rcases eq_or_lt_of_le hij with rfl | _
      · exact .inl rfl
      · exact .inr (hp_mem j (Fin.le_def.mpr (by dsimp [i']; omega)) hjk)

/-- Linear running-intersection property of a clique path: if `i ≤ j ≤ k` and `v` belongs to both
`bag i` and `bag k`, then `v ∈ bag j`. -/
theorem IsCliquePath.mem_bag_of_le_of_le {n : ℕ} {bag : Fin n → Set V} (h : G.IsCliquePath n bag)
    {v : V} {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) (hi : v ∈ bag i) (hk : v ∈ bag k) :
    v ∈ bag j := by
  obtain ⟨q, hq_path, -, hq_mem⟩ := exists_isPath_pathGraph_of_le (hij.trans hjk)
  exact h.isTreeDecomposition.inter_subset_of_mem_path hq_path (hq_mem j hij hjk) ⟨hi, hk⟩

private lemma preconnected_induce_pathGraph_of_convex {n : ℕ} {F : Set (Fin n)}
    (hconv : ∀ ⦃i j k : Fin n⦄, i ≤ j → j ≤ k → i ∈ F → k ∈ F → j ∈ F) :
    ((pathGraph n).induce F).Preconnected := by
  have reach_le {a b : Fin n} (hab : a ≤ b) (ha : a ∈ F) (hb : b ∈ F) :
      ((pathGraph n).induce F).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    obtain ⟨p, -, hp_bnd, -⟩ := exists_isPath_pathGraph_of_le hab
    exact ⟨p.induce F fun x hx ↦ hconv (hp_bnd x hx).1 (hp_bnd x hx).2 ha hb⟩
  intro ⟨i, hi⟩ ⟨k, hk⟩
  rcases le_total i k with hik | hki
  · exact reach_le hik hi hk
  · exact (reach_le hki hk hi).symm

/-- Every graph admitting a clique path is an interval graph. -/
theorem IsCliquePath.isIntervalGraph {n : ℕ} {bag : Fin n → Set V} (h : G.IsCliquePath n bag) :
    IsIntervalGraph G := by
  classical
  have hex (v : V) : ∃ i : Fin n, v ∈ bag i := h.isTreeDecomposition.exists_mem_of_vertex v
  let S (v : V) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ v ∈ bag i
  have hS_ne (v : V) : (S v).Nonempty := by
    obtain ⟨i, hi⟩ := hex v
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let l : V → ℝ := fun v ↦ (((S v).min' (hS_ne v) : Fin n) : ℝ)
  let r : V → ℝ := fun v ↦ (((S v).max' (hS_ne v) : Fin n) : ℝ)
  have hl_mem (v : V) : v ∈ bag ((S v).min' (hS_ne v)) :=
    (Finset.mem_filter.mp (Finset.min'_mem (S v) (hS_ne v))).2
  have hr_mem (v : V) : v ∈ bag ((S v).max' (hS_ne v)) :=
    (Finset.mem_filter.mp (Finset.max'_mem (S v) (hS_ne v))).2
  refine PaperLib.Combinatorics.IntervalGraph.IsClosedIntervalRepr.isIntervalGraph
    (l := l) (r := r) ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · exact Nat.cast_le.mpr (Fin.le_def.mp (Finset.min'_le _ _ (Finset.max'_mem (S v) (hS_ne v))))
  · constructor
    · intro hadj
      obtain ⟨i, hui, hvi⟩ := h.isTreeDecomposition.exists_bag_of_adj hadj
      have hi_u : i ∈ S u := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩
      have hi_v : i ∈ S v := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
      exact ⟨(i : ℝ),
        ⟨Nat.cast_le.mpr (Fin.le_def.mp (Finset.min'_le _ _ hi_u)),
         Nat.cast_le.mpr (Fin.le_def.mp (Finset.le_max' _ _ hi_u))⟩,
        ⟨Nat.cast_le.mpr (Fin.le_def.mp (Finset.min'_le _ _ hi_v)),
         Nat.cast_le.mpr (Fin.le_def.mp (Finset.le_max' _ _ hi_v))⟩⟩
    · rintro ⟨x, ⟨hlu, hxu⟩, ⟨hlv, hxv⟩⟩
      let iu := (S u).min' (hS_ne u); let ju := (S u).max' (hS_ne u)
      let iv := (S v).min' (hS_ne v); let jv := (S v).max' (hS_ne v)
      have hiu_ju : iu ≤ ju := Finset.min'_le _ _ (Finset.max'_mem (S u) (hS_ne u))
      have hiv_jv : iv ≤ jv := Finset.min'_le _ _ (Finset.max'_mem (S v) (hS_ne v))
      have hiu_jv : iu ≤ jv := Fin.le_def.mpr (Nat.cast_le.mp (hlu.trans hxv))
      have hiv_ju : iv ≤ ju := Fin.le_def.mpr (Nat.cast_le.mp (hlv.trans hxu))
      let k : Fin n := max iu iv
      have huk : u ∈ bag k := h.mem_bag_of_le_of_le (le_max_left iu iv)
        (max_le hiu_ju hiv_ju) (hl_mem u) (hr_mem u)
      have hvk : v ∈ bag k := h.mem_bag_of_le_of_le (le_max_right iu iv)
        (max_le hiu_jv hiv_jv) (hl_mem v) (hr_mem v)
      exact h.bag_isClique k huk hvk huv

private lemma mem_maximalClique_iff_sup_mem_Icc {l r : V → ℝ}
    (hlr : IsClosedIntervalRepr G l r) {C : Finset V}
    (hC_max : Maximal G.IsClique (C : Set V)) (hC_ne : C.Nonempty) (u : V) :
    u ∈ C ↔ C.sup' hC_ne l ∈ Set.Icc (l u) (r u) := by
  let p : ℝ := C.sup' hC_ne l
  obtain ⟨z, hz⟩ := hlr.isIntervalRepr.biInter_nonempty_of_isClique hC_ne hC_max.prop
  rw [Set.mem_iInter₂] at hz
  have hp_le_z : p ≤ z := Finset.sup'_le hC_ne l fun w hw ↦ (hz w hw).1
  refine ⟨fun hu ↦ ⟨Finset.le_sup' l hu, hp_le_z.trans (hz u hu).2⟩, fun hpu ↦ ?_⟩
  have hcl : G.IsClique (insert u (C : Set V)) := by
    intro a ha b hb hab
    have mem_pt : ∀ w ∈ insert u (C : Set V), p ∈ Set.Icc (l w) (r w) := by
      rintro w (rfl | hwC)
      · exact hpu
      · exact ⟨Finset.le_sup' l hwC, hp_le_z.trans (hz w hwC).2⟩
    exact (hlr.adj_iff hab).mpr ⟨p, mem_pt a ha, mem_pt b hb⟩
  exact hC_max.le_of_ge hcl (Set.subset_insert u (C : Set V)) (Set.mem_insert u (C : Set V))

/-- Every finite interval graph admits a clique path. -/
theorem IsIntervalGraph.exists_isCliquePath [Finite V] {G : SimpleGraph V}
    (hG : IsIntervalGraph G) : ∃ (n : ℕ) (bag : Fin n → Set V), G.IsCliquePath n bag := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hV : IsEmpty V
  · refine ⟨1, fun _ ↦ ∅, ⟨isTree_pathGraph_add_one 0, ?_, ?_, ?_⟩,
      fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ?_, fun C hC ↦ ?_⟩
    · ext x; exact hV.elim x
    · intro u; exact hV.elim u
    · intro x; exact hV.elim x
    · exact ⟨isClique_empty, fun _ _ _ x hx ↦ hV.elim x⟩
    · refine ⟨0, ?_⟩; ext x; exact hV.elim x
  · rw [not_isEmpty_iff] at hV
    obtain ⟨l, r, hlr⟩ := isIntervalGraph_iff_exists_isClosedIntervalRepr.mp hG
    let K := G.maximalCliquesFinset
    let I := {C : Finset V // C ∈ K}
    have hC_ne (C : I) : C.1.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      obtain ⟨v₀⟩ := hV
      have hmax := mem_maximalCliquesFinset_iff.mp C.2
      rw [hemp, Finset.coe_empty] at hmax
      exact (hmax.le_of_ge (isClique_singleton v₀) (Set.empty_subset {v₀}))
        (Set.mem_singleton v₀)
    let pt : I → ℝ := fun C ↦ C.1.sup' (hC_ne C) l
    have hpt_inj : Function.Injective pt := by
      intro C₁ C₂ hpt
      ext u
      rw [mem_maximalClique_iff_sup_mem_Icc hlr
            (mem_maximalCliquesFinset_iff.mp C₁.2) (hC_ne C₁),
          mem_maximalClique_iff_sup_mem_Icc hlr
            (mem_maximalCliquesFinset_iff.mp C₂.2) (hC_ne C₂)]
      change pt C₁ ∈ Set.Icc (l u) (r u) ↔ pt C₂ ∈ Set.Icc (l u) (r u)
      rw [hpt]
    let S : Finset ℝ := Finset.univ.image pt
    have hcard : S.card = Fintype.card I := Finset.card_image_of_injective _ hpt_inj
    let n : ℕ := Fintype.card I
    have hn_ne : n ≠ 0 := by
      obtain ⟨C₀, hC₀, -⟩ :=
        exists_mem_maximalCliquesFinset_of_isClique (G := G) (S := ∅) (by simp)
      have : Nonempty I := ⟨⟨C₀, hC₀⟩⟩
      exact Fintype.card_ne_zero
    let iso : Fin n ≃o S := S.orderIsoOfFin hcard
    let toS : I ≃ S :=
      (Equiv.ofInjective pt hpt_inj).trans (Equiv.subtypeEquivRight fun x ↦ by simp [S])
    let e : Fin n ≃ I := iso.toEquiv.trans toS.symm
    have he_mono : Monotone (fun i : Fin n ↦ pt (e i)) := fun i j hij ↦ by
      have h1 : (iso i : ℝ) ≤ (iso j : ℝ) := iso.monotone hij
      have h2 : pt (e i) = (iso i : ℝ) := congrArg Subtype.val (toS.apply_symm_apply (iso i))
      have h3 : pt (e j) = (iso j : ℝ) := congrArg Subtype.val (toS.apply_symm_apply (iso j))
      change pt (e i) ≤ pt (e j); rw [h2, h3]; exact h1
    let bag : Fin n → Set V := fun i ↦ ((e i).1 : Set V)
    refine ⟨n, bag, ⟨isTree_pathGraph.mpr hn_ne, ?_, ?_, ?_⟩,
      Finset.coe_injective.comp (Subtype.val_injective.comp e.injective),
      fun i ↦ mem_maximalCliquesFinset_iff.mp (e i).2, fun C hC ↦ ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨C, hC, hvC⟩ := exists_mem_maximalCliquesFinset_of_isClique (G := G) (S := {v})
        (by rw [Finset.coe_singleton]; exact G.isClique_singleton v)
      exact ⟨e.symm ⟨C, hC⟩, by dsimp [bag]; simp [Finset.singleton_subset_iff.mp hvC]⟩
    · intro u v hadj
      have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
        rw [Finset.coe_pair]
        rintro _ (rfl | rfl) _ (rfl | rfl) hab
        · exact (hab rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hab rfl).elim
      obtain ⟨C, hC, huvC⟩ := exists_mem_maximalCliquesFinset_of_isClique hcl
      refine ⟨e.symm ⟨C, hC⟩, ?_, ?_⟩ <;>
        simp only [bag, Equiv.apply_symm_apply, Finset.mem_coe]
      · exact huvC (Finset.mem_insert_self u {v})
      · exact huvC (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    · intro v
      refine preconnected_induce_pathGraph_of_convex fun i j k hij hjk hi hk ↦ ?_
      dsimp [bag] at hi hk ⊢
      rw [Finset.mem_coe, mem_maximalClique_iff_sup_mem_Icc hlr
        (mem_maximalCliquesFinset_iff.mp (e i).2) (hC_ne (e i))] at hi
      rw [Finset.mem_coe, mem_maximalClique_iff_sup_mem_Icc hlr
        (mem_maximalCliquesFinset_iff.mp (e k).2) (hC_ne (e k))] at hk
      rw [Finset.mem_coe, mem_maximalClique_iff_sup_mem_Icc hlr
        (mem_maximalCliquesFinset_iff.mp (e j).2) (hC_ne (e j))]
      exact ⟨hi.1.trans (he_mono hij), (he_mono hjk).trans hk.2⟩
    · let Cf : Finset V := (Set.toFinite C).toFinset
      have hCf_coe : (Cf : Set V) = C := Set.Finite.coe_toFinset _
      have hCf_mem : Cf ∈ K := mem_maximalCliquesFinset_iff.mpr (hCf_coe.symm ▸ hC)
      exact ⟨e.symm ⟨Cf, hCf_mem⟩, by dsimp [bag]; simp [hCf_coe]⟩

/-- **Fulkerson–Gross / Clique-Path Characterization**: a finite simple graph is an interval graph
if and only if it admits a clique path. -/
theorem isIntervalGraph_iff_exists_isCliquePath [Finite V] {G : SimpleGraph V} :
    IsIntervalGraph G ↔ ∃ (n : ℕ) (bag : Fin n → Set V), G.IsCliquePath n bag :=
  ⟨IsIntervalGraph.exists_isCliquePath, fun ⟨_, _, h⟩ ↦ h.isIntervalGraph⟩

end SimpleGraph
