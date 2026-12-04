module

public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.EdgeColoring.Factorization
import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity

/-!
# Bounded-Multiplicity Asymptotic List Edge Coloring

This module develops a (under standard Lean axioms) bounded-multiplicity asymptotic list
edge-coloring theorem for
finite loopless multigraphs on `Fin n` via random vertex/color partitions, finite-sum Hoeffding
concentration, `1`-factorizations of complete graphs of even order, and bipartite list edge
coloring.

## Main declarations

- **Vertex-part incidence counts and color bins (`Graph`)**:
  `Graph.partIncidenceCount`, `Graph.partIncidenceCount_def`,
  `Graph.partIncidenceCount_eq_sum_edgeMultiplicity`, `Graph.colorBin`, `Graph.colorBin_def`,
  `Graph.mem_colorBin_iff`, `Graph.colorRemBin`, `Graph.colorRemBin_def`,
  `Graph.mem_colorRemBin_iff`.
- **Good vertex/color list partitions (`Graph`)**:
  `Graph.IsGoodListPartition`, `Graph.isGoodListPartition_def`, `Graph.isGoodListPartition_iff`,
  `Graph.exists_isListEdgeColoring_of_isGoodListPartition`.
- **Bounded-multiplicity concentration and asymptotic list edge coloring (`Graph`)**:
  `Graph.card_good_partitions_ge_of_bounded_multiplicity`,
  `Graph.exists_isListEdgeColoring_of_bounded_multiplicity`.
- **Concrete `[Nontrivial]` witness (`Graph`)**:
  `Graph.witness_isGoodListPartition_twoMatchingFinFour`.
-/

@[expose] public section

open Finset Set
open scoped Graph

namespace Graph

/-! ### 1. Vertex-Part Incidence Counts, Color Bins, and Good List Partitions -/

section GoodListPartition

variable {β : Type*}

/-- Number of edges of `H : Graph (Fin n) β` linking `v` to a vertex `u` with `f u = s`. -/
noncomputable def partIncidenceCount {n t : ℕ} (H : Graph (Fin n) β) (f : Fin n → Fin t)
    (v : Fin n) (s : Fin t) : ℕ :=
  {e : β | ∃ u : Fin n, f u = s ∧ H.IsLink e v u}.ncard

/-- Definitional expansion of `Graph.partIncidenceCount`. -/
theorem partIncidenceCount_def {n t : ℕ} (H : Graph (Fin n) β) (f : Fin n → Fin t)
    (v : Fin n) (s : Fin t) :
    H.partIncidenceCount f v s = {e : β | ∃ u : Fin n, f u = s ∧ H.IsLink e v u}.ncard := rfl

private theorem ncard_biUnion_finset_aux {ι γ : Type*} (S : Finset ι) (F : ι → Set γ)
    (hdisj : (S : Set ι).PairwiseDisjoint F) (hfin : ∀ i ∈ S, (F i).Finite) :
    (⋃ i ∈ S, F i).ncard = ∑ i ∈ S, (F i).ncard := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    have hfa := hfin a (Finset.mem_insert_self a S)
    have hfS : (⋃ i ∈ S, F i).Finite :=
      S.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (F a) (⋃ i ∈ S, F i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a S))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfS,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

/-- On a finite-edge multigraph on `Fin n`, `H.partIncidenceCount f v s` equals the sum of edge
multiplicities `H.edgeMultiplicity v u` over vertices `u` in part `s`. -/
theorem partIncidenceCount_eq_sum_edgeMultiplicity {n t : ℕ} (H : Graph (Fin n) β) [Finite E(H)]
    (f : Fin n → Fin t) (v : Fin n) (s : Fin t) :
    H.partIncidenceCount f v s =
      ∑ u : Fin n, if f u = s then H.edgeMultiplicity v u else 0 := by
  classical
  rw [partIncidenceCount_def]
  have hfinE : E(H).Finite := Set.finite_coe_iff.mp inferInstance
  let U : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ f u = s
  have heq : {e : β | ∃ u : Fin n, f u = s ∧ H.IsLink e v u} = ⋃ u ∈ U, H.linkEdgeSet v u := by
    ext e; simp [U]
  rw [heq, ncard_biUnion_finset_aux U (H.linkEdgeSet v)
    (fun _ _ _ _ hne ↦ H.disjoint_linkEdgeSet_of_ne_right v hne)
    (fun u _ ↦ H.finite_linkEdgeSet hfinE v u)]
  simp_rw [← H.edgeMultiplicity_def]
  rw [Finset.sum_filter]

/-- The `j`-th main color bin `B_j = {b | K * j ≤ g b < K * (j + 1)}` determined by a color
assignment `g : Fin n → Fin (K * (t - 1) + R)`. -/
def colorBin {n : ℕ} (K t R : ℕ) (g : Fin n → Fin (K * (t - 1) + R)) (j : Fin (t - 1)) :
    Finset (Fin n) :=
  Finset.univ.filter fun b : Fin n ↦ K * j.val ≤ (g b).val ∧ (g b).val < K * (j.val + 1)

/-- Definitional expansion of `Graph.colorBin`. -/
theorem colorBin_def {n : ℕ} (K t R : ℕ) (g : Fin n → Fin (K * (t - 1) + R)) (j : Fin (t - 1)) :
    colorBin K t R g j =
      Finset.univ.filter fun b : Fin n ↦ K * j.val ≤ (g b).val ∧ (g b).val < K * (j.val + 1) :=
  rfl

/-- Membership characterization for `Graph.colorBin`. -/
@[simp, grind =]
theorem mem_colorBin_iff {n K t R : ℕ} {g : Fin n → Fin (K * (t - 1) + R)}
    {j : Fin (t - 1)} {b : Fin n} :
    b ∈ colorBin K t R g j ↔ K * j.val ≤ (g b).val ∧ (g b).val < K * (j.val + 1) := by
  simp [colorBin]

/-- The remainder color bin `B_rem = {b | K * (t - 1) ≤ g b}` determined by a color assignment
`g : Fin n → Fin (K * (t - 1) + R)`. -/
def colorRemBin {n : ℕ} (K t R : ℕ) (g : Fin n → Fin (K * (t - 1) + R)) : Finset (Fin n) :=
  Finset.univ.filter fun b : Fin n ↦ K * (t - 1) ≤ (g b).val

/-- Definitional expansion of `Graph.colorRemBin`. -/
theorem colorRemBin_def {n : ℕ} (K t R : ℕ) (g : Fin n → Fin (K * (t - 1) + R)) :
    colorRemBin K t R g = Finset.univ.filter fun b : Fin n ↦ K * (t - 1) ≤ (g b).val := rfl

/-- Membership characterization for `Graph.colorRemBin`. -/
@[simp, grind =]
theorem mem_colorRemBin_iff {n K t R : ℕ} {g : Fin n → Fin (K * (t - 1) + R)} {b : Fin n} :
    b ∈ colorRemBin K t R g ↔ K * (t - 1) ≤ (g b).val := by
  simp [colorRemBin]

/-- A pair `(f, g)` of vertex and color partitions is a **good list partition** for `(H, L)` if
there exists a degree threshold `degBound` such that every vertex has at most `degBound` edges into
each vertex part, every edge has at least `degBound` available colors in every main bin `B_j`, and
every edge has at least `2 * degBound` available colors in the remainder bin `B_rem`. -/
def IsGoodListPartition {n t K R : ℕ} (H : Graph (Fin n) β) (L : E(H) → Finset (Fin n))
    (p : (Fin n → Fin t) × (Fin n → Fin (K * (t - 1) + R))) : Prop :=
  ∃ degBound : ℕ,
    (∀ (v : Fin n) (s : Fin t), H.partIncidenceCount p.1 v s ≤ degBound) ∧
    (∀ (e : E(H)) (j : Fin (t - 1)), degBound ≤ (L e ∩ colorBin K t R p.2 j).card) ∧
    (∀ e : E(H), 2 * degBound ≤ (L e ∩ colorRemBin K t R p.2).card)

/-- Definitional expansion of `Graph.IsGoodListPartition`. -/
theorem isGoodListPartition_def {n t K R : ℕ} (H : Graph (Fin n) β) (L : E(H) → Finset (Fin n))
    (p : (Fin n → Fin t) × (Fin n → Fin (K * (t - 1) + R))) :
    H.IsGoodListPartition L p =
      (∃ degBound : ℕ,
        (∀ (v : Fin n) (s : Fin t), H.partIncidenceCount p.1 v s ≤ degBound) ∧
        (∀ (e : E(H)) (j : Fin (t - 1)), degBound ≤ (L e ∩ colorBin K t R p.2 j).card) ∧
        (∀ e : E(H), 2 * degBound ≤ (L e ∩ colorRemBin K t R p.2).card)) := rfl

/-- Logical characterization of `Graph.IsGoodListPartition`. -/
@[simp, grind =]
theorem isGoodListPartition_iff {n t K R : ℕ} {H : Graph (Fin n) β} {L : E(H) → Finset (Fin n)}
    {p : (Fin n → Fin t) × (Fin n → Fin (K * (t - 1) + R))} :
    H.IsGoodListPartition L p ↔
      ∃ degBound : ℕ,
        (∀ (v : Fin n) (s : Fin t), H.partIncidenceCount p.1 v s ≤ degBound) ∧
        (∀ (e : E(H)) (j : Fin (t - 1)), degBound ≤ (L e ∩ colorBin K t R p.2 j).card) ∧
        (∀ e : E(H), 2 * degBound ≤ (L e ∩ colorRemBin K t R p.2).card) := Iff.rfl

private theorem colorBin_eq_of_mem {n K t R : ℕ} {g : Fin n → Fin (K * (t - 1) + R)}
    {j₁ j₂ : Fin (t - 1)} {b : Fin n}
    (h1 : b ∈ colorBin K t R g j₁) (h2 : b ∈ colorBin K t R g j₂) : j₁ = j₂ := by
  rw [mem_colorBin_iff] at h1 h2; by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact not_le_of_gt h1.2 (h2.1.trans' (Nat.mul_le_mul_left K (Nat.succ_le_of_lt hlt)))
  · exact not_le_of_gt h2.2 (h1.1.trans' (Nat.mul_le_mul_left K (Nat.succ_le_of_lt hgt)))

private theorem colorBin_not_mem_colorRemBin {n K t R : ℕ} {g : Fin n → Fin (K * (t - 1) + R)}
    {j : Fin (t - 1)} {b : Fin n}
    (h1 : b ∈ colorBin K t R g j) (h2 : b ∈ colorRemBin K t R g) : False := by
  rw [mem_colorBin_iff] at h1; rw [mem_colorRemBin_iff] at h2
  exact not_le_of_gt h1.2 (h2.trans' (Nat.mul_le_mul_left K (Nat.succ_le_of_lt j.isLt)))

/-- Helper: list-color the edges of `H` crossing a single `1`-factor `Mj` on `Fin t` using
bipartite list edge coloring from `L e ∩ colorBin K t R g j`. -/
private theorem exists_cross_factor_listColoring {n t K R degBound : ℕ} (H : Graph (Fin n) β)
    [Finite E(H)] (L : E(H) → Finset (Fin n)) (f : Fin n → Fin t)
    (g : Fin n → Fin (K * (t - 1) + R)) (j : Fin (t - 1)) (Mj : SimpleGraph (Fin t))
    (hM_uniq : ∀ s a b : Fin t, Mj.Adj s a → Mj.Adj s b → a = b)
    (hdeg : ∀ (v : Fin n) (s : Fin t), H.partIncidenceCount f v s ≤ degBound)
    (hbin : ∀ e : E(H), degBound ≤ (L e ∩ colorBin K t R g j).card) :
    ∃ cj : {e : E(H) // ∃ u v : Fin n, H.IsLink e.1 u v ∧ Mj.Adj (f u) (f v)} → Fin n,
      (∀ e, cj e ∈ L e.1 ∩ colorBin K t R g j) ∧
      ∀ e₁ e₂, H.lineGraph.Adj e₁.1 e₂.1 → cj e₁ ≠ cj e₂ := by
  classical
  have : Fintype E(H) := Fintype.ofFinite E(H)
  have hfinPart : ∀ v s, {b : β | ∃ u : Fin n, f u = s ∧ H.IsLink b v u}.Finite := fun _ _ ↦
    (Set.finite_coe_iff.mp (inferInstance : Finite E(H))).subset fun _ h ↦ by
      rcases h with ⟨_, _, hl⟩; exact hl.edge_mem
  let EC := {e : E(H) // ∃ u v : Fin n, H.IsLink e.1 u v ∧ Mj.Adj (f u) (f v)}
  have hex_ord : ∀ e : EC, ∃ u v : Fin n, H.IsLink e.1.1 u v ∧ Mj.Adj (f u) (f v) ∧ f u < f v :=
    fun e ↦ by
      obtain ⟨u, v, huv, hadj⟩ := e.2
      rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
      exacts [⟨u, v, huv, hadj, hlt⟩, ⟨v, u, huv.symm, hadj.symm, hgt⟩]
  let pj : EC → Fin n := fun e ↦ (hex_ord e).choose
  let qj : EC → Fin n := fun e ↦ (hex_ord e).choose_spec.choose
  have hpq_link : ∀ e, H.IsLink e.1.1 (pj e) (qj e) :=
    fun e ↦ (hex_ord e).choose_spec.choose_spec.1
  have hpq_adj : ∀ e, Mj.Adj (f (pj e)) (f (qj e)) :=
    fun e ↦ (hex_ord e).choose_spec.choose_spec.2.1
  have hpq_lt : ∀ e, f (pj e) < f (qj e) := fun e ↦ (hex_ord e).choose_spec.choose_spec.2.2
  have hfib : ∀ (endp oth : EC → Fin n),
      (∀ e, H.IsLink e.1.1 (endp e) (oth e) ∧ Mj.Adj (f (endp e)) (f (oth e))) →
      ∀ e, (Digraph.fiber Finset.univ endp (endp e)).card ≤ degBound := fun endp oth hl e ↦ by
    rw [← Finset.card_image_of_injective (Digraph.fiber Finset.univ endp (endp e))
      (f := fun x ↦ x.1.1) (fun _ _ h ↦ Subtype.ext (Subtype.ext h)), ← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard ?_ (hfinPart (endp e) (f (oth e)))).trans
      (hdeg (endp e) (f (oth e)))
    intro b hb; rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨e', he', rfl⟩
    have hpe : endp e' = endp e := (Digraph.mem_fiber_iff.mp he').2
    exact ⟨oth e', hM_uniq (f (endp e)) _ _ (hpe ▸ (hl e').2) (hl e).2, hpe ▸ (hl e').1⟩
  have hfib_p := hfib pj qj fun e ↦ ⟨hpq_link e, hpq_adj e⟩
  have hfib_q := hfib qj pj fun e ↦ ⟨(hpq_link e).symm, (hpq_adj e).symm⟩
  obtain ⟨cj, hcjL, hcjA⟩ := SimpleGraph.exists_bipartite_edge_list_coloring_univ pj qj
    (fun e ↦ L e.1 ∩ colorBin K t R g j)
    (fun e ↦ (max_le (hfib_p e) (hfib_q e)).trans (hbin e.1))
  refine ⟨cj, hcjL, fun e₁ e₂ hadj ↦ ?_⟩
  obtain ⟨hne, z, hz1, hz2⟩ := Graph.lineGraph_adj.mp hadj
  refine hcjA e₁ e₂ (fun h ↦ hne (congrArg Subtype.val h)) ?_
  rcases hz1.eq_or_eq_of_isLink (hpq_link e₁) with h1 | h1 <;>
    rcases hz2.eq_or_eq_of_isLink (hpq_link e₂) with h2 | h2
  · exact Or.inl (h1.symm.trans h2)
  · have := hM_uniq (f z) (f (qj e₁)) (f (pj e₂)) (h1 ▸ hpq_adj e₁) (h2 ▸ (hpq_adj e₂).symm)
    have := h1 ▸ hpq_lt e₁; have := h2 ▸ hpq_lt e₂; omega
  · have := hM_uniq (f z) (f (pj e₁)) (f (qj e₂)) (h1 ▸ (hpq_adj e₁).symm) (h2 ▸ hpq_adj e₂)
    have := h1 ▸ hpq_lt e₁; have := h2 ▸ hpq_lt e₂; omega
  · exact Or.inr (h1.symm.trans h2)

/-- Helper: greedily list-color edges inside a single vertex part `f u = f v` from
`L e ∩ colorRemBin K t R g`. -/
private theorem exists_internal_part_listColoring {n t K R degBound : ℕ} (H : Graph (Fin n) β)
    [Finite E(H)] (L : E(H) → Finset (Fin n)) (f : Fin n → Fin t)
    (g : Fin n → Fin (K * (t - 1) + R))
    (hdeg : ∀ (v : Fin n) (s : Fin t), H.partIncidenceCount f v s ≤ degBound)
    (hrem : ∀ e : E(H), 2 * degBound ≤ (L e ∩ colorRemBin K t R g).card) :
    ∃ cRem : {e : E(H) // ∃ u v : Fin n, H.IsLink e.1 u v ∧ f u = f v} → Fin n,
      (∀ e, cRem e ∈ L e.1 ∩ colorRemBin K t R g) ∧
      ∀ ⦃e₁ e₂⦄, H.lineGraph.Adj e₁.1 e₂.1 → cRem e₁ ≠ cRem e₂ := by
  classical
  let isRem (e : E(H)) : Prop := ∃ u v : Fin n, H.IsLink e.1 u v ∧ f u = f v
  let ERem := {e : E(H) // isRem e}
  have : Fintype ERem := Fintype.ofFinite ERem
  have hfinPart : ∀ v s, {b : β | ∃ u : Fin n, f u = s ∧ H.IsLink b v u}.Finite := fun _ _ ↦
    (Set.finite_coe_iff.mp (inferInstance : Finite E(H))).subset fun _ h ↦ by
      rcases h with ⟨_, _, hl⟩; exact hl.edge_mem
  refine H.exists_lineGraph_induce_listColoring isRem
    (fun e : ERem ↦ L e.1 ∩ colorRemBin K t R g) fun e ↦ ?_
  obtain ⟨x, y, hxy, hfxy⟩ := e.2
  let Sx : Finset ERem := (Finset.univ.filter fun w : ERem ↦ H.Inc w.1.1 x).erase e
  let Sy : Finset ERem := (Finset.univ.filter fun w : ERem ↦ H.Inc w.1.1 y).erase e
  refine ⟨Sx ∪ Sy, fun w hw ↦ ?_, ?_⟩
  · obtain ⟨hne, z, hez, hwz⟩ := Graph.lineGraph_adj.mp hw
    have hne' : w ≠ e := fun h ↦ hne (congrArg Subtype.val h.symm)
    rcases hez.eq_or_eq_of_isLink hxy with rfl | rfl
    · exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hne', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwz⟩⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hne', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwz⟩⟩)
  · have hcnt : ∀ z : Fin n, H.Inc e.1.1 z →
        ((Finset.univ.filter fun w : ERem ↦ H.Inc w.1.1 z).erase e).card ≤
          H.partIncidenceCount f z (f z) - 1 := fun z hze ↦ by
      let S := (Finset.univ.filter fun w : ERem ↦ H.Inc w.1.1 z).erase e
      have hsub : (insert e.1.1 (S.image fun w ↦ w.1.1) : Set β) ⊆
          {b : β | ∃ u : Fin n, f u = f z ∧ H.IsLink b z u} := fun b hb ↦ by
        rcases Set.mem_insert_iff.mp hb with rfl | hb'
        · rcases hze.eq_or_eq_of_isLink hxy with rfl | rfl
          exacts [⟨y, hfxy.symm, hxy⟩, ⟨x, hfxy, hxy.symm⟩]
        · rcases Finset.mem_image.mp (Finset.mem_coe.mp hb') with ⟨w, hw, rfl⟩
          obtain ⟨u, v, huv, hfuv⟩ := w.2
          rcases (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2.eq_or_eq_of_isLink huv with
            rfl | rfl
          exacts [⟨v, hfuv.symm, huv⟩, ⟨u, hfuv, huv.symm⟩]
      have hnotmem : e.1.1 ∉ (S.image fun w ↦ w.1.1) := by
        rintro hmem; rcases Finset.mem_image.mp hmem with ⟨w, hw, hwe⟩
        exact (Finset.mem_erase.mp hw).1 (Subtype.ext (Subtype.ext hwe))
      have hcard : S.card + 1 ≤ H.partIncidenceCount f z (f z) := by
        rw [← Finset.card_image_of_injective S (f := fun w ↦ w.1.1)
            (fun _ _ h ↦ Subtype.ext (Subtype.ext h)),
          ← Finset.card_insert_of_notMem hnotmem, ← Set.ncard_coe_finset, Finset.coe_insert,
          partIncidenceCount_def]
        exact Set.ncard_le_ncard hsub (hfinPart z (f z))
      exact Nat.le_sub_one_of_lt hcard
    have hpos : 1 ≤ H.partIncidenceCount f x (f x) :=
      (Set.ncard_pos (hfinPart x (f x))).mpr ⟨e.1.1, y, hfxy.symm, hxy⟩
    have hle := (Finset.card_union_le Sx Sy).trans
      (Nat.add_le_add (hcnt x hxy.inc_left) (hcnt y hxy.inc_right))
    have := hdeg x (f x); have := hdeg y (f y); have := hrem e.1; omega

/-- **Deterministic list edge coloring from a good partition**: for even `t ≥ 2`, any finite-edge
multigraph `H` on `Fin n` admitting a good vertex/color partition `(f, g)` for `L` admits
a proper `L`-list edge coloring (via a `1`-factorization of `K_t`, bipartite list coloring on each
factor, and greedy list coloring on internal edges). -/
theorem exists_isListEdgeColoring_of_isGoodListPartition {n t K R : ℕ}
    (ht_even : Even t) (H : Graph (Fin n) β) [Finite E(H)]
    (L : E(H) → Finset (Fin n))
    (p : (Fin n → Fin t) × (Fin n → Fin (K * (t - 1) + R)))
    (hp : H.IsGoodListPartition L p) :
    ∃ c : E(H) → Fin n, H.IsListEdgeColoring L c := by
  classical
  rcases p with ⟨f, g⟩; obtain ⟨degBound, hdeg, hbin, hrem⟩ := hp; dsimp only at hdeg hbin hrem
  obtain ⟨M0, hM0⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card (V := Fin t)
    (by simpa using ht_even)
  let M : Fin (t - 1) → SimpleGraph (Fin t) := fun j ↦ M0 ⟨j.val, by simp [j.isLt]⟩
  have hM_uniq : ∀ (j : Fin (t - 1)) (s a b : Fin t), (M j).Adj s a → (M j).Adj s b → a = b :=
    fun j s a b ha hb ↦ by
      have hdeg1 : ((M j).neighborFinset s).card ≤ 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact ((hM0.isKFactor ⟨j.val, by simp [j.isLt]⟩).degree_eq s).le
      exact Finset.card_le_one_iff.mp hdeg1
        ((SimpleGraph.mem_neighborFinset (M j) s a).mpr ha)
        ((SimpleGraph.mem_neighborFinset (M j) s b).mpr hb)
  have hM_cover : ∀ s₁ s₂ : Fin t, s₁ ≠ s₂ → ∃ j : Fin (t - 1), (M j).Adj s₁ s₂ :=
    fun s₁ s₂ hne ↦ by
      obtain ⟨j0, hj0⟩ := hM0.exists_mem_edgeSet ⟨s(s₁, s₂), hne⟩
      exact ⟨⟨j0.val, by simpa using j0.isLt⟩, hj0⟩
  let isCross (j : Fin (t - 1)) (e : E(H)) : Prop :=
    ∃ u v : Fin n, H.IsLink e.1 u v ∧ (M j).Adj (f u) (f v)
  have hcross_col : ∀ j : Fin (t - 1), ∃ cj : {e : E(H) // isCross j e} → Fin n,
      (∀ e, cj e ∈ L e.1 ∩ colorBin K t R g j) ∧
      ∀ e₁ e₂, H.lineGraph.Adj e₁.1 e₂.1 → cj e₁ ≠ cj e₂ := fun j ↦
    exists_cross_factor_listColoring H L f g j (M j) (hM_uniq j) hdeg (fun e ↦ hbin e j)
  choose cCross hcCrossL hcCrossA using hcross_col
  let isRem (e : E(H)) : Prop := ∃ u v : Fin n, H.IsLink e.1 u v ∧ f u = f v
  obtain ⟨cRem, hcRemL, hcRemA⟩ := exists_internal_part_listColoring H L f g hdeg hrem
  have hex_cls : ∀ e : E(H), isRem e ∨ ∃ j : Fin (t - 1), isCross j e := fun e ↦ by
    obtain ⟨u, v, huv⟩ := H.exists_isLink_of_mem_edgeSet e.2
    exact if hfu : f u = f v then Or.inl ⟨u, v, huv, hfu⟩
      else let ⟨j, hj⟩ := hM_cover (f u) (f v) hfu; Or.inr ⟨j, u, v, huv, hj⟩
  let c : E(H) → Fin n := fun e ↦
    if hr : isRem e then cRem ⟨e, hr⟩
    else let hj := (hex_cls e).resolve_left hr; cCross hj.choose ⟨e, hj.choose_spec⟩
  refine ⟨c, fun e ↦ ?_, fun e₁ e₂ hadj ↦ ?_⟩
  · dsimp only [c]; split_ifs with hr
    exacts [(Finset.mem_inter.mp (hcRemL ⟨e, hr⟩)).1, (Finset.mem_inter.mp (hcCrossL _ _)).1]
  · dsimp only [c]
    by_cases hr1 : isRem e₁ <;> by_cases hr2 : isRem e₂ <;> simp only [hr1, hr2, ↓reduceDIte]
    · exact hcRemA hadj
    · exact fun heq ↦ colorBin_not_mem_colorRemBin (heq ▸ (Finset.mem_inter.mp (hcCrossL _ _)).2)
        (Finset.mem_inter.mp (hcRemL ⟨e₁, hr1⟩)).2
    · exact fun heq ↦ colorBin_not_mem_colorRemBin (Finset.mem_inter.mp (hcCrossL _ _)).2
        (heq ▸ (Finset.mem_inter.mp (hcRemL ⟨e₂, hr2⟩)).2)
    · intro heq
      have hj1 := (Finset.mem_inter.mp (hcCrossL ((hex_cls e₁).resolve_left hr1).choose
        ⟨e₁, ((hex_cls e₁).resolve_left hr1).choose_spec⟩)).2
      have hj2 := (Finset.mem_inter.mp (hcCrossL ((hex_cls e₂).resolve_left hr2).choose
        ⟨e₂, ((hex_cls e₂).resolve_left hr2).choose_spec⟩)).2
      rw [heq] at hj1
      have hne_cross : ∀ {j₁ j₂ : Fin (t - 1)} {h₁ : isCross j₁ e₁} {h₂ : isCross j₂ e₂},
          j₁ = j₂ → cCross j₁ ⟨e₁, h₁⟩ ≠ cCross j₂ ⟨e₂, h₂⟩ := fun {j₁ j₂ _ _} h ↦ by
        subst h; exact hcCrossA _ _ _ hadj
      exact hne_cross (colorBin_eq_of_mem hj1 hj2) heq

end GoodListPartition

/-! ### 2. Bounded-Multiplicity Concentration and Asymptotic List Edge Coloring -/

section AsymptoticListColoring

variable {β : Type*}

private theorem incidenceCount_eq_sum_edgeMultiplicity {n : ℕ} (H : Graph (Fin n) β) [Finite E(H)]
    (v : Fin n) : H.incidenceCount v = ∑ u : Fin n, H.edgeMultiplicity v u := by
  classical
  have hfinE : E(H).Finite := Set.finite_coe_iff.mp inferInstance
  have hinc : H.incidenceSet v = ⋃ u ∈ (Finset.univ : Finset (Fin n)), H.linkEdgeSet v u := by
    ext e; simp [Graph.Inc]
  rw [H.incidenceCount_def, hinc,
    ncard_biUnion_finset_aux Finset.univ (H.linkEdgeSet v)
      (fun _ _ _ _ hne ↦ H.disjoint_linkEdgeSet_of_ne_right v hne)
      (fun u _ ↦ H.finite_linkEdgeSet hfinE v u)]
  simp_rw [← H.edgeMultiplicity_def]

private theorem exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) : Real.exp u ≤ 1 + u + u ^ 2 := by
  have hb := Real.exp_bound hu (n := 3) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at hb
  norm_num [Nat.factorial] at hb
  have h3 : |u| ^ 3 ≤ u ^ 2 := by
    rw [show |u| ^ 3 = |u| * |u| ^ 2 by ring, sq_abs]; nlinarith [sq_nonneg u]
  nlinarith [(abs_le.mp hb).2, sq_nonneg u]

/-- Elementary finite-sum Hoeffding MGF tail bound on `Fin n → Fin q`. -/
private theorem card_filter_sum_ge_le_exp {n q : ℕ}
    (Z : Fin n → Fin q → ℝ) (B ε : ℝ) (hB : 0 < B) (hε_pos : 0 < ε) (hε_le : ε ≤ B)
    (hmean : ∀ i : Fin n, ∑ x : Fin q, Z i x = 0)
    (hbound : ∀ (i : Fin n) (x : Fin q), |Z i x| ≤ B) :
    ((Finset.univ.filter fun f : Fin n → Fin q ↦ ε * n ≤ ∑ i : Fin n, Z i (f i)).card : ℝ) ≤
      (q : ℝ) ^ n * Real.exp (-(ε ^ 2 / (4 * B ^ 2)) * n) := by
  classical
  let lam : ℝ := ε / (2 * B ^ 2)
  have hlam_pos : 0 < lam := by positivity
  have hlamB : lam * B ≤ 1 := by
    dsimp only [lam]; rw [div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith
  have hmgf_coord : ∀ i : Fin n,
      ∑ x : Fin q, Real.exp (lam * Z i x) ≤ (q : ℝ) * Real.exp (lam ^ 2 * B ^ 2) := fun i ↦ by
    have hterm : ∀ x : Fin q, Real.exp (lam * Z i x) ≤ 1 + lam * Z i x + lam ^ 2 * B ^ 2 :=
      fun x ↦ by
        have habs : |lam * Z i x| ≤ 1 := by
          rw [abs_mul, abs_of_pos hlam_pos]
          exact (mul_le_mul_of_nonneg_left (hbound i x) hlam_pos.le).trans hlamB
        have hsq : (Z i x) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs (Z i x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound i x) 2
        nlinarith [exp_le_one_add_add_sq habs, sq_nonneg lam]
    calc ∑ x : Fin q, Real.exp (lam * Z i x)
        ≤ ∑ x : Fin q, (1 + lam * Z i x + lam ^ 2 * B ^ 2) := Finset.sum_le_sum fun x _ ↦ hterm x
      _ = (q : ℝ) * (1 + lam ^ 2 * B ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmean i, mul_zero, add_zero,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (q : ℝ) * Real.exp (lam ^ 2 * B ^ 2) :=
          mul_le_mul_of_nonneg_left
            (by linarith [Real.add_one_le_exp (lam ^ 2 * B ^ 2)]) (Nat.cast_nonneg q)
  have hmgf_all : ∑ f : Fin n → Fin q, Real.exp (lam * ∑ i : Fin n, Z i (f i)) ≤
      (q : ℝ) ^ n * Real.exp (n * (lam ^ 2 * B ^ 2)) := by
    rw [show (∑ f : Fin n → Fin q, Real.exp (lam * ∑ i : Fin n, Z i (f i))) =
        ∏ i : Fin n, ∑ x : Fin q, Real.exp (lam * Z i x) by
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by rw [Finset.mul_sum, Real.exp_sum]]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      fun i _ ↦ hmgf_coord i).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul])
  let Bad := Finset.univ.filter fun f : Fin n → Fin q ↦ ε * n ≤ ∑ i : Fin n, Z i (f i)
  have hmarkov : (Bad.card : ℝ) * Real.exp (lam * (ε * n)) ≤
      (q : ℝ) ^ n * Real.exp (n * (lam ^ 2 * B ^ 2)) :=
    (by rw [Finset.sum_const, nsmul_eq_mul] : (Bad.card : ℝ) * Real.exp (lam * (ε * n)) =
      ∑ _f ∈ Bad, Real.exp (lam * (ε * n))).trans_le <|
      (Finset.sum_le_sum fun f hf ↦ Real.exp_monotone
        (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hf).2 hlam_pos.le)).trans <|
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le).trans hmgf_all
  have hexp_eq : n * (lam ^ 2 * B ^ 2) - lam * (ε * n) = -(ε ^ 2 / (4 * B ^ 2)) * n := by
    dsimp only [lam]; field_simp; ring
  rwa [← le_div_iff₀ (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub, hexp_eq] at hmarkov

/-- Per-pair vertex-partition tail bound for `partIncidenceCount`. -/
private theorem card_badVS_le {n t μ₀ degBound : ℕ} (ht : 1 ≤ t) (hμ₀ : 1 ≤ μ₀)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_leμ : ε ≤ (μ₀ : ℝ))
    (H : Graph (Fin n) β) [Finite E(H)] (hmult : ∀ u v : Fin n, H.edgeMultiplicity u v ≤ μ₀)
    (hdegB : (H.maxIncidenceCount : ℝ) / (t : ℝ) + ε * (n : ℝ) ≤ (degBound : ℝ))
    (v : Fin n) (s : Fin t) :
    ((Finset.univ.filter fun f : Fin n → Fin t ↦ degBound < H.partIncidenceCount f v s).card : ℝ) ≤
      (t : ℝ) ^ n * Real.exp (-(ε ^ 2 / (4 * (μ₀ : ℝ) ^ 2)) * (n : ℝ)) := by
  classical
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hμ₀_pos : (0 : ℝ) < (μ₀ : ℝ) := by exact_mod_cast (by omega : 0 < μ₀)
  let Z : Fin n → Fin t → ℝ := fun u x ↦
    (H.edgeMultiplicity v u : ℝ) * ((if x = s then (1 : ℝ) else 0) - 1 / (t : ℝ))
  have hmean : ∀ u : Fin n, ∑ x : Fin t, Z u x = 0 := fun u ↦ by
    simp only [Z, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (t : ℝ) * (1 / (t : ℝ)) = 1 by field_simp, sub_self, mul_zero]
  have hbd : ∀ (u : Fin n) (x : Fin t), |Z u x| ≤ (μ₀ : ℝ) := fun u x ↦ by
    dsimp only [Z]; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 : (H.edgeMultiplicity v u : ℝ) ≤ (μ₀ : ℝ) := by exact_mod_cast hmult v u
    have hinv1 : 1 / (t : ℝ) ≤ 1 := by rw [div_le_one ht_pos]; exact_mod_cast ht
    have h2 : |(if x = s then (1 : ℝ) else 0) - 1 / (t : ℝ)| ≤ 1 := by
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [show 0 ≤ 1 / (t : ℝ) by positivity]
    nlinarith [Nat.cast_nonneg (α := ℝ) (H.edgeMultiplicity v u)]
  have hinc : (Finset.univ.filter fun f : Fin n → Fin t ↦ degBound < H.partIncidenceCount f v s) ⊆
      Finset.univ.filter fun f : Fin n → Fin t ↦ ε * (n : ℝ) ≤ ∑ u : Fin n, Z u (f u) := by
    intro f hf
    have hgt : (degBound : ℝ) < (H.partIncidenceCount f v s : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hf).2
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : ∑ u : Fin n, (H.edgeMultiplicity v u : ℝ) * (if f u = s then (1 : ℝ) else 0) =
        (H.partIncidenceCount f v s : ℝ) := by
      rw [H.partIncidenceCount_eq_sum_edgeMultiplicity f v s, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
    have h2 : ∑ u : Fin n, (H.edgeMultiplicity v u : ℝ) * (1 / (t : ℝ)) =
        (H.incidenceCount v : ℝ) / (t : ℝ) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum,
        ← incidenceCount_eq_sum_edgeMultiplicity H v, mul_one_div]
    have hsumZ : ∑ u : Fin n, Z u (f u) =
        (H.partIncidenceCount f v s : ℝ) - (H.incidenceCount v : ℝ) / (t : ℝ) := by
      simp only [Z, mul_sub, Finset.sum_sub_distrib, h1, h2]
    have hdiv : (H.incidenceCount v : ℝ) / (t : ℝ) ≤ (H.maxIncidenceCount : ℝ) / (t : ℝ) :=
      div_le_div_of_nonneg_right
        (by exact_mod_cast H.incidenceCount_le_maxIncidenceCount v) ht_pos.le
    linarith
  exact (Nat.cast_le.mpr (Finset.card_le_card hinc)).trans
    (card_filter_sum_ge_le_exp Z (μ₀ : ℝ) ε hμ₀_pos hε_pos hε_leμ hmean hbd)

/-- Per-subset color-bin lower tail bound for random `g : Fin n → Fin M`. -/
private theorem card_badBin_le {n M thr : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (Le : Finset (Fin n)) (S : Finset (Fin M)) (hSpos : 1 ≤ S.card)
    (hthresh : (thr : ℝ) ≤ ((S.card : ℝ) / (M : ℝ)) * (Le.card : ℝ) -
      (S.card : ℝ) * ε * (n : ℝ)) :
    ((Finset.univ.filter fun g : Fin n → Fin M ↦ (Le.filter fun b ↦ g b ∈ S).card < thr).card : ℝ) ≤
      (M : ℝ) ^ n * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let Z : Fin n → Fin M → ℝ := fun b x ↦
    (if b ∈ Le then (1 : ℝ) else 0) * ((S.card : ℝ) / (M : ℝ) - if x ∈ S then (1 : ℝ) else 0)
  have hmean : ∀ b : Fin n, ∑ x : Fin M, Z b x = 0 := fun b ↦ by
    simp only [Z, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [show (M : ℝ) * ((S.card : ℝ) / (M : ℝ)) = (S.card : ℝ) by field_simp, sub_self, mul_zero]
  have hbd : ∀ (b : Fin n) (x : Fin M), |Z b x| ≤ 1 := fun b x ↦ by
    dsimp only [Z]
    have hp1 : (S.card : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hM_pos]; exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin M)
    split_ifs <;> simp only [zero_mul, one_mul, abs_zero, zero_le_one] <;>
      rw [abs_le] <;> constructor <;> linarith [show 0 ≤ (S.card : ℝ) / (M : ℝ) by positivity]
  have hinc : (Finset.univ.filter fun g : Fin n → Fin M ↦ (Le.filter fun b ↦ g b ∈ S).card < thr) ⊆
      Finset.univ.filter fun g : Fin n → Fin M ↦ ε * (n : ℝ) ≤ ∑ b : Fin n, Z b (g b) := by
    intro g hg
    have hlt : ((Le.filter fun b ↦ g b ∈ S).card : ℝ) < (thr : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hg).2
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : ∑ b : Fin n, (if b ∈ Le then (1 : ℝ) else 0) * ((S.card : ℝ) / (M : ℝ)) =
        ((S.card : ℝ) / (M : ℝ)) * (Le.card : ℝ) := by
      rw [← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, mul_comm]
    have h2 : ∑ b : Fin n, (if b ∈ Le then (1 : ℝ) else 0) * (if g b ∈ S then (1 : ℝ) else 0) =
        ((Le.filter fun b ↦ g b ∈ S).card : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ Le) (fun b _ hb ↦ by simp [hb]),
        Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun b hb ↦ by simp [hb]
    have hsumZ : ∑ b : Fin n, Z b (g b) =
        ((S.card : ℝ) / (M : ℝ)) * (Le.card : ℝ) - ((Le.filter fun b ↦ g b ∈ S).card : ℝ) := by
      simp only [Z, mul_sub, Finset.sum_sub_distrib, h1, h2]
    have hS1 : ε * (n : ℝ) ≤ (S.card : ℝ) * ε * (n : ℝ) := by
      have hSc : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos
      have hεn : 0 ≤ ε * (n : ℝ) := by positivity
      calc ε * (n : ℝ) = 1 * (ε * (n : ℝ)) := (one_mul _).symm
        _ ≤ (S.card : ℝ) * (ε * (n : ℝ)) := mul_le_mul_of_nonneg_right hSc hεn
        _ = (S.card : ℝ) * ε * (n : ℝ) := (mul_assoc _ _ _).symm
    rw [hsumZ]; linarith
  have h := (Nat.cast_le.mpr (Finset.card_le_card hinc)).trans
    (card_filter_sum_ge_le_exp Z 1 ε zero_lt_one hε_pos hε_le1 hmean hbd)
  simpa using h

/-- Elementary algebraic bound `(n * t + e * t) * exp(-c * n) ≤ η` when `e ≤ μ₀ * n^2` and
`12 * t * μ₀ / (c^3 * η) ≤ n`. -/
private theorem poly_mul_exp_neg_le {n t e μ₀ : ℕ} {c η : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hn1 : 1 ≤ n) (hμ₀ : 1 ≤ μ₀) (he : e ≤ μ₀ * n ^ 2)
    (hn_η : 12 * (t : ℝ) * (μ₀ : ℝ) / (c ^ 3 * η) ≤ (n : ℝ)) :
    (n * t + e * t : ℝ) * Real.exp (-c * (n : ℝ)) ≤ η := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hcn_pos : 0 < c * (n : ℝ) := by positivity
  have hsum4 := Real.sum_le_exp_of_nonneg hcn_pos.le 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at hsum4
  norm_num [Nat.factorial] at hsum4
  have hcub : (c * (n : ℝ)) ^ 3 / 6 ≤ Real.exp (c * (n : ℝ)) := by
    have h0 : 0 ≤ c * (n : ℝ) := hcn_pos.le
    have hsq : 0 ≤ (c * (n : ℝ)) ^ 2 / 2 := by positivity
    linarith
  have hexp_inv : Real.exp (-c * (n : ℝ)) ≤ 6 / (c * (n : ℝ)) ^ 3 := by
    rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  have hpref : (n * t + e * t : ℝ) ≤ 2 * (t : ℝ) * (μ₀ : ℝ) * (n : ℝ) ^ 2 := by
    have her : (e : ℝ) ≤ (μ₀ : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast he
    have hn_le : (n : ℝ) ≤ (μ₀ : ℝ) * (n : ℝ) ^ 2 := by
      have hμ1 : (1 : ℝ) ≤ (μ₀ : ℝ) := by exact_mod_cast hμ₀
      have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_pos (by positivity)
          _ = (n : ℝ) ^ 2 := (sq _).symm
      exact hnsq.trans (by simpa using mul_le_mul_of_nonneg_right hμ1 (sq_nonneg (n : ℝ)))
    have hadd : (n : ℝ) + (e : ℝ) ≤ 2 * (μ₀ : ℝ) * (n : ℝ) ^ 2 := by linarith
    calc (n * t + e * t : ℝ) = ((n : ℝ) + (e : ℝ)) * (t : ℝ) := by ring
      _ ≤ (2 * (μ₀ : ℝ) * (n : ℝ) ^ 2) * (t : ℝ) :=
          mul_le_mul_of_nonneg_right hadd (Nat.cast_nonneg t)
      _ = 2 * (t : ℝ) * (μ₀ : ℝ) * (n : ℝ) ^ 2 := by ring
  have hprod_le : 2 * (t : ℝ) * (μ₀ : ℝ) * (n : ℝ) ^ 2 * (6 / (c * (n : ℝ)) ^ 3) ≤ η := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hc0 : c ≠ 0 := hc.ne'
    rw [show 2 * (t : ℝ) * (μ₀ : ℝ) * (n : ℝ) ^ 2 * (6 / (c * (n : ℝ)) ^ 3) =
        12 * (t : ℝ) * (μ₀ : ℝ) / (c ^ 3 * (n : ℝ)) by field_simp; ring,
      div_le_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ (by positivity)).mp hn_η
    calc 12 * (t : ℝ) * (μ₀ : ℝ) ≤ (n : ℝ) * (c ^ 3 * η) := hmul
      _ = η * (c ^ 3 * (n : ℝ)) := by ring
  exact (mul_le_mul hpref hexp_inv (Real.exp_pos _).le (by positivity)).trans hprod_le

/-- Helper: bounded edge multiplicity `μ₀` on `Fin n` implies `maxIncidenceCount ≤ μ₀ * n` and
`Fintype.card E(H) ≤ μ₀ * n ^ 2`. -/
private theorem degree_and_edge_bounds_of_multiplicity {n μ₀ : ℕ} (H : Graph (Fin n) β)
    [Fintype E(H)] (hmult : ∀ u v : Fin n, H.edgeMultiplicity u v ≤ μ₀) :
    H.maxIncidenceCount ≤ μ₀ * n ∧ Fintype.card E(H) ≤ μ₀ * n ^ 2 := by
  classical
  have hdeg_le_μn : ∀ v : Fin n, H.incidenceCount v ≤ μ₀ * n := fun v ↦ by
    rw [incidenceCount_eq_sum_edgeMultiplicity H v]
    exact (Finset.sum_le_sum fun u _ ↦ hmult v u).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])
  refine ⟨H.maxIncidenceCount_le_iff.mpr fun v _ ↦ hdeg_le_μn v, ?_⟩
  have hsub : (Finset.univ : Finset E(H)) ⊆
      (Finset.univ : Finset (Fin n)).biUnion fun v ↦
        Finset.univ.filter fun e : E(H) ↦ H.Inc e.1 v := fun e _ ↦ by
    obtain ⟨u, _, huv⟩ := H.exists_isLink_of_mem_edgeSet e.2
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_filter.mpr
      ⟨Finset.mem_univ e, huv.inc_left⟩⟩
  calc Fintype.card E(H) ≤ ∑ v : Fin n, (Finset.univ.filter fun e : E(H) ↦ H.Inc e.1 v).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ v : Fin n, H.incidenceCount v :=
        Finset.sum_congr rfl fun v _ ↦ card_filter_inc_eq_incidenceCount H v
    _ ≤ ∑ _v : Fin n, (μ₀ * n) := Finset.sum_le_sum fun v _ ↦ hdeg_le_μn v
    _ = μ₀ * n ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- Union bound for vertex partitions violating the per-part degree cap `degBound`. -/
private theorem card_badF_le {n t μ₀ degBound : ℕ} (ht : 1 ≤ t) (hμ₀ : 1 ≤ μ₀)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_leμ : ε ≤ (μ₀ : ℝ))
    (H : Graph (Fin n) β) [Finite E(H)] (hmult : ∀ u v : Fin n, H.edgeMultiplicity u v ≤ μ₀)
    (hdegB : (H.maxIncidenceCount : ℝ) / (t : ℝ) + ε * (n : ℝ) ≤ (degBound : ℝ)) :
    ((Finset.univ.filter fun f : Fin n → Fin t ↦
        ∃ (v : Fin n) (s : Fin t), degBound < H.partIncidenceCount f v s).card : ℝ) ≤
      (n * t : ℝ) * (t : ℝ) ^ n * Real.exp (-(ε ^ 2 / (4 * (μ₀ : ℝ) ^ 2)) * (n : ℝ)) := by
  classical
  let BadF := Finset.univ.filter fun f : Fin n → Fin t ↦
    ∃ (v : Fin n) (s : Fin t), degBound < H.partIncidenceCount f v s
  let BadVS (v : Fin n) (s : Fin t) : Finset (Fin n → Fin t) :=
    Finset.univ.filter fun f ↦ degBound < H.partIncidenceCount f v s
  have hsub : BadF ⊆ (Finset.univ : Finset (Fin n × Fin t)).biUnion fun vs ↦ BadVS vs.1 vs.2 := by
    intro f hf; obtain ⟨v, s, hvs⟩ := (Finset.mem_filter.mp hf).2
    exact Finset.mem_biUnion.mpr ⟨(v, s), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvs⟩⟩
  calc (BadF.card : ℝ)
      ≤ ∑ vs : Fin n × Fin t, ((BadVS vs.1 vs.2).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _vs : Fin n × Fin t,
          ((t : ℝ) ^ n * Real.exp (-(ε ^ 2 / (4 * (μ₀ : ℝ) ^ 2)) * (n : ℝ))) :=
        Finset.sum_le_sum fun vs _ ↦ card_badVS_le ht hμ₀ hε_pos hε_leμ H hmult hdegB vs.1 vs.2
    _ = (n * t : ℝ) * (t : ℝ) ^ n * Real.exp (-(ε ^ 2 / (4 * (μ₀ : ℝ) ^ 2)) * (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- Union bound for color partitions `g : Fin n → Fin (1 * (t - 1) + 2)` failing main or remainder
bin lower bounds. -/
private theorem card_badG_le {n t μ₀ degBound : ℕ} (ht_ge : 2 ≤ t) (hμ₀ : 1 ≤ μ₀)
    {ε δ' : ℝ} (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (H : Graph (Fin n) β) [Fintype E(H)] (L : E(H) → Finset (Fin n))
    (hLe_all : ∀ e : E(H), (H.maxIncidenceCount : ℝ) + δ' * (n : ℝ) ≤ ((L e).card : ℝ))
    (hdegB_lt : (degBound : ℝ) < (H.maxIncidenceCount : ℝ) / (t : ℝ) + ε * (n : ℝ) + 1)
    (h1_le_εn : 1 ≤ ε * (n : ℝ))
    (hgap : (H.maxIncidenceCount : ℝ) / (t : ℝ) + 3 * ε * (n : ℝ) ≤
      ((H.maxIncidenceCount : ℝ) + δ' * (n : ℝ)) / (t + 1 : ℝ)) :
    ((Finset.univ.filter fun g : Fin n → Fin (1 * (t - 1) + 2) ↦
        (∃ (e : E(H)) (j : Fin (t - 1)), (L e ∩ colorBin 1 t 2 g j).card < degBound) ∨
        (∃ e : E(H), (L e ∩ colorRemBin 1 t 2 g).card < 2 * degBound)).card : ℝ) ≤
      (Fintype.card E(H) * t : ℝ) * ((1 * (t - 1) + 2 : ℕ) : ℝ) ^ n *
        Real.exp (-(ε ^ 2 / (4 * (μ₀ : ℝ) ^ 2)) * (n : ℝ)) := by
  classical
  let M : ℕ := 1 * (t - 1) + 2
  let cRate : ℝ := ε ^ 2 / (4 * (μ₀ : ℝ) ^ 2)
  have hM_eq : (M : ℝ) = (t + 1 : ℝ) := by exact_mod_cast (by omega : M = t + 1)
  have hc_le : -(ε ^ 2 / 4) * (n : ℝ) ≤ -cRate * (n : ℝ) := by
    have hμ2 : (1 : ℝ) ≤ (μ₀ : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 μ₀ hμ₀
    have hdiv : cRate ≤ ε ^ 2 / 4 := by
      dsimp only [cRate]; rw [show ε ^ 2 / 4 = ε ^ 2 / (4 * 1) by ring]
      exact div_le_div_of_nonneg_left (sq_nonneg ε) (by norm_num) (by linarith)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hdiv) (Nat.cast_nonneg n)
  let BadG : Finset (Fin n → Fin M) := Finset.univ.filter fun g ↦
    (∃ (e : E(H)) (j : Fin (t - 1)), (L e ∩ colorBin 1 t 2 g j).card < degBound) ∨
    (∃ e : E(H), (L e ∩ colorRemBin 1 t 2 g).card < 2 * degBound)
  let BadEJ (e : E(H)) (j : Fin (t - 1)) : Finset (Fin n → Fin M) :=
    Finset.univ.filter fun g ↦ (L e ∩ colorBin 1 t 2 g j).card < degBound
  let BadER (e : E(H)) : Finset (Fin n → Fin M) :=
    Finset.univ.filter fun g ↦ (L e ∩ colorRemBin 1 t 2 g).card < 2 * degBound
  have hBadEJ : ∀ (e : E(H)) (j : Fin (t - 1)),
      ((BadEJ e j).card : ℝ) ≤ (M : ℝ) ^ n * Real.exp (-cRate * (n : ℝ)) := fun e j ↦ by
    let S : Finset (Fin M) := {⟨j.val, by omega⟩}
    have hf : ∀ g : Fin n → Fin M, L e ∩ colorBin 1 t 2 g j = (L e).filter fun b ↦ g b ∈ S := by
      intro g; ext b; simp only [Finset.mem_inter, mem_colorBin_iff, Finset.mem_filter, S,
        Finset.mem_singleton, Fin.ext_iff, one_mul]
      exact and_congr_right fun _ ↦ by omega
    have hthr : (degBound : ℝ) ≤ ((S.card : ℝ) / (M : ℝ)) * ((L e).card : ℝ) -
        (S.card : ℝ) * ε * (n : ℝ) := by
      rw [Finset.card_singleton, Nat.cast_one, one_mul, hM_eq, one_div_mul_eq_div]
      have h1 := div_le_div_of_nonneg_right (hLe_all e) (by positivity : (0 : ℝ) ≤ t + 1)
      linarith
    rw [show BadEJ e j = Finset.univ.filter fun g ↦
        ((L e).filter fun b ↦ g b ∈ S).card < degBound by simp only [BadEJ, hf]]
    exact (card_badBin_le (by omega) hε_pos hε_le1 (L e) S (by simp [S]) hthr).trans
      (mul_le_mul_of_nonneg_left (Real.exp_monotone hc_le) (by positivity))
  have hBadER : ∀ e : E(H),
      ((BadER e).card : ℝ) ≤ (M : ℝ) ^ n * Real.exp (-cRate * (n : ℝ)) := fun e ↦ by
    let S : Finset (Fin M) := {⟨t - 1, by omega⟩, ⟨t, by omega⟩}
    have hScard : S.card = 2 := Finset.card_pair fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hf : ∀ g : Fin n → Fin M, L e ∩ colorRemBin 1 t 2 g = (L e).filter fun b ↦ g b ∈ S := by
      intro g; ext b; simp only [Finset.mem_inter, mem_colorRemBin_iff, Finset.mem_filter, S,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, one_mul]
      exact and_congr_right fun _ ↦ by have := (g b).isLt; omega
    have hthr : ((2 * degBound : ℕ) : ℝ) ≤ ((S.card : ℝ) / (M : ℝ)) * ((L e).card : ℝ) -
        (S.card : ℝ) * ε * (n : ℝ) := by
      rw [hScard, hM_eq, Nat.cast_mul, Nat.cast_ofNat, div_mul_eq_mul_div]
      have hLe := hLe_all e
      have h1 : 2 * (((H.maxIncidenceCount : ℝ) + δ' * (n : ℝ)) / (t + 1 : ℝ)) ≤
          2 * ((L e).card : ℝ) / (t + 1 : ℝ) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    rw [show BadER e = Finset.univ.filter fun g ↦
        ((L e).filter fun b ↦ g b ∈ S).card < 2 * degBound by simp only [BadER, hf]]
    exact (card_badBin_le (by omega) hε_pos hε_le1 (L e) S (by omega) hthr).trans
      (mul_le_mul_of_nonneg_left (Real.exp_monotone hc_le) (by positivity))
  have hsubG : BadG ⊆
      ((Finset.univ : Finset (E(H) × Fin (t - 1))).biUnion fun ej ↦ BadEJ ej.1 ej.2) ∪
      ((Finset.univ : Finset E(H)).biUnion BadER) := fun g hg ↦ by
    rcases (Finset.mem_filter.mp hg).2 with ⟨e, j, hej⟩ | ⟨e, he⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(e, j), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
  have hcard_G : (BadG.card : ℝ) ≤
      (∑ ej : E(H) × Fin (t - 1), ((BadEJ ej.1 ej.2).card : ℝ)) +
        ∑ e : E(H), ((BadER e).card : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hsubG).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
  have hsum1 : ∑ ej : E(H) × Fin (t - 1), ((BadEJ ej.1 ej.2).card : ℝ) ≤
      (Fintype.card E(H) : ℝ) * ((t : ℝ) - 1) * ((M : ℝ) ^ n * Real.exp (-cRate * (n : ℝ))) :=
    (Finset.sum_le_sum fun ej _ ↦ hBadEJ ej.1 ej.2).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast [show 1 ≤ t by omega]; ring)
  have hsum2 : ∑ e : E(H), ((BadER e).card : ℝ) ≤
      (Fintype.card E(H) : ℝ) * ((M : ℝ) ^ n * Real.exp (-cRate * (n : ℝ))) :=
    (Finset.sum_le_sum fun e _ ↦ hBadER e).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  linarith [show (Fintype.card E(H) : ℝ) * ((t : ℝ) - 1) *
        ((M : ℝ) ^ n * Real.exp (-cRate * (n : ℝ))) +
      (Fintype.card E(H) : ℝ) * ((M : ℝ) ^ n * Real.exp (-cRate * (n : ℝ))) =
      (Fintype.card E(H) * t : ℝ) * (M : ℝ) ^ n * Real.exp (-cRate * (n : ℝ)) by ring]

/-- **Bounded-multiplicity good-partition concentration theorem**: for every multiplicity cap
`μ₀ ≥ 1`, slack `δ > 0`, and failure tolerance `η > 0`, there exist even `t ≥ 2`, bin widths
`K, R ≥ 1`, and threshold `N₀` such that for every `n ≥ N₀`, every finite loopless multigraph `H`
on `Fin n` of edge multiplicity at most `μ₀`, and every list assignment `L : E(H) → Finset (Fin n)`
with `(H.maxIncidenceCount : ℝ) + δ * n ≤ (L e).card`, at least a `(1 - η)` fraction of all pairs
`(f, g) : (Fin n → Fin t) × (Fin n → Fin (K * (t - 1) + R))` satisfy `H.IsGoodListPartition L`. -/
theorem card_good_partitions_ge_of_bounded_multiplicity (μ₀ : ℕ) (hμ₀ : 1 ≤ μ₀)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (t K R N₀ : ℕ), Even t ∧ 2 ≤ t ∧ 1 ≤ K ∧ 1 ≤ R ∧
      ∀ (n : ℕ), N₀ ≤ n →
        ∀ (H : Graph (Fin n) β) [H.Loopless] [Finite E(H)],
          (∀ u v : Fin n, H.edgeMultiplicity u v ≤ μ₀) →
          ∀ (L : E(H) → Finset (Fin n)),
            (∀ e : E(H), (H.maxIncidenceCount : ℝ) + δ * n ≤ (L e).card) →
            (1 - η) *
              (Fintype.card ((Fin n → Fin t) × (Fin n → Fin (K * (t - 1) + R))) : ℝ) ≤
              ({p : (Fin n → Fin t) × (Fin n → Fin (K * (t - 1) + R)) |
                H.IsGoodListPartition L p}.ncard : ℝ) := by
  classical
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right δ 1
  have hδ'_le : δ' ≤ δ := min_le_left δ 1
  let m : ℕ := Nat.ceil ((μ₀ : ℝ) / δ') + 1
  let t : ℕ := 2 * m
  have ht_even : Even t := ⟨m, by omega⟩
  have ht_ge : 2 ≤ t := by omega
  have ht_δ : (2 * μ₀ : ℝ) ≤ (t : ℝ) * δ' := by
    have h1 : (μ₀ : ℝ) ≤ (m : ℝ) * δ' :=
      (div_le_iff₀ hδ'_pos).mp ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
    rw [show (t : ℝ) = 2 * (m : ℝ) by push_cast [t]; ring]; linarith
  let ε : ℝ := δ' / (6 * (t + 1 : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
    linarith
  have hε_leμ : ε ≤ (μ₀ : ℝ) := hε_le1.trans (by exact_mod_cast hμ₀)
  let cRate : ℝ := ε ^ 2 / (4 * (μ₀ : ℝ) ^ 2)
  have hcRate_pos : 0 < cRate := by positivity
  let N₀ : ℕ := max 1 (max (Nat.ceil (1 / ε))
    (Nat.ceil (12 * (t : ℝ) * (μ₀ : ℝ) / (cRate ^ 3 * η))))
  refine ⟨t, 1, 2, N₀, ht_even, ht_ge, le_rfl, by omega, ?_⟩
  intro n hn H _ _ hmult L hL
  have : Fintype E(H) := Fintype.ofFinite E(H)
  let M : ℕ := 1 * (t - 1) + 2
  have h1_le_εn : 1 ≤ ε * (n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε_pos).mp ((Nat.le_ceil (1 / ε)).trans
      (by exact_mod_cast ((le_max_left _ _).trans ((le_max_right 1 _).trans hn))))
  obtain ⟨hΔ_le, hE_le⟩ := degree_and_edge_bounds_of_multiplicity H hmult
  let Δ : ℕ := H.maxIncidenceCount
  let degBound : ℕ := Nat.ceil ((Δ : ℝ) / (t : ℝ) + ε * (n : ℝ))
  have hdegB_ge : (Δ : ℝ) / (t : ℝ) + ε * (n : ℝ) ≤ (degBound : ℝ) := Nat.le_ceil _
  have hdegB_lt : (degBound : ℝ) < (Δ : ℝ) / (t : ℝ) + ε * (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hgap : (Δ : ℝ) / (t : ℝ) + 3 * ε * (n : ℝ) ≤ ((Δ : ℝ) + δ' * (n : ℝ)) / (t + 1 : ℝ) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hΔr : (Δ : ℝ) ≤ (μ₀ : ℝ) * (n : ℝ) := by exact_mod_cast hΔ_le
    rw [show 3 * ε = δ' / (2 * (t + 1 : ℝ)) by dsimp only [ε]; field_simp; ring,
      le_div_iff₀ (by positivity : (0 : ℝ) < t + 1),
      show ((Δ : ℝ) / (t : ℝ) + δ' / (2 * (t + 1 : ℝ)) * (n : ℝ)) * (t + 1 : ℝ) =
        (Δ : ℝ) + (Δ : ℝ) / (t : ℝ) + (δ' / 2) * (n : ℝ) by field_simp]
    have hΔt : (Δ : ℝ) / (t : ℝ) ≤ (δ' / 2) * (n : ℝ) := by
      rw [div_le_iff₀ ht_pos]
      calc (Δ : ℝ) ≤ (μ₀ : ℝ) * (n : ℝ) := hΔr
        _ ≤ ((t : ℝ) * δ' / 2) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
        _ = (δ' / 2) * (n : ℝ) * (t : ℝ) := by ring
    linarith
  have hLe_all : ∀ e : E(H), (H.maxIncidenceCount : ℝ) + δ' * (n : ℝ) ≤ ((L e).card : ℝ) :=
    fun e ↦ by
      have := hL e; have := mul_le_mul_of_nonneg_right hδ'_le (Nat.cast_nonneg n); linarith
  let BadF : Finset (Fin n → Fin t) := Finset.univ.filter fun f ↦
    ∃ (v : Fin n) (s : Fin t), degBound < H.partIncidenceCount f v s
  have hBadF_le : (BadF.card : ℝ) ≤
      (n * t : ℝ) * (t : ℝ) ^ n * Real.exp (-cRate * (n : ℝ)) :=
    card_badF_le (by omega) hμ₀ hε_pos hε_leμ H hmult hdegB_ge
  let BadG : Finset (Fin n → Fin M) := Finset.univ.filter fun g ↦
    (∃ (e : E(H)) (j : Fin (t - 1)), (L e ∩ colorBin 1 t 2 g j).card < degBound) ∨
    (∃ e : E(H), (L e ∩ colorRemBin 1 t 2 g).card < 2 * degBound)
  have hBadG_le : (BadG.card : ℝ) ≤
      (Fintype.card E(H) * t : ℝ) * (M : ℝ) ^ n * Real.exp (-cRate * (n : ℝ)) :=
    card_badG_le ht_ge hμ₀ hε_pos hε_le1 H L hLe_all hdegB_lt h1_le_εn hgap
  let GoodFin : Finset ((Fin n → Fin t) × (Fin n → Fin M)) :=
    Finset.univ.filter fun p ↦ H.IsGoodListPartition L p
  rw [show ({p : (Fin n → Fin t) × (Fin n → Fin M) | H.IsGoodListPartition L p}.ncard : ℝ) =
      (GoodFin.card : ℝ) by congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [GoodFin]]
  have hcompl_sub : GoodFinᶜ ⊆ (BadF ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ BadG) := by
    intro ⟨f, g⟩ hfg; rw [Finset.mem_compl, Finset.mem_filter] at hfg
    by_cases hf : f ∈ BadF
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hf, Finset.mem_univ _⟩)
    · refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩)
      by_contra hg; apply hfg
      refine ⟨Finset.mem_univ _, degBound, fun v s ↦ ?_, fun e j ↦ ?_, fun e ↦ ?_⟩
      · by_contra hgt; push Not at hgt
        exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, s, hgt⟩)
      · by_contra hlt; push Not at hlt
        exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨e, j, hlt⟩⟩)
      · by_contra hlt; push Not at hlt
        exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨e, hlt⟩⟩)
  have hbad_prod : ((GoodFinᶜ).card : ℝ) ≤
      (BadF.card : ℝ) * (M : ℝ) ^ n + (t : ℝ) ^ n * (BadG.card : ℝ) := by
    have h1 := (Finset.card_le_card hcompl_sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin] at h1
    exact_mod_cast h1
  have htot_card : (Fintype.card ((Fin n → Fin t) × (Fin n → Fin M)) : ℝ) =
      (t : ℝ) ^ n * (M : ℝ) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]; push_cast; rfl
  have hexp_tail : (n * t + Fintype.card E(H) * t : ℝ) * Real.exp (-cRate * (n : ℝ)) ≤ η :=
    poly_mul_exp_neg_le hcRate_pos hη (le_max_left 1 _ |>.trans hn) hμ₀ hE_le
      ((Nat.le_ceil _).trans
        (by exact_mod_cast ((le_max_right _ _).trans ((le_max_right 1 _).trans hn))))
  have hcard_sum : (GoodFin.card : ℝ) + ((GoodFinᶜ).card : ℝ) =
      (Fintype.card ((Fin n → Fin t) × (Fin n → Fin M)) : ℝ) := by
    exact_mod_cast Finset.card_add_card_compl GoodFin
  have hbad_frac : ((GoodFinᶜ).card : ℝ) ≤
      η * (Fintype.card ((Fin n → Fin t) × (Fin n → Fin M)) : ℝ) := by
    rw [htot_card]
    have hF' := mul_le_mul_of_nonneg_right hBadF_le (by positivity : 0 ≤ (M : ℝ) ^ n)
    have hG' := mul_le_mul_of_nonneg_left hBadG_le (by positivity : 0 ≤ (t : ℝ) ^ n)
    have hsum_fg : (BadF.card : ℝ) * (M : ℝ) ^ n + (t : ℝ) ^ n * (BadG.card : ℝ) ≤
        ((n * t + Fintype.card E(H) * t : ℝ) * Real.exp (-cRate * (n : ℝ))) *
          ((t : ℝ) ^ n * (M : ℝ) ^ n) := by linarith
    exact hbad_prod.trans (hsum_fg.trans (mul_le_mul_of_nonneg_right hexp_tail (by positivity)))
  linarith

/-- **Bounded-multiplicity asymptotic list edge-coloring theorem**: for every multiplicity cap
`μ₀ ≥ 1` and slack `δ > 0`, there exists `N₀` such that for every `n ≥ N₀`, every finite loopless
multigraph `H` on `Fin n` with edge multiplicity at most `μ₀` admits a proper `L`-list edge
coloring whenever every edge has list size at least `H.maxIncidenceCount + δ * n`. -/
theorem exists_isListEdgeColoring_of_bounded_multiplicity (μ₀ : ℕ) (hμ₀ : 1 ≤ μ₀)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ (H : Graph (Fin n) β) [H.Loopless] [Finite E(H)],
        (∀ u v : Fin n, H.edgeMultiplicity u v ≤ μ₀) →
        ∀ (L : E(H) → Finset (Fin n)),
          (∀ e : E(H), (H.maxIncidenceCount : ℝ) + δ * n ≤ (L e).card) →
          ∃ c : E(H) → Fin n, H.IsListEdgeColoring L c := by
  obtain ⟨t, K, R, N₀, ht_even, _, _, _, hgood⟩ :=
    card_good_partitions_ge_of_bounded_multiplicity (β := β) μ₀ hμ₀ δ (1 / 2) hδ (by norm_num)
  refine ⟨N₀, fun n hn H _ _ hmult L hL ↦ ?_⟩
  have hfrac := hgood n hn H hmult L hL
  have hpos_card : (0 : ℝ) <
      (Fintype.card ((Fin n → Fin t) × (Fin n → Fin (K * (t - 1) + R))) : ℝ) := by
    have : Nonempty ((Fin n → Fin t) × (Fin n → Fin (K * (t - 1) + R))) :=
      ⟨(fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, by omega⟩)⟩
    exact_mod_cast Fintype.card_pos
  have hncard_pos : 0 < ({p : (Fin n → Fin t) × (Fin n → Fin (K * (t - 1) + R)) |
      H.IsGoodListPartition L p}.ncard) := by
    exact_mod_cast (by linarith : (0 : ℝ) < ({p : (Fin n → Fin t) ×
      (Fin n → Fin (K * (t - 1) + R)) | H.IsGoodListPartition L p}.ncard : ℝ))
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero hncard_pos.ne'
  exact exists_isListEdgeColoring_of_isGoodListPartition ht_even H L p hp

end AsymptoticListColoring

/-! ### 3. Concrete `[Nontrivial]` Witness for `Graph.IsGoodListPartition` -/

section GoodListPartitionWitness

/-- Positive and negative `[Nontrivial]` witnesses for `Graph.IsGoodListPartition` on
`Graph.twoMatchingFinFour` with `t = 2`, `K = 1`, `R = 2`, and full lists `Finset.univ`: placing
color `0` in the main bin and `{1, 2, 3}` in the remainder bin yields a good partition with
`degBound = 1`, while placing all colors in the main bin leaves the remainder bin empty. -/
theorem witness_isGoodListPartition_twoMatchingFinFour :
    (∃ p : (Fin 4 → Fin 2) × (Fin 4 → Fin (1 * (2 - 1) + 2)),
      twoMatchingFinFour.IsGoodListPartition (fun _ ↦ Finset.univ) p) ∧
    (∃ p : (Fin 4 → Fin 2) × (Fin 4 → Fin (1 * (2 - 1) + 2)),
      ¬ twoMatchingFinFour.IsGoodListPartition (fun _ ↦ Finset.univ) p) := by
  let f : Fin 4 → Fin 2 := fun v ↦ if v.val < 2 then 0 else 1
  let gGood : Fin 4 → Fin (1 * (2 - 1) + 2) := fun b ↦ if b = 0 then 0 else 1
  let gBad : Fin 4 → Fin (1 * (2 - 1) + 2) := fun _ ↦ 0
  refine ⟨⟨(f, gGood), 1, fun v s ↦ ?_, fun _ j ↦ ?_, fun _ ↦ ?_⟩,
    ⟨(f, gBad), fun ⟨degBound, hdeg, _, hrem⟩ ↦ ?_⟩⟩
  · rw [partIncidenceCount_def]
    have hset : {e : Fin 2 | ∃ u : Fin 4, f u = s ∧ twoMatchingFinFour.IsLink e v u} =
        ((Finset.univ.filter fun e : Fin 2 ↦
          ∃ u : Fin 4, f u = s ∧ ((e = 0 ∧ s(v, u) = s(0, 1)) ∨ (e = 1 ∧ s(v, u) = s(2, 3)))) :
            Set (Fin 2)) := by
      ext e; simp [twoMatchingFinFour_isLink_iff]
    rw [hset, Set.ncard_coe_finset]
    fin_cases v <;> fin_cases s <;> decide
  · fin_cases j
    have h0 : (0 : Fin 4) ∈ Finset.univ ∩ colorBin 1 2 2 gGood 0 := by
      rw [Finset.mem_inter, mem_colorBin_iff]; simp [gGood]
    exact Finset.card_pos.mpr ⟨0, h0⟩
  · have hsub : ({1, 2} : Finset (Fin 4)) ⊆ Finset.univ ∩ colorRemBin 1 2 2 gGood := by
      intro b hb; rw [Finset.mem_inter, mem_colorRemBin_iff]
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · simp [gGood]
      · rw [Finset.mem_singleton.mp hb']; simp [gGood]
    exact (by decide : 2 ≤ ({1, 2} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
  · have hempty : (Finset.univ : Finset (Fin 4)) ∩ colorRemBin 1 2 2 gBad = ∅ := by
      ext b; simp [mem_colorRemBin_iff, gBad]
    have h0 := hrem ⟨0, twoMatchingFinFour_edgeSet.symm ▸ Set.mem_univ 0⟩
    rw [hempty, Finset.card_empty] at h0
    have hpos : 1 ≤ twoMatchingFinFour.partIncidenceCount f 0 0 := by
      rw [partIncidenceCount_def]
      refine (Set.ncard_pos (Set.toFinite _)).mpr ⟨0, 1, rfl, ?_⟩
      rw [twoMatchingFinFour_isLink_iff]; exact Or.inl ⟨rfl, rfl⟩
    have hle : twoMatchingFinFour.partIncidenceCount f 0 0 ≤ degBound := hdeg 0 0
    omega

end GoodListPartitionWitness

end Graph
