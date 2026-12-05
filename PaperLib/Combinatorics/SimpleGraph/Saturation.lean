module

public import PaperLib.Combinatorics.ExtremalGraphTheory.UniquelySaturated
public import PaperLib.Combinatorics.SimpleGraph.StrongMatching.Balls
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

/-!
# Simple Graph Saturation, Semisaturation, and the Kászonyi–Tuza Dichotomy

Saturation and semisaturation theory for undirected simple graphs, including greedy saturation
extensions, extremal functions `simpleSat n G` ($\mathrm{sat}(n, G)$) and `simpleSsat n G`
($\mathrm{ssat}(n, G)$), isolated-vertex invariance and extension lemmas, the isolated-edge lower
bound $\lfloor n/2 \rfloor \le \mathrm{ssat}(n, G)$, the Kászonyi–Tuza linear upper bound
$2\,\mathrm{sat}(n, G) \le (2u + d - 1)n - u(u + d)$, the full $O(1)$-vs-$\Theta(n)$
Kászonyi–Tuza saturation dichotomy, and benchmark evaluations on $K_2$, $K_2 \oplus K_1$, $P_3$,
and $2K_2$.

## Main declarations

- `SimpleGraph.CreatesNewCopy`, `SimpleGraph.IsSemisaturated`,
  `SimpleGraph.isSaturated_iff_free_and_forall_isContained`, `SimpleGraph.IsSaturated.free`,
  `SimpleGraph.IsSaturated.isContained_sup_edge`, `SimpleGraph.IsSaturated.isSemisaturated`,
  `SimpleGraph.isSaturated_iff_free_and_isSemisaturated` (reusing and extending
  `SimpleGraph.IsSaturated` from `PaperLib.Combinatorics.ExtremalGraphTheory.UniquelySaturated`).
- `SimpleGraph.exists_isSaturated_ge`,
  `SimpleGraph.card_edgeFinset_le_add_card_of_forall_isContained`,
  `SimpleGraph.exists_isSaturated_ge_card_edgeFinset_le`.
- `SimpleGraph.simpleSatSet`, `SimpleGraph.simpleSsatSet`, `SimpleGraph.simpleSat`,
  `SimpleGraph.simpleSsat`, `SimpleGraph.simpleSatSet_nonempty_iff`,
  `SimpleGraph.simpleSatSet_nonempty_of_ne_bot`, `SimpleGraph.simpleSsatSet_nonempty`,
  `SimpleGraph.simpleSsat_le_simpleSat`, `SimpleGraph.simpleSat_sum_bot`,
  `SimpleGraph.simpleSsat_sum_bot`, `SimpleGraph.simpleSat_sum_bot_unit`,
  `SimpleGraph.simpleSsat_sum_bot_unit`.
- `SimpleGraph.IsSaturated.sum_bot_of_exists_two_isIsolated`,
  `SimpleGraph.isBigO_one_simpleSat_iff_exists_two_isIsolated`,
  `SimpleGraph.half_le_simpleSsat_of_noIsolatedEdges`,
  `SimpleGraph.half_le_simpleSat_of_noIsolatedEdges` (reusing `SimpleGraph.IsIsolatedEdge` and
  `SimpleGraph.NoIsolatedEdges` from
  `PaperLib.Combinatorics.SimpleGraph.StrongMatching.Balls`).
- `SimpleGraph.indepNum_lt_card_of_ne_bot`,
  `SimpleGraph.one_le_card_neighborFinset_inter_of_isMaximumIndepSet`,
  `SimpleGraph.two_mul_simpleSat_le_of_isMaximumIndepSet`, `SimpleGraph.simpleSat_le_pred_mul`,
  `SimpleGraph.isBigO_id_simpleSat`, `SimpleGraph.isTheta_id_simpleSat_of_noIsolatedEdges`,
  `SimpleGraph.kaszonyi_tuza_dichotomy_cases`,
  `SimpleGraph.kaszonyi_tuza_dichotomy_of_ne_bot`, `SimpleGraph.kaszonyi_tuza_dichotomy`.
- `SimpleGraph.simpleSat_top_fin_two`, `SimpleGraph.simpleSsat_top_fin_two`,
  `SimpleGraph.simpleSat_top_fin_two_sum_bot_unit`, `SimpleGraph.simpleSat_pathGraph_three`,
  `SimpleGraph.isTheta_id_simpleSat_pathGraph_three`, `SimpleGraph.simpleSat_two_edge_matching`,
  `SimpleGraph.isTheta_one_simpleSat_two_edge_matching`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Finset Function
open Filter (atTop eventually_atTop eventually_ge_atTop)

namespace SimpleGraph

/-! ### 1. Single-edge insertion, saturation, and semisaturation predicates -/

section Predicates
variable {U V W : Type*}

private lemma Copy.map_adj {G : SimpleGraph U} {H : SimpleGraph V} (f : G.Copy H) {x y : U}
    (h : G.Adj x y) : H.Adj (f x) (f y) := f.toHom.map_adj h

private lemma sup_edge_adj_iff {H : SimpleGraph V} {u v a b : V} :
    (H ⊔ edge u v).Adj a b ↔ H.Adj a b ∨ (a ≠ b ∧ s(a, b) = s(u, v)) := by
  simp only [sup_adj, adj_edge, and_comm, eq_comm (a := s(u, v))]

/-- Inserting `{u, v}` into `H` creates a new copy of `G` if some copy
`f : G.Copy (H ⊔ edge u v)` maps an edge of `G` onto `s(u, v)`. -/
def CreatesNewCopy (G : SimpleGraph U) (H : SimpleGraph V) (u v : V) : Prop :=
  ∃ f : G.Copy (H ⊔ edge u v), ∃ x y : U, G.Adj x y ∧ s(f x, f y) = s(u, v)

lemma createsNewCopy_def (G : SimpleGraph U) (H : SimpleGraph V) (u v : V) :
    G.CreatesNewCopy H u v =
      (∃ f : G.Copy (H ⊔ edge u v), ∃ x y : U, G.Adj x y ∧ s(f x, f y) = s(u, v)) := rfl

@[grind =] theorem createsNewCopy_iff {G : SimpleGraph U} {H : SimpleGraph V} {u v : V} :
    G.CreatesNewCopy H u v ↔
      ∃ f : G.Copy (H ⊔ edge u v), ∃ x y : U, G.Adj x y ∧ s(f x, f y) = s(u, v) := .rfl

private lemma CreatesNewCopy.symm {G : SimpleGraph U} {H : SimpleGraph V} {u v : V}
    (h : G.CreatesNewCopy H u v) : G.CreatesNewCopy H v u := by
  rw [createsNewCopy_def, edge_comm] at h
  obtain ⟨f, x, y, hxy, heq⟩ := h
  exact ⟨f, x, y, hxy, heq.trans Sym2.eq_swap⟩

/-- Swapping endpoints preserves `SimpleGraph.CreatesNewCopy`. -/
theorem createsNewCopy_comm {G : SimpleGraph U} {H : SimpleGraph V} {u v : V} :
    G.CreatesNewCopy H u v ↔ G.CreatesNewCopy H v u := ⟨CreatesNewCopy.symm, CreatesNewCopy.symm⟩

/-- Creating a new copy at `{u, v}` implies `u ≠ v`. -/
theorem CreatesNewCopy.ne {G : SimpleGraph U} {H : SimpleGraph V} {u v : V}
    (h : G.CreatesNewCopy H u v) : u ≠ v := by
  obtain ⟨f, x, y, hxy, heq⟩ := h; intro rfl
  simp only [Sym2.eq_iff, or_self] at heq
  exact f.injective.ne hxy.ne (heq.1.trans heq.2.symm)

/-- Creating a new copy of `G` by inserting `{u, v}` implies `G ⊑ H ⊔ edge u v`. -/
theorem CreatesNewCopy.isContained {G : SimpleGraph U} {H : SimpleGraph V} {u v : V}
    (h : G.CreatesNewCopy H u v) : G ⊑ H ⊔ edge u v := let ⟨f, _⟩ := h; ⟨f⟩

/-- When `H` is `G`-free, creating a new copy of `G` upon inserting `{u, v}` is equivalent to
`G ⊑ H ⊔ edge u v`. -/
theorem Free.createsNewCopy_iff {G : SimpleGraph U} {H : SimpleGraph V} (hfree : G.Free H)
    {u v : V} : G.CreatesNewCopy H u v ↔ G ⊑ H ⊔ edge u v :=
  ⟨CreatesNewCopy.isContained, fun ⟨f⟩ ↦ by_contra fun hnot ↦ hfree ⟨⟨⟨f, fun {x y} hxy ↦
    (sup_edge_adj_iff.mp (f.map_adj hxy)).elim id fun ⟨_, heq⟩ ↦
      False.elim (hnot ⟨f, x, y, hxy, heq⟩)⟩, f.injective⟩⟩⟩

/-- When `¬ H.Adj u v`, creating a new copy means some copy into `H ⊔ edge u v` is not already a
copy into `H`. -/
theorem createsNewCopy_iff_exists_not_adj_of_not_adj {G : SimpleGraph U} {H : SimpleGraph V}
    {u v : V} (huv : ¬ H.Adj u v) :
    G.CreatesNewCopy H u v ↔
      ∃ f : G.Copy (H ⊔ edge u v), ¬ ∀ x y : U, G.Adj x y → H.Adj (f x) (f y) := by
  refine ⟨fun ⟨f, x, y, hxy, heq⟩ ↦ ⟨f, fun hall ↦ ?_⟩, fun ⟨f, hnot⟩ ↦ ?_⟩
  · have h := hall x y hxy
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy] at h
    · exact huv h
    · exact huv h.symm
  · push Not at hnot; obtain ⟨x, y, hxy, hnotH⟩ := hnot
    exact (sup_edge_adj_iff.mp (f.map_adj hxy)).elim (fun hH ↦ False.elim (hnotH hH))
      fun ⟨_, heq⟩ ↦ ⟨f, x, y, hxy, heq⟩

private def isoSupEdge {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (φ : H₁ ≃g H₂) (u v : V) :
    H₁ ⊔ edge u v ≃g H₂ ⊔ edge (φ u) (φ v) where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [sup_adj, edge_adj, RelIso.coe_fn_toEquiv, φ.map_adj_iff, φ.injective.eq_iff,
      φ.injective.ne_iff]

private lemma Iso.createsNewCopy_left {G₁ : SimpleGraph U} {G₂ : SimpleGraph W} {H : SimpleGraph V}
    (φ : G₁ ≃g G₂) {u v : V} (h : G₁.CreatesNewCopy H u v) : G₂.CreatesNewCopy H u v := by
  obtain ⟨f, x, y, hxy, heq⟩ := h
  exact ⟨f.comp φ.symm.toCopy, φ x, φ y, φ.map_rel_iff.mpr hxy, by simpa using heq⟩

/-- Isomorphic pattern graphs create new copies on the same inserted pairs. -/
theorem Iso.createsNewCopy_iff_left {G₁ : SimpleGraph U} {G₂ : SimpleGraph W} {H : SimpleGraph V}
    (φ : G₁ ≃g G₂) {u v : V} : G₁.CreatesNewCopy H u v ↔ G₂.CreatesNewCopy H u v :=
  ⟨φ.createsNewCopy_left, φ.symm.createsNewCopy_left⟩

private lemma Iso.createsNewCopy_right {G : SimpleGraph U} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (φ : H₁ ≃g H₂) {u v : V} (h : G.CreatesNewCopy H₁ u v) :
    G.CreatesNewCopy H₂ (φ u) (φ v) := by
  obtain ⟨f, x, y, hxy, heq⟩ := h
  refine ⟨(isoSupEdge φ u v).toCopy.comp f, x, y, hxy, ?_⟩
  rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · simp [isoSupEdge, hx, hy]
  · simp [isoSupEdge, hx, hy, Sym2.eq_swap]

/-- Isomorphic host graphs create new copies on corresponding inserted pairs. -/
theorem Iso.createsNewCopy_iff_right {G : SimpleGraph U} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (φ : H₁ ≃g H₂) (u v : V) :
    G.CreatesNewCopy H₁ u v ↔ G.CreatesNewCopy H₂ (φ u) (φ v) :=
  ⟨φ.createsNewCopy_right, fun h ↦ by simpa using φ.symm.createsNewCopy_right h⟩

/-- `H` is `G`-semisaturated if inserting any missing edge creates a new copy of `G`. -/
def IsSemisaturated (G : SimpleGraph U) (H : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → G.CreatesNewCopy H u v

lemma isSemisaturated_def (G : SimpleGraph U) (H : SimpleGraph V) :
    G.IsSemisaturated H = (∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → G.CreatesNewCopy H u v) := rfl

@[grind =] theorem isSemisaturated_iff {G : SimpleGraph U} {H : SimpleGraph V} :
    G.IsSemisaturated H ↔ ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → G.CreatesNewCopy H u v := .rfl

/-- Isomorphic pattern graphs have the same semisaturated hosts. -/
theorem Iso.isSemisaturated_iff_left {G₁ : SimpleGraph U} {G₂ : SimpleGraph W} {H : SimpleGraph V}
    (φ : G₁ ≃g G₂) : G₁.IsSemisaturated H ↔ G₂.IsSemisaturated H :=
  forall₄_congr fun _ _ _ _ ↦ φ.createsNewCopy_iff_left

/-- Semisaturation is invariant under host isomorphism. -/
theorem Iso.isSemisaturated_iff_right {G : SimpleGraph U} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (φ : H₁ ≃g H₂) : G.IsSemisaturated H₁ ↔ G.IsSemisaturated H₂ := by
  refine ⟨fun h x y hne hxy ↦ ?_, fun h u v hne huv ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    exact (φ.createsNewCopy_iff_right u v).mp
      (h (fun e ↦ hne (congrArg φ e)) (fun hadj ↦ hxy (φ.map_rel_iff.mpr hadj)))
  · exact (φ.createsNewCopy_iff_right u v).mpr
      (h (φ.injective.ne hne) (fun hadj ↦ huv (φ.map_rel_iff.mp hadj)))

private lemma fromEdgeSet_singleton_eq_edge {V : Type*} (u v : V) :
    fromEdgeSet ({s(u, v)} : Set (Sym2 V)) = edge u v := by
  ext a b
  simp only [fromEdgeSet_adj, Set.mem_singleton_iff, ne_eq, edge_adj, Sym2.eq_iff]

/-- Equivalence between `SimpleGraph.IsSaturated` (from `UniquelySaturated`) and the
edge-insertion characterization `G.Free H ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → G ⊑ H ⊔ edge u v`.
-/
theorem isSaturated_iff_free_and_forall_isContained {G : SimpleGraph U} {H : SimpleGraph V} :
    H.IsSaturated G ↔ G.Free H ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ H.Adj u v → G ⊑ H ⊔ edge u v := by
  simp only [SimpleGraph.isSaturated_iff, fromEdgeSet_singleton_eq_edge]

/-- Every `G`-saturated graph is `G`-free. -/
theorem IsSaturated.free {G : SimpleGraph U} {H : SimpleGraph V} (h : H.IsSaturated G) : G.Free H :=
  h.1

/-- Inserting any missing edge into a `G`-saturated graph creates a copy of `G`. -/
theorem IsSaturated.isContained_sup_edge {G : SimpleGraph U} {H : SimpleGraph V}
    (h : H.IsSaturated G) {u v : V} (hne : u ≠ v) (huv : ¬ H.Adj u v) : G ⊑ H ⊔ edge u v :=
  (isSaturated_iff_free_and_forall_isContained.mp h).2 hne huv

/-- Every `G`-saturated graph is `G`-semisaturated. -/
theorem IsSaturated.isSemisaturated {G : SimpleGraph U} {H : SimpleGraph V}
    (h : H.IsSaturated G) : G.IsSemisaturated H :=
  fun _ _ hne huv ↦ h.1.createsNewCopy_iff.mpr (h.isContained_sup_edge hne huv)

/-- `H` is `G`-saturated iff `H` is `G`-free and `G`-semisaturated. -/
theorem isSaturated_iff_free_and_isSemisaturated {G : SimpleGraph U} {H : SimpleGraph V} :
    H.IsSaturated G ↔ G.Free H ∧ G.IsSemisaturated H :=
  ⟨fun h ↦ ⟨h.1, h.isSemisaturated⟩, fun ⟨hfree, hsemi⟩ ↦
    isSaturated_iff_free_and_forall_isContained.mpr
      ⟨hfree, fun _ _ hne huv ↦ (hsemi hne huv).isContained⟩⟩

/-- Isomorphic pattern graphs have the same saturated hosts. -/
theorem Iso.isSaturated_iff_left {G₁ : SimpleGraph U} {G₂ : SimpleGraph W} {H : SimpleGraph V}
    (φ : G₁ ≃g G₂) : H.IsSaturated G₁ ↔ H.IsSaturated G₂ := by
  simp only [isSaturated_iff_free_and_isSemisaturated]
  exact and_congr (free_congr_left φ) φ.isSemisaturated_iff_left

/-- Saturation is invariant under host isomorphism. -/
theorem Iso.isSaturated_iff_right {G : SimpleGraph U} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (φ : H₁ ≃g H₂) : H₁.IsSaturated G ↔ H₂.IsSaturated G :=
  φ.isSaturated_iff

end Predicates

/-! ### 2. Greedy saturation extension and saturation numbers -/

section GreedyExtension
variable {U V : Type*}

/-- Every `G`-free simple graph `H₀` on a finite vertex set extends to a `G`-saturated supergraph
`H ≥ H₀`. -/
theorem exists_isSaturated_ge [Finite V] {G : SimpleGraph U} {H₀ : SimpleGraph V}
    (hfree : G.Free H₀) : ∃ H : SimpleGraph V, H₀ ≤ H ∧ H.IsSaturated G := by
  classical
  have := Fintype.ofFinite V
  let S : Finset (SimpleGraph V) := univ.filter fun H ↦ H₀ ≤ H ∧ G.Free H
  obtain ⟨H, hHS, hmax⟩ := S.exists_max_image (fun K ↦ #K.edgeFinset)
    ⟨H₀, mem_filter.mpr ⟨mem_univ _, le_rfl, hfree⟩⟩
  obtain ⟨_, hle₀, hfreeH⟩ := mem_filter.mp hHS
  refine ⟨H, hle₀, isSaturated_iff_free_and_forall_isContained.mpr
    ⟨hfreeH, fun u v hne huv ↦ by_contra fun hnot ↦ ?_⟩⟩
  have hmem' : H ⊔ edge u v ∈ S := mem_filter.mpr ⟨mem_univ _, hle₀.trans le_sup_left, hnot⟩
  have hle_max : #(H ⊔ edge u v).edgeFinset ≤ #H.edgeFinset := by convert hmax _ hmem'
  exact (card_lt_card (edgeFinset_strict_mono (H.lt_sup_edge u v hne huv))).not_ge hle_max

/-- If `H₀ ≤ H`, `H` is `G`-free, and every pair outside `E(H₀) ∪ S` creates a copy of `G` when
added to `H₀`, then `#H.edgeFinset ≤ #H₀.edgeFinset + #S`. -/
theorem card_edgeFinset_le_add_card_of_forall_isContained {G : SimpleGraph U}
    {H₀ H : SimpleGraph V} [Fintype H₀.edgeSet] [Fintype H.edgeSet] (hsub : H₀ ≤ H)
    (hfree : G.Free H) {S : Finset (Sym2 V)}
    (hS : ∀ ⦃u v : V⦄, u ≠ v → ¬ H₀.Adj u v → s(u, v) ∉ S → G ⊑ H₀ ⊔ edge u v) :
    #H.edgeFinset ≤ #H₀.edgeFinset + #S := by
  classical
  have hsub_edges : H.edgeFinset ⊆ H₀.edgeFinset ∪ S := fun e he ↦ by
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset] at he; rw [mem_union, mem_edgeFinset]
    exact (em (H₀.Adj u v)).imp_right fun h0 ↦ by_contra fun hnotS ↦
      hfree ((hS he.ne h0 hnotS).mono_right (sup_le hsub (H.edge_le_iff.mpr (.inr he))))
  exact (card_le_card hsub_edges).trans (card_union_le _ _)

/-- Greedy extension combining `exists_isSaturated_ge` and
`card_edgeFinset_le_add_card_of_forall_isContained`. -/
theorem exists_isSaturated_ge_card_edgeFinset_le [Finite V] {G : SimpleGraph U}
    {H₀ : SimpleGraph V} [Fintype H₀.edgeSet] (hfree : G.Free H₀) {S : Finset (Sym2 V)}
    (hS : ∀ ⦃u v : V⦄, u ≠ v → ¬ H₀.Adj u v → s(u, v) ∉ S → G ⊑ H₀ ⊔ edge u v) :
    ∃ (H : SimpleGraph V) (_ : Fintype H.edgeSet),
      H₀ ≤ H ∧ H.IsSaturated G ∧ #H.edgeFinset ≤ #H₀.edgeFinset + #S := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨H, hle, hsat⟩ := exists_isSaturated_ge hfree
  exact ⟨H, inferInstance, hle, hsat,
    card_edgeFinset_le_add_card_of_forall_isContained hle hsat.1 hS⟩

end GreedyExtension

section SaturationNumbers
variable {U V W : Type*}

/-- The set of edge counts of `G`-saturated simple graphs on `Fin n`. -/
def simpleSatSet (n : ℕ) (G : SimpleGraph U) : Set ℕ :=
  {m | ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet), H.IsSaturated G ∧ #H.edgeFinset = m}

/-- The set of edge counts of `G`-semisaturated simple graphs on `Fin n`. -/
def simpleSsatSet (n : ℕ) (G : SimpleGraph U) : Set ℕ :=
  {m | ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
    G.IsSemisaturated H ∧ #H.edgeFinset = m}

lemma simpleSatSet_def (n : ℕ) (G : SimpleGraph U) :
    simpleSatSet n G = {m | ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
      H.IsSaturated G ∧ #H.edgeFinset = m} := rfl

lemma simpleSsatSet_def (n : ℕ) (G : SimpleGraph U) :
    simpleSsatSet n G = {m | ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
      G.IsSemisaturated H ∧ #H.edgeFinset = m} := rfl

@[simp, grind =] theorem mem_simpleSatSet_iff {n : ℕ} {G : SimpleGraph U} {m : ℕ} :
    m ∈ simpleSatSet n G ↔ ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
      H.IsSaturated G ∧ #H.edgeFinset = m := .rfl

@[simp, grind =] theorem mem_simpleSsatSet_iff {n : ℕ} {G : SimpleGraph U} {m : ℕ} :
    m ∈ simpleSsatSet n G ↔ ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
      G.IsSemisaturated H ∧ #H.edgeFinset = m := .rfl

/-- The saturation number $\mathrm{sat}(n, G)$ (`sInf` in `ℕ`, with `sInf ∅ = 0`). -/
noncomputable def simpleSat (n : ℕ) (G : SimpleGraph U) : ℕ := sInf (simpleSatSet n G)

/-- The semisaturation number $\mathrm{ssat}(n, G)$ (`sInf` in `ℕ`, with `sInf ∅ = 0`). -/
noncomputable def simpleSsat (n : ℕ) (G : SimpleGraph U) : ℕ := sInf (simpleSsatSet n G)

lemma simpleSat_def (n : ℕ) (G : SimpleGraph U) : simpleSat n G = sInf (simpleSatSet n G) := rfl

lemma simpleSsat_def (n : ℕ) (G : SimpleGraph U) : simpleSsat n G = sInf (simpleSsatSet n G) := rfl

/-- `simpleSatSet n G` is nonempty iff `(⊥ : SimpleGraph (Fin n))` is `G`-free. -/
theorem simpleSatSet_nonempty_iff {n : ℕ} {G : SimpleGraph U} :
    (simpleSatSet n G).Nonempty ↔ G.Free (⊥ : SimpleGraph (Fin n)) := by
  classical
  refine ⟨fun ⟨_, H, _, hsat, _⟩ hcont ↦ hsat.1 (hcont.mono_right bot_le), fun hfree ↦ ?_⟩
  obtain ⟨H, _, hsat⟩ := exists_isSaturated_ge hfree
  exact ⟨#H.edgeFinset, H, inferInstance, hsat, rfl⟩

/-- If `G ≠ ⊥`, then `simpleSatSet n G` is nonempty for all `n`. -/
theorem simpleSatSet_nonempty_of_ne_bot {n : ℕ} {G : SimpleGraph U} (hG : G ≠ ⊥) :
    (simpleSatSet n G).Nonempty := simpleSatSet_nonempty_iff.mpr (free_bot hG)

/-- If `G = ⊥` on a finite vertex type `U`, then `simpleSatSet n G = ∅` for all `n ≥ |U|`. -/
theorem simpleSatSet_eq_empty_of_eq_bot [Fintype U] {G : SimpleGraph U} (hG : G = ⊥) {n : ℕ}
    (hn : Fintype.card U ≤ n) : simpleSatSet n G = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro m hm
  apply simpleSatSet_nonempty_iff.mp ⟨m, hm⟩; subst hG
  exact (bot_isContained_iff_card_le (W := U) (G := (⊥ : SimpleGraph (Fin n)))).mpr
    (by simpa using hn)

/-- If `G = ⊥` on a finite vertex type `U`, then `simpleSat n G = 0` for all `n ≥ |U|`. -/
theorem simpleSat_eq_zero_of_eq_bot [Fintype U] {G : SimpleGraph U} (hG : G = ⊥) {n : ℕ}
    (hn : Fintype.card U ≤ n) : simpleSat n G = 0 := by
  rw [simpleSat_def, simpleSatSet_eq_empty_of_eq_bot hG hn, Nat.sInf_empty]

/-- `simpleSsatSet n G` is always nonempty (witnessed by `⊤ : SimpleGraph (Fin n)`). -/
theorem simpleSsatSet_nonempty (n : ℕ) (G : SimpleGraph U) : (simpleSsatSet n G).Nonempty := by
  classical
  exact ⟨#(⊤ : SimpleGraph (Fin n)).edgeFinset, ⊤, inferInstance,
    fun _ _ hne huv ↦ False.elim (huv hne), rfl⟩

/-- Whenever `simpleSatSet n G` is nonempty, `simpleSat n G` is attained on `Fin n`. -/
theorem exists_isSaturated_card_edgeFinset_eq {n : ℕ} {G : SimpleGraph U}
    (hne : (simpleSatSet n G).Nonempty) :
    ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
      H.IsSaturated G ∧ #H.edgeFinset = simpleSat n G := Nat.sInf_mem hne

/-- Any `G`-saturated graph on `Fin n` has at least `simpleSat n G` edges. -/
theorem simpleSat_le_of_isSaturated {n : ℕ} {G : SimpleGraph U} {H : SimpleGraph (Fin n)}
    [Fintype H.edgeSet] (h : H.IsSaturated G) : simpleSat n G ≤ #H.edgeFinset :=
  Nat.sInf_le ⟨H, inferInstance, h, rfl⟩

/-- Any `G`-saturated graph on a vertex type `V` of size `n` has at least `simpleSat n G` edges. -/
theorem simpleSat_le_of_isSaturated_of_card_eq [Fintype V] {n : ℕ} {G : SimpleGraph U}
    {H : SimpleGraph V} [Fintype H.edgeSet] (h : H.IsSaturated G) (hc : Fintype.card V = n) :
    simpleSat n G ≤ #H.edgeFinset := by
  classical
  let iso := Iso.map (Fintype.equivFinOfCardEq hc) H
  exact (simpleSat_le_of_isSaturated (iso.isSaturated_iff_right.mp h)).trans_eq
    iso.card_edgeFinset_eq.symm

/-- `m ≤ simpleSat n G` when `simpleSatSet n G` is nonempty iff every `G`-saturated host on `Fin n`
has at least `m` edges. -/
theorem le_simpleSat_iff {n m : ℕ} {G : SimpleGraph U} (hne : (simpleSatSet n G).Nonempty) :
    m ≤ simpleSat n G ↔ ∀ ⦃H : SimpleGraph (Fin n)⦄ [Fintype H.edgeSet],
      H.IsSaturated G → m ≤ #H.edgeFinset :=
  ⟨fun h _ _ hsat ↦ h.trans (simpleSat_le_of_isSaturated hsat),
    fun hall ↦ let ⟨_, _, hsat, hcard⟩ := exists_isSaturated_card_edgeFinset_eq hne
      hcard ▸ hall hsat⟩

/-- `simpleSsat n G` is always attained on `Fin n`. -/
theorem exists_isSemisaturated_card_edgeFinset_eq (n : ℕ) (G : SimpleGraph U) :
    ∃ (H : SimpleGraph (Fin n)) (_ : Fintype H.edgeSet),
      G.IsSemisaturated H ∧ #H.edgeFinset = simpleSsat n G :=
  Nat.sInf_mem (simpleSsatSet_nonempty n G)

/-- Any `G`-semisaturated graph on `Fin n` has at least `simpleSsat n G` edges. -/
theorem simpleSsat_le_of_isSemisaturated {n : ℕ} {G : SimpleGraph U} {H : SimpleGraph (Fin n)}
    [Fintype H.edgeSet] (h : G.IsSemisaturated H) : simpleSsat n G ≤ #H.edgeFinset :=
  Nat.sInf_le ⟨H, inferInstance, h, rfl⟩

/-- Any `G`-semisaturated graph on a vertex type `V` of size `n` has at least `simpleSsat n G`
edges. -/
theorem simpleSsat_le_of_isSemisaturated_of_card_eq [Fintype V] {n : ℕ} {G : SimpleGraph U}
    {H : SimpleGraph V} [Fintype H.edgeSet] (h : G.IsSemisaturated H) (hc : Fintype.card V = n) :
    simpleSsat n G ≤ #H.edgeFinset := by
  classical
  let iso := Iso.map (Fintype.equivFinOfCardEq hc) H
  exact (simpleSsat_le_of_isSemisaturated (iso.isSemisaturated_iff_right.mp h)).trans_eq
    iso.card_edgeFinset_eq.symm

/-- `m ≤ simpleSsat n G` iff every `G`-semisaturated host on `Fin n` has at least `m` edges. -/
theorem le_simpleSsat_iff {n m : ℕ} {G : SimpleGraph U} :
    m ≤ simpleSsat n G ↔ ∀ ⦃H : SimpleGraph (Fin n)⦄ [Fintype H.edgeSet],
      G.IsSemisaturated H → m ≤ #H.edgeFinset :=
  ⟨fun h _ _ hsat ↦ h.trans (simpleSsat_le_of_isSemisaturated hsat),
    fun hall ↦ let ⟨_, _, hsat, hcard⟩ := exists_isSemisaturated_card_edgeFinset_eq n G
      hcard ▸ hall hsat⟩

/-- Graph isomorphism invariance of `simpleSat`. -/
theorem Iso.simpleSat_eq {G₁ : SimpleGraph U} {G₂ : SimpleGraph W} (φ : G₁ ≃g G₂) (n : ℕ) :
    simpleSat n G₁ = simpleSat n G₂ := by
  simp only [simpleSat_def, simpleSatSet_def, φ.isSaturated_iff_left]

/-- Graph isomorphism invariance of `simpleSsat`. -/
theorem Iso.simpleSsat_eq {G₁ : SimpleGraph U} {G₂ : SimpleGraph W} (φ : G₁ ≃g G₂) (n : ℕ) :
    simpleSsat n G₁ = simpleSsat n G₂ := by
  simp only [simpleSsat_def, simpleSsatSet_def, φ.isSemisaturated_iff_left]

private lemma card_edgeFinset_le_choose_two {V : Type*} [Fintype V] (H : SimpleGraph V)
    [Fintype H.edgeSet] : #H.edgeFinset ≤ (Fintype.card V).choose 2 := by
  classical
  exact (card_le_card (edgeFinset_mono le_top)).trans_eq card_edgeFinset_top_eq_card_choose_two

/-- `simpleSat n G ≤ n.choose 2` unconditionally. -/
theorem simpleSat_le_choose_two (n : ℕ) (G : SimpleGraph U) : simpleSat n G ≤ n.choose 2 := by
  by_cases hne : (simpleSatSet n G).Nonempty
  · obtain ⟨H, _, _, hcard⟩ := exists_isSaturated_card_edgeFinset_eq hne
    simpa [← hcard] using card_edgeFinset_le_choose_two H
  · simp [simpleSat_def, Set.not_nonempty_iff_eq_empty.mp hne]

/-- `simpleSsat n G ≤ n.choose 2` unconditionally. -/
theorem simpleSsat_le_choose_two (n : ℕ) (G : SimpleGraph U) : simpleSsat n G ≤ n.choose 2 := by
  obtain ⟨H, _, _, hcard⟩ := exists_isSemisaturated_card_edgeFinset_eq n G
  simpa [← hcard] using card_edgeFinset_le_choose_two H

/-- Whenever `simpleSatSet n G` is nonempty, `simpleSsat n G ≤ simpleSat n G`. -/
theorem simpleSsat_le_simpleSat {n : ℕ} {G : SimpleGraph U} (hne : (simpleSatSet n G).Nonempty) :
    simpleSsat n G ≤ simpleSat n G := by
  obtain ⟨H, _, hsat, hcard⟩ := exists_isSaturated_card_edgeFinset_eq hne
  exact hcard ▸ simpleSsat_le_of_isSemisaturated hsat.isSemisaturated

/-- Whenever `G ≠ ⊥`, `simpleSsat n G ≤ simpleSat n G`. -/
theorem simpleSsat_le_simpleSat_of_ne_bot {n : ℕ} {G : SimpleGraph U} (hG : G ≠ ⊥) :
    simpleSsat n G ≤ simpleSat n G := simpleSsat_le_simpleSat (simpleSatSet_nonempty_of_ne_bot hG)

private noncomputable def extendBotCopy [Fintype U] [Fintype W] [Fintype V]
    {G : SimpleGraph U} {K : SimpleGraph V}
    (hcard : Fintype.card U + Fintype.card W ≤ Fintype.card V) (f : G.Copy K) :
    (G ⊕g (⊥ : SimpleGraph W)).Copy K := by
  classical
  let img : Finset V := univ.map f.toEmbedding
  have hcomp : Fintype.card W ≤ Fintype.card {v : V // v ∈ (univ \ img : Finset V)} := by
    rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ, card_map, card_univ]
    omega
  let g := (Function.Embedding.nonempty_of_card_le hcomp).some
  refine ⟨⟨Sum.elim f (fun w ↦ (g w).1), fun {a b} hab ↦ ?_⟩, fun a b hab ↦ ?_⟩
  · cases a <;> cases b <;> first | exact f.map_adj (sum_adj_inl.mp hab) | simp at hab
  · change Sum.elim f (fun w ↦ (g w).1) a = Sum.elim f (fun w ↦ (g w).1) b at hab
    cases a with
    | inl u₁ => cases b with
      | inl u₂ => exact congrArg Sum.inl (f.injective hab)
      | inr w₂ =>
        simp only [Sum.elim_inl, Sum.elim_inr] at hab
        exact False.elim ((mem_sdiff.mp (g w₂).2).2 (hab ▸ mem_map_of_mem _ (mem_univ u₁)))
    | inr w₁ => cases b with
      | inl u₂ =>
        simp only [Sum.elim_inl, Sum.elim_inr] at hab
        exact False.elim ((mem_sdiff.mp (g w₁).2).2 (hab.symm ▸ mem_map_of_mem _ (mem_univ u₂)))
      | inr w₂ => exact congrArg Sum.inr (g.injective (Subtype.ext hab))

private lemma extendBotCopy_inl [Fintype U] [Fintype W] [Fintype V] {G : SimpleGraph U}
    {K : SimpleGraph V} (hcard : Fintype.card U + Fintype.card W ≤ Fintype.card V)
    (f : G.Copy K) (x : U) : extendBotCopy hcard f (.inl x) = f x := by
  unfold extendBotCopy; rfl

/-- Adding isolated vertices (`⊥ : SimpleGraph W`) to `G` does not affect containment when the host
has at least `|U| + |W|` vertices. -/
theorem isContained_sum_bot_iff_add_card [Fintype U] [Fintype W] [Fintype V]
    {G : SimpleGraph U} {H : SimpleGraph V}
    (hcard : Fintype.card U + Fintype.card W ≤ Fintype.card V) :
    (G ⊕g (⊥ : SimpleGraph W)) ⊑ H ↔ G ⊑ H :=
  ⟨fun ⟨f⟩ ↦ ⟨f.comp Embedding.sumInl.toCopy⟩, fun ⟨f⟩ ↦ ⟨extendBotCopy hcard f⟩⟩

/-- Adding isolated vertices (`⊥ : SimpleGraph W`) to `G` does not affect `CreatesNewCopy` when
`|U| + |W| ≤ |V|`. -/
theorem createsNewCopy_sum_bot_iff [Fintype U] [Fintype W] [Fintype V]
    {G : SimpleGraph U} {H : SimpleGraph V} {u v : V}
    (hcard : Fintype.card U + Fintype.card W ≤ Fintype.card V) :
    (G ⊕g (⊥ : SimpleGraph W)).CreatesNewCopy H u v ↔ G.CreatesNewCopy H u v := by
  refine ⟨fun ⟨f, x, y, hxy, heq⟩ ↦ ?_, fun ⟨f, x, y, hxy, heq⟩ ↦
    ⟨extendBotCopy hcard f, .inl x, .inl y, sum_adj_inl.mpr hxy, by
      simpa only [extendBotCopy_inl] using heq⟩⟩
  cases x with
  | inr _ => cases y <;> simp at hxy
  | inl x₀ => cases y with
    | inr _ => simp at hxy
    | inl y₀ => exact ⟨f.comp Embedding.sumInl.toCopy, x₀, y₀, sum_adj_inl.mp hxy, heq⟩

/-- Adding isolated vertices (`⊥ : SimpleGraph W`) to `G` preserves `simpleSat n` whenever
`Fintype.card U + Fintype.card W ≤ n`. -/
theorem simpleSat_sum_bot [Fintype U] [Fintype W] (G : SimpleGraph U) {n : ℕ}
    (hn : Fintype.card U + Fintype.card W ≤ n) :
    simpleSat n (G ⊕g (⊥ : SimpleGraph W)) = simpleSat n G := by
  have hcard : Fintype.card U + Fintype.card W ≤ Fintype.card (Fin n) := by simpa using hn
  have hsat : ∀ H : SimpleGraph (Fin n),
      H.IsSaturated (G ⊕g (⊥ : SimpleGraph W)) ↔ H.IsSaturated G := fun H ↦ by
    simp only [isSaturated_iff_free_and_forall_isContained, Free,
      isContained_sum_bot_iff_add_card hcard]
  simp only [simpleSat_def, simpleSatSet_def, hsat]

/-- Adding isolated vertices (`⊥ : SimpleGraph W`) to `G` preserves `simpleSsat n` whenever
`Fintype.card U + Fintype.card W ≤ n`. -/
theorem simpleSsat_sum_bot [Fintype U] [Fintype W] (G : SimpleGraph U) {n : ℕ}
    (hn : Fintype.card U + Fintype.card W ≤ n) :
    simpleSsat n (G ⊕g (⊥ : SimpleGraph W)) = simpleSsat n G := by
  have hcard : Fintype.card U + Fintype.card W ≤ Fintype.card (Fin n) := by simpa using hn
  have hssat : ∀ H : SimpleGraph (Fin n),
      (G ⊕g (⊥ : SimpleGraph W)).IsSemisaturated H ↔ G.IsSemisaturated H := fun _ ↦
    forall₄_congr fun _ _ _ _ ↦ createsNewCopy_sum_bot_iff hcard
  simp only [simpleSsat_def, simpleSsatSet_def, hssat]

/-- Isolated-vertex invariance of `simpleSat` when adding one isolated vertex for `|U| < n`. -/
theorem simpleSat_sum_bot_unit [Fintype U] (G : SimpleGraph U) {n : ℕ} (hn : Fintype.card U < n) :
    simpleSat n (G ⊕g (⊥ : SimpleGraph Unit)) = simpleSat n G :=
  simpleSat_sum_bot G (by simpa using hn)

/-- Isolated-vertex invariance of `simpleSsat` when adding one isolated vertex for `|U| < n`. -/
theorem simpleSsat_sum_bot_unit [Fintype U] (G : SimpleGraph U) {n : ℕ} (hn : Fintype.card U < n) :
    simpleSsat n (G ⊕g (⊥ : SimpleGraph Unit)) = simpleSsat n G :=
  simpleSsat_sum_bot G (by simpa using hn)

end SaturationNumbers

/-! ### 3. Isolated vertices, isolated edges, and the Kászonyi–Tuza dichotomy -/

section IsolatedAndDichotomy
variable {U V W : Type*}

private lemma isBigO_const_one_nat_iff {f : ℕ → ℕ} :
    (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ↔
      ∃ C : ℕ, ∀ᶠ n in atTop, f n ≤ C := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC⟩ ↦ isBigO_iff.mpr ⟨(C : ℝ), hC.mono fun n hn ↦ ?_⟩⟩
  · obtain ⟨c, hc⟩ := isBigO_iff.mp h
    refine ⟨Nat.ceil c, hc.mono fun n hn ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one] at hn
    exact_mod_cast hn.trans (Nat.le_ceil c)
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg zero_le_one, mul_one]
    exact_mod_cast hn

private lemma isBigO_id_of_half_le {f : ℕ → ℕ} (hf : ∀ᶠ n in atTop, n / 2 ≤ f n) :
    (fun n : ℕ ↦ (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (f n : ℝ)) := by
  refine isBigO_iff.mpr ⟨4, ?_⟩
  filter_upwards [hf, eventually_ge_atTop 2] with n hfn hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (by omega : n ≤ 4 * f n)

private lemma card_filter_not_isIsolated_le [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidablePred fun v ↦ H.IsIsolated v] :
    #(univ.filter fun v ↦ ¬ H.IsIsolated v) ≤ 2 * #H.edgeFinset := by
  calc #(univ.filter fun v ↦ ¬ H.IsIsolated v)
      = ∑ _ ∈ univ.filter (fun v ↦ ¬ H.IsIsolated v), 1 := by simp
    _ ≤ ∑ v ∈ univ.filter (fun v ↦ ¬ H.IsIsolated v), H.degree v :=
        sum_le_sum fun v hv ↦ (H.degree_pos v).mpr (mem_filter.mp hv).2
    _ ≤ ∑ v : V, H.degree v := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = 2 * #H.edgeFinset := H.sum_degrees_eq_twice_card_edges

private lemma half_le_card_edgeFinset_of_atMostOne_isIsolated [Fintype V] {H : SimpleGraph V}
    [Fintype H.edgeSet] (hatmost : ∀ v₁ v₂ : V, H.IsIsolated v₁ → H.IsIsolated v₂ → v₁ = v₂) :
    Fintype.card V / 2 ≤ #H.edgeFinset := by
  classical
  let iso : Finset V := univ.filter fun v ↦ H.IsIsolated v
  let noniso : Finset V := univ.filter fun v ↦ ¬ H.IsIsolated v
  have hiso_le : #iso ≤ 1 := card_le_one.mpr fun a ha b hb ↦
    hatmost a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have huniv : #iso + #noniso = Fintype.card V := by
    simpa [iso, noniso] using card_filter_add_card_filter_not
      (s := (univ : Finset V)) (p := fun v ↦ H.IsIsolated v)
  have hsum : #noniso ≤ 2 * #H.edgeFinset := by convert card_filter_not_isIsolated_le H
  omega

/-- Adding isolated vertices (`H ⊕g (⊥ : SimpleGraph W)`) does not create a copy of a finite
graph `K` whose vertex count is already at most `Fintype.card V`. -/
theorem isContained_sum_bot_iff [Fintype U] [Fintype V] {K : SimpleGraph U} {H : SimpleGraph V}
    (hcard : Fintype.card U ≤ Fintype.card V) :
    K ⊑ H ⊕g (⊥ : SimpleGraph W) ↔ K ⊑ H := by
  classical
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ⟨Embedding.sumInl.toCopy.comp f⟩⟩
  let A : Finset U := univ.filter fun u ↦ (f u).isLeft
  have hmemA : ∀ u : U, u ∈ A ↔ ∃ v : V, f u = .inl v := fun u ↦ by cases h : f u <;> simp [A, h]
  let g₀ : {u : U // u ∈ A} → V := fun u ↦ ((hmemA u.1).mp u.2).choose
  have hg₀_spec : ∀ u : {u : U // u ∈ A}, f u.1 = .inl (g₀ u) := fun u ↦
    ((hmemA u.1).mp u.2).choose_spec
  have hg₀_inj : Injective g₀ := fun u₁ u₂ h ↦ Subtype.ext <| f.injective <| by
    change f u₁.1 = f u₂.1; rw [hg₀_spec u₁, hg₀_spec u₂, h]
  let imgV : Finset V := univ.image g₀
  have hcard_coe : Fintype.card {u : U // u ∈ (univ \ A : Finset U)} ≤
      Fintype.card {v : V // v ∈ (univ \ imgV : Finset V)} := by
    simp only [Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ, imgV,
      card_image_of_injective _ hg₀_inj]
    exact Nat.sub_le_sub_right hcard #A
  obtain ⟨g₁⟩ := Function.Embedding.nonempty_of_card_le hcard_coe
  let g : U → V := fun u ↦
    if hu : u ∈ A then g₀ ⟨u, hu⟩ else (g₁ ⟨u, mem_sdiff.mpr ⟨mem_univ u, hu⟩⟩).1
  refine ⟨⟨⟨g, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩
  · have hadj := f.map_adj hxy
    cases hx : f x with
    | inr _ => rw [hx] at hadj; cases hy : f y <;> rw [hy] at hadj <;> simp at hadj
    | inl vx => cases hy : f y with
      | inr _ => rw [hx, hy] at hadj; simp at hadj
      | inl vy =>
        have hxA : x ∈ A := (hmemA x).mpr ⟨vx, hx⟩; have hyA : y ∈ A := (hmemA y).mpr ⟨vy, hy⟩
        rw [hg₀_spec ⟨x, hxA⟩, hg₀_spec ⟨y, hyA⟩, sum_adj_inl] at hadj
        simpa only [g, hxA, hyA, ↓reduceDIte] using hadj
  · change g x = g y at hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp only [g, hx, hy, ↓reduceDIte] at hxy
    · exact congrArg Subtype.val (hg₀_inj hxy)
    · exact False.elim ((mem_sdiff.mp (g₁ ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).2).2
        (hxy ▸ mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩))
    · exact False.elim ((mem_sdiff.mp (g₁ ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).2).2
        (hxy.symm ▸ mem_image.mpr ⟨⟨y, hy⟩, mem_univ _, rfl⟩))
    · exact congrArg Subtype.val (g₁.injective (Subtype.ext hxy))

/-- Edge count is unchanged when taking disjoint union with `⊥ : SimpleGraph W`. -/
theorem card_edgeFinset_sum_bot (H : SimpleGraph V) [Fintype H.edgeSet]
    [Fintype (H ⊕g (⊥ : SimpleGraph W)).edgeSet] :
    #(H ⊕g (⊥ : SimpleGraph W)).edgeFinset = #H.edgeFinset := by
  rw [← (H ⊕g (⊥ : SimpleGraph W)).card_edgeSet, ← H.card_edgeSet,
    Fintype.card_congr edgeSetSumEquiv, Fintype.card_sum]; simp

private def copySupEdgeSumBot {H : SimpleGraph V} {φ : V → V ⊕ W} (hinj : Injective φ)
    (hnoniso : ∀ v : V, ¬ H.IsIsolated v → φ v = .inl v) (a b : V) :
    (H ⊔ edge a b).Copy ((H ⊕g (⊥ : SimpleGraph W)) ⊔ edge (φ a) (φ b)) :=
  ⟨⟨φ, fun {p q} hpq ↦ by
    rcases sup_edge_adj_iff.mp hpq with hHpq | ⟨hpq_ne, heq⟩
    · rw [hnoniso p (fun h ↦ h q hHpq), hnoniso q (fun h ↦ h p hHpq.symm)]
      exact sup_edge_adj_iff.mpr (.inl (sum_adj_inl.mpr hHpq))
    · exact sup_edge_adj_iff.mpr (.inr ⟨hinj.ne hpq_ne,
        (Sym2.map_mk φ p q).symm.trans
          ((congrArg (Sym2.map φ) heq).trans (Sym2.map_mk φ a b))⟩)⟩, hinj⟩

/-- If a finite `K`-saturated host `H` has two distinct isolated vertices, adjoining arbitrarily
many isolated vertices (`H ⊕g (⊥ : SimpleGraph W)`) preserves `K`-saturation. -/
theorem IsSaturated.sum_bot_of_exists_two_isIsolated [Finite U] [Finite V] {K : SimpleGraph U}
    {H : SimpleGraph V} (hSat : H.IsSaturated K) {v₁ v₂ : V} (hne : v₁ ≠ v₂)
    (hv₁ : H.IsIsolated v₁) (hv₂ : H.IsIsolated v₂) :
    (H ⊕g (⊥ : SimpleGraph W)).IsSaturated K := by
  classical
  have := Fintype.ofFinite U; have := Fintype.ofFinite V
  have hcopy₀ : K ⊑ H ⊔ edge v₁ v₂ := hSat.isContained_sup_edge hne (hv₁ v₂)
  have hcard : Fintype.card U ≤ Fintype.card V :=
    let ⟨f⟩ := hcopy₀; Fintype.card_le_of_embedding f.toEmbedding
  refine isSaturated_iff_free_and_forall_isContained.mpr
    ⟨fun h ↦ hSat.1 ((isContained_sum_bot_iff hcard).mp h), fun x y hxy hnot ↦ ?_⟩
  have hswap : ∀ {z : V}, H.IsIsolated z → ∀ (w : W) {a : V}, a ≠ z →
      K ⊑ (H ⊕g (⊥ : SimpleGraph W)) ⊔ edge (.inl a) (.inr w) := fun {z} hz w {a} haz ↦ by
    let φ : V → V ⊕ W := fun v ↦ if v = z then .inr w else .inl v
    have hc := copySupEdgeSumBot (H := H) (φ := φ)
      (fun p q h ↦ by dsimp [φ] at h; split_ifs at h <;> simp_all)
      (fun v hv ↦ by
        dsimp [φ]; split_ifs with e
        · exact False.elim (hv (e ▸ hz))
        · rfl) a z
    simpa only [φ, haz, ↓reduceIte] using
      (hSat.isContained_sup_edge haz (fun h ↦ hz a h.symm)).trans ⟨hc⟩
  cases x with
  | inl a => cases y with
    | inl b =>
      exact (hSat.isContained_sup_edge (fun e ↦ hxy (congrArg Sum.inl e))
        (fun hadj ↦ hnot (sum_adj_inl.mpr hadj))).trans
        ⟨copySupEdgeSumBot Sum.inl_injective (fun _ _ ↦ rfl) a b⟩
    | inr w => exact if h : a = v₂ then hswap hv₁ w (h ▸ hne.symm) else hswap hv₂ w h
  | inr w => cases y with
    | inl b =>
      rw [edge_comm]; exact if h : b = v₂ then hswap hv₁ w (h ▸ hne.symm) else hswap hv₂ w h
    | inr w₂ =>
      have hw : w ≠ w₂ := fun e ↦ hxy (congrArg Sum.inr e)
      let ψ : V → V ⊕ W := fun v ↦ if v = v₁ then .inr w else if v = v₂ then .inr w₂ else .inl v
      have hc := copySupEdgeSumBot (H := H) (φ := ψ)
        (fun p q h ↦ by dsimp [ψ] at h; split_ifs at h <;> simp_all)
        (fun v hv ↦ by
          dsimp [ψ]; split_ifs with e1 e2
          · exact False.elim (hv (e1 ▸ hv₁))
          · exact False.elim (hv (e2 ▸ hv₂))
          · rfl) v₁ v₂
      simpa only [ψ, hne.symm, ↓reduceIte] using hcopy₀.trans ⟨hc⟩

/-- When `G ≠ ⊥` on a finite type `U`, `simpleSat n G = O(1)` iff some `n₀` admits a `G`-saturated
host on `Fin n₀` with at least two distinct isolated vertices. -/
theorem isBigO_one_simpleSat_iff_exists_two_isIsolated [Finite U] {G : SimpleGraph U}
    (hG : G ≠ ⊥) :
    (fun n : ℕ ↦ (simpleSat n G : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ↔
      ∃ (n₀ : ℕ) (H : SimpleGraph (Fin n₀)),
        H.IsSaturated G ∧ ∃ v₁ v₂ : Fin n₀, v₁ ≠ v₂ ∧ H.IsIsolated v₁ ∧ H.IsIsolated v₂ := by
  classical
  rw [isBigO_const_one_nat_iff]
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hC
    let n₀ := max N (2 * C + 2)
    have hsat_le : simpleSat n₀ G ≤ C := hN n₀ (le_max_left _ _)
    obtain ⟨H, _, hsat, hcard⟩ :=
      exists_isSaturated_card_edgeFinset_eq (n := n₀) (simpleSatSet_nonempty_of_ne_bot hG)
    let iso : Finset (Fin n₀) := univ.filter fun v ↦ H.IsIsolated v
    let noniso : Finset (Fin n₀) := univ.filter fun v ↦ ¬ H.IsIsolated v
    have hnoniso_le : #noniso ≤ 2 * #H.edgeFinset := by convert card_filter_not_isIsolated_le H
    have huniv : #iso + #noniso = n₀ := by
      simpa [iso, noniso] using card_filter_add_card_filter_not
        (s := (univ : Finset (Fin n₀))) (p := fun v ↦ H.IsIsolated v)
    have hn0 : 2 * C + 2 ≤ n₀ := le_max_right _ _
    obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := one_lt_card.mp (by omega : 1 < #iso)
    exact ⟨n₀, H, hsat, v₁, v₂, hne, (mem_filter.mp hv₁).2, (mem_filter.mp hv₂).2⟩
  · rintro ⟨n₀, H, hsat, v₁, v₂, hne, hv₁, hv₂⟩
    refine ⟨#H.edgeFinset, eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩⟩
    have hsat' := hsat.sum_bot_of_exists_two_isIsolated (W := Fin (n - n₀)) hne hv₁ hv₂
    have hcard : Fintype.card (Fin n₀ ⊕ Fin (n - n₀)) = n := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    exact (simpleSat_le_of_isSaturated_of_card_eq hsat' hcard).trans_eq (card_edgeFinset_sum_bot H)

/-- If `G` has no isolated edge, every finite `G`-semisaturated graph `H` has at most one isolated
vertex and satisfies `Fintype.card V / 2 ≤ #H.edgeFinset`. -/
theorem half_le_card_edgeFinset_of_isSemisaturated_of_noIsolatedEdges
    [Fintype V] {G : SimpleGraph U} {H : SimpleGraph V} [Fintype H.edgeSet]
    (hno : G.NoIsolatedEdges) (hsemi : G.IsSemisaturated H) :
    Fintype.card V / 2 ≤ #H.edgeFinset := by
  refine half_le_card_edgeFinset_of_atMostOne_isIsolated fun v₁ v₂ hv₁ hv₂ ↦ by_contra fun hne ↦ ?_
  obtain ⟨f, x, y, hxy, heq⟩ := hsemi hne (hv₁ v₂)
  have hf_iso : H.IsIsolated (f x) ∧ H.IsIsolated (f y) := by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hv₁, hv₂]
  have hnot_adj : ∀ z : U, H.IsIsolated (f z) → ∀ w : U, w ≠ x → w ≠ y → ¬ G.Adj z w :=
    fun z hfz w hwx hwy hzw ↦ (sup_edge_adj_iff.mp (f.map_adj hzw)).elim (hfz (f w))
      fun ⟨_, heqw⟩ ↦ (Sym2.eq_iff.mp (heqw.trans heq.symm)).elim
        (fun ⟨_, h2⟩ ↦ hwy (f.injective h2)) (fun ⟨_, h2⟩ ↦ hwx (f.injective h2))
  exact hno (by simpa using hxy) (isIsolatedEdge_mk_iff.mpr ⟨hxy,
    fun w hxw ↦ by_contra fun hwy ↦ hnot_adj x hf_iso.1 w (G.ne_of_adj hxw).symm hwy hxw,
    fun w hyw ↦ by_contra fun hwx ↦ hnot_adj y hf_iso.2 w hwx (G.ne_of_adj hyw).symm hyw⟩)

/-- If `G` has no isolated edge, then `n / 2 ≤ simpleSsat n G` for all `n : ℕ`. -/
theorem half_le_simpleSsat_of_noIsolatedEdges {G : SimpleGraph U}
    (hno : G.NoIsolatedEdges) (n : ℕ) : n / 2 ≤ simpleSsat n G := by
  obtain ⟨H, _, hsemi, hcard⟩ := exists_isSemisaturated_card_edgeFinset_eq n G
  simpa [← hcard] using
    half_le_card_edgeFinset_of_isSemisaturated_of_noIsolatedEdges hno hsemi

/-- If `G ≠ ⊥` has no isolated edge, then `n / 2 ≤ simpleSat n G` for all `n : ℕ`. -/
theorem half_le_simpleSat_of_noIsolatedEdges {G : SimpleGraph U} (hG : G ≠ ⊥)
    (hno : G.NoIsolatedEdges) (n : ℕ) : n / 2 ≤ simpleSat n G :=
  (half_le_simpleSsat_of_noIsolatedEdges hno n).trans
    (simpleSsat_le_simpleSat_of_ne_bot hG)

/-- If `G ≠ ⊥` on a finite vertex type `U`, then `G.indepNum < Fintype.card U`. -/
theorem indepNum_lt_card_of_ne_bot [Fintype U] {G : SimpleGraph U} (hG : G ≠ ⊥) :
    G.indepNum < Fintype.card U := by
  classical
  obtain ⟨e, he⟩ := edgeSet_nonempty.mpr hG
  induction e using Sym2.ind with | _ a b =>
  rw [mem_edgeSet] at he
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨z, hz⟩ : ∃ z : U, z ∉ s :=
    if ha : a ∈ s then ⟨b, fun hb ↦ hs.isIndepSet ha hb he.ne he⟩ else ⟨a, ha⟩
  simpa [hs.card_eq] using card_lt_card ⟨subset_univ s, fun h ↦ hz (h (mem_univ z))⟩

/-- Every vertex `x` outside a maximum independent set `I` of `G` has at least one neighbor in
`I`. -/
theorem one_le_card_neighborFinset_inter_of_isMaximumIndepSet [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {I : Finset U} (hI : G.IsMaximumIndepSet I)
    {x : U} (hx : x ∉ I) : 1 ≤ #(G.neighborFinset x ∩ I) := by
  by_contra hzero
  have hempty : G.neighborFinset x ∩ I = ∅ := card_eq_zero.mp (by omega)
  have hindep : G.IsIndepSet ((insert x I : Finset U) : Set U) := by
    intro p hp q hq hpq hadj
    rcases mem_insert.mp (mem_coe.mp hp) with rfl | hpI <;>
      rcases mem_insert.mp (mem_coe.mp hq) with rfl | hqI
    · exact hpq rfl
    · exact notMem_empty _ (hempty ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hqI⟩)
    · exact notMem_empty _ (hempty ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hpI⟩)
    · exact hI.isIndepSet hpI hqI hpq hadj
  have hle := hI.maximum (insert x I) hindep
  rw [card_insert_of_notMem hx] at hle; omega

private lemma card_filter_val_lt {n u : ℕ} (hu : u ≤ n) :
    #(univ.filter fun v : Fin n ↦ v.1 < u) = u := by
  have heq : (univ.filter fun v : Fin n ↦ v.1 < u) = univ.map (Fin.castLEEmb hu) := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.ext_iff, Fin.coe_castLEEmb]
    exact ⟨fun hv ↦ ⟨⟨v.1, hv⟩, rfl⟩, fun ⟨w, hw⟩ ↦ hw ▸ w.isLt⟩
  rw [heq, card_map, card_fin]

private lemma card_filter_val_ge {n u : ℕ} (hu : u ≤ n) :
    #(univ.filter fun v : Fin n ↦ u ≤ v.1) = n - u := by
  have hBA := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := (·.1 < u))
  have hBeq : (univ.filter fun v : Fin n ↦ u ≤ v.1) = univ.filter fun v : Fin n ↦ ¬ v.1 < u := by
    ext v; simp [not_lt]
  rw [← hBeq, card_filter_val_lt hu, card_fin] at hBA; omega

private lemma card_neighborFinset_inter_le_of_free [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {I : Finset U} (hI : G.IsMaximumIndepSet I)
    {x : U} (hx : x ∉ I) {n u : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hfree : G.Free H) (hle : ∀ a b : Fin n, a ≠ b → (a.1 < u ∨ b.1 < u) → H.Adj a b)
    (hu : Fintype.card U - #I - 1 = u) (hn : Fintype.card U ≤ n) (hu_le : u ≤ n)
    {b : Fin n} (hb : u ≤ b.1) :
    #(H.neighborFinset b ∩ univ.filter fun v : Fin n ↦ u ≤ v.1) ≤
      #(G.neighborFinset x ∩ I) - 1 := by
  set d := #(G.neighborFinset x ∩ I)
  set A : Finset (Fin n) := univ.filter fun v ↦ v.1 < u
  set B : Finset (Fin n) := univ.filter fun v ↦ u ≤ v.1
  by_contra hbig
  obtain ⟨D, hDsub, hDcard⟩ :=
    exists_subset_card_eq (show d ≤ #(H.neighborFinset b ∩ B) by omega)
  have hAcard : #A = u := card_filter_val_lt hu_le
  have hBcard : #B = n - u := card_filter_val_ge hu_le
  let U₁ : Finset U := univ \ insert x I
  let U₂ : Finset U := G.neighborFinset x ∩ I
  let U₃ : Finset U := I \ G.neighborFinset x
  have hU₁A : Fintype.card U₁ = Fintype.card A := by
    rw [Fintype.card_coe, Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ,
      card_insert_of_notMem hx, hAcard]; omega
  have hU₂D : Fintype.card U₂ = Fintype.card D := by
    rw [Fintype.card_coe, Fintype.card_coe, hDcard]
  have hb_notMem_D : b ∉ D := fun hbD ↦
    H.loopless.irrefl b ((H.mem_neighborFinset _ _).mp (mem_inter.mp (hDsub hbD)).1)
  have hbB : b ∈ B := mem_filter.mpr ⟨mem_univ _, hb⟩
  have hU₃_le : Fintype.card U₃ ≤ Fintype.card {v : Fin n // v ∈ B \ insert b D} := by
    have hsubB : insert b D ⊆ B := insert_subset hbB (hDsub.trans inter_subset_right)
    have hdI : d ≤ #I := card_le_card inter_subset_right
    have hIx : #I + 1 ≤ Fintype.card U := by
      simpa [card_insert_of_notMem hx] using card_le_univ (insert x I)
    rw [Fintype.card_coe, Fintype.card_coe, card_sdiff_of_subset hsubB,
      card_insert_of_notMem hb_notMem_D, card_sdiff, hBcard, hDcard]; omega
  let φ₁ := Fintype.equivOfCardEq hU₁A
  let φ₂ := Fintype.equivOfCardEq hU₂D
  obtain ⟨φ₃⟩ := Function.Embedding.nonempty_of_card_le hU₃_le
  let φ : U → Fin n := fun y ↦
    if h₁ : y ∈ U₁ then (φ₁ ⟨y, h₁⟩).1 else if h₂ : y ∈ U₂ then (φ₂ ⟨y, h₂⟩).1
    else if h₃ : y ∈ U₃ then (φ₃ ⟨y, h₃⟩).1 else b
  let tagU : U → Fin 4 := fun y ↦
    if y ∈ U₁ then 0 else if y ∈ U₂ then 1 else if y ∈ U₃ then 2 else 3
  let tagV : Fin n → Fin 4 := fun v ↦
    if v ∈ A then 0 else if v ∈ D then 1 else if v = b then 3 else 2
  have hnotA_of_B : ∀ {v : Fin n}, v ∈ B → v ∉ A := fun hvB hvA ↦ by
    have := (mem_filter.mp hvB).2; have := (mem_filter.mp hvA).2; omega
  have htag : ∀ y : U, tagV (φ y) = tagU y := fun y ↦ by
    by_cases h1 : y ∈ U₁
    · simp [φ, tagU, tagV, h1, (φ₁ ⟨y, h1⟩).2]
    · by_cases h2 : y ∈ U₂
      · have hvD := (φ₂ ⟨y, h2⟩).2
        simp [φ, tagU, tagV, h1, h2, hvD, hnotA_of_B (mem_inter.mp (hDsub hvD)).2]
      · by_cases h3 : y ∈ U₃
        · obtain ⟨hvB, hvnbD⟩ := mem_sdiff.mp (φ₃ ⟨y, h3⟩).2
          have hvD : (φ₃ ⟨y, h3⟩).1 ∉ D := fun h ↦ hvnbD (mem_insert_of_mem h)
          have hvb : (φ₃ ⟨y, h3⟩).1 ≠ b := fun h ↦ hvnbD (by rw [h]; exact mem_insert_self _ _)
          simp [φ, tagU, tagV, h1, h2, h3, hnotA_of_B hvB, hvD, hvb]
        · simp [φ, tagU, tagV, h1, h2, h3, hnotA_of_B hbB, hb_notMem_D]
  have hyx_of_none : ∀ {y : U}, y ∉ U₁ → y ∉ U₂ → y ∉ U₃ → y = x := fun {y} h1 h2 h3 ↦ by
    by_contra hyx
    have hyI : y ∈ I := by_contra fun hyI ↦
      h1 (mem_sdiff.mpr ⟨mem_univ _, fun h ↦ (mem_insert.mp h).elim hyx hyI⟩)
    exact h3 (mem_sdiff.mpr ⟨hyI, fun hyn ↦ h2 (mem_inter.mpr ⟨hyn, hyI⟩)⟩)
  have hφ_inj : Injective φ := fun y₁ y₂ heq ↦ by
    have ht : tagU y₁ = tagU y₂ := by rw [← htag y₁, ← htag y₂, heq]
    by_cases h11 : y₁ ∈ U₁ <;> by_cases h21 : y₂ ∈ U₁
    · simpa [φ, h11, h21] using heq
    · by_cases h22 : y₂ ∈ U₂ <;> by_cases h23 : y₂ ∈ U₃ <;> simp [tagU, h11, h21, h22, h23] at ht
    · by_cases h12 : y₁ ∈ U₂ <;> by_cases h13 : y₁ ∈ U₃ <;> simp [tagU, h11, h21, h12, h13] at ht
    · by_cases h12 : y₁ ∈ U₂ <;> by_cases h22 : y₂ ∈ U₂
      · simpa [φ, h11, h21, h12, h22] using heq
      · by_cases h23 : y₂ ∈ U₃ <;> simp [tagU, h11, h21, h12, h22, h23] at ht
      · by_cases h13 : y₁ ∈ U₃ <;> simp [tagU, h11, h21, h12, h22, h13] at ht
      · by_cases h13 : y₁ ∈ U₃ <;> by_cases h23 : y₂ ∈ U₃
        · simpa [φ, h11, h21, h12, h22, h13, h23] using heq
        · simp [tagU, h11, h21, h12, h22, h13, h23] at ht
        · simp [tagU, h11, h21, h12, h22, h13, h23] at ht
        · rw [hyx_of_none h11 h12 h13, hyx_of_none h21 h22 h23]
  refine hfree ⟨⟨⟨φ, fun {p q} hpq ↦ ?_⟩, hφ_inj⟩⟩
  have hne : φ p ≠ φ q := hφ_inj.ne hpq.ne
  by_cases hp1 : p ∈ U₁
  · exact hle _ _ hne (.inl (by simpa [φ, hp1] using (mem_filter.mp (φ₁ ⟨p, hp1⟩).2).2))
  · by_cases hq1 : q ∈ U₁
    · exact hle _ _ hne (.inr (by simpa [φ, hq1] using (mem_filter.mp (φ₁ ⟨q, hq1⟩).2).2))
    · have hpIx : p ∈ insert x I := by_contra fun h ↦ hp1 (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      have hqIx : q ∈ insert x I := by_contra fun h ↦ hq1 (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      have hφx : φ x = b := by
        simp [φ, show x ∉ U₁ from fun h ↦ (mem_sdiff.mp h).2 (mem_insert_self _ _),
          show x ∉ U₂ from fun h ↦ hx (mem_inter.mp h).2,
          show x ∉ U₃ from fun h ↦ hx (mem_sdiff.mp h).1]
      rcases mem_insert.mp hpIx with rfl | hpI <;> rcases mem_insert.mp hqIx with rfl | hqI
      · exact False.elim (hpq.ne rfl)
      · have hqx : q ∈ U₂ := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpq, hqI⟩
        have hqD : φ q ∈ D := by simp [φ, hq1, hqx]
        rw [hφx]; exact (H.mem_neighborFinset _ _).mp (mem_inter.mp (hDsub hqD)).1
      · have hpx : p ∈ U₂ := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpq.symm, hpI⟩
        have hpD : φ p ∈ D := by simp [φ, hp1, hpx]
        rw [hφx]; exact ((H.mem_neighborFinset _ _).mp (mem_inter.mp (hDsub hpD)).1).symm
      · exact False.elim (hI.isIndepSet hpI hqI hpq.ne hpq)

/-- Kászonyi–Tuza linear upper bound in terms of a maximum independent set `I` of `G` and a vertex
`x ∉ I`: with `u = Fintype.card U - #I - 1` and `d = #(G.neighborFinset x ∩ I)`, one has
`2 * simpleSat n G ≤ (2 * u + d - 1) * n - u * (u + d)` for all `n ≥ Fintype.card U`. -/
theorem two_mul_simpleSat_le_of_isMaximumIndepSet [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {I : Finset U} (hI : G.IsMaximumIndepSet I)
    {x : U} (hx : x ∉ I) {n : ℕ} (hn : Fintype.card U ≤ n) :
    let u := Fintype.card U - #I - 1
    let d := #(G.neighborFinset x ∩ I)
    2 * simpleSat n G ≤ (2 * u + d - 1) * n - u * (u + d) := by
  classical
  intro u d
  have hd1 : 1 ≤ d := one_le_card_neighborFinset_inter_of_isMaximumIndepSet hI hx
  have hIx : #I + 1 ≤ Fintype.card U := by
    simpa [card_insert_of_notMem hx] using card_le_univ (insert x I)
  have hu_le : u ≤ n := by omega
  let H₀ : SimpleGraph (Fin n) :=
    { Adj a b := a ≠ b ∧ (a.1 < u ∨ b.1 < u)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let A : Finset (Fin n) := univ.filter fun v ↦ v.1 < u
  let B : Finset (Fin n) := univ.filter fun v ↦ u ≤ v.1
  have hAcard : #A = u := card_filter_val_lt hu_le
  have hBcard : #B = n - u := card_filter_val_ge hu_le
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
    have := (mem_filter.mp hvA).2; have := (mem_filter.mp hvB).2; omega
  have hAB_union : A ∪ B = univ := by
    ext v; dsimp only [A, B]; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact lt_or_ge v.1 u
  have hfree₀ : G.Free H₀ := fun ⟨f⟩ ↦ by
    let J : Finset U := univ.filter fun y ↦ u ≤ (f y).1
    have hJ_indep : G.IsIndepSet J := fun p hp q hq _ hadj ↦ by
      have hpB := (mem_filter.mp (mem_coe.mp hp)).2; have hqB := (mem_filter.mp (mem_coe.mp hq)).2
      rcases (f.map_adj hadj).2 with hlt | hlt <;> omega
    have hJ_le : #J ≤ #I := hI.maximum J hJ_indep
    let Jc : Finset U := univ.filter fun y ↦ ¬ u ≤ (f y).1
    have hJc_sub : Jc.map f.toEmbedding ⊆ A := fun v hv ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
      exact mem_filter.mpr ⟨mem_univ _, Nat.lt_of_not_le (mem_filter.mp hy).2⟩
    have hJc_le : #Jc ≤ u := by simpa [hAcard] using card_le_card hJc_sub
    have hsumJ : #J + #Jc = Fintype.card U := by
      simpa [J, Jc] using card_filter_add_card_filter_not
        (s := (univ : Finset U)) (p := fun y ↦ u ≤ (f y).1)
    omega
  obtain ⟨H, hle₀, hsat⟩ := exists_isSaturated_ge hfree₀
  have hdegA : ∀ a ∈ A, H.degree a ≤ n - 1 := fun a _ ↦ by
    have := H.degree_lt_card_verts a; rw [Fintype.card_fin] at this; omega
  have hdegB : ∀ b ∈ B, H.degree b ≤ u + d - 1 := fun b hbB ↦ by
    have hnb : #(H.neighborFinset b ∩ B) ≤ d - 1 := by
      convert card_neighborFinset_inter_le_of_free hI hx hsat.1
        (fun p q hpq hlt ↦ hle₀ ⟨hpq, hlt⟩) rfl hn hu_le (mem_filter.mp hbB).2
    have hcov : H.neighborFinset b ⊆ A ∪ (H.neighborFinset b ∩ B) := fun v hv ↦
      (mem_union.mp (hAB_union ▸ mem_univ v)).elim (mem_union_left _)
        fun hvB ↦ mem_union_right _ (mem_inter.mpr ⟨hv, hvB⟩)
    calc H.degree b = #(H.neighborFinset b) := (H.card_neighborFinset_eq_degree b).symm
      _ ≤ #(A ∪ (H.neighborFinset b ∩ B)) := card_le_card hcov
      _ ≤ #A + #(H.neighborFinset b ∩ B) := card_union_le _ _
      _ ≤ u + d - 1 := by omega
  have h2edges : 2 * #H.edgeFinset ≤ u * (n - 1) + (n - u) * (u + d - 1) := by
    calc 2 * #H.edgeFinset = ∑ v : Fin n, H.degree v := H.sum_degrees_eq_twice_card_edges.symm
      _ = ∑ v ∈ A ∪ B, H.degree v := by rw [hAB_union]
      _ = (∑ a ∈ A, H.degree a) + ∑ b ∈ B, H.degree b := sum_union hAB_disj
      _ ≤ (∑ _ ∈ A, (n - 1)) + ∑ _ ∈ B, (u + d - 1) :=
          Nat.add_le_add (sum_le_sum hdegA) (sum_le_sum hdegB)
      _ = u * (n - 1) + (n - u) * (u + d - 1) := by simp [hAcard, hBcard]
  have hrhs : u * (n - 1) + (n - u) * (u + d - 1) = (2 * u + d - 1) * n - u * (u + d) := by
    have hn1 : 1 ≤ n := by omega
    have hud1 : 1 ≤ u + d := by omega
    have h2ud1 : 1 ≤ 2 * u + d := by omega
    have hmul_le : u * (u + d) ≤ (2 * u + d - 1) * n := by
      rcases Nat.eq_zero_or_pos u with hu0 | _
      · simp [hu0]
      · exact (Nat.mul_le_mul hu_le (by omega : u + d ≤ 2 * u + d - 1)).trans_eq (Nat.mul_comm _ _)
    zify [hn1, hu_le, hud1, h2ud1, hmul_le]; ring
  have hsat_le : simpleSat n G ≤ #H.edgeFinset := simpleSat_le_of_isSaturated hsat
  omega

/-- Universal linear upper bound: if `G ≠ ⊥` on a finite vertex type `U`, then
`simpleSat n G ≤ (Fintype.card U - 1) * n` for every `n : ℕ`. -/
theorem simpleSat_le_pred_mul [Fintype U] {G : SimpleGraph U} (hG : G ≠ ⊥) (n : ℕ) :
    simpleSat n G ≤ (Fintype.card U - 1) * n := by
  classical
  by_cases hn : Fintype.card U ≤ n
  · obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
    have hIlt : #I < Fintype.card U :=
      (G.maximumIndepSet_card_eq_indepNum I hI).trans_lt (indepNum_lt_card_of_ne_bot hG)
    obtain ⟨x, hx⟩ : ∃ x : U, x ∉ I := by
      by_contra hall; push Not at hall
      have := card_le_card (fun x _ ↦ hall x : univ ⊆ I); rw [card_univ] at this; omega
    have h2 := two_mul_simpleSat_le_of_isMaximumIndepSet hI hx hn
    set u := Fintype.card U - #I - 1
    set d := #(G.neighborFinset x ∩ I)
    have hdI : d ≤ #I := card_le_card inter_subset_right
    have hfinal : 2 * simpleSat n G ≤ 2 * ((Fintype.card U - 1) * n) :=
      h2.trans <| (Nat.sub_le _ _).trans <|
        (Nat.mul_le_mul_right n (by omega : 2 * u + d - 1 ≤ 2 * (Fintype.card U - 1))).trans_eq
          (Nat.mul_assoc _ _ _)
    exact Nat.le_of_mul_le_mul_left hfinal (by decide : 0 < 2)
  · calc simpleSat n G ≤ n.choose 2 := simpleSat_le_choose_two n G
      _ = n * (n - 1) / 2 := Nat.choose_two_right n
      _ ≤ n * (n - 1) := Nat.div_le_self _ _
      _ ≤ n * (Fintype.card U - 1) := Nat.mul_le_mul_left n (by omega)
      _ = (Fintype.card U - 1) * n := Nat.mul_comm _ _

/-- For every finite simple graph `G`, `simpleSat n G = O(n)`. -/
theorem isBigO_id_simpleSat [Finite U] (G : SimpleGraph U) :
    (fun n : ℕ ↦ (simpleSat n G : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have := Fintype.ofFinite U
  by_cases hG : G = ⊥
  · refine isBigO_iff.mpr ⟨0, eventually_atTop.mpr ⟨Fintype.card U, fun n hn ↦ ?_⟩⟩
    simp [simpleSat_eq_zero_of_eq_bot hG hn]
  · refine isBigO_iff.mpr ⟨(Fintype.card U - 1 : ℕ), Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast simpleSat_le_pred_mul hG n

/-- If `G ≠ ⊥` on a finite vertex type `U` has no isolated edge, then `simpleSat n G = Θ(n)`. -/
theorem isTheta_id_simpleSat_of_noIsolatedEdges [Finite U] {G : SimpleGraph U} (hG : G ≠ ⊥)
    (hno : G.NoIsolatedEdges) :
    (fun n : ℕ ↦ (simpleSat n G : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  ⟨isBigO_id_simpleSat G,
    isBigO_id_of_half_le (Filter.Eventually.of_forall
      (half_le_simpleSat_of_noIsolatedEdges hG hno))⟩

/-- If `G ≠ ⊥` on a finite vertex type `U` and `simpleSat n G` is not `O(1)`, then every
`G`-saturated graph on `Fin n` has at most one isolated vertex, `n / 2 ≤ simpleSat n G` for all
`n`, and `simpleSat n G = Θ(n)`. -/
theorem kaszonyi_tuza_dichotomy_cases [Finite U] {G : SimpleGraph U} (hG : G ≠ ⊥)
    (hnot : ¬ ((fun n : ℕ ↦ (simpleSat n G : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)))) :
    (∀ (n : ℕ) (H : SimpleGraph (Fin n)), H.IsSaturated G →
      ∀ v₁ v₂ : Fin n, H.IsIsolated v₁ → H.IsIsolated v₂ → v₁ = v₂) ∧
      (∀ n : ℕ, n / 2 ≤ simpleSat n G) ∧
      ((fun n : ℕ ↦ (simpleSat n G : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  have hatmost : ∀ (n : ℕ) (H : SimpleGraph (Fin n)), H.IsSaturated G →
      ∀ v₁ v₂ : Fin n, H.IsIsolated v₁ → H.IsIsolated v₂ → v₁ = v₂ :=
    fun n H hsat v₁ v₂ hv₁ hv₂ ↦ by_contra fun hne ↦ hnot <|
      (isBigO_one_simpleSat_iff_exists_two_isIsolated hG).mpr ⟨n, H, hsat, v₁, v₂, hne, hv₁, hv₂⟩
  have hhalf : ∀ n : ℕ, n / 2 ≤ simpleSat n G := fun n ↦ by
    obtain ⟨H, _, hsat, hcard⟩ :=
      exists_isSaturated_card_edgeFinset_eq (simpleSatSet_nonempty_of_ne_bot hG)
    rw [← hcard]
    simpa using half_le_card_edgeFinset_of_atMostOne_isIsolated (hatmost n H hsat)
  exact ⟨hatmost, hhalf, isBigO_id_simpleSat G,
    isBigO_id_of_half_le (Filter.Eventually.of_forall hhalf)⟩

/-- Kászonyi–Tuza saturation dichotomy for nonempty-edge forbidden graphs (`G ≠ ⊥`), with explicit
nonemptiness of `simpleSatSet n G` for every `n : ℕ`: `simpleSat n G` is either `O(1)` or
`Θ(n)`. -/
theorem kaszonyi_tuza_dichotomy_of_ne_bot [Finite U] {G : SimpleGraph U} (hG : G ≠ ⊥) :
    (∀ n : ℕ, (simpleSatSet n G).Nonempty) ∧
      (((fun n : ℕ ↦ (simpleSat n G : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∨
        ((fun n : ℕ ↦ (simpleSat n G : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)))) :=
  ⟨fun _ ↦ simpleSatSet_nonempty_of_ne_bot hG,
    (em _).imp_right fun hO ↦ (kaszonyi_tuza_dichotomy_cases hG hO).2.2⟩

/-- Kászonyi–Tuza saturation dichotomy: for every finite simple graph `G`, `simpleSat n G` is
either `O(1)` or `Θ(n)` as `n → ∞`. -/
theorem kaszonyi_tuza_dichotomy [Finite U] (G : SimpleGraph U) :
    ((fun n : ℕ ↦ (simpleSat n G : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∨
      ((fun n : ℕ ↦ (simpleSat n G : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  by_cases hG : G = ⊥
  · have := Fintype.ofFinite U
    refine .inl (isBigO_const_one_nat_iff.mpr ⟨0, eventually_atTop.mpr ⟨Fintype.card U, ?_⟩⟩)
    intro n hn; simp [simpleSat_eq_zero_of_eq_bot hG hn]
  · exact (kaszonyi_tuza_dichotomy_of_ne_bot hG).2

end IsolatedAndDichotomy

/-! ### 4. Exact and asymptotic benchmark evaluations -/

section Benchmarks

private def topFinTwoCopy {V : Type*} {K : SimpleGraph V} {a b : V} (hab : K.Adj a b) :
    (⊤ : SimpleGraph (Fin 2)).Copy K :=
  ⟨⟨fun i ↦ if i = 0 then a else b, fun {i j} hij ↦ by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact False.elim (hij (hi.trans hj.symm))
    · simpa [hi, hj] using hab
    · simpa [hi, hj] using hab.symm
    · exact False.elim (hij (Fin.ext (by
        have := Fin.val_ne_of_ne hi; have := Fin.val_ne_of_ne hj; omega)))⟩,
    fun i j h ↦ by
      dsimp at h
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · exact hi.trans hj.symm
      · exact False.elim (hab.ne (by simpa [hi, hj] using h))
      · exact False.elim (hab.ne.symm (by simpa [hi, hj] using h))
      · exact Fin.ext (by have := Fin.val_ne_of_ne hi; have := Fin.val_ne_of_ne hj; omega)⟩

private lemma top_fin_two_ne_bot : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ :=
  fun h ↦ absurd (h ▸ (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)) (by simp)

/-- Every edgeless graph is `K₂`-saturated, so `simpleSat n (⊤ : SimpleGraph (Fin 2)) = 0`. -/
@[simp] theorem simpleSat_top_fin_two (n : ℕ) : simpleSat n (⊤ : SimpleGraph (Fin 2)) = 0 := by
  have hsat : (⊥ : SimpleGraph (Fin n)).IsSaturated (⊤ : SimpleGraph (Fin 2)) :=
    isSaturated_iff_free_and_forall_isContained.mpr ⟨free_bot top_fin_two_ne_bot,
      fun _ _ hne _ ↦ ⟨topFinTwoCopy (sup_edge_adj_iff.mpr (.inr ⟨hne, rfl⟩))⟩⟩
  exact Nat.eq_zero_of_le_zero ((simpleSat_le_of_isSaturated hsat).trans_eq (by simp))

/-- `simpleSsat n (⊤ : SimpleGraph (Fin 2)) = 0` for every `n : ℕ`. -/
@[simp] theorem simpleSsat_top_fin_two (n : ℕ) : simpleSsat n (⊤ : SimpleGraph (Fin 2)) = 0 :=
  Nat.eq_zero_of_le_zero
    ((simpleSsat_le_simpleSat_of_ne_bot top_fin_two_ne_bot).trans_eq (simpleSat_top_fin_two n))

/-- Isolated-vertex benchmark: `simpleSat n (K₂ ⊕ K₁) = 0` for all `n ≥ 3`. -/
theorem simpleSat_top_fin_two_sum_bot_unit {n : ℕ} (hn : 3 ≤ n) :
    simpleSat n ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph Unit)) = 0 :=
  (simpleSat_sum_bot_unit (⊤ : SimpleGraph (Fin 2)) (by simp; omega)).trans
    (simpleSat_top_fin_two n)

private lemma pathGraph_three_ne_bot : pathGraph 3 ≠ ⊥ := by
  intro h; have hadj : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  rw [h] at hadj; exact hadj

private def pathGraphThreeCopy {V : Type*} {K : SimpleGraph V} {w a b : V}
    (hwa : K.Adj w a) (hab : K.Adj a b) (hwb : w ≠ b) : (pathGraph 3).Copy K :=
  ⟨⟨fun i ↦ if i.1 = 0 then w else if i.1 = 1 then a else b, fun {i j} hij ↦ by
    rw [pathGraph_adj] at hij
    by_cases hi0 : i.1 = 0 <;> by_cases hi1 : i.1 = 1 <;>
      by_cases hj0 : j.1 = 0 <;> by_cases hj1 : j.1 = 1 <;>
      first | omega | simpa [hi0, hi1, hj0, hj1] using hwa |
        simpa [hi0, hi1, hj0, hj1] using hwa.symm |
        simpa [hi0, hi1, hj0, hj1] using hab | simpa [hi0, hi1, hj0, hj1] using hab.symm⟩,
    fun i j h ↦ by
      dsimp at h
      by_cases hi0 : i.1 = 0 <;> by_cases hi1 : i.1 = 1 <;>
        by_cases hj0 : j.1 = 0 <;> by_cases hj1 : j.1 = 1 <;> simp only [hi0, hi1, hj0, hj1,
          ↓reduceIte] at h
      all_goals first | exact Fin.ext (by omega) | exact False.elim (hwa.ne h) |
        exact False.elim (hwa.ne.symm h) | exact False.elim (hab.ne h) |
        exact False.elim (hab.ne.symm h) | exact False.elim (hwb h) |
        exact False.elim (hwb.symm h)⟩

/-- For the 3-vertex path `pathGraph 3`, `simpleSat n (pathGraph 3) = n / 2` for every `n : ℕ`. -/
theorem simpleSat_pathGraph_three (n : ℕ) : simpleSat n (pathGraph 3) = n / 2 := by
  apply le_antisymm
  · by_cases hn : n < 3
    · have hle := simpleSat_le_choose_two n (pathGraph 3)
      rcases n with _ | _ | _ | n <;> simp at hn hle ⊢ <;> omega
    · classical
      let M : SimpleGraph (Fin n) :=
        { Adj a b := a.1 / 2 = b.1 / 2 ∧ a ≠ b
          symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
          loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
      have hsat : M.IsSaturated (pathGraph 3) := by
        refine isSaturated_iff_free_and_forall_isContained.mpr ⟨fun ⟨f⟩ ↦ ?_, fun u v hne huv ↦ ?_⟩
        · have h01 : M.Adj (f 1) (f 0) := f.map_adj (by simp [pathGraph_adj])
          have h12 : M.Adj (f 1) (f 2) := f.map_adj (by simp [pathGraph_adj])
          have heq : f 0 = f 2 := by
            have := h01.1; have := h12.1
            have := Fin.val_ne_of_ne h01.2; have := Fin.val_ne_of_ne h12.2
            exact Fin.ext (by omega)
          exact absurd (f.injective heq) (by decide)
        · have hdiv_ne : u.1 / 2 ≠ v.1 / 2 := fun h ↦ huv ⟨h, hne⟩
          have embed_from : ∀ {a b : Fin n}, a ≠ b → a.1 / 2 ≠ b.1 / 2 →
              2 * (a.1 / 2) + 1 < n → pathGraph 3 ⊑ M ⊔ edge a b := fun {a b} hab hdiv hbound ↦ by
            let w : Fin n := ⟨if a.1 % 2 = 0 then a.1 + 1 else a.1 - 1, by split_ifs <;> omega⟩
            have hwa_div : w.1 / 2 = a.1 / 2 := by dsimp [w]; split_ifs <;> omega
            have hwa_ne : w ≠ a := fun e ↦ by
              have := congrArg Fin.val e; dsimp [w] at this; split_ifs at this <;> omega
            have hwb_ne : w ≠ b := fun e ↦ hdiv (hwa_div ▸ congrArg (fun z : Fin n ↦ z.1 / 2) e)
            exact ⟨pathGraphThreeCopy (sup_edge_adj_iff.mpr (.inl ⟨hwa_div, hwa_ne⟩))
              (sup_edge_adj_iff.mpr (.inr ⟨hab, rfl⟩)) hwb_ne⟩
          by_cases hu : 2 * (u.1 / 2) + 1 < n
          · exact embed_from hne hdiv_ne hu
          · rw [edge_comm]; exact embed_from hne.symm hdiv_ne.symm (by omega)
      let emb : Fin (n / 2) ↪ Sym2 (Fin n) :=
        { toFun i := s(⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩)
          inj' i j hij := by
            dsimp at hij
            rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              { have := congrArg Fin.val h1; dsimp at this; exact Fin.ext (by omega) } }
      have hedge : M.edgeFinset = univ.map emb := by
        ext e; induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet, mem_map]
        change (a.1 / 2 = b.1 / 2 ∧ a ≠ b) ↔ ∃ (i : Fin (n / 2)), i ∈ univ ∧
          s(⟨2 * i.1, _⟩, ⟨2 * i.1 + 1, _⟩) = s(a, b)
        simp only [mem_univ, true_and, Sym2.eq_iff, Fin.ext_iff]
        refine ⟨fun ⟨hdiv, hab⟩ ↦ ⟨⟨a.1 / 2, by have := Fin.val_ne_of_ne hab; omega⟩, ?_⟩, ?_⟩
        · have := Fin.val_ne_of_ne hab; dsimp; omega
        · rintro ⟨i, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ <;>
            refine ⟨by omega, fun e ↦ ?_⟩ <;> { have := congrArg Fin.val e; omega }
      exact (simpleSat_le_of_isSaturated hsat).trans_eq (by rw [hedge, card_map, card_fin])
  · exact half_le_simpleSat_of_noIsolatedEdges pathGraph_three_ne_bot
      noIsolatedEdges_pathGraph_three n

/-- Asymptotic saturation growth for `pathGraph 3`: `simpleSat n (pathGraph 3) = Θ(n)`. -/
theorem isTheta_id_simpleSat_pathGraph_three :
    (fun n : ℕ ↦ (simpleSat n (pathGraph 3) : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  isTheta_id_simpleSat_of_noIsolatedEdges pathGraph_three_ne_bot
    noIsolatedEdges_pathGraph_three

private lemma two_edge_matching_isContained_iff {V : Type*} {K : SimpleGraph V} :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) ⊑ K ↔
      ∃ a b c d : V, K.Adj a b ∧ K.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  constructor
  · rintro ⟨f⟩
    have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    exact ⟨f (.inl 0), f (.inl 1), f (.inr 0), f (.inr 1),
      f.map_adj (sum_adj_inl.mpr h01), f.map_adj (sum_adj_inr.mpr h01),
      f.injective.ne (by decide), f.injective.ne (by decide),
      f.injective.ne (by decide), f.injective.ne (by decide)⟩
  · rintro ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd⟩
    let c₁ := topFinTwoCopy hab; let c₂ := topFinTwoCopy hcd
    have hdisj : ∀ i j : Fin 2, c₁ i ≠ c₂ j := fun i j ↦ by
      change (if i = 0 then a else b) ≠ (if j = 0 then c else d); split_ifs <;> assumption
    refine ⟨⟨⟨Sum.elim c₁ c₂, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩
    · cases x <;> cases y <;>
        first | exact c₁.map_adj (sum_adj_inl.mp hxy) |
          exact c₂.map_adj (sum_adj_inr.mp hxy) | simp at hxy
    · change Sum.elim c₁ c₂ x = Sum.elim c₁ c₂ y at hxy
      cases x with
      | inl i => cases y with
        | inl j => exact congrArg Sum.inl (c₁.injective hxy)
        | inr j => exact False.elim (hdisj i j hxy)
      | inr i => cases y with
        | inl j => exact False.elim (hdisj j i hxy.symm)
        | inr j => exact congrArg Sum.inr (c₂.injective hxy)

/-- For the two-edge matching $2K_2$, `simpleSat n (K₂ ⊕ K₂) = 3` for all `n ≥ 4`. -/
theorem simpleSat_two_edge_matching {n : ℕ} (hn : 4 ≤ n) :
    simpleSat n ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) = 3 := by
  classical
  let M₂ := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
  have hM₂_ne_bot : M₂ ≠ ⊥ := fun h ↦ by
    have hadj : M₂.Adj (.inl 0) (.inl 1) := sum_adj_inl.mpr (by decide)
    rw [h] at hadj; exact hadj
  apply le_antisymm
  · let T : SimpleGraph (Fin n) :=
      { Adj x y := x.1 < 3 ∧ y.1 < 3 ∧ x ≠ y
        symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.2.2 rfl⟩ }
    have hsat : T.IsSaturated M₂ := by
      refine isSaturated_iff_free_and_forall_isContained.mpr ⟨fun hcont ↦ ?_, fun u v hne huv ↦ ?_⟩
      · obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd⟩ :=
          two_edge_matching_isContained_iff.mp hcont
        have := Fin.val_ne_of_ne hab.2.2; have := Fin.val_ne_of_ne hcd.2.2
        have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne had
        have := Fin.val_ne_of_ne hbc; have := Fin.val_ne_of_ne hbd
        have := hab.1; have := hab.2.1; have := hcd.1; have := hcd.2.1; omega
      · have embed_tri : ∀ {x y : Fin n}, x ≠ y → 3 ≤ y.1 → M₂ ⊑ T ⊔ edge x y :=
          fun {x y} hxy hy3 ↦ by
            let p : Fin n := ⟨if x.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
            let q : Fin n := ⟨if x.1 = 0 ∨ x.1 = 1 then 2 else 1, by split_ifs <;> omega⟩
            have hpq : T.Adj p q := ⟨by dsimp [p]; split_ifs <;> omega,
              by dsimp [q]; split_ifs <;> omega, fun e ↦ by
                have := congrArg Fin.val e; dsimp [p, q] at this; split_ifs at this <;> omega⟩
            have hne_all : p ≠ x ∧ p ≠ y ∧ q ≠ x ∧ q ≠ y := by
              refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩ <;>
                { have := congrArg Fin.val e; dsimp [p, q] at this; split_ifs at this <;> omega }
            exact two_edge_matching_isContained_iff.mpr ⟨p, q, x, y,
              sup_edge_adj_iff.mpr (.inl hpq), sup_edge_adj_iff.mpr (.inr ⟨hxy, rfl⟩),
              hne_all.1, hne_all.2.1, hne_all.2.2.1, hne_all.2.2.2⟩
        by_cases hv3 : 3 ≤ v.1
        · exact embed_tri hne hv3
        · rw [edge_comm]
          exact embed_tri hne.symm (by by_contra hu; exact huv ⟨by omega, by omega, hne⟩)
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    have hedge : T.edgeFinset = {s(v0, v1), s(v0, v2), s(v1, v2)} := by
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, mem_insert, mem_singleton, Sym2.eq_iff,
        Fin.ext_iff, v0, v1, v2, T]; omega
    have hcardT : #T.edgeFinset = 3 := by
      rw [hedge, card_insert_of_notMem (by simp [v0, v1, v2]),
        card_insert_of_notMem (by simp [v0, v1, v2]), card_singleton]
    exact (simpleSat_le_of_isSaturated hsat).trans_eq hcardT
  · rw [le_simpleSat_iff (simpleSatSet_nonempty_of_ne_bot hM₂_ne_bot)]
    intro H _ hsat; by_contra hlt
    have hle2 : #H.edgeFinset ≤ 2 := by omega
    have hcenter_exists : ∃ r : Fin n, ∀ x y : Fin n, H.Adj x y → r = x ∨ r = y := by
      by_cases hex : ∃ a b : Fin n, H.Adj a b
      · obtain ⟨a, b, hab⟩ := hex
        by_cases hall_a : ∀ x y : Fin n, H.Adj x y → a = x ∨ a = y
        · exact ⟨a, hall_a⟩
        · push Not at hall_a; obtain ⟨c, d, hcd, hac, had⟩ := hall_a
          have hbc_or_bd : b = c ∨ b = d := by
            by_contra hnb; push Not at hnb
            exact hsat.1 (two_edge_matching_isContained_iff.mpr ⟨a, b, c, d, hab, hcd,
              hac, had, hnb.1, hnb.2⟩)
          have hneq_edges : s(a, b) ≠ s(c, d) := by simp [hac, had]
          have he₁ : s(a, b) ∈ H.edgeFinset :=
            mem_edgeFinset.mpr (show s(a, b) ∈ H.edgeSet from hab)
          have he₂ : s(c, d) ∈ H.edgeFinset :=
            mem_edgeFinset.mpr (show s(c, d) ∈ H.edgeSet from hcd)
          have hpair_eq : {s(a, b), s(c, d)} = H.edgeFinset :=
            eq_of_subset_of_card_le (insert_subset he₁ (singleton_subset_iff.mpr he₂))
              (by rw [card_pair hneq_edges]; exact hle2)
          refine ⟨b, fun x y hxy ↦ ?_⟩
          have hm : s(x, y) ∈ ({s(a, b), s(c, d)} : Finset (Sym2 (Fin n))) :=
            hpair_eq.symm ▸ mem_edgeFinset.mpr (show s(x, y) ∈ H.edgeSet from hxy)
          rcases mem_insert.mp hm with h1 | h2
          · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          · rcases Sym2.eq_iff.mp (mem_singleton.mp h2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hbc_or_bd
            · exact hbc_or_bd.symm
      · push Not at hex; exact ⟨⟨0, by omega⟩, fun x y hxy ↦ False.elim (hex x y hxy)⟩
    obtain ⟨r, hr⟩ := hcenter_exists
    let C : Finset (Fin n) := insert r (H.neighborFinset r)
    have hdeg_le : #(H.neighborFinset r) ≤ #H.edgeFinset := by
      let emb : {v : Fin n // v ∈ H.neighborFinset r} ↪ {e // e ∈ H.edgeFinset} :=
        { toFun v := ⟨s(r, v.1), mem_edgeFinset.mpr (show s(r, v.1) ∈ H.edgeSet from
            (H.mem_neighborFinset r v.1).mp v.2)⟩
          inj' u v huv := Subtype.ext <|
            (Sym2.eq_iff.mp (Subtype.ext_iff.mp huv)).elim (fun ⟨_, h2⟩ ↦ h2)
              fun ⟨h1, h2⟩ ↦ h2.trans h1 }
      simpa only [Fintype.card_coe] using Fintype.card_le_of_embedding emb
    have hCcard : #C ≤ 3 := (card_insert_le _ _).trans (by omega)
    obtain ⟨w, hw⟩ : ∃ w : Fin n, w ∉ C := by
      by_contra hall; push Not at hall
      have := card_le_card (fun w _ ↦ hall w : (univ : Finset (Fin n)) ⊆ C)
      rw [card_fin] at this; omega
    have hrw_ne : r ≠ w := fun e ↦ hw (e ▸ mem_insert_self _ _)
    have hrw_not : ¬ H.Adj r w := fun hadj ↦
      hw (mem_insert_of_mem ((H.mem_neighborFinset r w).mpr hadj))
    obtain ⟨p₁, q₁, p₂, q₂, h1, h2, hp1p2, hp1q2, hq1p2, hq1q2⟩ :=
      two_edge_matching_isContained_iff.mp (hsat.isContained_sup_edge hrw_ne hrw_not)
    have hcenter : ∀ {x y : Fin n}, (H ⊔ edge r w).Adj x y → r = x ∨ r = y := fun hxy ↦
      (sup_edge_adj_iff.mp hxy).elim (hr _ _) fun ⟨_, heq⟩ ↦
        (Sym2.eq_iff.mp heq).elim (fun ⟨h, _⟩ ↦ .inl h.symm) (fun ⟨_, h⟩ ↦ .inr h.symm)
    rcases hcenter h1 with rfl | rfl <;> rcases hcenter h2 with rfl | rfl
    · exact hp1p2 rfl
    · exact hp1q2 rfl
    · exact hq1p2 rfl
    · exact hq1q2 rfl

/-- Asymptotic saturation growth for $2K_2$: `simpleSat n (K₂ ⊕ K₂) = Θ(1)`. -/
theorem isTheta_one_simpleSat_two_edge_matching :
    (fun n : ℕ ↦ (simpleSat n ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) : ℝ))
      =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine ⟨isBigO_iff.mpr ⟨3, eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩⟩,
    isBigO_iff.mpr ⟨1, eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩⟩⟩
  · simp [simpleSat_two_edge_matching hn]
  · simp [simpleSat_two_edge_matching hn]

end Benchmarks

end SimpleGraph
