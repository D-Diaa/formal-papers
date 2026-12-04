module

public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalStability
public import PaperLib.Combinatorics.SimpleGraph.GraphDecomposition.Basic

import PaperLib.Combinatorics.Hall.Multiplicity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

/-!
# Multicolor Turán Numbers, Nested Compression, and the Color-Critical Conjecture

This module develops multicolor extremal graph theory following Keevash, Saks, Sudakov, and
Verstraëte (2004) on top of the canonical loopless finite-multiplicity multigraph carrier
`PaperLib.SimpleGraph.MultiGraph` (`PaperLib.Combinatorics.SimpleGraph.GraphDecomposition.Basic`):
induced and pulled-back multigraphs, degree into a subset, minimum degree, vertex-cut identity,
support, colorability, chromatic number, $r$-color-criticality, multigraph isomorphism,
symmetric-difference distance, nested simple $k$-colorings and two-color compression, proper
edge-embedding orders via Hall's marriage theorem with multiplicities, uniqueness lifting from
`PaperLib.SimpleGraph.multicolorToMultigraph`, large-$k$ lifting via cyclic color windows,
benchmark bounds, and `PaperLib.SimpleGraph.MulticolorTuranConjecture`.

## Main declarations

- `PaperLib.SimpleGraph.MultiGraph.ne_of_mult_pos`, `PaperLib.SimpleGraph.MultiGraph.induce`,
  `PaperLib.SimpleGraph.MultiGraph.comap`, `PaperLib.SimpleGraph.MultiGraph.degInto`,
  `PaperLib.SimpleGraph.MultiGraph.minDegree`,
  `PaperLib.SimpleGraph.MultiGraph.minDegree_le_degree`,
  `PaperLib.SimpleGraph.MultiGraph.two_mul_edgeCount_eq_sum_degree`,
  `PaperLib.SimpleGraph.MultiGraph.sum_degree_eq_two_mul_induce_edgeCount_add_sum_degInto`
- `PaperLib.SimpleGraph.MultiGraph.support`, `PaperLib.SimpleGraph.MultiGraph.Colorable`,
  `PaperLib.SimpleGraph.MultiGraph.chromaticNumber`,
  `PaperLib.SimpleGraph.MultiGraph.decrementEdge`,
  `PaperLib.SimpleGraph.MultiGraph.IsColorCritical`,
  `PaperLib.SimpleGraph.MultiGraph.isColorCritical_iff_exists_mult_eq_one`,
  `PaperLib.SimpleGraph.MultiGraph.ofSimpleGraph_support`,
  `PaperLib.SimpleGraph.MultiGraph.ofSimpleGraph_isColorCritical_iff`,
  `PaperLib.SimpleGraph.MultiGraph.isColorCritical_ofSimpleGraph_top_fin_three`,
  `PaperLib.SimpleGraph.MultiGraph.Iso`, `PaperLib.SimpleGraph.MultiGraph.symmDiffCard`
- `PaperLib.SimpleGraph.multicolorToMultigraph`, `PaperLib.SimpleGraph.multicolorEdgeCount`,
  `PaperLib.SimpleGraph.IsNestedColoring`, `PaperLib.SimpleGraph.nestedMulticolor`,
  `PaperLib.SimpleGraph.HasMulticoloredCopy`,
  `PaperLib.SimpleGraph.hasMulticoloredCopy_ofSimpleGraph_iff`,
  `PaperLib.SimpleGraph.hasMulticoloredCopy_of_proper_edge_order`,
  `PaperLib.SimpleGraph.hasMulticoloredCopy_iff_exists_proper_edge_order`,
  `PaperLib.SimpleGraph.exists_isNestedColoring_of_not_hasMulticoloredCopy`
- `PaperLib.SimpleGraph.eq_const_of_multicolorToMultigraph_eq`,
  `PaperLib.SimpleGraph.IsCompleteMulticolor`, `PaperLib.SimpleGraph.completeMulticolor`,
  `PaperLib.SimpleGraph.isCompleteMulticolor_of_multicolorToMultigraph_eq`,
  `PaperLib.SimpleGraph.multicolorTuranNumber`, `PaperLib.SimpleGraph.IsMulticolorExtremal`,
  `PaperLib.SimpleGraph.IsTuranMulticolor`,
  `PaperLib.SimpleGraph.exists_iso_const_of_isMulticolorExtremal_of_le`,
  `PaperLib.SimpleGraph.isTuranMulticolor_of_le_colors`,
  `PaperLib.SimpleGraph.criticalColorThreshold`,
  `PaperLib.SimpleGraph.MulticolorTuranConjectureFor`,
  `PaperLib.SimpleGraph.MulticolorTuranConjecture`
-/

public section

open Finset

/-! ### 1. Induced Submultigraphs, Degrees into Subsets, Minimum Degree, and Vertex Cuts -/

namespace PaperLib.SimpleGraph.MultiGraph

open _root_.SimpleGraph

section Basic
variable {V W : Type*}

/-- Positive edge multiplicity implies distinct endpoints. -/
lemma ne_of_mult_pos {G : MultiGraph V} {u v : V} (h : 0 < G.mult s(u, v)) : u ≠ v := by
  rintro rfl; rw [G.mult_diag] at h; exact lt_irrefl 0 h

/-- Induced submultigraph on `S : Set V`. -/
def induce (G : MultiGraph V) (S : Set V) : MultiGraph S where
  mult e := G.mult (e.map Subtype.val)
  loopless v := by simp

@[simp, grind =] lemma induce_mult (G : MultiGraph V) (S : Set V) (e : Sym2 S) :
    (G.induce S).mult e = G.mult (e.map Subtype.val) := by rfl

/-- Pullback of a multigraph along `f : W ↪ V`. -/
def comap (f : W ↪ V) (G : MultiGraph V) : MultiGraph W where
  mult e := G.mult (e.map f)
  loopless w := by simp

@[simp, grind =] lemma comap_mult (f : W ↪ V) (G : MultiGraph V) (e : Sym2 W) :
    (G.comap f).mult e = G.mult (e.map f) := by rfl

/-- Multiplicity-weighted degree of `v` into `T : Finset V`. -/
def degInto (G : MultiGraph V) (T : Finset V) (v : V) : ℕ := ∑ u ∈ T, G.mult s(v, u)

lemma degInto_def (G : MultiGraph V) (T : Finset V) (v : V) :
    G.degInto T v = ∑ u ∈ T, G.mult s(v, u) := by rfl

end Basic

section Finite
variable {V : Type*} [Fintype V]

/-- Minimum degree of a finite multigraph (`0` when `V` is empty). -/
def minDegree (G : MultiGraph V) : ℕ :=
  if h : (univ : Finset V).Nonempty then univ.inf' h G.degree else 0

lemma minDegree_def (G : MultiGraph V) :
    G.minDegree = if h : (univ : Finset V).Nonempty then univ.inf' h G.degree else 0 := by rfl

/-- The minimum degree of `G` is at most the degree of any vertex. -/
theorem minDegree_le_degree (G : MultiGraph V) (v : V) : G.minDegree ≤ G.degree v := by
  rw [minDegree]; split_ifs with hne
  · exact inf'_le G.degree (mem_univ v)
  · exact absurd ⟨v, mem_univ v⟩ hne

/-- Twice the edge count equals the sum of vertex degrees. -/
theorem two_mul_edgeCount_eq_sum_degree (G : MultiGraph V) :
    2 * G.edgeCount = ∑ v : V, G.degree v := G.sum_degree_eq_two_mul_edgeCount.symm

/-- **Multigraph vertex-cut identity**: `∑ v ∈ T, d(v) = 2 * e(G[T]) + ∑ u ∈ Tᶜ, d_T(u)`. -/
theorem sum_degree_eq_two_mul_induce_edgeCount_add_sum_degInto [DecidableEq V] (G : MultiGraph V)
    (T : Finset V) :
    ∑ v ∈ T, G.degree v = 2 * (G.induce (T : Set V)).edgeCount + ∑ u ∈ Tᶜ, G.degInto T u := by
  have hsplit : ∀ v : V, G.degree v = (∑ u ∈ T, G.mult s(v, u)) + ∑ u ∈ Tᶜ, G.mult s(v, u) := by
    intro v; rw [degree_def]; exact (sum_add_sum_compl T fun u ↦ G.mult s(v, u)).symm
  simp_rw [hsplit, sum_add_distrib]; congr 1
  · rw [← (G.induce (T : Set V)).sum_degree_eq_two_mul_edgeCount]
    simp_rw [degree_def, induce_mult, Sym2.map_mk]; rw [← sum_coe_sort T]
    exact sum_congr rfl fun v _ ↦ (sum_coe_sort T fun u ↦ G.mult s((v : V), u)).symm
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ congrArg G.mult Sym2.eq_swap

end Finite

/-! ### 2. Support, Edge Decrement, Color-Criticality, Isomorphisms, and Symmetric Difference -/

section ColorCritical
variable {V : Type*}

/-- Support simple graph of `G`, with `u ~ v` iff `0 < G.mult s(u, v)`. -/
def support (G : MultiGraph V) : SimpleGraph V where
  Adj u v := 0 < G.mult s(u, v)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun v ↦ by simp⟩

@[simp, grind =] lemma support_adj (G : MultiGraph V) {u v : V} :
    G.support.Adj u v ↔ 0 < G.mult s(u, v) := by exact Iff.rfl

@[simp, grind =] lemma mem_edgeSet_support (G : MultiGraph V) {e : Sym2 V} :
    e ∈ G.support.edgeSet ↔ 0 < G.mult e := by induction e using Sym2.ind with | _ _ _ => rfl

/-- `G` is `n`-colorable if `G.support` is `n`-colorable. -/
def Colorable (G : MultiGraph V) (n : ℕ) : Prop := G.support.Colorable n

lemma colorable_def (G : MultiGraph V) (n : ℕ) : G.Colorable n = G.support.Colorable n := by rfl

@[simp, grind =] lemma colorable_iff (G : MultiGraph V) (n : ℕ) :
    G.Colorable n ↔ G.support.Colorable n := by exact Iff.rfl

/-- Chromatic number of `G`, defined as `G.support.chromaticNumber`. -/
noncomputable def chromaticNumber (G : MultiGraph V) : ℕ∞ := G.support.chromaticNumber

lemma chromaticNumber_def (G : MultiGraph V) :
    G.chromaticNumber = G.support.chromaticNumber := by rfl

/-- Multigraph obtained by subtracting `1` from the multiplicity at `p : Sym2 V`. -/
noncomputable def decrementEdge (G : MultiGraph V) (p : Sym2 V) : MultiGraph V where
  mult e := by classical exact if e = p then G.mult e - 1 else G.mult e
  loopless v := by classical split_ifs <;> simp

@[simp, grind =] lemma decrementEdge_mult_self (G : MultiGraph V) (p : Sym2 V) :
    (G.decrementEdge p).mult p = G.mult p - 1 := by classical simp [decrementEdge]

@[simp, grind =] lemma decrementEdge_mult_of_ne (G : MultiGraph V) {e p : Sym2 V} (h : e ≠ p) :
    (G.decrementEdge p).mult e = G.mult e := by classical simp [decrementEdge, h]

private lemma support_decrementEdge_of_two_le {G : MultiGraph V} {p : Sym2 V}
    (hp : 2 ≤ G.mult p) : (G.decrementEdge p).support = G.support := by
  ext u v; by_cases h : s(u, v) = p
  · subst h; simp only [support_adj, decrementEdge_mult_self]; omega
  · simp [h]

private lemma support_decrementEdge_of_le_one {G : MultiGraph V} {p : Sym2 V}
    (hp : G.mult p ≤ 1) : (G.decrementEdge p).support = G.support.deleteEdges {p} := by
  ext u v; rw [deleteEdges_adj, Set.mem_singleton_iff]; by_cases h : s(u, v) = p
  · subst h; simp only [support_adj, decrementEdge_mult_self, not_true_eq_false, and_false,
      iff_false]; omega
  · simp [h]

/-- `G` is `$r$-color-critical` if `χ(G) = r` and decrementing some positive-weight edge gives
chromatic number `r - 1`. -/
def IsColorCritical (G : MultiGraph V) (r : ℕ) : Prop :=
  G.chromaticNumber = (r : ℕ∞) ∧
    ∃ p : Sym2 V, 0 < G.mult p ∧ (G.decrementEdge p).chromaticNumber = ((r - 1 : ℕ) : ℕ∞)

lemma isColorCritical_def (G : MultiGraph V) (r : ℕ) :
    G.IsColorCritical r = (G.chromaticNumber = (r : ℕ∞) ∧
      ∃ p : Sym2 V, 0 < G.mult p ∧ (G.decrementEdge p).chromaticNumber = ((r - 1 : ℕ) : ℕ∞)) := by
  rfl

@[grind =] lemma isColorCritical_iff (G : MultiGraph V) (r : ℕ) :
    G.IsColorCritical r ↔ G.chromaticNumber = (r : ℕ∞) ∧
      ∃ p : Sym2 V, 0 < G.mult p ∧ (G.decrementEdge p).chromaticNumber = ((r - 1 : ℕ) : ℕ∞) := by
  exact Iff.rfl

private lemma colorable_succ_of_deleteEdges_singleton {S : SimpleGraph V} {u v : V} {k : ℕ}
    (hcol : (S.deleteEdges {s(u, v)}).Colorable k) : S.Colorable (k + 1) := by
  classical
  obtain ⟨c⟩ := hcol
  refine ⟨Coloring.mk (fun x ↦ if x = u then Fin.last k else (c x).castSucc) fun {x y} hxy ↦ ?_⟩
  by_cases hx : x = u
  · subst hx; simp only [↓reduceIte, hxy.ne']; exact ((c y).castSucc_lt_last).ne'
  · by_cases hy : y = u
    · subst hy; simp only [hx, ↓reduceIte]; exact ((c x).castSucc_lt_last).ne
    · simp only [hx, hy, ↓reduceIte]; intro hEq; refine c.valid ?_ (Fin.castSucc_inj.mp hEq)
      rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      exact ⟨hxy, by rintro (⟨rfl, -⟩ | ⟨-, rfl⟩) <;> [exact hx rfl; exact hy rfl]⟩

/-- For `2 ≤ r`, `G` is `r`-color-critical iff `χ(G) = r` and some edge `u ≠ v` of multiplicity `1`
leaves an `(r - 1)`-colorable support upon deletion. -/
theorem isColorCritical_iff_exists_mult_eq_one {G : MultiGraph V} {r : ℕ} (hr : 2 ≤ r) :
    G.IsColorCritical r ↔ G.chromaticNumber = (r : ℕ∞) ∧
      ∃ u v : V, u ≠ v ∧ G.mult s(u, v) = 1 ∧
        (G.support.deleteEdges {s(u, v)}).Colorable (r - 1) := by
  constructor
  · rintro ⟨hχ, p, hp_pos, hp_χ⟩; refine ⟨hχ, ?_⟩
    induction p using Sym2.ind with | _ u v =>
    have hw1 : G.mult s(u, v) = 1 := by
      by_contra hne1; have h2 : 2 ≤ G.mult s(u, v) := by omega
      rw [chromaticNumber_def, support_decrementEdge_of_two_le h2, ← chromaticNumber_def, hχ]
        at hp_χ; norm_cast at hp_χ; omega
    refine ⟨u, v, ne_of_mult_pos hp_pos, hw1, ?_⟩
    rw [← chromaticNumber_le_iff_colorable, ← support_decrementEdge_of_le_one (by omega),
      ← chromaticNumber_def, hp_χ]
  · rintro ⟨hχ, u, v, -, hw1, hcol⟩; refine ⟨hχ, s(u, v), by omega, ?_⟩
    rw [chromaticNumber_def, support_decrementEdge_of_le_one (by omega)]
    apply le_antisymm hcol.chromaticNumber_le; by_contra! hlt
    have hcol_sub : (G.support.deleteEdges {s(u, v)}).Colorable (r - 2) := by
      cases h : (G.support.deleteEdges {s(u, v)}).chromaticNumber with
      | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
      | coe m =>
        rw [h] at hlt; norm_cast at hlt
        rw [← chromaticNumber_le_iff_colorable, h]; norm_cast; omega
    have hcol_G : G.support.Colorable (r - 1) := by
      simpa [show r - 2 + 1 = r - 1 by omega] using colorable_succ_of_deleteEdges_singleton hcol_sub
    have hle := hcol_G.chromaticNumber_le; rw [← chromaticNumber_def, hχ] at hle
    norm_cast at hle; omega

end ColorCritical

section IsoAndSymmDiff
variable {V₁ V₂ V₃ : Type*}

/-- Multigraph isomorphism between `G₁` and `G₂`: a vertex bijection preserving multiplicities. -/
structure Iso (G₁ : MultiGraph V₁) (G₂ : MultiGraph V₂) extends V₁ ≃ V₂ where
  /-- Edge multiplicities are preserved along `toEquiv`. -/
  map_mult' : ∀ e : Sym2 V₁, G₂.mult (e.map toEquiv) = G₁.mult e

@[simp, grind =] lemma Iso.map_mult {G₁ : MultiGraph V₁} {G₂ : MultiGraph V₂}
    (φ : G₁.Iso G₂) (e : Sym2 V₁) : G₂.mult (e.map φ.toEquiv) = G₁.mult e := φ.map_mult' e

private def sym2CongrEquiv (σ : V₁ ≃ V₂) : Sym2 V₁ ≃ Sym2 V₂ :=
  ⟨Sym2.map σ, Sym2.map σ.symm, fun e ↦ by simp [Sym2.map_map], fun e ↦ by simp [Sym2.map_map]⟩

/-- Unlabeled symmetric-difference distance `|G₁ △ G₂|` minimizing `ℓ¹` multiplicity discrepancy. -/
noncomputable def symmDiffCard [Fintype V₁] (G₁ : MultiGraph V₁)
    (G₂ : MultiGraph V₂) : ℕ :=
  sInf (Set.range fun σ : V₁ ≃ V₂ ↦
    ∑ e : Sym2 V₁, Int.natAbs ((G₁.mult e : ℤ) - (G₂.mult (e.map σ) : ℤ)))

lemma symmDiffCard_def [Fintype V₁] (G₁ : MultiGraph V₁) (G₂ : MultiGraph V₂) :
    G₁.symmDiffCard G₂ = sInf (Set.range fun σ : V₁ ≃ V₂ ↦
      ∑ e : Sym2 V₁, Int.natAbs ((G₁.mult e : ℤ) - (G₂.mult (e.map σ) : ℤ))) := by rfl

/-- Any concrete vertex bijection `σ : V₁ ≃ V₂` upper-bounds `G₁.symmDiffCard G₂`. -/
theorem symmDiffCard_le_of_equiv [Fintype V₁] (G₁ : MultiGraph V₁)
    (G₂ : MultiGraph V₂) (σ : V₁ ≃ V₂) :
    G₁.symmDiffCard G₂ ≤
      ∑ e : Sym2 V₁, Int.natAbs ((G₁.mult e : ℤ) - (G₂.mult (e.map σ) : ℤ)) :=
  Nat.sInf_le ⟨σ, rfl⟩

@[simp, grind =] theorem symmDiffCard_refl [Fintype V₁] (G : MultiGraph V₁) :
    G.symmDiffCard G = 0 :=
  Nat.eq_zero_of_le_zero ((G.symmDiffCard_le_of_equiv G (Equiv.refl V₁)).trans (by simp))

private lemma symmDiffCost_symm [Fintype V₁] [Fintype V₂] (G₁ : MultiGraph V₁) (G₂ : MultiGraph V₂)
    (σ : V₁ ≃ V₂) :
    (∑ e : Sym2 V₁, Int.natAbs ((G₁.mult e : ℤ) - (G₂.mult (e.map σ) : ℤ))) =
      ∑ e : Sym2 V₂, Int.natAbs ((G₂.mult e : ℤ) - (G₁.mult (e.map σ.symm) : ℤ)) := by
  refine Fintype.sum_equiv (sym2CongrEquiv σ)
    (fun e ↦ Int.natAbs ((G₁.mult e : ℤ) - (G₂.mult (e.map σ) : ℤ)))
    (fun e ↦ Int.natAbs ((G₂.mult e : ℤ) - (G₁.mult (e.map σ.symm) : ℤ))) fun e ↦ ?_
  change Int.natAbs ((G₁.mult e : ℤ) - (G₂.mult (e.map σ) : ℤ)) =
    Int.natAbs ((G₂.mult (e.map σ) : ℤ) - (G₁.mult ((e.map σ).map σ.symm) : ℤ))
  rw [show (e.map σ).map σ.symm = e by simp [Sym2.map_map]]; omega

/-- Symmetry of the multigraph symmetric-difference distance. -/
theorem symmDiffCard_comm [Fintype V₁] [Fintype V₂] (G₁ : MultiGraph V₁) (G₂ : MultiGraph V₂) :
    G₁.symmDiffCard G₂ = G₂.symmDiffCard G₁ := by
  rw [symmDiffCard, symmDiffCard]; congr 1; ext m
  exact ⟨fun ⟨σ, h⟩ ↦ ⟨σ.symm, (symmDiffCost_symm G₁ G₂ σ).symm.trans h⟩,
    fun ⟨τ, h⟩ ↦ ⟨τ.symm, (symmDiffCost_symm G₂ G₁ τ).symm.trans h⟩⟩

/-- Triangle inequality for `symmDiffCard` on vertex sets of equal cardinality. -/
theorem symmDiffCard_triangle [Fintype V₁] [Fintype V₂] [Fintype V₃] (G₁ : MultiGraph V₁)
    (G₂ : MultiGraph V₂) (G₃ : MultiGraph V₃) (h₁₂ : Fintype.card V₁ = Fintype.card V₂)
    (h₂₃ : Fintype.card V₂ = Fintype.card V₃) :
    G₁.symmDiffCard G₃ ≤ G₁.symmDiffCard G₂ + G₂.symmDiffCard G₃ := by
  have : Nonempty (V₁ ≃ V₂) := ⟨Fintype.equivOfCardEq h₁₂⟩
  have : Nonempty (V₂ ≃ V₃) := ⟨Fintype.equivOfCardEq h₂₃⟩
  obtain ⟨σ₁, hσ₁⟩ := Nat.sInf_mem (Set.range_nonempty fun σ : V₁ ≃ V₂ ↦
    ∑ e : Sym2 V₁, Int.natAbs ((G₁.mult e : ℤ) - (G₂.mult (e.map σ) : ℤ)))
  obtain ⟨σ₂, hσ₂⟩ := Nat.sInf_mem (Set.range_nonempty fun σ : V₂ ≃ V₃ ↦
    ∑ e : Sym2 V₂, Int.natAbs ((G₂.mult e : ℤ) - (G₃.mult (e.map σ) : ℤ)))
  change _ = G₁.symmDiffCard G₂ at hσ₁; change _ = G₂.symmDiffCard G₃ at hσ₂; rw [← hσ₁, ← hσ₂]
  have htri : ∀ e : Sym2 V₁,
      Int.natAbs ((G₁.mult e : ℤ) - (G₃.mult (e.map (σ₁.trans σ₂)) : ℤ)) ≤
        Int.natAbs ((G₁.mult e : ℤ) - (G₂.mult (e.map σ₁) : ℤ)) +
          Int.natAbs ((G₂.mult (e.map σ₁) : ℤ) - (G₃.mult ((e.map σ₁).map σ₂) : ℤ)) :=
    fun e ↦ by
      have hcomp : e.map (σ₁.trans σ₂) = (e.map σ₁).map σ₂ := by
        change e.map (σ₂ ∘ σ₁) = (e.map σ₁).map σ₂; rw [Sym2.map_map]
      rw [hcomp]; omega
  refine (G₁.symmDiffCard_le_of_equiv G₃ (σ₁.trans σ₂)).trans
    ((sum_le_sum fun e _ ↦ htri e).trans ?_)
  rw [sum_add_distrib]; refine Nat.add_le_add_left (le_of_eq ?_) _
  exact Fintype.sum_equiv (sym2CongrEquiv σ₁)
    (fun e ↦ Int.natAbs ((G₂.mult (e.map σ₁) : ℤ) - (G₃.mult ((e.map σ₁).map σ₂) : ℤ)))
    (fun e' ↦ Int.natAbs ((G₂.mult e' : ℤ) - (G₃.mult (e'.map σ₂) : ℤ))) fun _ ↦ rfl

private lemma natAbs_sum_le {α : Type*} (s : Finset α) (f : α → ℤ) :
    Int.natAbs (∑ x ∈ s, f x) ≤ ∑ x ∈ s, Int.natAbs (f x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Edge-count difference is bounded by `symmDiffCard` when `|V₁| = |V₂|`. -/
theorem abs_edgeCount_sub_le_symmDiffCard [Fintype V₁] [Fintype V₂] (G₁ : MultiGraph V₁)
    (G₂ : MultiGraph V₂) (hcard : Fintype.card V₁ = Fintype.card V₂) :
    Int.natAbs ((G₁.edgeCount : ℤ) - (G₂.edgeCount : ℤ)) ≤ G₁.symmDiffCard G₂ := by
  have : Nonempty (V₁ ≃ V₂) := ⟨Fintype.equivOfCardEq hcard⟩
  obtain ⟨σ, hσ⟩ := Nat.sInf_mem (Set.range_nonempty fun σ : V₁ ≃ V₂ ↦
    ∑ e : Sym2 V₁, Int.natAbs ((G₁.mult e : ℤ) - (G₂.mult (e.map σ) : ℤ)))
  change _ = G₁.symmDiffCard G₂ at hσ; rw [← hσ]
  have hedge₂ : G₂.edgeCount = ∑ e : Sym2 V₁, G₂.mult (e.map σ) := by
    rw [edgeCount_def]
    exact (Fintype.sum_equiv (sym2CongrEquiv σ)
      (fun e ↦ G₂.mult (e.map σ)) G₂.mult fun _ ↦ rfl).symm
  rw [edgeCount_def, hedge₂, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  exact natAbs_sum_le univ _

end IsoAndSymmDiff

/-! ### 3. Bridges for `SimpleGraph.MultiGraph.ofSimpleGraph` -/

section OfSimpleGraph
variable {V : Type*}

/-- Multiplicity of an edge in `MultiGraph.ofSimpleGraph F` is `1`. -/
lemma ofSimpleGraph_mult_of_mem {F : SimpleGraph V} {e : Sym2 V} (h : e ∈ F.edgeSet) :
    (ofSimpleGraph F).mult e = 1 :=
  (ofSimpleGraph_mult_eq_one_iff F e).mpr h

/-- Multiplicity of a non-edge in `MultiGraph.ofSimpleGraph F` is `0`. -/
lemma ofSimpleGraph_mult_of_notMem {F : SimpleGraph V} {e : Sym2 V} (h : e ∉ F.edgeSet) :
    (ofSimpleGraph F).mult e = 0 :=
  (ofSimpleGraph_mult_eq_zero_iff F e).mpr h

/-- Multiplicity of an adjacent pair `s(u, v)` in `MultiGraph.ofSimpleGraph F` is `1`. -/
lemma ofSimpleGraph_mult_mk_of_adj {F : SimpleGraph V} {u v : V} (h : F.Adj u v) :
    (ofSimpleGraph F).mult s(u, v) = 1 :=
  ofSimpleGraph_mult_of_mem (by simpa using h)

/-- Multiplicity of a non-adjacent pair `s(u, v)` in `MultiGraph.ofSimpleGraph F` is `0`. -/
lemma ofSimpleGraph_mult_mk_of_not_adj {F : SimpleGraph V} {u v : V} (h : ¬ F.Adj u v) :
    (ofSimpleGraph F).mult s(u, v) = 0 :=
  ofSimpleGraph_mult_of_notMem (by simpa using h)

/-- The support of `MultiGraph.ofSimpleGraph F` is `F`. -/
@[simp, grind =] theorem ofSimpleGraph_support (F : SimpleGraph V) :
    (ofSimpleGraph F).support = F := by
  ext u v; by_cases h : F.Adj u v
  · simp [support_adj, ofSimpleGraph_mult_mk_of_adj h, h]
  · simp [support_adj, ofSimpleGraph_mult_mk_of_not_adj h, h]

/-- For `2 ≤ r`, `MultiGraph.ofSimpleGraph F` is `r`-color-critical iff `χ(F) = r` and
`F.IsEdgeCritical`. -/
theorem ofSimpleGraph_isColorCritical_iff {F : SimpleGraph V} {r : ℕ} (hr : 2 ≤ r) :
    (ofSimpleGraph F).IsColorCritical r ↔ F.chromaticNumber = (r : ℕ∞) ∧ F.IsEdgeCritical := by
  rw [isColorCritical_iff_exists_mult_eq_one hr, chromaticNumber_def, ofSimpleGraph_support]
  refine and_congr_right fun hχ ↦ ?_
  rw [isEdgeCritical_iff_exists_adj_colorable
    (show F.chromaticNumber = ((r - 1) + 1 : ℕ) by rwa [show r - 1 + 1 = r by omega])]
  refine exists_congr fun u ↦ exists_congr fun v ↦ ?_
  by_cases huv : F.Adj u v
  · simp [huv, huv.ne, ofSimpleGraph_mult_mk_of_adj huv]
  · simp [huv, ofSimpleGraph_mult_mk_of_not_adj huv]

/-- Concrete witness: `MultiGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))` (`K₃`) is
`3`-color-critical. -/
theorem isColorCritical_ofSimpleGraph_top_fin_three :
    (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).IsColorCritical 3 :=
  (ofSimpleGraph_isColorCritical_iff (by omega)).mpr ⟨by simp, isEdgeCritical_top_fin_three⟩

end OfSimpleGraph

end PaperLib.SimpleGraph.MultiGraph

/-! ### 4. Simple `k`-Colorings, Nested Colorings, Hall Orders, and Nested Compression -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section SimpleColorings

/-- Underlying multigraph of `G : Fin k → SimpleGraph V`, counting colors containing each edge. -/
noncomputable def multicolorToMultigraph {k : ℕ} {V : Type*} (G : Fin k → SimpleGraph V) :
    MultiGraph V where
  mult e := by classical exact #{c : Fin k | e ∈ (G c).edgeSet}
  loopless v := by classical simp

lemma multicolorToMultigraph_mult_def {k : ℕ} {V : Type*} (G : Fin k → SimpleGraph V)
    (e : Sym2 V) [DecidablePred fun c : Fin k ↦ e ∈ (G c).edgeSet] :
    (multicolorToMultigraph G).mult e = #{c : Fin k | e ∈ (G c).edgeSet} := by
  classical
  simp only [multicolorToMultigraph]; congr 1; ext c; simp only [mem_filter]

lemma multicolorToMultigraph_mult_mk {k : ℕ} {V : Type*} (G : Fin k → SimpleGraph V) (u v : V)
    [DecidablePred fun c : Fin k ↦ (G c).Adj u v] :
    (multicolorToMultigraph G).mult s(u, v) = #{c : Fin k | (G c).Adj u v} := by
  classical
  rw [multicolorToMultigraph_mult_def]; congr 1; ext c; simp

/-- Total edge count across all `k` color classes of `G : Fin k → SimpleGraph V`. -/
noncomputable def multicolorEdgeCount {k : ℕ} {V : Type*} [Fintype V]
    (G : Fin k → SimpleGraph V) : ℕ := (multicolorToMultigraph G).edgeCount

lemma multicolorEdgeCount_def {k : ℕ} {V : Type*} [Fintype V] (G : Fin k → SimpleGraph V) :
    multicolorEdgeCount G = (multicolorToMultigraph G).edgeCount := by rfl

/-- `multicolorEdgeCount G` equals `∑ c : Fin k, #(G c).edgeFinset`. -/
theorem multicolorEdgeCount_eq_sum_card_edgeFinset {k : ℕ} {V : Type*} [Fintype V]
    (G : Fin k → SimpleGraph V) [∀ c, DecidableRel (G c).Adj] :
    multicolorEdgeCount G = ∑ c : Fin k, #(G c).edgeFinset := by
  classical
  rw [multicolorEdgeCount, MultiGraph.edgeCount_def]
  have hw : ∀ e : Sym2 V,
      (multicolorToMultigraph G).mult e = ∑ c : Fin k, if e ∈ (G c).edgeFinset then 1 else 0 :=
    fun e ↦ (multicolorToMultigraph_mult_def G e).trans
      ((card_filter _ _).trans (sum_congr rfl fun _ _ ↦ by simp))
  simp_rw [hw]; rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]

@[simp] lemma multicolorEdgeCount_const {k : ℕ} {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] : multicolorEdgeCount (fun _ : Fin k ↦ F) = k * #F.edgeFinset := by
  rw [multicolorEdgeCount_eq_sum_card_edgeFinset]; simp

/-- Every simple `k`-coloring on `V` has at most `k * (Fintype.card V).choose 2` edges. -/
lemma multicolorEdgeCount_le_mul_choose_two {k : ℕ} {V : Type*} [Fintype V]
    (G : Fin k → SimpleGraph V) : multicolorEdgeCount G ≤ k * (Fintype.card V).choose 2 := by
  classical
  rw [multicolorEdgeCount_eq_sum_card_edgeFinset]
  exact (sum_le_sum fun _ _ ↦ card_edgeFinset_le_card_choose_two).trans_eq (by simp)

/-- Degree of vertex `v` in a simple `k`-coloring `G`. -/
noncomputable def multicolorDegree {k : ℕ} {V : Type*} [Fintype V] (G : Fin k → SimpleGraph V)
    (v : V) : ℕ := (multicolorToMultigraph G).degree v

lemma multicolorDegree_def {k : ℕ} {V : Type*} [Fintype V] (G : Fin k → SimpleGraph V) (v : V) :
    multicolorDegree G v = (multicolorToMultigraph G).degree v := by rfl

/-- Minimum degree of a simple `k`-coloring `G`. -/
noncomputable def multicolorMinDegree {k : ℕ} {V : Type*} [Fintype V]
    (G : Fin k → SimpleGraph V) : ℕ := (multicolorToMultigraph G).minDegree

lemma multicolorMinDegree_def {k : ℕ} {V : Type*} [Fintype V] (G : Fin k → SimpleGraph V) :
    multicolorMinDegree G = (multicolorToMultigraph G).minDegree := by rfl

/-- `G : Fin k → SimpleGraph V` is **nested** if `Antitone G` (`i ≤ j → G j ≤ G i`). -/
def IsNestedColoring {k : ℕ} {V : Type*} (G : Fin k → SimpleGraph V) : Prop := Antitone G

lemma isNestedColoring_def {k : ℕ} {V : Type*} (G : Fin k → SimpleGraph V) :
    IsNestedColoring G = Antitone G := by rfl

@[grind =] lemma isNestedColoring_iff {k : ℕ} {V : Type*} (G : Fin k → SimpleGraph V) :
    IsNestedColoring G ↔ ∀ ⦃i j : Fin k⦄, i ≤ j → G j ≤ G i := by exact Iff.rfl

/-- Canonical nested `k`-coloring of `M`, with
`(nestedMulticolor k M c).Adj u v ↔ c < M.mult s(u, v)`. -/
def nestedMulticolor {V : Type*} (k : ℕ) (M : MultiGraph V) : Fin k → SimpleGraph V := fun c ↦
  { Adj u v := c.val < M.mult s(u, v)
    symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
    loopless := ⟨fun v ↦ by simp⟩ }

@[simp, grind =] lemma nestedMulticolor_adj {V : Type*} {k : ℕ} {M : MultiGraph V} {c : Fin k}
    {u v : V} : (nestedMulticolor k M c).Adj u v ↔ c.val < M.mult s(u, v) := by exact Iff.rfl

@[simp, grind =] lemma mem_edgeSet_nestedMulticolor {V : Type*} {k : ℕ} {M : MultiGraph V}
    {c : Fin k} {e : Sym2 V} : e ∈ (nestedMulticolor k M c).edgeSet ↔ c.val < M.mult e := by
  induction e using Sym2.ind with | _ _ _ => rfl

/-- `nestedMulticolor k M` is always a nested coloring. -/
theorem isNestedColoring_nestedMulticolor {V : Type*} (k : ℕ) (M : MultiGraph V) :
    IsNestedColoring (nestedMulticolor k M) := fun _ _ hij _ _ hadj ↦ lt_of_le_of_lt hij hadj

private lemma card_fin_filter_val_lt (k m : ℕ) : #{c : Fin k | c.val < m} = min m k :=
  (Finset.card_bij (fun (c : Fin k) hc ↦ (⟨c.val, lt_min (mem_filter.mp hc).2 c.isLt⟩ :
      Fin (min m k))) (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt (min_le_right m k)⟩,
      mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le j.isLt (min_le_left m k)⟩, rfl⟩).trans (by simp)

/-- If `∀ e, M.mult e ≤ k`, then `nestedMulticolor k M` has underlying multigraph `M`. -/
theorem multicolorToMultigraph_nestedMulticolor_of_le {V : Type*} {k : ℕ} {M : MultiGraph V}
    (hM : ∀ e : Sym2 V, M.mult e ≤ k) :
    multicolorToMultigraph (nestedMulticolor k M) = M := by
  classical
  ext e; rw [multicolorToMultigraph_mult_def]
  simpa [Nat.min_eq_left (hM e)] using card_fin_filter_val_lt k (M.mult e)

/-- Every nested `k`-coloring equals `nestedMulticolor k (multicolorToMultigraph G)`. -/
theorem eq_nestedMulticolor_of_isNestedColoring {k : ℕ} {V : Type*} {G : Fin k → SimpleGraph V}
    (hG : IsNestedColoring G) : G = nestedMulticolor k (multicolorToMultigraph G) := by
  classical
  funext c; ext u v; rw [nestedMulticolor_adj, multicolorToMultigraph_mult_mk]
  constructor
  · intro hadj
    have hsub : univ.filter (fun i : Fin k ↦ i.val < c.val + 1) ⊆
        univ.filter (fun i : Fin k ↦ (G i).Adj u v) := fun i hi ↦ mem_filter.mpr
      ⟨mem_univ i, hG (Fin.le_def.mpr (Nat.lt_succ_iff.mp (mem_filter.mp hi).2)) hadj⟩
    have hcard := card_le_card hsub
    rw [card_fin_filter_val_lt, Nat.min_eq_left (Nat.succ_le_of_lt c.isLt)] at hcard; omega
  · intro hlt; by_contra hnot
    have hsub : univ.filter (fun i : Fin k ↦ (G i).Adj u v) ⊆
        univ.filter (fun i : Fin k ↦ i.val < c.val) := fun i hi ↦ mem_filter.mpr
      ⟨mem_univ i, by by_contra! hge; exact hnot (hG (Fin.le_def.mpr hge) (mem_filter.mp hi).2)⟩
    have hcard := (card_le_card hsub).trans_eq (card_fin_filter_val_lt k c.val)
    have := Nat.min_eq_left c.isLt.le; omega

/-- `HasMulticoloredCopy G H`: `G` contains a multicolored copy of `H : MultiGraph W`. -/
def HasMulticoloredCopy {k : ℕ} {V W : Type*} (G : Fin k → SimpleGraph V)
    (H : MultiGraph W) : Prop :=
  ∃ (ϕ : W ↪ V) (C : Sym2 W → Finset (Fin k)),
    Pairwise (Function.onFun Disjoint C) ∧ (∀ p, #(C p) = H.mult p) ∧
      ∀ p c, c ∈ C p → p.map ϕ ∈ (G c).edgeSet

lemma hasMulticoloredCopy_def {k : ℕ} {V W : Type*} (G : Fin k → SimpleGraph V)
    (H : MultiGraph W) : HasMulticoloredCopy G H = ∃ (ϕ : W ↪ V) (C : Sym2 W → Finset (Fin k)),
      Pairwise (Function.onFun Disjoint C) ∧ (∀ p, #(C p) = H.mult p) ∧
        ∀ p c, c ∈ C p → p.map ϕ ∈ (G c).edgeSet := by rfl

@[grind =] lemma hasMulticoloredCopy_iff {k : ℕ} {V W : Type*} (G : Fin k → SimpleGraph V)
    (H : MultiGraph W) : HasMulticoloredCopy G H ↔ ∃ (ϕ : W ↪ V) (C : Sym2 W → Finset (Fin k)),
      Pairwise (Function.onFun Disjoint C) ∧ (∀ p, #(C p) = H.mult p) ∧
        ∀ p c, c ∈ C p → p.map ϕ ∈ (G c).edgeSet := by exact Iff.rfl

/-- For `F : SimpleGraph W`, `HasMulticoloredCopy G (MultiGraph.ofSimpleGraph F)` is equivalent to
an injective vertex map `ϕ : W ↪ V` and an injective edge-coloring `c : F.edgeSet → Fin k`. -/
theorem hasMulticoloredCopy_ofSimpleGraph_iff {k : ℕ} {V W : Type*} (G : Fin k → SimpleGraph V)
    (F : SimpleGraph W) :
    HasMulticoloredCopy G (MultiGraph.ofSimpleGraph F) ↔ ∃ (ϕ : W ↪ V) (c : F.edgeSet → Fin k),
      Function.Injective c ∧ ∀ e : F.edgeSet, (e : Sym2 W).map ϕ ∈ (G (c e)).edgeSet := by
  classical
  constructor
  · rintro ⟨ϕ, C, hdisj, hcard, hmem⟩
    have hne : ∀ e : F.edgeSet, (C e.1).Nonempty := fun e ↦
      card_pos.mp (by rw [hcard, MultiGraph.ofSimpleGraph_mult_of_mem e.2]; omega)
    let f : F.edgeSet → Fin k := fun e ↦ (hne e).choose
    have hf : ∀ e : F.edgeSet, f e ∈ C e.1 := fun e ↦ (hne e).choose_spec
    exact ⟨ϕ, f, fun e₁ e₂ heq ↦ by_contra fun hne_e ↦ Finset.disjoint_left.mp
      (hdisj (Subtype.coe_ne_coe.mpr hne_e)) (hf e₁) (heq ▸ hf e₂), fun e ↦ hmem e.1 _ (hf e)⟩
  · rintro ⟨ϕ, c, hc_inj, hmem⟩
    refine ⟨ϕ, fun p ↦ if hp : p ∈ F.edgeSet then {c ⟨p, hp⟩} else ∅, ?_, ?_, ?_⟩
    · intro p₁ p₂ hp_ne; dsimp [Function.onFun]; split_ifs with h₁ h₂
      · exact disjoint_singleton.mpr fun hEq ↦ hp_ne (congrArg Subtype.val (hc_inj hEq))
      · exact disjoint_bot_right
      · exact disjoint_bot_left
      · exact disjoint_bot_left
    · intro p; dsimp only; split_ifs with hp <;>
        [rw [card_singleton, MultiGraph.ofSimpleGraph_mult_of_mem hp];
         rw [card_empty, MultiGraph.ofSimpleGraph_mult_of_notMem hp]]
    · intro p x hx; dsimp only at hx; split_ifs at hx with hp
      · obtain rfl := mem_singleton.mp hx; exact hmem ⟨p, hp⟩
      · simp at hx

/-- **Proper edge-embedding order criterion (via multiplicity Hall)**. -/
theorem hasMulticoloredCopy_of_proper_edge_order {k m : ℕ} {V W : Type*}
    {G : Fin k → SimpleGraph V} {H : MultiGraph W} (ϕ : W ↪ V) (e : Fin m → Sym2 W)
    (he_inj : Function.Injective e) (he_cov : ∀ p, 0 < H.mult p → p ∈ Set.range e)
    (hproper : ∀ j : Fin m, (∑ i ∈ univ.filter (· ≤ j), H.mult (e i)) ≤
      (multicolorToMultigraph G).mult ((e j).map ϕ)) :
    HasMulticoloredCopy G H := by
  classical
  let E : Sym2 W → Finset (Fin k) := fun p ↦ univ.filter fun c : Fin k ↦ p.map ϕ ∈ (G c).edgeSet
  have hhall : ∀ T : Finset (Sym2 W), ∑ p ∈ T, H.mult p ≤ #(T.biUnion E) := by
    intro T; let T0 : Finset (Sym2 W) := T.filter fun p ↦ 0 < H.mult p
    have hsum_eq : ∑ p ∈ T, H.mult p = ∑ p ∈ T0, H.mult p := by
      rw [sum_filter_of_ne]; intro _ _ hp; omega
    let J : Finset (Fin m) := univ.filter fun i : Fin m ↦ e i ∈ T0
    have himg : J.image e = T0 := by
      ext p; simp only [J, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi,
        fun hp ↦ let ⟨i, hi⟩ := he_cov p (mem_filter.mp hp).2; ⟨i, hi ▸ hp, hi⟩⟩
    rw [hsum_eq, ← himg, sum_image fun _ _ _ _ h ↦ he_inj h]
    rcases J.eq_empty_or_nonempty with hJ0 | hJ
    · rw [hJ0]; simp
    · let j : Fin m := J.max' hJ
      have hj_mem : e j ∈ T := (mem_filter.mp (mem_filter.mp (J.max'_mem hJ)).2).1
      have hsub_J : J ⊆ univ.filter (· ≤ j) :=
        fun i hi ↦ mem_filter.mpr ⟨mem_univ i, J.le_max' i hi⟩
      exact (sum_le_sum_of_subset hsub_J).trans ((hproper j).trans
        ((multicolorToMultigraph_mult_def G _).trans_le
          (card_le_card (subset_biUnion_of_mem E hj_mem))))
  obtain ⟨C, hdisj, hsub, hcard⟩ := Finset.exists_disjoint_subset_card_eq_of_sum_le hhall
  exact ⟨ϕ, C, hdisj, hcard, fun p c hc ↦ (mem_filter.mp (hsub p hc)).2⟩

/-- **Characterization of multicolored copies in nested colorings via proper edge orders**. -/
theorem hasMulticoloredCopy_iff_exists_proper_edge_order {k : ℕ} {V W : Type*} [Finite W]
    {G : Fin k → SimpleGraph V} (hG : IsNestedColoring G) (H : MultiGraph W) :
    HasMulticoloredCopy G H ↔ ∃ (m : ℕ) (ϕ : W ↪ V) (e : Fin m → Sym2 W),
      Function.Injective e ∧ (∀ p, 0 < H.mult p → p ∈ Set.range e) ∧
        ∀ j : Fin m, (∑ i ∈ univ.filter (· ≤ j), H.mult (e i)) ≤
          (multicolorToMultigraph G).mult ((e j).map ϕ) := by
  cases nonempty_fintype W
  refine ⟨?_, fun ⟨_, ϕ, e, hi, hc, hp⟩ ↦ hasMulticoloredCopy_of_proper_edge_order ϕ e hi hc hp⟩
  rintro ⟨ϕ, C, hdisj, hcard, hmem⟩; classical
  let S : Finset (Sym2 W) := univ.filter fun p : Sym2 W ↦ 0 < H.mult p
  let e₀ : Fin #S ≃ S := S.equivFin.symm
  let w : Fin #S → ℕ := fun i ↦ (multicolorToMultigraph G).mult ((e₀ i : Sym2 W).map ϕ)
  let σ : Equiv.Perm (Fin #S) := Tuple.sort w
  let e : Fin #S → Sym2 W := fun i ↦ (e₀ (σ i)).1
  have he_inj : Function.Injective e := Subtype.val_injective.comp (e₀.injective.comp σ.injective)
  refine ⟨#S, ϕ, e, he_inj, fun p hp ↦ ⟨σ.symm (e₀.symm ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩⟩),
    by simp [e]⟩, fun j ↦ ?_⟩
  let I : Finset (Fin #S) := univ.filter (· ≤ j)
  have hdisj_I : (I : Set (Fin #S)).PairwiseDisjoint (fun i ↦ C (e i)) :=
    fun _ _ _ _ hne ↦ hdisj (he_inj.ne hne)
  have hsum_card : (∑ i ∈ I, H.mult (e i)) = #(I.biUnion fun i ↦ C (e i)) := by
    simp_rw [← hcard]; exact (card_biUnion hdisj_I).symm
  have hG_eq := eq_nestedMulticolor_of_isNestedColoring hG
  have hsub : (I.biUnion fun i ↦ C (e i)) ⊆ univ.filter (fun c : Fin k ↦ c.val < w (σ j)) := by
    intro c hc; obtain ⟨i, hi, hcC⟩ := mem_biUnion.mp hc
    have hedge := hmem (e i) c hcC; rw [congrFun hG_eq c, mem_edgeSet_nestedMulticolor] at hedge
    exact mem_filter.mpr ⟨mem_univ c,
      lt_of_lt_of_le hedge (Tuple.monotone_sort w (mem_filter.mp hi).2)⟩
  exact hsum_card.trans_le ((card_le_card hsub).trans
    ((card_fin_filter_val_lt k (w (σ j))).trans_le (min_le_left _ _)))

private lemma disjoint_map_emb {α β : Type*} {s t : Finset α} (f : α ↪ β) (h : Disjoint s t) :
    Disjoint (s.map f) (t.map f) := by
  rw [Finset.disjoint_left] at h ⊢; intro _ hy₁ hy₂
  obtain ⟨x₁, hx₁, rfl⟩ := mem_map.mp hy₁; obtain ⟨x₂, hx₂, hEq⟩ := mem_map.mp hy₂
  exact h hx₁ (f.injective hEq ▸ hx₂)

private noncomputable def compressPair {k : ℕ} {V : Type*} (G : Fin k → SimpleGraph V)
    (i j : Fin k) : Fin k → SimpleGraph V :=
  fun c ↦ if c = i then G i ⊔ G j else if c = j then G i ⊓ G j else G c

private lemma sum_fin_split_two {k : ℕ} {i j : Fin k} (hij : i ≠ j) (f : Fin k → ℕ) :
    ∑ c : Fin k, f c = f i + f j + ∑ c ∈ (univ.erase i).erase j, f c := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
    add_assoc]

private lemma multicolorToMultigraph_compressPair {k : ℕ} {V : Type*} (G : Fin k → SimpleGraph V)
    {i j : Fin k} (hij : i ≠ j) :
    multicolorToMultigraph (compressPair G i j) = multicolorToMultigraph G := by
  classical
  ext e; rw [multicolorToMultigraph_mult_def, multicolorToMultigraph_mult_def,
    card_filter, card_filter, sum_fin_split_two hij, sum_fin_split_two hij]
  have hrest : (∑ c ∈ (univ.erase i).erase j, if e ∈ (compressPair G i j c).edgeSet then 1 else 0) =
      ∑ c ∈ (univ.erase i).erase j, if e ∈ (G c).edgeSet then 1 else 0 :=
    sum_congr rfl fun c hc ↦ by
      simp [compressPair, (mem_erase.mp (mem_erase.mp hc).2).1, (mem_erase.mp hc).1]
  have hpair : (if e ∈ (compressPair G i j i).edgeSet then 1 else 0) +
      (if e ∈ (compressPair G i j j).edgeSet then 1 else 0) =
      (if e ∈ (G i).edgeSet then 1 else 0) + (if e ∈ (G j).edgeSet then 1 else 0) := by
    simp only [compressPair, ↓reduceIte, hij.symm, edgeSet_sup, edgeSet_inf, Set.mem_union,
      Set.mem_inter_iff]
    by_cases hi : e ∈ (G i).edgeSet <;> by_cases hj : e ∈ (G j).edgeSet <;> simp [hi, hj]
  omega

private lemma not_hasMulticoloredCopy_compressPair {k : ℕ} {V W : Type*}
    {G : Fin k → SimpleGraph V} {H : MultiGraph W} {i j : Fin k} (hij : i ≠ j)
    (hfree : ¬ HasMulticoloredCopy G H) : ¬ HasMulticoloredCopy (compressPair G i j) H := by
  rintro ⟨ϕ, C', hdisj, hcard, hmem⟩; apply hfree
  by_cases hgood : ∀ p : Sym2 W, i ∈ C' p → p.map ϕ ∈ (G i).edgeSet
  · refine ⟨ϕ, C', hdisj, hcard, fun p c hc ↦ ?_⟩
    by_cases hci : c = i
    · subst hci; exact hgood p hc
    · have hm := hmem p c hc; by_cases hcj : c = j
      · rw [hcj] at hm ⊢; exact (by simpa [compressPair, hij.symm] using hm :
          p.map ϕ ∈ (G i).edgeSet ∧ p.map ϕ ∈ (G j).edgeSet).2
      · simpa [compressPair, hci, hcj] using hm
  · push Not at hgood; obtain ⟨p₁, hp₁_mem, hp₁_not⟩ := hgood
    have hp₁_j : p₁.map ϕ ∈ (G j).edgeSet := by
      have hm := hmem p₁ i hp₁_mem
      simp only [compressPair, ↓reduceIte, edgeSet_sup, Set.mem_union] at hm
      exact hm.resolve_left hp₁_not
    let σ : Equiv.Perm (Fin k) := Equiv.swap i j
    refine ⟨ϕ, fun p ↦ (C' p).map σ.toEmbedding,
      fun _ _ hpq ↦ disjoint_map_emb σ.toEmbedding (hdisj hpq),
      fun p ↦ by rw [card_map, hcard], fun p c hc ↦ ?_⟩
    obtain ⟨c', hc', rfl⟩ := mem_map.mp hc
    by_cases hci : c' = i
    · have hp_eq : p = p₁ := by_contra fun hne ↦
        Finset.disjoint_left.mp (hdisj hne) (hci ▸ hc') hp₁_mem
      rw [hci, hp_eq]; simpa [σ] using hp₁_j
    · by_cases hcj : c' = j
      · have hm₀ := hmem p c' hc'; rw [hcj] at hm₀
        have hm : p.map ϕ ∈ (G i).edgeSet ∧ p.map ϕ ∈ (G j).edgeSet := by
          simpa [compressPair, hij.symm] using hm₀
        rw [hcj]; simpa [σ] using hm.1
      · have hm := hmem p c' hc'; simp only [compressPair, hci, hcj, ↓reduceIte] at hm
        simpa [σ, Equiv.swap_apply_of_ne_of_ne hci hcj] using hm

private noncomputable def nestedPotential {k : ℕ} {V : Type*} [Fintype V]
    (F : Fin k → SimpleGraph V) : ℕ :=
  ∑ c : Fin k, (k - c.val) * (MultiGraph.ofSimpleGraph (F c)).edgeCount

private lemma nestedPotential_le {k : ℕ} {V : Type*} [Fintype V] (F : Fin k → SimpleGraph V) :
    nestedPotential F ≤ k * k * Fintype.card (Sym2 V) := by
  classical
  dsimp [nestedPotential]
  refine (sum_le_sum fun c _ ↦ ?_).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← Nat.mul_assoc])
  rw [MultiGraph.edgeCount_ofSimpleGraph]
  exact Nat.mul_le_mul (Nat.sub_le k c.val) ((card_le_univ _).trans_eq card_univ)

private lemma nestedPotential_lt_compressPair {k : ℕ} {V : Type*} [Fintype V]
    (F : Fin k → SimpleGraph V) {i j : Fin k} (hij : i < j) (hnot : ¬ F j ≤ F i) :
    nestedPotential F < nestedPotential (compressPair F i j) := by
  have hne : i ≠ j := hij.ne
  dsimp [nestedPotential]; rw [sum_fin_split_two hne, sum_fin_split_two hne]
  have hrest : (∑ c ∈ (univ.erase i).erase j,
      (k - c.val) * (MultiGraph.ofSimpleGraph (F c)).edgeCount) =
      ∑ c ∈ (univ.erase i).erase j,
        (k - c.val) * (MultiGraph.ofSimpleGraph (compressPair F i j c)).edgeCount :=
    sum_congr rfl fun c hc ↦ by
      simp [compressPair, (mem_erase.mp (mem_erase.mp hc).2).1, (mem_erase.mp hc).1]
  have hci_eq : compressPair F i j i = F i ⊔ F j := by simp [compressPair]
  have hcj_eq : compressPair F i j j = F i ⊓ F j := by simp [compressPair, hne.symm]
  rw [hrest, hci_eq, hcj_eq]
  have hlt_card : (MultiGraph.ofSimpleGraph (F i)).edgeCount <
      (MultiGraph.ofSimpleGraph (F i ⊔ F j)).edgeCount := by
    have hex : ∃ u v : V, (F j).Adj u v ∧ ¬ (F i).Adj u v := by
      by_contra! hle; exact hnot fun u v hj ↦ hle u v hj
    obtain ⟨u, v, hj, hni⟩ := hex
    classical
    simp only [MultiGraph.edgeCount_def]
    refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨s(u, v), mem_univ _, ?_⟩
    · induction e using Sym2.ind with | _ a b =>
      by_cases ha : (F i).Adj a b <;> simp [ha, sup_adj]
    · have hsup : (F i ⊔ F j).Adj u v := by simp [hj]
      simp [hni, hsup]
  have hmod : (MultiGraph.ofSimpleGraph (F i ⊔ F j)).edgeCount +
      (MultiGraph.ofSimpleGraph (F i ⊓ F j)).edgeCount =
      (MultiGraph.ofSimpleGraph (F i)).edgeCount + (MultiGraph.ofSimpleGraph (F j)).edgeCount := by
    classical
    simp only [MultiGraph.edgeCount_def, ← sum_add_distrib]; refine sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ a b =>
    by_cases ha : (F i).Adj a b <;> by_cases hb : (F j).Adj a b <;> simp [ha, hb, sup_adj, inf_adj]
  have hki : k - i.val = (k - j.val) + (j.val - i.val) := by have := hij; have := j.isLt; omega
  have hmul_lt := Nat.mul_lt_mul_of_pos_left hlt_card (show 0 < j.val - i.val by have := hij; omega)
  have hL : (k - i.val) * (MultiGraph.ofSimpleGraph (F i)).edgeCount +
      (k - j.val) * (MultiGraph.ofSimpleGraph (F j)).edgeCount =
      (k - j.val) * ((MultiGraph.ofSimpleGraph (F i)).edgeCount +
          (MultiGraph.ofSimpleGraph (F j)).edgeCount) +
        (j.val - i.val) * (MultiGraph.ofSimpleGraph (F i)).edgeCount := by
    rw [hki, Nat.add_mul, Nat.mul_add]; omega
  have hR : (k - i.val) * (MultiGraph.ofSimpleGraph (F i ⊔ F j)).edgeCount +
      (k - j.val) * (MultiGraph.ofSimpleGraph (F i ⊓ F j)).edgeCount =
      (k - j.val) * ((MultiGraph.ofSimpleGraph (F i ⊔ F j)).edgeCount +
          (MultiGraph.ofSimpleGraph (F i ⊓ F j)).edgeCount) +
        (j.val - i.val) * (MultiGraph.ofSimpleGraph (F i ⊔ F j)).edgeCount := by
    rw [hki, Nat.add_mul, Nat.mul_add]; omega
  rw [hL, hR, hmod]; omega

/-- **Nested compression** (Keevash–Saks–Sudakov–Verstraëte, 2004, Proposition 2.1). -/
theorem exists_isNestedColoring_of_not_hasMulticoloredCopy {k : ℕ} {V W : Type*} [Finite V]
    {G : Fin k → SimpleGraph V} {H : MultiGraph W} (hfree : ¬ HasMulticoloredCopy G H) :
    ∃ F : Fin k → SimpleGraph V,
      IsNestedColoring F ∧ multicolorToMultigraph F = multicolorToMultigraph G ∧
        ¬ HasMulticoloredCopy F H := by
  cases nonempty_fintype V
  let B : ℕ := k * k * Fintype.card (Sym2 V)
  suffices hstep : ∀ d : ℕ, ∀ G' : Fin k → SimpleGraph V, B - nestedPotential G' ≤ d →
      multicolorToMultigraph G' = multicolorToMultigraph G → ¬ HasMulticoloredCopy G' H →
      ∃ F : Fin k → SimpleGraph V,
        IsNestedColoring F ∧ multicolorToMultigraph F = multicolorToMultigraph G ∧
          ¬ HasMulticoloredCopy F H from hstep (B - nestedPotential G) G le_rfl rfl hfree
  intro d; induction d with
  | zero =>
    intro G' hd hmul hfree'; by_cases hnest : IsNestedColoring G'
    · exact ⟨G', hnest, hmul, hfree'⟩
    · rw [isNestedColoring_iff] at hnest; push Not at hnest; obtain ⟨i, j, hij, hnot⟩ := hnest
      have hij_lt : i < j := lt_of_le_of_ne hij fun hEq ↦ hnot (hEq ▸ le_rfl)
      have := nestedPotential_lt_compressPair G' hij_lt hnot
      have := nestedPotential_le (compressPair G' i j); omega
  | succ d ih =>
    intro G' hd hmul hfree'; by_cases hnest : IsNestedColoring G'
    · exact ⟨G', hnest, hmul, hfree'⟩
    · rw [isNestedColoring_iff] at hnest; push Not at hnest; obtain ⟨i, j, hij, hnot⟩ := hnest
      have hij_lt : i < j := lt_of_le_of_ne hij fun hEq ↦ hnot (hEq ▸ le_rfl)
      have := nestedPotential_lt_compressPair G' hij_lt hnot
      have := nestedPotential_le (compressPair G' i j)
      exact ih (compressPair G' i j) (by omega)
        ((multicolorToMultigraph_compressPair G' hij_lt.ne).trans hmul)
        (not_hasMulticoloredCopy_compressPair hij_lt.ne hfree')

end SimpleColorings

/-! ### 5. Uniqueness Lifting, Extremal Colorings, Large-`k` Lifting, and KSSV Conjecture -/

section UniquenessAndExtremal

/-- If `multicolorToMultigraph G` equals `k` copies of `F`, then every color of `G` equals `F`. -/
theorem eq_const_of_multicolorToMultigraph_eq {k : ℕ} {V : Type*} {G : Fin k → SimpleGraph V}
    {F : SimpleGraph V}
    (h : multicolorToMultigraph G = multicolorToMultigraph (fun _ : Fin k ↦ F))
    (c : Fin k) : G c = F := by
  classical
  ext u v; have hw := congrArg (fun M ↦ M.mult s(u, v)) h
  rw [multicolorToMultigraph_mult_mk, multicolorToMultigraph_mult_mk] at hw
  by_cases huv : F.Adj u v
  · have hcard_u : #{i : Fin k | (G i).Adj u v} = #(univ : Finset (Fin k)) := by
      simpa [huv] using hw
    have hall := eq_of_subset_of_card_le (subset_univ _) hcard_u.ge
    have hc : c ∈ univ.filter (fun i : Fin k ↦ (G i).Adj u v) := by rw [hall]; exact mem_univ c
    simpa [huv] using (mem_filter.mp hc).2
  · have hempty := card_eq_zero.mp (by simpa [huv] using hw : #{i : Fin k | (G i).Adj u v} = 0)
    have hc : c ∉ univ.filter (fun i : Fin k ↦ (G i).Adj u v) := by simp [hempty]
    simpa [huv] using hc

/-- `IsCompleteMulticolor m G` means every color is `⊤` or `⊥` and `#{c | G c = ⊤} = m`. -/
def IsCompleteMulticolor {k : ℕ} {V : Type*} (m : ℕ) (G : Fin k → SimpleGraph V) : Prop :=
  by classical exact (∀ c : Fin k, G c = ⊤ ∨ G c = ⊥) ∧ #{c : Fin k | G c = ⊤} = m

lemma isCompleteMulticolor_def {k : ℕ} {V : Type*} (m : ℕ) (G : Fin k → SimpleGraph V)
    [DecidablePred fun c : Fin k ↦ G c = ⊤] :
    IsCompleteMulticolor m G ↔ (∀ c : Fin k, G c = ⊤ ∨ G c = ⊥) ∧ #{c : Fin k | G c = ⊤} = m := by
  classical
  simp only [IsCompleteMulticolor]
  exact and_congr_right fun _ ↦ Iff.of_eq (congrArg (· = m) (congrArg card (by
    ext c; simp only [mem_filter])))

/-- Canonical `k`-coloring with `min m k` complete graphs `⊤` followed by empty graphs `⊥`. -/
def completeMulticolor (k m : ℕ) (V : Type*) : Fin k → SimpleGraph V :=
  fun c ↦ if c.val < m then ⊤ else ⊥

@[simp, grind =] lemma completeMulticolor_apply (k m : ℕ) (V : Type*) (c : Fin k) :
    completeMulticolor k m V c = if c.val < m then ⊤ else ⊥ := by rfl

lemma multicolorToMultigraph_completeMulticolor_mult_mk {k m : ℕ} {V : Type*} {u v : V}
    (h : u ≠ v) :
    (multicolorToMultigraph (completeMulticolor k m V)).mult s(u, v) = min m k := by
  classical
  rw [multicolorToMultigraph_mult_mk]
  have hflt : (univ.filter fun c : Fin k ↦ (completeMulticolor k m V c).Adj u v) =
      univ.filter (fun c : Fin k ↦ c.val < m) := by
    ext c; rw [mem_filter, mem_filter, completeMulticolor_apply]; split_ifs with hc <;> simp [hc, h]
  rw [hflt, card_fin_filter_val_lt]

/-- Every `m`-complete multicoloring on `V` has `m * (Fintype.card V).choose 2` total edges. -/
lemma multicolorEdgeCount_of_isCompleteMulticolor {k m : ℕ} {V : Type*} [Fintype V]
    {G : Fin k → SimpleGraph V} (hG : IsCompleteMulticolor m G) :
    multicolorEdgeCount G = m * (Fintype.card V).choose 2 := by
  classical
  rw [isCompleteMulticolor_def] at hG; obtain ⟨hsplit, hcard⟩ := hG
  rw [multicolorEdgeCount_eq_sum_card_edgeFinset]
  have hterm : ∀ c : Fin k, #(G c).edgeFinset =
      if G c = ⊤ then (Fintype.card V).choose 2 else 0 := by
    intro c; rw [← MultiGraph.edgeCount_ofSimpleGraph]; rcases hsplit c with hc | hc
    · simp only [hc, ↓reduceIte, MultiGraph.edgeCount_ofSimpleGraph,
        card_edgeFinset_top_eq_card_choose_two]
    · split_ifs with htop
      · rw [htop, MultiGraph.edgeCount_ofSimpleGraph, card_edgeFinset_top_eq_card_choose_two]
      · rw [hc, MultiGraph.ofSimpleGraph_bot, MultiGraph.edgeCount_zero]
  simp_rw [hterm]; rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, hcard]

@[simp] lemma multicolorEdgeCount_completeMulticolor {k m : ℕ} {V : Type*} [Fintype V]
    (hm : m ≤ k) :
    multicolorEdgeCount (completeMulticolor k m V) = m * (Fintype.card V).choose 2 := by
  classical
  by_cases hnt : Nontrivial V
  · refine multicolorEdgeCount_of_isCompleteMulticolor ((isCompleteMulticolor_def m _).mpr ?_)
    have htop_ne : (⊤ : SimpleGraph V) ≠ ⊥ := top_ne_bot
    refine ⟨fun c ↦ by rw [completeMulticolor_apply]; split_ifs <;> simp, ?_⟩
    have hflt : (univ.filter fun c : Fin k ↦ completeMulticolor k m V c = ⊤) =
        univ.filter (fun c : Fin k ↦ c.val < m) := by
      ext c; rw [mem_filter, mem_filter, completeMulticolor_apply]
      split_ifs with hc <;> simp [hc, htop_ne.symm]
    rw [hflt, card_fin_filter_val_lt, Nat.min_eq_left hm]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hch : (Fintype.card V).choose 2 = 0 :=
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le (Fintype.card_le_one_iff_subsingleton.mpr hnt))
    rw [hch, mul_zero, multicolorEdgeCount_eq_sum_card_edgeFinset]
    exact sum_eq_zero fun _ _ ↦
      Nat.eq_zero_of_le_zero (card_edgeFinset_le_card_choose_two.trans_eq hch)

/-- Every graph with chromatic number at least `3` contains two distinct incident edges. -/
theorem exists_incident_edges_of_three_le_chromaticNumber {W : Type*} {H : SimpleGraph W}
    (hχ : (3 : ℕ∞) ≤ H.chromaticNumber) : ∃ u v w : W, v ≠ w ∧ H.Adj u v ∧ H.Adj u w := by
  by_contra! hmax1
  have huniq : ∀ u v w : W, H.Adj u v → H.Adj u w → v = w := fun u v w huv huw ↦
    by_contra fun hvw ↦ hmax1 u v w hvw huv huw
  have hcol : H.Colorable 2 := by
    classical
    refine ⟨Coloring.mk (fun x ↦ if ∃ y : W, H.Adj x y ∧ WellOrderingRel y x then 1 else 0)
      fun {a b} hab ↦ ?_⟩
    rcases trichotomous_of WellOrderingRel a b with hlt | rfl | hgt
    · have hb : ∃ y : W, H.Adj b y ∧ WellOrderingRel y b := ⟨a, hab.symm, hlt⟩
      have ha : ¬ ∃ y : W, H.Adj a y ∧ WellOrderingRel y a := fun ⟨y, hay, hya⟩ ↦
        asymm hlt (huniq a b y hab hay ▸ hya)
      simp [ha, hb]
    · exact absurd hab (H.loopless.irrefl a)
    · have ha : ∃ y : W, H.Adj a y ∧ WellOrderingRel y a := ⟨b, hab, hgt⟩
      have hb : ¬ ∃ y : W, H.Adj b y ∧ WellOrderingRel y b := fun ⟨y, hby, hyb⟩ ↦
        asymm hgt (huniq b a y hab.symm hby ▸ hyb)
      simp [ha, hb]
  exact absurd (hχ.trans hcol.chromaticNumber_le) (by decide)

private noncomputable def permPair {V : Type*} [DecidableEq V] {x₁ x₂ y₁ y₂ : V}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) : {π : Equiv.Perm V // π x₁ = y₁ ∧ π x₂ = y₂} := by
  let π₁ := Equiv.swap x₁ y₁; let π₂ := Equiv.swap (π₁ x₂) y₂
  refine ⟨π₁.trans π₂, ?_, Equiv.swap_apply_left _ _⟩
  have h₁ : π₁ x₁ = y₁ := Equiv.swap_apply_left _ _
  have h₂ : π₁ x₂ ≠ y₁ := fun hEq ↦ hx (π₁.injective (h₁.trans hEq.symm))
  change π₂ (π₁ x₁) = y₁; rw [h₁]; exact Equiv.swap_apply_of_ne_of_ne h₂.symm hy

private lemma exists_embedding_sending_triple {W V : Type*} [Fintype W] [Fintype V]
    (hWV : Fintype.card W ≤ Fintype.card V) {u v w : W} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {a b d : V} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ ϕ : W ↪ V, ϕ u = a ∧ ϕ v = b ∧ ϕ w = d := by
  classical
  obtain ⟨ϕ₀⟩ := Function.Embedding.nonempty_iff_card_le.mpr hWV
  obtain ⟨π₁₂, hπu, hπv⟩ := permPair (ϕ₀.injective.ne huv) hab
  have hwu : π₁₂ (ϕ₀ w) ≠ a :=
    fun hEq ↦ huw.symm (ϕ₀.injective (π₁₂.injective (hEq.trans hπu.symm)))
  have hwv : π₁₂ (ϕ₀ w) ≠ b :=
    fun hEq ↦ hvw.symm (ϕ₀.injective (π₁₂.injective (hEq.trans hπv.symm)))
  let π₃ : Equiv.Perm V := Equiv.swap (π₁₂ (ϕ₀ w)) d
  refine ⟨ϕ₀.trans (π₁₂.trans π₃).toEmbedding, ?_, ?_, Equiv.swap_apply_left _ _⟩
  · change π₃ (π₁₂ (ϕ₀ u)) = a; rw [hπu]; exact Equiv.swap_apply_of_ne_of_ne hwu.symm had
  · change π₃ (π₁₂ (ϕ₀ v)) = b; rw [hπv]; exact Equiv.swap_apply_of_ne_of_ne hwv.symm hbd

/-- **Uniqueness lifting for `(h - 1) K_n`**. -/
theorem isCompleteMulticolor_of_multicolorToMultigraph_eq {k : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] {G : Fin k → SimpleGraph V} {H : SimpleGraph W}
    (hV : 3 ≤ Fintype.card V) (hWV : Fintype.card W ≤ Fintype.card V)
    (hinc : ∃ u v w : W, v ≠ w ∧ H.Adj u v ∧ H.Adj u w)
    (hk : (MultiGraph.ofSimpleGraph H).edgeCount ≤ k)
    (hfree : ¬ HasMulticoloredCopy G (MultiGraph.ofSimpleGraph H))
    (hmul : multicolorToMultigraph G =
      multicolorToMultigraph
        (completeMulticolor k ((MultiGraph.ofSimpleGraph H).edgeCount - 1) V)) :
    IsCompleteMulticolor ((MultiGraph.ofSimpleGraph H).edgeCount - 1) G := by
  classical
  set h := (MultiGraph.ofSimpleGraph H).edgeCount
  have hh_eq : h = #H.edgeFinset := MultiGraph.edgeCount_ofSimpleGraph H
  obtain ⟨u₀, v₀, w₀, hv₀w₀, huv₀, huw₀⟩ := hinc
  have h2_le_h : 2 ≤ h := by
    rw [hh_eq]
    have hne_pair : (s(u₀, v₀) : Sym2 W) ≠ s(u₀, w₀) := fun hEq ↦ by
      rcases Sym2.eq_iff.mp hEq with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hv₀w₀ rfl; exact huv₀.ne rfl]
    refine (card_pair hne_pair).symm.trans_le (card_le_card fun e he ↦ ?_)
    rcases mem_insert.mp he with rfl | he'
    · simpa using huv₀
    · obtain rfl := mem_singleton.mp he'; simpa using huw₀
  let C_G : Sym2 V → Finset (Fin k) := fun e ↦ univ.filter fun c : Fin k ↦ e ∈ (G c).edgeSet
  have hcard_CG : ∀ {x y : V}, x ≠ y → #(C_G s(x, y)) = h - 1 := fun {x y} hxy ↦ by
    have hw := congrArg (fun M ↦ M.mult s(x, y)) hmul
    rwa [multicolorToMultigraph_mult_def, multicolorToMultigraph_completeMulticolor_mult_mk hxy,
      Nat.min_eq_left (by omega)] at hw
  have hinc_eq : ∀ {a b d : V}, a ≠ b → a ≠ d → C_G s(a, b) = C_G s(a, d) := by
    intro a b d hab had; by_cases hbd : b = d
    · subst hbd; rfl
    by_contra hne_set
    obtain ⟨ϕ, hϕu, hϕv, hϕw⟩ :=
      exists_embedding_sending_triple hWV huv₀.ne huw₀.ne hv₀w₀ hab had hbd
    let E : Sym2 W → Finset (Fin k) := fun p ↦ C_G (p.map ϕ)
    have hhall : ∀ T : Finset (Sym2 W),
        ∑ p ∈ T, (MultiGraph.ofSimpleGraph H).mult p ≤ #(T.biUnion E) := by
      intro T; let T' : Finset (Sym2 W) := T.filter (· ∈ H.edgeFinset)
      have hsum : ∑ p ∈ T, (MultiGraph.ofSimpleGraph H).mult p = #T' := by
        have hw : ∀ p ∈ T, (MultiGraph.ofSimpleGraph H).mult p =
            if p ∈ H.edgeFinset then 1 else 0 := by
          intro p _; by_cases hp : p ∈ H.edgeFinset
          · simp only [hp, ↓reduceIte]
            exact MultiGraph.ofSimpleGraph_mult_of_mem (mem_edgeFinset.mp hp)
          · simp only [hp, ↓reduceIte]
            exact MultiGraph.ofSimpleGraph_mult_of_notMem (mt mem_edgeFinset.mpr hp)
        rw [sum_congr rfl hw, sum_boole, Nat.cast_id]
      rw [hsum]
      have hT'_sub_H : T' ⊆ H.edgeFinset := fun _ hp ↦ (mem_filter.mp hp).2
      have hT'_sub_T : T' ⊆ T := filter_subset _ _
      have hT'_le : #T' ≤ h := hh_eq ▸ card_le_card hT'_sub_H
      rcases eq_empty_or_nonempty T' with hT'0 | ⟨p₀, hp₀⟩
      · rw [hT'0]; simp
      · by_cases hfull : #T' = h
        · have hT'_eq : T' = H.edgeFinset := eq_of_subset_of_card_le hT'_sub_H (by omega)
          have he₁ : s(u₀, v₀) ∈ T := hT'_sub_T (hT'_eq ▸ mem_edgeFinset.mpr huv₀)
          have he₂ : s(u₀, w₀) ∈ T := hT'_sub_T (hT'_eq ▸ mem_edgeFinset.mpr huw₀)
          have hE₁ : E s(u₀, v₀) = C_G s(a, b) := by simp [E, hϕu, hϕv]
          have hE₂ : E s(u₀, w₀) = C_G s(a, d) := by simp [E, hϕu, hϕw]
          have hunion_sub : C_G s(a, b) ∪ C_G s(a, d) ⊆ T.biUnion E :=
            union_subset (hE₁ ▸ subset_biUnion_of_mem E he₁) (hE₂ ▸ subset_biUnion_of_mem E he₂)
          have hssub : C_G s(a, b) ⊂ C_G s(a, b) ∪ C_G s(a, d) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun hEq ↦ hne_set
              (eq_of_subset_of_card_le (subset_union_right.trans hEq.symm.subset)
                (by rw [hcard_CG hab, hcard_CG had])).symm⟩
          have := (hcard_CG hab) ▸ card_lt_card hssub; have := card_le_card hunion_sub; omega
        · have hp₀_H : p₀ ∈ H.edgeSet := mem_edgeFinset.mp (hT'_sub_H hp₀)
          induction p₀ using Sym2.ind with | _ x y =>
          have hEp₀ : #(E s(x, y)) = h - 1 := hcard_CG (ϕ.injective.ne (H.ne_of_adj hp₀_H))
          have := hEp₀ ▸ card_le_card (subset_biUnion_of_mem E (hT'_sub_T hp₀)); omega
    obtain ⟨C, hdisj, hsub, hcard⟩ := Finset.exists_disjoint_subset_card_eq_of_sum_le hhall
    exact hfree ⟨ϕ, C, hdisj, hcard, fun p c hc ↦ (mem_filter.mp (hsub p hc)).2⟩
  have hall_eq : ∀ {x y z t : V}, x ≠ y → z ≠ t → C_G s(x, y) = C_G s(z, t) := by
    intro x y z t hxy hzt; by_cases hxz : x = z
    · subst hxz; exact hinc_eq hxy hzt
    · by_cases hzy : z = y
      · subst hzy; exact (congrArg C_G Sym2.eq_swap).trans (hinc_eq (Ne.symm hxz) hzt)
      · exact (hinc_eq hxy hxz).trans
          ((congrArg C_G Sym2.eq_swap).trans (hinc_eq (Ne.symm hxz) hzt))
  obtain ⟨x₀, y₀, hx₀y₀⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  let S₀ : Finset (Fin k) := C_G s(x₀, y₀)
  have hG_iff : ∀ c : Fin k, (c ∈ S₀ → G c = ⊤) ∧ (c ∉ S₀ → G c = ⊥) := fun c ↦
    ⟨fun hc ↦ _root_.SimpleGraph.ext <| funext fun x ↦ funext fun y ↦ propext <| by
        by_cases hxy : x = y
        · simp [hxy]
        · rw [top_adj]; simp only [ne_eq, hxy, not_false_eq_true, iff_true]
          have hc' : c ∈ C_G s(x, y) := hall_eq hx₀y₀ hxy ▸ hc; simpa using (mem_filter.mp hc').2,
     fun hc ↦ _root_.SimpleGraph.ext <| funext fun x ↦ funext fun y ↦ propext <| by
        by_cases hxy : x = y
        · simp [hxy]
        · rw [bot_adj, iff_false]; have hc' : c ∉ C_G s(x, y) := hall_eq hx₀y₀ hxy ▸ hc
          exact fun hadj ↦ hc' (mem_filter.mpr ⟨mem_univ c, hadj⟩)⟩
  rw [isCompleteMulticolor_def]
  refine ⟨fun c ↦ if hc : c ∈ S₀ then Or.inl ((hG_iff c).1 hc) else Or.inr ((hG_iff c).2 hc), ?_⟩
  have : Nontrivial V := ⟨⟨x₀, y₀, hx₀y₀⟩⟩
  have hflt : univ.filter (fun c : Fin k ↦ G c = ⊤) = S₀ := by
    ext c; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun htop ↦ by_contra fun hc ↦ top_ne_bot (htop.symm.trans ((hG_iff c).2 hc)),
      fun hc ↦ (hG_iff c).1 hc⟩
  rw [hflt]; exact hcard_CG hx₀y₀

/-- **Multicolor Turán number** `ex_k(n, H)` on `Fin n`. -/
noncomputable def multicolorTuranNumber {W : Type*} (k n : ℕ) (H : MultiGraph W) : ℕ :=
  sSup {m : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
    ¬ HasMulticoloredCopy G H ∧ multicolorEdgeCount G = m}

lemma multicolorTuranNumber_def {W : Type*} (k n : ℕ) (H : MultiGraph W) :
    multicolorTuranNumber k n H = sSup {m : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
      ¬ HasMulticoloredCopy G H ∧ multicolorEdgeCount G = m} := by rfl

/-- `IsMulticolorExtremal G H`: `G` is multicolored-`H`-free and maximizes `multicolorEdgeCount`. -/
def IsMulticolorExtremal {k : ℕ} {V W : Type*} [Fintype V] (G : Fin k → SimpleGraph V)
    (H : MultiGraph W) : Prop :=
  ¬ HasMulticoloredCopy G H ∧
    ∀ G' : Fin k → SimpleGraph V, ¬ HasMulticoloredCopy G' H →
      multicolorEdgeCount G' ≤ multicolorEdgeCount G

lemma isMulticolorExtremal_def {k : ℕ} {V W : Type*} [Fintype V] (G : Fin k → SimpleGraph V)
    (H : MultiGraph W) : IsMulticolorExtremal G H = (¬ HasMulticoloredCopy G H ∧
      ∀ G' : Fin k → SimpleGraph V, ¬ HasMulticoloredCopy G' H →
        multicolorEdgeCount G' ≤ multicolorEdgeCount G) := by rfl

@[grind =] lemma isMulticolorExtremal_iff {k : ℕ} {V W : Type*} [Fintype V]
    (G : Fin k → SimpleGraph V) (H : MultiGraph W) : IsMulticolorExtremal G H ↔
      ¬ HasMulticoloredCopy G H ∧ ∀ G' : Fin k → SimpleGraph V,
        ¬ HasMulticoloredCopy G' H → multicolorEdgeCount G' ≤ multicolorEdgeCount G := by
  exact Iff.rfl

private lemma bddAbove_multicolorEdgeCount_set {k : ℕ} {V W : Type*} [Fintype V]
    (H : MultiGraph W) : BddAbove {m : ℕ | ∃ G : Fin k → SimpleGraph V,
      ¬ HasMulticoloredCopy G H ∧ multicolorEdgeCount G = m} :=
  ⟨k * (Fintype.card V).choose 2, fun _ ⟨G, _, hEq⟩ ↦ hEq ▸ multicolorEdgeCount_le_mul_choose_two G⟩

/-- Every multicolored-`H`-free `k`-coloring on `Fin n` has at most `multicolorTuranNumber k n H`
edges. -/
lemma multicolorEdgeCount_le_multicolorTuranNumber {k n : ℕ} {W : Type*}
    {G : Fin k → SimpleGraph (Fin n)} {H : MultiGraph W} (hfree : ¬ HasMulticoloredCopy G H) :
    multicolorEdgeCount G ≤ multicolorTuranNumber k n H :=
  le_csSup (bddAbove_multicolorEdgeCount_set H) ⟨G, hfree, rfl⟩

/-- On `Fin n`, `IsMulticolorExtremal G H` holds iff `G` is multicolored-`H`-free and achieves
`multicolorTuranNumber k n H`. -/
lemma isMulticolorExtremal_fin_iff {k n : ℕ} {W : Type*} {G : Fin k → SimpleGraph (Fin n)}
    {H : MultiGraph W} : IsMulticolorExtremal G H ↔
      ¬ HasMulticoloredCopy G H ∧ multicolorEdgeCount G = multicolorTuranNumber k n H :=
  ⟨fun ⟨hf, hm⟩ ↦ ⟨hf, le_antisymm (multicolorEdgeCount_le_multicolorTuranNumber hf)
      (csSup_le ⟨_, G, hf, rfl⟩ fun _ ⟨G', hf', hEq⟩ ↦ hEq ▸ hm G' hf')⟩,
   fun ⟨hf, hEq⟩ ↦ ⟨hf, fun _ hf' ↦ hEq ▸ multicolorEdgeCount_le_multicolorTuranNumber hf'⟩⟩

/-- Whenever at least one multicolored-`H`-free `k`-coloring exists on a finite `V`, a
`k`-extremal coloring exists. -/
lemma exists_isMulticolorExtremal_of_exists_free {k : ℕ} {V W : Type*} [Fintype V]
    {H : MultiGraph W} (hG₀ : ∃ G₀ : Fin k → SimpleGraph V, ¬ HasMulticoloredCopy G₀ H) :
    ∃ G : Fin k → SimpleGraph V, IsMulticolorExtremal G H := by
  obtain ⟨G₀, hfree₀⟩ := hG₀
  obtain ⟨G, hfree, hEq⟩ := Nat.sSup_mem (s := {m : ℕ | ∃ G : Fin k → SimpleGraph V,
    ¬ HasMulticoloredCopy G H ∧ multicolorEdgeCount G = m})
    ⟨multicolorEdgeCount G₀, G₀, hfree₀, rfl⟩ (bddAbove_multicolorEdgeCount_set H)
  exact ⟨G, hfree, fun G' hf' ↦ hEq ▸ le_csSup (bddAbove_multicolorEdgeCount_set H) ⟨G', hf', rfl⟩⟩

/-- `IsTuranMulticolor p G` asserts all colors equal some `F ≃g turanGraph (Fintype.card V) p`. -/
def IsTuranMulticolor {k : ℕ} {V : Type*} (p : ℕ) [Fintype V] (G : Fin k → SimpleGraph V) : Prop :=
  ∃ F : SimpleGraph V, Nonempty (F ≃g turanGraph (Fintype.card V) p) ∧ ∀ c : Fin k, G c = F

lemma isTuranMulticolor_def {k : ℕ} {V : Type*} (p : ℕ) [Fintype V]
    (G : Fin k → SimpleGraph V) : IsTuranMulticolor p G =
      ∃ F : SimpleGraph V, Nonempty (F ≃g turanGraph (Fintype.card V) p) ∧ ∀ c, G c = F := by rfl

@[grind =] lemma isTuranMulticolor_iff {k : ℕ} {V : Type*} (p : ℕ) [Fintype V]
    (G : Fin k → SimpleGraph V) : IsTuranMulticolor p G ↔
      ∃ F : SimpleGraph V, Nonempty (F ≃g turanGraph (Fintype.card V) p) ∧ ∀ c, G c = F := by
  exact Iff.rfl

/-- Every `p`-Turán multicoloring on `V` has `k * turanNumber (Fintype.card V) p` total edges. -/
lemma multicolorEdgeCount_of_isTuranMulticolor {k p : ℕ} {V : Type*} [Fintype V]
    {G : Fin k → SimpleGraph V} (hG : IsTuranMulticolor p G) :
    multicolorEdgeCount G = k * turanNumber (Fintype.card V) p := by
  classical
  obtain ⟨F, ⟨φ⟩, hEq⟩ := hG
  rw [funext hEq, multicolorEdgeCount_const, φ.card_edgeFinset_eq]

private lemma not_hasMulticoloredCopy_comp {k ℓ : ℕ} {V W : Type*} {G : Fin ℓ → SimpleGraph V}
    {H : MultiGraph W} (ι : Fin k ↪ Fin ℓ) (hfree : ¬ HasMulticoloredCopy G H) :
    ¬ HasMulticoloredCopy (G ∘ ι) H := fun ⟨ϕ, C, hdisj, hcard, hmem⟩ ↦
  hfree ⟨ϕ, fun p ↦ (C p).map ι, fun _ _ hpq ↦ disjoint_map_emb ι (hdisj hpq),
    fun p ↦ by rw [card_map, hcard],
    fun p c hc ↦ by obtain ⟨i, hi, rfl⟩ := mem_map.mp hc; exact hmem p i hi⟩

/-- **Large-`k` lifting of identical-copy extremal colorings**
(Keevash–Saks–Sudakov–Verstraëte, 2004, Proposition 2.5). -/
theorem exists_iso_const_of_isMulticolorExtremal_of_le {k ℓ : ℕ} {V W : Type*} [Fintype V]
    {H : MultiGraph W} {F : SimpleGraph V} (hk : 1 ≤ k) (hkℓ : k ≤ ℓ)
    (hF : ¬ HasMulticoloredCopy (fun _ : Fin ℓ ↦ F) H)
    (hext : ∀ G₀ : Fin k → SimpleGraph V, IsMulticolorExtremal G₀ H →
      ∃ F' : SimpleGraph V, Nonempty (F' ≃g F) ∧ ∀ c, G₀ c = F')
    {G : Fin ℓ → SimpleGraph V} (hG : IsMulticolorExtremal G H) :
    ∃ F' : SimpleGraph V, Nonempty (F' ≃g F) ∧ ∀ c, G c = F' := by
  classical
  obtain ⟨G_opt, hG_opt⟩ := exists_isMulticolorExtremal_of_exists_free
    ⟨_, not_hasMulticoloredCopy_comp (Fin.castLEEmb hkℓ) hF⟩
  obtain ⟨F_opt, ⟨φ_opt⟩, hEq_opt⟩ := hext G_opt hG_opt
  have hcount_opt : multicolorEdgeCount G_opt = k * #F.edgeFinset := by
    rw [funext hEq_opt, multicolorEdgeCount_const, φ_opt.card_edgeFinset_eq]
  have hG_lb : ℓ * #F.edgeFinset ≤ ∑ c : Fin ℓ, #(G c).edgeFinset := by
    have hle := hG.2 (fun _ : Fin ℓ ↦ F) hF
    rwa [multicolorEdgeCount_const, multicolorEdgeCount_eq_sum_card_edgeFinset] at hle
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le hk hkℓ
  have : NeZero ℓ := ⟨hℓ_pos.ne'⟩
  let shiftEmb (i : Fin ℓ) : Fin k ↪ Fin ℓ :=
    ⟨fun j ↦ i + ⟨j.val, j.isLt.trans_le hkℓ⟩,
      fun _ _ hEq ↦ Fin.ext (Fin.mk.inj (add_left_cancel hEq))⟩
  have hwin_le : ∀ i : Fin ℓ, multicolorEdgeCount (G ∘ shiftEmb i) ≤ k * #F.edgeFinset := fun i ↦
    (hG_opt.2 (G ∘ shiftEmb i) (not_hasMulticoloredCopy_comp (shiftEmb i) hG.1)).trans_eq hcount_opt
  have hsum_win :
      (∑ i : Fin ℓ, multicolorEdgeCount (G ∘ shiftEmb i)) = k * ∑ c : Fin ℓ, #(G c).edgeFinset := by
    simp_rw [multicolorEdgeCount_eq_sum_card_edgeFinset]; rw [sum_comm]
    have hinner : ∀ j : Fin k,
        (∑ i : Fin ℓ, #((G ∘ shiftEmb i) j).edgeFinset) = ∑ c : Fin ℓ, #(G c).edgeFinset :=
      fun j ↦ Fintype.sum_equiv (Equiv.addRight (⟨j.val, j.isLt.trans_le hkℓ⟩ : Fin ℓ))
        (fun i ↦ #((G ∘ shiftEmb i) j).edgeFinset) (fun c ↦ #(G c).edgeFinset) fun _ ↦ rfl
    rw [sum_congr rfl fun j _ ↦ hinner j, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hwin_eq : ∀ i : Fin ℓ, multicolorEdgeCount (G ∘ shiftEmb i) = k * #F.edgeFinset := by
    have hsum_eq : (∑ i : Fin ℓ, multicolorEdgeCount (G ∘ shiftEmb i)) =
        ∑ _i : Fin ℓ, k * #F.edgeFinset :=
      le_antisymm (sum_le_sum fun i _ ↦ hwin_le i) (by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hsum_win, mul_left_comm]
        exact Nat.mul_le_mul_left k hG_lb)
    exact fun i ↦ (sum_eq_sum_iff_of_le fun x _ ↦ hwin_le x).mp hsum_eq i (mem_univ i)
  have hwin_ext : ∀ i : Fin ℓ, IsMulticolorExtremal (G ∘ shiftEmb i) H := fun i ↦
    ⟨not_hasMulticoloredCopy_comp (shiftEmb i) hG.1, fun G' hfree' ↦
      (hG_opt.2 G' hfree').trans_eq (hcount_opt.trans (hwin_eq i).symm)⟩
  by_cases hk2 : 2 ≤ k
  · obtain ⟨F', hF'_iso, hF'_eq0⟩ := hext (G ∘ shiftEmb 0) (hwin_ext 0)
    have hstep : ∀ i : Fin ℓ, G (i + 1) = G i := fun i ↦ by
      obtain ⟨Fi, -, hFi⟩ := hext (G ∘ shiftEmb i) (hwin_ext i)
      have h0 : G (shiftEmb i ⟨0, hk⟩) = Fi := hFi ⟨0, hk⟩
      have h1 : G (shiftEmb i ⟨1, hk2⟩) = Fi := hFi ⟨1, hk2⟩
      have hs0 : shiftEmb i ⟨0, hk⟩ = i := by change i + (0 : Fin ℓ) = i; simp
      have hs1 : shiftEmb i ⟨1, hk2⟩ = i + 1 := by
        ext; simp [shiftEmb, Fin.add_def, Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega : 1 < k) hkℓ)]
      rw [hs0] at h0; rw [hs1] at h1; exact h1.trans h0.symm
    have hall : ∀ n : ℕ, (hn : n < ℓ) → G ⟨n, hn⟩ = G 0 := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm; have hm_lt : m < ℓ := Nat.lt_of_succ_lt hm
        have hadd : (⟨m, hm_lt⟩ : Fin ℓ) + 1 = ⟨m + 1, hm⟩ := by
          ext; simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < ℓ), Nat.mod_eq_of_lt hm]
        rw [← hadd, hstep ⟨m, hm_lt⟩, ih hm_lt]
    have h0 : G (shiftEmb 0 ⟨0, hk⟩) = F' := hF'_eq0 ⟨0, hk⟩
    have hs0 : shiftEmb 0 ⟨0, hk⟩ = 0 := by change (0 : Fin ℓ) + 0 = 0; simp
    rw [hs0] at h0; exact ⟨F', hF'_iso, fun c ↦ (hall c.val c.isLt).trans h0⟩
  · obtain rfl : k = 1 := by omega
    have hiso_c : ∀ c : Fin ℓ, Nonempty (G c ≃g F) := fun c ↦ by
      obtain ⟨Fc, hFc_iso, hFc⟩ := hext (G ∘ shiftEmb c) (hwin_ext c)
      have h0 : G (shiftEmb c 0) = Fc := hFc 0
      have hs0 : shiftEmb c 0 = c := by change c + (0 : Fin ℓ) = c; simp
      rw [hs0] at h0; exact h0 ▸ hFc_iso
    let G_top : Fin 1 → SimpleGraph V := fun _ ↦ ⊤
    have htop_card : #(⊤ : SimpleGraph V).edgeFinset = (Fintype.card V).choose 2 :=
      card_edgeFinset_top_eq_card_choose_two
    by_cases htop_free : ¬ HasMulticoloredCopy G_top H
    · obtain ⟨F_t, ⟨φ_t⟩, hFt⟩ := hext G_top ⟨htop_free, fun G' _ ↦
        (multicolorEdgeCount_le_mul_choose_two G').trans_eq
          (by rw [multicolorEdgeCount_const, htop_card])⟩
      obtain rfl : F_t = ⊤ := (hFt 0).symm
      refine ⟨⊤, ⟨φ_t⟩, fun c ↦ ?_⟩
      obtain ⟨φ_c⟩ := hiso_c c; rw [← edgeFinset_inj]
      exact eq_of_subset_of_card_le (edgeFinset_mono le_top)
        (Iso.card_edgeFinset_eq (φ_c.trans φ_t.symm)).ge
    · push Not at htop_free; obtain ⟨ϕ, C, hdisj, hcard, -⟩ := htop_free
      by_cases hall_empty : ∀ p : Sym2 W, C p = ∅
      · exact False.elim (hF ⟨ϕ, fun _ ↦ ∅, fun _ _ _ ↦ disjoint_bot_left,
          fun p ↦ by simp [← hcard p, hall_empty p], fun _ _ hc ↦ by simp at hc⟩)
      · push Not at hall_empty; obtain ⟨p₀, y, hy⟩ := hall_empty
        have hp₀_eq : C p₀ = {0} := by
          ext x; rw [Subsingleton.elim x 0]; simp [Subsingleton.elim y 0 ▸ hy]
        have hother : ∀ p : Sym2 W, p ≠ p₀ → C p = ∅ := fun p hp ↦ by
          have hd := hdisj hp; rw [Function.onFun, hp₀_eq, disjoint_singleton_right] at hd
          ext x; rw [Subsingleton.elim x 0]; simpa using hd
        have hF_bot : F = ⊥ := by
          by_contra hF_ne; obtain ⟨eF, heF⟩ := edgeFinset_nonempty.mpr hF_ne
          induction eF using Sym2.ind with | _ x₀ y₀ =>
          have hadj_xy : F.Adj x₀ y₀ := mem_edgeFinset.mp heF
          induction p₀ using Sym2.ind with | _ u₀ v₀ =>
          have hw_p₀ : H.mult s(u₀, v₀) = 1 := by rw [← hcard s(u₀, v₀), hp₀_eq, card_singleton]
          obtain ⟨π, hπu, hπv⟩ := permPair
            (ϕ.injective.ne (MultiGraph.ne_of_mult_pos (by omega : 0 < H.mult s(u₀, v₀))))
            hadj_xy.ne
          refine hF ⟨ϕ.trans π.toEmbedding,
            fun p ↦ if p = s(u₀, v₀) then {⟨0, hℓ_pos⟩} else ∅, ?_, ?_, ?_⟩
          · intro p₁ p₂ hp_ne; dsimp [Function.onFun]; split_ifs with h₁ h₂
            · exact absurd (h₁.trans h₂.symm) hp_ne
            · exact disjoint_bot_right
            · exact disjoint_bot_left
            · exact disjoint_bot_left
          · intro p; dsimp only; split_ifs with hp <;>
              [rw [hp, card_singleton, hw_p₀]; rw [card_empty, ← hcard p, hother p hp, card_empty]]
          · intro p c hc; dsimp only at hc; split_ifs at hc with hp
            · subst hp; simp [hπu, hπv, hadj_xy]
            · simp at hc
        subst hF_bot; refine ⟨⊥, ⟨Iso.refl⟩, fun c ↦ ?_⟩
        obtain ⟨φ_c⟩ := hiso_c c
        exact edgeFinset_eq_empty.mp (card_eq_zero.mp (by simpa using φ_c.card_edgeFinset_eq))

private lemma turanGraph_colorable (n : ℕ) {p : ℕ} (hp : 1 ≤ p) : (turanGraph n p).Colorable p :=
  ⟨Coloring.mk (fun v : Fin n ↦ ⟨v.val % p, Nat.mod_lt _ hp⟩) fun h hEq ↦ h (Fin.mk.inj hEq)⟩

private lemma not_hasMulticoloredCopy_const_of_colorable {k p : ℕ} {V W : Type*} {F : SimpleGraph V}
    {H : MultiGraph W} (hF : F.Colorable p) (hH : ¬ H.Colorable p) :
    ¬ HasMulticoloredCopy (fun _ : Fin k ↦ F) H := by
  rintro ⟨ϕ, C, -, hcard, hmem⟩; apply hH; rw [MultiGraph.colorable_iff]
  obtain ⟨cF⟩ := hF; refine ⟨cF.comp ⟨ϕ, fun {u v} huv ↦ ?_⟩⟩
  obtain ⟨c, hc⟩ := card_pos.mp (by rw [hcard]; exact huv : 0 < #(C s(u, v)))
  simpa using hmem s(u, v) c hc

/-- **Large-`k` lifting for Turán multicolorings**. -/
theorem isTuranMulticolor_of_le_colors {k ℓ p : ℕ} {V W : Type*} [Fintype V]
    {H : MultiGraph W} (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) (hp : 1 ≤ p) (hH : ¬ H.Colorable p)
    (hext : ∀ G₀ : Fin k → SimpleGraph V, IsMulticolorExtremal G₀ H → IsTuranMulticolor p G₀)
    {G : Fin ℓ → SimpleGraph V} (hG : IsMulticolorExtremal G H) : IsTuranMulticolor p G := by
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let F : SimpleGraph V := (turanGraph (Fintype.card V) p).comap eV
  have hF_iso : F ≃g turanGraph (Fintype.card V) p := ⟨eV, Iff.rfl⟩
  obtain ⟨cT⟩ := turanGraph_colorable (Fintype.card V) hp
  obtain ⟨F', ⟨φ'⟩, hEq⟩ := exists_iso_const_of_isMulticolorExtremal_of_le hk hkℓ
    (not_hasMulticoloredCopy_const_of_colorable ⟨cT.comp hF_iso.toHom⟩ hH)
    (fun G₀ hG₀ ↦ let ⟨F', ⟨φ'⟩, h⟩ := hext G₀ hG₀; ⟨F', ⟨φ'.trans hF_iso.symm⟩, h⟩) hG
  exact ⟨F', ⟨φ'.trans hF_iso⟩, hEq⟩

end UniquenessAndExtremal

/-! ### 6. Benchmark Bounds and the KSSV Color-Critical Conjecture -/

section BenchmarksAndConjecture

/-- When `k < H.edgeCount`, `ex_k(n, H) = k * n.choose 2`. -/
theorem multicolorTuranNumber_eq_of_lt_edgeCount {W : Type*} [Fintype W] {k n : ℕ}
    {H : MultiGraph W} (hk : k < H.edgeCount) :
    multicolorTuranNumber k n H = k * n.choose 2 := by
  let G_top : Fin k → SimpleGraph (Fin n) := fun _ ↦ ⊤
  have hfree : ¬ HasMulticoloredCopy G_top H := by
    rintro ⟨-, C, hdisj, hcard, -⟩
    have hsum : H.edgeCount = #(univ.biUnion C) := by
      rw [MultiGraph.edgeCount_def]; simp_rw [← hcard]
      exact (card_biUnion fun _ _ _ _ hne ↦ hdisj hne).symm
    have hle : #(univ.biUnion C) ≤ k := (card_le_univ _).trans_eq (by simp)
    omega
  have hcount : multicolorEdgeCount G_top = k * n.choose 2 := by
    rw [multicolorEdgeCount_const, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  refine le_antisymm (csSup_le ⟨multicolorEdgeCount G_top, G_top, hfree, rfl⟩ ?_)
    (hcount ▸ multicolorEdgeCount_le_multicolorTuranNumber hfree)
  rintro _ ⟨G, -, rfl⟩; simpa [Fintype.card_fin] using multicolorEdgeCount_le_mul_choose_two G

/-- Natural complete-graph lower bound `(e(H) - 1) * n.choose 2 ≤ ex_k(n, H)`. -/
theorem choose_two_mul_le_multicolorTuranNumber {W : Type*} [Fintype W] {k n : ℕ}
    {H : MultiGraph W} (hH : 0 < H.edgeCount) (hk : H.edgeCount - 1 ≤ k) :
    (H.edgeCount - 1) * n.choose 2 ≤ multicolorTuranNumber k n H := by
  let m := H.edgeCount - 1
  let G₀ : Fin k → SimpleGraph (Fin n) := completeMulticolor k m (Fin n)
  have hfree : ¬ HasMulticoloredCopy G₀ H := by
    rintro ⟨_, C, hdisj, hcard, hmem⟩
    have hsum : H.edgeCount = #(univ.biUnion C) := by
      rw [MultiGraph.edgeCount_def]; simp_rw [← hcard]
      exact (card_biUnion fun _ _ _ _ hne ↦ hdisj hne).symm
    have hsub : univ.biUnion C ⊆ univ.filter (fun c : Fin k ↦ c.val < m) := by
      intro c hc; obtain ⟨p, -, hcp⟩ := mem_biUnion.mp hc; have hedge := hmem p c hcp
      by_cases hlt : c.val < m <;> [exact mem_filter.mpr ⟨mem_univ c, hlt⟩; simp [G₀, hlt] at hedge]
    have := (card_le_card hsub).trans_eq (card_fin_filter_val_lt k m)
    have := Nat.min_eq_left hk; omega
  have hcount : multicolorEdgeCount G₀ = m * n.choose 2 := by
    simpa [G₀, Fintype.card_fin] using multicolorEdgeCount_completeMulticolor (V := Fin n) hk
  exact hcount ▸ multicolorEdgeCount_le_multicolorTuranNumber hfree

/-- Natural Turán lower bound `k * turanNumber n p ≤ ex_k(n, H)` when `¬ H.Colorable p`. -/
theorem mul_turanNumber_le_multicolorTuranNumber {W : Type*} {k n p : ℕ} {H : MultiGraph W}
    (hp : 1 ≤ p) (hH : ¬ H.Colorable p) :
    k * turanNumber n p ≤ multicolorTuranNumber k n H :=
  (multicolorEdgeCount_const (turanGraph n p)) ▸
    multicolorEdgeCount_le_multicolorTuranNumber
      (not_hasMulticoloredCopy_const_of_colorable (turanGraph_colorable n hp) hH)

/-- Phase-transition color threshold `k*(r, h) = ((r - 1) / (r - 2)) * (h - 1)`. -/
noncomputable def criticalColorThreshold (r h : ℕ) : ℝ :=
  ((r : ℝ) - 1) / ((r : ℝ) - 2) * ((h : ℝ) - 1)

lemma criticalColorThreshold_def (r h : ℕ) :
    criticalColorThreshold r h = ((r : ℝ) - 1) / ((r : ℝ) - 2) * ((h : ℝ) - 1) := by rfl

@[simp] lemma criticalColorThreshold_three_three : criticalColorThreshold 3 3 = 4 := by
  rw [criticalColorThreshold_def]; norm_num

/-- **Keevash–Saks–Sudakov–Verstraëte multicolor Turán property for a fixed graph `H`**
(Discrete Appl. Math. **138** (2004), 379–386, Conjecture 1.3). -/
def MulticolorTuranConjectureFor {W : Type*} [Fintype W] (H : SimpleGraph W) : Prop :=
  let h := (MultiGraph.ofSimpleGraph H).edgeCount; let r := H.chromaticNumber.toNat
  ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ ⦃n k : ℕ⦄, n₀ ≤ n → h ≤ k →
    (∀ G : Fin k → SimpleGraph (Fin n), IsMulticolorExtremal G (MultiGraph.ofSimpleGraph H) →
      ((k : ℝ) < criticalColorThreshold r h → IsCompleteMulticolor (h - 1) G) ∧
      (criticalColorThreshold r h ≤ (k : ℝ) → IsTuranMulticolor (r - 1) G)) ∧
    (((k : ℝ) < criticalColorThreshold r h →
        multicolorTuranNumber k n (MultiGraph.ofSimpleGraph H) = (h - 1) * n.choose 2) ∧
      (criticalColorThreshold r h ≤ (k : ℝ) →
        multicolorTuranNumber k n (MultiGraph.ofSimpleGraph H) = k * turanNumber n (r - 1)))

lemma multicolorTuranConjectureFor_def {W : Type*} [Fintype W] (H : SimpleGraph W) :
    MulticolorTuranConjectureFor H =
      (let h := (MultiGraph.ofSimpleGraph H).edgeCount; let r := H.chromaticNumber.toNat
       ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ ⦃n k : ℕ⦄, n₀ ≤ n → h ≤ k →
         (∀ G : Fin k → SimpleGraph (Fin n),
             IsMulticolorExtremal G (MultiGraph.ofSimpleGraph H) →
           ((k : ℝ) < criticalColorThreshold r h → IsCompleteMulticolor (h - 1) G) ∧
           (criticalColorThreshold r h ≤ (k : ℝ) → IsTuranMulticolor (r - 1) G)) ∧
         (((k : ℝ) < criticalColorThreshold r h →
             multicolorTuranNumber k n (MultiGraph.ofSimpleGraph H) = (h - 1) * n.choose 2) ∧
           (criticalColorThreshold r h ≤ (k : ℝ) →
             multicolorTuranNumber k n (MultiGraph.ofSimpleGraph H) =
               k * turanNumber n (r - 1)))) := by rfl

@[grind =] lemma multicolorTuranConjectureFor_iff {W : Type*} [Fintype W]
    (H : SimpleGraph W) : MulticolorTuranConjectureFor H ↔
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ ⦃n k : ℕ⦄, n₀ ≤ n → (MultiGraph.ofSimpleGraph H).edgeCount ≤ k →
        (∀ G : Fin k → SimpleGraph (Fin n),
            IsMulticolorExtremal G (MultiGraph.ofSimpleGraph H) →
          ((k : ℝ) < criticalColorThreshold H.chromaticNumber.toNat
              (MultiGraph.ofSimpleGraph H).edgeCount →
              IsCompleteMulticolor ((MultiGraph.ofSimpleGraph H).edgeCount - 1) G) ∧
          (criticalColorThreshold H.chromaticNumber.toNat
              (MultiGraph.ofSimpleGraph H).edgeCount ≤ (k : ℝ) →
              IsTuranMulticolor (H.chromaticNumber.toNat - 1) G)) ∧
        (((k : ℝ) < criticalColorThreshold H.chromaticNumber.toNat
              (MultiGraph.ofSimpleGraph H).edgeCount →
            multicolorTuranNumber k n (MultiGraph.ofSimpleGraph H) =
              ((MultiGraph.ofSimpleGraph H).edgeCount - 1) * n.choose 2) ∧
          (criticalColorThreshold H.chromaticNumber.toNat
              (MultiGraph.ofSimpleGraph H).edgeCount ≤ (k : ℝ) →
            multicolorTuranNumber k n (MultiGraph.ofSimpleGraph H) =
              k * turanNumber n (H.chromaticNumber.toNat - 1))) := by exact Iff.rfl

/-- Sufficiency of the extremal-coloring dichotomy for `MulticolorTuranConjectureFor H` when `H`
contains at least one edge. -/
theorem multicolorTuranConjectureFor_of_extremal {W : Type*} [Fintype W] {H : SimpleGraph W}
    {u v : W} (huv : H.Adj u v) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hext : ∀ ⦃n k : ℕ⦄, n₀ ≤ n → (MultiGraph.ofSimpleGraph H).edgeCount ≤ k →
      ∀ G : Fin k → SimpleGraph (Fin n), IsMulticolorExtremal G (MultiGraph.ofSimpleGraph H) →
        ((k : ℝ) < criticalColorThreshold H.chromaticNumber.toNat
            (MultiGraph.ofSimpleGraph H).edgeCount →
            IsCompleteMulticolor ((MultiGraph.ofSimpleGraph H).edgeCount - 1) G) ∧
        (criticalColorThreshold H.chromaticNumber.toNat
            (MultiGraph.ofSimpleGraph H).edgeCount ≤ (k : ℝ) →
            IsTuranMulticolor (H.chromaticNumber.toNat - 1) G)) :
    MulticolorTuranConjectureFor H := by
  refine ⟨n₀, hn₀, fun {n k} hn hk ↦ ⟨hext hn hk, ?_⟩⟩
  have hbot : ¬ HasMulticoloredCopy (fun _ : Fin k ↦ (⊥ : SimpleGraph (Fin n)))
      (MultiGraph.ofSimpleGraph H) := by
    rintro ⟨_, C, -, hcard, hmem⟩
    obtain ⟨c, hc⟩ := card_pos.mp
      (by rw [hcard, MultiGraph.ofSimpleGraph_mult_mk_of_adj huv]; omega : 0 < #(C s(u, v)))
    simpa using hmem s(u, v) c hc
  obtain ⟨G, hG⟩ := exists_isMulticolorExtremal_of_exists_free ⟨_, hbot⟩
  have hEq := (isMulticolorExtremal_fin_iff.mp hG).2
  obtain ⟨hlow, hhigh⟩ := hext hn hk G hG
  exact ⟨fun hlt ↦ hEq.symm.trans ((multicolorEdgeCount_of_isCompleteMulticolor (hlow hlt)).trans
      (by rw [Fintype.card_fin])),
    fun hge ↦ hEq.symm.trans ((multicolorEdgeCount_of_isTuranMulticolor (hhigh hge)).trans
      (by rw [Fintype.card_fin]))⟩

/-- **Keevash–Saks–Sudakov–Verstraëte Color-Critical Multicolor Turán Conjecture (2004)**:
every finite edge-critical graph `H` on `Fin s` with chromatic number `r ≥ 3` satisfies
`MulticolorTuranConjectureFor H` (P. Keevash, M. Saks, B. Sudakov, and J. Verstraëte,
*Multicolour Turán problems*, Discrete Appl. Math. **138** (2004), 379–386, Conjecture 1.3). -/
def MulticolorTuranConjecture : Prop :=
  ∀ ⦃s r : ℕ⦄ (H : SimpleGraph (Fin s)),
    3 ≤ r → H.chromaticNumber = (r : ℕ∞) → H.IsEdgeCritical → MulticolorTuranConjectureFor H

lemma multicolorTuranConjecture_def :
    MulticolorTuranConjecture = ∀ ⦃s r : ℕ⦄ (H : SimpleGraph (Fin s)),
      3 ≤ r → H.chromaticNumber = (r : ℕ∞) → H.IsEdgeCritical →
        MulticolorTuranConjectureFor H := by
  rfl

@[grind =] lemma multicolorTuranConjecture_iff :
    MulticolorTuranConjecture ↔ ∀ ⦃s r : ℕ⦄ (H : SimpleGraph (Fin s)),
      3 ≤ r → H.chromaticNumber = (r : ℕ∞) → H.IsEdgeCritical →
        MulticolorTuranConjectureFor H := by
  exact Iff.rfl

end BenchmarksAndConjecture

end PaperLib.SimpleGraph
