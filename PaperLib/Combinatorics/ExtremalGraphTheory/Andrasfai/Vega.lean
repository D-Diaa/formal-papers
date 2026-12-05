module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Brandt

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vega Graphs, Proper Blow-Ups, and Regular Triangle-Free Constructions

This module develops proper, weighted, and balanced graph blow-ups together with the
Brandt–Pisanski Vega graphs `Υ_i^{μν}` (`PaperLib.SimpleGraph.vegaGraph i μ ν`), their integer
vertex weights and `k`-regular blow-ups `G_i^{μν}`
(`PaperLib.SimpleGraph.vegaRegularBlowup i μ ν`), and unconditional proper blow-up
characterizations for bipartite maximal triangle-free graphs and `cycleGraph 5` on `SimpleGraph`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.SimpleGraph.IsProperBlowupOf`, `PaperLib.SimpleGraph.IsProperBlowup`,
  `PaperLib.SimpleGraph.weightedBlowup`, `PaperLib.SimpleGraph.balancedBlowup`,
  `PaperLib.SimpleGraph.weightedBlowupConstIsoBalancedBlowup`: proper, weighted, and balanced
  graph blow-ups.
- `PaperLib.SimpleGraph.VegaVertex`, `PaperLib.SimpleGraph.vegaGraphBase`,
  `PaperLib.SimpleGraph.VegaPresent`, `PaperLib.SimpleGraph.VegaSubvertex`,
  `PaperLib.SimpleGraph.vegaGraph`, `PaperLib.SimpleGraph.vegaGraphZeroZeroIsoBase`,
  `PaperLib.SimpleGraph.grotzschIsoVegaTwoOneOne`, `PaperLib.SimpleGraph.vegaTwoOneOneHom`:
  Brandt–Pisanski Vega graphs `Υ_i^{μν}` and canonical morphisms.
- `PaperLib.SimpleGraph.vegaWeight00`, `PaperLib.SimpleGraph.vegaDiffF`,
  `PaperLib.SimpleGraph.vegaDiffG`, `PaperLib.SimpleGraph.vegaSignedWeight`,
  `PaperLib.SimpleGraph.vegaWeight`, `PaperLib.SimpleGraph.vegaRegularBlowup`: Brandt–Pisanski
  integer weights and `k`-regular Vega blow-ups `G_i^{μν}`.

## Main results

- `PaperLib.SimpleGraph.card_weightedBlowup`, `PaperLib.SimpleGraph.degree_weightedBlowup`,
  `PaperLib.SimpleGraph.degree_balancedBlowup`, `PaperLib.SimpleGraph.minDegree_balancedBlowup`,
  `PaperLib.SimpleGraph.maxDegree_balancedBlowup`: order and degree formulas for blow-ups.
- `PaperLib.SimpleGraph.cliqueFree_three_vegaGraph`,
  `PaperLib.SimpleGraph.chromaticNumber_vegaGraph`: triangle-freeness and exact chromatic number
  `4` for `vegaGraph i μ ν` (`2 ≤ i`).
- `PaperLib.SimpleGraph.sum_vegaWeight`, `PaperLib.SimpleGraph.sum_neighborFinset_vegaWeight`,
  `PaperLib.SimpleGraph.isRegularOfDegree_vegaRegularBlowup`: weight sums and regularity of
  `G_i^{μν}`.
- `PaperLib.SimpleGraph.isProperBlowup_andrasfaiGraph_one_of_colorable_two`,
  `PaperLib.SimpleGraph.isProperBlowup_cycleGraph_five_andrasfaiGraph_two`,
  `PaperLib.SimpleGraph.brandtThomasse_conclusion_cycleGraph_five`: unconditional proper blow-up
  characterizations for `2`-colorable maximal triangle-free graphs and `cycleGraph 5`.

## References

* B. Andrásfai, P. Erdős, and V. T. Sós, *On the connection between chromatic number, maximal
  clique and minimal degree of a graph*, Discrete Math. **8** (1974), 205–218,
  `doi:10.1016/0012-365x(74)90133-2`.
* S. Brandt and T. Pisanski, *Another Infinite Sequence of Dense Triangle-Free Graphs*, Electron.
  J. Combin. **5** (1998), `doi:10.37236/1381`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, New York,
  1998, `doi:10.1007/978-1-4612-0619-4`.
* S. Brandt, *On the Structure of Dense Triangle-Free Graphs*, Combin. Probab. Comput. **8**
  (1999), 237–245, `doi:10.1017/s0963548399003831`.
* S. Jukna, *Extremal Combinatorics*, Springer, Berlin, 2011, `doi:10.1007/978-3-642-17364-6`.

## Tags

Vega graph, graph blow-up, triangle-free graph, Brandt–Thomassé theorem, extremal graph theory
-/

public section

open SimpleGraph Finset

namespace PaperLib.SimpleGraph

/-! ### 1. Proper, Weighted, and Balanced Graph Blow-Ups -/

section ProperBlowup
variable {U V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {F : SimpleGraph W}

/-- `G` is a *proper blow-up* of `H` along `f` if `IsBlowupOf G H f` and `f` is surjective. -/
def IsProperBlowupOf (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  IsBlowupOf G H f ∧ Function.Surjective f

theorem isProperBlowupOf_def (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    IsProperBlowupOf G H f = (IsBlowupOf G H f ∧ Function.Surjective f) := by rfl

@[simp] theorem isProperBlowupOf_iff {f : V → W} :
    IsProperBlowupOf G H f ↔ IsBlowupOf G H f ∧ Function.Surjective f := Iff.rfl

theorem IsProperBlowupOf.isBlowupOf {f : V → W} (h : IsProperBlowupOf G H f) : IsBlowupOf G H f :=
  h.1

theorem IsProperBlowupOf.surjective {f : V → W} (h : IsProperBlowupOf G H f) :
    Function.Surjective f := h.2

/-- Proper blow-up maps compose. -/
theorem IsProperBlowupOf.comp {G' : SimpleGraph U} {f : U → V} {g : V → W}
    (hf : IsProperBlowupOf G' G f) (hg : IsProperBlowupOf G H g) :
    IsProperBlowupOf G' H (g ∘ f) := ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩

/-- `G` is a *proper blow-up* of `H` if a surjective blow-up map `V → W` exists. -/
def IsProperBlowup (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : V → W, IsProperBlowupOf G H f

theorem isProperBlowup_def (G : SimpleGraph V) (H : SimpleGraph W) :
    IsProperBlowup G H = ∃ f : V → W, IsProperBlowupOf G H f := by rfl

theorem isProperBlowup_iff : IsProperBlowup G H ↔ ∃ f : V → W, IsProperBlowupOf G H f :=
  Iff.rfl

/-- Every graph is a proper blow-up of itself via `id`. -/
theorem isProperBlowup_refl (G : SimpleGraph V) : IsProperBlowup G G :=
  ⟨id, ⟨isBlowupOf_iff.mpr fun _ _ ↦ Iff.rfl, Function.surjective_id⟩⟩

theorem IsProperBlowup.isBlowup (h : IsProperBlowup G H) : IsBlowup G H :=
  let ⟨f, hf⟩ := h; isBlowup_iff.mpr ⟨f, hf.1⟩

/-- Transitivity of `PaperLib.SimpleGraph.IsProperBlowup`. -/
theorem IsProperBlowup.trans {G' : SimpleGraph U} (h1 : IsProperBlowup G' G)
    (h2 : IsProperBlowup G H) : IsProperBlowup G' H :=
  let ⟨f, hf⟩ := h1; let ⟨g, hg⟩ := h2; ⟨g ∘ f, hf.comp hg⟩

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsProperBlowup` in both
arguments. -/
theorem IsProperBlowup.congr {W' : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    {H₁ : SimpleGraph W} {H₂ : SimpleGraph W'} (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    IsProperBlowup G₁ H₁ ↔ IsProperBlowup G₂ H₂ := by
  refine ⟨fun ⟨f, hf, hs⟩ ↦ ⟨eH ∘ f ∘ eG.symm, isBlowupOf_iff.mpr fun u v ↦ ?_,
    eH.surjective.comp (hs.comp eG.symm.surjective)⟩, fun ⟨f, hf, hs⟩ ↦
    ⟨eH.symm ∘ f ∘ eG, isBlowupOf_iff.mpr fun u v ↦ ?_,
    eH.symm.surjective.comp (hs.comp eG.surjective)⟩⟩
  · simp only [Function.comp_apply, eH.map_rel_iff]
    rw [← hf.adj_iff, eG.symm.map_rel_iff]
  · simp only [Function.comp_apply, eH.symm.map_rel_iff]
    rw [← hf.adj_iff, eG.map_rel_iff]

/-- The *weighted blow-up* of `F : SimpleGraph W` with vertex multiplicities `w : W → ℕ`. -/
def weightedBlowup (F : SimpleGraph W) (w : W → ℕ) : SimpleGraph (Σ z : W, Fin (w z)) :=
  F.comap Sigma.fst

theorem weightedBlowup_def (F : SimpleGraph W) (w : W → ℕ) :
    weightedBlowup F w = F.comap Sigma.fst := by rfl

@[simp] theorem weightedBlowup_adj {w : W → ℕ} {x y : Σ z : W, Fin (w z)} :
    (weightedBlowup F w).Adj x y ↔ F.Adj x.1 y.1 := Iff.rfl

/-- Decidable adjacency on `weightedBlowup F w`. -/
instance instDecidableRelWeightedBlowupAdj (w : W → ℕ) [DecidableRel F.Adj] :
    DecidableRel (weightedBlowup F w).Adj := fun _ _ ↦ decidable_of_iff _ weightedBlowup_adj.symm

theorem isBlowupOf_weightedBlowup (F : SimpleGraph W) (w : W → ℕ) :
    IsBlowupOf (weightedBlowup F w) F Sigma.fst := isBlowupOf_comap F Sigma.fst

/-- When `∀ z, 0 < w z`, `Sigma.fst` exhibits `weightedBlowup F w` as a proper blow-up of `F`. -/
theorem isProperBlowupOf_weightedBlowup {w : W → ℕ} (hw : ∀ z, 0 < w z) :
    IsProperBlowupOf (weightedBlowup F w) F Sigma.fst :=
  ⟨isBlowupOf_weightedBlowup F w, fun z ↦ ⟨⟨z, ⟨0, hw z⟩⟩, rfl⟩⟩

theorem isProperBlowup_weightedBlowup {w : W → ℕ} (hw : ∀ z, 0 < w z) :
    IsProperBlowup (weightedBlowup F w) F := ⟨Sigma.fst, isProperBlowupOf_weightedBlowup hw⟩

/-- Vertex count of `weightedBlowup F w` on a finite base type `W`. -/
theorem card_weightedBlowup [Fintype W] (w : W → ℕ) :
    Fintype.card (Σ z : W, Fin (w z)) = ∑ z : W, w z := by simp

/-- Degree of `x` in `weightedBlowup F w` as the weight sum over `F.neighborFinset x.1`. -/
theorem degree_weightedBlowup [Fintype W] [DecidableRel F.Adj] (w : W → ℕ)
    (x : Σ z : W, Fin (w z)) :
    (weightedBlowup F w).degree x = ∑ z ∈ F.neighborFinset x.1, w z := by
  classical
  have hset : (weightedBlowup F w).neighborFinset x =
      (F.neighborFinset x.1).sigma (fun _ ↦ Finset.univ) := by ext y; simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_sigma]; simp

/-- The `p`-*balanced blow-up* of `F : SimpleGraph W` on `W × Fin p`. -/
def balancedBlowup (F : SimpleGraph W) (p : ℕ) : SimpleGraph (W × Fin p) := F.comap Prod.fst

theorem balancedBlowup_def (F : SimpleGraph W) (p : ℕ) :
    balancedBlowup F p = F.comap Prod.fst := by rfl

@[simp] theorem balancedBlowup_adj {p : ℕ} {x y : W × Fin p} :
    (balancedBlowup F p).Adj x y ↔ F.Adj x.1 y.1 := Iff.rfl

/-- Decidable adjacency on `balancedBlowup F p`. -/
instance instDecidableRelBalancedBlowupAdj (p : ℕ) [DecidableRel F.Adj] :
    DecidableRel (balancedBlowup F p).Adj := fun _ _ ↦ decidable_of_iff _ balancedBlowup_adj.symm

theorem isBlowupOf_balancedBlowup (F : SimpleGraph W) (p : ℕ) :
    IsBlowupOf (balancedBlowup F p) F Prod.fst := isBlowupOf_comap F Prod.fst

theorem isProperBlowupOf_balancedBlowup {p : ℕ} (hp : 0 < p) :
    IsProperBlowupOf (balancedBlowup F p) F Prod.fst :=
  ⟨isBlowupOf_balancedBlowup F p, fun z ↦ ⟨(z, ⟨0, hp⟩), rfl⟩⟩

theorem isProperBlowup_balancedBlowup {p : ℕ} (hp : 0 < p) :
    IsProperBlowup (balancedBlowup F p) F := ⟨Prod.fst, isProperBlowupOf_balancedBlowup hp⟩

/-- Canonical graph isomorphism `weightedBlowup F (fun _ ↦ p) ≃g balancedBlowup F p`. -/
def weightedBlowupConstIsoBalancedBlowup (F : SimpleGraph W) (p : ℕ) :
    weightedBlowup F (fun _ ↦ p) ≃g balancedBlowup F p :=
  { toEquiv := Equiv.sigmaEquivProd W (Fin p), map_rel_iff' := Iff.rfl }

@[simp] theorem weightedBlowupConstIsoBalancedBlowup_apply (F : SimpleGraph W) (p : ℕ)
    (x : Σ _ : W, Fin p) : weightedBlowupConstIsoBalancedBlowup F p x = (x.1, x.2) := by rfl

@[simp] theorem weightedBlowupConstIsoBalancedBlowup_symm_apply (F : SimpleGraph W) (p : ℕ)
    (x : W × Fin p) : (weightedBlowupConstIsoBalancedBlowup F p).symm x = ⟨x.1, x.2⟩ := by rfl

/-- Degree of `(v, r)` in `balancedBlowup F p` equals `p * F.degree v`. -/
theorem degree_balancedBlowup [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] (p : ℕ)
    (x : W × Fin p) : (balancedBlowup F p).degree x = p * F.degree x.1 := by
  rw [← (weightedBlowupConstIsoBalancedBlowup F p).symm.degree_eq x,
    weightedBlowupConstIsoBalancedBlowup_symm_apply, degree_weightedBlowup]
  simp [card_neighborFinset_eq_degree, Nat.mul_comm]

/-- For `0 < p`, the minimum degree of `balancedBlowup F p` equals `p * F.minDegree`. -/
theorem minDegree_balancedBlowup [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {p : ℕ}
    (hp : 0 < p) : (balancedBlowup F p).minDegree = p * F.minDegree := by
  rcases isEmpty_or_nonempty W with _ | _
  · have : IsEmpty (W × Fin p) := inferInstance; simp
  · have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩; obtain ⟨v₀, hv₀⟩ := F.exists_minimal_degree_vertex
    refine le_antisymm ?_ ((balancedBlowup F p).le_minDegree_of_forall_le_degree _ fun x ↦ ?_)
    · simpa [degree_balancedBlowup, ← hv₀] using
        (balancedBlowup F p).minDegree_le_degree (v₀, ⟨0, hp⟩)
    · rw [degree_balancedBlowup]; exact Nat.mul_le_mul_left p (F.minDegree_le_degree x.1)

/-- For `0 < p`, the maximum degree of `balancedBlowup F p` equals `p * F.maxDegree`. -/
theorem maxDegree_balancedBlowup [Fintype W] {F : SimpleGraph W} [DecidableRel F.Adj] {p : ℕ}
    (hp : 0 < p) : (balancedBlowup F p).maxDegree = p * F.maxDegree := by
  rcases isEmpty_or_nonempty W with _ | _
  · have : IsEmpty (W × Fin p) := inferInstance; simp
  · obtain ⟨v₀, hv₀⟩ := F.exists_maximal_degree_vertex
    refine le_antisymm ((balancedBlowup F p).maxDegree_le_of_forall_degree_le _ fun x ↦ ?_) ?_
    · rw [degree_balancedBlowup]; exact Nat.mul_le_mul_left p (F.degree_le_maxDegree x.1)
    · simpa [degree_balancedBlowup, ← hv₀] using
        (balancedBlowup F p).degree_le_maxDegree (v₀, ⟨0, hp⟩)
end ProperBlowup

/-! ### 2. Vega Graphs `Υ_i^{00}` and `Υ_i^{μν}` -/

/-- Vertex type of the base Vega graph `Υ_i^{00}`: `(3 * i - 1)` inner vertices carrying
`andrasfaiGraph i` together with eight outer vertices `a, b, c, u, v, w, x, y`. -/
inductive VegaVertex (i : ℕ) : Type
  | inner (j : Fin (3 * i - 1)) | a | b | c | u | v | w | x | y
  deriving DecidableEq

/-- Finite enumeration of `VegaVertex i`. -/
instance instFintypeVegaVertex (i : ℕ) : Fintype (VegaVertex i) where
  elems := (Finset.univ.map ⟨VegaVertex.inner, fun _ _ h ↦ VegaVertex.inner.inj h⟩) ∪
    {.a, .b, .c, .u, .v, .w, .x, .y}
  complete
    | .inner j => Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    | .a | .b | .c | .u | .v | .w | .x | .y => by simp

private def vegaVertexEquiv (i : ℕ) : Fin (3 * i - 1) ⊕ Fin 8 ≃ VegaVertex i where
  toFun
    | .inl j => .inner j | .inr 0 => .a | .inr 1 => .b | .inr 2 => .c | .inr 3 => .u
    | .inr 4 => .v | .inr 5 => .w | .inr 6 => .x | .inr 7 => .y
  invFun
    | .inner j => .inl j | .a => .inr 0 | .b => .inr 1 | .c => .inr 2 | .u => .inr 3
    | .v => .inr 4 | .w => .inr 5 | .x => .inr 6 | .y => .inr 7
  left_inv | .inl _ => rfl | .inr r => by fin_cases r <;> rfl
  right_inv z := by cases z <;> rfl

/-- Cardinality of `VegaVertex i`. -/
@[simp] theorem card_vegaVertex (i : ℕ) : Fintype.card (VegaVertex i) = (3 * i - 1) + 8 := by
  rw [← Fintype.card_congr (vegaVertexEquiv i)]; simp

theorem card_vegaVertex_of_pos {i : ℕ} (hi : 1 ≤ i) :
    Fintype.card (VegaVertex i) = 3 * i + 7 := by rw [card_vegaVertex]; omega

private lemma sum_vegaVertex {M : Type*} [AddCommMonoid M] (i : ℕ) (f : VegaVertex i → M) :
    ∑ z : VegaVertex i, f z = (∑ j : Fin (3 * i - 1), f (.inner j)) +
      (f .a + f .b + f .c + f .u + f .v + f .w + f .x + f .y) := by
  rw [← (vegaVertexEquiv i).sum_comp, Fintype.sum_sum_type, Fin.sum_univ_eight]
  simp only [vegaVertexEquiv, Equiv.coe_fn_mk]

private def vegaBaseAdj (i : ℕ) : VegaVertex i → VegaVertex i → Prop
  | .inner j, .inner j' => (andrasfaiGraph i).Adj j j'
  | .x, .y | .y, .x | .x, .a | .a, .x | .x, .b | .b, .x | .x, .c | .c, .x => True
  | .y, .u | .u, .y | .y, .v | .v, .y | .y, .w | .w, .y => True
  | .a, .v | .v, .a | .a, .w | .w, .a | .b, .u | .u, .b | .b, .w | .w, .b => True
  | .c, .u | .u, .c | .c, .v | .v, .c => True
  | .a, .inner j | .inner j, .a | .u, .inner j | .inner j, .u => j.val < i
  | .b, .inner j | .inner j, .b | .v, .inner j | .inner j, .v => i ≤ j.val ∧ j.val < 2 * i
  | .c, .inner j | .inner j, .c | .w, .inner j | .inner j, .w => 2 * i ≤ j.val
  | _, _ => False

/-- The base Vega graph `Υ_i^{00}` on `VegaVertex i` (Brandt–Pisanski 1998). -/
def vegaGraphBase (i : ℕ) : SimpleGraph (VegaVertex i) where
  Adj := vegaBaseAdj i
  symm := ⟨fun z₁ z₂ h ↦ by
    cases z₁ <;> cases z₂ <;> dsimp [vegaBaseAdj] at h ⊢
    · exact h.symm
    all_goals exact h⟩
  loopless := ⟨fun z h ↦ by
    cases z <;> dsimp [vegaBaseAdj] at h
    exact (andrasfaiGraph i).loopless.irrefl _ h⟩

section VegaBaseAdj
open VegaVertex
variable {i : ℕ} {j j' : Fin (3 * i - 1)} {z : VegaVertex i}
@[simp] theorem vegaGraphBase_adj_inner_inner :
    (vegaGraphBase i).Adj (inner j) (inner j') ↔ (andrasfaiGraph i).Adj j j' := Iff.rfl

@[simp] theorem vegaGraphBase_adj_a_left :
    (vegaGraphBase i).Adj a z ↔ z = v ∨ z = w ∨ z = x ∨ ∃ k, inner k = z ∧ k.val < i := by
  cases z <;> simp [vegaGraphBase, vegaBaseAdj]

@[simp] theorem vegaGraphBase_adj_b_left : (vegaGraphBase i).Adj b z ↔
    z = u ∨ z = w ∨ z = x ∨ ∃ k, inner k = z ∧ i ≤ k.val ∧ k.val < 2 * i := by
  cases z <;> simp [vegaGraphBase, vegaBaseAdj]

@[simp] theorem vegaGraphBase_adj_c_left :
    (vegaGraphBase i).Adj c z ↔ z = u ∨ z = v ∨ z = x ∨ ∃ k, inner k = z ∧ 2 * i ≤ k.val := by
  cases z <;> simp [vegaGraphBase, vegaBaseAdj]

@[simp] theorem vegaGraphBase_adj_u_left :
    (vegaGraphBase i).Adj u z ↔ z = b ∨ z = c ∨ z = y ∨ ∃ k, inner k = z ∧ k.val < i := by
  cases z <;> simp [vegaGraphBase, vegaBaseAdj]

@[simp] theorem vegaGraphBase_adj_v_left : (vegaGraphBase i).Adj v z ↔
    z = a ∨ z = c ∨ z = y ∨ ∃ k, inner k = z ∧ i ≤ k.val ∧ k.val < 2 * i := by
  cases z <;> simp [vegaGraphBase, vegaBaseAdj]

@[simp] theorem vegaGraphBase_adj_w_left :
    (vegaGraphBase i).Adj w z ↔ z = a ∨ z = b ∨ z = y ∨ ∃ k, inner k = z ∧ 2 * i ≤ k.val := by
  cases z <;> simp [vegaGraphBase, vegaBaseAdj]

@[simp] theorem vegaGraphBase_adj_x_left :
    (vegaGraphBase i).Adj x z ↔ z = a ∨ z = b ∨ z = c ∨ z = y := by
  cases z <;> simp [vegaGraphBase, vegaBaseAdj]

@[simp] theorem vegaGraphBase_adj_y_left :
    (vegaGraphBase i).Adj y z ↔ z = u ∨ z = v ∨ z = w ∨ z = x := by
  cases z <;> simp [vegaGraphBase, vegaBaseAdj]

@[simp] theorem vegaGraphBase_adj_inner_a :
    (vegaGraphBase i).Adj (inner j) a ↔ j.val < i := Iff.rfl

@[simp] theorem vegaGraphBase_adj_inner_b :
    (vegaGraphBase i).Adj (inner j) b ↔ i ≤ j.val ∧ j.val < 2 * i := Iff.rfl

@[simp] theorem vegaGraphBase_adj_inner_c : (vegaGraphBase i).Adj (inner j) c ↔ 2 * i ≤ j.val :=
  Iff.rfl

@[simp] theorem vegaGraphBase_adj_inner_u :
    (vegaGraphBase i).Adj (inner j) u ↔ j.val < i := Iff.rfl

@[simp] theorem vegaGraphBase_adj_inner_v :
    (vegaGraphBase i).Adj (inner j) v ↔ i ≤ j.val ∧ j.val < 2 * i := Iff.rfl

@[simp] theorem vegaGraphBase_adj_inner_w : (vegaGraphBase i).Adj (inner j) w ↔ 2 * i ≤ j.val :=
  Iff.rfl

@[simp] theorem vegaGraphBase_adj_inner_x : ¬ (vegaGraphBase i).Adj (inner j) x := id

@[simp] theorem vegaGraphBase_adj_inner_y : ¬ (vegaGraphBase i).Adj (inner j) y := id
end VegaBaseAdj

/-- Decidable adjacency in `vegaGraphBase i`. -/
instance instDecidableRelVegaGraphBaseAdj (i : ℕ) : DecidableRel (vegaGraphBase i).Adj
  | .inner _, .inner _ => decidable_of_iff _ vegaGraphBase_adj_inner_inner.symm
  | .inner _, .a => decidable_of_iff _ vegaGraphBase_adj_inner_a.symm
  | .inner _, .b => decidable_of_iff _ vegaGraphBase_adj_inner_b.symm
  | .inner _, .c => decidable_of_iff _ vegaGraphBase_adj_inner_c.symm
  | .inner _, .u => decidable_of_iff _ vegaGraphBase_adj_inner_u.symm
  | .inner _, .v => decidable_of_iff _ vegaGraphBase_adj_inner_v.symm
  | .inner _, .w => decidable_of_iff _ vegaGraphBase_adj_inner_w.symm
  | .inner _, .x => isFalse vegaGraphBase_adj_inner_x
  | .inner _, .y => isFalse vegaGraphBase_adj_inner_y
  | .a, _ => decidable_of_iff _ vegaGraphBase_adj_a_left.symm
  | .b, _ => decidable_of_iff _ vegaGraphBase_adj_b_left.symm
  | .c, _ => decidable_of_iff _ vegaGraphBase_adj_c_left.symm
  | .u, _ => decidable_of_iff _ vegaGraphBase_adj_u_left.symm
  | .v, _ => decidable_of_iff _ vegaGraphBase_adj_v_left.symm
  | .w, _ => decidable_of_iff _ vegaGraphBase_adj_w_left.symm
  | .x, _ => decidable_of_iff _ vegaGraphBase_adj_x_left.symm
  | .y, _ => decidable_of_iff _ vegaGraphBase_adj_y_left.symm

/-- Vertex-retention predicate for `Υ_i^{μν}`: `y` is retained iff `μ = 0`, inner vertex
`2 * i - 1` is retained iff `ν = 0`, and all other vertices are always retained. -/
def VegaPresent (i μ ν : ℕ) (z : VegaVertex i) : Prop :=
  (z = .y → μ = 0) ∧ (∀ j : Fin (3 * i - 1), z = .inner j → j.val = 2 * i - 1 → ν = 0)

theorem vegaPresent_def (i μ ν : ℕ) (z : VegaVertex i) : VegaPresent i μ ν z =
    ((z = .y → μ = 0) ∧ (∀ j : Fin (3 * i - 1), z = .inner j → j.val = 2 * i - 1 → ν = 0)) := by
  rfl

theorem vegaPresent_iff {i μ ν : ℕ} {z : VegaVertex i} : VegaPresent i μ ν z ↔
    (z = .y → μ = 0) ∧ (∀ j : Fin (3 * i - 1), z = .inner j → j.val = 2 * i - 1 → ν = 0) :=
  Iff.rfl

/-- Decidability of `PaperLib.SimpleGraph.VegaPresent`. -/
instance instDecidablePredVegaPresent (i μ ν : ℕ) : DecidablePred (VegaPresent i μ ν) :=
  fun _ ↦ decidable_of_iff _ vegaPresent_iff.symm

@[simp] theorem vegaPresent_a (i μ ν : ℕ) : VegaPresent i μ ν .a := ⟨by simp, by simp⟩

@[simp] theorem vegaPresent_b (i μ ν : ℕ) : VegaPresent i μ ν .b := ⟨by simp, by simp⟩

@[simp] theorem vegaPresent_c (i μ ν : ℕ) : VegaPresent i μ ν .c := ⟨by simp, by simp⟩

@[simp] theorem vegaPresent_u (i μ ν : ℕ) : VegaPresent i μ ν .u := ⟨by simp, by simp⟩

@[simp] theorem vegaPresent_v (i μ ν : ℕ) : VegaPresent i μ ν .v := ⟨by simp, by simp⟩

@[simp] theorem vegaPresent_w (i μ ν : ℕ) : VegaPresent i μ ν .w := ⟨by simp, by simp⟩

@[simp] theorem vegaPresent_x (i μ ν : ℕ) : VegaPresent i μ ν .x := ⟨by simp, by simp⟩

@[simp] theorem vegaPresent_y (i μ ν : ℕ) : VegaPresent i μ ν .y ↔ μ = 0 := by
  simp [vegaPresent_iff]

@[simp] theorem vegaPresent_inner (i μ ν : ℕ) (j : Fin (3 * i - 1)) :
    VegaPresent i μ ν (.inner j) ↔ (j.val = 2 * i - 1 → ν = 0) := by simp [vegaPresent_iff]

@[simp] theorem vegaPresent_zero_zero (i : ℕ) (z : VegaVertex i) : VegaPresent i 0 0 z :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Active vertex subtype `{ z : VegaVertex i // VegaPresent i μ ν z }` of `Υ_i^{μν}`. -/
@[expose] def VegaSubvertex (i μ ν : ℕ) : Type := { z : VegaVertex i // VegaPresent i μ ν z }

/-- Decidable equality on `VegaSubvertex i μ ν`. -/
instance instDecidableEqVegaSubvertex (i μ ν : ℕ) : DecidableEq (VegaSubvertex i μ ν) :=
  inferInstanceAs (DecidableEq { z : VegaVertex i // VegaPresent i μ ν z })

/-- Finite enumeration of `VegaSubvertex i μ ν`. -/
instance instFintypeVegaSubvertex (i μ ν : ℕ) : Fintype (VegaSubvertex i μ ν) :=
  inferInstanceAs (Fintype { z : VegaVertex i // VegaPresent i μ ν z })

/-- The Vega graph `Υ_i^{μν}` on `VegaSubvertex i μ ν`, induced from `vegaGraphBase i`. -/
def vegaGraph (i μ ν : ℕ) : SimpleGraph (VegaSubvertex i μ ν) :=
  (vegaGraphBase i).comap Subtype.val

theorem vegaGraph_def (i μ ν : ℕ) :
    vegaGraph i μ ν = (vegaGraphBase i).comap Subtype.val := by rfl

@[simp] theorem vegaGraph_adj {i μ ν : ℕ} {z₁ z₂ : VegaSubvertex i μ ν} :
    (vegaGraph i μ ν).Adj z₁ z₂ ↔ (vegaGraphBase i).Adj z₁.1 z₂.1 := Iff.rfl

/-- Decidable adjacency in `vegaGraph i μ ν`. -/
instance instDecidableRelVegaGraphAdj (i μ ν : ℕ) : DecidableRel (vegaGraph i μ ν).Adj :=
  fun _ _ ↦ decidable_of_iff _ vegaGraph_adj.symm

/-- Canonical graph isomorphism `vegaGraph i 0 0 ≃g vegaGraphBase i`. -/
def vegaGraphZeroZeroIsoBase (i : ℕ) : vegaGraph i 0 0 ≃g vegaGraphBase i :=
  { toFun := Subtype.val, invFun := fun z ↦ ⟨z, vegaPresent_zero_zero i z⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

@[simp] theorem vegaGraphZeroZeroIsoBase_apply (i : ℕ) (z : VegaSubvertex i 0 0) :
    vegaGraphZeroZeroIsoBase i z = z.1 := by rfl

@[simp] theorem vegaGraphZeroZeroIsoBase_symm_apply (i : ℕ) (z : VegaVertex i) :
    ((vegaGraphZeroZeroIsoBase i).symm z).1 = z := by rfl

/-- Every vertex neighborhood in `vegaGraphBase i` is an independent set. -/
theorem isIndepSet_neighborSet_vegaGraphBase (i : ℕ) (z : VegaVertex i) :
    (vegaGraphBase i).IsIndepSet ((vegaGraphBase i).neighborSet z) := by
  intro z₁ hz₁ z₂ hz₂ _ hadj; rw [mem_neighborSet] at hz₁ hz₂
  rcases z with j | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rcases z₁ with j₁ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rcases z₂ with j₂ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    dsimp [vegaGraphBase, vegaBaseAdj] at hz₁ hz₂ hadj <;>
    (try rw [andrasfaiGraph_adj] at hz₁) <;>
    (try rw [andrasfaiGraph_adj] at hz₂) <;>
    (try rw [andrasfaiGraph_adj] at hadj) <;>
    (try have := j.isLt) <;> (try have := j₁.isLt) <;> (try have := j₂.isLt) <;> omega

/-- The base Vega graph `vegaGraphBase i` is triangle-free. -/
theorem cliqueFree_three_vegaGraphBase (i : ℕ) : (vegaGraphBase i).CliqueFree 3 := fun s hs ↦ by
  obtain ⟨z, z₁, z₂, hzz₁, hzz₂, hz₁z₂, rfl⟩ := Finset.card_eq_three.mp hs.2
  exact isIndepSet_neighborSet_vegaGraphBase i z (hs.1 (by simp) (by simp) hzz₁)
    (hs.1 (by simp) (by simp) hzz₂) hz₁z₂ (hs.1 (by simp) (by simp) hz₁z₂)

/-- Every Vega graph `vegaGraph i μ ν` is triangle-free. -/
theorem cliqueFree_three_vegaGraph (i μ ν : ℕ) : (vegaGraph i μ ν).CliqueFree 3 := fun s hs ↦ by
  obtain ⟨z, z₁, z₂, hzz₁, hzz₂, hz₁z₂, rfl⟩ := Finset.card_eq_three.mp hs.2
  have h12 : (vegaGraphBase i).Adj z₁.1 z₂.1 := hs.1 (by simp) (by simp) hz₁z₂
  exact isIndepSet_neighborSet_vegaGraphBase i z.1 (hs.1 (by simp) (by simp) hzz₁)
    (hs.1 (by simp) (by simp) hzz₂) h12.ne h12

private def grotzschToVegaFun : Fin 11 → VegaSubvertex 2 1 1
  | 0 => ⟨.u, by simp⟩ | 1 => ⟨.b, by simp⟩ | 2 => ⟨.inner ⟨2, by decide⟩, by simp⟩
  | 3 => ⟨.inner ⟨4, by decide⟩, by simp⟩ | 4 => ⟨.c, by simp⟩ | 5 => ⟨.x, by simp⟩
  | 6 => ⟨.inner ⟨0, by decide⟩, by simp⟩ | 7 => ⟨.w, by simp⟩ | 8 => ⟨.v, by simp⟩
  | 9 => ⟨.inner ⟨1, by decide⟩, by simp⟩ | 10 => ⟨.a, by simp⟩

private def vegaToGrotzschFun (z : VegaSubvertex 2 1 1) : Fin 11 := match z.1 with
  | .u => 0 | .b => 1 | .inner ⟨0, _⟩ => 6 | .inner ⟨1, _⟩ => 9 | .inner ⟨2, _⟩ => 2
  | .inner ⟨3, _⟩ => 0 | .inner ⟨4, _⟩ => 3 | .c => 4 | .x => 5 | .w => 7 | .v => 8
  | .a => 10 | .y => 0

/-- Explicit graph isomorphism `grotzschGraph ≃g vegaGraph 2 1 1`. -/
def grotzschIsoVegaTwoOneOne : grotzschGraph ≃g vegaGraph 2 1 1 where
  toFun := grotzschToVegaFun
  invFun := vegaToGrotzschFun
  left_inv r := by fin_cases r <;> rfl
  right_inv := by
    rintro ⟨z, hz⟩; cases z with
    | inner j =>
      fin_cases j <;> first | rfl | exact absurd (hz.2 ⟨3, by decide⟩ rfl rfl) (by decide)
    | y => exact absurd (hz.1 rfl) (by decide)
    | _ => rfl
  map_rel_iff' {r s} := by
    fin_cases r <;> fin_cases s <;>
      (rw [vegaGraph_adj]; dsimp [grotzschToVegaFun]
       simp [grotzschGraph_adj, andrasfaiGraph_adj])

private def vegaHomIdx (i k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = 1 then i - 1 else if k = 2 then i else 2 * i

private def vegaTwoOneOneHomFun {i μ ν : ℕ} (hi : 2 ≤ i) :
    VegaSubvertex 2 1 1 → VegaSubvertex i μ ν
  | ⟨.inner j, hz⟩ => ⟨.inner ⟨vegaHomIdx i j.val, by
      have := j.isLt; have : j.val ≠ 3 := fun h ↦ absurd (hz.2 j rfl h) (by decide)
      dsimp [vegaHomIdx]; split_ifs <;> omega⟩, by
      have := j.isLt; have : j.val ≠ 3 := fun h ↦ absurd (hz.2 j rfl h) (by decide)
      rw [vegaPresent_inner]; dsimp [vegaHomIdx]; split_ifs <;> omega⟩
  | ⟨.a, _⟩ => ⟨.a, by simp⟩ | ⟨.b, _⟩ => ⟨.b, by simp⟩ | ⟨.c, _⟩ => ⟨.c, by simp⟩
  | ⟨.u, _⟩ => ⟨.u, by simp⟩ | ⟨.v, _⟩ => ⟨.v, by simp⟩ | ⟨.w, _⟩ => ⟨.w, by simp⟩
  | ⟨.x, _⟩ => ⟨.x, by simp⟩ | ⟨.y, hz⟩ => False.elim (absurd (hz.1 rfl) (by decide))

/-- Canonical graph homomorphism `vegaGraph 2 1 1 →g vegaGraph i μ ν` for `2 ≤ i`. -/
def vegaTwoOneOneHom {i μ ν : ℕ} (hi : 2 ≤ i) : vegaGraph 2 1 1 →g vegaGraph i μ ν where
  toFun := vegaTwoOneOneHomFun hi
  map_rel' {z₁ z₂} hadj := by
    rw [vegaGraph_adj] at hadj ⊢; rcases z₁ with ⟨q₁, hq₁⟩; rcases z₂ with ⟨q₂, hq₂⟩
    rcases q₁ with j₁ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rcases q₂ with j₂ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      (try exact absurd (hq₁.1 rfl) (by decide)) <;>
      (try exact absurd (hq₂.1 rfl) (by decide)) <;>
      (try have : j₁.val ≠ 3 := fun h ↦ absurd (hq₁.2 j₁ rfl h) (by decide)) <;>
      (try have : j₂.val ≠ 3 := fun h ↦ absurd (hq₂.2 j₂ rfl h) (by decide)) <;>
      (try have := j₁.isLt) <;> (try have := j₂.isLt) <;>
      dsimp [vegaTwoOneOneHomFun, vegaHomIdx, vegaGraphBase, vegaBaseAdj] at hadj ⊢ <;>
      (try rw [andrasfaiGraph_adj] at hadj ⊢) <;> (try dsimp at hadj ⊢) <;>
      split_ifs at hadj ⊢ <;> omega

/-- For `2 ≤ i`, `vegaGraph i μ ν` is not `3`-colorable. -/
theorem not_colorable_three_vegaGraph {i μ ν : ℕ} (hi : 2 ≤ i) :
    ¬ (vegaGraph i μ ν).Colorable 3 := fun ⟨col⟩ ↦
  not_colorable_three_grotzschGraph
    ⟨col.comp ((vegaTwoOneOneHom hi).comp grotzschIsoVegaTwoOneOne.toHom)⟩

private def vegaBaseColorFun (i : ℕ) : VegaVertex i → Fin 4
  | .inner j => if j.val < i then 0 else if j.val < 2 * i then 1 else 2
  | .a | .b | .c | .y => 3 | .x | .w => 0 | .u => 1 | .v => 2

/-- Every base Vega graph `vegaGraphBase i` is `4`-colorable. -/
theorem colorable_four_vegaGraphBase (i : ℕ) : (vegaGraphBase i).Colorable 4 := by
  refine ⟨Coloring.mk (vegaBaseColorFun i) fun {z₁ z₂} hadj h ↦ ?_⟩
  rcases z₁ with j₁ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rcases z₂ with j₂ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    dsimp [vegaGraphBase, vegaBaseAdj, vegaBaseColorFun] at hadj h <;>
    (try rw [andrasfaiGraph_adj] at hadj) <;> (try split_ifs at h) <;>
    (have hval := congrArg Fin.val h; dsimp at hval) <;>
    (try have := j₁.isLt) <;> (try have := j₂.isLt) <;> omega

/-- Every Vega graph `vegaGraph i μ ν` is `4`-colorable. -/
theorem colorable_four_vegaGraph (i μ ν : ℕ) : (vegaGraph i μ ν).Colorable 4 :=
  let ⟨col⟩ := colorable_four_vegaGraphBase i
  ⟨col.comp (Hom.comap Subtype.val (vegaGraphBase i))⟩

/-- For `2 ≤ i`, the chromatic number of `vegaGraph i μ ν` is `4`. -/
theorem chromaticNumber_vegaGraph {i μ ν : ℕ} (hi : 2 ≤ i) :
    (vegaGraph i μ ν).chromaticNumber = 4 := by
  refine le_antisymm (colorable_four_vegaGraph i μ ν).chromaticNumber_le ?_
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, le_chromaticNumber_iff_colorable]
  intro m hm; by_contra hlt; exact not_colorable_three_vegaGraph hi (hm.mono (by omega))

/-! ### 3. Brandt–Pisanski Vertex Weights and Regular Vega Blow-Ups -/

/-- Base Brandt–Pisanski vertex weight `ω_{00} : VegaVertex i → ℤ`. -/
def vegaWeight00 (i : ℕ) : VegaVertex i → ℤ
  | .x | .y => 1 | .a | .b | .u | .v => 3 * (i : ℤ) - 2 | .c | .w => 3 * (i : ℤ) - 3
  | .inner j => if j.val = 0 ∨ j.val = 2 * i - 1 then 1 else 3

theorem vegaWeight00_def (i : ℕ) (z : VegaVertex i) : vegaWeight00 i z = match z with
    | .x | .y => 1 | .a | .b | .u | .v => 3 * (i : ℤ) - 2 | .c | .w => 3 * (i : ℤ) - 3
    | .inner j => if j.val = 0 ∨ j.val = 2 * i - 1 then 1 else 3 := by rfl

@[simp] theorem vegaWeight00_x (i : ℕ) : vegaWeight00 i .x = 1 := by rfl

@[simp] theorem vegaWeight00_y (i : ℕ) : vegaWeight00 i .y = 1 := by rfl

@[simp] theorem vegaWeight00_a (i : ℕ) : vegaWeight00 i .a = 3 * (i : ℤ) - 2 := by rfl

@[simp] theorem vegaWeight00_b (i : ℕ) : vegaWeight00 i .b = 3 * (i : ℤ) - 2 := by rfl

@[simp] theorem vegaWeight00_u (i : ℕ) : vegaWeight00 i .u = 3 * (i : ℤ) - 2 := by rfl

@[simp] theorem vegaWeight00_v (i : ℕ) : vegaWeight00 i .v = 3 * (i : ℤ) - 2 := by rfl

@[simp] theorem vegaWeight00_c (i : ℕ) : vegaWeight00 i .c = 3 * (i : ℤ) - 3 := by rfl

@[simp] theorem vegaWeight00_w (i : ℕ) : vegaWeight00 i .w = 3 * (i : ℤ) - 3 := by rfl

@[simp] theorem vegaWeight00_inner (i : ℕ) (j : Fin (3 * i - 1)) :
    vegaWeight00 i (.inner j) = if j.val = 0 ∨ j.val = 2 * i - 1 then 1 else 3 := by rfl

/-- First Brandt–Pisanski difference weight `f : VegaVertex i → ℤ`. -/
def vegaDiffF (i : ℕ) : VegaVertex i → ℤ
  | .u | .v | .w | .y => 1 | .x => -1 | .a | .b | .c | .inner _ => 0

theorem vegaDiffF_def (i : ℕ) (z : VegaVertex i) : vegaDiffF i z = match z with
    | .u | .v | .w | .y => 1 | .x => -1 | .a | .b | .c | .inner _ => 0 := by rfl

@[simp] theorem vegaDiffF_u (i : ℕ) : vegaDiffF i .u = 1 := by rfl

@[simp] theorem vegaDiffF_v (i : ℕ) : vegaDiffF i .v = 1 := by rfl

@[simp] theorem vegaDiffF_w (i : ℕ) : vegaDiffF i .w = 1 := by rfl

@[simp] theorem vegaDiffF_y (i : ℕ) : vegaDiffF i .y = 1 := by rfl

@[simp] theorem vegaDiffF_x (i : ℕ) : vegaDiffF i .x = -1 := by rfl

@[simp] theorem vegaDiffF_a (i : ℕ) : vegaDiffF i .a = 0 := by rfl

@[simp] theorem vegaDiffF_b (i : ℕ) : vegaDiffF i .b = 0 := by rfl

@[simp] theorem vegaDiffF_c (i : ℕ) : vegaDiffF i .c = 0 := by rfl

@[simp] theorem vegaDiffF_inner (i : ℕ) (j : Fin (3 * i - 1)) :
    vegaDiffF i (.inner j) = 0 := by rfl

/-- Second Brandt–Pisanski difference weight `g : VegaVertex i → ℤ`. -/
def vegaDiffG (i : ℕ) : VegaVertex i → ℤ
  | .b | .v => 1 | .a | .c | .u | .w | .x | .y => 0
  | .inner j => if j.val = 0 then -1 else if j.val = i - 1 ∨ j.val = 2 * i - 1 then 1 else 0

theorem vegaDiffG_def (i : ℕ) (z : VegaVertex i) : vegaDiffG i z = match z with
    | .b | .v => 1 | .a | .c | .u | .w | .x | .y => 0
    | .inner j =>
        if j.val = 0 then -1 else if j.val = i - 1 ∨ j.val = 2 * i - 1 then 1 else 0 := by rfl

@[simp] theorem vegaDiffG_b (i : ℕ) : vegaDiffG i .b = 1 := by rfl

@[simp] theorem vegaDiffG_v (i : ℕ) : vegaDiffG i .v = 1 := by rfl

@[simp] theorem vegaDiffG_a (i : ℕ) : vegaDiffG i .a = 0 := by rfl

@[simp] theorem vegaDiffG_c (i : ℕ) : vegaDiffG i .c = 0 := by rfl

@[simp] theorem vegaDiffG_u (i : ℕ) : vegaDiffG i .u = 0 := by rfl

@[simp] theorem vegaDiffG_w (i : ℕ) : vegaDiffG i .w = 0 := by rfl

@[simp] theorem vegaDiffG_x (i : ℕ) : vegaDiffG i .x = 0 := by rfl

@[simp] theorem vegaDiffG_y (i : ℕ) : vegaDiffG i .y = 0 := by rfl

@[simp] theorem vegaDiffG_inner (i : ℕ) (j : Fin (3 * i - 1)) : vegaDiffG i (.inner j) =
    if j.val = 0 then -1 else if j.val = i - 1 ∨ j.val = 2 * i - 1 then 1 else 0 := by rfl

/-- Signed Brandt–Pisanski weight `ω_{μν}(z) = ω_{00}(z) - μ * f(z) - ν * g(z)`. -/
def vegaSignedWeight (i μ ν : ℕ) (z : VegaVertex i) : ℤ :=
  vegaWeight00 i z - (μ : ℤ) * vegaDiffF i z - (ν : ℤ) * vegaDiffG i z

theorem vegaSignedWeight_def (i μ ν : ℕ) : vegaSignedWeight i μ ν =
    fun z ↦ vegaWeight00 i z - (μ : ℤ) * vegaDiffF i z - (ν : ℤ) * vegaDiffG i z := by rfl

@[simp] theorem vegaSignedWeight_apply (i μ ν : ℕ) (z : VegaVertex i) : vegaSignedWeight i μ ν z =
    vegaWeight00 i z - (μ : ℤ) * vegaDiffF i z - (ν : ℤ) * vegaDiffG i z := by rfl

/-- Natural-valued Brandt–Pisanski vertex weight on `VegaSubvertex i μ ν`. -/
def vegaWeight (i μ ν : ℕ) (z : VegaSubvertex i μ ν) : ℕ := (vegaSignedWeight i μ ν z.1).toNat

theorem vegaWeight_def (i μ ν : ℕ) :
    vegaWeight i μ ν = fun z ↦ (vegaSignedWeight i μ ν z.1).toNat := by rfl

@[simp] theorem vegaWeight_apply (i μ ν : ℕ) (z : VegaSubvertex i μ ν) :
    vegaWeight i μ ν z = (vegaSignedWeight i μ ν z.1).toNat := by rfl

section VegaWeightProps
variable {i μ ν : ℕ}

/-- Nonnegativity of `vegaSignedWeight` for `2 ≤ i`, `μ ≤ 1`, `ν ≤ 1`. -/
theorem vegaSignedWeight_nonneg (hi : 2 ≤ i) (hμ : μ ≤ 1) (hν : ν ≤ 1) (z : VegaVertex i) :
    0 ≤ vegaSignedWeight i μ ν z := by
  cases z <;> dsimp [vegaSignedWeight, vegaWeight00, vegaDiffF, vegaDiffG] <;>
    (try split_ifs) <;> omega

/-- Strict positivity characterization `0 < vegaSignedWeight i μ ν z ↔ VegaPresent i μ ν z`. -/
theorem vegaSignedWeight_pos_iff (hi : 2 ≤ i) (hμ : μ ≤ 1) (hν : ν ≤ 1) (z : VegaVertex i) :
    0 < vegaSignedWeight i μ ν z ↔ VegaPresent i μ ν z := by
  cases z with
  | y => rw [vegaPresent_y]; dsimp [vegaSignedWeight, vegaWeight00, vegaDiffF, vegaDiffG]; omega
  | inner j =>
    rw [vegaPresent_inner]; dsimp [vegaSignedWeight, vegaWeight00, vegaDiffF, vegaDiffG]
    split_ifs <;> omega
  | _ =>
    refine ⟨fun _ ↦ by simp, fun _ ↦ ?_⟩
    dsimp [vegaSignedWeight, vegaWeight00, vegaDiffF, vegaDiffG]; omega

theorem vegaSignedWeight_eq_zero_of_not_vegaPresent (hi : 2 ≤ i) (hμ : μ ≤ 1) (hν : ν ≤ 1)
    {z : VegaVertex i} (hz : ¬ VegaPresent i μ ν z) : vegaSignedWeight i μ ν z = 0 :=
  le_antisymm (not_lt.mp ((vegaSignedWeight_pos_iff hi hμ hν z).not.mpr hz))
    (vegaSignedWeight_nonneg hi hμ hν z)

theorem coe_vegaWeight (hi : 2 ≤ i) (hμ : μ ≤ 1) (hν : ν ≤ 1) (z : VegaSubvertex i μ ν) :
    (vegaWeight i μ ν z : ℤ) = vegaSignedWeight i μ ν z.1 :=
  Int.toNat_of_nonneg (vegaSignedWeight_nonneg hi hμ hν z.1)

/-- Strict positivity of `vegaWeight` on all active vertices of `vegaGraph i μ ν`. -/
theorem vegaWeight_pos (hi : 2 ≤ i) (hμ : μ ≤ 1) (hν : ν ≤ 1) (z : VegaSubvertex i μ ν) :
    0 < vegaWeight i μ ν z := by
  have := (vegaSignedWeight_pos_iff hi hμ hν z.1).mpr z.2
  have := coe_vegaWeight hi hμ hν z; omega

private lemma card_filter_Ico_fin {n l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ l ≤ j.val ∧ j.val < r)).card = r - l := by
  let emb : Fin (r - l) ↪ Fin n :=
    ⟨fun k ↦ ⟨l + k.val, by omega⟩, fun k₁ k₂ h ↦ by simp only [Fin.ext_iff] at h ⊢; omega⟩
  have hset : Finset.univ.filter (fun j : Fin n ↦ l ≤ j.val ∧ j.val < r) =
      Finset.univ.map emb := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun _ ↦ ⟨⟨j.val - l, by omega⟩, Fin.ext (by change l + (j.val - l) = j.val; omega)⟩,
      fun ⟨k, hk⟩ ↦ by subst hk; change l ≤ l + k.val ∧ l + k.val < r; omega⟩
  rw [hset, Finset.card_map, Finset.card_fin]

private lemma sum_inner_vegaWeight00 (hi : 2 ≤ i) (P : Fin (3 * i - 1) → Prop) [DecidablePred P] :
    ∑ j : Fin (3 * i - 1), (if P j then vegaWeight00 i (.inner j) else 0) =
      3 * ((Finset.univ.filter P).card : ℤ) -
        (if P ⟨0, by omega⟩ then 2 else 0) - (if P ⟨2 * i - 1, by omega⟩ then 2 else 0) := by
  let k₀ : Fin (3 * i - 1) := ⟨0, by omega⟩; let k₂ : Fin (3 * i - 1) := ⟨2 * i - 1, by omega⟩
  have hterm (j : Fin (3 * i - 1)) : (if P j then vegaWeight00 i (.inner j) else 0) =
      3 * (if P j then (1 : ℤ) else 0) - (if j = k₀ then if P j then 2 else 0 else 0) -
        (if j = k₂ then if P j then 2 else 0 else 0) := by
    by_cases hp : P j
    · simp only [hp, ite_true, vegaWeight00_inner, Fin.ext_iff]; dsimp only [k₀, k₂]
      split_ifs <;> omega
    · simp only [hp, ite_false, ite_self]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]; rfl

private lemma sum_inner_vegaDiffG (hi : 2 ≤ i) (P : Fin (3 * i - 1) → Prop) [DecidablePred P] :
    ∑ j : Fin (3 * i - 1), (if P j then vegaDiffG i (.inner j) else 0) =
      -(if P ⟨0, by omega⟩ then (1 : ℤ) else 0) +
        (if P ⟨i - 1, by omega⟩ then 1 else 0) + (if P ⟨2 * i - 1, by omega⟩ then 1 else 0) := by
  let k₀ : Fin (3 * i - 1) := ⟨0, by omega⟩; let k₁ : Fin (3 * i - 1) := ⟨i - 1, by omega⟩
  let k₂ : Fin (3 * i - 1) := ⟨2 * i - 1, by omega⟩
  have hterm (j : Fin (3 * i - 1)) : (if P j then vegaDiffG i (.inner j) else 0) =
      -(if j = k₀ then if P j then (1 : ℤ) else 0 else 0) +
        (if j = k₁ then if P j then 1 else 0 else 0) +
        (if j = k₂ then if P j then 1 else 0 else 0) := by
    by_cases hp : P j
    · simp only [hp, ite_true, vegaDiffG_inner, Fin.ext_iff]; dsimp only [k₀, k₁, k₂]
      split_ifs <;> omega
    · simp only [hp, ite_false, ite_self]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]; rfl

/-- Total base weight `∑ z, vegaWeight00 i z = 27 * i - 19` for `2 ≤ i`. -/
theorem sum_vegaWeight00 (hi : 2 ≤ i) :
    ∑ z : VegaVertex i, vegaWeight00 i z = 27 * (i : ℤ) - 19 := by
  have hinner := sum_inner_vegaWeight00 hi (fun _ ↦ True)
  simp only [ite_true, Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.card_fin] at hinner
  rw [sum_vegaVertex, hinner]
  simp only [vegaWeight00_a, vegaWeight00_b, vegaWeight00_c, vegaWeight00_u, vegaWeight00_v,
    vegaWeight00_w, vegaWeight00_x, vegaWeight00_y]; omega

theorem sum_vegaDiffF (i : ℕ) : ∑ z : VegaVertex i, vegaDiffF i z = 3 := by
  rw [sum_vegaVertex]; simp

theorem sum_vegaDiffG (hi : 2 ≤ i) : ∑ z : VegaVertex i, vegaDiffG i z = 3 := by
  have hinner := sum_inner_vegaDiffG hi (fun _ ↦ True)
  simp only [ite_true] at hinner; rw [sum_vegaVertex, hinner]; simp

theorem sum_vegaSignedWeight (hi : 2 ≤ i) (μ ν : ℕ) :
    ∑ z : VegaVertex i, vegaSignedWeight i μ ν z =
      3 * (9 * (i : ℤ) - (6 + (μ : ℤ) + (ν : ℤ))) - 1 := by
  simp only [vegaSignedWeight_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_vegaWeight00 hi, sum_vegaDiffF, sum_vegaDiffG hi]; ring

private lemma sum_subtype_eq_sum_vegaVertex (hi : 2 ≤ i) (hμ : μ ≤ 1) (hν : ν ≤ 1)
    (P : VegaVertex i → Prop) [DecidablePred P] :
    ∑ z : VegaSubvertex i μ ν, (if P z.1 then (vegaWeight i μ ν z : ℤ) else 0) =
      ∑ z : VegaVertex i, (if P z then vegaSignedWeight i μ ν z else 0) := by
  simp_rw [coe_vegaWeight hi hμ hν]
  let g : VegaVertex i → ℤ := fun z ↦ if P z then vegaSignedWeight i μ ν z else 0
  have hsub : ∑ z : VegaSubvertex i μ ν, g z.1 =
      ∑ z ∈ Finset.univ.filter (VegaPresent i μ ν), g z :=
    (Finset.sum_subtype (Finset.univ.filter (VegaPresent i μ ν)) (by simp) g).symm
  have hzero : ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ VegaPresent i μ ν z), g z = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      dsimp [g]; rw [vegaSignedWeight_eq_zero_of_not_vegaPresent hi hμ hν hz, ite_self]
  rw [hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ (VegaPresent i μ ν) g, hzero,
    add_zero]

/-- Total active natural weight `∑ z, vegaWeight i μ ν z = 3 * (9 * i - (6 + μ + ν)) - 1`. -/
theorem sum_vegaWeight (hi : 2 ≤ i) (hμ : μ ≤ 1) (hν : ν ≤ 1) :
    ∑ z : VegaSubvertex i μ ν, vegaWeight i μ ν z = 3 * (9 * i - (6 + μ + ν)) - 1 := by
  have h := sum_subtype_eq_sum_vegaVertex hi hμ hν (fun _ ↦ True)
  simp only [ite_true] at h; rw [sum_vegaSignedWeight hi μ ν, ← Nat.cast_sum] at h; omega

private lemma sum_neighborFinset_vegaGraphBase {M : Type*} [AddCommMonoid M] (i : ℕ)
    (z : VegaVertex i) (f : VegaVertex i → M) :
    ∑ z' ∈ (vegaGraphBase i).neighborFinset z, f z' =
      (∑ j : Fin (3 * i - 1), if (vegaGraphBase i).Adj (.inner j) z then f (.inner j) else 0) +
        match z with
        | .inner j => (if j.val < i then f .a + f .u else 0) +
            (if i ≤ j.val ∧ j.val < 2 * i then f .b + f .v else 0) +
            (if 2 * i ≤ j.val then f .c + f .w else 0)
        | .a => f .v + f .w + f .x | .b => f .u + f .w + f .x | .c => f .u + f .v + f .x
        | .u => f .b + f .c + f .y | .v => f .a + f .c + f .y | .w => f .a + f .b + f .y
        | .x => f .a + f .b + f .c + f .y | .y => f .u + f .v + f .w + f .x := by
  have hflt : (vegaGraphBase i).neighborFinset z =
      Finset.univ.filter (fun z' ↦ (vegaGraphBase i).Adj z' z) := by ext z'; simp [adj_comm]
  rw [hflt, Finset.sum_filter, sum_vegaVertex]; congr 1
  cases z with
  | inner j =>
    simp only [vegaGraphBase_adj_a_left, vegaGraphBase_adj_b_left, vegaGraphBase_adj_c_left,
      vegaGraphBase_adj_u_left, vegaGraphBase_adj_v_left, vegaGraphBase_adj_w_left,
      vegaGraphBase_adj_x_left, vegaGraphBase_adj_y_left, reduceCtorEq, false_or,
      VegaVertex.inner.injEq, exists_eq_left, ite_false]
    split_ifs <;> abel
  | _ => simp

/-- Constant neighborhood base weight `∑ z' ∈ N(z), vegaWeight00 i z' = 9 * i - 6` for `2 ≤ i`. -/
theorem sum_neighborFinset_vegaWeight00 (hi : 2 ≤ i) (z : VegaVertex i) :
    ∑ z' ∈ (vegaGraphBase i).neighborFinset z, vegaWeight00 i z' = 9 * (i : ℤ) - 6 := by
  rw [sum_neighborFinset_vegaGraphBase]
  cases z with
  | inner j₀ =>
    have hdeg : (Finset.univ.filter (fun j ↦ (andrasfaiGraph i).Adj j j₀)).card = i := by
      have hd := degree_andrasfaiGraph (d := i) (by omega) j₀
      rw [← card_neighborFinset_eq_degree] at hd; convert hd using 2; ext j; simp [adj_comm]
    simp only [vegaGraphBase_adj_inner_inner, sum_inner_vegaWeight00 hi, hdeg]
    simp only [andrasfaiGraph_adj]; dsimp [vegaWeight00]; have := j₀.isLt; split_ifs <;> omega
  | a | u =>
    have hc0 : (Finset.univ.filter (fun j : Fin (3 * i - 1) ↦ j.val < i)).card = i := by
      simpa using card_filter_Ico_fin (n := 3 * i - 1) (l := 0) (r := i) (by omega) (by omega)
    simp only [vegaGraphBase_adj_inner_a, vegaGraphBase_adj_inner_u, sum_inner_vegaWeight00 hi,
      hc0]; dsimp [vegaWeight00]; split_ifs <;> omega
  | b | v =>
    have hc1 := card_filter_Ico_fin (n := 3 * i - 1) (l := i) (r := 2 * i) (by omega) (by omega)
    simp only [vegaGraphBase_adj_inner_b, vegaGraphBase_adj_inner_v, sum_inner_vegaWeight00 hi,
      hc1]; dsimp [vegaWeight00]; split_ifs <;> omega
  | c | w =>
    have hc2 : (Finset.univ.filter (fun j : Fin (3 * i - 1) ↦ 2 * i ≤ j.val)).card = i - 1 := by
      have hset : Finset.univ.filter (fun j : Fin (3 * i - 1) ↦ 2 * i ≤ j.val) =
          Finset.univ.filter (fun j : Fin (3 * i - 1) ↦ 2 * i ≤ j.val ∧ j.val < 3 * i - 1) := by
        ext j; simp
      rw [hset, card_filter_Ico_fin (n := 3 * i - 1) (l := 2 * i) (r := 3 * i - 1)
        (by omega) le_rfl]; omega
    simp only [vegaGraphBase_adj_inner_c, vegaGraphBase_adj_inner_w, sum_inner_vegaWeight00 hi,
      hc2]; dsimp [vegaWeight00]; split_ifs <;> omega
  | x | y =>
    simp only [vegaGraphBase_adj_inner_x, vegaGraphBase_adj_inner_y, ite_false,
      Finset.sum_const_zero, zero_add]; dsimp [vegaWeight00]; omega

/-- Neighborhood sum of `vegaDiffF`: `2` at `z = .y` and `1` elsewhere. -/
theorem sum_neighborFinset_vegaDiffF (i : ℕ) (z : VegaVertex i) :
    ∑ z' ∈ (vegaGraphBase i).neighborFinset z, vegaDiffF i z' = if z = .y then 2 else 1 := by
  rw [sum_neighborFinset_vegaGraphBase]
  simp only [vegaDiffF_inner, ite_self, Finset.sum_const_zero, zero_add]
  cases z with
  | inner j₀ =>
    have := j₀.isLt; simp only [reduceCtorEq, ite_false]; dsimp [vegaDiffF]; split_ifs <;> omega
  | _ => simp

/-- Neighborhood sum of `vegaDiffG` (`2 ≤ i`): `2` at inner vertex `2 * i - 1`, `1` elsewhere. -/
theorem sum_neighborFinset_vegaDiffG (hi : 2 ≤ i) (z : VegaVertex i) :
    ∑ z' ∈ (vegaGraphBase i).neighborFinset z, vegaDiffG i z' =
      if ∃ j, z = .inner j ∧ j.val = 2 * i - 1 then 2 else 1 := by
  rw [sum_neighborFinset_vegaGraphBase]
  cases z with
  | inner j₀ =>
    simp only [VegaVertex.inner.injEq, exists_eq_left', vegaGraphBase_adj_inner_inner,
      sum_inner_vegaDiffG hi, andrasfaiGraph_adj]
    dsimp [vegaDiffG]; have := j₀.isLt; split_ifs <;> omega
  | a | u =>
    simp only [reduceCtorEq, false_and, exists_false, ite_false, vegaGraphBase_adj_inner_a,
      vegaGraphBase_adj_inner_u, sum_inner_vegaDiffG hi]
    dsimp [vegaDiffG]; split_ifs <;> omega
  | b | v =>
    simp only [reduceCtorEq, false_and, exists_false, ite_false, vegaGraphBase_adj_inner_b,
      vegaGraphBase_adj_inner_v, sum_inner_vegaDiffG hi]
    dsimp [vegaDiffG]; split_ifs <;> omega
  | c | w =>
    simp only [reduceCtorEq, false_and, exists_false, ite_false, vegaGraphBase_adj_inner_c,
      vegaGraphBase_adj_inner_w, sum_inner_vegaDiffG hi]
    dsimp [vegaDiffG]; split_ifs <;> omega
  | x | y => simp

/-- On any active vertex `z`, the neighborhood sum of `vegaSignedWeight` is `9 * i - (6 + μ + ν)`.
-/
theorem sum_neighborFinset_vegaSignedWeight_of_vegaPresent (hi : 2 ≤ i) {z : VegaVertex i}
    (hz : VegaPresent i μ ν z) :
    ∑ z' ∈ (vegaGraphBase i).neighborFinset z, vegaSignedWeight i μ ν z' =
      9 * (i : ℤ) - (6 + (μ : ℤ) + (ν : ℤ)) := by
  simp only [vegaSignedWeight_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_neighborFinset_vegaWeight00 hi, sum_neighborFinset_vegaDiffF,
    sum_neighborFinset_vegaDiffG hi]
  have hf : (μ : ℤ) * (if z = .y then 2 else 1) = μ := by
    split_ifs with hy
    · simp [hz.1 hy]
    · exact mul_one _
  have hg : (ν : ℤ) * (if ∃ j, z = .inner j ∧ j.val = 2 * i - 1 then 2 else 1) = ν := by
    split_ifs with hj
    · rcases hj with ⟨j, hzj, hjv⟩; simp [hz.2 j hzj hjv]
    · exact mul_one _
  rw [hf, hg]; ring

/-- Constant neighborhood weight `∑ z' ∈ N(z), vegaWeight i μ ν z' = 9 * i - (6 + μ + ν)`. -/
theorem sum_neighborFinset_vegaWeight (hi : 2 ≤ i) (hμ : μ ≤ 1) (hν : ν ≤ 1)
    (z : VegaSubvertex i μ ν) :
    ∑ z' ∈ (vegaGraph i μ ν).neighborFinset z, vegaWeight i μ ν z' = 9 * i - (6 + μ + ν) := by
  have hsub := sum_subtype_eq_sum_vegaVertex hi hμ hν (fun z' ↦ (vegaGraphBase i).Adj z.1 z')
  have h1 : (vegaGraph i μ ν).neighborFinset z =
      Finset.univ.filter (fun z' ↦ (vegaGraphBase i).Adj z.1 z'.1) := by ext; simp
  have h2 : (vegaGraphBase i).neighborFinset z.1 =
      Finset.univ.filter (fun z' ↦ (vegaGraphBase i).Adj z.1 z') := by ext; simp
  have heq : ((∑ z' ∈ (vegaGraph i μ ν).neighborFinset z, vegaWeight i μ ν z' : ℕ) : ℤ) =
      9 * (i : ℤ) - (6 + (μ : ℤ) + (ν : ℤ)) := by
    rw [Nat.cast_sum, h1, Finset.sum_filter, hsub, ← Finset.sum_filter, ← h2,
      sum_neighborFinset_vegaSignedWeight_of_vegaPresent hi z.2]
  omega
end VegaWeightProps

/-- The Brandt–Pisanski `k`-regular blow-up `G_i^{μν}` of `vegaGraph i μ ν`. -/
def vegaRegularBlowup (i μ ν : ℕ) :
    SimpleGraph (Σ z : VegaSubvertex i μ ν, Fin (vegaWeight i μ ν z)) :=
  weightedBlowup (vegaGraph i μ ν) (vegaWeight i μ ν)

theorem vegaRegularBlowup_def (i μ ν : ℕ) :
    vegaRegularBlowup i μ ν = weightedBlowup (vegaGraph i μ ν) (vegaWeight i μ ν) := by rfl

@[simp] theorem vegaRegularBlowup_adj {i μ ν : ℕ}
    {q₁ q₂ : Σ z : VegaSubvertex i μ ν, Fin (vegaWeight i μ ν z)} :
    (vegaRegularBlowup i μ ν).Adj q₁ q₂ ↔ (vegaGraph i μ ν).Adj q₁.1 q₂.1 := Iff.rfl

/-- Decidable adjacency in `vegaRegularBlowup i μ ν`. -/
instance instDecidableRelVegaRegularBlowupAdj (i μ ν : ℕ) :
    DecidableRel (vegaRegularBlowup i μ ν).Adj :=
  fun _ _ ↦ decidable_of_iff _ vegaRegularBlowup_adj.symm

/-- `vegaRegularBlowup i μ ν` is a proper blow-up of `vegaGraph i μ ν` for `2 ≤ i`, `μ, ν ≤ 1`. -/
theorem isProperBlowup_vegaRegularBlowup {i μ ν : ℕ} (hi : 2 ≤ i) (hμ : μ ≤ 1) (hν : ν ≤ 1) :
    IsProperBlowup (vegaRegularBlowup i μ ν) (vegaGraph i μ ν) :=
  isProperBlowup_weightedBlowup (vegaWeight_pos hi hμ hν)

/-- Vertex count `3 * (9 * i - (6 + μ + ν)) - 1` of `vegaRegularBlowup i μ ν`. -/
theorem card_vegaRegularBlowup {i μ ν : ℕ} (hi : 2 ≤ i) (hμ : μ ≤ 1) (hν : ν ≤ 1) :
    Fintype.card (Σ z : VegaSubvertex i μ ν, Fin (vegaWeight i μ ν z)) =
      3 * (9 * i - (6 + μ + ν)) - 1 := by rw [card_weightedBlowup, sum_vegaWeight hi hμ hν]

/-- For `2 ≤ i`, `μ, ν ≤ 1`, `vegaRegularBlowup i μ ν` is `(9 * i - (6 + μ + ν))`-regular. -/
theorem isRegularOfDegree_vegaRegularBlowup {i μ ν : ℕ} (hi : 2 ≤ i) (hμ : μ ≤ 1) (hν : ν ≤ 1) :
    (vegaRegularBlowup i μ ν).IsRegularOfDegree (9 * i - (6 + μ + ν)) := fun q ↦ by
  have hset : (vegaRegularBlowup i μ ν).neighborFinset q =
      (weightedBlowup (vegaGraph i μ ν) (vegaWeight i μ ν)).neighborFinset q := by ext; simp
  rw [← card_neighborFinset_eq_degree, hset, card_neighborFinset_eq_degree,
    degree_weightedBlowup, sum_neighborFinset_vegaWeight hi hμ hν]

/-! ### 4. Unconditional Proper Blow-Up Characterizations -/

/-- Every `2`-colorable maximal triangle-free graph with an edge is a proper blow-up of `Γ_1`. -/
theorem isProperBlowup_andrasfaiGraph_one_of_colorable_two_of_adj {V : Type*} {G : SimpleGraph V}
    (hmax : IsMaximalTriangleFree G) (hcol : G.Colorable 2) {q₁ q₂ : V} (he : G.Adj q₁ q₂) :
    IsProperBlowup G (andrasfaiGraph 1) := by
  obtain ⟨col⟩ := hcol; have hne₀ : col q₁ ≠ col q₂ := col.valid he
  refine ⟨col, ⟨isBlowupOf_iff.mpr fun r s ↦ ?_, fun k ↦ ?_⟩⟩
  · rw [andrasfaiGraph_one_eq_top, top_adj]; refine ⟨fun hrs ↦ col.valid hrs, fun hcne ↦ ?_⟩
    by_contra hna
    obtain ⟨t, hrt, hst⟩ :=
      (isMaximalTriangleFree_iff.mp hmax).2 r s (fun h ↦ hcne (congrArg col h)) hna
    have := Fin.val_ne_of_ne (col.valid hrt); have := Fin.val_ne_of_ne (col.valid hst)
    have := Fin.val_ne_of_ne hcne
    have := (col r).isLt; have := (col s).isLt; have := (col t).isLt; omega
  · by_cases hk : k = col q₁; · exact ⟨q₁, hk.symm⟩
    · refine ⟨q₂, Fin.ext ?_⟩; have := Fin.val_ne_of_ne hk; have := Fin.val_ne_of_ne hne₀
      have := k.isLt; have := (col q₁).isLt; have := (col q₂).isLt; omega

/-- Every finite `2`-colorable maximal triangle-free graph with `0 < G.minDegree` is a proper
blow-up of `andrasfaiGraph 1`. -/
theorem isProperBlowup_andrasfaiGraph_one_of_colorable_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmax : IsMaximalTriangleFree G)
    (hcol : G.Colorable 2) (hpos : 0 < G.minDegree) : IsProperBlowup G (andrasfaiGraph 1) := by
  have hne : Nonempty V := by by_contra hemp; rw [not_nonempty_iff] at hemp; simp at hpos
  obtain ⟨q₁⟩ := hne
  have hdeg : 0 < G.degree q₁ := lt_of_lt_of_le hpos (G.minDegree_le_degree q₁)
  rw [← card_neighborFinset_eq_degree, Finset.card_pos] at hdeg; obtain ⟨q₂, hq₂⟩ := hdeg
  exact isProperBlowup_andrasfaiGraph_one_of_colorable_two_of_adj hmax hcol
    ((mem_neighborFinset G q₁ q₂).mp hq₂)

/-- Unconditional special case (`d = 2`): `cycleGraph 5` is a proper blow-up of `Γ_2`. -/
theorem isProperBlowup_cycleGraph_five_andrasfaiGraph_two :
    IsProperBlowup (cycleGraph 5) (andrasfaiGraph 2) :=
  ⟨andrasfaiGraphTwoIsoCycleGraphFive.symm,
    ⟨isBlowupOf_iff.mpr fun _ _ ↦ andrasfaiGraphTwoIsoCycleGraphFive.symm.map_rel_iff.symm,
      andrasfaiGraphTwoIsoCycleGraphFive.symm.surjective⟩⟩

/-- Unconditional verification of the Brandt–Thomassé conclusion on `cycleGraph 5`. -/
theorem brandtThomasse_conclusion_cycleGraph_five :
    IsMaximalTriangleFree (cycleGraph 5) ∧ 5 < 3 * (cycleGraph 5).minDegree ∧
      ((∃ d : ℕ, 1 ≤ d ∧ IsProperBlowup (cycleGraph 5) (andrasfaiGraph d)) ∨
        (∃ i μ ν : ℕ, 2 ≤ i ∧ μ ≤ 1 ∧ ν ≤ 1 ∧
          IsProperBlowup (cycleGraph 5) (vegaGraph i μ ν))) :=
  ⟨isMaximalTriangleFree_cycleGraph_five, by decide,
    Or.inl ⟨2, by decide, isProperBlowup_cycleGraph_five_andrasfaiGraph_two⟩⟩

end PaperLib.SimpleGraph
