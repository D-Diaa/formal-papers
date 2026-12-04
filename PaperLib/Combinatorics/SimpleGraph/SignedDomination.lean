module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Signed Domination in Simple Graphs

This module develops signed functions, closed-neighborhood label sums, signed dominating functions,
and the signed domination number on finite simple graphs under standard Lean axioms.

Given a finite simple graph `G : SimpleGraph V`, a function `f : V → ℤ` is a *signed dominating
function* if `f v ∈ {-1, 1}` for every vertex `v` and the sum of `f` over the closed neighborhood
`N_G[u] = {u} ∪ N_G(u)` is at least `1` for every vertex `u`. The *signed domination number* is
the minimum total weight `∑ v, f v` over all signed dominating functions on `G`.

## Main definitions

* `PaperLib.SimpleGraph.IsSignedFunction`: functions `f : V → ℤ` taking values in `{-1, 1}`.
* `PaperLib.SimpleGraph.signedOfFinset`: the `{-1, 1}`-valued indicator sending `P` to `1` and
  `Pᶜ` to `-1`.
* `PaperLib.SimpleGraph.closedNeighborSum`: the sum of `f` over the closed neighborhood
  `insert u (G.neighborFinset u)`.
* `PaperLib.SimpleGraph.IsSignedDominating`: signed functions whose closed-neighborhood sums are
  all at least `1`.
* `PaperLib.SimpleGraph.signedWeight`: total weight `∑ v, f v` of a vertex labeling.
* `PaperLib.SimpleGraph.signedDominationNum`: minimum weight of a signed dominating function on a
  finite simple graph.

## Main results

* `PaperLib.SimpleGraph.IsSignedFunction.sum_eq_two_mul_card_filter_sub_card`: for any `{-1, 1}`
  function `f` and `S : Finset V`, `∑ v ∈ S, f v = 2 * #{v ∈ S | f v = 1} - #S`.
* `PaperLib.SimpleGraph.IsSignedFunction.even_sum_add_card` and
  `PaperLib.SimpleGraph.exists_subset_sum_signedOfFinset_eq`: exact parity and range
  characterization of subset sums of signed functions.
* `PaperLib.SimpleGraph.IsSignedDominating.eq_one_of_degree_eq_one`: if `u` has degree `1` with
  unique neighbor `v`, every signed dominating function assigns `+1` to both `u` and `v`.
* `PaperLib.SimpleGraph.signedDominationNum_le_iff` and
  `PaperLib.SimpleGraph.exists_isSignedDominating_signedWeight_eq`: achievability and threshold
  characterization of the signed domination number.

## References

* J. E. Dunbar, S. T. Hedetniemi, M. A. Henning, and P. J. Slater, *Signed domination in graphs*,
  in *Graph Theory, Combinatorics, and Applications*, Vol. 1, Wiley, 1995, pp. 311–322.
* Z. Füredi and D. Mubayi, *Signed domination in regular graphs and set-systems*, J. Combin.
  Theory Ser. B 76(2):223–239, 1999, `doi:10.1006/jctb.1999.1904`.
-/

public section

namespace PaperLib.SimpleGraph

section SignedFunctions

variable {V W : Type*}

/-- A function `f : V → ℤ` is a *signed function* if every value is `-1` or `1`. -/
def IsSignedFunction (f : V → ℤ) : Prop :=
  ∀ v : V, f v = -1 ∨ f v = 1

/-- Unfolding equivalence for `IsSignedFunction`. -/
theorem isSignedFunction_iff {f : V → ℤ} :
    IsSignedFunction f ↔ ∀ v : V, f v = -1 ∨ f v = 1 :=
  Iff.rfl

/-- Every value of a signed function is at most `1`. -/
theorem IsSignedFunction.le_one {f : V → ℤ} (hf : IsSignedFunction f) (v : V) : f v ≤ 1 := by
  rcases hf v with h | h <;> omega

/-- Every value of a signed function is at least `-1`. -/
theorem IsSignedFunction.neg_one_le {f : V → ℤ} (hf : IsSignedFunction f) (v : V) : -1 ≤ f v := by
  rcases hf v with h | h <;> omega

/-- The constant `+1` function is a signed function. -/
theorem isSignedFunction_const_one : IsSignedFunction (fun _ : V ↦ (1 : ℤ)) :=
  fun _ ↦ Or.inr rfl

/-- The constant `-1` function is a signed function. -/
theorem isSignedFunction_const_neg_one : IsSignedFunction (fun _ : V ↦ (-1 : ℤ)) :=
  fun _ ↦ Or.inl rfl

/-- Precomposition preserves `IsSignedFunction`. -/
theorem IsSignedFunction.comp {f : W → ℤ} (hf : IsSignedFunction f) (g : V → W) :
    IsSignedFunction (f ∘ g) :=
  fun v ↦ hf (g v)

/-- The signed function associated to a finite subset `P : Finset V`, assigning `1` on `P` and
`-1` outside `P`. -/
def signedOfFinset [DecidableEq V] (P : Finset V) (v : V) : ℤ :=
  if v ∈ P then 1 else -1

@[simp]
theorem signedOfFinset_of_mem [DecidableEq V] {P : Finset V} {v : V} (hv : v ∈ P) :
    signedOfFinset P v = 1 := by
  simp [signedOfFinset, hv]

@[simp]
theorem signedOfFinset_of_notMem [DecidableEq V] {P : Finset V} {v : V} (hv : v ∉ P) :
    signedOfFinset P v = -1 := by
  simp [signedOfFinset, hv]

/-- `signedOfFinset P` is always a signed function. -/
theorem isSignedFunction_signedOfFinset [DecidableEq V] (P : Finset V) :
    IsSignedFunction (signedOfFinset P) := fun v ↦ by
  by_cases hv : v ∈ P
  · exact Or.inr (signedOfFinset_of_mem hv)
  · exact Or.inl (signedOfFinset_of_notMem hv)

/-- Every signed function on a finite type agrees with `signedOfFinset` on its `+1`-fiber. -/
theorem IsSignedFunction.eq_signedOfFinset [Fintype V] [DecidableEq V] {f : V → ℤ}
    (hf : IsSignedFunction f) :
    f = signedOfFinset (Finset.univ.filter fun v ↦ f v = 1) := by
  funext v
  simp only [signedOfFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hf v with h | h <;> simp [h]

/-- For any signed function `f` and finite set `S`, the sum `∑ v ∈ S, f v` equals
`2 * #{v ∈ S | f v = 1} - #S`. -/
theorem IsSignedFunction.sum_eq_two_mul_card_filter_sub_card {f : V → ℤ}
    (hf : IsSignedFunction f) (S : Finset V) :
    ∑ v ∈ S, f v = 2 * ((S.filter fun v ↦ f v = 1).card : ℤ) - (S.card : ℤ) := by
  classical
  have hpart : ∑ v ∈ S, f v =
      (∑ v ∈ S.filter (fun v ↦ f v = 1), f v) +
        ∑ v ∈ S.filter (fun v ↦ ¬ f v = 1), f v :=
    (Finset.sum_filter_add_sum_filter_not S (fun v ↦ f v = 1) f).symm
  have hpos : ∑ v ∈ S.filter (fun v ↦ f v = 1), f v =
      ((S.filter fun v ↦ f v = 1).card : ℤ) := by
    rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2]
    simp
  have hneg : ∑ v ∈ S.filter (fun v ↦ ¬ f v = 1), f v =
      -((S.filter fun v ↦ ¬ f v = 1).card : ℤ) := by
    have hval : ∀ v ∈ S.filter (fun v ↦ ¬ f v = 1), f v = -1 := fun v hv ↦
      (hf v).resolve_right (Finset.mem_filter.mp hv).2
    rw [Finset.sum_congr rfl hval]
    simp
  have hcard : (S.filter fun v ↦ f v = 1).card + (S.filter fun v ↦ ¬ f v = 1).card = S.card :=
    Finset.card_filter_add_card_filter_not (fun v ↦ f v = 1)
  omega

/-- Lower and upper cardinality bounds for the sum of a signed function over a finite set `S`. -/
theorem IsSignedFunction.abs_sum_le_card {f : V → ℤ} (hf : IsSignedFunction f) (S : Finset V) :
    -(S.card : ℤ) ≤ ∑ v ∈ S, f v ∧ ∑ v ∈ S, f v ≤ (S.card : ℤ) := by
  classical
  have hle : (S.filter fun v ↦ f v = 1).card ≤ S.card := Finset.card_filter_le _ _
  rw [hf.sum_eq_two_mul_card_filter_sub_card]
  omega

/-- The sum of a signed function over `S : Finset V` has the same parity as `S.card`. -/
theorem IsSignedFunction.even_sum_add_card {f : V → ℤ} (hf : IsSignedFunction f) (S : Finset V) :
    (∑ v ∈ S, f v + (S.card : ℤ)) % 2 = 0 := by
  classical
  rw [hf.sum_eq_two_mul_card_filter_sub_card]
  omega

/-- Sum of `signedOfFinset P` over `S` in terms of `#(S ∩ P)` and `#S`. -/
theorem sum_signedOfFinset [DecidableEq V] (P S : Finset V) :
    ∑ v ∈ S, signedOfFinset P v = 2 * ((S ∩ P).card : ℤ) - (S.card : ℤ) := by
  rw [(isSignedFunction_signedOfFinset P).sum_eq_two_mul_card_filter_sub_card]
  have hflt : (S.filter fun v ↦ signedOfFinset P v = 1) = S ∩ P := by
    ext v
    by_cases hv : v ∈ P <;> simp [signedOfFinset, hv]
  rw [hflt]

/-- Any integer `w` between `-S.card` and `S.card` with `(w + S.card) % 2 = 0` is realized as
`∑ v ∈ S, signedOfFinset P v` for a subset `P ⊆ S` of cardinality `((w + S.card) / 2).toNat`. -/
theorem exists_subset_sum_signedOfFinset_eq [DecidableEq V] (S : Finset V) {w : ℤ}
    (hlow : -(S.card : ℤ) ≤ w) (hhigh : w ≤ (S.card : ℤ))
    (heven : (w + (S.card : ℤ)) % 2 = 0) :
    ∃ P ⊆ S, P.card = ((w + (S.card : ℤ)) / 2).toNat ∧
      ∑ v ∈ S, signedOfFinset P v = w := by
  set k : ℕ := ((w + (S.card : ℤ)) / 2).toNat
  have hk_le : k ≤ S.card := by omega
  obtain ⟨P, hPS, hPcard⟩ := Finset.exists_subset_card_eq hk_le
  refine ⟨P, hPS, hPcard, ?_⟩
  rw [sum_signedOfFinset, Finset.inter_eq_right.mpr hPS, hPcard]
  omega

end SignedFunctions

section SignedDomination

variable {V W : Type*}

/-- Sum of a vertex labeling `f : V → ℤ` over the closed neighborhood `{u} ∪ N_G(u)` of `u` in
`G`. -/
def closedNeighborSum [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℤ) (u : V) : ℤ :=
  ∑ v ∈ insert u (G.neighborFinset u), f v

/-- Decomposition of `closedNeighborSum G f u` into `f u` plus the open-neighborhood sum. -/
theorem closedNeighborSum_eq_add [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℤ) (u : V) :
    closedNeighborSum G f u = f u + ∑ v ∈ G.neighborFinset u, f v :=
  Finset.sum_insert (G.notMem_neighborFinset_self u)

/-- A function `f : V → ℤ` is a *signed dominating function* of `G` if `f` takes values in
`{-1, 1}` and every closed neighborhood has sum at least `1`. -/
def IsSignedDominating [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℤ) : Prop :=
  IsSignedFunction f ∧ ∀ u : V, 1 ≤ closedNeighborSum G f u

/-- Unfolding equivalence for `IsSignedDominating`. -/
theorem isSignedDominating_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℤ} :
    IsSignedDominating G f ↔ IsSignedFunction f ∧ ∀ u : V, 1 ≤ closedNeighborSum G f u :=
  Iff.rfl

/-- Decidability of `IsSignedDominating G f` on finite vertex types. -/
instance instDecidableIsSignedDominating [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℤ) : Decidable (IsSignedDominating G f) :=
  inferInstanceAs (Decidable ((∀ v : V, f v = -1 ∨ f v = 1) ∧ ∀ u : V, 1 ≤ closedNeighborSum G f u))

/-- Underlying `IsSignedFunction` of a signed dominating function. -/
theorem IsSignedDominating.isSignedFunction [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℤ} (hf : IsSignedDominating G f) : IsSignedFunction f :=
  hf.1

/-- Closed-neighborhood domination inequality `1 ≤ closedNeighborSum G f u`. -/
theorem IsSignedDominating.one_le_closedNeighborSum [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℤ} (hf : IsSignedDominating G f)
    (u : V) : 1 ≤ closedNeighborSum G f u :=
  hf.2 u

/-- In every closed neighborhood, a signed dominating function assigns `+1` to a strict majority
of vertices (`#N_G[u] + 1 ≤ 2 * #{v ∈ N_G[u] | f v = 1}`). -/
theorem IsSignedDominating.card_lt_two_mul_pos_closedNeighbor [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℤ} (hf : IsSignedDominating G f)
    (u : V) :
    (insert u (G.neighborFinset u)).card + 1 ≤
      2 * ((insert u (G.neighborFinset u)).filter fun v ↦ f v = 1).card := by
  have hsum := hf.one_le_closedNeighborSum u
  rw [closedNeighborSum, hf.isSignedFunction.sum_eq_two_mul_card_filter_sub_card] at hsum
  omega

/-- Majority-count characterization of `IsSignedDominating`. -/
theorem isSignedDominating_iff_card_lt_two_mul_pos [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℤ} :
    IsSignedDominating G f ↔ IsSignedFunction f ∧
      ∀ u : V, (insert u (G.neighborFinset u)).card + 1 ≤
        2 * ((insert u (G.neighborFinset u)).filter fun v ↦ f v = 1).card := by
  refine ⟨fun hf ↦ ⟨hf.isSignedFunction, hf.card_lt_two_mul_pos_closedNeighbor⟩,
    fun ⟨hf, hmaj⟩ ↦ ⟨hf, fun u ↦ ?_⟩⟩
  have hu := hmaj u
  rw [closedNeighborSum, hf.sum_eq_two_mul_card_filter_sub_card]
  omega

/-- The constant `+1` function is a signed dominating function on every finite simple graph. -/
theorem isSignedDominating_const_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsSignedDominating G (fun _ : V ↦ (1 : ℤ)) := by
  refine ⟨isSignedFunction_const_one, fun u ↦ ?_⟩
  simp only [closedNeighborSum, Finset.sum_const,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u), nsmul_eq_mul, mul_one]
  omega

/-- **Pendant-vertex forced `+1` lemma**: if `u` has degree `1` in `G` and `v` is adjacent to `u`,
then every signed dominating function `f` of `G` satisfies `f u = 1` and `f v = 1`. -/
theorem IsSignedDominating.eq_one_of_degree_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℤ} (hf : IsSignedDominating G f)
    {u v : V} (hdeg : G.degree u = 1) (hadj : G.Adj u v) :
    f u = 1 ∧ f v = 1 := by
  have hcard : (G.neighborFinset u).card = 1 := by
    rwa [G.card_neighborFinset_eq_degree]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hvw : v = w := Finset.mem_singleton.mp (hw ▸ (G.mem_neighborFinset u v).mpr hadj)
  subst hvw
  have hdom := hf.one_le_closedNeighborSum u
  rw [closedNeighborSum_eq_add, hw, Finset.sum_singleton] at hdom
  rcases hf.isSignedFunction u with hu | hu <;> rcases hf.isSignedFunction v with hv | hv <;> omega

/-- Total weight `∑ v, f v` of a vertex function `f : V → ℤ` on a finite type. -/
def signedWeight [Fintype V] (f : V → ℤ) : ℤ :=
  ∑ v : V, f v

@[simp]
theorem signedWeight_const_one [Fintype V] :
    signedWeight (fun _ : V ↦ (1 : ℤ)) = (Fintype.card V : ℤ) := by
  simp [signedWeight]

/-- Total weight of a signed function in terms of the cardinality of its `+1`-set. -/
theorem IsSignedFunction.signedWeight_eq [Fintype V] {f : V → ℤ}
    (hf : IsSignedFunction f) :
    signedWeight f = 2 * ((Finset.univ.filter fun v ↦ f v = 1).card : ℤ) - (Fintype.card V : ℤ) :=
  hf.sum_eq_two_mul_card_filter_sub_card Finset.univ

/-- Graph isomorphisms preserve `IsSignedDominating` and `signedWeight`. -/
theorem isSignedDominating_comp_iso [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {f : W → ℤ} (hf : IsSignedDominating H f) :
    IsSignedDominating G (f ∘ e) := by
  refine ⟨hf.isSignedFunction.comp e, fun u ↦ ?_⟩
  have himg : (insert u (G.neighborFinset u)).map e.toEquiv.toEmbedding =
      insert (e u) (H.neighborFinset (e u)) := by
    ext w
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_insert,
      _root_.SimpleGraph.mem_neighborFinset]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl | hadj, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (e.map_rel_iff.mpr hadj)
    · rintro (rfl | hadj)
      · exact ⟨u, Or.inl rfl, rfl⟩
      · exact ⟨e.symm w, Or.inr (by simpa using e.symm.map_rel_iff.mpr hadj), by simp⟩
  have hsum : closedNeighborSum G (f ∘ e) u = closedNeighborSum H f (e u) := by
    rw [closedNeighborSum, closedNeighborSum, ← himg, Finset.sum_map]
    rfl
  rw [hsum]
  exact hf.one_le_closedNeighborSum (e u)

/-- Graph equivalences preserve `signedWeight`. -/
theorem signedWeight_comp_equiv [Fintype V] [Fintype W] (e : V ≃ W) (f : W → ℤ) :
    signedWeight (f ∘ e) = signedWeight f :=
  Equiv.sum_comp e f

private theorem univ_mem_signedDomFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Finset.univ : Finset V) ∈
      (Finset.univ : Finset (Finset V)).filter
        (fun P ↦ IsSignedDominating G (signedOfFinset P)) := by
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have heq : signedOfFinset (Finset.univ : Finset V) = fun _ ↦ (1 : ℤ) := by
    funext v; simp [signedOfFinset]
  rw [heq]
  exact isSignedDominating_const_one G

/-- The *signed domination number* `γ_s(G)` of a finite simple graph `G`: the minimum weight
`signedWeight f` over all signed dominating functions `f` of `G`. -/
def signedDominationNum [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℤ :=
  ((Finset.univ : Finset (Finset V)).filter
    (fun P ↦ IsSignedDominating G (signedOfFinset P))).inf'
    ⟨Finset.univ, univ_mem_signedDomFinset G⟩
    (fun P ↦ signedWeight (signedOfFinset P))

/-- Every signed dominating function `f` on `G` has weight at least `signedDominationNum G`. -/
theorem IsSignedDominating.signedDominationNum_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℤ} (hf : IsSignedDominating G f) :
    signedDominationNum G ≤ signedWeight f := by
  let P : Finset V := Finset.univ.filter fun v ↦ f v = 1
  have hfeq : f = signedOfFinset P := hf.isSignedFunction.eq_signedOfFinset
  have hmem : P ∈ (Finset.univ : Finset (Finset V)).filter
      (fun Q ↦ IsSignedDominating G (signedOfFinset Q)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ P, hfeq ▸ hf⟩
  have hle : signedDominationNum G ≤ signedWeight (signedOfFinset P) :=
    Finset.inf'_le (fun Q ↦ signedWeight (signedOfFinset Q)) hmem
  rwa [← hfeq] at hle

/-- Every finite simple graph admits a signed dominating function achieving
`signedDominationNum G`. -/
theorem exists_isSignedDominating_signedWeight_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ f : V → ℤ, IsSignedDominating G f ∧ signedWeight f = signedDominationNum G := by
  obtain ⟨P, hP, hmin⟩ := Finset.exists_mem_eq_inf'
    ⟨Finset.univ, univ_mem_signedDomFinset G⟩
    (fun Q ↦ signedWeight (signedOfFinset Q))
  exact ⟨signedOfFinset P, (Finset.mem_filter.mp hP).2, hmin.symm⟩

/-- Threshold characterization: `signedDominationNum G ≤ k` if and only if `G` admits a signed
dominating function of weight at most `k`. -/
theorem signedDominationNum_le_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℤ} :
    signedDominationNum G ≤ k ↔
      ∃ f : V → ℤ, IsSignedDominating G f ∧ signedWeight f ≤ k := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf, hfk⟩ ↦ hf.signedDominationNum_le.trans hfk⟩
  obtain ⟨f, hf, hfeq⟩ := exists_isSignedDominating_signedWeight_eq G
  exact ⟨f, hf, hfeq.le.trans h⟩

/-- Cardinality bounds `-(Fintype.card V) ≤ signedDominationNum G ≤ Fintype.card V`. -/
theorem signedDominationNum_bounds [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    -(Fintype.card V : ℤ) ≤ signedDominationNum G ∧
      signedDominationNum G ≤ (Fintype.card V : ℤ) := by
  obtain ⟨f, hf, hfeq⟩ := exists_isSignedDominating_signedWeight_eq G
  have hb := hf.isSignedFunction.abs_sum_le_card Finset.univ
  refine ⟨?_, ?_⟩
  · rw [← hfeq, signedWeight]
    simpa using hb.1
  · exact (isSignedDominating_const_one G).signedDominationNum_le.trans_eq signedWeight_const_one

/-- Graph isomorphisms preserve `signedDominationNum`. -/
theorem signedDominationNum_congr [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : signedDominationNum G = signedDominationNum H := by
  apply le_antisymm
  · obtain ⟨f, hf, hfeq⟩ := exists_isSignedDominating_signedWeight_eq H
    calc signedDominationNum G ≤ signedWeight (f ∘ e) :=
          (isSignedDominating_comp_iso e hf).signedDominationNum_le
      _ = signedWeight f := signedWeight_comp_equiv e.toEquiv f
      _ = signedDominationNum H := hfeq
  · obtain ⟨f, hf, hfeq⟩ := exists_isSignedDominating_signedWeight_eq G
    calc signedDominationNum H ≤ signedWeight (f ∘ e.symm) :=
          (isSignedDominating_comp_iso e.symm hf).signedDominationNum_le
      _ = signedWeight f := signedWeight_comp_equiv e.symm.toEquiv f
      _ = signedDominationNum G := hfeq

-- Non-vacuity and sharpness examples on `Fin 3` (`K_3` vs edgeless graph)
example : signedDominationNum (⊤ : SimpleGraph (Fin 3)) = 1 := by
  apply le_antisymm
  · rw [signedDominationNum_le_iff]
    refine ⟨fun i ↦ if i = 2 then -1 else 1, ⟨?_, ?_⟩, ?_⟩
    · intro v; fin_cases v <;> decide
    · intro u; fin_cases u <;> decide
    · decide
  · obtain ⟨f, hf, hfeq⟩ := exists_isSignedDominating_signedWeight_eq (⊤ : SimpleGraph (Fin 3))
    have hdom := hf.one_le_closedNeighborSum 0
    have hclosed : insert (0 : Fin 3) ((⊤ : SimpleGraph (Fin 3)).neighborFinset 0) =
        Finset.univ := by decide
    rw [closedNeighborSum, hclosed] at hdom
    rw [← hfeq, signedWeight]
    exact hdom

example : signedDominationNum (⊥ : SimpleGraph (Fin 3)) = 3 := by
  apply le_antisymm
  · exact (signedDominationNum_bounds (⊥ : SimpleGraph (Fin 3))).2
  · obtain ⟨f, hf, hfeq⟩ := exists_isSignedDominating_signedWeight_eq (⊥ : SimpleGraph (Fin 3))
    have hsingle (u : Fin 3) : 1 ≤ f u := by
      have hdom := hf.one_le_closedNeighborSum u
      have hclosed : insert u ((⊥ : SimpleGraph (Fin 3)).neighborFinset u) = {u} := by
        ext v; simp
      simpa [closedNeighborSum, hclosed] using hdom
    have h0 := hsingle 0; have h1 := hsingle 1; have h2 := hsingle 2
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [← hfeq, signedWeight, huniv]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
    omega

end SignedDomination

end PaperLib.SimpleGraph
