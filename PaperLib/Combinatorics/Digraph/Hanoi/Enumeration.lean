module

public import PaperLib.Combinatorics.Digraph.Hanoi.Basic
public import PaperLib.Combinatorics.Digraph.Hanoi.Decomposition
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Arc Enumeration and Vertex Outdegrees of Restricted Hanoi Digraphs

This module develops the exact enumerative combinatorics and local degree formulas of finite
restricted Tower of Hanoi state digraphs `PaperLib.Digraph.restrictedHanoi D ι` and undirected
graphs `PaperLib.SimpleGraph.hanoiGraph G ι`:

1. **Per-disc move arc decomposition**:
   `PaperLib.Digraph.hanoiDiscArcSet D k` isolates the legal move arcs in which disc `k : ι` is
   moved; distinct discs yield pairwise disjoint arc sets whose union over `ι` equals
   `(restrictedHanoi D ι).arcSet`, and `PaperLib.Digraph.hanoiDiscArcCount D k` counts
   `hanoiDiscArcSet D k` invariantly under digraph and disc-order isomorphisms
   (`PaperLib.Digraph.Iso.hanoiDiscArcCount_eq`).
2. **Exact per-disc arc count and recurrences**:
   for `2 ≤ Fintype.card V`, fibering over loopless movement arcs `(p, q)` of `D` proves
   `hanoiDiscArcCount D k = D.loopless.arcCount * |V| ^ #{d | k < d} * (|V| - 2) ^ #{d | d < k}`
   (`PaperLib.Digraph.hanoiDiscArcCount_eq`), with loopless, `Fin n`, and division-free recurrence
   specializations (`PaperLib.Digraph.card_mul_hanoiDiscArcCount_fin_succ`,
   `PaperLib.Digraph.hanoiDiscArcCount_fin_castSucc`).
3. **Closed-form total arc count and canonical movement topologies**:
   summing over `k : ι` via `Fintype.orderIsoFinOfCardEq` and telescoping the resulting geometric
   series yields
   `2 * (restrictedHanoi D ι).arcCount = D.loopless.arcCount * (|V| ^ |ι| - (|V| - 2) ^ |ι|)`
   (`PaperLib.Digraph.two_mul_arcCount_restrictedHanoi`), together with loopless, `ℚ`-valued, and
   standard-family specializations for undirected graphs (`PaperLib.SimpleGraph.arcCount_toDigraph`,
   `PaperLib.SimpleGraph.two_mul_card_edgeFinset_hanoiGraph`,
   `PaperLib.SimpleGraph.card_edgeFinset_hanoiGraph_rat`), complete graphs `K_m`, directed cycles,
   paths (`SimpleGraph.pathGraph`), and stars (`SimpleGraph.starGraph`).
4. **Configuration outdegree, indegree, and `{0, 1}`-indicator sum**:
   `PaperLib.Digraph.outDegree_restrictedHanoi_eq_card_filter` bijects outgoing moves from
   `u : ι → V` with loopless arcs `(p, q)` of `D` whose source peg `p` is occupied in `u` and whose
   minimum disc on `p` is strictly smaller than every disc on `q`;
   `PaperLib.Digraph.outDegree_restrictedHanoi_int`,
   `PaperLib.Digraph.IsLoopless.outDegree_restrictedHanoi_int`,
   `PaperLib.Digraph.inDegree_restrictedHanoi_int`, and
   `PaperLib.Digraph.IsLoopless.inDegree_restrictedHanoi_int` express outdegrees and indegrees
   in `ℤ` as algebraic polynomials in `PaperLib.Digraph.hanoiNonemptyInd` and
   `PaperLib.Digraph.hanoiMinLeInd`; and
   `PaperLib.Digraph.IsLoopless.sum_outDegree_indicator_eq_arcCount` and
   `PaperLib.Digraph.IsLoopless.two_mul_sum_outDegree_indicator_eq` recover total arc counts by
   directed handshaking.
5. **Concrete benchmark witnesses**:
   explicit unnamed `example` evaluations on `Fin 2`, `Fin 3`, and `Fin 4` (including loop
   sharpness on `⊤ : Digraph (Fin 2)`).

## Main declarations

- `PaperLib.Digraph.hanoiDiscArcSet`, `PaperLib.Digraph.mem_hanoiDiscArcSet_iff`,
  `PaperLib.Digraph.disjoint_hanoiDiscArcSet`, `PaperLib.Digraph.iUnion_hanoiDiscArcSet`,
  `PaperLib.Digraph.hanoiDiscArcSet_loopless`, `PaperLib.Digraph.hanoiDiscArcCount`,
  `PaperLib.Digraph.hanoiDiscArcCount_loopless`,
  `PaperLib.Digraph.hanoiDiscArcCount_eq_card_filter`,
  `PaperLib.Digraph.Iso.hanoiDiscArcCount_eq`
- `PaperLib.Digraph.hanoiDiscArcCount_eq`, `PaperLib.Digraph.IsLoopless.hanoiDiscArcCount_eq`,
  `PaperLib.Digraph.hanoiDiscArcCount_fin_eq`,
  `PaperLib.Digraph.IsLoopless.hanoiDiscArcCount_fin_eq`,
  `PaperLib.Digraph.card_mul_hanoiDiscArcCount_fin_succ`,
  `PaperLib.Digraph.hanoiDiscArcCount_fin_castSucc`
- `PaperLib.Digraph.arcCount_restrictedHanoi_eq_sum`,
  `PaperLib.Digraph.two_mul_arcCount_restrictedHanoi`,
  `PaperLib.Digraph.IsLoopless.two_mul_arcCount_restrictedHanoi`,
  `PaperLib.Digraph.arcCount_restrictedHanoi_rat`,
  `PaperLib.Digraph.IsLoopless.arcCount_restrictedHanoi_rat`,
  `PaperLib.Digraph.hanoiDiscArcCount_fin_directedCycle`,
  `PaperLib.Digraph.two_mul_arcCount_restrictedHanoi_directedCycle`,
  `PaperLib.Digraph.arcCount_restrictedHanoi_directedCycle_rat`
- `PaperLib.SimpleGraph.arcCount_toDigraph`,
  `PaperLib.SimpleGraph.two_mul_card_edgeFinset_hanoiGraph`,
  `PaperLib.SimpleGraph.card_edgeFinset_hanoiGraph_rat`,
  `PaperLib.SimpleGraph.arcCount_restrictedHanoi_top`,
  `PaperLib.SimpleGraph.arcCount_restrictedHanoi_top_rat`,
  `PaperLib.SimpleGraph.two_mul_card_edgeFinset_hanoiGraph_top`,
  `PaperLib.SimpleGraph.card_edgeFinset_hanoiGraph_top_rat`,
  `PaperLib.SimpleGraph.two_mul_card_edgeFinset_hanoiGraph_top_fin_three`,
  `PaperLib.SimpleGraph.card_edgeFinset_hanoiGraph_top_fin_three_rat`,
  `PaperLib.SimpleGraph.card_edgeFinset_pathGraph`,
  `PaperLib.SimpleGraph.hanoiDiscArcCount_fin_pathGraph`,
  `PaperLib.SimpleGraph.arcCount_restrictedHanoi_pathGraph`,
  `PaperLib.SimpleGraph.card_edgeFinset_starGraph`,
  `PaperLib.SimpleGraph.hanoiDiscArcCount_fin_starGraph`,
  `PaperLib.SimpleGraph.arcCount_restrictedHanoi_starGraph`
- `PaperLib.Digraph.hanoiPegDiscFinset`, `PaperLib.Digraph.mem_hanoiPegDiscFinset_iff`,
  `PaperLib.Digraph.coe_hanoiPegDiscFinset`, `PaperLib.Digraph.disjoint_hanoiPegDiscFinset`,
  `PaperLib.Digraph.hanoiNonemptyInd`, `PaperLib.Digraph.hanoiNonemptyInd_of_nonempty`,
  `PaperLib.Digraph.hanoiNonemptyInd_empty`, `PaperLib.Digraph.hanoiNonemptyInd_of_not_nonempty`,
  `PaperLib.Digraph.hanoiMinLeInd`, `PaperLib.Digraph.hanoiMinLeInd_empty_left`,
  `PaperLib.Digraph.hanoiMinLeInd_empty_right`, `PaperLib.Digraph.hanoiMinLeInd_of_nonempty`,
  `PaperLib.Digraph.hanoiMinLeInd_of_min'_le`, `PaperLib.Digraph.hanoiMinLeInd_of_lt_min'`,
  `PaperLib.Digraph.outDegree_restrictedHanoi_eq_card_filter`,
  `PaperLib.Digraph.outDegree_restrictedHanoi_int`,
  `PaperLib.Digraph.IsLoopless.outDegree_restrictedHanoi_int`,
  `PaperLib.Digraph.inDegree_restrictedHanoi_int`,
  `PaperLib.Digraph.IsLoopless.inDegree_restrictedHanoi_int`,
  `PaperLib.Digraph.IsLoopless.sum_outDegree_indicator_eq_arcCount`,
  `PaperLib.Digraph.IsLoopless.two_mul_sum_outDegree_indicator_eq`

## References

- A. M. Hinz, S. Klavžar, U. Milutinović, and C. Petr, *The Tower of Hanoi – Myths and Maths*,
  Birkhäuser, 2013, doi:10.1007/978-3-0348-0237-6.
- S. Klavžar and U. Milutinović, *Graphs $S(n, k)$ and a Variant of the Tower of Hanoi Problem*,
  Czechoslovak Math. J. 47 (1997), 95–104, doi:10.1023/A:1022444205860.
- D. Romik, *Shortest Paths in the Tower of Hanoi Graph and Finite Automata*, SIAM Journal on
  Discrete Mathematics (2006), doi:10.1137/050628660.
- A. Sapir, *The Tower of Hanoi with Forbidden Moves*, The Computer Journal 47 (2004), 20–24,
  doi:10.1093/comjnl/47.1.20.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge University Press, 1997,
  doi:10.1017/cbo9780511805967.
-/

public section

open Finset Function

namespace PaperLib.Digraph

open _root_.Digraph

section DiscMoveArcs

/-- The set of directed move arcs `(u, v)` of `restrictedHanoi D ι` in which disc `k : ι` changes
peg (`u k ≠ v k`). -/
@[expose] def hanoiDiscArcSet {V ι : Type*} [LinearOrder ι] (D : _root_.Digraph V) (k : ι) :
    Set ((ι → V) × (ι → V)) :=
  {e | (restrictedHanoi D ι).Adj e.1 e.2 ∧ e.1 k ≠ e.2 k}

/-- Membership characterization for `PaperLib.Digraph.hanoiDiscArcSet`. -/
@[grind =]
theorem mem_hanoiDiscArcSet_iff {V ι : Type*} [LinearOrder ι] {D : _root_.Digraph V} {k : ι}
    {e : (ι → V) × (ι → V)} :
    e ∈ hanoiDiscArcSet D k ↔ (restrictedHanoi D ι).Adj e.1 e.2 ∧ e.1 k ≠ e.2 k := .rfl

/-- Distinct discs `k₁ ≠ k₂` determine disjoint move-arc sets in `restrictedHanoi D ι`. -/
theorem disjoint_hanoiDiscArcSet {V ι : Type*} [LinearOrder ι] (D : _root_.Digraph V) {k₁ k₂ : ι}
    (hk : k₁ ≠ k₂) : Disjoint (hanoiDiscArcSet D k₁) (hanoiDiscArcSet D k₂) := by
  refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
  have h₁ := restrictedHanoi_adj_and_ne_iff.mp he₁
  exact he₂.2 (h₁.2.2.1 k₂ hk.symm).symm

/-- Every arc of `restrictedHanoi D ι` moves some disc, so the sets `hanoiDiscArcSet D k` cover
`(restrictedHanoi D ι).arcSet`. -/
theorem iUnion_hanoiDiscArcSet {V ι : Type*} [LinearOrder ι] (D : _root_.Digraph V) :
    (⋃ k : ι, hanoiDiscArcSet D k) = (restrictedHanoi D ι).arcSet := by
  ext e
  simp only [Set.mem_iUnion, mem_hanoiDiscArcSet_iff, mem_arcSet_iff]
  refine ⟨fun ⟨_, hadj, _⟩ ↦ hadj, fun hadj ↦ ?_⟩
  obtain ⟨k, ⟨hne, _⟩, _⟩ := restrictedHanoi_adj_iff.mp hadj
  exact ⟨k, hadj, hne⟩

/-- Deleting self-loops of `D` leaves every per-disc move-arc set unchanged. -/
@[simp]
theorem hanoiDiscArcSet_loopless {V ι : Type*} [LinearOrder ι] (D : _root_.Digraph V) (k : ι) :
    hanoiDiscArcSet D.loopless k = hanoiDiscArcSet D k := by
  ext e
  simp [mem_hanoiDiscArcSet_iff]

/-- The `Set.ncard` of directed move arcs of `restrictedHanoi D ι` that move disc `k`. -/
@[expose] noncomputable def hanoiDiscArcCount {V ι : Type*} [LinearOrder ι]
    (D : _root_.Digraph V) (k : ι) : ℕ :=
  (hanoiDiscArcSet D k).ncard

/-- Deleting self-loops of `D` leaves `hanoiDiscArcCount D k` unchanged. -/
@[simp]
theorem hanoiDiscArcCount_loopless {V ι : Type*} [LinearOrder ι]
    (D : _root_.Digraph V) (k : ι) :
    hanoiDiscArcCount D.loopless k = hanoiDiscArcCount D k := by
  rw [hanoiDiscArcCount, hanoiDiscArcCount, hanoiDiscArcSet_loopless]

/-- Under decidable equality on `V` and decidable adjacency on `D`, `hanoiDiscArcCount D k` equals
the cardinality of `{e | (restrictedHanoi D ι).Adj e.1 e.2 ∧ e.1 k ≠ e.2 k}`. -/
theorem hanoiDiscArcCount_eq_card_filter {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [LinearOrder ι] (D : _root_.Digraph V) [DecidableRel D.Adj] (k : ι) :
    hanoiDiscArcCount D k =
      #{e : (ι → V) × (ι → V) | (restrictedHanoi D ι).Adj e.1 e.2 ∧ e.1 k ≠ e.2 k} := by
  rw [hanoiDiscArcCount, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp [mem_hanoiDiscArcSet_iff]

/-- Per-disc move-arc counts are invariant under peg digraph isomorphisms and disc order
isomorphisms. -/
theorem Iso.hanoiDiscArcCount_eq {V W ι κ : Type*}
    [LinearOrder ι] [LinearOrder κ] {D : _root_.Digraph V} {E : _root_.Digraph W} (φ : D.Iso E)
    (e : ι ≃o κ) (k : ι) :
    hanoiDiscArcCount E (e k) = hanoiDiscArcCount D k := by
  rw [hanoiDiscArcCount, hanoiDiscArcCount]
  let Φ : ((ι → V) × (ι → V)) → ((κ → W) × (κ → W)) :=
    Prod.map (Iso.restrictedHanoi φ e) (Iso.restrictedHanoi φ e)
  have hinj : Injective Φ :=
    (Iso.restrictedHanoi φ e).injective.prodMap (Iso.restrictedHanoi φ e).injective
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext x
  simp only [Set.mem_image, mem_hanoiDiscArcSet_iff]
  constructor
  · rintro ⟨hadj, hne⟩
    refine ⟨((Iso.restrictedHanoi φ e).symm x.1, (Iso.restrictedHanoi φ e).symm x.2), ?_, ?_⟩
    · refine ⟨((Iso.restrictedHanoi φ e).symm.map_rel_iff).mpr hadj, ?_⟩
      intro hEq
      have hEq' := congrArg φ hEq
      simp only [Iso.restrictedHanoi_symm_apply, Function.comp_apply, RelIso.apply_symm_apply]
        at hEq'
      exact hne hEq'
    · ext d <;> simp [Φ]
  · rintro ⟨⟨u, v⟩, ⟨hadj, hne⟩, rfl⟩
    refine ⟨((Iso.restrictedHanoi φ e).map_rel_iff).mpr hadj, ?_⟩
    simp [Φ, φ.injective.eq_iff, hne]

end DiscMoveArcs

section PerDiscArcCount

/-- **Exact per-disc arc count**: for `2 ≤ Fintype.card V`, the number of legal move arcs in
`restrictedHanoi D ι` moving disc `k` equals
`D.loopless.arcCount * |V| ^ #{d | k < d} * (|V| - 2) ^ #{d | d < k}`. -/
theorem hanoiDiscArcCount_eq {V ι : Type*} [Fintype V] [Fintype ι] [LinearOrder ι]
    {D : _root_.Digraph V} (hV : 2 ≤ Fintype.card V) (k : ι) :
    hanoiDiscArcCount D k =
      D.loopless.arcCount * Fintype.card V ^ #{d : ι | k < d} *
        (Fintype.card V - 2) ^ #{d : ι | d < k} := by
  classical
  rw [hanoiDiscArcCount_eq_card_filter, arcCount_eq_card_filter]
  let S_gt : Finset ι := {d : ι | k < d}
  let S_lt : Finset ι := {d : ι | d < k}
  let A : Finset (V × V) := {pq : V × V | D.loopless.Adj pq.1 pq.2}
  let M : Finset ((ι → V) × (ι → V)) :=
    {e : (ι → V) × (ι → V) | (restrictedHanoi D ι).Adj e.1 e.2 ∧ e.1 k ≠ e.2 k}
  have hmaps : ∀ e ∈ M, (e.1 k, e.2 k) ∈ A := by
    intro e he
    simp only [M, mem_filter, mem_univ, true_and] at he
    have h := restrictedHanoi_adj_and_ne_iff.mp he
    simp [A, loopless_adj, h.2.1, h.1]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ pq ∈ A,
      #{e ∈ M | (e.1 k, e.2 k) = pq} =
        Fintype.card V ^ #S_gt * (Fintype.card V - 2) ^ #S_lt := by
    rintro ⟨p, q⟩ hpqA
    simp only [A, mem_filter, mem_univ, true_and, loopless_adj] at hpqA
    rcases hpqA with ⟨hadj, hpq⟩
    let W : Finset V := Finset.univ \ {p, q}
    have hcardW : #W = Fintype.card V - 2 := by
      apply Nat.add_right_cancel (m := 2)
      calc
        #W + 2 = #W + #({p, q} : Finset V) := by rw [Finset.card_pair hpq]
        _ = #Finset.univ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
        _ = Fintype.card V := Finset.card_univ
        _ = Fintype.card V - 2 + 2 := (Nat.sub_add_cancel hV).symm
    let mkCfg : (↥S_gt → V) × (↥S_lt → ↥W) → (ι → V) := fun gf d ↦
      if hlt : d < k then (gf.2 ⟨d, mem_filter.mpr ⟨mem_univ d, hlt⟩⟩).1
      else if hgt : k < d then gf.1 ⟨d, mem_filter.mpr ⟨mem_univ d, hgt⟩⟩
      else p
    have hbij :
        #{e ∈ M | (e.1 k, e.2 k) = (p, q)} =
          #(Finset.univ : Finset ((↥S_gt → V) × (↥S_lt → ↥W))) := by
      symm
      refine Finset.card_bij (fun gf _ ↦ (mkCfg gf, Function.update (mkCfg gf) k q))
        (fun gf _ ↦ ?_) (fun gf₁ _ gf₂ _ hEq ↦ ?_) (fun e he ↦ ?_)
      · have huk : mkCfg gf k = p := by simp [mkCfg]
        have hlt_val : ∀ d, d < k → mkCfg gf d ≠ p ∧ mkCfg gf d ≠ q := by
          intro d hdk
          have hw := (gf.2 ⟨d, mem_filter.mpr ⟨mem_univ d, hdk⟩⟩).2
          simp only [W, mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hw
          simpa [mkCfg, hdk] using hw
        have hadj_move : (restrictedHanoi D ι).Adj (mkCfg gf) (Function.update (mkCfg gf) k q) :=
          restrictedHanoi_adj_update_iff.mpr ⟨huk.symm ▸ hpq, huk.symm ▸ hadj,
            fun d hdk ↦ huk.symm ▸ (hlt_val d hdk).1, fun d hdk ↦ (hlt_val d hdk).2⟩
        simp [M, huk, hpq, hadj_move]
      · have hu : mkCfg gf₁ = mkCfg gf₂ := congrArg Prod.fst hEq
        ext ⟨d, hd⟩
        · simp only [S_gt, mem_filter, mem_univ, true_and] at hd
          have hnot_lt : ¬ d < k := lt_asymm hd
          have hval := congrFun hu d
          simpa [mkCfg, hnot_lt, hd] using hval
        · simp only [S_lt, mem_filter, mem_univ, true_and] at hd
          have hval := congrFun hu d
          simpa [mkCfg, hd] using hval
      · simp only [mem_filter, M, mem_univ, true_and, Prod.mk.injEq] at he
        rcases he with ⟨⟨hadj_e, hne_e⟩, huk, hvk⟩
        have hmove := restrictedHanoi_adj_and_ne_iff.mp ⟨hadj_e, hne_e⟩
        refine ⟨(fun d ↦ e.1 d.1, fun d ↦ ⟨e.1 d.1, ?_⟩), mem_univ _, ?_⟩
        · have hd_lt : d.1 < k := (mem_filter.mp d.2).2
          simp only [W, mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and]
          exact ⟨huk ▸ hmove.2.2.2.1 d.1 hd_lt, hvk ▸ hmove.2.2.2.2 d.1 hd_lt⟩
        · have hu_eq : mkCfg (fun d ↦ e.1 d.1, fun d ↦ ⟨e.1 d.1,
              by
                have hd_lt : d.1 < k := (mem_filter.mp d.2).2
                simp only [W, mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and]
                exact ⟨huk ▸ hmove.2.2.2.1 d.1 hd_lt, hvk ▸ hmove.2.2.2.2 d.1 hd_lt⟩⟩) = e.1 := by
            ext d
            rcases lt_trichotomy d k with hlt | rfl | hgt
            · simp [mkCfg, hlt]
            · simp [mkCfg, huk]
            · have hnot_lt : ¬ d < k := lt_asymm hgt
              simp [mkCfg, hnot_lt, hgt]
          refine Prod.ext hu_eq ?_
          rw [hu_eq]
          ext d
          by_cases hdk : d = k
          · subst hdk; simp [hvk]
          · simp [Function.update_of_ne hdk, hmove.2.2.1 d hdk]
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
    simp_rw [Fintype.card_coe]
    rw [hcardW]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_assoc]

/-- Loopless specialization of `PaperLib.Digraph.hanoiDiscArcCount_eq`. -/
theorem IsLoopless.hanoiDiscArcCount_eq {V ι : Type*} [Fintype V] [Fintype ι] [LinearOrder ι]
    {D : _root_.Digraph V} (hD : D.IsLoopless) (hV : 2 ≤ Fintype.card V) (k : ι) :
    hanoiDiscArcCount D k =
      D.arcCount * Fintype.card V ^ #{d : ι | k < d} *
        (Fintype.card V - 2) ^ #{d : ι | d < k} := by
  rw [PaperLib.Digraph.hanoiDiscArcCount_eq hV k, isLoopless_iff_loopless_eq.mp hD]

private lemma card_fin_filter_lt {n : ℕ} (k : Fin n) :
    #{d : Fin n | d < k} = k.val := by
  rw [← Finset.card_range k.val]
  refine Finset.card_bij (fun d _ ↦ d.val)
    (fun d hd ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hd).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ?_)
  have hjk : j < k.val := Finset.mem_range.mp hj
  exact ⟨⟨j, Nat.lt_trans hjk k.isLt⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩

private lemma card_fin_filter_gt {n : ℕ} (k : Fin n) :
    #{d : Fin n | k < d} = n - 1 - k.val := by
  rw [← Finset.card_range (n - 1 - k.val)]
  refine Finset.card_bij (fun d _ ↦ d.val - (k.val + 1))
    (fun d hd ↦ ?_)
    (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
    (fun j hj ↦ ?_)
  · have hkd : k.val < d.val := (Finset.mem_filter.mp hd).2
    exact Finset.mem_range.mpr (by have := d.isLt; omega)
  · have hkd₁ : k.val < d₁.val := (Finset.mem_filter.mp hd₁).2
    have hkd₂ : k.val < d₂.val := (Finset.mem_filter.mp hd₂).2
    exact Fin.ext (by omega)
  · have hjn : j < n - 1 - k.val := Finset.mem_range.mp hj
    have hk_lt : k.val < n := k.isLt
    refine ⟨⟨k.val + 1 + j, by omega⟩, ?_, by dsimp; omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k.val < k.val + 1 + j by omega⟩

/-- Specialization of `PaperLib.Digraph.hanoiDiscArcCount_eq` to the canonical disc set `Fin n`. -/
theorem hanoiDiscArcCount_fin_eq {V : Type*} [Fintype V] {D : _root_.Digraph V}
    (hV : 2 ≤ Fintype.card V) {n : ℕ} (k : Fin n) :
    hanoiDiscArcCount D k =
      D.loopless.arcCount * Fintype.card V ^ (n - 1 - k.val) * (Fintype.card V - 2) ^ k.val := by
  rw [hanoiDiscArcCount_eq hV k, card_fin_filter_gt k, card_fin_filter_lt k]

/-- Loopless specialization of `PaperLib.Digraph.hanoiDiscArcCount_fin_eq` on `Fin n`. -/
theorem IsLoopless.hanoiDiscArcCount_fin_eq {V : Type*} [Fintype V] {D : _root_.Digraph V}
    (hD : D.IsLoopless) (hV : 2 ≤ Fintype.card V) {n : ℕ} (k : Fin n) :
    hanoiDiscArcCount D k =
      D.arcCount * Fintype.card V ^ (n - 1 - k.val) * (Fintype.card V - 2) ^ k.val := by
  rw [PaperLib.Digraph.hanoiDiscArcCount_fin_eq hV k, isLoopless_iff_loopless_eq.mp hD]

/-- Division-free step recurrence relating successive disc counts in `Fin n`. -/
theorem card_mul_hanoiDiscArcCount_fin_succ {V : Type*} [Fintype V] {D : _root_.Digraph V}
    (hV : 2 ≤ Fintype.card V) {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) :
    Fintype.card V * hanoiDiscArcCount D (⟨k.val + 1, hk⟩ : Fin n) =
      (Fintype.card V - 2) * hanoiDiscArcCount D k := by
  rw [hanoiDiscArcCount_fin_eq hV (⟨k.val + 1, hk⟩ : Fin n), hanoiDiscArcCount_fin_eq hV k]
  have h1 : n - 1 - k.val = (n - 1 - (k.val + 1)) + 1 := by omega
  dsimp only
  rw [h1, pow_succ, pow_succ]
  ring

/-- Adding a strictly larger disc multiplies the move count of every existing disc `k : Fin n`
by `Fintype.card V`. -/
theorem hanoiDiscArcCount_fin_castSucc {V : Type*} [Fintype V] {D : _root_.Digraph V}
    (hV : 2 ≤ Fintype.card V) {n : ℕ} (k : Fin n) :
    hanoiDiscArcCount D k.castSucc = Fintype.card V * hanoiDiscArcCount D k := by
  rw [hanoiDiscArcCount_fin_eq hV k.castSucc, hanoiDiscArcCount_fin_eq hV k]
  simp only [Fin.val_castSucc]
  have h1 : n + 1 - 1 - k.val = (n - 1 - k.val) + 1 := by have := k.isLt; omega
  rw [h1, pow_succ]
  ring

end PerDiscArcCount

section TotalArcCount

/-- The total number of arcs in `restrictedHanoi D ι` equals the sum of `hanoiDiscArcCount D k`
over all discs `k : ι`. -/
theorem arcCount_restrictedHanoi_eq_sum {V ι : Type*} [Fintype V] [Fintype ι] [LinearOrder ι]
    (D : _root_.Digraph V) :
    (restrictedHanoi D ι).arcCount = ∑ k : ι, hanoiDiscArcCount D k := by
  classical
  rw [arcCount_eq_card_filter]
  simp_rw [hanoiDiscArcCount_eq_card_filter]
  have hdisj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun k : ι ↦ ({e : (ι → V) × (ι → V) |
        (restrictedHanoi D ι).Adj e.1 e.2 ∧ e.1 k ≠ e.2 k} : Finset _)) := by
    intro k₁ _ k₂ _ hk
    refine Finset.disjoint_filter.mpr fun e _ he₁ he₂ ↦ ?_
    exact Set.disjoint_left.mp (disjoint_hanoiDiscArcSet D hk) he₁ he₂
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and, mem_biUnion]
  refine ⟨fun hadj ↦ ?_, fun ⟨_, hadj, _⟩ ↦ hadj⟩
  obtain ⟨k, ⟨hne, _⟩, _⟩ := restrictedHanoi_adj_iff.mp hadj
  exact ⟨k, hadj, hne⟩

private lemma two_mul_sum_pow_mul_sub_two_pow {m : ℕ} (hm : 2 ≤ m) :
    ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, m ^ (n - 1 - j) * (m - 2) ^ j = m ^ n - (m - 2) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsplit : ∑ x ∈ Finset.range n, m ^ (n - x) * (m - 2) ^ x =
        m * ∑ x ∈ Finset.range n, m ^ (n - 1 - x) * (m - 2) ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxn : x < n := Finset.mem_range.mp hx
      have hexp : n - x = n - 1 - x + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
    rw [hsplit, mul_add, ← mul_assoc, mul_comm 2 m, mul_assoc,
      two_mul_sum_pow_mul_sub_two_pow hm n]
    have hpow_le : (m - 2) ^ n ≤ m ^ n := Nat.pow_le_pow_left (Nat.sub_le m 2) n
    have hpow_le' : (m - 2) ^ (n + 1) ≤ m ^ (n + 1) :=
      Nat.pow_le_pow_left (Nat.sub_le m 2) (n + 1)
    zify [hm, hpow_le, hpow_le']
    ring

/-- **Total arc count of a restricted Hanoi digraph**: for `2 ≤ Fintype.card V`, twice the arc
count of `restrictedHanoi D ι` equals `D.loopless.arcCount * (|V| ^ |ι| - (|V| - 2) ^ |ι|)`. -/
theorem two_mul_arcCount_restrictedHanoi {V ι : Type*} [Fintype V] [Fintype ι] [LinearOrder ι]
    (D : _root_.Digraph V) (hV : 2 ≤ Fintype.card V) :
    2 * (restrictedHanoi D ι).arcCount =
      D.loopless.arcCount *
        (Fintype.card V ^ Fintype.card ι - (Fintype.card V - 2) ^ Fintype.card ι) := by
  let n := Fintype.card ι
  let e : ι ≃o Fin n := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  have hiso : (restrictedHanoi D ι).arcCount = (restrictedHanoi D (Fin n)).arcCount :=
    (Iso.restrictedHanoi (RelIso.refl D.Adj : D.Iso D) e).arcCount_eq.symm
  rw [hiso, arcCount_restrictedHanoi_eq_sum]
  simp_rw [hanoiDiscArcCount_fin_eq hV, mul_assoc]
  rw [← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun j ↦ Fintype.card V ^ (n - 1 - j) * (Fintype.card V - 2) ^ j) n,
    ← mul_assoc, mul_comm 2 D.loopless.arcCount, mul_assoc, two_mul_sum_pow_mul_sub_two_pow hV n]

/-- Loopless specialization of `PaperLib.Digraph.two_mul_arcCount_restrictedHanoi`. -/
theorem IsLoopless.two_mul_arcCount_restrictedHanoi {V ι : Type*} [Fintype V] [Fintype ι]
    [LinearOrder ι] {D : _root_.Digraph V} (hD : D.IsLoopless) (hV : 2 ≤ Fintype.card V) :
    2 * (restrictedHanoi D ι).arcCount =
      D.arcCount *
        (Fintype.card V ^ Fintype.card ι - (Fintype.card V - 2) ^ Fintype.card ι) := by
  rw [PaperLib.Digraph.two_mul_arcCount_restrictedHanoi D hV, isLoopless_iff_loopless_eq.mp hD]

/-- Rational closed form for `(restrictedHanoi D ι).arcCount` when `2 ≤ Fintype.card V`. -/
theorem arcCount_restrictedHanoi_rat {V ι : Type*} [Fintype V] [Fintype ι] [LinearOrder ι]
    (D : _root_.Digraph V) (hV : 2 ≤ Fintype.card V) :
    ((restrictedHanoi D ι).arcCount : ℚ) =
      (1 / 2 : ℚ) * (D.loopless.arcCount : ℚ) *
        ((Fintype.card V : ℚ) ^ Fintype.card ι -
          ((Fintype.card V : ℚ) - 2) ^ Fintype.card ι) := by
  have hnat := congrArg (Nat.cast (R := ℚ)) (two_mul_arcCount_restrictedHanoi (ι := ι) D hV)
  have hpow_le : (Fintype.card V - 2) ^ Fintype.card ι ≤ Fintype.card V ^ Fintype.card ι :=
    Nat.pow_le_pow_left (Nat.sub_le _ 2) _
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hpow_le, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_sub hV, Nat.cast_ofNat] at hnat
  linarith

/-- Rational closed form for `(restrictedHanoi D ι).arcCount` on a loopless movement digraph `D`
with `2 ≤ Fintype.card V`. -/
theorem IsLoopless.arcCount_restrictedHanoi_rat {V ι : Type*} [Fintype V] [Fintype ι]
    [LinearOrder ι] {D : _root_.Digraph V} (hD : D.IsLoopless) (hV : 2 ≤ Fintype.card V) :
    ((restrictedHanoi D ι).arcCount : ℚ) =
      (1 / 2 : ℚ) * (D.arcCount : ℚ) *
        ((Fintype.card V : ℚ) ^ Fintype.card ι -
          ((Fintype.card V : ℚ) - 2) ^ Fintype.card ι) := by
  rw [PaperLib.Digraph.arcCount_restrictedHanoi_rat D hV, isLoopless_iff_loopless_eq.mp hD]

private lemma directedCycle_isLoopless {m : ℕ} (hm : 2 ≤ m) :
    (⟨fun u v : Fin m ↦ (u.val + 1) % m = v.val⟩ : _root_.Digraph (Fin m)).IsLoopless := by
  intro u hu
  have hmod : (u.val + 1) % m = u.val := hu
  by_cases h1 : u.val + 1 < m
  · rw [Nat.mod_eq_of_lt h1] at hmod; omega
  · have h1' : u.val + 1 = m := by omega
    rw [h1', Nat.mod_self] at hmod; omega

private lemma directedCycle_arcCount {m : ℕ} (hm : 2 ≤ m) :
    (⟨fun u v : Fin m ↦ (u.val + 1) % m = v.val⟩ : _root_.Digraph (Fin m)).arcCount = m := by
  classical
  let C : _root_.Digraph (Fin m) := ⟨fun u v ↦ (u.val + 1) % m = v.val⟩
  let hdec : DecidableRel C.Adj := fun u v ↦ inferInstanceAs (Decidable ((u.val + 1) % m = v.val))
  have hm_card : m = #(Finset.univ : Finset (Fin m)) := by simp
  rw [@arcCount_eq_card_filter _ _ _ hdec]
  conv_rhs => rw [hm_card]
  symm
  refine Finset.card_bij
    (fun u _ ↦ (u, ⟨(u.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun _ _ _ _ h ↦ congrArg Prod.fst h)
    (fun e he ↦ ?_)
  have hadj : (e.1.val + 1) % m = e.2.val := (Finset.mem_filter.mp he).2
  exact ⟨e.1, Finset.mem_univ _, Prod.ext rfl (Fin.ext hadj)⟩

/-- Per-disc move count over the directed `m`-cycle (`m ≥ 2`): `t_{[n], k} = m^{n - k} (m - 2)^k`.
-/
theorem hanoiDiscArcCount_fin_directedCycle {m n : ℕ} (hm : 2 ≤ m) (k : Fin n) :
    hanoiDiscArcCount
      (⟨fun u v : Fin m ↦ (u.val + 1) % m = v.val⟩ : _root_.Digraph (Fin m)) k =
      m ^ (n - k.val) * (m - 2) ^ k.val := by
  have hloop := directedCycle_isLoopless hm
  rw [IsLoopless.hanoiDiscArcCount_fin_eq hloop (by simpa using hm) k,
    directedCycle_arcCount hm, Fintype.card_fin]
  have h1 : n - k.val = (n - 1 - k.val) + 1 := by have := k.isLt; omega
  rw [h1, pow_succ']

/-- Twice the total arc count over the directed `m`-cycle (`m ≥ 2`):
`2 * |A(H_n(\overrightarrow{C}_m))| = m (m^n - (m - 2)^n)`. -/
theorem two_mul_arcCount_restrictedHanoi_directedCycle {m n : ℕ} (hm : 2 ≤ m) :
    2 * (restrictedHanoi
      (⟨fun u v : Fin m ↦ (u.val + 1) % m = v.val⟩ : _root_.Digraph (Fin m))
      (Fin n)).arcCount =
      m * (m ^ n - (m - 2) ^ n) := by
  have hloop := directedCycle_isLoopless hm
  simpa [directedCycle_arcCount hm] using
    IsLoopless.two_mul_arcCount_restrictedHanoi hloop (ι := Fin n) (by simpa using hm)

/-- Rational closed form for the total arc count over the directed `m`-cycle (`m ≥ 2`). -/
theorem arcCount_restrictedHanoi_directedCycle_rat {m n : ℕ} (hm : 2 ≤ m) :
    ((restrictedHanoi
      (⟨fun u v : Fin m ↦ (u.val + 1) % m = v.val⟩ : _root_.Digraph (Fin m))
      (Fin n)).arcCount : ℚ) =
      (1 / 2 : ℚ) * (m : ℚ) * ((m : ℚ) ^ n - ((m : ℚ) - 2) ^ n) := by
  have hloop := directedCycle_isLoopless hm
  simpa [directedCycle_arcCount hm] using
    IsLoopless.arcCount_restrictedHanoi_rat hloop (ι := Fin n) (by simpa using hm)

end TotalArcCount

end PaperLib.Digraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph PaperLib.Digraph

section StandardFamilies

/-- The bidirected digraph `G.toDigraph` of a finite simple graph `G` has `2 * #G.edgeFinset`
directed arcs. -/
theorem arcCount_toDigraph {V : Type*} [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] :
    G.toDigraph.arcCount = 2 * #G.edgeFinset := by
  rw [← _root_.Digraph.sum_outDegree_eq_arcCount, ← G.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  let hdec : DecidableRel G.toDigraph.Adj := fun a b ↦ ‹DecidableRel G.Adj› a b
  rw [@_root_.Digraph.outDegree_eq_card_filter _ _ _ hdec, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

/-- **Closed-form edge count of an undirected restricted Hanoi graph**: for `2 ≤ Fintype.card V`,
`2 * #(hanoiGraph G ι).edgeFinset = #G.edgeFinset * (|V| ^ |ι| - (|V| - 2) ^ |ι|)`. -/
theorem two_mul_card_edgeFinset_hanoiGraph {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [LinearOrder ι] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    2 * #(hanoiGraph G ι).edgeFinset =
      #G.edgeFinset *
        (Fintype.card V ^ Fintype.card ι - (Fintype.card V - 2) ^ Fintype.card ι) := by
  have h2 := PaperLib.Digraph.IsLoopless.two_mul_arcCount_restrictedHanoi
    (G.isLoopless_toDigraph) (ι := ι) hV
  rw [← toDigraph_hanoiGraph G ι, arcCount_toDigraph, arcCount_toDigraph G, mul_assoc] at h2
  exact Nat.mul_left_cancel (by decide : 0 < 2) h2

/-- Rational closed form for `#(hanoiGraph G ι).edgeFinset` when `2 ≤ Fintype.card V`. -/
theorem card_edgeFinset_hanoiGraph_rat {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [LinearOrder ι] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    (#(hanoiGraph G ι).edgeFinset : ℚ) =
      (1 / 2 : ℚ) * (#G.edgeFinset : ℚ) *
        ((Fintype.card V : ℚ) ^ Fintype.card ι - ((Fintype.card V : ℚ) - 2) ^ Fintype.card ι) := by
  have hnat := congrArg (Nat.cast (R := ℚ)) (two_mul_card_edgeFinset_hanoiGraph G (ι := ι) hV)
  have hpow_le : (Fintype.card V - 2) ^ Fintype.card ι ≤ Fintype.card V ^ Fintype.card ι :=
    Nat.pow_le_pow_left (Nat.sub_le _ 2) _
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hpow_le, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_sub hV, Nat.cast_ofNat] at hnat
  linarith

/-- Total directed arc count for the classical `m`-peg Hanoi digraph
`restrictedHanoi (⊤ : SimpleGraph V).toDigraph ι` when `2 ≤ Fintype.card V`. -/
theorem arcCount_restrictedHanoi_top {V ι : Type*} [Fintype V] [Fintype ι] [LinearOrder ι]
    (hV : 2 ≤ Fintype.card V) :
    (restrictedHanoi (⊤ : _root_.SimpleGraph V).toDigraph ι).arcCount =
      (Fintype.card V).choose 2 *
        (Fintype.card V ^ Fintype.card ι - (Fintype.card V - 2) ^ Fintype.card ι) := by
  classical
  have h2 := PaperLib.Digraph.IsLoopless.two_mul_arcCount_restrictedHanoi
    ((⊤ : _root_.SimpleGraph V).isLoopless_toDigraph) (ι := ι) hV
  rw [arcCount_toDigraph, card_edgeFinset_top_eq_card_choose_two, mul_assoc] at h2
  exact Nat.mul_left_cancel (by decide : 0 < 2) h2

/-- Rational closed form for the directed arc count of
`restrictedHanoi (⊤ : SimpleGraph V).toDigraph ι` in terms of `|V| * (|V| - 1)`. -/
theorem arcCount_restrictedHanoi_top_rat {V ι : Type*} [Fintype V] [Fintype ι] [LinearOrder ι]
    (hV : 2 ≤ Fintype.card V) :
    ((restrictedHanoi (⊤ : _root_.SimpleGraph V).toDigraph ι).arcCount : ℚ) =
      (1 / 2 : ℚ) * ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) *
        ((Fintype.card V : ℚ) ^ Fintype.card ι -
          ((Fintype.card V : ℚ) - 2) ^ Fintype.card ι) := by
  have hnat := congrArg (Nat.cast (R := ℚ)) (arcCount_restrictedHanoi_top (V := V) (ι := ι) hV)
  have hchoose : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
  have hchooseQ : ((Fintype.card V).choose 2 : ℚ) =
      (1 / 2 : ℚ) * ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) := by
    have hq := congrArg (Nat.cast (R := ℚ)) hchoose
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
      Nat.cast_one] at hq
    linarith
  have hpow_le : (Fintype.card V - 2) ^ Fintype.card ι ≤ Fintype.card V ^ Fintype.card ι :=
    Nat.pow_le_pow_left (Nat.sub_le _ 2) _
  rw [Nat.cast_mul, Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hV,
    Nat.cast_ofNat, hchooseQ] at hnat
  exact hnat

/-- Undirected edge count of the classical `m`-peg Hanoi graph `hanoiGraph (⊤ : SimpleGraph V) ι`
(`2 * |E| = choose |V| 2 * (|V| ^ |ι| - (|V| - 2) ^ |ι|)`). -/
theorem two_mul_card_edgeFinset_hanoiGraph_top {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [LinearOrder ι] (hV : 2 ≤ Fintype.card V) :
    2 * #(hanoiGraph (⊤ : _root_.SimpleGraph V) ι).edgeFinset =
      (Fintype.card V).choose 2 *
        (Fintype.card V ^ Fintype.card ι - (Fintype.card V - 2) ^ Fintype.card ι) := by
  have h := two_mul_card_edgeFinset_hanoiGraph (⊤ : _root_.SimpleGraph V) (ι := ι) hV
  rwa [card_edgeFinset_top_eq_card_choose_two] at h

/-- Rational closed form for `#(hanoiGraph (⊤ : SimpleGraph V) ι).edgeFinset` when
`2 ≤ Fintype.card V`. -/
theorem card_edgeFinset_hanoiGraph_top_rat {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [LinearOrder ι] (hV : 2 ≤ Fintype.card V) :
    (#(hanoiGraph (⊤ : _root_.SimpleGraph V) ι).edgeFinset : ℚ) =
      (1 / 2 : ℚ) * ((Fintype.card V).choose 2 : ℚ) *
        ((Fintype.card V : ℚ) ^ Fintype.card ι - ((Fintype.card V : ℚ) - 2) ^ Fintype.card ι) := by
  have h := card_edgeFinset_hanoiGraph_rat (⊤ : _root_.SimpleGraph V) (ι := ι) hV
  rwa [card_edgeFinset_top_eq_card_choose_two] at h

/-- Classical `3`-peg Hanoi graph edge identity: `2 * |E(H_n^3)| = 3 * (3^n - 1)`. -/
theorem two_mul_card_edgeFinset_hanoiGraph_top_fin_three (n : ℕ) :
    2 * #(hanoiGraph (⊤ : _root_.SimpleGraph (Fin 3)) (Fin n)).edgeFinset = 3 * (3 ^ n - 1) := by
  simpa using two_mul_card_edgeFinset_hanoiGraph_top (V := Fin 3) (ι := Fin n) (by decide)

/-- Classical `3`-peg Hanoi graph edge formula: `|E(H_n^3)| = (3 / 2) * (3^n - 1)`. -/
theorem card_edgeFinset_hanoiGraph_top_fin_three_rat (n : ℕ) :
    (#(hanoiGraph (⊤ : _root_.SimpleGraph (Fin 3)) (Fin n)).edgeFinset : ℚ) =
      (3 / 2 : ℚ) * ((3 : ℚ) ^ n - 1) := by
  have h := card_edgeFinset_hanoiGraph_top_rat (V := Fin 3) (ι := Fin n) (by decide)
  norm_num at h
  exact h

/-- A finite path graph on `m ≥ 1` vertices has `m - 1` undirected edges. -/
theorem card_edgeFinset_pathGraph {m : ℕ} (hm : 1 ≤ m) :
    #(_root_.SimpleGraph.pathGraph m).edgeFinset = m - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := (_root_.SimpleGraph.isTree_pathGraph_add_one k).card_edgeFinset
  simp only [Fintype.card_fin] at h
  omega

/-- Per-disc move count over the bidirected path `pathGraph m` (`m ≥ 2`):
`t_{[n], k} = 2 * (m - 1) * m ^ (n - 1 - k) * (m - 2) ^ k`. -/
theorem hanoiDiscArcCount_fin_pathGraph {m n : ℕ} (hm : 2 ≤ m) (k : Fin n) :
    hanoiDiscArcCount (_root_.SimpleGraph.pathGraph m).toDigraph k =
      2 * (m - 1) * m ^ (n - 1 - k.val) * (m - 2) ^ k.val := by
  have hloop := (_root_.SimpleGraph.pathGraph m).isLoopless_toDigraph
  rw [PaperLib.Digraph.IsLoopless.hanoiDiscArcCount_fin_eq hloop (by simpa using hm) k,
    arcCount_toDigraph, card_edgeFinset_pathGraph (by omega), Fintype.card_fin]

/-- Total directed arc count over the bidirected path `pathGraph m` (`m ≥ 2`):
`|A(H_n(\overleftrightarrow{P}_m))| = (m - 1) * (m^n - (m - 2)^n)`. -/
theorem arcCount_restrictedHanoi_pathGraph {m n : ℕ} (hm : 2 ≤ m) :
    (restrictedHanoi (_root_.SimpleGraph.pathGraph m).toDigraph (Fin n)).arcCount =
      (m - 1) * (m ^ n - (m - 2) ^ n) := by
  have hloop := (_root_.SimpleGraph.pathGraph m).isLoopless_toDigraph
  have h2 := PaperLib.Digraph.IsLoopless.two_mul_arcCount_restrictedHanoi hloop (ι := Fin n)
    (by simpa using hm)
  rw [arcCount_toDigraph, card_edgeFinset_pathGraph (by omega), mul_assoc] at h2
  simp only [Fintype.card_fin] at h2
  exact Nat.mul_left_cancel (by decide : 0 < 2) h2

/-- A finite star graph `starGraph c` has `Fintype.card V - 1` undirected edges. -/
theorem card_edgeFinset_starGraph {V : Type*} [Fintype V] [DecidableEq V] (c : V) :
    #(_root_.SimpleGraph.starGraph c).edgeFinset = Fintype.card V - 1 := by
  have h := (_root_.SimpleGraph.isTree_starGraph c).card_edgeFinset
  omega

/-- Per-disc move count over the bidirected star `starGraph c` (`2 ≤ Fintype.card V`):
`t_{[n], k} = 2 * (|V| - 1) * |V| ^ (n - 1 - k) * (|V| - 2) ^ k`. -/
theorem hanoiDiscArcCount_fin_starGraph {V : Type*} [Fintype V] (c : V)
    (hV : 2 ≤ Fintype.card V) {n : ℕ} (k : Fin n) :
    hanoiDiscArcCount (_root_.SimpleGraph.starGraph c).toDigraph k =
      2 * (Fintype.card V - 1) * Fintype.card V ^ (n - 1 - k.val) *
        (Fintype.card V - 2) ^ k.val := by
  classical
  have hloop := (_root_.SimpleGraph.starGraph c).isLoopless_toDigraph
  rw [PaperLib.Digraph.IsLoopless.hanoiDiscArcCount_fin_eq hloop hV k, arcCount_toDigraph,
    card_edgeFinset_starGraph c]

/-- Total directed arc count over the bidirected star `starGraph c` (`2 ≤ Fintype.card V`):
`|A(H_ι(\overleftrightarrow{K}_{1, |V|-1}))| = (|V| - 1) * (|V|^|ι| - (|V| - 2)^|ι|)`. -/
theorem arcCount_restrictedHanoi_starGraph {V ι : Type*} [Fintype V] [Fintype ι]
    [LinearOrder ι] (c : V) (hV : 2 ≤ Fintype.card V) :
    (restrictedHanoi (_root_.SimpleGraph.starGraph c).toDigraph ι).arcCount =
      (Fintype.card V - 1) *
        (Fintype.card V ^ Fintype.card ι - (Fintype.card V - 2) ^ Fintype.card ι) := by
  classical
  have hloop := (_root_.SimpleGraph.starGraph c).isLoopless_toDigraph
  have h2 := PaperLib.Digraph.IsLoopless.two_mul_arcCount_restrictedHanoi hloop (ι := ι) hV
  rw [arcCount_toDigraph, card_edgeFinset_starGraph c, mul_assoc] at h2
  exact Nat.mul_left_cancel (by decide : 0 < 2) h2

end StandardFamilies

end PaperLib.SimpleGraph

namespace PaperLib.Digraph

open _root_.Digraph

section Outdegree

/-- The finset `{d : ι | u d = p}` of discs occupying peg `p` in configuration `u : ι → V`. -/
@[expose] def hanoiPegDiscFinset {ι V : Type*} [Fintype ι] [DecidableEq V] (u : ι → V) (p : V) :
    Finset ι :=
  {d : ι | u d = p}

/-- Membership characterization for `PaperLib.Digraph.hanoiPegDiscFinset`. -/
@[simp, grind =]
theorem mem_hanoiPegDiscFinset_iff {ι V : Type*} [Fintype ι] [DecidableEq V] {u : ι → V}
    {p : V} {d : ι} :
    d ∈ hanoiPegDiscFinset u p ↔ u d = p := by
  simp [hanoiPegDiscFinset]

/-- Coercing `hanoiPegDiscFinset u p` to `Set ι` recovers `hanoiPegDiscs u p`. -/
@[simp, norm_cast]
theorem coe_hanoiPegDiscFinset {ι V : Type*} [Fintype ι] [DecidableEq V] (u : ι → V) (p : V) :
    (hanoiPegDiscFinset u p : Set ι) = hanoiPegDiscs u p := by
  ext d
  simp

/-- Distinct pegs carry disjoint disc finsets in any configuration `u : ι → V`. -/
theorem disjoint_hanoiPegDiscFinset {ι V : Type*} [Fintype ι] [DecidableEq V] {u : ι → V}
    {p q : V} (hpq : p ≠ q) :
    Disjoint (hanoiPegDiscFinset u p) (hanoiPegDiscFinset u q) :=
  Finset.disjoint_left.mpr fun _ hup huq ↦
    hpq ((mem_hanoiPegDiscFinset_iff.mp hup).symm.trans (mem_hanoiPegDiscFinset_iff.mp huq))

/-- Integer `{0, 1}`-indicator testing whether a finset `A` is nonempty. -/
@[expose] def hanoiNonemptyInd {α : Type*} (A : Finset α) : ℤ :=
  if A.Nonempty then 1 else 0

/-- `hanoiNonemptyInd A` evaluates to `1` when `A` is nonempty. -/
@[simp]
theorem hanoiNonemptyInd_of_nonempty {α : Type*} {A : Finset α} (h : A.Nonempty) :
    hanoiNonemptyInd A = 1 := by
  simp [hanoiNonemptyInd, h]

/-- `hanoiNonemptyInd ∅` evaluates to `0`. -/
@[simp]
theorem hanoiNonemptyInd_empty {α : Type*} :
    hanoiNonemptyInd (∅ : Finset α) = 0 := by
  simp [hanoiNonemptyInd]

/-- `hanoiNonemptyInd A` evaluates to `0` when `A` is not nonempty. -/
theorem hanoiNonemptyInd_of_not_nonempty {α : Type*} {A : Finset α} (h : ¬ A.Nonempty) :
    hanoiNonemptyInd A = 0 := by
  simp [hanoiNonemptyInd, h]

/-- Integer `{0, 1}`-indicator testing whether two finsets `A, B` in a linear order are both
nonempty and satisfy `A.min' _ ≤ B.min' _`. -/
@[expose] def hanoiMinLeInd {α : Type*} [LinearOrder α] (A B : Finset α) : ℤ :=
  if h : A.Nonempty ∧ B.Nonempty then (if A.min' h.1 ≤ B.min' h.2 then 1 else 0) else 0

/-- `hanoiMinLeInd ∅ B` vanishes because the left finset is empty. -/
@[simp]
theorem hanoiMinLeInd_empty_left {α : Type*} [LinearOrder α] (B : Finset α) :
    hanoiMinLeInd ∅ B = 0 := by
  simp [hanoiMinLeInd]

/-- `hanoiMinLeInd A ∅` vanishes because the right finset is empty. -/
@[simp]
theorem hanoiMinLeInd_empty_right {α : Type*} [LinearOrder α] (A : Finset α) :
    hanoiMinLeInd A ∅ = 0 := by
  simp [hanoiMinLeInd]

/-- Reduction of `hanoiMinLeInd A B` when both `A` and `B` are nonempty. -/
theorem hanoiMinLeInd_of_nonempty {α : Type*} [LinearOrder α] {A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    hanoiMinLeInd A B = if A.min' hA ≤ B.min' hB then 1 else 0 := by
  simp [hanoiMinLeInd, hA, hB]

/-- `hanoiMinLeInd A B` evaluates to `1` when `A` and `B` are nonempty with `A.min' ≤ B.min'`. -/
@[simp]
theorem hanoiMinLeInd_of_min'_le {α : Type*} [LinearOrder α] {A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) (hle : A.min' hA ≤ B.min' hB) :
    hanoiMinLeInd A B = 1 := by
  simp [hanoiMinLeInd_of_nonempty hA hB, hle]

/-- `hanoiMinLeInd A B` evaluates to `0` when `B.min' < A.min'`. -/
@[simp]
theorem hanoiMinLeInd_of_lt_min' {α : Type*} [LinearOrder α] {A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) (hlt : B.min' hB < A.min' hA) :
    hanoiMinLeInd A B = 0 := by
  simp [hanoiMinLeInd_of_nonempty hA hB, not_le_of_gt hlt]

/-- **Combinatorial outdegree formula**: the outdegree of configuration `u` in `restrictedHanoi D ι`
equals the number of loopless arcs `(p, q)` of `D` such that peg `p` holds at least one disc in `u`
and its smallest disc is strictly smaller than every disc on peg `q`. -/
theorem outDegree_restrictedHanoi_eq_card_filter {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [LinearOrder ι] (D : _root_.Digraph V) [DecidableRel D.Adj] (u : ι → V) :
    (restrictedHanoi D ι).outDegree u =
      #{e : V × V | D.loopless.Adj e.1 e.2 ∧
        ∃ hp : (hanoiPegDiscFinset u e.1).Nonempty,
          ∀ d ∈ hanoiPegDiscFinset u e.2, (hanoiPegDiscFinset u e.1).min' hp < d} := by
  rw [outDegree_eq_card_filter]
  symm
  refine Finset.card_bij
    (fun e he ↦
      Function.update u
        ((hanoiPegDiscFinset u e.1).min' (Finset.mem_filter.mp he).2.2.choose) e.2)
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_) (fun v hv ↦ ?_)
  · rcases e with ⟨p, q⟩
    have he' := (Finset.mem_filter.mp he).2
    rcases he' with ⟨hadj_loop, hex⟩
    obtain ⟨hadj, hpq⟩ := (loopless_adj D p q).mp hadj_loop
    let hp := hex.choose
    have hlt_q : ∀ d ∈ hanoiPegDiscFinset u q, (hanoiPegDiscFinset u p).min' hp < d :=
      hex.choose_spec
    let k := (hanoiPegDiscFinset u p).min' hp
    have huk : u k = p :=
      mem_hanoiPegDiscFinset_iff.mp (Finset.min'_mem (hanoiPegDiscFinset u p) hp)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, restrictedHanoi_adj_update_iff.mpr ?_⟩
    refine ⟨huk.symm ▸ hpq, huk.symm ▸ hadj, fun d hdk hud ↦ ?_, fun d hdk hud ↦ ?_⟩
    · have hd_mem : d ∈ hanoiPegDiscFinset u p :=
        mem_hanoiPegDiscFinset_iff.mpr (hud.trans huk)
      exact not_le_of_gt hdk (Finset.min'_le _ d hd_mem)
    · have hd_mem : d ∈ hanoiPegDiscFinset u q := mem_hanoiPegDiscFinset_iff.mpr hud
      exact lt_asymm hdk (hlt_q d hd_mem)
  · rcases e₁ with ⟨p₁, q₁⟩
    rcases e₂ with ⟨p₂, q₂⟩
    have he₁' := (Finset.mem_filter.mp he₁).2
    have he₂' := (Finset.mem_filter.mp he₂).2
    have hpq₁ : p₁ ≠ q₁ := ((loopless_adj D p₁ q₁).mp he₁'.1).2
    let k₁ := (hanoiPegDiscFinset u p₁).min' he₁'.2.choose
    let k₂ := (hanoiPegDiscFinset u p₂).min' he₂'.2.choose
    change Function.update u k₁ q₁ = Function.update u k₂ q₂ at hEq
    have huk₁ : u k₁ = p₁ :=
      mem_hanoiPegDiscFinset_iff.mp (Finset.min'_mem _ he₁'.2.choose)
    have huk₂ : u k₂ = p₂ :=
      mem_hanoiPegDiscFinset_iff.mp (Finset.min'_mem _ he₂'.2.choose)
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      have hval := congrFun hEq k₁
      simp only [Function.update_self, Function.update_of_ne hne, huk₁] at hval
      exact hpq₁ hval.symm
    have hp_eq : p₁ = p₂ := huk₁.symm.trans ((congrArg u hk_eq).trans huk₂)
    have hq_eq : q₁ = q₂ := by
      have hval := congrFun hEq k₁
      rw [hk_eq] at hval
      simpa using hval
    exact Prod.ext hp_eq hq_eq
  · have hadj_uv : (restrictedHanoi D ι).Adj u v := (Finset.mem_filter.mp hv).2
    rcases hadj_uv with ⟨k, p, q, hpq, hadj, ⟨huk, hvk, hfix⟩, hsrc, hdst⟩
    have hk_mem : k ∈ hanoiPegDiscFinset u p := mem_hanoiPegDiscFinset_iff.mpr huk
    have hp_nonempty : (hanoiPegDiscFinset u p).Nonempty := ⟨k, hk_mem⟩
    have hmin_eq : ∀ hp' : (hanoiPegDiscFinset u p).Nonempty,
        (hanoiPegDiscFinset u p).min' hp' = k := fun hp' ↦
      le_antisymm (Finset.min'_le _ k hk_mem)
        (Finset.le_min' _ hp' k fun d hd ↦ hsrc d (mem_hanoiPegDiscFinset_iff.mp hd))
    refine ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (loopless_adj D p q).mpr ⟨hadj, hpq⟩, hp_nonempty, fun d hd ↦ ?_⟩, ?_⟩
    · rw [hmin_eq hp_nonempty]
      exact hdst d (mem_hanoiPegDiscFinset_iff.mp hd)
    · dsimp only
      rw [hmin_eq]
      ext d
      by_cases hdk : d = k
      · subst hdk; simp [hvk]
      · simp [Function.update_of_ne hdk, hfix d hdk]

/-- **Integer indicator outdegree formula**: for a loopless movement digraph `D`, the outdegree of
`u` in `restrictedHanoi D ι` equals the sum over arcs `(p, q)` of `D` of
`hanoiNonemptyInd U_p * (hanoiMinLeInd U_p U_q - hanoiNonemptyInd U_q + 1)`, where
`U_r = hanoiPegDiscFinset u r`. -/
theorem IsLoopless.outDegree_restrictedHanoi_int {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [LinearOrder ι] {D : _root_.Digraph V} [DecidableRel D.Adj] (hD : D.IsLoopless)
    (u : ι → V) :
    ((restrictedHanoi D ι).outDegree u : ℤ) =
      ∑ e ∈ Finset.univ.filter (fun e : V × V ↦ D.Adj e.1 e.2),
        hanoiNonemptyInd (hanoiPegDiscFinset u e.1) *
          (hanoiMinLeInd (hanoiPegDiscFinset u e.1) (hanoiPegDiscFinset u e.2) -
            hanoiNonemptyInd (hanoiPegDiscFinset u e.2) + 1) := by
  rw [outDegree_restrictedHanoi_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : V × V ↦ D.Adj e.1 e.2)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun e : V × V ↦ ¬ D.Adj e.1 e.2),
      (if D.loopless.Adj x.1 x.2 ∧
          ∃ hp : (hanoiPegDiscFinset u x.1).Nonempty,
            ∀ d ∈ hanoiPegDiscFinset u x.2, (hanoiPegDiscFinset u x.1).min' hp < d
        then (1 : ℤ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hnot : ¬ D.Adj e.1 e.2 := (Finset.mem_filter.mp he).2
    simp [loopless_adj, hnot]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hadj : D.Adj e.1 e.2 := (Finset.mem_filter.mp he).2
  have hpq : e.1 ≠ e.2 := hD.ne_of_adj hadj
  have hloop : D.loopless.Adj e.1 e.2 := (loopless_adj D e.1 e.2).mpr ⟨hadj, hpq⟩
  let A := hanoiPegDiscFinset u e.1
  let B := hanoiPegDiscFinset u e.2
  have hdisj : Disjoint A B := disjoint_hanoiPegDiscFinset hpq
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · have hlt_iff_le : (∀ d ∈ B, A.min' hA < d) ↔ A.min' hA ≤ B.min' hB := by
        refine ⟨fun h ↦ le_of_lt (h _ (Finset.min'_mem B hB)), fun hle d hd ↦ ?_⟩
        have hne : A.min' hA ≠ B.min' hB := fun hEq ↦
          Finset.disjoint_left.mp hdisj (Finset.min'_mem A hA) (hEq ▸ Finset.min'_mem B hB)
        exact lt_of_lt_of_le (lt_of_le_of_ne hle hne) (Finset.min'_le B d hd)
      have hex_iff : (∃ hp : A.Nonempty, ∀ d ∈ B, A.min' hp < d) ↔ A.min' hA ≤ B.min' hB :=
        ⟨fun ⟨_, h⟩ ↦ hlt_iff_le.mp h, fun h ↦ ⟨hA, hlt_iff_le.mpr h⟩⟩
      simp only [A, B, hloop, true_and, hex_iff, hanoiNonemptyInd_of_nonempty hA,
        hanoiNonemptyInd_of_nonempty hB, hanoiMinLeInd_of_nonempty hA hB]
      ring
    · have hB_empty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      have hex : ∃ hp : A.Nonempty, ∀ d ∈ B, A.min' hp < d :=
        ⟨hA, fun d hd ↦ False.elim (by simp [hB_empty] at hd)⟩
      change (if D.loopless.Adj e.1 e.2 ∧ (∃ hp : A.Nonempty, ∀ d ∈ B, A.min' hp < d)
        then (1 : ℤ) else 0) = hanoiNonemptyInd A * (hanoiMinLeInd A B - hanoiNonemptyInd B + 1)
      simp only [hloop, hex, and_self, ite_true]
      simp only [hanoiNonemptyInd_of_nonempty hA, hB_empty, hanoiMinLeInd_empty_right,
        hanoiNonemptyInd_empty]
      ring
  · have hno : ¬ ∃ hp : A.Nonempty, ∀ d ∈ B, A.min' hp < d := fun ⟨hp, _⟩ ↦ hA hp
    simp only [A, B, hloop, true_and, hno, ite_false, hanoiNonemptyInd_of_not_nonempty hA,
      zero_mul]

/-- **General integer indicator outdegree formula**: for any movement digraph `D` (possibly with
self-loops), the outdegree of `u` in `restrictedHanoi D ι` equals the indicator sum over the
loopless truncation `D.loopless`. -/
theorem outDegree_restrictedHanoi_int {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [LinearOrder ι] (D : _root_.Digraph V) [DecidableRel D.Adj] (u : ι → V) :
    ((restrictedHanoi D ι).outDegree u : ℤ) =
      ∑ e ∈ Finset.univ.filter (fun e : V × V ↦ D.loopless.Adj e.1 e.2),
        hanoiNonemptyInd (hanoiPegDiscFinset u e.1) *
          (hanoiMinLeInd (hanoiPegDiscFinset u e.1) (hanoiPegDiscFinset u e.2) -
            hanoiNonemptyInd (hanoiPegDiscFinset u e.2) + 1) := by
  rw [← restrictedHanoi_loopless D ι]
  exact IsLoopless.outDegree_restrictedHanoi_int (isLoopless_loopless D) u

/-- **General integer indicator indegree formula**: for any movement digraph `D`, the indegree of
`u` in `restrictedHanoi D ι` equals the indicator sum over `e = (p, q)` with `(q, p)` in
`D.loopless`. -/
theorem inDegree_restrictedHanoi_int {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [LinearOrder ι] (D : _root_.Digraph V) [DecidableRel D.Adj] (u : ι → V) :
    ((restrictedHanoi D ι).inDegree u : ℤ) =
      ∑ e ∈ Finset.univ.filter (fun e : V × V ↦ D.loopless.Adj e.2 e.1),
        hanoiNonemptyInd (hanoiPegDiscFinset u e.1) *
          (hanoiMinLeInd (hanoiPegDiscFinset u e.1) (hanoiPegDiscFinset u e.2) -
            hanoiNonemptyInd (hanoiPegDiscFinset u e.2) + 1) := by
  let hdec : DecidableRel D.reverse.Adj := fun a b ↦ ‹DecidableRel D.Adj› b a
  have hin : (restrictedHanoi D ι).inDegree u = (restrictedHanoi D.reverse ι).outDegree u := by
    rw [← outDegree_reverse, restrictedHanoi_reverse]
  rw [hin, @outDegree_restrictedHanoi_int V ι _ _ _ _ D.reverse hdec u]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp [loopless_adj, reverse_adj, eq_comm]

/-- **Integer indicator indegree formula**: for a loopless movement digraph `D`, the indegree of `u`
in `restrictedHanoi D ι` equals the indicator sum over `(p, q)` with `(q, p)` an arc of `D`. -/
theorem IsLoopless.inDegree_restrictedHanoi_int {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [LinearOrder ι] {D : _root_.Digraph V} [DecidableRel D.Adj] (hD : D.IsLoopless)
    (u : ι → V) :
    ((restrictedHanoi D ι).inDegree u : ℤ) =
      ∑ e ∈ Finset.univ.filter (fun e : V × V ↦ D.Adj e.2 e.1),
        hanoiNonemptyInd (hanoiPegDiscFinset u e.1) *
          (hanoiMinLeInd (hanoiPegDiscFinset u e.1) (hanoiPegDiscFinset u e.2) -
            hanoiNonemptyInd (hanoiPegDiscFinset u e.2) + 1) := by
  rw [PaperLib.Digraph.inDegree_restrictedHanoi_int D u]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp [isLoopless_iff_loopless_eq.mp hD]

/-- **Handshaking sum of the `{0, 1}`-indicator outdegree formula**: summing the integer indicator
outdegree polynomial over all configurations `u : ι → V` recovers `(restrictedHanoi D ι).arcCount`.
-/
theorem IsLoopless.sum_outDegree_indicator_eq_arcCount {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [LinearOrder ι] {D : _root_.Digraph V} [DecidableRel D.Adj] (hD : D.IsLoopless) :
    (∑ u : ι → V,
      ∑ e ∈ Finset.univ.filter (fun e : V × V ↦ D.Adj e.1 e.2),
        hanoiNonemptyInd (hanoiPegDiscFinset u e.1) *
          (hanoiMinLeInd (hanoiPegDiscFinset u e.1) (hanoiPegDiscFinset u e.2) -
            hanoiNonemptyInd (hanoiPegDiscFinset u e.2) + 1)) =
      ((restrictedHanoi D ι).arcCount : ℤ) := by
  calc
    _ = ∑ u : ι → V, ((restrictedHanoi D ι).outDegree u : ℤ) :=
      Finset.sum_congr rfl fun u _ ↦ (IsLoopless.outDegree_restrictedHanoi_int hD u).symm
    _ = ((∑ u : ι → V, (restrictedHanoi D ι).outDegree u : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
    _ = ((restrictedHanoi D ι).arcCount : ℤ) :=
      congrArg Nat.cast (restrictedHanoi D ι).sum_outDegree_eq_arcCount

/-- **Double-counting identity for the `{0, 1}`-indicator sum**: for a loopless movement digraph
`D` on `|V| ≥ 2` pegs, twice the double sum over configurations and arcs equals
`D.arcCount * (|V|^|ι| - (|V| - 2)^|ι|)` in `ℤ`. -/
theorem IsLoopless.two_mul_sum_outDegree_indicator_eq {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [LinearOrder ι] {D : _root_.Digraph V} [DecidableRel D.Adj] (hD : D.IsLoopless)
    (hV : 2 ≤ Fintype.card V) :
    2 * (∑ u : ι → V,
      ∑ e ∈ Finset.univ.filter (fun e : V × V ↦ D.Adj e.1 e.2),
        hanoiNonemptyInd (hanoiPegDiscFinset u e.1) *
          (hanoiMinLeInd (hanoiPegDiscFinset u e.1) (hanoiPegDiscFinset u e.2) -
            hanoiNonemptyInd (hanoiPegDiscFinset u e.2) + 1)) =
      (D.arcCount : ℤ) *
        ((Fintype.card V : ℤ) ^ Fintype.card ι -
          ((Fintype.card V : ℤ) - 2) ^ Fintype.card ι) := by
  rw [IsLoopless.sum_outDegree_indicator_eq_arcCount hD]
  have hnat := congrArg (Nat.cast (R := ℤ))
    (IsLoopless.two_mul_arcCount_restrictedHanoi hD (ι := ι) hV)
  have hpow_le : (Fintype.card V - 2) ^ Fintype.card ι ≤ Fintype.card V ^ Fintype.card ι :=
    Nat.pow_le_pow_left (Nat.sub_le _ 2) _
  simpa [Nat.cast_sub hpow_le, Nat.cast_sub hV] using hnat

end Outdegree

section BenchmarkWitnesses

/- Over the transitive orientation `u < v` of `K_3` on `Fin 3` (`3` directed arcs) with `Fin 2`
discs, `restrictedHanoi` has `12` directed arcs. -/
example :
    (restrictedHanoi (⟨fun u v : Fin 3 ↦ u < v⟩ : _root_.Digraph (Fin 3)) (Fin 2)).arcCount =
      12 := by
  have hloop : (⟨fun u v : Fin 3 ↦ u < v⟩ : _root_.Digraph (Fin 3)).IsLoopless :=
    fun v hv ↦ lt_irrefl v hv
  have harc : (⟨fun u v : Fin 3 ↦ u < v⟩ : _root_.Digraph (Fin 3)).arcCount = 3 := by
    rw [arcCount_eq_card_filter]
    decide
  have h2 := IsLoopless.two_mul_arcCount_restrictedHanoi hloop (ι := Fin 2) (by decide)
  rw [harc] at h2
  simp only [Fintype.card_fin] at h2
  omega

/- Over the bidirected complete graph `(⊤ : SimpleGraph (Fin 3)).toDigraph` (`6` directed arcs)
with `Fin 2` discs, `restrictedHanoi` has `24` directed arcs (`12` undirected legal transitions). -/
example :
    (restrictedHanoi (⊤ : _root_.SimpleGraph (Fin 3)).toDigraph (Fin 2)).arcCount = 24 := by
  let hdec : DecidableRel (⊤ : _root_.SimpleGraph (Fin 3)).toDigraph.Adj :=
    fun u v ↦ decidable_of_iff (u ≠ v) (by simp)
  have hloop := _root_.SimpleGraph.isLoopless_toDigraph (⊤ : _root_.SimpleGraph (Fin 3))
  have harc : (⊤ : _root_.SimpleGraph (Fin 3)).toDigraph.arcCount = 6 := by
    rw [@arcCount_eq_card_filter _ _ _ hdec]
    decide
  have h2 := IsLoopless.two_mul_arcCount_restrictedHanoi hloop (ι := Fin 2) (by decide)
  rw [harc] at h2
  simp only [Fintype.card_fin] at h2
  omega

/- Over the bidirected complete graph `(⊤ : SimpleGraph (Fin 4)).toDigraph` (`12` directed arcs)
with `Fin 2` discs, `restrictedHanoi` has `72` directed arcs. -/
example :
    (restrictedHanoi (⊤ : _root_.SimpleGraph (Fin 4)).toDigraph (Fin 2)).arcCount = 72 := by
  let hdec : DecidableRel (⊤ : _root_.SimpleGraph (Fin 4)).toDigraph.Adj :=
    fun u v ↦ decidable_of_iff (u ≠ v) (by simp)
  have hloop := _root_.SimpleGraph.isLoopless_toDigraph (⊤ : _root_.SimpleGraph (Fin 4))
  have harc : (⊤ : _root_.SimpleGraph (Fin 4)).toDigraph.arcCount = 12 := by
    rw [@arcCount_eq_card_filter _ _ _ hdec]
    decide
  have h2 := IsLoopless.two_mul_arcCount_restrictedHanoi hloop (ι := Fin 2) (by decide)
  rw [harc] at h2
  simp only [Fintype.card_fin] at h2
  omega

/- Over the empty movement digraph `⊥` on `Fin 3` with `Fin 2` discs, `restrictedHanoi` has `0`
arcs. -/
example :
    (restrictedHanoi (⊥ : _root_.Digraph (Fin 3)) (Fin 2)).arcCount = 0 := by
  simp

/- Non-regularity witness on `restrictedHanoi (⊤ : SimpleGraph (Fin 3)).toDigraph (Fin 2)`:
monochromatic configuration `fun _ ↦ 0` has outdegree `2`, whereas bichromatic configuration
`![0, 1]` has outdegree `3`. -/
example :
    (restrictedHanoi (⊤ : _root_.SimpleGraph (Fin 3)).toDigraph (Fin 2)).outDegree (fun _ ↦ 0) =
      2 ∧
      (restrictedHanoi (⊤ : _root_.SimpleGraph (Fin 3)).toDigraph (Fin 2)).outDegree ![0, 1] =
        3 := by
  let hdec : DecidableRel (⊤ : _root_.SimpleGraph (Fin 3)).toDigraph.Adj :=
    fun u v ↦ decidable_of_iff (u ≠ v) (by simp)
  constructor
  · rw [@outDegree_restrictedHanoi_eq_card_filter _ _ _ _ _ _ _ hdec]; decide
  · rw [@outDegree_restrictedHanoi_eq_card_filter _ _ _ _ _ _ _ hdec]; decide

/- Sharpness of looplessness in `IsLoopless.outDegree_restrictedHanoi_int`: on `(⊤ : Digraph
(Fin 2))` and `u := fun _ ↦ 0`, the self-loop `(0, 0)` has indicator summand `1`, so summing over
`⊤.Adj` yields `2` whereas `outDegree u = 1` (matched by `outDegree_restrictedHanoi_int` over
`⊤.loopless.Adj`). -/
example :
    let D : _root_.Digraph (Fin 2) := ⊤
    let u : Fin 2 → Fin 2 := fun _ ↦ 0
    D.Adj 0 0 ∧
      hanoiNonemptyInd (hanoiPegDiscFinset u 0) *
        (hanoiMinLeInd (hanoiPegDiscFinset u 0) (hanoiPegDiscFinset u 0) -
          hanoiNonemptyInd (hanoiPegDiscFinset u 0) + 1) = 1 ∧
      ((restrictedHanoi D (Fin 2)).outDegree u : ℤ) = 1 ∧
      (∑ e ∈ Finset.univ.filter (fun e : Fin 2 × Fin 2 ↦ D.Adj e.1 e.2),
        hanoiNonemptyInd (hanoiPegDiscFinset u e.1) *
          (hanoiMinLeInd (hanoiPegDiscFinset u e.1) (hanoiPegDiscFinset u e.2) -
            hanoiNonemptyInd (hanoiPegDiscFinset u e.2) + 1)) = 2 := by
  intro D u
  refine ⟨trivial, ?_, ?_, ?_⟩
  · have hne : (hanoiPegDiscFinset u 0).Nonempty := ⟨0, by simp [hanoiPegDiscFinset, u]⟩
    simp [hanoiNonemptyInd_of_nonempty hne, hanoiMinLeInd_of_min'_le hne hne (le_refl _)]
  · rw [outDegree_restrictedHanoi_eq_card_filter]
    decide
  · have h0ne : (hanoiPegDiscFinset u 0).Nonempty := ⟨0, by simp [hanoiPegDiscFinset, u]⟩
    have h1eq : hanoiPegDiscFinset u 1 = ∅ := by
      ext d; simp [hanoiPegDiscFinset, u]
    have hsum :
        (∑ e ∈ Finset.univ.filter (fun e : Fin 2 × Fin 2 ↦ D.Adj e.1 e.2),
          hanoiNonemptyInd (hanoiPegDiscFinset u e.1) *
            (hanoiMinLeInd (hanoiPegDiscFinset u e.1) (hanoiPegDiscFinset u e.2) -
              hanoiNonemptyInd (hanoiPegDiscFinset u e.2) + 1)) =
        ∑ e : Fin 2 × Fin 2,
          hanoiNonemptyInd (hanoiPegDiscFinset u e.1) *
            (hanoiMinLeInd (hanoiPegDiscFinset u e.1) (hanoiPegDiscFinset u e.2) -
              hanoiNonemptyInd (hanoiPegDiscFinset u e.2) + 1) :=
      Finset.sum_congr (by ext e; simp [D]) fun _ _ ↦ rfl
    rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [h0ne, h1eq]

end BenchmarkWitnesses

end PaperLib.Digraph
