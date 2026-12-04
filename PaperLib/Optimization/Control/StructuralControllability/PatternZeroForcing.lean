module

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.Optimization.Control.StructuralControllability.PatternMatrix

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Ordinary Zero Forcing, Simple-Graph Reduction, and Pattern Full Row Rank

This module develops ordinary zero forcing on pattern digraphs, its equivalence with pattern
zero forcing on loop-free pattern graphs with unspecified (`?`) diagonal entries, the reduction
of simple-graph zero forcing to pattern zero forcing, and zero-forcing characterizations of full
row rank for rectangular and block-paired three-valued `{0, *, ?}` pattern matrices.

## Main declarations

- `PaperLib.Digraph.PatternDigraph.derivedSet_eq_colorStep_iterate_card`,
  `PaperLib.Digraph.PatternDigraph.mem_derivedSet_of_forces`,
  `PaperLib.Digraph.PatternDigraph.not_isZeroForcingSet_of_closed`
- `PaperLib.Digraph.PatternDigraph.OrdinaryForces`,
  `PaperLib.Digraph.PatternDigraph.ordinaryColorStep`,
  `PaperLib.Digraph.PatternDigraph.ordinaryDerivedSet`,
  `PaperLib.Digraph.PatternDigraph.IsOrdinaryZeroForcingSet`,
  `PaperLib.Digraph.PatternDigraph.ordinaryColorStep_mono`,
  `PaperLib.Digraph.PatternDigraph.ordinaryDerivedSet_mono`,
  `PaperLib.Digraph.PatternDigraph.IsOrdinaryZeroForcingSet.mono`
- `PaperLib.Matrix.isOrdinaryZeroForcingSet_loopFreePatternGraph_iff`
- `PaperLib.SimpleGraph.toLoopFreePatternMatrix`,
  `PaperLib.SimpleGraph.isZeroForcingSet_iff_isOrdinaryZeroForcingSet`,
  `PaperLib.SimpleGraph.isZeroForcingSet_iff_patternGraph_isZeroForcingSet`
- `PaperLib.Matrix.hasPatternFullRowRank_iff_subset_bipartite_derivedSet`,
  `PaperLib.Matrix.mem_pairBipartiteGraph_derivedSet_inl_iff`,
  `PaperLib.Matrix.hasPatternFullRowRank_iff_subset_pairBipartite_derivedSet`,
  `PaperLib.Matrix.hasPatternFullRowRank_iff_subset_rectPatternGraph_derivedSet`

## References

- S. M. Fallat and L. Hogben, *The minimum rank of symmetric matrices described by a graph: A
  survey*, Linear Algebra and its Applications 426 (2007), no. 2–3, 558–582,
  `doi:10.1016/j.laa.2007.05.036`.
- K. Murota, *Matrices and Matroids for Systems Analysis*, Algorithms and Combinatorics, vol. 20,
  Springer, Berlin, Heidelberg, 2009, `doi:10.1007/978-3-642-03994-2`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`.
- N. Monshizadeh, S. Zhang, and M. K. Camlibel, *Zero Forcing Sets and Controllability of Dynamical
  Systems Defined on Graphs*, IEEE Transactions on Automatic Control 59 (2014), no. 9, 2562–2567,
  `doi:10.1109/tac.2014.2308619`.
- M. Trefois and J.-C. Delvenne, *Zero forcing number, constrained matchings and strong structural
  controllability*, Linear Algebra and its Applications 484 (2015), 199–218,
  `doi:10.1016/j.laa.2015.06.025`.
- H. Mayeda and T. Yamada, *Strong Structural Controllability*, SIAM Journal on Control and
  Optimization 17 (1979), no. 1, 123–138, `doi:10.1137/0317010`.

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix

namespace PaperLib.Digraph.PatternDigraph

/-! ### 1. Finite-Step Derived-Set Properties -/

/-- On a finite vertex type, the derived set equals `G.colorStep^[Fintype.card V] Z`. -/
theorem derivedSet_eq_colorStep_iterate_card {V : Type*} [Fintype V]
    (G : PatternDigraph V) (Z : Set V) :
    G.derivedSet Z = G.colorStep^[Fintype.card V] Z := by
  rw [G.derivedSet_def]
  refine Set.Subset.antisymm ?_
    (Set.subset_iUnion (fun k ↦ G.colorStep^[k] Z) (Fintype.card V))
  obtain ⟨k, hk, hfix⟩ := G.colorStep_iterate_stabilizes Z
  have hconst : ∀ d, G.colorStep^[k + d] Z = G.colorStep^[k] Z := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  have hcard : G.colorStep^[Fintype.card V] Z = G.colorStep^[k] Z := by
    rw [← Nat.add_sub_of_le hk, hconst]
  rw [hcard]
  refine Set.iUnion_subset fun m ↦ ?_
  by_cases hmk : m ≤ k
  · exact G.colorStep_iterate_mono Z hmk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hmk)
    rw [hconst d]

/-- On a finite vertex type, any vertex forced from a subset of `G.derivedSet Z` belongs to
`G.derivedSet Z`. -/
theorem mem_derivedSet_of_forces {V : Type*} [Finite V] {G : PatternDigraph V}
    {Z B : Set V} (hB : B ⊆ G.derivedSet Z) {v u : V} (hf : G.Forces B v u) :
    u ∈ G.derivedSet Z := by
  by_contra hu
  obtain ⟨_, hstrong, huniq⟩ := (G.forces_iff).mp hf
  exact G.not_forces_derivedSet Z v u
    ((G.forces_iff).mpr ⟨hu, hstrong, fun w hvw hwD ↦ huniq w hvw (fun hwB ↦ hwD (hB hwB))⟩)

/-- If `S` is a proper superset of `Z` closed under `G.Forces`, then `Z` is not a zero forcing
set of `G`. -/
theorem not_isZeroForcingSet_of_closed {V : Type*} {G : PatternDigraph V} {Z S : Set V}
    (hZS : Z ⊆ S) (hclosed : ∀ B : Set V, B ⊆ S → ∀ v u, G.Forces B v u → u ∈ S)
    (hne : S ≠ Set.univ) : ¬ G.IsZeroForcingSet Z := by
  intro hZ
  rw [G.isZeroForcingSet_iff] at hZ
  exact hne (Set.eq_univ_of_univ_subset (hZ ▸ G.derivedSet_subset_of_closed hZS hclosed))

/-! ### 2. Ordinary Zero Forcing on Pattern Digraphs -/

/-- Ordinary zero-forcing rule: `v` forces `u` relative to `B` iff `v ∈ B` and `G.Forces B v u`.
-/
@[expose] def OrdinaryForces {V : Type*} (G : PatternDigraph V) (B : Set V) (v u : V) : Prop :=
  v ∈ B ∧ G.Forces B v u

/-- Definitional unfolding of `PaperLib.Digraph.PatternDigraph.OrdinaryForces`. -/
theorem ordinaryForces_def {V : Type*} (G : PatternDigraph V) (B : Set V) (v u : V) :
    OrdinaryForces G B v u = (v ∈ B ∧ G.Forces B v u) := by rfl

/-- Characterization of `PaperLib.Digraph.PatternDigraph.OrdinaryForces`. -/
theorem ordinaryForces_iff {V : Type*} {G : PatternDigraph V} {B : Set V} {v u : V} :
    OrdinaryForces G B v u ↔ v ∈ B ∧ G.Forces B v u := Iff.rfl

/-- One parallel step of the ordinary zero-forcing coloring process on `G`. -/
@[expose] def ordinaryColorStep {V : Type*} (G : PatternDigraph V) (B : Set V) : Set V :=
  B ∪ {u | ∃ v, OrdinaryForces G B v u}

/-- Definitional unfolding of `PaperLib.Digraph.PatternDigraph.ordinaryColorStep`. -/
theorem ordinaryColorStep_def {V : Type*} (G : PatternDigraph V) (B : Set V) :
    ordinaryColorStep G B = B ∪ {u | ∃ v, OrdinaryForces G B v u} := by rfl

/-- Membership characterization for `PaperLib.Digraph.PatternDigraph.ordinaryColorStep`. -/
theorem mem_ordinaryColorStep_iff {V : Type*} {G : PatternDigraph V} {B : Set V}
    {u : V} : u ∈ ordinaryColorStep G B ↔ u ∈ B ∨ ∃ v, OrdinaryForces G B v u := Iff.rfl

/-- Every set is contained in its image under one ordinary zero-forcing step. -/
theorem subset_ordinaryColorStep {V : Type*} (G : PatternDigraph V) (B : Set V) :
    B ⊆ ordinaryColorStep G B := Set.subset_union_left

/-- One step of the ordinary zero-forcing coloring process is monotone. -/
theorem ordinaryColorStep_mono {V : Type*} (G : PatternDigraph V) :
    Monotone (ordinaryColorStep G) := by
  intro B C hBC u hu
  rcases hu with hu | ⟨v, hvB, hf⟩
  · exact Or.inl (hBC hu)
  · obtain ⟨_, hstrong, huniq⟩ := (G.forces_iff).mp hf
    by_cases huC : u ∈ C
    · exact Or.inl huC
    · exact Or.inr ⟨v, hBC hvB, (G.forces_iff).mpr
        ⟨huC, hstrong, fun w hvw hwC ↦ huniq w hvw (fun hwB ↦ hwC (hBC hwB))⟩⟩

/-- The ordinary derived set obtained by iterating `ordinaryColorStep` over all `k : ℕ`. -/
@[expose] def ordinaryDerivedSet {V : Type*} (G : PatternDigraph V) (Z : Set V) : Set V :=
  ⋃ k : ℕ, (ordinaryColorStep G)^[k] Z

/-- Definitional unfolding of `PaperLib.Digraph.PatternDigraph.ordinaryDerivedSet`. -/
theorem ordinaryDerivedSet_def {V : Type*} (G : PatternDigraph V) (Z : Set V) :
    ordinaryDerivedSet G Z = ⋃ k : ℕ, (ordinaryColorStep G)^[k] Z := by rfl

/-- The initial set `Z` is contained in `ordinaryDerivedSet G Z`. -/
theorem subset_ordinaryDerivedSet {V : Type*} (G : PatternDigraph V) (Z : Set V) :
    Z ⊆ ordinaryDerivedSet G Z := Set.subset_iUnion_of_subset 0 (by simp)

/-- Taking the ordinary derived set is monotone in the initial set. -/
theorem ordinaryDerivedSet_mono {V : Type*} (G : PatternDigraph V) :
    Monotone (ordinaryDerivedSet G) := by
  intro Z₁ Z₂ hZ
  refine Set.iUnion_mono fun k ↦ ?_
  induction k with
  | zero => simpa using hZ
  | succ k ih => simpa [Function.iterate_succ_apply'] using ordinaryColorStep_mono G ih

/-- A subset `Z ⊆ V` is an ordinary zero forcing set of `G` iff `ordinaryDerivedSet G Z = Set.univ`.
-/
@[expose] def IsOrdinaryZeroForcingSet {V : Type*} (G : PatternDigraph V) (Z : Set V) : Prop :=
  ordinaryDerivedSet G Z = Set.univ

/-- Definitional unfolding of `PaperLib.Digraph.PatternDigraph.IsOrdinaryZeroForcingSet`. -/
theorem isOrdinaryZeroForcingSet_def {V : Type*} (G : PatternDigraph V) (Z : Set V) :
    IsOrdinaryZeroForcingSet G Z = (ordinaryDerivedSet G Z = Set.univ) := by rfl

/-- Characterization of `PaperLib.Digraph.PatternDigraph.IsOrdinaryZeroForcingSet`. -/
@[simp] theorem isOrdinaryZeroForcingSet_iff {V : Type*} {G : PatternDigraph V} {Z : Set V} :
    IsOrdinaryZeroForcingSet G Z ↔ ordinaryDerivedSet G Z = Set.univ := Iff.rfl

/-- `Set.univ` is always an ordinary zero forcing set. -/
theorem isOrdinaryZeroForcingSet_univ {V : Type*} (G : PatternDigraph V) :
    IsOrdinaryZeroForcingSet G Set.univ :=
  Set.eq_univ_of_univ_subset (subset_ordinaryDerivedSet G Set.univ)

/-- Supersets of ordinary zero forcing sets are ordinary zero forcing sets. -/
theorem IsOrdinaryZeroForcingSet.mono {V : Type*} {G : PatternDigraph V} {Z₁ Z₂ : Set V}
    (hsub : Z₁ ⊆ Z₂) (h1 : IsOrdinaryZeroForcingSet G Z₁) :
    IsOrdinaryZeroForcingSet G Z₂ := by
  rw [isOrdinaryZeroForcingSet_iff] at h1 ⊢
  exact Set.eq_univ_of_univ_subset (h1 ▸ ordinaryDerivedSet_mono G hsub)

end PaperLib.Digraph.PatternDigraph

namespace PaperLib.Matrix

/-! ### 3. Loop-Free Pattern Graph Equivalence -/

private lemma ordinaryForces_loopFreePatternGraph_iff {V : Type*}
    (𝒜 : Matrix V V PatternEntry) (hdiag : ∀ i, 𝒜 i i = .qmark) (B : Set V) (v u : V) :
    PaperLib.Digraph.PatternDigraph.OrdinaryForces (loopFreePatternGraph 𝒜) B v u ↔
      (patternGraph 𝒜).Forces B v u := by
  simp only [PaperLib.Digraph.PatternDigraph.ordinaryForces_iff,
    PaperLib.Digraph.PatternDigraph.forces_iff,
    loopFreePatternGraph_strong_adj, loopFreePatternGraph_allEdges_adj,
    patternGraph_strong_adj, patternGraph_allEdges_adj]
  constructor
  · rintro ⟨hvB, huB, ⟨_, hstar⟩, huniq⟩
    refine ⟨huB, hstar, fun w haw hwB ↦ ?_⟩
    by_cases hwv : w = v
    · exact absurd (hwv ▸ hvB) hwB
    · exact huniq w ⟨hwv, haw⟩ hwB
  · rintro ⟨huB, hstar, huniq⟩
    have huv : u ≠ v := by rintro rfl; rw [hdiag u] at hstar; exact PatternEntry.noConfusion hstar
    have hvB : v ∈ B := by
      by_contra hvnot
      exact huv (huniq v (by rw [hdiag v]; decide) hvnot).symm
    exact ⟨hvB, huB, ⟨huv, hstar⟩, fun w ⟨_, haw⟩ hwB ↦ huniq w haw hwB⟩

/-- When every diagonal entry of `𝒜` is `?`, ordinary zero forcing on `loopFreePatternGraph 𝒜`
coincides with pattern zero forcing on `patternGraph 𝒜`. -/
theorem isOrdinaryZeroForcingSet_loopFreePatternGraph_iff {V : Type*}
    (𝒜 : Matrix V V PatternEntry) (hdiag : ∀ i, 𝒜 i i = .qmark) (Z : Set V) :
    PaperLib.Digraph.PatternDigraph.IsOrdinaryZeroForcingSet (loopFreePatternGraph 𝒜) Z ↔
      (patternGraph 𝒜).IsZeroForcingSet Z := by
  have hstep : ∀ B,
      PaperLib.Digraph.PatternDigraph.ordinaryColorStep (loopFreePatternGraph 𝒜) B =
        (patternGraph 𝒜).colorStep B :=
    fun B ↦ by
      ext u
      simp only [PaperLib.Digraph.PatternDigraph.mem_ordinaryColorStep_iff,
        PaperLib.Digraph.PatternDigraph.mem_colorStep_iff,
        ordinaryForces_loopFreePatternGraph_iff 𝒜 hdiag B]
  have hiter : ∀ k : ℕ,
      (PaperLib.Digraph.PatternDigraph.ordinaryColorStep (loopFreePatternGraph 𝒜))^[k] Z =
        (patternGraph 𝒜).colorStep^[k] Z :=
    fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]
  simp only [PaperLib.Digraph.PatternDigraph.isOrdinaryZeroForcingSet_iff,
    PaperLib.Digraph.PatternDigraph.isZeroForcingSet_iff,
    PaperLib.Digraph.PatternDigraph.ordinaryDerivedSet_def,
    PaperLib.Digraph.PatternDigraph.derivedSet_def, hiter]

end PaperLib.Matrix

namespace PaperLib.SimpleGraph

/-! ### 4. Bridge to Simple-Graph Zero Forcing -/

/-- Pattern matrix associated to a simple graph `G`, with `?` on the diagonal, `*` on adjacent
off-diagonal pairs, and `0` elsewhere. -/
noncomputable def toLoopFreePatternMatrix {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V PaperLib.Matrix.PatternEntry := by
  classical exact _root_.Matrix.of fun i j ↦
    if i = j then .qmark else if G.Adj j i then .star else .zero

/-- Definitional unfolding of `PaperLib.SimpleGraph.toLoopFreePatternMatrix`. -/
theorem toLoopFreePatternMatrix_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    toLoopFreePatternMatrix G =
      by classical exact _root_.Matrix.of fun i j ↦
        if i = j then .qmark else if G.Adj j i then .star else .zero := by rfl

/-- Entrywise evaluation of `PaperLib.SimpleGraph.toLoopFreePatternMatrix`. -/
@[simp] theorem toLoopFreePatternMatrix_apply {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j : V) :
    toLoopFreePatternMatrix G i j =
      by classical exact if i = j then .qmark else if G.Adj j i then .star else .zero := by rfl

private lemma ordinaryForces_loopFreePatternGraph_toLoopFreePatternMatrix_iff {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Set V) (v u : V) :
    PaperLib.Digraph.PatternDigraph.OrdinaryForces
        (PaperLib.Matrix.loopFreePatternGraph (toLoopFreePatternMatrix G)) B v u ↔
      G.ZeroForces B v u := by
  classical
  simp only [PaperLib.Digraph.PatternDigraph.ordinaryForces_iff,
    PaperLib.Digraph.PatternDigraph.forces_iff,
    PaperLib.Matrix.loopFreePatternGraph_strong_adj,
    PaperLib.Matrix.loopFreePatternGraph_allEdges_adj,
    toLoopFreePatternMatrix_apply, _root_.SimpleGraph.zeroForces_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨huv, hstar⟩, huniq⟩
    simp only [huv, ↓reduceIte] at hstar
    have hadj : G.Adj v u := by by_contra h; simp [h] at hstar
    exact ⟨hadj, fun w haw hwB ↦ huniq w ⟨haw.ne', by simp [haw.ne', haw]⟩ hwB⟩
  · rintro ⟨hadj, huniq⟩
    refine ⟨⟨hadj.ne', by simp [hadj.ne', hadj]⟩, fun w ⟨hwv, haw⟩ hwB ↦ ?_⟩
    simp only [hwv, ↓reduceIte] at haw
    exact huniq w (by by_contra h; simp [h] at haw) hwB

/-- A subset `B ⊆ V` is a zero forcing set of a simple graph `G` iff it is an ordinary zero
forcing set of `PaperLib.Matrix.loopFreePatternGraph (toLoopFreePatternMatrix G)`. -/
theorem isZeroForcingSet_iff_isOrdinaryZeroForcingSet {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) :
    G.IsZeroForcingSet B ↔
      PaperLib.Digraph.PatternDigraph.IsOrdinaryZeroForcingSet
        (PaperLib.Matrix.loopFreePatternGraph (toLoopFreePatternMatrix G)) B := by
  have hstep : ∀ C,
      PaperLib.Digraph.PatternDigraph.ordinaryColorStep
        (PaperLib.Matrix.loopFreePatternGraph (toLoopFreePatternMatrix G)) C =
        G.zeroForcingStep C := fun C ↦ by
    ext u
    simp only [PaperLib.Digraph.PatternDigraph.mem_ordinaryColorStep_iff,
      _root_.SimpleGraph.mem_zeroForcingStep,
      ordinaryForces_loopFreePatternGraph_toLoopFreePatternMatrix_iff G C]
  have hiter : ∀ k : ℕ,
      (PaperLib.Digraph.PatternDigraph.ordinaryColorStep
        (PaperLib.Matrix.loopFreePatternGraph (toLoopFreePatternMatrix G)))^[k] B =
        G.zeroForcingStep^[k] B := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]
  simp only [_root_.SimpleGraph.isZeroForcingSet_iff,
    _root_.SimpleGraph.zeroForcingClosure_def,
    PaperLib.Digraph.PatternDigraph.isOrdinaryZeroForcingSet_iff,
    PaperLib.Digraph.PatternDigraph.ordinaryDerivedSet_def, hiter, eq_comm]

/-- A subset `B ⊆ V` is a zero forcing set of a simple graph `G` iff it is a pattern zero
forcing set of `PaperLib.Matrix.patternGraph (toLoopFreePatternMatrix G)`. -/
theorem isZeroForcingSet_iff_patternGraph_isZeroForcingSet {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Set V) :
    G.IsZeroForcingSet B ↔
      (PaperLib.Matrix.patternGraph (toLoopFreePatternMatrix G)).IsZeroForcingSet B :=
  (isZeroForcingSet_iff_isOrdinaryZeroForcingSet G B).trans
    (PaperLib.Matrix.isOrdinaryZeroForcingSet_loopFreePatternGraph_iff
      (toLoopFreePatternMatrix G) (fun i ↦ by classical simp) B)

end PaperLib.SimpleGraph

namespace PaperLib.Matrix

/-! ### 5. Zero-Forcing Characterizations of Full Row Rank -/

private lemma exists_col_orthogonal_of_not_forces {α : Type*}
    (col : α → PatternEntry) (U : Finset α)
    (hnf : ∀ r₁ ∈ U, col r₁ = .star → ∃ r₂ ∈ U, r₂ ≠ r₁ ∧ col r₂ ≠ .zero) :
    ∃ x : α → ℝ, (∀ r, (col r).Permits (x r)) ∧ ∑ r ∈ U, x r = 0 := by
  classical
  by_cases hq : ∃ r₁ ∈ U, col r₁ = .qmark
  · obtain ⟨r₁, hr₁, hqr₁⟩ := hq
    let s : ℝ := ∑ r' ∈ U.erase r₁, if col r' = .star then 1 else 0
    refine ⟨fun r ↦ if r = r₁ then -s else if col r = .star then 1 else 0, fun r ↦ ?_, ?_⟩
    · by_cases h : r = r₁
      · subst h; simp [hqr₁]
      · simp only [h, ↓reduceIte]; cases col r <;> simp
    · rw [← Finset.add_sum_erase U _ hr₁]
      simp only [↓reduceIte]
      have hsum : (∑ r ∈ U.erase r₁,
          if r = r₁ then -s else if col r = .star then (1 : ℝ) else 0) = s :=
        Finset.sum_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
      rw [hsum, neg_add_cancel]
  · push Not at hq
    let S : Finset α := U.filter (fun r ↦ col r = .star)
    by_cases hS : S.Nonempty
    · obtain ⟨r₁, hr₁⟩ := hS
      have hr₁U : r₁ ∈ U := (Finset.mem_filter.mp hr₁).1
      have hcr₁ : col r₁ = .star := (Finset.mem_filter.mp hr₁).2
      obtain ⟨r₂, hr₂U, hr₂ne, hcr₂⟩ := hnf r₁ hr₁U hcr₁
      have hr₂S : r₂ ∈ S := Finset.mem_filter.mpr ⟨hr₂U, by
        cases h : col r₂ <;> simp_all⟩
      have hcard : 1 < S.card := Finset.one_lt_card.mpr ⟨r₂, hr₂S, r₁, hr₁, hr₂ne⟩
      let x : α → ℝ :=
        fun r ↦ if r = r₁ then -((S.card : ℝ) - 1) else if col r = .star then 1 else 0
      refine ⟨x, fun r ↦ ?_, ?_⟩
      · by_cases h : r = r₁
        · subst h
          have h1 : (1 : ℝ) < S.card := by exact_mod_cast hcard
          simp only [x, ↓reduceIte, hcr₁, PatternEntry.permits_star, neg_ne_zero]
          linarith
        · simp only [x, h, ↓reduceIte]; cases col r <;> simp
      · rw [← Finset.add_sum_erase U x hr₁U]
        have hrest : ∑ r ∈ U.erase r₁, x r = ((S.erase r₁).card : ℝ) := by
          have h1 : ∑ r ∈ U.erase r₁, x r =
              ∑ r ∈ U.erase r₁, if col r = .star then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun r hr ↦ by simp [x, Finset.ne_of_mem_erase hr]
          rw [h1, ← Finset.sum_filter, ← Finset.filter_erase]
          simp
        simp only [x, ↓reduceIte]
        rw [hrest, Finset.card_erase_of_mem hr₁, Nat.cast_sub (Nat.one_le_of_lt hcard)]
        ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨fun r ↦ if col r = .star then 1 else 0,
        fun r ↦ by cases h : col r <;> simp [h],
        Finset.sum_eq_zero fun r hr ↦ ?_⟩
      have hrS : r ∉ S := hS ▸ Finset.notMem_empty r
      simp only [S, Finset.mem_filter, not_and] at hrS
      simp [hrS hr]

/-- A pattern matrix `𝒜` has full row rank iff every row vertex lies in the derived set of `∅`
in `bipartitePatternGraph 𝒜`. -/
theorem hasPatternFullRowRank_iff_subset_bipartite_derivedSet
    {α β : Type*} [Fintype α] [Fintype β] (𝒜 : Matrix α β PatternEntry) :
    HasPatternFullRowRank 𝒜 ↔
      Set.range (Sum.inl : α → α ⊕ β) ⊆ (bipartitePatternGraph 𝒜).derivedSet ∅ := by
  classical
  constructor
  · intro hfull
    by_contra hsub
    rw [Set.range_subset_iff, not_forall] at hsub
    obtain ⟨r₀, hr₀⟩ := hsub
    let D : Set (α ⊕ β) := (bipartitePatternGraph 𝒜).derivedSet ∅
    let U : Finset α := Finset.univ.filter (fun r ↦ Sum.inl r ∉ D)
    have hr₀U : r₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩
    have hnf : ∀ c : β, ∀ r₁ ∈ U, 𝒜 r₁ c = .star →
        ∃ r₂ ∈ U, r₂ ≠ r₁ ∧ 𝒜 r₂ c ≠ .zero := by
      intro c r₁ hr₁ hstar
      have hnot : ¬ (bipartitePatternGraph 𝒜).Forces D (Sum.inr c) (Sum.inl r₁) :=
        (bipartitePatternGraph 𝒜).not_forces_derivedSet ∅ (Sum.inr c) (Sum.inl r₁)
      simp only [Digraph.PatternDigraph.forces_iff, bipartitePatternGraph_strong_inr_inl,
        not_and, not_forall] at hnot
      obtain ⟨w, haw, hwD, hwne⟩ := hnot (Finset.mem_filter.mp hr₁).2 hstar
      rcases w with r₂ | c₂
      · exact ⟨r₂, Finset.mem_filter.mpr ⟨Finset.mem_univ r₂, hwD⟩,
          fun h ↦ hwne (congrArg Sum.inl h),
          (bipartitePatternGraph_allEdges_inr_inl 𝒜 c r₂).mp haw⟩
      · simp [Digraph.PatternDigraph.allEdges_adj] at haw
    choose col hcol_perm hcol_sum using
      fun c ↦ exists_col_orthogonal_of_not_forces (fun r ↦ 𝒜 r c) U (hnf c)
    let A : Matrix α β ℝ := _root_.Matrix.of fun r c ↦ col c r
    have hrank := (rank_eq_card_iff_vecMul_eq_zero A).mp
      (hasPatternFullRowRank_iff.mp hfull A (mem_patternClass_iff.mpr fun r c ↦ hcol_perm c r))
    let v : α → ℝ := fun r ↦ if r ∈ U then 1 else 0
    have hv0 : v ᵥ* A = 0 := by
      ext c
      simp [_root_.Matrix.vecMul, dotProduct, v, A, hcol_sum c]
    have hvr₀ := congrFun (hrank v hv0) r₀
    simp [v, hr₀U] at hvr₀
  · rw [hasPatternFullRowRank_iff]
    intro hsub A hA
    have hA' : ∀ r c, (𝒜 r c).Permits (A r c) := mem_patternClass_iff.mp hA
    rw [rank_eq_card_iff_vecMul_eq_zero]
    intro v hv
    let S : Set (α ⊕ β) := {x | ∃ r, x = Sum.inl r ∧ v r = 0}
    have hclosed : ∀ B : Set (α ⊕ β), B ⊆ S →
        ∀ x y, (bipartitePatternGraph 𝒜).Forces B x y → y ∈ S := by
      intro B hBS x y hf
      obtain ⟨_, hstrong, huniq⟩ := (PaperLib.Digraph.PatternDigraph.forces_iff).mp hf
      rcases x with r' | c
      · simp at hstrong
      · rcases y with r | c'
        · rw [bipartitePatternGraph_strong_inr_inl] at hstrong
          have hArc : A r c ≠ 0 := by simpa [hstrong] using hA' r c
          have hsum : ∑ r' : α, v r' * A r' c = 0 := congrFun hv c
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)] at hsum
          have hrest : ∑ r' ∈ Finset.univ.erase r, v r' * A r' c = 0 := by
            refine Finset.sum_eq_zero fun r' hr' ↦ ?_
            by_cases hz : A r' c = 0
            · simp [hz]
            · have hpat : 𝒜 r' c ≠ .zero := fun h ↦ hz (by simpa [h] using hA' r' c)
              have haw : (bipartitePatternGraph 𝒜).allEdges.Adj (Sum.inr c) (Sum.inl r') :=
                (bipartitePatternGraph_allEdges_inr_inl 𝒜 c r').mpr hpat
              have hr'B : Sum.inl r' ∈ B := by
                by_contra hnot
                exact Finset.ne_of_mem_erase hr' (Sum.inl.inj (huniq (Sum.inl r') haw hnot))
              obtain ⟨r'', heq, hvr''⟩ := hBS hr'B
              obtain rfl := Sum.inl.inj heq
              simp [hvr'']
          rw [hrest, add_zero] at hsum
          exact ⟨r, rfl, (mul_eq_zero.mp hsum).resolve_right hArc⟩
        · simp at hstrong
    have hDS := (bipartitePatternGraph 𝒜).derivedSet_subset_of_closed (Set.empty_subset S) hclosed
    ext r
    obtain ⟨r', heq, hvr'⟩ := hDS (hsub ⟨r, rfl⟩)
    obtain rfl := Sum.inl.inj heq
    exact hvr'

private lemma forces_pairBipartiteGraph_inl_iff {α β : Type*}
    (𝒜_ij : Matrix α β PatternEntry) (𝒜_ji : Matrix β α PatternEntry)
    {B₁ B₂ : Set (α ⊕ β)} (hB : ∀ r', Sum.inl r' ∈ B₁ ↔ Sum.inl r' ∈ B₂)
    (v : α ⊕ β) (r : α) :
    (pairBipartiteGraph 𝒜_ij 𝒜_ji).Forces B₁ v (Sum.inl r) ↔
      (bipartitePatternGraph 𝒜_ij).Forces B₂ v (Sum.inl r) := by
  simp only [PaperLib.Digraph.PatternDigraph.forces_iff, hB r]
  rcases v with r' | c
  · simp
  · simp only [pairBipartiteGraph_strong_inr_inl, bipartitePatternGraph_strong_inr_inl]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h w haw hwB ↦ ?_,
      fun h w haw hwB ↦ ?_⟩
    · rcases w with r' | c'
      · exact h (Sum.inl r')
          (by simpa [PaperLib.Digraph.PatternDigraph.allEdges_adj] using haw)
          ((hB r').not.mpr hwB)
      · simp [PaperLib.Digraph.PatternDigraph.allEdges_adj] at haw
    · rcases w with r' | c'
      · exact h (Sum.inl r')
          (by simpa [PaperLib.Digraph.PatternDigraph.allEdges_adj] using haw)
          ((hB r').not.mp hwB)
      · simp [PaperLib.Digraph.PatternDigraph.allEdges_adj] at haw

private lemma mem_pairBipartiteGraph_colorStep_iterate_inl_iff {α β : Type*}
    (𝒜_ij : Matrix α β PatternEntry) (𝒜_ji : Matrix β α PatternEntry) (k : ℕ) (r : α) :
    Sum.inl r ∈ (pairBipartiteGraph 𝒜_ij 𝒜_ji).colorStep^[k] ∅ ↔
      Sum.inl r ∈ (bipartitePatternGraph 𝒜_ij).colorStep^[k] ∅ := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      PaperLib.Digraph.PatternDigraph.mem_colorStep_iff,
      PaperLib.Digraph.PatternDigraph.mem_colorStep_iff, ih r]
    exact or_congr_right
      (exists_congr fun v ↦ forces_pairBipartiteGraph_inl_iff 𝒜_ij 𝒜_ji ih v r)

/-- Membership of `Sum.inl r` in the derived set of `∅` in `pairBipartiteGraph 𝒜_ij 𝒜_ji`
depends only on `bipartitePatternGraph 𝒜_ij`. -/
theorem mem_pairBipartiteGraph_derivedSet_inl_iff {α β : Type*}
    (𝒜_ij : Matrix α β PatternEntry) (𝒜_ji : Matrix β α PatternEntry) (r : α) :
    Sum.inl r ∈ (pairBipartiteGraph 𝒜_ij 𝒜_ji).derivedSet ∅ ↔
      Sum.inl r ∈ (bipartitePatternGraph 𝒜_ij).derivedSet ∅ := by
  simp only [PaperLib.Digraph.PatternDigraph.derivedSet_def, Set.mem_iUnion,
    mem_pairBipartiteGraph_colorStep_iterate_inl_iff]

/-- A pattern matrix `𝒜_ij` has full row rank iff `Set.range Sum.inl` lies in the derived set
of `∅` in `pairBipartiteGraph 𝒜_ij 𝒜_ji`. -/
theorem hasPatternFullRowRank_iff_subset_pairBipartite_derivedSet
    {α β : Type*} [Fintype α] [Fintype β]
    (𝒜_ij : Matrix α β PatternEntry) (𝒜_ji : Matrix β α PatternEntry) :
    HasPatternFullRowRank 𝒜_ij ↔
      Set.range (Sum.inl : α → α ⊕ β) ⊆ (pairBipartiteGraph 𝒜_ij 𝒜_ji).derivedSet ∅ := by
  rw [hasPatternFullRowRank_iff_subset_bipartite_derivedSet 𝒜_ij]
  simp only [Set.range_subset_iff, mem_pairBipartiteGraph_derivedSet_inl_iff 𝒜_ij 𝒜_ji]

private lemma mem_rectPatternGraph_colorStep_iterate_iff {q p : ℕ}
    (𝒜 : Matrix (Fin q) (Fin p) PatternEntry) (k : ℕ) (u : Fin (max q p)) :
    u ∈ (rectPatternGraph 𝒜).colorStep^[k] ∅ ↔
      ∃ hu : u.1 < q, Sum.inl ⟨u.1, hu⟩ ∈ (bipartitePatternGraph 𝒜).colorStep^[k] ∅ := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    set R := (rectPatternGraph 𝒜).colorStep^[k] ∅
    set B := (bipartitePatternGraph 𝒜).colorStep^[k] ∅
    have ih_lt : ∀ (w : Fin (max q p)) (hw : w.1 < q), w ∈ R ↔ Sum.inl ⟨w.1, hw⟩ ∈ B :=
      fun w hw ↦ ⟨fun h ↦ let ⟨_, h'⟩ := (ih w).mp h; h', fun h ↦ (ih w).mpr ⟨hw, h⟩⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      PaperLib.Digraph.PatternDigraph.mem_colorStep_iff]
    constructor
    · rintro (huR | ⟨v, hf⟩)
      · obtain ⟨hu, huB⟩ := (ih u).mp huR
        exact ⟨hu, (bipartitePatternGraph 𝒜).subset_colorStep B huB⟩
      · obtain ⟨huR, hstrong, huniq⟩ := (PaperLib.Digraph.PatternDigraph.forces_iff).mp hf
        obtain ⟨hu, hv, hstar⟩ := (rectPatternGraph_strong_adj 𝒜 v u).mp hstrong
        refine ⟨hu, PaperLib.Digraph.PatternDigraph.mem_colorStep_iff.mpr
          (Or.inr ⟨Sum.inr ⟨v.1, hv⟩,
            (PaperLib.Digraph.PatternDigraph.forces_iff).mpr
              ⟨(ih_lt u hu).not.mp huR,
                (bipartitePatternGraph_strong_inr_inl 𝒜 ⟨v.1, hv⟩ ⟨u.1, hu⟩).mpr hstar,
                fun w haw hwB ↦ ?_⟩⟩)⟩
        rcases w with r' | c'
        · have hpat := (bipartitePatternGraph_allEdges_inr_inl 𝒜 ⟨v.1, hv⟩ r').mp haw
          let w' : Fin (max q p) := ⟨r'.1, lt_of_lt_of_le r'.isLt (le_max_left q p)⟩
          have haw' : (rectPatternGraph 𝒜).allEdges.Adj v w' := by
            rw [PaperLib.Digraph.PatternDigraph.allEdges_adj]
            cases h : 𝒜 r' ⟨v.1, hv⟩
            · exact absurd h hpat
            · exact Or.inl ((rectPatternGraph_strong_adj 𝒜 v w').mpr ⟨r'.isLt, hv, h⟩)
            · exact Or.inr ((rectPatternGraph_weak_adj 𝒜 v w').mpr ⟨r'.isLt, hv, h⟩)
          have hval : r'.1 = u.1 :=
            congrArg Fin.val (huniq w' haw' ((ih_lt w' r'.isLt).not.mpr hwB))
          exact congrArg Sum.inl (Fin.ext hval)
        · simp [PaperLib.Digraph.PatternDigraph.allEdges_adj] at haw
    · rintro ⟨hu, hu_step⟩
      rcases PaperLib.Digraph.PatternDigraph.mem_colorStep_iff.mp hu_step with huB | ⟨v, hf⟩
      · exact Or.inl ((ih_lt u hu).mpr huB)
      · obtain ⟨huB, hstrong, huniq⟩ := (PaperLib.Digraph.PatternDigraph.forces_iff).mp hf
        rcases v with r' | c
        · simp at hstrong
        · rw [bipartitePatternGraph_strong_inr_inl] at hstrong
          let v' : Fin (max q p) := ⟨c.1, lt_of_lt_of_le c.isLt (le_max_right q p)⟩
          refine Or.inr ⟨v', (PaperLib.Digraph.PatternDigraph.forces_iff).mpr
            ⟨(ih_lt u hu).not.mpr huB,
              (rectPatternGraph_strong_adj 𝒜 v' u).mpr ⟨hu, c.isLt, hstrong⟩,
              fun w haw hwR ↦ ?_⟩⟩
          have hpat : ∃ hw : w.1 < q, 𝒜 ⟨w.1, hw⟩ c ≠ .zero := by
            rw [PaperLib.Digraph.PatternDigraph.allEdges_adj] at haw
            rcases haw with hs | hw_adj
            · obtain ⟨hw, hv', hstar⟩ := (rectPatternGraph_strong_adj 𝒜 v' w).mp hs
              have hceq : (⟨v'.1, hv'⟩ : Fin p) = c := rfl
              rw [hceq] at hstar; exact ⟨hw, by simp [hstar]⟩
            · obtain ⟨hw, hv', hqmark⟩ := (rectPatternGraph_weak_adj 𝒜 v' w).mp hw_adj
              have hceq : (⟨v'.1, hv'⟩ : Fin p) = c := rfl
              rw [hceq] at hqmark; exact ⟨hw, by simp [hqmark]⟩
          obtain ⟨hw, hne⟩ := hpat
          have haw_bip := (bipartitePatternGraph_allEdges_inr_inl 𝒜 c ⟨w.1, hw⟩).mpr hne
          have heq : (⟨w.1, hw⟩ : Fin q) = ⟨u.1, hu⟩ :=
            Sum.inl.inj (huniq (Sum.inl ⟨w.1, hw⟩) haw_bip ((ih_lt w hw).not.mp hwR))
          exact Fin.ext (Fin.mk.inj heq)

/-- A rectangular `q × p` pattern matrix `𝒜` has full row rank iff the row vertices
`Set.range (Fin.castLE (le_max_left q p))` lie in the derived set of `∅` in
`rectPatternGraph 𝒜`. -/
theorem hasPatternFullRowRank_iff_subset_rectPatternGraph_derivedSet
    {q p : ℕ} (𝒜 : Matrix (Fin q) (Fin p) PatternEntry) :
    HasPatternFullRowRank 𝒜 ↔
      Set.range (Fin.castLE (le_max_left q p)) ⊆ (rectPatternGraph 𝒜).derivedSet ∅ := by
  rw [hasPatternFullRowRank_iff_subset_bipartite_derivedSet 𝒜, Set.range_subset_iff,
    Set.range_subset_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [PaperLib.Digraph.PatternDigraph.derivedSet_def, Set.mem_iUnion,
    mem_rectPatternGraph_colorStep_iterate_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, i.isLt, hk⟩, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩

end PaperLib.Matrix
