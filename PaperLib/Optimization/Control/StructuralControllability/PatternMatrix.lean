module

public import PaperLib.Optimization.Control.StructuralControllability.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Three-Valued Pattern Matrices, Pattern Digraphs, and Zero Forcing Sets

This module develops the combinatorial and linear-algebraic foundations of three-valued
`{0, *, ?}` pattern matrices, strong/weak pattern digraphs, and zero forcing sets, and bridges
them to `PaperLib.Optimization.Control.StructuralControllability.Basic`:

1. **Three-valued pattern entries, pattern classes, and full row rank**:
   `PaperLib.Matrix.PatternEntry` (`zero`, `star`, `qmark`), scalar admissibility
   `PaperLib.Matrix.PatternEntry.Permits`, `PaperLib.Matrix.zeroPatternMatrix`,
   `PaperLib.Matrix.patternClass`, and `PaperLib.Matrix.HasPatternFullRowRank` with real and
   complex left-multiplication injectivity criteria.
2. **Pattern digraphs, zero-forcing dynamics, and weighted zero forcing number**:
   `PaperLib.Digraph.PatternDigraph`, `allEdges`, `Forces`, `colorStep`, `derivedSet` with
   finite-step stabilization and closure induction, `IsZeroForcingSet`, and `zeroForcingNumber`.
3. **Graph representations of pattern matrices and structured-matrix bridge**:
   `PaperLib.Matrix.patternGraph`, `PaperLib.Matrix.bipartitePatternGraph`,
   `PaperLib.Matrix.pairBipartiteGraph`, `PaperLib.Matrix.rectPatternGraph`,
   `PaperLib.Matrix.loopFreePatternGraph`, and `PaperLib.Digraph.toPatternMatrix`.

## Main declarations

- `PaperLib.Matrix.PatternEntry`, `PaperLib.Matrix.PatternEntry.Permits`,
  `PaperLib.Matrix.zeroPatternMatrix`, `PaperLib.Matrix.patternClass`,
  `PaperLib.Matrix.patternClass_nonempty`, `PaperLib.Matrix.HasPatternFullRowRank`,
  `PaperLib.Matrix.rank_eq_card_iff_vecMul_eq_zero`,
  `PaperLib.Matrix.rank_eq_card_iff_complex_vecMul_eq_zero`,
  `PaperLib.Matrix.HasPatternFullRowRank.ne_zeroPatternMatrix`
- `PaperLib.Digraph.PatternDigraph`, `PaperLib.Digraph.PatternDigraph.allEdges`,
  `PaperLib.Digraph.PatternDigraph.Forces`, `PaperLib.Digraph.PatternDigraph.colorStep`,
  `PaperLib.Digraph.PatternDigraph.derivedSet`,
  `PaperLib.Digraph.PatternDigraph.colorStep_iterate_stabilizes`,
  `PaperLib.Digraph.PatternDigraph.colorStep_derivedSet`,
  `PaperLib.Digraph.PatternDigraph.not_forces_derivedSet`,
  `PaperLib.Digraph.PatternDigraph.derivedSet_subset_of_closed`,
  `PaperLib.Digraph.PatternDigraph.IsZeroForcingSet`,
  `PaperLib.Digraph.PatternDigraph.zeroForcingNumber`,
  `PaperLib.Digraph.PatternDigraph.exists_minimal_zfs`,
  `PaperLib.Digraph.PatternDigraph.zeroForcingNumber_eq_zero_iff_isZeroForcingSet_empty`
- `PaperLib.Matrix.patternGraph`, `PaperLib.Matrix.bipartitePatternGraph`,
  `PaperLib.Matrix.pairBipartiteGraph`, `PaperLib.Matrix.rectPatternGraph`,
  `PaperLib.Matrix.rectPatternGraph_eq_patternGraph`, `PaperLib.Matrix.loopFreePatternGraph`
- `PaperLib.Digraph.toPatternMatrix`,
  `PaperLib.Matrix.patternClass_toPatternMatrix_eq_structuredMatrices`,
  `PaperLib.Matrix.patternGraph_toPatternMatrix_strong`,
  `PaperLib.Matrix.patternGraph_toPatternMatrix_weak`

## References

- H. Mayeda and T. Yamada, *Strong Structural Controllability*, SIAM Journal on Control and
  Optimization 17 (1979), no. 1, 123–138, `doi:10.1137/0317010`.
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

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

/-- Entry of a three-valued `{0, *, ?}` pattern matrix. -/
inductive PatternEntry
  | zero
  | star
  | qmark
  deriving DecidableEq, Repr

/-- Whether a real scalar `x` is permitted by a pattern entry `p ∈ {0, *, ?}`. -/
@[expose] def PatternEntry.Permits : PatternEntry → ℝ → Prop
  | .zero, x => x = 0
  | .star, x => x ≠ 0
  | .qmark, _ => True

/-- A `.zero` pattern entry permits only `0`. -/
@[simp] theorem PatternEntry.permits_zero (x : ℝ) : PatternEntry.zero.Permits x ↔ x = 0 :=
  Iff.rfl

/-- A `.star` pattern entry permits any nonzero real scalar. -/
@[simp] theorem PatternEntry.permits_star (x : ℝ) : PatternEntry.star.Permits x ↔ x ≠ 0 :=
  Iff.rfl

/-- A `.qmark` pattern entry permits every real scalar. -/
@[simp] theorem PatternEntry.permits_qmark (x : ℝ) : PatternEntry.qmark.Permits x ↔ True :=
  Iff.rfl

/-- Every pattern entry permits at least one real scalar. -/
theorem PatternEntry.exists_permits (p : PatternEntry) : ∃ x : ℝ, p.Permits x := by
  cases p with
  | zero => exact ⟨0, rfl⟩
  | star => exact ⟨1, one_ne_zero⟩
  | qmark => exact ⟨0, trivial⟩

/-- The all-zero pattern matrix of size `α × β`. -/
def zeroPatternMatrix (α β : Type*) : Matrix α β PatternEntry := _root_.Matrix.of fun _ _ ↦ .zero

/-- Definitional unfolding of `PaperLib.Matrix.zeroPatternMatrix`. -/
theorem zeroPatternMatrix_def (α β : Type*) :
    zeroPatternMatrix α β = _root_.Matrix.of fun _ _ ↦ .zero := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.zeroPatternMatrix`. -/
@[simp] theorem zeroPatternMatrix_apply (α β : Type*) (i : α) (j : β) :
    zeroPatternMatrix α β i j = .zero := by rfl

/-- The pattern class `𝒫(𝒜)` of all real matrices conforming entrywise to `𝒜`. -/
def patternClass {α β : Type*} (𝒜 : Matrix α β PatternEntry) : Set (Matrix α β ℝ) :=
  {A | ∀ i j, (𝒜 i j).Permits (A i j)}

/-- Definitional unfolding of `PaperLib.Matrix.patternClass`. -/
theorem patternClass_def {α β : Type*} (𝒜 : Matrix α β PatternEntry) :
    patternClass 𝒜 = {A | ∀ i j, (𝒜 i j).Permits (A i j)} := by rfl

/-- Membership characterization for `PaperLib.Matrix.patternClass`. -/
theorem mem_patternClass_iff {α β : Type*}
    {𝒜 : Matrix α β PatternEntry} {A : Matrix α β ℝ} :
    A ∈ patternClass 𝒜 ↔ ∀ i j, (𝒜 i j).Permits (A i j) := Iff.rfl

/-- Every pattern class `𝒫(𝒜)` is nonempty. -/
theorem patternClass_nonempty {α β : Type*} (𝒜 : Matrix α β PatternEntry) :
    (patternClass 𝒜).Nonempty := by
  refine ⟨_root_.Matrix.of fun i j ↦ match 𝒜 i j with | .star => 1 | _ => 0, fun i j ↦ ?_⟩
  cases h : 𝒜 i j <;> simp [h]

/-- A pattern matrix `𝒜` has full row rank if every real matrix `A ∈ 𝒫(𝒜)` has rank equal to
the cardinality of its row index type. -/
def HasPatternFullRowRank {α β : Type*} [Fintype α] [Fintype β]
    (𝒜 : Matrix α β PatternEntry) : Prop :=
  ∀ A ∈ patternClass 𝒜, A.rank = Fintype.card α

/-- Definitional unfolding of `PaperLib.Matrix.HasPatternFullRowRank`. -/
theorem hasPatternFullRowRank_def {α β : Type*} [Fintype α] [Fintype β]
    (𝒜 : Matrix α β PatternEntry) :
    HasPatternFullRowRank 𝒜 = (∀ A ∈ patternClass 𝒜, A.rank = Fintype.card α) := by rfl

/-- Realization characterization of `PaperLib.Matrix.HasPatternFullRowRank`. -/
theorem hasPatternFullRowRank_iff {α β : Type*} [Fintype α] [Fintype β]
    {𝒜 : Matrix α β PatternEntry} :
    HasPatternFullRowRank 𝒜 ↔ ∀ A ∈ patternClass 𝒜, A.rank = Fintype.card α := Iff.rfl

/-- A real matrix `A` has full row rank if and only if left multiplication `v ↦ v ᵥ* A` is
injective. -/
theorem rank_eq_card_iff_vecMul_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) :
    A.rank = Fintype.card α ↔ ∀ v : α → ℝ, v ᵥ* A = 0 → v = 0 := by
  rw [← _root_.Matrix.rank_transpose]
  change Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) = Fintype.card α ↔ _
  have hker : LinearMap.ker Aᵀ.mulVecLin = ⊥ ↔ ∀ v : α → ℝ, v ᵥ* A = 0 → v = 0 := by
    rw [Submodule.eq_bot_iff]
    refine ⟨fun h v hv ↦ h v ?_, fun h v hv ↦ h v ?_⟩
    · rw [LinearMap.mem_ker, _root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVec_transpose]
      exact hv
    · rw [LinearMap.mem_ker, _root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVec_transpose] at hv
      exact hv
  have hrn := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  rw [← hker, ← Submodule.finrank_eq_zero (R := ℝ)]
  omega

/-- Over `ℂ`, left multiplication by `A.map (algebraMap ℝ ℂ)` is injective if and only if `A`
has full row rank over `ℝ`. -/
theorem rank_eq_card_iff_complex_vecMul_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) :
    A.rank = Fintype.card α ↔ ∀ v : α → ℂ, v ᵥ* A.map (algebraMap ℝ ℂ) = 0 → v = 0 := by
  rw [rank_eq_card_iff_vecMul_eq_zero]
  constructor
  · intro h v hv
    have hre : (fun i ↦ (v i).re) ᵥ* A = 0 := by
      ext j; simpa [_root_.Matrix.vecMul, dotProduct, Complex.re_sum] using
        congr_arg Complex.re (congr_fun hv j)
    have him : (fun i ↦ (v i).im) ᵥ* A = 0 := by
      ext j; simpa [_root_.Matrix.vecMul, dotProduct, Complex.im_sum] using
        congr_arg Complex.im (congr_fun hv j)
    ext i; exact Complex.ext (congr_fun (h _ hre) i) (congr_fun (h _ him) i)
  · intro h v hv
    have hvC : (fun i ↦ (v i : ℂ)) ᵥ* A.map (algebraMap ℝ ℂ) = 0 := by
      ext j
      have hcast : ((∑ i : α, v i * A i j : ℝ) : ℂ) = 0 := by exact_mod_cast congr_fun hv j
      simpa [_root_.Matrix.vecMul, dotProduct] using hcast
    ext i; exact Complex.ofReal_injective (congr_fun (h _ hvC) i)

/-- A full row rank pattern matrix on a nonempty row index type is not the all-zero pattern. -/
theorem HasPatternFullRowRank.ne_zeroPatternMatrix {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] {𝒜 : Matrix α β PatternEntry} (h : HasPatternFullRowRank 𝒜) :
    𝒜 ≠ zeroPatternMatrix α β := by
  intro hzero
  have hrank := h 0 (fun i j ↦ by rw [hzero]; simp)
  rw [_root_.Matrix.rank_zero] at hrank
  exact absurd hrank.symm (Nat.ne_of_gt Fintype.card_pos)

end PaperLib.Matrix

namespace PaperLib.Digraph

/-- A directed graph whose arc set is partitioned into disjoint strong (`E*`) and weak (`E?`)
directed graphs on `V`. -/
@[ext] structure PatternDigraph (V : Type*) where
  /-- Strong (solid) directed arcs. -/
  strong : Digraph V
  /-- Weak (dotted) directed arcs. -/
  weak : Digraph V
  /-- Disjointness of strong and weak arcs. -/
  disjoint : strong ⊓ weak = ⊥

namespace PatternDigraph

/-- Combined directed graph `E = E* ∪ E?` of a pattern digraph. -/
def allEdges {V : Type*} (G : PatternDigraph V) : Digraph V := G.strong ⊔ G.weak

/-- Definitional unfolding of `PaperLib.Digraph.PatternDigraph.allEdges`. -/
theorem allEdges_def {V : Type*} (G : PatternDigraph V) : G.allEdges = G.strong ⊔ G.weak := by rfl

/-- Adjacency characterization for `PaperLib.Digraph.PatternDigraph.allEdges`. -/
@[simp] theorem allEdges_adj {V : Type*} (G : PatternDigraph V) (u v : V) :
    G.allEdges.Adj u v ↔ G.strong.Adj u v ∨ G.weak.Adj u v := Iff.rfl

/-- Zero-forcing rule: vertex `v` forces vertex `u` relative to black set `B` if and only if
`u ∉ B`, `(v, u)` is a strong arc, and `u` is the unique out-neighbor of `v` in `G.allEdges`
outside `B`. -/
def Forces {V : Type*} (G : PatternDigraph V) (B : Set V) (v u : V) : Prop :=
  u ∉ B ∧ G.strong.Adj v u ∧ ∀ w, G.allEdges.Adj v w → w ∉ B → w = u

/-- Definitional unfolding of `PaperLib.Digraph.PatternDigraph.Forces`. -/
theorem forces_def {V : Type*} (G : PatternDigraph V) (B : Set V) (v u : V) :
    G.Forces B v u = (u ∉ B ∧ G.strong.Adj v u ∧ ∀ w, G.allEdges.Adj v w → w ∉ B → w = u) := by
  rfl

/-- Characterization of the forcing relation `PaperLib.Digraph.PatternDigraph.Forces`. -/
theorem forces_iff {V : Type*} {G : PatternDigraph V} {B : Set V} {v u : V} :
    G.Forces B v u ↔ u ∉ B ∧ G.strong.Adj v u ∧ ∀ w, G.allEdges.Adj v w → w ∉ B → w = u :=
  Iff.rfl

/-- One parallel step of the zero-forcing coloring process on `G`. -/
def colorStep {V : Type*} (G : PatternDigraph V) (B : Set V) : Set V :=
  B ∪ {u | ∃ v, G.Forces B v u}

/-- Definitional unfolding of `PaperLib.Digraph.PatternDigraph.colorStep`. -/
theorem colorStep_def {V : Type*} (G : PatternDigraph V) (B : Set V) :
    G.colorStep B = B ∪ {u | ∃ v, G.Forces B v u} := by rfl

/-- Membership characterization for `PaperLib.Digraph.PatternDigraph.colorStep`. -/
theorem mem_colorStep_iff {V : Type*} {G : PatternDigraph V} {B : Set V} {u : V} :
    u ∈ G.colorStep B ↔ u ∈ B ∨ ∃ v, G.Forces B v u := Iff.rfl

/-- Every set is contained in its image under one zero-forcing step. -/
theorem subset_colorStep {V : Type*} (G : PatternDigraph V) (B : Set V) :
    B ⊆ G.colorStep B := Set.subset_union_left

/-- One step of the zero-forcing coloring process is monotone. -/
theorem colorStep_mono {V : Type*} (G : PatternDigraph V) : Monotone G.colorStep := by
  intro B C hBC u hu
  rcases hu with hu | ⟨v, _, hstrong, huniq⟩
  · exact Or.inl (hBC hu)
  · by_cases huC : u ∈ C
    · exact Or.inl huC
    · exact Or.inr ⟨v, huC, hstrong, fun w hvw hwC ↦ huniq w hvw (fun hwB ↦ hwC (hBC hwB))⟩

/-- The derived set `𝒟(Z)` obtained by iterating `colorStep` over all `k : ℕ`. -/
def derivedSet {V : Type*} (G : PatternDigraph V) (Z : Set V) : Set V :=
  ⋃ k : ℕ, G.colorStep^[k] Z

/-- Definitional unfolding of `PaperLib.Digraph.PatternDigraph.derivedSet`. -/
theorem derivedSet_def {V : Type*} (G : PatternDigraph V) (Z : Set V) :
    G.derivedSet Z = ⋃ k : ℕ, G.colorStep^[k] Z := by rfl

/-- The initial set `Z` is contained in its derived set `G.derivedSet Z`. -/
theorem subset_derivedSet {V : Type*} (G : PatternDigraph V) (Z : Set V) :
    Z ⊆ G.derivedSet Z := Set.subset_iUnion_of_subset 0 (by simp)

/-- The iterates `G.colorStep^[k] Z` form a monotone sequence in `k`. -/
theorem colorStep_iterate_mono {V : Type*} (G : PatternDigraph V) (Z : Set V) :
    Monotone (fun k ↦ G.colorStep^[k] Z) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [Function.iterate_succ_apply']
  exact G.subset_colorStep _

/-- Taking the derived set is monotone in the initial set. -/
theorem derivedSet_mono {V : Type*} (G : PatternDigraph V) : Monotone G.derivedSet := by
  intro Z₁ Z₂ hZ
  refine Set.iUnion_mono fun k ↦ ?_
  induction k with
  | zero => simpa using hZ
  | succ k ih => simpa [Function.iterate_succ_apply'] using G.colorStep_mono ih

/-- On a finite vertex type, the coloring process stabilizes within `Fintype.card V` steps. -/
theorem colorStep_iterate_stabilizes {V : Type*} [Fintype V] (G : PatternDigraph V) (Z : Set V) :
    ∃ k ≤ Fintype.card V, G.colorStep (G.colorStep^[k] Z) = G.colorStep^[k] Z := by
  classical
  by_contra h
  push Not at h
  have hstrict : ∀ k ≤ Fintype.card V,
      (G.colorStep^[k] Z).toFinset.card < (G.colorStep^[k + 1] Z).toFinset.card := by
    intro k hk
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx
      rw [Set.mem_toFinset] at hx ⊢
      exact G.colorStep_iterate_mono Z (Nat.le_succ k) hx
    · intro heq
      apply h k hk
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Set.mem_toFinset, Function.iterate_succ_apply'] at hx
      exact hx.symm
  have hge : ∀ k ≤ Fintype.card V + 1, k ≤ (G.colorStep^[k] Z).toFinset.card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hstrict k (Nat.le_of_succ_le_succ hk)
      omega
  have hbig := hge (Fintype.card V + 1) le_rfl
  have hle : (G.colorStep^[Fintype.card V + 1] Z).toFinset.card ≤ Fintype.card V :=
    Finset.card_le_univ _
  omega

/-- On a finite vertex type, `G.derivedSet Z` is a fixed point of `G.colorStep`. -/
theorem colorStep_derivedSet {V : Type*} [Finite V] (G : PatternDigraph V) (Z : Set V) :
    G.colorStep (G.derivedSet Z) = G.derivedSet Z := by
  have := Fintype.ofFinite V
  obtain ⟨k, _, hfix⟩ := G.colorStep_iterate_stabilizes Z
  have heq : G.derivedSet Z = G.colorStep^[k] Z := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun m ↦ ?_)
      (Set.subset_iUnion_of_subset k subset_rfl)
    by_cases hmk : m ≤ k
    · exact G.colorStep_iterate_mono Z hmk
    · have hconst : ∀ d, G.colorStep^[k + d] Z = G.colorStep^[k] Z := by
        intro d; induction d with
        | zero => rfl
        | succ d ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hmk)
      rw [hconst d]
  rw [heq, hfix]

/-- On a finite vertex type, no vertex forces any vertex outside `G.derivedSet Z`. -/
theorem not_forces_derivedSet {V : Type*} [Finite V] (G : PatternDigraph V) (Z : Set V)
    (v u : V) : ¬ G.Forces (G.derivedSet Z) v u := by
  intro hf
  have hu : u ∈ G.colorStep (G.derivedSet Z) := Or.inr ⟨v, hf⟩
  rw [G.colorStep_derivedSet] at hu
  exact hf.1 hu

/-- Induction principle along the coloring process: any superset of `Z` closed under `G.Forces`
contains `G.derivedSet Z`. -/
theorem derivedSet_subset_of_closed {V : Type*} {G : PatternDigraph V} {Z S : Set V}
    (hZS : Z ⊆ S) (hclosed : ∀ B : Set V, B ⊆ S → ∀ v u, G.Forces B v u → u ∈ S) :
    G.derivedSet Z ⊆ S := by
  refine Set.iUnion_subset fun k ↦ ?_
  induction k with
  | zero => simpa using hZS
  | succ k ih =>
    intro u hu
    rw [Function.iterate_succ_apply'] at hu
    rcases hu with hu | ⟨v, hf⟩
    · exact ih hu
    · exact hclosed _ ih v u hf

/-- A subset `Z ⊆ V` is a zero forcing set of `G` if and only if `G.derivedSet Z = Set.univ`. -/
def IsZeroForcingSet {V : Type*} (G : PatternDigraph V) (Z : Set V) : Prop :=
  G.derivedSet Z = Set.univ

/-- Definitional unfolding of `PaperLib.Digraph.PatternDigraph.IsZeroForcingSet`. -/
theorem isZeroForcingSet_def {V : Type*} (G : PatternDigraph V) (Z : Set V) :
    G.IsZeroForcingSet Z = (G.derivedSet Z = Set.univ) := by rfl

/-- Characterization of `PaperLib.Digraph.PatternDigraph.IsZeroForcingSet`. -/
@[simp] theorem isZeroForcingSet_iff {V : Type*} {G : PatternDigraph V} {Z : Set V} :
    G.IsZeroForcingSet Z ↔ G.derivedSet Z = Set.univ := Iff.rfl

/-- `Set.univ` is always a zero forcing set. -/
theorem isZeroForcingSet_univ {V : Type*} (G : PatternDigraph V) :
    G.IsZeroForcingSet Set.univ := Set.eq_univ_of_univ_subset (G.subset_derivedSet Set.univ)

/-- Supersets of zero forcing sets are zero forcing sets. -/
theorem IsZeroForcingSet.mono {V : Type*} {G : PatternDigraph V} {Z₁ Z₂ : Set V}
    (hsub : Z₁ ⊆ Z₂) (h1 : G.IsZeroForcingSet Z₁) : G.IsZeroForcingSet Z₂ := by
  rw [isZeroForcingSet_iff] at h1 ⊢
  exact Set.eq_univ_of_univ_subset (h1 ▸ G.derivedSet_mono hsub)

/-- The weighted zero forcing number `𝒵(G)` of a pattern digraph `G` with finite vertex weights
`Fintype.card (V i)`. -/
noncomputable def zeroForcingNumber {I : Type*} (G : PatternDigraph I) (V : I → Type*)
    [∀ i, Fintype (V i)] : ℕ :=
  sInf {k : ℕ | ∃ Z : Finset I, G.IsZeroForcingSet (Z : Set I) ∧
    (∑ i ∈ Z, Fintype.card (V i)) = k}

/-- Definitional unfolding of `PaperLib.Digraph.PatternDigraph.zeroForcingNumber`. -/
theorem zeroForcingNumber_def {I : Type*} (G : PatternDigraph I) (V : I → Type*)
    [∀ i, Fintype (V i)] :
    G.zeroForcingNumber V = sInf {k : ℕ | ∃ Z : Finset I, G.IsZeroForcingSet (Z : Set I) ∧
      (∑ i ∈ Z, Fintype.card (V i)) = k} := by rfl

/-- On a finite index type, there exists a finite zero forcing set attaining
`G.zeroForcingNumber V`. -/
theorem exists_minimal_zfs {I : Type*} [Finite I] (G : PatternDigraph I) (V : I → Type*)
    [∀ i, Fintype (V i)] :
    ∃ Z : Finset I, G.IsZeroForcingSet (Z : Set I) ∧
      (∑ i ∈ Z, Fintype.card (V i)) = G.zeroForcingNumber V := by
  have := Fintype.ofFinite I
  have hne : {k : ℕ | ∃ Z : Finset I, G.IsZeroForcingSet (Z : Set I) ∧
      (∑ i ∈ Z, Fintype.card (V i)) = k}.Nonempty :=
    ⟨∑ i : I, Fintype.card (V i), Finset.univ, by simpa using G.isZeroForcingSet_univ, rfl⟩
  exact Nat.sInf_mem hne

/-- Upper bound on `G.zeroForcingNumber V` from any finite zero forcing set. -/
theorem zeroForcingNumber_le_of_isZeroForcingSet {I : Type*} {G : PatternDigraph I}
    {V : I → Type*} [∀ i, Fintype (V i)] {Z : Finset I} (hZ : G.IsZeroForcingSet (Z : Set I)) :
    G.zeroForcingNumber V ≤ ∑ i ∈ Z, Fintype.card (V i) :=
  Nat.sInf_le ⟨Z, hZ, rfl⟩

/-- For nonempty vertex weight types `V i`, `G.zeroForcingNumber V = 0` if and only if `∅` is a
zero forcing set of `G`. -/
theorem zeroForcingNumber_eq_zero_iff_isZeroForcingSet_empty {I : Type*} [Finite I]
    {G : PatternDigraph I} {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] :
    G.zeroForcingNumber V = 0 ↔ G.IsZeroForcingSet ∅ := by
  constructor
  · intro hz
    obtain ⟨Z, hZ_zfs, hZ_sum⟩ := G.exists_minimal_zfs V
    rw [hz] at hZ_sum
    have hZ_empty : Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hpos : 0 < Fintype.card (V i) := Fintype.card_pos
      have hle : Fintype.card (V i) ≤ ∑ j ∈ Z, Fintype.card (V j) :=
        Finset.single_le_sum (f := fun j ↦ Fintype.card (V j)) (fun _ _ ↦ Nat.zero_le _) hi
      omega
    simpa [hZ_empty] using hZ_zfs
  · intro hemp
    have hle : G.zeroForcingNumber V ≤ ∑ i ∈ (∅ : Finset I), Fintype.card (V i) :=
      G.zeroForcingNumber_le_of_isZeroForcingSet (by simpa using hemp)
    simpa using hle

end PatternDigraph

end PaperLib.Digraph

namespace PaperLib.Matrix

/-- Associated pattern digraph `G(𝒜)` of a square pattern matrix `𝒜`: arc `(j, i)` is strong
if and only if `𝒜 i j = .star`, and weak if and only if `𝒜 i j = .qmark`. -/
def patternGraph {V : Type*} (𝒜 : Matrix V V PatternEntry) :
    PaperLib.Digraph.PatternDigraph V where
  strong := ⟨fun j i ↦ 𝒜 i j = .star⟩
  weak := ⟨fun j i ↦ 𝒜 i j = .qmark⟩
  disjoint := by
    ext j i
    simp only [_root_.Digraph.inf_adj, _root_.Digraph.bot_adj, iff_false, not_and]
    intro h1 h2; rw [h1] at h2; exact PatternEntry.noConfusion h2

/-- Strong adjacency characterization for `PaperLib.Matrix.patternGraph`. -/
@[simp] theorem patternGraph_strong_adj {V : Type*} (𝒜 : Matrix V V PatternEntry) (j i : V) :
    (patternGraph 𝒜).strong.Adj j i ↔ 𝒜 i j = .star := Iff.rfl

/-- Weak adjacency characterization for `PaperLib.Matrix.patternGraph`. -/
@[simp] theorem patternGraph_weak_adj {V : Type*} (𝒜 : Matrix V V PatternEntry) (j i : V) :
    (patternGraph 𝒜).weak.Adj j i ↔ 𝒜 i j = .qmark := Iff.rfl

/-- Combined adjacency characterization for `PaperLib.Matrix.patternGraph`. -/
theorem patternGraph_allEdges_adj {V : Type*} (𝒜 : Matrix V V PatternEntry) (j i : V) :
    (patternGraph 𝒜).allEdges.Adj j i ↔ 𝒜 i j ≠ .zero := by
  cases h : 𝒜 i j <;> simp [PaperLib.Digraph.PatternDigraph.allEdges_adj, h]

/-- Bipartite pattern digraph `G_b(𝒜)` of an `α × β` pattern matrix `𝒜` on `α ⊕ β`, with arcs
from column vertices `Sum.inr c` to row vertices `Sum.inl r`. -/
def bipartitePatternGraph {α β : Type*} (𝒜 : Matrix α β PatternEntry) :
    PaperLib.Digraph.PatternDigraph (α ⊕ β) where
  strong := ⟨fun u v ↦ match u, v with
    | Sum.inr c, Sum.inl r => 𝒜 r c = .star
    | _, _ => False⟩
  weak := ⟨fun u v ↦ match u, v with
    | Sum.inr c, Sum.inl r => 𝒜 r c = .qmark
    | _, _ => False⟩
  disjoint := by
    ext u v
    cases u <;> cases v <;>
      simp only [_root_.Digraph.inf_adj, _root_.Digraph.bot_adj, iff_false, not_and]
    · exact False.elim
    · exact False.elim
    · intro h1 h2; rw [h1] at h2; exact PatternEntry.noConfusion h2
    · exact False.elim

/-- Strong arc characterization from `Sum.inr c` to `Sum.inl r` in `bipartitePatternGraph`. -/
@[simp] theorem bipartitePatternGraph_strong_inr_inl {α β : Type*}
    (𝒜 : Matrix α β PatternEntry) (c : β) (r : α) :
    (bipartitePatternGraph 𝒜).strong.Adj (Sum.inr c) (Sum.inl r) ↔ 𝒜 r c = .star := Iff.rfl

/-- Weak arc characterization from `Sum.inr c` to `Sum.inl r` in `bipartitePatternGraph`. -/
@[simp] theorem bipartitePatternGraph_weak_inr_inl {α β : Type*}
    (𝒜 : Matrix α β PatternEntry) (c : β) (r : α) :
    (bipartitePatternGraph 𝒜).weak.Adj (Sum.inr c) (Sum.inl r) ↔ 𝒜 r c = .qmark := Iff.rfl

/-- Combined arc characterization from `Sum.inr c` to `Sum.inl r` in `bipartitePatternGraph`. -/
theorem bipartitePatternGraph_allEdges_inr_inl {α β : Type*}
    (𝒜 : Matrix α β PatternEntry) (c : β) (r : α) :
    (bipartitePatternGraph 𝒜).allEdges.Adj (Sum.inr c) (Sum.inl r) ↔ 𝒜 r c ≠ .zero := by
  cases h : 𝒜 r c <;> simp [PaperLib.Digraph.PatternDigraph.allEdges_adj, h]

/-- Row vertices have no outgoing strong arcs in `PaperLib.Matrix.bipartitePatternGraph`. -/
@[simp] theorem bipartitePatternGraph_strong_inl {α β : Type*}
    (𝒜 : Matrix α β PatternEntry) (r : α) (v : α ⊕ β) :
    ¬ (bipartitePatternGraph 𝒜).strong.Adj (Sum.inl r) v := by cases v <;> exact id

/-- Column vertices have no strong arcs between them in `PaperLib.Matrix.bipartitePatternGraph`.
-/
@[simp] theorem bipartitePatternGraph_strong_inr_inr {α β : Type*}
    (𝒜 : Matrix α β PatternEntry) (c₁ c₂ : β) :
    ¬ (bipartitePatternGraph 𝒜).strong.Adj (Sum.inr c₁) (Sum.inr c₂) := id

/-- Row vertices have no outgoing weak arcs in `PaperLib.Matrix.bipartitePatternGraph`. -/
@[simp] theorem bipartitePatternGraph_weak_inl {α β : Type*}
    (𝒜 : Matrix α β PatternEntry) (r : α) (v : α ⊕ β) :
    ¬ (bipartitePatternGraph 𝒜).weak.Adj (Sum.inl r) v := by cases v <;> exact id

/-- Column vertices have no weak arcs between them in `PaperLib.Matrix.bipartitePatternGraph`. -/
@[simp] theorem bipartitePatternGraph_weak_inr_inr {α β : Type*}
    (𝒜 : Matrix α β PatternEntry) (c₁ c₂ : β) :
    ¬ (bipartitePatternGraph 𝒜).weak.Adj (Sum.inr c₁) (Sum.inr c₂) := id

/-- Pair bipartite digraph `G_{i,j}` on `α ⊕ β` combining `𝒜_ij` (`β → α`) and `𝒜_ji` (`α → β`).
-/
def pairBipartiteGraph {α β : Type*}
    (𝒜_ij : Matrix α β PatternEntry) (𝒜_ji : Matrix β α PatternEntry) :
    PaperLib.Digraph.PatternDigraph (α ⊕ β) where
  strong := ⟨fun u v ↦ match u, v with
    | Sum.inr c, Sum.inl r => 𝒜_ij r c = .star
    | Sum.inl r, Sum.inr c => 𝒜_ji c r = .star
    | _, _ => False⟩
  weak := ⟨fun u v ↦ match u, v with
    | Sum.inr c, Sum.inl r => 𝒜_ij r c = .qmark
    | Sum.inl r, Sum.inr c => 𝒜_ji c r = .qmark
    | _, _ => False⟩
  disjoint := by
    ext u v
    cases u <;> cases v <;>
      simp only [_root_.Digraph.inf_adj, _root_.Digraph.bot_adj, iff_false, not_and]
    · exact False.elim
    · intro h1 h2; rw [h1] at h2; exact PatternEntry.noConfusion h2
    · intro h1 h2; rw [h1] at h2; exact PatternEntry.noConfusion h2
    · exact False.elim

/-- Strong arc characterization from `Sum.inr c` to `Sum.inl r` in `pairBipartiteGraph`. -/
@[simp] theorem pairBipartiteGraph_strong_inr_inl {α β : Type*}
    (𝒜_ij : Matrix α β PatternEntry) (𝒜_ji : Matrix β α PatternEntry) (c : β) (r : α) :
    (pairBipartiteGraph 𝒜_ij 𝒜_ji).strong.Adj (Sum.inr c) (Sum.inl r) ↔ 𝒜_ij r c = .star :=
  Iff.rfl

/-- Weak arc characterization from `Sum.inr c` to `Sum.inl r` in `pairBipartiteGraph`. -/
@[simp] theorem pairBipartiteGraph_weak_inr_inl {α β : Type*}
    (𝒜_ij : Matrix α β PatternEntry) (𝒜_ji : Matrix β α PatternEntry) (c : β) (r : α) :
    (pairBipartiteGraph 𝒜_ij 𝒜_ji).weak.Adj (Sum.inr c) (Sum.inl r) ↔ 𝒜_ij r c = .qmark :=
  Iff.rfl

/-- Strong arc characterization from `Sum.inl r` to `Sum.inr c` in `pairBipartiteGraph`. -/
@[simp] theorem pairBipartiteGraph_strong_inl_inr {α β : Type*}
    (𝒜_ij : Matrix α β PatternEntry) (𝒜_ji : Matrix β α PatternEntry) (r : α) (c : β) :
    (pairBipartiteGraph 𝒜_ij 𝒜_ji).strong.Adj (Sum.inl r) (Sum.inr c) ↔ 𝒜_ji c r = .star :=
  Iff.rfl

/-- Weak arc characterization from `Sum.inl r` to `Sum.inr c` in `pairBipartiteGraph`. -/
@[simp] theorem pairBipartiteGraph_weak_inl_inr {α β : Type*}
    (𝒜_ij : Matrix α β PatternEntry) (𝒜_ji : Matrix β α PatternEntry) (r : α) (c : β) :
    (pairBipartiteGraph 𝒜_ij 𝒜_ji).weak.Adj (Sum.inl r) (Sum.inr c) ↔ 𝒜_ji c r = .qmark :=
  Iff.rfl

/-- Left-part vertices have no strong arcs between them in `PaperLib.Matrix.pairBipartiteGraph`.
-/
@[simp] theorem pairBipartiteGraph_strong_inl_inl {α β : Type*}
    (𝒜_ij : Matrix α β PatternEntry) (𝒜_ji : Matrix β α PatternEntry) (r₁ r₂ : α) :
    ¬ (pairBipartiteGraph 𝒜_ij 𝒜_ji).strong.Adj (Sum.inl r₁) (Sum.inl r₂) := id

/-- Right-part vertices have no strong arcs between them in `PaperLib.Matrix.pairBipartiteGraph`.
-/
@[simp] theorem pairBipartiteGraph_strong_inr_inr {α β : Type*}
    (𝒜_ij : Matrix α β PatternEntry) (𝒜_ji : Matrix β α PatternEntry) (c₁ c₂ : β) :
    ¬ (pairBipartiteGraph 𝒜_ij 𝒜_ji).strong.Adj (Sum.inr c₁) (Sum.inr c₂) := id

/-- Left-part vertices have no weak arcs between them in `PaperLib.Matrix.pairBipartiteGraph`. -/
@[simp] theorem pairBipartiteGraph_weak_inl_inl {α β : Type*}
    (𝒜_ij : Matrix α β PatternEntry) (𝒜_ji : Matrix β α PatternEntry) (r₁ r₂ : α) :
    ¬ (pairBipartiteGraph 𝒜_ij 𝒜_ji).weak.Adj (Sum.inl r₁) (Sum.inl r₂) := id

/-- Right-part vertices have no weak arcs between them in `PaperLib.Matrix.pairBipartiteGraph`.
-/
@[simp] theorem pairBipartiteGraph_weak_inr_inr {α β : Type*}
    (𝒜_ij : Matrix α β PatternEntry) (𝒜_ji : Matrix β α PatternEntry) (c₁ c₂ : β) :
    ¬ (pairBipartiteGraph 𝒜_ij 𝒜_ji).weak.Adj (Sum.inr c₁) (Sum.inr c₂) := id

/-- Pattern digraph of a rectangular `q × p` pattern matrix `𝒜` on `Fin (max q p)`, mapping
column `j < p` via `⟨j, lt_of_lt_of_le j.isLt (le_max_right q p)⟩` and row `i < q` via
`⟨i, lt_of_lt_of_le i.isLt (le_max_left q p)⟩` to `𝒜 i j`. -/
def rectPatternGraph {q p : ℕ} (𝒜 : Matrix (Fin q) (Fin p) PatternEntry) :
    PaperLib.Digraph.PatternDigraph (Fin (max q p)) where
  strong := ⟨fun u v ↦ ∃ (i : Fin q) (j : Fin p),
    u = ⟨j, lt_of_lt_of_le j.isLt (le_max_right q p)⟩ ∧
    v = ⟨i, lt_of_lt_of_le i.isLt (le_max_left q p)⟩ ∧ 𝒜 i j = .star⟩
  weak := ⟨fun u v ↦ ∃ (i : Fin q) (j : Fin p),
    u = ⟨j, lt_of_lt_of_le j.isLt (le_max_right q p)⟩ ∧
    v = ⟨i, lt_of_lt_of_le i.isLt (le_max_left q p)⟩ ∧ 𝒜 i j = .qmark⟩
  disjoint := by
    ext u v
    simp only [_root_.Digraph.inf_adj, _root_.Digraph.bot_adj, iff_false, not_and]
    rintro ⟨i, j, rfl, rfl, h1⟩ ⟨i', j', hu, hv, h2⟩
    obtain rfl : i = i' := Fin.ext (Fin.mk.inj hv)
    obtain rfl : j = j' := Fin.ext (Fin.mk.inj hu)
    rw [h1] at h2
    exact PatternEntry.noConfusion h2

/-- Strong adjacency characterization for `PaperLib.Matrix.rectPatternGraph`. -/
@[simp] theorem rectPatternGraph_strong_adj {q p : ℕ}
    (𝒜 : Matrix (Fin q) (Fin p) PatternEntry) (u v : Fin (max q p)) :
    (rectPatternGraph 𝒜).strong.Adj u v ↔
      ∃ (hi : v.1 < q) (hj : u.1 < p), 𝒜 ⟨v.1, hi⟩ ⟨u.1, hj⟩ = .star := by
  refine ⟨?_, fun ⟨hi, hj, h⟩ ↦ ⟨⟨v.1, hi⟩, ⟨u.1, hj⟩, rfl, rfl, h⟩⟩
  rintro ⟨i, j, rfl, rfl, h⟩
  exact ⟨i.isLt, j.isLt, h⟩

/-- Weak adjacency characterization for `PaperLib.Matrix.rectPatternGraph`. -/
@[simp] theorem rectPatternGraph_weak_adj {q p : ℕ}
    (𝒜 : Matrix (Fin q) (Fin p) PatternEntry) (u v : Fin (max q p)) :
    (rectPatternGraph 𝒜).weak.Adj u v ↔
      ∃ (hi : v.1 < q) (hj : u.1 < p), 𝒜 ⟨v.1, hi⟩ ⟨u.1, hj⟩ = .qmark := by
  refine ⟨?_, fun ⟨hi, hj, h⟩ ↦ ⟨⟨v.1, hi⟩, ⟨u.1, hj⟩, rfl, rfl, h⟩⟩
  rintro ⟨i, j, rfl, rfl, h⟩
  exact ⟨i.isLt, j.isLt, h⟩

private theorem patternDigraph_heq_of_card_eq {n m : ℕ} (h : n = m)
    (G₁ : PaperLib.Digraph.PatternDigraph (Fin n))
    (G₂ : PaperLib.Digraph.PatternDigraph (Fin m))
    (hs : ∀ j i : Fin n, G₁.strong.Adj j i ↔ G₂.strong.Adj (j.cast h) (i.cast h))
    (hw : ∀ j i : Fin n, G₁.weak.Adj j i ↔ G₂.weak.Adj (j.cast h) (i.cast h)) :
    G₁ ≍ G₂ := by
  subst h
  refine heq_of_eq ?_
  ext j i
  · exact hs j i
  · exact hw j i

/-- For a square `n × n` pattern matrix, `rectPatternGraph 𝒜` is heterogeneously equal to
`patternGraph 𝒜`. -/
theorem rectPatternGraph_eq_patternGraph {n : ℕ} (𝒜 : Matrix (Fin n) (Fin n) PatternEntry) :
    rectPatternGraph 𝒜 ≍ patternGraph 𝒜 := by
  refine patternDigraph_heq_of_card_eq (max_self n) _ _ ?_ ?_ <;> intro j i
  · simp only [rectPatternGraph_strong_adj, patternGraph_strong_adj]
    refine ⟨fun ⟨hi, hj, h⟩ ↦ ?_, fun h ↦
      ⟨(i.cast (max_self n)).isLt, (j.cast (max_self n)).isLt, h⟩⟩
    rwa [show (⟨i.1, hi⟩ : Fin n) = i.cast (max_self n) from rfl,
      show (⟨j.1, hj⟩ : Fin n) = j.cast (max_self n) from rfl] at h
  · simp only [rectPatternGraph_weak_adj, patternGraph_weak_adj]
    refine ⟨fun ⟨hi, hj, h⟩ ↦ ?_, fun h ↦
      ⟨(i.cast (max_self n)).isLt, (j.cast (max_self n)).isLt, h⟩⟩
    rwa [show (⟨i.1, hi⟩ : Fin n) = i.cast (max_self n) from rfl,
      show (⟨j.1, hj⟩ : Fin n) = j.cast (max_self n) from rfl] at h

/-- Loop-free pattern digraph `G_Lf(𝒜)` obtained from `G(𝒜)` by deleting all self-loops. -/
def loopFreePatternGraph {I : Type*} (𝒜 : Matrix I I PatternEntry) :
    PaperLib.Digraph.PatternDigraph I where
  strong := ⟨fun j i ↦ i ≠ j ∧ 𝒜 i j = .star⟩
  weak := ⟨fun j i ↦ i ≠ j ∧ 𝒜 i j = .qmark⟩
  disjoint := by
    ext j i
    simp only [_root_.Digraph.inf_adj, _root_.Digraph.bot_adj, iff_false]
    intro h; have h1 : 𝒜 i j = .star := h.1.2; have h2 : 𝒜 i j = .qmark := h.2.2
    rw [h1] at h2; exact PatternEntry.noConfusion h2

/-- Strong adjacency characterization for `PaperLib.Matrix.loopFreePatternGraph`. -/
@[simp] theorem loopFreePatternGraph_strong_adj {I : Type*}
    (𝒜 : Matrix I I PatternEntry) (j i : I) :
    (loopFreePatternGraph 𝒜).strong.Adj j i ↔ i ≠ j ∧ 𝒜 i j = .star := Iff.rfl

/-- Weak adjacency characterization for `PaperLib.Matrix.loopFreePatternGraph`. -/
@[simp] theorem loopFreePatternGraph_weak_adj {I : Type*}
    (𝒜 : Matrix I I PatternEntry) (j i : I) :
    (loopFreePatternGraph 𝒜).weak.Adj j i ↔ i ≠ j ∧ 𝒜 i j = .qmark := Iff.rfl

/-- Combined adjacency characterization for `PaperLib.Matrix.loopFreePatternGraph`. -/
theorem loopFreePatternGraph_allEdges_adj {I : Type*}
    (𝒜 : Matrix I I PatternEntry) (j i : I) :
    (loopFreePatternGraph 𝒜).allEdges.Adj j i ↔ i ≠ j ∧ 𝒜 i j ≠ .zero := by
  rw [PaperLib.Digraph.PatternDigraph.allEdges_adj, loopFreePatternGraph_strong_adj,
    loopFreePatternGraph_weak_adj]
  cases 𝒜 i j <;> simp

end PaperLib.Matrix

namespace PaperLib.Digraph

/-- The `{0, *}` pattern matrix of a digraph `D`, with `(i, j)`-entry `*` when `D.Adj j i` and
`0` otherwise. -/
def toPatternMatrix {V : Type*} (D : Digraph V) [DecidableRel D.Adj] :
    Matrix V V PaperLib.Matrix.PatternEntry :=
  _root_.Matrix.of fun i j ↦ if D.Adj j i then .star else .zero

/-- Definitional unfolding of `PaperLib.Digraph.toPatternMatrix`. -/
theorem toPatternMatrix_def {V : Type*} (D : Digraph V) [DecidableRel D.Adj] :
    toPatternMatrix D = _root_.Matrix.of fun i j ↦ if D.Adj j i then .star else .zero := by rfl

/-- Entrywise evaluation of `PaperLib.Digraph.toPatternMatrix`. -/
@[simp] theorem toPatternMatrix_apply {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    (i j : V) : toPatternMatrix D i j = if D.Adj j i then .star else .zero := by rfl

end PaperLib.Digraph

namespace PaperLib.Matrix

/-- The pattern class of `PaperLib.Digraph.toPatternMatrix D` coincides with
`PaperLib.Digraph.structuredMatrices D ℝ`. -/
theorem patternClass_toPatternMatrix_eq_structuredMatrices {V : Type*}
    (D : Digraph V) [DecidableRel D.Adj] :
    patternClass (PaperLib.Digraph.toPatternMatrix D) =
      PaperLib.Digraph.structuredMatrices D ℝ := by
  ext A
  simp only [mem_patternClass_iff, PaperLib.Digraph.mem_structuredMatrices_iff,
    PaperLib.Digraph.toPatternMatrix_apply]
  refine forall₂_congr fun i j ↦ ?_
  split_ifs with h <;> simp [h]

/-- The strong digraph of `patternGraph (PaperLib.Digraph.toPatternMatrix D)` is `D`. -/
@[simp] theorem patternGraph_toPatternMatrix_strong {V : Type*}
    (D : Digraph V) [DecidableRel D.Adj] :
    (patternGraph (PaperLib.Digraph.toPatternMatrix D)).strong = D := by
  ext j i
  simp only [patternGraph_strong_adj, PaperLib.Digraph.toPatternMatrix_apply]
  split_ifs with h <;> simp [h]

/-- The weak digraph of `patternGraph (PaperLib.Digraph.toPatternMatrix D)` is empty (`⊥`). -/
@[simp] theorem patternGraph_toPatternMatrix_weak {V : Type*}
    (D : Digraph V) [DecidableRel D.Adj] :
    (patternGraph (PaperLib.Digraph.toPatternMatrix D)).weak = ⊥ := by
  ext j i
  simp only [patternGraph_weak_adj, _root_.Digraph.bot_adj, PaperLib.Digraph.toPatternMatrix_apply]
  split_ifs <;> simp

end PaperLib.Matrix
