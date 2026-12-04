/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Card
public import PaperLib.Order.Chain.LexicographicLabeling

/-!
# The Chain Descent Order on Maximal Chains of a Bounded Poset

This module develops the chain descent order on maximal chains of a bounded partially ordered set
equipped with a chain-edge labeling or edge labeling, under standard Lean axioms.

## Main definitions

- `Order.DifferByPolygon`: maximal chains `m` and `m'` differing by replacing a saturated interval
  subchain `c` of length at least `2` from `x` to `z` with a two-step saturated chain `[x, y', z]`
  (`y' ∉ c`).
- `Order.PolygonMove`, `Order.EdgeLabeling.PolygonMove`: polygon moves from `m` to `m'` replacing
  an ascending subchain `c` with a non-ascending two-step chain `[x, y', z]`.
- `Order.ChainDescentLE`, `Order.ChainDescentLT`, `Order.ChainDescentCovBy`,
  `Order.chainDescentPartialOrder`, `Order.ChainDescentPoset`, and their `Order.EdgeLabeling`
  counterparts: the chain descent preorder, strict relation, covering relation, and bundled poset
  carrier for CL-labelings.
- `Order.IsPolygonComplete`, `Order.EdgeLabeling.IsPolygonComplete`, `Order.IsPolygonStrong`:
  polygon completeness and polygon strongness for chain-edge and edge labelings.
- `Order.ChainEdgeLabeling.inversionIndices`, `Order.EdgeLabeling.inversionIndices`,
  `Order.IsInversionRanked`, `Order.EdgeLabeling.IsInversionRanked`: inversion index sets along
  labeled chains and inversion-ranked labelings.

## Main results

- `Order.DifferByPolygon.ne`: maximal chains differing by a polygon are distinct.
- `Order.EdgeLabeling.polygonMove_iff_labelSeq`: unrooted characterization of polygon moves for
  edge labelings.
- `Order.IsInversionRanked.isPolygonComplete`,
  `Order.EdgeLabeling.IsInversionRanked.isPolygonComplete`: every inversion-ranked labeling is
  polygon complete.
- `Order.IsCLLabeling.lexLabelLt_of_polygonMove`, `Order.IsCLLabeling.chainDescentLE_antisymm`:
  strict lexicographic increase along polygon moves and antisymmetry of the chain descent order for
  CL-labelings.
- `Order.witness_bool2_chainDescentOrder`: concrete positive witness on the diamond lattice
  `Finset (Fin 2)` equipped with `bool2StandardEdgeLabeling`.

## References

- Anders Björner and Michelle L. Wachs, *On Lexicographically Shellable Posets*, Trans. Amer.
  Math. Soc. 277 (1983), 323–341, doi:10.1090/s0002-9947-1983-0690055-6.
- Michelle L. Wachs, *Poset topology: Tools and applications*, Geometric Combinatorics, IAS/Park
  City Math. Ser. 13, Amer. Math. Soc., 2007, doi:10.1090/pcms/013/09.
- Dmitry Kozlov, *Combinatorial Algebraic Topology*, Algorithms Comput. Math. 21, Springer, 2007,
  doi:10.1007/978-3-540-71962-5.
- Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Univ. Press, 2012,
  ISBN 978-1-107-60262-5.
-/

public section

namespace Order

private lemma isSaturatedChain_triple {P : Type*} [PartialOrder P] {x y z : P}
    (hxy : x ⋖ y) (hyz : y ⋖ z) : IsSaturatedChain x z [x, y, z] :=
  isSaturatedChain_cons_cons.mpr ⟨hxy, isSaturatedChain_cons_cons.mpr
    ⟨hyz, isSaturatedChain_singleton.mpr rfl⟩⟩

/-! ### Differing by a Polygon -/

section DifferByPolygon

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- Two maximal chains `m` and `m'` in a bounded poset `P` differ by a polygon if `m` is obtained
from `m'` by replacing a two-step interval `[x, y', z]` (`x ⋖ y' ⋖ z`) with a saturated chain `c`
from `x` to `z` of length at least `2` not containing `y'`. -/
@[expose] def DifferByPolygon (m m' : List P) : Prop :=
  IsMaximalChain m ∧ IsMaximalChain m' ∧
  ∃ (x z y' : P) (r c u : List P),
    IsSaturatedChain (⊥ : P) x r ∧
    IsSaturatedChain x z c ∧
    2 ≤ saturatedChainLength c ∧
    x ⋖ y' ∧ y' ⋖ z ∧ y' ∉ c ∧
    IsSaturatedChain z (⊤ : P) u ∧
    m = saturatedChainConcat (saturatedChainConcat r c) u ∧
    m' = saturatedChainConcat (saturatedChainConcat r [x, y', z]) u

/-- Definitional unfolding of `DifferByPolygon`. -/
theorem differByPolygon_def (m m' : List P) :
    DifferByPolygon m m' ↔
      IsMaximalChain m ∧ IsMaximalChain m' ∧
      ∃ (x z y' : P) (r c u : List P),
        IsSaturatedChain (⊥ : P) x r ∧
        IsSaturatedChain x z c ∧
        2 ≤ saturatedChainLength c ∧
        x ⋖ y' ∧ y' ⋖ z ∧ y' ∉ c ∧
        IsSaturatedChain z (⊤ : P) u ∧
        m = saturatedChainConcat (saturatedChainConcat r c) u ∧
        m' = saturatedChainConcat (saturatedChainConcat r [x, y', z]) u :=
  Iff.rfl

/-- Characterization of `DifferByPolygon` with implicit chain arguments. -/
theorem differByPolygon_iff {m m' : List P} :
    DifferByPolygon m m' ↔
      IsMaximalChain m ∧ IsMaximalChain m' ∧
      ∃ (x z y' : P) (r c u : List P),
        IsSaturatedChain (⊥ : P) x r ∧
        IsSaturatedChain x z c ∧
        2 ≤ saturatedChainLength c ∧
        x ⋖ y' ∧ y' ⋖ z ∧ y' ∉ c ∧
        IsSaturatedChain z (⊤ : P) u ∧
        m = saturatedChainConcat (saturatedChainConcat r c) u ∧
        m' = saturatedChainConcat (saturatedChainConcat r [x, y', z]) u :=
  Iff.rfl

/-- The left chain in `DifferByPolygon m m'` is a maximal chain. -/
theorem DifferByPolygon.isMaximalChain_left {m m' : List P} (h : DifferByPolygon m m') :
    IsMaximalChain m :=
  h.1

/-- The right chain in `DifferByPolygon m m'` is a maximal chain. -/
theorem DifferByPolygon.isMaximalChain_right {m m' : List P} (h : DifferByPolygon m m') :
    IsMaximalChain m' :=
  h.2.1

omit [BoundedOrder P] in
private lemma mem_saturatedChainConcat_iff {a b d : P} {c₁ c₂ : List P}
    (h₁ : IsSaturatedChain a b c₁) (h₂ : IsSaturatedChain b d c₂) {w : P} :
    w ∈ saturatedChainConcat c₁ c₂ ↔ w ∈ c₁ ∨ w ∈ c₂ := by
  cases c₂ with
  | nil => exact (h₂.ne_nil rfl).elim
  | cons u us =>
    obtain rfl : u = b := Option.some.inj h₂.2.1
    simp only [saturatedChainConcat_cons_right, List.mem_append, List.mem_cons]
    constructor
    · rintro (hw | hw)
      · exact Or.inl hw
      · exact Or.inr (Or.inr hw)
    · rintro (hw | rfl | hw)
      · exact Or.inl hw
      · exact Or.inl (List.mem_of_getLast? h₁.2.2)
      · exact Or.inr hw

/-- Two maximal chains differing by a polygon are distinct. -/
theorem DifferByPolygon.ne {m m' : List P} (h : DifferByPolygon m m') : m ≠ m' := by
  obtain ⟨_, _, x, z, y', r, c, u, hr, hc, _, hxy', hy'z, hy'c, hu, rfl, rfl⟩ := h
  intro heq
  have hxyz : IsSaturatedChain x z [x, y', z] := isSaturatedChain_triple hxy' hy'z
  have hmem_right : y' ∈ saturatedChainConcat (saturatedChainConcat r [x, y', z]) u := by
    rw [mem_saturatedChainConcat_iff (hr.concat hxyz) hu,
      mem_saturatedChainConcat_iff hr hxyz]
    exact Or.inl (Or.inr (by simp))
  rw [← heq, mem_saturatedChainConcat_iff (hr.concat hc) hu,
    mem_saturatedChainConcat_iff hr hc] at hmem_right
  rcases hmem_right with (hy'r | hy'c') | hy'u
  · exact hxy'.lt.not_ge (hr.mem_Icc y' hy'r).2
  · exact hy'c hy'c'
  · exact hy'z.lt.not_ge (hu.mem_Icc y' hy'u).1

end DifferByPolygon

/-! ### Polygon Moves -/

section PolygonMove

variable {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]

/-- A maximal chain `m` moves to `m'` by a polygon move with respect to a chain-edge labeling
`lam` if `m` and `m'` differ by a polygon `(x, z, y', r, c, u)` where the rooted label sequence
along `c` is ascending while that along `[x, y', z]` is not ascending. -/
@[expose] def PolygonMove (lam : ChainEdgeLabeling P Λ) (m m' : List P) : Prop :=
  IsMaximalChain m ∧ IsMaximalChain m' ∧
  ∃ (x z y' : P) (r c u : List P),
    IsSaturatedChain (⊥ : P) x r ∧
    IsSaturatedChain x z c ∧
    2 ≤ saturatedChainLength c ∧
    x ⋖ y' ∧ y' ⋖ z ∧ y' ∉ c ∧
    IsSaturatedChain z (⊤ : P) u ∧
    m = saturatedChainConcat (saturatedChainConcat r c) u ∧
    m' = saturatedChainConcat (saturatedChainConcat r [x, y', z]) u ∧
    IsAscendingLabels (lam.rootedLabelSeq r c) ∧
    ¬ IsAscendingLabels (lam.rootedLabelSeq r [x, y', z])

/-- Definitional unfolding of `PolygonMove`. -/
theorem polygonMove_def (lam : ChainEdgeLabeling P Λ) (m m' : List P) :
    PolygonMove lam m m' ↔
      IsMaximalChain m ∧ IsMaximalChain m' ∧
      ∃ (x z y' : P) (r c u : List P),
        IsSaturatedChain (⊥ : P) x r ∧
        IsSaturatedChain x z c ∧
        2 ≤ saturatedChainLength c ∧
        x ⋖ y' ∧ y' ⋖ z ∧ y' ∉ c ∧
        IsSaturatedChain z (⊤ : P) u ∧
        m = saturatedChainConcat (saturatedChainConcat r c) u ∧
        m' = saturatedChainConcat (saturatedChainConcat r [x, y', z]) u ∧
        IsAscendingLabels (lam.rootedLabelSeq r c) ∧
        ¬ IsAscendingLabels (lam.rootedLabelSeq r [x, y', z]) :=
  Iff.rfl

/-- Characterization of `PolygonMove` with implicit arguments. -/
theorem polygonMove_iff {lam : ChainEdgeLabeling P Λ} {m m' : List P} :
    PolygonMove lam m m' ↔
      IsMaximalChain m ∧ IsMaximalChain m' ∧
      ∃ (x z y' : P) (r c u : List P),
        IsSaturatedChain (⊥ : P) x r ∧
        IsSaturatedChain x z c ∧
        2 ≤ saturatedChainLength c ∧
        x ⋖ y' ∧ y' ⋖ z ∧ y' ∉ c ∧
        IsSaturatedChain z (⊤ : P) u ∧
        m = saturatedChainConcat (saturatedChainConcat r c) u ∧
        m' = saturatedChainConcat (saturatedChainConcat r [x, y', z]) u ∧
        IsAscendingLabels (lam.rootedLabelSeq r c) ∧
        ¬ IsAscendingLabels (lam.rootedLabelSeq r [x, y', z]) :=
  Iff.rfl

/-- Every polygon move connects two maximal chains differing by a polygon. -/
theorem PolygonMove.differByPolygon {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : PolygonMove lam m m') : DifferByPolygon m m' := by
  obtain ⟨hm, hm', x, z, y', r, c, u, hr, hc, hlen, hxy', hy'z, hy'c, hu, rfl, rfl, _, _⟩ := h
  exact ⟨hm, hm', x, z, y', r, c, u, hr, hc, hlen, hxy', hy'z, hy'c, hu, rfl, rfl⟩

/-- The source chain of a polygon move is maximal. -/
theorem PolygonMove.isMaximalChain_left {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : PolygonMove lam m m') : IsMaximalChain m :=
  h.1

/-- The target chain of a polygon move is maximal. -/
theorem PolygonMove.isMaximalChain_right {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : PolygonMove lam m m') : IsMaximalChain m' :=
  h.2.1

/-- The source and target chains of a polygon move are distinct. -/
theorem PolygonMove.ne {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : PolygonMove lam m m') : m ≠ m' :=
  h.differByPolygon.ne

/-- Polygon moves for an edge labeling `lam`, induced via `lam.toChainEdgeLabeling`. -/
@[expose] def EdgeLabeling.PolygonMove (lam : EdgeLabeling P Λ) (m m' : List P) : Prop :=
  Order.PolygonMove lam.toChainEdgeLabeling m m'

/-- Definitional unfolding of `EdgeLabeling.PolygonMove`. -/
theorem EdgeLabeling.polygonMove_def (lam : EdgeLabeling P Λ) (m m' : List P) :
    lam.PolygonMove m m' ↔ Order.PolygonMove lam.toChainEdgeLabeling m m' :=
  Iff.rfl

/-- Characterization of `EdgeLabeling.PolygonMove` via `toChainEdgeLabeling`. -/
@[simp]
theorem EdgeLabeling.polygonMove_iff {lam : EdgeLabeling P Λ} {m m' : List P} :
    lam.PolygonMove m m' ↔ Order.PolygonMove lam.toChainEdgeLabeling m m' :=
  Iff.rfl

/-- Unrooted characterization of `EdgeLabeling.PolygonMove` in terms of `lam.labelSeq`. -/
theorem EdgeLabeling.polygonMove_iff_labelSeq {lam : EdgeLabeling P Λ} {m m' : List P} :
    lam.PolygonMove m m' ↔
      IsMaximalChain m ∧ IsMaximalChain m' ∧
      ∃ (x z y' : P) (r c u : List P),
        IsSaturatedChain (⊥ : P) x r ∧
        IsSaturatedChain x z c ∧
        2 ≤ saturatedChainLength c ∧
        x ⋖ y' ∧ y' ⋖ z ∧ y' ∉ c ∧
        IsSaturatedChain z (⊤ : P) u ∧
        m = saturatedChainConcat (saturatedChainConcat r c) u ∧
        m' = saturatedChainConcat (saturatedChainConcat r [x, y', z]) u ∧
        IsAscendingLabels (lam.labelSeq c) ∧
        ¬ IsAscendingLabels (lam.labelSeq [x, y', z]) := by
  rw [EdgeLabeling.polygonMove_iff, Order.polygonMove_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists₅_congr fun x z y' r c ↦ exists_congr fun u ↦
    and_congr_right fun hr ↦ and_congr_right fun hc ↦
    and_congr_right fun _ ↦ and_congr_right fun hxy' ↦
    and_congr_right fun hy'z ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [lam.toChainEdgeLabeling_rootedLabelSeq hr hc,
    lam.toChainEdgeLabeling_rootedLabelSeq hr (isSaturatedChain_triple hxy' hy'z)]

end PolygonMove

/-! ### Chain Descent Order Relations -/

section ChainDescentRelations

variable {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]

/-- The chain descent preorder `ChainDescentLE lam m m'` on maximal chains of `P`, defined as the
reflexive-transitive closure of `PolygonMove lam` restricted to maximal chains. -/
@[expose] def ChainDescentLE (lam : ChainEdgeLabeling P Λ) (m m' : List P) : Prop :=
  IsMaximalChain m ∧ IsMaximalChain m' ∧ Relation.ReflTransGen (PolygonMove lam) m m'

/-- Definitional unfolding of `ChainDescentLE`. -/
theorem chainDescentLE_def (lam : ChainEdgeLabeling P Λ) (m m' : List P) :
    ChainDescentLE lam m m' ↔
      IsMaximalChain m ∧ IsMaximalChain m' ∧ Relation.ReflTransGen (PolygonMove lam) m m' :=
  Iff.rfl

/-- Characterization of `ChainDescentLE` with implicit arguments. -/
theorem chainDescentLE_iff {lam : ChainEdgeLabeling P Λ} {m m' : List P} :
    ChainDescentLE lam m m' ↔
      IsMaximalChain m ∧ IsMaximalChain m' ∧ Relation.ReflTransGen (PolygonMove lam) m m' :=
  Iff.rfl

/-- The left chain in `ChainDescentLE lam m m'` is a maximal chain. -/
theorem ChainDescentLE.isMaximalChain_left {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : ChainDescentLE lam m m') : IsMaximalChain m :=
  h.1

/-- The right chain in `ChainDescentLE lam m m'` is a maximal chain. -/
theorem ChainDescentLE.isMaximalChain_right {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : ChainDescentLE lam m m') : IsMaximalChain m' :=
  h.2.1

/-- Reflexivity of `ChainDescentLE` on maximal chains. -/
theorem ChainDescentLE.refl {lam : ChainEdgeLabeling P Λ} {m : List P} (hm : IsMaximalChain m) :
    ChainDescentLE lam m m :=
  ⟨hm, hm, Relation.ReflTransGen.refl⟩

/-- Transitivity of `ChainDescentLE`. -/
theorem ChainDescentLE.trans {lam : ChainEdgeLabeling P Λ} {m₁ m₂ m₃ : List P}
    (h₁₂ : ChainDescentLE lam m₁ m₂) (h₂₃ : ChainDescentLE lam m₂ m₃) :
    ChainDescentLE lam m₁ m₃ :=
  ⟨h₁₂.1, h₂₃.2.1, h₁₂.2.2.trans h₂₃.2.2⟩

/-- Every polygon move induces a `ChainDescentLE` relation. -/
theorem ChainDescentLE.of_polygonMove {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : PolygonMove lam m m') : ChainDescentLE lam m m' :=
  ⟨h.isMaximalChain_left, h.isMaximalChain_right, Relation.ReflTransGen.single h⟩

/-- The strict chain descent relation `ChainDescentLT lam m m'`. -/
@[expose] def ChainDescentLT (lam : ChainEdgeLabeling P Λ) (m m' : List P) : Prop :=
  ChainDescentLE lam m m' ∧ m ≠ m'

/-- Definitional unfolding of `ChainDescentLT`. -/
theorem chainDescentLT_def (lam : ChainEdgeLabeling P Λ) (m m' : List P) :
    ChainDescentLT lam m m' ↔ ChainDescentLE lam m m' ∧ m ≠ m' :=
  Iff.rfl

/-- Characterization of `ChainDescentLT` with implicit arguments. -/
theorem chainDescentLT_iff {lam : ChainEdgeLabeling P Λ} {m m' : List P} :
    ChainDescentLT lam m m' ↔ ChainDescentLE lam m m' ∧ m ≠ m' :=
  Iff.rfl

/-- Weakening `ChainDescentLT` to `ChainDescentLE`. -/
theorem ChainDescentLT.chainDescentLE {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : ChainDescentLT lam m m') : ChainDescentLE lam m m' :=
  h.1

/-- Chains related by `ChainDescentLT` are distinct. -/
theorem ChainDescentLT.ne {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : ChainDescentLT lam m m') : m ≠ m' :=
  h.2

/-- The left chain in `ChainDescentLT lam m m'` is maximal. -/
theorem ChainDescentLT.isMaximalChain_left {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : ChainDescentLT lam m m') : IsMaximalChain m :=
  h.1.1

/-- The right chain in `ChainDescentLT lam m m'` is maximal. -/
theorem ChainDescentLT.isMaximalChain_right {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : ChainDescentLT lam m m') : IsMaximalChain m' :=
  h.1.2.1

/-- Every polygon move induces a strict chain descent relation `ChainDescentLT`. -/
theorem ChainDescentLT.of_polygonMove {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : PolygonMove lam m m') : ChainDescentLT lam m m' :=
  ⟨ChainDescentLE.of_polygonMove h, h.ne⟩

/-- The covering relation `ChainDescentCovBy lam m m'` in the chain descent order. -/
@[expose] def ChainDescentCovBy (lam : ChainEdgeLabeling P Λ) (m m' : List P) : Prop :=
  ChainDescentLT lam m m' ∧
    ∀ m'' : List P, ChainDescentLT lam m m'' → ¬ ChainDescentLT lam m'' m'

/-- Definitional unfolding of `ChainDescentCovBy`. -/
theorem chainDescentCovBy_def (lam : ChainEdgeLabeling P Λ) (m m' : List P) :
    ChainDescentCovBy lam m m' ↔
      ChainDescentLT lam m m' ∧
        ∀ m'' : List P, ChainDescentLT lam m m'' → ¬ ChainDescentLT lam m'' m' :=
  Iff.rfl

/-- Characterization of `ChainDescentCovBy` with implicit arguments. -/
theorem chainDescentCovBy_iff {lam : ChainEdgeLabeling P Λ} {m m' : List P} :
    ChainDescentCovBy lam m m' ↔
      ChainDescentLT lam m m' ∧
        ∀ m'' : List P, ChainDescentLT lam m m'' → ¬ ChainDescentLT lam m'' m' :=
  Iff.rfl

/-- Every covering relation in the chain descent order is strict. -/
theorem ChainDescentCovBy.chainDescentLT {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : ChainDescentCovBy lam m m') : ChainDescentLT lam m m' :=
  h.1

/-- Every covering relation in the chain descent order induces `ChainDescentLE`. -/
theorem ChainDescentCovBy.chainDescentLE {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : ChainDescentCovBy lam m m') : ChainDescentLE lam m m' :=
  h.1.1

/-- The lower chain in `ChainDescentCovBy lam m m'` is maximal. -/
theorem ChainDescentCovBy.isMaximalChain_left {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : ChainDescentCovBy lam m m') : IsMaximalChain m :=
  h.1.1.1

/-- The upper chain in `ChainDescentCovBy lam m m'` is maximal. -/
theorem ChainDescentCovBy.isMaximalChain_right {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : ChainDescentCovBy lam m m') : IsMaximalChain m' :=
  h.1.1.2.1

/-- Chains related by `ChainDescentCovBy` are distinct. -/
theorem ChainDescentCovBy.ne {lam : ChainEdgeLabeling P Λ} {m m' : List P}
    (h : ChainDescentCovBy lam m m') : m ≠ m' :=
  h.1.2

/-- The chain descent preorder induced by an edge labeling `lam`. -/
@[expose] def EdgeLabeling.ChainDescentLE (lam : EdgeLabeling P Λ) (m m' : List P) : Prop :=
  Order.ChainDescentLE lam.toChainEdgeLabeling m m'

/-- Definitional unfolding of `EdgeLabeling.ChainDescentLE`. -/
theorem EdgeLabeling.chainDescentLE_def (lam : EdgeLabeling P Λ) (m m' : List P) :
    lam.ChainDescentLE m m' ↔ Order.ChainDescentLE lam.toChainEdgeLabeling m m' :=
  Iff.rfl

/-- Characterization of `EdgeLabeling.ChainDescentLE` via `toChainEdgeLabeling`. -/
@[simp]
theorem EdgeLabeling.chainDescentLE_iff {lam : EdgeLabeling P Λ} {m m' : List P} :
    lam.ChainDescentLE m m' ↔ Order.ChainDescentLE lam.toChainEdgeLabeling m m' :=
  Iff.rfl

/-- Reflexivity of `EdgeLabeling.ChainDescentLE` on maximal chains. -/
theorem EdgeLabeling.ChainDescentLE.refl {lam : EdgeLabeling P Λ} {m : List P}
    (hm : IsMaximalChain m) : lam.ChainDescentLE m m :=
  Order.ChainDescentLE.refl hm

/-- Transitivity of `EdgeLabeling.ChainDescentLE`. -/
theorem EdgeLabeling.ChainDescentLE.trans {lam : EdgeLabeling P Λ} {m₁ m₂ m₃ : List P}
    (h₁₂ : lam.ChainDescentLE m₁ m₂) (h₂₃ : lam.ChainDescentLE m₂ m₃) :
    lam.ChainDescentLE m₁ m₃ :=
  Order.ChainDescentLE.trans h₁₂ h₂₃

/-- Every edge-labeling polygon move induces `EdgeLabeling.ChainDescentLE`. -/
theorem EdgeLabeling.ChainDescentLE.of_polygonMove {lam : EdgeLabeling P Λ} {m m' : List P}
    (h : lam.PolygonMove m m') : lam.ChainDescentLE m m' :=
  Order.ChainDescentLE.of_polygonMove h

/-- The strict chain descent relation induced by an edge labeling `lam`. -/
@[expose] def EdgeLabeling.ChainDescentLT (lam : EdgeLabeling P Λ) (m m' : List P) : Prop :=
  Order.ChainDescentLT lam.toChainEdgeLabeling m m'

/-- Definitional unfolding of `EdgeLabeling.ChainDescentLT`. -/
theorem EdgeLabeling.chainDescentLT_def (lam : EdgeLabeling P Λ) (m m' : List P) :
    lam.ChainDescentLT m m' ↔ Order.ChainDescentLT lam.toChainEdgeLabeling m m' :=
  Iff.rfl

/-- Characterization of `EdgeLabeling.ChainDescentLT` via `toChainEdgeLabeling`. -/
@[simp]
theorem EdgeLabeling.chainDescentLT_iff {lam : EdgeLabeling P Λ} {m m' : List P} :
    lam.ChainDescentLT m m' ↔ Order.ChainDescentLT lam.toChainEdgeLabeling m m' :=
  Iff.rfl

/-- Every edge-labeling polygon move induces `EdgeLabeling.ChainDescentLT`. -/
theorem EdgeLabeling.ChainDescentLT.of_polygonMove {lam : EdgeLabeling P Λ} {m m' : List P}
    (h : lam.PolygonMove m m') : lam.ChainDescentLT m m' :=
  Order.ChainDescentLT.of_polygonMove h

/-- Weakening `EdgeLabeling.ChainDescentLT` to `EdgeLabeling.ChainDescentLE`. -/
theorem EdgeLabeling.ChainDescentLT.chainDescentLE {lam : EdgeLabeling P Λ} {m m' : List P}
    (h : lam.ChainDescentLT m m') : lam.ChainDescentLE m m' :=
  h.1

/-- The chain descent covering relation induced by an edge labeling `lam`. -/
@[expose] def EdgeLabeling.ChainDescentCovBy (lam : EdgeLabeling P Λ) (m m' : List P) : Prop :=
  Order.ChainDescentCovBy lam.toChainEdgeLabeling m m'

/-- Definitional unfolding of `EdgeLabeling.ChainDescentCovBy`. -/
theorem EdgeLabeling.chainDescentCovBy_def (lam : EdgeLabeling P Λ) (m m' : List P) :
    lam.ChainDescentCovBy m m' ↔ Order.ChainDescentCovBy lam.toChainEdgeLabeling m m' :=
  Iff.rfl

/-- Characterization of `EdgeLabeling.ChainDescentCovBy` via `toChainEdgeLabeling`. -/
@[simp]
theorem EdgeLabeling.chainDescentCovBy_iff {lam : EdgeLabeling P Λ} {m m' : List P} :
    lam.ChainDescentCovBy m m' ↔ Order.ChainDescentCovBy lam.toChainEdgeLabeling m m' :=
  Iff.rfl

/-- Every covering relation for an edge labeling is strict. -/
theorem EdgeLabeling.ChainDescentCovBy.chainDescentLT {lam : EdgeLabeling P Λ} {m m' : List P}
    (h : lam.ChainDescentCovBy m m') : lam.ChainDescentLT m m' :=
  h.1

/-- Every covering relation for an edge labeling induces `EdgeLabeling.ChainDescentLE`. -/
theorem EdgeLabeling.ChainDescentCovBy.chainDescentLE {lam : EdgeLabeling P Λ} {m m' : List P}
    (h : lam.ChainDescentCovBy m m') : lam.ChainDescentLE m m' :=
  h.1.1

end ChainDescentRelations

/-! ### Polygon Completeness and Polygon Strongness -/

section CompletenessAndStrongness

/-- A chain-edge labeling `lam` is polygon complete if every polygon move `PolygonMove lam m m'`
is a covering relation `ChainDescentCovBy lam m m'` in the chain descent order. -/
@[expose] def IsPolygonComplete {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : ChainEdgeLabeling P Λ) : Prop :=
  ∀ ⦃m m' : List P⦄, PolygonMove lam m m' → ChainDescentCovBy lam m m'

/-- Definitional unfolding of `IsPolygonComplete`. -/
theorem isPolygonComplete_def {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    (lam : ChainEdgeLabeling P Λ) :
    IsPolygonComplete lam ↔ ∀ ⦃m m' : List P⦄, PolygonMove lam m m' → ChainDescentCovBy lam m m' :=
  Iff.rfl

/-- Characterization of `IsPolygonComplete` with implicit labeling argument. -/
theorem isPolygonComplete_iff {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]
    {lam : ChainEdgeLabeling P Λ} :
    IsPolygonComplete lam ↔ ∀ ⦃m m' : List P⦄, PolygonMove lam m m' → ChainDescentCovBy lam m m' :=
  Iff.rfl

/-- An edge labeling `lam` is polygon complete if `lam.toChainEdgeLabeling` is polygon
complete. -/
@[expose] def EdgeLabeling.IsPolygonComplete {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [PartialOrder Λ] (lam : EdgeLabeling P Λ) : Prop :=
  Order.IsPolygonComplete lam.toChainEdgeLabeling

/-- Definitional unfolding of `EdgeLabeling.IsPolygonComplete`. -/
theorem EdgeLabeling.isPolygonComplete_def {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [PartialOrder Λ] (lam : EdgeLabeling P Λ) :
    lam.IsPolygonComplete ↔ Order.IsPolygonComplete lam.toChainEdgeLabeling :=
  Iff.rfl

/-- Characterization of `EdgeLabeling.IsPolygonComplete` via `toChainEdgeLabeling`. -/
@[simp]
theorem EdgeLabeling.isPolygonComplete_iff {P Λ : Type*} [PartialOrder P] [BoundedOrder P]
    [PartialOrder Λ] {lam : EdgeLabeling P Λ} :
    lam.IsPolygonComplete ↔ Order.IsPolygonComplete lam.toChainEdgeLabeling :=
  Iff.rfl

/-- An edge labeling `lam` is polygon strong if whenever `x ⋖ y ⋖ z` has a descent at `y` and `c`
is an ascending saturated chain from `x` to `z` containing `y'` with `y' ⋖ z`, the label of
`(y, z)` is strictly smaller than the label of `(y', z)`. -/
@[expose] def IsPolygonStrong {P Λ : Type*} [PartialOrder P] [PartialOrder Λ]
    (lam : EdgeLabeling P Λ) : Prop :=
  ∀ ⦃x y y' z : P⦄ ⦃c : List P⦄ (hxy : x ⋖ y) (hyz : y ⋖ z) (hy'z : y' ⋖ z),
    ¬ (lam ⟨(x, y), hxy⟩ ≤ lam ⟨(y, z), hyz⟩) →
    IsSaturatedChain x z c →
    IsAscendingLabels (lam.labelSeq c) →
    y' ∈ c →
    lam ⟨(y, z), hyz⟩ < lam ⟨(y', z), hy'z⟩

/-- Definitional unfolding of `IsPolygonStrong`. -/
theorem isPolygonStrong_def {P Λ : Type*} [PartialOrder P] [PartialOrder Λ]
    (lam : EdgeLabeling P Λ) :
    IsPolygonStrong lam ↔
      ∀ ⦃x y y' z : P⦄ ⦃c : List P⦄ (hxy : x ⋖ y) (hyz : y ⋖ z) (hy'z : y' ⋖ z),
        ¬ (lam ⟨(x, y), hxy⟩ ≤ lam ⟨(y, z), hyz⟩) →
        IsSaturatedChain x z c →
        IsAscendingLabels (lam.labelSeq c) →
        y' ∈ c →
        lam ⟨(y, z), hyz⟩ < lam ⟨(y', z), hy'z⟩ :=
  Iff.rfl

/-- Characterization of `IsPolygonStrong` with implicit labeling argument. -/
theorem isPolygonStrong_iff {P Λ : Type*} [PartialOrder P] [PartialOrder Λ]
    {lam : EdgeLabeling P Λ} :
    IsPolygonStrong lam ↔
      ∀ ⦃x y y' z : P⦄ ⦃c : List P⦄ (hxy : x ⋖ y) (hyz : y ⋖ z) (hy'z : y' ⋖ z),
        ¬ (lam ⟨(x, y), hxy⟩ ≤ lam ⟨(y, z), hyz⟩) →
        IsSaturatedChain x z c →
        IsAscendingLabels (lam.labelSeq c) →
        y' ∈ c →
        lam ⟨(y, z), hyz⟩ < lam ⟨(y', z), hy'z⟩ :=
  Iff.rfl

end CompletenessAndStrongness

/-! ### Inversion Indices and Inversion-Ranked Labelings -/

section InversionRanked

variable {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]

/-- The set of inversion index pairs `(i, j)` (`i < j`) of the label sequence `lam.labelSeq m`,
consisting of pairs where `(lam.labelSeq m)[i] ≤ (lam.labelSeq m)[j]` fails. -/
@[expose] def ChainEdgeLabeling.inversionIndices (lam : ChainEdgeLabeling P Λ)
    (m : List P) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.1 < p.2 ∧
    ∃ (h₁ : p.1 < (lam.labelSeq m).length) (h₂ : p.2 < (lam.labelSeq m).length),
      ¬ ((lam.labelSeq m)[p.1] ≤ (lam.labelSeq m)[p.2])}

/-- Definitional unfolding of `ChainEdgeLabeling.inversionIndices`. -/
theorem ChainEdgeLabeling.inversionIndices_def (lam : ChainEdgeLabeling P Λ) (m : List P) :
    lam.inversionIndices m =
      {p : ℕ × ℕ | p.1 < p.2 ∧
        ∃ (h₁ : p.1 < (lam.labelSeq m).length) (h₂ : p.2 < (lam.labelSeq m).length),
          ¬ ((lam.labelSeq m)[p.1] ≤ (lam.labelSeq m)[p.2])} :=
  rfl

/-- Membership characterization for `ChainEdgeLabeling.inversionIndices`. -/
theorem ChainEdgeLabeling.mem_inversionIndices_iff (lam : ChainEdgeLabeling P Λ)
    (m : List P) (p : ℕ × ℕ) :
    p ∈ lam.inversionIndices m ↔
      p.1 < p.2 ∧
      ∃ (h₁ : p.1 < (lam.labelSeq m).length) (h₂ : p.2 < (lam.labelSeq m).length),
        ¬ ((lam.labelSeq m)[p.1] ≤ (lam.labelSeq m)[p.2]) :=
  Iff.rfl

/-- The inversion index set of a chain `m` under an edge labeling `lam`, induced via
`lam.toChainEdgeLabeling`. -/
@[expose] def EdgeLabeling.inversionIndices (lam : EdgeLabeling P Λ) (m : List P) :
    Set (ℕ × ℕ) :=
  lam.toChainEdgeLabeling.inversionIndices m

/-- Definitional unfolding of `EdgeLabeling.inversionIndices`. -/
@[simp]
theorem EdgeLabeling.inversionIndices_def (lam : EdgeLabeling P Λ) (m : List P) :
    lam.inversionIndices m = lam.toChainEdgeLabeling.inversionIndices m :=
  rfl

/-- Membership characterization for `EdgeLabeling.inversionIndices` on a bottom-rooted chain. -/
theorem EdgeLabeling.mem_inversionIndices_iff (lam : EdgeLabeling P Λ)
    {b : P} {m : List P} (hm : IsSaturatedChain (⊥ : P) b m) (p : ℕ × ℕ) :
    p ∈ lam.inversionIndices m ↔
      p.1 < p.2 ∧
      ∃ (h₁ : p.1 < (lam.labelSeq m).length) (h₂ : p.2 < (lam.labelSeq m).length),
        ¬ ((lam.labelSeq m)[p.1] ≤ (lam.labelSeq m)[p.2]) := by
  rw [EdgeLabeling.inversionIndices_def, lam.toChainEdgeLabeling.mem_inversionIndices_iff,
    lam.toChainEdgeLabeling_labelSeq hm]

/-- The inversion index set of any chain is finite. -/
theorem ChainEdgeLabeling.inversionIndices_finite (lam : ChainEdgeLabeling P Λ) (m : List P) :
    (lam.inversionIndices m).Finite := by
  refine ((Finset.range (lam.labelSeq m).length ×ˢ
    Finset.range (lam.labelSeq m).length).finite_toSet).subset ?_
  rintro ⟨i, j⟩ ⟨_, hi, hj, _⟩
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩)

/-- An ascending label sequence has empty inversion index set. -/
theorem ChainEdgeLabeling.inversionIndices_eq_empty_of_isAscendingLabels
    (lam : ChainEdgeLabeling P Λ) {m : List P} (hasc : IsAscendingLabels (lam.labelSeq m)) :
    lam.inversionIndices m = ∅ := by
  ext ⟨i, j⟩
  simp only [ChainEdgeLabeling.mem_inversionIndices_iff, Set.mem_empty_iff_false, iff_false,
    not_and, not_exists]
  intro hij hi hj hnot
  have hpair := List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hasc)
  exact hnot (hpair i j hi hj hij)

/-- An ascending label sequence has zero inversions. -/
theorem ChainEdgeLabeling.ncard_inversionIndices_eq_zero_of_isAscendingLabels
    (lam : ChainEdgeLabeling P Λ) {m : List P} (hasc : IsAscendingLabels (lam.labelSeq m)) :
    (lam.inversionIndices m).ncard = 0 := by
  rw [lam.inversionIndices_eq_empty_of_isAscendingLabels hasc, Set.ncard_empty]

/-- A chain-edge labeling `lam` is inversion-ranked if every polygon move increases the
cardinality of `lam.inversionIndices` by `1`. -/
@[expose] def IsInversionRanked (lam : ChainEdgeLabeling P Λ) : Prop :=
  ∀ ⦃m m' : List P⦄, PolygonMove lam m m' →
    (lam.inversionIndices m').ncard = (lam.inversionIndices m).ncard + 1

/-- Definitional unfolding of `IsInversionRanked`. -/
theorem isInversionRanked_def (lam : ChainEdgeLabeling P Λ) :
    IsInversionRanked lam ↔
      ∀ ⦃m m' : List P⦄, PolygonMove lam m m' →
        (lam.inversionIndices m').ncard = (lam.inversionIndices m).ncard + 1 :=
  Iff.rfl

/-- Characterization of `IsInversionRanked` with implicit labeling argument. -/
theorem isInversionRanked_iff {lam : ChainEdgeLabeling P Λ} :
    IsInversionRanked lam ↔
      ∀ ⦃m m' : List P⦄, PolygonMove lam m m' →
        (lam.inversionIndices m').ncard = (lam.inversionIndices m).ncard + 1 :=
  Iff.rfl

/-- An edge labeling `lam` is inversion-ranked if `lam.toChainEdgeLabeling` is
inversion-ranked. -/
@[expose] def EdgeLabeling.IsInversionRanked (lam : EdgeLabeling P Λ) : Prop :=
  Order.IsInversionRanked lam.toChainEdgeLabeling

/-- Definitional unfolding of `EdgeLabeling.IsInversionRanked`. -/
theorem EdgeLabeling.isInversionRanked_def (lam : EdgeLabeling P Λ) :
    lam.IsInversionRanked ↔ Order.IsInversionRanked lam.toChainEdgeLabeling :=
  Iff.rfl

/-- Characterization of `EdgeLabeling.IsInversionRanked` via `toChainEdgeLabeling`. -/
@[simp]
theorem EdgeLabeling.isInversionRanked_iff {lam : EdgeLabeling P Λ} :
    lam.IsInversionRanked ↔ Order.IsInversionRanked lam.toChainEdgeLabeling :=
  Iff.rfl

/-- Inversion count is monotone along `ChainDescentLE` for an inversion-ranked labeling. -/
theorem IsInversionRanked.ncard_inversionIndices_le_of_chainDescentLE
    {lam : ChainEdgeLabeling P Λ} (hinv : IsInversionRanked lam) {m m' : List P}
    (h : ChainDescentLE lam m m') :
    (lam.inversionIndices m).ncard ≤ (lam.inversionIndices m').ncard := by
  rcases h with ⟨hm, hm', hrt⟩
  clear hm hm'
  induction hrt with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    rw [hinv hstep]
    exact ih.trans (Nat.le_succ _)

/-- Inversion count increases strictly by at least `1` along `ChainDescentLT` for an
inversion-ranked labeling. -/
theorem IsInversionRanked.ncard_inversionIndices_lt_of_chainDescentLT
    {lam : ChainEdgeLabeling P Λ} (hinv : IsInversionRanked lam) {m m' : List P}
    (h : ChainDescentLT lam m m') :
    (lam.inversionIndices m).ncard + 1 ≤ (lam.inversionIndices m').ncard := by
  rcases h with ⟨⟨hm, hm', hrt⟩, hne⟩
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hne rfl).elim
  | @head a c hmove hcb _ =>
    have hle := hinv.ncard_inversionIndices_le_of_chainDescentLE
      ⟨hmove.isMaximalChain_right, hm', hcb⟩
    rw [hinv hmove] at hle
    exact hle

/-- Every inversion-ranked chain-edge labeling is polygon complete. -/
theorem IsInversionRanked.isPolygonComplete {lam : ChainEdgeLabeling P Λ}
    (hinv : IsInversionRanked lam) : IsPolygonComplete lam := by
  intro m m' hmove
  refine ⟨ChainDescentLT.of_polygonMove hmove, fun m'' h₁ h₂ ↦ ?_⟩
  have hc₁ := hinv.ncard_inversionIndices_lt_of_chainDescentLT h₁
  have hc₂ := hinv.ncard_inversionIndices_lt_of_chainDescentLT h₂
  have heq := hinv hmove
  omega

/-- Every inversion-ranked edge labeling is polygon complete. -/
theorem EdgeLabeling.IsInversionRanked.isPolygonComplete {lam : EdgeLabeling P Λ}
    (hinv : lam.IsInversionRanked) : lam.IsPolygonComplete :=
  Order.IsInversionRanked.isPolygonComplete hinv

end InversionRanked

/-! ### Lexicographic Monotonicity and Antisymmetry for CL-Labelings -/

section CLAntisymmetry

variable {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]

private lemma saturatedChainConcat_bot_left {a : P} {r : List P}
    (hr : IsSaturatedChain (⊥ : P) a r) :
    saturatedChainConcat [⊥] r = r := by
  cases r with
  | nil => exact (hr.ne_nil rfl).elim
  | cons u us =>
    obtain rfl : u = ⊥ := Option.some.inj hr.2.1
    rfl

/-- For a CL-labeling, every polygon move `PolygonMove lam m m'` strictly increases the chain
label sequence in `LexLabelLt`. -/
theorem IsCLLabeling.lexLabelLt_of_polygonMove {lam : ChainEdgeLabeling P Λ}
    (hlam : IsCLLabeling lam) {m m' : List P} (h : PolygonMove lam m m') :
    LexLabelLt (lam.labelSeq m) (lam.labelSeq m') := by
  obtain ⟨_, _, x, z, y', r, c, u, hr, hc, hlen, hxy', hy'z, hy'c, hu, rfl, rfl, hasc, _⟩ := h
  -- Step 1: Identify `c` as the unique ascending chain in `[x, z]_r` and get strict lex order.
  have hxyz : IsSaturatedChain x z [x, y', z] := isSaturatedChain_triple hxy' hy'z
  have hxz : x < z := hxy'.lt.trans hy'z.lt
  have hc_ne : [x, y', z] ≠ c := fun heq ↦ hy'c (heq ▸ by simp)
  obtain ⟨c_min, _, _, huniq⟩ := hlam hxz r hr
  obtain rfl : c = c_min := by_contra fun hne' ↦ (huniq c hc hne').1 hasc
  have hlex_mid : LexLabelLt (lam.rootedLabelSeq r c) (lam.rootedLabelSeq r [x, y', z]) :=
    (huniq [x, y', z] hxyz hc_ne).2
  -- Step 2: Rule out prefix containment using `2 ≤ saturatedChainLength c`.
  have hnot_pre :
      ¬ ∃ tail : List Λ, lam.rootedLabelSeq r [x, y', z] = lam.rootedLabelSeq r c ++ tail := by
    rintro ⟨tail, hpre⟩
    have hlen1 := lam.length_rootedLabelSeq hr hc
    have hlen2 := lam.length_rootedLabelSeq hr hxyz
    have hlen_pre := congrArg List.length hpre
    rw [List.length_append, hlen1, hlen2] at hlen_pre
    have htail_nil : tail = [] := List.eq_nil_of_length_eq_zero (by
      simp only [saturatedChainLength_def, List.length_cons, List.length_nil] at hlen hlen_pre
      omega)
    subst htail_nil
    rw [List.append_nil] at hpre
    exact LexLabelLt.irrefl _ (hpre ▸ hlex_mid)
  -- Step 3: Lift strict lexicographic inequality across the shared prefix `r` and suffix `u`.
  have hr_bot : IsSaturatedChain (⊥ : P) (⊥ : P) [⊥] := isSaturatedChain_singleton.mpr rfl
  rw [ChainEdgeLabeling.labelSeq_def, ChainEdgeLabeling.labelSeq_def,
    lam.rootedLabelSeq_concat hr_bot (hr.concat hc) hu,
    lam.rootedLabelSeq_concat hr_bot hr hc,
    lam.rootedLabelSeq_concat hr_bot (hr.concat hxyz) hu,
    lam.rootedLabelSeq_concat hr_bot hr hxyz,
    List.append_assoc, List.append_assoc,
    saturatedChainConcat_bot_left hr]
  exact LexLabelLt.append_left _
    (hlex_mid.append_of_not_prefix hnot_pre
      (lam.rootedLabelSeq (saturatedChainConcat [⊥] (saturatedChainConcat r c)) u)
      (lam.rootedLabelSeq (saturatedChainConcat [⊥] (saturatedChainConcat r [x, y', z])) u))

/-- For a CL-labeling, `ChainDescentLT lam m m'` implies `LexLabelLt (lam.labelSeq m)
(lam.labelSeq m')`. -/
theorem IsCLLabeling.lexLabelLt_of_chainDescentLT {lam : ChainEdgeLabeling P Λ}
    (hlam : IsCLLabeling lam) {m m' : List P} (h : ChainDescentLT lam m m') :
    LexLabelLt (lam.labelSeq m) (lam.labelSeq m') := by
  rcases h with ⟨⟨hm, hm', hrt⟩, hne⟩
  clear hm hm'
  induction hrt with
  | refl => exact (hne rfl).elim
  | @tail b d h_mb hbd ih =>
    by_cases hmb : m = b
    · subst hmb; exact hlam.lexLabelLt_of_polygonMove hbd
    · exact (ih hmb).trans (hlam.lexLabelLt_of_polygonMove hbd)

/-- For a CL-labeling, the chain descent preorder `ChainDescentLE lam` is antisymmetric. -/
theorem IsCLLabeling.chainDescentLE_antisymm {lam : ChainEdgeLabeling P Λ}
    (hlam : IsCLLabeling lam) {m m' : List P}
    (h₁ : ChainDescentLE lam m m') (h₂ : ChainDescentLE lam m' m) : m = m' := by
  by_contra hne
  exact LexLabelLt.asymm
    (hlam.lexLabelLt_of_chainDescentLT ⟨h₁, hne⟩)
    (hlam.lexLabelLt_of_chainDescentLT ⟨h₂, Ne.symm hne⟩)

/-- For a CL-labeling, `ChainDescentLT lam` is irreflexive. -/
theorem IsCLLabeling.chainDescentLT_irrefl {lam : ChainEdgeLabeling P Λ}
    (hlam : IsCLLabeling lam) (m : List P) : ¬ ChainDescentLT lam m m :=
  fun h ↦ LexLabelLt.irrefl _ (hlam.lexLabelLt_of_chainDescentLT h)

/-- For a CL-labeling, `ChainDescentLT lam` is asymmetric. -/
theorem IsCLLabeling.chainDescentLT_asymm {lam : ChainEdgeLabeling P Λ}
    (hlam : IsCLLabeling lam) {m m' : List P}
    (h₁ : ChainDescentLT lam m m') (h₂ : ChainDescentLT lam m' m) : False :=
  LexLabelLt.asymm
    (hlam.lexLabelLt_of_chainDescentLT h₁)
    (hlam.lexLabelLt_of_chainDescentLT h₂)

private lemma chainDescentLT_iff_le_not_ge {lam : ChainEdgeLabeling P Λ}
    (hlam : IsCLLabeling lam) {m m' : List P} (hm : IsMaximalChain m) :
    ChainDescentLT lam m m' ↔ ChainDescentLE lam m m' ∧ ¬ ChainDescentLE lam m' m := by
  constructor
  · rintro ⟨hle, hne⟩
    exact ⟨hle, fun hba ↦ hne (hlam.chainDescentLE_antisymm hle hba)⟩
  · rintro ⟨hle, hnot⟩
    exact ⟨hle, fun heq ↦ hnot (heq ▸ ChainDescentLE.refl hm)⟩

/-- The chain descent partial order on `{m : List P // IsMaximalChain m}` induced by a
CL-labeling `lam`. -/
@[expose, instance_reducible] def chainDescentPartialOrder {lam : ChainEdgeLabeling P Λ}
    (hlam : IsCLLabeling lam) : PartialOrder {m : List P // IsMaximalChain m} where
  le a b := ChainDescentLE lam a.1 b.1
  lt a b := ChainDescentLT lam a.1 b.1
  le_refl a := ChainDescentLE.refl a.2
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := Subtype.ext (hlam.chainDescentLE_antisymm h₁ h₂)
  lt_iff_le_not_ge a _ := by exact chainDescentLT_iff_le_not_ge hlam a.2

/-- The maximal chain descent poset `P_λ(2)` of a bounded poset `P` equipped with a CL-labeling
`lam`, whose elements are maximal chains of `P` ordered by `ChainDescentLE lam`. -/
@[ext]
structure ChainDescentPoset {lam : ChainEdgeLabeling P Λ} (hlam : IsCLLabeling lam) where
  /-- The underlying maximal chain as a list in `P`. -/
  chain : List P
  /-- Proof that `chain` is a maximal chain of `P`. -/
  isMaximalChain : IsMaximalChain chain

/-- Equivalence between `ChainDescentPoset hlam` and the subtype of maximal chains of `P`. -/
@[expose] def ChainDescentPoset.equiv {lam : ChainEdgeLabeling P Λ}
    (hlam : IsCLLabeling lam) :
    ChainDescentPoset hlam ≃ {m : List P // IsMaximalChain m} where
  toFun x := ⟨x.chain, x.isMaximalChain⟩
  invFun m := ⟨m.1, m.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `ChainDescentPoset.equiv`. -/
@[simp]
theorem ChainDescentPoset.equiv_apply {lam : ChainEdgeLabeling P Λ}
    (hlam : IsCLLabeling lam) (x : ChainDescentPoset hlam) :
    (ChainDescentPoset.equiv hlam x).1 = x.chain :=
  rfl

/-- Inverse evaluation of `ChainDescentPoset.equiv`. -/
@[simp]
theorem ChainDescentPoset.equiv_symm_apply {lam : ChainEdgeLabeling P Λ}
    (hlam : IsCLLabeling lam) (m : {m : List P // IsMaximalChain m}) :
    ((ChainDescentPoset.equiv hlam).symm m).chain = m.1 :=
  rfl

instance {lam : ChainEdgeLabeling P Λ} (hlam : IsCLLabeling lam) :
    PartialOrder (ChainDescentPoset hlam) where
  le a b := ChainDescentLE lam a.chain b.chain
  lt a b := ChainDescentLT lam a.chain b.chain
  le_refl a := ChainDescentLE.refl a.isMaximalChain
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := ChainDescentPoset.ext (hlam.chainDescentLE_antisymm h₁ h₂)
  lt_iff_le_not_ge a _ := by exact chainDescentLT_iff_le_not_ge hlam a.isMaximalChain

/-- Order comparison on `ChainDescentPoset` reduces to `ChainDescentLE` on underlying chains. -/
@[simp]
theorem ChainDescentPoset.le_iff {lam : ChainEdgeLabeling P Λ} {hlam : IsCLLabeling lam}
    {a b : ChainDescentPoset hlam} :
    a ≤ b ↔ ChainDescentLE lam a.chain b.chain :=
  Iff.rfl

/-- Strict order comparison on `ChainDescentPoset` reduces to `ChainDescentLT`. -/
@[simp]
theorem ChainDescentPoset.lt_iff {lam : ChainEdgeLabeling P Λ} {hlam : IsCLLabeling lam}
    {a b : ChainDescentPoset hlam} :
    a < b ↔ ChainDescentLT lam a.chain b.chain :=
  Iff.rfl

/-- Covering relations in `ChainDescentPoset` coincide with `ChainDescentCovBy`. -/
theorem ChainDescentPoset.covBy_iff {lam : ChainEdgeLabeling P Λ} {hlam : IsCLLabeling lam}
    {a b : ChainDescentPoset hlam} :
    a ⋖ b ↔ ChainDescentCovBy lam a.chain b.chain := by
  constructor
  · rintro ⟨hab, hno⟩
    exact ⟨hab, fun m'' hm₁ hm₂ ↦ hno (c := ⟨m'', hm₁.isMaximalChain_right⟩) hm₁ hm₂⟩
  · rintro ⟨hab, hno⟩
    exact ⟨hab, fun c h₁ h₂ ↦ hno c.chain h₁ h₂⟩

instance {lam : ChainEdgeLabeling P Λ} (hlam : IsCLLabeling lam) [Finite P] :
    Finite (ChainDescentPoset hlam) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  refine Finite.of_injective (fun x : ChainDescentPoset hlam ↦
    fun i : Fin (Fintype.card P) ↦ x.chain[i.1]?) ?_
  intro x y hxy
  refine ChainDescentPoset.ext (List.ext_getElem? fun i ↦ ?_)
  by_cases hi : i < Fintype.card P
  · exact congrFun hxy ⟨i, hi⟩
  · have hx_len : x.chain.length ≤ i :=
      x.isMaximalChain.nodup.length_le_card.trans (Nat.le_of_not_lt hi)
    have hy_len : y.chain.length ≤ i :=
      y.isMaximalChain.nodup.length_le_card.trans (Nat.le_of_not_lt hi)
    rw [List.getElem?_eq_none hx_len, List.getElem?_eq_none hy_len]

end CLAntisymmetry

/-! ### Concrete Positive Witness on the Diamond Lattice `Finset (Fin 2)` -/

section DiamondWitness

private lemma bool2_bot_eq : (⊥ : Finset (Fin 2)) = ∅ :=
  Finset.bot_eq_empty

private lemma bool2_top_eq : (⊤ : Finset (Fin 2)) = {0, 1} := by
  rw [Finset.top_eq_univ]
  decide

private lemma bool2_c0_isSaturated :
    IsSaturatedChain (∅ : Finset (Fin 2)) {0, 1} [∅, {0}, {0, 1}] :=
  isSaturatedChain_triple bool2_cov0 bool2_cov01

private lemma bool2_c1_isSaturated :
    IsSaturatedChain (∅ : Finset (Fin 2)) {0, 1} [∅, {1}, {0, 1}] :=
  isSaturatedChain_triple bool2_cov1 bool2_cov10

private lemma bool2_c0_isMaximal :
    IsMaximalChain ([∅, {0}, {0, 1}] : List (Finset (Fin 2))) := by
  rw [isMaximalChain_def, bool2_bot_eq, bool2_top_eq]
  exact bool2_c0_isSaturated

private lemma bool2_c1_isMaximal :
    IsMaximalChain ([∅, {1}, {0, 1}] : List (Finset (Fin 2))) := by
  rw [isMaximalChain_def, bool2_bot_eq, bool2_top_eq]
  exact bool2_c1_isSaturated

private lemma bool2_maximalChain_eq {m : List (Finset (Fin 2))} (hm : IsMaximalChain m) :
    m = [∅, {0}, {0, 1}] ∨ m = [∅, {1}, {0, 1}] := by
  rw [isMaximalChain_def, bool2_bot_eq, bool2_top_eq] at hm
  exact bool2_chain_empty_univ hm

private lemma bool2_labelSeq_c0 :
    bool2StandardEdgeLabeling.labelSeq [∅, {0}, {0, 1}] = [(0 : Fin 2), 1] := by
  rw [bool2StandardEdgeLabeling.labelSeq_cons_cons [{0, 1}] bool2_cov0,
    bool2StandardEdgeLabeling.labelSeq_cons_cons [] bool2_cov01]
  rfl

private lemma bool2_labelSeq_c1 :
    bool2StandardEdgeLabeling.labelSeq [∅, {1}, {0, 1}] = [(1 : Fin 2), 0] := by
  rw [bool2StandardEdgeLabeling.labelSeq_cons_cons [{0, 1}] bool2_cov1,
    bool2StandardEdgeLabeling.labelSeq_cons_cons [] bool2_cov10]
  rfl

private lemma bool2_polygonMove_iff {a b : List (Finset (Fin 2))} :
    bool2StandardEdgeLabeling.PolygonMove a b ↔
      a = [∅, {0}, {0, 1}] ∧ b = [∅, {1}, {0, 1}] := by
  constructor
  · intro hmove
    have hcl := bool2StandardEdgeLabeling_isELLabeling.isCLLabeling
    have hlex := hcl.lexLabelLt_of_polygonMove hmove
    rw [bool2StandardEdgeLabeling.toChainEdgeLabeling_labelSeq hmove.isMaximalChain_left,
      bool2StandardEdgeLabeling.toChainEdgeLabeling_labelSeq hmove.isMaximalChain_right] at hlex
    rcases bool2_maximalChain_eq hmove.isMaximalChain_left with rfl | rfl <;>
      rcases bool2_maximalChain_eq hmove.isMaximalChain_right with rfl | rfl
    · exact (hmove.ne rfl).elim
    · exact ⟨rfl, rfl⟩
    · rw [bool2_labelSeq_c1, bool2_labelSeq_c0, lexLabelLt_cons_cons] at hlex
      rcases hlex with h10 | ⟨h10, _⟩ <;> exact False.elim (by revert h10; decide)
    · exact (hmove.ne rfl).elim
  · rintro ⟨rfl, rfl⟩
    rw [EdgeLabeling.polygonMove_iff_labelSeq]
    refine ⟨bool2_c0_isMaximal, bool2_c1_isMaximal, ∅, {0, 1}, {1}, [∅], [∅, {0}, {0, 1}], [{0, 1}],
      bool2_bot_eq ▸ isSaturatedChain_singleton.mpr rfl,
      bool2_c0_isSaturated,
      by decide, bool2_cov1, bool2_cov10, by decide,
      bool2_top_eq ▸ isSaturatedChain_singleton.mpr rfl,
      rfl, rfl, ?_, ?_⟩
    · rw [bool2_labelSeq_c0, isAscendingLabels_cons_cons]
      exact ⟨by decide, isAscendingLabels_singleton 1⟩
    · rw [bool2_labelSeq_c1, isAscendingLabels_cons_cons]
      rintro ⟨h10, _⟩
      revert h10
      decide

private lemma bool2_inversionIndices_c1 :
    bool2StandardEdgeLabeling.inversionIndices [∅, {1}, {0, 1}] = {(0, 1)} := by
  have hm₁ : IsSaturatedChain (⊥ : Finset (Fin 2)) {0, 1} [∅, {1}, {0, 1}] :=
    bool2_bot_eq ▸ bool2_c1_isSaturated
  ext ⟨i, j⟩
  rw [bool2StandardEdgeLabeling.mem_inversionIndices_iff hm₁, bool2_labelSeq_c1,
    Set.mem_singleton_iff, Prod.mk.injEq]
  simp only [List.length_cons, List.length_nil]
  constructor
  · rintro ⟨hij, hi, hj, _⟩
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, by decide⟩

private lemma bool2_isInversionRanked : bool2StandardEdgeLabeling.IsInversionRanked := by
  intro a b hmove
  obtain ⟨rfl, rfl⟩ := bool2_polygonMove_iff.mp hmove
  have hm₀ : IsSaturatedChain (⊥ : Finset (Fin 2)) {0, 1} [∅, {0}, {0, 1}] :=
    bool2_bot_eq ▸ bool2_c0_isSaturated
  have hasc₀ : IsAscendingLabels
      (bool2StandardEdgeLabeling.toChainEdgeLabeling.labelSeq [∅, {0}, {0, 1}]) := by
    rw [bool2StandardEdgeLabeling.toChainEdgeLabeling_labelSeq hm₀, bool2_labelSeq_c0,
      isAscendingLabels_cons_cons]
    exact ⟨by decide, isAscendingLabels_singleton 1⟩
  change (bool2StandardEdgeLabeling.inversionIndices [∅, {1}, {0, 1}]).ncard =
    (bool2StandardEdgeLabeling.toChainEdgeLabeling.inversionIndices [∅, {0}, {0, 1}]).ncard + 1
  rw [bool2_inversionIndices_c1, Set.ncard_singleton,
    ChainEdgeLabeling.ncard_inversionIndices_eq_zero_of_isAscendingLabels _ hasc₀]

private lemma bool2_val {a b : Finset (Fin 2)} (h : a ⋖ b) :
    bool2StandardEdgeLabeling ⟨(a, b), h⟩ = if (0 : Fin 2) ∈ b \ a then 0 else 1 :=
  rfl

private lemma bool2_isPolygonStrong : IsPolygonStrong bool2StandardEdgeLabeling := by
  intro x y y' z c hxy hyz hy'z hnot hc hasc hy'c
  rcases bool2_covBy_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases bool2_covBy_iff.mp hyz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  all_goals try exact False.elim (absurd h (by decide))
  all_goals try (rw [bool2_val hxy, bool2_val hyz] at hnot; exact False.elim (hnot (by decide)))
  rcases bool2_chain_empty_univ hc with rfl | rfl
  · have hy'0 : y' = {0} := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'c
      rcases hy'c with rfl | rfl | rfl
      · rcases bool2_covBy_iff.mp hy'z with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact False.elim (absurd h (by decide))
      · rfl
      · exact False.elim (hy'z.ne rfl)
    subst hy'0
    rw [bool2_val hyz, bool2_val hy'z]
    decide
  · rw [bool2_labelSeq_c1, isAscendingLabels_cons_cons] at hasc
    exact False.elim (by have h10 := hasc.1; revert h10; decide)

/-- Concrete positive witness on the diamond lattice `Finset (Fin 2)` equipped with
`bool2StandardEdgeLabeling`: `[∅, {0}, {0, 1}]` moves by a polygon move to `[∅, {1}, {0, 1}]`,
`ChainDescentCovBy bool2StandardEdgeLabeling.toChainEdgeLabeling [∅, {0}, {0, 1}]
[∅, {1}, {0, 1}]`, `bool2StandardEdgeLabeling.IsPolygonComplete`,
`IsPolygonStrong bool2StandardEdgeLabeling`, and `bool2StandardEdgeLabeling.IsInversionRanked`. -/
theorem witness_bool2_chainDescentOrder :
    bool2StandardEdgeLabeling.PolygonMove [∅, {0}, {0, 1}] [∅, {1}, {0, 1}] ∧
    ChainDescentCovBy bool2StandardEdgeLabeling.toChainEdgeLabeling
      [∅, {0}, {0, 1}] [∅, {1}, {0, 1}] ∧
    bool2StandardEdgeLabeling.IsPolygonComplete ∧
    IsPolygonStrong bool2StandardEdgeLabeling ∧
    bool2StandardEdgeLabeling.IsInversionRanked := by
  have hmove : bool2StandardEdgeLabeling.PolygonMove [∅, {0}, {0, 1}] [∅, {1}, {0, 1}] :=
    bool2_polygonMove_iff.mpr ⟨rfl, rfl⟩
  have hinv : bool2StandardEdgeLabeling.IsInversionRanked := bool2_isInversionRanked
  have hcomp : bool2StandardEdgeLabeling.IsPolygonComplete := hinv.isPolygonComplete
  exact ⟨hmove, hcomp hmove, hcomp, bool2_isPolygonStrong, hinv⟩

end DiamondWitness

end Order
