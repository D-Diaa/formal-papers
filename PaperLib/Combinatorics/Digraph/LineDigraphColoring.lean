module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Log

import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Bitwise

/-!
# Line Digraphs, Chromatic Step-Down Recurrences, and Double Line Digraph Coloring

This module develops the theory of line digraphs `Digraph.arcLineDigraph` and the proper vertex
colorings of their underlying inclusive simple graphs (`Digraph.toSimpleGraphInclusive`),
combining functoriality, the Erdős–Hajnal / Harner–Entringer / Poljak–Rödl chromatic step-down
bounds, the exact Harner–Entringer binomial characterization on loopless complete digraphs, and
the Poljak–Schmerl `3`-coloring of the double line digraph of `K₄`.

1. **Line digraphs and functoriality**:
   `Digraph.arcLineDigraph` sends a digraph `D : Digraph V` to the digraph on `D.arcSet` with arcs
   `(u, v) → (v, w)`, preserving looplessness (`Digraph.IsLoopless.lineDigraph`), commuting with
   converse (`Digraph.lineDigraphReverseIso`), and acting functorially on digraph homomorphisms
   (`Digraph.Hom.lineDigraph`), isomorphisms (`Digraph.Iso.lineDigraph`), and spanning subdigraph
   inclusions (`Digraph.lineDigraphEmbeddingOfLE`). For loopless digraphs, `n`-colorability of
   `D.toSimpleGraphInclusive` is equivalent to the existence of a digraph homomorphism into
   `Digraph.looplessCompleteDigraph n`
   (`Digraph.colorable_toSimpleGraphInclusive_iff_nonempty_hom`).
2. **Binary-bit chromatic step-down recurrence**:
   `Digraph.lineDigraphColoringOfTwoPow` constructs a computable `Fin (2 * s)`-coloring of
   `D.arcLineDigraph.toSimpleGraphInclusive` from any `Fin (2 ^ s)`-coloring of
   `D.toSimpleGraphInclusive` when `D.IsLoopless`, yielding
   `Digraph.colorable_lineDigraph_two_mul_of_two_pow`,
   `Digraph.chromaticNumber_lineDigraph_le_two_mul_of_le_two_pow`, and the logarithmic corollary
   `Digraph.colorable_lineDigraph_two_mul_clog`.
3. **Harner–Entringer / Poljak–Rödl binomial characterization**:
   Using Sperner's theorem (`IsAntichain.sperner`) on the outgoing color-set antichain and middle
   layer subset differences in the converse direction,
   `Digraph.colorable_lineDigraph_looplessCompleteDigraph_iff` proves that the line digraph of the
   loopless complete digraph on `n` vertices is `k`-colorable if and only if
   `n ≤ k.choose (k / 2)`. This transfers to arbitrary loopless digraphs
   (`Digraph.colorable_lineDigraph_of_choose`) and yields exact chromatic numbers on small
   complete digraphs, including `χ(∂(K₄)) = 4`.
4. **Poljak–Schmerl `3`-coloring of `∂²(K₄)` and separation**:
   `Digraph.doubleLineDigraphLooplessCompleteDigraphFourColoring` constructs a computable
   `Fin 3`-coloring of
   `(looplessCompleteDigraph 4).arcLineDigraph.arcLineDigraph.toSimpleGraphInclusive`,
   proving `χ(∂²(K₄)) = 3` and transferring `3`-colorability of `D.arcLineDigraph.arcLineDigraph` to
   every `4`-colorable loopless digraph (`Digraph.doubleLineDigraphColoringOfFourColoring`,
   `Digraph.colorable_doubleLineDigraph_three_of_four`). Together with `χ(∂(K₄)) = 4`, this
   separates single and iterated line digraph chromatic numbers on `4`-colorable digraphs.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Digraph.arcLineDigraph`, `Digraph.IsLoopless.lineDigraph`, `Digraph.Hom.lineDigraph`,
  `Digraph.Iso.lineDigraph`, `Digraph.lineDigraphEmbeddingOfLE`, `Digraph.lineDigraphReverseIso`
- `Digraph.looplessCompleteDigraph`, `Digraph.colorable_toSimpleGraphInclusive_iff_nonempty_hom`
- `Digraph.lineDigraphColoringOfTwoPow`, `Digraph.colorable_lineDigraph_two_mul_of_two_pow`,
  `Digraph.chromaticNumber_lineDigraph_le_two_mul_of_le_two_pow`,
  `Digraph.colorable_lineDigraph_two_mul_clog`
- `Digraph.colorable_lineDigraph_looplessCompleteDigraph_iff`,
  `Digraph.chromaticNumber_lineDigraph_looplessCompleteDigraph_le_iff`,
  `Digraph.colorable_lineDigraph_of_choose`,
  `Digraph.chromaticNumber_lineDigraph_le_of_le_choose`
- `Digraph.doubleLineDigraphLooplessCompleteDigraphFourColoring`,
  `Digraph.chromaticNumber_doubleLineDigraph_looplessCompleteDigraph_four`,
  `Digraph.doubleLineDigraphColoringOfFourColoring`,
  `Digraph.colorable_doubleLineDigraph_three_of_four`,
  `Digraph.chromaticNumber_doubleLineDigraph_le_three_of_le_four`
- `Digraph.not_colorable_lineDigraph_looplessCompleteDigraph_four_three`,
  `Digraph.chromaticNumber_lineDigraph_looplessCompleteDigraph_four`,
  `Digraph.chromaticNumber_lineDigraph_looplessCompleteDigraph_two`,
  `Digraph.chromaticNumber_lineDigraph_looplessCompleteDigraph_three`,
  `Digraph.chromaticNumber_lineDigraph_looplessCompleteDigraph_six`
-/

public section

namespace Digraph

section LineDigraphBasic

variable {V W : Type*}

/-- The line digraph of `D : Digraph V`, whose vertices are the directed arcs `D.arcSet` and
where an arc `e₁ = (u, v)` is adjacent to `e₂ = (v', w)` if and only if `v = v'`. -/
def arcLineDigraph (D : Digraph V) : Digraph D.arcSet where
  Adj e₁ e₂ := e₁.1.2 = e₂.1.1

/-- Definitional unfolding of `Digraph.arcLineDigraph`. -/
theorem arcLineDigraph_def (D : Digraph V) :
    D.arcLineDigraph = ⟨fun e₁ e₂ ↦ e₁.1.2 = e₂.1.1⟩ := by rfl

/-- Adjacency in `D.arcLineDigraph` matches the head of the first arc with the tail of the
second. -/
@[simp, grind =]
theorem arcLineDigraph_adj (D : Digraph V) (e₁ e₂ : D.arcSet) :
    D.arcLineDigraph.Adj e₁ e₂ ↔ e₁.1.2 = e₂.1.1 := by rfl

/-- Adjacency in the underlying inclusive simple graph of `D.arcLineDigraph`. -/
theorem lineDigraph_toSimpleGraphInclusive_adj (D : Digraph V) (e₁ e₂ : D.arcSet) :
    D.arcLineDigraph.toSimpleGraphInclusive.Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ (e₁.1.2 = e₂.1.1 ∨ e₂.1.2 = e₁.1.1) := by
  simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

/-- Every arc of a loopless digraph induces an edge in its inclusive underlying simple graph. -/
theorem IsLoopless.toSimpleGraphInclusive_adj_of_adj {D : Digraph V} (hD : D.IsLoopless)
    {u v : V} (huv : D.Adj u v) : D.toSimpleGraphInclusive.Adj u v :=
  ⟨hD.ne_of_adj huv, Or.inl huv⟩

/-- The line digraph of a loopless digraph is loopless. -/
theorem IsLoopless.lineDigraph {D : Digraph V} (hD : D.IsLoopless) : D.arcLineDigraph.IsLoopless :=
  fun e he ↦ hD.ne_of_adj e.2 he.symm

/-- For a loopless digraph `D`, two arcs are adjacent in `D.arcLineDigraph.toSimpleGraphInclusive`
if and only if the head of one equals the tail of the other. -/
theorem IsLoopless.lineDigraph_toSimpleGraphInclusive_adj {D : Digraph V} (hD : D.IsLoopless)
    (e₁ e₂ : D.arcSet) :
    D.arcLineDigraph.toSimpleGraphInclusive.Adj e₁ e₂ ↔ e₁.1.2 = e₂.1.1 ∨ e₂.1.2 = e₁.1.1 := by
  rw [Digraph.lineDigraph_toSimpleGraphInclusive_adj]
  refine ⟨And.right, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  subst heq
  rcases h with h | h <;> exact hD.ne_of_adj e₁.2 h.symm

/-- The arc type of the empty digraph `⊥` is empty. -/
theorem isEmpty_arcSet_bot : IsEmpty (⊥ : Digraph V).arcSet :=
  ⟨fun e ↦ e.2⟩

/-- A digraph homomorphism into a loopless digraph induces a homomorphism of inclusive underlying
simple graphs. -/
def Hom.toSimpleGraphInclusive {D : Digraph V} {E : Digraph W} (φ : D.Hom E) (hE : E.IsLoopless) :
    D.toSimpleGraphInclusive →g E.toSimpleGraphInclusive where
  toFun := φ
  map_rel' := by
    intro u v huv
    rcases huv.2 with h | h
    · exact hE.toSimpleGraphInclusive_adj_of_adj (φ.map_rel h)
    · exact (hE.toSimpleGraphInclusive_adj_of_adj (φ.map_rel h)).symm

/-- Definitional unfolding of `Digraph.Hom.toSimpleGraphInclusive`. -/
theorem Hom.toSimpleGraphInclusive_def {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    (hE : E.IsLoopless) :
    (φ.toSimpleGraphInclusive hE : V → W) = φ := by rfl

/-- Evaluation of `Digraph.Hom.toSimpleGraphInclusive` on a vertex. -/
@[simp, grind =]
theorem Hom.toSimpleGraphInclusive_apply {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    (hE : E.IsLoopless) (v : V) : φ.toSimpleGraphInclusive hE v = φ v := by rfl

/-- Functorial action of `Digraph.arcLineDigraph` on digraph homomorphisms. -/
def Hom.lineDigraph {D : Digraph V} {E : Digraph W} (φ : D.Hom E) :
    D.arcLineDigraph.Hom E.arcLineDigraph where
  toFun e := ⟨(φ e.1.1, φ e.1.2), φ.map_rel e.2⟩
  map_rel' := by
    intro e₁ e₂ h
    exact congrArg φ h

/-- Definitional unfolding of `Digraph.Hom.lineDigraph`. -/
theorem Hom.lineDigraph_def {D : Digraph V} {E : Digraph W} (φ : D.Hom E) :
    (φ.lineDigraph : D.arcSet → E.arcSet) =
      fun e ↦ ⟨(φ e.1.1, φ e.1.2), φ.map_rel e.2⟩ := by rfl

/-- Alias for `Digraph.Hom.lineDigraph_def`. -/
theorem Hom.arcLineDigraph_def {D : Digraph V} {E : Digraph W} (φ : D.Hom E) :
    (φ.lineDigraph : D.arcSet → E.arcSet) =
      fun e ↦ ⟨(φ e.1.1, φ e.1.2), φ.map_rel e.2⟩ :=
  Hom.lineDigraph_def φ

/-- Evaluation of `Digraph.Hom.lineDigraph` on an arc. -/
@[simp, grind =]
theorem Hom.lineDigraph_apply {D : Digraph V} {E : Digraph W} (φ : D.Hom E) (e : D.arcSet) :
    (φ.lineDigraph e).1 = (φ e.1.1, φ e.1.2) := by rfl

/-- Functorial action of `Digraph.arcLineDigraph` on digraph isomorphisms. -/
def Iso.lineDigraph {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.arcLineDigraph.Iso E.arcLineDigraph where
  toFun e := ⟨(φ e.1.1, φ e.1.2), φ.map_rel_iff.mpr e.2⟩
  invFun e := ⟨(φ.symm e.1.1, φ.symm e.1.2), by
    rw [mem_arcSet_iff, ← φ.map_rel_iff, φ.apply_symm_apply, φ.apply_symm_apply]
    exact e.2⟩
  left_inv e := by
    apply Subtype.ext
    exact Prod.ext (φ.symm_apply_apply e.1.1) (φ.symm_apply_apply e.1.2)
  right_inv e := by
    apply Subtype.ext
    exact Prod.ext (φ.apply_symm_apply e.1.1) (φ.apply_symm_apply e.1.2)
  map_rel_iff' := by
    intro e₁ e₂
    change φ e₁.1.2 = φ e₂.1.1 ↔ e₁.1.2 = e₂.1.1
    exact φ.injective.eq_iff

/-- Evaluation of `Digraph.Iso.lineDigraph` on an arc. -/
@[simp, grind =]
theorem Iso.lineDigraph_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (e : D.arcSet) :
    (φ.lineDigraph e).1 = (φ e.1.1, φ e.1.2) := by rfl

/-- Evaluation of `(Digraph.Iso.lineDigraph).symm` on an arc. -/
@[simp, grind =]
theorem Iso.lineDigraph_symm_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (e : E.arcSet) :
    (φ.lineDigraph.symm e).1 = (φ.symm e.1.1, φ.symm e.1.2) := by rfl

/-- A spanning subdigraph inclusion `D₁ ≤ D₂` induces a digraph embedding of line digraphs. -/
def lineDigraphEmbeddingOfLE {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.arcLineDigraph.Embedding D₂.arcLineDigraph where
  toFun e := ⟨e.1, h e.2⟩
  inj' := fun _ _ heq ↦ Subtype.ext (congrArg (Subtype.val : D₂.arcSet → V × V) heq)
  map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `Digraph.lineDigraphEmbeddingOfLE`. -/
theorem lineDigraphEmbeddingOfLE_def {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    (lineDigraphEmbeddingOfLE h : D₁.arcSet → D₂.arcSet) = fun e ↦ ⟨e.1, h e.2⟩ := by rfl

/-- Evaluation of `Digraph.lineDigraphEmbeddingOfLE` on an arc. -/
@[simp, grind =]
theorem lineDigraphEmbeddingOfLE_apply {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (e : D₁.arcSet) :
    (lineDigraphEmbeddingOfLE h e).1 = e.1 := by rfl

/-- A spanning subdigraph inclusion `D₁ ≤ D₂` induces a simple-graph embedding between the
inclusive underlying graphs of their line digraphs. -/
def lineDigraphSimpleGraphEmbeddingOfLE {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.arcLineDigraph.toSimpleGraphInclusive ↪g D₂.arcLineDigraph.toSimpleGraphInclusive where
  toFun e := ⟨e.1, h e.2⟩
  inj' := fun _ _ heq ↦ Subtype.ext (congrArg (Subtype.val : D₂.arcSet → V × V) heq)
  map_rel_iff' := by
    intro e₁ e₂
    simp only [Digraph.lineDigraph_toSimpleGraphInclusive_adj, ne_eq, Subtype.ext_iff]
    rfl

/-- Evaluation of `Digraph.lineDigraphSimpleGraphEmbeddingOfLE` on an arc. -/
@[simp, grind =]
theorem lineDigraphSimpleGraphEmbeddingOfLE_apply {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂)
    (e : D₁.arcSet) : (lineDigraphSimpleGraphEmbeddingOfLE h e).1 = e.1 := by rfl

/-- Line digraph colorability is antimonotone under spanning subdigraph inclusion. -/
theorem colorable_lineDigraph_of_le {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) {n : ℕ}
    (hc : D₂.arcLineDigraph.toSimpleGraphInclusive.Colorable n) :
    D₁.arcLineDigraph.toSimpleGraphInclusive.Colorable n :=
  hc.of_hom (lineDigraphSimpleGraphEmbeddingOfLE h).toHom

/-- The chromatic number of the line digraph is monotone under spanning subdigraph inclusion. -/
theorem chromaticNumber_lineDigraph_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.arcLineDigraph.toSimpleGraphInclusive.chromaticNumber ≤
      D₂.arcLineDigraph.toSimpleGraphInclusive.chromaticNumber :=
  SimpleGraph.chromaticNumber_mono_of_hom (lineDigraphSimpleGraphEmbeddingOfLE h).toHom

/-- The line digraph of the converse `D.reverse` is canonically isomorphic to the converse of
`D.arcLineDigraph`. -/
def lineDigraphReverseIso (D : Digraph V) :
    D.reverse.arcLineDigraph.Iso D.arcLineDigraph.reverse where
  toFun e := ⟨e.1.swap, e.2⟩
  invFun e := ⟨e.1.swap, e.2⟩
  left_inv e := Subtype.ext (Prod.swap_swap e.1)
  right_inv e := Subtype.ext (Prod.swap_swap e.1)
  map_rel_iff' := by
    intro e₁ e₂
    change e₂.1.1 = e₁.1.2 ↔ e₁.1.2 = e₂.1.1
    exact eq_comm

/-- Evaluation of `Digraph.lineDigraphReverseIso` on an arc of `D.reverse`. -/
@[simp, grind =]
theorem lineDigraphReverseIso_apply (D : Digraph V) (e : D.reverse.arcSet) :
    (lineDigraphReverseIso D e).1 = e.1.swap := by rfl

/-- The loopless complete digraph on `Fin n`, with an arc `(i, j)` whenever `i ≠ j`. -/
def looplessCompleteDigraph (n : ℕ) : Digraph (Fin n) :=
  (⊤ : Digraph (Fin n)).loopless

/-- Definitional unfolding of `Digraph.looplessCompleteDigraph`. -/
theorem looplessCompleteDigraph_def (n : ℕ) :
    looplessCompleteDigraph n = (⊤ : Digraph (Fin n)).loopless := by rfl

/-- Two vertices of `looplessCompleteDigraph n` are adjacent if and only if they are distinct. -/
@[simp, grind =]
theorem looplessCompleteDigraph_adj (n : ℕ) (i j : Fin n) :
    (looplessCompleteDigraph n).Adj i j ↔ i ≠ j := by
  simp [looplessCompleteDigraph_def]

/-- `looplessCompleteDigraph n` is loopless. -/
@[simp]
theorem isLoopless_looplessCompleteDigraph (n : ℕ) : (looplessCompleteDigraph n).IsLoopless :=
  isLoopless_loopless (⊤ : Digraph (Fin n))

/-- The underlying inclusive simple graph of `looplessCompleteDigraph n` is the complete graph. -/
@[simp]
theorem toSimpleGraphInclusive_looplessCompleteDigraph (n : ℕ) :
    (looplessCompleteDigraph n).toSimpleGraphInclusive = ⊤ := by
  rw [looplessCompleteDigraph_def, toSimpleGraphInclusive_loopless, toSimpleGraphInclusive_top]

/-- A `Fin n`-coloring of `D.toSimpleGraphInclusive` for a loopless digraph `D` induces a digraph
homomorphism `D → looplessCompleteDigraph n`. -/
def homLooplessCompleteDigraphOfColoring {D : Digraph V} (hD : D.IsLoopless) {n : ℕ}
    (C : D.toSimpleGraphInclusive.Coloring (Fin n)) :
    D.Hom (looplessCompleteDigraph n) where
  toFun := C
  map_rel' := by
    intro u v huv
    rw [looplessCompleteDigraph_adj]
    exact C.valid (hD.toSimpleGraphInclusive_adj_of_adj huv)

/-- Definitional unfolding of `Digraph.homLooplessCompleteDigraphOfColoring`. -/
theorem homLooplessCompleteDigraphOfColoring_def {D : Digraph V} (hD : D.IsLoopless) {n : ℕ}
    (C : D.toSimpleGraphInclusive.Coloring (Fin n)) :
    (homLooplessCompleteDigraphOfColoring hD C : V → Fin n) = C := by rfl

/-- Evaluation of `Digraph.homLooplessCompleteDigraphOfColoring` on a vertex. -/
@[simp, grind =]
theorem homLooplessCompleteDigraphOfColoring_apply {D : Digraph V} (hD : D.IsLoopless) {n : ℕ}
    (C : D.toSimpleGraphInclusive.Coloring (Fin n)) (v : V) :
    homLooplessCompleteDigraphOfColoring hD C v = C v := by rfl

/-- A digraph homomorphism `D → looplessCompleteDigraph n` yields a `Fin n`-coloring of
`D.toSimpleGraphInclusive`. -/
def coloringOfHomLooplessCompleteDigraph {D : Digraph V} {n : ℕ}
    (φ : D.Hom (looplessCompleteDigraph n)) :
    D.toSimpleGraphInclusive.Coloring (Fin n) :=
  SimpleGraph.Coloring.mk φ fun huv ↦ by
    rcases huv.2 with h | h
    · exact (looplessCompleteDigraph_adj n _ _).mp (φ.map_rel h)
    · exact ((looplessCompleteDigraph_adj n _ _).mp (φ.map_rel h)).symm

/-- Evaluation of `Digraph.coloringOfHomLooplessCompleteDigraph` on a vertex. -/
@[simp, grind =]
theorem coloringOfHomLooplessCompleteDigraph_apply {D : Digraph V} {n : ℕ}
    (φ : D.Hom (looplessCompleteDigraph n)) (v : V) :
    coloringOfHomLooplessCompleteDigraph φ v = φ v := by rfl

/-- For a loopless digraph `D`, `n`-colorability of `D.toSimpleGraphInclusive` is equivalent to
the existence of a digraph homomorphism into `looplessCompleteDigraph n`. -/
theorem colorable_toSimpleGraphInclusive_iff_nonempty_hom {D : Digraph V} (hD : D.IsLoopless)
    (n : ℕ) :
    D.toSimpleGraphInclusive.Colorable n ↔ Nonempty (D.Hom (looplessCompleteDigraph n)) :=
  ⟨fun ⟨C⟩ ↦ ⟨homLooplessCompleteDigraphOfColoring hD C⟩,
    fun ⟨φ⟩ ↦ ⟨coloringOfHomLooplessCompleteDigraph φ⟩⟩

end LineDigraphBasic

section BinaryStepDown

variable {V : Type*}

private theorem exists_lt_testBit_ne {s a b : ℕ} (ha : a < 2 ^ s) (hb : b < 2 ^ s) (hne : a ≠ b) :
    ∃ i, i < s ∧ a.testBit i ≠ b.testBit i := by
  by_contra h
  push Not at h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < s
  · exact h i hi
  · have hle : 2 ^ s ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hle)]

private theorem two_mul_add_toNat_inj {i₁ i₂ : ℕ} {b₁ b₂ : Bool}
    (h : 2 * i₁ + b₁.toNat = 2 * i₂ + b₂.toNat) : i₁ = i₂ ∧ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp at h ⊢ <;> omega

/-- **Erdős–Hajnal / Harner–Entringer binary step-down coloring**: given a `Fin (2 ^ s)`-coloring
`C` of a loopless digraph `D`, color each arc `(u, v)` by `(i, bit_i(C u))` (encoded in
`Fin (2 * s)`), where `i < s` is the least bit position at which `C u` and `C v` differ. -/
def lineDigraphColoringOfTwoPow {D : Digraph V} (hD : D.IsLoopless) {s : ℕ}
    (C : D.toSimpleGraphInclusive.Coloring (Fin (2 ^ s))) :
    D.arcLineDigraph.toSimpleGraphInclusive.Coloring (Fin (2 * s)) :=
  let bitIdx (e : D.arcSet) :
      ∃ i, i < s ∧ (C e.1.1).val.testBit i ≠ (C e.1.2).val.testBit i :=
    exists_lt_testBit_ne (C e.1.1).isLt (C e.1.2).isLt
      (Fin.val_ne_of_ne (C.valid (hD.toSimpleGraphInclusive_adj_of_adj e.2)))
  let colorFn (e : D.arcSet) : Fin (2 * s) :=
    let i := Nat.find (bitIdx e)
    let hi : i < s := (Nat.find_spec (bitIdx e)).1
    let b : Bool := (C e.1.1).val.testBit i
    ⟨2 * i + b.toNat, by cases b <;> simp <;> omega⟩
  have hdir : ∀ {e₁ e₂ : D.arcSet}, e₁.1.2 = e₂.1.1 → colorFn e₁ ≠ colorFn e₂ := by
    intro e₁ e₂ hmatch hEq
    have hval := congrArg Fin.val hEq
    obtain ⟨hiEq, hbEq⟩ := two_mul_add_toNat_inj hval
    have hne : (C e₁.1.1).val.testBit (Nat.find (bitIdx e₁)) ≠
        (C e₁.1.2).val.testBit (Nat.find (bitIdx e₁)) := (Nat.find_spec (bitIdx e₁)).2
    have hbit : (C e₁.1.2).val.testBit (Nat.find (bitIdx e₁)) =
        (C e₂.1.1).val.testBit (Nat.find (bitIdx e₂)) :=
      (congrArg (fun x ↦ (C x).val.testBit (Nat.find (bitIdx e₁))) hmatch).trans
        (congrArg (C e₂.1.1).val.testBit hiEq)
    exact hne (hbEq.trans hbit.symm)
  SimpleGraph.Coloring.mk colorFn fun {e₁ e₂} hadj ↦ by
    rcases (hD.lineDigraph_toSimpleGraphInclusive_adj e₁ e₂).mp hadj with h | h
    · exact hdir h
    · exact (hdir h).symm

/-- If a loopless digraph `D` is `2 ^ s`-colorable, then its line digraph `D.arcLineDigraph` is
`(2 * s)`-colorable. -/
theorem colorable_lineDigraph_two_mul_of_two_pow {D : Digraph V} (hD : D.IsLoopless) {s : ℕ}
    (hC : D.toSimpleGraphInclusive.Colorable (2 ^ s)) :
    D.arcLineDigraph.toSimpleGraphInclusive.Colorable (2 * s) :=
  let ⟨C⟩ := hC
  ⟨lineDigraphColoringOfTwoPow hD C⟩

/-- Chromatic-number form of the binary step-down inequality: if `D` is loopless and
`χ(D) ≤ 2 ^ s`, then `χ(D.arcLineDigraph) ≤ 2 * s`. -/
theorem chromaticNumber_lineDigraph_le_two_mul_of_le_two_pow {D : Digraph V} (hD : D.IsLoopless)
    {s : ℕ} (h : D.toSimpleGraphInclusive.chromaticNumber ≤ (2 ^ s : ℕ)) :
    D.arcLineDigraph.toSimpleGraphInclusive.chromaticNumber ≤ (2 * s : ℕ) := by
  rw [SimpleGraph.chromaticNumber_le_iff_colorable] at h ⊢
  exact colorable_lineDigraph_two_mul_of_two_pow hD h

/-- Logarithmic upper bound on line digraph colorability: if a loopless digraph `D` is
`n`-colorable, then `D.arcLineDigraph` is `(2 * Nat.clog 2 n)`-colorable. -/
theorem colorable_lineDigraph_two_mul_clog {D : Digraph V} (hD : D.IsLoopless) {n : ℕ}
    (hC : D.toSimpleGraphInclusive.Colorable n) :
    D.arcLineDigraph.toSimpleGraphInclusive.Colorable (2 * Nat.clog 2 n) :=
  colorable_lineDigraph_two_mul_of_two_pow hD
    (hC.mono (Nat.le_pow_clog (by decide : 1 < 2) n))

end BinaryStepDown

section HarnerEntringer

variable {V : Type*}

private theorem le_choose_of_colorable_lineDigraph {n k : ℕ}
    (hC : (looplessCompleteDigraph n).arcLineDigraph.toSimpleGraphInclusive.Colorable k) :
    n ≤ k.choose (k / 2) := by
  classical
  obtain ⟨C⟩ := hC
  let outColors : Fin n → Finset (Fin k) := fun x ↦
    Finset.univ.filter fun c ↦
      ∃ (y : Fin n) (h : x ≠ y), C ⟨(x, y), (looplessCompleteDigraph_adj n x y).mpr h⟩ = c
  have hnot_sub : ∀ {x y : Fin n}, x ≠ y → ¬ outColors x ⊆ outColors y := by
    intro x y hxy hsub
    let e₁ : (looplessCompleteDigraph n).arcSet :=
      ⟨(x, y), (looplessCompleteDigraph_adj n x y).mpr hxy⟩
    have hc_in_x : C e₁ ∈ outColors x := by
      simp only [outColors, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨y, hxy, rfl⟩
    have hc_in_y := hsub hc_in_x
    simp only [outColors, Finset.mem_filter, Finset.mem_univ, true_and] at hc_in_y
    obtain ⟨z, hyz, hce₂⟩ := hc_in_y
    let e₂ : (looplessCompleteDigraph n).arcSet :=
      ⟨(y, z), (looplessCompleteDigraph_adj n y z).mpr hyz⟩
    have hadj : (looplessCompleteDigraph n).arcLineDigraph.toSimpleGraphInclusive.Adj e₁ e₂ :=
      ((isLoopless_looplessCompleteDigraph n).lineDigraph_toSimpleGraphInclusive_adj e₁ e₂).mpr
        (Or.inl rfl)
    exact C.valid hadj hce₂.symm
  have hinj : Function.Injective outColors := by
    intro x y hxy
    by_contra hne
    exact hnot_sub hne (by rw [hxy])
  let 𝒜 : Finset (Finset (Fin k)) := Finset.univ.image outColors
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin k))) := by
    intro s hs t ht hne
    simp only [𝒜, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hs ht
    obtain ⟨x, rfl⟩ := hs
    obtain ⟨y, rfl⟩ := ht
    exact hnot_sub (fun hxy ↦ hne (congrArg outColors hxy))
  have hsperner := hanti.sperner
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin] at hsperner
  exact hsperner

private theorem colorable_lineDigraph_of_le_choose {n k : ℕ} (h : n ≤ k.choose (k / 2)) :
    (looplessCompleteDigraph n).arcLineDigraph.toSimpleGraphInclusive.Colorable k := by
  let L : Finset (Finset (Fin k)) := Finset.powersetCard (k / 2) Finset.univ
  have hcard : Fintype.card (Fin n) ≤ Fintype.card {s : Finset (Fin k) // s ∈ L} := by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    exact h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hsdiff_ne : ∀ e : (looplessCompleteDigraph n).arcSet,
      ((f e.1.1).1 \ (f e.1.2).1).Nonempty := by
    intro e
    have hne_v : e.1.1 ≠ e.1.2 := (looplessCompleteDigraph_adj n _ _).mp e.2
    have hne_s : (f e.1.1).1 ≠ (f e.1.2).1 := fun heq ↦
      hne_v (f.injective (Subtype.ext heq))
    have hcard₁ : (f e.1.1).1.card = k / 2 := (Finset.mem_powersetCard.mp (f e.1.1).2).2
    have hcard₂ : (f e.1.2).1.card = k / 2 := (Finset.mem_powersetCard.mp (f e.1.2).2).2
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hne_s (Finset.eq_of_subset_of_card_le hsub (by omega))
  let colorFn (e : (looplessCompleteDigraph n).arcSet) : Fin k :=
    ((f e.1.1).1 \ (f e.1.2).1).min' (hsdiff_ne e)
  have hdir : ∀ {e₁ e₂ : (looplessCompleteDigraph n).arcSet},
      e₁.1.2 = e₂.1.1 → colorFn e₁ ≠ colorFn e₂ := by
    intro e₁ e₂ hmatch hEq
    have hmem₁ := Finset.min'_mem _ (hsdiff_ne e₁)
    have hmem₂ := Finset.min'_mem _ (hsdiff_ne e₂)
    have hnotin : colorFn e₁ ∉ (f e₁.1.2).1 := (Finset.mem_sdiff.mp hmem₁).2
    have hin : colorFn e₂ ∈ (f e₂.1.1).1 := (Finset.mem_sdiff.mp hmem₂).1
    rw [← hmatch, ← hEq] at hin
    exact hnotin hin
  exact ⟨SimpleGraph.Coloring.mk colorFn fun {e₁ e₂} hadj ↦ by
    rcases ((isLoopless_looplessCompleteDigraph n).lineDigraph_toSimpleGraphInclusive_adj
      e₁ e₂).mp hadj with h | h
    · exact hdir h
    · exact (hdir h).symm⟩

/-- **Harner–Entringer / Poljak–Rödl characterization**: the line digraph of the loopless complete
digraph on `n` vertices is `k`-colorable if and only if `n ≤ k.choose (k / 2)`. -/
theorem colorable_lineDigraph_looplessCompleteDigraph_iff (n k : ℕ) :
    (looplessCompleteDigraph n).arcLineDigraph.toSimpleGraphInclusive.Colorable k ↔
      n ≤ k.choose (k / 2) :=
  ⟨le_choose_of_colorable_lineDigraph, colorable_lineDigraph_of_le_choose⟩

/-- Chromatic-number form of the Harner–Entringer characterization on `looplessCompleteDigraph n`.
-/
theorem chromaticNumber_lineDigraph_looplessCompleteDigraph_le_iff (n k : ℕ) :
    (looplessCompleteDigraph n).arcLineDigraph.toSimpleGraphInclusive.chromaticNumber ≤ k ↔
      n ≤ k.choose (k / 2) := by
  rw [SimpleGraph.chromaticNumber_le_iff_colorable,
    colorable_lineDigraph_looplessCompleteDigraph_iff]

/-- If a loopless digraph `D` is `k.choose (k / 2)`-colorable, then its line digraph
`D.arcLineDigraph` is `k`-colorable. -/
theorem colorable_lineDigraph_of_choose {D : Digraph V} (hD : D.IsLoopless) {k : ℕ}
    (hC : D.toSimpleGraphInclusive.Colorable (k.choose (k / 2))) :
    D.arcLineDigraph.toSimpleGraphInclusive.Colorable k := by
  obtain ⟨φ⟩ := (colorable_toSimpleGraphInclusive_iff_nonempty_hom hD _).mp hC
  have hK :
      (looplessCompleteDigraph (k.choose (k / 2))).arcLineDigraph.toSimpleGraphInclusive.Colorable
        k :=
    (colorable_lineDigraph_looplessCompleteDigraph_iff _ _).mpr le_rfl
  exact hK.of_hom
    (φ.lineDigraph.toSimpleGraphInclusive (isLoopless_looplessCompleteDigraph _).lineDigraph)

/-- Chromatic-number form of the Harner–Entringer upper bound: if `D` is loopless and
`χ(D) ≤ k.choose (k / 2)`, then `χ(D.arcLineDigraph) ≤ k`. -/
theorem chromaticNumber_lineDigraph_le_of_le_choose {D : Digraph V} (hD : D.IsLoopless) {k : ℕ}
    (h : D.toSimpleGraphInclusive.chromaticNumber ≤ (k.choose (k / 2) : ℕ)) :
    D.arcLineDigraph.toSimpleGraphInclusive.chromaticNumber ≤ k := by
  rw [SimpleGraph.chromaticNumber_le_iff_colorable] at h ⊢
  exact colorable_lineDigraph_of_choose hD h

end HarnerEntringer

section PoljakSchmerl

variable {V : Type*}

private def avoidPairColor (a c : Fin 4) : Fin 3 :=
  if a ≠ 0 ∧ c ≠ 0 then 0
  else if a ≠ 1 ∧ c ≠ 1 then 1
  else 2

private theorem avoidPairColor_ne_left {a c : Fin 4} (ha : a ≠ 3) :
    (avoidPairColor a c).val ≠ a.val := by
  fin_cases a <;> fin_cases c <;> decide

private theorem avoidPairColor_ne_right {a c : Fin 4} (hc : c ≠ 3) :
    (avoidPairColor a c).val ≠ c.val := by
  fin_cases a <;> fin_cases c <;> decide

private def poljakSchmerlColorFn (p : (looplessCompleteDigraph 4).arcLineDigraph.arcSet) : Fin 3 :=
  if hb : p.1.1.1.2 ≠ 3 then
    ⟨p.1.1.1.2.val, by omega⟩
  else
    avoidPairColor p.1.1.1.1 p.1.2.1.2

private theorem poljakSchmerlColorFn_valid_dir
    {p q : (looplessCompleteDigraph 4).arcLineDigraph.arcSet} (hpq : p.1.2 = q.1.1) :
    poljakSchmerlColorFn p ≠ poljakSchmerlColorFn q := by
  have hb_eq : p.1.1.1.2 = q.1.1.1.1 := by
    have hp : p.1.1.1.2 = p.1.2.1.1 := p.2
    rw [hp, hpq]
  have hc_eq : p.1.2.1.2 = q.1.1.1.2 := by rw [hpq]
  have hbc : p.1.1.1.2 ≠ q.1.1.1.2 := by
    rw [← hc_eq]
    have hp : p.1.1.1.2 = p.1.2.1.1 := p.2
    rw [hp]
    exact (looplessCompleteDigraph_adj 4 _ _).mp p.1.2.2
  dsimp only [poljakSchmerlColorFn]
  by_cases hb : p.1.1.1.2 ≠ 3 <;> by_cases hc : q.1.1.1.2 ≠ 3
  · rw [dite_eq_left_of_eq_true (eq_true hb), dite_eq_left_of_eq_true (eq_true hc)]
    intro hEq
    exact hbc (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) hEq))
  · rw [dite_eq_left_of_eq_true (eq_true hb), dite_eq_right_of_eq_false (eq_false hc)]
    intro hEq
    have hval : p.1.1.1.2.val = (avoidPairColor q.1.1.1.1 q.1.2.1.2).val :=
      congrArg (Fin.val : Fin 3 → ℕ) hEq
    rw [hb_eq] at hval hb
    exact avoidPairColor_ne_left hb hval.symm
  · rw [dite_eq_right_of_eq_false (eq_false hb), dite_eq_left_of_eq_true (eq_true hc)]
    intro hEq
    have hval : (avoidPairColor p.1.1.1.1 p.1.2.1.2).val = q.1.1.1.2.val :=
      congrArg (Fin.val : Fin 3 → ℕ) hEq
    rw [← hc_eq] at hval hc
    exact avoidPairColor_ne_right hc hval
  · push Not at hb hc
    exact False.elim (hbc (hb.trans hc.symm))

/-- **Poljak–Schmerl explicit `3`-coloring of `∂²(K₄)`**: maps a directed `2`-path `(a, b, c)`
in `looplessCompleteDigraph 4` to `b` when `b ≠ 3`, and to the least color in `{0, 1, 2} \ {a, c}`
when `b = 3`. -/
def doubleLineDigraphLooplessCompleteDigraphFourColoring :
    (looplessCompleteDigraph 4).arcLineDigraph.arcLineDigraph.toSimpleGraphInclusive.Coloring
      (Fin 3) :=
  SimpleGraph.Coloring.mk poljakSchmerlColorFn fun {p q} hadj ↦ by
    have hL : (looplessCompleteDigraph 4).arcLineDigraph.IsLoopless :=
      (isLoopless_looplessCompleteDigraph 4).lineDigraph
    rcases (hL.lineDigraph_toSimpleGraphInclusive_adj p q).mp hadj with h | h
    · exact poljakSchmerlColorFn_valid_dir h
    · exact (poljakSchmerlColorFn_valid_dir h).symm

/-- The double line digraph of `looplessCompleteDigraph 4` is `3`-colorable. -/
theorem colorable_doubleLineDigraph_looplessCompleteDigraph_four :
    (looplessCompleteDigraph 4).arcLineDigraph.arcLineDigraph.toSimpleGraphInclusive.Colorable 3 :=
  ⟨doubleLineDigraphLooplessCompleteDigraphFourColoring⟩

/-- The double line digraph of `looplessCompleteDigraph 4` has chromatic number exactly `3`. -/
theorem chromaticNumber_doubleLineDigraph_looplessCompleteDigraph_four :
    (looplessCompleteDigraph 4).arcLineDigraph.arcLineDigraph.toSimpleGraphInclusive.chromaticNumber
      = 3 := by
  let G := (looplessCompleteDigraph 4).arcLineDigraph.arcLineDigraph.toSimpleGraphInclusive
  have hle : G.chromaticNumber ≤ 3 :=
    colorable_doubleLineDigraph_looplessCompleteDigraph_four.chromaticNumber_le
  have hge : 3 ≤ G.chromaticNumber := by
    let e01 : (looplessCompleteDigraph 4).arcSet := ⟨(0, 1), by simp⟩
    let e12 : (looplessCompleteDigraph 4).arcSet := ⟨(1, 2), by simp⟩
    let e20 : (looplessCompleteDigraph 4).arcSet := ⟨(2, 0), by simp⟩
    let p0 : (looplessCompleteDigraph 4).arcLineDigraph.arcSet := ⟨(e01, e12), rfl⟩
    let p1 : (looplessCompleteDigraph 4).arcLineDigraph.arcSet := ⟨(e12, e20), rfl⟩
    let p2 : (looplessCompleteDigraph 4).arcLineDigraph.arcSet := ⟨(e20, e01), rfl⟩
    let f : Fin 3 → (looplessCompleteDigraph 4).arcLineDigraph.arcSet
      | 0 => p0
      | 1 => p1
      | 2 => p2
    have hL : (looplessCompleteDigraph 4).arcLineDigraph.IsLoopless :=
      (isLoopless_looplessCompleteDigraph 4).lineDigraph
    refine SimpleGraph.le_chromaticNumber_of_pairwise_adj (by simp) f fun i j hij ↦ ?_
    dsimp only
    rw [hL.lineDigraph_toSimpleGraphInclusive_adj]
    fin_cases i <;> fin_cases j <;> simp [f, p0, p1, p2] at hij ⊢
  exact le_antisymm hle hge

/-- Explicit computable `Fin 3`-coloring of `D.arcLineDigraph.arcLineDigraph.toSimpleGraphInclusive`
constructed from any `Fin 4`-coloring of a loopless digraph `D`. -/
def doubleLineDigraphColoringOfFourColoring {D : Digraph V} (hD : D.IsLoopless)
    (C : D.toSimpleGraphInclusive.Coloring (Fin 4)) :
    D.arcLineDigraph.arcLineDigraph.toSimpleGraphInclusive.Coloring (Fin 3) :=
  doubleLineDigraphLooplessCompleteDigraphFourColoring.comap
    ((homLooplessCompleteDigraphOfColoring hD C).lineDigraph.lineDigraph.toSimpleGraphInclusive
      (isLoopless_looplessCompleteDigraph 4).lineDigraph.lineDigraph)

/-- Every `4`-colorable loopless digraph has a `3`-colorable double line digraph. -/
theorem colorable_doubleLineDigraph_three_of_four {D : Digraph V} (hD : D.IsLoopless)
    (hC : D.toSimpleGraphInclusive.Colorable 4) :
    D.arcLineDigraph.arcLineDigraph.toSimpleGraphInclusive.Colorable 3 :=
  let ⟨C⟩ := hC
  ⟨doubleLineDigraphColoringOfFourColoring hD C⟩

/-- Chromatic-number form of the Poljak–Schmerl transfer: if `D` is loopless and `χ(D) ≤ 4`,
then `χ(D.arcLineDigraph.arcLineDigraph) ≤ 3`. -/
theorem chromaticNumber_doubleLineDigraph_le_three_of_le_four {D : Digraph V} (hD : D.IsLoopless)
    (h : D.toSimpleGraphInclusive.chromaticNumber ≤ 4) :
    D.arcLineDigraph.arcLineDigraph.toSimpleGraphInclusive.chromaticNumber ≤ 3 := by
  have h4 : D.toSimpleGraphInclusive.chromaticNumber ≤ (4 : ℕ) := h
  rw [SimpleGraph.chromaticNumber_le_iff_colorable] at h4
  exact (colorable_doubleLineDigraph_three_of_four hD h4).chromaticNumber_le

end PoljakSchmerl

section SmallWitnesses

/-- The line digraph of `looplessCompleteDigraph 4` is not `3`-colorable. -/
theorem not_colorable_lineDigraph_looplessCompleteDigraph_four_three :
    ¬ (looplessCompleteDigraph 4).arcLineDigraph.toSimpleGraphInclusive.Colorable 3 := by
  rw [colorable_lineDigraph_looplessCompleteDigraph_iff]
  decide

/-- The line digraph of `looplessCompleteDigraph 4` has chromatic number `4`. -/
theorem chromaticNumber_lineDigraph_looplessCompleteDigraph_four :
    (looplessCompleteDigraph 4).arcLineDigraph.toSimpleGraphInclusive.chromaticNumber = 4 := by
  rw [show (4 : ℕ∞) = (3 : ℕ) + 1 by rfl,
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable,
    colorable_lineDigraph_looplessCompleteDigraph_iff,
    colorable_lineDigraph_looplessCompleteDigraph_iff]
  decide

/-- The line digraph of `looplessCompleteDigraph 2` has chromatic number `2`. -/
theorem chromaticNumber_lineDigraph_looplessCompleteDigraph_two :
    (looplessCompleteDigraph 2).arcLineDigraph.toSimpleGraphInclusive.chromaticNumber = 2 := by
  rw [show (2 : ℕ∞) = (1 : ℕ) + 1 by rfl,
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable,
    colorable_lineDigraph_looplessCompleteDigraph_iff,
    colorable_lineDigraph_looplessCompleteDigraph_iff]
  decide

/-- The line digraph of `looplessCompleteDigraph 3` has chromatic number `3`. -/
theorem chromaticNumber_lineDigraph_looplessCompleteDigraph_three :
    (looplessCompleteDigraph 3).arcLineDigraph.toSimpleGraphInclusive.chromaticNumber = 3 := by
  rw [show (3 : ℕ∞) = (2 : ℕ) + 1 by rfl,
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable,
    colorable_lineDigraph_looplessCompleteDigraph_iff,
    colorable_lineDigraph_looplessCompleteDigraph_iff]
  decide

/-- The line digraph of `looplessCompleteDigraph 6` has chromatic number `4`. -/
theorem chromaticNumber_lineDigraph_looplessCompleteDigraph_six :
    (looplessCompleteDigraph 6).arcLineDigraph.toSimpleGraphInclusive.chromaticNumber = 4 := by
  rw [show (4 : ℕ∞) = (3 : ℕ) + 1 by rfl,
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable,
    colorable_lineDigraph_looplessCompleteDigraph_iff,
    colorable_lineDigraph_looplessCompleteDigraph_iff]
  decide

/-- Separation witness: there exists a finite `4`-colorable loopless digraph whose line digraph
is not `3`-colorable, whereas its double line digraph is `3`-colorable. -/
theorem exists_four_colorable_lineDigraph_not_three_colorable :
    ∃ D : Digraph (Fin 4),
      D.IsLoopless ∧
        D.toSimpleGraphInclusive.Colorable 4 ∧
        ¬ D.arcLineDigraph.toSimpleGraphInclusive.Colorable 3 ∧
        D.arcLineDigraph.arcLineDigraph.toSimpleGraphInclusive.Colorable 3 :=
  ⟨looplessCompleteDigraph 4,
    isLoopless_looplessCompleteDigraph 4,
    SimpleGraph.colorable_of_fintype _,
    not_colorable_lineDigraph_looplessCompleteDigraph_four_three,
    colorable_doubleLineDigraph_looplessCompleteDigraph_four⟩

end SmallWitnesses

end Digraph
