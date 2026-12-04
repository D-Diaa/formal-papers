module

public import PaperLib.Combinatorics.Grid.ToroidalRect

/-!
# Composable Two-Step Empty Rectangle Pairs

This module formalizes composable two-step pairs of empty toroidal rectangles on the $n \times n$
discrete torus together with their source and destination grid states, endpoint extensionality,
combined square and marking multiplicities, cyclic-shift, coordinate-transpose, and $180^\circ$
reversal symmetries, loop boundary characterization (`p.dst = p.src`), and finite hom-sets of
composable empty pairs between two grid states.

## Main declarations

- `Combinatorics.Grid.IsEmptyRectPair`, `Combinatorics.Grid.EmptyRectPair`: composable two-step
  pairs of empty toroidal rectangles `(fst, snd)` with `snd.src = fst.dst`.
- `Combinatorics.Grid.EmptyRectPair.src`, `Combinatorics.Grid.EmptyRectPair.dst`,
  `Combinatorics.Grid.EmptyRectPair.ext_endpoints`: source and destination grid states and
  four-column endpoint extensionality.
- `Combinatorics.Grid.EmptyRectPair.pairSquareMult`,
  `Combinatorics.Grid.EmptyRectPair.pairMarkingCount`: combined square multiplicity (valued in
  `{0, 1, 2}`) and combined marking count.
- `Combinatorics.Grid.EmptyRectPair.shift`, `Combinatorics.Grid.EmptyRectPair.transpose`,
  `Combinatorics.Grid.EmptyRectPair.rev`: simultaneous cyclic translation, coordinate transpose,
  and $180^\circ$ grid rotation symmetries.
- `Combinatorics.Grid.EmptyRectPair.dst_eq_src_iff`,
  `Combinatorics.Grid.emptyRectPairsBetween`: loop boundary column characterization and finite set
  of composable two-step empty pairs between two grid states.
-/

@[expose] public section

section EmptyRectPair

namespace Combinatorics.Grid

/-- Predicate asserting that `(r₁, r₂)` is a composable two-step pair of empty toroidal
rectangles, meaning `r₂.src = r₁.dst` and both `r₁` and `r₂` have empty interior with respect to
their source states. -/
def IsEmptyRectPair {n : ℕ} (r₁ r₂ : ToroidalRect n) : Prop :=
  r₂.src = r₁.dst ∧ r₁.IsEmpty ∧ r₂.IsEmpty

/-- Definitional expansion of `Combinatorics.Grid.IsEmptyRectPair`. -/
lemma isEmptyRectPair_def {n : ℕ} (r₁ r₂ : ToroidalRect n) :
    IsEmptyRectPair r₁ r₂ = (r₂.src = r₁.dst ∧ r₁.IsEmpty ∧ r₂.IsEmpty) := rfl

/-- Characterization of `Combinatorics.Grid.IsEmptyRectPair`. -/
@[simp, grind =] lemma isEmptyRectPair_iff {n : ℕ} {r₁ r₂ : ToroidalRect n} :
    IsEmptyRectPair r₁ r₂ ↔ r₂.src = r₁.dst ∧ r₁.IsEmpty ∧ r₂.IsEmpty := Iff.rfl

/-- Decidability of `Combinatorics.Grid.IsEmptyRectPair`. -/
instance instDecidableIsEmptyRectPair {n : ℕ} (r₁ r₂ : ToroidalRect n) :
    Decidable (IsEmptyRectPair r₁ r₂) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A composable two-step pair of empty toroidal rectangles `(fst, snd)` satisfying `snd.src =
fst.dst`. -/
@[ext]
structure EmptyRectPair (n : ℕ) where
  /-- First empty toroidal rectangle in the two-step decomposition. -/
  fst : ToroidalRect n
  /-- Second empty toroidal rectangle in the two-step decomposition. -/
  snd : ToroidalRect n
  /-- Composability condition `snd.src = fst.dst`. -/
  snd_src : snd.src = fst.dst
  /-- Emptiness of the first rectangle `fst`. -/
  fst_isEmpty : fst.IsEmpty
  /-- Emptiness of the second rectangle `snd`. -/
  snd_isEmpty : snd.IsEmpty

namespace EmptyRectPair

variable {n : ℕ}

/-- Source grid state `p.fst.src` of a two-step empty rectangle pair `p`. -/
def src (p : EmptyRectPair n) : Equiv.Perm (Fin n) := p.fst.src

/-- Target grid state `p.snd.dst` of a two-step empty rectangle pair `p`. -/
def dst (p : EmptyRectPair n) : Equiv.Perm (Fin n) := p.snd.dst

/-- Definitional expansion of `Combinatorics.Grid.EmptyRectPair.src`. -/
@[grind =] lemma src_eq (p : EmptyRectPair n) : p.src = p.fst.src := rfl

/-- Definitional expansion of `Combinatorics.Grid.EmptyRectPair.dst`. -/
@[grind =] lemma dst_eq (p : EmptyRectPair n) : p.dst = p.snd.dst := rfl

/-- Source state of a pair constructed via `EmptyRectPair.mk`. -/
@[simp, grind =] lemma mk_src (fst snd : ToroidalRect n) (h1 : snd.src = fst.dst)
    (h2 : fst.IsEmpty) (h3 : snd.IsEmpty) : (EmptyRectPair.mk fst snd h1 h2 h3).src = fst.src :=
  rfl

/-- Destination state of a pair constructed via `EmptyRectPair.mk`. -/
@[simp, grind =] lemma mk_dst (fst snd : ToroidalRect n) (h1 : snd.src = fst.dst)
    (h2 : fst.IsEmpty) (h3 : snd.IsEmpty) : (EmptyRectPair.mk fst snd h1 h2 h3).dst = snd.dst :=
  rfl

/-- Any composable two-step empty rectangle pair on an $n \times n$ grid forces $2 \le n$. -/
lemma grid_two_le (p : EmptyRectPair n) : 2 ≤ n := p.fst.grid_two_le

/-- Two composable empty rectangle pairs are equal whenever they have the same source state and
the same four vertical boundary columns `(fst.west, fst.east, snd.west, snd.east)`. -/
lemma ext_endpoints {p₁ p₂ : EmptyRectPair n} (hsrc : p₁.src = p₂.src)
    (hw₁ : p₁.fst.west = p₂.fst.west) (he₁ : p₁.fst.east = p₂.fst.east)
    (hw₂ : p₁.snd.west = p₂.snd.west) (he₂ : p₁.snd.east = p₂.snd.east) : p₁ = p₂ := by
  have hfst_dst : p₁.fst.dst = p₂.fst.dst := by
    rw [p₁.fst.dst_eq, p₂.fst.dst_eq, ← p₁.src_eq, ← p₂.src_eq, hsrc, hw₁, he₁]
  have hfst : p₁.fst = p₂.fst := ToroidalRect.ext hsrc hfst_dst hw₁ he₁
  have hsnd_src : p₁.snd.src = p₂.snd.src := by rw [p₁.snd_src, p₂.snd_src, hfst]
  have hsnd_dst : p₁.snd.dst = p₂.snd.dst := by
    rw [p₁.snd.dst_eq, p₂.snd.dst_eq, hsnd_src, hw₂, he₂]
  exact EmptyRectPair.ext hfst (ToroidalRect.ext hsnd_src hsnd_dst hw₂ he₂)

/-- Decidable equality on `Combinatorics.Grid.EmptyRectPair n`. -/
@[instance_reducible]
def instDecidableEq (n : ℕ) : DecidableEq (EmptyRectPair n) := fun p₁ p₂ ↦
  if h : p₁.fst = p₂.fst ∧ p₁.snd = p₂.snd then isTrue (EmptyRectPair.ext h.1 h.2)
  else isFalse fun heq ↦ h ⟨heq ▸ rfl, heq ▸ rfl⟩

attribute [instance] instDecidableEq

/-- Canonical equivalence between `EmptyRectPair n` and the subtype of pairs satisfying
`IsEmptyRectPair`. -/
def equivSubtype (n : ℕ) :
    EmptyRectPair n ≃ {p : ToroidalRect n × ToroidalRect n // IsEmptyRectPair p.1 p.2} where
  toFun p := ⟨(p.fst, p.snd), p.snd_src, p.fst_isEmpty, p.snd_isEmpty⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `Combinatorics.Grid.EmptyRectPair.equivSubtype`. -/
lemma equivSubtype_def (n : ℕ) :
    equivSubtype n =
      { toFun := fun p ↦ ⟨(p.fst, p.snd), p.snd_src, p.fst_isEmpty, p.snd_isEmpty⟩
        invFun := fun p ↦ ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

/-- Forward application of `Combinatorics.Grid.EmptyRectPair.equivSubtype`. -/
@[simp, grind =] lemma equivSubtype_apply (p : EmptyRectPair n) :
    equivSubtype n p = ⟨(p.fst, p.snd), p.snd_src, p.fst_isEmpty, p.snd_isEmpty⟩ := rfl

/-- Inverse application of `Combinatorics.Grid.EmptyRectPair.equivSubtype`. -/
@[simp, grind =] lemma equivSubtype_symm_apply
    (p : {p : ToroidalRect n × ToroidalRect n // IsEmptyRectPair p.1 p.2}) :
    (equivSubtype n).symm p = ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2⟩ := rfl

/-- Finite-type instance on `Combinatorics.Grid.EmptyRectPair n`. -/
instance instFintype (n : ℕ) : Fintype (EmptyRectPair n) :=
  Fintype.ofEquiv _ (equivSubtype n).symm

/-- Combined square multiplicity (`0`, `1`, or `2`) of `(col, row)` in a two-step pair `p`. -/
def pairSquareMult (p : EmptyRectPair n) (col row : Fin n) : ℕ :=
  p.fst.squareMult col row + p.snd.squareMult col row

/-- Definitional expansion of `Combinatorics.Grid.EmptyRectPair.pairSquareMult`. -/
lemma pairSquareMult_def (p : EmptyRectPair n) (col row : Fin n) :
    p.pairSquareMult col row = p.fst.squareMult col row + p.snd.squareMult col row := rfl

/-- Indicator-sum expansion of `Combinatorics.Grid.EmptyRectPair.pairSquareMult`. -/
lemma pairSquareMult_eq_ite (p : EmptyRectPair n) (col row : Fin n) :
    p.pairSquareMult col row =
      (if p.fst.ContainsSquare col row then 1 else 0) +
        (if p.snd.ContainsSquare col row then 1 else 0) := by
  rw [pairSquareMult_def, ToroidalRect.squareMult_def, ToroidalRect.squareMult_def]

/-- The combined square multiplicity of any cell `(col, row)` in `p` is at most `2`. -/
lemma pairSquareMult_le_two (p : EmptyRectPair n) (col row : Fin n) :
    p.pairSquareMult col row ≤ 2 := by
  rw [pairSquareMult_eq_ite]; split_ifs <;> omega

/-- Combined marking count `p.fst.markingCount P + p.snd.markingCount P` of a two-step pair `p`. -/
def pairMarkingCount (p : EmptyRectPair n) (P : Equiv.Perm (Fin n)) : ℕ :=
  p.fst.markingCount P + p.snd.markingCount P

/-- Definitional expansion of `Combinatorics.Grid.EmptyRectPair.pairMarkingCount`. -/
lemma pairMarkingCount_def (p : EmptyRectPair n) (P : Equiv.Perm (Fin n)) :
    p.pairMarkingCount P = p.fst.markingCount P + p.snd.markingCount P := rfl

/-- `p.pairMarkingCount P` equals the sum of `p.pairSquareMult c (P c)` over `c : Fin n`. -/
lemma pairMarkingCount_eq_sum (p : EmptyRectPair n) (P : Equiv.Perm (Fin n)) :
    p.pairMarkingCount P = ∑ c : Fin n, p.pairSquareMult c (P c) := by
  rw [pairMarkingCount_def, ToroidalRect.markingCount_eq_sum_squareMult,
    ToroidalRect.markingCount_eq_sum_squareMult, ← Finset.sum_add_distrib]
  rfl

/-- Simultaneous cyclic translation of a two-step empty rectangle pair `p` by `(dc, dr)`. -/
def shift (dc dr : Fin n) (p : EmptyRectPair n) : EmptyRectPair n where
  fst := p.fst.shift dc dr
  snd := p.snd.shift dc dr
  snd_src := by simp [p.snd_src]
  fst_isEmpty := (ToroidalRect.isEmpty_shift dc dr p.fst).mpr p.fst_isEmpty
  snd_isEmpty := (ToroidalRect.isEmpty_shift dc dr p.snd).mpr p.snd_isEmpty

/-- Definitional expansion of `Combinatorics.Grid.EmptyRectPair.shift`. -/
lemma shift_def (dc dr : Fin n) (p : EmptyRectPair n) :
    p.shift dc dr =
      ⟨p.fst.shift dc dr, p.snd.shift dc dr, (p.shift dc dr).snd_src,
        (p.shift dc dr).fst_isEmpty, (p.shift dc dr).snd_isEmpty⟩ := rfl

/-- First rectangle of the cyclically shifted pair `p.shift dc dr`. -/
@[simp, grind =] lemma shift_fst (dc dr : Fin n) (p : EmptyRectPair n) :
    (p.shift dc dr).fst = p.fst.shift dc dr := rfl

/-- Second rectangle of the cyclically shifted pair `p.shift dc dr`. -/
@[simp, grind =] lemma shift_snd (dc dr : Fin n) (p : EmptyRectPair n) :
    (p.shift dc dr).snd = p.snd.shift dc dr := rfl

/-- Source state of the cyclically shifted pair `p.shift dc dr`. -/
@[simp, grind =] lemma shift_src (dc dr : Fin n) (p : EmptyRectPair n) :
    (p.shift dc dr).src = shiftPerm dc dr p.src := rfl

/-- Destination state of the cyclically shifted pair `p.shift dc dr`. -/
@[simp, grind =] lemma shift_dst (dc dr : Fin n) (p : EmptyRectPair n) :
    (p.shift dc dr).dst = shiftPerm dc dr p.dst := rfl

/-- Simultaneous cyclic translation transforms `pairSquareMult` by subtracting `(dc, dr)` from
`(col, row)`. -/
lemma pairSquareMult_shift (dc dr : Fin n) (p : EmptyRectPair n) (col row : Fin n) :
    (p.shift dc dr).pairSquareMult col row = p.pairSquareMult (col - dc) (row - dr) := by
  simp only [pairSquareMult_def, shift_fst, shift_snd, ToroidalRect.squareMult_shift]

/-- Simultaneous cyclic translation preserves `pairMarkingCount` under `shiftPerm dc dr`. -/
@[simp, grind =] lemma pairMarkingCount_shift (dc dr : Fin n) (p : EmptyRectPair n)
    (P : Equiv.Perm (Fin n)) :
    (p.shift dc dr).pairMarkingCount (shiftPerm dc dr P) = p.pairMarkingCount P := by
  simp only [pairMarkingCount_def, shift_fst, shift_snd, ToroidalRect.markingCount_shift]

/-- Coordinate-transpose of a two-step empty rectangle pair `p`. -/
def transpose (p : EmptyRectPair n) : EmptyRectPair n where
  fst := p.fst.transpose
  snd := p.snd.transpose
  snd_src := by simp [p.snd_src]
  fst_isEmpty := ToroidalRect.isEmpty_transpose.mpr p.fst_isEmpty
  snd_isEmpty := ToroidalRect.isEmpty_transpose.mpr p.snd_isEmpty

/-- Definitional expansion of `Combinatorics.Grid.EmptyRectPair.transpose`. -/
lemma transpose_def (p : EmptyRectPair n) :
    p.transpose =
      ⟨p.fst.transpose, p.snd.transpose, p.transpose.snd_src,
        p.transpose.fst_isEmpty, p.transpose.snd_isEmpty⟩ := rfl

/-- First rectangle of the coordinate transpose `p.transpose`. -/
@[simp, grind =] lemma transpose_fst (p : EmptyRectPair n) : p.transpose.fst = p.fst.transpose :=
  rfl

/-- Second rectangle of the coordinate transpose `p.transpose`. -/
@[simp, grind =] lemma transpose_snd (p : EmptyRectPair n) : p.transpose.snd = p.snd.transpose :=
  rfl

/-- Source state of the coordinate transpose `p.transpose`. -/
@[simp, grind =] lemma transpose_src (p : EmptyRectPair n) : p.transpose.src = p.src.symm := rfl

/-- Destination state of the coordinate transpose `p.transpose`. -/
@[simp, grind =] lemma transpose_dst (p : EmptyRectPair n) : p.transpose.dst = p.dst.symm := rfl

/-- Coordinate transpose is an involution on `Combinatorics.Grid.EmptyRectPair n`. -/
@[simp, grind =] lemma transpose_transpose (p : EmptyRectPair n) : p.transpose.transpose = p := by
  ext <;> simp

/-- Coordinate-transpose swaps the column and row arguments of `pairSquareMult`. -/
lemma pairSquareMult_transpose (p : EmptyRectPair n) (col row : Fin n) :
    p.transpose.pairSquareMult col row = p.pairSquareMult row col := by
  simp only [pairSquareMult_def, transpose_fst, transpose_snd, ToroidalRect.squareMult_transpose]

/-- Coordinate-transpose preserves `pairMarkingCount` under inversion of the marking permutation. -/
@[simp, grind =] lemma pairMarkingCount_transpose (p : EmptyRectPair n) (P : Equiv.Perm (Fin n)) :
    p.transpose.pairMarkingCount P.symm = p.pairMarkingCount P := by
  simp only [pairMarkingCount_def, transpose_fst, transpose_snd,
    ToroidalRect.markingCount_transpose]

/-- Order-reversing $180^\circ$ rotation of a two-step empty rectangle pair `p`. -/
def rev (p : EmptyRectPair n) : EmptyRectPair n where
  fst := p.fst.rev
  snd := p.snd.rev
  snd_src := by simp [p.snd_src]
  fst_isEmpty := ToroidalRect.isEmpty_rev.mpr p.fst_isEmpty
  snd_isEmpty := ToroidalRect.isEmpty_rev.mpr p.snd_isEmpty

/-- Definitional expansion of `Combinatorics.Grid.EmptyRectPair.rev`. -/
lemma rev_def (p : EmptyRectPair n) :
    p.rev = ⟨p.fst.rev, p.snd.rev, p.rev.snd_src, p.rev.fst_isEmpty, p.rev.snd_isEmpty⟩ := rfl

/-- First rectangle of the $180^\circ$ rotated pair `p.rev`. -/
@[simp, grind =] lemma rev_fst (p : EmptyRectPair n) : p.rev.fst = p.fst.rev := rfl

/-- Second rectangle of the $180^\circ$ rotated pair `p.rev`. -/
@[simp, grind =] lemma rev_snd (p : EmptyRectPair n) : p.rev.snd = p.snd.rev := rfl

/-- Source state of the $180^\circ$ rotated pair `p.rev`. -/
@[simp, grind =] lemma rev_src (p : EmptyRectPair n) : p.rev.src = revPermState p.src := rfl

/-- Destination state of the $180^\circ$ rotated pair `p.rev`. -/
@[simp, grind =] lemma rev_dst (p : EmptyRectPair n) : p.rev.dst = revPermState p.dst := rfl

/-- $180^\circ$ rotation `Combinatorics.Grid.EmptyRectPair.rev` is an involution. -/
@[simp, grind =] lemma rev_rev (p : EmptyRectPair n) : p.rev.rev = p := by ext <;> simp

/-- Order-reversing $180^\circ$ rotation commutes with coordinate-transpose on
`EmptyRectPair n`. -/
lemma rev_transpose (p : EmptyRectPair n) : p.rev.transpose = p.transpose.rev := by
  ext <;> simp [ToroidalRect.rev_transpose]

/-- Order-reversing $180^\circ$ rotation transforms `pairSquareMult` via `(finRotate n).symm` and
`Fin.rev`. -/
lemma pairSquareMult_rev (p : EmptyRectPair n) (col row : Fin n) :
    p.rev.pairSquareMult col row =
      p.pairSquareMult ((finRotate n).symm col.rev) ((finRotate n).symm row.rev) := by
  simp only [pairSquareMult_def, rev_fst, rev_snd, ToroidalRect.squareMult_rev]

/-- The destination state `p.dst` equals `p.src` right-multiplied by the two rectangle
transpositions. -/
lemma dst_eq_mul_swap_mul_swap (p : EmptyRectPair n) :
    p.dst = p.src * Equiv.swap p.fst.west p.fst.east * Equiv.swap p.snd.west p.snd.east := by
  rw [dst_eq, p.snd.dst_eq, p.snd_src, p.fst.dst_eq, src_eq]

/-- A two-step empty pair `p : EmptyRectPair n` satisfies `p.dst = p.src` if and only if `p.fst`
and `p.snd` share the same unordered pair of vertical boundary columns. -/
lemma dst_eq_src_iff (p : EmptyRectPair n) :
    p.dst = p.src ↔ (p.snd.west = p.fst.west ∧ p.snd.east = p.fst.east) ∨
        (p.snd.west = p.fst.east ∧ p.snd.east = p.fst.west) := by
  constructor
  · intro hz
    have hmul := p.dst_eq_mul_swap_mul_swap; rw [hz] at hmul
    have hsw : ∀ k : Fin n,
        Equiv.swap p.fst.west p.fst.east (Equiv.swap p.snd.west p.snd.east k) = k := fun k ↦
      p.src.injective (by simpa [Equiv.Perm.mul_apply] using (congrArg (fun f ↦ f k) hmul).symm)
    have h1 : Equiv.swap p.fst.west p.fst.east p.snd.west = p.snd.east := by
      have := congrArg (Equiv.swap p.fst.west p.fst.east) (hsw p.snd.west); simpa using this.symm
    by_cases hw : p.snd.west = p.fst.west
    · rw [hw, Equiv.swap_apply_left] at h1; exact Or.inl ⟨hw, h1.symm⟩
    · by_cases he : p.snd.west = p.fst.east
      · rw [he, Equiv.swap_apply_right] at h1; exact Or.inr ⟨he, h1.symm⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hw he] at h1; exact absurd h1 p.snd.west_ne_east
  · rintro (⟨hw, he⟩ | ⟨hw, he⟩)
    · rw [p.dst_eq_mul_swap_mul_swap, hw, he]; ext k; simp
    · rw [p.dst_eq_mul_swap_mul_swap, hw, he, Equiv.swap_comm]; ext k; simp

/-- Coordinate transpose preserves non-loopness `p.dst ≠ p.src`. -/
lemma dst_ne_src_transpose {p : EmptyRectPair n} (h : p.dst ≠ p.src) :
    p.transpose.dst ≠ p.transpose.src := fun heq ↦ h (by simpa using congrArg Equiv.symm heq)

/-- $180^\circ$ rotation preserves non-loopness `p.dst ≠ p.src`. -/
lemma dst_ne_src_rev {p : EmptyRectPair n} (h : p.dst ≠ p.src) :
    p.rev.dst ≠ p.rev.src := fun heq ↦ h (by simpa using congrArg revPermState heq)

end EmptyRectPair

/-- The finite set of composable two-step empty toroidal rectangle pairs from `x` to `z`. -/
def emptyRectPairsBetween {n : ℕ} (x z : Equiv.Perm (Fin n)) : Finset (EmptyRectPair n) :=
  Finset.univ.filter fun p ↦ p.src = x ∧ p.dst = z

/-- Definitional expansion of `Combinatorics.Grid.emptyRectPairsBetween`. -/
lemma emptyRectPairsBetween_def {n : ℕ} (x z : Equiv.Perm (Fin n)) :
    emptyRectPairsBetween x z = Finset.univ.filter fun p ↦ p.src = x ∧ p.dst = z := rfl

/-- Membership characterization for `Combinatorics.Grid.emptyRectPairsBetween`. -/
@[simp, grind =] lemma mem_emptyRectPairsBetween {n : ℕ} {x z : Equiv.Perm (Fin n)}
    {p : EmptyRectPair n} :
    p ∈ emptyRectPairsBetween x z ↔ p.src = x ∧ p.dst = z := by simp [emptyRectPairsBetween]

/-- Non-vacuity witness on the $3 \times 3$ discrete torus: `ToroidalRect 3` is nontrivial and
admits composable empty rectangles `r₁, r₂` with `r₂.dst ≠ r₁.src` satisfying
`IsEmptyRectPair r₁ r₂`. -/
lemma exists_isEmptyRectPair :
    Nontrivial (ToroidalRect 3) ∧
      ∃ r₁ r₂ : ToroidalRect 3, r₂.dst ≠ r₁.src ∧ IsEmptyRectPair r₁ r₂ := by
  let r₁ : ToroidalRect 3 := ToroidalRect.mkOfEndpoints 1 (w := 0) (e := 1) (by decide)
  let r₂ : ToroidalRect 3 := ToroidalRect.mkOfEndpoints r₁.dst (w := 1) (e := 2) (by decide)
  refine ⟨nontrivial_toroidalRect (by decide), r₁, r₂, by decide, ?_⟩
  simp only [isEmptyRectPair_iff, ToroidalRect.isEmpty_iff]; decide

/-- Non-tautology witness on the $3 \times 3$ discrete torus: there exist `r₁, r₂ : ToroidalRect 3`
failing `IsEmptyRectPair r₁ r₂`. -/
lemma exists_not_isEmptyRectPair : ∃ r₁ r₂ : ToroidalRect 3, ¬ IsEmptyRectPair r₁ r₂ :=
  ⟨ToroidalRect.mkOfEndpoints 1 (w := 0) (e := 2) (by decide),
    ToroidalRect.mkOfEndpoints 1 (w := 0) (e := 2) (by decide),
    by simp only [isEmptyRectPair_iff, ToroidalRect.isEmpty_iff]; decide⟩

end Combinatorics.Grid

end EmptyRectPair
