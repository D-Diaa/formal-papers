module

public import PaperLib.Algebra.VectorLattice.Archimedean

/-!
# Disjointness, Fragments, and Atoms in Vector Lattices

Foundational Riesz-space (vector-lattice) theory of disjointness, fragments, and atoms built on
`PaperLib.Algebra.VectorLattice.Archimedean` and `PaperLib.Algebra.Order`:

1. **Disjointness**: `VectorLattice.Disjoint` (`|x| ⊓ |y| = 0`), symmetry, order-heredity,
   additivity, real-scalar stability, and Jordan/modulus additivity on disjoint pairs.
2. **Infinite distributivity**: `VectorLattice.isLUB_image_inf_left` / `_right` and
   `VectorLattice.isGLB_image_sup_left` / `_right` for arbitrary existing suprema and infima.
3. **Disjoint complements**: `VectorLattice.disjointComplement` ($S^d$), antitonicity,
   $S \subseteq S^{dd}$, $S^{ddd} = S^d$, and $S \cap S^d = \{0\}$ (when $0 \in S$).
4. **Fragments**: `VectorLattice.IsFragment` ($y \perp (x - y)$), partial-order axioms
   (reflexivity, transitivity, antisymmetry), equivalence with the lattice order on $\mathfrak{F}_x$
   for $x \ge 0$, Boolean-ring closure under `⊔`, `⊓`, subtraction, disjoint sums, and arbitrary
   nonempty existing infima and suprema.
5. **Atoms and weak atoms**: `VectorLattice.IsAtom`, `VectorLattice.IsWeakAtom`,
   `VectorLattice.IsAtomic`, `VectorLattice.IsAtom.abs`, `VectorLattice.IsAtom.pos_or_neg`, and
   `VectorLattice.IsAtom.toIsWeakAtom`.
6. **Non-vacuity witnesses**: positive and negative witnesses for `Disjoint`, `IsFragment`,
   `IsAtom`, `IsWeakAtom`, and `IsAtomic` on `ℝ` and `ℝ × ℝ`.

## Main declarations

- `VectorLattice.Disjoint`, `VectorLattice.disjoint_iff`,
  `VectorLattice.posPart_add_eq_of_disjoint`, `VectorLattice.negPart_add_eq_of_disjoint`,
  `VectorLattice.abs_add_eq_of_disjoint`, `VectorLattice.abs_sub_eq_of_disjoint`
- `VectorLattice.isLUB_image_inf_left`, `VectorLattice.isLUB_image_inf_right`,
  `VectorLattice.isGLB_image_sup_left`, `VectorLattice.isGLB_image_sup_right`
- `VectorLattice.disjointComplement`, `VectorLattice.disjointComplement_idem`,
  `VectorLattice.inter_disjointComplement_eq_singleton_zero`
- `VectorLattice.IsFragment`, `VectorLattice.IsFragment.nonneg_of_nonneg`,
  `VectorLattice.isFragment_iff_inf_sub_eq_zero_of_nonneg`, `VectorLattice.IsFragment.trans`,
  `VectorLattice.IsFragment.antisymm`, `VectorLattice.IsFragment.le_iff_isFragment_of_nonneg`,
  `VectorLattice.IsFragment.sup_mem`, `VectorLattice.IsFragment.inf_mem`,
  `VectorLattice.IsFragment.sdiff_mem`, `VectorLattice.IsFragment.add_mem_of_disjoint`,
  `VectorLattice.IsFragment.of_isGLB`, `VectorLattice.IsFragment.of_isLUB`
- `VectorLattice.IsAtom`, `VectorLattice.IsWeakAtom`, `VectorLattice.IsAtomic`,
  `VectorLattice.IsAtom.abs`, `VectorLattice.IsAtom.toIsWeakAtom`
-/

@[expose] public section

namespace VectorLattice

private lemma abs_eq_zero' {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {x : E} : |x| = 0 ↔ x = 0 :=
  ⟨fun h ↦ le_antisymm ((le_abs_self x).trans_eq h)
    (neg_nonpos.mp ((neg_le_abs x).trans_eq h)), by rintro rfl; exact abs_zero⟩

private lemma posPart_le_abs' {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (x : E) : x⁺ ≤ |x| := sup_le (le_abs_self x) (abs_nonneg x)

private lemma negPart_le_abs' {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (x : E) : x⁻ ≤ |x| := sup_le (neg_le_abs x) (abs_nonneg x)

private lemma sup_add_inf' {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (a b : E) : (a ⊔ b) + (a ⊓ b) = a + b := by
  rw [← sub_inf_add_eq_sup a b, add_assoc, add_comm b, ← add_assoc, sub_add_cancel]

/-! ### Section 1: Disjointness, Infinite Distributivity, and Disjoint Complements -/

section Disjointness

variable {E : Type*} [AddCommGroup E] [Lattice E]

/-- Two elements `x, y` of a lattice-ordered abelian group are *disjoint* ($x \perp y$) if
`|x| ⊓ |y| = 0`. -/
def Disjoint (x y : E) : Prop := |x| ⊓ |y| = 0

lemma disjoint_def (x y : E) : Disjoint x y ↔ |x| ⊓ |y| = 0 := Iff.rfl

@[simp, grind =]
lemma disjoint_iff (x y : E) : Disjoint x y ↔ |x| ⊓ |y| = 0 := Iff.rfl

/-- Disjointness is symmetric. -/
theorem Disjoint.symm {x y : E} (h : Disjoint x y) : Disjoint y x := (inf_comm |y| |x|).trans h

/-- Symmetry equivalence for `VectorLattice.Disjoint`. -/
theorem disjoint_comm {x y : E} : Disjoint x y ↔ Disjoint y x := ⟨Disjoint.symm, Disjoint.symm⟩

/-- Negating the left argument preserves disjointness. -/
theorem disjoint_neg_left {x y : E} : Disjoint (-x) y ↔ Disjoint x y := by
  rw [disjoint_iff, disjoint_iff, abs_neg]

/-- Negating the right argument preserves disjointness. -/
theorem disjoint_neg_right {x y : E} : Disjoint x (-y) ↔ Disjoint x y := by
  rw [disjoint_iff, disjoint_iff, abs_neg]

section OrderedAddMonoid

variable [IsOrderedAddMonoid E]

/-- `0` is disjoint from every element. -/
theorem disjoint_zero_left (x : E) : Disjoint 0 x := by
  rw [disjoint_iff, abs_zero, inf_eq_left.mpr (abs_nonneg x)]

/-- Every element is disjoint from `0`. -/
theorem disjoint_zero_right (x : E) : Disjoint x 0 := (disjoint_zero_left x).symm

/-- An element is disjoint from itself if and only if it is `0`. -/
theorem disjoint_self_iff {x : E} : Disjoint x x ↔ x = 0 := by
  rw [disjoint_iff, inf_idem, abs_eq_zero']

/-- Taking the modulus of the left argument preserves disjointness. -/
theorem disjoint_abs_left {x y : E} : Disjoint |x| y ↔ Disjoint x y := by
  rw [disjoint_iff, disjoint_iff, abs_abs]

/-- Taking the modulus of the right argument preserves disjointness. -/
theorem disjoint_abs_right {x y : E} : Disjoint x |y| ↔ Disjoint x y := by
  rw [disjoint_iff, disjoint_iff, abs_abs]

/-- Disjointness is hereditary downward in modulus on the left. -/
theorem disjoint_of_abs_le_left {x x' y : E} (hx : |x| ≤ |x'|) (h : Disjoint x' y) :
    Disjoint x y :=
  le_antisymm ((inf_le_inf_right |y| hx).trans_eq h) (le_inf (abs_nonneg x) (abs_nonneg y))

/-- Disjointness is hereditary downward in modulus on the right. -/
theorem disjoint_of_abs_le_right {x y y' : E} (hy : |y| ≤ |y'|) (h : Disjoint x y') :
    Disjoint x y := (disjoint_of_abs_le_left hy h.symm).symm

/-- Disjointness is closed under addition in the left argument. -/
theorem disjoint_add_left {x y z : E} (hx : Disjoint x z) (hy : Disjoint y z) :
    Disjoint (x + y) z := by
  refine le_antisymm ?_ (le_inf (abs_nonneg (x + y)) (abs_nonneg z))
  calc |x + y| ⊓ |z| ≤ (|x| + |y|) ⊓ |z| := inf_le_inf_right |z| (abs_add_le x y)
    _ ≤ (|x| ⊓ |z|) + (|y| ⊓ |z|) := inf_add_le_add_inf (abs_nonneg x) (abs_nonneg y) (abs_nonneg z)
    _ = 0 := by rw [hx, hy, add_zero]

/-- Disjointness is closed under addition in the right argument. -/
theorem disjoint_add_right {x y z : E} (hy : Disjoint x y) (hz : Disjoint x z) :
    Disjoint x (y + z) := (disjoint_add_left hy.symm hz.symm).symm

/-- Real scalar multiplication preserves disjointness in the left argument. -/
theorem disjoint_smul_left [Module ℝ E] [PosSMulMono ℝ E] {x y : E} (r : ℝ)
    (h : Disjoint x y) : Disjoint (r • x) y := by
  obtain ⟨n, hn⟩ := exists_nat_ge |r|
  have hle : |r • x| ≤ |(n • |x| : E)| := by
    rw [abs_smul, abs_of_nonneg (nsmul_nonneg (abs_nonneg x) n), ← Nat.cast_smul_eq_nsmul ℝ]
    have hsub : 0 ≤ ((n : ℝ) - |r|) • |x| := smul_nonneg (sub_nonneg.mpr hn) (abs_nonneg x)
    rwa [sub_smul, sub_nonneg] at hsub
  refine disjoint_of_abs_le_left hle ?_
  rw [disjoint_iff, abs_of_nonneg (nsmul_nonneg (abs_nonneg x) n)]
  simpa using nsmul_inf_nsmul_eq_zero h n 1

/-- Real scalar multiplication preserves disjointness in the right argument. -/
theorem disjoint_smul_right [Module ℝ E] [PosSMulMono ℝ E] {x y : E} (r : ℝ)
    (h : Disjoint x y) : Disjoint x (r • y) := (disjoint_smul_left r h.symm).symm

/-- For nonnegative elements, `Disjoint x y` is equivalent to `x ⊓ y = 0`. -/
theorem disjoint_iff_of_nonneg {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Disjoint x y ↔ x ⊓ y = 0 := by rw [disjoint_iff, abs_of_nonneg hx, abs_of_nonneg hy]

/-- The positive and negative parts of any element are disjoint. -/
theorem disjoint_posPart_negPart (x : E) : Disjoint x⁺ x⁻ :=
  (disjoint_iff_of_nonneg (posPart_nonneg x) (negPart_nonneg x)).mpr (posPart_inf_negPart_eq_zero x)

/-- Nonnegative disjoint elements satisfy `x + y = x ⊔ y`. -/
theorem add_eq_sup_of_disjoint_of_nonneg {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Disjoint x y) : x + y = x ⊔ y :=
  add_eq_sup_of_inf_eq_zero ((disjoint_iff_of_nonneg hx hy).mp h)

private lemma posPart_add_inf_negPart_add_eq_zero {x y : E} (h : Disjoint x y) :
    (x⁺ + y⁺) ⊓ (x⁻ + y⁻) = 0 := by
  have hxpym : x⁺ ⊓ y⁻ = 0 :=
    le_antisymm ((inf_le_inf (posPart_le_abs' x) (negPart_le_abs' y)).trans_eq h)
      (le_inf (posPart_nonneg x) (negPart_nonneg y))
  have hypxm : y⁺ ⊓ x⁻ = 0 :=
    le_antisymm ((inf_le_inf (posPart_le_abs' y) (negPart_le_abs' x)).trans_eq h.symm)
      (le_inf (posPart_nonneg y) (negPart_nonneg x))
  have h1 : (x⁺ + y⁺) ⊓ x⁻ = 0 := le_antisymm
    ((inf_add_le_add_inf (posPart_nonneg x) (posPart_nonneg y) (negPart_nonneg x)).trans_eq
      (by rw [posPart_inf_negPart_eq_zero, hypxm, add_zero]))
    (le_inf (add_nonneg (posPart_nonneg x) (posPart_nonneg y)) (negPart_nonneg x))
  have h2 : (x⁺ + y⁺) ⊓ y⁻ = 0 := le_antisymm
    ((inf_add_le_add_inf (posPart_nonneg x) (posPart_nonneg y) (negPart_nonneg y)).trans_eq
      (by rw [hxpym, posPart_inf_negPart_eq_zero, add_zero]))
    (le_inf (add_nonneg (posPart_nonneg x) (posPart_nonneg y)) (negPart_nonneg y))
  refine le_antisymm ?_ (le_inf (add_nonneg (posPart_nonneg x) (posPart_nonneg y))
    (add_nonneg (negPart_nonneg x) (negPart_nonneg y)))
  calc (x⁺ + y⁺) ⊓ (x⁻ + y⁻) = (x⁻ + y⁻) ⊓ (x⁺ + y⁺) := inf_comm _ _
    _ ≤ (x⁻ ⊓ (x⁺ + y⁺)) + (y⁻ ⊓ (x⁺ + y⁺)) := inf_add_le_add_inf (negPart_nonneg x)
        (negPart_nonneg y) (add_nonneg (posPart_nonneg x) (posPart_nonneg y))
    _ = ((x⁺ + y⁺) ⊓ x⁻) + ((x⁺ + y⁺) ⊓ y⁻) := by rw [inf_comm x⁻, inf_comm y⁻]
    _ = 0 := by rw [h1, h2, add_zero]

/-- Positive parts are additive on disjoint elements: `(x + y)⁺ = x⁺ + y⁺`. -/
theorem posPart_add_eq_of_disjoint {x y : E} (h : Disjoint x y) : (x + y)⁺ = x⁺ + y⁺ := by
  have heq : x + y = (x⁺ + y⁺) - (x⁻ + y⁻) :=
    calc x + y = (x⁺ - x⁻) + (y⁺ - y⁻) := by rw [posPart_sub_negPart, posPart_sub_negPart]
      _ = (x⁺ + y⁺) - (x⁻ + y⁻) := by abel
  exact (eq_posPart_of_inf_eq_zero_of_eq_sub (posPart_add_inf_negPart_add_eq_zero h) heq).symm

/-- Negative parts are additive on disjoint elements: `(x + y)⁻ = x⁻ + y⁻`. -/
theorem negPart_add_eq_of_disjoint {x y : E} (h : Disjoint x y) : (x + y)⁻ = x⁻ + y⁻ := by
  have heq : x + y = (x⁺ + y⁺) - (x⁻ + y⁻) :=
    calc x + y = (x⁺ - x⁻) + (y⁺ - y⁻) := by rw [posPart_sub_negPart, posPart_sub_negPart]
      _ = (x⁺ + y⁺) - (x⁻ + y⁻) := by abel
  exact (eq_negPart_of_inf_eq_zero_of_eq_sub (posPart_add_inf_negPart_add_eq_zero h) heq).symm

/-- Moduli are additive on disjoint elements: `|x + y| = |x| + |y|`. -/
theorem abs_add_eq_of_disjoint {x y : E} (h : Disjoint x y) : |x + y| = |x| + |y| := by
  rw [← posPart_add_negPart (x + y), posPart_add_eq_of_disjoint h, negPart_add_eq_of_disjoint h,
    ← posPart_add_negPart x, ← posPart_add_negPart y]; abel

/-- Moduli of differences of disjoint elements satisfy `|x - y| = |x| + |y|`. -/
theorem abs_sub_eq_of_disjoint {x y : E} (h : Disjoint x y) : |x - y| = |x| + |y| := by
  rw [sub_eq_add_neg, abs_add_eq_of_disjoint (disjoint_neg_right.mpr h), abs_neg]

/-! #### Infinite Distributivity -/

/-- Infinite distributivity of meet over arbitrary existing suprema on the left:
if `IsLUB S s`, then `IsLUB ((z ⊓ ·) '' S) (z ⊓ s)`. -/
theorem isLUB_image_inf_left {S : Set E} {s : E} (hS : IsLUB S s) (z : E) :
    IsLUB ((z ⊓ ·) '' S) (z ⊓ s) := by
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact inf_le_inf_left z (hS.1 hx), fun w hw ↦ ?_⟩
  have hs : s ≤ (z ⊔ s) + w - z := hS.2 fun x hx ↦ by
    have h3 : z + x ≤ (z ⊔ s) + w := (sup_add_inf' z x).symm.trans_le
      (add_le_add (sup_le_sup_left (hS.1 hx) z) (hw ⟨x, hx, rfl⟩))
    simpa [add_comm z x] using sub_le_sub_right h3 z
  exact le_of_add_le_add_left <|
    calc (z ⊔ s) + (z ⊓ s) = z + s := sup_add_inf' z s
      _ ≤ z + ((z ⊔ s) + w - z) := add_le_add_right hs z
      _ = (z ⊔ s) + w := by abel

/-- Infinite distributivity of meet over arbitrary existing suprema on the right. -/
theorem isLUB_image_inf_right {S : Set E} {s : E} (hS : IsLUB S s) (z : E) :
    IsLUB ((· ⊓ z) '' S) (s ⊓ z) := by simpa only [inf_comm z] using isLUB_image_inf_left hS z

/-- Infinite distributivity of join over arbitrary existing infima on the left:
if `IsGLB S s`, then `IsGLB ((z ⊔ ·) '' S) (z ⊔ s)`. -/
theorem isGLB_image_sup_left {S : Set E} {s : E} (hS : IsGLB S s) (z : E) :
    IsGLB ((z ⊔ ·) '' S) (z ⊔ s) := by
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact sup_le_sup_left (hS.1 hx) z, fun w hw ↦ ?_⟩
  have hs : w + (z ⊓ s) - z ≤ s := hS.2 fun x hx ↦ by
    have h2 : w + (z ⊓ s) ≤ z + x := (add_le_add (hw ⟨x, hx, rfl⟩)
      (inf_le_inf_left z (hS.1 hx))).trans_eq (sup_add_inf' z x)
    simpa [add_comm z x] using sub_le_sub_right h2 z
  exact le_of_add_le_add_right <|
    calc w + (z ⊓ s) = z + (w + (z ⊓ s) - z) := by abel
      _ ≤ z + s := add_le_add_right hs z
      _ = (z ⊔ s) + (z ⊓ s) := (sup_add_inf' z s).symm

/-- Infinite distributivity of join over arbitrary existing infima on the right. -/
theorem isGLB_image_sup_right {S : Set E} {s : E} (hS : IsGLB S s) (z : E) :
    IsGLB ((· ⊔ z) '' S) (s ⊔ z) := by simpa only [sup_comm z] using isGLB_image_sup_left hS z

end OrderedAddMonoid

/-! #### Disjoint Complements -/

/-- The disjoint complement $S^d = \{x \in E \mid \forall y \in S,\, x \perp y\}$ of `S : Set E`. -/
def disjointComplement (S : Set E) : Set E := {x : E | ∀ y ∈ S, Disjoint x y}

lemma disjointComplement_def (S : Set E) :
    disjointComplement S = {x : E | ∀ y ∈ S, Disjoint x y} := rfl

@[simp, grind =]
lemma mem_disjointComplement_iff {S : Set E} {x : E} :
    x ∈ disjointComplement S ↔ ∀ y ∈ S, Disjoint x y := Iff.rfl

/-- `disjointComplement` is order-reversing (`S ⊆ T → T^d ⊆ S^d`). -/
theorem disjointComplement_anti : Antitone (disjointComplement (E := E)) :=
  fun _ _ hST _ hx y hy ↦ hx y (hST hy)

/-- Every subset is contained in its double disjoint complement (`S ⊆ S^{dd}`). -/
theorem subset_disjointComplement_disjointComplement (S : Set E) :
    S ⊆ disjointComplement (disjointComplement S) := fun _ hx _ hy ↦ (hy _ hx).symm

/-- Triple disjoint complement law: `S^{ddd} = S^d`. -/
@[simp]
theorem disjointComplement_idem (S : Set E) :
    disjointComplement (disjointComplement (disjointComplement S)) = disjointComplement S :=
  Set.Subset.antisymm (disjointComplement_anti (subset_disjointComplement_disjointComplement S))
    (subset_disjointComplement_disjointComplement (disjointComplement S))

/-- `S ∩ S^d ⊆ {0}` for every subset `S` of a lattice-ordered abelian group. -/
theorem inter_disjointComplement_subset_singleton_zero [IsOrderedAddMonoid E] (S : Set E) :
    S ∩ disjointComplement S ⊆ {0} := fun _ ⟨hxS, hxD⟩ ↦ disjoint_self_iff.mp (hxD _ hxS)

/-- If `0 ∈ S`, then `S ∩ S^d = {0}`. -/
theorem inter_disjointComplement_eq_singleton_zero [IsOrderedAddMonoid E] {S : Set E}
    (h0 : (0 : E) ∈ S) : S ∩ disjointComplement S = {0} :=
  Set.Subset.antisymm (inter_disjointComplement_subset_singleton_zero S)
    (Set.singleton_subset_iff.mpr ⟨h0, fun y _ ↦ disjoint_zero_left y⟩)

end Disjointness

/-! ### Section 2: Fragments (`VectorLattice.IsFragment`) -/

section Fragments

variable {E : Type*} [AddCommGroup E] [Lattice E]

/-- An element `y` is a *fragment* (component) of `x` ($y \sqsubseteq x$) if `y` is disjoint from
`x - y`. -/
def IsFragment (y x : E) : Prop := Disjoint y (x - y)

lemma isFragment_def (y x : E) : IsFragment y x ↔ Disjoint y (x - y) := Iff.rfl

@[simp, grind =]
lemma isFragment_iff (y x : E) : IsFragment y x ↔ Disjoint y (x - y) := Iff.rfl

/-- Complement symmetry for fragments: `y ⊑ x ↔ x - y ⊑ x`. -/
theorem isFragment_symm_sub {y x : E} : IsFragment y x ↔ IsFragment (x - y) x := by
  rw [isFragment_iff, isFragment_iff, sub_sub_cancel, disjoint_comm]

variable [IsOrderedAddMonoid E]

/-- `0` is a fragment of every element. -/
theorem isFragment_zero (x : E) : IsFragment 0 x := disjoint_zero_left (x - 0)

/-- Every element is a fragment of itself. -/
theorem isFragment_self (x : E) : IsFragment x x := by
  rw [isFragment_iff, sub_self]; exact disjoint_zero_right x

/-- If `y` is a fragment of `x`, then `|y| + |x - y| = |x|`. -/
theorem IsFragment.abs_add_abs_sub {y x : E} (h : IsFragment y x) : |y| + |x - y| = |x| := by
  simpa [add_sub_cancel] using (abs_add_eq_of_disjoint h).symm

/-- Every fragment `y` of `x` satisfies `|y| ≤ |x|`. -/
theorem IsFragment.abs_le {y x : E} (h : IsFragment y x) : |y| ≤ |x| := by
  rw [← h.abs_add_abs_sub]; exact le_add_of_nonneg_right (abs_nonneg (x - y))

/-- Every fragment `y` of a nonnegative element `x` satisfies `0 ≤ y ≤ x`. -/
theorem IsFragment.nonneg_of_nonneg {y x : E} (hx : 0 ≤ x) (h : IsFragment y x) :
    0 ≤ y ∧ y ≤ x := by
  have hneg : 0 = y⁻ + (x - y)⁻ := by
    rw [← negPart_eq_zero.mpr hx]; simpa [add_sub_cancel] using negPart_add_eq_of_disjoint h
  have hy0 : y⁻ = 0 :=
    le_antisymm ((le_add_of_nonneg_right (negPart_nonneg (x - y))).trans_eq hneg.symm)
      (negPart_nonneg y)
  have hxy0 : (x - y)⁻ = 0 :=
    le_antisymm ((le_add_of_nonneg_left (negPart_nonneg y)).trans_eq hneg.symm)
      (negPart_nonneg (x - y))
  exact ⟨negPart_eq_zero.mp hy0, sub_nonneg.mp (negPart_eq_zero.mp hxy0)⟩

/-- Characterization of fragments of a nonnegative element:
for `0 ≤ x`, `IsFragment y x ↔ 0 ≤ y ∧ y ≤ x ∧ y ⊓ (x - y) = 0`. -/
theorem isFragment_iff_inf_sub_eq_zero_of_nonneg {y x : E} (hx : 0 ≤ x) :
    IsFragment y x ↔ 0 ≤ y ∧ y ≤ x ∧ y ⊓ (x - y) = 0 :=
  ⟨fun h ↦ let ⟨hy, hyx⟩ := h.nonneg_of_nonneg hx
      ⟨hy, hyx, (disjoint_iff_of_nonneg hy (sub_nonneg.mpr hyx)).mp h⟩,
    fun ⟨hy, hyx, hinf⟩ ↦ (disjoint_iff_of_nonneg hy (sub_nonneg.mpr hyx)).mpr hinf⟩

/-- Transitivity of the fragment relation: `z ⊑ y → y ⊑ x → z ⊑ x`. -/
theorem IsFragment.trans {z y x : E} (hzy : IsFragment z y) (hyx : IsFragment y x) :
    IsFragment z x := by
  rw [isFragment_iff, show x - z = (y - z) + (x - y) by abel]
  exact disjoint_add_right hzy (disjoint_of_abs_le_left hzy.abs_le hyx)

/-- Antisymmetry of the fragment relation: `y ⊑ x → x ⊑ y → x = y`. -/
theorem IsFragment.antisymm {y x : E} (hyx : IsFragment y x) (hxy : IsFragment x y) : x = y := by
  have habs : |y| = |x| := le_antisymm hyx.abs_le hxy.abs_le
  have hsub0 : |x - y| = 0 := by
    have h1 := hyx.abs_add_abs_sub; rw [habs] at h1
    simpa using congrArg (· - |x|) h1
  exact sub_eq_zero.mp (abs_eq_zero'.mp hsub0)

/-- Among fragments of a nonnegative element `x`, the lattice order coincides with the fragment
relation: `y ≤ z ↔ IsFragment y z`. -/
theorem IsFragment.le_iff_isFragment_of_nonneg {x y z : E} (hx : 0 ≤ x)
    (hy : IsFragment y x) (hz : IsFragment z x) : y ≤ z ↔ IsFragment y z := by
  obtain ⟨hy0, _, hyinf⟩ := (isFragment_iff_inf_sub_eq_zero_of_nonneg hx).mp hy
  obtain ⟨hz0, hzx, _⟩ := (isFragment_iff_inf_sub_eq_zero_of_nonneg hx).mp hz
  refine ⟨fun hyz ↦ (isFragment_iff_inf_sub_eq_zero_of_nonneg hz0).mpr ⟨hy0, hyz,
      le_antisymm ((inf_le_inf_left y (sub_le_sub_right hzx y)).trans_eq hyinf)
        (le_inf hy0 (sub_nonneg.mpr hyz))⟩,
    fun h ↦ (h.nonneg_of_nonneg hz0).2⟩

/-- The fragments of a nonnegative element `x` are closed under binary suprema. -/
theorem IsFragment.sup_mem {x u v : E} (hx : 0 ≤ x) (hu : IsFragment u x) (hv : IsFragment v x) :
    IsFragment (u ⊔ v) x := by
  let _ : DistribLattice E := AddGroup.toDistribLattice E
  obtain ⟨hu0, hux, huinf⟩ := (isFragment_iff_inf_sub_eq_zero_of_nonneg hx).mp hu
  obtain ⟨hv0, hvx, hvinf⟩ := (isFragment_iff_inf_sub_eq_zero_of_nonneg hx).mp hv
  rw [isFragment_iff_inf_sub_eq_zero_of_nonneg hx]
  refine ⟨le_sup_of_le_left hu0, sup_le hux hvx, ?_⟩
  rw [sub_sup, inf_sup_right]
  have h1 : u ⊓ ((x - u) ⊓ (x - v)) = 0 :=
    le_antisymm ((inf_le_inf_left u inf_le_left).trans_eq huinf)
      (le_inf hu0 (le_inf (sub_nonneg.mpr hux) (sub_nonneg.mpr hvx)))
  have h2 : v ⊓ ((x - u) ⊓ (x - v)) = 0 :=
    le_antisymm ((inf_le_inf_left v inf_le_right).trans_eq hvinf)
      (le_inf hv0 (le_inf (sub_nonneg.mpr hux) (sub_nonneg.mpr hvx)))
  rw [h1, h2, sup_idem]

/-- The fragments of a nonnegative element `x` are closed under binary infima. -/
theorem IsFragment.inf_mem {x u v : E} (hx : 0 ≤ x) (hu : IsFragment u x) (hv : IsFragment v x) :
    IsFragment (u ⊓ v) x := by
  let _ : DistribLattice E := AddGroup.toDistribLattice E
  obtain ⟨hu0, hux, huinf⟩ := (isFragment_iff_inf_sub_eq_zero_of_nonneg hx).mp hu
  obtain ⟨hv0, hvx, hvinf⟩ := (isFragment_iff_inf_sub_eq_zero_of_nonneg hx).mp hv
  rw [isFragment_iff_inf_sub_eq_zero_of_nonneg hx]
  refine ⟨le_inf hu0 hv0, inf_le_of_left_le hux, ?_⟩
  rw [sub_inf, inf_sup_left]
  have h1 : (u ⊓ v) ⊓ (x - u) = 0 :=
    le_antisymm ((inf_le_inf_right (x - u) inf_le_left).trans_eq huinf)
      (le_inf (le_inf hu0 hv0) (sub_nonneg.mpr hux))
  have h2 : (u ⊓ v) ⊓ (x - v) = 0 :=
    le_antisymm ((inf_le_inf_right (x - v) inf_le_right).trans_eq hvinf)
      (le_inf (le_inf hu0 hv0) (sub_nonneg.mpr hvx))
  rw [h1, h2, sup_idem]

/-- If `u, v` are fragments of a nonnegative element `x` with `v ≤ u`, then `u - v` is a fragment
of `x`. -/
theorem IsFragment.sdiff_mem {x u v : E} (hx : 0 ≤ x) (hu : IsFragment u x) (hv : IsFragment v x)
    (hvu : v ≤ u) : IsFragment (u - v) x :=
  (isFragment_symm_sub.mp ((IsFragment.le_iff_isFragment_of_nonneg hx hv hu).mp hvu)).trans hu

/-- The sum of two disjoint fragments of `x` is a fragment of `x`. -/
theorem IsFragment.add_mem_of_disjoint {x u v : E} (hu : IsFragment u x) (hv : IsFragment v x)
    (huv : Disjoint u v) : IsFragment (u + v) x := by
  rw [isFragment_iff]
  have h1 : Disjoint u (x - (u + v)) := by
    rw [show x - (u + v) = (x - u) + (-v) by abel]
    exact disjoint_add_right hu (disjoint_neg_right.mpr huv)
  have h2 : Disjoint v (x - (u + v)) := by
    rw [show x - (u + v) = (x - v) + (-u) by abel]
    exact disjoint_add_right hv (disjoint_neg_right.mpr huv.symm)
  exact disjoint_add_left h1 h2

/-- Disjoint fragments of a nonnegative element `x` satisfy `u + v = u ⊔ v` and `u + v ⊑ x`. -/
theorem IsFragment.add_eq_sup_of_disjoint_of_nonneg {x u v : E} (hx : 0 ≤ x)
    (hu : IsFragment u x) (hv : IsFragment v x) (huv : Disjoint u v) :
    u + v = u ⊔ v ∧ IsFragment (u + v) x :=
  ⟨VectorLattice.add_eq_sup_of_disjoint_of_nonneg (hu.nonneg_of_nonneg hx).1
    (hv.nonneg_of_nonneg hx).1 huv, hu.add_mem_of_disjoint hv huv⟩

/-- The set of fragments of a nonnegative element `x` is closed under arbitrary nonempty existing
infima. -/
theorem IsFragment.of_isGLB {x z : E} {S : Set E} (hx : 0 ≤ x) (hS_ne : S.Nonempty)
    (hS : ∀ y ∈ S, IsFragment y x) (hz : IsGLB S z) : IsFragment z x := by
  have hz0 : 0 ≤ z := hz.2 fun y hy ↦ ((hS y hy).nonneg_of_nonneg hx).1
  obtain ⟨y₀, hy₀⟩ := hS_ne
  have hzx : z ≤ x := (hz.1 hy₀).trans ((hS y₀ hy₀).nonneg_of_nonneg hx).2
  rw [isFragment_iff_inf_sub_eq_zero_of_nonneg hx]
  refine ⟨hz0, hzx, le_antisymm ?_ (le_inf hz0 (sub_nonneg.mpr hzx))⟩
  have hinf : IsLUB ((z ⊓ ·) '' ((x + ·) '' (Neg.neg '' S))) (z ⊓ (x - z)) := by
    simpa [sub_eq_add_neg] using
      isLUB_image_inf_left (isLUB_image_add_left (isLUB_neg_iff_isGLB.mpr hz) x) z
  refine hinf.2 ?_
  rintro _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
  dsimp only
  rw [← sub_eq_add_neg]
  exact (inf_le_inf_right (x - y) (hz.1 hy)).trans_eq
    ((isFragment_iff_inf_sub_eq_zero_of_nonneg hx).mp (hS y hy)).2.2

/-- The set of fragments of a nonnegative element `x` is closed under arbitrary nonempty existing
suprema. -/
theorem IsFragment.of_isLUB {x z : E} {S : Set E} (hx : 0 ≤ x) (hS_ne : S.Nonempty)
    (hS : ∀ y ∈ S, IsFragment y x) (hz : IsLUB S z) : IsFragment z x := by
  have hsub : IsGLB ((x + ·) '' (Neg.neg '' S)) (x - z) := by
    simpa [sub_eq_add_neg] using isGLB_image_add_left (isGLB_neg_iff_isLUB.mpr hz) x
  refine isFragment_symm_sub.mpr (IsFragment.of_isGLB hx ((hS_ne.image _).image _) ?_ hsub)
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  dsimp only; rw [← sub_eq_add_neg]
  exact isFragment_symm_sub.mp (hS y hy)

end Fragments

/-! ### Section 3: Atoms, Weak Atoms, and Atomic Lattice-Ordered Groups -/

section AtomDefs

variable {E : Type*} [AddCommGroup E] [Lattice E]

/-- An element `u : E` is an *atom* if `u ≠ 0` and whenever `0 ≤ x, y ≤ |u|` are disjoint,
either `x = 0` or `y = 0`. -/
def IsAtom (u : E) : Prop :=
  u ≠ 0 ∧ ∀ ⦃x y : E⦄, 0 ≤ x → x ≤ |u| → 0 ≤ y → y ≤ |u| → Disjoint x y → x = 0 ∨ y = 0

lemma isAtom_def (u : E) :
    IsAtom u ↔
      u ≠ 0 ∧ ∀ ⦃x y : E⦄, 0 ≤ x → x ≤ |u| → 0 ≤ y → y ≤ |u| → Disjoint x y → x = 0 ∨ y = 0 :=
  Iff.rfl

@[simp, grind =]
lemma isAtom_iff {u : E} :
    IsAtom u ↔
      u ≠ 0 ∧ ∀ ⦃x y : E⦄, 0 ≤ x → x ≤ |u| → 0 ≤ y → y ≤ |u| → Disjoint x y → x = 0 ∨ y = 0 :=
  Iff.rfl

/-- Every atom is nonzero. -/
theorem IsAtom.ne_zero {u : E} (hu : IsAtom u) : u ≠ 0 := hu.1

/-- An element `u : E` is a *weak atom* if `u ≠ 0` and its only fragments are `0` and `u`. -/
def IsWeakAtom (u : E) : Prop := u ≠ 0 ∧ ∀ ⦃y : E⦄, IsFragment y u → y = 0 ∨ y = u

lemma isWeakAtom_def (u : E) :
    IsWeakAtom u ↔ u ≠ 0 ∧ ∀ ⦃y : E⦄, IsFragment y u → y = 0 ∨ y = u := Iff.rfl

@[simp, grind =]
lemma isWeakAtom_iff {u : E} :
    IsWeakAtom u ↔ u ≠ 0 ∧ ∀ ⦃y : E⦄, IsFragment y u → y = 0 ∨ y = u := Iff.rfl

variable (E) in
/-- A lattice-ordered abelian group `E` is *atomic* (discrete) if every strictly positive element
dominates a strictly positive atom. -/
def IsAtomic : Prop := ∀ x : E, 0 < x → ∃ u : E, 0 < u ∧ u ≤ x ∧ IsAtom u

lemma isAtomic_def : IsAtomic E ↔ ∀ x : E, 0 < x → ∃ u : E, 0 < u ∧ u ≤ x ∧ IsAtom u := Iff.rfl

@[simp, grind =]
lemma isAtomic_iff :
    IsAtomic E ↔ ∀ x : E, 0 < x → ∃ u : E, 0 < u ∧ u ≤ x ∧ IsAtom u := Iff.rfl

variable [IsOrderedAddMonoid E]

/-- The modulus of an atom is an atom. -/
theorem IsAtom.abs {u : E} (hu : IsAtom u) : IsAtom |u| :=
  ⟨fun h ↦ hu.1 (abs_eq_zero'.mp h), fun _ _ hx hxu hy hyu hxy ↦
    hu.2 hx (by rwa [abs_abs] at hxu) hy (by rwa [abs_abs] at hyu) hxy⟩

/-- `|u|` is an atom if and only if `u` is an atom. -/
theorem isAtom_abs_iff {u : E} : IsAtom |u| ↔ IsAtom u :=
  ⟨fun h ↦ ⟨fun hu ↦ h.1 (by rw [hu, abs_zero]), fun _ _ hx hxu hy hyu hxy ↦
    h.2 hx (by rwa [abs_abs]) hy (by rwa [abs_abs]) hxy⟩, IsAtom.abs⟩

/-- Every atom is either strictly positive or strictly negative. -/
theorem IsAtom.pos_or_neg {u : E} (hu : IsAtom u) : 0 < u ∨ u < 0 := by
  rcases hu.2 (posPart_nonneg u) (posPart_le_abs' u)
      (negPart_nonneg u) (negPart_le_abs' u) (disjoint_posPart_negPart u) with hp | hn
  · exact Or.inr (lt_of_le_of_ne (posPart_eq_zero.mp hp) hu.1)
  · exact Or.inl (lt_of_le_of_ne (negPart_eq_zero.mp hn) hu.1.symm)

/-- Every atom is a weak atom. -/
theorem IsAtom.toIsWeakAtom {u : E} (hu : IsAtom u) : IsWeakAtom u := by
  refine ⟨hu.1, fun y hy ↦ ?_⟩
  rcases hu.2 (abs_nonneg y) hy.abs_le (abs_nonneg (u - y)) (isFragment_symm_sub.mp hy).abs_le
      (disjoint_abs_left.mpr (disjoint_abs_right.mpr hy)) with hy0 | huy0
  · exact Or.inl (abs_eq_zero'.mp hy0)
  · exact Or.inr (sub_eq_zero.mp (abs_eq_zero'.mp huy0)).symm

/-- Every nonzero element of a linearly ordered abelian group is an atom. -/
theorem isAtom_of_linearOrder {L : Type*} [AddCommGroup L] [LinearOrder L]
    [IsOrderedAddMonoid L] {u : L} (hu : u ≠ 0) : IsAtom u :=
  ⟨hu, fun x y hx _ hy _ hxy ↦ by
    have hmin : min x y = 0 := (disjoint_iff_of_nonneg hx hy).mp hxy
    rcases min_choice x y with h | h <;> [exact Or.inl (h ▸ hmin); exact Or.inr (h ▸ hmin)]⟩

end AtomDefs

/-! ### Section 4: Non-Vacuity Witnesses -/

section FragmentWitnesses

private lemma prod_abs_real (p : ℝ × ℝ) : |p| = (|p.1|, |p.2|) := rfl

/-- Positive witness: `(1, 0)` and `(0, 1)` are disjoint in `ℝ × ℝ`. -/
theorem disjoint_fst_snd_real_prod : Disjoint ((1, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ) := by
  rw [disjoint_iff]
  exact Prod.ext (by change min |(1 : ℝ)| |(0 : ℝ)| = 0; norm_num)
    (by change min |(0 : ℝ)| |(1 : ℝ)| = 0; norm_num)

/-- Negative witness: `(1, 1)` and `(1, 0)` are not disjoint in `ℝ × ℝ`. -/
theorem not_disjoint_one_one_fst_real_prod : ¬ Disjoint ((1, 1) : ℝ × ℝ) ((1, 0) : ℝ × ℝ) := by
  intro h
  have h1 : (|((1, 1) : ℝ × ℝ)| ⊓ |((1, 0) : ℝ × ℝ)|).1 = 0 := congrArg Prod.fst h
  change min |(1 : ℝ)| |(1 : ℝ)| = 0 at h1
  norm_num at h1

/-- Positive witness: `(1, 0)` is a proper nonzero fragment of `(1, 1)` in `ℝ × ℝ`. -/
theorem isFragment_fst_one_one_real_prod : IsFragment ((1, 0) : ℝ × ℝ) ((1, 1) : ℝ × ℝ) := by
  rw [isFragment_iff]
  have hsub : ((1, 1) : ℝ × ℝ) - (1, 0) = (0, 1) := Prod.ext (by norm_num) (by norm_num)
  rw [hsub]; exact disjoint_fst_snd_real_prod

/-- Negative witness: `(1 / 2, 0)` is not a fragment of `(1, 1)` in `ℝ × ℝ`. -/
theorem not_isFragment_half_one_one_real_prod :
    ¬ IsFragment ((1 / 2, 0) : ℝ × ℝ) ((1, 1) : ℝ × ℝ) := by
  intro h
  have h1 : (|((1 / 2, 0) : ℝ × ℝ)| ⊓ |(((1, 1) : ℝ × ℝ) - (1 / 2, 0))|).1 = 0 :=
    congrArg Prod.fst h
  change min |(1 / 2 : ℝ)| |(1 - 1 / 2 : ℝ)| = 0 at h1
  norm_num at h1

/-- Positive witness: `1 : ℝ` is an atom in `ℝ`. -/
theorem isAtom_one_real : IsAtom (1 : ℝ) := isAtom_of_linearOrder one_ne_zero

/-- Positive witness: `ℝ` is atomic. -/
theorem isAtomic_real : IsAtomic ℝ := fun x hx ↦ ⟨x, hx, le_rfl, isAtom_of_linearOrder hx.ne'⟩

private lemma isAtom_fst_real_prod_of_ne {a : ℝ} (ha : a ≠ 0) : IsAtom ((a, 0) : ℝ × ℝ) := by
  refine ⟨fun h ↦ ha (congrArg Prod.fst h), fun x y hx hxu hy hyu hxy ↦ ?_⟩
  rw [prod_abs_real] at hxu hyu
  have hx2 : x.2 = 0 := le_antisymm (by simpa using hxu.2) hx.2
  have hy2 : y.2 = 0 := le_antisymm (by simpa using hyu.2) hy.2
  have hinf : x.1 ⊓ y.1 = 0 := congrArg Prod.fst ((disjoint_iff_of_nonneg hx hy).mp hxy)
  rcases min_choice x.1 y.1 with h | h <;>
    [exact Or.inl (Prod.ext (h ▸ hinf) hx2); exact Or.inr (Prod.ext (h ▸ hinf) hy2)]

private lemma isAtom_snd_real_prod_of_ne {b : ℝ} (hb : b ≠ 0) : IsAtom ((0, b) : ℝ × ℝ) := by
  refine ⟨fun h ↦ hb (congrArg Prod.snd h), fun x y hx hxu hy hyu hxy ↦ ?_⟩
  rw [prod_abs_real] at hxu hyu
  have hx1 : x.1 = 0 := le_antisymm (by simpa using hxu.1) hx.1
  have hy1 : y.1 = 0 := le_antisymm (by simpa using hyu.1) hy.1
  have hinf : x.2 ⊓ y.2 = 0 := congrArg Prod.snd ((disjoint_iff_of_nonneg hx hy).mp hxy)
  rcases min_choice x.2 y.2 with h | h <;>
    [exact Or.inl (Prod.ext hx1 (h ▸ hinf)); exact Or.inr (Prod.ext hy1 (h ▸ hinf))]

/-- Positive witness: `(1, 0)` is an atom in `ℝ × ℝ`. -/
theorem isAtom_fst_real_prod : IsAtom ((1, 0) : ℝ × ℝ) := isAtom_fst_real_prod_of_ne one_ne_zero

/-- Negative witness: `(1, 1)` is not an atom in `ℝ × ℝ`. -/
theorem not_isAtom_one_one_real_prod : ¬ IsAtom ((1, 1) : ℝ × ℝ) := fun h ↦ by
  have h1 : ((1, 0) : ℝ × ℝ) ≤ |(1, 1)| := by rw [prod_abs_real]; exact ⟨by norm_num, by norm_num⟩
  have h2 : ((0, 1) : ℝ × ℝ) ≤ |(1, 1)| := by rw [prod_abs_real]; exact ⟨by norm_num, by norm_num⟩
  rcases h.2 ⟨by norm_num, by norm_num⟩ h1 ⟨by norm_num, by norm_num⟩ h2
      disjoint_fst_snd_real_prod with h0 | h0
  · exact one_ne_zero (congrArg Prod.fst h0)
  · exact one_ne_zero (congrArg Prod.snd h0)

/-- Negative witness: `(1, 1)` is not a weak atom in `ℝ × ℝ`. -/
theorem not_isWeakAtom_one_one_real_prod : ¬ IsWeakAtom ((1, 1) : ℝ × ℝ) := fun h ↦
  (h.2 isFragment_fst_one_one_real_prod).elim (fun h1 ↦ one_ne_zero (congrArg Prod.fst h1))
    fun h2 ↦ zero_ne_one (congrArg Prod.snd h2)

/-- Positive witness: `ℝ × ℝ` is atomic. -/
theorem isAtomic_real_prod : IsAtomic (ℝ × ℝ) := fun p hp ↦ by
  by_cases h1 : 0 < p.1
  · exact ⟨(p.1, 0), lt_of_le_of_ne ⟨h1.le, le_rfl⟩ fun h ↦ h1.ne (congrArg Prod.fst h),
      ⟨le_rfl, hp.le.2⟩, isAtom_fst_real_prod_of_ne h1.ne'⟩
  · have h2 : 0 < p.2 := lt_of_le_of_ne hp.le.2
      fun h ↦ hp.ne' (Prod.ext (le_antisymm (not_lt.mp h1) hp.le.1) h.symm)
    exact ⟨(0, p.2), lt_of_le_of_ne ⟨le_rfl, h2.le⟩ fun h ↦ h2.ne (congrArg Prod.snd h),
      ⟨hp.le.1, le_rfl⟩, isAtom_snd_real_prod_of_ne h2.ne'⟩

end FragmentWitnesses

end VectorLattice
