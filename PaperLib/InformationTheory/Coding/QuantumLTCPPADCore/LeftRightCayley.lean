module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Left-Right Cayley Square Complexes and Binary Chain/Cochain Complexes

This module formalizes symmetric generating sets, total no-conjugacy, quadripartite left-right
Cayley square complexes, local link bijections, and the $\mathbb{F}_2$ chain and cochain complexes
on left-right Cayley complexes strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Symmetric generating sets and total no-conjugacy**:
   * `InformationTheory.IsSymmetricGenSet`: finite $S \subseteq G$ with $1 \notin S$ and
     $S^{-1} = S$.
   * `InformationTheory.IsTotalNoConjugacy`: finite $A, B \subseteq G$ with $a g \neq g b$ for
     all $a \in A$, $b \in B$, $g \in G$; symmetric in $(A, B)$, antitone under subsets, forcing
     disjointness, and coinciding with disjointness in abelian groups.
2. **Quadripartite left-right Cayley square complex**:
   * `InformationTheory.LeftRightCayleySquare`: bundles $A, B \subseteq G$ satisfying
     `IsSymmetricGenSet` and `IsTotalNoConjugacy`.
   * Vertices in $G \times \mathrm{Bool} \times \mathrm{Bool}$ via `corner00`, `corner10`,
     `corner01`, `corner11`, squares `Square := G × A × B`, `squareCorners` with pairwise
     distinctness both in $G \times \mathrm{Bool} \times \mathrm{Bool}$ and of the underlying group
     elements $(g, a g, g b, a g b)$, plus the explicit $(A \times B)$-link bijection
     `localLinkEquiv` at every vertex.
3. **$\mathbb{F}_2$ chain and cochain differentials**:
   * `boundary₂`, `boundary₁`, `coboundary₀`, `coboundary₁` (plus finite matrix realizations
     `coboundaryMatrix₀`, `coboundaryMatrix₁`, `boundaryMatrix₁`, `boundaryMatrix₂`) satisfying
     `boundary_comp_eq_zero : C.boundary₁.comp C.boundary₂ = 0` and
     `coboundary_comp_eq_zero : C.coboundary₁.comp C.coboundary₀ = 0` unconditionally.

## Main declarations

* `InformationTheory.IsSymmetricGenSet`, `InformationTheory.IsTotalNoConjugacy`.
* `InformationTheory.LeftRightCayleySquare`,
  `InformationTheory.LeftRightCayleySquare.squareCorners_injective`,
  `InformationTheory.LeftRightCayleySquare.squareGroupCorners_pairwise_ne`,
  `InformationTheory.LeftRightCayleySquare.localLinkEquiv`,
  `InformationTheory.LeftRightCayleySquare.card_squares_at_vertex`,
  `InformationTheory.LeftRightCayleySquare.boundary_comp_eq_zero`,
  `InformationTheory.LeftRightCayleySquare.coboundary_comp_eq_zero`.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Function Matrix Set
open scoped BigOperators

namespace InformationTheory

/-! ### 1. Symmetric Generating Sets and Total No-Conjugacy -/

section GeneratorPredicates

variable {G : Type*} [Group G]

/-- A finite subset `S` of a group `G` is a *symmetric generating set* if `1 ∉ S` and
`s⁻¹ ∈ S` for every `s ∈ S`. -/
def IsSymmetricGenSet (S : Finset G) : Prop :=
  (1 : G) ∉ S ∧ ∀ s ∈ S, s⁻¹ ∈ S

/-- Definitional expansion of `IsSymmetricGenSet`. -/
theorem isSymmetricGenSet_def (S : Finset G) :
    IsSymmetricGenSet S = ((1 : G) ∉ S ∧ ∀ s ∈ S, s⁻¹ ∈ S) := by rfl

/-- Characterization of `IsSymmetricGenSet`. -/
@[simp, grind =]
theorem isSymmetricGenSet_iff (S : Finset G) :
    IsSymmetricGenSet S ↔ (1 : G) ∉ S ∧ ∀ s ∈ S, s⁻¹ ∈ S := by exact Iff.rfl

/-- The identity `1` does not belong to any symmetric generating set `S`. -/
theorem IsSymmetricGenSet.one_notMem {S : Finset G} (hS : IsSymmetricGenSet S) :
    (1 : G) ∉ S := hS.1

/-- Every element `s ∈ S` of a symmetric generating set satisfies `s ≠ 1`. -/
theorem IsSymmetricGenSet.ne_one {S : Finset G} (hS : IsSymmetricGenSet S) {s : G}
    (hs : s ∈ S) : s ≠ 1 := fun h ↦ hS.1 (h ▸ hs)

/-- A symmetric generating set `S` is closed under inversion. -/
theorem IsSymmetricGenSet.inv_mem {S : Finset G} (hS : IsSymmetricGenSet S) {s : G}
    (hs : s ∈ S) : s⁻¹ ∈ S := hS.2 s hs

/-- Membership equivalence `s⁻¹ ∈ S ↔ s ∈ S` for a symmetric generating set `S`. -/
theorem IsSymmetricGenSet.inv_mem_iff {S : Finset G} (hS : IsSymmetricGenSet S) {s : G} :
    s⁻¹ ∈ S ↔ s ∈ S := ⟨fun h ↦ inv_inv s ▸ hS.inv_mem h, hS.inv_mem⟩

/-- The empty finset `∅` is a symmetric generating set. -/
theorem isSymmetricGenSet_empty :
    IsSymmetricGenSet (∅ : Finset G) :=
  ⟨notMem_empty 1, fun _ h ↦ absurd h (notMem_empty _)⟩

/-- The union of two symmetric generating sets is a symmetric generating set. -/
theorem IsSymmetricGenSet.union [DecidableEq G] {S T : Finset G}
    (hS : IsSymmetricGenSet S) (hT : IsSymmetricGenSet T) : IsSymmetricGenSet (S ∪ T) := by
  refine ⟨fun h ↦ (mem_union.mp h).elim hS.1 hT.1, fun _ hs ↦ ?_⟩
  rcases mem_union.mp hs with hs' | hs'
  · exact mem_union_left T (hS.inv_mem hs')
  · exact mem_union_right S (hT.inv_mem hs')

/-- The intersection of two symmetric generating sets is a symmetric generating set. -/
theorem IsSymmetricGenSet.inter [DecidableEq G] {S T : Finset G}
    (hS : IsSymmetricGenSet S) (hT : IsSymmetricGenSet T) : IsSymmetricGenSet (S ∩ T) :=
  ⟨fun h ↦ hS.1 (mem_inter.mp h).1, fun _ hs ↦
    mem_inter.mpr ⟨hS.inv_mem (mem_inter.mp hs).1, hT.inv_mem (mem_inter.mp hs).2⟩⟩

/-- The set difference of two symmetric generating sets is a symmetric generating set. -/
theorem IsSymmetricGenSet.sdiff [DecidableEq G] {S T : Finset G}
    (hS : IsSymmetricGenSet S) (hT : IsSymmetricGenSet T) : IsSymmetricGenSet (S \ T) :=
  ⟨fun h ↦ hS.1 (mem_sdiff.mp h).1, fun _ hs ↦
    mem_sdiff.mpr ⟨hS.inv_mem (mem_sdiff.mp hs).1,
      fun hinv ↦ (mem_sdiff.mp hs).2 (hT.inv_mem_iff.mp hinv)⟩⟩

/-- Any inversion-closed subset of a symmetric generating set is a symmetric generating set. -/
theorem IsSymmetricGenSet.mono_of_inv_closed {S T : Finset G}
    (hT : IsSymmetricGenSet T) (hsub : S ⊆ T) (hinv : ∀ s ∈ S, s⁻¹ ∈ S) :
    IsSymmetricGenSet S := ⟨fun h ↦ hT.1 (hsub h), hinv⟩

/-- For any `g ≠ 1`, the pair `{g, g⁻¹}` is a symmetric generating set. -/
theorem isSymmetricGenSet_pair_inv [DecidableEq G] {g : G} (hg : g ≠ 1) :
    IsSymmetricGenSet ({g, g⁻¹} : Finset G) := by
  refine ⟨?_, ?_⟩
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h1 | h1
    · exact hg h1.symm
    · exact hg (inv_eq_one.mp h1.symm)
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (inv_inv g)

/-- Two subsets `A` and `B` of `G` satisfy *Total No-Conjugacy* (TNC) if `a * g ≠ g * b`
for all `a ∈ A`, `b ∈ B`, and `g : G`. -/
def IsTotalNoConjugacy (A B : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ g : G, a * g ≠ g * b

/-- Definitional expansion of `IsTotalNoConjugacy`. -/
theorem isTotalNoConjugacy_def (A B : Finset G) :
    IsTotalNoConjugacy A B = (∀ a ∈ A, ∀ b ∈ B, ∀ g : G, a * g ≠ g * b) := by rfl

/-- Characterization of `IsTotalNoConjugacy`. -/
@[simp, grind =]
theorem isTotalNoConjugacy_iff (A B : Finset G) :
    IsTotalNoConjugacy A B ↔ ∀ a ∈ A, ∀ b ∈ B, ∀ g : G, a * g ≠ g * b := by exact Iff.rfl

/-- Unpacks `a * g ≠ g * b` from `IsTotalNoConjugacy A B`. -/
theorem IsTotalNoConjugacy.ne_conj {A B : Finset G} (h : IsTotalNoConjugacy A B)
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) (g : G) : a * g ≠ g * b := h a ha b hb g

/-- Symmetry of Total No-Conjugacy in `(A, B)`. -/
theorem isTotalNoConjugacy_comm (A B : Finset G) :
    IsTotalNoConjugacy A B ↔ IsTotalNoConjugacy B A := by
  constructor <;> intro h x hx y hy g heq
  · have h' : y * g⁻¹ = g⁻¹ * x := by
      calc y * g⁻¹ = g⁻¹ * (g * y) * g⁻¹ := by rw [inv_mul_cancel_left]
        _ = g⁻¹ * (x * g) * g⁻¹ := by rw [← heq]
        _ = g⁻¹ * x := by rw [mul_assoc, mul_inv_cancel_right]
    exact h y hy x hx g⁻¹ h'
  · have h' : y * g⁻¹ = g⁻¹ * x := by
      calc y * g⁻¹ = g⁻¹ * (g * y) * g⁻¹ := by rw [inv_mul_cancel_left]
        _ = g⁻¹ * (x * g) * g⁻¹ := by rw [← heq]
        _ = g⁻¹ * x := by rw [mul_assoc, mul_inv_cancel_right]
    exact h y hy x hx g⁻¹ h'

/-- If `(A, B)` satisfies Total No-Conjugacy then so does `(B, A)`. -/
theorem IsTotalNoConjugacy.symm {A B : Finset G} (h : IsTotalNoConjugacy A B) :
    IsTotalNoConjugacy B A := (isTotalNoConjugacy_comm A B).mp h

/-- Inverted form `g⁻¹ * a⁻¹ ≠ b⁻¹ * g⁻¹` of Total No-Conjugacy. -/
theorem IsTotalNoConjugacy.inv_ne_inv_conj {A B : Finset G}
    (h : IsTotalNoConjugacy A B) {a b : G} (ha : a ∈ A) (hb : b ∈ B) (g : G) :
    g⁻¹ * a⁻¹ ≠ b⁻¹ * g⁻¹ := by
  intro hEq
  apply h a ha b hb g
  have hInv := congrArg (·⁻¹) hEq
  simpa only [_root_.mul_inv_rev, inv_inv] using hInv

/-- When `B` is symmetric and `(A, B)` satisfies TNC, `a * g * b ≠ g` for all `a ∈ A, b ∈ B`. -/
theorem IsTotalNoConjugacy.mul_left_right_ne_self {A B : Finset G}
    (hB : IsSymmetricGenSet B) (h : IsTotalNoConjugacy A B)
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) (g : G) : a * g * b ≠ g :=
  fun hEq ↦ h a ha b⁻¹ (hB.inv_mem hb) g (eq_mul_inv_of_mul_eq hEq)

/-- Total No-Conjugacy holds vacuously when the left set is `∅`. -/
theorem isTotalNoConjugacy_empty_left (B : Finset G) :
    IsTotalNoConjugacy (∅ : Finset G) B := fun _ ha ↦ absurd ha (notMem_empty _)

/-- Total No-Conjugacy holds vacuously when the right set is `∅`. -/
theorem isTotalNoConjugacy_empty_right (A : Finset G) :
    IsTotalNoConjugacy A (∅ : Finset G) := fun _ _ _ hb ↦ absurd hb (notMem_empty _)

/-- Total No-Conjugacy is antitone under taking subsets of `A` and `B`. -/
theorem IsTotalNoConjugacy.mono {A' A B' B : Finset G}
    (hA : A' ⊆ A) (hB : B' ⊆ B) (h : IsTotalNoConjugacy A B) :
    IsTotalNoConjugacy A' B' := fun a ha b hb g ↦ h a (hA ha) b (hB hb) g

/-- Total No-Conjugacy forces `A` and `B` to be disjoint. -/
theorem IsTotalNoConjugacy.disjoint {A B : Finset G} (h : IsTotalNoConjugacy A B) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  exact h x hxA x hxB 1 (by simp)

/-- In a commutative group, Total No-Conjugacy coincides with disjointness. -/
theorem isTotalNoConjugacy_iff_disjoint_of_commGroup {H : Type*} [CommGroup H]
    (A B : Finset H) : IsTotalNoConjugacy A B ↔ Disjoint A B := by
  refine ⟨IsTotalNoConjugacy.disjoint, fun hdisj a ha b hb g hag ↦ ?_⟩
  have hab : a = b := mul_right_cancel (b := g) (by simpa only [mul_comm g b] using hag)
  exact (Finset.disjoint_left.mp hdisj ha) (hab ▸ hb)

end GeneratorPredicates

/-! ### 2. Quadripartite Left-Right Cayley Square Complex -/

/-- A quadripartite *Left-Right Cayley Square Complex* over a group `G`, specified by symmetric
generating sets `A, B ⊆ G` satisfying Total No-Conjugacy `IsTotalNoConjugacy A B`. -/
@[ext]
structure LeftRightCayleySquare (G : Type*) [Group G] where
  /-- Left-multiplying symmetric generating set `A`. -/
  A : Finset G
  /-- Right-multiplying symmetric generating set `B`. -/
  B : Finset G
  /-- Symmetry and identity-exclusion of `A`. -/
  hA : IsSymmetricGenSet A
  /-- Symmetry and identity-exclusion of `B`. -/
  hB : IsSymmetricGenSet B
  /-- Total No-Conjugacy condition. -/
  noConj : IsTotalNoConjugacy A B

namespace LeftRightCayleySquare

section BasicGeometry

variable {G : Type*} [Group G] (C : LeftRightCayleySquare G)

/-- Vertex set `G × Bool × Bool`. -/
abbrev Vertex (G : Type*) : Type _ := G × Bool × Bool

/-- Square set `G × A × B`. -/
abbrev Square : Type _ := G × C.A × C.B

/-- Edge set `(G × A × Bool) ⊕ (G × B × Bool)`. -/
abbrev Edge : Type _ := (G × C.A × Bool) ⊕ (G × C.B × Bool)

/-- Inversion map on the generator subtype `C.A`. -/
def invA (a : C.A) : C.A := ⟨a.1⁻¹, C.hA.inv_mem a.2⟩

/-- Inversion map on the generator subtype `C.B`. -/
def invB (b : C.B) : C.B := ⟨b.1⁻¹, C.hB.inv_mem b.2⟩

@[simp] theorem invA_coe (a : C.A) : (C.invA a : G) = a.1⁻¹ := by rfl

@[simp] theorem invB_coe (b : C.B) : (C.invB b : G) = b.1⁻¹ := by rfl

@[simp] theorem invA_invA (a : C.A) : C.invA (C.invA a) = a := by ext; simp

@[simp] theorem invB_invB (b : C.B) : C.invB (C.invB b) = b := by ext; simp

/-- Involution equivalence induced by group inversion on `C.A`. -/
def invAEquiv : C.A ≃ C.A := ⟨C.invA, C.invA, C.invA_invA, C.invA_invA⟩

/-- Involution equivalence induced by group inversion on `C.B`. -/
def invBEquiv : C.B ≃ C.B := ⟨C.invB, C.invB, C.invB_invB, C.invB_invB⟩

/-- Definitional expansion of `C.invAEquiv`. -/
theorem invAEquiv_def :
    C.invAEquiv = ⟨C.invA, C.invA, C.invA_invA, C.invA_invA⟩ := by rfl

/-- Definitional expansion of `C.invBEquiv`. -/
theorem invBEquiv_def :
    C.invBEquiv = ⟨C.invB, C.invB, C.invB_invB, C.invB_invB⟩ := by rfl

@[simp] theorem invAEquiv_apply (a : C.A) : C.invAEquiv a = C.invA a := by rfl

@[simp] theorem invBEquiv_apply (b : C.B) : C.invBEquiv b = C.invB b := by rfl

@[simp] theorem invAEquiv_symm_apply (a : C.A) : C.invAEquiv.symm a = C.invA a := by rfl

@[simp] theorem invBEquiv_symm_apply (b : C.B) : C.invBEquiv.symm b = C.invB b := by rfl

/-- The `(0, 0)`-corner vertex `(g, false, false)` in `G × Bool × Bool`. -/
def corner00 {G : Type*} (g : G) : G × Bool × Bool := (g, false, false)

/-- The `(1, 0)`-corner vertex `(a * g, true, false)` in `G × Bool × Bool`. -/
def corner10 {G : Type*} [Mul G] (g a : G) : G × Bool × Bool := (a * g, true, false)

/-- The `(0, 1)`-corner vertex `(g * b, false, true)` in `G × Bool × Bool`. -/
def corner01 {G : Type*} [Mul G] (g b : G) : G × Bool × Bool := (g * b, false, true)

/-- The `(1, 1)`-corner vertex `(a * g * b, true, true)` in `G × Bool × Bool`. -/
def corner11 {G : Type*} [Mul G] (g a b : G) : G × Bool × Bool := (a * g * b, true, true)

@[simp, grind =] theorem corner00_apply {G : Type*} (g : G) :
    corner00 g = (g, false, false) := by rfl

@[simp, grind =] theorem corner10_apply {G : Type*} [Mul G] (g a : G) :
    corner10 g a = (a * g, true, false) := by rfl

@[simp, grind =] theorem corner01_apply {G : Type*} [Mul G] (g b : G) :
    corner01 g b = (g * b, false, true) := by rfl

@[simp, grind =] theorem corner11_apply {G : Type*} [Mul G] (g a b : G) :
    corner11 g a b = (a * g * b, true, true) := by rfl

/-- Uniqueness of the right generator `b` in `corner11 g a b` given `(g, a)`. -/
theorem corner11_eq_iff_of_left_eq {g a b₁ b₂ : G} :
    corner11 g a b₁ = corner11 g a b₂ ↔ b₁ = b₂ := by
  simp [corner11_apply]

/-- Uniqueness of the left generator `a` in `corner11 g a b` given `(g, b)`. -/
theorem corner11_eq_iff_of_right_eq {g a₁ a₂ b : G} :
    corner11 g a₁ b = corner11 g a₂ b ↔ a₁ = a₂ := by
  simp [corner11_apply, mul_assoc]

/-- The `(1, 0)` and `(0, 1)` corners of any square have distinct underlying group elements. -/
theorem corner10_ne_corner01 {g : G} {a : C.A} {b : C.B} :
    (corner10 g a.1).1 ≠ (corner01 g b.1).1 :=
  C.noConj.ne_conj a.2 b.2 g

/-- The `(1, 1)` and `(0, 0)` corners of any square have distinct underlying group elements. -/
theorem corner11_ne_corner00 {g : G} {a : C.A} {b : C.B} :
    (corner11 g a.1 b.1).1 ≠ (corner00 g).1 :=
  C.noConj.mul_left_right_ne_self C.hB a.2 b.2 g

/-- The `(i, j)`-corner of a square `s = (g, a, b)`. -/
def cornerAt (i j : Bool) (s : C.Square) : G × Bool × Bool :=
  match i, j with
  | false, false => corner00 s.1
  | true, false => corner10 s.1 s.2.1.1
  | false, true => corner01 s.1 s.2.2.1
  | true, true => corner11 s.1 s.2.1.1 s.2.2.1

@[simp] theorem cornerAt_false_false (s : C.Square) :
    C.cornerAt false false s = corner00 s.1 := by rfl

@[simp] theorem cornerAt_true_false (s : C.Square) :
    C.cornerAt true false s = corner10 s.1 s.2.1.1 := by rfl

@[simp] theorem cornerAt_false_true (s : C.Square) :
    C.cornerAt false true s = corner01 s.1 s.2.2.1 := by rfl

@[simp] theorem cornerAt_true_true (s : C.Square) :
    C.cornerAt true true s = corner11 s.1 s.2.1.1 s.2.2.1 := by rfl

/-- The four corners of a square `s = (g, a, b)` indexed by `Fin 4`. -/
def squareCorners (s : C.Square) : Fin 4 → G × Bool × Bool
  | ⟨0, _⟩ => corner00 s.1
  | ⟨1, _⟩ => corner10 s.1 s.2.1.1
  | ⟨2, _⟩ => corner01 s.1 s.2.2.1
  | ⟨3, _⟩ => corner11 s.1 s.2.1.1 s.2.2.1

@[simp] theorem squareCorners_zero (s : C.Square) : C.squareCorners s 0 = corner00 s.1 := by rfl

@[simp] theorem squareCorners_one (s : C.Square) :
    C.squareCorners s 1 = corner10 s.1 s.2.1.1 := by rfl

@[simp] theorem squareCorners_two (s : C.Square) :
    C.squareCorners s 2 = corner01 s.1 s.2.2.1 := by rfl

@[simp] theorem squareCorners_three (s : C.Square) :
    C.squareCorners s 3 = corner11 s.1 s.2.1.1 s.2.2.1 := by rfl

/-- The four corners `C.squareCorners s : Fin 4 → G × Bool × Bool` of a square are distinct. -/
theorem squareCorners_injective (s : C.Square) : Function.Injective (C.squareCorners s) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [squareCorners]

/-- The 4-element `Finset` of corners of a square `s`. -/
def squareCornerFinset [DecidableEq G] (s : C.Square) : Finset (G × Bool × Bool) :=
  Finset.univ.image (C.squareCorners s)

/-- Definitional expansion of `C.squareCornerFinset s`. -/
theorem squareCornerFinset_def [DecidableEq G] (s : C.Square) :
    C.squareCornerFinset s = Finset.univ.image (C.squareCorners s) := by rfl

/-- Every square has exactly `4` distinct corners in `C.squareCornerFinset s`. -/
theorem card_squareCornerFinset [DecidableEq G] (s : C.Square) :
    (C.squareCornerFinset s).card = 4 := by
  rw [squareCornerFinset, Finset.card_image_of_injective _ (C.squareCorners_injective s),
    Finset.card_fin]

/-- The four underlying group elements `(g, a * g, g * b, a * g * b)` of any square are
pairwise distinct. -/
theorem squareGroupCorners_pairwise_ne (s : C.Square) :
    Pairwise (fun i j : Fin 4 ↦ (C.squareCorners s i).1 ≠ (C.squareCorners s j).1) := by
  rcases s with ⟨g, ⟨a, ha⟩, ⟨b, hb⟩⟩
  have ha1 : a ≠ 1 := C.hA.ne_one ha
  have hb1 : b ≠ 1 := C.hB.ne_one hb
  have h11 : a * g * b ≠ g := C.noConj.mul_left_right_ne_self C.hB ha hb g
  have hnc : a * g ≠ g * b := C.noConj.ne_conj ha hb g
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp [ha1]
  · simp [hb1]
  · exact h11.symm
  · simp [ha1]
  · exact absurd rfl hij
  · exact hnc
  · simp [hb1, mul_assoc]
  · simp [hb1]
  · exact hnc.symm
  · exact absurd rfl hij
  · simp [ha1]
  · exact h11
  · simp [hb1, mul_assoc]
  · simp [ha1]
  · exact absurd rfl hij

/-- A vertex `v` belongs to the corner range of `s` iff `C.cornerAt v.2.1 v.2.2 s = v`. -/
theorem mem_range_squareCorners_iff_cornerAt (v : G × Bool × Bool) (s : C.Square) :
    v ∈ Set.range (C.squareCorners s) ↔ C.cornerAt v.2.1 v.2.2 s = v := by
  rcases v with ⟨g, i, j⟩
  constructor
  · rintro ⟨k, hk⟩; fin_cases k <;> simp only [squareCorners] at hk <;> cases hk <;> simp
  · intro h
    cases i <;> cases j
    · exact ⟨0, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨3, by simpa using h⟩

/-- A vertex `v` belongs to `C.squareCornerFinset s` iff `C.cornerAt v.2.1 v.2.2 s = v`. -/
@[simp] theorem mem_squareCornerFinset_iff [DecidableEq G] (v : G × Bool × Bool) (s : C.Square) :
    v ∈ C.squareCornerFinset s ↔ C.cornerAt v.2.1 v.2.2 s = v := by
  rw [squareCornerFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨k, _, hk⟩
    exact (C.mem_range_squareCorners_iff_cornerAt v s).mp ⟨k, hk⟩
  · intro h
    obtain ⟨k, hk⟩ := (C.mem_range_squareCorners_iff_cornerAt v s).mpr h
    exact ⟨k, Finset.mem_univ k, hk⟩

/-- Explicit local link bijection `C.A × C.B ≃ { s : C.Square // C.cornerAt v.2.1 v.2.2 s = v }`
at every vertex `v ∈ G × Bool × Bool`. -/
def localLinkEquiv (v : G × Bool × Bool) :
    (C.A × C.B) ≃ { s : C.Square // C.cornerAt v.2.1 v.2.2 s = v } where
  toFun ab := match v with
    | (g, false, false) => ⟨(g, ab.1, ab.2), by simp⟩
    | (g, true, false) => ⟨(ab.1.1 * g, C.invA ab.1, ab.2), by simp⟩
    | (g, false, true) => ⟨(g * ab.2.1, ab.1, C.invB ab.2), by simp⟩
    | (g, true, true) => ⟨(ab.1.1 * g * ab.2.1, C.invA ab.1, C.invB ab.2), by simp [mul_assoc]⟩
  invFun s := match v with
    | (_, false, false) => (s.1.2.1, s.1.2.2)
    | (_, true, false) => (C.invA s.1.2.1, s.1.2.2)
    | (_, false, true) => (s.1.2.1, C.invB s.1.2.2)
    | (_, true, true) => (C.invA s.1.2.1, C.invB s.1.2.2)
  left_inv ab := by rcases v with ⟨g, i, j⟩; cases i <;> cases j <;> simp
  right_inv s := by
    rcases s with ⟨⟨g₀, a₀, b₀⟩, hs⟩; rcases v with ⟨g, i, j⟩
    cases i <;> cases j
    · simp only [cornerAt_false_false, corner00_apply, Prod.mk.injEq] at hs
      ext <;> simp [hs.1]
    · simp only [cornerAt_false_true, corner01_apply, Prod.mk.injEq] at hs
      ext <;> simp [← hs.1]
    · simp only [cornerAt_true_false, corner10_apply, Prod.mk.injEq] at hs
      ext <;> simp [← hs.1]
    · simp only [cornerAt_true_true, corner11_apply, Prod.mk.injEq] at hs
      ext <;> simp [← hs.1, mul_assoc]

@[simp] theorem localLinkEquiv_apply_false_false (g : G) (a : C.A) (b : C.B) :
    (C.localLinkEquiv (g, false, false) (a, b)).1 = (g, a, b) := by rfl

@[simp] theorem localLinkEquiv_apply_true_false (g : G) (a : C.A) (b : C.B) :
    (C.localLinkEquiv (g, true, false) (a, b)).1 = (a.1 * g, C.invA a, b) := by rfl

@[simp] theorem localLinkEquiv_apply_false_true (g : G) (a : C.A) (b : C.B) :
    (C.localLinkEquiv (g, false, true) (a, b)).1 = (g * b.1, a, C.invB b) := by rfl

@[simp] theorem localLinkEquiv_apply_true_true (g : G) (a : C.A) (b : C.B) :
    (C.localLinkEquiv (g, true, true) (a, b)).1 = (a.1 * g * b.1, C.invA a, C.invB b) := by rfl

@[simp] theorem localLinkEquiv_symm_apply_false_false (g : G)
    (s : { s : C.Square // C.cornerAt false false s = (g, false, false) }) :
    (C.localLinkEquiv (g, false, false)).symm s = (s.1.2.1, s.1.2.2) := by rfl

@[simp] theorem localLinkEquiv_symm_apply_true_false (g : G)
    (s : { s : C.Square // C.cornerAt true false s = (g, true, false) }) :
    (C.localLinkEquiv (g, true, false)).symm s = (C.invA s.1.2.1, s.1.2.2) := by rfl

@[simp] theorem localLinkEquiv_symm_apply_false_true (g : G)
    (s : { s : C.Square // C.cornerAt false true s = (g, false, true) }) :
    (C.localLinkEquiv (g, false, true)).symm s = (s.1.2.1, C.invB s.1.2.2) := by rfl

@[simp] theorem localLinkEquiv_symm_apply_true_true (g : G)
    (s : { s : C.Square // C.cornerAt true true s = (g, true, true) }) :
    (C.localLinkEquiv (g, true, true)).symm s = (C.invA s.1.2.1, C.invB s.1.2.2) := by rfl

/-- Local link bijection against `{ s : C.Square // v ∈ Set.range (C.squareCorners s) }`. -/
def localLinkCornersEquiv (v : G × Bool × Bool) :
    (C.A × C.B) ≃ { s : C.Square // v ∈ Set.range (C.squareCorners s) } :=
  (C.localLinkEquiv v).trans
    (Equiv.subtypeEquivRight fun s ↦ (C.mem_range_squareCorners_iff_cornerAt v s).symm)

/-- Definitional expansion of `C.localLinkCornersEquiv v`. -/
theorem localLinkCornersEquiv_def (v : G × Bool × Bool) :
    C.localLinkCornersEquiv v = (C.localLinkEquiv v).trans
      (Equiv.subtypeEquivRight fun s ↦ (C.mem_range_squareCorners_iff_cornerAt v s).symm) := by
  rfl

@[simp] theorem localLinkCornersEquiv_apply (v : G × Bool × Bool) (ab : C.A × C.B) :
    (C.localLinkCornersEquiv v ab).1 = (C.localLinkEquiv v ab).1 := by rfl

@[simp] theorem localLinkCornersEquiv_symm_apply (v : G × Bool × Bool)
    (s : { s : C.Square // v ∈ Set.range (C.squareCorners s) }) :
    (C.localLinkCornersEquiv v).symm s =
      (C.localLinkEquiv v).symm ⟨s.1, (C.mem_range_squareCorners_iff_cornerAt v s.1).mp s.2⟩ := by
  rfl

/-- Every vertex `v ∈ G × Bool × Bool` is incident to exactly `|C.A| * |C.B|` squares. -/
theorem card_squares_at_vertex [Fintype G] [DecidableEq G] (v : G × Bool × Bool) :
    (Finset.univ.filter fun s : C.Square ↦ v ∈ Set.range (C.squareCorners s)).card =
      Fintype.card C.A * Fintype.card C.B := by
  rw [← Fintype.card_subtype, ← Fintype.card_congr (C.localLinkCornersEquiv v), Fintype.card_prod]

end BasicGeometry

/-! ### 3. $\mathbb{F}_2$ Boundary and Coboundary Maps ($\partial_1 \circ \partial_2 = 0$) -/

section ChainComplex

variable {G : Type*} [Group G] (C : LeftRightCayleySquare G)

/-- The $\mathbb{F}_2$-linear 2-boundary map `∂₂ : C₂ →ₗ[ZMod 2] C₁` from squares to edges. -/
def boundary₂ : (C.Square → ZMod 2) →ₗ[ZMod 2] (C.Edge → ZMod 2) where
  toFun y e := match e with
    | Sum.inl (g, a, false) => ∑ b : C.B, y (g, a, b)
    | Sum.inl (g, a, true) => ∑ b : C.B, y (g * b.1⁻¹, a, b)
    | Sum.inr (g, b, false) => ∑ a : C.A, y (g, a, b)
    | Sum.inr (g, b, true) => ∑ a : C.A, y (a.1⁻¹ * g, a, b)
  map_add' _ _ := by
    ext e; rcases e with ⟨g, a, _ | _⟩ | ⟨g, b, _ | _⟩ <;> simp [Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext e; rcases e with ⟨g, a, _ | _⟩ | ⟨g, b, _ | _⟩ <;> simp [Finset.mul_sum]

@[simp] theorem boundary₂_inl_false (y : C.Square → ZMod 2) (g : G) (a : C.A) :
    C.boundary₂ y (Sum.inl (g, a, false)) = ∑ b : C.B, y (g, a, b) := by rfl

@[simp] theorem boundary₂_inl_true (y : C.Square → ZMod 2) (g : G) (a : C.A) :
    C.boundary₂ y (Sum.inl (g, a, true)) = ∑ b : C.B, y (g * b.1⁻¹, a, b) := by rfl

@[simp] theorem boundary₂_inr_false (y : C.Square → ZMod 2) (g : G) (b : C.B) :
    C.boundary₂ y (Sum.inr (g, b, false)) = ∑ a : C.A, y (g, a, b) := by rfl

@[simp] theorem boundary₂_inr_true (y : C.Square → ZMod 2) (g : G) (b : C.B) :
    C.boundary₂ y (Sum.inr (g, b, true)) = ∑ a : C.A, y (a.1⁻¹ * g, a, b) := by rfl

/-- The $\mathbb{F}_2$-linear 1-boundary map `∂₁ : C₁ →ₗ[ZMod 2] C₀` from edges to vertices. -/
def boundary₁ : (C.Edge → ZMod 2) →ₗ[ZMod 2] (G × Bool × Bool → ZMod 2) where
  toFun z v := match v with
    | (g, false, false) =>
        (∑ a : C.A, z (Sum.inl (g, a, false))) + (∑ b : C.B, z (Sum.inr (g, b, false)))
    | (g, true, false) =>
        (∑ a : C.A, z (Sum.inl (a.1⁻¹ * g, a, false))) + (∑ b : C.B, z (Sum.inr (g, b, true)))
    | (g, false, true) =>
        (∑ a : C.A, z (Sum.inl (g, a, true))) + (∑ b : C.B, z (Sum.inr (g * b.1⁻¹, b, false)))
    | (g, true, true) =>
        (∑ a : C.A, z (Sum.inl (a.1⁻¹ * g, a, true))) +
          (∑ b : C.B, z (Sum.inr (g * b.1⁻¹, b, true)))
  map_add' _ _ := by
    ext ⟨g, i, j⟩
    cases i <;> cases j <;> simp only [Pi.add_apply, Finset.sum_add_distrib] <;> ring
  map_smul' _ _ := by
    ext ⟨g, i, j⟩
    cases i <;> cases j <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_add]

@[simp] theorem boundary₁_false_false (z : C.Edge → ZMod 2) (g : G) :
    C.boundary₁ z (g, false, false) =
      (∑ a : C.A, z (Sum.inl (g, a, false))) + (∑ b : C.B, z (Sum.inr (g, b, false))) := by rfl

@[simp] theorem boundary₁_true_false (z : C.Edge → ZMod 2) (g : G) :
    C.boundary₁ z (g, true, false) =
      (∑ a : C.A, z (Sum.inl (a.1⁻¹ * g, a, false))) +
        (∑ b : C.B, z (Sum.inr (g, b, true))) := by rfl

@[simp] theorem boundary₁_false_true (z : C.Edge → ZMod 2) (g : G) :
    C.boundary₁ z (g, false, true) =
      (∑ a : C.A, z (Sum.inl (g, a, true))) +
        (∑ b : C.B, z (Sum.inr (g * b.1⁻¹, b, false))) := by rfl

@[simp] theorem boundary₁_true_true (z : C.Edge → ZMod 2) (g : G) :
    C.boundary₁ z (g, true, true) =
      (∑ a : C.A, z (Sum.inl (a.1⁻¹ * g, a, true))) +
        (∑ b : C.B, z (Sum.inr (g * b.1⁻¹, b, true))) := by rfl

private theorem zmod_two_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

/-- Unconditional $\mathbb{F}_2$ chain-complex identity `∂₁ ∘ ∂₂ = 0`. -/
theorem boundary_comp_eq_zero : C.boundary₁.comp C.boundary₂ = 0 := by
  ext y ⟨g, i, j⟩
  cases i <;> cases j
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, boundary₁_false_false,
      boundary₂_inl_false, boundary₂_inr_false]
    rw [Finset.sum_comm]; exact zmod_two_add_self _
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, boundary₁_false_true,
      boundary₂_inl_true, boundary₂_inr_false]
    rw [Finset.sum_comm]; exact zmod_two_add_self _
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, boundary₁_true_false,
      boundary₂_inl_false, boundary₂_inr_true]
    rw [Finset.sum_comm]; exact zmod_two_add_self _
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, boundary₁_true_true,
      boundary₂_inl_true, boundary₂_inr_true]
    rw [Finset.sum_comm]; simp_rw [mul_assoc]; exact zmod_two_add_self _

/-- The $\mathbb{F}_2$-linear 0-coboundary map `δ₀ : C⁰ →ₗ[ZMod 2] C¹`. -/
def coboundary₀ : (G × Bool × Bool → ZMod 2) →ₗ[ZMod 2] (C.Edge → ZMod 2) where
  toFun x e := match e with
    | Sum.inl (g, a, j) => x (g, false, j) + x (a.1 * g, true, j)
    | Sum.inr (g, b, i) => x (g, i, false) + x (g * b.1, i, true)
  map_add' _ _ := by
    ext e; rcases e with ⟨g, a, j⟩ | ⟨g, b, i⟩ <;> simp only [Pi.add_apply] <;> ring
  map_smul' _ _ := by
    ext e; rcases e with ⟨g, a, j⟩ | ⟨g, b, i⟩ <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add]

@[simp] theorem coboundary₀_inl (x : G × Bool × Bool → ZMod 2) (g : G) (a : C.A) (j : Bool) :
    C.coboundary₀ x (Sum.inl (g, a, j)) = x (g, false, j) + x (a.1 * g, true, j) := by rfl

@[simp] theorem coboundary₀_inr (x : G × Bool × Bool → ZMod 2) (g : G) (b : C.B) (i : Bool) :
    C.coboundary₀ x (Sum.inr (g, b, i)) = x (g, i, false) + x (g * b.1, i, true) := by rfl

/-- The $\mathbb{F}_2$-linear 1-coboundary map `δ₁ : C¹ →ₗ[ZMod 2] C²`. -/
def coboundary₁ : (C.Edge → ZMod 2) →ₗ[ZMod 2] (C.Square → ZMod 2) where
  toFun z s :=
    z (Sum.inl (s.1, s.2.1, false)) + z (Sum.inl (s.1 * s.2.2.1, s.2.1, true)) +
      z (Sum.inr (s.1, s.2.2, false)) + z (Sum.inr (s.2.1.1 * s.1, s.2.2, true))
  map_add' _ _ := by ext s; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem coboundary₁_apply (z : C.Edge → ZMod 2) (s : C.Square) :
    C.coboundary₁ z s =
      z (Sum.inl (s.1, s.2.1, false)) + z (Sum.inl (s.1 * s.2.2.1, s.2.1, true)) +
        z (Sum.inr (s.1, s.2.2, false)) + z (Sum.inr (s.2.1.1 * s.1, s.2.2, true)) := by rfl

/-- Unconditional $\mathbb{F}_2$ cochain-complex identity `δ₁ ∘ δ₀ = 0`. -/
theorem coboundary_comp_eq_zero : C.coboundary₁.comp C.coboundary₀ = 0 := by
  ext x ⟨g, a, b⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, coboundary₁_apply, coboundary₀_inl,
    coboundary₀_inr]
  have hz : ∀ u : ZMod 2, u + u = 0 := zmod_two_add_self
  rw [(mul_assoc a.1 g b.1).symm]
  calc
    (x (g, false, false) + x (a.1 * g, true, false)) +
        (x (g * b.1, false, true) + x (a.1 * g * b.1, true, true)) +
        (x (g, false, false) + x (g * b.1, false, true)) +
        (x (a.1 * g, true, false) + x (a.1 * g * b.1, true, true))
      = (x (g, false, false) + x (g, false, false)) +
          (x (a.1 * g, true, false) + x (a.1 * g, true, false)) +
          (x (g * b.1, false, true) + x (g * b.1, false, true)) +
          (x (a.1 * g * b.1, true, true) + x (a.1 * g * b.1, true, true)) := by ring
    _ = 0 := by simp [hz]

section Matrices

variable [DecidableEq G]

/-- Matrix representation of the 0-coboundary map `C.coboundary₀`. -/
def coboundaryMatrix₀ : Matrix C.Edge (G × Bool × Bool) (ZMod 2) :=
  Matrix.of fun e v ↦ match e with
    | Sum.inl (g, a, j) =>
        (if v = (g, false, j) then 1 else 0) + (if v = (a.1 * g, true, j) then 1 else 0)
    | Sum.inr (g, b, i) =>
        (if v = (g, i, false) then 1 else 0) + (if v = (g * b.1, i, true) then 1 else 0)

/-- Definitional expansion of `C.coboundaryMatrix₀`. -/
theorem coboundaryMatrix₀_def :
    C.coboundaryMatrix₀ = Matrix.of fun e v ↦ match e with
      | Sum.inl (g, a, j) =>
          (if v = (g, false, j) then 1 else 0) + (if v = (a.1 * g, true, j) then 1 else 0)
      | Sum.inr (g, b, i) =>
          (if v = (g, i, false) then 1 else 0) + (if v = (g * b.1, i, true) then 1 else 0) := by
  rfl

@[simp] theorem coboundaryMatrix₀_apply_inl (g : G) (a : C.A) (j : Bool) (v : G × Bool × Bool) :
    C.coboundaryMatrix₀ (Sum.inl (g, a, j)) v =
      (if v = (g, false, j) then 1 else 0) + (if v = (a.1 * g, true, j) then 1 else 0) := by rfl

@[simp] theorem coboundaryMatrix₀_apply_inr (g : G) (b : C.B) (i : Bool) (v : G × Bool × Bool) :
    C.coboundaryMatrix₀ (Sum.inr (g, b, i)) v =
      (if v = (g, i, false) then 1 else 0) + (if v = (g * b.1, i, true) then 1 else 0) := by rfl

/-- Matrix representation of the 1-coboundary map `C.coboundary₁`. -/
def coboundaryMatrix₁ : Matrix C.Square C.Edge (ZMod 2) :=
  Matrix.of fun s e ↦ match e with
    | Sum.inl (g', a', j) =>
        (if j = false ∧ g' = s.1 ∧ a' = s.2.1 then 1 else 0) +
          (if j = true ∧ g' = s.1 * s.2.2.1 ∧ a' = s.2.1 then 1 else 0)
    | Sum.inr (g', b', i) =>
        (if i = false ∧ g' = s.1 ∧ b' = s.2.2 then 1 else 0) +
          (if i = true ∧ g' = s.2.1.1 * s.1 ∧ b' = s.2.2 then 1 else 0)

/-- Definitional expansion of `C.coboundaryMatrix₁`. -/
theorem coboundaryMatrix₁_def :
    C.coboundaryMatrix₁ = Matrix.of fun s e ↦ match e with
      | Sum.inl (g', a', j) =>
          (if j = false ∧ g' = s.1 ∧ a' = s.2.1 then 1 else 0) +
            (if j = true ∧ g' = s.1 * s.2.2.1 ∧ a' = s.2.1 then 1 else 0)
      | Sum.inr (g', b', i) =>
          (if i = false ∧ g' = s.1 ∧ b' = s.2.2 then 1 else 0) +
            (if i = true ∧ g' = s.2.1.1 * s.1 ∧ b' = s.2.2 then 1 else 0) := by rfl

@[simp] theorem coboundaryMatrix₁_apply_inl (s : C.Square) (g' : G) (a' : C.A) (j : Bool) :
    C.coboundaryMatrix₁ s (Sum.inl (g', a', j)) =
      (if j = false ∧ g' = s.1 ∧ a' = s.2.1 then 1 else 0) +
        (if j = true ∧ g' = s.1 * s.2.2.1 ∧ a' = s.2.1 then 1 else 0) := by rfl

@[simp] theorem coboundaryMatrix₁_apply_inr (s : C.Square) (g' : G) (b' : C.B) (i : Bool) :
    C.coboundaryMatrix₁ s (Sum.inr (g', b', i)) =
      (if i = false ∧ g' = s.1 ∧ b' = s.2.2 then 1 else 0) +
        (if i = true ∧ g' = s.2.1.1 * s.1 ∧ b' = s.2.2 then 1 else 0) := by rfl

/-- Matrix representation of `C.boundary₁` as `C.coboundaryMatrix₀ᵀ`. -/
def boundaryMatrix₁ : Matrix (G × Bool × Bool) C.Edge (ZMod 2) := C.coboundaryMatrix₀ᵀ

/-- Definitional expansion of `C.boundaryMatrix₁` as `C.coboundaryMatrix₀ᵀ`. -/
theorem boundaryMatrix₁_def : C.boundaryMatrix₁ = C.coboundaryMatrix₀ᵀ := by rfl

@[simp] theorem boundaryMatrix₁_apply (v : G × Bool × Bool) (e : C.Edge) :
    C.boundaryMatrix₁ v e = C.coboundaryMatrix₀ e v := by rfl

/-- Matrix representation of `C.boundary₂` as `C.coboundaryMatrix₁ᵀ`. -/
def boundaryMatrix₂ : Matrix C.Edge C.Square (ZMod 2) := C.coboundaryMatrix₁ᵀ

/-- Definitional expansion of `C.boundaryMatrix₂` as `C.coboundaryMatrix₁ᵀ`. -/
theorem boundaryMatrix₂_def : C.boundaryMatrix₂ = C.coboundaryMatrix₁ᵀ := by rfl

@[simp] theorem boundaryMatrix₂_apply (e : C.Edge) (s : C.Square) :
    C.boundaryMatrix₂ e s = C.coboundaryMatrix₁ s e := by rfl

variable [Fintype G]

private lemma sum_ite_triple {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (a₀ : α) (b₀ : β) (c₀ : γ) (f : α → β → γ → ZMod 2) :
    (∑ a : α, ∑ b : β, ∑ c : γ, if c = c₀ ∧ a = a₀ ∧ b = b₀ then f a b c else 0) =
      f a₀ b₀ c₀ := by
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [ha]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ by simp [hc]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Action of `C.coboundaryMatrix₀` agrees with the linear map `C.coboundary₀`. -/
theorem coboundaryMatrix₀_mulVec (x : G × Bool × Bool → ZMod 2) :
    C.coboundaryMatrix₀ *ᵥ x = C.coboundary₀ x := by
  ext e
  rcases e with ⟨g, a, j⟩ | ⟨g, b, i⟩ <;>
    simp [coboundaryMatrix₀, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

/-- Action of `C.coboundaryMatrix₁` agrees with the linear map `C.coboundary₁`. -/
theorem coboundaryMatrix₁_mulVec (z : C.Edge → ZMod 2) :
    C.coboundaryMatrix₁ *ᵥ z = C.coboundary₁ z := by
  ext ⟨g, a, b⟩
  simp only [coboundaryMatrix₁, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, coboundary₁_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  rw [sum_ite_triple g a false (fun x y j ↦ z (Sum.inl (x, y, j))),
    sum_ite_triple (g * b.1) a true (fun x y j ↦ z (Sum.inl (x, y, j))),
    sum_ite_triple g b false (fun x y i ↦ z (Sum.inr (x, y, i))),
    sum_ite_triple (a.1 * g) b true (fun x y i ↦ z (Sum.inr (x, y, i)))]
  ring

/-- Matrix cochain-complex identity `C.coboundaryMatrix₁ * C.coboundaryMatrix₀ = 0`. -/
theorem coboundaryMatrix₁_mul_coboundaryMatrix₀ :
    C.coboundaryMatrix₁ * C.coboundaryMatrix₀ = 0 := by
  ext s v
  have hcol : (C.coboundaryMatrix₁ * C.coboundaryMatrix₀) *ᵥ Pi.single v (1 : ZMod 2) = 0 := by
    rw [← Matrix.mulVec_mulVec, C.coboundaryMatrix₀_mulVec, C.coboundaryMatrix₁_mulVec]
    have h0 := LinearMap.congr_fun C.coboundary_comp_eq_zero (Pi.single v (1 : ZMod 2))
    simpa [LinearMap.comp_apply] using h0
  simpa [Matrix.mulVec_single] using congrFun hcol s

/-- Matrix chain-complex identity `C.boundaryMatrix₁ * C.boundaryMatrix₂ = 0`. -/
theorem boundaryMatrix₁_mul_boundaryMatrix₂ :
    C.boundaryMatrix₁ * C.boundaryMatrix₂ = 0 := by
  rw [boundaryMatrix₁, boundaryMatrix₂, ← Matrix.transpose_mul,
    C.coboundaryMatrix₁_mul_coboundaryMatrix₀, Matrix.transpose_zero]

private lemma sum_eq_self_left {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ : α) (f : α → ZMod 2) : (∑ x : α, if a₀ = x then f x else 0) = f a₀ := by
  rw [Finset.sum_eq_single a₀ (fun _ _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma sum_eq_mul_right {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (g b : H) (f : H → ZMod 2) : (∑ x : H, if g = x * b then f x else 0) = f (g * b⁻¹) := by
  rw [Finset.sum_eq_single (g * b⁻¹)
    (fun _ _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd (eq_mul_inv_of_mul_eq h.symm) hx)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [inv_mul_cancel_right, ↓reduceIte]

private lemma sum_eq_mul_left {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (g a : H) (f : H → ZMod 2) : (∑ x : H, if g = a * x then f x else 0) = f (a⁻¹ * g) := by
  rw [Finset.sum_eq_single (a⁻¹ * g)
    (fun _ _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd (eq_inv_mul_of_mul_eq h.symm) hx)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [mul_inv_cancel_left, ↓reduceIte]

/-- Action of `C.boundaryMatrix₁` agrees with the linear map `C.boundary₁`. -/
theorem boundaryMatrix₁_mulVec (z : C.Edge → ZMod 2) :
    C.boundaryMatrix₁ *ᵥ z = C.boundary₁ z := by
  ext ⟨g, i, j⟩
  simp only [boundaryMatrix₁, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    coboundaryMatrix₀, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  cases i <;> cases j
  · simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, and_true, false_and, ↓reduceIte,
      Finset.sum_const_zero, zero_add, add_zero, boundary₁_false_false, true_and, Fintype.sum_bool]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun a _ ↦ sum_eq_self_left g _)]
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ sum_eq_self_left g _
  · simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true,
      false_and, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero, boundary₁_false_true,
      true_and, Fintype.sum_bool]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun a _ ↦ sum_eq_self_left g _)]
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ sum_eq_mul_right g b.1 _
  · simp only [Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_false, and_true,
      false_and, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero, boundary₁_true_false,
      true_and, Fintype.sum_bool]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun a _ ↦ sum_eq_mul_left g a.1 _)]
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ sum_eq_self_left g _
  · simp only [Prod.mk.injEq, Bool.true_eq_false, and_false, and_true, false_and, ↓reduceIte,
      Finset.sum_const_zero, zero_add, add_zero, boundary₁_true_true, true_and, Fintype.sum_bool]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun a _ ↦ sum_eq_mul_left g a.1 _)]
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ sum_eq_mul_right g b.1 _

/-- Action of `C.boundaryMatrix₂` agrees with the linear map `C.boundary₂`. -/
theorem boundaryMatrix₂_mulVec (y : C.Square → ZMod 2) :
    C.boundaryMatrix₂ *ᵥ y = C.boundary₂ y := by
  ext e
  simp only [boundaryMatrix₂, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    coboundaryMatrix₁, Matrix.of_apply, Fintype.sum_prod_type]
  rcases e with ⟨g, a, _ | _⟩ | ⟨g, b, _ | _⟩
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte, add_zero, true_and, ite_mul, one_mul,
      zero_mul, boundary₂_inl_false]
    rw [Finset.sum_eq_single g (fun x _ hx ↦ Finset.sum_eq_zero fun a' _ ↦
        Finset.sum_eq_zero fun b' _ ↦ by simp [Ne.symm hx])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [true_and]
    rw [Finset.sum_eq_single a (fun a' _ ha' ↦ Finset.sum_eq_zero fun b' _ ↦ by simp [Ne.symm ha'])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · simp only [Bool.true_eq_false, false_and, ↓reduceIte, zero_add, true_and, ite_mul, one_mul,
      zero_mul, boundary₂_inl_true]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single a (fun a' _ ha' ↦ Finset.sum_eq_zero fun x _ ↦
        Finset.sum_eq_zero fun b' _ ↦ by simp [Ne.symm ha'])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [and_true]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ sum_eq_mul_right g b.1 (fun x ↦ y (x, a, b))
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte, add_zero, true_and, ite_mul, one_mul,
      zero_mul, boundary₂_inr_false]
    rw [Finset.sum_eq_single g (fun x _ hx ↦ Finset.sum_eq_zero fun a' _ ↦
        Finset.sum_eq_zero fun b' _ ↦ by simp [Ne.symm hx])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [true_and]
    exact Finset.sum_congr rfl fun a _ ↦ sum_eq_self_left b (fun b' ↦ y (g, a, b'))
  · simp only [Bool.true_eq_false, false_and, ↓reduceIte, zero_add, true_and, ite_mul, one_mul,
      zero_mul, boundary₂_inr_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b (fun b' _ hb' ↦ Finset.sum_eq_zero fun x _ ↦ by simp [Ne.symm hb'])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [and_true]
    exact sum_eq_mul_left g a.1 (fun x ↦ y (x, a, b))

end Matrices

end ChainComplex

end LeftRightCayleySquare

end InformationTheory
