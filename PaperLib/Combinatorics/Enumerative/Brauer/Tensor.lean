module

public import PaperLib.Combinatorics.Enumerative.PlanarMatching.Tensor
public import TauCeti.Combinatorics.Brauer.Planar

/-!
# Horizontal Tensor Product and Monoidal Interchange of Brauer Diagrams

This module constructs the horizontal monoidal structure on Brauer diagrams
`TauCeti.BrauerDiagram k` and establishes its compatibility with boundary transport, vertical
reflection, numerical invariants, vertical diagram stacking, middle-loop counting, and planarity.

Given perfect matchings on `α` and `β`, their disjoint sum `PaperLib.PerfectMatching.sumCongr`
pairs each summand independently on `α ⊕ β`. Reindexing `(Fin k₁ ⊕ Fin k₁) ⊕ (Fin k₂ ⊕ Fin k₂)` to
`Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂)` via `PaperLib.BrauerDiagram.tensorBoundaryEquiv` transports this
disjoint sum to the horizontal tensor product
`PaperLib.BrauerDiagram.tensor D₁ D₂ : BrauerDiagram (k₁ + k₂)`, placing `D₁` to the left of `D₂`.
Specializing the right factor to the single-strand identity diagram yields strand addition
`PaperLib.BrauerDiagram.addStrand D : BrauerDiagram (k + 1)`.

We establish joint injectivity of `tensor`, unit and associativity coherence up to
`PaperLib.BrauerDiagram.cast`, interaction with permutation and cap-cup generators, strict
distributivity of vertical reflection `TauCeti.BrauerDiagram.flip`, and additivity of propagating
numbers, cap counts, and cup counts, alongside an explicit non-commutativity witness. We then prove
the strict monoidal interchange law for `TauCeti.composeDiagram` and additivity of
`TauCeti.middleLoopCount` over horizontal tensor products, characterize planarity of
`BrauerDiagram.tensor D₁ D₂`, and show that `TauCeti.TLDiagram.toBrauerDiagram` intertwines
`PaperLib.TLDiagram.tensor` with `PaperLib.BrauerDiagram.tensor`.

## Main definitions

- `PaperLib.PerfectMatching.sumCongr`: disjoint sum of perfect matchings on `α ⊕ β`.
- `PaperLib.BrauerDiagram.cast`: boundary transport `BrauerDiagram k ≃ BrauerDiagram k'` along
  `k = k'`.
- `PaperLib.BrauerDiagram.tensorBoundaryEquiv`: boundary reindexing equivalence
  `(Fin k₁ ⊕ Fin k₁) ⊕ (Fin k₂ ⊕ Fin k₂) ≃ Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂)`.
- `PaperLib.BrauerDiagram.tensor`: horizontal tensor product placing `D₁ : BrauerDiagram k₁` to the
  left of `D₂ : BrauerDiagram k₂`.
- `PaperLib.BrauerDiagram.addStrand`: right-strand addition `tensor D (permToBrauer 1)`.

## Main results

- `PaperLib.BrauerDiagram.tensor_eq_tensor_iff`, `PaperLib.BrauerDiagram.addStrand_injective`:
  injectivity of horizontal tensor product and strand addition.
- `PaperLib.BrauerDiagram.tensor_zero_right`, `PaperLib.BrauerDiagram.zero_tensor_left`,
  `PaperLib.BrauerDiagram.tensor_assoc`: monoidal unit and associativity laws up to boundary
  transport.
- `PaperLib.BrauerDiagram.flip_tensor`, `PaperLib.BrauerDiagram.propagatingNumber_tensor`,
  `PaperLib.BrauerDiagram.card_bottomCap_tensor`, `PaperLib.BrauerDiagram.card_topCup_tensor`:
  reflection distributivity and additivity of boundary invariants.
- `PaperLib.BrauerDiagram.exists_tensor_ne_comm`: witness that horizontal tensor product is
  non-commutative even up to boundary transport.
- `PaperLib.BrauerDiagram.composeDiagram_tensor`, `PaperLib.BrauerDiagram.middleLoopCount_tensor`:
  strict monoidal interchange for vertical stacking and additivity of middle-loop counts.
- `PaperLib.BrauerDiagram.isPlanar_tensor_iff`, `PaperLib.TLDiagram.toBrauerDiagram_tensor`:
  planarity characterization of horizontal tensor products and compatibility with Temperley–Lieb
  diagrams.

## References

- R. Brauer, *On Algebras Which are Connected with the Semisimple Continuous Groups*, Ann. of Math.
  **38** (1937), 857–872 (DOI: 10.2307/1968843).
- H. Wenzl, *On the Structure of Brauer's Centralizer Algebras*, Ann. of Math. **128** (1988),
  173–193 (DOI: 10.2307/1971466).
- L. H. Kauffman and S. Lins, *Temperley–Lieb Recoupling Theory and Invariants of 3-Manifolds*,
  Princeton Univ. Press, 1994 (DOI: 10.1515/9781400882533).
-/

public section

open Equiv Finset

namespace PaperLib

open TauCeti

namespace PerfectMatching

open TauCeti.PerfectMatching

/-! ### Disjoint sum of perfect matchings -/

/-- Disjoint sum of two perfect matchings on `α ⊕ β`, pairing elements of `α` according to `D₁` and
elements of `β` according to `D₂`. -/
@[expose]
def sumCongr {α β : Type*} (D₁ : PerfectMatching α) (D₂ : PerfectMatching β) :
    PerfectMatching (α ⊕ β) :=
  ⟨Equiv.Perm.sumCongr D₁.val D₂.val, isPerfectMatching_iff.mpr
    ⟨fun x ↦ by rcases x with a | b <;> simp, fun x ↦ by rcases x with a | b <;> simp⟩⟩

/-- Unfolding formula for `PerfectMatching.sumCongr`. -/
theorem sumCongr_def {α β : Type*} (D₁ : PerfectMatching α) (D₂ : PerfectMatching β) :
    sumCongr D₁ D₂ =
      ⟨Equiv.Perm.sumCongr D₁.val D₂.val, isPerfectMatching_iff.mpr
        ⟨fun x ↦ by rcases x with a | b <;> simp, fun x ↦ by rcases x with a | b <;> simp⟩⟩ :=
  rfl

/-- `PerfectMatching.sumCongr` acts on the left summand via the first matching. -/
@[simp, grind =]
theorem sumCongr_val_inl {α β : Type*} (D₁ : PerfectMatching α) (D₂ : PerfectMatching β) (a : α) :
    (sumCongr D₁ D₂).val (Sum.inl a) = Sum.inl (D₁.val a) :=
  rfl

/-- `PerfectMatching.sumCongr` acts on the right summand via the second matching. -/
@[simp, grind =]
theorem sumCongr_val_inr {α β : Type*} (D₁ : PerfectMatching α) (D₂ : PerfectMatching β) (b : β) :
    (sumCongr D₁ D₂).val (Sum.inr b) = Sum.inr (D₂.val b) :=
  rfl

end PerfectMatching

namespace BrauerDiagram

open TauCeti.BrauerDiagram

/-! ### Boundary transport -/

/-- Transport of Brauer diagrams along an equality `h : k = k'` of strand counts, relabelling both
bottom and top boundary rows via `finCongr h`. -/
@[expose]
def cast {k k' : ℕ} (h : k = k') : BrauerDiagram k ≃ BrauerDiagram k' :=
  TauCeti.PerfectMatching.congr (Equiv.sumCongr (finCongr h) (finCongr h))

/-- Unfolding formula for `BrauerDiagram.cast`. -/
theorem cast_def {k k' : ℕ} (h : k = k') (D : BrauerDiagram k) :
    cast h D = TauCeti.PerfectMatching.congr (Equiv.sumCongr (finCongr h) (finCongr h)) D :=
  rfl

/-- Evaluation of `BrauerDiagram.cast` at a bottom boundary point. -/
@[simp, grind =]
theorem cast_val_inl {k k' : ℕ} (h : k = k') (D : BrauerDiagram k) (i : Fin k') :
    (cast h D).val (Sum.inl i) =
      Sum.map (Fin.cast h) (Fin.cast h) (D.val (Sum.inl (Fin.cast h.symm i))) := by
  rw [cast_def, TauCeti.PerfectMatching.congr_val_apply]; rfl

/-- Evaluation of `BrauerDiagram.cast` at a top boundary point. -/
@[simp, grind =]
theorem cast_val_inr {k k' : ℕ} (h : k = k') (D : BrauerDiagram k) (j : Fin k') :
    (cast h D).val (Sum.inr j) =
      Sum.map (Fin.cast h) (Fin.cast h) (D.val (Sum.inr (Fin.cast h.symm j))) := by
  rw [cast_def, TauCeti.PerfectMatching.congr_val_apply]; rfl

/-- Boundary transport along a reflexive equality is the identity equivalence. -/
@[simp]
theorem cast_refl {k : ℕ} (h : k = k) : cast h = Equiv.refl (BrauerDiagram k) := by
  ext D : 1
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  rcases x with i | j <;> simp

/-- Inverting `BrauerDiagram.cast` transports along the symmetric equality. -/
@[simp]
theorem cast_symm {k k' : ℕ} (h : k = k') : (cast h).symm = cast h.symm := by subst h; simp

/-- Composing two boundary-transport equivalences transports along the transitive equality. -/
@[simp]
theorem cast_trans {k k' k'' : ℕ} (h : k = k') (h' : k' = k'') :
    (cast h).trans (cast h') = cast (h.trans h') := by subst h h'; simp

/-- Successive boundary transports compose into transport along the transitive equality. -/
@[simp]
theorem cast_cast {k k' k'' : ℕ} (h : k = k') (h' : k' = k'') (D : BrauerDiagram k) :
    cast h' (cast h D) = cast (h.trans h') D := by subst h h'; simp

/-- Boundary transport carries the identity permutation diagram to itself. -/
@[simp]
theorem cast_permToBrauer_one {k k' : ℕ} (h : k = k') :
    cast h (permToBrauer 1) = permToBrauer 1 := by subst h; simp

/-- Vertical reflection commutes with boundary transport. -/
@[simp]
theorem flip_cast {k k' : ℕ} (h : k = k') (D : BrauerDiagram k) :
    (cast h D).flip = cast h D.flip := by subst h; simp

/-- Boundary transport preserves the propagating number. -/
@[simp]
theorem propagatingNumber_cast {k k' : ℕ} (h : k = k') (D : BrauerDiagram k) :
    (cast h D).propagatingNumber = D.propagatingNumber := by subst h; simp

/-- Boundary transport preserves planarity. -/
@[simp]
theorem isPlanar_cast {k k' : ℕ} (h : k = k') (D : BrauerDiagram k) :
    (cast h D).IsPlanar ↔ D.IsPlanar := by subst h; simp

/-- Boundary transport distributes over vertical diagram composition. -/
theorem cast_composeDiagram {k k' : ℕ} (h : k = k') (D₁ D₂ : BrauerDiagram k) :
    cast h (composeDiagram D₁ D₂) = composeDiagram (cast h D₁) (cast h D₂) := by subst h; simp

/-- Boundary transport preserves the middle-loop count of a vertical stack. -/
@[simp]
theorem middleLoopCount_cast {k k' : ℕ} (h : k = k') (D₁ D₂ : BrauerDiagram k) :
    middleLoopCount (cast h D₁) (cast h D₂) = middleLoopCount D₁ D₂ := by subst h; simp

/-! ### Horizontal tensor product and strand addition -/

/-- Reindexing equivalence between the disjoint union of the boundaries of `k₁`-strand and
`k₂`-strand Brauer diagrams and the boundary of a `(k₁ + k₂)`-strand Brauer diagram, placing the
left boundary via `Fin.castAdd k₂` and the right boundary via `Fin.natAdd k₁`. -/
@[expose]
def tensorBoundaryEquiv (k₁ k₂ : ℕ) :
    (Fin k₁ ⊕ Fin k₁) ⊕ (Fin k₂ ⊕ Fin k₂) ≃ Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂) :=
  (Equiv.sumSumSumComm (Fin k₁) (Fin k₁) (Fin k₂) (Fin k₂)).trans
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

/-- Unfolding formula for `tensorBoundaryEquiv`. -/
theorem tensorBoundaryEquiv_def (k₁ k₂ : ℕ) :
    tensorBoundaryEquiv k₁ k₂ =
      (Equiv.sumSumSumComm (Fin k₁) (Fin k₁) (Fin k₂) (Fin k₂)).trans
        (Equiv.sumCongr finSumFinEquiv finSumFinEquiv) :=
  rfl

/-- `tensorBoundaryEquiv` maps a left-factor bottom point via `Fin.castAdd k₂`. -/
@[simp, grind =]
theorem tensorBoundaryEquiv_inl_inl (k₁ k₂ : ℕ) (i₁ : Fin k₁) :
    tensorBoundaryEquiv k₁ k₂ (Sum.inl (Sum.inl i₁)) = Sum.inl (Fin.castAdd k₂ i₁) := by
  simp [tensorBoundaryEquiv_def]

/-- `tensorBoundaryEquiv` maps a left-factor top point via `Fin.castAdd k₂`. -/
@[simp, grind =]
theorem tensorBoundaryEquiv_inl_inr (k₁ k₂ : ℕ) (j₁ : Fin k₁) :
    tensorBoundaryEquiv k₁ k₂ (Sum.inl (Sum.inr j₁)) = Sum.inr (Fin.castAdd k₂ j₁) := by
  simp [tensorBoundaryEquiv_def]

/-- `tensorBoundaryEquiv` maps a right-factor bottom point via `Fin.natAdd k₁`. -/
@[simp, grind =]
theorem tensorBoundaryEquiv_inr_inl (k₁ k₂ : ℕ) (i₂ : Fin k₂) :
    tensorBoundaryEquiv k₁ k₂ (Sum.inr (Sum.inl i₂)) = Sum.inl (Fin.natAdd k₁ i₂) := by
  simp [tensorBoundaryEquiv_def]

/-- `tensorBoundaryEquiv` maps a right-factor top point via `Fin.natAdd k₁`. -/
@[simp, grind =]
theorem tensorBoundaryEquiv_inr_inr (k₁ k₂ : ℕ) (j₂ : Fin k₂) :
    tensorBoundaryEquiv k₁ k₂ (Sum.inr (Sum.inr j₂)) = Sum.inr (Fin.natAdd k₁ j₂) := by
  simp [tensorBoundaryEquiv_def]

/-- Inverse of `tensorBoundaryEquiv` on a bottom point in the left block. -/
@[simp, grind =]
theorem tensorBoundaryEquiv_symm_inl_castAdd (k₁ k₂ : ℕ) (i₁ : Fin k₁) :
    (tensorBoundaryEquiv k₁ k₂).symm (Sum.inl (Fin.castAdd k₂ i₁)) = Sum.inl (Sum.inl i₁) :=
  (Equiv.symm_apply_eq _).mpr (tensorBoundaryEquiv_inl_inl k₁ k₂ i₁).symm

/-- Inverse of `tensorBoundaryEquiv` on a top point in the left block. -/
@[simp, grind =]
theorem tensorBoundaryEquiv_symm_inr_castAdd (k₁ k₂ : ℕ) (j₁ : Fin k₁) :
    (tensorBoundaryEquiv k₁ k₂).symm (Sum.inr (Fin.castAdd k₂ j₁)) = Sum.inl (Sum.inr j₁) :=
  (Equiv.symm_apply_eq _).mpr (tensorBoundaryEquiv_inl_inr k₁ k₂ j₁).symm

/-- Inverse of `tensorBoundaryEquiv` on a bottom point in the right block. -/
@[simp, grind =]
theorem tensorBoundaryEquiv_symm_inl_natAdd (k₁ k₂ : ℕ) (i₂ : Fin k₂) :
    (tensorBoundaryEquiv k₁ k₂).symm (Sum.inl (Fin.natAdd k₁ i₂)) = Sum.inr (Sum.inl i₂) :=
  (Equiv.symm_apply_eq _).mpr (tensorBoundaryEquiv_inr_inl k₁ k₂ i₂).symm

/-- Inverse of `tensorBoundaryEquiv` on a top point in the right block. -/
@[simp, grind =]
theorem tensorBoundaryEquiv_symm_inr_natAdd (k₁ k₂ : ℕ) (j₂ : Fin k₂) :
    (tensorBoundaryEquiv k₁ k₂).symm (Sum.inr (Fin.natAdd k₁ j₂)) = Sum.inr (Sum.inr j₂) :=
  (Equiv.symm_apply_eq _).mpr (tensorBoundaryEquiv_inr_inr k₁ k₂ j₂).symm

private theorem tensorBoundaryEquiv_inl {k₁ k₂ : ℕ} (x₁ : Fin k₁ ⊕ Fin k₁) :
    tensorBoundaryEquiv k₁ k₂ (Sum.inl x₁) = Sum.map (Fin.castAdd k₂) (Fin.castAdd k₂) x₁ := by
  rcases x₁ with i₁ | j₁ <;> simp

private theorem tensorBoundaryEquiv_inr {k₁ k₂ : ℕ} (x₂ : Fin k₂ ⊕ Fin k₂) :
    tensorBoundaryEquiv k₁ k₂ (Sum.inr x₂) = Sum.map (Fin.natAdd k₁) (Fin.natAdd k₁) x₂ := by
  rcases x₂ with i₂ | j₂ <;> simp

/-- Horizontal tensor product of Brauer diagrams, placing `D₁ : BrauerDiagram k₁` to the left of
`D₂ : BrauerDiagram k₂` by transporting `PerfectMatching.sumCongr D₁ D₂` along
`tensorBoundaryEquiv k₁ k₂`. -/
@[expose]
def tensor {k₁ k₂ : ℕ} (D₁ : BrauerDiagram k₁) (D₂ : BrauerDiagram k₂) :
    BrauerDiagram (k₁ + k₂) :=
  TauCeti.PerfectMatching.congr (tensorBoundaryEquiv k₁ k₂) (PerfectMatching.sumCongr D₁ D₂)

/-- Unfolding formula for `BrauerDiagram.tensor`. -/
theorem tensor_def {k₁ k₂ : ℕ} (D₁ : BrauerDiagram k₁) (D₂ : BrauerDiagram k₂) :
    tensor D₁ D₂ =
      TauCeti.PerfectMatching.congr (tensorBoundaryEquiv k₁ k₂) (PerfectMatching.sumCongr D₁ D₂) :=
  rfl

/-- Evaluation of `BrauerDiagram.tensor D₁ D₂` on a bottom boundary point of the left factor. -/
@[simp, grind =]
theorem tensor_val_inl_castAdd {k₁ k₂ : ℕ} (D₁ : BrauerDiagram k₁) (D₂ : BrauerDiagram k₂)
    (i₁ : Fin k₁) :
    (tensor D₁ D₂).val (Sum.inl (Fin.castAdd k₂ i₁)) =
      Sum.map (Fin.castAdd k₂) (Fin.castAdd k₂) (D₁.val (Sum.inl i₁)) := by
  rw [tensor_def, TauCeti.PerfectMatching.congr_val_apply, tensorBoundaryEquiv_symm_inl_castAdd,
    PerfectMatching.sumCongr_val_inl, tensorBoundaryEquiv_inl]

/-- Evaluation of `BrauerDiagram.tensor D₁ D₂` on a top boundary point of the left factor. -/
@[simp, grind =]
theorem tensor_val_inr_castAdd {k₁ k₂ : ℕ} (D₁ : BrauerDiagram k₁) (D₂ : BrauerDiagram k₂)
    (j₁ : Fin k₁) :
    (tensor D₁ D₂).val (Sum.inr (Fin.castAdd k₂ j₁)) =
      Sum.map (Fin.castAdd k₂) (Fin.castAdd k₂) (D₁.val (Sum.inr j₁)) := by
  rw [tensor_def, TauCeti.PerfectMatching.congr_val_apply, tensorBoundaryEquiv_symm_inr_castAdd,
    PerfectMatching.sumCongr_val_inl, tensorBoundaryEquiv_inl]

/-- Evaluation of `BrauerDiagram.tensor D₁ D₂` on a bottom boundary point of the right factor. -/
@[simp, grind =]
theorem tensor_val_inl_natAdd {k₁ k₂ : ℕ} (D₁ : BrauerDiagram k₁) (D₂ : BrauerDiagram k₂)
    (i₂ : Fin k₂) :
    (tensor D₁ D₂).val (Sum.inl (Fin.natAdd k₁ i₂)) =
      Sum.map (Fin.natAdd k₁) (Fin.natAdd k₁) (D₂.val (Sum.inl i₂)) := by
  rw [tensor_def, TauCeti.PerfectMatching.congr_val_apply, tensorBoundaryEquiv_symm_inl_natAdd,
    PerfectMatching.sumCongr_val_inr, tensorBoundaryEquiv_inr]

/-- Evaluation of `BrauerDiagram.tensor D₁ D₂` on a top boundary point of the right factor. -/
@[simp, grind =]
theorem tensor_val_inr_natAdd {k₁ k₂ : ℕ} (D₁ : BrauerDiagram k₁) (D₂ : BrauerDiagram k₂)
    (j₂ : Fin k₂) :
    (tensor D₁ D₂).val (Sum.inr (Fin.natAdd k₁ j₂)) =
      Sum.map (Fin.natAdd k₁) (Fin.natAdd k₁) (D₂.val (Sum.inr j₂)) := by
  rw [tensor_def, TauCeti.PerfectMatching.congr_val_apply, tensorBoundaryEquiv_symm_inr_natAdd,
    PerfectMatching.sumCongr_val_inr, tensorBoundaryEquiv_inr]

private theorem tensor_val_map_castAdd {k₁ k₂ : ℕ} (D₁ : BrauerDiagram k₁) (D₂ : BrauerDiagram k₂)
    (x₁ : Fin k₁ ⊕ Fin k₁) :
    (tensor D₁ D₂).val (Sum.map (Fin.castAdd k₂) (Fin.castAdd k₂) x₁) =
      Sum.map (Fin.castAdd k₂) (Fin.castAdd k₂) (D₁.val x₁) := by
  rcases x₁ with i₁ | j₁ <;> simp

private theorem tensor_val_map_natAdd {k₁ k₂ : ℕ} (D₁ : BrauerDiagram k₁) (D₂ : BrauerDiagram k₂)
    (x₂ : Fin k₂ ⊕ Fin k₂) :
    (tensor D₁ D₂).val (Sum.map (Fin.natAdd k₁) (Fin.natAdd k₁) x₂) =
      Sum.map (Fin.natAdd k₁) (Fin.natAdd k₁) (D₂.val x₂) := by
  rcases x₂ with i₂ | j₂ <;> simp

private theorem exists_map_castAdd_or_natAdd {k₁ k₂ : ℕ} (z : Fin (k₁ + k₂) ⊕ Fin (k₁ + k₂)) :
    (∃ x₁ : Fin k₁ ⊕ Fin k₁, z = Sum.map (Fin.castAdd k₂) (Fin.castAdd k₂) x₁) ∨
      ∃ x₂ : Fin k₂ ⊕ Fin k₂, z = Sum.map (Fin.natAdd k₁) (Fin.natAdd k₁) x₂ := by
  rcases z with i | j
  · refine i.addCases (fun i₁ ↦ .inl ⟨Sum.inl i₁, rfl⟩) (fun i₂ ↦ .inr ⟨Sum.inl i₂, rfl⟩)
  · refine j.addCases (fun j₁ ↦ .inl ⟨Sum.inr j₁, rfl⟩) (fun j₂ ↦ .inr ⟨Sum.inr j₂, rfl⟩)

private theorem castAdd_ne_natAdd {k₁ k₂ : ℕ} (a₁ : Fin k₁) (b₂ : Fin k₂) :
    Fin.castAdd k₂ a₁ ≠ Fin.natAdd k₁ b₂ := by
  intro h
  have hval := congrArg Fin.val h
  have := a₁.isLt
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

/-- Adjoining a single vertical through strand on the right of `D : BrauerDiagram k` via horizontal
tensor product with `permToBrauer 1`. -/
@[expose]
def addStrand {k : ℕ} (D : BrauerDiagram k) : BrauerDiagram (k + 1) :=
  tensor D (permToBrauer 1)

/-- Unfolding formula for `BrauerDiagram.addStrand`. -/
theorem addStrand_def {k : ℕ} (D : BrauerDiagram k) :
    addStrand D = tensor D (permToBrauer 1) :=
  rfl

/-- Evaluation of `BrauerDiagram.addStrand D` on an existing bottom boundary point `i.castSucc`. -/
@[simp, grind =]
theorem addStrand_val_inl_castSucc {k : ℕ} (D : BrauerDiagram k) (i : Fin k) :
    (addStrand D).val (Sum.inl i.castSucc) =
      Sum.map Fin.castSucc Fin.castSucc (D.val (Sum.inl i)) :=
  tensor_val_inl_castAdd D (permToBrauer 1) i

/-- Evaluation of `BrauerDiagram.addStrand D` on an existing top boundary point `j.castSucc`. -/
@[simp, grind =]
theorem addStrand_val_inr_castSucc {k : ℕ} (D : BrauerDiagram k) (j : Fin k) :
    (addStrand D).val (Sum.inr j.castSucc) =
      Sum.map Fin.castSucc Fin.castSucc (D.val (Sum.inr j)) :=
  tensor_val_inr_castAdd D (permToBrauer 1) j

/-- In `BrauerDiagram.addStrand D`, the rightmost bottom point `Fin.last k` is joined to the
rightmost top point `Fin.last k`. -/
@[simp, grind =]
theorem addStrand_val_inl_last {k : ℕ} (D : BrauerDiagram k) :
    (addStrand D).val (Sum.inl (Fin.last k)) = Sum.inr (Fin.last k) := by
  have hlast : Fin.last k = Fin.natAdd k (0 : Fin 1) := by ext; simp
  rw [addStrand_def, hlast, tensor_val_inl_natAdd, permToBrauer_val_inl, Equiv.Perm.one_apply,
    Sum.map_inr]

/-- In `BrauerDiagram.addStrand D`, the rightmost top point `Fin.last k` is joined to the rightmost
bottom point `Fin.last k`. -/
@[simp, grind =]
theorem addStrand_val_inr_last {k : ℕ} (D : BrauerDiagram k) :
    (addStrand D).val (Sum.inr (Fin.last k)) = Sum.inl (Fin.last k) := by
  have hlast : Fin.last k = Fin.natAdd k (0 : Fin 1) := by ext; simp
  rw [addStrand_def, hlast, tensor_val_inr_natAdd, permToBrauer_val_inr]
  simp [Equiv.Perm.one_def]

/-! ### Injectivity, monoidal coherence, reflection, and invariant additivity -/

/-- Horizontal tensor product is jointly injective in both factors. -/
theorem tensor_eq_tensor_iff {k₁ k₂ : ℕ} {D₁ E₁ : BrauerDiagram k₁} {D₂ E₂ : BrauerDiagram k₂} :
    tensor D₁ D₂ = tensor E₁ E₂ ↔ D₁ = E₁ ∧ D₂ = E₂ := by
  refine ⟨fun h ↦ ⟨Subtype.ext (Equiv.ext fun x₁ ↦ ?_), Subtype.ext (Equiv.ext fun x₂ ↦ ?_)⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  · have hx₁ := congrArg (fun D : BrauerDiagram (k₁ + k₂) ↦
      D.val (Sum.map (Fin.castAdd k₂) (Fin.castAdd k₂) x₁)) h
    rw [tensor_val_map_castAdd, tensor_val_map_castAdd] at hx₁
    exact (Sum.map_injective.mpr ⟨Fin.castAdd_injective k₁ k₂, Fin.castAdd_injective k₁ k₂⟩) hx₁
  · have hx₂ := congrArg (fun D : BrauerDiagram (k₁ + k₂) ↦
      D.val (Sum.map (Fin.natAdd k₁) (Fin.natAdd k₁) x₂)) h
    rw [tensor_val_map_natAdd, tensor_val_map_natAdd] at hx₂
    exact (Sum.map_injective.mpr ⟨Fin.natAdd_injective k₂ k₁, Fin.natAdd_injective k₂ k₁⟩) hx₂

/-- Adjoining a vertical strand on the right is injective on `BrauerDiagram k`. -/
theorem addStrand_injective (k : ℕ) : Function.Injective (addStrand (k := k)) := fun _ _ h ↦
  (tensor_eq_tensor_iff.mp h).1

/-- Two diagrams have equal `addStrand` images if and only if they are equal. -/
@[simp]
theorem addStrand_eq_addStrand_iff {k : ℕ} {D₁ D₂ : BrauerDiagram k} :
    addStrand D₁ = addStrand D₂ ↔ D₁ = D₂ :=
  (addStrand_injective k).eq_iff

/-- Any empty-boundary Brauer diagram `D₀ : BrauerDiagram 0` is a strict right unit for `tensor`. -/
@[simp]
theorem tensor_zero_right {k : ℕ} (D : BrauerDiagram k) (D₀ : BrauerDiagram 0) :
    tensor D D₀ = D := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  have hmap : ∀ y : Fin k ⊕ Fin k, Sum.map (Fin.castAdd 0) (Fin.castAdd 0) y = y := fun y ↦ by
    rcases y with i | j <;> rfl
  simpa only [hmap] using tensor_val_map_castAdd D D₀ x

/-- Any empty-boundary Brauer diagram `D₀ : BrauerDiagram 0` is a left unit for `tensor` up to
`Nat.zero_add` boundary transport. -/
@[simp]
theorem zero_tensor_left {k : ℕ} (D₀ : BrauerDiagram 0) (D : BrauerDiagram k) :
    cast (Nat.zero_add k) (tensor D₀ D) = D := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  have hnat : ∀ c : Fin k, Fin.natAdd 0 c = Fin.cast (Nat.zero_add k).symm c := fun c ↦ by
    ext; simp
  have hmap : ∀ y : Fin k ⊕ Fin k,
      Sum.map (Fin.cast (Nat.zero_add k)) (Fin.cast (Nat.zero_add k))
        (Sum.map (Fin.natAdd 0) (Fin.natAdd 0) y) = y := fun y ↦ by
    rcases y with i | j <;> simp
  rcases x with i | j
  · rw [cast_val_inl, ← hnat, tensor_val_inl_natAdd, hmap]
  · rw [cast_val_inr, ← hnat, tensor_val_inr_natAdd, hmap]

/-- Horizontal tensor product of Brauer diagrams is associative up to `Nat.add_assoc` boundary
transport. -/
theorem tensor_assoc {k₁ k₂ k₃ : ℕ} (D₁ : BrauerDiagram k₁) (D₂ : BrauerDiagram k₂)
    (D₃ : BrauerDiagram k₃) :
    cast (Nat.add_assoc k₁ k₂ k₃) (tensor (tensor D₁ D₂) D₃) = tensor D₁ (tensor D₂ D₃) := by
  have hc := Nat.add_assoc k₁ k₂ k₃
  have hcast : ∀ x : Fin ((k₁ + k₂) + k₃) ⊕ Fin ((k₁ + k₂) + k₃),
      (cast hc (tensor (tensor D₁ D₂) D₃)).val (Sum.map (Fin.cast hc) (Fin.cast hc) x) =
        Sum.map (Fin.cast hc) (Fin.cast hc) ((tensor (tensor D₁ D₂) D₃).val x) := fun x ↦ by
    rcases x with i | j <;> simp
  have hL₁ : ∀ y : Fin k₁ ⊕ Fin k₁,
      Sum.map (Fin.cast hc) (Fin.cast hc)
        (Sum.map (Fin.castAdd k₃) (Fin.castAdd k₃)
          (Sum.map (Fin.castAdd k₂) (Fin.castAdd k₂) y)) =
        Sum.map (Fin.castAdd (k₂ + k₃)) (Fin.castAdd (k₂ + k₃)) y := fun y ↦ by
    rcases y with i | j <;> simp [Fin.ext_iff]
  have hL₂ : ∀ y : Fin k₂ ⊕ Fin k₂,
      Sum.map (Fin.cast hc) (Fin.cast hc)
        (Sum.map (Fin.castAdd k₃) (Fin.castAdd k₃)
          (Sum.map (Fin.natAdd k₁) (Fin.natAdd k₁) y)) =
        Sum.map (Fin.natAdd k₁) (Fin.natAdd k₁)
          (Sum.map (Fin.castAdd k₃) (Fin.castAdd k₃) y) := fun y ↦ by
    rcases y with i | j <;> simp [Fin.ext_iff]
  have hR : ∀ y : Fin k₃ ⊕ Fin k₃,
      Sum.map (Fin.cast hc) (Fin.cast hc)
        (Sum.map (Fin.natAdd (k₁ + k₂)) (Fin.natAdd (k₁ + k₂)) y) =
        Sum.map (Fin.natAdd k₁) (Fin.natAdd k₁)
          (Sum.map (Fin.natAdd k₂) (Fin.natAdd k₂) y) := fun y ↦ by
    rcases y with i | j <;> simp [Fin.ext_iff, Nat.add_assoc]
  refine Subtype.ext (Equiv.ext fun z ↦ ?_)
  obtain ⟨w, rfl⟩ : ∃ w, z = Sum.map (Fin.cast hc) (Fin.cast hc) w :=
    ⟨Sum.map (Fin.cast hc.symm) (Fin.cast hc.symm) z, by rcases z with i | j <;> simp⟩
  rw [hcast]
  rcases exists_map_castAdd_or_natAdd w with ⟨u, rfl⟩ | ⟨x₃, rfl⟩
  · rcases exists_map_castAdd_or_natAdd u with ⟨x₁, rfl⟩ | ⟨x₂, rfl⟩
    · rw [tensor_val_map_castAdd, tensor_val_map_castAdd, hL₁, hL₁, tensor_val_map_castAdd]
    · rw [tensor_val_map_castAdd, tensor_val_map_natAdd, hL₂, hL₂, tensor_val_map_natAdd,
        tensor_val_map_castAdd]
  · rw [tensor_val_map_natAdd, hR, hR, tensor_val_map_natAdd, tensor_val_map_natAdd]

/-- Tensoring two identity permutation diagrams yields the identity permutation diagram on the sum
of strands. -/
@[simp]
theorem permToBrauer_one_tensor_permToBrauer_one (k₁ k₂ : ℕ) :
    tensor (permToBrauer (1 : Equiv.Perm (Fin k₁))) (permToBrauer (1 : Equiv.Perm (Fin k₂))) =
      permToBrauer 1 := by
  refine Subtype.ext (Equiv.ext fun z ↦ ?_)
  rcases exists_map_castAdd_or_natAdd z with ⟨x₁, rfl⟩ | ⟨x₂, rfl⟩
  · rw [tensor_val_map_castAdd]; rcases x₁ with i₁ | j₁ <;> simp [Equiv.Perm.one_def]
  · rw [tensor_val_map_natAdd]; rcases x₂ with i₂ | j₂ <;> simp [Equiv.Perm.one_def]

/-- Adjoining a vertical strand to `permToBrauer 1` gives `permToBrauer 1` on `k + 1` strands. -/
@[simp]
theorem addStrand_permToBrauer_one (k : ℕ) :
    addStrand (permToBrauer (1 : Equiv.Perm (Fin k))) = permToBrauer 1 :=
  permToBrauer_one_tensor_permToBrauer_one k 1

/-- Tensoring a cap-cup generator on the right with an identity permutation diagram embeds its pair
via `Fin.castAdd`. -/
theorem capCup_tensor_permToBrauer_one {k₁ k₂ : ℕ} (a b : Fin k₁) :
    tensor (capCup a b) (permToBrauer (1 : Equiv.Perm (Fin k₂))) =
      capCup (Fin.castAdd k₂ a) (Fin.castAdd k₂ b) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [capCup_self, capCup_self, permToBrauer_one_tensor_permToBrauer_one]
  have hab' : Fin.castAdd k₂ a ≠ Fin.castAdd k₂ b := (Fin.castAdd_injective k₁ k₂).ne hab
  refine (eq_capCup_iff hab').mpr ⟨?_, ?_, fun i hia hib ↦ ?_⟩
  · rw [tensor_val_inl_castAdd, capCup_val_inl_left hab, Sum.map_inl]
  · rw [tensor_val_inr_castAdd, capCup_val_inr_left hab, Sum.map_inr]
  · induction i using Fin.addCases with
    | left i₁ =>
      rw [tensor_val_inl_castAdd, capCup_val_inl_of_ne (fun h ↦ hia (congrArg _ h))
        (fun h ↦ hib (congrArg _ h)), Sum.map_inr]
    | right i₂ =>
      rw [tensor_val_inl_natAdd, permToBrauer_val_inl, Equiv.Perm.one_apply, Sum.map_inr]

/-- Tensoring an identity permutation diagram on the left with a cap-cup generator shifts its pair
via `Fin.natAdd`. -/
theorem permToBrauer_one_tensor_capCup {k₁ k₂ : ℕ} (a b : Fin k₂) :
    tensor (permToBrauer (1 : Equiv.Perm (Fin k₁))) (capCup a b) =
      capCup (Fin.natAdd k₁ a) (Fin.natAdd k₁ b) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [capCup_self, capCup_self, permToBrauer_one_tensor_permToBrauer_one]
  have hab' : Fin.natAdd k₁ a ≠ Fin.natAdd k₁ b := (Fin.natAdd_injective k₂ k₁).ne hab
  refine (eq_capCup_iff hab').mpr ⟨?_, ?_, fun i hia hib ↦ ?_⟩
  · rw [tensor_val_inl_natAdd, capCup_val_inl_left hab, Sum.map_inl]
  · rw [tensor_val_inr_natAdd, capCup_val_inr_left hab, Sum.map_inr]
  · induction i using Fin.addCases with
    | left i₁ =>
      rw [tensor_val_inl_castAdd, permToBrauer_val_inl, Equiv.Perm.one_apply, Sum.map_inr]
    | right i₂ =>
      rw [tensor_val_inl_natAdd, capCup_val_inl_of_ne (fun h ↦ hia (congrArg _ h))
        (fun h ↦ hib (congrArg _ h)), Sum.map_inr]

/-- Adjoining a strand on the right of `capCup a b` embeds the pair via `Fin.castSucc`. -/
@[simp]
theorem addStrand_capCup {k : ℕ} (a b : Fin k) :
    addStrand (capCup a b) = capCup a.castSucc b.castSucc :=
  capCup_tensor_permToBrauer_one a b

/-- Vertical reflection distributes strictly over the horizontal tensor product. -/
@[simp, grind =]
theorem flip_tensor {k₁ k₂ : ℕ} (D₁ : BrauerDiagram k₁) (D₂ : BrauerDiagram k₂) :
    (tensor D₁ D₂).flip = tensor D₁.flip D₂.flip := by
  have hswap : ∀ {m n : ℕ} (f : Fin m → Fin n) (u : Fin m ⊕ Fin m),
      (Sum.map f f u).swap = Sum.map f f u.swap := fun f u ↦ by rcases u with a | b <;> rfl
  refine Subtype.ext (Equiv.ext fun z ↦ ?_)
  rcases exists_map_castAdd_or_natAdd z with ⟨x₁, rfl⟩ | ⟨x₂, rfl⟩
  · rcases x₁ with i₁ | j₁ <;> simp [hswap]
  · rcases x₂ with i₂ | j₂ <;> simp [hswap]

/-- Vertical reflection commutes with right-strand addition. -/
@[simp, grind =]
theorem flip_addStrand {k : ℕ} (D : BrauerDiagram k) :
    (addStrand D).flip = addStrand D.flip := by
  rw [addStrand_def, addStrand_def, flip_tensor, flip_permToBrauer, inv_one]

/-- The propagating number is additive under horizontal tensor products. -/
@[simp, grind =]
theorem propagatingNumber_tensor {k₁ k₂ : ℕ} (D₁ : BrauerDiagram k₁) (D₂ : BrauerDiagram k₂) :
    (tensor D₁ D₂).propagatingNumber = D₁.propagatingNumber + D₂.propagatingNumber := by
  let e₁ : Fin k₁ ↪ Fin (k₁ + k₂) := ⟨Fin.castAdd k₂, Fin.castAdd_injective k₁ k₂⟩
  let e₂ : Fin k₂ ↪ Fin (k₁ + k₂) := ⟨Fin.natAdd k₁, Fin.natAdd_injective k₂ k₁⟩
  have hdisj : Disjoint (D₁.bottomThrough.map e₁) (D₂.bottomThrough.map e₂) := by
    rw [Finset.disjoint_left]
    rintro _ ha hb
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨i₂, -, heq⟩ := Finset.mem_map.mp hb
    exact castAdd_ne_natAdd i₁ i₂ heq.symm
  have hunion : (tensor D₁ D₂).bottomThrough =
      D₁.bottomThrough.map e₁ ∪ D₂.bottomThrough.map e₂ := by
    ext i
    rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
    induction i using Fin.addCases with
    | left i₁ =>
      simp only [e₁, e₂, Function.Embedding.coeFn_mk, mem_bottomThrough, isThrough_def,
        tensor_val_inl_castAdd, Sum.isLeft_map, Sum.isLeft_inl]
      refine ⟨fun h ↦ .inl ⟨i₁, h, rfl⟩, ?_⟩
      rintro (⟨a, ha, heq⟩ | ⟨a, -, heq⟩)
      · rwa [← Fin.castAdd_injective k₁ k₂ heq]
      · exact absurd heq.symm (castAdd_ne_natAdd i₁ a)
    | right i₂ =>
      simp only [e₁, e₂, Function.Embedding.coeFn_mk, mem_bottomThrough, isThrough_def,
        tensor_val_inl_natAdd, Sum.isLeft_map, Sum.isLeft_inl]
      refine ⟨fun h ↦ .inr ⟨i₂, h, rfl⟩, ?_⟩
      rintro (⟨a, -, heq⟩ | ⟨a, ha, heq⟩)
      · exact absurd heq (castAdd_ne_natAdd a i₂)
      · rwa [← Fin.natAdd_injective k₂ k₁ heq]
  rw [propagatingNumber_def, propagatingNumber_def, propagatingNumber_def, hunion,
    Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Adjoining a vertical strand increases the propagating number by `1`. -/
@[simp, grind =]
theorem propagatingNumber_addStrand {k : ℕ} (D : BrauerDiagram k) :
    (addStrand D).propagatingNumber = D.propagatingNumber + 1 := by
  rw [addStrand_def, propagatingNumber_tensor, propagatingNumber_permToBrauer]

/-- The number of capped bottom points is additive under horizontal tensor products. -/
theorem card_bottomCap_tensor {k₁ k₂ : ℕ} (D₁ : BrauerDiagram k₁) (D₂ : BrauerDiagram k₂) :
    (tensor D₁ D₂).bottomCap.card = D₁.bottomCap.card + D₂.bottomCap.card := by
  have h := (tensor D₁ D₂).propagatingNumber_add_card_bottomCap
  have h₁ := D₁.propagatingNumber_add_card_bottomCap
  have h₂ := D₂.propagatingNumber_add_card_bottomCap
  rw [propagatingNumber_tensor] at h
  omega

/-- The number of cupped top points is additive under horizontal tensor products. -/
theorem card_topCup_tensor {k₁ k₂ : ℕ} (D₁ : BrauerDiagram k₁) (D₂ : BrauerDiagram k₂) :
    (tensor D₁ D₂).topCup.card = D₁.topCup.card + D₂.topCup.card := by
  rw [← card_bottomCap_eq_card_topCup, ← card_bottomCap_eq_card_topCup,
    ← card_bottomCap_eq_card_topCup, card_bottomCap_tensor]

/-- Horizontal tensor product of Brauer diagrams is non-commutative even after boundary transport:
`capCup 0 1 ⊗ permToBrauer 1` caps bottom point `0`, whereas `permToBrauer 1 ⊗ capCup 0 1` sends
bottom point `0` through to the top boundary. -/
theorem exists_tensor_ne_comm :
    ∃ (D₁ : BrauerDiagram 2) (D₂ : BrauerDiagram 1),
      tensor D₁ D₂ ≠ cast (Nat.add_comm 1 2) (tensor D₂ D₁) := by
  refine ⟨capCup 0 1, permToBrauer 1, fun h ↦ ?_⟩
  have hval := congrArg (fun D : BrauerDiagram (2 + 1) ↦ D.val (Sum.inl 0)) h
  have hL : (tensor (capCup (0 : Fin 2) 1) (permToBrauer (1 : Equiv.Perm (Fin 1)))).val
      (Sum.inl 0) = Sum.inl 1 := by
    change (tensor (capCup (0 : Fin 2) 1) (permToBrauer 1)).val (Sum.inl (Fin.castAdd 1 0)) = _
    rw [tensor_val_inl_castAdd, capCup_val_inl_left (by decide), Sum.map_inl]; rfl
  have hR : (cast (Nat.add_comm 1 2) (tensor (permToBrauer (1 : Equiv.Perm (Fin 1)))
      (capCup (0 : Fin 2) 1))).val (Sum.inl 0) = Sum.inr 0 := by
    have h0 : Fin.cast (Nat.add_comm 1 2).symm (0 : Fin (2 + 1)) = Fin.castAdd 2 (0 : Fin 1) := rfl
    rw [cast_val_inl, h0, tensor_val_inl_castAdd, permToBrauer_val_inl, Equiv.Perm.one_apply,
      Sum.map_inr, Sum.map_inr]; rfl
  rw [hL, hR] at hval
  exact absurd hval (by decide)

/-! ### Strict monoidal interchange for vertical stacking and middle-loop counts -/

section Interchange

private theorem composeDiagram_val_map {k k' : ℕ} {F₁ F₂ : BrauerDiagram k}
    {G₁ G₂ : BrauerDiagram k'} {f : Fin k → Fin k'}
    (hG₁ : ∀ x, G₁.val (Sum.map f f x) = Sum.map f f (F₁.val x))
    (hG₂ : ∀ x, G₂.val (Sum.map f f x) = Sum.map f f (F₂.val x)) (x : Fin k ⊕ Fin k) :
    (composeDiagram G₁ G₂).val (Sum.map f f x) = Sum.map f f ((composeDiagram F₁ F₂).val x) := by
  have hstart_f : ∀ u, stackStart G₁ G₂ (Sum.map f f u) =
      Sum.map (Sum.map f f) (Sum.map f f) (stackStart F₁ F₂ u) := fun u ↦ by
    rcases u with i | j
    · have := hG₂ (Sum.inl i); rcases h : F₂.val (Sum.inl i) with i' | a <;> simp_all
    · have := hG₁ (Sum.inr j); rcases h : F₁.val (Sum.inr j) with a | j' <;> simp_all
  have hstep_f : ∀ s, stackStep G₁ G₂ (Sum.map f f s) =
      Sum.map (Sum.map f f) (Sum.map f f) (stackStep F₁ F₂ s) := fun s ↦ by
    rcases s with a | a
    · have := hG₁ (Sum.inl a); rcases h : F₁.val (Sum.inl a) with a' | j <;> simp_all
    · have := hG₂ (Sum.inr a); rcases h : F₂.val (Sum.inr a) with i | a' <;> simp_all
  refine (composeDiagram_val_eq_iff G₁ G₂).mpr ?_
  rcases (composeDiagram_val_eq_iff F₁ F₂ (x := x)).mp rfl with h₀ | ⟨s, t, h₀, hpath, hexit⟩
  · exact .inl (by rw [hstart_f, h₀, Sum.map_inl])
  · refine .inr ⟨_, _, by rw [hstart_f, h₀, Sum.map_inr], ?_, by rw [hstep_f, hexit, Sum.map_inl]⟩
    clear h₀ hexit
    induction hpath with
    | refl => exact .refl
    | tail _ hst ih => exact ih.tail (by rw [hstep_f, hst, Sum.map_inr])

/-- Strict monoidal interchange law for Brauer diagrams: vertical composition of horizontal tensor
products coincides with the horizontal tensor product of the vertical composites. -/
theorem composeDiagram_tensor {k₁ k₂ : ℕ} (D₁ D₂ : BrauerDiagram k₁) (E₁ E₂ : BrauerDiagram k₂) :
    composeDiagram (tensor D₁ E₁) (tensor D₂ E₂) =
      tensor (composeDiagram D₁ D₂) (composeDiagram E₁ E₂) := by
  refine Subtype.ext (Equiv.ext fun z ↦ ?_)
  rcases exists_map_castAdd_or_natAdd z with ⟨x₁, rfl⟩ | ⟨x₂, rfl⟩
  · rw [tensor_val_map_castAdd]
    exact composeDiagram_val_map (tensor_val_map_castAdd D₁ E₁) (tensor_val_map_castAdd D₂ E₂) x₁
  · rw [tensor_val_map_natAdd]
    exact composeDiagram_val_map (tensor_val_map_natAdd D₁ E₁) (tensor_val_map_natAdd D₂ E₂) x₂

private theorem isMiddleLoopMin_of_strictMono {k k' : ℕ} {F₁ F₂ : BrauerDiagram k}
    {G₁ G₂ : BrauerDiagram k'} {f : Fin k → Fin k'} (hf : StrictMono f)
    (hG₁ : ∀ a, G₁.val (Sum.inl (f a)) = Sum.map f f (F₁.val (Sum.inl a)))
    (hG₂ : ∀ a, G₂.val (Sum.inr (f a)) = Sum.map f f (F₂.val (Sum.inr a))) (a : Fin k) :
    IsMiddleLoopMin G₁ G₂ (f a) ↔ IsMiddleLoopMin F₁ F₂ a := by
  have hadj : ∀ (u : Fin k) (v : Fin k'),
      MiddleAdj G₁ G₂ (f u) v ↔ ∃ v₀ : Fin k, v = f v₀ ∧ MiddleAdj F₁ F₂ u v₀ := fun u v ↦ by
    rw [middleAdj_def, hG₁ u, hG₂ u]
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases h with h | h
      · rcases hc : F₁.val (Sum.inl u) with c | c <;> simp [hc] at h
        exact ⟨c, h.symm, (middleAdj_def F₁ F₂ u c).mpr (.inl hc)⟩
      · rcases hd : F₂.val (Sum.inr u) with d | d <;> simp [hd] at h
        exact ⟨d, h.symm, (middleAdj_def F₁ F₂ u d).mpr (.inr hd)⟩
    · rintro ⟨v₀, rfl, hv₀⟩
      rcases (middleAdj_def F₁ F₂ u v₀).mp hv₀ with h | h <;> simp [h]
  have hreach : ∀ b : Fin k',
      Relation.ReflTransGen (MiddleAdj G₁ G₂) (f a) b ↔
        ∃ b₀ : Fin k, b = f b₀ ∧ Relation.ReflTransGen (MiddleAdj F₁ F₂) a b₀ := fun b ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · induction h with
      | refl => exact ⟨a, rfl, .refl⟩
      | tail _ huv ih =>
        obtain ⟨u₀, rfl, hu₀⟩ := ih
        obtain ⟨v₀, rfl, hv₀⟩ := (hadj u₀ _).mp huv
        exact ⟨v₀, rfl, hu₀.tail hv₀⟩
    · rintro ⟨b₀, rfl, hb₀⟩
      induction hb₀ with
      | refl => exact .refl
      | tail _ huv ih => exact ih.tail ((hadj _ _).mpr ⟨_, rfl, huv⟩)
  have hvert : ∀ c : Fin k, IsMiddleVertex G₁ G₂ (f c) ↔ IsMiddleVertex F₁ F₂ c := fun c ↦ by
    simp [isMiddleVertex_def, isCap_def, isCup_def, hG₁ c, hG₂ c]
  rw [isMiddleLoopMin_def, isMiddleLoopMin_def, onMiddleLoop_def, onMiddleLoop_def]
  constructor
  · rintro ⟨hloop, hmin⟩
    exact ⟨fun b₀ hb₀ ↦ (hvert b₀).mp (hloop _ ((hreach _).mpr ⟨b₀, rfl, hb₀⟩)),
      fun b₀ hb₀ ↦ hf.le_iff_le.mp (hmin _ ((hreach _).mpr ⟨b₀, rfl, hb₀⟩))⟩
  · rintro ⟨hloop, hmin⟩
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨b₀, rfl, hb₀⟩ := (hreach b).mp hb
      exact (hvert b₀).mpr (hloop b₀ hb₀)
    · obtain ⟨b₀, rfl, hb₀⟩ := (hreach b).mp hb
      exact hf.le_iff_le.mpr (hmin b₀ hb₀)

/-- The number of closed middle loops in a vertically stacked horizontal tensor product is the sum
of the middle-loop counts of the left and right stacks. -/
theorem middleLoopCount_tensor {k₁ k₂ : ℕ} (D₁ D₂ : BrauerDiagram k₁) (E₁ E₂ : BrauerDiagram k₂) :
    middleLoopCount (tensor D₁ E₁) (tensor D₂ E₂) =
      middleLoopCount D₁ D₂ + middleLoopCount E₁ E₂ := by
  let S₁ : Set (Fin k₁) := {a₁ | IsMiddleLoopMin D₁ D₂ a₁}
  let S₂ : Set (Fin k₂) := {a₂ | IsMiddleLoopMin E₁ E₂ a₂}
  have hcast : ∀ a₁ : Fin k₁, IsMiddleLoopMin (tensor D₁ E₁) (tensor D₂ E₂) (Fin.castAdd k₂ a₁) ↔
      IsMiddleLoopMin D₁ D₂ a₁ :=
    isMiddleLoopMin_of_strictMono (fun _ _ h ↦ h) (tensor_val_inl_castAdd D₁ E₁)
      (tensor_val_inr_castAdd D₂ E₂)
  have hnat : ∀ a₂ : Fin k₂, IsMiddleLoopMin (tensor D₁ E₁) (tensor D₂ E₂) (Fin.natAdd k₁ a₂) ↔
      IsMiddleLoopMin E₁ E₂ a₂ :=
    isMiddleLoopMin_of_strictMono
      (fun _ _ h ↦ by
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]; exact Nat.add_lt_add_left h k₁)
      (tensor_val_inl_natAdd D₁ E₁) (tensor_val_inr_natAdd D₂ E₂)
  have hdisj : Disjoint (Fin.castAdd k₂ '' S₁) (Fin.natAdd k₁ '' S₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a₁, -, rfl⟩ ⟨a₂, -, heq⟩
    exact castAdd_ne_natAdd a₁ a₂ heq.symm
  have hunion : {a : Fin (k₁ + k₂) | IsMiddleLoopMin (tensor D₁ E₁) (tensor D₂ E₂) a} =
      Fin.castAdd k₂ '' S₁ ∪ Fin.natAdd k₁ '' S₂ := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_image]
    induction a using Fin.addCases with
    | left a₁ =>
      rw [hcast]
      refine ⟨fun h ↦ .inl ⟨a₁, h, rfl⟩, ?_⟩
      rintro (⟨b₁, hb₁, heq⟩ | ⟨b₂, -, heq⟩)
      · rwa [← Fin.castAdd_injective k₁ k₂ heq]
      · exact absurd heq.symm (castAdd_ne_natAdd a₁ b₂)
    | right a₂ =>
      rw [hnat]
      refine ⟨fun h ↦ .inr ⟨a₂, h, rfl⟩, ?_⟩
      rintro (⟨b₁, -, heq⟩ | ⟨b₂, hb₂, heq⟩)
      · exact absurd heq (castAdd_ne_natAdd b₁ a₂)
      · rwa [← Fin.natAdd_injective k₂ k₁ heq]
  rw [middleLoopCount_def, middleLoopCount_def, middleLoopCount_def, hunion,
    Set.ncard_union_eq hdisj, (Fin.castAdd_injective k₁ k₂).injOn.ncard_image,
    (Fin.natAdd_injective k₂ k₁).injOn.ncard_image]

/-- Vertical composition commutes strictly with right-strand addition. -/
@[simp, grind =]
theorem composeDiagram_addStrand {k : ℕ} (D₁ D₂ : BrauerDiagram k) :
    composeDiagram (addStrand D₁) (addStrand D₂) = addStrand (composeDiagram D₁ D₂) := by
  rw [addStrand_def, addStrand_def, addStrand_def, composeDiagram_tensor,
    composeDiagram_permToBrauer_one_left]

/-- Adjoining a vertical strand on the right leaves the middle-loop count unchanged. -/
@[simp, grind =]
theorem middleLoopCount_addStrand {k : ℕ} (D₁ D₂ : BrauerDiagram k) :
    middleLoopCount (addStrand D₁) (addStrand D₂) = middleLoopCount D₁ D₂ := by
  rw [addStrand_def, addStrand_def, middleLoopCount_tensor, middleLoopCount_permToBrauer_left,
    add_zero]

end Interchange

/-! ### Counterclockwise boundary embeddings for planarity -/

private theorem finSumFinRevEquiv_map_castAdd (k₁ k₂ : ℕ) (y₁ : Fin k₁ ⊕ Fin k₁) :
    finSumFinRevEquiv (k₁ + k₂) (k₁ + k₂) ((k₁ + k₂) + (k₁ + k₂)) rfl
        (Sum.map (Fin.castAdd k₂) (Fin.castAdd k₂) y₁) =
      PaperLib.TLDiagram.tensorLeftIndex k₁ k₁ k₂ k₂
        (finSumFinRevEquiv k₁ k₁ (k₁ + k₁) rfl y₁) := by
  rcases y₁ with i₁ | j₁
  · have := i₁.isLt
    ext
    simp only [Sum.map_inl, finSumFinRevEquiv_inl_val, Fin.val_castAdd,
      PaperLib.TLDiagram.val_tensorLeftIndex, ↓reduceIte, this]
  · have := j₁.isLt
    ext
    simp only [Sum.map_inr, finSumFinRevEquiv_inr_val, Fin.val_castAdd,
      PaperLib.TLDiagram.val_tensorLeftIndex]
    split_ifs <;> omega

private theorem finSumFinRevEquiv_map_natAdd (k₁ k₂ : ℕ) (y₂ : Fin k₂ ⊕ Fin k₂) :
    finSumFinRevEquiv (k₁ + k₂) (k₁ + k₂) ((k₁ + k₂) + (k₁ + k₂)) rfl
        (Sum.map (Fin.natAdd k₁) (Fin.natAdd k₁) y₂) =
      PaperLib.TLDiagram.tensorRightIndex k₁ k₁ k₂ k₂
        (finSumFinRevEquiv k₂ k₂ (k₂ + k₂) rfl y₂) := by
  rcases y₂ with i₂ | j₂
  · ext; simp
  · have := j₂.isLt
    ext
    simp only [Sum.map_inr, finSumFinRevEquiv_inr_val, Fin.val_natAdd,
      PaperLib.TLDiagram.val_tensorRightIndex]
    omega

private theorem isPlanar_of_strictMono_ccw {k k' : ℕ} {D : BrauerDiagram k} {G : BrauerDiagram k'}
    {f : Fin k → Fin k'} {g : Fin (k + k) → Fin (k' + k')} (hg : StrictMono g)
    (hval : ∀ x, G.val (Sum.map f f x) = Sum.map f f (D.val x))
    (hccw : ∀ x, finSumFinRevEquiv k' k' (k' + k') rfl (Sum.map f f x) =
      g (finSumFinRevEquiv k k (k + k) rfl x))
    (hG : G.IsPlanar) : D.IsPlanar := by
  rw [isPlanar_iff] at hG ⊢
  intro x y hxy hyDx hDxDy
  refine hG (x := Sum.map f f x) (y := Sum.map f f y) ?_ ?_ ?_
  · rw [hccw, hccw]; exact hg hxy
  · rw [hccw, hval, hccw]; exact hg hyDx
  · rw [hval, hval, hccw, hccw]; exact hg hDxDy

end BrauerDiagram

namespace TLDiagram

open TauCeti.TLDiagram

/-- Passing from Temperley–Lieb diagrams to their underlying Brauer diagrams intertwines
`PaperLib.TLDiagram.tensor` with `BrauerDiagram.tensor`. -/
theorem toBrauerDiagram_tensor {n₁ n₂ : ℕ} (f : TLDiagram n₁ n₁) (g : TLDiagram n₂ n₂) :
    (PaperLib.TLDiagram.tensor f g).toBrauerDiagram =
      BrauerDiagram.tensor f.toBrauerDiagram g.toBrauerDiagram := by
  refine Subtype.ext (Equiv.ext fun z ↦ ?_)
  apply (finSumFinRevEquiv (n₁ + n₂) (n₁ + n₂) ((n₁ + n₂) + (n₁ + n₂)) rfl).injective
  rw [finSumFinRevEquiv_toBrauerDiagram_val]
  rcases BrauerDiagram.exists_map_castAdd_or_natAdd z with ⟨y₁, rfl⟩ | ⟨y₂, rfl⟩
  · rw [BrauerDiagram.tensor_val_map_castAdd, BrauerDiagram.finSumFinRevEquiv_map_castAdd,
      BrauerDiagram.finSumFinRevEquiv_map_castAdd, PaperLib.TLDiagram.tensor_matching_left,
      finSumFinRevEquiv_toBrauerDiagram_val]
  · rw [BrauerDiagram.tensor_val_map_natAdd, BrauerDiagram.finSumFinRevEquiv_map_natAdd,
      BrauerDiagram.finSumFinRevEquiv_map_natAdd, PaperLib.TLDiagram.tensor_matching_right,
      finSumFinRevEquiv_toBrauerDiagram_val]

end TLDiagram

namespace BrauerDiagram

open TauCeti.BrauerDiagram

/-- A horizontal tensor product `BrauerDiagram.tensor D₁ D₂` is planar if and only if both `D₁`
and `D₂` are planar. -/
theorem isPlanar_tensor_iff {k₁ k₂ : ℕ} {D₁ : BrauerDiagram k₁} {D₂ : BrauerDiagram k₂} :
    (tensor D₁ D₂).IsPlanar ↔ D₁.IsPlanar ∧ D₂.IsPlanar := by
  have hmonoL : StrictMono (PaperLib.TLDiagram.tensorLeftIndex k₁ k₁ k₂ k₂) := fun a b hab ↦ by
    have := a.isLt; have := b.isLt; have : (a : ℕ) < (b : ℕ) := hab
    rw [Fin.lt_def, PaperLib.TLDiagram.val_tensorLeftIndex,
      PaperLib.TLDiagram.val_tensorLeftIndex]
    split_ifs <;> omega
  have hmonoR : StrictMono (PaperLib.TLDiagram.tensorRightIndex k₁ k₁ k₂ k₂) := fun a b hab ↦ by
    have : (a : ℕ) < (b : ℕ) := hab
    rw [Fin.lt_def, PaperLib.TLDiagram.val_tensorRightIndex,
      PaperLib.TLDiagram.val_tensorRightIndex]
    omega
  refine ⟨fun h ↦ ⟨isPlanar_of_strictMono_ccw hmonoL (tensor_val_map_castAdd D₁ D₂)
      (finSumFinRevEquiv_map_castAdd k₁ k₂) h,
    isPlanar_of_strictMono_ccw hmonoR (tensor_val_map_natAdd D₁ D₂)
      (finSumFinRevEquiv_map_natAdd k₁ k₂) h⟩, ?_⟩
  rintro ⟨h₁, h₂⟩
  obtain ⟨f, rfl⟩ := TauCeti.TLDiagram.exists_toBrauerDiagram_eq_iff.mpr h₁
  obtain ⟨g, rfl⟩ := TauCeti.TLDiagram.exists_toBrauerDiagram_eq_iff.mpr h₂
  rw [← TLDiagram.toBrauerDiagram_tensor]
  exact (PaperLib.TLDiagram.tensor f g).isPlanar_toBrauerDiagram

/-- Adjoining a vertical strand on the right preserves and reflects planarity. -/
@[simp]
theorem isPlanar_addStrand_iff {k : ℕ} {D : BrauerDiagram k} :
    (addStrand D).IsPlanar ↔ D.IsPlanar := by
  simp [addStrand_def, isPlanar_tensor_iff]

end BrauerDiagram

end PaperLib
