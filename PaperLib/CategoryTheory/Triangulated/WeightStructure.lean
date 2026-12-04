module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.Subcategory

import Mathlib.CategoryTheory.Triangulated.Opposite.Subcategory

/-! # Weight Structures (Co-$t$-Structures), Orthogonality, Duality, and Core Filtrations

This module develops Bondarko's theory of weight structures (Pauksztello's co-$t$-structures) on
pretriangulated categories:

1. **Weight structures and core (`WeightStructure`, `WeightStructure.core`)**: axioms for a
   weight structure $(\mathcal{U}_{\ge 0}, \mathcal{U}_{\le 0})$, automatic zero-object,
   isomorphism, binary-product, retract, and extension closures, Bondarko's orthogonal
   characterizations `ge_iff_hom_eq_zero` and `le_iff_hom_eq_zero`, shift monotonicity
   (`ge_shift_of_le`, `le_shift_of_le`), and presilting orthogonality of the core
   (`hom_eq_zero_of_core_shift`).
2. **Opposite weight structure (`WeightStructure.op`)**: reversal
   $(\mathcal{U}_{\le 0}^{\mathrm{op}}, \mathcal{U}_{\ge 0}^{\mathrm{op}})$ on `Cᵒᵖ` preserving the
   core (`core_op`) and boundedness (`IsBounded.op`).
3. **Bounded weight structures and finite core filtrations (`WeightStructure.IsBounded`,
   `ObjectProperty.negShiftFilt`)**: characterization `isBounded_iff`, the Aihara–Iyama
   filtration `mem_negShiftFilt_core_of_ge_le` and `ge_eq_iSup_negShiftFilt_core`, and Bondarko's
   triangulated generation theorem `isBounded_triangulated_generation` showing that the core of a
   bounded weight structure generates `C` as a triangulated category.

## Main declarations

- `CategoryTheory.Triangulated.WeightStructure`,
  `CategoryTheory.Triangulated.WeightStructure.core`,
  `CategoryTheory.Triangulated.WeightStructure.core_def`,
  `CategoryTheory.Triangulated.WeightStructure.core_iff`.
- `CategoryTheory.Triangulated.WeightStructure.ge_iff_hom_eq_zero`,
  `CategoryTheory.Triangulated.WeightStructure.le_iff_hom_eq_zero`,
  `CategoryTheory.Triangulated.WeightStructure.ge_shift_of_le`,
  `CategoryTheory.Triangulated.WeightStructure.le_shift_of_le`,
  `CategoryTheory.Triangulated.WeightStructure.hom_eq_zero_of_core_shift`.
- `CategoryTheory.Triangulated.WeightStructure.op`,
  `CategoryTheory.Triangulated.WeightStructure.core_op`.
- `CategoryTheory.Triangulated.WeightStructure.IsBounded`,
  `CategoryTheory.Triangulated.WeightStructure.isBounded_iff`,
  `CategoryTheory.Triangulated.WeightStructure.IsBounded.op`.
- `CategoryTheory.ObjectProperty.negShiftFilt`,
  `CategoryTheory.ObjectProperty.negShiftFilt_zero`,
  `CategoryTheory.ObjectProperty.negShiftFilt_succ`,
  `CategoryTheory.Triangulated.WeightStructure.mem_negShiftFilt_core_of_ge_le`,
  `CategoryTheory.Triangulated.WeightStructure.ge_eq_iSup_negShiftFilt_core`,
  `CategoryTheory.Triangulated.WeightStructure.isBounded_triangulated_generation`.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Category Limits Preadditive ZeroObject Pretriangulated

namespace ObjectProperty

section NegShiftFilt

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The iterated negative-shift extension filtration of `P : ObjectProperty C`: `P.negShiftFilt 0`
is `P`, and `P.negShiftFilt (n + 1)` is `extensionProduct (P.shift (n + 1 : ℤ)) (P.negShiftFilt n)`
(corresponding to $\Sigma^{-(n+1)} P * \cdots * \Sigma^{-1} P * P$). -/
def negShiftFilt (P : ObjectProperty C) : ℕ → ObjectProperty C
  | 0 => P
  | n + 1 => extensionProduct (P.shift (n + 1 : ℤ)) (negShiftFilt P n)

@[simp]
theorem negShiftFilt_zero (P : ObjectProperty C) : P.negShiftFilt 0 = P := rfl

@[simp]
theorem negShiftFilt_succ (P : ObjectProperty C) (n : ℕ) :
    P.negShiftFilt (n + 1) = extensionProduct (P.shift (n + 1 : ℤ)) (P.negShiftFilt n) := rfl

/-- If `P ≤ Q` and `Q` is stable under shifts, extensions, and isomorphisms, then every stage
`P.negShiftFilt n` is contained in `Q`. -/
theorem negShiftFilt_le_of_isTriangulated {P Q : ObjectProperty C} [Q.IsStableUnderShift ℤ]
    [Q.IsTriangulatedClosed₂] [Q.IsClosedUnderIsomorphisms] (hPQ : P ≤ Q) (n : ℕ) :
    P.negShiftFilt n ≤ Q := by
  induction n with
  | zero => exact hPQ
  | succ n ih =>
    refine extensionProduct_le_of_isTriangulatedClosed₂ (fun X hX ↦ ?_) ih
    have hShift : Q (X⟦(n + 1 : ℤ)⟧) := hPQ _ hX
    rw [← Q.prop_shift_iff_of_isStableUnderShift X (n + 1 : ℤ)]
    exact hShift

/-- When `P` contains zero and is closed under isomorphisms, `P.negShiftFilt` is monotone in the
filtration index. -/
theorem monotone_negShiftFilt {P : ObjectProperty C} [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] {m n : ℕ} (hmn : m ≤ n) :
    P.negShiftFilt m ≤ P.negShiftFilt n := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    refine ih.trans ?_
    have hZ : (P.shift (n + 1 : ℤ)).ContainsZero :=
      ⟨0, isZero_zero C,
        P.prop_of_isZero ((shiftFunctor C (n + 1 : ℤ)).map_isZero (isZero_zero C))⟩
    exact le_extensionProduct_right (P.shift (n + 1 : ℤ))

end NegShiftFilt

end ObjectProperty

namespace Triangulated

/-- A weight structure (or co-$t$-structure) on a pretriangulated category `C` consists of two
retract-closed object properties `(ge, le)` such that `ge` is closed under `⟦-1⟧`, `le` is closed
under `⟦1⟧`, `Hom(ge, le⟦1⟧) = 0`, and every object fits into a distinguished triangle
`A ⟶ X ⟶ B⟦1⟧ ⟶ A⟦1⟧` with `ge A` and `le B`. -/
@[ext]
structure WeightStructure (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] where
  /-- The weight-nonnegative subcategory $\mathcal{U}_{\ge 0}$. -/
  ge : ObjectProperty C
  /-- The weight-nonpositive subcategory $\mathcal{U}_{\le 0}$. -/
  le : ObjectProperty C
  /-- $\mathcal{U}_{\ge 0}$ is closed under retracts. -/
  isStableUnderRetracts_ge : ge.IsStableUnderRetracts := by infer_instance
  /-- $\mathcal{U}_{\le 0}$ is closed under retracts. -/
  isStableUnderRetracts_le : le.IsStableUnderRetracts := by infer_instance
  /-- $\mathcal{U}_{\ge 0}$ is stable under negative shift `⟦-1⟧`. -/
  isStableUnderShiftBy_ge : ge.IsStableUnderShiftBy (-1 : ℤ) := by infer_instance
  /-- $\mathcal{U}_{\le 0}$ is stable under positive shift `⟦1⟧`. -/
  isStableUnderShiftBy_le : le.IsStableUnderShiftBy (1 : ℤ) := by infer_instance
  /-- Weight orthogonality: morphisms from $\mathcal{U}_{\ge 0}$ to $\Sigma \mathcal{U}_{\le 0}$
  vanish. -/
  hom_eq_zero : ∀ ⦃X Y : C⦄, ge X → le Y → ∀ f : X ⟶ Y⟦(1 : ℤ)⟧, f = 0
  /-- Weight decomposition: every object `X` fits into a distinguished triangle
  `A ⟶ X ⟶ B⟦1⟧ ⟶ A⟦1⟧` with `ge A` and `le B`. -/
  exists_triangle : ∀ X : C, ∃ (A B : C) (u : A ⟶ X) (v : X ⟶ B⟦(1 : ℤ)⟧)
    (w : B⟦(1 : ℤ)⟧ ⟶ A⟦(1 : ℤ)⟧), Triangle.mk u v w ∈ distTriang C ∧ ge A ∧ le B

namespace WeightStructure

attribute [instance] isStableUnderRetracts_ge isStableUnderRetracts_le
  isStableUnderShiftBy_ge isStableUnderShiftBy_le

section Basic

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (w : WeightStructure C)

/-- Closure of `w.ge` under isomorphisms. -/
instance instIsClosedUnderIsomorphismsGe : w.ge.IsClosedUnderIsomorphisms :=
  inferInstance

/-- Closure of `w.le` under isomorphisms. -/
instance instIsClosedUnderIsomorphismsLe : w.le.IsClosedUnderIsomorphisms :=
  inferInstance

/-- The core (or coheart) `w.ge ⊓ w.le` of a weight structure `w`. -/
def core : ObjectProperty C := w.ge ⊓ w.le

/-- Definitional unfolding of `WeightStructure.core`. -/
theorem core_def : w.core = w.ge ⊓ w.le := rfl

@[simp, grind =]
theorem core_iff (X : C) : w.core X ↔ w.ge X ∧ w.le X := Iff.rfl

/-- `w.ge` contains a zero object. -/
instance instContainsZeroGe : w.ge.ContainsZero where
  exists_zero := by
    obtain ⟨A, _, _, _, _, _, hA, _⟩ := w.exists_triangle (0 : C)
    exact ⟨0, isZero_zero C, w.ge.prop_of_retract ((isZero_zero C).retract A) hA⟩

/-- `w.le` contains a zero object. -/
instance instContainsZeroLe : w.le.ContainsZero where
  exists_zero := by
    obtain ⟨_, B, _, _, _, _, _, hB⟩ := w.exists_triangle (0 : C)
    exact ⟨0, isZero_zero C, w.le.prop_of_retract ((isZero_zero C).retract B) hB⟩

/-- `w.core` contains a zero object. -/
instance instContainsZeroCore : w.core.ContainsZero := by
  rw [core_def]
  infer_instance

/-- `w.core` is closed under retracts. -/
instance instIsStableUnderRetractsCore : w.core.IsStableUnderRetracts where
  of_retract r h := ⟨w.ge.prop_of_retract r h.1, w.le.prop_of_retract r h.2⟩

/-- `w.core` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsCore : w.core.IsClosedUnderIsomorphisms :=
  inferInstance

/-- Orthogonal characterization of `w.ge`: `w.ge X` holds iff every morphism `X ⟶ Y⟦1⟧` with
`w.le Y` is zero. -/
theorem ge_iff_hom_eq_zero (X : C) :
    w.ge X ↔ ∀ ⦃Y : C⦄, w.le Y → ∀ f : X ⟶ Y⟦(1 : ℤ)⟧, f = 0 := by
  refine ⟨fun hX Y hY f ↦ w.hom_eq_zero hX hY f, fun h ↦ ?_⟩
  obtain ⟨A, B, u, v, w', hT, hA, hB⟩ := w.exists_triangle X
  have hv : v = 0 := h hB v
  obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 X) (by dsimp; rw [hv, comp_zero])
  exact w.ge.prop_of_retract { i := r, r := u, retract := hr.symm } hA

/-- Orthogonal characterization of `w.le`: `w.le Y` holds iff every morphism `X ⟶ Y⟦1⟧` with
`w.ge X` is zero. -/
theorem le_iff_hom_eq_zero (Y : C) :
    w.le Y ↔ ∀ ⦃X : C⦄, w.ge X → ∀ f : X ⟶ Y⟦(1 : ℤ)⟧, f = 0 := by
  refine ⟨fun hY X hX f ↦ w.hom_eq_zero hX hY f, fun h ↦ ?_⟩
  obtain ⟨A, B, u, v, w', hT, hA, hB⟩ := w.exists_triangle (Y⟦(1 : ℤ)⟧)
  have hu : u = 0 := h hA u
  obtain ⟨s, hs⟩ := Triangle.yoneda_exact₂ _ hT (𝟙 (Y⟦(1 : ℤ)⟧)) (by dsimp; rw [hu, zero_comp])
  let i : Y ⟶ B := (shiftFunctor C (1 : ℤ)).preimage v
  let r : B ⟶ Y := (shiftFunctor C (1 : ℤ)).preimage s
  have hir : i ≫ r = 𝟙 Y := (shiftFunctor C (1 : ℤ)).map_injective (by
    simp only [Functor.map_comp, Functor.map_preimage, Functor.map_id, i, r]
    exact hs.symm)
  exact w.le.prop_of_retract { i := i, r := r, retract := hir } hB

/-- `w.ge` is closed under extensions. -/
instance instIsTriangulatedClosed₂Ge : w.ge.IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ ↦
    (w.ge_iff_hom_eq_zero T.obj₂).mpr fun Y hY f ↦ by
      have hf₁ : T.mor₁ ≫ f = 0 := w.hom_eq_zero h₁ hY _
      obtain ⟨g, rfl⟩ := T.yoneda_exact₂ hT f hf₁
      rw [w.hom_eq_zero h₃ hY g, comp_zero]

/-- `w.le` is closed under extensions. -/
instance instIsTriangulatedClosed₂Le : w.le.IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ ↦
    (w.le_iff_hom_eq_zero T.obj₂).mpr fun X hX f ↦ by
      have hT1 := Triangle.shift_distinguished T hT (1 : ℤ)
      have hf₂ : f ≫ ((Triangle.shiftFunctor C (1 : ℤ)).obj T).mor₂ = 0 :=
        w.hom_eq_zero hX h₃ _
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT1 f hf₂
      rw [hg, show g = 0 from w.hom_eq_zero hX h₁ (g : X ⟶ T.obj₁⟦(1 : ℤ)⟧), zero_comp]
      rfl

private lemma isClosedUnderBinaryProducts_of_isTriangulatedClosed₂
    (P : ObjectProperty C) [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms] :
    P.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    refine P.prop_of_iso ?_ (P.ext_of_isTriangulatedClosed₂ _
      (binaryProductTriangle_distinguished _ _)
      (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right)))
    exact IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit)

/-- `w.ge` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsGe : w.ge.IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_isTriangulatedClosed₂ w.ge

/-- `w.le` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsLe : w.le.IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_isTriangulatedClosed₂ w.le

/-- `w.core` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsCore : w.core.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    exact ⟨w.ge.prop_of_isLimit p.isLimit (fun j ↦ (p.prop_diag_obj j).1),
      w.le.prop_of_isLimit p.isLimit (fun j ↦ (p.prop_diag_obj j).2)⟩

private lemma ge_shift_sub_nat {X : C} (hX : w.ge X) (k : ℕ) : w.ge (X⟦-(k : ℤ)⟧) := by
  induction k with
  | zero =>
    simpa only [Nat.cast_zero, neg_zero] using
      w.ge.prop_of_iso ((shiftFunctorZero C ℤ).symm.app X) hX
  | succ k ih =>
    have hstep : w.ge ((X⟦-(k : ℤ)⟧)⟦(-1 : ℤ)⟧) := w.ge.le_shift (-1 : ℤ) _ ih
    have he : (X⟦-(k : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ X⟦-((k + 1 : ℕ) : ℤ)⟧ :=
      (shiftFunctorAdd' C (-(k : ℤ)) (-1) (-((k + 1 : ℕ) : ℤ)) (by push_cast; omega)).symm.app X
    exact w.ge.prop_of_iso he hstep

/-- Shift monotonicity for `w.ge`: `w.ge (X⟦n⟧)` implies `w.ge (X⟦m⟧)` whenever `m ≤ n`. -/
theorem ge_shift_of_le {X : C} {m n : ℤ} (hX : w.ge (X⟦n⟧)) (hmn : m ≤ n) :
    w.ge (X⟦m⟧) := by
  have hk := w.ge_shift_sub_nat hX (n - m).toNat
  have he : (X⟦n⟧)⟦-((n - m).toNat : ℤ)⟧ ≅ X⟦m⟧ :=
    (shiftFunctorAdd' C n (-((n - m).toNat : ℤ)) m (by omega)).symm.app X
  exact w.ge.prop_of_iso he hk

private lemma le_shift_add_nat {X : C} (hX : w.le X) (k : ℕ) : w.le (X⟦(k : ℤ)⟧) := by
  induction k with
  | zero =>
    simpa only [Nat.cast_zero] using
      w.le.prop_of_iso ((shiftFunctorZero C ℤ).symm.app X) hX
  | succ k ih =>
    have hstep : w.le ((X⟦(k : ℤ)⟧)⟦(1 : ℤ)⟧) := w.le.le_shift (1 : ℤ) _ ih
    have he : (X⟦(k : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ X⟦((k + 1 : ℕ) : ℤ)⟧ :=
      (shiftFunctorAdd' C (k : ℤ) 1 ((k + 1 : ℕ) : ℤ) (by push_cast; omega)).symm.app X
    exact w.le.prop_of_iso he hstep

/-- Shift monotonicity for `w.le`: `w.le (X⟦n⟧)` implies `w.le (X⟦m⟧)` whenever `n ≤ m`. -/
theorem le_shift_of_le {X : C} {m n : ℤ} (hX : w.le (X⟦n⟧)) (hmn : n ≤ m) :
    w.le (X⟦m⟧) := by
  have hk := w.le_shift_add_nat hX (m - n).toNat
  have he : (X⟦n⟧)⟦((m - n).toNat : ℤ)⟧ ≅ X⟦m⟧ :=
    (shiftFunctorAdd' C n ((m - n).toNat : ℤ) m (by omega)).symm.app X
  exact w.le.prop_of_iso he hk

/-- Presilting orthogonality of the core: `Hom(X, Y⟦i⟧) = 0` for all `X, Y ∈ w.core` and
`i ≥ 1`. -/
theorem hom_eq_zero_of_core_shift {X Y : C} (hX : w.core X) (hY : w.core Y)
    {i : ℕ} (hi : 1 ≤ i) (f : X ⟶ Y⟦(i : ℤ)⟧) : f = 0 := by
  have hY0 : w.le (Y⟦(0 : ℤ)⟧) :=
    w.le.prop_of_iso ((shiftFunctorZero C ℤ).symm.app Y) hY.2
  have hYk : w.le (Y⟦(i : ℤ) - 1⟧) := w.le_shift_of_le hY0 (by omega)
  have he : Y⟦(i : ℤ)⟧ ≅ (Y⟦(i : ℤ) - 1⟧)⟦(1 : ℤ)⟧ :=
    (shiftFunctorAdd' C ((i : ℤ) - 1) 1 (i : ℤ) (by omega)).app Y
  have hzero : f ≫ he.hom = 0 := w.hom_eq_zero hX.1 hYk (f ≫ he.hom)
  rw [← cancel_mono he.hom, zero_comp]
  exact hzero

end Basic

section Opposite

open Pretriangulated.Opposite

/-- Stability under retracts passes to `P.op`. -/
instance instIsStableUnderRetractsOp {C : Type u} [Category.{v} C] (P : ObjectProperty C)
    [P.IsStableUnderRetracts] : P.op.IsStableUnderRetracts where
  of_retract r hY :=
    P.prop_of_retract ⟨r.r.unop, r.i.unop, Quiver.Hom.op_inj (by simp)⟩ hY

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The opposite weight structure `(w.le.op, w.ge.op)` on `Cᵒᵖ`. -/
noncomputable def op (w : WeightStructure C) : WeightStructure Cᵒᵖ where
  ge := w.le.op
  le := w.ge.op
  isStableUnderRetracts_ge := inferInstance
  isStableUnderRetracts_le := inferInstance
  isStableUnderShiftBy_ge :=
    ⟨fun X hX ↦ by
      have he : X.unop⟦(1 : ℤ)⟧ ≅ (X⟦(-1 : ℤ)⟧).unop :=
        ((shiftFunctorOpIso C (-1) 1 (by omega)).app X).unop
      exact w.le.prop_of_iso he (w.le.le_shift (1 : ℤ) _ hX)⟩
  isStableUnderShiftBy_le :=
    ⟨fun X hX ↦ by
      have he : X.unop⟦(-1 : ℤ)⟧ ≅ (X⟦(1 : ℤ)⟧).unop :=
        ((shiftFunctorOpIso C 1 (-1) (by omega)).app X).unop
      exact w.ge.prop_of_iso he (w.ge.le_shift (-1 : ℤ) _ hX)⟩
  hom_eq_zero {X Y} hX hY f := by
    let g : Opposite.op (X.unop⟦(1 : ℤ)⟧) ⟶ Y := opShiftFunctorEquivalenceSymmHomEquiv.symm f
    have hg0 : g.unop = 0 := w.hom_eq_zero hY hX g.unop
    have hg : g = 0 := Quiver.Hom.unop_inj hg0
    calc f = opShiftFunctorEquivalenceSymmHomEquiv g :=
          (opShiftFunctorEquivalenceSymmHomEquiv.apply_symm_apply f).symm
      _ = 0 := by simp [opShiftFunctorEquivalenceSymmHomEquiv_apply, hg]
  exists_triangle X := by
    obtain ⟨A₀, B₀, u₀, v₀, w₀, hT₀, hA₀, hB₀⟩ := w.exists_triangle (X.unop⟦(1 : ℤ)⟧)
    let T₁ := (Triangle.shiftFunctor C (-1 : ℤ)).obj (Triangle.mk u₀ v₀ w₀)
    have hT₁ : T₁ ∈ distTriang C := Triangle.shift_distinguished _ hT₀ (-1 : ℤ)
    let T' := (triangleOpEquivalence C).functor.obj (Opposite.op T₁)
    have hT' : T' ∈ distTriang Cᵒᵖ := op_distinguished T₁ hT₁
    let eB : Opposite.op B₀ ≅ T'.obj₁ := (shiftShiftNeg B₀ (1 : ℤ)).op
    let eX : X ≅ T'.obj₂ := (shiftShiftNeg X.unop (1 : ℤ)).op
    let eA : (Opposite.op A₀)⟦(1 : ℤ)⟧ ≅ T'.obj₃ :=
      (shiftFunctorOpIso C 1 (-1) (by omega)).app (Opposite.op A₀)
    let u : Opposite.op B₀ ⟶ X := eB.hom ≫ T'.mor₁ ≫ eX.inv
    let v : X ⟶ (Opposite.op A₀)⟦(1 : ℤ)⟧ := eX.hom ≫ T'.mor₂ ≫ eA.inv
    let w' : (Opposite.op A₀)⟦(1 : ℤ)⟧ ⟶ (Opposite.op B₀)⟦(1 : ℤ)⟧ :=
      eA.hom ≫ T'.mor₃ ≫ (eB.inv)⟦(1 : ℤ)⟧'
    refine ⟨Opposite.op B₀, Opposite.op A₀, u, v, w', ?_, hB₀, hA₀⟩
    refine Pretriangulated.isomorphic_distinguished _ hT' _ ?_
    refine Triangle.isoMk _ _ eB eX eA ?_ ?_ ?_
    · dsimp [u]
      simp
    · dsimp [v]
      simp
    · dsimp [w']
      simp

@[simp]
theorem op_ge (w : WeightStructure C) : w.op.ge = w.le.op := rfl

@[simp]
theorem op_le (w : WeightStructure C) : w.op.le = w.ge.op := rfl

/-- The core of the opposite weight structure is the opposite of the core. -/
@[simp]
theorem core_op (w : WeightStructure C) : w.op.core = w.core.op := by
  rw [core_def, op_ge, op_le, inf_comm, ← ObjectProperty.op_inf, ← core_def]

end Opposite

section Bounded

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A weight structure `w` is bounded if every object `X` admits integers `n ≤ m` with
`w.ge (X⟦n⟧)` and `w.le (X⟦m⟧)`. -/
def IsBounded (w : WeightStructure C) : Prop :=
  ∀ X : C, ∃ n m : ℤ, n ≤ m ∧ w.ge (X⟦n⟧) ∧ w.le (X⟦m⟧)

/-- A weight structure is bounded iff every object is both bounded below (`∃ n, w.ge (X⟦n⟧)`) and
bounded above (`∃ m, w.le (X⟦m⟧)`). -/
theorem isBounded_iff (w : WeightStructure C) :
    w.IsBounded ↔ ∀ X : C, (∃ n : ℤ, w.ge (X⟦n⟧)) ∧ (∃ m : ℤ, w.le (X⟦m⟧)) := by
  refine ⟨fun h X ↦ ?_, fun h X ↦ ?_⟩
  · obtain ⟨n, m, _, hn, hm⟩ := h X
    exact ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
  · obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := h X
    exact ⟨n, max n m, le_max_left n m, hn, w.le_shift_of_le hm (le_max_right n m)⟩

section OppositeBounded

open Pretriangulated.Opposite

/-- The opposite of a bounded weight structure is bounded. -/
theorem IsBounded.op {w : WeightStructure C} (hw : w.IsBounded) : w.op.IsBounded := by
  intro X
  obtain ⟨n, m, hnm, hn, hm⟩ := hw X.unop
  refine ⟨-m, -n, by omega, ?_, ?_⟩
  · have he : X.unop⟦m⟧ ≅ (X⟦-m⟧).unop := ((shiftFunctorOpIso C (-m) m (by omega)).app X).unop
    exact w.le.prop_of_iso he hm
  · have he : X.unop⟦n⟧ ≅ (X⟦-n⟧).unop := ((shiftFunctorOpIso C (-n) n (by omega)).app X).unop
    exact w.ge.prop_of_iso he hn

end OppositeBounded

/-- **Aihara–Iyama core filtration**: if `w.ge X` and `w.le (X⟦(k : ℤ)⟧)` for `k : ℕ`, then `X`
lies in the `k`-step negative-shift filtration `w.core.negShiftFilt k`. -/
theorem mem_negShiftFilt_core_of_ge_le (w : WeightStructure C) (k : ℕ) (X : C)
    (hge : w.ge X) (hle : w.le (X⟦(k : ℤ)⟧)) :
    w.core.negShiftFilt k X := by
  induction k generalizing X with
  | zero =>
    rw [ObjectProperty.negShiftFilt_zero]
    exact ⟨hge, w.le.prop_of_iso ((shiftFunctorZero C ℤ).app X) (by simpa using hle)⟩
  | succ k ih =>
    let n : ℤ := (k + 1 : ℕ)
    obtain ⟨A, B, u, v, w', hT, hA, hB⟩ := w.exists_triangle (X⟦n⟧)
    have hleA : w.le A := (w.le_iff_hom_eq_zero A).mpr fun U hU f ↦ by
      have hTrot : (Triangle.mk u v w').rotate ∈ distTriang C := rot_of_distTriang _ hT
      have hf3 : f ≫ (Triangle.mk u v w').rotate.mor₃ = 0 := w.hom_eq_zero hU hle _
      obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hTrot f hf3
      rw [hg, show g = 0 from w.hom_eq_zero hU hB (g : U ⟶ B⟦(1 : ℤ)⟧), zero_comp]
      rfl
    have hcoreA : w.core A := ⟨hA, hleA⟩
    let Tshift := (Triangle.shiftFunctor C (-n)).obj (Triangle.mk u v w')
    have hTshift : Tshift ∈ distTriang C := Triangle.shift_distinguished _ hT (-n)
    let eX : Tshift.obj₂ ≅ X := shiftShiftNeg X n
    let Y : C := A⟦-n⟧
    let Z : C := (B⟦(1 : ℤ)⟧)⟦-n⟧
    let T' : Triangle C :=
      Triangle.mk (Tshift.mor₁ ≫ eX.hom) (eX.inv ≫ Tshift.mor₂) Tshift.mor₃
    have hT' : T' ∈ distTriang C := by
      refine isomorphic_distinguished _ hTshift _ ?_
      refine Triangle.isoMk _ _ (Iso.refl _) eX.symm (Iso.refl _) ?_ ?_ ?_
      all_goals dsimp [T']; simp
    have hgeY1 : w.ge (Y⟦(1 : ℤ)⟧) := by
      have heY : Y⟦(1 : ℤ)⟧ ≅ A⟦-(k : ℤ)⟧ :=
        (shiftFunctorAdd' C (-n) 1 (-(k : ℤ)) (by dsimp [n]; omega)).symm.app A
      have hA0 : w.ge (A⟦(0 : ℤ)⟧) := w.ge.prop_of_iso ((shiftFunctorZero C ℤ).symm.app A) hA
      exact w.ge.prop_of_iso heY.symm (w.ge_shift_of_le (m := -(k : ℤ)) hA0 (by omega))
    have hgeZ : w.ge Z := by
      have hTrot : T'.rotate ∈ distTriang C := rot_of_distTriang _ hT'
      exact w.ge.ext_of_isTriangulatedClosed₂ T'.rotate hTrot hge hgeY1
    have hleZ : w.le (Z⟦(k : ℤ)⟧) := by
      have heZ₁ : Z ≅ B⟦-(k : ℤ)⟧ :=
        (shiftFunctorAdd' C (1 : ℤ) (-n) (-(k : ℤ))
          (by dsimp [n]; omega)).symm.app B
      have heZ : Z⟦(k : ℤ)⟧ ≅ B :=
        (shiftFunctor C (k : ℤ)).mapIso heZ₁ ≪≫
        (shiftFunctorAdd' C (-(k : ℤ)) (k : ℤ) 0 (by omega)).symm.app B ≪≫
        (shiftFunctorZero C ℤ).app B
      exact w.le.prop_of_iso heZ.symm hB
    have hcoreY : w.core.shift (k + 1 : ℤ) Y := by
      have heY : Y⟦(k + 1 : ℤ)⟧ ≅ A :=
        (shiftFunctorAdd' C (-n) (k + 1 : ℤ) 0
          (by dsimp [n]; omega)).symm.app A ≪≫
        (shiftFunctorZero C ℤ).app A
      exact w.core.prop_of_iso heY.symm hcoreA
    exact ⟨Y, Z, T'.mor₁, T'.mor₂, T'.mor₃, hT', hcoreY, ih Z hgeZ hleZ⟩

/-- For a bounded weight structure `w`, `w.ge` equals the union `⨆ n, w.core.negShiftFilt n`. -/
theorem ge_eq_iSup_negShiftFilt_core (w : WeightStructure C) (hw : w.IsBounded) :
    w.ge = ⨆ n : ℕ, w.core.negShiftFilt n := by
  refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
  · intro X hX
    obtain ⟨_, m, _, _, hm⟩ := hw X
    have hm_le : w.le (X⟦(m.toNat : ℤ)⟧) := w.le_shift_of_le hm (by omega)
    exact (ObjectProperty.prop_iSup_iff _ X).mpr
      ⟨m.toNat, w.mem_negShiftFilt_core_of_ge_le m.toNat X hX hm_le⟩
  · induction n with
    | zero => exact fun X hX ↦ hX.1
    | succ n ih =>
      refine ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ (fun X hX ↦ ?_) ih
      have hge0 : w.ge (X⟦(0 : ℤ)⟧) := w.ge_shift_of_le hX.1 (by omega)
      exact w.ge.prop_of_iso ((shiftFunctorZero C ℤ).app X) hge0

/-- **Bondarko triangulated generation**: if `w` is a bounded weight structure on `C`, then any
isomorphism-closed triangulated subcategory `Q` containing `w.core` equals `⊤`. -/
theorem isBounded_triangulated_generation (w : WeightStructure C) (hw : w.IsBounded)
    (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    (hQ : w.core ≤ Q) : Q = ⊤ := by
  rw [eq_top_iff]
  intro X _
  obtain ⟨n, m, hnm, hn, hm⟩ := hw X
  have hle_shift : w.le ((X⟦n⟧)⟦((m - n).toNat : ℤ)⟧) := by
    have he : X⟦m⟧ ≅ (X⟦n⟧)⟦((m - n).toNat : ℤ)⟧ :=
      (shiftFunctorAdd' C n ((m - n).toNat : ℤ) m (by omega)).app X
    exact w.le.prop_of_iso he hm
  have hfilt : w.core.negShiftFilt (m - n).toNat (X⟦n⟧) :=
    w.mem_negShiftFilt_core_of_ge_le (m - n).toNat (X⟦n⟧) hn hle_shift
  have hQn : Q (X⟦n⟧) := ObjectProperty.negShiftFilt_le_of_isTriangulated hQ (m - n).toNat _ hfilt
  exact (Q.prop_shift_iff_of_isStableUnderShift X n).mp hQn

end Bounded

end WeightStructure

end Triangulated

end CategoryTheory
