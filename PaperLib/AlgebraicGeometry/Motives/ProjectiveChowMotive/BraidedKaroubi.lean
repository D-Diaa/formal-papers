module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import TauCeti.Algebra.Category.FGModuleCat.Rigid
public import TauCeti.CategoryTheory.Linear.Karoubi
public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic

import TauCeti.Algebra.Category.FGModuleCat.Pivotal
import TauCeti.CategoryTheory.Monoidal.Linear

/-!
# Braided, Symmetric, Linear, and Pivotal Structures on Karoubi Envelopes

For a monoidal category `C`, `TauCeti` endows the idempotent completion `Karoubi C` with its
factorwise monoidal structure (`Karoubi.instMonoidalCategory`), makes `toKaroubi C : C ⥤ Karoubi C`
strong monoidal (`toKaroubiMonoidal`), transfers rigidity (`Karoubi.instRigidCategory`), and equips
`Karoubi C` with `R`-linear hom-modules (`instLinearKaroubi`).

To pass from correspondence categories to pure Chow motives, one additionally needs the symmetry of
the tensor product, compatibility of scalar multiplication with tensoring over a coefficient
semiring `R`, finite biproduct / zero-object permanence, and pivotal or spherical categorical traces
computing Euler characteristics of formal direct factors `(X, p)` as traces of their defining
projectors `p`. This module establishes these permanence properties and provides concrete
separation witnesses:

1. **Cut-down braiding and braided monoidal structure**:
   cutting down `(β_ P.X Q.X)` by `Q.p ⊗ₘ P.p` and `P.p ⊗ₘ Q.p` defines
   `PaperLib.CategoryTheory.Idempotents.Karoubi.braidingIso`, making `Karoubi C` braided
   (`PaperLib.CategoryTheory.Idempotents.Karoubi.instBraidedCategory`) and `toKaroubi C` braided
   strong monoidal (`PaperLib.CategoryTheory.Idempotents.toKaroubiBraided`).
2. **Symmetric monoidal permanence and reflection**:
   `Karoubi C` is symmetric when `C` is
   (`PaperLib.CategoryTheory.Idempotents.Karoubi.instSymmetricCategory`), and its braiding is
   involutive if and only if the braiding on `C` is involutive
   (`PaperLib.CategoryTheory.Idempotents.Karoubi.symmetricCategoryOfKaroubi`,
   `PaperLib.CategoryTheory.Idempotents.Karoubi.braiding_swap_eq_id_karoubi_iff`).
3. **Monoidal `R`-linearity and biproduct permanence**:
   when `C` is monoidal `R`-linear over a semiring `R`, so is `Karoubi C`
   (`PaperLib.CategoryTheory.Idempotents.Karoubi.instMonoidalLinear`); when `C` is preadditive with
   finite biproducts, `Karoubi C` inherits binary biproducts and a zero object
   (`PaperLib.CategoryTheory.Idempotents.Karoubi.instHasBinaryBiproductsOfFinite`,
   `PaperLib.CategoryTheory.Idempotents.Karoubi.instHasZeroObjectOfFinite`).
4. **Pivotal and spherical structures, Drinfeld coherence, and projector traces**:
   cutting down `pivotalIsoApp P.X` by `P.pᘁᘁ` defines
   `PaperLib.CategoryTheory.Idempotents.Karoubi.pivotalNatIso` and low-priority
   `PaperLib.CategoryTheory.Idempotents.Karoubi.instPivotalCategory`, making `toKaroubi C` pivotal
   (`PaperLib.CategoryTheory.Idempotents.instIsPivotalToKaroubi`) and agreeing propositionally with
   `TauCeti.symmetricPivotalCategory` when `C` is symmetric rigid
   (`PaperLib.CategoryTheory.Idempotents.Karoubi.instPivotalCategory_eq_symmetricPivotalCategory`).
   Left, right, and spherical traces of `f : P ⟶ P` equal the traces of `f.f` in `C`, so dimensions
   of `(X, p)` equal the traces of `p` and add across orthogonal idempotents.
5. **Domain-authentic nontrivial separation witnesses**:
   in `Karoubi (FGModuleCat ℚ)`, the rank-`1` first-factor projector on `ℚ ⊞ ℚ` has quantum
   dimension `1 ≠ 2`, separating `PaperLib.CategoryTheory.Idempotents.Karoubi.fstBiprodFactor` from
   `(toKaroubi _).obj (ℚ ⊞ ℚ)`
   (`PaperLib.CategoryTheory.Idempotents.Karoubi.fstBiprodFactor_not_iso_ambient`); and the
   `ℤ`-graded line category `PaperLib.CategoryTheory.GradedLine R q` with braiding `q ^ (m * n)` is
   symmetric at `q = 1` (`PaperLib.CategoryTheory.GradedLine.instSymmetricCategoryOne`) while at
   `q = 2 ∈ ℚˣ` its Karoubi envelope is braided yet not symmetric
   (`PaperLib.CategoryTheory.GradedLine.not_braiding_symm_karoubi_two`).

## Main definitions

- `PaperLib.CategoryTheory.Idempotents.Karoubi.braidingIso`: cut-down braiding isomorphism on
  `Karoubi C`.
- `PaperLib.CategoryTheory.Idempotents.Karoubi.instBraidedCategory`: braided monoidal structure on
  `Karoubi C`.
- `PaperLib.CategoryTheory.Idempotents.toKaroubiBraided`: braided strong monoidal structure on
  `toKaroubi C`.
- `PaperLib.CategoryTheory.Idempotents.Karoubi.instSymmetricCategory`: symmetric monoidal structure
  on `Karoubi C`.
- `PaperLib.CategoryTheory.Idempotents.Karoubi.symmetricCategoryOfKaroubi`: reflection of symmetry
  from `Karoubi C` to `C`.
- `PaperLib.CategoryTheory.Idempotents.Karoubi.instMonoidalLinear`: monoidal `R`-linear structure
  on `Karoubi C`.
- `PaperLib.CategoryTheory.Idempotents.Karoubi.instHasBinaryBiproductsOfFinite`,
  `PaperLib.CategoryTheory.Idempotents.Karoubi.instHasZeroObjectOfFinite`: scoped binary biproduct
  and zero-object instances on `Karoubi C`.
- `PaperLib.CategoryTheory.Idempotents.Karoubi.pivotalCompIso`,
  `PaperLib.CategoryTheory.Idempotents.Karoubi.pivotalNatIso`,
  `PaperLib.CategoryTheory.Idempotents.Karoubi.instPivotalCategory`,
  `PaperLib.CategoryTheory.Idempotents.instIsPivotalToKaroubi`,
  `PaperLib.CategoryTheory.Idempotents.Karoubi.instSphericalCategory`: pivotal and spherical
  structures on `Karoubi C` and `toKaroubi C`.
- `PaperLib.CategoryTheory.Idempotents.Karoubi.fstBiprodFactor`: rank-`1` formal direct factor in
  `Karoubi (FGModuleCat.{0} ℚ)`.
- `PaperLib.CategoryTheory.GradedLine`: `ℤ`-graded scalar-braided line category over a commutative
  ring `R` with braiding parameter `q : Rˣ`.

## Main results

- `PaperLib.CategoryTheory.Idempotents.Karoubi.braiding_swap_eq_id_karoubi_iff`: `Karoubi C` has an
  involutive braiding if and only if `C` does.
- `PaperLib.CategoryTheory.Idempotents.Karoubi.drinfeldIso_hom_f`,
  `PaperLib.CategoryTheory.Idempotents.Karoubi.drinfeldIso_inv_f`: underlying morphisms of the
  Drinfeld isomorphism on `Karoubi C`.
- `PaperLib.CategoryTheory.Idempotents.Karoubi.instPivotalCategory_eq_symmetricPivotalCategory`:
  coherence between the transferred pivotal structure and `TauCeti.symmetricPivotalCategory`.
- `PaperLib.CategoryTheory.Idempotents.Karoubi.rightTrace_f`,
  `PaperLib.CategoryTheory.Idempotents.Karoubi.leftTrace_f`,
  `PaperLib.CategoryTheory.Idempotents.Karoubi.rightDim_f`,
  `PaperLib.CategoryTheory.Idempotents.Karoubi.leftDim_f`,
  `PaperLib.CategoryTheory.Idempotents.Karoubi.trace_f`,
  `PaperLib.CategoryTheory.Idempotents.Karoubi.quantumDim_f`,
  `PaperLib.CategoryTheory.Idempotents.Karoubi.quantumDim_orthogonal_add_f`,
  `PaperLib.CategoryTheory.Idempotents.Karoubi.trace_f_of_symmetric`,
  `PaperLib.CategoryTheory.Idempotents.Karoubi.quantumDim_f_of_symmetric`: trace and quantum
  dimension formulas for formal direct factors in `Karoubi C`.
- `PaperLib.CategoryTheory.Idempotents.Karoubi.quantumDim_fstBiprodFactor_f`,
  `PaperLib.CategoryTheory.Idempotents.Karoubi.fstBiprodFactor_not_iso_ambient`: separation witness
  for proper projector summands in `Karoubi (FGModuleCat.{0} ℚ)`.
- `PaperLib.CategoryTheory.GradedLine.braiding_karoubi_symm_iff_sq_eq_one`,
  `PaperLib.CategoryTheory.GradedLine.not_braiding_symm_karoubi_two`: separation witness between
  braided and symmetric Karoubi envelopes.

## References

- A. J. Scholl, *Classical motives*, in *Motives (Seattle, WA, 1991), Part 1*, Proceedings of
  Symposia in Pure Mathematics, American Mathematical Society, 1994,
  DOI: `10.1090/pspum/055.1/1265529`.
- Yu. I. Manin, *Correspondences, motifs and monoidal transformations*, Mathematics of the
  USSR-Sbornik **6** (1968), no. 4, 439–470, DOI: `10.1070/sm1968v006n04abeh001070`.
- J. P. Murre, J. Nagel, and C. A. M. Peters, *Lectures on the Theory of Pure Motives*, University
  Lecture Series, American Mathematical Society, 2013, DOI: `10.1090/ulect/061`.
- R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Colloquium Publications, American Mathematical Society, 2008, DOI: `10.1090/coll/056`.

## Tags

Karoubi envelope, idempotent completion, braided monoidal category, symmetric monoidal category,
monoidal linear category, pivotal category, spherical category, categorical trace, quantum
dimension, Chow motives
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory CategoryTheory.ExactPairing
  CategoryTheory.Idempotents CategoryTheory.Functor.LaxMonoidal
  CategoryTheory.Functor.OplaxMonoidal TauCeti

namespace PaperLib.CategoryTheory.Idempotents

open _root_.CategoryTheory.Idempotents.Karoubi

universe w v u

/-! ### 1. Cut-down braiding and braided monoidal structure on `Karoubi C` -/

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace Karoubi

/-- Sliding the tensor idempotent `P.p ⊗ₘ Q.p` across `(β_ P.X Q.X).hom` swaps the factors. -/
theorem braiding_slide_hom (P Q : Karoubi C) :
    (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom = (β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p) :=
  braiding_naturality P.p Q.p

/-- Sliding `Q.p ⊗ₘ P.p` across `(β_ P.X Q.X).inv` restores `P.p ⊗ₘ Q.p`. -/
theorem braiding_slide_inv (P Q : Karoubi C) :
    (Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv = (β_ P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p) :=
  braiding_inv_naturality Q.p P.p

/-- The cut-down braiding isomorphism `P ⊗ Q ≅ Q ⊗ P` on formal direct factors in `Karoubi C`,
with underlying morphisms `(β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p)` and
`(β_ P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p)`. -/
@[expose]
def braidingIso (P Q : Karoubi C) : P ⊗ Q ≅ Q ⊗ P where
  hom := ⟨(β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p), by simp⟩
  inv := ⟨(β_ P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p), by simp⟩
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-- Defining formula for `Karoubi.braidingIso`. -/
theorem braidingIso_def (P Q : Karoubi C) :
    braidingIso P Q =
      { hom := ⟨(β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p), by simp⟩
        inv := ⟨(β_ P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p), by simp⟩
        hom_inv_id := by ext; simp
        inv_hom_id := by ext; simp } := rfl

/-- Underlying morphism of `(Karoubi.braidingIso P Q).hom`. -/
@[simp, grind =] theorem braidingIso_hom_f (P Q : Karoubi C) :
    (braidingIso P Q).hom.f = (β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p) := rfl

/-- Underlying morphism of `(Karoubi.braidingIso P Q).inv`. -/
@[simp, grind =] theorem braidingIso_inv_f (P Q : Karoubi C) :
    (braidingIso P Q).inv.f = (β_ P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p) := rfl

/-- Pre-composed formula `(P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom` for `Karoubi.braidingIso`. -/
theorem braidingIso_hom_f_eq_comp (P Q : Karoubi C) :
    (braidingIso P Q).hom.f = (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom :=
  (braiding_slide_hom P Q).symm

/-- Pre-composed formula `(Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv` for `(Karoubi.braidingIso P Q).inv`. -/
theorem braidingIso_inv_f_eq_comp (P Q : Karoubi C) :
    (braidingIso P Q).inv.f = (Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv :=
  (braiding_slide_inv P Q).symm

/-- The idempotent completion `Karoubi C` of a braided monoidal category `C` is braided monoidal,
with braiding `Karoubi.braidingIso`. -/
scoped instance instBraidedCategory : BraidedCategory (Karoubi C) where
  braiding := braidingIso
  braiding_naturality_right _ {_ _} _ := by ext; simp
  braiding_naturality_left _ _ := by ext; simp
  hexagon_forward P Q R := by
    ext; dsimp
    have hslide : (Q.p ⊗ₘ P.p ⊗ₘ R.p) ≫ Q.X ◁ (β_ P.X R.X).hom =
        Q.X ◁ (β_ P.X R.X).hom ≫ (Q.p ⊗ₘ R.p ⊗ₘ P.p) := by
      calc (Q.p ⊗ₘ P.p ⊗ₘ R.p) ≫ Q.X ◁ (β_ P.X R.X).hom
          = (Q.p ⊗ₘ P.p ⊗ₘ R.p) ≫ (𝟙 Q.X ⊗ₘ (β_ P.X R.X).hom) := by rw [id_tensorHom]
        _ = (𝟙 Q.X ⊗ₘ (β_ P.X R.X).hom) ≫ (Q.p ⊗ₘ R.p ⊗ₘ P.p) := by
            rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
              Category.id_comp, braiding_naturality]
        _ = Q.X ◁ (β_ P.X R.X).hom ≫ (Q.p ⊗ₘ R.p ⊗ₘ P.p) := by rw [id_tensorHom]
    simp only [Category.assoc, tensorHom_comp_tensorHom, idem,
      associator_naturality_assoc, braiding_naturality_assoc]
    rw [← whiskerRight_comp_tensorHom, Category.assoc, associator_naturality_assoc,
      ← whiskerLeft_comp_tensorHom, reassoc_of% hslide]
    simp only [tensorHom_comp_tensorHom, idem, hexagon_forward_assoc]
  hexagon_reverse P Q R := by
    ext; dsimp
    have hslide : ((P.p ⊗ₘ R.p) ⊗ₘ Q.p) ≫ (β_ P.X R.X).hom ▷ Q.X =
        (β_ P.X R.X).hom ▷ Q.X ≫ ((R.p ⊗ₘ P.p) ⊗ₘ Q.p) := by
      calc ((P.p ⊗ₘ R.p) ⊗ₘ Q.p) ≫ (β_ P.X R.X).hom ▷ Q.X
          = ((P.p ⊗ₘ R.p) ⊗ₘ Q.p) ≫ ((β_ P.X R.X).hom ⊗ₘ 𝟙 Q.X) := by rw [tensorHom_id]
        _ = ((β_ P.X R.X).hom ⊗ₘ 𝟙 Q.X) ≫ ((R.p ⊗ₘ P.p) ⊗ₘ Q.p) := by
            rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
              Category.id_comp, braiding_naturality]
        _ = (β_ P.X R.X).hom ▷ Q.X ≫ ((R.p ⊗ₘ P.p) ⊗ₘ Q.p) := by rw [tensorHom_id]
    simp only [Category.assoc, tensorHom_comp_tensorHom, idem,
      associator_inv_naturality_assoc, braiding_naturality_assoc]
    rw [← whiskerLeft_comp_tensorHom, Category.assoc, associator_inv_naturality_assoc,
      ← whiskerRight_comp_tensorHom, reassoc_of% hslide]
    simp only [tensorHom_comp_tensorHom, idem, hexagon_reverse_assoc]

/-- Underlying morphism of `(β_ P Q).hom` in `Karoubi C`. -/
@[simp, grind =] theorem braiding_hom_f (P Q : Karoubi C) :
    (β_ P Q).hom.f = (β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p) := rfl

/-- Underlying morphism of `(β_ P Q).inv` in `Karoubi C`. -/
@[simp, grind =] theorem braiding_inv_f (P Q : Karoubi C) :
    (β_ P Q).inv.f = (β_ P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p) := rfl

/-- Pre-composed form of `(β_ P Q).hom.f`. -/
theorem braiding_hom_f_eq_comp (P Q : Karoubi C) :
    (β_ P Q).hom.f = (P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom := (braiding_slide_hom P Q).symm

/-- Pre-composed form of `(β_ P Q).inv.f`. -/
theorem braiding_inv_f_eq_comp (P Q : Karoubi C) :
    (β_ P Q).inv.f = (Q.p ⊗ₘ P.p) ≫ (β_ P.X Q.X).inv := (braiding_slide_inv P Q).symm

end Karoubi

open scoped Karoubi in
/-- The canonical embedding `toKaroubi C : C ⥤ Karoubi C` of a braided monoidal category into its
idempotent completion is a braided strong monoidal functor. -/
scoped instance toKaroubiBraided : (toKaroubi C).Braided where
  braided X Y := by ext; simp

/-! ### 2. Symmetric monoidal permanence and reflection -/

namespace Karoubi

/-- If the cut-down braiding on `Karoubi C` is involutive, then the braiding on `C` is symmetric. -/
@[expose, instance_reducible]
def symmetricCategoryOfKaroubi
    (hSym : ∀ P Q : Karoubi C, (β_ P Q).hom ≫ (β_ Q P).hom = 𝟙 (P ⊗ Q)) :
    SymmetricCategory C where
  symmetry X Y := by
    simpa using congrArg Hom.f (hSym ((toKaroubi C).obj X) ((toKaroubi C).obj Y))

/-- The cut-down braiding on `Karoubi C` satisfies `(β_ P Q).hom ≫ (β_ Q P).hom = 𝟙 (P ⊗ Q)` for
all formal direct factors `P, Q` if and only if `(β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)` for all
`X, Y : C`. -/
theorem braiding_swap_eq_id_karoubi_iff :
    (∀ P Q : Karoubi C, (β_ P Q).hom ≫ (β_ Q P).hom = 𝟙 (P ⊗ Q)) ↔
      ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) where
  mp h X Y := (symmetricCategoryOfKaroubi h).symmetry X Y
  mpr h P Q := by
    ext
    simp only [comp_f, braiding_hom_f, id_f, tensorObj_p, Category.assoc,
      braiding_naturality_assoc, tensorHom_comp_tensorHom, idem]
    rw [reassoc_of% (h P.X Q.X)]

end Karoubi

end Braided

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

namespace Karoubi

/-- The idempotent completion `Karoubi C` of a symmetric monoidal category `C` is symmetric. -/
scoped instance instSymmetricCategory : SymmetricCategory (Karoubi C) where
  symmetry P Q := by ext; simp

end Karoubi

end Symmetric

/-! ### 3. Monoidal `R`-linearity on `Karoubi C` -/

section MonoidalLinear

variable {R : Type w} [Semiring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]

namespace Karoubi

/-- If `C` is monoidal `R`-linear over a semiring `R`, then so is `Karoubi C`. -/
scoped instance instMonoidalLinear : MonoidalLinear R (Karoubi C) where
  whiskerLeft_smul P {_ _} r f := by ext; simp
  smul_whiskerRight r {_ _} f P := by ext; simp

end Karoubi

end MonoidalLinear

section Biproducts

namespace Karoubi

/-- If a preadditive category `D` has finite biproducts, then `Karoubi D` has binary biproducts. -/
scoped instance instHasBinaryBiproductsOfFinite {D : Type*} [Category* D] [Preadditive D]
    [HasFiniteBiproducts D] : HasBinaryBiproducts (Karoubi D) :=
  hasBinaryBiproducts_of_finite_biproducts (Karoubi D)

/-- If a preadditive category `D` has finite biproducts, then `Karoubi D` has a zero object. -/
scoped instance instHasZeroObjectOfFinite {D : Type*} [Category* D] [Preadditive D]
    [HasFiniteBiproducts D] : HasZeroObject (Karoubi D) :=
  ⟨⨁ (Fin.elim0 : Fin 0 → Karoubi D),
    ⟨fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ biproduct.hom_ext' _ _ fun i ↦ i.elim0⟩⟩,
     fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ biproduct.hom_ext _ _ fun i ↦ i.elim0⟩⟩⟩⟩

end Karoubi

end Biproducts

/-! ### 4. Pivotal and spherical structures, Drinfeld compatibility, and projector traces -/

section RigidHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

private lemma tensor_evaluation_explicit {D : Type*} [Category* D] [MonoidalCategory D]
    (X₁ X₂ Y₁ Y₂ : D) [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) =
      (α_ (Y₂ ⊗ Y₁) X₁ X₂).inv ≫ (α_ Y₂ Y₁ X₁).hom ▷ X₂ ≫
        (Y₂ ◁ ε_ X₁ Y₁) ▷ X₂ ≫ (ρ_ Y₂).hom ▷ X₂ ≫ ε_ X₂ Y₂ := by
  rw [ExactPairing.tensor_evaluation]; monoidal

/-- `((toKaroubi C).mapRightDualIso X).hom` has identity underlying morphism in `C`. -/
@[simp, grind =]
theorem toKaroubi_mapRightDualIso_hom_f (X : C) :
    ((toKaroubi C).mapRightDualIso X).hom.f = 𝟙 (Xᘁ) := by
  apply rightHom_ext (X := X) (Y := Xᘁ)
  simpa using congrArg Karoubi.Hom.f ((toKaroubi C).mapRightDualIso_hom_whiskerRight_evaluation X)

/-- `((toKaroubi C).mapRightDualIso X).inv` has identity underlying morphism in `C`. -/
@[simp, grind =]
theorem toKaroubi_mapRightDualIso_inv_f (X : C) :
    ((toKaroubi C).mapRightDualIso X).inv.f = 𝟙 (Xᘁ) := by
  have h := congrArg Karoubi.Hom.f (((toKaroubi C).mapRightDualIso X).hom_inv_id)
  calc ((toKaroubi C).mapRightDualIso X).inv.f
      = 𝟙 (Xᘁ) ≫ ((toKaroubi C).mapRightDualIso X).inv.f := (Category.id_comp _).symm
    _ = (((toKaroubi C).mapRightDualIso X).hom ≫ ((toKaroubi C).mapRightDualIso X).inv).f := by
        rw [Karoubi.comp_f, toKaroubi_mapRightDualIso_hom_f]
    _ = 𝟙 (Xᘁ) := by rw [h]; rfl

/-- `((toKaroubi C).mapDoubleRightDualIso X).hom` has identity underlying morphism in `C`. -/
@[simp, grind =]
theorem toKaroubi_mapDoubleRightDualIso_hom_f (X : C) :
    ((toKaroubi C).mapDoubleRightDualIso X).hom.f = 𝟙 ((Xᘁ : C)ᘁ : C) := by
  simp [Functor.mapDoubleRightDualIso_hom]

/-- `((toKaroubi C).mapDoubleRightDualIso X).inv` has identity underlying morphism in `C`. -/
@[simp, grind =]
theorem toKaroubi_mapDoubleRightDualIso_inv_f (X : C) :
    ((toKaroubi C).mapDoubleRightDualIso X).inv.f = 𝟙 ((Xᘁ : C)ᘁ : C) := by
  simp [Functor.mapDoubleRightDualIso_inv]

namespace Karoubi

/-- On `Karoubi C`, `(rightDualTensorIso P Q).hom` is `(rightDualTensorIso P.X Q.X).hom` cut down
by `Q.pᘁ ⊗ₘ P.pᘁ`. -/
@[simp, grind =]
theorem rightDualTensorIso_hom_f (P Q : Karoubi C) :
    (rightDualTensorIso P Q).hom.f = (rightDualTensorIso P.X Q.X).hom ≫ (Q.pᘁ ⊗ₘ P.pᘁ) := by
  have h0 (X Y : C) :
      (rightDualTensorIso ((toKaroubi C).obj X) ((toKaroubi C).obj Y)).hom.f =
        (rightDualTensorIso X Y).hom := by
    let φ : (((toKaroubi C).obj X ⊗ (toKaroubi C).obj Y)ᘁ) ⟶
        ((toKaroubi C).obj Y)ᘁ ⊗ ((toKaroubi C).obj X)ᘁ := ⟨(rightDualTensorIso X Y).hom, by simp⟩
    suffices h : (rightDualTensorIso ((toKaroubi C).obj X) ((toKaroubi C).obj Y)).hom = φ from
      congrArg Hom.f h
    apply rightHom_ext (X := (toKaroubi C).obj X ⊗ (toKaroubi C).obj Y)
      (Y := ((toKaroubi C).obj Y)ᘁ ⊗ ((toKaroubi C).obj X)ᘁ)
    rw [rightDualTensorIso_hom_whiskerRight_evaluation, tensor_evaluation_explicit]
    have hev := rightDualTensorIso_hom_whiskerRight_evaluation X Y
    rw [tensor_evaluation_explicit] at hev
    ext; simpa [φ] using hev.symm
  have hnat := congrArg Hom.f (rightDualTensorIso_hom_naturality (decompId_p P) (decompId_p Q))
  have h0' : (rightDualTensorIso (P.X : Karoubi C) (Q.X : Karoubi C)).hom.f =
      (rightDualTensorIso P.X Q.X).hom := h0 P.X Q.X
  have hcomp : (rightDualTensorIso P Q).hom.f ≫ (Q.pᘁ ⊗ₘ P.pᘁ) =
      (rightDualTensorIso P Q).hom.f := comp_p (rightDualTensorIso P Q).hom
  simp only [comp_f, tensorHom_f, rightAdjointMate_f, decompId_p_f, h0'] at hnat
  rw [← hcomp, ← hnat, rightDualTensorIso_hom_naturality]

/-- On `Karoubi C`, `(rightDualTensorIso P Q).inv` has underlying morphism
`(Q.pᘁ ⊗ₘ P.pᘁ) ≫ (rightDualTensorIso P.X Q.X).inv`. -/
@[simp, grind =]
theorem rightDualTensorIso_inv_f (P Q : Karoubi C) :
    (rightDualTensorIso P Q).inv.f = (Q.pᘁ ⊗ₘ P.pᘁ) ≫ (rightDualTensorIso P.X Q.X).inv := by
  have hid := congrArg Hom.f ((rightDualTensorIso P Q).inv_hom_id)
  simp only [comp_f, rightDualTensorIso_hom_f, id_f, tensorObj_p, rightDual_p] at hid
  calc (rightDualTensorIso P Q).inv.f
      = (rightDualTensorIso P Q).inv.f ≫ ((P ⊗ Q)ᘁ).p := (comp_p _).symm
    _ = (rightDualTensorIso P Q).inv.f ≫ (P.p ⊗ₘ Q.p)ᘁ ≫
          (rightDualTensorIso P.X Q.X).hom ≫ (rightDualTensorIso P.X Q.X).inv := by simp
    _ = ((rightDualTensorIso P Q).inv.f ≫ (rightDualTensorIso P.X Q.X).hom ≫ (Q.pᘁ ⊗ₘ P.pᘁ)) ≫
          (rightDualTensorIso P.X Q.X).inv := by
          rw [rightDualTensorIso_hom_naturality_assoc]; simp only [Category.assoc]
    _ = (Q.pᘁ ⊗ₘ P.pᘁ) ≫ (rightDualTensorIso P.X Q.X).inv := by rw [hid]

/-- The tensor comparison of `doubleRightDualFunctor (Karoubi C)` is that of `C` precomposed with
`P.pᘁᘁ ⊗ₘ Q.pᘁᘁ`. -/
theorem doubleRightDualFunctor_μ_f (P Q : Karoubi C) :
    (μ (doubleRightDualFunctor (Karoubi C)) P Q).f =
      (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) ≫ μ (doubleRightDualFunctor C) P.X Q.X := by
  refine (congrArg Hom.f (doubleRightDualFunctor_μ (Karoubi C) P Q)).trans ?_
  rw [doubleRightDualFunctor_μ, comp_f, rightAdjointMate_f,
    rightDualTensorIso_inv_f, rightDualTensorIso_hom_f]
  dsimp only [rightDual_X, rightDual_p]
  have hmate : ((rightDualTensorIso P.X Q.X).hom ≫ (Q.pᘁ ⊗ₘ P.pᘁ))ᘁ =
      (Q.pᘁ ⊗ₘ P.pᘁ)ᘁ ≫ ((rightDualTensorIso P.X Q.X).hom)ᘁ := comp_rightAdjointMate
  have hnat : (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv ≫ (Q.pᘁ ⊗ₘ P.pᘁ)ᘁ =
      (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) ≫ (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv := by
    rw [Iso.inv_comp_eq, ← rightDualTensorIso_hom_naturality_assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hidem : (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) ≫ (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) = P.pᘁᘁ ⊗ₘ Q.pᘁᘁ := by
    rw [tensorHom_comp_tensorHom, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
      ← comp_rightAdjointMate, ← comp_rightAdjointMate, P.idem, Q.idem]
  calc ((P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) ≫ (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv) ≫
        ((rightDualTensorIso P.X Q.X).hom ≫ (Q.pᘁ ⊗ₘ P.pᘁ))ᘁ
      = (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) ≫ ((rightDualTensorIso Q.Xᘁ P.Xᘁ).inv ≫ (Q.pᘁ ⊗ₘ P.pᘁ)ᘁ) ≫
          ((rightDualTensorIso P.X Q.X).hom)ᘁ := by rw [hmate, Category.assoc, Category.assoc]
    _ = ((P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) ≫ (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ)) ≫ (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv ≫
          ((rightDualTensorIso P.X Q.X).hom)ᘁ := by rw [hnat, Category.assoc, Category.assoc]
    _ = (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) ≫ (rightDualTensorIso Q.Xᘁ P.Xᘁ).inv ≫
          ((rightDualTensorIso P.X Q.X).hom)ᘁ := by rw [hidem]

/-- The unit comparison of `doubleRightDualFunctor (Karoubi C)` has underlying morphism equal to
`ε (doubleRightDualFunctor C)`. -/
theorem doubleRightDualFunctor_ε_f :
    (ε (doubleRightDualFunctor (Karoubi C))).f = ε (doubleRightDualFunctor C) := by
  let uK := rightDualIso (RightRigidCategory.rightDual (𝟙_ (Karoubi C))).exact exactPairingUnit
  let uC := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  have hu_hom : uK.hom.f = uC.hom := by
    apply @rightHom_ext C _ _ (𝟙_ C) (𝟙_ C) _ exactPairingUnit
    have hevK := congrArg Hom.f (rightDualIso_hom_whiskerRight_evaluation
      (RightRigidCategory.rightDual (𝟙_ (Karoubi C))).exact exactPairingUnit)
    have hevC := rightDualIso_hom_whiskerRight_evaluation
      (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
    rw [TauCeti.ExactPairing.unit_evaluation] at hevK hevC
    simpa [uK, uC, TauCeti.ExactPairing.unit_evaluation, ← hevC] using hevK
  have hu_inv : uK.inv.f = uC.inv := by
    have hid := congrArg Hom.f uK.hom_inv_id
    simp only [comp_f, hu_hom, id_f, rightDual_p, tensorUnit_p] at hid
    exact (uC.inv_ext (by simpa using hid)).symm
  refine (congrArg Hom.f (doubleRightDualFunctor_ε_eq_rightAdjointMate (Karoubi C))).trans ?_
  rw [doubleRightDualFunctor_ε_eq_rightAdjointMate, comp_f, hu_inv]
  congr 1
  exact (@rightAdjointMate_f C _ _
    (@HasRightDual.rightDual (Karoubi C) _ _ _ (RightRigidCategory.rightDual (𝟙_ (Karoubi C))))
    (𝟙_ (Karoubi C)) (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual (𝟙_ C))
    uK.hom).trans (congrArg _ hu_hom)

/-- In a braided rigid category `C`, `(drinfeldIso P).hom` in `Karoubi C` has underlying morphism
`(drinfeldIso P.X).hom ≫ P.pᘁᘁ`. -/
@[simp, grind =]
theorem drinfeldIso_hom_f [BraidedCategory C] (P : Karoubi C) :
    (drinfeldIso P).hom.f = (drinfeldIso P.X).hom ≫ P.pᘁᘁ := by
  have h0 (X : C) : (drinfeldIso ((toKaroubi C).obj X)).hom.f = (drinfeldIso X).hom := by
    simpa using (congrArg Hom.f
      ((toKaroubi C).map_drinfeldIso_hom_comp_mapDoubleRightDualIso_hom X)).symm
  have hnat := congrArg Hom.f (drinfeldIso_hom_naturality (decompId_p P))
  have h0' : (drinfeldIso (P.X : Karoubi C)).hom.f = (drinfeldIso P.X).hom := h0 P.X
  simp only [comp_f, decompId_p_f, h0', rightAdjointMate_f] at hnat
  exact (p_comp (drinfeldIso P).hom).symm.trans hnat

/-- In a braided rigid category `C`, `(drinfeldIso P).inv` in `Karoubi C` has underlying morphism
`(drinfeldIso P.X).inv ≫ P.p`. -/
@[simp, grind =]
theorem drinfeldIso_inv_f [BraidedCategory C] (P : Karoubi C) :
    (drinfeldIso P).inv.f = (drinfeldIso P.X).inv ≫ P.p := by
  have hid := congrArg Hom.f (drinfeldIso P).inv_hom_id
  simp only [comp_f, drinfeldIso_hom_f, id_f, rightDual_p] at hid
  calc (drinfeldIso P).inv.f
      = (drinfeldIso P).inv.f ≫ P.p := (comp_p _).symm
    _ = (drinfeldIso P).inv.f ≫ (drinfeldIso P.X).hom ≫ (drinfeldIso P.X).inv ≫ P.p := by simp
    _ = ((drinfeldIso P).inv.f ≫ (drinfeldIso P.X).hom ≫ P.pᘁᘁ) ≫ (drinfeldIso P.X).inv := by
          rw [← drinfeldIso_inv_naturality P.p]; simp only [Category.assoc]
    _ = P.pᘁᘁ ≫ (drinfeldIso P.X).inv := by rw [hid]
    _ = (drinfeldIso P.X).inv ≫ P.p := drinfeldIso_inv_naturality P.p

end Karoubi

end RigidHelpers

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

namespace Karoubi

/-- The cut-down pivotal component isomorphism `P ≅ Pᘁᘁ` on `P : Karoubi C`, with forward morphism
`(pivotalIsoApp P.X).hom ≫ P.pᘁᘁ` and inverse `(pivotalIsoApp P.X).inv ≫ P.p`. -/
@[expose]
noncomputable def pivotalCompIso (P : Karoubi C) :
    P ≅ ((Pᘁ : Karoubi C)ᘁ : Karoubi C) where
  hom := ⟨(pivotalIsoApp P.X).hom ≫ P.pᘁᘁ, by
    dsimp
    have h1 := pivotalIsoApp_hom_naturality P.p
    have h2 : P.pᘁᘁ ≫ P.pᘁᘁ = P.pᘁᘁ := by
      rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, P.idem]
    rw [← Category.assoc, reassoc_of% h1, Category.assoc, h2, h2]⟩
  inv := ⟨(pivotalIsoApp P.X).inv ≫ P.p, by
    dsimp
    have h1 := pivotalIsoApp_inv_naturality P.p
    rw [← Category.assoc, reassoc_of% h1, Category.assoc, P.idem, P.idem]⟩
  hom_inv_id := by
    ext; dsimp
    rw [Category.assoc, pivotalIsoApp_inv_naturality_assoc, Iso.hom_inv_id_assoc, P.idem]
  inv_hom_id := by
    ext; dsimp
    have h2 : P.pᘁᘁ ≫ P.pᘁᘁ = P.pᘁᘁ := by
      rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, P.idem]
    rw [Category.assoc, pivotalIsoApp_hom_naturality_assoc, Iso.inv_hom_id_assoc, h2]

/-- Underlying morphism of `(Karoubi.pivotalCompIso P).hom`. -/
@[simp, grind =] theorem pivotalCompIso_hom_f (P : Karoubi C) :
    (pivotalCompIso P).hom.f = (pivotalIsoApp P.X).hom ≫ P.pᘁᘁ := rfl

/-- Underlying morphism of `(Karoubi.pivotalCompIso P).inv`. -/
@[simp, grind =] theorem pivotalCompIso_inv_f (P : Karoubi C) :
    (pivotalCompIso P).inv.f = (pivotalIsoApp P.X).inv ≫ P.p := rfl

/-- Pre-composed form `P.p ≫ (pivotalIsoApp P.X).hom` of the cut-down pivotal component. -/
theorem pivotalCompIso_hom_f_eq_comp (P : Karoubi C) :
    (pivotalCompIso P).hom.f = P.p ≫ (pivotalIsoApp P.X).hom :=
  (pivotalIsoApp_hom_naturality P.p).symm

/-- Pre-composed form `P.pᘁᘁ ≫ (pivotalIsoApp P.X).inv` of the inverse cut-down component. -/
theorem pivotalCompIso_inv_f_eq_comp (P : Karoubi C) :
    (pivotalCompIso P).inv.f = P.pᘁᘁ ≫ (pivotalIsoApp P.X).inv :=
  (pivotalIsoApp_inv_naturality P.p).symm

/-- The cut-down pivotal components assemble into a natural isomorphism
`𝟭 (Karoubi C) ≅ doubleRightDualFunctor (Karoubi C)`. -/
@[expose]
noncomputable def pivotalNatIso :
    𝟭 (Karoubi C) ≅ doubleRightDualFunctor (Karoubi C) :=
  NatIso.ofComponents pivotalCompIso fun {P Q} f ↦ by
    ext
    change f.f ≫ (pivotalIsoApp Q.X).hom ≫ Q.pᘁᘁ = ((pivotalIsoApp P.X).hom ≫ P.pᘁᘁ) ≫ (fᘁᘁ).f
    rw [rightAdjointMate_f, rightAdjointMate_f,
      ← pivotalIsoApp_hom_naturality Q.p, ← Category.assoc, comp_p,
      pivotalIsoApp_hom_naturality, Category.assoc, ← comp_rightAdjointMate,
      ← comp_rightAdjointMate, p_comp]

/-- Component of `(Karoubi.pivotalNatIso).hom` at `P`. -/
@[simp, grind =] theorem pivotalNatIso_hom_app (P : Karoubi C) :
    (pivotalNatIso (C := C)).hom.app P = (pivotalCompIso P).hom := rfl

/-- Component of `(Karoubi.pivotalNatIso).inv` at `P`. -/
@[simp, grind =] theorem pivotalNatIso_inv_app (P : Karoubi C) :
    (pivotalNatIso (C := C)).inv.app P = (pivotalCompIso P).inv := rfl

/-- `Karoubi.pivotalNatIso` is a monoidal natural transformation. -/
instance instIsMonoidalPivotalNatIso :
    NatTrans.IsMonoidal (pivotalNatIso (C := C)).hom where
  unit := by
    ext
    rw [comp_f, doubleRightDualFunctor_ε_f]
    let e1 := RightRigidCategory.rightDual (𝟙_ C)
    let e2 := RightRigidCategory.rightDual (@HasRightDual.rightDual C _ _ _ e1)
    change 𝟙 (𝟙_ C) ≫ ((pivotalIsoApp (𝟙_ C)).hom ≫
      @rightAdjointMate C _ _ _ _ e2 e2 (@rightAdjointMate C _ _ _ _ e1 e1 (𝟙 (𝟙_ C)))) =
      ε (doubleRightDualFunctor C)
    rw [@rightAdjointMate_id C _ _ _ e1, @rightAdjointMate_id C _ _ _ e2,
      Category.comp_id, Category.id_comp, pivotalIsoApp_unit_hom]
  tensor P Q := by
    ext
    rw [comp_f, comp_f, doubleRightDualFunctor_μ_f]
    have h1 : (P.p ⊗ₘ Q.p) ≫ (pivotalIsoApp (P.X ⊗ Q.X)).hom ≫ (P.p ⊗ₘ Q.p)ᘁᘁ =
        (P.p ⊗ₘ Q.p) ≫ (pivotalIsoApp (P.X ⊗ Q.X)).hom := by
      rw [← pivotalIsoApp_hom_naturality (P.p ⊗ₘ Q.p),
        ← Category.assoc, tensorHom_comp_tensorHom, P.idem, Q.idem]
    have h2 : (((pivotalIsoApp P.X).hom ≫ P.pᘁᘁ) ⊗ₘ ((pivotalIsoApp Q.X).hom ≫ Q.pᘁᘁ)) ≫
        (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) =
        (P.p ⊗ₘ Q.p) ≫ ((pivotalIsoApp P.X).hom ⊗ₘ (pivotalIsoApp Q.X).hom) := by
      rw [tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
        ← comp_rightAdjointMate, ← comp_rightAdjointMate,
        ← comp_rightAdjointMate, ← comp_rightAdjointMate, P.idem, Q.idem,
        ← pivotalIsoApp_hom_naturality, ← pivotalIsoApp_hom_naturality,
        tensorHom_comp_tensorHom]
    have h3 : (P.p ⊗ₘ Q.p) ≫ (pivotalIsoApp (P.X ⊗ Q.X)).hom =
        (((pivotalIsoApp P.X).hom ≫ P.pᘁᘁ) ⊗ₘ ((pivotalIsoApp Q.X).hom ≫ Q.pᘁᘁ)) ≫
          (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) ≫ μ (doubleRightDualFunctor C) P.X Q.X :=
      (congrArg ((P.p ⊗ₘ Q.p) ≫ ·) (pivotalIsoApp_tensor_hom P.X Q.X)).trans <|
        (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ μ (doubleRightDualFunctor C) P.X Q.X) h2.symm).trans
            (Category.assoc _ _ _)
    exact h1.trans h3

/-- The idempotent completion `Karoubi C` of a pivotal rigid monoidal category `C` is pivotal.
Registered at low priority so that on symmetric rigid categories `TauCeti.symmetricPivotalCategory`
remains the preferred instance while agreeing propositionally by
`Karoubi.instPivotalCategory_eq_symmetricPivotalCategory`. -/
noncomputable scoped instance (priority := 100) instPivotalCategory :
    PivotalCategory (Karoubi C) where
  pivotalIso := pivotalNatIso

/-- Underlying morphism of `(pivotalIsoApp P).hom` in `Karoubi C`. -/
@[simp] theorem pivotalIsoApp_hom_f (P : Karoubi C) :
    (pivotalIsoApp P).hom.f = (pivotalIsoApp P.X).hom ≫ P.pᘁᘁ :=
  congrArg Hom.f (pivotalIso_hom_app P).symm

/-- Underlying morphism of `(pivotalIsoApp P).inv` in `Karoubi C`. -/
@[simp] theorem pivotalIsoApp_inv_f (P : Karoubi C) :
    (pivotalIsoApp P).inv.f = (pivotalIsoApp P.X).inv ≫ P.p :=
  congrArg Hom.f (pivotalIso_inv_app P).symm

/-- Pre-composed formula `P.p ≫ (pivotalIsoApp P.X).hom` for `(pivotalIsoApp P).hom.f`. -/
theorem pivotalIsoApp_hom_f_eq_comp (P : Karoubi C) :
    (pivotalIsoApp P).hom.f = P.p ≫ (pivotalIsoApp P.X).hom :=
  (pivotalIsoApp_hom_f P).trans (pivotalIsoApp_hom_naturality P.p).symm

/-- Pre-composed formula `P.pᘁᘁ ≫ (pivotalIsoApp P.X).inv` for `(pivotalIsoApp P).inv.f`. -/
theorem pivotalIsoApp_inv_f_eq_comp (P : Karoubi C) :
    (pivotalIsoApp P).inv.f = P.pᘁᘁ ≫ (pivotalIsoApp P.X).inv :=
  (pivotalIsoApp_inv_f P).trans (pivotalIsoApp_inv_naturality P.p).symm

end Karoubi

open scoped Karoubi in
/-- The canonical embedding `toKaroubi C : C ⥤ Karoubi C` of a pivotal rigid category into its
idempotent completion is a pivotal functor. -/
scoped instance (priority := 100) instIsPivotalToKaroubi : (toKaroubi C).IsPivotal :=
  Functor.IsPivotal.mk' fun X ↦ by ext; simp

namespace Karoubi

/-- The right categorical trace of `f : P ⟶ P` in `Karoubi C` has underlying scalar equal to
`rightTrace f.f` in `C`. -/
@[simp, grind =]
theorem rightTrace_f {P : Karoubi C} (f : P ⟶ P) :
    (rightTrace f).f = rightTrace f.f := by
  have hmap : decompId_p P ≫ f ≫ decompId_i P = (toKaroubi C).map f.f := by ext; simp
  have htr : rightTrace f = rightTrace ((toKaroubi C).map f.f) := by
    rw [← hmap, rightTrace_comm, Category.assoc, ← decompId, Category.comp_id]
  rw [htr, (toKaroubi C).rightTrace_map]
  simp

/-- The left categorical trace of `f : P ⟶ P` in `Karoubi C` has underlying scalar equal to
`leftTrace f.f` in `C`. -/
@[simp, grind =]
theorem leftTrace_f {P : Karoubi C} (f : P ⟶ P) :
    (leftTrace f).f = leftTrace f.f := by
  rw [← rightTrace_rightAdjointMate, rightTrace_f, rightAdjointMate_f, rightTrace_rightAdjointMate]

/-- The right pivotal dimension of `P = (X, p)` in `Karoubi C` has underlying scalar
`rightTrace P.p`. -/
@[simp, grind =]
theorem rightDim_f (P : Karoubi C) : (rightDim P).f = rightTrace P.p := by
  rw [← rightTrace_id, rightTrace_f, id_f]

/-- The left pivotal dimension of `P = (X, p)` in `Karoubi C` has underlying scalar
`leftTrace P.p`. -/
@[simp, grind =]
theorem leftDim_f (P : Karoubi C) : (leftDim P).f = leftTrace P.p := by
  rw [← leftTrace_id, leftTrace_f, id_f]

/-- If `C` is spherical, then `Karoubi C` is spherical. -/
scoped instance (priority := 100) instSphericalCategory [SphericalCategory C] :
    SphericalCategory (Karoubi C) where
  leftTrace_eq_rightTrace f := by
    ext; rw [leftTrace_f, rightTrace_f, SphericalCategory.leftTrace_eq_rightTrace]

/-- In a spherical category `C`, the categorical trace of `f : P ⟶ P` in `Karoubi C` has
underlying scalar `trace f.f` in `C`. -/
@[simp, grind =]
theorem trace_f [SphericalCategory C] {P : Karoubi C} (f : P ⟶ P) :
    (TauCeti.trace f).f = TauCeti.trace f.f := by
  rw [trace_eq_leftTrace, trace_eq_leftTrace, leftTrace_f]

/-- In a spherical category `C`, the quantum dimension of `P = (X, p)` in `Karoubi C` has
underlying scalar `trace P.p`, the categorical trace of its defining projector. -/
@[simp, grind =]
theorem quantumDim_f [SphericalCategory C] (P : Karoubi C) :
    (quantumDim P).f = TauCeti.trace P.p := by
  rw [← trace_id, trace_f, id_f]

/-- Additivity of quantum dimensions for orthogonal idempotent projectors: if `p₁, p₂ : X ⟶ X`
are mutually orthogonal idempotents in a preadditive monoidal spherical category `C`, then `p₁ + p₂`
is idempotent and `quantumDim ⟨X, p₁ + p₂⟩` is the sum of `quantumDim ⟨X, p₁⟩` and
`quantumDim ⟨X, p₂⟩`. -/
theorem quantumDim_orthogonal_add_f [SphericalCategory C] [Preadditive C] [MonoidalPreadditive C]
    {X : C} {p₁ p₂ : X ⟶ X} (hp₁ : p₁ ≫ p₁ = p₁) (hp₂ : p₂ ≫ p₂ = p₂)
    (h₁₂ : p₁ ≫ p₂ = 0) (h₂₁ : p₂ ≫ p₁ = 0) :
    have hidem : (p₁ + p₂) ≫ (p₁ + p₂) = p₁ + p₂ := by
      simp [Preadditive.add_comp, Preadditive.comp_add, hp₁, hp₂, h₁₂, h₂₁]
    (quantumDim (⟨X, p₁ + p₂, hidem⟩ : Karoubi C)).f =
      (quantumDim (⟨X, p₁, hp₁⟩ : Karoubi C)).f + (quantumDim (⟨X, p₂, hp₂⟩ : Karoubi C)).f := by
  simp only [quantumDim_f, trace_add]

end Karoubi

end Pivotal

section SymmetricPivotalCoherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- On a symmetric rigid category `C`, the pivotal structure transferred to `Karoubi C` from
`TauCeti.symmetricPivotalCategory` on `C` coincides with `TauCeti.symmetricPivotalCategory` on
`Karoubi C`. -/
theorem Karoubi.instPivotalCategory_eq_symmetricPivotalCategory [SymmetricCategory C] :
    (@Karoubi.instPivotalCategory C _ _ _ symmetricPivotalCategory) =
      symmetricPivotalCategory := by
  apply PivotalCategory.ext
  ext P
  have hL : ((@Karoubi.pivotalNatIso C _ _ _ symmetricPivotalCategory).hom.app P).f =
      (drinfeldIso P.X).hom ≫ P.pᘁᘁ := by
    rw [Karoubi.pivotalNatIso_hom_app, Karoubi.pivotalCompIso_hom_f, pivotalIsoApp_eq_drinfeldIso]
  have hR : ((@PivotalCategory.pivotalIso (Karoubi C) _ _ _
      symmetricPivotalCategory).hom.app P).f = (drinfeldIso P.X).hom ≫ P.pᘁᘁ := by
    have h1 := @pivotalIso_hom_app (Karoubi C) _ _ _ symmetricPivotalCategory P
    have h2 := @pivotalIsoApp_eq_drinfeldIso (Karoubi C) _ _ _ _ P
    exact (congrArg Karoubi.Hom.f (h1.trans (congrArg Iso.hom h2))).trans
      (Karoubi.drinfeldIso_hom_f P)
  exact hL.trans hR.symm

namespace Karoubi

/-- In a symmetric rigid category `C`, the right categorical trace of `f : P ⟶ P` in `Karoubi C`
(with respect to `TauCeti.symmetricPivotalCategory`) equals `rightTrace f.f`. -/
@[simp, grind =] theorem rightTrace_f_of_symmetric [SymmetricCategory C] {P : Karoubi C}
    (f : P ⟶ P) : (rightTrace f).f = rightTrace f.f := by
  have h := congrArg (fun p : PivotalCategory (Karoubi C) ↦
    (@rightTrace (Karoubi C) _ _ _ p P f).f)
    (instPivotalCategory_eq_symmetricPivotalCategory (C := C))
  exact h.symm.trans (@rightTrace_f C _ _ _ symmetricPivotalCategory P f)

/-- In a symmetric rigid category `C`, the left categorical trace of `f : P ⟶ P` in `Karoubi C`
(with respect to `TauCeti.symmetricPivotalCategory`) equals `leftTrace f.f`. -/
@[simp, grind =] theorem leftTrace_f_of_symmetric [SymmetricCategory C] {P : Karoubi C}
    (f : P ⟶ P) : (leftTrace f).f = leftTrace f.f := by
  have h := congrArg (fun p : PivotalCategory (Karoubi C) ↦
    (@leftTrace (Karoubi C) _ _ _ p P f).f)
    (instPivotalCategory_eq_symmetricPivotalCategory (C := C))
  exact h.symm.trans (@leftTrace_f C _ _ _ symmetricPivotalCategory P f)

/-- In a symmetric rigid category `C`, the right pivotal dimension of `P = (X, p)` in `Karoubi C`
(with respect to `TauCeti.symmetricPivotalCategory`) equals `rightTrace P.p`. -/
@[simp, grind =] theorem rightDim_f_of_symmetric [SymmetricCategory C] (P : Karoubi C) :
    (rightDim P).f = rightTrace P.p := by
  rw [← rightTrace_id, rightTrace_f_of_symmetric, id_f]

/-- In a symmetric rigid category `C`, the left pivotal dimension of `P = (X, p)` in `Karoubi C`
(with respect to `TauCeti.symmetricPivotalCategory`) equals `leftTrace P.p`. -/
@[simp, grind =] theorem leftDim_f_of_symmetric [SymmetricCategory C] (P : Karoubi C) :
    (leftDim P).f = leftTrace P.p := by
  rw [← leftTrace_id, leftTrace_f_of_symmetric, id_f]

/-- In a symmetric rigid category `C`, the categorical trace of `f : P ⟶ P` in `Karoubi C`
(with respect to `TauCeti.symmetricPivotalCategory`) equals `trace f.f`. -/
@[simp, grind =] theorem trace_f_of_symmetric [SymmetricCategory C] {P : Karoubi C} (f : P ⟶ P) :
    (TauCeti.trace f).f = TauCeti.trace f.f := by
  rw [trace_eq_leftTrace, trace_eq_leftTrace, leftTrace_f_of_symmetric]

/-- In a symmetric rigid category `C`, the quantum dimension of `P = (X, p)` in `Karoubi C`
(with respect to `TauCeti.symmetricPivotalCategory`) equals `trace P.p`. -/
@[simp, grind =] theorem quantumDim_f_of_symmetric [SymmetricCategory C] (P : Karoubi C) :
    (quantumDim P).f = TauCeti.trace P.p := by
  rw [← trace_id, trace_f_of_symmetric, id_f]

end Karoubi

end SymmetricPivotalCoherence

/-! ### 5. Domain-authentic `[Nontrivial]` separation witnesses -/

section FGModuleSeparation

namespace Karoubi

/-- The rank-`1` rational vector space `ℚ` in `FGModuleCat.{0} ℚ`. -/
@[expose]
def ratLine : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ

/-- Defining formula for `Karoubi.ratLine`. -/
theorem ratLine_def : ratLine = FGModuleCat.of ℚ ℚ := rfl

/-- The idempotent projector `inl ∘ fst` onto the first summand of `ratLine ⊞ ratLine` in
`FGModuleCat.{0} ℚ`. -/
@[expose]
noncomputable def fstBiprodProj : (ratLine ⊞ ratLine) ⟶ (ratLine ⊞ ratLine) :=
  Limits.biprod.fst ≫ Limits.biprod.inl

/-- Defining formula for `Karoubi.fstBiprodProj`. -/
theorem fstBiprodProj_def :
    fstBiprodProj = (Limits.biprod.fst : ratLine ⊞ ratLine ⟶ ratLine) ≫ Limits.biprod.inl := rfl

/-- Idempotency of `Karoubi.fstBiprodProj`. -/
@[simp, grind =] theorem fstBiprodProj_idem : fstBiprodProj ≫ fstBiprodProj = fstBiprodProj := by
  simp [fstBiprodProj]

/-- The formal direct factor `(ℚ ⊞ ℚ, fstBiprodProj)` in `Karoubi (FGModuleCat.{0} ℚ)` cut out by
the rank-`1` first-coordinate projector. -/
@[expose]
noncomputable def fstBiprodFactor : Karoubi (FGModuleCat.{0} ℚ) :=
  ⟨ratLine ⊞ ratLine, fstBiprodProj, fstBiprodProj_idem⟩

/-- Defining formula for `Karoubi.fstBiprodFactor`. -/
theorem fstBiprodFactor_def :
    fstBiprodFactor = ⟨ratLine ⊞ ratLine, fstBiprodProj, fstBiprodProj_idem⟩ := rfl

/-- Underlying object of `Karoubi.fstBiprodFactor`. -/
@[simp, grind =] theorem fstBiprodFactor_X : fstBiprodFactor.X = (ratLine ⊞ ratLine) := rfl

/-- Defining projector of `Karoubi.fstBiprodFactor`. -/
@[simp, grind =] theorem fstBiprodFactor_p : fstBiprodFactor.p = fstBiprodProj := rfl

/-- `Karoubi (FGModuleCat.{0} ℚ)` is a nontrivial category. -/
scoped instance instNontrivialKaroubiFGModuleCatRat : Nontrivial (Karoubi (FGModuleCat.{0} ℚ)) :=
  ⟨(toKaroubi _).obj (FGModuleCat.of ℚ PUnit.{1}), (toKaroubi _).obj ratLine, fun h ↦ by
    have hX : FGModuleCat.of ℚ PUnit.{1} = ratLine :=
      congrArg _root_.CategoryTheory.Idempotents.Karoubi.X h
    have hzero : Limits.IsZero (FGModuleCat.of ℚ PUnit.{1}) :=
      ⟨fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ FGModuleCat.hom_ext
        (LinearMap.ext fun x ↦ Subsingleton.elim x 0 ▸ map_zero f.hom.hom)⟩⟩,
       fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ FGModuleCat.hom_ext
        (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩⟩⟩
    rw [hX] at hzero
    have hid : (𝟙 ratLine : ratLine ⟶ ratLine) = 0 := hzero.eq_of_src _ _
    have h1 : (1 : ℚ) = 0 := congrArg (fun f : ratLine ⟶ ratLine ↦ f.hom.hom (1 : ℚ)) hid
    exact one_ne_zero h1⟩

/-- In `Karoubi (FGModuleCat.{0} ℚ)`, `fstBiprodFactor` has quantum dimension `1 • 𝟙 _`. -/
theorem quantumDim_fstBiprodFactor_f :
    (quantumDim fstBiprodFactor).f = 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  have htr : TauCeti.trace fstBiprodProj = 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
    rw [fstBiprodProj_def, trace_comm, Limits.biprod.inl_fst, trace_id,
      FGModuleCat.quantumDim_eq_smul]
    have hfin : Module.finrank ℚ ratLine = 1 := Module.finrank_self ℚ
    rw [hfin, Nat.cast_one, one_smul]
  exact (quantumDim_f_of_symmetric fstBiprodFactor).trans htr

/-- By contrast, `(toKaroubi _).obj (ratLine ⊞ ratLine)` has quantum dimension `2 • 𝟙 _`. -/
theorem quantumDim_ambientBiprod_f :
    (quantumDim ((toKaroubi (FGModuleCat.{0} ℚ)).obj (ratLine ⊞ ratLine))).f =
      (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  have htr : TauCeti.trace (𝟙 (ratLine ⊞ ratLine)) =
      (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
    rw [trace_id, quantumDim_biprod, FGModuleCat.quantumDim_eq_smul]
    have hfin : Module.finrank ℚ ratLine = 1 := Module.finrank_self ℚ
    rw [hfin, Nat.cast_one, one_smul, two_smul]
  exact (quantumDim_f_of_symmetric ((toKaroubi (FGModuleCat.{0} ℚ)).obj (ratLine ⊞ ratLine))).trans
    htr

/-- Projector-dimension separation witness: `fstBiprodFactor` is not isomorphic in
`Karoubi (FGModuleCat.{0} ℚ)` to `(toKaroubi _).obj (ratLine ⊞ ratLine)` (`1 ≠ 2`). -/
theorem fstBiprodFactor_not_iso_ambient :
    ¬ Nonempty (fstBiprodFactor ≅ (toKaroubi (FGModuleCat.{0} ℚ)).obj (ratLine ⊞ ratLine)) := by
  rintro ⟨e⟩
  have hdim := congrArg Hom.f (quantumDim_congr e)
  rw [quantumDim_fstBiprodFactor_f, quantumDim_ambientBiprod_f] at hdim
  have hval := congrArg (fun ψ : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ) ↦
    ψ.hom.hom (1 : ℚ)) hdim
  simp only [ObjectProperty.tensorUnit_obj, ObjectProperty.FullSubcategory.id_hom,
    ObjectProperty.smul_hom, ModuleCat.hom_id, ModuleCat.hom_smul, LinearMap.id_coe,
    LinearMap.smul_apply, id_eq, smul_eq_mul, mul_one] at hval
  norm_num at hval

end Karoubi

end FGModuleSeparation

end PaperLib.CategoryTheory.Idempotents

/-! ### `ℤ`-graded scalar-braided lines separating braided from symmetric Karoubi envelopes -/

namespace PaperLib.CategoryTheory

universe u

/-- The category `GradedLine R q` of `ℤ`-graded free rank-`1` objects over a commutative ring `R`,
whose homogeneous morphisms are scalars in `R` (and `0` across distinct degrees), equipped with the
bimultiplicative scalar braiding `q ^ (m * n)` determined by a unit `q : Rˣ`. -/
@[ext]
structure GradedLine (R : Type u) [Monoid R] (q : Rˣ) where
  /-- The integer degree of the graded line object. -/
  deg : ℤ

namespace GradedLine

open scoped PaperLib.CategoryTheory.Idempotents PaperLib.CategoryTheory.Idempotents.Karoubi

section CommRing

variable {R : Type u} [CommRing R] {q : Rˣ}

/-- `GradedLine R q` has infinitely many distinct objects indexed by `ℤ`. -/
instance instNontrivial : Nontrivial (GradedLine R q) :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ Int.zero_ne_one (congrArg GradedLine.deg h)⟩

/-- A morphism `X ⟶ Y` in `GradedLine R q` is a scalar `val : R` vanishing when `X.deg ≠ Y.deg`. -/
@[ext]
structure Hom (X Y : GradedLine R q) where
  /-- Underlying scalar in `R`. -/
  val : R
  /-- Homogeneous degree-vanishing condition. -/
  eq_zero_of_ne : X.deg ≠ Y.deg → val = 0

/-- Category structure on `GradedLine R q` with scalar multiplication as composition. -/
instance instCategory : Category (GradedLine R q) where
  Hom := Hom
  id _ := ⟨1, fun h ↦ absurd rfl h⟩
  comp {X Y _} f g := ⟨f.val * g.val, fun hXZ ↦ by
    by_cases hXY : X.deg = Y.deg
    · rw [g.eq_zero_of_ne (fun hYZ ↦ hXZ (hXY.trans hYZ)), mul_zero]
    · rw [f.eq_zero_of_ne hXY, zero_mul]⟩
  id_comp f := Hom.ext (one_mul f.val)
  comp_id f := Hom.ext (mul_one f.val)
  assoc f g h := Hom.ext (mul_assoc f.val g.val h.val)

/-- Extensionality for morphisms in `GradedLine R q` by their underlying scalars. -/
@[ext] theorem hom_ext {X Y : GradedLine R q} {f g : X ⟶ Y} (h : f.val = g.val) : f = g :=
  Hom.ext h

/-- Underlying scalar of the identity morphism in `GradedLine R q`. -/
@[simp, grind =] theorem id_val (X : GradedLine R q) : Hom.val (𝟙 X) = 1 := rfl

/-- Underlying scalar of a composition of morphisms in `GradedLine R q`. -/
@[simp, grind =] theorem comp_val {X Y Z : GradedLine R q} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.val (f ≫ g) = f.val * g.val := rfl

/-- Every endomorphism hom-set `X ⟶ X` of `GradedLine R q` is nontrivial when `R` is nontrivial. -/
instance instNontrivialEnd [Nontrivial R] (X : GradedLine R q) : Nontrivial (X ⟶ X) :=
  ⟨⟨0, fun _ ↦ rfl⟩, 𝟙 X, fun h ↦ zero_ne_one (congrArg Hom.val h)⟩

/-- Build an isomorphism `X ≅ Y` in `GradedLine R q` from `X.deg = Y.deg` and `u : Rˣ`. -/
@[expose]
def mkIso {X Y : GradedLine R q} (h : X.deg = Y.deg) (u : Rˣ) : X ≅ Y where
  hom := ⟨u.val, fun hne ↦ absurd h hne⟩
  inv := ⟨(u⁻¹ : Rˣ).val, fun hne ↦ absurd h.symm hne⟩
  hom_inv_id := by ext; exact u.mul_inv
  inv_hom_id := by ext; exact u.inv_mul

/-- Defining formula for `GradedLine.mkIso`. -/
theorem mkIso_def {X Y : GradedLine R q} (h : X.deg = Y.deg) (u : Rˣ) :
    mkIso h u =
      { hom := ⟨u.val, fun hne ↦ absurd h hne⟩
        inv := ⟨(u⁻¹ : Rˣ).val, fun hne ↦ absurd h.symm hne⟩
        hom_inv_id := by ext; exact u.mul_inv
        inv_hom_id := by ext; exact u.inv_mul } := rfl

/-- Underlying scalar of `(GradedLine.mkIso h u).hom`. -/
@[simp, grind =] theorem mkIso_hom_val {X Y : GradedLine R q} (h : X.deg = Y.deg) (u : Rˣ) :
    (mkIso h u).hom.val = u.val := rfl

/-- Underlying scalar of `(GradedLine.mkIso h u).inv`. -/
@[simp, grind =] theorem mkIso_inv_val {X Y : GradedLine R q} (h : X.deg = Y.deg) (u : Rˣ) :
    (mkIso h u).inv.val = (u⁻¹ : Rˣ).val := rfl

/-- Underlying monoidal category data on `GradedLine R q` via degree addition. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (GradedLine R q) where
  tensorObj X Y := ⟨X.deg + Y.deg⟩
  tensorUnit := ⟨0⟩
  tensorHom {X₁ Y₁ _ _} f g := ⟨f.val * g.val, fun h ↦ by
    by_cases h1 : X₁.deg = Y₁.deg
    · rw [g.eq_zero_of_ne (fun h2 ↦ h (by rw [h1, h2])), mul_zero]
    · rw [f.eq_zero_of_ne h1, zero_mul]⟩
  whiskerLeft _ {_ _} g := ⟨g.val, fun h ↦ g.eq_zero_of_ne (fun h2 ↦ h (by rw [h2]))⟩
  whiskerRight f _ := ⟨f.val, fun h ↦ f.eq_zero_of_ne (fun h1 ↦ h (by rw [h1]))⟩
  associator X Y Z := mkIso (add_assoc X.deg Y.deg Z.deg) 1
  leftUnitor X := mkIso (zero_add X.deg) 1
  rightUnitor X := mkIso (add_zero X.deg) 1

/-- Degree of the tensor product `X ⊗ Y` in `GradedLine R q`. -/
@[simp, grind =] theorem tensorObj_deg (X Y : GradedLine R q) : (X ⊗ Y).deg = X.deg + Y.deg := rfl

/-- Degree of the monoidal unit in `GradedLine R q`. -/
@[simp, grind =] theorem tensorUnit_deg : (𝟙_ (GradedLine R q)).deg = 0 := rfl

/-- Underlying scalar of a tensor product of morphisms in `GradedLine R q`. -/
@[simp, grind =] theorem tensorHom_val {X₁ Y₁ X₂ Y₂ : GradedLine R q}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : (f ⊗ₘ g).val = f.val * g.val := rfl

/-- Underlying scalar of left whiskering in `GradedLine R q`. -/
@[simp, grind =] theorem whiskerLeft_val (X : GradedLine R q) {Y₁ Y₂ : GradedLine R q}
    (g : Y₁ ⟶ Y₂) : (X ◁ g).val = g.val := rfl

/-- Underlying scalar of right whiskering in `GradedLine R q`. -/
@[simp, grind =] theorem whiskerRight_val {X₁ X₂ : GradedLine R q}
    (f : X₁ ⟶ X₂) (Y : GradedLine R q) : (f ▷ Y).val = f.val := rfl

/-- Underlying scalar of `(α_ X Y Z).hom` in `GradedLine R q`. -/
@[simp, grind =] theorem associator_hom_val (X Y Z : GradedLine R q) :
    (α_ X Y Z).hom.val = 1 := rfl

/-- Underlying scalar of `(α_ X Y Z).inv` in `GradedLine R q`. -/
@[simp, grind =] theorem associator_inv_val (X Y Z : GradedLine R q) :
    (α_ X Y Z).inv.val = 1 := rfl

/-- Underlying scalar of `(λ_ X).hom` in `GradedLine R q`. -/
@[simp, grind =] theorem leftUnitor_hom_val (X : GradedLine R q) : (λ_ X).hom.val = 1 := rfl

/-- Underlying scalar of `(λ_ X).inv` in `GradedLine R q`. -/
@[simp, grind =] theorem leftUnitor_inv_val (X : GradedLine R q) : (λ_ X).inv.val = 1 := rfl

/-- Underlying scalar of `(ρ_ X).hom` in `GradedLine R q`. -/
@[simp, grind =] theorem rightUnitor_hom_val (X : GradedLine R q) : (ρ_ X).hom.val = 1 := rfl

/-- Underlying scalar of `(ρ_ X).inv` in `GradedLine R q`. -/
@[simp, grind =] theorem rightUnitor_inv_val (X : GradedLine R q) : (ρ_ X).inv.val = 1 := rfl

/-- Monoidal category structure on `GradedLine R q` given by degree addition and scalar
multiplication. -/
instance instMonoidalCategory : MonoidalCategory (GradedLine R q) :=
  .ofTensorHom
    (id_tensorHom_id := fun _ _ ↦ by ext; simp)
    (id_tensorHom := fun _ _ _ _ ↦ by ext; simp)
    (tensorHom_id := fun _ _ ↦ by ext; simp)
    (tensorHom_comp_tensorHom := fun _ _ _ _ ↦ by ext; simp only [comp_val, tensorHom_val]; ring)
    (associator_naturality := fun _ _ _ ↦ by ext; simp [mul_assoc])
    (leftUnitor_naturality := fun _ ↦ by ext; simp)
    (rightUnitor_naturality := fun _ ↦ by ext; simp)
    (pentagon := fun _ _ _ _ ↦ by ext; simp)
    (triangle := fun _ _ ↦ by ext; simp)

/-- Braided monoidal structure on `GradedLine R q` acting on `(X, Y)` by `q ^ (X.deg * Y.deg)`. -/
instance instBraidedCategory : BraidedCategory (GradedLine R q) where
  braiding X Y := mkIso (add_comm X.deg Y.deg) (q ^ (X.deg * Y.deg))
  braiding_naturality_right X {Y Z} f := by
    ext; simp only [comp_val, whiskerLeft_val, whiskerRight_val, mkIso_hom_val]
    by_cases hYZ : Y.deg = Z.deg
    · rw [hYZ, mul_comm]
    · rw [f.eq_zero_of_ne hYZ, zero_mul, mul_zero]
  braiding_naturality_left {X Y} f Z := by
    ext; simp only [comp_val, whiskerLeft_val, whiskerRight_val, mkIso_hom_val]
    by_cases hXY : X.deg = Y.deg
    · rw [hXY, mul_comm]
    · rw [f.eq_zero_of_ne hXY, zero_mul, mul_zero]
  hexagon_forward X Y Z := by
    ext; simp only [comp_val, whiskerLeft_val, whiskerRight_val, associator_hom_val,
      mkIso_hom_val, tensorObj_deg, mul_one, one_mul, mul_add]
    rw [← Units.val_mul, ← zpow_add]
  hexagon_reverse X Y Z := by
    ext; simp only [comp_val, whiskerLeft_val, whiskerRight_val, associator_inv_val,
      mkIso_hom_val, tensorObj_deg, mul_one, one_mul, add_mul]
    rw [← Units.val_mul, ← zpow_add, add_comm]

/-- Underlying scalar of `(β_ X Y).hom` in `GradedLine R q`. -/
@[simp, grind =] theorem braiding_hom_val (X Y : GradedLine R q) :
    (β_ X Y).hom.val = (q ^ (X.deg * Y.deg) : Rˣ).val := rfl

/-- Underlying scalar of `(β_ X Y).inv` in `GradedLine R q`. -/
@[simp, grind =] theorem braiding_inv_val (X Y : GradedLine R q) :
    (β_ X Y).inv.val = ((q ^ (X.deg * Y.deg))⁻¹ : Rˣ).val := rfl

/-- `Karoubi (GradedLine R q)` is a nontrivial category. -/
instance instNontrivialKaroubi : Nontrivial (Karoubi (GradedLine R q)) :=
  ⟨(toKaroubi _).obj ⟨0⟩, (toKaroubi _).obj ⟨1⟩, fun h ↦
    Int.zero_ne_one (congrArg (fun P : Karoubi (GradedLine R q) ↦ P.X.deg) h)⟩

/-- `Karoubi (GradedLine R q)` has a symmetric braiding if and only if `q ^ 2 = 1` in `Rˣ`. -/
theorem braiding_karoubi_symm_iff_sq_eq_one :
    (∀ P Q : Karoubi (GradedLine R q), (β_ P Q).hom ≫ (β_ Q P).hom = 𝟙 (P ⊗ Q)) ↔ q ^ 2 = 1 := by
  rw [PaperLib.CategoryTheory.Idempotents.Karoubi.braiding_swap_eq_id_karoubi_iff]
  constructor
  · intro h
    have hv := congrArg Hom.val (h ⟨1⟩ ⟨1⟩)
    simp only [comp_val, braiding_hom_val, id_val, mul_one, zpow_one] at hv
    ext; simpa [sq] using hv
  · intro hq X Y
    ext; simp only [comp_val, braiding_hom_val, id_val]
    have hpow : q ^ (X.deg * Y.deg) * q ^ (Y.deg * X.deg) = 1 := by
      rw [mul_comm Y.deg X.deg, ← zpow_add, ← two_mul, zpow_mul, zpow_two, ← sq, hq, one_zpow]
    rw [← Units.val_mul, hpow, Units.val_one]

/-- Positive witness: at `q = 1`, `GradedLine R 1` is symmetric monoidal, hence so is its Karoubi
envelope `Karoubi (GradedLine R 1)`. -/
instance instSymmetricCategoryOne : SymmetricCategory (GradedLine R (1 : Rˣ)) where
  symmetry X Y := by ext; simp

/-- The unit `2 ∈ ℚˣ` used for the non-symmetric braided Karoubi witness. -/
@[expose]
def twoRatUnit : ℚˣ := Units.mk0 2 (by norm_num)

/-- Defining formula for `GradedLine.twoRatUnit`. -/
theorem twoRatUnit_def : twoRatUnit = Units.mk0 2 (by norm_num) := rfl

/-- Underlying rational value of `GradedLine.twoRatUnit`. -/
@[simp, grind =] theorem twoRatUnit_val : (twoRatUnit : ℚ) = 2 := rfl

/-- Negative witness separating `BraidedCategory (Karoubi C)` from `SymmetricCategory (Karoubi C)`:
for `C = GradedLine ℚ twoRatUnit`, `Karoubi C` is a nontrivial braided monoidal category whose
braiding is not symmetric (`(2 : ℚˣ) ^ 2 = 4 ≠ 1` in degree `1`). -/
theorem not_braiding_symm_karoubi_two :
    ¬ ∀ P Q : Karoubi (GradedLine ℚ twoRatUnit), (β_ P Q).hom ≫ (β_ Q P).hom = 𝟙 (P ⊗ Q) := by
  rw [braiding_karoubi_symm_iff_sq_eq_one]
  intro h
  have hv : ((twoRatUnit ^ 2 : ℚˣ) : ℚ) = ((1 : ℚˣ) : ℚ) := congrArg Units.val h
  norm_num [twoRatUnit_val] at hv

end CommRing

end GradedLine

end PaperLib.CategoryTheory
