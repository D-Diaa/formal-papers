/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Noether's Generic Finite-Group Galois Extensions and Base-Change Monoid Algebras

This module provides:
1. The canonical $E$-bialgebra equivalence
   `PaperLib.HopfGalois.monoidAlgebraBaseChangeBialgEquiv F E M : (E ⊗[F] MonoidAlgebra F M) ≃ₐc[E]
   MonoidAlgebra E M` for any commutative $F$-algebra $E$ and monoid $M$.
2. Noether's generic rational-function Galois extension `PaperLib.HopfGalois.GenericExt K G /
   PaperLib.HopfGalois.GenericBase K G` for an arbitrary ground field `K` and group `G`, together
   with the canonical Galois isomorphism
   `PaperLib.HopfGalois.genericGalMulEquiv K G : G ≃* (GenericExt K G ≃ₐ[GenericBase K G]
   GenericExt K G)` when `G` is finite.

## Main declarations

- `PaperLib.HopfGalois.monoidAlgebraBaseChangeBialgEquiv`,
  `PaperLib.HopfGalois.monoidAlgebraBaseChangeBialgEquiv_tmul_single`,
  `PaperLib.HopfGalois.monoidAlgebraBaseChangeBialgEquiv_symm_single`: base-change $E$-bialgebra
  splitting of monoid algebras.
- `PaperLib.HopfGalois.GenericExt`, `PaperLib.HopfGalois.genericExt_def`,
  `PaperLib.HopfGalois.instFieldGenericExt`,
  `PaperLib.HopfGalois.instAlgebraMvPolynomialGenericExt`,
  `PaperLib.HopfGalois.instIsFractionRingGenericExt`: Noether's generic rational function field
  `FractionRing (MvPolynomial G K)`.
- `PaperLib.HopfGalois.genericPolyRingEquiv`, `PaperLib.HopfGalois.genericPolyActionHom`,
  `PaperLib.HopfGalois.instMulSemiringActionGenericExt`,
  `PaperLib.HopfGalois.instFaithfulSMulGenericExt`: faithful `G`-action on `GenericExt K G` by
  variable translation.
- `PaperLib.HopfGalois.genericBaseSubfield`, `PaperLib.HopfGalois.GenericBase`,
  `PaperLib.HopfGalois.finiteDimensional_genericExt`, `PaperLib.HopfGalois.instIsGaloisGenericExt`,
  `PaperLib.HopfGalois.isGalois_genericExt`, `PaperLib.HopfGalois.finrank_genericExt`,
  `PaperLib.HopfGalois.genericGalMulEquiv`: the fixed subfield `GenericBase K G` and the Galois
  group identification `G ≃* (GenericExt K G ≃ₐ[GenericBase K G] GenericExt K G)`.

## References

- E. Noether, *Gleichungen mit vorgeschriebener Gruppe*, Mathematische Annalen **78** (1918),
  221–229, doi:10.1007/bf01457099.
- S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics **211**, Springer, 2002,
  doi:10.1007/978-1-4613-0041-0.
- S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics **82**, American Mathematical Society, 1993, doi:10.1090/cbms/082.
- H. Völklein, *Groups as Galois Groups*, Cambridge Studies in Advanced Mathematics **53**,
  Cambridge University Press, 1996, doi:10.1017/cbo9780511471117.
- C. U. Jensen, A. Ledet, and N. Yui, *Generic Polynomials: Constructive Aspects of the Inverse
  Galois Problem*, Mathematical Sciences Research Institute Publications **45**, Cambridge
  University Press, 2002.
-/

public section

open scoped Coalgebra TensorProduct

namespace PaperLib

namespace HopfGalois

section MonoidAlgebraBaseChange

universe u v uM

variable (F : Type u) (E : Type v) (M : Type uM) [CommRing F] [CommRing E] [Algebra F E] [Monoid M]

private noncomputable def monoidAlgebraBaseChangeFwd :
    E ⊗[F] MonoidAlgebra F M →ₐ[E] MonoidAlgebra E M :=
  Algebra.TensorProduct.lift MonoidAlgebra.singleOneAlgHom
    (MonoidAlgebra.mapAlgHom M (Algebra.ofId F E)) fun e p ↦ by
      induction p using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact hp₁.add_right hp₂
      | single m b => simp [Commute, SemiconjBy, MonoidAlgebra.single_mul_single, mul_comm]

private noncomputable def monoidAlgebraBaseChangeInv :
    MonoidAlgebra E M →ₐ[E] E ⊗[F] MonoidAlgebra F M :=
  MonoidAlgebra.lift E (E ⊗[F] MonoidAlgebra F M) M
    { toFun := fun m ↦ (1 : E) ⊗ₜ[F] MonoidAlgebra.single m (1 : F)
      map_one' := rfl
      map_mul' := fun m₁ m₂ ↦ by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, MonoidAlgebra.single_mul_single,
          one_mul] }

/-- Canonical `E`-bialgebra equivalence `(E ⊗[F] MonoidAlgebra F M) ≃ₐc[E] MonoidAlgebra E M` for
any monoid `M` (not necessarily commutative). -/
noncomputable def monoidAlgebraBaseChangeBialgEquiv :
    (E ⊗[F] MonoidAlgebra F M) ≃ₐc[E] MonoidAlgebra E M := by
  let eAlg : (E ⊗[F] MonoidAlgebra F M) ≃ₐ[E] MonoidAlgebra E M :=
    AlgEquiv.ofAlgHom (monoidAlgebraBaseChangeFwd F E M) (monoidAlgebraBaseChangeInv F E M)
      (by
        apply MonoidAlgebra.algHom_ext'
        · ext m; simp [monoidAlgebraBaseChangeFwd, monoidAlgebraBaseChangeInv]
        · ext)
      (by
        apply Algebra.TensorProduct.ext
        · ext
        · apply MonoidAlgebra.algHom_ext'
          · ext m; simp [monoidAlgebraBaseChangeFwd, monoidAlgebraBaseChangeInv]
          · ext)
  refine BialgEquiv.ofAlgEquiv eAlg ?_ ?_
  · apply Algebra.TensorProduct.ext
    · ext
    · apply MonoidAlgebra.algHom_ext'
      · ext m; simp [eAlg, monoidAlgebraBaseChangeFwd]
      · ext
  · apply Algebra.TensorProduct.ext
    · ext
    · apply MonoidAlgebra.algHom_ext'
      · ext m; simp [eAlg, monoidAlgebraBaseChangeFwd]
      · ext

variable {F E M} in
@[simp, grind =]
theorem monoidAlgebraBaseChangeBialgEquiv_tmul_single (e : E) (m : M) (c : F) :
    monoidAlgebraBaseChangeBialgEquiv F E M (e ⊗ₜ[F] MonoidAlgebra.single m c) =
      MonoidAlgebra.single m (e * algebraMap F E c) := by
  change monoidAlgebraBaseChangeFwd F E M (e ⊗ₜ[F] MonoidAlgebra.single m c) =
    MonoidAlgebra.single m (e * algebraMap F E c)
  simp [monoidAlgebraBaseChangeFwd]

variable {F E M} in
@[simp, grind =]
theorem monoidAlgebraBaseChangeBialgEquiv_symm_single (m : M) (e : E) :
    (monoidAlgebraBaseChangeBialgEquiv F E M).symm (MonoidAlgebra.single m e) =
      e ⊗ₜ[F] MonoidAlgebra.single m (1 : F) := by
  change monoidAlgebraBaseChangeInv F E M (MonoidAlgebra.single m e) =
    e ⊗ₜ[F] MonoidAlgebra.single m (1 : F)
  simp [monoidAlgebraBaseChangeInv, _root_.TensorProduct.smul_tmul']

end MonoidAlgebraBaseChange

section NoetherGenericGalois

universe u w

variable (K : Type u) (G : Type w) [Field K]

/-- Noether's **generic rational function field**
`GenericExt K G := FractionRing (MvPolynomial G K)` over a field `K` on indeterminates indexed
by `G`. -/
def GenericExt : Type (max u w) :=
  FractionRing (MvPolynomial G K)

/-- Definitional carrier identity for `PaperLib.HopfGalois.GenericExt`. -/
theorem genericExt_def : GenericExt K G = FractionRing (MvPolynomial G K) := (rfl)

/-- Field structure on `PaperLib.HopfGalois.GenericExt K G`. -/
noncomputable instance instFieldGenericExt : Field (GenericExt K G) :=
  inferInstanceAs (Field (FractionRing (MvPolynomial G K)))

/-- Canonical `MvPolynomial G K`-algebra structure on `PaperLib.HopfGalois.GenericExt K G`. -/
noncomputable instance instAlgebraMvPolynomialGenericExt :
    Algebra (MvPolynomial G K) (GenericExt K G) :=
  inferInstanceAs (Algebra (MvPolynomial G K) (FractionRing (MvPolynomial G K)))

/-- `IsFractionRing` witness identifying `GenericExt K G` as the fraction field of
`MvPolynomial G K`. -/
noncomputable instance instIsFractionRingGenericExt :
    IsFractionRing (MvPolynomial G K) (GenericExt K G) :=
  inferInstanceAs (IsFractionRing (MvPolynomial G K) (FractionRing (MvPolynomial G K)))

section GroupAction

variable [Group G]

/-- Ring automorphism of `MvPolynomial G K` permuting variables by left multiplication `(g * ·)`. -/
noncomputable def genericPolyRingEquiv (g : G) :
    MvPolynomial G K ≃+* MvPolynomial G K :=
  (AlgEquiv.ofAlgHom
    (MvPolynomial.rename (g * ·) : MvPolynomial G K →ₐ[K] MvPolynomial G K)
    (MvPolynomial.rename (g⁻¹ * ·) : MvPolynomial G K →ₐ[K] MvPolynomial G K)
    (AlgHom.ext fun p ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.rename_rename]
      have h1 : ((g * ·) ∘ (g⁻¹ * ·) : G → G) = id := funext fun x ↦ mul_inv_cancel_left g x
      rw [h1, MvPolynomial.rename_id, AlgHom.id_apply])
    (AlgHom.ext fun p ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.rename_rename]
      have h2 : ((g⁻¹ * ·) ∘ (g * ·) : G → G) = id := funext fun x ↦ inv_mul_cancel_left g x
      rw [h2, MvPolynomial.rename_id, AlgHom.id_apply])).toRingEquiv

@[simp, grind =]
theorem genericPolyRingEquiv_apply (g : G) (p : MvPolynomial G K) :
    genericPolyRingEquiv K G g p = MvPolynomial.rename (g * ·) p := (rfl)

/-- Group homomorphism `G →* (MvPolynomial G K ≃+* MvPolynomial G K)` acting by variable renaming.
-/
noncomputable def genericPolyActionHom :
    G →* (MvPolynomial G K ≃+* MvPolynomial G K) where
  toFun := genericPolyRingEquiv K G
  map_one' := RingEquiv.ext fun p ↦ by
    change MvPolynomial.rename (1 * ·) p = p
    have h1 : (fun x : G ↦ (1 : G) * x) = id := funext one_mul
    rw [h1, MvPolynomial.rename_id, AlgHom.id_apply]
  map_mul' g₁ g₂ := RingEquiv.ext fun p ↦ by
    change MvPolynomial.rename ((g₁ * g₂) * ·) p =
      MvPolynomial.rename (g₁ * ·) (MvPolynomial.rename (g₂ * ·) p)
    rw [MvPolynomial.rename_rename]
    congr 2
    exact funext fun x ↦ mul_assoc g₁ g₂ x

/-- `MulSemiringAction` of `G` on `GenericExt K G` obtained by permuting variables of
`MvPolynomial G K` via `MvPolynomial.rename (g * ·)` and lifting to `FractionRing`. -/
noncomputable instance instMulSemiringActionGenericExt :
    MulSemiringAction G (GenericExt K G) where
  smul g x :=
    IsFractionRing.ringEquivOfRingEquivHom (MvPolynomial G K) (GenericExt K G)
      (genericPolyActionHom K G g) x
  one_smul x := by
    change IsFractionRing.ringEquivOfRingEquivHom (MvPolynomial G K) (GenericExt K G)
      (genericPolyActionHom K G 1) x = x
    rw [map_one, map_one]; rfl
  mul_smul g₁ g₂ x := by
    change IsFractionRing.ringEquivOfRingEquivHom (MvPolynomial G K) (GenericExt K G)
      (genericPolyActionHom K G (g₁ * g₂)) x =
      IsFractionRing.ringEquivOfRingEquivHom (MvPolynomial G K) (GenericExt K G)
        (genericPolyActionHom K G g₁)
        (IsFractionRing.ringEquivOfRingEquivHom (MvPolynomial G K) (GenericExt K G)
          (genericPolyActionHom K G g₂) x)
    rw [map_mul, map_mul]; rfl
  smul_zero g := map_zero _
  smul_add g x y := map_add _ x y
  smul_one g := map_one _
  smul_mul g x y := map_mul _ x y

variable {K G} in
@[simp, grind =]
theorem genericExt_smul_algebraMap (g : G) (p : MvPolynomial G K) :
    g • algebraMap (MvPolynomial G K) (GenericExt K G) p =
      algebraMap (MvPolynomial G K) (GenericExt K G) (MvPolynomial.rename (g * ·) p) := by
  change (IsFractionRing.ringEquivOfRingEquivHom (MvPolynomial G K) (GenericExt K G)
      (genericPolyActionHom K G g))
      (algebraMap (MvPolynomial G K) (GenericExt K G) p) = _
  rw [IsFractionRing.ringEquivOfRingEquivHom_apply,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

/-- Faithfulness of the `G`-action on `GenericExt K G`. -/
instance instFaithfulSMulGenericExt : FaithfulSMul G (GenericExt K G) where
  eq_of_smul_eq_smul {g₁ g₂} h := by
    have hx := h (algebraMap (MvPolynomial G K) (GenericExt K G) (MvPolynomial.X (1 : G)))
    rw [genericExt_smul_algebraMap, genericExt_smul_algebraMap, MvPolynomial.rename_X,
      MvPolynomial.rename_X, mul_one, mul_one] at hx
    exact MvPolynomial.X_injective
      (IsFractionRing.injective (MvPolynomial G K) (GenericExt K G) hx)

/-- Fixed subfield `FixedPoints.subfield G (GenericExt K G)` inside `GenericExt K G`. -/
noncomputable def genericBaseSubfield : Subfield (GenericExt K G) :=
  FixedPoints.subfield G (GenericExt K G)

/-- Noether's **generic fixed base field**
`GenericBase K G := FixedPoints.subfield G (GenericExt K G)`. -/
abbrev GenericBase : Type (max u w) :=
  FixedPoints.subfield G (GenericExt K G)

end GroupAction

section FiniteGroup

variable [Group G] [Finite G]

/-- Finite-dimensionality of `GenericExt K G` over `GenericBase K G` for any finite group `G`. -/
theorem finiteDimensional_genericExt :
    FiniteDimensional (GenericBase K G) (GenericExt K G) :=
  inferInstance

/-- `GenericExt K G / GenericBase K G` is a finite Galois extension for every field `K` and finite
group `G`. -/
instance instIsGaloisGenericExt : IsGalois (GenericBase K G) (GenericExt K G) := {}

/-- Explicit theorem form of `IsGalois (GenericBase K G) (GenericExt K G)`. -/
theorem isGalois_genericExt : IsGalois (GenericBase K G) (GenericExt K G) :=
  inferInstance

/-- Exact degree `[GenericExt K G : GenericBase K G] = Nat.card G`. -/
theorem finrank_genericExt :
    Module.finrank (GenericBase K G) (GenericExt K G) = Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  rw [FixedPoints.finrank_eq_card G (GenericExt K G), Nat.card_eq_fintype_card]

/-- Canonical group isomorphism `G ≃* (GenericExt K G ≃ₐ[GenericBase K G] GenericExt K G)` realizing
any finite group `G` as the Galois group of `GenericExt K G / GenericBase K G`. -/
noncomputable def genericGalMulEquiv :
    G ≃* (GenericExt K G ≃ₐ[GenericBase K G] GenericExt K G) :=
  FixedPoints.toAlgAutMulEquiv G (GenericExt K G)

/-- Definitional expansion of `PaperLib.HopfGalois.genericGalMulEquiv` via
`FixedPoints.toAlgAutMulEquiv`. -/
theorem genericGalMulEquiv_def :
    genericGalMulEquiv K G = FixedPoints.toAlgAutMulEquiv G (GenericExt K G) := (rfl)

variable {K G} in
@[simp, grind =]
theorem genericGalMulEquiv_apply (g : G) (x : GenericExt K G) :
    genericGalMulEquiv K G g x = g • x := (rfl)

end FiniteGroup

end NoetherGenericGalois

end HopfGalois

end PaperLib
