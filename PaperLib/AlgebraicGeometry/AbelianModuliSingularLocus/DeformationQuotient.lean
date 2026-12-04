module

public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.AbelianTangent
public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.ReidTaiAge.Basic
public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.ReidTaiAge.Canonical
public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.ReidTaiAge.Cyclotomic
public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.ReidTaiAge.MixedTensor
public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.ReidTaiAge.Terminal
public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.SymmetricSquare.Basic
public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.SymmetricSquare.MixedAction
public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.SymmetricSquare.RauchPopp
public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.SymmetricSquare.Witnesses
public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.VertexRegularity
public import PaperLib.AlgebraicGeometry.AbelianVariety.MultiplicationDegree

import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Local Moduli Deformation Quotients of Polarized Abelian Varieties

Given an abelian variety `A` over a field `K` equipped with a group action `σ : G →* Aut A`, the
polarized first-order deformation space is modeled on the degree-two symmetric power `Sym²_K T₀(A)`
(`TauCeti.SymmetricAlgebra.homogeneousSubmodule K A.TangentSpace 2`), carrying the induced
representation `polarizedDeformationRepresentation A σ`. Passing to the contragredient invariant
subalgebra yields the affine local polarized deformation quotient scheme
`deformationQuotientScheme A σ` and its `K`-rational moduli origin vertex
`deformationQuotientVertex A σ`.

This module assembles the Pringsheim–Chevalley–Shephard–Todd vertex criterion, the symmetric-square
pseudoreflection classification across all genera, and the functorial differential on abelian
varieties into the local moduli regularity and singularity theorems of Igusa, Gottschling, Rauch,
and Popp, together with explicit elliptic-product witnesses over `ℚ` contrasting genus-two Humbert
smoothness with genus-three canonical singularity.

## Main declarations

In `TauCeti.AlgebraicGeometry.AbelianVariety`:
* `tangentRepresentation`, `polarizedDeformationRepresentation`, and
  `finrank_polarizedDeformationSpace`: the tangent representation `G → GL_K(T₀(A))` and induced
  polarized first-order deformation representation on `Sym²_K T₀(A)` of dimension
  `(Module.finrank K A.TangentSpace + 1).choose 2`.
* `deformationQuotientScheme` and `deformationQuotientVertex`: the local polarized deformation
  quotient scheme `M_{A, σ}` and moduli origin vertex `x_{A, σ}`.
* `regularLocus_deformationQuotientScheme_eq_univ_of_finrank_eq_one`,
  `deformationQuotientVertex_mem_regularLocus_of_finrank_eq_one`,
  `regularLocus_deformationQuotientScheme_toAbelianVariety_eq_univ`,
  `deformationQuotientVertex_mem_regularLocus_iff_of_finrank_eq_two`, and
  `deformationQuotientVertex_mem_regularLocus_iff_closure_sup_of_finrank_eq_two`: genus-one (Igusa)
  global regularity and genus-two (Igusa–Gottschling) reflection-plus-inversion generation criteria.
* `prod.autHom`, `intUnitsAutHom`, `prodFactorInversionHom`,
  `polarizedDeformationRepresentation_prodFactorInversionHom_ne_one`, and
  `regularLocus_deformationQuotientScheme_prodFactorInversionHom`: product automorphisms and Humbert
  regularity of the `(ℤ/2ℤ) × (ℤ/2ℤ)` factor-inversion action on a product of two `1`-dimensional
  abelian varieties (and elliptic Weierstrass curves).
* `pseudoreflectionSubgroup_polarizedDeformationRepresentation_eq_bot`,
  `mem_ker_polarizedDeformationRepresentation_of_eq_negOneAut`,
  `deformationQuotientVertex_mem_regularLocus_iff_of_three_le_finrank`,
  `deformationQuotientVertex_notMem_regularLocus_iff_of_three_le_finrank`,
  `deformationQuotientVertex_mem_regularLocus_iff_of_three_le_finrank_of_injOn`, and
  `deformationQuotientVertex_notMem_regularLocus_iff_of_three_le_finrank_of_injOn`: the Rauch–Popp
  singular locus theorem in genus at least `3`.
* `lemniscateCurveRat`, `lemniscateAbelianVariety`, `lemniscateProdTwo`, `lemniscateProdThree`,
  `lemniscateSigmaTwo`, `lemniscateSigmaThree`, `lemniscateProdTwo_regular_and_sym2Age`,
  `lemniscateProdThree_singular_and_sym2Age`, `exists_genus_two_nontrivial_action_mem_regularLocus`,
  and `exists_genus_three_action_notMem_regularLocus`: rational lemniscate elliptic-product
  witnesses in genera `2` and `3`.

In `Representation`:
* `ratPlane_sym2_klein_dihedral_regular_and_cyclicFour_singular` and
  `ratSpaceReflRepresentation_sym2_vertex_notMem_regularLocus`: scheme-level vertex regularity and
  singularity corollaries for the rational `Sym²` Klein-four, dihedral `D₄`, cyclic `C₄`, and
  genus-three hyperplane-reflection witnesses.
-/

public section

open CategoryTheory AlgebraicGeometry Representation
open TauCeti.SymmetricAlgebra

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

noncomputable section

/-! ### Polarized first-order deformation representation and local quotient chart -/

section DeformationQuotient

variable {K : Type u} [Field K] (A : AbelianVariety K)
variable {G : Type u} [Group G] (σ : G →* Aut A)

/-- The tangent representation `ρ_{A, σ} : G → GL_K(T₀(A))` of `σ : G →* Aut A`. -/
@[expose]
def tangentRepresentation : Representation K G A.TangentSpace :=
  (autTangentRepresentation A).comp σ

/-- Defining formula for `tangentRepresentation`. -/
theorem tangentRepresentation_def :
    tangentRepresentation A σ = (autTangentRepresentation A).comp σ := rfl

@[simp, grind =]
theorem tangentRepresentation_apply (g : G) :
    tangentRepresentation A σ g = tangentMap (σ g).asIso.hom := by
  rw [tangentRepresentation_def, MonoidHom.comp_apply, autTangentRepresentation_apply]

/-- The polarized first-order deformation representation `Sym²(ρ_{A, σ})` on `Sym²_K T₀(A)`. -/
@[expose]
def polarizedDeformationRepresentation :
    Representation K G (homogeneousSubmodule K A.TangentSpace 2) :=
  (tangentRepresentation A σ).symmetricAlgebraHomogeneous 2

/-- Defining formula for `polarizedDeformationRepresentation`. -/
theorem polarizedDeformationRepresentation_def :
    polarizedDeformationRepresentation A σ =
      (tangentRepresentation A σ).symmetricAlgebraHomogeneous 2 := rfl

@[simp, grind =]
theorem polarizedDeformationRepresentation_apply (g : G) :
    polarizedDeformationRepresentation A σ g =
      homogeneousSubmoduleMapₛₗ (tangentMap (σ g).asIso.hom) 2 := by
  rw [polarizedDeformationRepresentation_def, symmetricAlgebraHomogeneous_apply,
    tangentRepresentation_apply]

/-- Evaluation of `polarizedDeformationRepresentation A σ g` in `SymmetricAlgebra`. -/
theorem coe_polarizedDeformationRepresentation_apply (g : G)
    (p : homogeneousSubmodule K A.TangentSpace 2) :
    (polarizedDeformationRepresentation A σ g p : SymmetricAlgebra K A.TangentSpace) =
      SymmetricAlgebra.map K (tangentMap (σ g).asIso.hom) p := by
  rw [polarizedDeformationRepresentation_def, coe_symmetricAlgebraHomogeneous_apply,
    symmetricAlgebra_apply, tangentRepresentation_apply]

/-- Kernel membership criterion for `polarizedDeformationRepresentation A σ`. -/
theorem mem_ker_polarizedDeformationRepresentation_iff {g : G} :
    g ∈ (polarizedDeformationRepresentation A σ).ker ↔
      tangentMap (σ g).asIso.hom = LinearMap.id ∨ tangentMap (σ g).asIso.hom = -LinearMap.id := by
  rw [polarizedDeformationRepresentation_def, mem_ker_symmetricAlgebraHomogeneous_two_iff,
    tangentRepresentation_apply]

/-- Underlying set of the kernel of `polarizedDeformationRepresentation A σ`. -/
theorem ker_polarizedDeformationRepresentation_eq :
    ((polarizedDeformationRepresentation A σ).ker : Set G) =
      {g : G |
        tangentMap (σ g).asIso.hom = LinearMap.id ∨
          tangentMap (σ g).asIso.hom = -LinearMap.id} := by
  ext g; exact mem_ker_polarizedDeformationRepresentation_iff A σ

/-- Dimension `(Module.finrank K A.TangentSpace + 1).choose 2` of `Sym²_K T₀(A)`. -/
theorem finrank_polarizedDeformationSpace :
    Module.finrank K (homogeneousSubmodule K A.TangentSpace 2) =
      (Module.finrank K A.TangentSpace + 1).choose 2 := by
  rw [TauCeti.SymmetricAlgebra.finrank_homogeneousSubmodule, Nat.multichoose_eq]
  congr 1

/-- The local polarized deformation quotient scheme `M_{A, σ}` attached to `(A, σ)`. -/
@[expose]
def deformationQuotientScheme : Scheme.{u} :=
  (polarizedDeformationRepresentation A σ).invariantQuotientScheme

/-- Defining equation for `deformationQuotientScheme`. -/
theorem deformationQuotientScheme_def :
    deformationQuotientScheme A σ =
      (polarizedDeformationRepresentation A σ).invariantQuotientScheme := rfl

/-- The `K`-rational moduli origin vertex `x_{A, σ} ∈ M_{A, σ}`. -/
@[expose]
def deformationQuotientVertex : deformationQuotientScheme A σ :=
  (polarizedDeformationRepresentation A σ).invariantQuotientVertex

/-- Defining equation for `deformationQuotientVertex`. -/
theorem deformationQuotientVertex_def :
    deformationQuotientVertex A σ =
      (polarizedDeformationRepresentation A σ).invariantQuotientVertex := rfl

end DeformationQuotient

/-! ### Product automorphisms and factor-inversion group actions -/

namespace prod

variable {K : Type u} [Field K]

@[simp, grind =]
theorem tangentMap_fst_map {A₁ B₁ A₂ B₂ : AbelianVariety K}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (w : (prod A₁ A₂).TangentSpace) :
    tangentMap (fst B₁ B₂)
        (tangentMap (PaperLib.AlgebraicGeometry.AbelianVariety.prod.map f g) w) =
      tangentMap f (tangentMap (fst A₁ A₂) w) := by
  simp [← LinearMap.comp_apply, ← tangentMap_comp]

@[simp, grind =]
theorem tangentMap_snd_map {A₁ B₁ A₂ B₂ : AbelianVariety K}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (w : (prod A₁ A₂).TangentSpace) :
    tangentMap (snd B₁ B₂)
        (tangentMap (PaperLib.AlgebraicGeometry.AbelianVariety.prod.map f g) w) =
      tangentMap g (tangentMap (snd A₁ A₂) w) := by
  simp [← LinearMap.comp_apply, ← tangentMap_comp]

/-- Under `prodTangentLinearEquiv`, `tangentMap (prod.map f g)` acts componentwise. -/
theorem prodTangentLinearEquiv_tangentMap_map {A₁ B₁ A₂ B₂ : AbelianVariety K}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (w : (prod A₁ A₂).TangentSpace) :
    prodTangentLinearEquiv B₁ B₂
        (tangentMap (PaperLib.AlgebraicGeometry.AbelianVariety.prod.map f g) w) =
      (tangentMap f (prodTangentLinearEquiv A₁ A₂ w).1,
        tangentMap g (prodTangentLinearEquiv A₁ A₂ w).2) := by
  ext <;> simp

/-- Componentwise product homomorphism `Aut A × Aut B →* Aut (prod A B)`. -/
@[expose]
def autHom (A B : AbelianVariety K) : Aut A × Aut B →* Aut (prod A B) where
  toFun p := Aut.of
    { hom := PaperLib.AlgebraicGeometry.AbelianVariety.prod.map p.1.asIso.hom p.2.asIso.hom
      inv := PaperLib.AlgebraicGeometry.AbelianVariety.prod.map p.1.asIso.inv p.2.asIso.inv
      hom_inv_id := by
        rw [PaperLib.AlgebraicGeometry.AbelianVariety.prod.map_comp,
          Iso.hom_inv_id, Iso.hom_inv_id, PaperLib.AlgebraicGeometry.AbelianVariety.prod.map_id]
      inv_hom_id := by
        rw [PaperLib.AlgebraicGeometry.AbelianVariety.prod.map_comp,
          Iso.inv_hom_id, Iso.inv_hom_id, PaperLib.AlgebraicGeometry.AbelianVariety.prod.map_id] }
  map_one' := Aut.ext (Iso.ext (PaperLib.AlgebraicGeometry.AbelianVariety.prod.map_id A B))
  map_mul' p q := Aut.ext (Iso.ext
    (PaperLib.AlgebraicGeometry.AbelianVariety.prod.map_comp
      q.1.asIso.hom q.2.asIso.hom p.1.asIso.hom p.2.asIso.hom).symm)

/-- Defining equation for `prod.autHom`. -/
theorem autHom_def (A B : AbelianVariety K) (p : Aut A × Aut B) :
    autHom A B p = Aut.of
      { hom := PaperLib.AlgebraicGeometry.AbelianVariety.prod.map p.1.asIso.hom p.2.asIso.hom
        inv := PaperLib.AlgebraicGeometry.AbelianVariety.prod.map p.1.asIso.inv p.2.asIso.inv
        hom_inv_id := by
          rw [PaperLib.AlgebraicGeometry.AbelianVariety.prod.map_comp,
            Iso.hom_inv_id, Iso.hom_inv_id, PaperLib.AlgebraicGeometry.AbelianVariety.prod.map_id]
        inv_hom_id := by
          rw [PaperLib.AlgebraicGeometry.AbelianVariety.prod.map_comp,
            Iso.inv_hom_id, Iso.inv_hom_id,
            PaperLib.AlgebraicGeometry.AbelianVariety.prod.map_id] } := rfl

@[simp, grind =]
theorem autHom_asIso_hom (A B : AbelianVariety K) (p : Aut A × Aut B) :
    (autHom A B p).asIso.hom =
      PaperLib.AlgebraicGeometry.AbelianVariety.prod.map p.1.asIso.hom p.2.asIso.hom := rfl

@[simp, grind =]
theorem autHom_asIso_inv (A B : AbelianVariety K) (p : Aut A × Aut B) :
    (autHom A B p).asIso.inv =
      PaperLib.AlgebraicGeometry.AbelianVariety.prod.map p.1.asIso.inv p.2.asIso.inv := rfl

/-- Projecting `prod.autHom A B p` onto the first factor intertwines with `p.1`. -/
@[reassoc]
theorem autHom_asIso_hom_fst (A B : AbelianVariety K) (p : Aut A × Aut B) :
    (autHom A B p).asIso.hom ≫ fst A B = fst A B ≫ p.1.asIso.hom :=
  PaperLib.AlgebraicGeometry.AbelianVariety.prod.map_fst _ _

/-- Projecting `prod.autHom A B p` onto the second factor intertwines with `p.2`. -/
@[reassoc]
theorem autHom_asIso_hom_snd (A B : AbelianVariety K) (p : Aut A × Aut B) :
    (autHom A B p).asIso.hom ≫ snd A B = snd A B ≫ p.2.asIso.hom :=
  PaperLib.AlgebraicGeometry.AbelianVariety.prod.map_snd _ _

/-- Componentwise tangent action of `prod.autHom A B p` under `prodTangentLinearEquiv`. -/
theorem prodTangentLinearEquiv_tangentMap_autHom (A B : AbelianVariety K)
    (p : Aut A × Aut B) (w : (prod A B).TangentSpace) :
    prodTangentLinearEquiv A B (tangentMap (autHom A B p).asIso.hom w) =
      (tangentMap p.1.asIso.hom (prodTangentLinearEquiv A B w).1,
        tangentMap p.2.asIso.hom (prodTangentLinearEquiv A B w).2) :=
  prodTangentLinearEquiv_tangentMap_map _ _ w

@[simp]
theorem autHom_negOneAut_negOneAut (A B : AbelianVariety K) :
    autHom A B (negOneAut A, negOneAut B) = negOneAut (prod A B) := by
  apply Aut.ext; apply Iso.ext; apply hom_ext
  · rw [autHom_asIso_hom_fst, negOneAut_asIso_hom, negOneAut_asIso_hom, mulBy_comp]
  · rw [autHom_asIso_hom_snd, negOneAut_asIso_hom, negOneAut_asIso_hom, mulBy_comp]

end prod

section FactorInversion

variable {K : Type u} [Field K]

/-- The central-sign homomorphism `ℤˣ →* Aut A` sending `ε : ℤˣ` to `[ε]_A`. -/
@[expose]
def intUnitsAutHom (A : AbelianVariety K) : ℤˣ →* Aut A where
  toFun ε := Aut.of
    { hom := mulBy A (ε : ℤ)
      inv := mulBy A ((ε⁻¹ : ℤˣ) : ℤ)
      hom_inv_id := by rw [← mulBy_mul, Units.inv_mul, mulBy_one]
      inv_hom_id := by rw [← mulBy_mul, Units.mul_inv, mulBy_one] }
  map_one' := Aut.ext (Iso.ext (by simp))
  map_mul' ε₁ ε₂ := Aut.ext (Iso.ext (by simp [mulBy_mul]))

/-- Defining formula for `intUnitsAutHom`. -/
theorem intUnitsAutHom_def (A : AbelianVariety K) (ε : ℤˣ) :
    intUnitsAutHom A ε = Aut.of
      { hom := mulBy A (ε : ℤ)
        inv := mulBy A ((ε⁻¹ : ℤˣ) : ℤ)
        hom_inv_id := by rw [← mulBy_mul, Units.inv_mul, mulBy_one]
        inv_hom_id := by rw [← mulBy_mul, Units.mul_inv, mulBy_one] } := rfl

@[simp, grind =]
theorem intUnitsAutHom_asIso_hom (A : AbelianVariety K) (ε : ℤˣ) :
    (intUnitsAutHom A ε).asIso.hom = mulBy A (ε : ℤ) := rfl

@[simp, grind =]
theorem intUnitsAutHom_asIso_inv (A : AbelianVariety K) (ε : ℤˣ) :
    (intUnitsAutHom A ε).asIso.inv = mulBy A ((ε⁻¹ : ℤˣ) : ℤ) := rfl

@[simp]
theorem intUnitsAutHom_neg_one (A : AbelianVariety K) :
    intUnitsAutHom A (-1) = negOneAut A :=
  Aut.ext (Iso.ext (by simp))

/-- The `(ℤ/2ℤ) × (ℤ/2ℤ)` factor-inversion action `(ε₁, ε₂) ↦ [ε₁]_{E₁} × [ε₂]_{E₂}`. -/
@[expose]
def prodFactorInversionHom (E₁ E₂ : AbelianVariety K) :
    ULift.{u} (ℤˣ × ℤˣ) →* Aut (prod E₁ E₂) :=
  (prod.autHom E₁ E₂).comp <|
    ((intUnitsAutHom E₁).prodMap (intUnitsAutHom E₂)).comp MulEquiv.ulift.toMonoidHom

/-- Defining formula for `prodFactorInversionHom`. -/
theorem prodFactorInversionHom_def (E₁ E₂ : AbelianVariety K) (g : ULift.{u} (ℤˣ × ℤˣ)) :
    prodFactorInversionHom E₁ E₂ g =
      prod.autHom E₁ E₂ (intUnitsAutHom E₁ g.down.1, intUnitsAutHom E₂ g.down.2) := rfl

@[simp, grind =]
theorem prodFactorInversionHom_asIso_hom (E₁ E₂ : AbelianVariety K) (g : ULift.{u} (ℤˣ × ℤˣ)) :
    (prodFactorInversionHom E₁ E₂ g).asIso.hom =
      PaperLib.AlgebraicGeometry.AbelianVariety.prod.map
        (mulBy E₁ (g.down.1 : ℤ)) (mulBy E₂ (g.down.2 : ℤ)) := rfl

/-- Componentwise tangent action of `prodFactorInversionHom` under `prodTangentLinearEquiv`. -/
theorem prodTangentLinearEquiv_tangentMap_prodFactorInversionHom (E₁ E₂ : AbelianVariety K)
    (g : ULift.{u} (ℤˣ × ℤˣ)) (w : (prod E₁ E₂).TangentSpace) :
    prodTangentLinearEquiv E₁ E₂ (tangentMap (prodFactorInversionHom E₁ E₂ g).asIso.hom w) =
      (((g.down.1 : ℤ) : K) • (prodTangentLinearEquiv E₁ E₂ w).1,
        ((g.down.2 : ℤ) : K) • (prodTangentLinearEquiv E₁ E₂ w).2) := by
  rw [prodFactorInversionHom_asIso_hom, prod.prodTangentLinearEquiv_tangentMap_map,
    tangentMap_mulBy, tangentMap_mulBy, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.id_apply]

end FactorInversion

/-! ### Dimension bridges and genus one / genus two local moduli regularity -/

section DimensionBridges

variable {K : Type u} [Field K]

/-- Equivalence between `A.dim = n` and `Module.finrank K A.TangentSpace = n`. -/
theorem dim_eq_natCast_iff_finrank_tangentSpace (A : AbelianVariety K) (n : ℕ) :
    A.dim = (n : WithBot ℕ∞) ↔ Module.finrank K A.TangentSpace = n := by
  rw [← finrank_tangentSpace_eq_dim]
  exact_mod_cast Iff.rfl

/-- Equivalence between `(n : WithBot ℕ∞) ≤ A.dim` and `n ≤ Module.finrank K A.TangentSpace`. -/
theorem natCast_le_dim_iff_le_finrank_tangentSpace (A : AbelianVariety K) (n : ℕ) :
    (n : WithBot ℕ∞) ≤ A.dim ↔ n ≤ Module.finrank K A.TangentSpace := by
  rw [← finrank_tangentSpace_eq_dim]
  exact_mod_cast Iff.rfl

end DimensionBridges

section LowGenusRegularity

variable {K : Type u} [Field K] [CharZero K]

@[instance_reducible]
private def invertibleCardQuotientOfFinite {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] : Invertible (Nat.card (G ⧸ N) : K) :=
  let := Finite.of_surjective _ (QuotientGroup.mk'_surjective N)
  invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- **Genus one local moduli regularity (Igusa, global form).** Over a field `K` of characteristic
zero, for any finite group action `σ : G →* Aut A` on an abelian variety `A` with
`Module.finrank K A.TangentSpace = 1`, every point of `deformationQuotientScheme A σ` is regular. -/
theorem regularLocus_deformationQuotientScheme_eq_univ_of_finrank_eq_one
    {A : AbelianVariety K} (hA : Module.finrank K A.TangentSpace = 1)
    {G : Type u} [Group G] [Finite G] (σ : G →* Aut A) :
    (deformationQuotientScheme A σ).regularLocus = Set.univ := by
  let ρ₂ := polarizedDeformationRepresentation A σ
  have : Finite (G ⧸ ρ₂.ker) := Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  let : Invertible (Nat.card (G ⧸ ρ₂.ker) : K) := invertibleCardQuotientOfFinite _
  exact regularLocus_invariantQuotientScheme_eq_univ_of_pseudoreflectionSubgroup_sup_ker_eq_top ρ₂
    (pseudoreflectionSubgroup_sup_ker_sym2_eq_top_of_finrank_eq_one
      (tangentRepresentation A σ) hA)

/-- **Genus one local moduli regularity (Igusa, vertex form).** Over a field `K` of characteristic
zero, for any finite group action `σ : G →* Aut A` on an abelian variety `A` with
`Module.finrank K A.TangentSpace = 1`, the moduli vertex lies in the regular locus. -/
theorem deformationQuotientVertex_mem_regularLocus_of_finrank_eq_one
    {A : AbelianVariety K} (hA : Module.finrank K A.TangentSpace = 1)
    {G : Type u} [Group G] [Finite G] (σ : G →* Aut A) :
    deformationQuotientVertex A σ ∈ (deformationQuotientScheme A σ).regularLocus := by
  rw [regularLocus_deformationQuotientScheme_eq_univ_of_finrank_eq_one hA σ]
  exact Set.mem_univ _

/-- Genus-one global moduli regularity phrased in terms of `A.dim = 1`. -/
theorem regularLocus_deformationQuotientScheme_eq_univ_of_dim_eq_one
    {A : AbelianVariety K} (hA : A.dim = 1)
    {G : Type u} [Group G] [Finite G] (σ : G →* Aut A) :
    (deformationQuotientScheme A σ).regularLocus = Set.univ :=
  regularLocus_deformationQuotientScheme_eq_univ_of_finrank_eq_one
    ((dim_eq_natCast_iff_finrank_tangentSpace A 1).mp hA) σ

/-- Genus-one global moduli regularity for any elliptic Weierstrass curve. -/
theorem regularLocus_deformationQuotientScheme_toAbelianVariety_eq_univ
    (W : WeierstrassCurve K) [W.IsElliptic]
    {G : Type u} [Group G] [Finite G] (σ : G →* Aut W.toAbelianVariety) :
    (deformationQuotientScheme W.toAbelianVariety σ).regularLocus = Set.univ :=
  regularLocus_deformationQuotientScheme_eq_univ_of_finrank_eq_one
    (finrank_tangentSpace_toAbelianVariety W) σ

/-- Genus-one vertex regularity for any elliptic Weierstrass curve. -/
theorem deformationQuotientVertex_toAbelianVariety_mem_regularLocus
    (W : WeierstrassCurve K) [W.IsElliptic]
    {G : Type u} [Group G] [Finite G] (σ : G →* Aut W.toAbelianVariety) :
    deformationQuotientVertex W.toAbelianVariety σ ∈
      (deformationQuotientScheme W.toAbelianVariety σ).regularLocus :=
  deformationQuotientVertex_mem_regularLocus_of_finrank_eq_one
    (finrank_tangentSpace_toAbelianVariety W) σ

/-- **Genus two local moduli regularity (Igusa–Gottschling, subgroup-join form).** Over a field `K`
of characteristic zero, for a finite group action `σ : G →* Aut A` on an abelian variety `A` with
`Module.finrank K A.TangentSpace = 2`, the moduli vertex lies in the regular locus if and only if
the subgroups generated by `{g | d(σ(g))₀ ∈ {±id}}` and by the involutive reflections have join
equal to `⊤`. -/
theorem deformationQuotientVertex_mem_regularLocus_iff_closure_sup_of_finrank_eq_two
    {A : AbelianVariety K} (hA : Module.finrank K A.TangentSpace = 2)
    {G : Type u} [Group G] [Finite G] (σ : G →* Aut A) :
    deformationQuotientVertex A σ ∈ (deformationQuotientScheme A σ).regularLocus ↔
      Subgroup.closure
          {g : G |
            tangentMap (σ g).asIso.hom = LinearMap.id ∨
              tangentMap (σ g).asIso.hom = -LinearMap.id} ⊔
        Subgroup.closure
          {g : G |
            tangentMap (σ g).asIso.hom ∘ₗ tangentMap (σ g).asIso.hom = LinearMap.id ∧
              tangentMap (σ g).asIso.hom ≠ LinearMap.id ∧
              tangentMap (σ g).asIso.hom ≠ -LinearMap.id} = ⊤ := by
  let ρ := tangentRepresentation A σ
  change (polarizedDeformationRepresentation A σ).invariantQuotientVertex ∈
      (polarizedDeformationRepresentation A σ).invariantQuotientScheme.regularLocus ↔ _
  rw [(polarizedDeformationRepresentation A σ).invariantQuotientVertex_mem_regularLocus_iff,
    polarizedDeformationRepresentation_def]
  have hP :=
    pseudoreflectionSubgroup_symmetricAlgebraHomogeneous_two_eq_of_finrank_eq_two ρ two_ne_zero hA
  have hK : (ρ.symmetricAlgebraHomogeneous 2).ker =
      Subgroup.closure {g : G | ρ g = LinearMap.id ∨ ρ g = -LinearMap.id} := by
    rw [← ker_symmetricAlgebraHomogeneous_two_eq ρ, Subgroup.closure_eq]
  rw [hP, hK, sup_comm]
  simp only [ρ, tangentRepresentation_apply]

/-- **Genus two local moduli regularity (Igusa–Gottschling).** Over a field `K` of characteristic
zero, for a finite group action `σ : G →* Aut A` on an abelian variety `A` with
`Module.finrank K A.TangentSpace = 2`, the moduli vertex lies in the regular locus if and only if
`G` is generated by `{g | d(σ(g))₀ ∈ {±id}}` together with the involutive reflections
(`d(σ(g))₀² = id` and `d(σ(g))₀ ∉ {±id}`). -/
theorem deformationQuotientVertex_mem_regularLocus_iff_of_finrank_eq_two
    {A : AbelianVariety K} (hA : Module.finrank K A.TangentSpace = 2)
    {G : Type u} [Group G] [Finite G] (σ : G →* Aut A) :
    deformationQuotientVertex A σ ∈ (deformationQuotientScheme A σ).regularLocus ↔
      Subgroup.closure
        ({g : G |
            tangentMap (σ g).asIso.hom = LinearMap.id ∨
              tangentMap (σ g).asIso.hom = -LinearMap.id} ∪
          {g : G |
            tangentMap (σ g).asIso.hom ∘ₗ tangentMap (σ g).asIso.hom = LinearMap.id ∧
              tangentMap (σ g).asIso.hom ≠ LinearMap.id ∧
              tangentMap (σ g).asIso.hom ≠ -LinearMap.id}) = ⊤ := by
  rw [deformationQuotientVertex_mem_regularLocus_iff_closure_sup_of_finrank_eq_two hA σ,
    Subgroup.closure_union]

/-- Genus-two Igusa–Gottschling vertex regularity phrased in terms of `A.dim = 2`. -/
theorem deformationQuotientVertex_mem_regularLocus_iff_of_dim_eq_two
    {A : AbelianVariety K} (hA : A.dim = 2)
    {G : Type u} [Group G] [Finite G] (σ : G →* Aut A) :
    deformationQuotientVertex A σ ∈ (deformationQuotientScheme A σ).regularLocus ↔
      Subgroup.closure
        ({g : G |
            tangentMap (σ g).asIso.hom = LinearMap.id ∨
              tangentMap (σ g).asIso.hom = -LinearMap.id} ∪
          {g : G |
            tangentMap (σ g).asIso.hom ∘ₗ tangentMap (σ g).asIso.hom = LinearMap.id ∧
              tangentMap (σ g).asIso.hom ≠ LinearMap.id ∧
              tangentMap (σ g).asIso.hom ≠ -LinearMap.id}) = ⊤ :=
  deformationQuotientVertex_mem_regularLocus_iff_of_finrank_eq_two
    ((dim_eq_natCast_iff_finrank_tangentSpace A 2).mp hA) σ

private lemma tangent_prodFactorInversion_neg_one_one {E₁ E₂ : AbelianVariety K}
    (hE₁ : Module.finrank K E₁.TangentSpace = 1) (hE₂ : Module.finrank K E₂.TangentSpace = 1) :
    let g₀ : ULift.{u} (ℤˣ × ℤˣ) := ULift.up (-1, 1)
    tangentMap (prodFactorInversionHom E₁ E₂ g₀).asIso.hom ∘ₗ
        tangentMap (prodFactorInversionHom E₁ E₂ g₀).asIso.hom = LinearMap.id ∧
      tangentMap (prodFactorInversionHom E₁ E₂ g₀).asIso.hom ≠ LinearMap.id ∧
      tangentMap (prodFactorInversionHom E₁ E₂ g₀).asIso.hom ≠ -LinearMap.id := by
  intro g₀
  have : Nontrivial E₁.TangentSpace :=
    Module.nontrivial_of_finrank_pos (R := K) (by omega : 0 < Module.finrank K E₁.TangentSpace)
  have : Nontrivial E₂.TangentSpace :=
    Module.nontrivial_of_finrank_pos (R := K) (by omega : 0 < Module.finrank K E₂.TangentSpace)
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : E₁.TangentSpace)
  obtain ⟨v₂, hv₂⟩ := exists_ne (0 : E₂.TangentSpace)
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext; intro w; apply (prodTangentLinearEquiv E₁ E₂).injective
    rw [LinearMap.comp_apply, prodTangentLinearEquiv_tangentMap_prodFactorInversionHom,
      prodTangentLinearEquiv_tangentMap_prodFactorInversionHom, LinearMap.id_apply]
    ext <;> simp [g₀]
  · intro hid
    have h := congrArg Prod.fst <| congrArg (prodTangentLinearEquiv E₁ E₂) <|
      LinearMap.congr_fun hid ((prodTangentLinearEquiv E₁ E₂).symm (v₁, 0))
    rw [prodTangentLinearEquiv_tangentMap_prodFactorInversionHom, LinearMap.id_apply,
      LinearEquiv.apply_symm_apply] at h
    simp only [g₀, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul] at h
    exact (smul_eq_zero.mp (two_smul K v₁ ▸ add_eq_zero_iff_neg_eq.mpr h)).elim two_ne_zero hv₁
  · intro hnid
    have h := congrArg Prod.snd <| congrArg (prodTangentLinearEquiv E₁ E₂) <|
      LinearMap.congr_fun hnid ((prodTangentLinearEquiv E₁ E₂).symm (0, v₂))
    rw [prodTangentLinearEquiv_tangentMap_prodFactorInversionHom, LinearMap.neg_apply,
      LinearMap.id_apply, map_neg, LinearEquiv.apply_symm_apply, Prod.snd_neg] at h
    simp only [g₀, Units.val_one, Int.cast_one, one_smul] at h
    exact (smul_eq_zero.mp (two_smul K v₂ ▸ add_eq_zero_iff_eq_neg.mpr h)).elim two_ne_zero hv₂

/-- **Elliptic-product Humbert nontriviality.** For any two `1`-dimensional abelian varieties `E₁`
and `E₂` over a characteristic-zero field `K`, the `(ℤ/2ℤ) × (ℤ/2ℤ)` factor-inversion action acts
nontrivially on the polarized first-order deformation space `Sym²_K T₀(E₁ × E₂)`. -/
theorem exists_polarizedDeformationRepresentation_prodFactorInversionHom_ne_id
    {E₁ E₂ : AbelianVariety K}
    (hE₁ : Module.finrank K E₁.TangentSpace = 1) (hE₂ : Module.finrank K E₂.TangentSpace = 1) :
    ∃ g : ULift.{u} (ℤˣ × ℤˣ),
      polarizedDeformationRepresentation (prod E₁ E₂) (prodFactorInversionHom E₁ E₂) g ≠
        LinearMap.id := by
  refine ⟨ULift.up (-1, 1), fun hid ↦ ?_⟩
  obtain ⟨-, hne1, hnen1⟩ := tangent_prodFactorInversion_neg_one_one hE₁ hE₂
  have hmem : (ULift.up (-1, 1) : ULift.{u} (ℤˣ × ℤˣ)) ∈
      (polarizedDeformationRepresentation (prod E₁ E₂) (prodFactorInversionHom E₁ E₂)).ker := by
    rwa [MonoidHom.mem_ker, Module.End.one_eq_id]
  exact (mem_ker_polarizedDeformationRepresentation_iff _ _ |>.mp hmem).elim hne1 hnen1

/-- Monoid-homomorphism form of elliptic-product Humbert nontriviality on `Sym²_K T₀(E₁ × E₂)`. -/
theorem polarizedDeformationRepresentation_prodFactorInversionHom_ne_one
    {E₁ E₂ : AbelianVariety K}
    (hE₁ : Module.finrank K E₁.TangentSpace = 1) (hE₂ : Module.finrank K E₂.TangentSpace = 1) :
    polarizedDeformationRepresentation (prod E₁ E₂) (prodFactorInversionHom E₁ E₂) ≠ 1 := by
  intro h1
  obtain ⟨g, hg⟩ := exists_polarizedDeformationRepresentation_prodFactorInversionHom_ne_id hE₁ hE₂
  exact hg (by rw [h1, MonoidHom.one_apply, Module.End.one_eq_id])

/-- **Elliptic-product Humbert global regularity.** For any two `1`-dimensional abelian varieties
`E₁` and `E₂` over a characteristic-zero field `K`, the local moduli quotient of `E₁ × E₂` by the
`(ℤ/2ℤ) × (ℤ/2ℤ)` factor-inversion action is globally regular, with regular moduli vertex. -/
theorem regularLocus_deformationQuotientScheme_prodFactorInversionHom
    {E₁ E₂ : AbelianVariety K}
    (hE₁ : Module.finrank K E₁.TangentSpace = 1) (hE₂ : Module.finrank K E₂.TangentSpace = 1) :
    (deformationQuotientScheme (prod E₁ E₂) (prodFactorInversionHom E₁ E₂)).regularLocus =
        Set.univ ∧
      deformationQuotientVertex (prod E₁ E₂) (prodFactorInversionHom E₁ E₂) ∈
        (deformationQuotientScheme (prod E₁ E₂) (prodFactorInversionHom E₁ E₂)).regularLocus := by
  let σ := prodFactorInversionHom E₁ E₂
  let ρ := tangentRepresentation (prod E₁ E₂) σ
  let ρ₂ := polarizedDeformationRepresentation (prod E₁ E₂) σ
  have hdim : Module.finrank K (prod E₁ E₂).TangentSpace = 2 := by
    rw [finrank_tangentSpace_prod, hE₁, hE₂]
  have hg₀ := tangent_prodFactorInversion_neg_one_one hE₁ hE₂
  have hg₀_mem : (ULift.up (-1, 1) : ULift.{u} (ℤˣ × ℤˣ)) ∈ ρ₂.pseudoreflectionSubgroup := by
    change (ULift.up (-1, 1) : ULift.{u} (ℤˣ × ℤˣ)) ∈
      (ρ.symmetricAlgebraHomogeneous 2).pseudoreflectionSubgroup
    rw [pseudoreflectionSubgroup_symmetricAlgebraHomogeneous_two_eq_of_finrank_eq_two
      ρ two_ne_zero hdim]
    refine Subgroup.subset_closure ?_
    simp only [Set.mem_ofPred_eq, ρ, tangentRepresentation_apply]
    exact hg₀
  have hgn_mem : (ULift.up (-1, -1) : ULift.{u} (ℤˣ × ℤˣ)) ∈ ρ₂.ker := by
    change (ULift.up (-1, -1) : ULift.{u} (ℤˣ × ℤˣ)) ∈
      (polarizedDeformationRepresentation (prod E₁ E₂) σ).ker
    rw [mem_ker_polarizedDeformationRepresentation_iff]
    right; apply LinearMap.ext; intro w; apply (prodTangentLinearEquiv E₁ E₂).injective
    rw [prodTangentLinearEquiv_tangentMap_prodFactorInversionHom, LinearMap.neg_apply,
      LinearMap.id_apply, map_neg]
    ext <;> simp
  have hsup : ρ₂.pseudoreflectionSubgroup ⊔ ρ₂.ker = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨⟨u₁, u₂⟩⟩ _
    rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or u₂ with rfl | rfl
    · exact one_mem _
    · have hmul : (ULift.up (1, -1) : ULift.{u} (ℤˣ × ℤˣ)) =
          ULift.up (-1, -1) * ULift.up (-1, 1) := by ext <;> decide
      exact hmul ▸ mul_mem (Subgroup.mem_sup_right hgn_mem) (Subgroup.mem_sup_left hg₀_mem)
    · exact Subgroup.mem_sup_left hg₀_mem
    · exact Subgroup.mem_sup_right hgn_mem
  have : Finite (ULift.{u} (ℤˣ × ℤˣ) ⧸ ρ₂.ker) :=
    Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  let : Invertible (Nat.card (ULift.{u} (ℤˣ × ℤˣ) ⧸ ρ₂.ker) : K) :=
    invertibleCardQuotientOfFinite _
  have huniv : (deformationQuotientScheme (prod E₁ E₂) σ).regularLocus = Set.univ :=
    regularLocus_invariantQuotientScheme_eq_univ_of_pseudoreflectionSubgroup_sup_ker_eq_top ρ₂ hsup
  exact ⟨huniv, huniv ▸ Set.mem_univ _⟩

/-- **Elliptic-product Humbert regularity for Weierstrass elliptic curves.** For any two elliptic
curves `W₁` and `W₂` over a characteristic-zero field `K`, the `(ℤ/2ℤ) × (ℤ/2ℤ)` factor-inversion
action on `W₁.toAbelianVariety × W₂.toAbelianVariety` acts nontrivially on `Sym²_K T₀(E₁ × E₂)`,
yet its local moduli quotient is globally regular and regular at the moduli vertex. -/
theorem weierstrassProdFactorInversion_nontrivial_and_regular
    (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic] :
    polarizedDeformationRepresentation (prod W₁.toAbelianVariety W₂.toAbelianVariety)
        (prodFactorInversionHom W₁.toAbelianVariety W₂.toAbelianVariety) ≠ 1 ∧
      (deformationQuotientScheme (prod W₁.toAbelianVariety W₂.toAbelianVariety)
          (prodFactorInversionHom W₁.toAbelianVariety W₂.toAbelianVariety)).regularLocus =
        Set.univ ∧
      deformationQuotientVertex (prod W₁.toAbelianVariety W₂.toAbelianVariety)
          (prodFactorInversionHom W₁.toAbelianVariety W₂.toAbelianVariety) ∈
        (deformationQuotientScheme (prod W₁.toAbelianVariety W₂.toAbelianVariety)
          (prodFactorInversionHom W₁.toAbelianVariety W₂.toAbelianVariety)).regularLocus :=
  ⟨polarizedDeformationRepresentation_prodFactorInversionHom_ne_one
      (finrank_tangentSpace_toAbelianVariety W₁) (finrank_tangentSpace_toAbelianVariety W₂),
    regularLocus_deformationQuotientScheme_prodFactorInversionHom
      (finrank_tangentSpace_toAbelianVariety W₁) (finrank_tangentSpace_toAbelianVariety W₂)⟩

end LowGenusRegularity

/-! ### The Rauch–Popp singular locus theorem for abelian moduli -/

section RauchPoppModuli

/-- **Rauch–Popp pseudoreflection vanishing for abelian moduli.** Over an arbitrary field `K`
(without characteristic restrictions), for any abelian variety `A` with
`3 ≤ Module.finrank K A.TangentSpace` and any group action `σ : G →* Aut A`, the pseudoreflection
subgroup of `polarizedDeformationRepresentation A σ` is trivial. -/
theorem pseudoreflectionSubgroup_polarizedDeformationRepresentation_eq_bot
    {K : Type u} [Field K] {A : AbelianVariety K} (hA : 3 ≤ Module.finrank K A.TangentSpace)
    {G : Type u} [Group G] (σ : G →* Aut A) :
    (polarizedDeformationRepresentation A σ).pseudoreflectionSubgroup = ⊥ :=
  pseudoreflectionSubgroup_sym2_eq_bot_of_three_le_finrank
    (tangentRepresentation A σ) hA

/-- Any `g : G` with `σ g = negOneAut A` lies in `(polarizedDeformationRepresentation A σ).ker`. -/
theorem mem_ker_polarizedDeformationRepresentation_of_eq_negOneAut
    {K : Type u} [Field K] {A : AbelianVariety K}
    {G : Type u} [Group G] (σ : G →* Aut A) {g : G} (hg : σ g = negOneAut A) :
    g ∈ (polarizedDeformationRepresentation A σ).ker := by
  rw [mem_ker_polarizedDeformationRepresentation_iff, hg, negOneAut_asIso_hom,
    tangentMap_mulBy_neg_one]
  exact Or.inr rfl

/-- **Rauch–Popp singular locus theorem (regular-locus form).** Over a field `K` of characteristic
zero, for a finite group action `σ : G →* Aut A` on an abelian variety `A` with
`3 ≤ Module.finrank K A.TangentSpace`, the moduli vertex lies in the regular locus if and only if
every `g : G` acts on `T₀(A)` as `LinearMap.id` or `-LinearMap.id`. -/
theorem deformationQuotientVertex_mem_regularLocus_iff_of_three_le_finrank
    {K : Type u} [Field K] [CharZero K] {A : AbelianVariety K}
    (hA : 3 ≤ Module.finrank K A.TangentSpace)
    {G : Type u} [Group G] [Finite G] (σ : G →* Aut A) :
    deformationQuotientVertex A σ ∈ (deformationQuotientScheme A σ).regularLocus ↔
      ∀ g : G,
        tangentMap (σ g).asIso.hom = LinearMap.id ∨
          tangentMap (σ g).asIso.hom = -LinearMap.id := by
  change (polarizedDeformationRepresentation A σ).invariantQuotientVertex ∈
      (polarizedDeformationRepresentation A σ).invariantQuotientScheme.regularLocus ↔ _
  rw [(polarizedDeformationRepresentation A σ).invariantQuotientVertex_mem_regularLocus_iff,
    polarizedDeformationRepresentation_def,
    pseudoreflectionSubgroup_sup_ker_sym2_eq_top_iff_of_three_le_finrank
      (tangentRepresentation A σ) hA]
  exact forall_congr' fun g ↦ by rw [tangentRepresentation_apply]

/-- **Rauch–Popp singular locus theorem (singular-locus form).** Over a field `K` of characteristic
zero, for a finite group action `σ : G →* Aut A` on an abelian variety `A` with
`3 ≤ Module.finrank K A.TangentSpace`, the moduli vertex is singular (outside `regularLocus`) if
and only if there exists `g : G` whose tangent differential is neither `id` nor `-id`. -/
theorem deformationQuotientVertex_notMem_regularLocus_iff_of_three_le_finrank
    {K : Type u} [Field K] [CharZero K] {A : AbelianVariety K}
    (hA : 3 ≤ Module.finrank K A.TangentSpace)
    {G : Type u} [Group G] [Finite G] (σ : G →* Aut A) :
    deformationQuotientVertex A σ ∉ (deformationQuotientScheme A σ).regularLocus ↔
      ∃ g : G,
        tangentMap (σ g).asIso.hom ≠ LinearMap.id ∧
          tangentMap (σ g).asIso.hom ≠ -LinearMap.id := by
  rw [deformationQuotientVertex_mem_regularLocus_iff_of_three_le_finrank hA σ]
  push Not
  rfl

/-- Rauch–Popp vertex regularity theorem phrased in terms of `3 ≤ A.dim`. -/
theorem deformationQuotientVertex_mem_regularLocus_iff_of_three_le_dim
    {K : Type u} [Field K] [CharZero K] {A : AbelianVariety K} (hA : 3 ≤ A.dim)
    {G : Type u} [Group G] [Finite G] (σ : G →* Aut A) :
    deformationQuotientVertex A σ ∈ (deformationQuotientScheme A σ).regularLocus ↔
      ∀ g : G,
        tangentMap (σ g).asIso.hom = LinearMap.id ∨
          tangentMap (σ g).asIso.hom = -LinearMap.id :=
  deformationQuotientVertex_mem_regularLocus_iff_of_three_le_finrank
    ((natCast_le_dim_iff_le_finrank_tangentSpace A 3).mp hA) σ

/-- **Rauch–Popp singular locus theorem under tangent faithfulness (regular-locus form).** If
`autTangentRepresentation A` is injective on the subgroup of `Aut A` generated by `Set.range σ` and
`negOneAut A`, then in genus at least `3` over a characteristic-zero field, the moduli vertex is
regular if and only if `σ g = 1` or `σ g = negOneAut A` for every `g : G`. -/
theorem deformationQuotientVertex_mem_regularLocus_iff_of_three_le_finrank_of_injOn
    {K : Type u} [Field K] [CharZero K] {A : AbelianVariety K}
    (hA : 3 ≤ Module.finrank K A.TangentSpace)
    {G : Type u} [Group G] [Finite G] (σ : G →* Aut A)
    (hinj : Set.InjOn (autTangentRepresentation A)
      (Subgroup.closure (Set.range σ ∪ {negOneAut A}) : Set (Aut A))) :
    deformationQuotientVertex A σ ∈ (deformationQuotientScheme A σ).regularLocus ↔
      ∀ g : G, σ g = 1 ∨ σ g = negOneAut A := by
  rw [deformationQuotientVertex_mem_regularLocus_iff_of_three_le_finrank hA σ]
  refine forall_congr' fun g ↦ ?_
  have hg_mem : σ g ∈ (Subgroup.closure (Set.range σ ∪ {negOneAut A}) : Set (Aut A)) :=
    Subgroup.subset_closure (Set.mem_union_left _ ⟨g, rfl⟩)
  have h1_mem : (1 : Aut A) ∈ (Subgroup.closure (Set.range σ ∪ {negOneAut A}) : Set (Aut A)) :=
    one_mem _
  have hn_mem : negOneAut A ∈ (Subgroup.closure (Set.range σ ∪ {negOneAut A}) : Set (Aut A)) :=
    Subgroup.subset_closure (Set.mem_union_right _ rfl)
  refine ⟨fun h ↦ h.imp (fun h1 ↦ hinj hg_mem h1_mem ?_) (fun hn ↦ hinj hg_mem hn_mem ?_), ?_⟩
  · rw [autTangentRepresentation_apply, h1, map_one, Module.End.one_eq_id]
  · rw [autTangentRepresentation_apply, hn, autTangentRepresentation_negOneAut]
  · rintro (h1 | hn)
    · exact Or.inl (h1 ▸ tangentMap_id A)
    · exact Or.inr (by rw [hn, negOneAut_asIso_hom, tangentMap_mulBy_neg_one])

/-- **Rauch–Popp singular locus theorem under tangent faithfulness (singular-locus form).** If
`autTangentRepresentation A` is injective on the subgroup of `Aut A` generated by `Set.range σ` and
`negOneAut A`, then in genus at least `3` over a characteristic-zero field, the moduli vertex lies
in the singular locus if and only if there exists `g : G` with `σ g ≠ 1` and `σ g ≠ negOneAut A`. -/
theorem deformationQuotientVertex_notMem_regularLocus_iff_of_three_le_finrank_of_injOn
    {K : Type u} [Field K] [CharZero K] {A : AbelianVariety K}
    (hA : 3 ≤ Module.finrank K A.TangentSpace)
    {G : Type u} [Group G] [Finite G] (σ : G →* Aut A)
    (hinj : Set.InjOn (autTangentRepresentation A)
      (Subgroup.closure (Set.range σ ∪ {negOneAut A}) : Set (Aut A))) :
    deformationQuotientVertex A σ ∉ (deformationQuotientScheme A σ).regularLocus ↔
      ∃ g : G, σ g ≠ 1 ∧ σ g ≠ negOneAut A := by
  rw [deformationQuotientVertex_mem_regularLocus_iff_of_three_le_finrank_of_injOn hA σ hinj]
  push Not
  rfl

end RauchPoppModuli

/-! ### Genus-three elliptic-product singular witness vs. genus-two smoothness over `ℚ` -/

section RationalEllipticProductWitnesses

/-- The lemniscate elliptic Weierstrass curve $Y^2 = X^3 - X$ over `ℚ`. -/
@[expose]
def lemniscateCurveRat : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

/-- Defining equation for `lemniscateCurveRat`. -/
theorem lemniscateCurveRat_def :
    lemniscateCurveRat = (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ) := rfl

/-- The discriminant of `lemniscateCurveRat` ($Y^2 = X^3 - X$) is `64`. -/
@[simp]
theorem delta_lemniscateCurveRat : lemniscateCurveRat.Δ = 64 := by
  norm_num [lemniscateCurveRat, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- `lemniscateCurveRat` is an elliptic curve over `ℚ` since `Δ = 64` is a unit in `ℚ`. -/
instance instIsEllipticLemniscateCurveRat : lemniscateCurveRat.IsElliptic :=
  ⟨by rw [delta_lemniscateCurveRat]; norm_num⟩

/-- The `1`-dimensional abelian variety over `ℚ` attached to `lemniscateCurveRat`. -/
@[expose]
def lemniscateAbelianVariety : AbelianVariety ℚ := lemniscateCurveRat.toAbelianVariety

/-- Defining equation for `lemniscateAbelianVariety`. -/
theorem lemniscateAbelianVariety_def :
    lemniscateAbelianVariety = lemniscateCurveRat.toAbelianVariety := rfl

@[simp]
theorem finrank_tangentSpace_lemniscateAbelianVariety :
    Module.finrank ℚ lemniscateAbelianVariety.TangentSpace = 1 :=
  finrank_tangentSpace_toAbelianVariety lemniscateCurveRat

/-- The `2`-dimensional product abelian surface `E ×_ℚ E` of `lemniscateAbelianVariety`. -/
@[expose]
def lemniscateProdTwo : AbelianVariety ℚ :=
  prod lemniscateAbelianVariety lemniscateAbelianVariety

/-- Defining equation for `lemniscateProdTwo`. -/
theorem lemniscateProdTwo_def :
    lemniscateProdTwo = prod lemniscateAbelianVariety lemniscateAbelianVariety := rfl

@[simp]
theorem finrank_tangentSpace_lemniscateProdTwo :
    Module.finrank ℚ lemniscateProdTwo.TangentSpace = 2 := by
  rw [lemniscateProdTwo_def, finrank_tangentSpace_prod,
    finrank_tangentSpace_lemniscateAbelianVariety]

/-- The `3`-dimensional product abelian threefold `(E ×_ℚ E) ×_ℚ E`. -/
@[expose]
def lemniscateProdThree : AbelianVariety ℚ :=
  prod lemniscateProdTwo lemniscateAbelianVariety

/-- Defining equation for `lemniscateProdThree`. -/
theorem lemniscateProdThree_def :
    lemniscateProdThree = prod lemniscateProdTwo lemniscateAbelianVariety := rfl

@[simp]
theorem finrank_tangentSpace_lemniscateProdThree :
    Module.finrank ℚ lemniscateProdThree.TangentSpace = 3 := by
  rw [lemniscateProdThree_def, finrank_tangentSpace_prod, finrank_tangentSpace_lemniscateProdTwo,
    finrank_tangentSpace_lemniscateAbelianVariety]

/-- The `ℤˣ = {±1}` action on `lemniscateProdTwo = E ×_ℚ E` sending `-1` to `[-1]_E × id_E`. -/
@[expose]
def lemniscateSigmaTwo : ℤˣ →* Aut lemniscateProdTwo :=
  (prod.autHom lemniscateAbelianVariety lemniscateAbelianVariety).comp <|
    (intUnitsAutHom lemniscateAbelianVariety).prod (1 : ℤˣ →* Aut lemniscateAbelianVariety)

/-- Defining equation for `lemniscateSigmaTwo`. -/
theorem lemniscateSigmaTwo_def (ε : ℤˣ) :
    lemniscateSigmaTwo ε =
      prod.autHom lemniscateAbelianVariety lemniscateAbelianVariety
        (intUnitsAutHom lemniscateAbelianVariety ε, 1) := rfl

@[simp]
theorem lemniscateSigmaTwo_neg_one :
    lemniscateSigmaTwo (-1) =
      prod.autHom lemniscateAbelianVariety lemniscateAbelianVariety
        (negOneAut lemniscateAbelianVariety, 1) := by
  rw [lemniscateSigmaTwo_def, intUnitsAutHom_neg_one]

/-- The `ℤˣ`-action on `lemniscateProdThree` sending `-1` to `([-1]_E × id_E) × id_E`. -/
@[expose]
def lemniscateSigmaThree : ℤˣ →* Aut lemniscateProdThree :=
  (prod.autHom lemniscateProdTwo lemniscateAbelianVariety).comp <|
    lemniscateSigmaTwo.prod (1 : ℤˣ →* Aut lemniscateAbelianVariety)

/-- Defining equation for `lemniscateSigmaThree`. -/
theorem lemniscateSigmaThree_def (ε : ℤˣ) :
    lemniscateSigmaThree ε =
      prod.autHom lemniscateProdTwo lemniscateAbelianVariety (lemniscateSigmaTwo ε, 1) := rfl

@[simp]
theorem lemniscateSigmaThree_neg_one :
    lemniscateSigmaThree (-1) =
      prod.autHom lemniscateProdTwo lemniscateAbelianVariety
        (prod.autHom lemniscateAbelianVariety lemniscateAbelianVariety
          (negOneAut lemniscateAbelianVariety, 1), 1) := by
  rw [lemniscateSigmaThree_def, lemniscateSigmaTwo_neg_one]

private lemma tangent_lemniscateSigmaTwo_neg_one :
    tangentMap (lemniscateSigmaTwo (-1)).asIso.hom ∘ₗ
        tangentMap (lemniscateSigmaTwo (-1)).asIso.hom = LinearMap.id ∧
      tangentMap (lemniscateSigmaTwo (-1)).asIso.hom ≠ LinearMap.id ∧
      tangentMap (lemniscateSigmaTwo (-1)).asIso.hom ≠ -LinearMap.id := by
  have h1 := finrank_tangentSpace_lemniscateAbelianVariety
  have hg := tangent_prodFactorInversion_neg_one_one h1 h1
  have heq : lemniscateSigmaTwo (-1) =
      prodFactorInversionHom lemniscateAbelianVariety lemniscateAbelianVariety
        (ULift.up (-1, 1)) := by
    apply Aut.ext; apply Iso.ext
    change (prod.autHom lemniscateAbelianVariety lemniscateAbelianVariety
        (intUnitsAutHom lemniscateAbelianVariety (-1), 1)).asIso.hom =
      (prodFactorInversionHom lemniscateAbelianVariety lemniscateAbelianVariety
        (ULift.up (-1, 1))).asIso.hom
    rw [prod.autHom_asIso_hom, prodFactorInversionHom_asIso_hom, intUnitsAutHom_asIso_hom]
    simp
  rwa [heq]

/-- `lemniscateSigmaTwo` acts nontrivially on `Sym²_ℚ T₀(E ×_ℚ E)`. -/
theorem polarizedDeformationRepresentation_lemniscateSigmaTwo_ne_one :
    polarizedDeformationRepresentation lemniscateProdTwo lemniscateSigmaTwo ≠ 1 := by
  intro h1
  obtain ⟨-, hne1, hnen1⟩ := tangent_lemniscateSigmaTwo_neg_one
  have hmem : (-1 : ℤˣ) ∈
      (polarizedDeformationRepresentation lemniscateProdTwo lemniscateSigmaTwo).ker := by
    rw [MonoidHom.mem_ker, h1, MonoidHom.one_apply]
  exact (mem_ker_polarizedDeformationRepresentation_iff _ _ |>.mp hmem).elim hne1 hnen1

private lemma fract_vec2_half_zero :
    (∀ i : Fin 2, Int.fract ((![1 / 2, 0] : Fin 2 → ℚ) i) = 0 ∨
        Int.fract ((![1 / 2, 0] : Fin 2 → ℚ) i) = 1 / 2) ∧
      (Finset.univ.filter fun i : Fin 2 ↦
        Int.fract ((![1 / 2, 0] : Fin 2 → ℚ) i) = 1 / 2).card = 1 := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  have hset : (Finset.univ.filter fun i : Fin 2 ↦
      Int.fract ((![1 / 2, 0] : Fin 2 → ℚ) i) = 1 / 2) = {0} := by
    ext i; fin_cases i <;> norm_num
  rw [hset, Finset.card_singleton]

private lemma fract_vec3_half_zero_zero :
    (∀ i : Fin 3, Int.fract ((![1 / 2, 0, 0] : Fin 3 → ℚ) i) = 0 ∨
        Int.fract ((![1 / 2, 0, 0] : Fin 3 → ℚ) i) = 1 / 2) ∧
      (Finset.univ.filter fun i : Fin 3 ↦
        Int.fract ((![1 / 2, 0, 0] : Fin 3 → ℚ) i) = 1 / 2).card = 1 := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  have hset : (Finset.univ.filter fun i : Fin 3 ↦
      Int.fract ((![1 / 2, 0, 0] : Fin 3 → ℚ) i) = 1 / 2) = {0} := by
    ext i; fin_cases i <;> norm_num
  rw [hset, Finset.card_singleton]

/-- **Genus-two elliptic-product smoothness and subcanonical symmetric-square age.** On
`lemniscateProdTwo` (`dim = 2`), the moduli vertex lies in the regular locus of
`deformationQuotientScheme`, and the phase profile `(1 / 2, 0)` has symmetric-square age
`1 / 2 < 1`. -/
theorem lemniscateProdTwo_regular_and_sym2Age :
    Module.finrank ℚ lemniscateProdTwo.TangentSpace = 2 ∧
      deformationQuotientVertex lemniscateProdTwo lemniscateSigmaTwo ∈
        (deformationQuotientScheme lemniscateProdTwo lemniscateSigmaTwo).regularLocus ∧
      sym2Age (![1 / 2, 0] : Fin 2 → ℚ) = 1 / 2 ∧
      sym2Age (![1 / 2, 0] : Fin 2 → ℚ) < 1 := by
  have hage : sym2Age (![1 / 2, 0] : Fin 2 → ℚ) = 1 / 2 := by
    obtain ⟨hθ, hcard⟩ := fract_vec2_half_zero
    rw [sym2Age_of_fract_mem_zero_half hθ, hcard, Fintype.card_fin]
    norm_num
  refine ⟨finrank_tangentSpace_lemniscateProdTwo, ?_, hage, by linarith⟩
  rw [deformationQuotientVertex_mem_regularLocus_iff_of_finrank_eq_two
    finrank_tangentSpace_lemniscateProdTwo lemniscateSigmaTwo, eq_top_iff]
  intro u _
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_mem _
  · exact Subgroup.subset_closure (Set.mem_union_right _ tangent_lemniscateSigmaTwo_neg_one)

/-- **Genus-three elliptic-product singular witness and crepant canonical symmetric-square age.**
On `lemniscateProdThree` (`dim = 3`), the moduli vertex lies outside `regularLocus` (in the
singular locus), while the phase profile `(1 / 2, 0, 0)` has symmetric-square age `1`. -/
theorem lemniscateProdThree_singular_and_sym2Age :
    Module.finrank ℚ lemniscateProdThree.TangentSpace = 3 ∧
      deformationQuotientVertex lemniscateProdThree lemniscateSigmaThree ∉
        (deformationQuotientScheme lemniscateProdThree lemniscateSigmaThree).regularLocus ∧
      sym2Age (![1 / 2, 0, 0] : Fin 3 → ℚ) = 1 := by
  have hage : sym2Age (![1 / 2, 0, 0] : Fin 3 → ℚ) = 1 := by
    obtain ⟨hθ, hcard⟩ := fract_vec3_half_zero_zero
    rw [sym2Age_of_fract_mem_zero_half hθ, hcard, Fintype.card_fin]
    norm_num
  refine ⟨finrank_tangentSpace_lemniscateProdThree, ?_, hage⟩
  rw [deformationQuotientVertex_notMem_regularLocus_iff_of_three_le_finrank
    finrank_tangentSpace_lemniscateProdThree.ge lemniscateSigmaThree]
  let e : lemniscateProdThree.TangentSpace ≃ₗ[ℚ]
      lemniscateProdTwo.TangentSpace × lemniscateAbelianVariety.TangentSpace :=
    prodTangentLinearEquiv lemniscateProdTwo lemniscateAbelianVariety
  have hact (w : lemniscateProdThree.TangentSpace) :
      e (tangentMap (lemniscateSigmaThree (-1)).asIso.hom w) =
        (tangentMap (lemniscateSigmaTwo (-1)).asIso.hom (e w).1, (e w).2) := by
    have hmap := prod.prodTangentLinearEquiv_tangentMap_autHom
      lemniscateProdTwo lemniscateAbelianVariety (lemniscateSigmaTwo (-1), 1) w
    rw [Aut.one_asIso, Iso.refl_hom, tangentMap_id, LinearMap.id_apply] at hmap
    exact hmap
  refine ⟨-1, ?_, ?_⟩
  · intro hid
    obtain ⟨-, hne1, -⟩ := tangent_lemniscateSigmaTwo_neg_one
    refine hne1 (LinearMap.ext fun v ↦ ?_)
    have h := congrArg Prod.fst <| congrArg e <| LinearMap.congr_fun hid (e.symm (v, 0))
    have ha := congrArg Prod.fst (hact (e.symm (v, 0)))
    rw [LinearMap.id_apply, e.apply_symm_apply] at h
    rw [e.apply_symm_apply] at ha
    exact ha.symm.trans h
  · intro hnid
    have : Nontrivial lemniscateAbelianVariety.TangentSpace :=
      Module.nontrivial_of_finrank_pos (R := ℚ)
        (by rw [finrank_tangentSpace_lemniscateAbelianVariety]; exact Nat.zero_lt_one)
    obtain ⟨v₃, hv₃⟩ := exists_ne (0 : lemniscateAbelianVariety.TangentSpace)
    have h := congrArg Prod.snd <| congrArg e <| LinearMap.congr_fun hnid (e.symm (0, v₃))
    have ha := congrArg Prod.snd (hact (e.symm (0, v₃)))
    rw [LinearMap.neg_apply, LinearMap.id_apply, map_neg, e.apply_symm_apply, Prod.snd_neg] at h
    rw [e.apply_symm_apply] at ha
    exact (smul_eq_zero.mp (two_smul ℚ v₃ ▸ add_eq_zero_iff_eq_neg.mpr (ha.symm.trans h))).elim
      two_ne_zero hv₃

/-- Non-vacuity witness: a genus-`2` nontrivial `Sym²` action over `ℚ` with regular vertex. -/
theorem exists_genus_two_nontrivial_action_mem_regularLocus :
    ∃ (A : AbelianVariety ℚ) (σ : ℤˣ →* Aut A),
      Module.finrank ℚ A.TangentSpace = 2 ∧
        polarizedDeformationRepresentation A σ ≠ 1 ∧
        deformationQuotientVertex A σ ∈ (deformationQuotientScheme A σ).regularLocus :=
  ⟨lemniscateProdTwo, lemniscateSigmaTwo, finrank_tangentSpace_lemniscateProdTwo,
    polarizedDeformationRepresentation_lemniscateSigmaTwo_ne_one,
    lemniscateProdTwo_regular_and_sym2Age.2.1⟩

/-- Non-tautology witness: a genus-`3` `ℤˣ`-action over `ℚ` with singular moduli vertex. -/
theorem exists_genus_three_action_notMem_regularLocus :
    ∃ (A : AbelianVariety ℚ) (σ : ℤˣ →* Aut A),
      Module.finrank ℚ A.TangentSpace = 3 ∧
        deformationQuotientVertex A σ ∉ (deformationQuotientScheme A σ).regularLocus :=
  ⟨lemniscateProdThree, lemniscateSigmaThree, finrank_tangentSpace_lemniscateProdThree,
    lemniscateProdThree_singular_and_sym2Age.2.1⟩

end RationalEllipticProductWitnesses

end

end TauCeti.AlgebraicGeometry.AbelianVariety

namespace Representation

open TauCeti.SymmetricAlgebra

section Sym2VertexWitnesses

/-- **Scheme-level genus-two Klein four and dihedral `D₄` regularity vs. cyclic `C₄` singularity.**
On `Sym²_ℚ (ℚ × ℚ)`, the invariant quotient schemes of `ratPlaneKleinRepresentation`
(`⟨r₁, -id⟩`) and `ratPlaneDihedralRepresentation` (`D₄ = ⟨r₁, r₂⟩`) are regular at their origin
vertices, whereas the invariant quotient scheme of `ratPlaneCyclicFourRepresentation`
(`C₄ = ⟨r₁ r₂⟩`) is singular at its origin vertex. -/
theorem ratPlane_sym2_klein_dihedral_regular_and_cyclicFour_singular :
    (symmetricAlgebraHomogeneous ratPlaneKleinRepresentation 2).invariantQuotientVertex ∈
        (symmetricAlgebraHomogeneous
          ratPlaneKleinRepresentation 2).invariantQuotientScheme.regularLocus ∧
      (symmetricAlgebraHomogeneous ratPlaneDihedralRepresentation 2).invariantQuotientVertex ∈
        (symmetricAlgebraHomogeneous
          ratPlaneDihedralRepresentation 2).invariantQuotientScheme.regularLocus ∧
      (symmetricAlgebraHomogeneous ratPlaneCyclicFourRepresentation 2).invariantQuotientVertex ∉
        (symmetricAlgebraHomogeneous
          ratPlaneCyclicFourRepresentation 2).invariantQuotientScheme.regularLocus := by
  obtain ⟨hK, hD, -, hC⟩ := ratPlane_sym2_klein_dihedral_top_and_cyclicFour_ne_top
  exact ⟨(invariantQuotientVertex_mem_regularLocus_iff _).mpr hK,
    (invariantQuotientVertex_mem_regularLocus_iff _).mpr hD,
    (invariantQuotientVertex_notMem_regularLocus_iff _).mpr hC⟩

/-- **Scheme-level genus-three hyperplane reflection singularity.** On `Sym²_ℚ (Fin 3 → ℚ)`, the
invariant quotient scheme of `ratSpaceReflRepresentation` (`ℤˣ` acting by `(-x, y, z)`) is
singular at its origin vertex. -/
theorem ratSpaceReflRepresentation_sym2_vertex_notMem_regularLocus :
    (symmetricAlgebraHomogeneous ratSpaceReflRepresentation 2).invariantQuotientVertex ∉
      (symmetricAlgebraHomogeneous
        ratSpaceReflRepresentation 2).invariantQuotientScheme.regularLocus :=
  (invariantQuotientVertex_notMem_regularLocus_iff _).mpr
    ratSpaceReflRepresentation_sym2_pseudoreflectionSubgroup_eq_bot_and_ne_top.2

end Sym2VertexWitnesses

end Representation
