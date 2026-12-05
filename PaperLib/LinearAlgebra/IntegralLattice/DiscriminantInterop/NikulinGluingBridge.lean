module

public import TauCeti.LinearAlgebra.IntegralLattice.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Bilinear
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Group
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.OrthogonalGroup
public import PaperLib.LinearAlgebra.IntegralLattice.DualScaling
public import PaperLib.LinearAlgebra.IntegralLattice.Divisibility
public import PaperLib.LinearAlgebra.IntegralLattice.Gluing.Basic
public import PaperLib.LinearAlgebra.IntegralLattice.ConstructionAB

public import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Quotient
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Pi
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Index
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Isotropic
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Naturality
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Discriminant
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

import PaperLib.LinearAlgebra.IntegralLattice.Gluing.Classification
import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Dual
import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.OrthogonalQuotient.Bilinear
import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.OrthogonalQuotient.Quadratic

/-!
# Nikulin Overlattice Correspondence, Partial Gluing, and Dual-Lattice Discriminant Bridges

This module (under standard Lean axioms) unifies `TauCeti`'s discriminant bilinear/quadratic
modules and intermediate-carrier overlattice hierarchy with `PaperLib`'s partial discriminant
gluing (`Gluing.Basic`), scaled duals and `ℓ`-modular lattices (`DualScaling`), vector divisibility
(`Divisibility`), and generalized Construction A/B overlattices (`ConstructionAB`).

## Main definitions

In `namespace PaperLib.LinearAlgebra.IntegralLattice.DiscriminantInterop`:

* `overlatticeOrderIsoIsotropicSubgroup` and `evenOverlatticeOrderIsoIsotropicSubgroup`:
  Nikulin's canonical order isomorphisms between integral (respectively, even) overlattices
  `L ≤ M ≤ L^∨` and bilinear-isotropic (respectively, quadratic-isotropic) subgroups `H = M / L`
  of the discriminant group `A_L`.
* `overlatticeDiscriminantBilinearOrthogonalQuotientIsometry` and
  `evenOverlatticeDiscriminantQuadraticOrthogonalQuotientIsometry`:
  canonical orthogonal-quotient discriminant identifications `A_M ≃ H^⊥ / H`.
* `IsPrimitiveFactorGluing`, `IsEvenPrimitiveFactorGluing`,
  `gluingEquivAntiIsometricDiscriminantIso`, and
  `evenGluingEquivQuadraticAntiIsometricDiscriminantIso`:
  primitive-factor gluing predicates and Nikulin's bijective classification equivalences with
  discriminant anti-isometries `γ : H₁ ≃+ H₂` between subgroups `H₁ ≤ A_{L₁}` and `H₂ ≤ A_{L₂}`.

## Main results

In `namespace PaperLib.LinearAlgebra.IntegralLattice.DiscriminantInterop`:

* `overlattice_equiv_isotropicDiscriminantSubgroup`, `overlattice_isUnimodular_iff_isLagrangian`,
  and `overlatticeOrderIsoIsotropicSubgroup_naturality`:
  existence, Lagrangian unimodularity criterion, and isometry naturality for Nikulin's
  overlattice correspondence.
* `overlattice_discriminantCard_index_sq`, `overlattice_discriminant_eq_index_sq_mul`,
  `overlattice_tower_discriminantCard_relIndex_sq`, and
  `overlattice_isUnimodular_iff_index_sq_eq_discriminantCard`:
  exact index-squared discriminant laws `|A_L| = [M : L]^2 · |A_M|`
  (`disc(L) = [M : L]^2 · disc(M)`), tower multiplicativity, and the unimodularity criterion
  `M.IsUnimodular ↔ [M : L]^2 = |A_L|`.
* `gluing_equiv_antiIsometric_discriminantIso`:
  existence formulation of Nikulin's bijective classification of primitive-factor gluings,
  bridging `partialGlue` with `overlatticeOrderIsoIsotropicSubgroup`.
* `evenUnimodular_iff_trivialDiscriminant`:
  equivalence characterizing unimodularity of an even nondegenerate lattice via triviality of its
  discriminant quadratic module, together with bridges relating `IsModular ℓ` (`DualScaling`) and
  `divisibility v` (`Divisibility`) to discriminant group order and exponent.
* `constructionA_discriminant_from_dualCode`:
  exact bridge between `genConstACarrier n C` (`ConstructionAB`) and Nikulin's overlattice
  correspondence, characterizing integrality, evenness, discriminant, and unimodularity in terms of
  `C ≤ ∏ i, ZMod (n i + 1)`, instantiated on `a1EightGlueCode` and the `[8, 4, 4]` extended
  Hamming code to construct an explicit even unimodular rank-8 (`E_8`-type) overlattice.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, Math. USSR
  Izvestiya 14 (1980), 103–167, doi:10.1070/im1980v014n01abeh001060.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, doi:10.1007/978-1-4757-6568-7, ISBN 978-0-387-98585-5.
* W. Ebeling, *Lattices and Codes*, 3rd ed., Springer, 2012, doi:10.1007/978-3-658-00360-9.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Springer, 1973,
  doi:10.1007/978-3-642-88330-9.
-/

public section

namespace PaperLib.LinearAlgebra.IntegralLattice.DiscriminantInterop

open TauCeti TauCeti.IntegralLattice PaperLib.LinearAlgebra.IntegralLattice

universe u v

/-! ## 1. Nikulin's Overlattice Correspondence and Orthogonal-Quotient Discriminant Forms -/

section OverlatticeCorrespondence

variable {V : Type u} {W : Type v}
variable [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Nikulin's canonical order-preserving bijection between integral overlattices `L ≤ M ≤ L^∨` and
bilinear-isotropic subgroups `H = M / L` of the discriminant group `A_L = L^∨ / L`. -/
noncomputable def overlatticeOrderIsoIsotropicSubgroup
    (L : IntegralLattice V) [L.IsNondegenerate] :
    {M : L.IntermediateCarrier // IntermediateCarrier.IsIntegral M} ≃o
      {H : AddSubgroup L.DiscriminantGroup // L.discriminantBilinearModule.IsIsotropic H} :=
  L.integralIntermediateCarrierOrderIsoIsotropicSubgroup

/-- Definitional expansion of `overlatticeOrderIsoIsotropicSubgroup`. -/
theorem overlatticeOrderIsoIsotropicSubgroup_def
    (L : IntegralLattice V) [L.IsNondegenerate] :
    overlatticeOrderIsoIsotropicSubgroup L =
      L.integralIntermediateCarrierOrderIsoIsotropicSubgroup := (rfl)

/-- The forward map sends an integral intermediate carrier `M` to its discriminant subgroup
`M / L`. -/
@[simp]
theorem overlatticeOrderIsoIsotropicSubgroup_apply_coe
    (L : IntegralLattice V) [L.IsNondegenerate]
    (M : {M : L.IntermediateCarrier // IntermediateCarrier.IsIntegral M}) :
    (overlatticeOrderIsoIsotropicSubgroup L M : AddSubgroup L.DiscriminantGroup) =
      L.discriminantSubgroup M.1 :=
  L.integralIntermediateCarrierOrderIsoIsotropicSubgroup_apply_coe M

/-- The inverse map sends a bilinear-isotropic subgroup `H ≤ A_L` to its preimage intermediate
carrier `L_H`. -/
@[simp]
theorem overlatticeOrderIsoIsotropicSubgroup_symm_apply_coe
    (L : IntegralLattice V) [L.IsNondegenerate]
    (H : {H : AddSubgroup L.DiscriminantGroup // L.discriminantBilinearModule.IsIsotropic H}) :
    ((overlatticeOrderIsoIsotropicSubgroup L).symm H : L.IntermediateCarrier) =
      L.intermediateCarrierOfDiscriminantSubgroup H.1 :=
  L.integralIntermediateCarrierOrderIsoIsotropicSubgroup_symm_apply_coe H

/-- Inclusion of integral overlattices corresponds order-isomorphically to inclusion of
bilinear-isotropic discriminant subgroups. -/
theorem overlatticeOrderIsoIsotropicSubgroup_le_iff
    (L : IntegralLattice V) [L.IsNondegenerate]
    (M₁ M₂ : {M : L.IntermediateCarrier // IntermediateCarrier.IsIntegral M}) :
    overlatticeOrderIsoIsotropicSubgroup L M₁ ≤
      overlatticeOrderIsoIsotropicSubgroup L M₂ ↔ M₁ ≤ M₂ :=
  (overlatticeOrderIsoIsotropicSubgroup L).le_iff_le

/-- The trivial overlattice `L` corresponds to the trivial isotropic subgroup `⊥ ≤ A_L`. -/
theorem overlatticeOrderIsoIsotropicSubgroup_bot
    (L : IntegralLattice V) [L.IsNondegenerate] :
    (overlatticeOrderIsoIsotropicSubgroup L
      ⟨⊥, IntermediateCarrier.isIntegral_bot⟩ : AddSubgroup L.DiscriminantGroup) = ⊥ := by
  rw [overlatticeOrderIsoIsotropicSubgroup_apply_coe, L.discriminantSubgroup_bot]

/-- **Nikulin's overlattice correspondence**: for every nondegenerate integral lattice `L`, there
exists an order isomorphism between integral overlattices `L ≤ M ≤ L^∨` and bilinear-isotropic
subgroups `H ≤ A_L` sending `M` to `M / L` and `H` to `L_H`. -/
theorem overlattice_equiv_isotropicDiscriminantSubgroup
    (L : IntegralLattice V) [L.IsNondegenerate] :
    ∃ e : {M : L.IntermediateCarrier // IntermediateCarrier.IsIntegral M} ≃o
        {H : AddSubgroup L.DiscriminantGroup // L.discriminantBilinearModule.IsIsotropic H},
      (∀ M, (e M : AddSubgroup L.DiscriminantGroup) = L.discriminantSubgroup M.1) ∧
      (∀ H, (e.symm H : L.IntermediateCarrier) =
        L.intermediateCarrierOfDiscriminantSubgroup H.1) :=
  ⟨overlatticeOrderIsoIsotropicSubgroup L,
    overlatticeOrderIsoIsotropicSubgroup_apply_coe L,
    overlatticeOrderIsoIsotropicSubgroup_symm_apply_coe L⟩

/-- Nikulin's canonical order-preserving bijection for even lattices between even overlattices
`L ≤ M ≤ L^∨` and quadratic-isotropic subgroups `H = M / L` of `L.discriminantQuadraticModule`. -/
noncomputable def evenOverlatticeOrderIsoIsotropicSubgroup
    (L : IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven) :
    {M : L.IntermediateCarrier // IntermediateCarrier.IsEven M} ≃o
      {H : AddSubgroup L.DiscriminantGroup // (L.discriminantQuadraticModule hL).IsIsotropic H} :=
  L.evenIntermediateCarrierOrderIsoIsotropicSubgroup hL

/-- Definitional expansion of `evenOverlatticeOrderIsoIsotropicSubgroup`. -/
theorem evenOverlatticeOrderIsoIsotropicSubgroup_def
    (L : IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven) :
    evenOverlatticeOrderIsoIsotropicSubgroup L hL =
      L.evenIntermediateCarrierOrderIsoIsotropicSubgroup hL := (rfl)

/-- The forward map of the even overlattice correspondence sends an even intermediate carrier `M`
to `M / L`. -/
@[simp]
theorem evenOverlatticeOrderIsoIsotropicSubgroup_apply_coe
    (L : IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven)
    (M : {M : L.IntermediateCarrier // IntermediateCarrier.IsEven M}) :
    (evenOverlatticeOrderIsoIsotropicSubgroup L hL M : AddSubgroup L.DiscriminantGroup) =
      L.discriminantSubgroup M.1 :=
  L.evenIntermediateCarrierOrderIsoIsotropicSubgroup_apply_coe hL M

/-- The inverse map of the even overlattice correspondence sends a quadratic-isotropic subgroup
`H ≤ A_L` to `L_H`. -/
@[simp]
theorem evenOverlatticeOrderIsoIsotropicSubgroup_symm_apply_coe
    (L : IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven)
    (H : {H : AddSubgroup L.DiscriminantGroup //
      (L.discriminantQuadraticModule hL).IsIsotropic H}) :
    ((evenOverlatticeOrderIsoIsotropicSubgroup L hL).symm H : L.IntermediateCarrier) =
      L.intermediateCarrierOfDiscriminantSubgroup H.1 :=
  L.evenIntermediateCarrierOrderIsoIsotropicSubgroup_symm_apply_coe hL H

/-- Inclusion of even overlattices corresponds order-isomorphically to inclusion of
quadratic-isotropic discriminant subgroups. -/
theorem evenOverlatticeOrderIsoIsotropicSubgroup_le_iff
    (L : IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven)
    (M₁ M₂ : {M : L.IntermediateCarrier // IntermediateCarrier.IsEven M}) :
    evenOverlatticeOrderIsoIsotropicSubgroup L hL M₁ ≤
      evenOverlatticeOrderIsoIsotropicSubgroup L hL M₂ ↔ M₁ ≤ M₂ :=
  (evenOverlatticeOrderIsoIsotropicSubgroup L hL).le_iff_le

/-- Identification of the discriminant bilinear module of an integral overlattice `M` with the
orthogonal quotient `H^⊥ / H`, where `H = M / L`. -/
noncomputable def overlatticeDiscriminantBilinearOrthogonalQuotientIsometry
    (L : IntegralLattice V) [L.IsNondegenerate]
    (M : {M : L.IntermediateCarrier // IntermediateCarrier.IsIntegral M}) :
    FiniteBilinearModule.Isometry
      M.2.toIntegralLattice.discriminantBilinearModule
      (L.discriminantBilinearModule.orthogonalQuotient
        (overlatticeOrderIsoIsotropicSubgroup L M).1) :=
  let hEq : L.discriminantSubgroup M.1 =
      (overlatticeOrderIsoIsotropicSubgroup L M).1 :=
    (overlatticeOrderIsoIsotropicSubgroup_apply_coe L M).symm
  hEq ▸ IntermediateCarrier.discriminantBilinearOrthogonalQuotientIsometry M.2

/-- Identification of the discriminant quadratic module of an even overlattice `M` with the
orthogonal quotient `H^⊥ / H`, where `H = M / L` (Nikulin, Proposition 1.4.1). -/
noncomputable def evenOverlatticeDiscriminantQuadraticOrthogonalQuotientIsometry
    (L : IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven)
    (M : {M : L.IntermediateCarrier // IntermediateCarrier.IsEven M}) :
    FiniteQuadraticModule.Isometry
      (M.2.isIntegral.toIntegralLattice.discriminantQuadraticModule M.2.isEven_toIntegralLattice)
      ((L.discriminantQuadraticModule hL).orthogonalQuotient
        (evenOverlatticeOrderIsoIsotropicSubgroup L hL M).1
        (evenOverlatticeOrderIsoIsotropicSubgroup L hL M).2) := by
  have hEq : (evenOverlatticeOrderIsoIsotropicSubgroup L hL M).1 =
      L.discriminantSubgroup M.1 :=
    evenOverlatticeOrderIsoIsotropicSubgroup_apply_coe L hL M
  refine (?_ : ∀ (H : AddSubgroup L.DiscriminantGroup)
      (hH : (L.discriminantQuadraticModule hL).IsIsotropic H),
      H = L.discriminantSubgroup M.1 →
      FiniteQuadraticModule.Isometry
        (M.2.isIntegral.toIntegralLattice.discriminantQuadraticModule M.2.isEven_toIntegralLattice)
        ((L.discriminantQuadraticModule hL).orthogonalQuotient H hH)) _ _ hEq
  rintro _ _ rfl
  exact IntermediateCarrier.discriminantOrthogonalQuotientIsometry hL M.2

/-- An integral overlattice `M` is unimodular if and only if its isotropic subgroup `H = M / L` is
Lagrangian (`H = H^⊥`). -/
theorem overlattice_isUnimodular_iff_isLagrangian
    (L : IntegralLattice V) [L.IsNondegenerate]
    (M : {M : L.IntermediateCarrier // IntermediateCarrier.IsIntegral M}) :
    M.2.toIntegralLattice.IsUnimodular ↔
      L.discriminantBilinearModule.IsLagrangian
        (overlatticeOrderIsoIsotropicSubgroup L M).1 := by
  rw [overlatticeOrderIsoIsotropicSubgroup_apply_coe]
  exact IntermediateCarrier.IsIntegral.isUnimodular_toIntegralLattice_iff_isLagrangian M.2

/-- Naturality of `overlatticeOrderIsoIsotropicSubgroup` under a lattice isometry
`e : Isometry L L'`. -/
theorem overlatticeOrderIsoIsotropicSubgroup_naturality
    {L : IntegralLattice V} {L' : IntegralLattice W}
    [L.IsNondegenerate] [L'.IsNondegenerate] (e : Isometry L L')
    (M : {M : L.IntermediateCarrier // IntermediateCarrier.IsIntegral M}) :
    (overlatticeOrderIsoIsotropicSubgroup L'
        (e.integralIntermediateCarrierEquiv M) : AddSubgroup L'.DiscriminantGroup) =
      (overlatticeOrderIsoIsotropicSubgroup L M :
        AddSubgroup L.DiscriminantGroup).map e.discriminantGroupEquiv.toAddMonoidHom := by
  rw [overlatticeOrderIsoIsotropicSubgroup_apply_coe,
    overlatticeOrderIsoIsotropicSubgroup_apply_coe,
    e.integralIntermediateCarrierEquiv_apply_coe]
  exact e.discriminantSubgroup_intermediateCarrierEquiv M.1

end OverlatticeCorrespondence

/-! ## 2. Exact Discriminant Cardinality, Index-Squared Law, and Towers -/

section DiscriminantCardinality

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- **Exact discriminant cardinality law for integral overlattices**:
`|A_L| = [M : L]^2 · |A_M|`. -/
theorem overlattice_discriminantCard_index_sq
    (L : IntegralLattice V) [L.IsNondegenerate]
    {M : L.IntermediateCarrier} (hM : IntermediateCarrier.IsIntegral M) :
    Nat.card L.DiscriminantGroup =
      IntermediateCarrier.index M ^ 2 * Nat.card hM.toIntegralLattice.DiscriminantGroup := by
  rw [L.natCard_discriminantGroup, hM.toIntegralLattice.natCard_discriminantGroup, mul_comm,
    hM.discriminant_mul_index_sq]

/-- **Exact discriminant divisibility law for integral overlattices**:
`disc(L) = [M : L]^2 · disc(M)`. -/
theorem overlattice_discriminant_eq_index_sq_mul
    (L : IntegralLattice V) [L.IsNondegenerate]
    {M : L.IntermediateCarrier} (hM : IntermediateCarrier.IsIntegral M) :
    L.discriminant = IntermediateCarrier.index M ^ 2 * hM.toIntegralLattice.discriminant := by
  rw [mul_comm, hM.discriminant_mul_index_sq]

/-- **Orthogonal-quotient cardinality identity**: for any bilinear-isotropic subgroup `H ≤ A_L`,
`|A_L| = |H|^2 · |H^⊥ / H|`. -/
theorem overlattice_discriminantCard_isotropicCard_sq
    (L : IntegralLattice V) [L.IsNondegenerate]
    {H : AddSubgroup L.DiscriminantGroup} (hH : L.discriminantBilinearModule.IsIsotropic H) :
    Nat.card L.DiscriminantGroup =
      Nat.card H ^ 2 * Nat.card (L.discriminantBilinearModule.orthogonalQuotient H) := by
  rw [mul_comm]
  exact (FiniteBilinearModule.IsNondegenerate.card_orthogonalQuotient_mul_card_sq
    L.discriminantBilinearModule L.isNondegenerate_discriminantBilinearModule hH).symm

/-- **Unimodularity criterion via overlattice index**: an integral overlattice `M` of `L` is
unimodular if and only if `[M : L]^2 = |A_L|`. -/
theorem overlattice_isUnimodular_iff_index_sq_eq_discriminantCard
    (L : IntegralLattice V) [L.IsNondegenerate]
    {M : L.IntermediateCarrier} (hM : IntermediateCarrier.IsIntegral M) :
    hM.toIntegralLattice.IsUnimodular ↔
      IntermediateCarrier.index M ^ 2 = Nat.card L.DiscriminantGroup := by
  rw [L.natCard_discriminantGroup]
  exact hM.isUnimodular_iff_index_sq_eq_discriminant

/-- **Unimodularity criterion via isotropic subgroup order**: the integral overlattice `L_H` is
unimodular if and only if `|H|^2 = |A_L|`. -/
theorem overlattice_isUnimodular_iff_isotropicCard_sq_eq_discriminantCard
    (L : IntegralLattice V) [L.IsNondegenerate]
    {H : AddSubgroup L.DiscriminantGroup} (hH : L.discriminantBilinearModule.IsIsotropic H) :
    ((L.isIntegral_intermediateCarrierOfDiscriminantSubgroup_iff H).mpr
        hH).toIntegralLattice.IsUnimodular ↔
      Nat.card H ^ 2 = Nat.card L.DiscriminantGroup := by
  rw [overlattice_isUnimodular_iff_index_sq_eq_discriminantCard,
    IntermediateCarrier.index_intermediateCarrierOfDiscriminantSubgroup]

/-- **Tower discriminant law**: for a chain of integral overlattices `L ≤ M₁ ≤ M₂ ≤ L^∨`,
`|A_{M₁}| = [M₂ : M₁]^2 · |A_{M₂}|`. -/
theorem overlattice_tower_discriminantCard_relIndex_sq
    (L : IntegralLattice V) [L.IsNondegenerate]
    {M₁ M₂ : L.IntermediateCarrier}
    (hM₁ : IntermediateCarrier.IsIntegral M₁) (hM₂ : IntermediateCarrier.IsIntegral M₂)
    (hle : M₁ ≤ M₂) :
    Nat.card hM₁.toIntegralLattice.DiscriminantGroup =
      IntermediateCarrier.relIndex M₁ M₂ ^ 2 *
        Nat.card hM₂.toIntegralLattice.DiscriminantGroup := by
  have h1 := overlattice_discriminantCard_index_sq L hM₁
  have h2 := overlattice_discriminantCard_index_sq L hM₂
  have hidx : IntermediateCarrier.index M₂ =
      IntermediateCarrier.index M₁ * IntermediateCarrier.relIndex M₁ M₂ :=
    (IntermediateCarrier.index_mul_relIndex hle).symm
  rw [hidx, mul_pow, mul_assoc] at h2
  have hpos : 0 < IntermediateCarrier.index M₁ ^ 2 :=
    pow_pos (IntermediateCarrier.index_pos M₁) 2
  exact Nat.eq_of_mul_eq_mul_left hpos (h1.symm.trans h2)

end DiscriminantCardinality

/-! ## 3. Nikulin's Partial Gluing Equivalence with Discriminant Anti-Isometries -/

section PartialGluingEquivalence

variable {V₁ : Type u} {V₂ : Type v}
variable [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]

/-- Predicate characterizing integral overlattices `M` of `L₁ ⊥ L₂` in which both `L₁` and `L₂`
embed as primitive (saturated) orthogonal direct summands. -/
def IsPrimitiveFactorGluing
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    (M : IntegralLattice (V₁ × V₂)) : Prop :=
  M.form = (L₁.orthogonalSum L₂).form ∧
    (L₁.orthogonalSum L₂).carrier ≤ M.carrier ∧
    (∀ x : V₁, (x, 0) ∈ M.carrier → x ∈ L₁.carrier) ∧
    (∀ y : V₂, (0, y) ∈ M.carrier → y ∈ L₂.carrier)

/-- Definitional expansion of `IsPrimitiveFactorGluing`. -/
@[grind =]
theorem isPrimitiveFactorGluing_iff
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    (M : IntegralLattice (V₁ × V₂)) :
    IsPrimitiveFactorGluing L₁ L₂ M ↔
      M.form = (L₁.orthogonalSum L₂).form ∧
        (L₁.orthogonalSum L₂).carrier ≤ M.carrier ∧
        (∀ x : V₁, (x, 0) ∈ M.carrier → x ∈ L₁.carrier) ∧
        (∀ y : V₂, (0, y) ∈ M.carrier → y ∈ L₂.carrier) := Iff.rfl

/-- Even refinement of `IsPrimitiveFactorGluing`. -/
def IsEvenPrimitiveFactorGluing
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    (M : IntegralLattice (V₁ × V₂)) : Prop :=
  IsPrimitiveFactorGluing L₁ L₂ M ∧ M.IsEven

/-- Definitional expansion of `IsEvenPrimitiveFactorGluing`. -/
@[grind =]
theorem isEvenPrimitiveFactorGluing_iff
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    (M : IntegralLattice (V₁ × V₂)) :
    IsEvenPrimitiveFactorGluing L₁ L₂ M ↔
      IsPrimitiveFactorGluing L₁ L₂ M ∧ M.IsEven := Iff.rfl

/-- Every partial gluing along a bilinear anti-isometry satisfies `IsPrimitiveFactorGluing`. -/
theorem isPrimitiveFactorGluing_partialGlue
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    [L₁.IsNondegenerate] [L₂.IsNondegenerate]
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    IsPrimitiveFactorGluing L₁ L₂ (partialGlue L₁ L₂ γ hγ) :=
  ⟨partialGlue_form L₁ L₂ γ hγ, orthogonalSum_carrier_le_partialGlue L₁ L₂ γ hγ,
    fun x ↦ (mem_partialGlue_left_iff L₁ L₂ γ hγ x).mp,
    fun y ↦ (mem_partialGlue_right_iff L₁ L₂ γ hγ y).mp⟩

/-- For even lattices `L₁` and `L₂`, every partial gluing along a quadratic anti-isometry
satisfies `IsEvenPrimitiveFactorGluing`. -/
theorem isEvenPrimitiveFactorGluing_partialGlue
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    [L₁.IsNondegenerate] [L₂.IsNondegenerate]
    (hL₁ : L₁.IsEven) (hL₂ : L₂.IsEven)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsQuadraticAntiIsometry L₁ L₂ hL₁ hL₂ γ) :
    IsEvenPrimitiveFactorGluing L₁ L₂ (partialGlue L₁ L₂ γ hγ.isBilinearAntiIsometry) :=
  ⟨isPrimitiveFactorGluing_partialGlue L₁ L₂ γ hγ.isBilinearAntiIsometry,
    isEven_partialGlue L₁ L₂ hL₁ hL₂ γ hγ⟩

private theorem sigma_antiIsometry_ext
    {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    {P : ∀ {H₁ : AddSubgroup A₁} {H₂ : AddSubgroup A₂}, (H₁ ≃+ H₂) → Prop}
    {H₁ H₁' : AddSubgroup A₁} {H₂ H₂' : AddSubgroup A₂}
    {γ : H₁ ≃+ H₂} {γ' : H₁' ≃+ H₂'} {hγ : P γ} {hγ' : P γ'}
    (h₁ : H₁ = H₁') (h₂ : H₂ = H₂')
    (hγeq : ∀ (x : H₁) (x' : H₁'), (x : A₁) = (x' : A₁) → (γ x : A₂) = (γ' x' : A₂)) :
    (⟨(H₁, H₂), ⟨γ, hγ⟩⟩ :
      Σ (H : AddSubgroup A₁ × AddSubgroup A₂), {f : H.1 ≃+ H.2 // P f}) =
      ⟨(H₁', H₂'), ⟨γ', hγ'⟩⟩ := by
  subst h₁; subst h₂
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (AddEquiv.ext fun x ↦ Subtype.ext ?_)))
  exact hγeq x x rfl

/-- **Nikulin's bijective classification of primitive-factor gluings**: canonical equivalence
between integral overlattices of `L₁ ⊥ L₂` in which `L₁` and `L₂` are primitive and pairs of
discriminant subgroups `(H₁, H₂)` equipped with a bilinear anti-isometry `γ : H₁ ≃+ H₂`. -/
noncomputable def gluingEquivAntiIsometricDiscriminantIso
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    [L₁.IsNondegenerate] [L₂.IsNondegenerate] :
    {M : IntegralLattice (V₁ × V₂) // IsPrimitiveFactorGluing L₁ L₂ M} ≃
      Σ (H : AddSubgroup L₁.DiscriminantGroup × AddSubgroup L₂.DiscriminantGroup),
        {γ : H.1 ≃+ H.2 // IsBilinearAntiIsometry L₁ L₂ γ} where
  toFun M :=
    let hex := exists_eq_partialGlue L₁ L₂ M.1 M.2.1 M.2.2.1 M.2.2.2.1 M.2.2.2.2
    ⟨(hex.choose, hex.choose_spec.choose),
      ⟨hex.choose_spec.choose_spec.choose, hex.choose_spec.choose_spec.choose_spec.choose⟩⟩
  invFun d :=
    ⟨partialGlue L₁ L₂ d.2.1 d.2.2, isPrimitiveFactorGluing_partialGlue L₁ L₂ d.2.1 d.2.2⟩
  left_inv M := by
    let hex := exists_eq_partialGlue L₁ L₂ M.1 M.2.1 M.2.2.1 M.2.2.2.1 M.2.2.2.2
    exact Subtype.ext hex.choose_spec.choose_spec.choose_spec.choose_spec.symm
  right_inv d := by
    rcases d with ⟨⟨H₁, H₂⟩, ⟨γ, hγ⟩⟩
    let M : {M : IntegralLattice (V₁ × V₂) // IsPrimitiveFactorGluing L₁ L₂ M} :=
      ⟨partialGlue L₁ L₂ γ hγ, isPrimitiveFactorGluing_partialGlue L₁ L₂ γ hγ⟩
    let hex := exists_eq_partialGlue L₁ L₂ M.1 M.2.1 M.2.2.1 M.2.2.2.1 M.2.2.2.2
    have hEq : partialGlue L₁ L₂ hex.choose_spec.choose_spec.choose
        hex.choose_spec.choose_spec.choose_spec.choose = partialGlue L₁ L₂ γ hγ :=
      hex.choose_spec.choose_spec.choose_spec.choose_spec.symm
    obtain ⟨hH₁, hH₂, hγeq⟩ := (partialGlue_eq_partialGlue_iff L₁ L₂ _ _ _ _).mp hEq
    exact sigma_antiIsometry_ext
      (P := fun {H₁ H₂} f ↦ IsBilinearAntiIsometry L₁ L₂ f) hH₁ hH₂ hγeq

/-- The inverse of `gluingEquivAntiIsometricDiscriminantIso` evaluates to `partialGlue`. -/
@[simp]
theorem gluingEquivAntiIsometricDiscriminantIso_symm_apply_coe
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    [L₁.IsNondegenerate] [L₂.IsNondegenerate]
    (d : Σ (H : AddSubgroup L₁.DiscriminantGroup × AddSubgroup L₂.DiscriminantGroup),
      {γ : H.1 ≃+ H.2 // IsBilinearAntiIsometry L₁ L₂ γ}) :
    ((gluingEquivAntiIsometricDiscriminantIso L₁ L₂).symm d : IntegralLattice (V₁ × V₂)) =
      partialGlue L₁ L₂ d.2.1 d.2.2 := (rfl)

/-- **Nikulin's bijective classification of primitive-factor gluings**: there exists a bijection
between integral overlattices of `L₁ ⊥ L₂` with primitive factors and discriminant bilinear
anti-isometries `γ : H₁ ≃+ H₂` whose inverse evaluates to `partialGlue`. -/
theorem gluing_equiv_antiIsometric_discriminantIso
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    [L₁.IsNondegenerate] [L₂.IsNondegenerate] :
    ∃ e : {M : IntegralLattice (V₁ × V₂) // IsPrimitiveFactorGluing L₁ L₂ M} ≃
        Σ (H : AddSubgroup L₁.DiscriminantGroup × AddSubgroup L₂.DiscriminantGroup),
          {γ : H.1 ≃+ H.2 // IsBilinearAntiIsometry L₁ L₂ γ},
      ∀ d, (e.symm d : IntegralLattice (V₁ × V₂)) = partialGlue L₁ L₂ d.2.1 d.2.2 :=
  ⟨gluingEquivAntiIsometricDiscriminantIso L₁ L₂,
    gluingEquivAntiIsometricDiscriminantIso_symm_apply_coe L₁ L₂⟩

/-- **Nikulin's bijective classification of even primitive-factor gluings**: canonical equivalence
between even overlattices of `L₁ ⊥ L₂` with primitive factors and discriminant quadratic
anti-isometries `γ : H₁ ≃+ H₂`. -/
noncomputable def evenGluingEquivQuadraticAntiIsometricDiscriminantIso
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    [L₁.IsNondegenerate] [L₂.IsNondegenerate]
    (hL₁ : L₁.IsEven) (hL₂ : L₂.IsEven) :
    {M : IntegralLattice (V₁ × V₂) // IsEvenPrimitiveFactorGluing L₁ L₂ M} ≃
      Σ (H : AddSubgroup L₁.DiscriminantGroup × AddSubgroup L₂.DiscriminantGroup),
        {γ : H.1 ≃+ H.2 // IsQuadraticAntiIsometry L₁ L₂ hL₁ hL₂ γ} where
  toFun M :=
    let hex := exists_isQuadraticAntiIsometry_eq_partialGlue
      L₁ L₂ hL₁ hL₂ M.1 M.2.1.1 M.2.1.2.1 M.2.2 M.2.1.2.2.1 M.2.1.2.2.2
    ⟨(hex.choose, hex.choose_spec.choose),
      ⟨hex.choose_spec.choose_spec.choose, hex.choose_spec.choose_spec.choose_spec.choose⟩⟩
  invFun d :=
    ⟨partialGlue L₁ L₂ d.2.1 d.2.2.isBilinearAntiIsometry,
      isEvenPrimitiveFactorGluing_partialGlue L₁ L₂ hL₁ hL₂ d.2.1 d.2.2⟩
  left_inv M := by
    let hex := exists_isQuadraticAntiIsometry_eq_partialGlue
      L₁ L₂ hL₁ hL₂ M.1 M.2.1.1 M.2.1.2.1 M.2.2 M.2.1.2.2.1 M.2.1.2.2.2
    exact Subtype.ext hex.choose_spec.choose_spec.choose_spec.choose_spec.symm
  right_inv d := by
    rcases d with ⟨⟨H₁, H₂⟩, ⟨γ, hγ⟩⟩
    let M : {M : IntegralLattice (V₁ × V₂) // IsEvenPrimitiveFactorGluing L₁ L₂ M} :=
      ⟨partialGlue L₁ L₂ γ hγ.isBilinearAntiIsometry,
        isEvenPrimitiveFactorGluing_partialGlue L₁ L₂ hL₁ hL₂ γ hγ⟩
    let hex := exists_isQuadraticAntiIsometry_eq_partialGlue
      L₁ L₂ hL₁ hL₂ M.1 M.2.1.1 M.2.1.2.1 M.2.2 M.2.1.2.2.1 M.2.1.2.2.2
    have hEq : partialGlue L₁ L₂ hex.choose_spec.choose_spec.choose
        hex.choose_spec.choose_spec.choose_spec.choose.isBilinearAntiIsometry =
        partialGlue L₁ L₂ γ hγ.isBilinearAntiIsometry :=
      hex.choose_spec.choose_spec.choose_spec.choose_spec.symm
    obtain ⟨hH₁, hH₂, hγeq⟩ := (partialGlue_eq_partialGlue_iff L₁ L₂ _ _ _ _).mp hEq
    exact sigma_antiIsometry_ext
      (P := fun {H₁ H₂} f ↦ IsQuadraticAntiIsometry L₁ L₂ hL₁ hL₂ f) hH₁ hH₂ hγeq

/-- The inverse of `evenGluingEquivQuadraticAntiIsometricDiscriminantIso` evaluates to
`partialGlue`. -/
@[simp]
theorem evenGluingEquivQuadraticAntiIsometricDiscriminantIso_symm_apply_coe
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    [L₁.IsNondegenerate] [L₂.IsNondegenerate]
    (hL₁ : L₁.IsEven) (hL₂ : L₂.IsEven)
    (d : Σ (H : AddSubgroup L₁.DiscriminantGroup × AddSubgroup L₂.DiscriminantGroup),
      {γ : H.1 ≃+ H.2 // IsQuadraticAntiIsometry L₁ L₂ hL₁ hL₂ γ}) :
    ((evenGluingEquivQuadraticAntiIsometricDiscriminantIso L₁ L₂ hL₁ hL₂).symm d :
      IntegralLattice (V₁ × V₂)) =
      partialGlue L₁ L₂ d.2.1 d.2.2.isBilinearAntiIsometry := (rfl)

/-- **Bridge between `partialGlue` and `overlatticeOrderIsoIsotropicSubgroup`**:
the intermediate carrier of `partialGlue L₁ L₂ γ hγ` over `L₁ ⊥ L₂` corresponds to the isotropic
glue graph subgroup `partialGlueSubgroup L₁ L₂ γ`. -/
theorem partialGlue_corresponds_to_partialGlueSubgroup
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    [L₁.IsNondegenerate] [L₂.IsNondegenerate]
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    (overlatticeOrderIsoIsotropicSubgroup (L₁.orthogonalSum L₂)
      ⟨(partialGlue L₁ L₂ γ hγ).toIntermediateCarrier
          (partialGlue_form L₁ L₂ γ hγ) (orthogonalSum_carrier_le_partialGlue L₁ L₂ γ hγ),
        (partialGlue L₁ L₂ γ hγ).isIntegral_toIntermediateCarrier _ _⟩ :
      AddSubgroup (L₁.orthogonalSum L₂).DiscriminantGroup) =
      partialGlueSubgroup L₁ L₂ γ := by
  rw [overlatticeOrderIsoIsotropicSubgroup_apply_coe]
  have hP : (partialGlue L₁ L₂ γ hγ).toIntermediateCarrier
      (partialGlue_form L₁ L₂ γ hγ) (orthogonalSum_carrier_le_partialGlue L₁ L₂ γ hγ) =
      (L₁.orthogonalSum L₂).intermediateCarrierOfDiscriminantSubgroup
        (partialGlueSubgroup L₁ L₂ γ) :=
    Subtype.ext ((coe_toIntermediateCarrier _ _ _).trans (partialGlue_carrier L₁ L₂ γ hγ))
  exact (congrArg (L₁.orthogonalSum L₂).discriminantSubgroup hP).trans
    ((L₁.orthogonalSum L₂).discriminantSubgroup_intermediateCarrierOfDiscriminantSubgroup _)

/-- **Full gluing along `⊤` yields unimodularity**: gluing `L₁` and `L₂` along a bilinear
anti-isometry `γ : (⊤ : AddSubgroup A_{L₁}) ≃+ (⊤ : AddSubgroup A_{L₂})` produces a unimodular
lattice `L₁ ⊥_γ L₂`. -/
theorem isUnimodular_partialGlue_top
    (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
    [L₁.IsNondegenerate] [L₂.IsNondegenerate]
    (γ : (⊤ : AddSubgroup L₁.DiscriminantGroup) ≃+ (⊤ : AddSubgroup L₂.DiscriminantGroup))
    (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    (partialGlue L₁ L₂ γ hγ).IsUnimodular := by
  rw [(partialGlue L₁ L₂ γ hγ).isUnimodular_iff_discriminant_eq_one]
  have hcard1 : Nat.card (⊤ : AddSubgroup L₁.DiscriminantGroup) = L₁.discriminant := by
    rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv, L₁.natCard_discriminantGroup]
  have hcard2 : Nat.card (⊤ : AddSubgroup L₂.DiscriminantGroup) = L₂.discriminant := by
    rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv, L₂.natCard_discriminantGroup]
  have hcardEq : L₁.discriminant = L₂.discriminant := by
    rw [← hcard1, ← hcard2]
    exact Nat.card_congr γ.toEquiv
  have hpos1 : 0 < L₁.discriminant := by
    rw [← L₁.natCard_discriminantGroup]
    exact Nat.card_pos
  have hpos : 0 < L₁.discriminant ^ 2 := sq_pos_of_pos hpos1
  have hdisc' : (partialGlue L₁ L₂ γ hγ).discriminant * L₁.discriminant ^ 2 =
      1 * L₁.discriminant ^ 2 := by
    calc (partialGlue L₁ L₂ γ hγ).discriminant * L₁.discriminant ^ 2
        = (partialGlue L₁ L₂ γ hγ).discriminant *
            Nat.card (⊤ : AddSubgroup L₁.DiscriminantGroup) ^ 2 := by
          rw [hcard1]
      _ = L₁.discriminant * L₂.discriminant := discriminant_partialGlue_mul_natCard_sq L₁ L₂ γ hγ
      _ = 1 * L₁.discriminant ^ 2 := by rw [← hcardEq]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos hdisc'

end PartialGluingEquivalence

/-! ## 4. Even Unimodularity, `ℓ`-Modularity, and Vector Divisibility -/

section UnimodularModularDivisibility

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- **Characterization of even unimodular lattices**: an even nondegenerate integral lattice `L`
is unimodular if and only if its discriminant quadratic module is a subsingleton. -/
theorem evenUnimodular_iff_trivialDiscriminant
    (L : IntegralLattice V) [L.IsNondegenerate] (hL : L.IsEven) :
    L.IsUnimodular ↔ Subsingleton (L.discriminantQuadraticModule hL) :=
  L.isUnimodular_iff_subsingleton_discriminantGroup

/-- Five-way `TFAE` characterization of unimodularity in terms of the discriminant group and its
bilinear pairing. -/
theorem isUnimodular_tfae_discriminant
    (L : IntegralLattice V) [L.IsNondegenerate] :
    List.TFAE [
      L.IsUnimodular,
      Subsingleton L.DiscriminantGroup,
      Nat.card L.DiscriminantGroup = 1,
      L.discriminant = 1,
      L.discriminantBilinearModule.IsLagrangian ⊥
    ] := by
  tfae_have 1 ↔ 2 := L.isUnimodular_iff_subsingleton_discriminantGroup
  tfae_have 1 ↔ 3 := L.isUnimodular_iff_natCard_discriminantGroup_eq_one
  tfae_have 1 ↔ 4 := L.isUnimodular_iff_discriminant_eq_one
  tfae_have 2 ↔ 5 := by
    rw [L.discriminantBilinearModule.isLagrangian_def,
      L.discriminantBilinearModule.orthogonalComplement_bot, eq_comm]
    refine ⟨fun hsub ↦ le_antisymm (fun x _ ↦ by
      rw [AddSubgroup.mem_bot]
      exact @Subsingleton.elim L.DiscriminantGroup hsub x 0) bot_le, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
    have hx : x ∈ (⊥ : AddSubgroup L.DiscriminantGroup) := h.symm ▸ trivial
    have hy : y ∈ (⊥ : AddSubgroup L.DiscriminantGroup) := h.symm ▸ trivial
    rw [AddSubgroup.mem_bot] at hx hy
    exact hx.trans hy.symm
  tfae_finish

/-- A nondegenerate integral lattice is `1`-modular if and only if it is unimodular. -/
theorem isModular_one_iff_isUnimodular
    (L : IntegralLattice V) [L.IsNondegenerate] :
    IsModular L 1 ↔ L.IsUnimodular := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [L.isUnimodular_iff_discriminant_eq_one]
    have hsq := h.discriminant_sq_eq
    rw [one_pow] at hsq
    exact (Nat.pow_eq_one.mp hsq).resolve_right (by decide)
  · rw [isModular_def L 1]
    refine ⟨one_ne_zero, inferInstance, fun x hx y hy ↦ ?_, LinearEquiv.refl ℚ V, ?_, fun x y ↦ ?_⟩
    · rw [L.isUnimodular_def] at h
      rw [← h] at hx hy
      exact ⟨L.integralForm ⟨x, hx⟩ ⟨y, hy⟩, by rw [L.integralForm_cast]; simp⟩
    · rw [L.isUnimodular_def] at h
      ext v
      simp [h]
    · simp

/-- **Exponent bound from `ℓ`-modularity**: if `L` is `ℓ`-modular, then `ℓ` annihilates the
discriminant group `A_L`. -/
theorem isModular_nsmul_discriminantGroup_eq_zero
    {L : IntegralLattice V} {ℓ : ℕ} (hmod : IsModular L ℓ)
    (a : L.DiscriminantGroup) :
    (ℓ : ℤ) • a = 0 := by
  obtain ⟨_, hnd, hint, _⟩ := (isModular_def L ℓ).mp hmod
  have : L.IsNondegenerate := hnd
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    rw [← Submodule.Quotient.mk_smul, L.discriminantGroup_mk_eq_zero_iff]
    change ((ℓ : ℤ) • (x : V)) ∈ L.carrier
    rw [← L.dualSubmodule_dualCarrier, LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    obtain ⟨z, hz⟩ := hint (x : V) x.2 y hy
    refine Submodule.mem_one.mpr ⟨z, ?_⟩
    rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_natCast, eq_intCast]
    exact hz

/-- If `L` is `ℓ`-modular, then the additive order of every element of `A_L` divides `ℓ`. -/
theorem isModular_addOrderOf_discriminantGroup_dvd
    {L : IntegralLattice V} {ℓ : ℕ} (hmod : IsModular L ℓ)
    (a : L.DiscriminantGroup) :
    addOrderOf a ∣ ℓ :=
  addOrderOf_dvd_of_nsmul_eq_zero (by
    simpa only [natCast_zsmul] using isModular_nsmul_discriminantGroup_eq_zero hmod a)

/-- If `L` is `ℓ`-modular, then `|A_L|^2 = ℓ ^ rank(L)`. -/
theorem isModular_discriminantCard_sq_eq
    {L : IntegralLattice V} {ℓ : ℕ} (hmod : IsModular L ℓ) :
    Nat.card L.DiscriminantGroup ^ 2 = ℓ ^ Module.finrank ℤ L := by
  obtain ⟨_, hnd, _⟩ := (isModular_def L ℓ).mp hmod
  have : L.IsNondegenerate := hnd
  rw [L.natCard_discriminantGroup]
  exact hmod.discriminant_sq_eq

/-- For a primitive nonzero vector `v ∈ L`, its divisibility divides `|A_L|`. -/
theorem divisibility_dvd_discriminantCard
    (L : IntegralLattice V) [L.IsNondegenerate] {v : L} (hv : v ≠ 0)
    (hsat : (Submodule.span ℤ {v}).IsSaturated) :
    L.divisibility v ∣ Nat.card L.DiscriminantGroup := by
  rw [L.natCard_discriminantGroup]
  exact L.divisibility_dvd_discriminant hv hsat

/-- The discriminant class of `v / div_L(v)` for a primitive nonzero vector `v` has additive order
equal to `div_L(v)`. -/
theorem divisibility_eq_addOrderOf_dualClass
    (L : IntegralLattice V) [L.IsNondegenerate] {v : L} (hv : v ≠ 0)
    (hsat : (Submodule.span ℤ {v}).IsSaturated) :
    have hmem : ((L.divisibility v : ℚ)⁻¹ • (v : V)) ∈ L.dualCarrier :=
      (L.div_smul_mem_dualCarrier_iff v (L.divisibility_ne_zero_of_ne_zero hv)).mpr dvd_rfl
    addOrderOf (Submodule.Quotient.mk ⟨((L.divisibility v : ℚ)⁻¹ • (v : V)), hmem⟩ :
      L.DiscriminantGroup) = L.divisibility v :=
  L.addOrderOf_mk_inv_divisibility_smul hv hsat

/-- **Divisibility-modularity bridge**: if `L` is `ℓ`-modular and `v ∈ L` is a primitive nonzero
vector, then `div_L(v)` divides `ℓ`. -/
theorem divisibility_dvd_modular_level
    {L : IntegralLattice V} {ℓ : ℕ} (hmod : IsModular L ℓ)
    {v : L} (hv : v ≠ 0) (hsat : (Submodule.span ℤ {v}).IsSaturated) :
    L.divisibility v ∣ ℓ := by
  obtain ⟨_, hnd, _⟩ := (isModular_def L ℓ).mp hmod
  have : L.IsNondegenerate := hnd
  rw [← divisibility_eq_addOrderOf_dualClass L hv hsat]
  exact isModular_addOrderOf_discriminantGroup_dvd hmod _

end UnimodularModularDivisibility

/-! ## 5. Construction A Overlattice Bridge and Concrete Non-Vacuity Witnesses -/

section ConstructionABridge

variable {ι : Type*} [Fintype ι]

/-- Package the generalized Construction A carrier `genConstACarrier n C` as an intermediate
carrier of `typeAPiLattice n`. -/
noncomputable def genConstAIntermediateCarrier
    (n : ι → ℕ) (C : AddSubgroup (∀ i, ZMod (n i + 1))) :
    (typeAPiLattice n).IntermediateCarrier where
  val := genConstACarrier n C
  property := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [← genConstACarrier_bot n] at hx
      obtain ⟨hxd, hbot⟩ := (mem_genConstACarrier_iff n ⊥ x).mp hx
      rw [AddSubgroup.mem_bot] at hbot
      exact (mem_genConstACarrier_iff n C x).mpr ⟨hxd, hbot ▸ C.zero_mem⟩
    · exact ((mem_genConstACarrier_iff n C x).mp hx).1

/-- The underlying submodule of `genConstAIntermediateCarrier n C` is `genConstACarrier n C`. -/
@[simp]
theorem coe_genConstAIntermediateCarrier
    (n : ι → ℕ) (C : AddSubgroup (∀ i, ZMod (n i + 1))) :
    (genConstAIntermediateCarrier n C).1 = genConstACarrier n C := (rfl)

/-- Under Nikulin's correspondence, `genConstAIntermediateCarrier n C` is the intermediate carrier
associated to the image of `C` under `typeAPiDiscriminantEquiv n`. -/
theorem genConstAIntermediateCarrier_eq_intermediateCarrierOfDiscriminantSubgroup
    (n : ι → ℕ) (C : AddSubgroup (∀ i, ZMod (n i + 1))) :
    genConstAIntermediateCarrier n C =
      (typeAPiLattice n).intermediateCarrierOfDiscriminantSubgroup
        (C.map (typeAPiDiscriminantEquiv n).toAddMonoidHom) := by
  refine Subtype.ext (Submodule.ext fun x ↦ ?_)
  rw [coe_genConstAIntermediateCarrier, mem_genConstACarrier_iff,
    (typeAPiLattice n).mem_intermediateCarrierOfDiscriminantSubgroup_iff]
  refine exists_congr fun hx ↦ ?_
  rw [AddSubgroup.mem_map]
  refine ⟨fun hC ↦ ⟨_, hC, (typeAPiDiscriminantEquiv n).apply_symm_apply _⟩, ?_⟩
  rintro ⟨c, hc, hceq⟩
  rw [← hceq, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
  exact hc

/-- The discriminant subgroup `(genConstACarrier n C) / (typeAPiLattice n)` equals the image of `C`
under `typeAPiDiscriminantEquiv n`. -/
@[simp]
theorem discriminantSubgroup_genConstAIntermediateCarrier
    (n : ι → ℕ) (C : AddSubgroup (∀ i, ZMod (n i + 1))) :
    (typeAPiLattice n).discriminantSubgroup (genConstAIntermediateCarrier n C) =
      C.map (typeAPiDiscriminantEquiv n).toAddMonoidHom := by
  rw [genConstAIntermediateCarrier_eq_intermediateCarrierOfDiscriminantSubgroup,
    (typeAPiLattice n).discriminantSubgroup_intermediateCarrierOfDiscriminantSubgroup]

/-- `genConstAIntermediateCarrier n C` is integral if and only if `C` is self-orthogonal with
respect to the fundamental-weight pairing on `typeAPiLattice n`. -/
theorem isIntegral_genConstAIntermediateCarrier_iff
    (n : ι → ℕ) (C : AddSubgroup (∀ i, ZMod (n i + 1))) :
    IntermediateCarrier.IsIntegral (genConstAIntermediateCarrier n C) ↔
      ∀ x ∈ C, ∀ y ∈ C,
        (typeAPiLattice n).form (piFundamentalWeight n x) (piFundamentalWeight n y) ∈
          (1 : Submodule ℤ ℚ) := by
  rw [IntermediateCarrier.isIntegral_iff_forall_discriminantPairing_eq_zero,
    discriminantSubgroup_genConstAIntermediateCarrier]
  refine ⟨fun h x hx y hy ↦ ?_, fun h a ha b hb ↦ ?_⟩
  · have hpair := h (typeAPiDiscriminantEquiv n x) (AddSubgroup.mem_map_of_mem _ hx)
      (typeAPiDiscriminantEquiv n y) (AddSubgroup.mem_map_of_mem _ hy)
    rw [← mk_piFundamentalWeight n x, ← mk_piFundamentalWeight n y,
      (typeAPiLattice n).discriminantPairing_mk_eq_zero_iff] at hpair
    exact hpair
  · obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.mp hb
    rw [AddEquiv.coe_toAddMonoidHom, ← mk_piFundamentalWeight n x, ← mk_piFundamentalWeight n y,
      (typeAPiLattice n).discriminantPairing_mk_eq_zero_iff]
    exact h x hx y hy

/-- `genConstAIntermediateCarrier n C` is even if and only if every codeword `x ∈ C` has even
fundamental-weight norm in `typeAPiLattice n`. -/
theorem isEven_genConstAIntermediateCarrier_iff
    (n : ι → ℕ) (C : AddSubgroup (∀ i, ZMod (n i + 1))) :
    IntermediateCarrier.IsEven (genConstAIntermediateCarrier n C) ↔
      ∀ x ∈ C, ∃ z : ℤ,
        (2 * z : ℚ) =
          (typeAPiLattice n).form (piFundamentalWeight n x) (piFundamentalWeight n x) := by
  have hLeven : (typeAPiLattice n).IsEven :=
    isEven_pi fun i ↦ isEven_typeARootLattice (n i)
  rw [IntermediateCarrier.isEven_iff_forall_discriminantQuadraticMap_eq_zero hLeven,
    discriminantSubgroup_genConstAIntermediateCarrier]
  refine ⟨fun h x hx ↦ ?_, fun h a ha ↦ ?_⟩
  · have hq := h (typeAPiDiscriminantEquiv n x) (AddSubgroup.mem_map_of_mem _ hx)
    rw [← mk_piFundamentalWeight n x,
      (typeAPiLattice n).discriminantQuadraticMap_mk_eq_zero_iff hLeven] at hq
    obtain ⟨z, hz⟩ := hq
    exact ⟨z, by simpa [eq_intCast] using hz.symm⟩
  · obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp ha
    rw [AddEquiv.coe_toAddMonoidHom, ← mk_piFundamentalWeight n x,
      (typeAPiLattice n).discriminantQuadraticMap_mk_eq_zero_iff hLeven]
    obtain ⟨z, hz⟩ := h x hx
    exact ⟨z, by simpa [eq_intCast] using hz.symm⟩

/-- The discriminant group of `typeAPiLattice n` has cardinality `∏ i, (n i + 1)`. -/
theorem natCard_typeAPiLattice_discriminantGroup (n : ι → ℕ) :
    Nat.card (typeAPiLattice n).DiscriminantGroup = ∏ i : ι, (n i + 1) := by
  rw [Nat.card_congr (typeAPiDiscriminantEquiv n).symm.toEquiv, Nat.card_pi]
  simp only [Nat.card_zmod]

/-- The index of `genConstAIntermediateCarrier n C` over `typeAPiLattice n` equals `Nat.card C`. -/
theorem index_genConstAIntermediateCarrier
    (n : ι → ℕ) (C : AddSubgroup (∀ i, ZMod (n i + 1))) :
    IntermediateCarrier.index (genConstAIntermediateCarrier n C) = Nat.card C := by
  rw [genConstAIntermediateCarrier_eq_intermediateCarrierOfDiscriminantSubgroup,
    IntermediateCarrier.index_intermediateCarrierOfDiscriminantSubgroup]
  have h1 := Nat.card_congr
    ((typeAPiDiscriminantEquiv n).symm.addSubgroupMap
      (C.map (typeAPiDiscriminantEquiv n).toAddMonoidHom)).toEquiv
  have h2 : (C.map (typeAPiDiscriminantEquiv n).toAddMonoidHom).map
      ((typeAPiDiscriminantEquiv n).symm : _ →+ _) = C := by
    rw [AddSubgroup.map_map]
    ext x
    simp
  rw [h2] at h1
  exact h1

/-- **Construction A bridge to Nikulin's overlattice correspondence**: for a self-orthogonal code
`C ≤ ∏ i, ZMod (n i + 1)`, `genConstAIntermediateCarrier n C` maps to `C` under
`overlatticeOrderIsoIsotropicSubgroup`, satisfies
`disc(L_A(C)) · |C|^2 = ∏ i, (n i + 1)`, and is unimodular if and only if
`|C|^2 = ∏ i, (n i + 1)`. -/
theorem constructionA_discriminant_from_dualCode
    (n : ι → ℕ) (C : AddSubgroup (∀ i, ZMod (n i + 1)))
    (hC : IntermediateCarrier.IsIntegral (genConstAIntermediateCarrier n C)) :
    (overlatticeOrderIsoIsotropicSubgroup (typeAPiLattice n)
        ⟨genConstAIntermediateCarrier n C, hC⟩ :
      AddSubgroup (typeAPiLattice n).DiscriminantGroup) =
      C.map (typeAPiDiscriminantEquiv n).toAddMonoidHom ∧
    hC.toIntegralLattice.discriminant * Nat.card C ^ 2 = ∏ i : ι, (n i + 1) ∧
    (hC.toIntegralLattice.IsUnimodular ↔ Nat.card C ^ 2 = ∏ i : ι, (n i + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [overlatticeOrderIsoIsotropicSubgroup_apply_coe,
      discriminantSubgroup_genConstAIntermediateCarrier]
  · have h1 := overlattice_discriminant_eq_index_sq_mul (typeAPiLattice n) hC
    rw [← (typeAPiLattice n).natCard_discriminantGroup,
      natCard_typeAPiLattice_discriminantGroup,
      index_genConstAIntermediateCarrier, mul_comm] at h1
    exact h1.symm
  · rw [overlattice_isUnimodular_iff_index_sq_eq_discriminantCard (typeAPiLattice n) hC,
      index_genConstAIntermediateCarrier, natCard_typeAPiLattice_discriminantGroup]

/-- The generalized Construction B carrier `genConstBCarrier n C` is always contained in
`genConstACarrier n C`. -/
theorem genConstBCarrier_le_genConstACarrier
    (n : ι → ℕ) (C : AddSubgroup (∀ i, ZMod (n i + 1))) :
    genConstBCarrier n C ≤ genConstACarrier n C :=
  fun _ hx ↦ ((mem_genConstBCarrier_iff n C _).mp hx).1

end ConstructionABridge

/-! ## Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The canonical quadratic anti-isometry between the discriminant groups of `rankOne 2` and
`rankOne (-2)`. -/
noncomputable def rankOneTwoDiscriminantAntiEquiv :
    (rankOne 2).DiscriminantGroup ≃+ (rankOne (-2)).DiscriminantGroup :=
  have : NeZero (-2 : ℤ) := ⟨by decide⟩
  (rankOneDiscriminantEquiv 2).trans (rankOneDiscriminantEquiv (-2)).symm

/-- Definitional expansion of `rankOneTwoDiscriminantAntiEquiv`. -/
theorem rankOneTwoDiscriminantAntiEquiv_def :
    rankOneTwoDiscriminantAntiEquiv =
      have : NeZero (-2 : ℤ) := ⟨by decide⟩
      (rankOneDiscriminantEquiv 2).trans (rankOneDiscriminantEquiv (-2)).symm := (rfl)

/-- `rankOneTwoDiscriminantAntiEquiv` sends the canonical generator of `A_{rankOne 2}` to that of
`A_{rankOne (-2)}`. -/
@[simp]
theorem rankOneTwoDiscriminantAntiEquiv_rankOneClass :
    rankOneTwoDiscriminantAntiEquiv (rankOneClass 2) = @rankOneClass (-2) ⟨by decide⟩ := by
  have : NeZero (-2 : ℤ) := ⟨by decide⟩
  apply (rankOneDiscriminantEquiv (-2)).injective
  simp only [rankOneTwoDiscriminantAntiEquiv_def, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    rankOneDiscriminantEquiv_rankOneClass]

private theorem isQuadraticAntiIsometry_rankOneTwo_top :
    have : NeZero (-2 : ℤ) := ⟨by decide⟩
    IsQuadraticAntiIsometry (rankOne 2) (rankOne (-2))
      ((isEven_rankOne_iff 2).mpr even_two)
      ((isEven_rankOne_iff (-2)).mpr (even_neg.mpr even_two))
      ((AddEquiv.addSubgroupCongr (rfl : (⊤ : AddSubgroup (rankOne 2).DiscriminantGroup) = ⊤)).trans
        (AddSubgroup.topEquiv.trans
          (rankOneTwoDiscriminantAntiEquiv.trans AddSubgroup.topEquiv.symm))) := by
  have : NeZero (-2 : ℤ) := ⟨by decide⟩
  rw [isQuadraticAntiIsometry_iff]
  intro x
  induction hx : (x : (rankOne 2).DiscriminantGroup) using Submodule.Quotient.induction_on with
  | _ d =>
    obtain ⟨k, rfl⟩ := exists_zsmul_rankOneDualGen 2 d
    have hkx : (x : (rankOne 2).DiscriminantGroup) = k • rankOneClass 2 := by
      rw [hx, zsmul_rankOneClass]
    have hval : ((AddEquiv.addSubgroupCongr
          (rfl : (⊤ : AddSubgroup (rankOne 2).DiscriminantGroup) = ⊤)).trans
          (AddSubgroup.topEquiv.trans
            (rankOneTwoDiscriminantAntiEquiv.trans AddSubgroup.topEquiv.symm)) x :
          (rankOne (-2)).DiscriminantGroup) = k • rankOneClass (-2) := by
      change rankOneTwoDiscriminantAntiEquiv (x : (rankOne 2).DiscriminantGroup) = _
      rw [hkx, map_zsmul, rankOneTwoDiscriminantAntiEquiv_rankOneClass]
    rw [hval, ← zsmul_rankOneClass 2 k,
      discriminantQuadraticMap_zsmul_rankOneClass 2 even_two k,
      discriminantQuadraticMap_zsmul_rankOneClass (-2) (even_neg.mpr even_two) k,
      ← AddCircle.coe_neg]
    congr 1
    field_simp
    push_cast
    ring

/-- Concrete rank-one gluing witness: gluing `rankOne 2` (`A_1`) and `rankOne (-2)` (`A_1(-1)`)
along their full discriminant groups produces a nontrivial even unimodular hyperbolic-plane-type
lattice of discriminant `1`. -/
private theorem rankOne_two_neg_two_gluing_witness :
    have : NeZero (-2 : ℤ) := ⟨by decide⟩
    ∃ (γ : (⊤ : AddSubgroup (rankOne 2).DiscriminantGroup) ≃+
        (⊤ : AddSubgroup (rankOne (-2)).DiscriminantGroup))
      (hγ : IsQuadraticAntiIsometry (rankOne 2) (rankOne (-2))
        ((isEven_rankOne_iff 2).mpr even_two)
        ((isEven_rankOne_iff (-2)).mpr (even_neg.mpr even_two)) γ),
      Nontrivial (partialGlue (rankOne 2) (rankOne (-2)) γ hγ.isBilinearAntiIsometry) ∧
        (partialGlue (rankOne 2) (rankOne (-2)) γ hγ.isBilinearAntiIsometry).IsEven ∧
        (partialGlue (rankOne 2) (rankOne (-2)) γ hγ.isBilinearAntiIsometry).IsUnimodular := by
  have : NeZero (-2 : ℤ) := ⟨by decide⟩
  let γ := (AddEquiv.addSubgroupCongr
      (rfl : (⊤ : AddSubgroup (rankOne 2).DiscriminantGroup) = ⊤)).trans
    (AddSubgroup.topEquiv.trans
      (rankOneTwoDiscriminantAntiEquiv.trans AddSubgroup.topEquiv.symm))
  refine ⟨γ, isQuadraticAntiIsometry_rankOneTwo_top, ?_,
    isEven_partialGlue _ _ _ _ γ isQuadraticAntiIsometry_rankOneTwo_top,
    isUnimodular_partialGlue_top (rankOne 2) (rankOne (-2)) γ
      isQuadraticAntiIsometry_rankOneTwo_top.isBilinearAntiIsometry⟩
  have h1 : ((1 : ℚ), (0 : ℚ)) ∈
      (partialGlue (rankOne 2) (rankOne (-2)) γ
        isQuadraticAntiIsometry_rankOneTwo_top.isBilinearAntiIsometry).carrier :=
    (mem_partialGlue_left_iff _ _ _ _ 1).mpr ((mem_rankOne_carrier_iff 2 1).mpr ⟨1, by norm_num⟩)
  exact ⟨⟨⟨((1 : ℚ), (0 : ℚ)), h1⟩, 0, fun h0 ↦ by
    have := congrArg (fun z : partialGlue (rankOne 2) (rankOne (-2)) γ
      isQuadraticAntiIsometry_rankOneTwo_top.isBilinearAntiIsometry ↦ (z : ℚ × ℚ).1) h0
    norm_num at this⟩⟩

/-- Concrete witness on `A_2` (`typeARootLattice 2`): `discriminant = 3`, the long root
`typeATwoLongVector` has divisibility `3` dividing
`Nat.card (typeARootLattice 2).DiscriminantGroup`, and any integral overlattice of `A_2` has
index `1` (`M = ⊥`). -/
private theorem typeA_two_divisibility_overlattice_witness :
    Nontrivial (typeARootLattice 2) ∧
      Nat.card (typeARootLattice 2).DiscriminantGroup = 3 ∧
      (typeARootLattice 2).divisibility typeATwoLongVector ∣
        Nat.card (typeARootLattice 2).DiscriminantGroup ∧
      ∀ (M : (typeARootLattice 2).IntermediateCarrier),
        IntermediateCarrier.IsIntegral M → M = ⊥ := by
  refine ⟨⟨⟨typeASimpleRootBasis 2 0, 0, fun h0 ↦ by
    have h := congrFun (congrArg Subtype.val h0) 0
    simp [coe_typeASimpleRootBasis_apply, typeASimpleRoot_apply] at h⟩⟩,
    natCard_discriminantGroup_typeARootLattice 2, ?_, fun M hM ↦ ?_⟩
  · rw [natCard_discriminantGroup_typeARootLattice, divisibility_typeA_two_longVector]
  · have hdvd : IntermediateCarrier.index M ^ 2 ∣ 3 := by
      have h0 := hM.index_sq_dvd_discriminant
      rwa [discriminant_typeARootLattice 2] at h0
    have hidx1 : IntermediateCarrier.index M = 1 := by
      rcases Nat.eq_zero_or_pos (IntermediateCarrier.index M) with h0 | hpos
      · exfalso; rw [h0] at hdvd; norm_num at hdvd
      · have hle : IntermediateCarrier.index M ^ 2 ≤ 3 := Nat.le_of_dvd (by decide) hdvd
        nlinarith
    exact (IntermediateCarrier.index_eq_one_iff M).mp hidx1

private def hammingGen0 : Fin 8 → ZMod 2 := fun _ ↦ 1

private def hammingGen1 : Fin 8 → ZMod 2 := ![1, 1, 1, 1, 0, 0, 0, 0]

private def hammingGen2 : Fin 8 → ZMod 2 := ![1, 1, 0, 0, 1, 1, 0, 0]

private def hammingGen3 : Fin 8 → ZMod 2 := ![1, 0, 1, 0, 1, 0, 1, 0]

private def hammingEncode : (Fin 4 → ZMod 2) →+ (Fin 8 → ZMod 2) where
  toFun u := u 0 • hammingGen0 + u 1 • hammingGen1 + u 2 • hammingGen2 + u 3 • hammingGen3
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp only [Pi.add_apply, add_smul]; ring

private theorem hammingEncode_injective : Function.Injective hammingEncode := by
  decide

/-- The `[8, 4, 4]` extended binary Hamming code in `(Fin 8 → ZMod 2)`, spanned by the all-ones
glue generator `(1, ..., 1)` and three weight-`4` parity rows. -/
def a1EightExtendedHammingCode : AddSubgroup (Fin 8 → ZMod 2) :=
  hammingEncode.range

/-- Membership characterization of the `[8, 4, 4]` extended binary Hamming code. -/
theorem mem_a1EightExtendedHammingCode_iff (c : Fin 8 → ZMod 2) :
    c ∈ a1EightExtendedHammingCode ↔
      ∃ u : Fin 4 → ZMod 2,
        u 0 • (fun _ : Fin 8 ↦ (1 : ZMod 2)) +
        u 1 • ![1, 1, 1, 1, 0, 0, 0, 0] +
        u 2 • ![1, 1, 0, 0, 1, 1, 0, 0] +
        u 3 • ![1, 0, 1, 0, 1, 0, 1, 0] = c :=
  Iff.rfl

private theorem piForm_piFundamentalWeight_fin8_one (x y : Fin 8 → ZMod 2) :
    (typeAPiLattice (fun _ : Fin 8 ↦ 1)).form
        (piFundamentalWeight (fun _ : Fin 8 ↦ 1) x)
        (piFundamentalWeight (fun _ : Fin 8 ↦ 1) y) =
      ((∑ i : Fin 8, (x i).val * (y i).val : ℕ) : ℚ) / 2 := by
  rw [pi_form, piForm_apply]
  have hterm (i : Fin 8) :
      (typeARootLattice 1).form
          (piFundamentalWeight (fun _ : Fin 8 ↦ 1) x i)
          (piFundamentalWeight (fun _ : Fin 8 ↦ 1) y i) =
        (((x i).val * (y i).val : ℕ) : ℚ) / 2 := by
    rw [piFundamentalWeight_apply, piFundamentalWeight_apply, typeARootLattice_form_apply]
    simp only [Fin.sum_univ_one]
    have ha00 : ((CartanMatrix.A 1 0 0 : ℤ) : ℚ) = 2 := by decide
    have hval (a : ZMod 2) : typeAFundamentalWeightAt 1 a.val 0 = (a.val : ℚ) / 2 := by
      have hlt : a.val < 2 := a.val_lt
      interval_cases a.val
      · simp [typeAFundamentalWeightAt_def]
      · simp [typeAFundamentalWeightAt_def]
        norm_num
    rw [ha00, hval (x i), hval (y i)]
    push_cast
    ring
  simp_rw [hterm, div_eq_mul_inv]
  rw [← Finset.sum_mul, Nat.cast_sum]

private theorem hammingEncode_weight_four_dvd (u : Fin 4 → ZMod 2) :
    4 ∣ ∑ i : Fin 8, (hammingEncode u i).val * (hammingEncode u i).val := by
  revert u; decide

/-- Concrete witness on `a1EightGlueCode` over `A_1^⊕8`: `genConstACarrier` is a nontrivial even
integral overlattice containing `genConstBCarrier` as an index-`2` sublattice. -/
private theorem a1EightGlueCode_overlattice_witness :
    let n : Fin 8 → ℕ := fun _ ↦ 1
    Nontrivial (genConstACarrier n a1EightGlueCode) ∧
      genConstBCarrier n a1EightGlueCode ≤ genConstACarrier n a1EightGlueCode ∧
      (genConstBCarrier n a1EightGlueCode).toAddSubgroup.relIndex
        (genConstACarrier n a1EightGlueCode).toAddSubgroup = 2 := by
  intro n
  have hspec := a1EightConstB_spec
  dsimp only at hspec
  obtain ⟨⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, hxy⟩, hidx, _, _, _⟩ := hspec
  have hle := genConstBCarrier_le_genConstACarrier n a1EightGlueCode
  refine ⟨⟨⟨⟨x₀, hle hx₀⟩, ⟨y₀, hle hy₀⟩,
    fun h ↦ hxy (Subtype.ext (congrArg
      (fun z : genConstACarrier n a1EightGlueCode ↦ z.1) h))⟩⟩, hle, hidx⟩

/-- Concrete `E_8`-type even unimodular rank-`8` witness: extending the all-ones glue generator on
`A_1^⊕8` to the `[8, 4, 4]` extended Hamming code `a1EightExtendedHammingCode` produces a
nontrivial even unimodular overlattice of `A_1^⊕8` of index `16` and discriminant `1`. -/
private theorem e8_evenUnimodular_overlattice_witness :
    let n : Fin 8 → ℕ := fun _ ↦ 1
    (fun i : Fin 8 ↦ (1 : ZMod (n i + 1))) ∈ a1EightExtendedHammingCode ∧
      Nat.card a1EightExtendedHammingCode = 16 ∧
      ∃ hEven : IntermediateCarrier.IsEven
          (genConstAIntermediateCarrier n a1EightExtendedHammingCode),
        Nontrivial hEven.isIntegral.toIntegralLattice ∧
          IntermediateCarrier.index (genConstAIntermediateCarrier n a1EightExtendedHammingCode) =
            16 ∧
          hEven.isIntegral.toIntegralLattice.IsUnimodular ∧
          hEven.isIntegral.toIntegralLattice.discriminant = 1 := by
  intro n
  have hmem1 : (fun i : Fin 8 ↦ (1 : ZMod (n i + 1))) ∈ a1EightExtendedHammingCode :=
    ⟨![1, 0, 0, 0], by ext i; simp [hammingEncode, hammingGen0]⟩
  have hcard : Nat.card a1EightExtendedHammingCode = 16 := by
    have hbij : Function.Bijective hammingEncode.rangeRestrict :=
      ⟨fun a b h ↦ hammingEncode_injective (congrArg Subtype.val h),
        hammingEncode.rangeRestrict_surjective⟩
    rw [a1EightExtendedHammingCode,
      Nat.card_congr (Equiv.ofBijective hammingEncode.rangeRestrict hbij).symm,
      Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    decide
  have hEven : IntermediateCarrier.IsEven
      (genConstAIntermediateCarrier n a1EightExtendedHammingCode) := by
    rw [isEven_genConstAIntermediateCarrier_iff]
    rintro _ ⟨u, rfl⟩
    rw [piForm_piFundamentalWeight_fin8_one]
    obtain ⟨m, hm⟩ := hammingEncode_weight_four_dvd u
    refine ⟨(m : ℤ), ?_⟩
    rw [hm]
    push_cast
    ring
  have hne : piFundamentalWeight n (fun _ ↦ 1) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    have hv : ZMod.val (1 : ZMod (n 0 + 1)) = 1 := by decide
    simp only [piFundamentalWeight_apply, typeAFundamentalWeightAt_def, Pi.zero_apply, hv] at h00
    norm_num at h00
  have hmemCarrier : piFundamentalWeight n (fun _ ↦ 1) ∈
      hEven.isIntegral.toIntegralLattice.carrier := by
    rw [IntermediateCarrier.IsIntegral.toIntegralLattice_carrier,
      coe_genConstAIntermediateCarrier, piFundamentalWeight_mem_genConstACarrier_iff]
    exact hmem1
  have hnt : Nontrivial hEven.isIntegral.toIntegralLattice :=
    ⟨⟨⟨piFundamentalWeight n (fun _ ↦ 1), hmemCarrier⟩, 0,
      fun h0 ↦ hne (congrArg Subtype.val h0)⟩⟩
  have hidx : IntermediateCarrier.index
      (genConstAIntermediateCarrier n a1EightExtendedHammingCode) = 16 := by
    rw [index_genConstAIntermediateCarrier, hcard]
  have hbridge := constructionA_discriminant_from_dualCode n a1EightExtendedHammingCode
    hEven.isIntegral
  have hunim : hEven.isIntegral.toIntegralLattice.IsUnimodular := by
    refine hbridge.2.2.mpr ?_
    rw [hcard]
    decide
  have hdisc : hEven.isIntegral.toIntegralLattice.discriminant = 1 :=
    (hEven.isIntegral.toIntegralLattice.isUnimodular_iff_discriminant_eq_one).mp hunim
  exact ⟨hmem1, hcard, hEven, hnt, hidx, hunim, hdisc⟩

end NonVacuityWitnesses

end PaperLib.LinearAlgebra.IntegralLattice.DiscriminantInterop
