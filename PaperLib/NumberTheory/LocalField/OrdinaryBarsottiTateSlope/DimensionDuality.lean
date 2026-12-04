module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.ConnectedEtaleBT
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.FormalLieDuality
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.FrobeniusVerschiebung
public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.HondaGroup
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.DieudonneCartier
import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.HopfFlatness
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Unramified.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Etale
import TauCeti.RingTheory.Flat.Reduced

/-!
# Dimension of Barsotti-Tate Groups and Tate-Demazure Duality

This module defines the dimension `btDim G` of a Barsotti-Tate (`p`-divisible) group `G` over a
local ring `R`, constructs the Frobenius kernels `ker(F_H)` and `ker(F_H^n)` over a field of
characteristic `p`, and proves Tate-Demazure duality `d(G) + d(G^D) = h` and its consequences.

## Main definitions

- `PaperLib.BarsottiTate.btDim`: the dimension `d(G) = dim_{κ(R)} ω_{G_{κ(R)}[p]}`.
- `PaperLib.BarsottiTate.frobeniusKernelObj`, `frobeniusKernelIncl`, `iterFrobeniusKernelObj`,
  `iterFrobeniusKernelIncl`: Frobenius kernels `ker(F_H)` and `ker(F_H^n)` over char `p` fields.

## Main results

- `PaperLib.BarsottiTate.btDim_eq_finrank_cotangentSpace_field`,
  `btDim_eq_finrank_formalCotangent_field`, `btDim_eq_finrank_formalLieAlgebra_field`,
  `btDim_baseChange_localHom`, `btDim_prod`, `btDim_connectedBT`, `btDim_hondaBT`: basic properties.
- `PaperLib.BarsottiTate.finrank_frobeniusKernelObj_eq_pow_cotangent`: `|ker F_H| = p ^ dim ω_H`.
- `PaperLib.BarsottiTate.btDim_add_btDim_serreDual_of_field`, `btDim_add_btDim_serreDual`:
  Tate-Demazure duality `d(G) + d(G^D) = h`.
- `PaperLib.BarsottiTate.isEtale_iff_btDim_eq_zero`, `isMultiplicative_iff_btDim_eq_height`,
  `btDim_le_connectedHeight`, `isShortExactBT_btDim_add`: characterizations and additivity.
- `PaperLib.BarsottiTate.formalCotangent_free_of_isReduced_charP`,
  `formalCotangent_finrank_of_isReduced_charP`, `formalLieAlgebra_free_of_isReduced_charP`,
  `formalLieAlgebra_finrank_of_isReduced_charP`,
  `formalLieAlgebraConnected_free_of_isReduced_charP`,
  `formalLieAlgebraConnected_finrank_of_isReduced_charP`: freeness and rank over reduced
  characteristic-`p` local rings.

## References

- J. Tate (1967), *p-divisible groups*, Proc. Conf. Local Fields (Driebergen, 1966), 158-183.
- M. Demazure (1972), *Lectures on p-Divisible Groups*, Lecture Notes in Math. 302, Springer.
- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups*, LNM 264, Springer.

All declarations in this module are proved unconditionally under standard Lean axioms.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
open TauCeti.AlgebraicGeometry
open FiniteLocallyFreeBicommutativeHopfAlgCat (toBialgHom toBialgHom_comp)
open scoped TensorProduct

universe u

public section

namespace PaperLib.BarsottiTate

private noncomputable abbrev hopfEquiv (R : Type u) [CommRing R] :=
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R

/-! ## Section 1: Dimension `btDim` and Basic Properties -/

section BasicDimension

/-- The dimension `d(G)` of a Barsotti-Tate group `G` over a local ring `R`, defined as the
residue-field dimension of the cotangent space of its special-fiber `p`-torsion `G_{κ(R)}[p]`. -/
noncomputable def btDim {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ} [Fact p.Prime] {h : ℕ}
    (G : BarsottiTateGroup R p h) : ℕ :=
  Module.finrank (IsLocalRing.ResidueField R)
    (cotangentSpace ((G.baseChange (IsLocalRing.residue R)).level 1))

private lemma finite_cotangentSpace {R : Type u} [CommRing R] (H : FiniteGroupScheme R) :
    Module.Finite R (cotangentSpace H) :=
  Module.Finite.of_surjective (TauCeti.Bialgebra.cotangentMap R (coordinateHopfAlgebra R H))
    (TauCeti.Bialgebra.cotangentMap_surjective R (coordinateHopfAlgebra R H))

private noncomputable def cotangentSpaceBaseChangeEquivAlg {R S : Type u} [CommRing R] [CommRing S]
    [inst : Algebra R S] (H : FiniteGroupScheme R) : S ⊗[R] cotangentSpace H ≃ₗ[S]
      cotangentSpace ((baseChangeFiniteGroupScheme (algebraMap R S)).obj H) :=
  (show (algebraMap R S).toAlgebra = inst from by ext r s; exact (Algebra.smul_def r s).symm) ▸
    cotangentSpaceBaseChangeEquiv (algebraMap R S) H

private noncomputable def cotangentSpaceResidueEquiv {R : Type u} [CommRing R] [IsLocalRing R]
    (H : FiniteGroupScheme R) :
    IsLocalRing.ResidueField R ⊗[R] cotangentSpace H ≃ₗ[IsLocalRing.ResidueField R]
      cotangentSpace ((baseChangeFiniteGroupScheme (IsLocalRing.residue R)).obj H) := by
  rw [(IsLocalRing.ResidueField.algebraMap_eq R).symm]; exact cotangentSpaceBaseChangeEquivAlg H

private lemma finrank_cotangentSpace_baseChange_field {k L : Type u} [Field k] [Field L]
    (φ : k →+* L) (H : FiniteGroupScheme k) :
    Module.finrank L (cotangentSpace ((baseChangeFiniteGroupScheme φ).obj H)) =
      Module.finrank k (cotangentSpace H) := by
  let _ : Algebra k L := φ.toAlgebra
  rw [← (cotangentSpaceBaseChangeEquiv φ H).finrank_eq, Module.finrank_baseChange]

private lemma finrank_tensor_trans_eq {R S kR kS M N₁ N₂ : Type u} [CommRing R] [CommRing S]
    [Field kR] [Field kS] [Algebra R S] [Algebra S kS] [Algebra R kR] [Algebra kR kS]
    [Algebra R kS] [IsScalarTower R S kS] [IsScalarTower R kR kS] [AddCommGroup M] [Module R M]
    [AddCommGroup N₁] [Module S N₁] [AddCommGroup N₂] [Module kS N₂] {N₃ : Type u}
    [AddCommGroup N₃] [Module kR N₃] (e1 : kS ⊗[S] N₁ ≃ₗ[kS] N₂) (e2 : S ⊗[R] M ≃ₗ[S] N₁)
    (e3 : kR ⊗[R] M ≃ₗ[kR] N₃) : Module.finrank kS N₂ = Module.finrank kR N₃ := by
  let eL := (TensorProduct.AlgebraTensorModule.cancelBaseChange R S kS kS M).symm.trans
    ((e2.baseChange S kS _ _).trans e1)
  let eR := (TensorProduct.AlgebraTensorModule.cancelBaseChange R kR kS kS M).symm.trans
    (e3.baseChange kR kS _ _)
  rw [← eL.finrank_eq, eR.finrank_eq, Module.finrank_baseChange]

private lemma finrank_cotangentSpace_residue_baseChange {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] (H : FiniteGroupScheme R) :
    Module.finrank (IsLocalRing.ResidueField S) (cotangentSpace
      ((baseChangeFiniteGroupScheme (IsLocalRing.residue S)).obj
        ((baseChangeFiniteGroupScheme φ).obj H))) = Module.finrank (IsLocalRing.ResidueField R)
      (cotangentSpace ((baseChangeFiniteGroupScheme (IsLocalRing.residue R)).obj H)) := by
  let _ : Algebra R S := φ.toAlgebra
  let _ : Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) :=
    (IsLocalRing.ResidueField.map φ).toAlgebra
  let _ : Algebra R (IsLocalRing.ResidueField S) := ((IsLocalRing.residue S).comp φ).toAlgebra
  have : IsScalarTower R S (IsLocalRing.ResidueField S) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change IsLocalRing.residue S (φ r) = algebraMap S (IsLocalRing.ResidueField S) (φ r)
    exact (IsLocalRing.ResidueField.algebraMap_eq S).symm ▸ rfl
  have : IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change IsLocalRing.residue S (φ r) =
        IsLocalRing.ResidueField.map φ (algebraMap R (IsLocalRing.ResidueField R) r)
      rw [IsLocalRing.ResidueField.algebraMap_eq R]
      exact (IsLocalRing.ResidueField.map_residue φ r).symm
  exact finrank_tensor_trans_eq (cotangentSpaceResidueEquiv ((baseChangeFiniteGroupScheme φ).obj H))
    (cotangentSpaceBaseChangeEquiv φ H) (cotangentSpaceResidueEquiv H)

/-- Over a field `k`, `btDim G` equals `Module.finrank k (cotangentSpace (G.level 1))`. -/
theorem btDim_eq_finrank_cotangentSpace_field {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {h : ℕ}
    (G : BarsottiTateGroup k p h) : btDim G = Module.finrank k (cotangentSpace (G.level 1)) :=
  finrank_cotangentSpace_baseChange_field (IsLocalRing.residue k) (G.level 1)

/-- Over a field `k` of characteristic `p`, `btDim G = finrank k (formalCotangent G)`. -/
theorem btDim_eq_finrank_formalCotangent_field {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] {h : ℕ} (G : BarsottiTateGroup k p h) :
    btDim G = Module.finrank k (formalCotangent G) := by
  rw [btDim_eq_finrank_cotangentSpace_field, (formalCotangentEquivLevelOne G).finrank_eq]

/-- Over a field `k` of characteristic `p`, `btDim G = finrank k (formalLieAlgebra G)`. -/
theorem btDim_eq_finrank_formalLieAlgebra_field {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] {h : ℕ} (G : BarsottiTateGroup k p h) :
    btDim G = Module.finrank k (formalLieAlgebra G) := by
  have : Module.Finite k (cotangentSpace (G.level 1)) := finite_cotangentSpace (G.level 1)
  have : FiniteDimensional k (formalCotangent G) :=
    Module.Finite.equiv (formalCotangentEquivLevelOne G).symm
  rw [btDim_eq_finrank_formalCotangent_field, ← Subspace.dual_finrank_eq]

/-- Isomorphic Barsotti-Tate groups over a local ring have the same dimension. -/
theorem btDim_of_iso {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ} [Fact p.Prime] {h₁ h₂ : ℕ}
    {G : BarsottiTateGroup R p h₁} {H : BarsottiTateGroup R p h₂} (e : BarsottiTateIso G H) :
    btDim G = btDim H :=
  (cotangentSpaceIso ((baseChangeFiniteGroupScheme (IsLocalRing.residue R)).mapIso
    (e.levelIso 1))).symm.finrank_eq

/-- Dimension is invariant under base change along any local homomorphism of local rings. -/
theorem btDim_baseChange_localHom {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] {p : ℕ} [Fact p.Prime] {h : ℕ}
    (G : BarsottiTateGroup R p h) : btDim (G.baseChange φ) = btDim G :=
  finrank_cotangentSpace_residue_baseChange φ (G.level 1)

/-- Dimension is invariant under base change along any field homomorphism. -/
theorem btDim_baseChange_field {k L : Type u} [Field k] [Field L] (φ : k →+* L)
    {p : ℕ} [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup k p h) :
    btDim (G.baseChange φ) = btDim G := btDim_baseChange_localHom φ G

/-- Dimension is additive on binary products of Barsotti-Tate groups. -/
theorem btDim_prod {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ} [Fact p.Prime] {h₁ h₂ : ℕ}
    (G₁ : BarsottiTateGroup R p h₁) (G₂ : BarsottiTateGroup R p h₂) :
    btDim (G₁.prod G₂) = btDim G₁ + btDim G₂ := by
  let k := IsLocalRing.ResidueField R; let φ := IsLocalRing.residue R
  have : Module.Finite k (cotangentSpace ((G₁.baseChange φ).level 1)) := finite_cotangentSpace _
  have : Module.Finite k (cotangentSpace ((G₂.baseChange φ).level 1)) := finite_cotangentSpace _
  let eTot : cotangentSpace (((G₁.prod G₂).baseChange φ).level 1) ≃ₗ[k]
      cotangentSpace ((G₁.baseChange φ).level 1) × cotangentSpace ((G₂.baseChange φ).level 1) :=
    (cotangentSpaceResidueEquiv ((G₁.prod G₂).level 1)).symm.trans
      (((cotangentSpaceProdEquiv (G₁.level 1) (G₂.level 1)).baseChange R k _ _).trans
        ((TensorProduct.prodRight R k k _ _).trans
          (LinearEquiv.prodCongr (cotangentSpaceResidueEquiv (G₁.level 1))
            (cotangentSpaceResidueEquiv (G₂.level 1)))))
  change Module.finrank k (cotangentSpace (((G₁.prod G₂).baseChange φ).level 1)) = _
  rw [eTot.finrank_eq, Module.finrank_prod]; rfl

/-- Every étale Barsotti-Tate group over a local ring has dimension `0`. -/
theorem btDim_eq_zero_of_isEtale {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ} [Fact p.Prime]
    {h : ℕ} {G : BarsottiTateGroup R p h} (hEt : G.IsEtale) : btDim G = 0 := by
  have : Etale ((G.baseChange (IsLocalRing.residue R)).level 1).obj.obj.X.hom :=
    ((BarsottiTateGroup.isEtale_def _).mp (hEt.baseChange (IsLocalRing.residue R))) 1
  have : Subsingleton (cotangentSpace ((G.baseChange (IsLocalRing.residue R)).level 1)) :=
    subsingleton_cotangentSpace_of_etale _
  exact Module.finrank_zero_of_subsingleton

/-- The constant étale Barsotti-Tate group `(ℚ_p / ℤ_p)^r` has dimension `0`. -/
@[simp] theorem btDim_constantEtaleBT {R : Type u} [CommRing R] [IsLocalRing R] (p : ℕ)
    [Fact p.Prime] (r : ℕ) : btDim (constantEtaleBT R p r) = 0 :=
  btDim_eq_zero_of_isEtale (BarsottiTateGroup.isEtale_constantEtaleBT r)

/-- Over a Henselian local ring `R`, the connected component `G^0` has the same dimension as `G`. -/
@[simp] theorem btDim_connectedBT {R : Type u} [CommRing R] [HenselianLocalRing R] {p : ℕ}
    [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) : btDim (connectedBT G) = btDim G :=
  ((cotangentSpaceResidueEquiv ((connectedBT G).level 1)).symm.trans
    (((cotangentSpaceConnectedEquiv (G.level 1)).symm.baseChange R (IsLocalRing.ResidueField R)
      _ _).trans (cotangentSpaceResidueEquiv (G.level 1)))).finrank_eq

/-- Over a Henselian local ring `R`, the étale quotient `G^{et}` has dimension `0`. -/
@[simp] theorem btDim_etaleBT {R : Type u} [CommRing R] [HenselianLocalRing R] {p : ℕ}
    [Fact p.Prime] {h : ℕ} (G : BarsottiTateGroup R p h) : btDim (etaleBT G) = 0 :=
  btDim_eq_zero_of_isEtale (isEtale_etaleBT G)

/-- Over a local ring of characteristic `p`, `hondaBT R p h` has dimension `1`. -/
@[simp] theorem btDim_hondaBT {R : Type u} [CommRing R] [IsLocalRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (h : ℕ+) : btDim (hondaBT R p h) = 1 := by
  let k := IsLocalRing.ResidueField R
  let eTot :
      cotangentSpace (((hondaBT R p h).baseChange (IsLocalRing.residue R)).level 1) ≃ₗ[k] k :=
    (cotangentSpaceResidueEquiv ((hondaBT R p h).level 1)).symm.trans
      (((hondaBTLevelOneCotangentEquiv R p h).baseChange R k _ _).trans
        (TensorProduct.AlgebraTensorModule.rid R k k))
  change Module.finrank k _ = 1; rw [eTot.finrank_eq, Module.finrank_self]

end BasicDimension

/-! ## Section 2: Frobenius Kernels over a Field of Characteristic `p` -/

section FrobeniusKernels

private noncomputable def hopfKerCat {k : Type u} [Field k] {H₁ H₂ : FiniteGroupScheme k}
    (f : H₁ ⟶ H₂) : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} k :=
  let A₁ := coordinateHopfAlgebra k H₁
  let J := CommHopfAlgCat.kernelHopfIdeal (coordHopfMap f).hom
  let Q := CommHopfAlgCat.quotient A₁.obj J
  have hfin : Module.Finite k Q := Module.Finite.of_surjective
    (CommHopfAlgCat.mkQuotient A₁.obj J).hom.toLinearMap
    (CommHopfAlgCat.mkQuotient_surjective A₁.obj J)
  ⟨Q, (TauCeti.finiteLocallyFreeBicommutativeHopfAlgProperty_iff k Q).mpr
    ⟨hfin, inferInstance, isCocomm_quotient J⟩⟩

private noncomputable def hopfKerQuotMap {k : Type u} [Field k] {H₁ H₂ : FiniteGroupScheme k}
    (f : H₁ ⟶ H₂) : coordinateHopfAlgebra k H₁ ⟶ hopfKerCat f :=
  ObjectProperty.homMk (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k H₁).obj
    (CommHopfAlgCat.kernelHopfIdeal (coordHopfMap f).hom))

private noncomputable def hopfKerObj {k : Type u} [Field k] {H₁ H₂ : FiniteGroupScheme k}
    (f : H₁ ⟶ H₂) : FiniteGroupScheme k := (hopfEquiv k).functor.obj (op (hopfKerCat f))

private noncomputable def hopfKerCoordIso {k : Type u} [Field k] {H₁ H₂ : FiniteGroupScheme k}
    (f : H₁ ⟶ H₂) : coordinateHopfAlgebra k (hopfKerObj f) ≅ hopfKerCat f :=
  ((hopfEquiv k).unitIso.app (op (hopfKerCat f))).unop

private noncomputable def hopfKerIncl {k : Type u} [Field k] {H₁ H₂ : FiniteGroupScheme k}
    (f : H₁ ⟶ H₂) : hopfKerObj f ⟶ H₁ :=
  ofCoordHopfMap (hopfKerQuotMap f ≫ (hopfKerCoordIso f).inv)

private lemma surjective_coordHopfMap_hopfKerIncl {k : Type u} [Field k]
    {H₁ H₂ : FiniteGroupScheme k} (f : H₁ ⟶ H₂) :
    Function.Surjective (toBialgHom (coordHopfMap (hopfKerIncl f))) := by
  rw [hopfKerIncl, coordHopfMap_ofCoordHopfMap, toBialgHom_comp]
  exact (ConcreteCategory.bijective_of_isIso (hopfKerCoordIso f).inv).2.comp
    (CommHopfAlgCat.mkQuotient_surjective (coordinateHopfAlgebra k H₁).obj _)

private lemma mono_hopfKerIncl {k : Type u} [Field k] {H₁ H₂ : FiniteGroupScheme k}
    (f : H₁ ⟶ H₂) : Mono (hopfKerIncl f) := by
  refine ⟨fun {W} g₁ g₂ h ↦ coordHopfMap_injective ?_⟩
  have h' : coordHopfMap (hopfKerIncl f) ≫ coordHopfMap g₁ =
      coordHopfMap (hopfKerIncl f) ≫ coordHopfMap g₂ := by
    rw [← coordHopfMap_comp, ← coordHopfMap_comp, h]
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro y
  obtain ⟨x, rfl⟩ := surjective_coordHopfMap_hopfKerIncl f y
  simpa [toBialgHom_comp] using congrArg (fun m ↦ toBialgHom m x) h'

private lemma hopfKerIncl_comp {k : Type u} [Field k] {H₁ H₂ : FiniteGroupScheme k}
    (f : H₁ ⟶ H₂) : hopfKerIncl f ≫ f = zeroHom (hopfKerObj f) H₂ := by
  apply coordHopfMap_injective
  rw [coordHopfMap_comp, hopfKerIncl, coordHopfMap_ofCoordHopfMap, coordHopfMap_zeroHom,
    ← Category.assoc]
  have hfq : coordHopfMap f ≫ hopfKerQuotMap f = ObjectProperty.homMk
      (_root_.CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom k (hopfKerCat f).obj).comp
        (Bialgebra.counitBialgHom k (coordinateHopfAlgebra k H₂).obj))) :=
    ObjectProperty.hom_ext _ (CommHopfAlgCat.comp_mkQuotient_kernelHopfIdeal (coordHopfMap f).hom)
  rw [hfq]; apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro a
  exact (toBialgHom (hopfKerCoordIso f).inv).toAlgHom.commutes _

private lemma hopfKer_isKernel {k : Type u} [Field k] {H₁ H₂ : FiniteGroupScheme k}
    (f : H₁ ⟶ H₂) {W : FiniteGroupScheme k} (u : W ⟶ H₁) (hu : u ≫ f = zeroHom W H₂) :
    ∃! l : W ⟶ hopfKerObj f, l ≫ hopfKerIncl f = u := by
  have huf : (coordHopfMap f).hom ≫ (coordHopfMap u).hom = _root_.CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom k (coordinateHopfAlgebra k W).obj).comp
        (Bialgebra.counitBialgHom k (coordinateHopfAlgebra k H₂).obj)) := by
    have h1 : coordHopfMap f ≫ coordHopfMap u = coordHopfMap (zeroHom W H₂) := by
      rw [← coordHopfMap_comp, hu]
    rw [coordHopfMap_zeroHom] at h1; exact congrArg (fun m ↦ m.hom) h1
  have hJ_le :=
    (CommHopfAlgCat.comp_eq_unit_comp_counit_iff (coordHopfMap f).hom (coordHopfMap u).hom).mp huf
  let l : W ⟶ hopfKerObj f := ofCoordHopfMap ((hopfKerCoordIso f).hom ≫
    ObjectProperty.homMk (CommHopfAlgCat.liftQuotient _ (coordHopfMap u).hom hJ_le))
  have hl : l ≫ hopfKerIncl f = u := by
    apply coordHopfMap_injective
    rw [coordHopfMap_comp, hopfKerIncl, coordHopfMap_ofCoordHopfMap, coordHopfMap_ofCoordHopfMap,
      Category.assoc, Iso.inv_hom_id_assoc]
    exact ObjectProperty.hom_ext _ (CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ hJ_le)
  have : Mono (hopfKerIncl f) := mono_hopfKerIncl f
  exact ⟨l, hl, fun l' hl' ↦ (cancel_mono (hopfKerIncl f)).mp (hl'.trans hl.symm)⟩

private lemma ker_coordHopfMap_hopfKerIncl {k : Type u} [Field k] {H₁ H₂ : FiniteGroupScheme k}
    (f : H₁ ⟶ H₂) : RingHom.ker (toBialgHom (coordHopfMap (hopfKerIncl f))).toAlgHom.toRingHom =
      (CommHopfAlgCat.kernelHopfIdeal (coordHopfMap f).hom).toIdeal := by
  ext a; rw [RingHom.mem_ker, hopfKerIncl, coordHopfMap_ofCoordHopfMap, toBialgHom_comp]
  let eInv := toBialgHom (hopfKerCoordIso f).inv
  have hinj := (ConcreteCategory.bijective_of_isIso (hopfKerCoordIso f).inv).1
  change eInv (toBialgHom (hopfKerQuotMap f) a) = 0 ↔ _
  rw [show eInv (toBialgHom (hopfKerQuotMap f) a) = 0 ↔ toBialgHom (hopfKerQuotMap f) a = 0 from
    ⟨fun h ↦ hinj (h.trans (map_zero eInv).symm), fun h ↦ h ▸ map_zero eInv⟩]
  exact Ideal.Quotient.eq_zero_iff_mem

private lemma finrank_hopfKerObj_eq {k : Type u} [Field k] {H₁ H₂ : FiniteGroupScheme k}
    (f : H₁ ⟶ H₂) : Module.finrank k (coordinateHopfAlgebra k (hopfKerObj f)) = Module.finrank k
      (coordinateHopfAlgebra k H₁ ⧸ (CommHopfAlgCat.kernelHopfIdeal (coordHopfMap f).hom).toIdeal)
        :=
  (LinearEquiv.ofBijective (toBialgHom (hopfKerCoordIso f).hom).toLinearMap
    (ConcreteCategory.bijective_of_isIso (hopfKerCoordIso f).hom)).finrank_eq

/-- The Frobenius kernel `ker(F_H)` of a finite commutative group scheme `H` in char `p`. -/
noncomputable def frobeniusKernelObj {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (H : FiniteGroupScheme k) : FiniteGroupScheme k := hopfKerObj (relativeFrobenius p H)

/-- The canonical closed immersion `ker(F_H) ↪ H` over a field `k` of characteristic `p`. -/
noncomputable def frobeniusKernelIncl {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (H : FiniteGroupScheme k) : frobeniusKernelObj p H ⟶ H := hopfKerIncl (relativeFrobenius p H)

/-- The `n`-th iterated Frobenius kernel `ker(F_H^n)` in characteristic `p`. -/
noncomputable def iterFrobeniusKernelObj {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) (H : FiniteGroupScheme k) : FiniteGroupScheme k :=
  hopfKerObj (iterRelativeFrobenius p n H)

/-- The canonical closed immersion `ker(F_H^n) ↪ H` over a field `k` of characteristic `p`. -/
noncomputable def iterFrobeniusKernelIncl {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) (H : FiniteGroupScheme k) : iterFrobeniusKernelObj p n H ⟶ H :=
  hopfKerIncl (iterRelativeFrobenius p n H)

/-- The composition `ker(F_H) ↪ H → H^{(p)}` vanishes. -/
@[simp] theorem frobeniusKernelIncl_comp_relativeFrobenius {k : Type u} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (H : FiniteGroupScheme k) :
    frobeniusKernelIncl p H ≫ relativeFrobenius p H =
      zeroHom (frobeniusKernelObj p H) (frobeniusTwist p H) := hopfKerIncl_comp _

/-- The composition `ker(F_H^n) ↪ H → H^{(p^n)}` vanishes. -/
@[simp] theorem iterFrobeniusKernelIncl_comp_iterRelativeFrobenius {k : Type u} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (n : ℕ) (H : FiniteGroupScheme k) :
    iterFrobeniusKernelIncl p n H ≫ iterRelativeFrobenius p n H =
      zeroHom (iterFrobeniusKernelObj p n H) (frobeniusTwistIter p n H) := hopfKerIncl_comp _

/-- The Frobenius kernel inclusion `ker(F_H) ↪ H` is a closed immersion. -/
theorem isClosedImmersion_frobeniusKernelIncl {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (H : FiniteGroupScheme k) :
    IsClosedImmersion ((forgetToGrp k).map (frobeniusKernelIncl p H)).hom.hom.left :=
  (isClosedImmersion_iff_surjective_coordHopfMap _).mpr (surjective_coordHopfMap_hopfKerIncl _)

/-- The iterated Frobenius kernel inclusion `ker(F_H^n) ↪ H` is a closed immersion. -/
theorem isClosedImmersion_iterFrobeniusKernelIncl {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) (H : FiniteGroupScheme k) :
    IsClosedImmersion ((forgetToGrp k).map (iterFrobeniusKernelIncl p n H)).hom.hom.left :=
  (isClosedImmersion_iff_surjective_coordHopfMap _).mpr (surjective_coordHopfMap_hopfKerIncl _)

/-- The Frobenius kernel inclusion `ker(F_H) ↪ H` is a monomorphism. -/
theorem mono_frobeniusKernelIncl {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (H : FiniteGroupScheme k) : Mono (frobeniusKernelIncl p H) := mono_hopfKerIncl _

/-- The iterated Frobenius kernel inclusion `ker(F_H^n) ↪ H` is a monomorphism. -/
theorem mono_iterFrobeniusKernelIncl {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) (H : FiniteGroupScheme k) : Mono (iterFrobeniusKernelIncl p n H) := mono_hopfKerIncl _

/-- Universal property of the Frobenius kernel `ker(F_H)`. -/
theorem frobeniusKernel_isKernel {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (H : FiniteGroupScheme k) {W : FiniteGroupScheme k} (u : W ⟶ H)
    (hu : u ≫ relativeFrobenius p H = zeroHom W (frobeniusTwist p H)) :
    ∃! l : W ⟶ frobeniusKernelObj p H, l ≫ frobeniusKernelIncl p H = u :=
  hopfKer_isKernel (relativeFrobenius p H) u hu

/-- Universal property of the iterated Frobenius kernel `ker(F_H^n)`. -/
theorem iterFrobeniusKernel_isKernel {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) (H : FiniteGroupScheme k) {W : FiniteGroupScheme k} (u : W ⟶ H)
    (hu : u ≫ iterRelativeFrobenius p n H = zeroHom W (frobeniusTwistIter p n H)) :
    ∃! l : W ⟶ iterFrobeniusKernelObj p n H, l ≫ iterFrobeniusKernelIncl p n H = u :=
  hopfKer_isKernel (iterRelativeFrobenius p n H) u hu

private lemma baseChange_hom_mem_span {k S : Type u} [Field k] [Field S] [Algebra k S]
    (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} k)
    (B : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} S)
    (fH : FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S A ⟶ B) (s : Set B)
    (hstep : ∀ (r : S) (a : A),
      fH (Algebra.TensorProduct.includeLeftRingHom r *
        Algebra.TensorProduct.includeRight (R := k) (A := S) a) ∈ Submodule.span S s)
    (z : FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S A) : fH z ∈ Submodule.span S s := by
  refine TensorProduct.inductionOn (R := k) (M := S) (N := A) z (fun r a ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
  rw [show r ⊗ₜ[k] a = Algebra.TensorProduct.includeLeftRingHom r *
      Algebra.TensorProduct.includeRight (R := k) (A := S) a by
    change _ = (r ⊗ₜ[k] (1 : A)) * ((1 : S) ⊗ₜ[k] a)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
  exact hstep r a

private lemma relativeFrobenius_coordHopfMap_range_spec {k : Type u} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (H : FiniteGroupScheme k) :
    let φ := toBialgHom (coordHopfMap (relativeFrobenius p H))
    (∀ a : coordinateHopfAlgebra k H, ∃ y, φ y = a ^ p) ∧
    (∀ y, φ y ∈ Submodule.span k (Set.range fun a : coordinateHopfAlgebra k H ↦ a ^ p)) := by
  intro φ; let _ : Algebra k k := (frobenius k p).toAlgebra
  obtain ⟨eF, hFr, hFa⟩ := exists_coordHopfBaseChange_relativeFrobenius p H
  let fH := eF.hom ≫ (hopfEquiv k).rightOp.inverse.map (relativeFrobenius p H).op
  have heval : ∀ z, φ (eF.hom z) = fH z := fun z ↦ by
    change (toBialgHom (eF.hom ≫ coordHopfMap (relativeFrobenius p H))) z = _
    rw [coordHopfMap_def]; rfl
  refine ⟨fun a ↦ ⟨eF.hom (Algebra.TensorProduct.includeRight (R := k) (A := k) a),
    (heval _).trans (hFa a)⟩, fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso eF.hom).2 y; rw [heval]
  exact baseChange_hom_mem_span (k := k) (S := k) (coordinateHopfAlgebra k H)
    (coordinateHopfAlgebra k H) fH (Set.range fun a : coordinateHopfAlgebra k H ↦ a ^ p)
    (fun r a ↦ by
      rw [map_mul, hFr r, hFa a, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨a, rfl⟩)) z

/-- Over a field `k` of char `p`, `dim_k O(ker(F_H)) = p ^ dim_k ω_H`. -/
theorem finrank_frobeniusKernelObj_eq_pow_cotangent {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (H : FiniteGroupScheme k) :
    Module.finrank k (coordinateHopfAlgebra k (frobeniusKernelObj p H)) =
      p ^ Module.finrank k (cotangentSpace H) := by
  let A := coordinateHopfAlgebra k H; let φ := toBialgHom (coordHopfMap (relativeFrobenius p H))
  let q := toBialgHom (coordHopfMap (frobeniusKernelIncl p H))
  have hsurj_q : Function.Surjective q := surjective_coordHopfMap_hopfKerIncl _
  have hker_q : RingHom.ker q.toAlgHom.toRingHom =
      (CommHopfAlgCat.kernelHopfIdeal (coordHopfMap (relativeFrobenius p H)).hom).toIdeal :=
    ker_coordHopfMap_hopfKerIncl (relativeFrobenius p H)
  have : Nontrivial A := (Bialgebra.counitAlgHom k A).toRingHom.domain_nontrivial
  have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
  obtain ⟨hpow_hit, hrange_span⟩ := relativeFrobenius_coordHopfMap_range_spec p H
  have hker_le_sq : RingHom.ker q.toAlgHom.toRingHom ≤
      TauCeti.Bialgebra.AugmentationIdeal k A ^ 2 := by
    rw [hker_q, CommHopfAlgCat.kernelHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
    intro y hy; change φ y ∈ TauCeti.Bialgebra.AugmentationIdeal k A ^ 2
    rw [HopfIdeal.augmentation_toIdeal] at hy
    have hεφ : Coalgebra.counit (R := k) (φ y) = 0 :=
      (LinearMap.congr_fun (CoalgHom.counit_comp φ.toCoalgHom) y).trans hy
    have hmem : φ y - algebraMap k A (Coalgebra.counit (R := k) (φ y)) ∈
        TauCeti.Bialgebra.AugmentationIdeal k A ^ 2 := by
      refine Submodule.span_induction (p := fun x _ ↦ x - algebraMap k A
          (Coalgebra.counit (R := k) x) ∈ TauCeti.Bialgebra.AugmentationIdeal k A ^ 2)
        ?_ (by simp) (fun x₁ x₂ _ _ h₁ h₂ ↦ ?_) (fun r x _ hx' ↦ ?_) (hrange_span y)
      · rintro _ ⟨a, rfl⟩
        let a₀ : A := a - algebraMap k A (Coalgebra.counit (R := k) a)
        have ha₀ : a₀ ∈ TauCeti.Bialgebra.AugmentationIdeal k A := by
          change Coalgebra.counit (R := k) (a - algebraMap k A (Coalgebra.counit (R := k) a)) = 0
          rw [map_sub, Bialgebra.counit_algebraMap, sub_self]
        rw [show a ^ p - algebraMap k A (Coalgebra.counit (R := k) (a ^ p)) = a₀ ^ p by
          have hεp : Coalgebra.counit (R := k) (a ^ p) = (Coalgebra.counit (R := k) a) ^ p :=
            map_pow (Bialgebra.counitAlgHom k A) a p
          have h1 : a ^ p = (a₀ + algebraMap k A (Coalgebra.counit (R := k) a)) ^ p :=
            congrArg (· ^ p) (by dsimp only [a₀]; ring)
          rw [hεp, map_pow, h1, add_pow_char, add_sub_cancel_right]]
        exact Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le (Ideal.pow_mem_pow ha₀ p)
      · rw [show (x₁ + x₂) - algebraMap k A (Coalgebra.counit (R := k) (x₁ + x₂)) =
            (x₁ - algebraMap k A (Coalgebra.counit (R := k) x₁)) +
            (x₂ - algebraMap k A (Coalgebra.counit (R := k) x₂)) by rw [map_add, map_add]; ring]
        exact Ideal.add_mem _ h₁ h₂
      · rw [show (r • x) - algebraMap k A (Coalgebra.counit (R := k) (r • x)) =
            algebraMap k A r * (x - algebraMap k A (Coalgebra.counit (R := k) x)) by
          rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def, mul_sub]]
        exact Ideal.mul_mem_left _ (algebraMap k A r) hx'
    rwa [hεφ, map_zero, sub_zero] at hmem
  have hp_kill : ∀ b ∈ TauCeti.Bialgebra.AugmentationIdeal k
      (coordinateHopfAlgebra k (frobeniusKernelObj p H)), b ^ p = 0 := by
    intro b hb; obtain ⟨a, rfl⟩ := hsurj_q b; obtain ⟨y, hy⟩ := hpow_hit a
    have ha : Coalgebra.counit (R := k) a = 0 :=
      (LinearMap.congr_fun (CoalgHom.counit_comp q.toCoalgHom) a).symm.trans hb
    have hεy : Coalgebra.counit (R := k) y = 0 := by
      rw [← LinearMap.congr_fun (CoalgHom.counit_comp φ.toCoalgHom) y]
      change (Bialgebra.counitAlgHom k A) (φ y) = 0
      rw [hy, map_pow, show (Bialgebra.counitAlgHom k A) a = 0 from ha,
        zero_pow (Fact.out : p.Prime).ne_zero]
    rw [← map_pow]
    exact (hker_q ▸ hy ▸ CommHopfAlgCat.mem_kernelHopfIdeal_of_mem_augmentation
      (coordHopfMap (relativeFrobenius p H)).hom hεy : a ^ p ∈ RingHom.ker q.toAlgHom.toRingHom)
  have hbij := bijective_cotangentSpaceMap_of_surjective_of_ker_le_sq q hsurj_q hker_le_sq
  rw [finrank_eq_pow_cotangent_of_height_one (frobeniusKernelObj p H) hp_kill,
    (LinearEquiv.ofBijective (TauCeti.Bialgebra.cotangentSpaceMap q) hbij).symm.finrank_eq]

end FrobeniusKernels

/-! ## Section 3: Tate-Demazure Duality `d(G) + d(G^D) = h` and Consequences -/

section TateDemazureDuality

private noncomputable def leftTransAlgHom {L A : Type u} [CommRing L] [CommRing A]
    [HopfAlgebra L A] (y : A →ₐ[L] L) : A →ₐ[L] A :=
  (Algebra.TensorProduct.lid L A).toAlgHom.comp
    ((Algebra.TensorProduct.map y (AlgHom.id L A)).comp (Bialgebra.comulAlgHom L A))

private lemma leftTransAlgHom_comp_antipode {L A : Type u} [CommRing L] [CommRing A]
    [HopfAlgebra L A] (y : A →ₐ[L] L) (x : A) :
    leftTransAlgHom (y.comp (HopfAlgebra.antipodeAlgHom L A)) (leftTransAlgHom y x) = x := by
  let yS := y.comp (HopfAlgebra.antipodeAlgHom L A)
  let μ : A ⊗[L] A →ₗ[L] L :=
    (TensorProduct.lid L L).toLinearMap ∘ₗ TensorProduct.map y.toLinearMap yS.toLinearMap
  have hconv : μ ∘ₗ Coalgebra.comul (R := L) = Coalgebra.counit (R := L) := by
    have hμ : μ = y.toLinearMap ∘ₗ LinearMap.mul' L A ∘ₗ
        LinearMap.lTensor A (HopfAlgebra.antipode L) := by ext u v; simp [μ, yS]
    ext a; rw [LinearMap.comp_apply, hμ, LinearMap.comp_apply, LinearMap.comp_apply]
    change y ((LinearMap.mul' L A ∘ₗ LinearMap.lTensor A (HopfAlgebra.antipode L) ∘ₗ
      Coalgebra.comul (R := L)) a) = _
    rw [LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := L) (A := A)) a]
    exact y.commutes _
  have h1 : (leftTransAlgHom yS).toLinearMap ∘ₗ (TensorProduct.lid L A).toLinearMap ∘ₗ
        TensorProduct.map y.toLinearMap LinearMap.id =
      (TensorProduct.lid L A).toLinearMap ∘ₗ TensorProduct.map μ LinearMap.id ∘ₗ
        (TensorProduct.assoc L A A A).symm.toLinearMap ∘ₗ
        LinearMap.lTensor A (Coalgebra.comul (R := L)) := by
    ext a b
    have h2 : y a • ((TensorProduct.lid L A).toLinearMap ∘ₗ
          TensorProduct.map yS.toLinearMap LinearMap.id) =
        (TensorProduct.lid L A).toLinearMap ∘ₗ TensorProduct.map μ LinearMap.id ∘ₗ
          (TensorProduct.assoc L A A A).symm.toLinearMap ∘ₗ
          TensorProduct.mk L A (A ⊗[L] A) a := by ext c d; simp [μ, smul_smul]
    change leftTransAlgHom yS (y a • b) = _; rw [map_smul]
    exact LinearMap.congr_fun h2 (Coalgebra.comul (R := L) b)
  have hcomp : (leftTransAlgHom yS).toLinearMap ∘ₗ (leftTransAlgHom y).toLinearMap =
      LinearMap.id := by
    calc (leftTransAlgHom yS).toLinearMap ∘ₗ (leftTransAlgHom y).toLinearMap
        = ((leftTransAlgHom yS).toLinearMap ∘ₗ (TensorProduct.lid L A).toLinearMap ∘ₗ
            TensorProduct.map y.toLinearMap LinearMap.id) ∘ₗ Coalgebra.comul (R := L) := by ext; rfl
      _ = (TensorProduct.lid L A).toLinearMap ∘ₗ TensorProduct.map μ LinearMap.id ∘ₗ
            ((TensorProduct.assoc L A A A).symm.toLinearMap ∘ₗ
              (LinearMap.lTensor A (Coalgebra.comul (R := L)) ∘ₗ Coalgebra.comul (R := L))) := by
          rw [h1]; ext; rfl
      _ = (TensorProduct.lid L A).toLinearMap ∘ₗ TensorProduct.map μ LinearMap.id ∘ₗ
            (LinearMap.rTensor A (Coalgebra.comul (R := L)) ∘ₗ Coalgebra.comul (R := L)) := by
          rw [← Coalgebra.coassoc]; ext a; simp
      _ = (TensorProduct.lid L A).toLinearMap ∘ₗ
            (LinearMap.rTensor A (Coalgebra.counit (R := L)) ∘ₗ Coalgebra.comul (R := L)) := by
          congr 1; rw [← LinearMap.comp_assoc]; congr 1; ext u v
          simpa using congrArg (· ⊗ₜ[L] v) (LinearMap.congr_fun hconv u)
      _ = LinearMap.id := by rw [Coalgebra.rTensor_counit_comp_comul]; ext; simp
  exact LinearMap.congr_fun hcomp x

private lemma hopf_proj_matrix_spec {L : Type u} [Field L]
    {B A : _root_.CommHopfAlgCat.{u} L} [Module.Finite L A] (f : B ⟶ A) :
    let J := (CommHopfAlgCat.kernelHopfIdeal f).toIdeal
    let m := Module.finrank L (A ⧸ J)
    ∃ (a : Fin m → A) (π : Fin m → (A →ₗ[L] A)) (M : Matrix (Fin m) (Fin m) A),
      (∀ i j, M i j = π i (a j)) ∧
      (∀ (i : Fin m) (b : B) (x : A), π i (f.hom b * x) = f.hom b * π i x) ∧
      (Submodule.span L (Set.range fun j ↦ Ideal.Quotient.mk J (a j)) = ⊤) ∧
      (∀ (y : A →ₐ[L] L), y.comp f.hom.toAlgHom = Bialgebra.counitAlgHom L B → y M.det ≠ 0) := by
  classical
  intro J m
  let Jh := CommHopfAlgCat.kernelHopfIdeal f; let C := CommHopfAlgCat.quotient A Jh
  let q : A →ₐc[L] C := (CommHopfAlgCat.mkQuotient A Jh).hom
  have : Module.Finite L C :=
    Module.Finite.of_surjective q.toLinearMap (CommHopfAlgCat.mkQuotient_surjective A Jh)
  let c : Module.Basis (Fin m) L C := Module.finBasis L C
  let a : Fin m → A := fun j ↦ Quotient.out (c j)
  have ha : ∀ j, q (a j) = c j := fun j ↦ Quotient.out_eq (c j)
  let ρ : A →ₐ[L] A ⊗[L] C :=
    (Algebra.TensorProduct.map (AlgHom.id L A) q.toAlgHom).comp (Bialgebra.comulAlgHom L A)
  have hqf : ∀ b : B, q (f.hom b) = algebraMap L C (Coalgebra.counit (R := L) b) := fun b ↦
    congrArg (fun g : B ⟶ C ↦ g.hom b) (CommHopfAlgCat.comp_mkQuotient_kernelHopfIdeal f)
  have hρ_f : ∀ b : B, ρ (f.hom b) = f.hom b ⊗ₜ[L] (1 : C) := fun b ↦ by
    have h1 : TensorProduct.map LinearMap.id q.toLinearMap ∘ₗ
          TensorProduct.map f.hom.toLinearMap f.hom.toLinearMap =
        TensorProduct.map f.hom.toLinearMap (Algebra.linearMap L C) ∘ₗ
          LinearMap.lTensor B (Coalgebra.counit (R := L)) := by
      ext u v; exact congrArg (f.hom u ⊗ₜ[L] ·) (hqf v)
    change (TensorProduct.map LinearMap.id q.toLinearMap) (Coalgebra.comul (R := L) (f.hom b)) = _
    rw [show Coalgebra.comul (R := L) (f.hom b) =
        TensorProduct.map f.hom.toLinearMap f.hom.toLinearMap (Coalgebra.comul (R := L) b) from
      (LinearMap.congr_fun (CoalgHom.map_comp_comul f.hom.toCoalgHom) b).symm,
      ← LinearMap.comp_apply, h1]
    change TensorProduct.map f.hom.toLinearMap (Algebra.linearMap L C)
      ((LinearMap.lTensor B (Coalgebra.counit (R := L)) ∘ₗ Coalgebra.comul) b) = _
    rw [Coalgebra.lTensor_counit_comp_comul]; simp; rfl
  let π : Fin m → (A →ₗ[L] A) := fun i ↦
    (TensorProduct.rid L A).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (c.coord i) ∘ₗ
      ρ.toLinearMap
  have hπ_B : ∀ (i : Fin m) (b : B) (x : A), π i (f.hom b * x) = f.hom b * π i x := fun i b x ↦ by
    have hmul : (TensorProduct.rid L A).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (c.coord i) ∘ₗ
          LinearMap.mulLeft L (f.hom b ⊗ₜ[L] (1 : C)) =
        LinearMap.mulLeft L (f.hom b) ∘ₗ (TensorProduct.rid L A).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (c.coord i) := by
      ext u v; simp [Algebra.TensorProduct.tmul_mul_tmul]
    change ((TensorProduct.rid L A).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (c.coord i))
      (ρ (f.hom b * x)) = _
    rw [map_mul, hρ_f b]; exact LinearMap.congr_fun hmul (ρ x)
  let M : Matrix (Fin m) (Fin m) A := Matrix.of fun i j ↦ π i (a j)
  refine ⟨a, π, M, fun _ _ ↦ rfl, hπ_B, ?_, fun y hy ↦ ?_⟩
  · rw [show Set.range (fun j ↦ Ideal.Quotient.mk J (a j)) = Set.range c by
      ext x; exact exists_congr fun j ↦ by change q (a j) = x ↔ c j = x; rw [ha j]]
    exact c.span_eq
  · have hJ_ker : J ≤ RingHom.ker y.toRingHom := by
      rw [show J = Ideal.map f.hom.toAlgHom.toRingHom (HopfIdeal.augmentation L B).toIdeal from
        CommHopfAlgCat.kernelHopfIdeal_toIdeal f, Ideal.map_le_iff_le_comap]
      intro b hb; rw [HopfIdeal.augmentation_toIdeal] at hb
      rw [Ideal.mem_comap, RingHom.mem_ker]; change (y.comp f.hom.toAlgHom) b = 0; rw [hy]; exact hb
    let ybar : C →ₐ[L] L := Ideal.Quotient.liftₐ J y hJ_ker
    have hinj_e : Function.Injective (leftTransAlgHom ybar).toLinearMap :=
      Function.LeftInverse.injective (leftTransAlgHom_comp_antipode ybar)
    let e_y : C ≃ₗ[L] C := LinearEquiv.ofBijective (leftTransAlgHom ybar).toLinearMap
      ⟨hinj_e, LinearMap.injective_iff_surjective.mp hinj_e⟩
    have hy_π : ∀ (i : Fin m) (x : A), y (π i x) = c.coord i (e_y (q x)) := fun i x ↦ by
      have h1 : y.toLinearMap ∘ₗ (TensorProduct.rid L A).toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (c.coord i) ∘ₗ
            TensorProduct.map LinearMap.id q.toLinearMap =
          c.coord i ∘ₗ (TensorProduct.lid L C).toLinearMap ∘ₗ
            TensorProduct.map ybar.toLinearMap LinearMap.id ∘ₗ
            TensorProduct.map q.toLinearMap q.toLinearMap := by
        refine TensorProduct.ext' fun u v ↦ ?_
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          AlgHom.toLinearMap_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
          TensorProduct.lid_tmul, map_smul, smul_eq_mul]
        exact (mul_comm _ _).trans (congrArg (· * c.coord i (q v)) rfl)
      have h2 := LinearMap.congr_fun h1 (Coalgebra.comul (R := L) x)
      change y (π i x) = c.coord i ((TensorProduct.lid L C)
        ((TensorProduct.map ybar.toLinearMap LinearMap.id)
          (TensorProduct.map q.toLinearMap q.toLinearMap (Coalgebra.comul (R := L) x)))) at h2
      rwa [show TensorProduct.map q.toLinearMap q.toLinearMap (Coalgebra.comul (R := L) x) =
          Coalgebra.comul (R := L) (q x) from
        LinearMap.congr_fun (CoalgHom.map_comp_comul q.toCoalgHom) x] at h2
    have hmat : y.toRingHom.mapMatrix M = LinearMap.toMatrix c c e_y.toLinearMap := by
      ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
      change y (π i (a j)) = c.coord i (e_y (c j)); rw [hy_π i (a j), ha j]
    rw [show y M.det = (LinearMap.toMatrix c c e_y.toLinearMap).det from
      (RingHom.map_det y.toRingHom M).trans (congrArg Matrix.det hmat)]
    exact (LinearEquiv.isUnit_det e_y c c).ne_zero

private lemma exists_algHom_ker_eq_maximal {L R : Type u} [Field L] [IsAlgClosed L]
    [CommRing R] [Algebra L R] [Module.Finite L R] (𝔪 : Ideal R) [𝔪.IsMaximal] :
    ∃ χ : R →ₐ[L] L, RingHom.ker χ.toRingHom = 𝔪 := by
  have : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have : Module.Finite L (R ⧸ 𝔪) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ L 𝔪).toLinearMap Ideal.Quotient.mk_surjective
  have : Algebra.IsIntegral L (R ⧸ 𝔪) := Algebra.IsIntegral.of_finite L _
  let e : L ≃ₐ[L] R ⧸ 𝔪 := AlgEquiv.ofBijective (Algebra.ofId L (R ⧸ 𝔪))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L) (K := R ⧸ 𝔪))
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ L 𝔪), ?_⟩
  ext r; change e.symm (Ideal.Quotient.mk 𝔪 r) = 0 ↔ r ∈ 𝔪
  exact ⟨fun hr ↦ Ideal.Quotient.eq_zero_iff_mem.mp (by
    have := congrArg e hr; rwa [e.apply_symm_apply, map_zero] at this),
    fun hr ↦ by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]⟩

private def idemSubmodule (B M : Type u) [CommRing B] [AddCommGroup M] [Module B M] (e : B) :
    Submodule B M where
  carrier := {x : M | e • x = x}
  add_mem' ha hb := by change e • (_ + _) = _ + _; rw [smul_add, ha, hb]
  zero_mem' := smul_zero e
  smul_mem' r x hx := by change e • (r • x) = r • x; rw [smul_comm, hx]

private noncomputable def idemSubmoduleEquiv {L B R : Type u} [Field L] [CommRing B] [Algebra L B]
    [CommRing R] [Algebra L R] [Algebra B R] [IsScalarTower L B R] (τ : R ≃ₐ[L] R) {e₁ e₂ : B}
    (hτ : τ (algebraMap B R e₁) = algebraMap B R e₂) :
    idemSubmodule B R e₁ ≃ₗ[L] idemSubmodule B R e₂ :=
  { toFun := fun x ↦ ⟨τ x.1, by
      change e₂ • τ x.1 = τ x.1; rw [Algebra.smul_def, ← hτ, ← map_mul, ← Algebra.smul_def, x.2]⟩
    invFun := fun x ↦ ⟨τ.symm x.1, by
      change e₁ • τ.symm x.1 = τ.symm x.1; apply τ.injective
      rw [Algebra.smul_def, map_mul, τ.apply_symm_apply, hτ, ← Algebra.smul_def, x.2]⟩
    map_add' := fun _ _ ↦ by ext; exact map_add τ _ _
    map_smul' := fun r x ↦ by ext; exact map_smul τ r x.1
    left_inv := fun x ↦ by ext; exact τ.symm_apply_apply x.1
    right_inv := fun x ↦ by ext; exact τ.apply_symm_apply x.1 }

private noncomputable def piIdemEquiv {L B M ι : Type u} [Field L] [CommRing B] [Algebra L B]
    [AddCommGroup M] [Module L M] [Module B M] [IsScalarTower L B M] [Fintype ι] [DecidableEq ι]
    (e : ι → B) (hmul : ∀ i j, e i * e j = if i = j then e i else 0) (hsum : ∑ i, e i = 1) :
    M ≃ₗ[L] ∀ i : ι, idemSubmodule B M (e i) :=
  { toFun := fun m i ↦ ⟨e i • m, by
      change e i • (e i • m) = e i • m; rw [← mul_smul, hmul i i, ite_eq_left_iff.mpr (by tauto)]⟩
    invFun := fun v ↦ ∑ i, (v i).1
    map_add' := fun _ _ ↦ by ext i; exact smul_add _ _ _
    map_smul' := fun r m ↦ by ext i; change e i • (r • m) = r • (e i • m); rw [smul_comm]
    left_inv := fun m ↦ by change (∑ i, e i • m) = m; rw [← Finset.sum_smul, hsum, one_smul]
    right_inv := fun v ↦ by
      ext i; change e i • (∑ j, (v j).1) = (v i).1
      rw [Finset.smul_sum, Finset.sum_eq_single i]
      · exact (v i).2
      · intro j _ hji; have hj : e j • (v j).1 = (v j).1 := (v j).2
        rw [← hj, ← mul_smul, hmul i j, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, zero_smul]
      · exact fun h ↦ absurd (Finset.mem_univ i) h }

private lemma finrank_eq_mul_of_hopf_inj_algClosed {L : Type u} [Field L] [IsAlgClosed L]
    {B A : _root_.CommHopfAlgCat.{u} L} [Module.Finite L B] [Module.Finite L A]
    (f : B ⟶ A) (hinj : Function.Injective f.hom) :
    Module.finrank L A = Module.finrank L B *
      Module.finrank L (A ⧸ (CommHopfAlgCat.kernelHopfIdeal f).toIdeal) := by
  classical
  let : Algebra B A := f.hom.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower L B A :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (AlgHomClass.commutes f.hom r).symm
  have : IsArtinianRing B := IsArtinianRing.of_finite L B
  have : Finite {I : Ideal B | I.IsMaximal} :=
    Set.finite_coe_iff.mpr (IsArtinianRing.setOfPred_isMaximal_finite B)
  have : Finite (MaximalSpectrum B) := Finite.of_injective
    (fun I : MaximalSpectrum B ↦ (⟨I.asIdeal, I.isMaximal⟩ : {J : Ideal B | J.IsMaximal}))
    (fun _ _ h ↦ MaximalSpectrum.ext (congrArg Subtype.val h))
  let : Fintype (MaximalSpectrum B) := Fintype.ofFinite (MaximalSpectrum B)
  obtain ⟨n, hnil⟩ := IsArtinianRing.isNilpotent_nilradical B
  have hnil' : nilradical B ^ n = ⊥ := hnil
  let eB : B ≃+* ∀ I : MaximalSpectrum B, B ⧸ I.asIdeal ^ n :=
    ((RingEquiv.quotientBot B).symm.trans (Ideal.quotEquivOfEq hnil'.symm)).trans
      (IsArtinianRing.quotNilradicalPowEquivPi (R := B) n).toRingEquiv
  let idem : MaximalSpectrum B → B := fun I ↦ eB.symm (Pi.single I 1)
  have hidem_mul : ∀ I J, idem I * idem J = if I = J then idem I else 0 := fun I J ↦ by
    apply eB.injective; rw [map_mul, eB.apply_symm_apply, eB.apply_symm_apply]; ext K
    by_cases hIJ : I = J
    · subst hIJ; by_cases hKI : K = I
      · subst hKI; simp [idem]
      · simp [idem, hKI]
    · by_cases hKI : K = I
      · subst hKI; simp [idem, hIJ]
      · simp [idem, hIJ, hKI]
  have hidem_sum : ∑ I : MaximalSpectrum B, idem I = 1 := by
    apply eB.injective; rw [map_sum, map_one]; ext K
    simp only [Finset.sum_apply, Pi.one_apply, idem, eB.apply_symm_apply]
    rw [Finset.sum_eq_single K] <;> simp (config := { contextual := true })
  have hidem_ann : ∀ (I : MaximalSpectrum B) (b : B), b ∈ I.asIdeal ^ n → idem I * b = 0 := by
    intro I b hb; apply eB.injective; rw [map_mul, map_zero, eB.apply_symm_apply]; ext K
    by_cases hKI : K = I
    · subst hKI; simp only [Pi.mul_apply, Pi.single_eq_same, one_mul, Pi.zero_apply]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hb
    · simp [Pi.single_eq_of_ne hKI]
  let BSub := fun I : MaximalSpectrum B ↦ idemSubmodule B B (idem I)
  let ASub := fun I : MaximalSpectrum B ↦ idemSubmodule B A (idem I)
  have hcomap_surj : Function.Surjective (PrimeSpectrum.comap f.hom.toAlgHom.toRingHom) := by
    have : Module.Finite B A := Module.Finite.of_restrictScalars_finite L B A
    have : Algebra.IsIntegral B A := Algebra.IsIntegral.of_finite B A
    intro P
    obtain ⟨Q, _, hQprime, hQunder⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal
      (⊥ : Ideal A) fun b hb ↦ by
        rw [hinj ((Ideal.mem_bot.mp hb).trans (map_zero f.hom).symm)]; exact P.asIdeal.zero_mem
    exact ⟨⟨Q, hQprime⟩, PrimeSpectrum.ext hQunder⟩
  let I₀ : MaximalSpectrum B := ⟨RingHom.ker (Bialgebra.counitAlgHom L B).toRingHom,
    RingHom.ker_isMaximal_of_surjective (Bialgebra.counitAlgHom L B).toRingHom fun c ↦
      ⟨algebraMap L B c, (Bialgebra.counitAlgHom L B).commutes c⟩⟩
  let J := (CommHopfAlgCat.kernelHopfIdeal f).toIdeal
  have hJ_eq : J = Ideal.map f.hom.toAlgHom.toRingHom I₀.asIdeal := by
    dsimp only [J]; rw [CommHopfAlgCat.kernelHopfIdeal_toIdeal, HopfIdeal.augmentation_toIdeal]; rfl
  let m := Module.finrank L (A ⧸ J)
  have hcomp_eq : ∀ I : MaximalSpectrum B,
      Module.finrank L (BSub I) = Module.finrank L (BSub I₀) ∧
      Module.finrank L (ASub I) = Module.finrank L (ASub I₀) := fun I ↦ by
    have : I.asIdeal.IsMaximal := I.isMaximal
    obtain ⟨χ, hkerχ⟩ := exists_algHom_ker_eq_maximal (L := L) I.asIdeal
    have hft : f.hom.toAlgHom.FiniteType :=
      (show f.hom.toAlgHom.toRingHom.Finite from
        Module.Finite.of_restrictScalars_finite L B A).finiteType
    obtain ⟨y, hy⟩ :=
      AlgHom.surjective_comp_right_of_comap_surjective (K := L) f.hom.toAlgHom hft hcomap_surj χ
    let τB : B ≃ₐ[L] B := hopfLeftTransEquiv χ; let τA : A ≃ₐ[L] A := hopfLeftTransEquiv y
    have hτB_I : ∀ b : B, τB b ∈ I₀.asIdeal ↔ b ∈ I.asIdeal := fun b ↦ by
      rw [← hkerχ, RingHom.mem_ker, RingHom.mem_ker]
      change Coalgebra.counit (R := L) (hopfLeftTransEquiv χ b) = 0 ↔ χ b = 0
      rw [hopfLeftTransEquiv_apply, counit_hopfLeftTrans]
    have hτB_idem : τB (idem I) = idem I₀ := by
      apply eB.injective; ext K; rw [eB.apply_symm_apply]
      by_cases hK : K = I₀
      · subst hK; rw [Pi.single_eq_same]
        change Ideal.Quotient.mk (I₀.asIdeal ^ n) (τB (idem I)) = Ideal.Quotient.mk _ 1
        rw [Ideal.Quotient.eq, show τB (idem I) - 1 = τB (idem I - 1) by rw [map_sub, map_one]]
        have h1 : idem I - 1 ∈ I.asIdeal ^ n := Ideal.Quotient.eq_zero_iff_mem.mp
          (by have : eB (idem I - 1) I = 0 := by rw [map_sub, map_one, eB.apply_symm_apply]; simp
              exact this)
        exact (show Ideal.map τB.toRingHom (I.asIdeal ^ n) ≤ I₀.asIdeal ^ n by
          rw [Ideal.map_pow]; exact Ideal.pow_right_mono
            (Ideal.map_le_iff_le_comap.mpr fun b hb ↦ Ideal.mem_comap.mpr ((hτB_I b).mpr hb)) n)
          (Ideal.mem_map_of_mem _ h1)
      · rw [Pi.single_eq_of_ne hK]
        change Ideal.Quotient.mk (K.asIdeal ^ n) (τB (idem I)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        let K' : Ideal B := K.asIdeal.comap τB.toRingHom
        have hK'_max : K'.IsMaximal :=
          Ideal.comap_isMaximal_of_surjective τB.toRingHom τB.surjective
        have hK'_ne : (⟨K', hK'_max⟩ : MaximalSpectrum B) ≠ I := fun heq ↦ hK <| by
          apply MaximalSpectrum.ext; ext b; obtain ⟨a, rfl⟩ := τB.surjective b
          have hK'eq : K' = I.asIdeal := congrArg MaximalSpectrum.asIdeal heq
          exact (show a ∈ K' ↔ a ∈ I.asIdeal by rw [hK'eq]).trans (hτB_I a).symm
        have hmemK' : idem I ∈ K' ^ n := Ideal.Quotient.eq_zero_iff_mem.mp
          (by have : eB (idem I) ⟨K', hK'_max⟩ = 0 := by
                rw [eB.apply_symm_apply, Pi.single_eq_of_ne hK'_ne]
              exact this)
        exact (show Ideal.map τB.toRingHom (K' ^ n) ≤ K.asIdeal ^ n by
          rw [Ideal.map_pow]; exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr le_rfl) n)
          (Ideal.mem_map_of_mem _ hmemK')
    have hτA_idem : τA (algebraMap B A (idem I)) = algebraMap B A (idem I₀) := by
      change hopfLeftTransEquiv y (f.hom (idem I)) = f.hom (idem I₀)
      rw [hopfLeftTransEquiv_apply, hopfLeftTrans_bialgHom, (show y.comp f.hom.toAlgHom =
        χ from hy),
        ← hopfLeftTransEquiv_apply, hτB_idem]
    exact ⟨(idemSubmoduleEquiv (B := B) (R := B) τB hτB_idem).finrank_eq,
      (idemSubmoduleEquiv (B := B) (R := A) τA hτA_idem).finrank_eq⟩
  obtain ⟨a, π, M, hM, hπ_B, hspan_a, hdet_ne⟩ := hopf_proj_matrix_spec f
  have hidem_self : idem I₀ * idem I₀ = idem I₀ := by simpa using hidem_mul I₀ I₀
  let projA : A →ₗ[B] ASub I₀ :=
    { toFun := fun t ↦ ⟨f.hom (idem I₀) * t, by
        change f.hom (idem I₀) * (f.hom (idem I₀) * t) = f.hom (idem I₀) * t
        rw [← mul_assoc, ← map_mul, hidem_self]⟩
      map_add' := fun _ _ ↦ by ext; exact mul_add _ _ _
      map_smul' := fun b t ↦ by
        ext; change f.hom (idem I₀) * (f.hom b * t) = f.hom b * (f.hom (idem I₀) * t); ring }
  let g : (Fin m → BSub I₀) →ₗ[B] ASub I₀ :=
    { toFun := fun u ↦ ∑ j : Fin m, (u j).1 • projA (a j)
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, RingHom.id_apply,
          Finset.smul_sum, mul_smul] }
  have hg_surj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top]
    have hstep : (⊤ : Submodule B (ASub I₀)) ≤
        LinearMap.range g ⊔ I₀.asIdeal • (⊤ : Submodule B (ASub I₀)) := fun x _ ↦ by
      obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp
        (hspan_a ▸ Submodule.mem_top : Ideal.Quotient.mk J x.1 ∈ _)
      have hsub_smul : x.1 - ∑ j : Fin m, r j • a j ∈ I₀.asIdeal • (⊤ : Submodule B A) := by
        rw [Ideal.smul_top_eq_map]
        change x.1 - ∑ j : Fin m, r j • a j ∈ Ideal.map f.hom.toAlgHom.toRingHom I₀.asIdeal
        rw [← hJ_eq, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum,
          show ∑ j : Fin m, (Ideal.Quotient.mk J) (r j • a j) =
            ∑ j : Fin m, r j • Ideal.Quotient.mk J (a j) from
              Finset.sum_congr rfl fun j _ ↦ map_smul (Ideal.Quotient.mkₐ L J) (r j) (a j),
          hr, sub_self]
      let u : Fin m → BSub I₀ := fun j ↦ ⟨algebraMap L B (r j) * idem I₀, by
        change idem I₀ * (algebraMap L B (r j) * idem I₀) = algebraMap L B (r j) * idem I₀
        rw [mul_left_comm, hidem_self]⟩
      have hgu : (g u).1 = f.hom (idem I₀) * ∑ j : Fin m, r j • a j := by
        rw [show (g u).1 = ∑ j : Fin m, ((u j).1 • projA (a j)).1 from
            map_sum (ASub I₀).subtype _ _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change f.hom (algebraMap L B (r j) * idem I₀) * (f.hom (idem I₀) * a j) =
          f.hom (idem I₀) * (r j • a j)
        rw [map_mul, mul_assoc, ← mul_assoc (f.hom (idem I₀)), ← map_mul, hidem_self,
          AlgHomClass.commutes f.hom (r j), Algebra.smul_def]; ring
      have hdiff_mem : x - g u ∈ I₀.asIdeal • (⊤ : Submodule B (ASub I₀)) := by
        have hx2 : f.hom (idem I₀) * x.1 = x.1 := x.2
        rw [show x - g u = projA (x.1 - ∑ j : Fin m, r j • a j) by
          ext; change x.1 - (g u).1 = f.hom (idem I₀) * (x.1 - ∑ j, r j • a j)
          rw [mul_sub, hx2, hgu]]
        exact (show Submodule.map projA (I₀.asIdeal • (⊤ : Submodule B A)) ≤ _ by
          rw [Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top) ⟨_, hsub_smul, rfl⟩
      rw [show x = g u + (x - g u) by abel]; exact Submodule.add_mem_sup ⟨u, rfl⟩ hdiff_mem
    have hpow : ∀ k : ℕ, (⊤ : Submodule B (ASub I₀)) ≤
        LinearMap.range g ⊔ (I₀.asIdeal ^ k) • (⊤ : Submodule B (ASub I₀)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        refine ih.trans ((sup_le_sup_left (Submodule.smul_mono le_rfl hstep) _).trans ?_)
        rw [Submodule.smul_sup, ← sup_assoc, pow_succ, mul_smul]
        exact sup_le_sup_right (sup_le le_rfl Submodule.smul_le_right) _
    have hnilA : (I₀.asIdeal ^ n) • (⊤ : Submodule B (ASub I₀)) = ⊥ :=
      eq_bot_iff.mpr <| Submodule.smul_le.mpr fun b hb x _ ↦ by
        rw [Submodule.mem_bot]; ext; change f.hom b * x.1 = 0
        rw [← (show f.hom (idem I₀) * x.1 = x.1 from x.2), ← mul_assoc, ← map_mul,
          mul_comm b (idem I₀), hidem_ann I₀ b hb, map_zero, zero_mul]
    have htop := hpow n; rw [hnilA, sup_bot_eq] at htop; exact top_unique htop
  have hunit_span : Ideal.span ({M.det, 1 - f.hom (idem I₀)} : Set A) = ⊤ := by
    by_contra hne; obtain ⟨𝔪, _, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨y, hkery⟩ := exists_algHom_ker_eq_maximal (L := L) 𝔪
    have hdet0 : y M.det = 0 :=
      RingHom.mem_ker.mp (hkery.symm ▸ hle (Ideal.subset_span (Set.mem_insert _ _)))
    have hidem1 : y (f.hom (idem I₀)) = 1 := by
      have h1 : y (1 - f.hom (idem I₀)) = 0 := RingHom.mem_ker.mp
        (hkery.symm ▸ hle (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      rw [map_sub, map_one] at h1; exact (sub_eq_zero.mp h1).symm
    have hyf : y.comp f.hom.toAlgHom = Bialgebra.counitAlgHom L B := by
      let χ := y.comp f.hom.toAlgHom
      let K : MaximalSpectrum B := ⟨RingHom.ker χ.toRingHom,
        RingHom.ker_isMaximal_of_surjective χ.toRingHom fun c ↦ ⟨algebraMap L B c, χ.commutes c⟩⟩
      have hKI : K = I₀ := by
        by_contra hneK
        have hmem : idem I₀ ∈ K.asIdeal ^ n := Ideal.Quotient.eq_zero_iff_mem.mp
          (by have : eB (idem I₀) K = 0 := by rw [eB.apply_symm_apply, Pi.single_eq_of_ne hneK]
              exact this)
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · have h10 : (1 : B) = 0 := Ideal.mem_bot.mp ((by simpa using hnil' : (⊤ : Ideal B) = ⊥) ▸
            Submodule.mem_top)
          exact one_ne_zero (α := L) (by simpa using congrArg (Bialgebra.counitAlgHom L B) h10)
        · exact one_ne_zero (hidem1.symm.trans
            (Ideal.pow_le_self hn_pos.ne' hmem : y (f.hom (idem I₀)) = 0))
      ext b
      have h0 : χ (b - algebraMap L B (Coalgebra.counit (R := L) b)) = 0 := by
        change b - algebraMap L B (Coalgebra.counit (R := L) b) ∈ K.asIdeal
        rw [hKI, RingHom.mem_ker]
        change Coalgebra.counit (R := L) (b - algebraMap L B (Coalgebra.counit (R := L) b)) = 0
        rw [map_sub, Bialgebra.counit_algebraMap, sub_self]
      rw [map_sub, χ.commutes] at h0; exact sub_eq_zero.mp h0
    exact hdet_ne y hyf hdet0
  have hg_inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have hsum0 : ∑ j : Fin m, f.hom (u j).1 * a j = 0 := by
      have h1 : (g u).1 = 0 := congrArg Subtype.val hu
      rw [show (g u).1 = ∑ j : Fin m, ((u j).1 • projA (a j)).1 from
        map_sum (ASub I₀).subtype _ _] at h1
      rw [← h1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change f.hom (u j).1 * a j = f.hom (u j).1 * (f.hom (idem I₀) * a j)
      rw [← mul_assoc, ← map_mul, mul_comm (u j).1 (idem I₀),
        show idem I₀ * (u j).1 = (u j).1 from (u j).2]
    have hMv : ∀ i : Fin m, ∑ j : Fin m, M i j * f.hom (u j).1 = 0 := fun i ↦ by
      have hπ0 : π i (∑ j : Fin m, f.hom (u j).1 * a j) = 0 := by rw [hsum0, map_zero]
      rw [map_sum] at hπ0; rw [← hπ0]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hM i j, hπ_B i (u j).1 (a j), mul_comm]
    have hdet_u : ∀ j : Fin m, M.det * f.hom (u j).1 = 0 := fun j ↦ by
      have hmul : ∑ k : Fin m, (M.adjugate * M) j k * f.hom (u k).1 = 0 := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, hMv i, mul_zero]
      rw [Matrix.adjugate_mul, Finset.sum_eq_single j] at hmul
      · simpa using hmul
      · intro k _ hkj; simp [Matrix.one_apply_ne (Ne.symm hkj)]
      · exact fun h ↦ absurd (Finset.mem_univ j) h
    obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.mp (hunit_span ▸ Submodule.mem_top : (1 : A) ∈ _)
    ext j; change (u j).1 = 0; apply hinj; rw [map_zero]
    have hidem_u : (1 - f.hom (idem I₀)) * f.hom (u j).1 = 0 := by
      rw [sub_mul, one_mul, ← map_mul, show idem I₀ * (u j).1 = (u j).1 from (u j).2, sub_self]
    calc f.hom (u j).1 = (r * M.det + s * (1 - f.hom (idem I₀))) * f.hom (u j).1 := by
          rw [hrs, one_mul]
      _ = r * (M.det * f.hom (u j).1) + s * ((1 - f.hom (idem I₀)) * f.hom (u j).1) := by ring
      _ = 0 := by rw [hdet_u j, hidem_u, mul_zero, mul_zero, add_zero]
  have : ∀ I : MaximalSpectrum B, Module.Finite L (ASub I) := fun I ↦
    Module.Finite.of_injective ((ASub I).subtype.restrictScalars L) Subtype.val_injective
  have : ∀ I : MaximalSpectrum B, Module.Finite L (BSub I) := fun I ↦
    Module.Finite.of_injective ((BSub I).subtype.restrictScalars L) Subtype.val_injective
  have hdim_I0 : Module.finrank L (ASub I₀) = Module.finrank L (BSub I₀) * m := by
    rw [← (LinearEquiv.ofBijective (g.restrictScalars L) ⟨hg_inj, hg_surj⟩).finrank_eq,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  rw [(piIdemEquiv idem hidem_mul hidem_sum (M := A)).finrank_eq, Module.finrank_pi_fintype,
    (piIdemEquiv idem hidem_mul hidem_sum (M := B)).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [(hcomp_eq I).1, (hcomp_eq I).2, hdim_I0]

private lemma finrank_image_eq_range {k : Type u} [Field k]
    {H₁ H₂ : _root_.CommHopfAlgCat.{u} k} (φ : H₁ ⟶ H₂) :
    Module.finrank k (CommHopfAlgCat.image φ) =
      Module.finrank k (LinearMap.range φ.hom.toLinearMap) := by
  have hrange : LinearMap.range (CommHopfAlgCat.imageι φ).hom.toLinearMap =
      LinearMap.range φ.hom.toLinearMap := by
    ext x; exact ⟨fun ⟨y, hy⟩ ↦ let ⟨z, hz⟩ := CommHopfAlgCat.mkImage_surjective φ y
      ⟨z, (CommHopfAlgCat.imageι_mkImage_apply φ z).symm.trans (hz ▸ hy)⟩,
      fun ⟨z, hz⟩ ↦ ⟨(CommHopfAlgCat.mkImage φ).hom z,
        (CommHopfAlgCat.imageι_mkImage_apply φ z).trans hz⟩⟩
  rw [← hrange]
  exact (LinearEquiv.ofInjective _ (CommHopfAlgCat.imageι_injective φ)).finrank_eq

private lemma finrank_eq_range_mul_kernelHopfIdeal {k : Type u} [Field k] [IsAlgClosed k]
    {H₁ H₂ : _root_.CommHopfAlgCat.{u} k} [Module.Finite k H₁] [Module.Finite k H₂]
    (φ : H₁ ⟶ H₂) : Module.finrank k H₂ = Module.finrank k (LinearMap.range φ.hom.toLinearMap) *
      Module.finrank k (H₂ ⧸ (CommHopfAlgCat.kernelHopfIdeal φ).toIdeal) := by
  have : Module.Finite k (CommHopfAlgCat.image φ) := Module.Finite.of_surjective
    (CommHopfAlgCat.mkImage φ).hom.toLinearMap (CommHopfAlgCat.mkImage_surjective φ)
  have hdim := finrank_eq_mul_of_hopf_inj_algClosed (CommHopfAlgCat.imageι φ)
    (CommHopfAlgCat.imageι_injective φ)
  rwa [CommHopfAlgCat.kernelHopfIdeal_imageι φ, finrank_image_eq_range φ] at hdim

private lemma finrank_quot_map_eq {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (q : A →ₐ[k] B) (hq : Function.Surjective q) (I : Ideal A)
    (hker : RingHom.ker q.toRingHom ≤ I) :
    Module.finrank k (B ⧸ Ideal.map q.toRingHom I) = Module.finrank k (A ⧸ I) := by
  let ψ := (Ideal.Quotient.mkₐ k (Ideal.map q.toRingHom I)).comp q
  have hsurj : Function.Surjective ψ.toLinearMap := Ideal.Quotient.mk_surjective.comp hq
  have hkerψ : LinearMap.ker ψ.toLinearMap = I.restrictScalars k := by
    ext x; change Ideal.Quotient.mk (Ideal.map q.toRingHom I) (q x) = 0 ↔ x ∈ I
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun hx ↦ ?_, Ideal.mem_map_of_mem _⟩
    have hmem : x ∈ I ⊔ Ideal.comap q.toRingHom ⊥ := by
      rw [← Ideal.comap_map_of_surjective q.toRingHom hq]; exact hx
    rwa [← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker] at hmem
  exact ((Submodule.quotEquivOfEq (I.restrictScalars k) (LinearMap.ker ψ.toLinearMap)
    hkerψ.symm).trans (LinearMap.quotKerEquivOfSurjective ψ.toLinearMap hsurj)).symm.finrank_eq

private lemma finrank_range_of_iso_square {k A B C D : Type u} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    (f : A →ₗ[k] B) (g : C →ₗ[k] D) (e₁ : A ≃ₗ[k] C) (e₂ : B ≃ₗ[k] D)
    (hsq : e₂.toLinearMap ∘ₗ f = g ∘ₗ e₁.toLinearMap) :
    Module.finrank k (LinearMap.range f) = Module.finrank k (LinearMap.range g) := by
  have hr : LinearMap.range (e₂.toLinearMap ∘ₗ f) = LinearMap.range g := by
    rw [hsq, LinearMap.range_comp, e₁.range, Submodule.map_top]
  rw [← hr, LinearMap.range_comp]; exact (Submodule.equivMapOfInjective _ e₂.injective _).finrank_eq

private lemma finrank_range_coordHopfMap_cartierDualMap {k : Type u} [Field k]
    {G H : FiniteGroupScheme k} (f : G ⟶ H) :
    Module.finrank k (LinearMap.range (toBialgHom (coordHopfMap (cartierDualMap f))).toLinearMap) =
      Module.finrank k (LinearMap.range (toBialgHom (coordHopfMap f)).toLinearMap) := by
  let E := hopfEquiv k; let φ := coordHopfMap f
  let ψ := FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap φ
  let eG := (E.unitIso.app (op (coordinateHopfAlgebra k G).dual)).unop
  let eH := (E.unitIso.app (op (coordinateHopfAlgebra k H).dual)).unop
  have hsq : coordHopfMap (cartierDualMap f) ≫ eH.hom = eG.hom ≫ ψ := by
    have hnat := congrArg Quiver.Hom.unop (E.unitIso.hom.naturality ψ.op)
    simp only [Functor.id_map, Functor.comp_map, unop_comp, Quiver.Hom.unop_op] at hnat
    have hcd : cartierDualMap f = E.functor.map ψ.op := by
      have hψ := congrArg FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap (coordHopfMap_def f)
      rw [show ψ = _ from hψ]; rfl
    rw [coordHopfMap_def, hcd]; exact hnat.symm
  let toLE {X Y : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} k} (e : X ≅ Y) : X ≃ₗ[k] Y :=
    LinearEquiv.ofBijective (toBialgHom e.hom).toLinearMap
      (ConcreteCategory.bijective_of_isIso e.hom)
  rw [finrank_range_of_iso_square (toBialgHom (coordHopfMap (cartierDualMap f))).toLinearMap
      (toBialgHom ψ).toLinearMap (toLE eG) (toLE eH)
      (LinearMap.ext fun x ↦ congrArg (fun m ↦ toBialgHom m x) hsq),
    FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_dualMap]
  let ofC (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} k) :
      ConvolutionDual k A ≃ₗ[k] Module.Dual k A :=
    { toFun := fun x ↦ x.ofConv, invFun := fun x ↦ ⟨x⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [finrank_range_of_iso_square (ConvolutionDual.map k (toBialgHom φ)).toLinearMap
      (toBialgHom φ).toLinearMap.dualMap (ofC _) (ofC _)
      (by ext x a; exact ConvolutionDual.map_apply_apply k _ x a)]
  exact LinearMap.finrank_range_dualMap_eq_finrank_range (toBialgHom φ).toLinearMap

private lemma isShortExact_field_coordHopf_spec {k : Type u} [Field k] [IsAlgClosed k]
    {K G Q : FiniteGroupScheme k} {i : K ⟶ G} {π : G ⟶ Q} (h : IsShortExact i π) :
    Function.Injective (toBialgHom (coordHopfMap π)) ∧
    Function.Surjective (toBialgHom (coordHopfMap i)) ∧
    RingHom.ker (toBialgHom (coordHopfMap i)).toAlgHom.toRingHom =
      (CommHopfAlgCat.kernelHopfIdeal (coordHopfMap π).hom).toIdeal := by
  have hsurj_i := (isClosedImmersion_iff_surjective_coordHopfMap i).mp h.isClosedImmersion_left
  have hsurj_dualπ := (isClosedImmersion_iff_surjective_coordHopfMap (cartierDualMap π)).mp
    h.cartierDual.isClosedImmersion_left
  have x0 : Spec (CommRingCat.of k) := ⟨⊥, Ideal.isPrime_bot⟩
  have hdim_rangeπ : Module.finrank k (LinearMap.range (toBialgHom (coordHopfMap π)).toLinearMap) =
      Module.finrank k (coordinateHopfAlgebra k Q) := by
    rw [← finrank_range_coordHopfMap_cartierDualMap π, LinearMap.range_eq_top.mpr hsurj_dualπ,
      finrank_top, ← finrank_eq_coordHopf_finrank (cartierDualObj Q) x0,
      cartierDualObj_finrank Q x0, finrank_eq_coordHopf_finrank Q x0]
  have hinj_π : Function.Injective (toBialgHom (coordHopfMap π)) := by
    change Function.Injective (toBialgHom (coordHopfMap π)).toLinearMap; rw [← LinearMap.ker_eq_bot]
    have hsum := LinearMap.finrank_range_add_finrank_ker (toBialgHom (coordHopfMap π)).toLinearMap
    rw [hdim_rangeπ] at hsum; exact Submodule.finrank_eq_zero.mp (by omega)
  refine ⟨hinj_π, hsurj_i, ?_⟩
  obtain ⟨l, hl, _⟩ := hopfKer_isKernel π i h.comp_eq_zero
  have hsurj_l : Function.Surjective (toBialgHom (coordHopfMap l)) := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj_i y; rw [← hl, coordHopfMap_comp, toBialgHom_comp] at hx; exact ⟨_, hx⟩
  have hdim_eq : Module.finrank k (coordinateHopfAlgebra k (hopfKerObj π)) =
      Module.finrank k (coordinateHopfAlgebra k K) := by
    have h1 := finrank_eq_range_mul_kernelHopfIdeal (coordHopfMap π).hom
    rw [hdim_rangeπ, ← finrank_hopfKerObj_eq π] at h1; have h2 := h.finrank_eq_mul x0
    rw [finrank_eq_coordHopf_finrank G x0, finrank_eq_coordHopf_finrank K x0,
      finrank_eq_coordHopf_finrank Q x0] at h2
    have : Nontrivial (coordinateHopfAlgebra k Q) :=
      (Bialgebra.counitAlgHom k (coordinateHopfAlgebra k Q)).toRingHom.domain_nontrivial
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h1.symm.trans (h2.trans (mul_comm _ _)))
  have hinj_l := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hsurj_l
  rw [← ker_coordHopfMap_hopfKerIncl π]; ext a
  rw [RingHom.mem_ker, RingHom.mem_ker, ← hl, coordHopfMap_comp, toBialgHom_comp]
  change toBialgHom (coordHopfMap l) _ = 0 ↔ _
  exact ⟨fun hx ↦ hinj_l (hx.trans (map_zero _).symm), fun hx ↦ hx ▸ map_zero _⟩

private lemma bt_level2_frob_dim_eq {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime]
    [CharP k p] {h : ℕ} (G : BarsottiTateGroup k p h) : p ^ (2 * h) = Module.finrank k
      (LinearMap.range (coordHopfMap (relativeFrobenius p (G.level 2))).hom.hom.toLinearMap) *
      p ^ btDim G := by
  have x0 : Spec (CommRingCat.of k) := ⟨⊥, Ideal.isPrime_bot⟩
  have hord2 : Module.finrank k (coordinateHopfAlgebra k (G.level 2)) = p ^ (2 * h) := by
    rw [← finrank_eq_coordHopf_finrank (G.level 2) x0, G.order_eq 2 x0]
  have hdim_cot2 : Module.finrank k (cotangentSpace (G.level 2)) = btDim G := by
    rw [btDim_eq_finrank_cotangentSpace_field]
    exact (LinearEquiv.ofBijective (cotangentSpaceMap (G.incl 1))
      (bijective_cotangentSpaceMap_incl_of_charP G le_rfl)).finrank_eq
  have hkerF : Module.finrank k (coordinateHopfAlgebra k (G.level 2) ⧸
      (CommHopfAlgCat.kernelHopfIdeal
        (coordHopfMap (relativeFrobenius p (G.level 2))).hom).toIdeal) = p ^ btDim G := by
    rw [← finrank_hopfKerObj_eq (relativeFrobenius p (G.level 2)), ← hdim_cot2]
    exact finrank_frobeniusKernelObj_eq_pow_cotangent p (G.level 2)
  have h1 := finrank_eq_range_mul_kernelHopfIdeal
    (coordHopfMap (relativeFrobenius p (G.level 2))).hom
  rwa [hord2, hkerF] at h1

private lemma btDim_add_btDim_serreDual_of_algClosed {k : Type u} [Field k] [IsAlgClosed k]
    {p : ℕ} [Fact p.Prime] [CharP k p] {h : ℕ} (G : BarsottiTateGroup k p h) :
    btDim G + btDim (serreDual G) = h := by
  let H₁ := G.level 1; let H₂ := G.level 2; let H₂p := frobeniusTwist p H₂
  let F := relativeFrobenius p H₂; let V := verschiebung p H₂
  let φF := (coordHopfMap F).hom; let φV := (coordHopfMap V).hom
  have x0 : Spec (CommRingCat.of k) := ⟨⊥, Ideal.isPrime_bot⟩
  have hord1 : Module.finrank k (coordinateHopfAlgebra k H₁) = p ^ h := by
    rw [← finrank_eq_coordHopf_finrank H₁ x0, G.order_eq 1 x0, one_mul]
  have hord2p : Module.finrank k (coordinateHopfAlgebra k H₂p) = p ^ (2 * h) := by
    rw [← finrank_eq_coordHopf_finrank H₂p x0, baseChangeFiniteGroupScheme_finrank, G.order_eq 2]
  have hF_eq := bt_level2_frob_dim_eq G
  have hkerV : Module.finrank k (coordinateHopfAlgebra k H₂p ⧸
      (CommHopfAlgCat.kernelHopfIdeal φV).toIdeal) = p ^ btDim (serreDual G) := by
    let Fdual := relativeFrobenius p (cartierDualObj H₂)
    have hrangeV : Module.finrank k (LinearMap.range φV.hom.toLinearMap) =
        Module.finrank k (LinearMap.range (coordHopfMap Fdual).hom.hom.toLinearMap) := by
      rw [← finrank_range_coordHopfMap_cartierDualMap V, cartierDualMap_verschiebung p H₂,
        coordHopfMap_comp, toBialgHom_comp]
      have : IsIso (coordHopfMap (frobeniusTwistCartierDualIso p H₂).inv) := by
        rw [coordHopfMap_def]; infer_instance
      let eI := toBialgHom (coordHopfMap (frobeniusTwistCartierDualIso p H₂).inv)
      have hsurj_e : Function.Surjective eI.toLinearMap :=
        (ConcreteCategory.bijective_of_isIso
          (coordHopfMap (frobeniusTwistCartierDualIso p H₂).inv)).2
      rw [show ((toBialgHom (coordHopfMap Fdual)).comp eI).toLinearMap =
            (toBialgHom (coordHopfMap Fdual)).toLinearMap ∘ₗ eI.toLinearMap by ext; rfl,
        LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj_e, Submodule.map_top]
    have hFD_eq : p ^ (2 * h) = Module.finrank k (LinearMap.range φV.hom.toLinearMap) *
        p ^ btDim (serreDual G) := hrangeV.symm ▸ bt_level2_frob_dim_eq (serreDual G)
    have hV_eq := finrank_eq_range_mul_kernelHopfIdeal φV; rw [hord2p] at hV_eq
    have hrpos : 0 < Module.finrank k (LinearMap.range φV.hom.toLinearMap) := by
      by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, zero_mul] at hV_eq
      exact (pow_pos (Fact.out : p.Prime).pos (2 * h)).ne' hV_eq
    exact Nat.eq_of_mul_eq_mul_left hrpos (hV_eq.symm.trans hFD_eq)
  let I_F := CommHopfAlgCat.image φF
  have : Module.Finite k I_F := Module.Finite.of_surjective
    (CommHopfAlgCat.mkImage φF).hom.toLinearMap (CommHopfAlgCat.mkImage_surjective φF)
  let ψ : (coordinateHopfAlgebra k H₂).obj ⟶ I_F := φV ≫ CommHopfAlgCat.mkImage φF
  have hmul2 : mulBy H₂ p = G.proj 1 1 ≫ G.incl 1 := by
    have h1 := G.proj_comp_inclAdd 1 1
    simp only [pow_one, inclAdd_one, eqToHom_refl, Category.comp_id] at h1; exact h1.symm
  have hrange_ψ : Module.finrank k (LinearMap.range ψ.hom.toLinearMap) = p ^ h := by
    have hcomp_ψ : ψ ≫ CommHopfAlgCat.imageι φF =
        (coordHopfMap (G.incl 1)).hom ≫ (coordHopfMap (G.proj 1 1)).hom := by
      change (φV ≫ CommHopfAlgCat.mkImage φF) ≫ CommHopfAlgCat.imageι φF = _
      rw [Category.assoc, CommHopfAlgCat.mkImage_comp_imageι]
      have h := congrArg (fun m ↦ (coordHopfMap m).hom)
        ((relativeFrobenius_comp_verschiebung_of_field p H₂).trans hmul2)
      rw [coordHopfMap_comp, coordHopfMap_comp] at h
      exact h
    obtain ⟨hinj_π, hsurj_i, _⟩ := isShortExact_field_coordHopf_spec (G.exact_seq 1 1)
    rw [inclAdd_one] at hsurj_i
    have hrange_eq : LinearMap.range (ψ ≫ CommHopfAlgCat.imageι φF).hom.toLinearMap =
        LinearMap.range (coordHopfMap (G.proj 1 1)).hom.hom.toLinearMap := by
      rw [hcomp_ψ]; change LinearMap.range ((coordHopfMap (G.proj 1 1)).hom.hom.toLinearMap ∘ₗ
        (coordHopfMap (G.incl 1)).hom.hom.toLinearMap) = _
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj_i, Submodule.map_top]
    have h1 : Module.finrank k (LinearMap.range ψ.hom.toLinearMap) =
        Module.finrank k (LinearMap.range (ψ ≫ CommHopfAlgCat.imageι φF).hom.toLinearMap) := by
      change _ = Module.finrank k (LinearMap.range
        ((CommHopfAlgCat.imageι φF).hom.toLinearMap ∘ₗ ψ.hom.toLinearMap))
      rw [LinearMap.range_comp]
      exact (Submodule.equivMapOfInjective _ (CommHopfAlgCat.imageι_injective φF) _).finrank_eq
    rw [h1, hrange_eq, (LinearEquiv.ofInjective _ hinj_π).symm.finrank_eq, hord1]
  have hker_ψ : Module.finrank k (I_F ⧸ (CommHopfAlgCat.kernelHopfIdeal ψ).toIdeal) =
      p ^ btDim (serreDual G) := by
    let qF := CommHopfAlgCat.mkImage φF
    have hker_le : RingHom.ker qF.hom.toAlgHom.toRingHom ≤
        (CommHopfAlgCat.kernelHopfIdeal φV).toIdeal := by
      let i_p := frobeniusTwistMap p (G.incl 1); let π_p := frobeniusTwistMap p (G.proj 1 1)
      have hex_p : IsShortExact i_p π_p := by
        simpa [inclAdd_one] using (G.exact_seq 1 1).baseChange (frobenius k p)
      obtain ⟨hinj_πp, _, hker_ip⟩ := isShortExact_field_coordHopf_spec hex_p
      have hVF : V ≫ F = π_p ≫ i_p := by
        rw [verschiebung_comp_relativeFrobenius_of_field p H₂, ← frobeniusTwistMap_mulBy, hmul2,
          frobeniusTwistMap_comp]
      have hker_qF_le_ip : RingHom.ker qF.hom.toAlgHom.toRingHom ≤
          RingHom.ker (toBialgHom (coordHopfMap i_p)).toAlgHom.toRingHom := fun x hx ↦ by
        have hFx0 : φF.hom x = 0 := by
          rw [← CommHopfAlgCat.imageι_mkImage_apply φF x, show qF.hom x = 0 from hx, map_zero]
        have hVFx0 : (coordHopfMap (V ≫ F)).hom.hom x = 0 := by
          rw [coordHopfMap_comp]; change φV.hom (φF.hom x) = 0; rw [hFx0, map_zero]
        rw [hVF, coordHopfMap_comp] at hVFx0; exact hinj_πp (hVFx0.trans (map_zero _).symm)
      have hkerV_comp_πp : hopfKerIncl V ≫ π_p = zeroHom (hopfKerObj V) (frobeniusTwist p H₁) :=
        have : Mono i_p := hex_p.mono_left
        (cancel_mono i_p).mp (by
          rw [Category.assoc, ← hVF, ← Category.assoc, hopfKerIncl_comp, zeroHom_comp,
            zeroHom_comp])
      have hker_πp_le_V : (CommHopfAlgCat.kernelHopfIdeal (coordHopfMap π_p).hom).toIdeal ≤
          (CommHopfAlgCat.kernelHopfIdeal φV).toIdeal := by
        rw [← ker_coordHopfMap_hopfKerIncl V]
        refine (CommHopfAlgCat.comp_eq_unit_comp_counit_iff
          (coordHopfMap π_p).hom (coordHopfMap (hopfKerIncl V)).hom).mp ?_
        have h1 : coordHopfMap π_p ≫ coordHopfMap (hopfKerIncl V) =
            coordHopfMap (zeroHom (hopfKerObj V) (frobeniusTwist p H₁)) := by
          rw [← coordHopfMap_comp, hkerV_comp_πp]
        rw [coordHopfMap_zeroHom] at h1; exact congrArg (fun m ↦ m.hom) h1
      exact hker_qF_le_ip.trans (hker_ip.symm ▸ hker_πp_le_V)
    have hmap_eq : Ideal.map qF.hom.toAlgHom.toRingHom
        (CommHopfAlgCat.kernelHopfIdeal φV).toIdeal =
        (CommHopfAlgCat.kernelHopfIdeal ψ).toIdeal := by
      rw [CommHopfAlgCat.kernelHopfIdeal_toIdeal, CommHopfAlgCat.kernelHopfIdeal_toIdeal,
        Ideal.map_map]; rfl
    rw [← hmap_eq, finrank_quot_map_eq qF.hom.toAlgHom (CommHopfAlgCat.mkImage_surjective φF)
      (CommHopfAlgCat.kernelHopfIdeal φV).toIdeal hker_le, hkerV]
  have hI_eq : Module.finrank k I_F = p ^ h * p ^ btDim (serreDual G) := by
    have h1 := finrank_eq_range_mul_kernelHopfIdeal ψ; rwa [hrange_ψ, hker_ψ] at h1
  rw [← finrank_image_eq_range φF, hI_eq, mul_assoc, ← pow_add, ← pow_add] at hF_eq
  have := Nat.pow_right_injective (Fact.out : p.Prime).two_le hF_eq; omega

/-- Tate-Demazure duality over a field `k` of characteristic `p`: `d(G) + d(G^D) = h`. -/
theorem btDim_add_btDim_serreDual_of_field {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] {h : ℕ} (G : BarsottiTateGroup k p h) : btDim G + btDim (serreDual G) = h := by
  let φ := algebraMap k (AlgebraicClosure k)
  have : CharP (AlgebraicClosure k) p := charP_of_injective_algebraMap φ.injective p
  have h1 := btDim_add_btDim_serreDual_of_algClosed (G.baseChange φ)
  rwa [btDim_baseChange_field φ G, btDim_of_iso (baseChangeSerreDualIso φ G),
    btDim_baseChange_field φ (serreDual G)] at h1

/-- Tate-Demazure duality over a local ring `R` of residue char `p`: `d(G) + d(G^D) = h`. -/
theorem btDim_add_btDim_serreDual {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField R) p] {h : ℕ} (G : BarsottiTateGroup R p h) :
    btDim G + btDim (serreDual G) = h := by
  let φ := IsLocalRing.residue R; have h1 := btDim_add_btDim_serreDual_of_field (G.baseChange φ)
  rwa [btDim_baseChange_localHom φ G, btDim_of_iso (baseChangeSerreDualIso φ G),
    btDim_baseChange_localHom φ (serreDual G)] at h1

/-- Over a local ring of residue characteristic `p`, `btDim G ≤ h`. -/
theorem btDim_le_height {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField R) p] {h : ℕ} (G : BarsottiTateGroup R p h) : btDim G ≤ h :=
  have := btDim_add_btDim_serreDual G; by omega

/-- Over a local ring of residue characteristic `p`, `μ_{p^∞}^d` has dimension `d`. -/
@[simp] theorem btDim_multiplicativeBT {R : Type u} [CommRing R] [IsLocalRing R] (p : ℕ)
    [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p] (d : ℕ) :
    btDim (multiplicativeBT R p d) = d := by
  have h1 := btDim_add_btDim_serreDual (multiplicativeBT R p d)
  have h2 : btDim (serreDual (multiplicativeBT R p d)) = 0 := btDim_eq_zero_of_isEtale
    ((BarsottiTateGroup.isEtale_serreDual_iff _).mpr
      (BarsottiTateGroup.isMultiplicative_multiplicativeBT d))
  omega

/-- Over a local ring `R`, a Barsotti-Tate group `G` is étale iff `btDim G = 0`. -/
theorem isEtale_iff_btDim_eq_zero {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ} [Fact p.Prime]
    {h : ℕ} (G : BarsottiTateGroup R p h) :
    G.IsEtale ↔ btDim G = 0 := by
  refine ⟨btDim_eq_zero_of_isEtale, fun hd ↦ (BarsottiTateGroup.isEtale_def G).mpr fun n ↦ ?_⟩
  let k := IsLocalRing.ResidueField R; let Gk := G.baseChange (IsLocalRing.residue R)
  have hsub_k : ∀ m, Subsingleton (cotangentSpace (Gk.level m)) := fun m ↦ by
    induction m with
    | zero => exact subsingleton_cotangentSpace_of_isZero Gk.isZero_level_zero
    | succ m ih =>
      have : Module.Finite k (cotangentSpace (Gk.level 1)) := finite_cotangentSpace _
      have h1 : Subsingleton (cotangentSpace (Gk.level 1)) :=
        (Module.finrank_zero_iff (R := k) (M := cotangentSpace (Gk.level 1))).mp hd
      obtain ⟨_, hker⟩ := cotangentSpaceMap_exact_of_isShortExact (Gk.exact_seq m 1)
      exact Function.Injective.subsingleton (LinearMap.ker_eq_bot.mp <| by
        rw [hker, eq_bot_iff]; rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x 0, map_zero]; exact Submodule.zero_mem _)
  have := hsub_k n
  have hEt_k : Algebra.Etale k (coordinateHopfAlgebra k (Gk.level n)) := by
    have : Algebra.FiniteType k (coordinateHopfAlgebra k (Gk.level n)) := Module.Finite.finiteType _
    have : Subsingleton (lieAlgebra (Gk.level n)) :=
      (lieAlgebraEquivDualCotangent (Gk.level n)).injective.subsingleton
    exact TauCeti.HopfAlgebra.algebraEtale_iff_finrank_lie_eq_zero.mpr
      Module.finrank_zero_of_subsingleton
  let A := coordinateHopfAlgebra R (G.level n)
  let eBC : coordinateHopfAlgebra k (Gk.level n) ≃ₐ[k] k ⊗[R] A := by
    have eIso := coordHopfBaseChangeIso (S := k) (G.level n)
    rw [show (baseChangeFiniteGroupScheme (algebraMap R k)).obj (G.level n) = Gk.level n from by
      change _ = (baseChangeFiniteGroupScheme (IsLocalRing.residue R)).obj (G.level n)
      rw [IsLocalRing.ResidueField.algebraMap_eq R]] at eIso
    exact AlgEquiv.ofBijective (toBialgHom eIso.hom).toAlgHom
      (ConcreteCategory.bijective_of_isIso eIso.hom)
  have : Algebra.Etale k (k ⊗[R] A) := Algebra.Etale.of_equiv eBC
  have : Subsingleton (Ω[(k ⊗[R] A)⁄k]) := (Algebra.formallyUnramified_iff k _).mp inferInstance
  let _ : Algebra A (k ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  have hsub_tenΩ : Subsingleton (k ⊗[R] Ω[A⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquivBase R k A (k ⊗[R] A)).injective.subsingleton
  have : Algebra.FiniteType R A := Module.Finite.finiteType (R := R) A
  have : Module.Finite A Ω[A⁄R] := KaehlerDifferential.finite R A
  have : Module.Finite R Ω[A⁄R] := Module.Finite.trans A Ω[A⁄R]
  have : Algebra.FormallyUnramified R A := (Algebra.formallyUnramified_iff R A).mpr
    ((IsLocalRing.subsingleton_tensorProduct (R := R) (M := Ω[A⁄R])).mp hsub_tenΩ)
  have : Module.FinitePresentation R A := Module.finitePresentation_of_projective R A
  exact (etale_hom_iff_algebraEtale (G.level n)).mpr Algebra.Etale.of_formallyUnramified_of_flat

/-- Over a local ring of residue characteristic `p`, `G` is multiplicative iff `btDim G = h`. -/
theorem isMultiplicative_iff_btDim_eq_height {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ}
    [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p] {h : ℕ} (G : BarsottiTateGroup R p h) :
    G.IsMultiplicative ↔ btDim G = h := by
  rw [← BarsottiTateGroup.isEtale_serreDual_iff, isEtale_iff_btDim_eq_zero]
  have := btDim_add_btDim_serreDual G; omega

/-- Over a Henselian local ring of residue characteristic `p`, `btDim G ≤ connectedHeight G`. -/
theorem btDim_le_connectedHeight {R : Type u} [CommRing R] [HenselianLocalRing R] {p : ℕ}
    [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p] {h : ℕ} (G : BarsottiTateGroup R p h) :
    btDim G ≤ connectedHeight G := by
  rw [← btDim_connectedBT G]; exact btDim_le_height (connectedBT G)

/-- Dimension is additive on short exact sequences over a local ring of residue char `p`. -/
theorem isShortExactBT_btDim_add {R : Type u} [CommRing R] [IsLocalRing R] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField R) p] {h₀ h h₁ : ℕ}
    {G₀ : BarsottiTateGroup R p h₀} {G : BarsottiTateGroup R p h} {G₁ : BarsottiTateGroup R p h₁}
    {i : BarsottiTateHom G₀ G} {π : BarsottiTateHom G G₁} (hex : IsShortExactBT i π) :
    btDim G = btDim G₀ + btDim G₁ := by
  have hle : ∀ {a b c : ℕ} {A : BarsottiTateGroup R p a} {B : BarsottiTateGroup R p b}
      {C : BarsottiTateGroup R p c} {u : BarsottiTateHom A B} {v : BarsottiTateHom B C},
      IsShortExactBT u v → btDim B ≤ btDim A + btDim C := fun {a b c A B C u v} huv ↦ by
    let φ := IsLocalRing.residue R; let k := IsLocalRing.ResidueField R
    obtain ⟨hsurj, hker⟩ := cotangentSpaceMap_exact_of_isShortExact ((huv.baseChange φ).level 1)
    have : Module.Finite k (cotangentSpace ((B.baseChange φ).level 1)) := finite_cotangentSpace _
    have : Module.Finite k (cotangentSpace ((C.baseChange φ).level 1)) := finite_cotangentSpace _
    have hsum :=
      LinearMap.finrank_range_add_finrank_ker (cotangentSpaceMap ((u.baseChange φ).app 1))
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker] at hsum
    have := LinearMap.finrank_range_le (cotangentSpaceMap ((v.baseChange φ).app 1))
    change Module.finrank (IsLocalRing.ResidueField R) (cotangentSpace ((B.baseChange φ).level 1))
      ≤ Module.finrank (IsLocalRing.ResidueField R) (cotangentSpace ((A.baseChange φ).level 1)) +
        Module.finrank (IsLocalRing.ResidueField R) (cotangentSpace ((C.baseChange φ).level 1))
    omega
  have := hle hex; have := hle hex.serreDual; have := btDim_add_btDim_serreDual G₀
  have := btDim_add_btDim_serreDual G; have := btDim_add_btDim_serreDual G₁
  have := hex.height_eq; omega

end TateDemazureDuality

/-! ## Section 4: Freeness and Rank of Formal Cotangent Space and Lie Algebra -/

section ReducedLocalFreeness

private lemma charP_of_alg_charP {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    (p : ℕ) [Fact p.Prime] [CharP R p] : CharP K p := by
  have hp0 : ((p : ℕ) : K) = 0 := by
    rw [← map_natCast (algebraMap R K), CharP.cast_eq_zero R p, map_zero]
  refine ⟨fun n ↦ ?_⟩; rw [ringChar.spec K n]
  have hne1 : ringChar K ≠ 1 := fun h1 ↦ by
    have : ((1 : ℕ) : K) = 0 := (ringChar.spec K 1).mpr (by rw [h1]); simp at this
  rw [((Nat.dvd_prime (Fact.out : p.Prime)).mp ((ringChar.spec K p).mp hp0)).resolve_left hne1]

private lemma finrank_fiber_le_residue {R M : Type u} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (q : PrimeSpectrum R) :
    Module.finrank q.asIdeal.ResidueField (q.asIdeal.Fiber M) ≤
      Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M) := by
  classical
  let k := IsLocalRing.ResidueField R; let d := Module.finrank k (k ⊗[R] M)
  let b := Module.finBasis k (k ⊗[R] M)
  have hsurj : Function.Surjective (fun m : M ↦ (1 : k) ⊗ₜ[R] m) := fun z ↦
    TensorProduct.inductionOn z (fun c m ↦ by
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
      exact ⟨r • m, by dsimp only; rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one]; rfl⟩)
      (fun _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦
        ⟨m₁ + m₂, by dsimp only at hm₁ hm₂ ⊢; rw [TensorProduct.tmul_add, hm₁, hm₂]⟩)
  choose f hf using fun j : Fin d ↦ hsurj (b j)
  have hspanM := IsLocalRing.span_eq_top_of_tmul_eq_basis f b hf
  let κ := q.asIdeal.ResidueField
  let S := Submodule.span κ (Set.range fun j : Fin d ↦ (1 : κ) ⊗ₜ[R] f j)
  have hspanF : S = ⊤ := eq_top_iff.mpr fun z _ ↦
    TensorProduct.inductionOn z (fun c m ↦ by
      rw [show c ⊗ₜ[R] m = c • ((1 : κ) ⊗ₜ[R] m) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ c (Submodule.span_induction (p := fun m _ ↦ (1 : κ) ⊗ₜ[R] m ∈ S)
        (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun r _ _ hx ↦ by
          rw [TensorProduct.tmul_smul, ← algebraMap_smul κ r]; exact Submodule.smul_mem _ _ hx)
        (hspanM ▸ Submodule.mem_top))) (fun _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
  calc Module.finrank κ (q.asIdeal.Fiber M)
      = Module.finrank κ S := by rw [hspanF, finrank_top]
    _ ≤ (Set.range fun j : Fin d ↦ (1 : κ) ⊗ₜ[R] f j).toFinset.card := finrank_span_le_card _
    _ ≤ d := by rw [Set.toFinset_range]; exact Finset.card_image_le.trans_eq (Fintype.card_fin d)

private lemma free_cotangentSpace_levelOne_of_isReduced_charP {R : Type u} [CommRing R]
    [IsLocalRing R] [_root_.IsReduced R] {p : ℕ} [Fact p.Prime] [CharP R p] {h : ℕ}
    (G : BarsottiTateGroup R p h) : Module.Free R (cotangentSpace (G.level 1)) := by
  have : Module.Finite R (cotangentSpace (G.level 1)) := finite_cotangentSpace _
  have : CharP (IsLocalRing.ResidueField R) p := charP_of_alg_charP (R := R) p
  refine Module.free_of_finrank_fiber_eq (cotangentSpace (G.level 1)) fun q ↦ ?_
  let κ := q.asIdeal.ResidueField; have : CharP κ p := charP_of_alg_charP (R := R) p
  have hfiber_bt : ∀ {m : ℕ} (X : BarsottiTateGroup R p m),
      Module.finrank κ (q.asIdeal.Fiber (cotangentSpace (X.level 1))) =
        btDim (X.baseChange (algebraMap R κ)) := fun X ↦ by
    rw [btDim_eq_finrank_cotangentSpace_field]
    exact (cotangentSpaceBaseChangeEquivAlg (S := κ) (X.level 1)).finrank_eq
  have hres_bt : ∀ {m : ℕ} (X : BarsottiTateGroup R p m),
    Module.finrank (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField R ⊗[R] cotangentSpace (X.level 1)) = btDim X := fun X ↦
    (cotangentSpaceResidueEquiv (X.level 1)).finrank_eq
  have hle1 : btDim (G.baseChange (algebraMap R κ)) ≤ btDim G := by
    rw [← hfiber_bt G, ← hres_bt G]; exact finrank_fiber_le_residue q
  have hle2 : btDim (serreDual (G.baseChange (algebraMap R κ))) ≤ btDim (serreDual G) := by
    have : Module.Finite R (cotangentSpace ((serreDual G).level 1)) := finite_cotangentSpace _
    rw [btDim_of_iso (baseChangeSerreDualIso (algebraMap R κ) G), ← hfiber_bt (serreDual G),
      ← hres_bt (serreDual G)]; exact finrank_fiber_le_residue q
  have := btDim_add_btDim_serreDual_of_field (G.baseChange (algebraMap R κ))
  have := btDim_add_btDim_serreDual G; rw [hfiber_bt G, hres_bt G]; omega

/-- Over a characteristic-`p` ring, `formalCotangent G` is a finite `R`-module. -/
theorem formalCotangent_finite_of_charP {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime]
    [CharP R p] {h : ℕ} (G : BarsottiTateGroup R p h) : Module.Finite R (formalCotangent G) :=
  have : Module.Finite R (cotangentSpace (G.level 1)) := finite_cotangentSpace _
  Module.Finite.equiv (formalCotangentEquivLevelOne G).symm

/-- Over a reduced characteristic-`p` local ring, `formalCotangent G` is a free `R`-module. -/
theorem formalCotangent_free_of_isReduced_charP {R : Type u} [CommRing R] [IsLocalRing R]
    [_root_.IsReduced R] {p : ℕ} [Fact p.Prime] [CharP R p] {h : ℕ}
    (G : BarsottiTateGroup R p h) : Module.Free R (formalCotangent G) :=
  have := free_cotangentSpace_levelOne_of_isReduced_charP G
  Module.Free.of_equiv (formalCotangentEquivLevelOne G).symm

/-- Over a reduced characteristic-`p` local ring, `formalCotangent G` has rank `btDim G`. -/
theorem formalCotangent_finrank_of_isReduced_charP {R : Type u} [CommRing R] [IsLocalRing R]
    [_root_.IsReduced R] {p : ℕ} [Fact p.Prime] [CharP R p] {h : ℕ}
    (G : BarsottiTateGroup R p h) : Module.finrank R (formalCotangent G) = btDim G := by
  have := free_cotangentSpace_levelOne_of_isReduced_charP G
  rw [(formalCotangentEquivLevelOne G).finrank_eq,
    ← Module.finrank_baseChange (S := R) (R := IsLocalRing.ResidueField R),
    (cotangentSpaceResidueEquiv (G.level 1)).finrank_eq]; rfl

/-- Over a reduced characteristic-`p` local ring, `formalLieAlgebra G` is a free `R`-module. -/
theorem formalLieAlgebra_free_of_isReduced_charP {R : Type u} [CommRing R] [IsLocalRing R]
    [_root_.IsReduced R] {p : ℕ} [Fact p.Prime] [CharP R p] {h : ℕ}
    (G : BarsottiTateGroup R p h) : Module.Free R (formalLieAlgebra G) := by
  classical
  have := formalCotangent_free_of_isReduced_charP G
  have := formalCotangent_finite_of_charP G
  exact Module.Free.of_basis (Module.Free.chooseBasis R (formalCotangent G)).dualBasis

/-- Over a reduced characteristic-`p` local ring, `formalLieAlgebra G` is a finite `R`-module. -/
theorem formalLieAlgebra_finite_of_isReduced_charP {R : Type u} [CommRing R] [IsLocalRing R]
    [_root_.IsReduced R] {p : ℕ} [Fact p.Prime] [CharP R p] {h : ℕ}
    (G : BarsottiTateGroup R p h) : Module.Finite R (formalLieAlgebra G) := by
  classical
  have := formalCotangent_free_of_isReduced_charP G
  have := formalCotangent_finite_of_charP G
  exact Module.Finite.of_basis (Module.Free.chooseBasis R (formalCotangent G)).dualBasis

/-- Over a reduced characteristic-`p` local ring, `formalLieAlgebra G` has rank `btDim G`. -/
theorem formalLieAlgebra_finrank_of_isReduced_charP {R : Type u} [CommRing R] [IsLocalRing R]
    [_root_.IsReduced R] {p : ℕ} [Fact p.Prime] [CharP R p] {h : ℕ}
    (G : BarsottiTateGroup R p h) : Module.finrank R (formalLieAlgebra G) = btDim G := by
  have := formalCotangent_free_of_isReduced_charP G
  have := formalCotangent_finite_of_charP G
  rw [show Module.finrank R (formalLieAlgebra G) =
      Module.finrank R (formalCotangent G) * Module.finrank R R from
    Module.finrank_linearMap R R (formalCotangent G) R, Module.finrank_self, mul_one,
    formalCotangent_finrank_of_isReduced_charP G]

/-- Over a reduced Henselian char-`p` local ring, `formalLieAlgebraConnected G` is free. -/
theorem formalLieAlgebraConnected_free_of_isReduced_charP {R : Type u} [CommRing R]
    [HenselianLocalRing R] [_root_.IsReduced R] {p : ℕ} [Fact p.Prime] [CharP R p] {h : ℕ}
    (G : BarsottiTateGroup R p h) : Module.Free R (formalLieAlgebraConnected G) :=
  have := formalLieAlgebra_free_of_isReduced_charP G
  Module.Free.of_equiv (formalLieAlgebraConnectedEquiv G).symm

/-- Over a reduced Henselian char-`p` local ring, `formalLieAlgebraConnected G` is finite. -/
theorem formalLieAlgebraConnected_finite_of_isReduced_charP {R : Type u} [CommRing R]
    [HenselianLocalRing R] [_root_.IsReduced R] {p : ℕ} [Fact p.Prime] [CharP R p] {h : ℕ}
    (G : BarsottiTateGroup R p h) : Module.Finite R (formalLieAlgebraConnected G) :=
  have := formalLieAlgebra_finite_of_isReduced_charP G
  Module.Finite.equiv (formalLieAlgebraConnectedEquiv G).symm

/-- Over a reduced Henselian char-`p` local ring, `formalLieAlgebraConnected G` has rank
`btDim G`. -/
theorem formalLieAlgebraConnected_finrank_of_isReduced_charP {R : Type u} [CommRing R]
    [HenselianLocalRing R] [_root_.IsReduced R] {p : ℕ} [Fact p.Prime] [CharP R p] {h : ℕ}
    (G : BarsottiTateGroup R p h) : Module.finrank R (formalLieAlgebraConnected G) = btDim G := by
  rw [(formalLieAlgebraConnectedEquiv G).finrank_eq, formalLieAlgebra_finrank_of_isReduced_charP G]

end ReducedLocalFreeness

end PaperLib.BarsottiTate
