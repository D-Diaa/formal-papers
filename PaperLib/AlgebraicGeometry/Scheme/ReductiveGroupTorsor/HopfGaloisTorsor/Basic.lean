module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Etale.Descent
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Finiteness
import TauCeti.Algebra.MonoidAlgebra.Etale
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RingTheory.Etale.Field
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Smooth Finite Hopf Algebras and Hopf–Galois Torsors

Develops the SGA 3 coordinate-ring theory of smooth finite commutative Hopf algebras,
Hopf–Galois torsors under affine group schemes represented by commutative Hopf algebras,
rational-point triviality, scalar extension, pointed first cohomology `HopfTorsorClass`,
separably closed vanishing, and finite-field finiteness.

## Main definitions

- `PaperLib.HopfAlgebra.IsSmoothFinite`: smooth finite commutative Hopf algebras.
- `PaperLib.HopfAlgebra.mapPoint`: covariant base-change map on convolution points.
- `PaperLib.ComoduleAlgebra.IsHopfGaloisOver`: faithfully flat Hopf–Galois comodule-algebra
  condition.
- `PaperLib.AlgebraicGeometry.HopfGaloisTorsor`: bundled affine Hopf–Galois torsors.
- `PaperLib.AlgebraicGeometry.HopfGaloisTorsorEquiv`: equivariant `K`-algebra isomorphisms of
  torsors.
- `PaperLib.AlgebraicGeometry.HopfGaloisTorsor.trivial`: the trivial torsor `K ⊗[F] H`.
- `PaperLib.AlgebraicGeometry.HopfGaloisTorsor.baseChangeOfAlgebra`,
  `PaperLib.AlgebraicGeometry.HopfGaloisTorsor.baseChange`: scalar extension of torsors.
- `PaperLib.AlgebraicGeometry.HopfTorsorClass`: pointed set of torsor isomorphism classes.
- `PaperLib.AlgebraicGeometry.HopfTorsorClass.DescendsTo`: descent to an intermediate field.

## Main results

- `PaperLib.HopfAlgebra.isSmoothFinite_iff_etale`: over a field, smooth finiteness is equivalent
  to finite étaleness.
- `PaperLib.HopfAlgebra.isSmoothFinite_iff_isFinite_and_smooth_hopfSpec`: equivalence with
  finiteness and smoothness of `hopfSpec`.
- `PaperLib.ComoduleAlgebra.IsHopfGaloisOver.finite`,
  `PaperLib.ComoduleAlgebra.IsHopfGaloisOver.finrank_eq`,
  `PaperLib.ComoduleAlgebra.IsHopfGaloisOver.etale`: faithfully flat descent of finiteness, rank,
  and étaleness.
- `PaperLib.AlgebraicGeometry.HopfGaloisTorsor.nonempty_equiv_trivial_iff_nonempty_algHom`:
  rational-point triviality criterion.
- `PaperLib.AlgebraicGeometry.HopfTorsorClass.instSubsingletonOfIsSepClosed`: triviality of
  torsors for smooth finite commutative Hopf algebras over separably closed fields.
- `PaperLib.AlgebraicGeometry.finite_hopfTorsorClass_of_finite`: finiteness of torsor classes
  over finite fields.

## References

- W. C. Waterhouse, *Introduction to Affine Group Schemes*, Springer, 1979.
- S. U. Chase and M. E. Sweedler, *Hopf Algebras and Galois Theory*, Springer, 1969.
- F. R. DeMeyer and E. Ingraham, *Separable Algebras over Commutative Rings*, Springer, 1971.
- C. Greither and B. Pareigis, *Hopf Galois theory for separable field extensions*, J. Algebra,
  1987.
- H.-J. Schneider, *Principal homogeneous spaces for arbitrary Hopf algebras*, Israel J. Math.,
  1990.
-/

public section

open scoped TensorProduct

namespace PaperLib

/-! ### Smooth finite commutative Hopf algebras and base change on convolution points -/

namespace HopfAlgebra

/-- A commutative Hopf algebra `H` over `R` is smooth and finite when `H` is module-finite and
smooth as an `R`-algebra, so $\mathrm{Spec}\,H \to \mathrm{Spec}\,R$ is finite and smooth. -/
class IsSmoothFinite (R H : Type*) [CommRing R] [CommRing H] [HopfAlgebra R H] : Prop where
  /-- Module-finiteness of the coordinate Hopf algebra over the base ring. -/
  [finite : Module.Finite R H]
  /-- Algebraic smoothness of the coordinate Hopf algebra over the base ring. -/
  [smooth : Algebra.Smooth R H]

attribute [scoped instance] IsSmoothFinite.finite IsSmoothFinite.smooth

/-- Characterization of `IsSmoothFinite R H` as module-finiteness and algebraic smoothness. -/
@[grind =]
theorem isSmoothFinite_iff {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] :
    IsSmoothFinite R H ↔ Module.Finite R H ∧ Algebra.Smooth R H :=
  ⟨fun h ↦ ⟨h.finite, h.smooth⟩, fun ⟨hfin, hsm⟩ ↦ { finite := hfin, smooth := hsm }⟩

private lemma algebra_smooth_iff_etale_of_finite (F A : Type*) [Field F] [CommRing A] [Algebra F A]
    [Module.Finite F A] : Algebra.Smooth F A ↔ Algebra.Etale F A := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  classical
  let K := AlgebraicClosure F
  let B := K ⊗[F] A
  have : IsReduced B := TauCeti.isReduced_of_smooth K B
  have : IsArtinianRing B := .of_finite K B
  let _ (m : MaximalSpectrum B) : Field (B ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  have (m : MaximalSpectrum B) : Module.Finite K (B ⧸ m.asIdeal) :=
    .of_surjective (Ideal.Quotient.mkₐ K m.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
  have (m : MaximalSpectrum B) : Algebra.IsSeparable K (B ⧸ m.asIdeal) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have (m : MaximalSpectrum B) : Algebra.Etale K (B ⧸ m.asIdeal) := .of_isSeparable K _
  have : Algebra.Etale K B := .of_equiv ((IsArtinianRing.equivPi B).restrictScalars K).symm
  exact .of_etale_tensorProduct_of_faithfullyFlat K

/-- Over a field `F`, `IsSmoothFinite F H` holds iff `H` is module-finite and étale over `F`. -/
theorem isSmoothFinite_iff_etale {F H : Type*} [Field F] [CommRing H] [HopfAlgebra F H] :
    IsSmoothFinite F H ↔ Module.Finite F H ∧ Algebra.Etale F H :=
  isSmoothFinite_iff.trans (and_congr_right fun hfin ↦
    let _ := hfin; algebra_smooth_iff_etale_of_finite F H)

/-- Over a field `F`, a smooth finite commutative Hopf algebra is étale over `F`. -/
theorem IsSmoothFinite.etale (F H : Type*) [Field F] [CommRing H] [HopfAlgebra F H]
    [IsSmoothFinite F H] : Algebra.Etale F H :=
  (isSmoothFinite_iff_etale.mp ‹_›).2

attribute [scoped instance] IsSmoothFinite.etale

/-- A commutative Hopf algebra `H : CommHopfAlgCat R` satisfies `IsSmoothFinite R H` iff the
structural morphism of its affine group scheme `hopfSpec` is finite and smooth. -/
theorem isSmoothFinite_iff_isFinite_and_smooth_hopfSpec {R : Type*} [CommRing R]
    (H : CommHopfAlgCat R) :
    IsSmoothFinite R H ↔
      _root_.AlgebraicGeometry.IsFinite
        (((_root_.AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
          (Opposite.op H)).X.hom) ∧
      _root_.AlgebraicGeometry.Smooth
        (((_root_.AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
          (Opposite.op H)).X.hom) := by
  rw [isSmoothFinite_iff, TauCeti.moduleFinite_iff_isFinite_hopfSpec R H]
  exact and_congr_right' (by
    simpa only [TauCeti.smoothCommHopfAlgProperty_iff,
      TauCeti.smoothAffineGroupSchemeProperty_iff] using
      TauCeti.algebraSmooth_iff_smooth_hopfSpec R H)

/-- In prime characteristic `p`, `(ZMod p)[Multiplicative (ZMod p)]` is not smooth over `ZMod p`. -/
theorem not_isSmoothFinite_monoidAlgebra_zmod_self (p : ℕ) [Fact p.Prime] :
    ¬ IsSmoothFinite (ZMod p) (MonoidAlgebra (ZMod p) (Multiplicative (ZMod p))) := by
  rw [isSmoothFinite_iff_etale, not_and]
  intro _ hetale
  have hunit := (TauCeti.MonoidAlgebra.etale_iff_isUnit_card
    (Multiplicative (ZMod p)) (ZMod p)).mp hetale
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, ZMod.natCast_self] at hunit
  exact not_isUnit_zero hunit

/-- Positive non-vacuity witness for `HopfAlgebra.IsSmoothFinite` on a nontrivial carrier. -/
theorem exists_nontrivial_isSmoothFinite :
    ∃ (F H : Type) (_ : Field F) (_ : CommRing H) (_ : HopfAlgebra F H),
      Nontrivial H ∧ IsSmoothFinite F H :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ⟨ZMod 2, TauCeti.ConstantGroup.coordinateRing (ZMod 2) (Multiplicative (ZMod 2)),
    inferInstance, inferInstance, inferInstance,
    (Bialgebra.counitAlgHom (ZMod 2) _).domain_nontrivial,
    { finite := inferInstance, smooth := inferInstance }⟩

/-- Negative non-vacuity witness: a nontrivial finite Hopf algebra failing `IsSmoothFinite`. -/
theorem exists_nontrivial_not_isSmoothFinite :
    ∃ (F H : Type) (_ : Field F) (_ : CommRing H) (_ : HopfAlgebra F H),
      Nontrivial H ∧ Module.Finite F H ∧ ¬ IsSmoothFinite F H :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ⟨ZMod 2, MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, not_isSmoothFinite_monoidAlgebra_zmod_self 2⟩

section MapPoint

variable {R H A B C : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B] [CommSemiring C] [Algebra R C]

/-- Covariant base-change homomorphism on convolution points induced by `σ : A →ₐ[R] B`. -/
noncomputable def mapPoint (σ : A →ₐ[R] B) : WithConv (H →ₐ[R] A) →* WithConv (H →ₐ[R] B) :=
  AlgHom.mapValue σ

/-- Definitional unfolding of `HopfAlgebra.mapPoint` as composition with `σ`. -/
theorem mapPoint_def (σ : A →ₐ[R] B) (g : WithConv (H →ₐ[R] A)) :
    mapPoint (H := H) σ g = WithConv.toConv (σ.comp g.ofConv) :=
  AlgHom.mapValue_apply σ g

/-- Unwrapping `WithConv.ofConv` after applying `HopfAlgebra.mapPoint`. -/
@[simp, grind =]
theorem ofConv_mapPoint (σ : A →ₐ[R] B) (g : WithConv (H →ₐ[R] A)) :
    (mapPoint σ g).ofConv = σ.comp g.ofConv := by
  rw [mapPoint_def, WithConv.ofConv_toConv]

/-- `HopfAlgebra.mapPoint` along the identity morphism is the identity homomorphism. -/
@[simp]
theorem mapPoint_id :
    mapPoint (H := H) (AlgHom.id R A) = MonoidHom.id (WithConv (H →ₐ[R] A)) :=
  AlgHom.mapValue_id

/-- Functoriality of `HopfAlgebra.mapPoint` under composition of `R`-algebra morphisms. -/
theorem mapPoint_comp (τ : B →ₐ[R] C) (σ : A →ₐ[R] B) :
    mapPoint (H := H) (τ.comp σ) = (mapPoint τ).comp (mapPoint σ) :=
  AlgHom.mapValue_comp τ σ

end MapPoint

end HopfAlgebra

/-! ### SGA 3 Hopf–Galois torsor mixin and faithfully flat descent -/

namespace ComoduleAlgebra

open TauCeti.ComoduleAlgebra (coinvariants galoisMap finite_of_bijective_galoisMap)

/-- SGA 3 Hopf–Galois torsor predicate for a commutative `H`-comodule algebra `A` over `K`: `A` is
faithfully flat over `K`, `K` maps into `H`-coinvariants, and $A \otimes_K A \to A \otimes_F H$ is
bijective. -/
class IsHopfGaloisOver (F H K A : Type*) [CommSemiring F] [Semiring H] [Bialgebra F H]
    [CommRing K] [Algebra F K] [CommRing A] [Algebra F A] [Algebra K A] [IsScalarTower F K A]
    [TauCeti.ComoduleAlgebra F H A] : Prop where
  /-- Faithful flatness of the torsor coordinate ring over `K`. -/
  faithfullyFlat : Module.FaithfullyFlat K A
  /-- Every scalar from `K` maps into the `H`-coinvariant subalgebra of `A`. -/
  algebraMap_mem_coinvariants : ∀ c : K, algebraMap K A c ∈ coinvariants F H A
  /-- Bijectivity of the Galois shear map $A \otimes_K A \to A \otimes_F H$. -/
  bijective_galoisMap : Function.Bijective (galoisMap K algebraMap_mem_coinvariants)

attribute [scoped instance] IsHopfGaloisOver.faithfullyFlat

/-- Characterization of `IsHopfGaloisOver F H K A` by faithful flatness, coinvariance of `K`, and
bijectivity of the Galois shear map. -/
@[grind =]
theorem isHopfGaloisOver_iff {F H K A : Type*} [CommSemiring F] [Semiring H] [Bialgebra F H]
    [CommRing K] [Algebra F K] [CommRing A] [Algebra F A] [Algebra K A] [IsScalarTower F K A]
    [TauCeti.ComoduleAlgebra F H A] :
    IsHopfGaloisOver F H K A ↔ Module.FaithfullyFlat K A ∧
      ∃ hK : ∀ c : K, algebraMap K A c ∈ coinvariants F H A, Function.Bijective (galoisMap K hK) :=
  ⟨fun h ↦ ⟨h.faithfullyFlat, h.algebraMap_mem_coinvariants, h.bijective_galoisMap⟩,
   fun ⟨hff, hK, hbij⟩ ↦ ⟨hff, hK, hbij⟩⟩

/-- Over a nontrivial base ring `K`, any `H`-Hopf–Galois algebra `A` over `K` is nontrivial. -/
theorem IsHopfGaloisOver.nontrivial {F H K A : Type*} [CommSemiring F] [Semiring H]
    [Bialgebra F H] [CommRing K] [Nontrivial K] [Algebra F K] [CommRing A] [Algebra F A]
    [Algebra K A] [IsScalarTower F K A] [TauCeti.ComoduleAlgebra F H A]
    [h : IsHopfGaloisOver F H K A] : Nontrivial A :=
  let _ := h.faithfullyFlat; (FaithfulSMul.algebraMap_injective K A).nontrivial

/-- Faithfully flat descent of module-finiteness from `H/F` to `A/K`. -/
theorem IsHopfGaloisOver.finite {F H K A : Type*} [CommSemiring F] [Semiring H] [Bialgebra F H]
    [Module.Finite F H] [CommRing K] [Algebra F K] [CommRing A] [Algebra F A] [Algebra K A]
    [IsScalarTower F K A] [TauCeti.ComoduleAlgebra F H A] [h : IsHopfGaloisOver F H K A] :
    Module.Finite K A :=
  let _ := h.faithfullyFlat
  finite_of_bijective_galoisMap h.algebraMap_mem_coinvariants h.bijective_galoisMap

/-- Dimension equality $\dim_K A = \dim_F H$ for Hopf–Galois extensions over fields. -/
theorem IsHopfGaloisOver.finrank_eq {F H K A : Type*} [Field F] [CommRing H] [Bialgebra F H]
    [Module.Finite F H] [Field K] [Algebra F K] [CommRing A] [Algebra F A] [Algebra K A]
    [IsScalarTower F K A] [TauCeti.ComoduleAlgebra F H A] [h : IsHopfGaloisOver F H K A] :
    Module.finrank K A = Module.finrank F H := by
  have : Module.Finite K A := h.finite
  have : Nontrivial A := h.nontrivial
  let e₁ := AlgEquiv.ofBijective (galoisMap K h.algebraMap_mem_coinvariants) h.bijective_galoisMap
  have hfin := LinearEquiv.finrank_eq ((e₁.trans
    (Algebra.TensorProduct.cancelBaseChange F K A A H).symm).toLinearEquiv.restrictScalars K)
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_baseChange] at hfin
  exact Nat.mul_left_cancel Module.finrank_pos hfin

/-- Faithfully flat descent of étaleness from `H/F` to `A/K`. -/
theorem IsHopfGaloisOver.etale {F H K A : Type*} [CommRing F] [CommRing H] [Bialgebra F H]
    [Algebra.Etale F H] [CommRing K] [Algebra F K] [CommRing A] [Algebra F A] [Algebra K A]
    [IsScalarTower F K A] [TauCeti.ComoduleAlgebra F H A] [h : IsHopfGaloisOver F H K A] :
    Algebra.Etale K A := by
  have := h.faithfullyFlat
  have : Algebra.Etale A (A ⊗[K] A) :=
    .of_equiv (AlgEquiv.ofBijective (galoisMap K h.algebraMap_mem_coinvariants)
      h.bijective_galoisMap).symm
  exact .of_etale_tensorProduct_of_faithfullyFlat A

end ComoduleAlgebra

/-! ### Bundled Hopf–Galois torsors, rational-point triviality, and cohomology classes -/

namespace AlgebraicGeometry

open scoped PaperLib.HopfAlgebra PaperLib.ComoduleAlgebra

universe u

/-- Bundled affine `H`-Hopf–Galois torsor over `K` for $\mathrm{Spec}\,H$ over `F`. -/
structure HopfGaloisTorsor (F H K : Type u) [CommRing F] [CommRing H] [HopfAlgebra F H]
    [CommRing K] [Algebra F K] where
  /-- Coordinate ring of the affine torsor $\mathrm{Spec}(\text{carrier}) \to \mathrm{Spec}\,K$. -/
  carrier : Type u
  /-- Commutative ring structure on `carrier`. -/
  [commRing : CommRing carrier]
  /-- Base `F`-algebra structure on `carrier`. -/
  [algebraBase : Algebra F carrier]
  /-- Structural `K`-algebra structure on `carrier`. -/
  [algebra : Algebra K carrier]
  /-- Compatibility of the `F`- and `K`-algebra structures on `carrier`. -/
  [isScalarTower : IsScalarTower F K carrier]
  /-- Right `H`-comodule algebra coaction on `carrier`. -/
  [comoduleAlgebra : TauCeti.ComoduleAlgebra F H carrier]
  /-- SGA 3 faithfully flat Hopf–Galois condition over `K`. -/
  [isHopfGaloisOver : ComoduleAlgebra.IsHopfGaloisOver F H K carrier]

attribute [instance] HopfGaloisTorsor.commRing HopfGaloisTorsor.algebraBase
  HopfGaloisTorsor.algebra HopfGaloisTorsor.isScalarTower
  HopfGaloisTorsor.comoduleAlgebra HopfGaloisTorsor.isHopfGaloisOver

namespace HopfGaloisTorsor

/-- The coordinate ring of a `HopfGaloisTorsor` is faithfully flat over `K`. -/
instance instFaithfullyFlat {F H K : Type u} [CommRing F] [CommRing H]
    [HopfAlgebra F H] [CommRing K] [Algebra F K] (T : HopfGaloisTorsor F H K) :
    Module.FaithfullyFlat K T.carrier :=
  T.isHopfGaloisOver.faithfullyFlat

end HopfGaloisTorsor

/-- Equivariant `K`-algebra isomorphism between two `HopfGaloisTorsor`s intertwining coactions. -/
@[ext]
structure HopfGaloisTorsorEquiv {F H K : Type u} [CommRing F] [CommRing H] [HopfAlgebra F H]
    [CommRing K] [Algebra F K] (T₁ T₂ : HopfGaloisTorsor F H K) where
  /-- Underlying `K`-algebra isomorphism of torsor coordinate rings. -/
  toAlgEquiv : T₁.carrier ≃ₐ[K] T₂.carrier
  /-- Colinearity of `toAlgEquiv` with respect to the right `H`-coaction. -/
  map_coact' (x : T₁.carrier) :
    TauCeti.Comodule.coact (R := F) (C := H) (toAlgEquiv x) =
      Algebra.TensorProduct.map (toAlgEquiv.toAlgHom.restrictScalars F) (AlgHom.id F H)
        (TauCeti.Comodule.coact (R := F) (C := H) x)

namespace HopfGaloisTorsorEquiv

section EquivAPI

variable {F H K : Type u} [CommRing F] [CommRing H] [HopfAlgebra F H] [CommRing K] [Algebra F K]

/-- Equivariance of a `HopfGaloisTorsorEquiv` with respect to the right `H`-coaction. -/
@[simp]
theorem map_coact {T₁ T₂ : HopfGaloisTorsor F H K} (e : HopfGaloisTorsorEquiv T₁ T₂)
    (x : T₁.carrier) :
    TauCeti.Comodule.coact (R := F) (C := H) (e.toAlgEquiv x) =
      Algebra.TensorProduct.map (e.toAlgEquiv.toAlgHom.restrictScalars F) (AlgHom.id F H)
        (TauCeti.Comodule.coact (R := F) (C := H) x) :=
  e.map_coact' x

/-- Identity `HopfGaloisTorsorEquiv` on `T`. -/
def refl (T : HopfGaloisTorsor F H K) : HopfGaloisTorsorEquiv T T where
  toAlgEquiv := AlgEquiv.refl
  map_coact' x := by
    rw [show (AlgEquiv.refl : T.carrier ≃ₐ[K] T.carrier).toAlgHom.restrictScalars F =
      AlgHom.id F T.carrier from rfl, Algebra.TensorProduct.map_id, AlgHom.id_apply]; rfl

/-- The underlying `K`-algebra equivalence of `HopfGaloisTorsorEquiv.refl` is `AlgEquiv.refl`. -/
@[simp]
theorem refl_toAlgEquiv (T : HopfGaloisTorsor F H K) : (refl T).toAlgEquiv = AlgEquiv.refl := by rfl

/-- Inverse of a `HopfGaloisTorsorEquiv`. -/
def symm {T₁ T₂ : HopfGaloisTorsor F H K} (e : HopfGaloisTorsorEquiv T₁ T₂) :
    HopfGaloisTorsorEquiv T₂ T₁ where
  toAlgEquiv := e.toAlgEquiv.symm
  map_coact' y := by
    have hy := e.map_coact (e.toAlgEquiv.symm y); rw [AlgEquiv.apply_symm_apply] at hy
    have hcomp : (Algebra.TensorProduct.map (e.toAlgEquiv.symm.toAlgHom.restrictScalars F)
        (AlgHom.id F H)).comp (Algebra.TensorProduct.map (e.toAlgEquiv.toAlgHom.restrictScalars F)
          (AlgHom.id F H)) = AlgHom.id F (T₁.carrier ⊗[F] H) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.comp_id, show
        (e.toAlgEquiv.symm.toAlgHom.restrictScalars F).comp
          (e.toAlgEquiv.toAlgHom.restrictScalars F) = AlgHom.id F T₁.carrier by
        ext x; exact e.toAlgEquiv.symm_apply_apply x, Algebra.TensorProduct.map_id]
    exact (show TauCeti.Comodule.coact (R := F) (C := H) (e.toAlgEquiv.symm y) =
      (AlgHom.id F (T₁.carrier ⊗[F] H))
        (TauCeti.Comodule.coact (R := F) (C := H) (e.toAlgEquiv.symm y)) from rfl).trans
      (by rw [← hcomp, AlgHom.comp_apply, hy])

/-- The underlying `K`-algebra equivalence of `e.symm` is `e.toAlgEquiv.symm`. -/
@[simp]
theorem symm_toAlgEquiv {T₁ T₂ : HopfGaloisTorsor F H K} (e : HopfGaloisTorsorEquiv T₁ T₂) :
    e.symm.toAlgEquiv = e.toAlgEquiv.symm := by rfl

/-- Composition of two `HopfGaloisTorsorEquiv`s. -/
def trans {T₁ T₂ T₃ : HopfGaloisTorsor F H K} (e₁₂ : HopfGaloisTorsorEquiv T₁ T₂)
    (e₂₃ : HopfGaloisTorsorEquiv T₂ T₃) : HopfGaloisTorsorEquiv T₁ T₃ where
  toAlgEquiv := e₁₂.toAlgEquiv.trans e₂₃.toAlgEquiv
  map_coact' x := by
    change TauCeti.Comodule.coact (R := F) (C := H) (e₂₃.toAlgEquiv (e₁₂.toAlgEquiv x)) = _
    rw [e₂₃.map_coact, e₁₂.map_coact, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
      AlgHom.comp_id]; rfl

/-- The underlying `K`-algebra equivalence of `e₁₂.trans e₂₃` is
`e₁₂.toAlgEquiv.trans e₂₃.toAlgEquiv`. -/
@[simp]
theorem trans_toAlgEquiv {T₁ T₂ T₃ : HopfGaloisTorsor F H K}
    (e₁₂ : HopfGaloisTorsorEquiv T₁ T₂) (e₂₃ : HopfGaloisTorsorEquiv T₂ T₃) :
    (e₁₂.trans e₂₃).toAlgEquiv = e₁₂.toAlgEquiv.trans e₂₃.toAlgEquiv := by rfl

end EquivAPI

end HopfGaloisTorsorEquiv

namespace HopfGaloisTorsor

/-- The trivial `H`-Hopf–Galois torsor $K \otimes_F H$ over an `F`-algebra `K`. -/
noncomputable def trivial (F H K : Type u) [Field F] [CommRing H] [HopfAlgebra F H]
    [CommRing K] [Algebra F K] : HopfGaloisTorsor F H K :=
  let hF : ∀ r : F, algebraMap F H r ∈ TauCeti.ComoduleAlgebra.coinvariants F H H :=
    fun r ↦ (TauCeti.ComoduleAlgebra.coinvariants F H H).algebraMap_mem r
  let _ : TauCeti.ComoduleAlgebra F H (K ⊗[F] H) := TauCeti.ComoduleAlgebra.baseChange K hF
  have _ : Nontrivial H := (Bialgebra.counitAlgHom F H).domain_nontrivial
  { carrier := K ⊗[F] H
    isHopfGaloisOver :=
      { faithfullyFlat := inferInstance
        algebraMap_mem_coinvariants :=
          TauCeti.ComoduleAlgebra.algebraMap_mem_coinvariants_baseChange hF
        bijective_galoisMap := TauCeti.ComoduleAlgebra.galoisMap_baseChange_self_bijective K } }

/-- The coordinate ring of `HopfGaloisTorsor.trivial F H K` is $K \otimes_F H$. -/
theorem trivial_carrier (F H K : Type u) [Field F] [CommRing H] [HopfAlgebra F H]
    [CommRing K] [Algebra F K] : (trivial F H K).carrier = (K ⊗[F] H) := by rfl

/-- **SGA 3 rational-point triviality criterion**: a `HopfGaloisTorsor` `T` over `K` is isomorphic
to `trivial F H K` iff its coordinate ring admits a `K`-algebra section into `K`. -/
theorem nonempty_equiv_trivial_iff_nonempty_algHom {F H K : Type u} [Field F] [CommRing H]
    [HopfAlgebra F H] [CommRing K] [Algebra F K] (T : HopfGaloisTorsor F H K) :
    Nonempty (HopfGaloisTorsorEquiv T (trivial F H K)) ↔ Nonempty (T.carrier →ₐ[K] K) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨(Algebra.TensorProduct.lift (AlgHom.id K K)
      ((Algebra.ofId F K).comp (Bialgebra.counitAlgHom F H))
      fun _ _ ↦ Commute.all _ _).comp e.toAlgEquiv.toAlgHom⟩, fun ⟨ε⟩ ↦ ?_⟩
  have hK := T.isHopfGaloisOver.algebraMap_mem_coinvariants
  let β := AlgEquiv.ofBijective (TauCeti.ComoduleAlgebra.galoisMap K hK)
    T.isHopfGaloisOver.bijective_galoisMap
  let εH : T.carrier ⊗[F] H →ₐ[F] K ⊗[F] H :=
    Algebra.TensorProduct.map (ε.restrictScalars F) (AlgHom.id F H)
  let φ : T.carrier →ₐ[K] K ⊗[F] H :=
    { toRingHom := (εH.comp (TauCeti.ComoduleAlgebra.coactAlgHom F H T.carrier)).toRingHom
      commutes' c := by
        change εH (TauCeti.ComoduleAlgebra.coactAlgHom F H T.carrier (algebraMap K T.carrier c)) = _
        rw [TauCeti.ComoduleAlgebra.coactAlgHom_apply,
          TauCeti.ComoduleAlgebra.mem_coinvariants.mp (hK c)]
        simp [εH, Algebra.TensorProduct.algebraMap_apply] }
  have hφ_apply (b : T.carrier) : φ b = εH (TauCeti.Comodule.coact (R := F) (C := H) b) := by
    change εH (TauCeti.ComoduleAlgebra.coactAlgHom F H T.carrier b) = _
    rw [TauCeti.ComoduleAlgebra.coactAlgHom_apply]
  let mε : T.carrier ⊗[K] T.carrier →ₐ[K] T.carrier :=
    Algebra.TensorProduct.lift ((Algebra.ofId K T.carrier).comp ε) (AlgHom.id K T.carrier)
      fun _ _ ↦ Commute.all _ _
  let ιK := Algebra.TensorProduct.map (IsScalarTower.toAlgHom F K T.carrier) (AlgHom.id F H)
  let ψ : K ⊗[F] H →ₐ[K] T.carrier :=
    { toRingHom := mε.toRingHom.comp (β.symm.toRingHom.comp ιK.toRingHom)
      commutes' c := by
        change mε (β.symm (algebraMap K T.carrier c ⊗ₜ[F] 1)) = algebraMap K T.carrier c
        rw [show algebraMap K T.carrier c ⊗ₜ[F] (1 : H) = β (algebraMap K T.carrier c ⊗ₜ[K] 1) by
          simp [β], AlgEquiv.symm_apply_apply]; simp [mε] }
  have hmε_smul (a : T.carrier) (z : T.carrier ⊗[K] T.carrier) :
      mε (a • z) = algebraMap K T.carrier (ε a) * mε z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [TensorProduct.smul_tmul', smul_eq_mul, mε, mul_assoc]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]
  have h1ψ (h : H) : ψ (1 ⊗ₜ[F] h) = mε (β.symm (1 ⊗ₜ[F] h)) := by
    change mε (β.symm (ιK (1 ⊗ₜ[F] h))) = mε (β.symm (1 ⊗ₜ[F] h)); simp [ιK]
  have hψ_εH (z : T.carrier ⊗[F] H) : ψ (εH z) = mε (β.symm z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a h =>
      change ψ (ε a ⊗ₜ[F] h) = mε (β.symm (a ⊗ₜ[F] h))
      rw [show ε a ⊗ₜ[F] h = ε a • ((1 : K) ⊗ₜ[F] h) by simp [TensorProduct.smul_tmul'], map_smul,
        Algebra.smul_def, show a ⊗ₜ[F] h = a • ((1 : T.carrier) ⊗ₜ[F] h) by
          simp [TensorProduct.smul_tmul'], map_smul, hmε_smul, h1ψ]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hleft (b : T.carrier) : ψ (φ b) = b := by
    rw [hφ_apply, hψ_εH, show TauCeti.Comodule.coact (R := F) (C := H) b = β (1 ⊗ₜ[K] b) by
      simp [β, ← Algebra.TensorProduct.one_def], AlgEquiv.symm_apply_apply]; simp [mε]
  have hφ_mε (z : T.carrier ⊗[K] T.carrier) : φ (mε z) = εH (β z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [mε, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Algebra.ofId_apply,
        AlgHom.id_apply, β, AlgEquiv.ofBijective_apply, TauCeti.ComoduleAlgebra.galoisMap_tmul,
        map_mul, φ.commutes]
      simp [εH, Algebra.TensorProduct.algebraMap_apply, hφ_apply]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hright (w : K ⊗[F] H) : φ (ψ w) = w := by
    induction w using TensorProduct.inductionOn with
    | tmul c h =>
      rw [show c ⊗ₜ[F] h = c • ((1 : K) ⊗ₜ[F] h) by simp [TensorProduct.smul_tmul'],
        map_smul, map_smul, h1ψ, hφ_mε, AlgEquiv.apply_symm_apply]; simp [εH]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  dsimp only [trivial]
  let eAlg : T.carrier ≃ₐ[K] K ⊗[F] H :=
    AlgEquiv.ofAlgHom φ ψ (AlgHom.ext hright) (AlgHom.ext hleft)
  refine ⟨{ toAlgEquiv := eAlg, map_coact' := fun b ↦ ?_ }⟩
  let hF : ∀ r : F, algebraMap F H r ∈ TauCeti.ComoduleAlgebra.coinvariants F H H :=
    fun r ↦ (TauCeti.ComoduleAlgebra.coinvariants F H H).algebraMap_mem r
  have hstep (z : T.carrier ⊗[F] H) : TauCeti.ComoduleAlgebra.baseChangeCoact K hF (εH z) =
      Algebra.TensorProduct.map εH (AlgHom.id F H)
        ((TensorProduct.assoc F T.carrier H H).symm (Coalgebra.comul.lTensor T.carrier z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a h =>
      simp only [εH, Algebra.TensorProduct.map_tmul, AlgHom.coe_restrictScalars',
        AlgHom.id_apply, TauCeti.ComoduleAlgebra.baseChangeCoact_tmul, LinearMap.lTensor_tmul]
      induction Coalgebra.comul (R := F) h using TensorProduct.inductionOn with
      | tmul h₁ h₂ => rfl
      | add u v hu hv => simp [TensorProduct.tmul_add, hu, hv]
    | add u v hu hv => simp [hu, hv]
  rw [show eAlg b = φ b from rfl, show (eAlg : T.carrier →ₐ[K] K ⊗[F] H) = φ from rfl, hφ_apply,
    TauCeti.ComoduleAlgebra.coact_baseChange, hstep]
  have hco := LinearMap.congr_fun (TauCeti.Comodule.coassoc (R := F) (C := H) (M := T.carrier)) b
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at hco
  rw [← hco, LinearEquiv.symm_apply_apply]
  induction TauCeti.Comodule.coact (R := F) (C := H) b using TensorProduct.inductionOn with
  | tmul a h => simp [hφ_apply]
  | add u v hu hv => simp [hu, hv]

section BaseChange

variable {F H K L M : Type u} [CommRing F] [CommRing H] [HopfAlgebra F H]
  [CommRing K] [Algebra F K] [CommRing L] [Algebra F L] [CommRing M] [Algebra F M]

variable (L) in
/-- Scalar extension of a `HopfGaloisTorsor` along an existing `[Algebra K L]` scalar tower. -/
@[expose]
noncomputable def baseChangeOfAlgebra [Algebra K L] [IsScalarTower F K L]
    (T : HopfGaloisTorsor F H K) : HopfGaloisTorsor F H L :=
  let hK := T.isHopfGaloisOver.algebraMap_mem_coinvariants
  let _ : TauCeti.ComoduleAlgebra F H (L ⊗[K] T.carrier) := TauCeti.ComoduleAlgebra.baseChange L hK
  { carrier := L ⊗[K] T.carrier
    isScalarTower := .of_algebraMap_eq fun r ↦ by simp [Algebra.TensorProduct.algebraMap_apply]
    isHopfGaloisOver := ⟨inferInstance,
      TauCeti.ComoduleAlgebra.algebraMap_mem_coinvariants_baseChange hK,
      TauCeti.ComoduleAlgebra.galoisMap_baseChange_bijective L hK
        T.isHopfGaloisOver.bijective_galoisMap⟩ }

variable (L) in
/-- The coordinate ring of `baseChangeOfAlgebra L T` is $L \otimes_K T.\mathrm{carrier}$. -/
theorem baseChangeOfAlgebra_carrier [Algebra K L] [IsScalarTower F K L]
    (T : HopfGaloisTorsor F H K) :
    (baseChangeOfAlgebra L T).carrier = (L ⊗[K] T.carrier) := by rfl

/-- Scalar extension of a `HopfGaloisTorsor` along `σ : K →ₐ[F] L`. -/
noncomputable def baseChange (σ : K →ₐ[F] L) (T : HopfGaloisTorsor F H K) :
    HopfGaloisTorsor F H L :=
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  have _ : IsScalarTower F K L := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
  baseChangeOfAlgebra L T

/-- The coordinate ring of `T.baseChange σ` is $L \otimes_K T.\mathrm{carrier}$ via `σ`. -/
theorem baseChange_carrier (σ : K →ₐ[F] L) (T : HopfGaloisTorsor F H K) :
    (T.baseChange σ).carrier =
      (let _ : Algebra K L := σ.toRingHom.toAlgebra; L ⊗[K] T.carrier) := by rfl

/-- Base change along `σ : K →ₐ[F] L` agrees with `baseChangeOfAlgebra` when `σ` coincides with
`algebraMap K L`. -/
theorem baseChange_eq_baseChangeOfAlgebra (σ : K →ₐ[F] L) [Algebra K L]
    [IsScalarTower F K L] (hσ : ∀ c : K, algebraMap K L c = σ c) (T : HopfGaloisTorsor F H K) :
    T.baseChange σ = baseChangeOfAlgebra L T := by
  dsimp only [baseChange]
  have halg : σ.toRingHom.toAlgebra = ‹Algebra K L› := Algebra.algebra_ext _ _ fun c ↦ (hσ c).symm
  cases halg; rfl

/-- Base change along `AlgHom.id F K` is canonically isomorphic to `T`. -/
noncomputable def baseChangeIdEquiv (T : HopfGaloisTorsor F H K) :
    HopfGaloisTorsorEquiv (T.baseChange (AlgHom.id F K)) T := by
  rw [baseChange_eq_baseChangeOfAlgebra (AlgHom.id F K) (fun _ ↦ rfl) T]
  dsimp only [baseChangeOfAlgebra]
  let hK := T.isHopfGaloisOver.algebraMap_mem_coinvariants
  let eAlg : K ⊗[K] T.carrier ≃ₐ[K] T.carrier := Algebra.TensorProduct.lid K T.carrier
  refine { toAlgEquiv := eAlg, map_coact' := fun z ↦ ?_ }
  rw [TauCeti.ComoduleAlgebra.coact_baseChange]
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
    have he (x : T.carrier) : eAlg (c ⊗ₜ[K] x) = algebraMap K T.carrier c * x := by
      simp [eAlg, Algebra.smul_def]
    rw [he, TauCeti.ComoduleAlgebra.coact_mul, TauCeti.ComoduleAlgebra.mem_coinvariants.mp (hK c),
      TauCeti.ComoduleAlgebra.baseChangeCoact_tmul]
    induction TauCeti.Comodule.coact (R := F) (C := H) a using TensorProduct.inductionOn with
    | tmul x h => simp [he, Algebra.TensorProduct.tmul_mul_tmul]
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, mul_add, hu, hv]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Transitivity of `HopfGaloisTorsor.baseChange` along `τ.comp σ`. -/
noncomputable def baseChangeCompEquiv (σ : K →ₐ[F] L) (τ : L →ₐ[F] M)
    (T : HopfGaloisTorsor F H K) :
    HopfGaloisTorsorEquiv (T.baseChange (τ.comp σ)) ((T.baseChange σ).baseChange τ) := by
  dsimp only [baseChange, baseChangeOfAlgebra]
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  let _ : Algebra L M := τ.toRingHom.toAlgebra
  let _ : Algebra K M := (τ.comp σ).toRingHom.toAlgebra
  have _ : IsScalarTower F K L := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
  have _ : IsScalarTower F L M := .of_algebraMap_eq fun r ↦ (τ.commutes r).symm
  have _ : IsScalarTower F K M := .of_algebraMap_eq fun r ↦ ((τ.comp σ).commutes r).symm
  have _ : IsScalarTower K L M := .of_algebraMap_eq' rfl
  let hK := T.isHopfGaloisOver.algebraMap_mem_coinvariants
  let _ : TauCeti.ComoduleAlgebra F H (L ⊗[K] T.carrier) := TauCeti.ComoduleAlgebra.baseChange L hK
  refine { toAlgEquiv := (Algebra.TensorProduct.cancelBaseChange K L M M T.carrier).symm,
           map_coact' := fun z ↦ ?_ }
  rw [TauCeti.ComoduleAlgebra.coact_baseChange, TauCeti.ComoduleAlgebra.coact_baseChange]
  induction z using TensorProduct.inductionOn with
  | tmul m a =>
    simp only [Algebra.TensorProduct.cancelBaseChange_symm_tmul,
      TauCeti.ComoduleAlgebra.baseChangeCoact_tmul, TauCeti.ComoduleAlgebra.coact_baseChange]
    induction TauCeti.Comodule.coact (R := F) (C := H) a using TensorProduct.inductionOn with
    | tmul x h => simp
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Functoriality of `HopfGaloisTorsor.baseChange` on equivariant torsor isomorphisms. -/
noncomputable def baseChangeCongr (σ : K →ₐ[F] L) {T₁ T₂ : HopfGaloisTorsor F H K}
    (e : HopfGaloisTorsorEquiv T₁ T₂) :
    HopfGaloisTorsorEquiv (T₁.baseChange σ) (T₂.baseChange σ) := by
  dsimp only [baseChange, baseChangeOfAlgebra]
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  have _ : IsScalarTower F K L := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
  let eAlg : L ⊗[K] T₁.carrier ≃ₐ[L] L ⊗[K] T₂.carrier :=
    AlgEquiv.ofRingEquiv
      (f := (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[K] L) e.toAlgEquiv).toRingEquiv)
      (fun l ↦ by simp)
  refine { toAlgEquiv := eAlg, map_coact' := fun z ↦ ?_ }
  rw [TauCeti.ComoduleAlgebra.coact_baseChange, TauCeti.ComoduleAlgebra.coact_baseChange]
  induction z using TensorProduct.inductionOn with
  | tmul l a =>
    have htmul (x : T₁.carrier) : eAlg (l ⊗ₜ[K] x) = l ⊗ₜ[K] e.toAlgEquiv x := rfl
    rw [htmul, TauCeti.ComoduleAlgebra.baseChangeCoact_tmul,
      TauCeti.ComoduleAlgebra.baseChangeCoact_tmul, e.map_coact]
    induction TauCeti.Comodule.coact (R := F) (C := H) a using TensorProduct.inductionOn with
    | tmul x h => simp [htmul]
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | add x y hx hy => simp only [map_add, hx, hy]

end BaseChange

private noncomputable def baseChangeTrivialEquiv {F H K L : Type u} [Field F] [CommRing H]
    [HopfAlgebra F H] [CommRing K] [Algebra F K] [CommRing L] [Algebra F L] (σ : K →ₐ[F] L) :
    HopfGaloisTorsorEquiv ((trivial F H K).baseChange σ) (trivial F H L) := by
  dsimp only [baseChange, baseChangeOfAlgebra, trivial]
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  have _ : IsScalarTower F K L := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
  let hF : ∀ r : F, algebraMap F H r ∈ TauCeti.ComoduleAlgebra.coinvariants F H H :=
    fun r ↦ (TauCeti.ComoduleAlgebra.coinvariants F H H).algebraMap_mem r
  let _ : TauCeti.ComoduleAlgebra F H (K ⊗[F] H) := TauCeti.ComoduleAlgebra.baseChange K hF
  refine { toAlgEquiv := Algebra.TensorProduct.cancelBaseChange F K L L H,
           map_coact' := fun z ↦ ?_ }
  rw [TauCeti.ComoduleAlgebra.coact_baseChange, TauCeti.ComoduleAlgebra.coact_baseChange]
  induction z using TensorProduct.inductionOn with
  | tmul l w =>
    induction w using TensorProduct.inductionOn with
    | tmul c h =>
      simp only [Algebra.TensorProduct.cancelBaseChange_tmul,
        TauCeti.ComoduleAlgebra.baseChangeCoact_tmul, TauCeti.ComoduleAlgebra.coact_baseChange]
      induction Coalgebra.comul (R := F) h using TensorProduct.inductionOn with
      | tmul h₁ h₂ => simp
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Setoid of equivariant isomorphism on `HopfGaloisTorsor F H K`. -/
def setoid (F H K : Type u) [CommRing F] [CommRing H] [HopfAlgebra F H]
    [CommRing K] [Algebra F K] : Setoid (HopfGaloisTorsor F H K) where
  r T₁ T₂ := Nonempty (HopfGaloisTorsorEquiv T₁ T₂)
  iseqv := ⟨fun T ↦ ⟨.refl T⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁₂⟩ ⟨e₂₃⟩ ↦ ⟨e₁₂.trans e₂₃⟩⟩

end HopfGaloisTorsor

/-- Pointed set $H^1_{\mathrm{fppf}}(K, \mathrm{Spec}\,H)$ of isomorphism classes of
`H`-Hopf–Galois torsors over a field extension `K/F`. -/
def HopfTorsorClass (F H K : Type u) [Field F] [CommRing H] [HopfAlgebra F H]
    [Field K] [Algebra F K] : Type (u + 1) :=
  Quotient (HopfGaloisTorsor.setoid F H K)

namespace HopfTorsorClass

section Basic

variable {F H K L M : Type u} [Field F] [CommRing H] [HopfAlgebra F H]
  [Field K] [Algebra F K] [Field L] [Algebra F L] [Field M] [Algebra F M]

/-- Isomorphism class of a bundled `HopfGaloisTorsor`. -/
def mk (T : HopfGaloisTorsor F H K) : HopfTorsorClass F H K :=
  Quotient.mk (HopfGaloisTorsor.setoid F H K) T

/-- Two bundled torsors define the same class iff they are equivariantly isomorphic. -/
@[simp, grind =]
theorem mk_eq_mk_iff {T₁ T₂ : HopfGaloisTorsor F H K} :
    mk T₁ = mk T₂ ↔ Nonempty (HopfGaloisTorsorEquiv T₁ T₂) := Quotient.eq

/-- Every torsor class in `HopfTorsorClass F H K` is represented by a bundled `HopfGaloisTorsor`. -/
theorem exists_rep (α : HopfTorsorClass F H K) : ∃ T : HopfGaloisTorsor F H K, mk T = α :=
  Quotient.exists_rep α

/-- Distinguished trivial class $1 \in H^1(K, \mathrm{Spec}\,H)$ represented by $K \otimes_F H$. -/
noncomputable instance instOne : One (HopfTorsorClass F H K) where
  one := mk (HopfGaloisTorsor.trivial F H K)

/-- Definitional unfolding of the trivial class `1 : HopfTorsorClass F H K`. -/
theorem one_def : (1 : HopfTorsorClass F H K) = mk (HopfGaloisTorsor.trivial F H K) := rfl

/-- `mk T = 1` iff `T` is equivariantly isomorphic to the trivial torsor `K ⊗[F] H`. -/
@[simp, grind =]
theorem mk_eq_one_iff {T : HopfGaloisTorsor F H K} :
    mk T = 1 ↔ Nonempty (HopfGaloisTorsorEquiv T (HopfGaloisTorsor.trivial F H K)) :=
  mk_eq_mk_iff

/-- `mk T = 1` iff the coordinate ring of `T` admits a `K`-rational point. -/
theorem mk_eq_one_iff_nonempty_algHom {T : HopfGaloisTorsor F H K} :
    mk T = 1 ↔ Nonempty (T.carrier →ₐ[K] K) :=
  mk_eq_one_iff.trans (HopfGaloisTorsor.nonempty_equiv_trivial_iff_nonempty_algHom T)

/-- Scalar extension of `HopfTorsorClass` along `σ : K →ₐ[F] L`. -/
noncomputable def baseChange (σ : K →ₐ[F] L) (α : HopfTorsorClass F H K) :
    HopfTorsorClass F H L :=
  Quotient.map (HopfGaloisTorsor.baseChange σ)
    (fun _ _ h ↦ Nonempty.elim h fun e ↦ ⟨HopfGaloisTorsor.baseChangeCongr σ e⟩) α

/-- Action of `HopfTorsorClass.baseChange` on a representative `mk T`. -/
@[simp, grind =]
theorem baseChange_mk (σ : K →ₐ[F] L) (T : HopfGaloisTorsor F H K) :
    baseChange σ (mk T) = mk (T.baseChange σ) := by rfl

/-- Scalar extension preserves the trivial torsor class `1`. -/
@[simp, grind =]
theorem baseChange_one (σ : K →ₐ[F] L) : baseChange σ (1 : HopfTorsorClass F H K) = 1 :=
  mk_eq_one_iff.mpr ⟨HopfGaloisTorsor.baseChangeTrivialEquiv σ⟩

/-- Scalar extension along `AlgHom.id F K` acts as the identity on `HopfTorsorClass`. -/
@[simp, grind =]
theorem baseChange_id (α : HopfTorsorClass F H K) : baseChange (AlgHom.id F K) α = α := by
  obtain ⟨T, rfl⟩ : ∃ T, mk T = α := Quotient.exists_rep α
  exact mk_eq_mk_iff.mpr ⟨HopfGaloisTorsor.baseChangeIdEquiv T⟩

/-- Functoriality of `HopfTorsorClass.baseChange` under composition of `F`-algebra maps. -/
theorem baseChange_comp (σ : K →ₐ[F] L) (τ : L →ₐ[F] M) (α : HopfTorsorClass F H K) :
    baseChange (τ.comp σ) α = baseChange τ (baseChange σ α) := by
  obtain ⟨T, rfl⟩ : ∃ T, mk T = α := Quotient.exists_rep α
  exact mk_eq_mk_iff.mpr ⟨HopfGaloisTorsor.baseChangeCompEquiv σ τ T⟩

/-- `α.DescendsTo K₀` holds when `α` lies in the image of `baseChange K₀.val`. -/
def DescendsTo (α : HopfTorsorClass F H K) (K₀ : IntermediateField F K) : Prop :=
  ∃ α₀ : HopfTorsorClass F H K₀, baseChange K₀.val α₀ = α

/-- Characterization of `HopfTorsorClass.DescendsTo` as lying in the image of `baseChange`. -/
@[grind =]
theorem descendsTo_iff (α : HopfTorsorClass F H K) (K₀ : IntermediateField F K) :
    α.DescendsTo K₀ ↔ ∃ α₀ : HopfTorsorClass F H K₀, baseChange K₀.val α₀ = α := Iff.rfl

/-- Over a separably closed field `K`, every torsor under a smooth finite commutative Hopf algebra
is trivial, so `HopfTorsorClass F H K` is a subsingleton. -/
instance instSubsingletonOfIsSepClosed [HopfAlgebra.IsSmoothFinite F H] [IsSepClosed K] :
    Subsingleton (HopfTorsorClass F H K) := by
  have htriv (α : HopfTorsorClass F H K) : α = 1 := by
    obtain ⟨T, rfl⟩ : ∃ T, mk T = α := Quotient.exists_rep α
    rw [mk_eq_one_iff_nonempty_algHom]
    have : Module.Finite K T.carrier := T.isHopfGaloisOver.finite
    have : Algebra.Etale K T.carrier := T.isHopfGaloisOver.etale
    have : Nontrivial T.carrier := T.isHopfGaloisOver.nontrivial
    obtain ⟨m, hm⟩ := Ideal.exists_maximal T.carrier
    let _ : Field (T.carrier ⧸ m) := Ideal.Quotient.field m
    have : Module.Finite K (T.carrier ⧸ m) :=
      .of_surjective (Ideal.Quotient.mkₐ K m).toLinearMap Ideal.Quotient.mk_surjective
    exact ⟨(AlgEquiv.ofBijective (Algebra.ofId K (T.carrier ⧸ m))
      (IsSepClosed.algebraMap_bijective K _)).symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m)⟩
  exact ⟨fun α β ↦ (htriv α).trans (htriv β).symm⟩

end Basic

end HopfTorsorClass

/-- Over a finite field `K`, `HopfTorsorClass F H K` is finite whenever `H` is finite over `F`. -/
theorem finite_hopfTorsorClass_of_finite {F H K : Type u} [Field F] [CommRing H]
    [HopfAlgebra F H] [Module.Finite F H] [Field K] [Algebra F K] [Finite K] :
    Finite (HopfTorsorClass F H K) := by
  classical
  have : Finite F := Finite.of_injective (algebraMap F K) (algebraMap F K).injective
  let V := Fin (Module.finrank F H) → K
  let _ : Fintype K := Fintype.ofFinite K
  have : Module.Finite F K := ⟨⟨Finset.univ, by simp⟩⟩
  have : Module.Finite F V := inferInstance
  have : Finite (V ⊗[F] H) := Module.finite_of_finite F
  let linEquivOfTorsor (T : HopfGaloisTorsor F H K) : T.carrier ≃ₗ[K] V := by
    have : Module.Finite K T.carrier := T.isHopfGaloisOver.finite
    exact LinearEquiv.ofFinrankEq T.carrier V
      (T.isHopfGaloisOver.finrank_eq.trans (Module.finrank_fin_fun K).symm)
  let encode (α : HopfTorsorClass F H K) : (V → V → V) × V × (V → V ⊗[F] H) :=
    let e := linEquivOfTorsor (Quotient.out α)
    (fun x y ↦ e (e.symm x * e.symm y), e 1,
     fun x ↦ LinearMap.rTensor H (e.toLinearMap.restrictScalars F)
       (TauCeti.Comodule.coact (R := F) (C := H) (e.symm x)))
  refine Finite.of_injective encode fun α₁ α₂ h ↦ ?_
  set e₁ := linEquivOfTorsor (Quotient.out α₁)
  set e₂ := linEquivOfTorsor (Quotient.out α₂)
  let φ := e₁.trans e₂.symm
  have hone : e₁ 1 = e₂ 1 := congrArg (fun p ↦ p.2.1) h
  let eAlg : (Quotient.out α₁).carrier ≃ₐ[K] (Quotient.out α₂).carrier :=
    AlgEquiv.ofLinearEquiv φ (by change e₂.symm (e₁ 1) = 1; rw [hone, LinearEquiv.symm_apply_apply])
      (fun a b ↦ by
        have hm := congr_fun (congr_fun (congrArg Prod.fst h) (e₁ a)) (e₁ b)
        dsimp only [encode, e₁, e₂] at hm
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at hm
        change e₂.symm (e₁ (a * b)) = φ a * φ b; rw [hm, LinearEquiv.symm_apply_apply]; rfl)
  refine (Quotient.out_eq α₁).symm.trans ((HopfTorsorClass.mk_eq_mk_iff.mpr
    ⟨{ toAlgEquiv := eAlg, map_coact' := fun a ↦ ?_ }⟩).trans (Quotient.out_eq α₂))
  have hc := congr_fun (congrArg (fun p ↦ p.2.2) h) (e₁ a)
  dsimp only [encode, e₁, e₂] at hc; rw [LinearEquiv.symm_apply_apply] at hc
  have hc' := congrArg (LinearMap.rTensor H (e₂.symm.toLinearMap.restrictScalars F)) hc
  rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
    show (e₂.symm.toLinearMap.restrictScalars F) ∘ₗ (e₂.toLinearMap.restrictScalars F) =
      LinearMap.id by ext y; exact e₂.symm_apply_apply y,
    LinearMap.rTensor_id, LinearMap.id_apply] at hc'
  rw [show eAlg a = e₂.symm (e₁ a) from rfl, ← hc']
  induction TauCeti.Comodule.coact (R := F) (C := H) a using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add u v hu hv => simp [hu, hv]

end AlgebraicGeometry

end PaperLib
