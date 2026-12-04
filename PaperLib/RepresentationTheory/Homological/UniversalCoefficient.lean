module

public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.GroupTheory.Divisible
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Algebra.Homology.Kronecker
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.CoinvariantsTensor
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Homology.Ext.ProjectiveResolution
import TauCeti.Algebra.Homology.PrincipalIdealRing
import TauCeti.Algebra.Homology.UniversalCoefficient.Basic
import TauCeti.Algebra.Module.Injective.DivisionRing
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic

/-!
# Kronecker Evaluation, Cartan–Eilenberg Duality, and Universal Coefficients

Given a group `G`, a commutative ring `k`, `A : Rep k G`, and a `k`-module `N` with trivial
`G`-action, tensor-hom adjunction identifies the cochain complex computing `Hⁿ(G, Homₖ(A, N))` with
`Homₖ((A ⊗ₖ B_•(k, G))_G, N)`. This module constructs the equivariant Kronecker evaluation map,
proves its functoriality, change-of-groups adjointness, and finite-index transfer–corestriction
adjointness, establishes Cartan–Eilenberg duality for injective and divisible targets (including
Pontryagin duality with `AddCircle (1 : ℚ)`), and constructs the split universal coefficient short
exact sequence over principal ideal domains together with a degree-`2` sharpness witness on `C₂`.

## Main declarations

* `Rep.ihomTrivialRingIso`, `Rep.resIhomTrivialIso`, `Rep.ihomIndCoindResIso`: internal-hom
  isomorphisms `Homₖ(k, N) ≅ N`, `Res_φ Homₖ(A, N) ≅ Homₖ(Res_φ A, N)`, and contragredient
  induction–coinduction duality `Homₖ(Ind_φ Res_φ A, N) ≅ Coind_φ Res_φ Homₖ(A, N)`.
* `groupCohomology.kronecker`, `groupCohomology.trivialKronecker`: equivariant Kronecker evaluation
  `Hⁿ(G, Homₖ(A, N)) →ₗ[k] (Hₙ(G, A) →ₗ[k] N)` and its trivial-coefficient specialization.
* `groupCohomology.kronecker_map_right`, `kronecker_map_left`, `kronecker_map_changeOfGroups`,
  `kronecker_res_eq_cores`, `kronecker_corestriction_eq_transfer`: functoriality, change-of-groups
  adjointness, and finite-index transfer–corestriction adjointness `⟨cor_S^G ξ, z⟩ = ⟨ξ, tr_S^G z⟩`.
* `groupCohomology.kroneckerZeroLinearEquiv`, `kroneckerLinearEquivOfInjective`,
  `kroneckerLinearEquivOfField`, `kroneckerLinearEquivOfDivisible`, `pontryaginKroneckerAddEquiv`:
  degree-zero isomorphism and Cartan–Eilenberg / Pontryagin duality with no freeness on `A`.
* `Rep.free_barCoinvariantsTensorObj_X`, `groupCohomology.uctExtToCohomology`,
  `uctExtToCohomology_injective`, `uctKroneckerSection`, `kronecker_surjective_of_pid`,
  `exact_uctExtToCohomology_kronecker`, `uctShortComplex_shortExact`, `uctShortComplexSplitting`,
  `trivialUctShortComplexSplitting`, `kroneckerLinearEquivSuccOfProjective`: split PID universal
  coefficient sequence and projective-homology isomorphism.
* `groupCohomology.subsingleton_groupHomology_two_c2_int`,
  `groupCohomology.nontrivial_groupCohomology_ihom_two_c2_int`,
  `groupCohomology.not_injective_kronecker_two_c2_int`: sharpness witnesses on `C₂` in degree `2`.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex MonoidalCategory Rep

universe u

namespace Rep

section IhomIdentifications

variable {k G : Type u} [CommRing k] [Group G]

private def ihomToLinearMap (X : Rep.{u} k G) (N : Type u) [AddCommGroup N] [Module k N] :
    (Rep.ihom X).obj (Rep.trivial k G N) →ₗ[k] (X.V →ₗ[k] N) :=
  { toFun := fun f ↦ f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Evaluation at `1 : k` identifies `Homₖ(k, N)` with the trivial `G`-representation `N`. -/
def ihomTrivialRingIso (N : Type u) [AddCommGroup N] [Module k N] :
    (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N) ≅ Rep.trivial k G N :=
  Rep.mkIso <| Representation.Equiv.mk (LinearMap.ringLmapEquivSelf k k N) fun g ↦ by ext f; simp

/-- Forward evaluation of `Rep.ihomTrivialRingIso` maps `f` to `f 1`. -/
@[simp, grind =] theorem ihomTrivialRingIso_hom_apply (N : Type u) [AddCommGroup N] [Module k N]
    (f : (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N)) :
    (ihomTrivialRingIso (G := G) N).hom.hom f =
      DFunLike.coe (F := Rep.trivial k G k →ₗ[k] N) f (1 : k) := (rfl)

/-- Inverse evaluation of `Rep.ihomTrivialRingIso` maps `x` to `r ↦ r • x`. -/
@[simp, grind =] theorem ihomTrivialRingIso_inv_apply (N : Type u) [AddCommGroup N] [Module k N]
    (x : N) (r : k) :
    DFunLike.coe (F := Rep.trivial k G k →ₗ[k] N)
      ((ihomTrivialRingIso (G := G) N).inv.hom x) r = r • x := (rfl)

/-- Restricting `Homₖ(A, N)` along `φ : H →* G` is canonically isomorphic in `Rep k H` to
`Homₖ(Res_φ A, N)`, with forward morphism `φ.ihomTrivialPrecomp N (𝟙 (Rep.res φ A))`. -/
def resIhomTrivialIso {H : Type u} [Group H] (φ : H →* G) (A : Rep.{u} k G)
    (N : Type u) [AddCommGroup N] [Module k N] :
    Rep.res φ ((Rep.ihom A).obj (Rep.trivial k G N)) ≅
      (Rep.ihom (Rep.res φ A)).obj (Rep.trivial k H N) := by
  let u := φ.ihomTrivialPrecomp N (𝟙 (Rep.res φ A))
  have hu : Function.Bijective u.hom.toLinearMap := by
    refine ⟨fun (f₁ : A →ₗ[k] N) (f₂ : A →ₗ[k] N) h ↦ LinearMap.ext fun a ↦ ?_,
      fun (g : Rep.res φ A →ₗ[k] N) ↦ ⟨g, LinearMap.ext fun a ↦
        MonoidHom.ihomTrivialPrecomp_hom_apply φ N (𝟙 (Rep.res φ A)) g a⟩⟩
    have h1 : DFunLike.coe (F := Rep.res φ A →ₗ[k] N) (u.hom f₁) a =
        DFunLike.coe (F := Rep.res φ A →ₗ[k] N) (u.hom f₂) a :=
      congrArg (fun m : Rep.res φ A →ₗ[k] N ↦ m a) h
    rwa [MonoidHom.ihomTrivialPrecomp_hom_apply, MonoidHom.ihomTrivialPrecomp_hom_apply] at h1
  have : IsIso ((CategoryTheory.forget (Rep.{u} k H)).map u) := (isIso_iff_bijective _).2 hu
  have : IsIso u := isIso_of_reflects_iso u (CategoryTheory.forget (Rep.{u} k H))
  exact asIso u

/-- Forward morphism of `Rep.resIhomTrivialIso` equals `φ.ihomTrivialPrecomp N (𝟙 (Rep.res φ A))`.
-/
@[simp, grind =]
theorem resIhomTrivialIso_hom {H : Type u} [Group H] (φ : H →* G) (A : Rep.{u} k G)
    (N : Type u) [AddCommGroup N] [Module k N] :
    (resIhomTrivialIso φ A N).hom = φ.ihomTrivialPrecomp N (𝟙 (Rep.res φ A)) := by
  rw [resIhomTrivialIso, asIso_hom]

/-- Pointwise evaluation of `(resIhomTrivialIso φ A N).hom`. -/
@[grind =] theorem resIhomTrivialIso_hom_apply {H : Type u} [Group H] (φ : H →* G) (A : Rep.{u} k G)
    (N : Type u) [AddCommGroup N] [Module k N]
    (f : Rep.res φ ((Rep.ihom A).obj (Rep.trivial k G N))) (a : A.V) :
    DFunLike.coe (F := Rep.res φ A →ₗ[k] N) ((resIhomTrivialIso φ A N).hom.hom f) a =
      DFunLike.coe (F := A →ₗ[k] N) f a := by
  rw [resIhomTrivialIso_hom]
  exact MonoidHom.ihomTrivialPrecomp_hom_apply φ N (𝟙 (Rep.res φ A)) f a

end IhomIdentifications

section ContragredientIndCoind

variable {k G H : Type u} [CommRing k] [Group G] [Group H] (φ : H →* G)
  (A : Rep.{u} k G) (N : Type u) [AddCommGroup N] [Module k N]

private def ihomIndCoindResHom :
    (Representation.IndV φ (Rep.res φ A).ρ →ₗ[k] N) →ₗ[k]
      Representation.coindV φ (((Rep.ihom A).obj (Rep.trivial k G N)).ρ.comp φ) where
  toFun ψ := ⟨fun g ↦ ψ ∘ₗ Representation.IndV.mk φ (Rep.res φ A).ρ g, fun h g ↦
    LinearMap.ext fun b ↦ by
      have hbal := Representation.Coinvariants.mk_inv_tmul
        ((Representation.leftRegular k G).comp φ) (Rep.res φ A).ρ
        (MonoidAlgebra.single g 1) b h⁻¹
      change ψ (Representation.IndV.mk φ (Rep.res φ A).ρ (φ h * g) b) =
        ψ (Representation.IndV.mk φ (Rep.res φ A).ρ g (A.ρ (φ h)⁻¹ b))
      simpa [Representation.IndV.mk, Representation.ofMulAction_single, smul_eq_mul, inv_inv] using
        congrArg ψ hbal⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def ihomIndCoindResRaw (F : G → (Rep.ihom A).obj (Rep.trivial k G N)) :
    TensorProduct k (MonoidAlgebra k G) (Rep.res φ A) →ₗ[k] N :=
  TensorProduct.lift <| (Finsupp.lift (A.V →ₗ[k] N) k G fun g ↦ ihomToLinearMap A N (F g)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

private theorem ihomIndCoindResRaw_tmul (F : G → (Rep.ihom A).obj (Rep.trivial k G N))
    (g : G) (b : A.V) :
    ihomIndCoindResRaw φ A N F (MonoidAlgebra.single g 1 ⊗ₜ[k] b) =
      ihomToLinearMap A N (F g) b := by
  have h1 : (Finsupp.lift (A.V →ₗ[k] N) k G fun g' ↦ ihomToLinearMap A N (F g'))
      (Finsupp.single g 1) = ihomToLinearMap A N (F g) := by simp
  exact congrArg (fun f : A.V →ₗ[k] N ↦ f b) h1

private def ihomIndCoindResInv :
    Representation.coindV φ (((Rep.ihom A).obj (Rep.trivial k G N)).ρ.comp φ) →ₗ[k]
      (Representation.IndV φ (Rep.res φ A).ρ →ₗ[k] N) where
  toFun F := Representation.Coinvariants.lift _ (ihomIndCoindResRaw φ A N F.1) fun h ↦ by
    refine TensorProduct.ext <| MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring <|
      LinearMap.ext fun b ↦ ?_
    have hact : Representation.tprod ((Representation.leftRegular k G).comp φ) (Rep.res φ A).ρ h
        (MonoidAlgebra.single g 1 ⊗ₜ[k] b) =
        MonoidAlgebra.single (φ h * g) 1 ⊗ₜ[k] A.ρ (φ h) b := by
      simp [Representation.tprod_apply, Representation.ofMulAction_single]
    have hl : (((TensorProduct.mk k (MonoidAlgebra k G) (Rep.res φ A)).compr₂ₛₗ
        (ihomIndCoindResRaw φ A N F.1 ∘ₗ
          Representation.tprod ((Representation.leftRegular k G).comp φ) (Rep.res φ A).ρ h) ∘ₗ
        MonoidAlgebra.lsingle g) 1) b = ihomIndCoindResRaw φ A N F.1
          (Representation.tprod ((Representation.leftRegular k G).comp φ) (Rep.res φ A).ρ h
            (MonoidAlgebra.single g 1 ⊗ₜ[k] b)) := rfl
    have hr : (((TensorProduct.mk k (MonoidAlgebra k G) (Rep.res φ A)).compr₂ₛₗ
        (ihomIndCoindResRaw φ A N F.1) ∘ₗ MonoidAlgebra.lsingle g) 1) b =
        ihomIndCoindResRaw φ A N F.1 (MonoidAlgebra.single g 1 ⊗ₜ[k] b) := rfl
    rw [hl, hact, ihomIndCoindResRaw_tmul, hr, ihomIndCoindResRaw_tmul]
    exact (LinearMap.congr_fun (F.2 h g) (A.ρ (φ h) b)).trans <|
      congrArg (ihomToLinearMap A N (F.1 g)) <| by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  map_add' F₁ F₂ := Representation.IndV.hom_ext φ (Rep.res φ A).ρ fun g ↦ LinearMap.ext fun b ↦
    (ihomIndCoindResRaw_tmul φ A N (F₁ + F₂).1 g b).trans <|
      congrArg₂ (· + ·) (ihomIndCoindResRaw_tmul φ A N F₁.1 g b).symm
        (ihomIndCoindResRaw_tmul φ A N F₂.1 g b).symm
  map_smul' r F := Representation.IndV.hom_ext φ (Rep.res φ A).ρ fun g ↦ LinearMap.ext fun b ↦
    (ihomIndCoindResRaw_tmul φ A N (r • F).1 g b).trans <|
      congrArg (r • ·) (ihomIndCoindResRaw_tmul φ A N F.1 g b).symm

/-- **Contragredient induction–coinduction duality**: for `φ : H →* G`, `A : Rep k G`, and `N`,
`Homₖ(Ind_φ(Res_φ A), N)` is canonically isomorphic in `Rep k G` to `Coind_φ(Res_φ Homₖ(A, N))`. -/
def ihomIndCoindResIso :
    (Rep.ihom (Rep.ind.{u, u, u, u} φ (Rep.res φ A))).obj (Rep.trivial k G N) ≅
      Rep.coind.{u, u, u, u} φ (Rep.res φ ((Rep.ihom A).obj (Rep.trivial k G N))) :=
  Rep.mkIso <| Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (ihomIndCoindResHom φ A N) (ihomIndCoindResInv φ A N)
      (LinearMap.ext fun F ↦ Subtype.ext <| funext fun g ↦ LinearMap.ext fun b ↦
        ihomIndCoindResRaw_tmul φ A N F.1 g b)
      (LinearMap.ext fun ψ ↦ Representation.IndV.hom_ext φ (Rep.res φ A).ρ fun g ↦
        LinearMap.ext fun b ↦ ihomIndCoindResRaw_tmul φ A N (ihomIndCoindResHom φ A N ψ).1 g b))
    fun g₀ ↦ LinearMap.ext fun ψ ↦ Subtype.ext <| funext fun g ↦ LinearMap.ext fun b ↦ by
      change ψ (((Rep.res φ A).ρ.ind φ) g₀⁻¹ (Representation.IndV.mk φ (Rep.res φ A).ρ g b)) =
        ψ (Representation.IndV.mk φ (Rep.res φ A).ρ (g * g₀) b)
      rw [Representation.ind_mk, inv_inv]

/-- Forward evaluation of `Rep.ihomIndCoindResIso` on a generator `IndV.mk φ _ g b`. -/
@[simp, grind =] theorem ihomIndCoindResIso_hom_apply_coe
    (ψ : (Rep.ihom (Rep.ind.{u, u, u, u} φ (Rep.res φ A))).obj (Rep.trivial k G N))
    (g : G) (b : A.V) :
    DFunLike.coe (F := A →ₗ[k] N) (((ihomIndCoindResIso φ A N).hom.hom ψ).1 g) b =
      DFunLike.coe (F := Rep.ind.{u, u, u, u} φ (Rep.res φ A) →ₗ[k] N) ψ
        (Representation.IndV.mk φ (Rep.res φ A).ρ g b) := (rfl)

/-- Evaluation of `(ihomIndCoindResIso φ A N).inv` on an induced generator `IndV.mk φ _ g b`. -/
@[grind =] theorem ihomIndCoindResIso_inv_apply_mk
    (F : Rep.coind.{u, u, u, u} φ (Rep.res φ ((Rep.ihom A).obj (Rep.trivial k G N))))
    (g : G) (b : A.V) :
    DFunLike.coe (F := Rep.ind.{u, u, u, u} φ (Rep.res φ A) →ₗ[k] N)
      ((ihomIndCoindResIso φ A N).inv.hom F) (Representation.IndV.mk φ (Rep.res φ A).ρ g b) =
      DFunLike.coe (F := A →ₗ[k] N) (F.1 g) b :=
  ihomIndCoindResRaw_tmul φ A N F.1 g b

/-- Evaluation of `(ihomIndCoindResIso φ A N).inv` on a coinvariant generator
`Coinvariants.mk _ (single g 1 ⊗ₜ b)`. -/
@[simp, grind =] theorem ihomIndCoindResIso_inv_apply_coinvariantsMk
    (F : Rep.coind.{u, u, u, u} φ (Rep.res φ ((Rep.ihom A).obj (Rep.trivial k G N))))
    (g : G) (b : A.V) :
    DFunLike.coe (F := Rep.ind.{u, u, u, u} φ (Rep.res φ A) →ₗ[k] N)
      ((ihomIndCoindResIso φ A N).inv.hom F)
      (Representation.Coinvariants.mk
        (Representation.tprod ((Representation.leftRegular k G).comp φ) (A.ρ.comp φ))
        (MonoidAlgebra.single g 1 ⊗ₜ[k] b)) =
      DFunLike.coe (F := A →ₗ[k] N) (F.1 g) b :=
  ihomIndCoindResRaw_tmul φ A N F.1 g b

end ContragredientIndCoind

section SubgroupDualityIdentities

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G)
  (A : Rep.{u} k G) (N : Type u) [AddCommGroup N] [Module k N]

/-- Under contragredient induction–coinduction duality, evaluation at `1 ∈ G` corresponds to
precomposition with the induction unit `b ↦ ⟦1 ⊗ b⟧`. -/
theorem ihomIndCoindResIso_hom_comp_counit :
    (Rep.resFunctor S.subtype).map (ihomIndCoindResIso S.subtype A N).hom ≫
      (Rep.resCoindAdjunction.{u, u, u, u} k S.subtype).counit.app
        (Rep.res S.subtype ((Rep.ihom A).obj (Rep.trivial k G N))) ≫
      (resIhomTrivialIso S.subtype A N).hom =
      S.subtype.ihomTrivialPrecomp N
        ((Rep.indResAdjunction.{u, u, u, u} k S.subtype).unit.app (Rep.res S.subtype A)) := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun ψ ↦
    LinearMap.ext fun b ↦ ?_
  have hlhs : DFunLike.coe (F := Rep.res S.subtype A →ₗ[k] N)
      ((((Rep.resFunctor S.subtype).map (ihomIndCoindResIso S.subtype A N).hom ≫
        (Rep.resCoindAdjunction.{u, u, u, u} k S.subtype).counit.app _ ≫
        (resIhomTrivialIso S.subtype A N).hom).hom) ψ) b =
      DFunLike.coe (F := A →ₗ[k] N) (((ihomIndCoindResIso S.subtype A N).hom.hom ψ).1 1) b :=
    resIhomTrivialIso_hom_apply S.subtype A N (((ihomIndCoindResIso S.subtype A N).hom.hom ψ).1 1)
      b
  have hrhs := MonoidHom.ihomTrivialPrecomp_hom_apply S.subtype N
    ((Rep.indResAdjunction.{u, u, u, u} k S.subtype).unit.app (Rep.res S.subtype A)) ψ b
  have hunit : ((Rep.indResAdjunction.{u, u, u, u} k S.subtype).unit.app
      (Rep.res S.subtype A)).hom b =
      Representation.IndV.mk S.subtype (Rep.res S.subtype A).ρ 1 b := by
    simp [Rep.indResAdjunction, Rep.indResHomEquiv]
  exact hlhs.trans ((ihomIndCoindResIso_hom_apply_coe S.subtype A N ψ 1 b).trans
    ((congrArg (DFunLike.coe (F := Rep.ind.{u, u, u, u} S.subtype (Rep.res S.subtype A) →ₗ[k] N) ψ)
      hunit.symm).trans hrhs.symm))

/-- For finite-index `S ≤ G`, contragredient duality carries the dual of the restriction–induction
unit `A ⟶ Ind_S^G(Res_S A)` to the trace counit `Coind_S^G(Res_S Homₖ(A, N)) ⟶ Homₖ(A, N)`. -/
theorem ihomIndCoindResIso_inv_comp_pre_unit [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)] :
    (ihomIndCoindResIso S.subtype A N).inv ≫
        (MonoidHom.id G).ihomTrivialPrecomp N ((Rep.resIndAdjunction.{u, u, u} k S).unit.app A) =
      (Rep.coindResAdjunction.{u, u, u} k S).counit.app ((Rep.ihom A).obj (Rep.trivial k G N)) := by
  let unitA : A ⟶ Rep.res (MonoidHom.id G) (Rep.ind.{u, u, u, u} S.subtype (Rep.res S.subtype A)) :=
    (Rep.resIndAdjunction.{u, u, u} k S).unit.app A
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun F ↦
    LinearMap.ext fun (a : A.V) ↦ ?_
  let ψF : Rep.res (MonoidHom.id G)
      ((Rep.ihom (Rep.ind.{u, u, u, u} S.subtype (Rep.res S.subtype A))).obj (Rep.trivial k G N)) :=
    (ihomIndCoindResIso S.subtype A N).inv.hom F
  have hlhs : ihomToLinearMap A N
      (((ihomIndCoindResIso S.subtype A N).inv ≫
        (MonoidHom.id G).ihomTrivialPrecomp N unitA).hom F) a =
      ihomIndCoindResInv S.subtype A N F (unitA.hom a) :=
    MonoidHom.ihomTrivialPrecomp_hom_apply (MonoidHom.id G) N unitA ψF a
  have hunit : unitA.hom a = Rep.coindToInd (Rep.res S.subtype A)
      (((Rep.resCoindAdjunction.{u, u, u, u} k S.subtype).unit.app A).hom a) :=
    LinearMap.congr_fun (Rep.indCoindIso_inv_hom_toLinearMap (Rep.res S.subtype A)) _
  let _ : Fintype (Quotient (QuotientGroup.rightRel S)) :=
    @QuotientGroup.fintypeQuotientRightRel G _ S (@Subgroup.fintypeQuotientOfFiniteIndex G _ S _)
  refine hlhs.trans ?_; rw [hunit, Rep.coindToInd_apply, map_sum]
  refine Eq.trans ?_ (congrArg (fun φ ↦ ihomToLinearMap A N φ a)
    (Subgroup.coindResAdjunction_counit_app_hom_apply S ((Rep.ihom A).obj (Rep.trivial k G N))
      F)).symm
  have hsum : ihomToLinearMap A N
      (∑ q : Quotient (QuotientGroup.rightRel S),
        ((Rep.ihom A).obj (Rep.trivial k G N)).ρ q.out⁻¹ (F.1 q.out)) a =
      ∑ q : Quotient (QuotientGroup.rightRel S),
        ihomToLinearMap A N (((Rep.ihom A).obj (Rep.trivial k G N)).ρ q.out⁻¹ (F.1 q.out)) a := by
    rw [map_sum, LinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun q _ ↦ ?_) hsum.symm
  conv_lhs => rw [← Quotient.out_eq q]
  rw [Quotient.liftOn_mk]
  exact (ihomIndCoindResRaw_tmul S.subtype A N F.1 q.out _).trans
    (congrArg (ihomToLinearMap A N (F.1 q.out)) (congrArg (fun x ↦ A.ρ x a) (inv_inv q.out).symm))

end SubgroupDualityIdentities

/-- Whenever `A : Rep k G` is free over `k`, every term
`((Rep.barResolution k G).complex.coinvariantsTensorObj A).X m` of `(A ⊗ₖ B_•(k, G))_G` is free. -/
theorem free_barCoinvariantsTensorObj_X {k G : Type u} [CommRing k] [Group G]
    (A : Rep.{u} k G) [Module.Free k A.V] (m : ℕ) :
    Module.Free k (((Rep.barResolution k G).complex.coinvariantsTensorObj A).X m) := by
  classical
  exact Module.Free.of_equiv (Rep.coinvariantsTensorFreeLEquiv A (Fin m → G)).symm

end Rep

namespace groupCohomology

section Kronecker

variable {k G : Type u} [CommRing k] [Group G]

/-- **Equivariant Kronecker evaluation map** `κ_{A, N}^n`: evaluates group cohomology classes in
`Hⁿ(G, Homₖ(A, N))` on group homology classes in `Hₙ(G, A)` via the bar resolution `B_•(k, G)`. -/
def kronecker (A : Rep.{u} k G) (N : Type u) [AddCommGroup N] [Module k N] (n : ℕ) :
    groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n →ₗ[k] (groupHomology A n →ₗ[k] N) :=
  let _ : DecidableEq G := Classical.decEq G; let P := Rep.barResolution k G
  (Linear.homCongr k (groupHomologyIso A n P).symm (Iso.refl (ModuleCat.of k N)) ≪≫ₗ
    ModuleCat.homLinearEquiv (S := k)).toLinearMap ∘ₗ
    TauCeti.ChainComplex.kronecker k (P.complex.coinvariantsTensorObj A) (ModuleCat.of k N) n ∘ₗ
    (Rep.groupCohomologyIhomIso A N n P).hom.hom

/-- Explicit chain-level formula for `groupCohomology.kronecker` on the bar resolution. -/
theorem kronecker_def (A : Rep.{u} k G) (N : Type u) [AddCommGroup N] [Module k N] (n : ℕ)
    (α : groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n) (z : groupHomology A n) :
    let _ : DecidableEq G := Classical.decEq G
    kronecker A N n α z =
      TauCeti.ChainComplex.kronecker k ((Rep.barResolution k G).complex.coinvariantsTensorObj A)
        (ModuleCat.of k N) n
        ((Rep.groupCohomologyIhomIso A N n (Rep.barResolution k G)).hom α)
        ((groupHomologyIso A n (Rep.barResolution k G)).hom z) := (rfl)

/-- Transporting the group Kronecker map along the bar-resolution isomorphisms recovers the
chain-complex Kronecker pairing. -/
@[simp, grind =] theorem kronecker_groupCohomologyIhomIso_inv_apply
    (A : Rep.{u} k G)
    (N : Type u) [AddCommGroup N] [Module k N] (n : ℕ)
    (x : (((Rep.barResolution k G).complex.coinvariantsTensorObj A).linearYonedaObj k
      (ModuleCat.of k N)).homology n)
    (y : ((Rep.barResolution k G).complex.coinvariantsTensorObj A).homology n) :
    kronecker A N n ((Rep.groupCohomologyIhomIso A N n (Rep.barResolution k G)).inv x)
        ((groupHomologyIso A n (Rep.barResolution k G)).inv y) =
      TauCeti.ChainComplex.kronecker k ((Rep.barResolution k G).complex.coinvariantsTensorObj A)
        (ModuleCat.of k N) n x y := by
  have hd := kronecker_def A N n ((Rep.groupCohomologyIhomIso A N n (Rep.barResolution k G)).inv x)
    ((groupHomologyIso A n (Rep.barResolution k G)).inv y)
  dsimp only at hd
  rw [hd, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]

/-- **Trivial-coefficient Kronecker evaluation map**: evaluates classes in `Hⁿ(G, N)` on homology
classes in `Hₙ(G, k)`. -/
def trivialKronecker (N : Type u) [AddCommGroup N] [Module k N] (n : ℕ) :
    groupCohomology (Rep.trivial k G N) n →ₗ[k] (groupHomology (Rep.trivial k G k) n →ₗ[k] N) :=
  kronecker (Rep.trivial k G k) N n ∘ₗ
    (groupCohomology.map (MonoidHom.id G) (Rep.ihomTrivialRingIso (G := G) N).inv n).hom

/-- Explicit formula for `groupCohomology.trivialKronecker` via `Rep.ihomTrivialRingIso`. -/
theorem trivialKronecker_def (N : Type u) [AddCommGroup N] [Module k N] (n : ℕ) :
    trivialKronecker (G := G) N n = kronecker (Rep.trivial k G k) N n ∘ₗ
      (groupCohomology.map (MonoidHom.id G) (Rep.ihomTrivialRingIso (G := G) N).inv n).hom := (rfl)

/-- Pointwise evaluation of `groupCohomology.trivialKronecker` via `kronecker` and
`Rep.ihomTrivialRingIso`. -/
@[simp, grind =] theorem trivialKronecker_apply (N : Type u) [AddCommGroup N] [Module k N] (n : ℕ)
    (α : groupCohomology (Rep.trivial k G N) n) (z : groupHomology (Rep.trivial k G k) n) :
    trivialKronecker (G := G) N n α z = kronecker (Rep.trivial k G k) N n
      (groupCohomology.map (MonoidHom.id G) (Rep.ihomTrivialRingIso (G := G) N).inv n α) z := (rfl)

/-- **Covariant functoriality of the Kronecker map in `N`**: pushing `α` forward along
`u : N →ₗ[k] N'` postcomposes `kronecker A N n α` with `u`. -/
theorem kronecker_map_right {N N' : Type u} [AddCommGroup N] [Module k N]
    [AddCommGroup N'] [Module k N'] (A : Rep.{u} k G) (u : N →ₗ[k] N') (n : ℕ)
    (α : groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n) :
    kronecker A N' n (groupCohomology.map (MonoidHom.id G)
      ((Rep.ihom A).map ((Rep.trivialFunctor k G).map (ModuleCat.ofHom u))) n α) =
      u ∘ₗ kronecker A N n α := by
  let _ : DecidableEq G := Classical.decEq G; let P := Rep.barResolution k G; ext z
  have hnat : (Rep.groupCohomologyIhomIso A N' n P).hom
      (groupCohomology.map (MonoidHom.id G)
        ((Rep.ihom A).map ((Rep.trivialFunctor k G).map (ModuleCat.ofHom u))) n α) =
      HomologicalComplex.homologyMap
        ((P.complex.coinvariantsTensorObj A).linearYonedaObjMap k (ModuleCat.ofHom u)) n
        ((Rep.groupCohomologyIhomIso A N n P).hom α) := by
    apply (Rep.groupCohomologyIhomIso A N' n P).toLinearEquiv.symm.injective
    change (Rep.groupCohomologyIhomIso A N' n P).inv _ =
      (Rep.groupCohomologyIhomIso A N' n P).inv _
    rw [Iso.hom_inv_id_apply, ← ModuleCat.comp_apply,
      Rep.groupCohomologyIhomIso_inv_naturality_right, ModuleCat.comp_apply, Iso.hom_inv_id_apply]
  exact (kronecker_def A N' n _ z).trans <|
    (congrArg (fun x ↦ TauCeti.ChainComplex.kronecker k _ (ModuleCat.of k N') n x
      ((groupHomologyIso A n P).hom z)) hnat).trans <|
    (ConcreteCategory.congr_hom
      (TauCeti.ChainComplex.kronecker_coefficient_naturality (ModuleCat.ofHom u) n
        ((Rep.groupCohomologyIhomIso A N n P).hom α))
      ((groupHomologyIso A n P).hom z)).trans (congrArg u (kronecker_def A N n α z).symm)

/-- **Change-of-groups adjointness of the Kronecker pairing**: for `φ : G' →* G` and
`ψ : A' ⟶ Res_φ A`, pullback in cohomology along `(φ, φ.ihomTrivialPrecomp N ψ)` is adjoint to
pushforward in homology along `(φ, ψ)`. -/
theorem kronecker_map_changeOfGroups {G' : Type u} [Group G'] (φ : G' →* G)
    {A' : Rep.{u} k G'} {A : Rep.{u} k G} (ψ : A' ⟶ Rep.res φ A)
    (N : Type u) [AddCommGroup N] [Module k N] (n : ℕ)
    (α : groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n) (z' : groupHomology A' n) :
    kronecker A' N n (groupCohomology.map φ (φ.ihomTrivialPrecomp N ψ) n α) z' =
      kronecker A N n α (groupHomology.map φ ψ n z') := by
  let _ : DecidableEq G := Classical.decEq G; let _ : DecidableEq G' := Classical.decEq G'
  let P' := Rep.barResolution k G'; let P := Rep.barResolution k G
  let β : P'.complex ⟶ ((Rep.resFunctor φ).mapHomologicalComplex _).obj P.complex :=
    TauCeti.Rep.barComplex.resChainMap (k := k) φ
  have hβ : β.f 0 ≫ (Rep.resFunctor φ).map (P.π.f 0) = P'.π.f 0 :=
    TauCeti.Rep.barComplex.resChainMap_f_zero_comp_π (k := k) φ
  have hcoh := ConcreteCategory.congr_hom
    (φ.groupCohomologyIhomIso_hom_naturality ψ N P' P β hβ n) α
  have hhom := ConcreteCategory.congr_hom (φ.groupHomologyIso_hom_naturality ψ P' P β hβ n) z'
  exact (kronecker_def A' N n _ z').trans <|
    (congrArg (fun x ↦ TauCeti.ChainComplex.kronecker k _ (ModuleCat.of k N) n x
      ((groupHomologyIso A' n P').hom z')) hcoh).trans <|
    (ConcreteCategory.congr_hom
      (TauCeti.ChainComplex.kronecker_naturality (φ.coinvariantsTensorChainMap ψ β) n
        ((Rep.groupCohomologyIhomIso A N n P).hom α))
      ((groupHomologyIso A' n P').hom z')).trans <|
    (congrArg (TauCeti.ChainComplex.kronecker k _ (ModuleCat.of k N) n
      ((Rep.groupCohomologyIhomIso A N n P).hom α)) hhom.symm).trans (kronecker_def A N n α _).symm

/-- **Contravariant functoriality of the Kronecker map in `A`**: for `ψ : A' ⟶ A` in `Rep k G`,
precomposing on internal-hom coefficients pulls `kronecker A N n α` back along `ψ_*`. -/
theorem kronecker_map_left {A' A : Rep.{u} k G} (ψ : A' ⟶ A)
    (N : Type u) [AddCommGroup N] [Module k N] (n : ℕ)
    (α : groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n) :
    kronecker A' N n (groupCohomology.map (MonoidHom.id G)
      ((MonoidalClosed.pre ψ).app (Rep.trivial k G N)) n α) =
      kronecker A N n α ∘ₗ (groupHomology.map (MonoidHom.id G) ψ n).hom := by
  ext z'
  have hpre : (MonoidalClosed.pre ψ).app (Rep.trivial k G N) =
      (MonoidHom.id G).ihomTrivialPrecomp N ψ :=
    Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun f ↦ LinearMap.ext
      fun a' ↦ (MonoidHom.ihomTrivialPrecomp_hom_apply (MonoidHom.id G) N ψ f a').symm
  rw [hpre, LinearMap.comp_apply]
  exact kronecker_map_changeOfGroups (MonoidHom.id G) ψ N n α z'

/-- **Subgroup restriction–corestriction adjointness**: for `S ≤ G`, cohomological restriction from
`G` to `S` is Kronecker-adjoint to homological subgroup inclusion `Hₙ(S, Res_S A) ⟶ Hₙ(G, A)`. -/
theorem kronecker_res_eq_cores (S : Subgroup G) (A : Rep.{u} k G)
    (N : Type u) [AddCommGroup N] [Module k N] (n : ℕ)
    (α : groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n)
    (z : groupHomology (Rep.res S.subtype A) n) :
    kronecker (Rep.res S.subtype A) N n
        (groupCohomology.map S.subtype (Rep.resIhomTrivialIso S.subtype A N).hom n α) z =
      kronecker A N n α (groupHomology.map S.subtype (𝟙 (Rep.res S.subtype A)) n z) := by
  rw [Rep.resIhomTrivialIso_hom]
  exact kronecker_map_changeOfGroups S.subtype (𝟙 (Rep.res S.subtype A)) N n α z

end Kronecker

section TransferCorestriction

/-- **Transfer–corestriction adjointness**: for finite-index `S ≤ G`, cohomological corestriction
`cor_S^G : Hⁿ(S, Res_S Homₖ(A, N)) ⟶ Hⁿ(G, Homₖ(A, N))` is Kronecker-adjoint to homological
transfer `tr_S^G : Hₙ(G, A) ⟶ Hₙ(S, Res_S A)`. -/
theorem kronecker_corestriction_eq_transfer {k G : Type u} [CommRing k] [Group G]
    (S : Subgroup G) [S.FiniteIndex] (A : Rep.{u} k G) (N : Type u) [AddCommGroup N] [Module k N]
    (n : ℕ) (ξ : groupCohomology (Rep.res S.subtype ((Rep.ihom A).obj (Rep.trivial k G N))) n)
    (z : groupHomology A n) :
    kronecker A N n
        (TauCeti.groupCohomology.corestriction S ((Rep.ihom A).obj (Rep.trivial k G N)) n ξ) z =
      kronecker (Rep.res S.subtype A) N n
        (groupCohomology.map (MonoidHom.id S) (Rep.resIhomTrivialIso S.subtype A N).hom n ξ)
        (TauCeti.groupHomology.transfer A S n z) := by
  classical
  let M : Rep.{u} k G := (Rep.ihom A).obj (Rep.trivial k G N)
  let e := Rep.ihomIndCoindResIso S.subtype A N
  let unitA : A ⟶ Rep.ind.{u, u, u, u} S.subtype (Rep.res S.subtype A) :=
    (Rep.resIndAdjunction.{u, u, u} k S).unit.app A
  let ξ₁ : groupCohomology (Rep.coind.{u, u, u, u} S.subtype (Rep.res S.subtype M)) n :=
    (groupCohomology.coindIso (Rep.res S.subtype M) n).inv ξ
  let ξ₂ : groupCohomology ((Rep.ihom (Rep.ind.{u, u, u, u} S.subtype (Rep.res S.subtype A))).obj
      (Rep.trivial k G N)) n := groupCohomology.map (MonoidHom.id G) e.inv n ξ₁
  have he : groupCohomology.map (MonoidHom.id G) e.hom n ξ₂ = ξ₁ := by
    have hid := ConcreteCategory.congr_hom (groupCohomology.map_id_comp e.inv e.hom n) ξ₁
    rw [Iso.inv_hom_id] at hid
    exact hid.symm.trans (ConcreteCategory.congr_hom (groupCohomology.map_id n) ξ₁)
  have hξ : (groupCohomology.coindIso (Rep.res S.subtype M) n).hom ξ₁ = ξ :=
    Iso.inv_hom_id_apply _ ξ
  have hcor : TauCeti.groupCohomology.corestriction S M n ξ =
      groupCohomology.map (MonoidHom.id G) ((MonoidHom.id G).ihomTrivialPrecomp N unitA) n ξ₂ := by
    have hm1 := TauCeti.groupCohomology.coindIso_hom_comp_corestriction S M n
    have hm2 := @groupCohomology.map_id_comp k G _ _
      ((Rep.ihom (Rep.ind.{u, u, u, u} S.subtype (Rep.res S.subtype A))).obj (Rep.trivial k G N))
      (Rep.coind.{u, u, u, u} S.subtype (Rep.res S.subtype M)) M e.hom
      ((Rep.coindResAdjunction.{u, u, u} k S).counit.app M) n
    have hp : e.hom ≫ (Rep.coindResAdjunction.{u, u, u} k S).counit.app M =
        (MonoidHom.id G).ihomTrivialPrecomp N unitA :=
      (Iso.eq_inv_comp e).mp (Rep.ihomIndCoindResIso_inv_comp_pre_unit S A N).symm
    rw [hp, ← hm1] at hm2
    have hm := ConcreteCategory.congr_hom hm2 ξ₂
    simp only [ModuleCat.comp_apply, he, hξ] at hm
    exact hm.symm
  let w : groupHomology (Rep.res S.subtype A) n := TauCeti.groupHomology.transfer A S n z
  have htr : groupHomology.map (MonoidHom.id G) unitA n z =
      groupHomology.map S.subtype
        ((Rep.indResAdjunction.{u, u, u, u} k S.subtype).unit.app (Rep.res S.subtype A)) n w :=
    (ConcreteCategory.congr_hom
      (TauCeti.groupHomology.transfer_comp_indIso_inv A S n) z).symm.trans
      (ConcreteCategory.congr_hom (TauCeti.groupHomology.indIso_inv S (Rep.res S.subtype A) n) w)
  have hsh : groupCohomology.map S.subtype
      (S.subtype.ihomTrivialPrecomp N
        ((Rep.indResAdjunction.{u, u, u, u} k S.subtype).unit.app (Rep.res S.subtype A))) n ξ₂ =
      groupCohomology.map (MonoidHom.id S) (Rep.resIhomTrivialIso S.subtype A N).hom n ξ := by
    have hmap : groupCohomology.map S.subtype
        ((Rep.resFunctor S.subtype).map e.hom ≫
          (Rep.resCoindAdjunction.{u, u, u, u} k S.subtype).counit.app (Rep.res S.subtype M) ≫
          (Rep.resIhomTrivialIso S.subtype A N).hom) n =
        groupCohomology.map (MonoidHom.id G) e.hom n ≫
          (groupCohomology.coindIso (Rep.res S.subtype M) n).hom ≫
          groupCohomology.map (MonoidHom.id S) (Rep.resIhomTrivialIso S.subtype A N).hom n := by
      rw [TauCeti.groupCohomology.coindIso_hom, ← map_comp_assoc, ← map_comp]; rfl
    have h1 := congrArg (fun f ↦ groupCohomology.map S.subtype f n ξ₂)
      (Rep.ihomIndCoindResIso_hom_comp_counit S A N).symm
    exact h1.trans <| (ConcreteCategory.congr_hom hmap ξ₂).trans <| by
      simp only [ModuleCat.comp_apply, he, hξ]
  have hk1 := kronecker_map_changeOfGroups (MonoidHom.id G) unitA N n ξ₂ z
  have hk2 := kronecker_map_changeOfGroups S.subtype
    ((Rep.indResAdjunction.{u, u, u, u} k S.subtype).unit.app (Rep.res S.subtype A)) N n ξ₂ w
  exact (congrArg (fun x ↦ kronecker A N n x z) hcor).trans <| hk1.trans <|
    (congrArg (kronecker (Rep.ind.{u, u, u, u} S.subtype (Rep.res S.subtype A)) N n ξ₂)
      htr).trans <| hk2.symm.trans (congrArg (fun x ↦ kronecker (Rep.res S.subtype A) N n x w) hsh)

end TransferCorestriction

section CartanEilenbergDuality

variable {k G : Type u} [CommRing k] [Group G]

/-- **Degree-zero Kronecker isomorphism**: `H⁰(G, Homₖ(A, N)) ≃ₗ[k] (H₀(G, A) →ₗ[k] N)` for every
commutative ring `k`, representation `A : Rep k G`, and `k`-module `N`. -/
def kroneckerZeroLinearEquiv (A : Rep.{u} k G) (N : Type u) [AddCommGroup N] [Module k N] :
    groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) 0 ≃ₗ[k] (groupHomology A 0 →ₗ[k] N) :=
  let _ : DecidableEq G := Classical.decEq G
  LinearEquiv.ofBijective (kronecker A N 0) <|
    ((Linear.homCongr k (groupHomologyIso A 0 (Rep.barResolution k G)).symm (Iso.refl _) ≪≫ₗ
      ModuleCat.homLinearEquiv (S := k)).bijective.comp
        (TauCeti.ChainComplex.kronecker_bijective_of_isIso 0)).comp
        (Rep.groupCohomologyIhomIso A N 0 (Rep.barResolution k G)).toLinearEquiv.bijective

/-- Forward action of `kroneckerZeroLinearEquiv` coincides with `kronecker A N 0`. -/
@[simp, grind =] theorem kroneckerZeroLinearEquiv_apply (A : Rep.{u} k G) (N : Type u)
    [AddCommGroup N] [Module k N]
    (α : groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) 0) :
    kroneckerZeroLinearEquiv A N α = kronecker A N 0 α := (rfl)

/-- Applying `kronecker A N 0` to `(kroneckerZeroLinearEquiv A N).symm f` recovers `f`. -/
@[simp, grind =] theorem kronecker_kroneckerZeroLinearEquiv_symm (A : Rep.{u} k G) (N : Type u)
    [AddCommGroup N] [Module k N] (f : groupHomology A 0 →ₗ[k] N) :
    kronecker A N 0 ((kroneckerZeroLinearEquiv A N).symm f) = f :=
  (kroneckerZeroLinearEquiv A N).apply_symm_apply f

/-- **Cartan–Eilenberg homology–cohomology duality for injective targets**: when `ModuleCat.of k N`
is injective, `kronecker A N n` is a `k`-linear isomorphism for all `A : Rep k G` and `n : ℕ`. -/
def kroneckerLinearEquivOfInjective (A : Rep.{u} k G) (N : Type u)
    [AddCommGroup N] [Module k N] [Injective (ModuleCat.of k N)] (n : ℕ) :
    groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n ≃ₗ[k] (groupHomology A n →ₗ[k] N) :=
  let _ : DecidableEq G := Classical.decEq G
  LinearEquiv.ofBijective (kronecker A N n) <|
    ((Linear.homCongr k (groupHomologyIso A n (Rep.barResolution k G)).symm (Iso.refl _) ≪≫ₗ
      ModuleCat.homLinearEquiv (S := k)).bijective.comp
        (TauCeti.ChainComplex.kronecker_bijective n)).comp
        (Rep.groupCohomologyIhomIso A N n (Rep.barResolution k G)).toLinearEquiv.bijective

/-- Forward action of `kroneckerLinearEquivOfInjective` coincides with `kronecker A N n`. -/
@[simp, grind =] theorem kroneckerLinearEquivOfInjective_apply (A : Rep.{u} k G) (N : Type u)
    [AddCommGroup N] [Module k N] [Injective (ModuleCat.of k N)] (n : ℕ)
    (α : groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n) :
    kroneckerLinearEquivOfInjective A N n α = kronecker A N n α := (rfl)

/-- Applying `kronecker A N n` to `(kroneckerLinearEquivOfInjective A N n).symm f` recovers `f`.
-/
@[simp, grind =]
theorem kronecker_kroneckerLinearEquivOfInjective_symm (A : Rep.{u} k G) (N : Type u)
    [AddCommGroup N] [Module k N] [Injective (ModuleCat.of k N)] (n : ℕ)
    (f : groupHomology A n →ₗ[k] N) :
    kronecker A N n ((kroneckerLinearEquivOfInjective A N n).symm f) = f :=
  (kroneckerLinearEquivOfInjective A N n).apply_symm_apply f

end CartanEilenbergDuality

section FieldAndDivisibleDuality

/-- **Homology–cohomology duality over a field**: for any field `K`, representation `A : Rep K G`,
and `K`-vector space `N`, `kronecker A N n` is a `K`-linear isomorphism in every degree `n : ℕ`. -/
def kroneckerLinearEquivOfField {K G : Type u} [Field K] [Group G]
    (A : Rep.{u} K G) (N : Type u) [AddCommGroup N] [Module K N] (n : ℕ) :
    groupCohomology ((Rep.ihom A).obj (Rep.trivial K G N)) n ≃ₗ[K] (groupHomology A n →ₗ[K] N) :=
  let _ : Injective (ModuleCat.of K N) := Module.injective_object_of_injective_module K N
  kroneckerLinearEquivOfInjective A N n

/-- Forward action of `kroneckerLinearEquivOfField` coincides with `kronecker A N n`. -/
@[simp, grind =] theorem kroneckerLinearEquivOfField_apply {K G : Type u} [Field K] [Group G]
    (A : Rep.{u} K G) (N : Type u) [AddCommGroup N] [Module K N] (n : ℕ)
    (α : groupCohomology ((Rep.ihom A).obj (Rep.trivial K G N)) n) :
    kroneckerLinearEquivOfField A N n α = kronecker A N n α := (rfl)

/-- Applying `kronecker A N n` to `(kroneckerLinearEquivOfField A N n).symm f` recovers `f`. -/
@[simp, grind =]
theorem kronecker_kroneckerLinearEquivOfField_symm {K G : Type u} [Field K] [Group G]
    (A : Rep.{u} K G) (N : Type u) [AddCommGroup N] [Module K N] (n : ℕ)
    (f : groupHomology A n →ₗ[K] N) :
    kronecker A N n ((kroneckerLinearEquivOfField A N n).symm f) = f :=
  (kroneckerLinearEquivOfField A N n).apply_symm_apply f

/-- **Cartan–Eilenberg duality for divisible abelian groups**: for `A : Rep ℤ G` and divisible `N`,
Baer's criterion gives `Hⁿ(G, Hom_ℤ(A, N)) ≃ₗ[ℤ] (Hₙ(G, A) →ₗ[ℤ] N)` in every degree `n : ℕ`. -/
def kroneckerLinearEquivOfDivisible {G : Type} [Group G]
    (A : Rep.{0} ℤ G) (N : Type) [AddCommGroup N] [DivisibleBy N ℤ] (n : ℕ) :
    groupCohomology ((Rep.ihom A).obj (Rep.trivial ℤ G N)) n ≃ₗ[ℤ] (groupHomology A n →ₗ[ℤ] N) :=
  let _ : Module.Injective ℤ N := (Module.Baer.of_divisible N).injective
  let _ : Injective (ModuleCat.of ℤ N) := Module.injective_object_of_injective_module ℤ N
  kroneckerLinearEquivOfInjective A N n

/-- Forward action of `kroneckerLinearEquivOfDivisible` coincides with `kronecker A N n`. -/
@[simp, grind =] theorem kroneckerLinearEquivOfDivisible_apply {G : Type} [Group G]
    (A : Rep.{0} ℤ G) (N : Type) [AddCommGroup N] [DivisibleBy N ℤ] (n : ℕ)
    (α : groupCohomology ((Rep.ihom A).obj (Rep.trivial ℤ G N)) n) :
    kroneckerLinearEquivOfDivisible A N n α = kronecker A N n α := (rfl)

/-- **Pontryagin homology–cohomology duality**: taking `k = ℤ` and `N = AddCircle (1 : ℚ)`
(`ℚ/ℤ`), the Kronecker map induces `Hⁿ(G, Hom_ℤ(A, ℚ/ℤ)) ≃+ (Hₙ(G, A) →+ ℚ/ℤ)` for all `A`, `n`. -/
def pontryaginKroneckerAddEquiv {G : Type} [Group G] (A : Rep.{0} ℤ G) (n : ℕ) :
    groupCohomology ((Rep.ihom A).obj (Rep.trivial ℤ G (AddCircle (1 : ℚ)))) n ≃+
      (groupHomology A n →+ AddCircle (1 : ℚ)) :=
  (kroneckerLinearEquivOfDivisible A (AddCircle (1 : ℚ)) n).toAddEquiv.trans
    { toFun f := f.toAddMonoidHom
      invFun g :=
        { toFun := g, map_add' := g.map_add',
          map_smul' m x := by
            let M := groupHomology A n; rw [RingHom.id_apply]
            induction m using Int.induction_on with
            | zero =>
              have h0 : @HSMul.hSMul ℤ M M (@instHSMul ℤ M M.isModule.toSMul) 0 x = 0 :=
                add_left_cancel (((@add_smul ℤ M _ _ M.isModule 0 0 x).symm.trans
                  (congrArg (fun r : ℤ ↦ @HSMul.hSMul ℤ M M
                    (@instHSMul ℤ M M.isModule.toSMul) r x) (zero_add 0))).trans (add_zero _).symm)
              rw [h0, map_zero, zero_zsmul]
            | succ k ih =>
              rw [@add_smul ℤ M _ _ M.isModule k 1 x, @one_smul ℤ M _ M.isModule.toMulAction x,
                map_add, ih, add_zsmul, one_zsmul]
            | pred k ih =>
              rw [@sub_smul ℤ M _ _ M.isModule (-k) 1 x, @one_smul ℤ M _ M.isModule.toMulAction x,
                map_sub, ih, sub_zsmul, one_zsmul, sub_eq_add_neg] }
      left_inv f := LinearMap.ext fun _ ↦ rfl, right_inv g := AddMonoidHom.ext fun _ ↦ rfl,
      map_add' _ _ := rfl }

/-- Pointwise evaluation of `pontryaginKroneckerAddEquiv` coincides with `kronecker`. -/
@[simp, grind =]
theorem pontryaginKroneckerAddEquiv_apply {G : Type} [Group G] (A : Rep.{0} ℤ G) (n : ℕ)
    (α : groupCohomology ((Rep.ihom A).obj (Rep.trivial ℤ G (AddCircle (1 : ℚ)))) n)
    (z : groupHomology A n) :
    pontryaginKroneckerAddEquiv A n α z = kronecker A (AddCircle (1 : ℚ)) n α z := (rfl)

/-- Applying `kronecker` to `(pontryaginKroneckerAddEquiv A n).symm g` recovers `g`. -/
@[simp, grind =]
theorem kronecker_pontryaginKroneckerAddEquiv_symm {G : Type} [Group G] (A : Rep.{0} ℤ G) (n : ℕ)
    (g : groupHomology A n →+ AddCircle (1 : ℚ)) (z : groupHomology A n) :
    kronecker A (AddCircle (1 : ℚ)) n ((pontryaginKroneckerAddEquiv A n).symm g) z = g z :=
  (pontryaginKroneckerAddEquiv_apply A n _ z).symm.trans
    (DFunLike.congr_fun ((pontryaginKroneckerAddEquiv A n).apply_symm_apply g) z)

end FieldAndDivisibleDuality

section PIDUniversalCoefficients

private def leftDerivedExtOneLinearEquiv {k : Type u} [CommRing k] (X Y : ModuleCat.{u} k) :
    ((_root_.Ext k (ModuleCat.{u} k) 1).obj (Opposite.op X)).obj Y ≃ₗ[k]
      CategoryTheory.Abelian.Ext X Y 1 := by
  let P := projectiveResolution X
  let K := P.complex.linearYonedaObj k Y
  let toExtCycles : K.cycles 1 →ₗ[k] CategoryTheory.Abelian.Ext X Y 1 :=
    { toFun φ := P.extMk (K.iCycles 1 φ) 2 rfl
        (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles 1 2 φ)
      map_add' φ ψ := by
        rw [P.add_extMk (K.iCycles 1 φ) (K.iCycles 1 ψ) 2 rfl
          (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles 1 2 φ)
          (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles 1 2 ψ)]
        congr 1; exact map_add (K.iCycles 1).hom φ ψ
      map_smul' r φ := by
        dsimp; rw [P.smul_extMk r (K.iCycles 1 φ) 2 rfl
          (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles 1 2 φ)]
        congr 1; exact map_smul (K.iCycles 1).hom r φ }
  have hzero : K.toCycles 0 1 ≫ ModuleCat.ofHom toExtCycles = 0 := ModuleCat.hom_ext <|
    LinearMap.ext fun g ↦
    (P.extMk_eq_zero_iff (K.iCycles 1 (K.toCycles 0 1 g)) 2 rfl
      (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles 1 2 (K.toCycles 0 1 g)) 0 rfl).2
      ⟨g, (TauCeti.ChainComplex.linearYonedaObj_iCycles_toCycles_apply 0 1 g).symm⟩
  let hprev : (ComplexShape.up ℕ).prev 1 = 0 := CochainComplex.prev_nat_succ 0
  let hnext : (ComplexShape.up ℕ).next 1 = 2 := CochainComplex.next ℕ 1
  let cdesc := CokernelCofork.IsColimit.desc' (K.homologyIsCokernel 0 1 hprev)
    (ModuleCat.ofHom toExtCycles) hzero
  have hbij : Function.Bijective cdesc.1.hom := by
    refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦ ?_), fun α ↦ ?_⟩
    · obtain ⟨φ, rfl⟩ := K.moduleCat_homologyπ_surjective 1 x
      obtain ⟨g, hg⟩ := (P.extMk_eq_zero_iff (K.iCycles 1 φ) 2 rfl
        (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles 1 2 φ) 0 rfl).1
        ((ConcreteCategory.congr_hom cdesc.2 φ).symm.trans hx)
      rw [← K.moduleCat_iCycles_injective 1
        ((TauCeti.ChainComplex.linearYonedaObj_iCycles_toCycles_apply 0 1 g).trans hg)]
      exact TauCeti.ChainComplex.linearYonedaObj_homologyπ_toCycles_apply 0 1 g
    · obtain ⟨f, hf, rfl⟩ := P.extMk_surjective α 2 rfl
      let φ : K.cycles 1 := K.moduleCatCyclesMk f 2 hnext hf
      refine ⟨K.homologyπ 1 φ, (ConcreteCategory.congr_hom cdesc.2 φ).trans ?_⟩
      have hExt (g₁ g₂ : P.complex.X 1 ⟶ Y) (hg₁ : P.complex.d 2 1 ≫ g₁ = 0)
          (hg₂ : P.complex.d 2 1 ≫ g₂ = 0) (h : g₁ = g₂) :
          P.extMk g₁ 2 rfl hg₁ = P.extMk g₂ 2 rfl hg₂ := by subst h; rfl
      exact hExt (K.iCycles 1 φ) f
        (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles 1 2 φ) hf
        (K.iCycles_moduleCatCyclesMk 1 f 2 hnext hf)
  exact (P.isoExt 1 Y).toLinearEquiv.trans (LinearEquiv.ofBijective cdesc.1.hom hbij)

variable {k G : Type u} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k] [Group G]
  (A : Rep.{u} k G) [Module.Free k A.V] (N : Type u) [AddCommGroup N] [Module k N]

private theorem projective_cycles_barCoinvariants (m : ℕ) :
    Projective (((Rep.barResolution k G).complex.coinvariantsTensorObj A).cycles m) := by
  let X := (Rep.barResolution k G).complex.coinvariantsTensorObj A
  have := Rep.free_barCoinvariantsTensorObj_X A m
  have : Module.Projective k (X.X m) := Module.Projective.of_free
  have : Module.Free k (X.cycles m) := inferInstance
  have : Module.Projective k (X.cycles m) := Module.Projective.of_free
  exact ModuleCat.projective_of_categoryTheory_projective _

private theorem isSplitMono_iCycles_barCoinvariants (m : ℕ) :
    IsSplitMono (((Rep.barResolution k G).complex.coinvariantsTensorObj A).iCycles m) := by
  let j := (ComplexShape.down ℕ).next m
  have : Module.Free k (((Rep.barResolution k G).complex.coinvariantsTensorObj A).X j) :=
    Rep.free_barCoinvariantsTensorObj_X A j
  have : Module.Projective k (((Rep.barResolution k G).complex.coinvariantsTensorObj A).X j) :=
    Module.Projective.of_free
  exact inferInstance

/-- **The `Ext¹` connecting map of the PID universal coefficient theorem**: embeds
`Ext¹_k(Hₙ(G, A), N)` into `Hⁿ⁺¹(G, Homₖ(A, N))` when `k` is a PID and `A` is `k`-free. -/
def uctExtToCohomology (n : ℕ) :
    ((_root_.Ext k (ModuleCat.{u} k) 1).obj (Opposite.op (groupHomology A n))).obj
        (ModuleCat.of k N) →ₗ[k]
      groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) (n + 1) :=
  let _ : DecidableEq G := Classical.decEq G; let P := Rep.barResolution k G
  let X := P.complex.coinvariantsTensorObj A
  let _ := projective_cycles_barCoinvariants A n; let _ := isSplitMono_iCycles_barCoinvariants A n
  (Rep.groupCohomologyIhomIso A N (n + 1) P).inv.hom ∘ₗ
    TauCeti.ChainComplex.extToHomology k X (ModuleCat.of k N) (n + 1) n ∘ₗ
    (TauCeti.extLinearEquivOfIso k (groupHomologyIso A n P)
      (Iso.refl (ModuleCat.of k N)) 1).toLinearMap ∘ₗ
    (leftDerivedExtOneLinearEquiv (groupHomology A n) (ModuleCat.of k N)).toLinearMap

/-- **Injectivity of `uctExtToCohomology`** over a principal ideal domain `k`. -/
theorem uctExtToCohomology_injective (n : ℕ) : Function.Injective (uctExtToCohomology A N n) := by
  let _ : DecidableEq G := Classical.decEq G; let P := Rep.barResolution k G
  let X := P.complex.coinvariantsTensorObj A
  let _ := projective_cycles_barCoinvariants A n; let _ := isSplitMono_iCycles_barCoinvariants A n
  intro x y hxy
  exact (leftDerivedExtOneLinearEquiv (groupHomology A n) (ModuleCat.of k N)).injective <|
    (TauCeti.extLinearEquivOfIso k (groupHomologyIso A n P)
      (Iso.refl (ModuleCat.of k N)) 1).injective <|
    TauCeti.ChainComplex.extToHomology_injective (k := k) (X := X) (Y := ModuleCat.of k N) rfl <|
    (Rep.groupCohomologyIhomIso A N (n + 1) P).toLinearEquiv.symm.injective hxy

/-- **`k`-linear right-inverse section of the Kronecker map over a PID**, induced by splitting the
cycle inclusion `Zₙ((A ⊗ₖ B_•)_G) ↪ (A ⊗ₖ Bₙ)_G`. -/
def uctKroneckerSection (n : ℕ) :
    (groupHomology A n →ₗ[k] N) →ₗ[k] groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n :=
  let _ : DecidableEq G := Classical.decEq G; let P := Rep.barResolution k G
  let X := P.complex.coinvariantsTensorObj A; let _ := isSplitMono_iCycles_barCoinvariants A n
  (Rep.groupCohomologyIhomIso A N n P).inv.hom ∘ₗ
    TauCeti.ChainComplex.kroneckerSection k X (ModuleCat.of k N) n ∘ₗ
    (Linear.homCongr k (groupHomologyIso A n P).symm (Iso.refl (ModuleCat.of k N)) ≪≫ₗ
      ModuleCat.homLinearEquiv (S := k)).symm.toLinearMap

/-- `uctKroneckerSection A N n` is a right inverse of `kronecker A N n`. -/
@[simp, grind =] theorem kronecker_uctKroneckerSection (n : ℕ) (g : groupHomology A n →ₗ[k] N) :
    kronecker A N n (uctKroneckerSection A N n g) = g := by
  let _ : DecidableEq G := Classical.decEq G; let P := Rep.barResolution k G
  let X := P.complex.coinvariantsTensorObj A; let _ := isSplitMono_iCycles_barCoinvariants A n
  let eHom := Linear.homCongr k (groupHomologyIso A n P).symm (Iso.refl (ModuleCat.of k N)) ≪≫ₗ
    ModuleCat.homLinearEquiv (S := k)
  change eHom (TauCeti.ChainComplex.kronecker k X (ModuleCat.of k N) n
    ((Rep.groupCohomologyIhomIso A N n P).hom ((Rep.groupCohomologyIhomIso A N n P).inv
      (TauCeti.ChainComplex.kroneckerSection k X (ModuleCat.of k N) n (eHom.symm g))))) = g
  rw [Iso.inv_hom_id_apply, TauCeti.ChainComplex.kronecker_kroneckerSection,
    LinearEquiv.apply_symm_apply]

/-- **Surjectivity of the Kronecker map over a PID** when `A` is free over `k`. -/
theorem kronecker_surjective_of_pid (n : ℕ) : Function.Surjective (kronecker A N n) :=
  fun g ↦ ⟨uctKroneckerSection A N n g, kronecker_uctKroneckerSection A N n g⟩

/-- **Exactness in the middle of the PID universal coefficient sequence**. -/
theorem exact_uctExtToCohomology_kronecker (n : ℕ) :
    Function.Exact (uctExtToCohomology A N n) (kronecker A N (n + 1)) := by
  let _ : DecidableEq G := Classical.decEq G; let P := Rep.barResolution k G
  let X := P.complex.coinvariantsTensorObj A
  let _ := projective_cycles_barCoinvariants A n; let _ := isSplitMono_iCycles_barCoinvariants A n
  let eExt := (leftDerivedExtOneLinearEquiv (groupHomology A n) (ModuleCat.of k N)).trans
    (TauCeti.extLinearEquivOfIso k (groupHomologyIso A n P) (Iso.refl (ModuleCat.of k N)) 1)
  let eCoh := (Rep.groupCohomologyIhomIso A N (n + 1) P).toLinearEquiv
  let eHom := Linear.homCongr k (groupHomologyIso A (n + 1) P).symm
    (Iso.refl (ModuleCat.of k N)) ≪≫ₗ ModuleCat.homLinearEquiv (S := k)
  have hex := TauCeti.ChainComplex.exact_extToHomology_kronecker (k := k) (X := X)
    (Y := ModuleCat.of k N) (j := n) (i := n + 1) rfl
  refine fun y ↦ ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ ?_⟩
  · obtain ⟨e, he⟩ := (hex (eCoh y)).mp (eHom.map_eq_zero_iff.mp hy)
    refine ⟨eExt.symm e, ?_⟩
    change eCoh.symm (TauCeti.ChainComplex.extToHomology k X (ModuleCat.of k N) (n + 1) n
      (eExt (eExt.symm e))) = y
    rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.symm_apply_apply]
  · change eHom (TauCeti.ChainComplex.kronecker k X (ModuleCat.of k N) (n + 1)
      (eCoh (eCoh.symm (TauCeti.ChainComplex.extToHomology k X (ModuleCat.of k N) (n + 1) n
        (eExt x))))) = 0
    rw [LinearEquiv.apply_symm_apply, hex.apply_apply_eq_zero, map_zero]

/-- **The universal coefficient short complex**
`Ext¹_k(Hₙ(G, A), N) ⟶ Hⁿ⁺¹(G, Homₖ(A, N)) ⟶ Homₖ(Hₙ₊₁(G, A), N)` in `ModuleCat k`. -/
abbrev uctShortComplex (n : ℕ) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (ModuleCat.ofHom (uctExtToCohomology A N n))
    (ModuleCat.ofHom (kronecker A N (n + 1)))
    (ModuleCat.hom_ext <| LinearMap.ext
      (exact_uctExtToCohomology_kronecker A N n).apply_apply_eq_zero)

/-- **Universal coefficient short exact sequence over a PID**: `uctShortComplex A N n` is short
exact in `ModuleCat k`. -/
theorem uctShortComplex_shortExact (n : ℕ) : (uctShortComplex A N n).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (exact_uctExtToCohomology_kronecker A N n)
    (uctExtToCohomology_injective A N n) (kronecker_surjective_of_pid A N (n + 1))

/-- **`k`-linear splitting of the universal coefficient short exact sequence** in `ModuleCat k`. -/
def uctShortComplexSplitting (n : ℕ) : (uctShortComplex A N n).Splitting :=
  ShortComplex.Splitting.ofExactOfSection _ (uctShortComplex_shortExact A N n).exact
    (ModuleCat.ofHom (uctKroneckerSection A N (n + 1)))
    (ModuleCat.hom_ext <| LinearMap.ext (kronecker_uctKroneckerSection A N (n + 1)))
    (uctShortComplex_shortExact A N n).mono_f

/-- Section morphism of `uctShortComplexSplitting A N n` is `uctKroneckerSection A N (n + 1)`. -/
@[simp, grind =] theorem uctShortComplexSplitting_s (n : ℕ) :
    (uctShortComplexSplitting A N n).s = ModuleCat.ofHom (uctKroneckerSection A N (n + 1)) := (rfl)

/-- **PID universal coefficient isomorphism above a projective homology group**: if `Hₙ(G, A)` is
projective in `ModuleCat k`, then `kronecker A N (n + 1)` is a `k`-linear isomorphism. -/
def kroneckerLinearEquivSuccOfProjective (n : ℕ) [Projective (groupHomology A n)] :
    groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) (n + 1) ≃ₗ[k]
      (groupHomology A (n + 1) →ₗ[k] N) := by
  refine LinearEquiv.ofBijective (kronecker A N (n + 1))
    ⟨?_, kronecker_surjective_of_pid A N (n + 1)⟩
  have : Subsingleton ((((_root_.Ext k (ModuleCat.{u} k) 1).obj
      (Opposite.op (groupHomology A n))).obj (ModuleCat.of k N))) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_Ext_succ_of_projective (groupHomology A n) (ModuleCat.of k N) 0)
  rw [← LinearMap.ker_eq_bot,
    (exact_uctExtToCohomology_kronecker A N n).linearMap_ker_eq, LinearMap.range_eq_bot]
  exact LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

/-- Forward action of `kroneckerLinearEquivSuccOfProjective` coincides with `kronecker`. -/
@[simp, grind =]
theorem kroneckerLinearEquivSuccOfProjective_apply (n : ℕ) [Projective (groupHomology A n)]
    (α : groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) (n + 1)) :
    kroneckerLinearEquivSuccOfProjective A N n α = kronecker A N (n + 1) α := (rfl)

end PIDUniversalCoefficients

section TrivialPIDUniversalCoefficients

variable {k G : Type u} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k] [Group G]
  (N : Type u) [AddCommGroup N] [Module k N]

private def mapTrivialIhomIso (m : ℕ) :
    groupCohomology ((Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N)) m ≅
      groupCohomology (Rep.trivial k G N) m where
  hom := groupCohomology.map (MonoidHom.id G) (Rep.ihomTrivialRingIso (k := k) (G := G) N).hom m
  inv := groupCohomology.map (MonoidHom.id G) (Rep.ihomTrivialRingIso (k := k) (G := G) N).inv m
  hom_inv_id := (map_id_comp _ _ m).symm.trans <| by rw [Iso.hom_inv_id]; exact map_id m
  inv_hom_id := (map_id_comp _ _ m).symm.trans <| by rw [Iso.inv_hom_id]; exact map_id m

/-- Extension map `Ext¹_k(Hₙ(G, k), N) →ₗ[k] Hⁿ⁺¹(G, N)` for trivial coefficients over a PID. -/
def trivialUctExtToCohomology (n : ℕ) :
    ((_root_.Ext k (ModuleCat.{u} k) 1).obj
        (Opposite.op (groupHomology (Rep.trivial k G k) n))).obj (ModuleCat.of k N) →ₗ[k]
      groupCohomology (Rep.trivial k G N) (n + 1) :=
  (mapTrivialIhomIso (k := k) (G := G) N (n + 1)).hom.hom ∘ₗ
    uctExtToCohomology (Rep.trivial k G k) N n

/-- Right-inverse section `(Hₙ(G, k) →ₗ[k] N) →ₗ[k] Hⁿ(G, N)` of `trivialKronecker` over a PID. -/
def trivialUctKroneckerSection (n : ℕ) :
    (groupHomology (Rep.trivial k G k) n →ₗ[k] N) →ₗ[k] groupCohomology (Rep.trivial k G N) n :=
  (mapTrivialIhomIso (k := k) (G := G) N n).hom.hom ∘ₗ uctKroneckerSection (Rep.trivial k G k) N n

/-- `trivialUctKroneckerSection N n` is a right inverse of `trivialKronecker N n`. -/
@[simp, grind =] theorem trivialKronecker_trivialUctKroneckerSection (n : ℕ)
    (g : groupHomology (Rep.trivial k G k) n →ₗ[k] N) :
    trivialKronecker (k := k) (G := G) N n (trivialUctKroneckerSection (k := k) (G := G) N n g) =
      g := by
  let eIso := mapTrivialIhomIso (k := k) (G := G) N n
  change kronecker (Rep.trivial k G k) N n
    (eIso.inv (eIso.hom (uctKroneckerSection (Rep.trivial k G k) N n g))) = g
  rw [Iso.hom_inv_id_apply, kronecker_uctKroneckerSection]

/-- Injectivity of `trivialUctExtToCohomology` over a principal ideal domain `k`. -/
theorem trivialUctExtToCohomology_injective (n : ℕ) :
    Function.Injective (trivialUctExtToCohomology (k := k) (G := G) N n) :=
  (mapTrivialIhomIso (k := k) (G := G) N (n + 1)).toLinearEquiv.injective.comp
    (uctExtToCohomology_injective (Rep.trivial k G k) N n)

/-- Exactness in the middle of the trivial-coefficient PID universal coefficient sequence. -/
theorem exact_trivialUctExtToCohomology_trivialKronecker (n : ℕ) :
    Function.Exact (trivialUctExtToCohomology (k := k) (G := G) N n)
      (trivialKronecker (k := k) (G := G) N (n + 1)) := by
  let eIso := mapTrivialIhomIso (k := k) (G := G) N (n + 1)
  have hex := exact_uctExtToCohomology_kronecker (Rep.trivial k G k) N n
  refine fun y ↦ ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ ?_⟩
  · obtain ⟨x, hx⟩ := (hex (eIso.inv y)).mp hy
    exact ⟨x, by change eIso.hom _ = y; rw [hx, Iso.inv_hom_id_apply]⟩
  · change kronecker (Rep.trivial k G k) N (n + 1) (eIso.inv (eIso.hom _)) = 0
    rw [Iso.hom_inv_id_apply]; exact hex.apply_apply_eq_zero x

/-- **Trivial-coefficient universal coefficient short complex**
`Ext¹_k(Hₙ(G, k), N) ⟶ Hⁿ⁺¹(G, N) ⟶ Homₖ(Hₙ₊₁(G, k), N)` in `ModuleCat k`. -/
abbrev trivialUctShortComplex (n : ℕ) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (ModuleCat.ofHom (trivialUctExtToCohomology (k := k) (G := G) N n))
    (ModuleCat.ofHom (trivialKronecker (k := k) (G := G) N (n + 1)))
    (ModuleCat.hom_ext <| LinearMap.ext
      (exact_trivialUctExtToCohomology_trivialKronecker (k := k) (G := G) N n).apply_apply_eq_zero)

/-- Short exactness of `trivialUctShortComplex` over a PID. -/
theorem trivialUctShortComplex_shortExact (n : ℕ) :
    (trivialUctShortComplex (k := k) (G := G) N n).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (exact_trivialUctExtToCohomology_trivialKronecker N n)
    (trivialUctExtToCohomology_injective N n)
    fun g ↦ ⟨trivialUctKroneckerSection N (n + 1) g,
      trivialKronecker_trivialUctKroneckerSection N (n + 1) g⟩

/-- `k`-linear splitting of the trivial-coefficient universal coefficient short exact sequence
`0 → Ext¹_k(Hₙ(G, k), N) → Hⁿ⁺¹(G, N) → Homₖ(Hₙ₊₁(G, k), N) → 0`. -/
def trivialUctShortComplexSplitting (n : ℕ) :
    (trivialUctShortComplex (k := k) (G := G) N n).Splitting :=
  ShortComplex.Splitting.ofExactOfSection _ (trivialUctShortComplex_shortExact N n).exact
    (ModuleCat.ofHom (trivialUctKroneckerSection N (n + 1)))
    (ModuleCat.hom_ext <| LinearMap.ext (trivialKronecker_trivialUctKroneckerSection N (n + 1)))
    (trivialUctShortComplex_shortExact N n).mono_f

/-- Section morphism of `trivialUctShortComplexSplitting N n` is
`trivialUctKroneckerSection N (n + 1)`. -/
@[simp, grind =] theorem trivialUctShortComplexSplitting_s (n : ℕ) :
    (trivialUctShortComplexSplitting (k := k) (G := G) N n).s =
      ModuleCat.ofHom (trivialUctKroneckerSection (k := k) (G := G) N (n + 1)) := (rfl)

end TrivialPIDUniversalCoefficients

section CyclicTwoSharpnessWitness

/-- On `G = Multiplicative (ZMod 2)` with trivial integral coefficients, `H₂(C₂, ℤ) = 0`. -/
theorem subsingleton_groupHomology_two_c2_int :
    Subsingleton (groupHomology (Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ) 2) :=
  Rep.FiniteCyclicGroup.subsingleton_groupHomology_trivial_int_of_even 2 even_two

/-- On `G = Multiplicative (ZMod 2)`, `H²(C₂, Hom_ℤ(ℤ, ℤ))` is nontrivial (`≅ ℤ/2ℤ`). -/
theorem nontrivial_groupCohomology_ihom_two_c2_int :
    Nontrivial (groupCohomology ((Rep.ihom (Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ)).obj
      (Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ)) 2) := by
  let A₀ := Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg : ∀ x, x ∈ Subgroup.zpowers g := fun x ↦
    ⟨(Multiplicative.toAdd x).val, by
      change Multiplicative.ofAdd ((Multiplicative.toAdd x).val • (1 : ZMod 2)) = x; simp⟩
  let x₁ : LinearMap.ker (Rep.applyAsHom A₀ g - 𝟙 A₀).hom.toLinearMap :=
    ⟨1, by simp [A₀, Rep.applyAsHom, Rep.sub_hom]⟩
  have hne : Rep.FiniteCyclicGroup.groupCohomologyπEven A₀ g hg 2 even_two x₁ ≠ 0 := fun h0 ↦ by
    obtain ⟨y, hy⟩ := (Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff A₀ g hg 2 even_two
      x₁).mp h0
    have hc : (Finset.univ : Finset (Multiplicative (ZMod 2))).card = 2 := by decide
    have hn : (A₀.ρ.norm y : ℤ) = (2 : ℕ) • y := by simp [A₀, Representation.norm, hc]
    have hy0 : (2 : ℤ) * y = 1 := by
      have h1 : (A₀.ρ.norm y : ℤ) = 1 := hy; rwa [hn, nsmul_eq_mul] at h1
    omega
  let eIso := mapTrivialIhomIso (k := ℤ) (G := Multiplicative (ZMod 2)) ℤ 2
  exact ⟨eIso.inv (Rep.FiniteCyclicGroup.groupCohomologyπEven A₀ g hg 2 even_two x₁), 0,
    fun h ↦ hne (eIso.toLinearEquiv.symm.injective (h.trans (map_zero _).symm))⟩

/-- **Sharpness of the `Ext¹` obstruction**: on `G = Multiplicative (ZMod 2)` with `k = A = N = ℤ`
in degree `2` (`n = 1`), `kronecker` is not injective since `H₂(C₂, ℤ) = 0` and `H²(C₂, ℤ) ≠ 0`. -/
theorem not_injective_kronecker_two_c2_int :
    ¬ Function.Injective (kronecker (Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ) ℤ 2) := by
  intro hinj; have := subsingleton_groupHomology_two_c2_int
  have hsub : Subsingleton (groupHomology (Rep.trivial ℤ (Multiplicative (ZMod 2)) ℤ) 2 →ₗ[ℤ] ℤ) :=
    ⟨fun f g ↦ LinearMap.ext fun z ↦ by rw [Subsingleton.elim z 0, map_zero, map_zero]⟩
  obtain ⟨α, β, hαβ⟩ := nontrivial_groupCohomology_ihom_two_c2_int
  exact hαβ (hinj (hsub.elim _ _))

end CyclicTwoSharpnessWitness

end groupCohomology
