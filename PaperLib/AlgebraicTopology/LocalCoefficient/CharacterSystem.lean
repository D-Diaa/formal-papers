module

public import PaperLib.AlgebraicTopology.LocalCoefficient.GlobalSection.CohomologyZero
public import PaperLib.AlgebraicTopology.LocalCoefficient.InternalHom.Basic
public import PaperLib.AlgebraicTopology.LocalCoefficient.MonodromyEquivalence
public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.AlgebraicTopology.Singular.Twisted.Zero
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import PaperLib.AlgebraicTopology.LocalCoefficient.GlobalSection.MonodromyInvariants
import TauCeti.Algebra.Module.Equiv.AutCongr
import TauCeti.AlgebraicTopology.Singular.Twisted.Coinvariants
import TauCeti.RepresentationTheory.RankOneTwist

/-!
# Rank-One Character Local Systems and Circle Automorphism Systems

Over a commutative ring $R$, each multiplicative character $\chi : G \to R^\times$ determines the
rank-one representation `Representation.ofLinearCharacter χ` on $R$. On a path-connected space $X$
with basepoint $x$, reconstructing a local coefficient system from a character of $\pi_1(X, x)$
produces the rank-one character local system $\mathcal{L}_\chi$. On the complex unit circle $S^1$,
winding-number powers $T^{\omega_1(\gamma)}$ of an $R$-linear module automorphism
$T : V \xrightarrow{\sim} V$ define the circle automorphism local system $\mathcal{L}_T$, whose
specialization to $-\mathrm{id}_R$ is the circle Möbius (sign) local system $\mathcal{M}_R$.

## Main declarations

- `Representation.ofLinearCharacterTensorEquiv`, `Representation.ofLinearCharacterDualEquiv`,
  `Representation.nonempty_equiv_ofLinearCharacter_iff`,
  `Representation.isTrivial_ofLinearCharacter_iff`
- `characterLocalSystem`, `characterLocalSystemOneIso`, `characterLocalSystemTensorIso`,
  `characterLocalSystemDualIso`, `monodromyCharacter`, `isoCharacterLocalSystem`,
  `nonempty_iso_characterLocalSystem_iff`, `isConstant_characterLocalSystem_iff`
  (in `TauCeti.LocalCoefficientSystem`)
- `circleAutRepresentation`, `circleAutLocalSystem`, `transport_circleAutLocalSystem_expLoop`,
  `nonempty_iso_circleAutLocalSystem_iff`, `parallelSectionsCircleAutEquiv`,
  `cohomologyZeroCircleAutIso`, `circleAutCoinvariantsEquiv`, `twistedHomologyZeroCircleAutIso`
- `circleSignCharacter`, `circleMobiusSystem`, `circleMobiusSystemTensorIso`,
  `not_isConstant_circleMobiusSystem_int`, `not_isPathIndependent_circleMobiusSystem_int`,
  `subsingleton_parallelSections_circleMobiusSystem_int`,
  `isZero_cohomologyZero_circleMobiusSystem_int`, `twistedHomologyZeroCircleMobiusIsoInt`
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u v w

/-! ### Algebra and classification of rank-one character representations -/

namespace Representation

section CommSemiring

variable {R : Type u} [CommSemiring R] {G : Type v} [Monoid G]

/-- Multiplication $R \otimes_R R \xrightarrow{\sim} R$ ($a \otimes b \mapsto ab$) intertwines
`(ofLinearCharacter χ).tprod (ofLinearCharacter ψ)` with `ofLinearCharacter (χ * ψ)`. -/
def ofLinearCharacterTensorEquiv (χ ψ : G →* Rˣ) :
    ((ofLinearCharacter χ).tprod (ofLinearCharacter ψ)).Equiv (ofLinearCharacter (χ * ψ)) :=
  .mk (_root_.TensorProduct.lid R R) fun g ↦
    _root_.TensorProduct.ext' fun a b ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tprod_apply,
        _root_.TensorProduct.map_tmul, ofLinearCharacter_apply, _root_.TensorProduct.lid_tmul,
        smul_eq_mul, MonoidHom.mul_apply, Units.val_mul]
      exact mul_mul_mul_comm (χ g : R) a (ψ g : R) b

/-- The underlying linear map of `ofLinearCharacterTensorEquiv χ ψ` is
`TensorProduct.lid R R`. -/
@[simp] theorem toLinearMap_ofLinearCharacterTensorEquiv (χ ψ : G →* Rˣ) :
    (ofLinearCharacterTensorEquiv χ ψ).toLinearMap = (_root_.TensorProduct.lid R R).toLinearMap :=
  by rfl

/-- On pure tensors `a ⊗ₜ[R] b`, `ofLinearCharacterTensorEquiv χ ψ` evaluates to `a * b`. -/
@[simp, grind =] theorem ofLinearCharacterTensorEquiv_tmul (χ ψ : G →* Rˣ) (a b : R) :
    ofLinearCharacterTensorEquiv χ ψ (a ⊗ₜ[R] b) = a * b := by
  change _root_.TensorProduct.lid R R (a ⊗ₜ[R] b) = a * b
  rw [_root_.TensorProduct.lid_tmul, smul_eq_mul]

/-- The inverse of `ofLinearCharacterTensorEquiv χ ψ` sends `r` to `(1 : R) ⊗ₜ[R] r`. -/
@[simp, grind =] theorem ofLinearCharacterTensorEquiv_symm_apply (χ ψ : G →* Rˣ) (r : R) :
    (ofLinearCharacterTensorEquiv χ ψ).symm r = (1 : R) ⊗ₜ[R] r := by rfl

/-- Two rank-one character representations `ofLinearCharacter χ` and `ofLinearCharacter ψ` over a
commutative semiring $R$ are equivalent if and only if $\chi = \psi$. -/
@[simp] theorem nonempty_equiv_ofLinearCharacter_iff (χ ψ : G →* Rˣ) :
    Nonempty ((ofLinearCharacter χ).Equiv (ofLinearCharacter ψ)) ↔ χ = ψ := by
  refine ⟨fun ⟨e⟩ ↦ MonoidHom.ext fun g ↦ Units.ext ?_, fun h ↦ ⟨h ▸ .refl _⟩⟩
  have hlin (c : R) : e c = c * e 1 := by
    simpa only [smul_eq_mul, mul_one] using map_smul e c (1 : R)
  apply EquivLike.injective e
  rw [hlin (χ g : R), hlin (ψ g : R)]
  have h := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g (1 : R)
  simpa only [Equiv.coe_toIntertwiningMap, ofLinearCharacter_apply, mul_one,
    hlin (χ g : R)] using h

/-- The rank-one character representation `ofLinearCharacter χ` is trivial iff $\chi = 1$. -/
@[simp] theorem isTrivial_ofLinearCharacter_iff (χ : G →* Rˣ) :
    (ofLinearCharacter χ).IsTrivial ↔ χ = 1 := by
  refine ⟨fun h ↦ MonoidHom.ext fun g ↦ Units.ext ?_, fun h ↦ ?_⟩
  · simpa only [ofLinearCharacter_apply, mul_one, LinearMap.id_apply, MonoidHom.one_apply,
      Units.val_one] using DFunLike.congr_fun (h.out g) (1 : R)
  · rw [h, ofLinearCharacter_one]; infer_instance

end CommSemiring

section Dual

variable {R : Type u} [CommSemiring R] {G : Type v} [Group G]

/-- Evaluation at $1_R \in R$ intertwines `(ofLinearCharacter χ).dual` with
`ofLinearCharacter χ⁻¹`. -/
def ofLinearCharacterDualEquiv (χ : G →* Rˣ) :
    (ofLinearCharacter χ).dual.Equiv (ofLinearCharacter χ⁻¹) :=
  .mk (LinearMap.ringLmapEquivSelf R R R) fun g ↦ LinearMap.ext fun φ ↦ by
    change φ (ofLinearCharacter χ g⁻¹ 1) = ofLinearCharacter χ⁻¹ g (φ 1)
    rw [ofLinearCharacter_apply, ofLinearCharacter_apply, mul_one, MonoidHom.inv_apply, map_inv,
      ← smul_eq_mul, ← φ.map_smul, smul_eq_mul, mul_one]

/-- Evaluating `ofLinearCharacterDualEquiv χ` on a linear functional `φ` returns `φ 1`. -/
@[simp, grind =] theorem ofLinearCharacterDualEquiv_apply (χ : G →* Rˣ) (φ : Module.Dual R R) :
    ofLinearCharacterDualEquiv χ φ = φ 1 := by rfl

/-- The inverse of `ofLinearCharacterDualEquiv χ` sends `r` to left multiplication `a ↦ r * a`. -/
@[simp, grind =] theorem ofLinearCharacterDualEquiv_symm_apply_apply (χ : G →* Rˣ) (r a : R) :
    (ofLinearCharacterDualEquiv χ).symm r a = r * a :=
  mul_comm a r

end Dual

end Representation

/-! ### Rank-one character local systems and classification -/

namespace TauCeti.LocalCoefficientSystem

section CharacterLocalSystem

variable {R : Type u} [CommRing R] {X : TopCat.{v}}

/-- Conjugating basepoint monodromy of $L$ at $x \in X$ by $e : L(x) \xrightarrow{\sim} R$ and
evaluating at $1_R$ defines the monodromy character $\chi_{L, e} : \pi_1(X, x) \to R^\times$. -/
def monodromyCharacter (L : LocalCoefficientSystem.{u, v, w} R X) (x : X)
    (e : L.obj (FundamentalGroupoid.mk x) ≃ₗ[R] R) :
    FundamentalGroup X x →* Rˣ :=
  MonoidHom.toHomUnits (Representation.rankOneCharacter (monodromyRepresentation L x) e)

/-- Underlying ring-valued formula for `monodromyCharacter L x e` on a loop class `g`. -/
@[simp, grind =]
theorem coe_monodromyCharacter_apply (L : LocalCoefficientSystem.{u, v, w} R X) (x : X)
    (e : L.obj (FundamentalGroupoid.mk x) ≃ₗ[R] R) (g : FundamentalGroup X x) :
    (monodromyCharacter L x e g : R) = e (L.map g.asHom (e.symm 1)) :=
  Representation.rankOneCharacter_apply (monodromyRepresentation L x) e g

private def monodromyEquivOfLinearCharacter (L : LocalCoefficientSystem.{u, v, w} R X) (x : X)
    (e : L.obj (FundamentalGroupoid.mk x) ≃ₗ[R] R) :
    (monodromyRepresentation L x).Equiv
      (Representation.ofLinearCharacter (monodromyCharacter L x e)) :=
  .mk e fun g ↦ LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.ofLinearCharacter_apply]
    rw [Representation.rankOneCharacter_smul (monodromyRepresentation L x) e g v, map_smul,
      smul_eq_mul]
    rfl

section PathConnected

variable [PathConnectedSpace X]

/-- **Character local system** $\mathcal{L}_\chi := \Phi_x(\rho_\chi)$ on a path-connected space $X$
with basepoint $x \in X$, reconstructed from $\chi : \pi_1(X, x) \to R^\times$. -/
@[expose] def characterLocalSystem (x : X) (χ : FundamentalGroup X x →* Rˣ) :
    LocalCoefficientSystem.{u, v, u} R X :=
  ofRepresentation x (Representation.ofLinearCharacter χ)

/-- Unfolding equation identifying `characterLocalSystem x χ` with
`ofRepresentation x (Representation.ofLinearCharacter χ)`. -/
theorem characterLocalSystem_def (x : X) (χ : FundamentalGroup X x →* Rˣ) :
    characterLocalSystem x χ = ofRepresentation x (Representation.ofLinearCharacter χ) := by rfl

/-- Every fibre of `characterLocalSystem x χ` is `ModuleCat.of R R`. -/
@[simp, grind =] theorem characterLocalSystem_obj (x : X) (χ : FundamentalGroup X x →* Rˣ)
    (y : FundamentalGroupoid X) :
    (characterLocalSystem x χ).obj y = ModuleCat.of R R := by rfl

/-- Parallel transport of `characterLocalSystem x χ` along a groupoid morphism `p : y ⟶ z` acts
by multiplication by `χ` evaluated on the basepoint-conjugated loop class. -/
theorem characterLocalSystem_map_apply (x : X) (χ : FundamentalGroup X x →* Rˣ)
    {y z : FundamentalGroupoid X} (p : y ⟶ z) (r : R) :
    (characterLocalSystem x χ).map p r =
      (χ (FundamentalGroup.fromArrow (pathFromBase x y ≫ p ≫ inv (pathFromBase x z))) : R) * r :=
  (ofRepresentation_map_apply x (Representation.ofLinearCharacter χ) p r).trans
    (Representation.ofLinearCharacter_apply χ _ r)

/-- The basepoint monodromy representation of `characterLocalSystem x χ` at `x` is
`Representation.ofLinearCharacter χ`. -/
@[simp, grind =]
theorem monodromyRepresentation_characterLocalSystem (x : X) (χ : FundamentalGroup X x →* Rˣ) :
    monodromyRepresentation (characterLocalSystem x χ) x = Representation.ofLinearCharacter χ :=
  monodromyRepresentation_ofRepresentation x (Representation.ofLinearCharacter χ)

/-- Parallel transport of `characterLocalSystem x χ` around a loop class `g` at `x` multiplies
each fibre element `r : R` by `(χ g : R)`. -/
theorem transport_characterLocalSystem_asHom_apply (x : X) (χ : FundamentalGroup X x →* Rˣ)
    (g : FundamentalGroup X x) (r : R) :
    transport (characterLocalSystem x χ) g.asHom r = (χ g : R) * r :=
  (transport_apply (characterLocalSystem x χ) g.asHom r).trans
    ((congrArg (fun ρ : Representation R _ R ↦ ρ g r)
      (monodromyRepresentation_characterLocalSystem x χ)).trans
      (Representation.ofLinearCharacter_apply χ g r))

/-- Canonical isomorphism $\mathcal{L}_1 \cong \underline{R}$ between the trivial-character local
system and the constant rank-one local system. -/
def characterLocalSystemOneIso (x : X) :
    characterLocalSystem (R := R) x 1 ≅ (constantFunctor X).obj (ModuleCat.of R R) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl (ModuleCat.of R R)) fun {y z} p ↦ by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro (r : R)
    change (characterLocalSystem (R := R) x 1).map p r =
      (((constantFunctor X).obj (ModuleCat.of R R)).map p) r
    rw [characterLocalSystem_map_apply, constantFunctor_obj_map, MonoidHom.one_apply,
      Units.val_one, one_mul]; rfl

/-- Each forward component of `characterLocalSystemOneIso x` is the identity on
`ModuleCat.of R R`. -/
@[simp, grind =] theorem characterLocalSystemOneIso_hom_app (x : X) (y : FundamentalGroupoid X) :
    (characterLocalSystemOneIso (R := R) x).hom.app y = 𝟙 (ModuleCat.of R R) := by rfl

/-- Each inverse component of `characterLocalSystemOneIso x` is the identity on
`ModuleCat.of R R`. -/
@[simp, grind =] theorem characterLocalSystemOneIso_inv_app (x : X) (y : FundamentalGroupoid X) :
    (characterLocalSystemOneIso (R := R) x).inv.app y = 𝟙 (ModuleCat.of R R) := by rfl

/-- Canonical isomorphism $\mathcal{L}_\chi \otimes_R \mathcal{L}_\psi \cong
\mathcal{L}_{\chi \cdot \psi}$ multiplying fibre elements $a \otimes b \mapsto ab$. -/
def characterLocalSystemTensorIso (x : X) (χ ψ : FundamentalGroup X x →* Rˣ) :
    characterLocalSystem x χ ⊗ characterLocalSystem x ψ ≅ characterLocalSystem x (χ * ψ) :=
  NatIso.ofComponents (fun _ ↦ (_root_.TensorProduct.lid R R).toModuleIso) fun {y z} p ↦ by
    apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro (a : R) (b : R)
    change _root_.TensorProduct.lid R R
        ((characterLocalSystem x χ).map p a ⊗ₜ[R] (characterLocalSystem x ψ).map p b) =
      (characterLocalSystem x (χ * ψ)).map p (_root_.TensorProduct.lid R R (a ⊗ₜ[R] b))
    rw [characterLocalSystem_map_apply, characterLocalSystem_map_apply,
      characterLocalSystem_map_apply, _root_.TensorProduct.lid_tmul, _root_.TensorProduct.lid_tmul,
      smul_eq_mul, smul_eq_mul, MonoidHom.mul_apply, Units.val_mul]
    exact mul_mul_mul_comm _ a _ b

/-- On pure tensors `a ⊗ₜ[R] b` over `y`, the forward component of
`characterLocalSystemTensorIso x χ ψ` evaluates to `a * b`. -/
theorem characterLocalSystemTensorIso_hom_app_tmul (x : X) (χ ψ : FundamentalGroup X x →* Rˣ)
    (y : FundamentalGroupoid X) (a b : R) :
    ModuleCat.Hom.hom
        (A := (characterLocalSystem x χ).obj y ⊗ (characterLocalSystem x ψ).obj y)
        ((characterLocalSystemTensorIso x χ ψ).hom.app y) (a ⊗ₜ[R] b) = a * b := by
  change _root_.TensorProduct.lid R R (a ⊗ₜ[R] b) = a * b
  rw [_root_.TensorProduct.lid_tmul, smul_eq_mul]

/-- Over `y`, the inverse component of `characterLocalSystemTensorIso x χ ψ` sends `r : R` to
`(1 : R) ⊗ₜ[R] r`. -/
theorem characterLocalSystemTensorIso_inv_app_apply (x : X) (χ ψ : FundamentalGroup X x →* Rˣ)
    (y : FundamentalGroupoid X) (r : R) :
    ((characterLocalSystemTensorIso x χ ψ).inv.app y).hom r = (1 : R) ⊗ₜ[R] r := by rfl

/-- Canonical isomorphism $\mathcal{L}_\chi^\vee \cong \mathcal{L}_{\chi^{-1}}$ evaluating linear
forms at $1_R \in R$. -/
def characterLocalSystemDualIso (x : X) (χ : FundamentalGroup X x →* Rˣ) :
    linearDual (characterLocalSystem x χ) ≅ characterLocalSystem x χ⁻¹ :=
  NatIso.ofComponents
    (fun _ ↦ (Representation.ofLinearCharacterDualEquiv χ).toLinearEquiv.toModuleIso)
    fun {y z} p ↦ by
      apply ModuleCat.hom_ext; apply LinearMap.ext
      intro (φ : (linearDual (characterLocalSystem x χ)).obj y)
      let φ' : R →ₗ[R] R := φ
      let g := FundamentalGroup.fromArrow (pathFromBase x y ≫ p ≫ inv (pathFromBase x z))
      have hloop : pathFromBase x z ≫ inv p ≫ inv (pathFromBase x y) = g⁻¹.asHom := by
        rw [← fundamentalGroup_inv_asHom]; simp [g, IsIso.inv_comp]
      have hlhs : (((linearDual (characterLocalSystem x χ)).map p).hom φ) (1 : R) =
          φ' ((χ g⁻¹ : R) * 1) := by
        refine (linearDual_map_apply (characterLocalSystem x χ) p φ (1 : R)).trans ?_
        refine (congrArg φ' (characterLocalSystem_map_apply x χ (inv p) (1 : R))).trans ?_
        rw [hloop]
      have hlin : φ' ((χ g⁻¹ : R) * 1) = (χ g⁻¹ : R) * φ' 1 := by
        simpa only [smul_eq_mul, mul_one] using φ'.map_smul (χ g⁻¹ : R) (1 : R)
      change (((linearDual (characterLocalSystem x χ)).map p).hom φ) (1 : R) =
        (characterLocalSystem x χ⁻¹).map p (φ' (1 : R))
      rw [hlhs, hlin, characterLocalSystem_map_apply, MonoidHom.inv_apply, map_inv]

/-- Over `y`, the forward component of `characterLocalSystemDualIso x χ` evaluates a linear
form `φ` at `(1 : R)`. -/
theorem characterLocalSystemDualIso_hom_app_apply (x : X) (χ : FundamentalGroup X x →* Rˣ)
    (y : FundamentalGroupoid X) (φ : (linearDual (characterLocalSystem x χ)).obj y) :
    ((characterLocalSystemDualIso x χ).hom.app y).hom φ = φ (1 : R) := by rfl

/-- Over `y`, the inverse component of `characterLocalSystemDualIso x χ` sends `r : R` to left
multiplication `a ↦ r * a`. -/
theorem characterLocalSystemDualIso_inv_app_apply_apply (x : X) (χ : FundamentalGroup X x →* Rˣ)
    (y : FundamentalGroupoid X) (r a : R) :
    (((characterLocalSystemDualIso x χ).inv.app y).hom r) a = r * a :=
  mul_comm a r

/-- **Rank-one exhaustion**: on a path-connected space $X$, any local coefficient system $L$
with an $R$-linear fibre trivialization $e : L(x) \xrightarrow{\sim} R$ at $x \in X$ is
isomorphic to `characterLocalSystem x (monodromyCharacter L x e)`. -/
def isoCharacterLocalSystem (L : LocalCoefficientSystem.{u, v, u} R X) (x : X)
    (e : L.obj (FundamentalGroupoid.mk x) ≃ₗ[R] R) :
    L ≅ characterLocalSystem x (monodromyCharacter L x e) :=
  (monodromyCompOfRepIso R X x).app L ≪≫
    (ofRepFunctor R X x).mapIso (Rep.mkIso (monodromyEquivOfLinearCharacter L x e))

/-- At the basepoint `x`, the forward map of `isoCharacterLocalSystem L x e` acts as `e`. -/
theorem isoCharacterLocalSystem_hom_app_mk_apply (L : LocalCoefficientSystem.{u, v, u} R X)
    (x : X) (e : L.obj (FundamentalGroupoid.mk x) ≃ₗ[R] R)
    (v : L.obj (FundamentalGroupoid.mk x)) :
    (isoCharacterLocalSystem L x e).hom.app (FundamentalGroupoid.mk x) v = e v := by
  let w := ((monodromyCompOfRepIso R X x).hom.app L).app (FundamentalGroupoid.mk x) v
  have h1 : (isoCharacterLocalSystem L x e).hom.app (FundamentalGroupoid.mk x) v = e w := rfl
  have hw1 : w = (ofRepresentationMonodromyIso x L).inv.app (FundamentalGroupoid.mk x) v :=
    congrArg (fun η : L ⟶ _ ↦ η.app (FundamentalGroupoid.mk x) v)
      (monodromyCompOfRepIso_hom_app R X x L)
  exact h1.trans (congrArg e (hw1.trans (ofRepresentationMonodromyIso_inv_app_mk_apply x L v)))

/-- At the basepoint `x`, the inverse map of `isoCharacterLocalSystem L x e` acts as `e.symm`. -/
theorem isoCharacterLocalSystem_inv_app_mk_apply (L : LocalCoefficientSystem.{u, v, u} R X)
    (x : X) (e : L.obj (FundamentalGroupoid.mk x) ≃ₗ[R] R) (r : R) :
    (isoCharacterLocalSystem L x e).inv.app (FundamentalGroupoid.mk x) r = e.symm r := by
  let u := ((ofRepFunctor R X x).map (Rep.mkIso (monodromyEquivOfLinearCharacter L x e)).inv).app
    (FundamentalGroupoid.mk x) r
  have h1 : (isoCharacterLocalSystem L x e).inv.app (FundamentalGroupoid.mk x) r =
      ((monodromyCompOfRepIso R X x).inv.app L).app (FundamentalGroupoid.mk x) u := rfl
  have h2 : ((monodromyCompOfRepIso R X x).inv.app L).app (FundamentalGroupoid.mk x) u =
      (ofRepresentationMonodromyIso x L).hom.app (FundamentalGroupoid.mk x) u :=
    congrArg (fun η : _ ⟶ L ↦ η.app (FundamentalGroupoid.mk x) u)
      (monodromyCompOfRepIso_inv_app R X x L)
  exact h1.trans (h2.trans (ofRepresentationMonodromyIso_hom_app_mk_apply x L u))

/-- **Character classification**: on a path-connected space $X$, $\mathcal{L}_\chi \cong
\mathcal{L}_\psi$ in `LocalCoefficientSystem R X` if and only if $\chi = \psi$. -/
@[simp] theorem nonempty_iso_characterLocalSystem_iff (x : X) (χ ψ : FundamentalGroup X x →* Rˣ) :
    Nonempty (characterLocalSystem x χ ≅ characterLocalSystem x ψ) ↔ χ = ψ := by
  refine ⟨fun ⟨η⟩ ↦ (Representation.nonempty_equiv_ofLinearCharacter_iff χ ψ).mp ⟨?_⟩,
    fun h ↦ ⟨h ▸ Iso.refl _⟩⟩
  refine .mk (η.app (FundamentalGroupoid.mk x)).toLinearEquiv fun g ↦ LinearMap.ext fun r ↦ ?_
  have hnat := η.hom.naturality_apply g.asHom r
  have hχ : (characterLocalSystem x χ).map g.asHom r = Representation.ofLinearCharacter χ g r :=
    congrArg (fun ρ : Representation R _ R ↦ ρ g r)
      (monodromyRepresentation_characterLocalSystem x χ)
  have hψ : (characterLocalSystem x ψ).map g.asHom (η.hom.app (FundamentalGroupoid.mk x) r) =
      Representation.ofLinearCharacter ψ g (η.hom.app (FundamentalGroupoid.mk x) r) :=
    congrArg (fun ρ : Representation R _ R ↦ ρ g _)
      (monodromyRepresentation_characterLocalSystem x ψ)
  exact (congrArg (η.hom.app (FundamentalGroupoid.mk x)) hχ.symm).trans (hnat.trans hψ)

/-- **Constancy criterion**: on a path-connected space $X$, `characterLocalSystem x χ` is globally
constant if and only if $\chi = 1$. -/
theorem isConstant_characterLocalSystem_iff (x : X) (χ : FundamentalGroup X x →* Rˣ) :
    IsConstant (characterLocalSystem x χ) ↔ χ = 1 := by
  rw [characterLocalSystem_def, isConstant_ofRepresentation_iff,
    Representation.isTrivial_ofLinearCharacter_iff]

/-- On a path-connected space $X$, `characterLocalSystem x χ` is path-independent iff $\chi = 1$. -/
theorem isPathIndependent_characterLocalSystem_iff (x : X) (χ : FundamentalGroup X x →* Rˣ) :
    IsPathIndependent (characterLocalSystem x χ) ↔ χ = 1 := by
  rw [← isConstant_iff_isPathIndependent, isConstant_characterLocalSystem_iff]

end PathConnected

end CharacterLocalSystem

/-! ### Circle automorphism local systems and degree-zero cohomology and homology -/

section CircleAutRing

variable {R : Type u} [Ring R] {V V₁ V₂ : Type w}
  [AddCommGroup V] [Module R V] [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]

/-- Representation $\rho_T$ of $\pi_1(S^1, 1)$ on $V$ sending each loop class $\gamma$ to
$T^{\omega_1(\gamma)}$, where $\omega_1$ is `Circle.fundamentalGroupMulEquiv 1`. -/
def circleAutRepresentation (T : V ≃ₗ[R] V) :
    Representation R (FundamentalGroup (TopCat.of Circle) (1 : Circle)) V where
  toFun γ := (T ^ (Circle.fundamentalGroupMulEquiv (1 : Circle) γ).toAdd).toLinearMap
  map_one' := by simp only [map_one, toAdd_one, zpow_zero]; rfl
  map_mul' γ δ := by simp only [map_mul, toAdd_mul, zpow_add]; rfl

/-- Unfolding formula for `circleAutRepresentation T` at a loop class `γ`. -/
theorem circleAutRepresentation_def (T : V ≃ₗ[R] V)
    (γ : FundamentalGroup (TopCat.of Circle) (1 : Circle)) :
    circleAutRepresentation T γ =
      (T ^ (Circle.fundamentalGroupMulEquiv (1 : Circle) γ).toAdd).toLinearMap := by rfl

/-- Pointwise action of `circleAutRepresentation T` on a loop class `γ` and vector `v`. -/
@[simp, grind =] theorem circleAutRepresentation_apply (T : V ≃ₗ[R] V)
    (γ : FundamentalGroup (TopCat.of Circle) (1 : Circle)) (v : V) :
    circleAutRepresentation T γ v =
      (T ^ (Circle.fundamentalGroupMulEquiv (1 : Circle) γ).toAdd) v := by rfl

/-- Evaluating `circleAutRepresentation T` on the generator loop `Circle.expLoop` yields `T`. -/
@[simp, grind =] theorem circleAutRepresentation_expLoop (T : V ≃ₗ[R] V) :
    circleAutRepresentation T
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)) =
      T.toLinearMap := by
  ext v
  rw [circleAutRepresentation_apply, Circle.fundamentalGroupMulEquiv_expLoop, toAdd_ofAdd,
    zpow_one, LinearEquiv.coe_coe]

/-- **Circle automorphism local system** $\mathcal{L}_T \in \mathsf{Loc}_R(S^1)$ reconstructed at
basepoint $1 \in S^1$ from `circleAutRepresentation T`. -/
@[expose] def circleAutLocalSystem (T : V ≃ₗ[R] V) :
    LocalCoefficientSystem.{u, 0, w} R (TopCat.of Circle) :=
  ofRepresentation (X := TopCat.of Circle) (1 : Circle) (circleAutRepresentation T)

/-- Unfolding equation identifying `circleAutLocalSystem T` with
`ofRepresentation (1 : Circle) (circleAutRepresentation T)`. -/
theorem circleAutLocalSystem_def (T : V ≃ₗ[R] V) :
    circleAutLocalSystem T =
      ofRepresentation (X := TopCat.of Circle) (1 : Circle) (circleAutRepresentation T) := by rfl

/-- Every fibre of `circleAutLocalSystem T` is `ModuleCat.of R V`. -/
@[simp, grind =]
theorem circleAutLocalSystem_obj (T : V ≃ₗ[R] V) (y : FundamentalGroupoid (TopCat.of Circle)) :
    (circleAutLocalSystem T).obj y = ModuleCat.of R V := by rfl

/-- The basepoint monodromy representation of `circleAutLocalSystem T` at `1 ∈ S¹` is
`circleAutRepresentation T`. -/
@[simp, grind =] theorem monodromyRepresentation_circleAutLocalSystem (T : V ≃ₗ[R] V) :
    monodromyRepresentation (circleAutLocalSystem T) (1 : Circle) = circleAutRepresentation T :=
  monodromyRepresentation_ofRepresentation (X := TopCat.of Circle) (1 : Circle)
    (circleAutRepresentation T)

/-- Parallel transport of `circleAutLocalSystem T` around `Circle.expLoop` equals $T$. -/
theorem transport_circleAutLocalSystem_expLoop (T : V ≃ₗ[R] V) :
    transport (circleAutLocalSystem T) ⟦Circle.expLoop⟧ = T := by
  ext (v : V)
  refine (transport_apply (circleAutLocalSystem T) ⟦Circle.expLoop⟧ v).trans ?_
  exact (congrArg (fun ρ : Representation R _ V ↦
      ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)) v)
    (monodromyRepresentation_circleAutLocalSystem T)).trans
    (DFunLike.congr_fun (circleAutRepresentation_expLoop T) v)

/-- Pointwise action of parallel transport in `circleAutLocalSystem T` around `Circle.expLoop`. -/
@[simp, grind =]
theorem transport_circleAutLocalSystem_expLoop_apply (T : V ≃ₗ[R] V) (v : V) :
    transport (circleAutLocalSystem T) (Path.Homotopic.Quotient.mk Circle.expLoop) v = T v :=
  LinearEquiv.congr_fun (transport_circleAutLocalSystem_expLoop T) v

private def circleAutRepresentationEquivOfConj {T₁ : V₁ ≃ₗ[R] V₁} {T₂ : V₂ ≃ₗ[R] V₂}
    {P : V₁ ≃ₗ[R] V₂} (hP : P.toLinearMap ∘ₗ T₁.toLinearMap = T₂.toLinearMap ∘ₗ P.toLinearMap) :
    (circleAutRepresentation T₁).Equiv (circleAutRepresentation T₂) :=
  .mk P fun γ ↦ by
    have hconj : LinearEquiv.autCongr P T₁ = T₂ := LinearEquiv.ext fun v ↦ by
      have hv := DFunLike.congr_fun hP (P.symm v)
      simpa only [LinearEquiv.autCongr_apply_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        P.apply_symm_apply] using hv
    have hzpow : LinearEquiv.autCongr P
        (T₁ ^ (Circle.fundamentalGroupMulEquiv (1 : Circle) γ).toAdd) =
        T₂ ^ (Circle.fundamentalGroupMulEquiv (1 : Circle) γ).toAdd := by
      rw [map_zpow, hconj]
    ext v
    have hv := LinearEquiv.congr_fun hzpow (P v)
    rw [LinearEquiv.autCongr_apply_apply, P.symm_apply_apply] at hv
    exact hv

/-- An $R$-linear equivalence $P : V_1 \xrightarrow{\sim} V_2$ satisfying $P \circ T_1 = T_2 \circ
P$ induces an isomorphism `circleAutLocalSystem T₁ ≅ circleAutLocalSystem T₂`. -/
def circleAutLocalSystemIsoOfConj {T₁ : V₁ ≃ₗ[R] V₁} {T₂ : V₂ ≃ₗ[R] V₂}
    {P : V₁ ≃ₗ[R] V₂} (hP : P.toLinearMap ∘ₗ T₁.toLinearMap = T₂.toLinearMap ∘ₗ P.toLinearMap) :
    circleAutLocalSystem T₁ ≅ circleAutLocalSystem T₂ :=
  (ofRepFunctor R (TopCat.of Circle) (1 : Circle)).mapIso
    (Rep.mkIso (circleAutRepresentationEquivOfConj hP))

/-- Each forward component of `circleAutLocalSystemIsoOfConj hP` is `ModuleCat.ofHom P.toLinearMap`.
-/
@[simp, grind =] theorem circleAutLocalSystemIsoOfConj_hom_app {T₁ : V₁ ≃ₗ[R] V₁} {T₂ : V₂ ≃ₗ[R] V₂}
    {P : V₁ ≃ₗ[R] V₂} (hP : P.toLinearMap ∘ₗ T₁.toLinearMap = T₂.toLinearMap ∘ₗ P.toLinearMap)
    (y : FundamentalGroupoid (TopCat.of Circle)) :
    (circleAutLocalSystemIsoOfConj hP).hom.app y = ModuleCat.ofHom P.toLinearMap := by rfl

/-- Each inverse component of `circleAutLocalSystemIsoOfConj hP` is
`ModuleCat.ofHom P.symm.toLinearMap`. -/
@[simp, grind =] theorem circleAutLocalSystemIsoOfConj_inv_app {T₁ : V₁ ≃ₗ[R] V₁} {T₂ : V₂ ≃ₗ[R] V₂}
    {P : V₁ ≃ₗ[R] V₂} (hP : P.toLinearMap ∘ₗ T₁.toLinearMap = T₂.toLinearMap ∘ₗ P.toLinearMap)
    (y : FundamentalGroupoid (TopCat.of Circle)) :
    (circleAutLocalSystemIsoOfConj hP).inv.app y = ModuleCat.ofHom P.symm.toLinearMap := by rfl

/-- **Conjugacy classification of circle automorphism local systems**: `circleAutLocalSystem T₁`
and `circleAutLocalSystem T₂` are isomorphic iff $T_1$ and $T_2$ are conjugate by an $R$-linear
equivalence $P : V_1 \xrightarrow{\sim} V_2$. -/
theorem nonempty_iso_circleAutLocalSystem_iff (T₁ : V₁ ≃ₗ[R] V₁) (T₂ : V₂ ≃ₗ[R] V₂) :
    Nonempty (circleAutLocalSystem T₁ ≅ circleAutLocalSystem T₂) ↔
      ∃ P : V₁ ≃ₗ[R] V₂, P.toLinearMap ∘ₗ T₁.toLinearMap = T₂.toLinearMap ∘ₗ P.toLinearMap := by
  refine ⟨fun ⟨η⟩ ↦ ?_, fun ⟨P, hP⟩ ↦ ⟨circleAutLocalSystemIsoOfConj hP⟩⟩
  let P : V₁ ≃ₗ[R] V₂ := (η.app (FundamentalGroupoid.mk (1 : Circle))).toLinearEquiv
  refine ⟨P, LinearMap.ext fun v ↦ ?_⟩
  let γ₀ : FundamentalGroup (TopCat.of Circle) (1 : Circle) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)
  have hnat := η.hom.naturality_apply γ₀.asHom v
  have h₁ : (circleAutLocalSystem T₁).map γ₀.asHom v = T₁ v :=
    (congrArg (fun ρ : Representation R _ V₁ ↦ ρ γ₀ v)
      (monodromyRepresentation_circleAutLocalSystem T₁)).trans
      (DFunLike.congr_fun (circleAutRepresentation_expLoop T₁) v)
  have h₂ : (circleAutLocalSystem T₂).map γ₀.asHom (P v) = T₂ (P v) :=
    (congrArg (fun ρ : Representation R _ V₂ ↦ ρ γ₀ (P v))
      (monodromyRepresentation_circleAutLocalSystem T₂)).trans
      (DFunLike.congr_fun (circleAutRepresentation_expLoop T₂) (P v))
  exact (congrArg P h₁.symm).trans (hnat.trans h₂)

private def monodromyInvariantsCircleAutEquiv (T : V ≃ₗ[R] V) :
    monodromyInvariants (circleAutLocalSystem T) (1 : Circle) ≃ₗ[R]
      LinearMap.ker (T.toLinearMap - LinearMap.id) where
  toFun u :=
    let w : V := u.1
    ⟨w, by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
        sub_eq_zero]
      have hu := (mem_monodromyInvariants_iff
        (L := circleAutLocalSystem T) (x := (1 : Circle))).mp u.2
      have hexp : circleAutRepresentation T
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)) w = w :=
        (congrArg (fun ρ : Representation R _ V ↦ ρ _ w)
          (monodromyRepresentation_circleAutLocalSystem T)).symm.trans (hu _)
      rwa [circleAutRepresentation_expLoop, LinearEquiv.coe_coe] at hexp⟩
  invFun v :=
    ⟨v.1, (mem_monodromyInvariants_iff (L := circleAutLocalSystem T) (x := (1 : Circle))).mpr
      fun γ ↦ by
        have hv : T v.1 = v.1 := by
          have hmem := v.2
          rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
            sub_eq_zero] at hmem
        refine (congrArg (fun ρ : Representation R _ V ↦ ρ γ v.1)
          (monodromyRepresentation_circleAutLocalSystem T)).trans ?_
        rw [circleAutRepresentation_apply]
        exact Subgroup.zpow_mem (G := V ≃ₗ[R] V) (K := MulAction.stabilizer (V ≃ₗ[R] V) v.1) hv _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation at $1 \in S^1$ induces an $R$-linear isomorphism
$\Gamma(S^1, \mathcal{L}_T) \simeq_R \ker(T - \mathrm{id}_V)$ over any ring $R$. -/
def parallelSectionsCircleAutEquiv (T : V ≃ₗ[R] V) :
    parallelSections (circleAutLocalSystem T) ≃ₗ[R]
      LinearMap.ker (T.toLinearMap - LinearMap.id) :=
  (parallelSectionsEquivMonodromyInvariants (circleAutLocalSystem T) (1 : Circle)).trans
    (monodromyInvariantsCircleAutEquiv T)

/-- Evaluating `parallelSectionsCircleAutEquiv T s` recovers the section value `s.1 (1 : Circle)`
at the basepoint `1 ∈ S¹`. -/
theorem parallelSectionsCircleAutEquiv_def (T : V ≃ₗ[R] V)
    (s : parallelSections (circleAutLocalSystem T)) :
    (parallelSectionsCircleAutEquiv T s : V) = s.1 (1 : Circle) :=
  parallelSectionsEquivMonodromyInvariants_apply_coe (circleAutLocalSystem T) (1 : Circle) s

/-- Pointwise formula for `(parallelSectionsCircleAutEquiv T).symm v` by parallel transport from
`1 ∈ S¹`. -/
theorem parallelSectionsCircleAutEquiv_symm_apply (T : V ≃ₗ[R] V)
    (v : LinearMap.ker (T.toLinearMap - LinearMap.id)) (y : TopCat.of Circle) :
    ((parallelSectionsCircleAutEquiv T).symm v).1 y =
      transport (circleAutLocalSystem T) (pathFromBase (1 : Circle) (FundamentalGroupoid.mk y))
        v.1 :=
  parallelSectionsEquivMonodromyInvariants_symm_apply (circleAutLocalSystem T) (1 : Circle)
    ((monodromyInvariantsCircleAutEquiv T).symm v) y

/-- Canonical isomorphism $H^0(S^1; \mathcal{L}_T) \xrightarrow{\sim} \ker(T - \mathrm{id}_V)$ in
`ModuleCat R` over any ring $R$. -/
def cohomologyZeroCircleAutIso (T : V ≃ₗ[R] V) :
    cohomology (circleAutLocalSystem T) 0 ≅
      ModuleCat.of R (LinearMap.ker (T.toLinearMap - LinearMap.id)) :=
  cohomologyZeroIsoMonodromyInvariants (circleAutLocalSystem T) (1 : Circle) ≪≫
    (monodromyInvariantsCircleAutEquiv T).toModuleIso

/-- Composing `(cohomologyZeroCircleAutIso T).hom` with the submodule inclusion of
`LinearMap.ker (T.toLinearMap - LinearMap.id)` into `V` recovers zeroth-cohomology evaluation at
`1 ∈ S¹`. -/
theorem cohomologyZeroCircleAutIso_hom_subtype (T : V ≃ₗ[R] V) :
    (cohomologyZeroCircleAutIso T).hom ≫
        (ModuleCat.ofHom (LinearMap.ker (T.toLinearMap - LinearMap.id)).subtype :
          ModuleCat.of R (LinearMap.ker (T.toLinearMap - LinearMap.id)) ⟶
            (circleAutLocalSystem T).obj (FundamentalGroupoid.mk (1 : Circle))) =
      ModuleCat.ofHom (cohomologyZeroEval (circleAutLocalSystem T) (1 : Circle)) := by
  let f := (cohomologyZeroIsoMonodromyInvariants (circleAutLocalSystem T) (1 : Circle)).hom
  have hsub : (monodromyInvariantsCircleAutEquiv T).toModuleIso.hom ≫
        (ModuleCat.ofHom (LinearMap.ker (T.toLinearMap - LinearMap.id)).subtype :
          ModuleCat.of R (LinearMap.ker (T.toLinearMap - LinearMap.id)) ⟶
            (circleAutLocalSystem T).obj (FundamentalGroupoid.mk (1 : Circle))) =
      ModuleCat.ofHom (monodromyInvariants (circleAutLocalSystem T) (1 : Circle)).subtype := by
    ext w; rfl
  exact (Category.assoc f _ _).trans ((congrArg (f ≫ ·) hsub).trans
    (cohomologyZeroIsoMonodromyInvariants_hom_subtype (circleAutLocalSystem T) (1 : Circle)))

end CircleAutRing

section CircleAutCoinvariants

variable {R : Type u} [CommRing R] {V : Type w} [AddCommGroup V] [Module R V]

private theorem pow_apply_sub_mem_range (T : V ≃ₗ[R] V) (n : ℕ) (v : V) :
    (T ^ n) v - v ∈ LinearMap.range (T.toLinearMap - LinearMap.id) := by
  induction n with
  | zero => rw [pow_zero]; change v - v ∈ _; rw [sub_self]; exact zero_mem _
  | succ n ih =>
    have hstep : (T ^ (n + 1)) v - v =
        (T.toLinearMap - LinearMap.id : V →ₗ[R] V) ((T ^ n) v) + ((T ^ n) v - v) := by
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearEquiv.coe_coe,
        LinearMap.id_apply, sub_add_sub_cancel]
    rw [hstep]
    exact add_mem (LinearMap.mem_range_self _ _) ih

private theorem zpow_apply_sub_mem_range (T : V ≃ₗ[R] V) (n : ℤ) (v : V) :
    (T ^ n) v - v ∈ LinearMap.range (T.toLinearMap - LinearMap.id) := by
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_apply_sub_mem_range T m v
  | negSucc m =>
    have hcancel : (T ^ (m + 1)) ((T ^ Int.negSucc m) v) = v := by
      have hm : (T ^ ((m + 1 : ℕ) : ℤ) * T ^ Int.negSucc m) v = v := by
        rw [← zpow_add]
        have hexp : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
        rw [hexp, zpow_zero]; rfl
      rwa [mul_apply_eq_comp, zpow_natCast] at hm
    have hneg : (T ^ Int.negSucc m) v - v =
        -((T ^ (m + 1)) ((T ^ Int.negSucc m) v) - (T ^ Int.negSucc m) v) := by rw [hcancel, neg_sub]
    rw [hneg]
    exact neg_mem (pow_apply_sub_mem_range T (m + 1) ((T ^ Int.negSucc m) v))

/-- Coinvariants of `circleAutRepresentation T` over a commutative ring $R$ are canonically
$R$-linearly isomorphic to $V / \mathrm{im}(T - \mathrm{id}_V)$. -/
def circleAutCoinvariantsEquiv (T : V ≃ₗ[R] V) :
    (circleAutRepresentation T).Coinvariants ≃ₗ[R]
      (V ⧸ LinearMap.range (T.toLinearMap - LinearMap.id)) :=
  LinearEquiv.ofLinearMap
    (Representation.Coinvariants.lift (circleAutRepresentation T)
      (Submodule.mkQ (LinearMap.range (T.toLinearMap - LinearMap.id))) fun γ ↦
        LinearMap.ext fun v ↦ by
          rw [LinearMap.comp_apply, circleAutRepresentation_apply, Submodule.mkQ_apply,
            Submodule.mkQ_apply, Submodule.Quotient.eq]
          exact zpow_apply_sub_mem_range T _ v)
    (Submodule.liftQ (LinearMap.range (T.toLinearMap - LinearMap.id))
      (Representation.Coinvariants.mk (circleAutRepresentation T)) <| by
        rintro _ ⟨v, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
          map_sub, ← LinearEquiv.coe_coe, ← circleAutRepresentation_expLoop T,
          Representation.Coinvariants.mk_self_apply, sub_self])
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl)
    (Representation.Coinvariants.hom_ext rfl)

/-- Forward evaluation of `circleAutCoinvariantsEquiv T` sends a coinvariant class to its quotient
class in $V / \mathrm{im}(T - \mathrm{id}_V)$. -/
@[simp, grind =] theorem circleAutCoinvariantsEquiv_mk (T : V ≃ₗ[R] V) (v : V) :
    circleAutCoinvariantsEquiv T (Representation.Coinvariants.mk (circleAutRepresentation T) v) =
      Submodule.Quotient.mk v := by rfl

/-- Inverse evaluation of `circleAutCoinvariantsEquiv T` sends a quotient class to its coinvariant
class. -/
@[simp, grind =] theorem circleAutCoinvariantsEquiv_symm_mk (T : V ≃ₗ[R] V) (v : V) :
    (circleAutCoinvariantsEquiv T).symm (Submodule.Quotient.mk v) =
      Representation.Coinvariants.mk (circleAutRepresentation T) v := by rfl

private def monodromyCoinvariantsEquivCircleAut (T : V ≃ₗ[R] V) :
    (monodromyRepresentation (circleAutLocalSystem T) (1 : Circle)).Coinvariants ≃ₗ[R]
      (circleAutRepresentation T).Coinvariants := by
  let e : (monodromyRepresentation (circleAutLocalSystem T) (1 : Circle)).Equiv
      (circleAutRepresentation T) :=
    .mk (LinearEquiv.refl R V) fun γ ↦ LinearMap.ext fun v ↦
      congrArg (fun ρ : Representation R _ V ↦ ρ γ v)
        (monodromyRepresentation_circleAutLocalSystem T)
  exact LinearEquiv.ofLinearMap (Representation.Coinvariants.map _ _ e.toIntertwiningMap)
    (Representation.Coinvariants.map _ _ e.symm.toIntertwiningMap)
    (Representation.Coinvariants.hom_ext rfl) (Representation.Coinvariants.hom_ext rfl)

/-- **Degree-zero twisted singular homology of a circle automorphism local system**: over a
commutative ring $R$, $H_0(S^1; \mathcal{L}_T) \cong V / \mathrm{im}(T - \mathrm{id}_V)$ in
`ModuleCat R`. -/
def twistedHomologyZeroCircleAutIso (T : V ≃ₗ[R] V) :
    twistedHomology (circleAutLocalSystem T) 0 ≅
      ModuleCat.of R (V ⧸ LinearMap.range (T.toLinearMap - LinearMap.id)) :=
  twistedHomology₀IsoCoinvariants (circleAutLocalSystem T) (1 : Circle) ≪≫
    (monodromyCoinvariantsEquivCircleAut T ≪≫ₗ circleAutCoinvariantsEquiv T).toModuleIso

/-- Composing the 0-cycle inclusion at `1 ∈ S¹` with `(twistedHomologyZeroCircleAutIso T).hom`
recovers the canonical quotient map $V \to V / \mathrm{im}(T - \mathrm{id}_V)$. -/
@[reassoc (attr := simp)]
theorem ιTwistedHomology₀_twistedHomologyZeroCircleAutIso_hom (T : V ≃ₗ[R] V) :
    ιTwistedHomology₀ (circleAutLocalSystem T) (1 : Circle) ≫
        (twistedHomologyZeroCircleAutIso T).hom =
      ModuleCat.ofHom (Submodule.mkQ (LinearMap.range (T.toLinearMap - LinearMap.id))) := by
  dsimp only [twistedHomologyZeroCircleAutIso, Iso.trans_hom]
  rw [ιTwistedHomology₀_isoCoinvariants_hom_assoc]
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; rfl

/-- Composing the quotient projection `V → V ⧸ LinearMap.range (T.toLinearMap - LinearMap.id)`
with `(twistedHomologyZeroCircleAutIso T).inv` recovers the 0-cycle inclusion at `1 ∈ S¹`. -/
theorem mkQ_comp_twistedHomologyZeroCircleAutIso_inv (T : V ≃ₗ[R] V) :
    (ModuleCat.ofHom (Submodule.mkQ (LinearMap.range (T.toLinearMap - LinearMap.id))) :
        (circleAutLocalSystem T).obj (FundamentalGroupoid.mk (1 : Circle)) ⟶
          ModuleCat.of R (V ⧸ LinearMap.range (T.toLinearMap - LinearMap.id))) ≫
        (twistedHomologyZeroCircleAutIso T).inv =
      ιTwistedHomology₀ (circleAutLocalSystem T) (1 : Circle) :=
  (Iso.comp_inv_eq (twistedHomologyZeroCircleAutIso T)).mpr
    (ιTwistedHomology₀_twistedHomologyZeroCircleAutIso_hom T).symm

end CircleAutCoinvariants

/-! ### Circle Möbius (sign) local system -/

section CircleMobius

/-- The sign character $\chi_- : \pi_1(S^1, 1) \to R^\times$ sending $\gamma$ to
$(-1)^{\omega_1(\gamma)}$. -/
def circleSignCharacter (R : Type u) [Ring R] :
    FundamentalGroup (TopCat.of Circle) (1 : Circle) →* Rˣ where
  toFun γ := (-1 : Rˣ) ^ (Circle.fundamentalGroupMulEquiv (1 : Circle) γ).toAdd
  map_one' := by simp
  map_mul' γ δ := by simp [zpow_add]

/-- Unfolding formula for `circleSignCharacter R` on a loop class `γ`. -/
@[simp, grind =] theorem circleSignCharacter_apply (R : Type u) [Ring R]
    (γ : FundamentalGroup (TopCat.of Circle) (1 : Circle)) :
    circleSignCharacter R γ =
      (-1 : Rˣ) ^ (Circle.fundamentalGroupMulEquiv (1 : Circle) γ).toAdd := by rfl

/-- Evaluating `circleSignCharacter R` on `Circle.expLoop` returns `-1`. -/
@[simp, grind =] theorem circleSignCharacter_expLoop (R : Type u) [Ring R] :
    circleSignCharacter R
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)) = -1 := by
  rw [circleSignCharacter_apply, Circle.fundamentalGroupMulEquiv_expLoop, toAdd_ofAdd, zpow_one]

/-- The square of `circleSignCharacter R` is the trivial character. -/
@[simp] theorem circleSignCharacter_mul_self (R : Type u) [CommRing R] :
    circleSignCharacter R * circleSignCharacter R = 1 := by
  ext γ
  have hsq : (-1 : Rˣ) ^ (2 : ℤ) = 1 := by rw [zpow_two, neg_one_mul, neg_neg]
  rw [MonoidHom.mul_apply, MonoidHom.one_apply, circleSignCharacter_apply, ← zpow_add, ← two_mul,
    zpow_mul, hsq, one_zpow]

/-- `circleSignCharacter R` is self-inverse. -/
@[simp] theorem circleSignCharacter_inv (R : Type u) [CommRing R] :
    (circleSignCharacter R)⁻¹ = circleSignCharacter R :=
  MonoidHom.ext fun γ ↦ inv_eq_iff_mul_eq_one.mpr (by
    simpa only [MonoidHom.mul_apply, MonoidHom.one_apply] using
      congrArg (fun χ : FundamentalGroup (TopCat.of Circle) (1 : Circle) →* Rˣ ↦ χ γ)
        (circleSignCharacter_mul_self R))

/-- **Circle Möbius (sign) local system** $\mathcal{M}_R := \mathcal{L}_{-\mathrm{id}_R} \in
\mathsf{Loc}_R(S^1)$ over a ring $R$. -/
@[expose] def circleMobiusSystem (R : Type u) [Ring R] :
    LocalCoefficientSystem.{u, 0, u} R (TopCat.of Circle) :=
  circleAutLocalSystem (LinearEquiv.neg R (M := R))

/-- Unfolding equation identifying `circleMobiusSystem R` with
`circleAutLocalSystem (LinearEquiv.neg R)`. -/
theorem circleMobiusSystem_def (R : Type u) [Ring R] :
    circleMobiusSystem R = circleAutLocalSystem (LinearEquiv.neg R (M := R)) := by rfl

/-- Every fibre of `circleMobiusSystem R` is `ModuleCat.of R R`. -/
@[simp, grind =] theorem circleMobiusSystem_obj (R : Type u) [Ring R]
    (y : FundamentalGroupoid (TopCat.of Circle)) :
    (circleMobiusSystem R).obj y = ModuleCat.of R R := by rfl

/-- Parallel transport in `circleMobiusSystem R` around `Circle.expLoop` negates each `r : R`. -/
theorem transport_circleMobiusSystem_expLoop_apply (R : Type u) [Ring R] (r : R) :
    transport (circleMobiusSystem R) ⟦Circle.expLoop⟧ r = -r :=
  transport_circleAutLocalSystem_expLoop_apply (LinearEquiv.neg R (M := R)) r

/-- On the regular module $R$, `circleAutRepresentation (-id_R)` coincides with
`Representation.ofLinearCharacter (circleSignCharacter R)`. -/
theorem circleAutRepresentation_neg_eq_ofLinearCharacter (R : Type u) [CommRing R] :
    circleAutRepresentation (LinearEquiv.neg R (M := R)) =
      Representation.ofLinearCharacter (circleSignCharacter R) := by
  have hneg : DistribMulAction.toModuleAut R R (-1 : Rˣ) = LinearEquiv.neg R (M := R) :=
    LinearEquiv.ext fun _ ↦ by simp [Units.smul_def]
  refine MonoidHom.ext fun γ ↦ LinearMap.ext fun r ↦ ?_
  rw [circleAutRepresentation_apply, ← hneg, ← map_zpow, DistribMulAction.toModuleAut_apply,
    DistribMulAction.toLinearEquiv_apply, Representation.ofLinearCharacter_apply,
    circleSignCharacter_apply, Units.smul_def, smul_eq_mul]

/-- The circle Möbius local system $\mathcal{M}_R$ equals the character local system
`characterLocalSystem (1 : Circle) (circleSignCharacter R)`. -/
theorem circleMobiusSystem_eq_characterLocalSystem (R : Type u) [CommRing R] :
    circleMobiusSystem R =
      characterLocalSystem (X := TopCat.of Circle) (1 : Circle) (circleSignCharacter R) :=
  congrArg (ofRepresentation (X := TopCat.of Circle) (1 : Circle))
    (circleAutRepresentation_neg_eq_ofLinearCharacter R)

/-- Componentwise-identity isomorphism identifying `circleMobiusSystem R` with
`characterLocalSystem (1 : Circle) (circleSignCharacter R)`. -/
def circleMobiusSystemIsoCharacter (R : Type u) [CommRing R] :
    circleMobiusSystem R ≅
      characterLocalSystem (X := TopCat.of Circle) (1 : Circle) (circleSignCharacter R) :=
  (ofRepFunctor R (TopCat.of Circle) (1 : Circle)).mapIso
    (Rep.mkIso (.mk (LinearEquiv.refl R R) fun γ ↦ LinearMap.ext fun r ↦
      congrArg (fun ρ : Representation R _ R ↦ ρ γ r)
        (circleAutRepresentation_neg_eq_ofLinearCharacter R)))

/-- Each forward component of `circleMobiusSystemIsoCharacter R` is the identity on
`ModuleCat.of R R`. -/
@[simp, grind =] theorem circleMobiusSystemIsoCharacter_hom_app (R : Type u) [CommRing R]
    (y : FundamentalGroupoid (TopCat.of Circle)) :
    (circleMobiusSystemIsoCharacter R).hom.app y = 𝟙 (ModuleCat.of R R) := by rfl

/-- Each inverse component of `circleMobiusSystemIsoCharacter R` is the identity on
`ModuleCat.of R R`. -/
@[simp, grind =] theorem circleMobiusSystemIsoCharacter_inv_app (R : Type u) [CommRing R]
    (y : FundamentalGroupoid (TopCat.of Circle)) :
    (circleMobiusSystemIsoCharacter R).inv.app y = 𝟙 (ModuleCat.of R R) := by rfl

/-- Canonical trivialization $\mathcal{M}_R \otimes_R \mathcal{M}_R \cong \underline{R}$ of the
tensor square of the circle Möbius local system over any commutative ring $R$. -/
def circleMobiusSystemTensorIso (R : Type u) [CommRing R] :
    circleMobiusSystem R ⊗ circleMobiusSystem R ≅
      (constantFunctor (TopCat.of Circle)).obj (ModuleCat.of R R) :=
  tensorIso (circleMobiusSystemIsoCharacter R) (circleMobiusSystemIsoCharacter R) ≪≫
    characterLocalSystemTensorIso (X := TopCat.of Circle) (1 : Circle)
      (circleSignCharacter R) (circleSignCharacter R) ≪≫
    eqToIso (congrArg (characterLocalSystem (X := TopCat.of Circle) (1 : Circle))
      (circleSignCharacter_mul_self R)) ≪≫
    characterLocalSystemOneIso (R := R) (X := TopCat.of Circle) (1 : Circle)

/-- On pure tensors `a ⊗ₜ[R] b` over `y`, the forward component of
`circleMobiusSystemTensorIso R` evaluates to `a * b`. -/
theorem circleMobiusSystemTensorIso_hom_app_tmul (R : Type u) [CommRing R]
    (y : FundamentalGroupoid (TopCat.of Circle)) (a b : R) :
    ModuleCat.Hom.hom (A := (circleMobiusSystem R).obj y ⊗ (circleMobiusSystem R).obj y)
        ((circleMobiusSystemTensorIso R).hom.app y) (a ⊗ₜ[R] b) = a * b := by
  have heq : (eqToIso (congrArg (characterLocalSystem (X := TopCat.of Circle) (1 : Circle))
      (circleSignCharacter_mul_self R))).hom.app y = 𝟙 (ModuleCat.of R R) := by
    rw [eqToIso.hom, eqToHom_app]; rfl
  simp only [circleMobiusSystemTensorIso, Iso.trans_hom, NatTrans.comp_app, tensorIso_hom,
    Monoidal.tensorHom_app, circleMobiusSystemIsoCharacter_hom_app,
    characterLocalSystemOneIso_hom_app, heq]
  exact characterLocalSystemTensorIso_hom_app_tmul (X := TopCat.of Circle) (1 : Circle)
    (circleSignCharacter R) (circleSignCharacter R) y a b

/-- Over `y`, the inverse component of `circleMobiusSystemTensorIso R` sends `r : R` to
`(1 : R) ⊗ₜ[R] r`. -/
theorem circleMobiusSystemTensorIso_inv_app_apply (R : Type u) [CommRing R]
    (y : FundamentalGroupoid (TopCat.of Circle)) (r : R) :
    ((circleMobiusSystemTensorIso R).inv.app y).hom r = (1 : R) ⊗ₜ[R] r := by
  have heq : (eqToIso (congrArg (characterLocalSystem (X := TopCat.of Circle) (1 : Circle))
      (circleSignCharacter_mul_self R))).inv.app y = 𝟙 (ModuleCat.of R R) := by
    rw [eqToIso.inv, eqToHom_app]; rfl
  simp only [circleMobiusSystemTensorIso, Iso.trans_inv, NatTrans.comp_app, tensorIso_inv,
    Monoidal.tensorHom_app, circleMobiusSystemIsoCharacter_inv_app,
    characterLocalSystemOneIso_inv_app, heq]
  exact characterLocalSystemTensorIso_inv_app_apply (X := TopCat.of Circle) (1 : Circle)
    (circleSignCharacter R) (circleSignCharacter R) y r

/-- Over $\mathbb{Z}$, the circle sign character $\chi_- : \pi_1(S^1, 1) \to \mathbb{Z}^\times$ is
nontrivial ($\chi_- \neq 1$). -/
theorem circleSignCharacter_int_ne_one : circleSignCharacter ℤ ≠ 1 := by
  intro h
  let γ₀ : FundamentalGroup (TopCat.of Circle) (1 : Circle) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)
  have hexp : (circleSignCharacter ℤ γ₀ : ℤ) =
      ((1 : FundamentalGroup (TopCat.of Circle) (1 : Circle) →* ℤˣ) γ₀ : ℤ) :=
    congrArg (fun χ : FundamentalGroup (TopCat.of Circle) (1 : Circle) →* ℤˣ ↦ (χ γ₀ : ℤ)) h
  rw [circleSignCharacter_expLoop] at hexp; norm_num at hexp

/-- The integral circle Möbius local system $\mathcal{M}_{\mathbb{Z}}$ is not globally constant. -/
theorem not_isConstant_circleMobiusSystem_int : ¬ IsConstant (circleMobiusSystem ℤ) := by
  rw [circleMobiusSystem_eq_characterLocalSystem, isConstant_characterLocalSystem_iff]
  exact circleSignCharacter_int_ne_one

/-- The integral circle Möbius local system $\mathcal{M}_{\mathbb{Z}}$ is not path-independent. -/
theorem not_isPathIndependent_circleMobiusSystem_int :
    ¬ IsPathIndependent (circleMobiusSystem ℤ) := by
  rw [circleMobiusSystem_eq_characterLocalSystem, isPathIndependent_characterLocalSystem_iff]
  exact circleSignCharacter_int_ne_one

/-- The $\mathbb{Z}$-module $\Gamma(S^1, \mathcal{M}_{\mathbb{Z}})$ of parallel global sections of
the integral circle Möbius local system is trivial (`Subsingleton`). -/
theorem subsingleton_parallelSections_circleMobiusSystem_int :
    Subsingleton (parallelSections (circleMobiusSystem ℤ)) := by
  have hker :
      Subsingleton (LinearMap.ker ((LinearEquiv.neg ℤ (M := ℤ)).toLinearMap - LinearMap.id)) := by
    refine ⟨?_⟩; rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : -a - a = 0 := by simpa using ha
    have hb' : -b - b = 0 := by simpa using hb
    exact Subtype.ext (show a = b by omega)
  exact (parallelSectionsCircleAutEquiv (LinearEquiv.neg ℤ (M := ℤ))).toEquiv.subsingleton

/-- Zeroth direct singular cohomology $H^0(S^1; \mathcal{M}_{\mathbb{Z}})$ of the integral circle
Möbius local system is a zero object in `ModuleCat ℤ`. -/
theorem isZero_cohomologyZero_circleMobiusSystem_int :
    Limits.IsZero (cohomology (circleMobiusSystem ℤ) 0) := by
  have : Subsingleton (parallelSections (circleMobiusSystem ℤ)) :=
    subsingleton_parallelSections_circleMobiusSystem_int
  exact (ModuleCat.isZero_of_subsingleton
    (ModuleCat.of ℤ (parallelSections (circleMobiusSystem ℤ)))).of_iso
    (cohomologyZeroIsoParallelSections (circleMobiusSystem ℤ))

private def intModNegSubIdEquivZModTwo :
    (ℤ ⧸ LinearMap.range ((LinearEquiv.neg ℤ (M := ℤ)).toLinearMap - LinearMap.id)) ≃ₗ[ℤ]
      ZMod 2 := by
  have hrange : LinearMap.range ((LinearEquiv.neg ℤ (M := ℤ)).toLinearMap - LinearMap.id) =
      LinearMap.ker (Int.castAddHom (ZMod 2)).toIntLinearMap := by
    ext k
    simp only [LinearMap.mem_range, LinearMap.sub_apply, LinearEquiv.coe_coe,
      LinearEquiv.neg_apply, LinearMap.id_apply, LinearMap.mem_ker]
    change (∃ y : ℤ, -y - y = k) ↔ (k : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨-m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨-m, by omega⟩⟩
  exact (Submodule.quotEquivOfEq _ _ hrange).trans
    ((Int.castAddHom (ZMod 2)).toIntLinearMap.quotKerEquivOfSurjective ZMod.intCast_surjective)

/-- **Zeroth twisted singular homology of the integral circle Möbius local system**:
$H_0(S^1; \mathcal{M}_{\mathbb{Z}}) \cong \mathbb{Z}/2\mathbb{Z}$ in `ModuleCat ℤ`. -/
def twistedHomologyZeroCircleMobiusIsoInt :
    twistedHomology (circleMobiusSystem ℤ) 0 ≅ ModuleCat.of ℤ (ZMod 2) :=
  twistedHomologyZeroCircleAutIso (LinearEquiv.neg ℤ (M := ℤ)) ≪≫
    intModNegSubIdEquivZModTwo.toModuleIso

/-- Composing the 0-cycle inclusion at `1 ∈ S¹` with `twistedHomologyZeroCircleMobiusIsoInt.hom`
gives the canonical integer reduction `ℤ → ZMod 2`. -/
theorem ιTwistedHomology₀_twistedHomologyZeroCircleMobiusIsoInt_hom :
    ιTwistedHomology₀ (circleMobiusSystem ℤ) (1 : Circle) ≫
        twistedHomologyZeroCircleMobiusIsoInt.hom =
      ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap := by
  have hbase : ιTwistedHomology₀ (circleAutLocalSystem (LinearEquiv.neg ℤ (M := ℤ))) (1 : Circle) ≫
        (twistedHomologyZeroCircleAutIso (LinearEquiv.neg ℤ (M := ℤ)) ≪≫
          intModNegSubIdEquivZModTwo.toModuleIso).hom =
      ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap := by
    rw [Iso.trans_hom, ιTwistedHomology₀_twistedHomologyZeroCircleAutIso_hom_assoc]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro k; rfl
  exact hbase

/-- Non-vacuity witness: $H_0(S^1; \mathcal{M}_{\mathbb{Z}})$ is nontrivial ($2$-torsion). -/
instance instNontrivialTwistedHomologyZeroCircleMobiusInt :
    Nontrivial (twistedHomology (circleMobiusSystem ℤ) 0) :=
  twistedHomologyZeroCircleMobiusIsoInt.toLinearEquiv.toEquiv.nontrivial

end CircleMobius

end TauCeti.LocalCoefficientSystem
