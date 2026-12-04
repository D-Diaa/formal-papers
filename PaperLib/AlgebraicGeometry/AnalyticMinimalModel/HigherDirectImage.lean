module

public import PaperLib.AlgebraicGeometry.Analytification.HolomorphicSpace
public import PaperLib.AlgebraicGeometry.Divisor.Pullback.RatWeil
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Topology.Sheaves.LocallySurjective

import Mathlib.CategoryTheory.Abelian.Refinements
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.CokernelComp
import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# Module Sheaves, Higher Direct Images on Locally Ringed Spaces, and Kawamata–Viehweg Twists

Let $f : Y \to X$ be a morphism of locally ringed spaces. While Mathlib develops the abelian
category `Scheme.Modules` of sheaves of $\mathcal{O}_X$-modules and its pushforward functoriality
for schemes, complex analytic geometry and the analytic minimal model program require the full
Grothendieck abelian category of sheaves of $\mathcal{O}_X$-modules, enough injectives, right
derived higher direct image functors $R^q f_*$, and stalk-level exactness criteria directly on
arbitrary locally ringed spaces.

In the first half of this file (`AlgebraicGeometry.LocallyRingedSpace`), we construct the category
`LocallyRingedSpace.Modules` of sheaves of $\mathcal{O}_X$-modules over any locally ringed space
$X$, establish `EnoughInjectives X.Modules` via Grothendieck's theorem, define the left-exact
module pushforward `Hom.pushforwardModule` and higher direct images `Hom.higherDirectImage`
($R^q f_*$), and prove that:
* $R^q f_* \mathcal{M} = 0$ for all $q > 0$ whenever $f$ is an isomorphism;
* for any short exact sequence $0 \to \mathcal{M}_1 \to \mathcal{M}_2 \to \mathcal{M}_3 \to 0$ in
  `Y.Modules` with $R^1 f_* \mathcal{M}_1 = 0$, the pushed-forward morphism
  $f_* \mathcal{M}_2 \to f_* \mathcal{M}_3$ is an epimorphism in `X.Modules` and induces a
  surjective homomorphism on stalks $(f_* \mathcal{M}_2)_x \to (f_* \mathcal{M}_3)_x$ at every
  point $x \in X$;
* on the complex manifold $\mathbb{C}$ viewed as `holomorphicLocallyRingedSpace ℂ ℂ`, the unit
  $\mathcal{O}_{\mathbb{C}}$-module has a nontrivial stalk at $0 \in \mathbb{C}$, furnishing both
  positive and negative witnesses for module epimorphisms, stalk surjectivity, and $R^1$ vanishing.

In the second half (`TauCeti.AlgebraicGeometry`), we formalize relative $\mathbb{Q}$-linear
equivalence `RelQLinearEquiv` modulo a $\mathbb{Q}$-submodule of relative trivial
$\mathbb{Q}$-Weil divisors, prove clearing of denominators to integral `WeilDivisor`s, prove
invariance of $\mathbb{R}$-linear curve pairings and relative nefness under `RelQLinearEquiv`, and
establish the crepant Kawamata–Viehweg twist identity rewriting $-m \cdot \mathrm{exc} - a E - T$
modulo relative $\mathbb{Q}$-linear equivalence into the Kawamata–Viehweg shape
$K_Y + \Theta + (m - 1)(K_Y + T + \Gamma - \frac{a}{m} E)$.

## Main declarations

* `AlgebraicGeometry.LocallyRingedSpace.ringCatSheaf`: the underlying sheaf of `RingCat`s of a
  locally ringed space `X`.
* `AlgebraicGeometry.LocallyRingedSpace.Modules`: the Grothendieck abelian category of sheaves of
  $\mathcal{O}_X$-modules on `X`, equipped with `instEnoughInjectivesModules`.
* `AlgebraicGeometry.LocallyRingedSpace.Hom.pushforwardModule`,
  `AlgebraicGeometry.LocallyRingedSpace.Hom.higherDirectImage`,
  `AlgebraicGeometry.LocallyRingedSpace.Hom.higherDirectImageZeroIso`: module pushforward $f_*$,
  higher direct images $R^q f_*$, and the degree-zero canonical isomorphism $R^0 f_* \cong f_*$.
* `AlgebraicGeometry.LocallyRingedSpace.modulePresheaf`,
  `AlgebraicGeometry.LocallyRingedSpace.moduleHomPresheaf`,
  `AlgebraicGeometry.LocallyRingedSpace.moduleStalk`,
  `AlgebraicGeometry.LocallyRingedSpace.moduleStalkMap`: underlying abelian presheaves, stalks, and
  induced stalk homomorphisms of $\mathcal{O}_X$-modules.
* `AlgebraicGeometry.LocallyRingedSpace.Hom.isZero_higherDirectImage_of_isIso`,
  `AlgebraicGeometry.LocallyRingedSpace.Hom.epi_pushforwardModule_of_shortExact_of_isZero_r1`,
  `AlgebraicGeometry.LocallyRingedSpace.isLocallySurjective_of_epi_modules`,
  `AlgebraicGeometry.LocallyRingedSpace.surjective_moduleStalkMap_of_epi`,
  `AlgebraicGeometry.LocallyRingedSpace.Hom.surjective_stalk_pushforward_of_isZero_r1`:
  vanishing of higher direct images along isomorphisms, epimorphism of $f_*$ on short exact
  sequences with $R^1 f_* = 0$, local surjectivity, and stalkwise surjectivity.
* `TauCeti.AlgebraicGeometry.RelQLinearEquiv`: relative $\mathbb{Q}$-linear equivalence of
  $\mathbb{Q}$-Weil divisors modulo a submodule `triv`.
* `TauCeti.AlgebraicGeometry.exists_pnat_smul_eq_toRatWeilDivisor`: positive-integer denominator
  clearing from `RatWeilDivisor` to `WeilDivisor`.
* `TauCeti.AlgebraicGeometry.RelQLinearEquiv.pairing_eq`,
  `TauCeti.AlgebraicGeometry.RelQLinearEquiv.nonneg_iff`: invariance of $\mathbb{R}$-linear curve
  pairings and nonnegativity across `RelQLinearEquiv`.
* `TauCeti.AlgebraicGeometry.relQLinearEquiv_neg_smul_excess_sub_twist`: the crepant
  Kawamata–Viehweg twist identity in relative $\mathbb{Q}$-Weil divisor calculus.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace AlgebraicGeometry.LocallyRingedSpace

universe u

/-! ### 1. Sheaves of $\mathcal{O}_X$-Modules and Higher Direct Images on `LocallyRingedSpace` -/

/-- Coercion of a locally ringed space to its underlying bundled topological space `TopCat`,
matching `AlgebraicGeometry.Scheme.hasCoeToTopCat`. -/
@[instance_reducible]
def instCoeOutTopCat :
    CoeOut LocallyRingedSpace.{u} TopCat.{u} where
  coe X := X.carrier

scoped[AnalyticMinimalModel] attribute [instance]
  AlgebraicGeometry.LocallyRingedSpace.instCoeOutTopCat
open scoped AnalyticMinimalModel

/-- The underlying sheaf of rings (`RingCat`) of a locally ringed space `X`, obtained from
`X.sheaf` via `forget₂ CommRingCat RingCat`. -/
noncomputable def ringCatSheaf (X : LocallyRingedSpace.{u}) : TopCat.Sheaf RingCat.{u} X :=
  (sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj X.sheaf

/-- Definitional unfolding of `LocallyRingedSpace.ringCatSheaf`. -/
theorem ringCatSheaf_def (X : LocallyRingedSpace.{u}) :
    X.ringCatSheaf = (sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj X.sheaf := (rfl)

/-- The Grothendieck abelian category of sheaves of $\mathcal{O}_X$-modules on a locally ringed
space `X`. -/
abbrev Modules (X : LocallyRingedSpace.{u}) : Type (u + 1) :=
  SheafOfModules.{u} X.ringCatSheaf

/-- For every locally ringed space `X`, the Grothendieck abelian category `X.Modules` of sheaves of
$\mathcal{O}_X$-modules has enough injectives. -/
noncomputable instance instEnoughInjectivesModules (X : LocallyRingedSpace.{u}) :
    EnoughInjectives X.Modules :=
  IsGrothendieckAbelian.enoughInjectives

/-- Underlying presheaf morphism of `Hom.toRingCatSheafHom` along a morphism `f : Y ⟶ X` of locally
ringed spaces. -/
@[simp, grind =]
theorem Hom.toRingCatSheafHom_hom {Y X : LocallyRingedSpace.{u}} (f : Y ⟶ X) :
    f.toRingCatSheafHom.hom = Functor.whiskerRight f.c (forget₂ CommRingCat RingCat.{u}) := by
  rw [Hom.toRingCatSheafHom_def]

/-- Direct image (pushforward) functor $f_* : \mathrm{Mod}(\mathcal{O}_Y) \to
\mathrm{Mod}(\mathcal{O}_X)$ of sheaves of modules along a morphism `f : Y ⟶ X` of locally ringed
spaces. -/
noncomputable def Hom.pushforwardModule {Y X : LocallyRingedSpace.{u}} (f : Y ⟶ X) :
    Y.Modules ⥤ X.Modules :=
  SheafOfModules.pushforward.{u} f.toRingCatSheafHom

/-- Definitional unfolding of `Hom.pushforwardModule`. -/
theorem Hom.pushforwardModule_def {Y X : LocallyRingedSpace.{u}} (f : Y ⟶ X) :
    f.pushforwardModule = SheafOfModules.pushforward.{u} f.toRingCatSheafHom := (rfl)

/-- Module pushforward `f.pushforwardModule` along a morphism of locally ringed spaces is a right
adjoint (admitting module pullback as its left adjoint). -/
noncomputable instance instIsRightAdjointPushforwardModule
    {Y X : LocallyRingedSpace.{u}} (f : Y ⟶ X) :
    (f.pushforwardModule).IsRightAdjoint :=
  inferInstanceAs (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint

/-- Module pushforward `f.pushforwardModule` along a morphism of locally ringed spaces is an
additive functor. -/
noncomputable instance instAdditivePushforwardModule
    {Y X : LocallyRingedSpace.{u}} (f : Y ⟶ X) :
    (f.pushforwardModule).Additive :=
  let _ := preservesBinaryBiproducts_of_preservesBinaryProducts f.pushforwardModule
  Functor.additive_of_preservesBinaryBiproducts f.pushforwardModule

/-- Module pushforward `f.pushforwardModule` along a morphism of locally ringed spaces is left exact
(preserves all finite limits). -/
noncomputable instance instPreservesFiniteLimitsPushforwardModule
    {Y X : LocallyRingedSpace.{u}} (f : Y ⟶ X) :
    PreservesFiniteLimits f.pushforwardModule :=
  let _ := (Adjunction.ofIsRightAdjoint f.pushforwardModule).rightAdjoint_preservesLimits
  inferInstance

/-- The $q$-th higher direct image functor $R^q f_* : \mathrm{Mod}(\mathcal{O}_Y) \to
\mathrm{Mod}(\mathcal{O}_X)$ along a morphism `f : Y ⟶ X` of locally ringed spaces, defined as the
$q$-th right derived functor of `f.pushforwardModule`. -/
noncomputable def Hom.higherDirectImage {Y X : LocallyRingedSpace.{u}} (f : Y ⟶ X) (q : ℕ) :
    Y.Modules ⥤ X.Modules :=
  f.pushforwardModule.rightDerived q

/-- Definitional unfolding of `Hom.higherDirectImage`. -/
theorem Hom.higherDirectImage_def {Y X : LocallyRingedSpace.{u}} (f : Y ⟶ X) (q : ℕ) :
    f.higherDirectImage q = f.pushforwardModule.rightDerived q := (rfl)

/-- In degree $0$, the zeroth higher direct image $R^0 f_*$ is canonically isomorphic to the module
pushforward functor $f_*$, since $f_*$ is left exact. -/
noncomputable def Hom.higherDirectImageZeroIso {Y X : LocallyRingedSpace.{u}} (f : Y ⟶ X) :
    f.higherDirectImage 0 ≅ f.pushforwardModule :=
  f.pushforwardModule.rightDerivedZeroIsoSelf

/-- Definitional unfolding of `Hom.higherDirectImageZeroIso`. -/
theorem Hom.higherDirectImageZeroIso_def {Y X : LocallyRingedSpace.{u}} (f : Y ⟶ X) :
    f.higherDirectImageZeroIso = f.pushforwardModule.rightDerivedZeroIsoSelf := (rfl)

/-- The underlying presheaf of abelian groups of a sheaf of $\mathcal{O}_X$-modules `M` on a locally
ringed space `X`. -/
noncomputable def modulePresheaf {X : LocallyRingedSpace.{u}} (M : X.Modules) :
    TopCat.Presheaf Ab.{u} X :=
  M.val.presheaf

/-- Definitional unfolding of `modulePresheaf`. -/
theorem modulePresheaf_def {X : LocallyRingedSpace.{u}} (M : X.Modules) :
    modulePresheaf M = M.val.presheaf := (rfl)

/-- The morphism of underlying abelian presheaves induced by a morphism `φ : M ⟶ N` of sheaves of
$\mathcal{O}_X$-modules. -/
noncomputable def moduleHomPresheaf {X : LocallyRingedSpace.{u}} {M N : X.Modules} (φ : M ⟶ N) :
    modulePresheaf M ⟶ modulePresheaf N :=
  (SheafOfModules.forget X.ringCatSheaf ⋙ PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map φ

/-- Definitional unfolding of `moduleHomPresheaf`. -/
theorem moduleHomPresheaf_def {X : LocallyRingedSpace.{u}} {M N : X.Modules} (φ : M ⟶ N) :
    moduleHomPresheaf φ =
      (SheafOfModules.forget X.ringCatSheaf ⋙
        PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map φ := (rfl)

/-- `moduleHomPresheaf` sends the identity morphism of an $\mathcal{O}_X$-module `M` to the
identity morphism of `modulePresheaf M`. -/
@[simp, grind =]
theorem moduleHomPresheaf_id {X : LocallyRingedSpace.{u}} (M : X.Modules) :
    moduleHomPresheaf (𝟙 M) = 𝟙 (modulePresheaf M) :=
  (SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map_id M

/-- `moduleHomPresheaf` respects composition of morphisms of sheaves of $\mathcal{O}_X$-modules. -/
@[simp, grind =]
theorem moduleHomPresheaf_comp {X : LocallyRingedSpace.{u}} {M N K : X.Modules}
    (φ : M ⟶ N) (ψ : N ⟶ K) :
    moduleHomPresheaf (φ ≫ ψ) = moduleHomPresheaf φ ≫ moduleHomPresheaf ψ :=
  (SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map_comp φ ψ

/-- `moduleHomPresheaf` sends the zero morphism between sheaves of $\mathcal{O}_X$-modules to the
zero morphism of underlying abelian presheaves. -/
@[simp, grind =]
theorem moduleHomPresheaf_zero {X : LocallyRingedSpace.{u}} (M N : X.Modules) :
    moduleHomPresheaf (0 : M ⟶ N) = 0 :=
  (SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map_zero M N

/-- The stalk $\mathcal{M}_x \in \mathrm{Ab}$ of a sheaf of $\mathcal{O}_X$-modules `M` at a point
`x : X`. -/
noncomputable def moduleStalk (X : LocallyRingedSpace.{u}) (M : X.Modules) (x : X) : Ab.{u} :=
  (modulePresheaf M).stalk x

/-- Definitional unfolding of `moduleStalk`. -/
theorem moduleStalk_def (X : LocallyRingedSpace.{u}) (M : X.Modules) (x : X) :
    X.moduleStalk M x = (modulePresheaf M).stalk x := (rfl)

/-- The stalk homomorphism $\varphi_x : \mathcal{M}_x \to \mathcal{N}_x$ in `Ab` induced at `x : X`
by a morphism `φ : M ⟶ N` of sheaves of $\mathcal{O}_X$-modules. -/
noncomputable def moduleStalkMap {X : LocallyRingedSpace.{u}} {M N : X.Modules}
    (φ : M ⟶ N) (x : X) :
    X.moduleStalk M x ⟶ X.moduleStalk N x :=
  (TopCat.Presheaf.stalkFunctor Ab.{u} x).map (moduleHomPresheaf φ)

/-- Definitional unfolding of `moduleStalkMap`. -/
theorem moduleStalkMap_def {X : LocallyRingedSpace.{u}} {M N : X.Modules} (φ : M ⟶ N) (x : X) :
    moduleStalkMap φ x = (TopCat.Presheaf.stalkFunctor Ab.{u} x).map (moduleHomPresheaf φ) := (rfl)

/-- The stalk homomorphism `moduleStalkMap` at `x : X` sends the identity morphism of an
$\mathcal{O}_X$-module `M` to the identity homomorphism on `X.moduleStalk M x`. -/
@[simp, grind =]
theorem moduleStalkMap_id {X : LocallyRingedSpace.{u}} (M : X.Modules) (x : X) :
    moduleStalkMap (𝟙 M) x = 𝟙 (X.moduleStalk M x) := by
  change (TopCat.Presheaf.stalkFunctor Ab.{u} x).map (moduleHomPresheaf (𝟙 M)) =
    𝟙 ((TopCat.Presheaf.stalkFunctor Ab.{u} x).obj (modulePresheaf M))
  rw [moduleHomPresheaf_id, CategoryTheory.Functor.map_id]

/-- The stalk homomorphism `moduleStalkMap` at `x : X` respects composition of morphisms of
sheaves of $\mathcal{O}_X$-modules. -/
@[simp, grind =]
theorem moduleStalkMap_comp {X : LocallyRingedSpace.{u}} {M N K : X.Modules}
    (φ : M ⟶ N) (ψ : N ⟶ K) (x : X) :
    moduleStalkMap (φ ≫ ψ) x = moduleStalkMap φ x ≫ moduleStalkMap ψ x := by
  change (TopCat.Presheaf.stalkFunctor Ab.{u} x).map (moduleHomPresheaf (φ ≫ ψ)) =
    (TopCat.Presheaf.stalkFunctor Ab.{u} x).map (moduleHomPresheaf φ) ≫
      (TopCat.Presheaf.stalkFunctor Ab.{u} x).map (moduleHomPresheaf ψ)
  rw [moduleHomPresheaf_comp, CategoryTheory.Functor.map_comp]

/-- The stalk homomorphism `moduleStalkMap` at `x : X` sends the zero morphism between sheaves of
$\mathcal{O}_X$-modules to the zero homomorphism on stalks. -/
@[simp, grind =]
theorem moduleStalkMap_zero {X : LocallyRingedSpace.{u}} (M N : X.Modules) (x : X) :
    moduleStalkMap (0 : M ⟶ N) x = 0 := by
  change (TopCat.Presheaf.stalkFunctor Ab.{u} x).map (moduleHomPresheaf (0 : M ⟶ N)) = 0
  rw [moduleHomPresheaf_zero, CategoryTheory.Functor.map_zero]

/-! ### 2. Homological Vanishing, Connecting Epimorphisms, and Stalk Surjectivity -/

section HomologicalAndStalks

private noncomputable def pushforwardModuleIdIso (X : LocallyRingedSpace.{u}) :
    (𝟙 X : X ⟶ X).pushforwardModule ≅ 𝟭 X.Modules :=
  SheafOfModules.pushforwardCongr
    (Sheaf.hom_ext <| by
      rw [Hom.toRingCatSheafHom_def]
      exact NatTrans.ext (funext fun U ↦
        (forget₂ CommRingCat RingCat.{u}).map_id (X.presheaf.obj U))) ≪≫
    SheafOfModules.pushforwardId X.ringCatSheaf

private noncomputable def pushforwardModuleCompIso {Z Y X : LocallyRingedSpace.{u}}
    (g : Z ⟶ Y) (f : Y ⟶ X) :
    g.pushforwardModule ⋙ f.pushforwardModule ≅ (g ≫ f).pushforwardModule :=
  SheafOfModules.pushforwardComp f.toRingCatSheafHom g.toRingCatSheafHom ≪≫
    SheafOfModules.pushforwardCongr (Sheaf.hom_ext <| by
      rw [Hom.toRingCatSheafHom_def, Hom.toRingCatSheafHom_def, Hom.toRingCatSheafHom_def]
      exact NatTrans.ext (funext fun U ↦
        ((forget₂ CommRingCat RingCat.{u}).map_comp (f.c.app U)
          (g.c.app (op ((Opens.map f.base).obj U.unop)))).symm))

private noncomputable def pushforwardModuleCongrIso {Y X : LocallyRingedSpace.{u}}
    {f g : Y ⟶ X} (h : f = g) :
    f.pushforwardModule ≅ g.pushforwardModule := by
  subst h
  exact Iso.refl _

/-- **Vanishing of higher direct images along an isomorphism.** If `f : Y ⟶ X` is an isomorphism of
locally ringed spaces, then `f.pushforwardModule` is an equivalence of abelian categories (hence
exact), so $R^q f_* \mathcal{M} = 0$ for every $\mathcal{O}_Y$-module `M` and every $q > 0$. -/
theorem Hom.isZero_higherDirectImage_of_isIso {Y X : LocallyRingedSpace.{u}}
    (f : Y ⟶ X) [IsIso f] (M : Y.Modules) {q : ℕ} (hq : 0 < q) :
    Limits.IsZero ((f.higherDirectImage q).obj M) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  let uIso : 𝟭 Y.Modules ≅ f.pushforwardModule ⋙ (inv f).pushforwardModule :=
    (pushforwardModuleIdIso Y).symm ≪≫
      (pushforwardModuleCongrIso (IsIso.hom_inv_id f)).symm ≪≫
      (pushforwardModuleCompIso f (inv f)).symm
  let cIso : (inv f).pushforwardModule ⋙ f.pushforwardModule ≅ 𝟭 X.Modules :=
    pushforwardModuleCompIso (inv f) f ≪≫
      pushforwardModuleCongrIso (IsIso.inv_hom_id f) ≪≫
      pushforwardModuleIdIso X
  let _ : f.pushforwardModule.IsEquivalence :=
    (CategoryTheory.Equivalence.mk f.pushforwardModule (inv f).pushforwardModule
      uIso cIso).isEquivalence_functor
  exact f.pushforwardModule.isZero_rightDerived_succ M k

/-- **Connecting epimorphism under $R^1 f_* = 0$.** Given a morphism `f : Y ⟶ X` of locally ringed
spaces and a short exact sequence
$0 \to S.X_1 \xrightarrow{S.f} S.X_2 \xrightarrow{S.g} S.X_3 \to 0$ of sheaves of
$\mathcal{O}_Y$-modules, if $R^1 f_* S.X_1$ is zero, then the pushed-forward morphism
$f_* S.g : f_* S.X_2 \to f_* S.X_3$ is an epimorphism in `X.Modules`. -/
theorem Hom.epi_pushforwardModule_of_shortExact_of_isZero_r1
    {Y X : LocallyRingedSpace.{u}} (f : Y ⟶ X) {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) (hvan : Limits.IsZero ((f.higherDirectImage 1).obj S.X₁)) :
    Epi (f.pushforwardModule.map S.g) := by
  let G := f.pushforwardModule
  let ι : S.X₂ ⟶ Injective.under S.X₂ := Injective.ι S.X₂
  let _ : Mono S.f := hS.mono_f
  let _ : Mono (S.f ≫ ι) := mono_comp S.f ι
  let T : ShortComplex Y.Modules :=
    ShortComplex.mk (S.f ≫ ι) (cokernel.π (S.f ≫ ι)) (cokernel.condition _)
  have hT : T.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact (S.f ≫ ι)
      mono_f := inferInstance
      epi_g := inferInstance }
  have _ : Epi (G.map T.g) := (G.epi_map_g_iff_isZero_rightDerived_one hT).2 hvan
  let c₁ : CokernelCofork S.f := CokernelCofork.ofπ S.g S.zero
  let c₂ : CokernelCofork (S.f ≫ ι) := CokernelCofork.ofπ T.g T.zero
  let c₃ : CokernelCofork ι := CokernelCofork.ofπ (cokernel.π ι) (cokernel.condition ι)
  let u : S.X₃ ⟶ T.X₃ := hS.gIsCokernel.desc (CokernelCofork.ofπ (ι ≫ T.g) (by
    rw [← Category.assoc]
    exact T.zero))
  have hu : S.g ≫ u = ι ≫ T.g := hS.gIsCokernel.fac _ .one
  let v : T.X₃ ⟶ cokernel ι := cokernel.desc (S.f ≫ ι) (cokernel.π ι)
    (by rw [Category.assoc, cokernel.condition, comp_zero])
  have hv : T.g ≫ v = cokernel.π ι := cokernel.π_desc _ _ _
  have huv : u ≫ v = 0 := TauCeti.comp_eq_zero_of_epi hS.epi_g (cokernel.condition ι) hu hv
  have hU : (ShortComplex.mk u v huv).ShortExact :=
    TauCeti.shortExact_of_isColimit_cokernelCofork (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
      rfl inferInstance hS.gIsCokernel (cokernelIsCokernel _) (cokernelIsCokernel _) hu hv
  rw [epi_iff_surjective_up_to_refinements]
  intro A x
  have hxv : (x ≫ G.map u) ≫ G.map v = 0 := by
    rw [Category.assoc, ← G.map_comp, huv, G.map_zero, comp_zero]
  obtain ⟨A₁, π₁, _, y, hy⟩ := surjective_up_to_refinements_of_epi (G.map T.g) (x ≫ G.map u)
  have hy0 : y ≫ G.map (cokernel.π ι) = 0 := by
    rw [← hv, G.map_comp, ← Category.assoc, ← hy, Category.assoc, hxv, comp_zero]
  have hιG : (ShortComplex.mk (G.map ι) (G.map (cokernel.π ι))
      (by rw [← G.map_comp, cokernel.condition, G.map_zero])).Exact :=
    (ShortComplex.cokernelSequence_exact ι).map_of_mono_of_preservesKernel G inferInstance
      inferInstance
  obtain ⟨A₂, π₂, _, z, hz⟩ := hιG.exact_up_to_refinements y hy0
  refine ⟨A₂, π₂ ≫ π₁, epi_comp _ _, z, ?_⟩
  let _ : Mono (G.map u) := by
    have _ : Mono u := hU.mono_f
    infer_instance
  apply (cancel_mono (G.map u)).mp
  have hGu : G.map S.g ≫ G.map u = G.map ι ≫ G.map T.g := by
    rw [← G.map_comp, hu, G.map_comp]
  have hz' : π₂ ≫ y = z ≫ G.map ι := hz
  calc
    ((π₂ ≫ π₁) ≫ x) ≫ G.map u = π₂ ≫ (π₁ ≫ x ≫ G.map u) := by simp [Category.assoc]
    _ = (π₂ ≫ y) ≫ G.map T.g := by rw [hy, Category.assoc]
    _ = z ≫ (G.map ι ≫ G.map T.g) := by rw [hz', Category.assoc]
    _ = (z ≫ G.map S.g) ≫ G.map u := by rw [← hGu, Category.assoc]

/-- **Local surjectivity of module epimorphisms.** Every epimorphism `φ : M ⟶ N` in `X.Modules`
induces a locally surjective morphism of underlying abelian presheaves. -/
theorem isLocallySurjective_of_epi_modules {X : LocallyRingedSpace.{u}}
    {M N : X.Modules} (φ : M ⟶ N) [Epi φ] :
    TopCat.Presheaf.IsLocallySurjective (moduleHomPresheaf φ) := by
  let _ : Epi ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).map φ) :=
    Functor.map_epi (SheafOfModules.toSheaf.{u} X.ringCatSheaf) φ
  exact (TopCat.Sheaf.isLocallySurjective_iff_epi
    ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).map φ)).mpr inferInstance

/-- **Stalk surjectivity of module epimorphisms.** Every epimorphism `φ : M ⟶ N` in `X.Modules`
induces a surjective group homomorphism $\mathcal{M}_x \to \mathcal{N}_x$ at every point `x : X`. -/
theorem surjective_moduleStalkMap_of_epi {X : LocallyRingedSpace.{u}}
    {M N : X.Modules} (φ : M ⟶ N) [Epi φ] (x : X) :
    Function.Surjective (moduleStalkMap φ x) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks (moduleHomPresheaf φ)).mp
    (isLocallySurjective_of_epi_modules φ) x

/-- **Stalk surjectivity of pushed-forward quotients under $R^1 f_* = 0$.** For any morphism
`f : Y ⟶ X` of locally ringed spaces and any short exact sequence
$0 \to S.X_1 \to S.X_2 \to S.X_3 \to 0$ in `Y.Modules` with $R^1 f_* S.X_1 = 0$, the induced map
on stalks $(f_* S.X_2)_x \to (f_* S.X_3)_x$ is surjective at every point `x : X`. -/
theorem Hom.surjective_stalk_pushforward_of_isZero_r1 {Y X : LocallyRingedSpace.{u}}
    (f : Y ⟶ X) {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    (hvan : Limits.IsZero ((f.higherDirectImage 1).obj S.X₁)) (x : X) :
    Function.Surjective (moduleStalkMap (f.pushforwardModule.map S.g) x) := by
  let _ : Epi (f.pushforwardModule.map S.g) :=
    f.epi_pushforwardModule_of_shortExact_of_isZero_r1 hS hvan
  exact surjective_moduleStalkMap_of_epi (f.pushforwardModule.map S.g) x

end HomologicalAndStalks

/-! ### 3. Non-Tautology Witnesses on `holomorphicLocallyRingedSpace ℂ ℂ` -/

section HolomorphicWitnesses

/-- On the complex manifold $\mathbb{C}$ viewed as `holomorphicLocallyRingedSpace ℂ ℂ`, the stalk
at `0 : ℂ` of the rank-one free $\mathcal{O}_{\mathbb{C}}$-module `SheafOfModules.unit` is
nontrivial. -/
theorem nontrivial_moduleStalk_holomorphic_unit :
    let X := holomorphicLocallyRingedSpace ℂ ℂ
    let U : X.Modules := SheafOfModules.unit.{0} X.ringCatSheaf
    Nontrivial (X.moduleStalk U (0 : ℂ)) := by
  intro X U
  let x₀ : X := (0 : ℂ)
  let c : Cocone ((OpenNhds.inclusion x₀).op ⋙ modulePresheaf U) :=
    { pt := AddCommGrpCat.of ℂ
      ι :=
        { app := fun V ↦ AddCommGrpCat.ofHom
            { toFun := fun f : X.presheaf.obj (op (unop V).1) ↦ f ⟨0, (unop V).2⟩
              map_zero' := rfl
              map_add' := fun _ _ ↦ rfl }
          naturality := fun _ _ _ ↦ rfl } }
  let evHom : X.moduleStalk U x₀ ⟶ AddCommGrpCat.of ℂ :=
    colimit.desc ((OpenNhds.inclusion x₀).op ⋙ modulePresheaf U) c
  have hcomp : (modulePresheaf U).germ ⊤ x₀ trivial ≫ evHom = c.ι.app (op ⟨⊤, trivial⟩) :=
    colimit.ι_desc c (op ⟨⊤, trivial⟩)
  let s1 : (modulePresheaf U).obj (op ⊤) := holomorphicConstSectionHom ℂ ℂ 1
  have h1 : evHom ((modulePresheaf U).germ ⊤ x₀ trivial s1) = 1 := by
    have ha := congrArg (fun g : (modulePresheaf U).obj (op ⊤) ⟶ AddCommGrpCat.of ℂ ↦ g s1) hcomp
    exact ha.trans (holomorphicConstSectionHom_apply 1 ⟨0, trivial⟩)
  have h0 : evHom 0 = 0 := map_zero evHom.hom
  exact ⟨⟨(modulePresheaf U).germ ⊤ x₀ trivial s1, 0, fun heq ↦
    one_ne_zero (h1.symm.trans ((congrArg evHom heq).trans h0))⟩⟩

/-- Positive stalk-surjectivity witness on `holomorphicLocallyRingedSpace ℂ ℂ`: the identity
endomorphism of the unit $\mathcal{O}_{\mathbb{C}}$-module induces a surjective map on the
nontrivial stalk at `0 : ℂ`. -/
theorem surjective_moduleStalkMap_id_holomorphic_unit :
    let X := holomorphicLocallyRingedSpace ℂ ℂ
    let U : X.Modules := SheafOfModules.unit.{0} X.ringCatSheaf
    Function.Surjective (moduleStalkMap (𝟙 U) (0 : ℂ)) := by
  intro X U
  exact surjective_moduleStalkMap_of_epi (𝟙 U) (0 : ℂ)

/-- Positive $R^1$ vanishing witness on `holomorphicLocallyRingedSpace ℂ ℂ`: the first higher
direct image of the unit $\mathcal{O}_{\mathbb{C}}$-module along the identity morphism of
`holomorphicLocallyRingedSpace ℂ ℂ` vanishes. -/
theorem isZero_higherDirectImage_one_id_holomorphic_unit :
    let X := holomorphicLocallyRingedSpace ℂ ℂ
    let U : X.Modules := SheafOfModules.unit.{0} X.ringCatSheaf
    Limits.IsZero (((𝟙 X : X ⟶ X).higherDirectImage 1).obj U) := by
  intro X U
  exact Hom.isZero_higherDirectImage_of_isIso (𝟙 X) U Nat.one_pos

/-- Negative stalk-surjectivity witness on `holomorphicLocallyRingedSpace ℂ ℂ`: the zero
endomorphism of the unit $\mathcal{O}_{\mathbb{C}}$-module is not surjective on the stalk at
`0 : ℂ`. -/
theorem not_surjective_moduleStalkMap_zero_holomorphic_unit :
    let X := holomorphicLocallyRingedSpace ℂ ℂ
    let U : X.Modules := SheafOfModules.unit.{0} X.ringCatSheaf
    ¬ Function.Surjective (moduleStalkMap (0 : U ⟶ U) (0 : ℂ)) := by
  intro X U hsurj
  have : Nontrivial (X.moduleStalk U (0 : ℂ)) := nontrivial_moduleStalk_holomorphic_unit
  obtain ⟨a, b, hab⟩ := exists_pair_ne (X.moduleStalk U (0 : ℂ))
  obtain ⟨x, hx⟩ := hsurj a
  obtain ⟨y, hy⟩ := hsurj b
  rw [moduleStalkMap_zero] at hx hy
  exact hab (hx.symm.trans hy)

/-- Negative epimorphism witness on `holomorphicLocallyRingedSpace ℂ ℂ`: the zero endomorphism of
the unit $\mathcal{O}_{\mathbb{C}}$-module is not an epimorphism in `X.Modules`. -/
theorem not_epi_zero_holomorphic_unit :
    let X := holomorphicLocallyRingedSpace ℂ ℂ
    let U : X.Modules := SheafOfModules.unit.{0} X.ringCatSheaf
    ¬ Epi (0 : U ⟶ U) := by
  intro X U hepi
  exact not_surjective_moduleStalkMap_zero_holomorphic_unit
    (@surjective_moduleStalkMap_of_epi X U U 0 hepi (0 : ℂ))

end HolomorphicWitnesses

end AlgebraicGeometry.LocallyRingedSpace

namespace TauCeti.AlgebraicGeometry

noncomputable section

/-! ### 4. Relative $\mathbb{Q}$-Linear Equivalence and Crepant Kawamata–Viehweg Twists -/

section RelQLinearEquiv

/-- Two $\mathbb{Q}$-Weil divisors $D_1, D_2 \in \mathrm{Div}_{\mathbb{Q}}(J)$ are *relatively
$\mathbb{Q}$-linearly equivalent* modulo a $\mathbb{Q}$-submodule `triv` of relatively trivial
divisors (denoted $D_1 \sim_{\mathbb{Q}, f} D_2$) when $D_1 - D_2 \in \mathrm{triv}$. -/
def RelQLinearEquiv {J : Type*} (triv : Submodule ℚ (RatWeilDivisor J))
    (D₁ D₂ : RatWeilDivisor J) : Prop :=
  D₁ - D₂ ∈ triv

/-- Characterization of `RelQLinearEquiv` via membership of `D₁ - D₂` in `triv`. -/
@[simp, grind =]
lemma relQLinearEquiv_iff {J : Type*} {triv : Submodule ℚ (RatWeilDivisor J)}
    {D₁ D₂ : RatWeilDivisor J} :
    RelQLinearEquiv triv D₁ D₂ ↔ D₁ - D₂ ∈ triv := Iff.rfl

/-- Relative $\mathbb{Q}$-linear equivalence modulo `triv` is reflexive. -/
@[refl]
lemma relQLinearEquiv_refl {J : Type*} (triv : Submodule ℚ (RatWeilDivisor J))
    (D : RatWeilDivisor J) :
    RelQLinearEquiv triv D D := by
  rw [relQLinearEquiv_iff, sub_self]
  exact triv.zero_mem

/-- Relative $\mathbb{Q}$-linear equivalence modulo `triv` is symmetric. -/
lemma RelQLinearEquiv.symm {J : Type*} {triv : Submodule ℚ (RatWeilDivisor J)}
    {D₁ D₂ : RatWeilDivisor J} (h : RelQLinearEquiv triv D₁ D₂) :
    RelQLinearEquiv triv D₂ D₁ := by
  rw [relQLinearEquiv_iff, ← neg_sub]
  exact triv.neg_mem h

/-- Relative $\mathbb{Q}$-linear equivalence modulo `triv` is transitive. -/
lemma RelQLinearEquiv.trans {J : Type*} {triv : Submodule ℚ (RatWeilDivisor J)}
    {D₁ D₂ D₃ : RatWeilDivisor J}
    (h₁₂ : RelQLinearEquiv triv D₁ D₂) (h₂₃ : RelQLinearEquiv triv D₂ D₃) :
    RelQLinearEquiv triv D₁ D₃ := by
  rw [relQLinearEquiv_iff, ← sub_add_sub_cancel D₁ D₂ D₃]
  exact triv.add_mem h₁₂ h₂₃

/-- Relative $\mathbb{Q}$-linear equivalence modulo `triv` is compatible with addition. -/
lemma RelQLinearEquiv.add {J : Type*} {triv : Submodule ℚ (RatWeilDivisor J)}
    {D₁ D₂ E₁ E₂ : RatWeilDivisor J}
    (hD : RelQLinearEquiv triv D₁ D₂) (hE : RelQLinearEquiv triv E₁ E₂) :
    RelQLinearEquiv triv (D₁ + E₁) (D₂ + E₂) := by
  rw [relQLinearEquiv_iff, add_sub_add_comm]
  exact triv.add_mem hD hE

/-- Relative $\mathbb{Q}$-linear equivalence modulo `triv` is compatible with subtraction. -/
lemma RelQLinearEquiv.sub {J : Type*} {triv : Submodule ℚ (RatWeilDivisor J)}
    {D₁ D₂ E₁ E₂ : RatWeilDivisor J}
    (hD : RelQLinearEquiv triv D₁ D₂) (hE : RelQLinearEquiv triv E₁ E₂) :
    RelQLinearEquiv triv (D₁ - E₁) (D₂ - E₂) := by
  rw [relQLinearEquiv_iff, sub_sub_sub_comm]
  exact triv.sub_mem hD hE

/-- Relative $\mathbb{Q}$-linear equivalence modulo `triv` is compatible with $\mathbb{Q}$-scalar
multiplication. -/
lemma RelQLinearEquiv.smul {J : Type*} {triv : Submodule ℚ (RatWeilDivisor J)}
    {D₁ D₂ : RatWeilDivisor J} (c : ℚ) (hD : RelQLinearEquiv triv D₁ D₂) :
    RelQLinearEquiv triv (c • D₁) (c • D₂) := by
  rw [relQLinearEquiv_iff, ← smul_sub]
  exact triv.smul_mem c hD

/-- **Clearing denominators for $\mathbb{Q}$-Weil divisors.** Every $\mathbb{Q}$-Weil divisor
$L \in \mathrm{Div}_{\mathbb{Q}}(J)$ admits a positive integer $m \ge 1$ and an integral Weil
divisor $L_{\mathbb{Z}} \in \mathrm{Div}(J)$ such that $m \cdot L$ equals the cast of
$L_{\mathbb{Z}}$ in $\mathrm{Div}_{\mathbb{Q}}(J)$. -/
theorem exists_pnat_smul_eq_toRatWeilDivisor {J : Type*} (L : RatWeilDivisor J) :
    ∃ (m : ℕ) (LZ : WeilDivisor J), 1 ≤ m ∧ (m : ℚ) • L = WeilDivisor.toRatWeilDivisor LZ := by
  classical
  let m : ℕ := L.support.prod fun j ↦ (L j).den
  have hm_pos : 0 < m := Finset.prod_pos fun j _ ↦ (L j).pos
  have hm_dvd : ∀ j : J, (L j).den ∣ m := fun j ↦ by
    by_cases hj : j ∈ L.support
    · exact Finset.dvd_prod_of_mem (fun k ↦ (L k).den) hj
    · have hj0 : L j = 0 := Finsupp.notMem_support_iff.mp hj
      rw [hj0, Rat.zero_den]
      exact one_dvd m
  let LZ : WeilDivisor J :=
    Finsupp.onFinset L.support (fun j ↦ (L j).num * ↑(m / (L j).den)) fun j hj ↦ by
      by_contra hmem
      have hj0 : L j = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hj0, Rat.zero_num, zero_mul] at hj
      exact hj rfl
  refine ⟨m, LZ, hm_pos, ?_⟩
  apply Finsupp.ext; intro j
  rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, WeilDivisor.toRatWeilDivisor_apply,
    Finsupp.onFinset_apply, Int.cast_mul, Int.cast_natCast]
  obtain ⟨k, hk⟩ := hm_dvd j
  have hk_div : m / (L j).den = k := by
    rw [hk, Nat.mul_div_cancel_left k (L j).pos]
  have hnum : (L j).den * L j = (L j).num := by
    rw [mul_comm, Rat.mul_den_eq_num]
  rw [hk_div, hk, Nat.cast_mul, mul_comm ((L j).den : ℚ) (k : ℚ), mul_assoc, hnum, mul_comm]

/-- **Invariance of curve pairings under relative $\mathbb{Q}$-linear equivalence.** Any
$\mathbb{R}$-linear functional $\gamma : \mathrm{Div}_{\mathbb{R}}(J) \to \mathbb{R}$ (such as
intersection with a curve contracted by $f$) that vanishes on `triv` assigns equal values to
relatively $\mathbb{Q}$-linearly equivalent $\mathbb{Q}$-Weil divisors. -/
theorem RelQLinearEquiv.pairing_eq {J : Type*} {triv : Submodule ℚ (RatWeilDivisor J)}
    {D₁ D₂ : RatWeilDivisor J} (h : RelQLinearEquiv triv D₁ D₂)
    {γ : RealWeilDivisor J →ₗ[ℝ] ℝ}
    (hγ : ∀ L ∈ triv, γ (RatWeilDivisor.toRealWeilDivisor L) = 0) :
    γ (RatWeilDivisor.toRealWeilDivisor D₁) = γ (RatWeilDivisor.toRealWeilDivisor D₂) := by
  have hsub : γ (RatWeilDivisor.toRealWeilDivisor (D₁ - D₂)) = 0 := hγ (D₁ - D₂) h
  rw [map_sub, map_sub, sub_eq_zero] at hsub
  exact hsub

/-- **Invariance of relative nefness / nonnegativity under `RelQLinearEquiv`.** If an
$\mathbb{R}$-linear functional $\gamma : \mathrm{Div}_{\mathbb{R}}(J) \to \mathbb{R}$ vanishes on
`triv`, then $\gamma(D_1) \ge 0$ if and only if $\gamma(D_2) \ge 0$ whenever $D_1$ and $D_2$ are
relatively $\mathbb{Q}$-linearly equivalent modulo `triv`. -/
theorem RelQLinearEquiv.nonneg_iff {J : Type*} {triv : Submodule ℚ (RatWeilDivisor J)}
    {D₁ D₂ : RatWeilDivisor J} (h : RelQLinearEquiv triv D₁ D₂)
    {γ : RealWeilDivisor J →ₗ[ℝ] ℝ}
    (hγ : ∀ L ∈ triv, γ (RatWeilDivisor.toRealWeilDivisor L) = 0) :
    0 ≤ γ (RatWeilDivisor.toRealWeilDivisor D₁) ↔
      0 ≤ γ (RatWeilDivisor.toRealWeilDivisor D₂) := by
  rw [h.pairing_eq hγ]

/-- **Crepant Kawamata–Viehweg twist identity.** Suppose $m \in \mathbb{Q}$ is nonzero, the crepant
relation $K_Y + T + \Gamma + \mathrm{exc} \in \mathrm{triv}$ holds modulo `triv`, and
$\Theta \sim_{\mathbb{Q}, \mathrm{triv}} \Gamma - \frac{a}{m} E$. Then
$-m \cdot \mathrm{exc} - a E - T \sim_{\mathbb{Q}, \mathrm{triv}}
  K_Y + \Theta + (m - 1)\Bigl(K_Y + T + \Gamma - \frac{a}{m} E\Bigr).$ -/
theorem relQLinearEquiv_neg_smul_excess_sub_twist {J : Type*}
    {triv : Submodule ℚ (RatWeilDivisor J)}
    {KY TQ ΓQ excQ EQ ΘQ : RatWeilDivisor J} {m a : ℚ} (hm : m ≠ 0)
    (hcrepant : KY + TQ + ΓQ + excQ ∈ triv)
    (hΘ : RelQLinearEquiv triv ΘQ (ΓQ - (a / m) • EQ)) :
    RelQLinearEquiv triv (-(m • excQ) - a • EQ - TQ)
      (KY + ΘQ + (m - 1) • (KY + TQ + ΓQ - (a / m) • EQ)) := by
  rw [relQLinearEquiv_iff]
  have haE : a • EQ = m • ((a / m) • EQ) := by
    rw [← mul_smul, mul_div_cancel₀ a hm]
  have heq : (-(m • excQ) - a • EQ - TQ) -
        (KY + ΘQ + (m - 1) • (KY + TQ + ΓQ - (a / m) • EQ)) =
      -(m • (KY + TQ + ΓQ + excQ)) - (ΘQ - (ΓQ - (a / m) • EQ)) := by
    rw [haE, sub_smul, one_smul]
    simp only [smul_add, smul_sub]
    abel
  rw [heq]
  exact triv.sub_mem (triv.neg_mem (triv.smul_mem m hcrepant)) hΘ

end RelQLinearEquiv

/-! ### 5. Non-Tautology `[Nontrivial]` Witnesses on `RatWeilDivisor (Fin 2)` -/

section RelQLinearEquivWitnesses

/-- `RatWeilDivisor (Fin 2)` is nontrivial. -/
scoped instance instNontrivialRatWeilDivisorFinTwo : Nontrivial (RatWeilDivisor (Fin 2)) := by
  refine ⟨⟨Finsupp.single 0 1, 0, fun h ↦ ?_⟩⟩
  have h0 := DFunLike.congr_fun h 0
  simp at h0

/-- The proper nontrivial $\mathbb{Q}$-submodule of `RatWeilDivisor (Fin 2)` spanned by
$[0] - [1]$, modeling principal divisors along a contraction identifying the two components in
degree zero. -/
def finTwoDiagonalTrivSubmodule : Submodule ℚ (RatWeilDivisor (Fin 2)) :=
  Submodule.span ℚ {Finsupp.single (0 : Fin 2) (1 : ℚ) - Finsupp.single (1 : Fin 2) (1 : ℚ)}

/-- Definitional unfolding of `finTwoDiagonalTrivSubmodule`. -/
lemma finTwoDiagonalTrivSubmodule_def :
    finTwoDiagonalTrivSubmodule =
      Submodule.span ℚ
        {Finsupp.single (0 : Fin 2) (1 : ℚ) - Finsupp.single (1 : Fin 2) (1 : ℚ)} := (rfl)

/-- Positive non-trivial witness for `RelQLinearEquiv` on `RatWeilDivisor (Fin 2)`: the distinct
divisors $[0]$ and $[1]$ are relatively $\mathbb{Q}$-linearly equivalent modulo
`finTwoDiagonalTrivSubmodule`. -/
theorem relQLinearEquiv_finTwo_positive_witness :
    Finsupp.single (0 : Fin 2) (1 : ℚ) ≠ Finsupp.single (1 : Fin 2) (1 : ℚ) ∧
      RelQLinearEquiv finTwoDiagonalTrivSubmodule
        (Finsupp.single (0 : Fin 2) (1 : ℚ)) (Finsupp.single (1 : Fin 2) (1 : ℚ)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := DFunLike.congr_fun h 0
    simp at h0
  · rw [relQLinearEquiv_iff, finTwoDiagonalTrivSubmodule_def]
    exact Submodule.subset_span rfl

/-- Negative non-tautology witness for `RelQLinearEquiv` on `RatWeilDivisor (Fin 2)`: $[0]$ is not
relatively $\mathbb{Q}$-linearly equivalent to $0$ modulo `finTwoDiagonalTrivSubmodule`. -/
theorem not_relQLinearEquiv_finTwo_negative_witness :
    ¬ RelQLinearEquiv finTwoDiagonalTrivSubmodule (Finsupp.single (0 : Fin 2) (1 : ℚ)) 0 := by
  rw [relQLinearEquiv_iff, sub_zero, finTwoDiagonalTrivSubmodule_def,
    Submodule.mem_span_singleton]
  rintro ⟨c, hc⟩
  have h0 := DFunLike.congr_fun hc 0
  have h1 := DFunLike.congr_fun hc 1
  have h10 : Finsupp.single (1 : Fin 2) (1 : ℚ) 0 = 0 :=
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)
  have h01 : Finsupp.single (0 : Fin 2) (1 : ℚ) 1 = 0 :=
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)
  simp only [Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Finsupp.single_eq_same, h10, h01] at h0 h1
  linarith

end RelQLinearEquivWitnesses

end

end TauCeti.AlgebraicGeometry
