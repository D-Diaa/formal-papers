module

public import PaperLib.AlgebraicTopology.LocalCoefficient.InternalHom.Adjunction
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Basic
public import TauCeti.AlgebraicTopology.LocalCoefficient.Sign.Tensor

/-!
# Dual-Chain vs. Direct-Cochain Comparison and Sign Local System Self-Duality

This module proves two duality theorems for internal Hom and contragredient dual local coefficient
systems:

1. The explicit cochain-complex isomorphism `twistedCochainComplexIsoDirectDual` and induced
   cohomology isomorphism `twistedCohomologyIsoDirectDual` identifying dual-chain twisted singular
   cohomology $\mathrm{Hom}_R(C_\bullet(X; L), M)$ with direct singular cohomology valued in
   $D_M(L) = \mathcal{H}\mathrm{om}_R(L, \underline{M})$ in all degrees, naturally in $L$, $M$, and
   continuous maps $f : X \to Y$.
2. The canonical self-duality isomorphism `IsCoveringMap.signLocalSystemSelfDualIso`
   $\mathcal{L}_{\mathrm{sign}} \xrightarrow{\sim} \mathcal{L}_{\mathrm{sign}}^\vee$ for the sign
   local system of any surjective fixed-point-free double cover, obtained by currying
   `IsCoveringMap.signLocalSystemTensorIso` via `tensorHomEquiv`, together with the active
   `[Nontrivial]` witness `IsCoveringMap.nonempty_signLocalSystemSelfDualIso_discrete_int`.

## Main declarations

- `LocalCoefficientSystem.twistedCochainDirectDualEquivAt`,
  `LocalCoefficientSystem.twistedCochainDirectDualXIso`,
  `LocalCoefficientSystem.twistedCochainComplexIsoDirectDual`,
  `LocalCoefficientSystem.twistedCohomologyIsoDirectDual`: explicit cochain-complex and
  cohomology comparison isomorphisms between dual-chain twisted cohomology and direct cohomology
  valued in `dualSystem L M`, with contravariant coefficient, covariant value, and spatial
  naturality.
- `IsCoveringMap.signLocalSystemSelfDualHom`,
  `IsCoveringMap.isIso_signLocalSystemSelfDualHom`,
  `IsCoveringMap.signLocalSystemSelfDualIso`,
  `IsCoveringMap.nonempty_signLocalSystemSelfDualIso_discrete_int`: canonical self-duality of the
  sign local system of a surjective fixed-point-free double cover and active witness over `ℤ`.
-/

public section

noncomputable section

open CategoryTheory SimplexCategory
open TauCeti (LocalCoefficientSystem)
open TauCeti.LocalCoefficientSystem
open scoped TensorProduct Simplicial

universe u v w

namespace LocalCoefficientSystem

/-! ### Dual-chain vs. direct-cochain comparison isomorphism -/

section DualVsDirectCochains

variable {R : Type u} [CommRing R] {X : TopCat.{v}}

/-- Degreewise $R$-linear equivalence between dual-chain twisted $n$-cochains
$\mathrm{Hom}_R(C_n(X; L), M)$ and families of simplex functionals in `cochainsAt (dualSystem L M)`.
-/
def twistedCochainDirectDualEquivAt
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (M : ModuleCat.{max v w} R) (n : ℕ) :
    (L.twistedCochainComplex R M).X n ≃ₗ[R] cochainsAt (dualSystem L M) ⦋n⦌ where
  toFun Φ σ := (ιTwistedChainComplex L n σ ≫ (Φ : L.twistedChainComplex.X n ⟶ M)).hom
  invFun c := (twistedChainComplexDesc L fun σ ↦
    ModuleCat.ofHom (X := L.obj (initialVertex σ)) (Y := M) (c σ) :
    L.twistedChainComplex.X n ⟶ M)
  left_inv Φ := twistedChainComplex_hom_ext L fun σ ↦ by simp
  right_inv c := funext fun σ ↦ by
    have h := ιTwistedChainComplex_twistedChainComplexDesc L
      (fun τ ↦ ModuleCat.ofHom (X := L.obj (initialVertex τ)) (Y := M) (c τ)) σ
    exact congrArg ModuleCat.Hom.hom h
  map_add' Φ₁ Φ₂ := funext fun σ ↦ by
    ext v
    exact congrArg (fun f : L.obj (initialVertex σ) ⟶ M ↦ f.hom v)
      (Preadditive.comp_add _ _ _ (ιTwistedChainComplex L n σ)
        (Φ₁ : L.twistedChainComplex.X n ⟶ M) (Φ₂ : L.twistedChainComplex.X n ⟶ M))
  map_smul' r Φ := funext fun σ ↦ by
    ext v
    exact congrArg (fun f : L.obj (initialVertex σ) ⟶ M ↦ f.hom v)
      (Linear.comp_smul _ _ _ (ιTwistedChainComplex L n σ) r
        (Φ : L.twistedChainComplex.X n ⟶ M))

/-- Degree-`n` `ModuleCat` isomorphism between `(L.twistedCochainComplex R M).X n` and
`((dualSystem L M).cochainComplex).X n`. -/
def twistedCochainDirectDualXIso
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (M : ModuleCat.{max v w} R) (n : ℕ) :
    (L.twistedCochainComplex R M).X n ≅ ((dualSystem L M).cochainComplex).X n :=
  (twistedCochainDirectDualEquivAt L M n).toModuleIso ≪≫
    (cochainComplexXIso (dualSystem L M) n).symm

/-- Evaluating `(twistedCochainDirectDualXIso L M n).hom Φ` at a singular `n`-simplex `σ` restricts
`Φ` along `ιTwistedChainComplex L n σ`. -/
@[simp]
theorem twistedCochainDirectDualXIso_hom_eval
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (M : ModuleCat.{max v w} R) (n : ℕ)
    (Φ : L.twistedChainComplex.X n ⟶ M) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainComplexEval (dualSystem L M) n σ
        ((twistedCochainDirectDualXIso L M n).hom Φ) =
      (ιTwistedChainComplex L n σ ≫ Φ).hom := by
  change cochainComplexEval (dualSystem L M) n σ
      ((cochainComplexXIso (dualSystem L M) n).inv
        (twistedCochainDirectDualEquivAt L M n Φ)) = _
  rw [cochainComplexXIso_inv_eval]
  rfl

/-- Explicit isomorphism of cochain complexes
$\mathrm{Hom}_R(C_\bullet(X; L), M) \xrightarrow{\sim}
C^\bullet(X; \mathcal{H}\mathrm{om}_R(L, \underline{M}))$ sending a morphism
$\Phi : C_n(X; L) \to M$ in degree $n$ to the family $\sigma \mapsto (\iota_\sigma \gg \Phi)$ of
simplex restrictions. -/
def twistedCochainComplexIsoDirectDual
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (M : ModuleCat.{max v w} R) :
    L.twistedCochainComplex R M ≅ (dualSystem L M).cochainComplex :=
  HomologicalComplex.Hom.isoOfComponents (twistedCochainDirectDualXIso L M) fun i j hij ↦ by
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (Φ : L.twistedChainComplex.X i ⟶ M)
    apply cochainComplex_ext (dualSystem L M)
    intro σ
    apply DFunLike.ext
    intro v
    change cochainComplexEval (dualSystem L M) (i + 1) σ
        (((dualSystem L M).cochainComplex).d i (i + 1)
          ((twistedCochainDirectDualXIso L M i).hom Φ)) v =
      cochainComplexEval (dualSystem L M) (i + 1) σ
        ((twistedCochainDirectDualXIso L M (i + 1)).hom
          (L.twistedChainComplex.d (i + 1) i ≫ Φ)) v
    rw [twistedCochainDirectDualXIso_hom_eval, cochainComplex_d_eval]
    have hrhs :
        (ιTwistedChainComplex L (i + 1) σ ≫ (L.twistedChainComplex.d (i + 1) i ≫ Φ)).hom v =
        ∑ k : Fin (i + 2), (-1 : ℤ) ^ (k : ℕ) •
          Φ.hom ((ιTwistedChainComplex L i ((TopCat.toSSet.obj X).map (δ k).op σ)).hom
            ((L.map (vertexTransport (δ k).op σ)).hom v)) := by
      change Φ.hom (((L.twistedChainComplex).d (i + 1) i).hom
        ((ιTwistedChainComplex L (i + 1) σ).hom v)) = _
      rw [d_ιTwistedChainComplex_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_zsmul Φ.hom _ _
    let ev : (dualSystem L M).obj (initialVertex σ) →+ M :=
      { toFun φ := φ v
        map_zero' := rfl
        map_add' _ _ := rfl }
    refine (map_sum ev _ _).trans ((Finset.sum_congr rfl fun k _ ↦ ?_).trans hrhs.symm)
    refine (map_zsmul ev _ _).trans (congrArg ((-1 : ℤ) ^ (k : ℕ) • ·) ?_)
    change (((dualSystem L M).map (inv (vertexTransport (δ k).op σ))).hom
        (cochainComplexEval (dualSystem L M) i ((TopCat.toSSet.obj X).map (δ k).op σ)
          ((twistedCochainDirectDualXIso L M i).hom Φ))) v =
      Φ.hom ((ιTwistedChainComplex L i ((TopCat.toSSet.obj X).map (δ k).op σ)).hom
        ((L.map (vertexTransport (δ k).op σ)).hom v))
    rw [dualSystem_map_apply, IsIso.inv_inv, twistedCochainDirectDualXIso_hom_eval]
    rfl

/-- Evaluating `(twistedCochainComplexIsoDirectDual L M).hom` on a degree-`n` cochain `Φ` and a
singular `n`-simplex `σ` restricts `Φ` along the summand inclusion
`ιTwistedChainComplex L n σ`. -/
@[simp]
theorem twistedCochainComplexIsoDirectDual_hom_f_eval
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (M : ModuleCat.{max v w} R) (n : ℕ)
    (Φ : L.twistedChainComplex.X n ⟶ M) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainComplexEval (dualSystem L M) n σ
        (((twistedCochainComplexIsoDirectDual L M).hom.f n) Φ) =
      (ιTwistedChainComplex L n σ ≫ Φ).hom := by
  have hf : (twistedCochainComplexIsoDirectDual L M).hom.f n =
      (twistedCochainDirectDualXIso L M n).hom := rfl
  rw [hf]
  exact twistedCochainDirectDualXIso_hom_eval L M n Φ σ

/-- Restricting `(twistedCochainComplexIsoDirectDual L M).inv` to the summand of a singular
`n`-simplex `σ` evaluates the direct cochain at `σ`. -/
@[simp]
theorem twistedCochainComplexIsoDirectDual_inv_f_comp_ι
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (M : ModuleCat.{max v w} R) (n : ℕ)
    (c : ((dualSystem L M).cochainComplex).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ιTwistedChainComplex L n σ ≫
        (((twistedCochainComplexIsoDirectDual L M).inv.f n) c : L.twistedChainComplex.X n ⟶ M) =
      ModuleCat.ofHom (cochainComplexEval (dualSystem L M) n σ c) := by
  apply ModuleCat.hom_ext
  have hinv : ((twistedCochainComplexIsoDirectDual L M).hom.f n)
      (((twistedCochainComplexIsoDirectDual L M).inv.f n) c) = c :=
    congrArg (fun k : ((dualSystem L M).cochainComplex).X n ⟶
        ((dualSystem L M).cochainComplex).X n ↦ k c)
      (((HomologicalComplex.eval _ _ n).mapIso (twistedCochainComplexIsoDirectDual L M)).inv_hom_id)
  have h := congrArg (cochainComplexEval (dualSystem L M) n σ) hinv
  exact (twistedCochainComplexIsoDirectDual_hom_f_eval L M n
    (((twistedCochainComplexIsoDirectDual L M).inv.f n) c) σ).symm.trans h

/-- Contravariant naturality of `twistedCochainComplexIsoDirectDual` in the local coefficient
system `L`. -/
@[reassoc]
theorem twistedCochainComplexIsoDirectDual_hom_naturality_left
    {L K : LocalCoefficientSystem.{u, v, max v w} R X} (η : L ⟶ K)
    (M : ModuleCat.{max v w} R) :
    twistedCochainComplexCoefficientMap R M η ≫ (twistedCochainComplexIsoDirectDual L M).hom =
      (twistedCochainComplexIsoDirectDual K M).hom ≫
        cochainComplexCoefficientMap (dualSystemCoefficientMap η M) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (Φ : K.twistedChainComplex.X n ⟶ M)
  apply cochainComplex_ext (dualSystem L M)
  intro σ
  apply DFunLike.ext
  intro v
  change cochainComplexEval (dualSystem L M) n σ
      (((twistedCochainComplexIsoDirectDual L M).hom.f n)
        ((twistedChainComplexCoefficientMap η).f n ≫ Φ)) v =
    cochainComplexEval (dualSystem L M) n σ
      (((cochainComplexCoefficientMap (dualSystemCoefficientMap η M)).f n)
        (((twistedCochainComplexIsoDirectDual K M).hom.f n) Φ)) v
  rw [twistedCochainComplexIsoDirectDual_hom_f_eval, cochainComplexCoefficientMap_eval,
    twistedCochainComplexIsoDirectDual_hom_f_eval,
    ιTwistedChainComplex_twistedChainComplexCoefficientMap_f_assoc]
  exact (dualSystemCoefficientMap_app_apply η M (initialVertex σ)
    (ιTwistedChainComplex K n σ ≫ Φ).hom v).symm

/-- Covariant naturality of `twistedCochainComplexIsoDirectDual` in the value module `M`. -/
@[reassoc]
theorem twistedCochainComplexIsoDirectDual_hom_naturality_right
    (L : LocalCoefficientSystem.{u, v, max v w} R X)
    {M M' : ModuleCat.{max v w} R} (g : M ⟶ M') :
    L.twistedChainComplex.linearYonedaObjMap R g ≫ (twistedCochainComplexIsoDirectDual L M').hom =
      (twistedCochainComplexIsoDirectDual L M).hom ≫
        cochainComplexCoefficientMap (dualSystemValueMap L g) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (Φ : L.twistedChainComplex.X n ⟶ M)
  apply cochainComplex_ext (dualSystem L M')
  intro σ
  apply DFunLike.ext
  intro v
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp]
  have hmap : ((L.twistedChainComplex.linearYonedaObjMap R g).f n) Φ =
      (Φ ≫ g : L.twistedChainComplex.X n ⟶ M') :=
    L.twistedChainComplex.linearYonedaObjMap_f_hom_apply R g n Φ
  refine (congrArg (fun ψ ↦ cochainComplexEval (dualSystem L M') n σ
      (((twistedCochainComplexIsoDirectDual L M').hom.f n) ψ) v) hmap).trans ?_
  rw [twistedCochainComplexIsoDirectDual_hom_f_eval L M' n (Φ ≫ g) σ]
  change (ιTwistedChainComplex L n σ ≫ (Φ ≫ g)).hom v =
    cochainComplexEval (dualSystem L M') n σ
      (((cochainComplexCoefficientMap (dualSystemValueMap L g)).f n)
        (((twistedCochainComplexIsoDirectDual L M).hom.f n) Φ)) v
  rw [cochainComplexCoefficientMap_eval, twistedCochainComplexIsoDirectDual_hom_f_eval]
  exact (dualSystemValueMap_app_apply L g (initialVertex σ)
    (ιTwistedChainComplex L n σ ≫ Φ).hom v).symm

/-- Contravariant spatial naturality of `twistedCochainComplexIsoDirectDual` along a continuous map
`f : X ⟶ Y`. -/
@[reassoc]
theorem twistedCochainComplexIsoDirectDual_hom_space_naturality
    {X Y : TopCat.{v}} (f : X ⟶ Y)
    (L : LocalCoefficientSystem.{u, v, max v w} R Y)
    (M : ModuleCat.{max v w} R) :
    twistedCochainComplexMap R M f L ≫
        (twistedCochainComplexIsoDirectDual ((pullback f.hom).obj L) M).hom =
      (twistedCochainComplexIsoDirectDual L M).hom ≫
        cochainComplexPullback f (dualSystem L M) ≫
          cochainComplexCoefficientMap (pullbackDualSystemIso f.hom L M).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (Φ : L.twistedChainComplex.X n ⟶ M)
  apply cochainComplex_ext (dualSystem ((pullback f.hom).obj L) M)
  intro σ
  apply DFunLike.ext
  intro v
  change cochainComplexEval (dualSystem ((pullback f.hom).obj L) M) n σ
      (((twistedCochainComplexIsoDirectDual ((pullback f.hom).obj L) M).hom.f n)
        ((twistedChainComplexMap f L).f n ≫ Φ)) v =
    cochainComplexEval (dualSystem ((pullback f.hom).obj L) M) n σ
      (((cochainComplexCoefficientMap (pullbackDualSystemIso f.hom L M).hom).f n)
        (((cochainComplexPullback f (dualSystem L M)).f n)
          (((twistedCochainComplexIsoDirectDual L M).hom.f n) Φ))) v
  rw [twistedCochainComplexIsoDirectDual_hom_f_eval, cochainComplexCoefficientMap_eval,
    pullbackDualSystemIso_hom_app, cochainComplexPullback_eval,
    twistedCochainComplexIsoDirectDual_hom_f_eval,
    ιTwistedChainComplex_twistedChainComplexMap_f_assoc]
  rfl

/-- Canonical isomorphism in degree $n$ between dual-chain twisted singular cohomology
$H^n_{\mathrm{Hom}}(X; L, M)$ and direct singular cohomology
$H^n(X; \mathcal{H}\mathrm{om}_R(L, \underline{M}))$. -/
def twistedCohomologyIsoDirectDual
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (M : ModuleCat.{max v w} R) (n : ℕ) :
    L.twistedCohomology R M n ≅ (dualSystem L M).cohomology n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (twistedCochainComplexIsoDirectDual L M)

/-- The forward map of `twistedCohomologyIsoDirectDual L M n` is the degree-`n` cohomology map of
`(twistedCochainComplexIsoDirectDual L M).hom`. -/
@[simp]
theorem twistedCohomologyIsoDirectDual_hom
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (M : ModuleCat.{max v w} R) (n : ℕ) :
    (twistedCohomologyIsoDirectDual L M n).hom =
      HomologicalComplex.homologyMap (twistedCochainComplexIsoDirectDual L M).hom n := by rfl

/-- The inverse map of `twistedCohomologyIsoDirectDual L M n` is the degree-`n` cohomology map of
`(twistedCochainComplexIsoDirectDual L M).inv`. -/
@[simp]
theorem twistedCohomologyIsoDirectDual_inv
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (M : ModuleCat.{max v w} R) (n : ℕ) :
    (twistedCohomologyIsoDirectDual L M n).inv =
      HomologicalComplex.homologyMap (twistedCochainComplexIsoDirectDual L M).inv n := by rfl

/-- Contravariant naturality of `twistedCohomologyIsoDirectDual` with respect to morphisms of local
coefficient systems `η : L ⟶ K`. -/
@[reassoc]
theorem twistedCohomologyIsoDirectDual_hom_naturality_left
    {L K : LocalCoefficientSystem.{u, v, max v w} R X} (η : L ⟶ K)
    (M : ModuleCat.{max v w} R) (n : ℕ) :
    twistedCohomologyCoefficientMap R M η n ≫ (twistedCohomologyIsoDirectDual L M n).hom =
      (twistedCohomologyIsoDirectDual K M n).hom ≫
        cohomologyCoefficientMap (dualSystemCoefficientMap η M) n := by
  have h := congrArg (HomologicalComplex.homologyMap · n)
    (twistedCochainComplexIsoDirectDual_hom_naturality_left η M)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    ← cohomologyCoefficientMap_eq] at h
  exact h

/-- Covariant naturality of `twistedCohomologyIsoDirectDual` with respect to morphisms of value
modules `g : M ⟶ M'`. -/
@[reassoc]
theorem twistedCohomologyIsoDirectDual_hom_naturality_right
    (L : LocalCoefficientSystem.{u, v, max v w} R X)
    {M M' : ModuleCat.{max v w} R} (g : M ⟶ M') (n : ℕ) :
    HomologicalComplex.homologyMap (L.twistedChainComplex.linearYonedaObjMap R g) n ≫
        (twistedCohomologyIsoDirectDual L M' n).hom =
      (twistedCohomologyIsoDirectDual L M n).hom ≫
        cohomologyCoefficientMap (dualSystemValueMap L g) n := by
  have h := congrArg (HomologicalComplex.homologyMap · n)
    (twistedCochainComplexIsoDirectDual_hom_naturality_right L g)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    ← cohomologyCoefficientMap_eq] at h
  exact h

/-- Contravariant spatial naturality of `twistedCohomologyIsoDirectDual` along continuous maps
`f : X ⟶ Y`. -/
@[reassoc]
theorem twistedCohomologyIsoDirectDual_hom_space_naturality
    {X Y : TopCat.{v}} (f : X ⟶ Y)
    (L : LocalCoefficientSystem.{u, v, max v w} R Y)
    (M : ModuleCat.{max v w} R) (n : ℕ) :
    twistedCohomologyMap R M f L n ≫
        (twistedCohomologyIsoDirectDual ((pullback f.hom).obj L) M n).hom =
      (twistedCohomologyIsoDirectDual L M n).hom ≫
        cohomologyPullback f (dualSystem L M) n ≫
          cohomologyCoefficientMap (pullbackDualSystemIso f.hom L M).hom n := by
  have h := congrArg (HomologicalComplex.homologyMap · n)
    (twistedCochainComplexIsoDirectDual_hom_space_naturality f L M)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, ← cohomologyPullback_eq,
    ← cohomologyCoefficientMap_eq] at h
  exact h

end DualVsDirectCochains

end LocalCoefficientSystem

/-! ### Self-duality of the sign local system of a surjective double cover -/

namespace IsCoveringMap

open TauCeti.LocalCoefficientSystem
open LocalCoefficientSystem

variable {R E : Type u} [CommRing R] [TopologicalSpace E] {X : TopCat.{v}} {p : E → X}
  (hp : IsCoveringMap p) {σ : C(E, E)} {hσ : p ∘ σ = p}
  (hfix : ∀ e, σ e ≠ e) (hfib : ∀ e e', p e' = p e → e' = e ∨ e' = σ e)
  (hsurj : Function.Surjective p)

/-- The canonical morphism $\mathcal{L}_{\mathrm{sign}} \to \mathcal{L}_{\mathrm{sign}}^\vee$
obtained by currying the sheet-independent tensor-square pairing
`IsCoveringMap.signLocalSystemTensorIso` transported along `ULift.moduleEquiv`. -/
def signLocalSystemSelfDualHom :
    hp.signLocalSystem R σ hσ ⟶ linearDual (hp.signLocalSystem R σ hσ) :=
  tensorHomEquiv (hp.signLocalSystem R σ hσ) (hp.signLocalSystem R σ hσ)
    ((constantFunctor X).obj (ModuleCat.of R R))
    ((hp.signLocalSystemTensorIso hfix hfib hsurj).hom ≫
      (constantFunctor X).map (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.hom)

/-- Defining equation for `signLocalSystemSelfDualHom`. -/
theorem signLocalSystemSelfDualHom_def :
    hp.signLocalSystemSelfDualHom (R := R) (σ := σ) (hσ := hσ) hfix hfib hsurj =
      tensorHomEquiv (hp.signLocalSystem R σ hσ) (hp.signLocalSystem R σ hσ)
        ((constantFunctor X).obj (ModuleCat.of R R))
        ((hp.signLocalSystemTensorIso hfix hfib hsurj).hom ≫
          (constantFunctor X).map
            (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.hom) := by rfl

/-- Over any point `x` and either sheet `e` above `x`, `signLocalSystemSelfDualHom` multiplies the
two sign-function evaluations at `e`. -/
theorem signLocalSystemSelfDualHom_app_apply (x : FundamentalGroupoid X) (e : p ⁻¹' {x.as})
    (f g : (hp.signLocalSystem R σ hσ).obj x) :
    (((hp.signLocalSystemSelfDualHom hfix hfib hsurj).app x).hom f) g =
      (hp.signLocalSystemObjEquiv σ hσ x f : p ⁻¹' {x.as} → R) e *
        (hp.signLocalSystemObjEquiv σ hσ x g : p ⁻¹' {x.as} → R) e := by
  rw [signLocalSystemSelfDualHom_def]
  change (((tensorHomEquiv (hp.signLocalSystem R σ hσ) (hp.signLocalSystem R σ hσ)
      ((constantFunctor X).obj (ModuleCat.of R R))
      ((hp.signLocalSystemTensorIso hfix hfib hsurj).hom ≫
        (constantFunctor X).map
          (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.hom)).app x).hom f) g = _
  rw [tensorHomEquiv_apply_app_apply]
  change ULift.moduleEquiv (R := R) (M := R)
      (((hp.signLocalSystemTensorIso hfix hfib hsurj).hom.app x).hom (f ⊗ₜ[R] g)) = _
  rw [hp.signLocalSystemTensorIso_hom_app_tmul hfix hfib hsurj x e f g]
  rfl

/-- Every fibre component of `signLocalSystemSelfDualHom` is an isomorphism, hence
`signLocalSystemSelfDualHom` is an isomorphism of local coefficient systems. -/
instance isIso_signLocalSystemSelfDualHom :
    IsIso (hp.signLocalSystemSelfDualHom (R := R) (σ := σ) (hσ := hσ) hfix hfib hsurj) := by
  have : ∀ x, IsIso
      ((hp.signLocalSystemSelfDualHom (R := R) (σ := σ) (hσ := hσ) hfix hfib hsurj).app x) := by
    intro x
    let e : p ⁻¹' {x.as} := ⟨(hsurj x.as).choose, (hsurj x.as).choose_spec⟩
    let eFib : (hp.signLocalSystem R σ hσ).obj x ≃ₗ[R] R :=
      hp.signLocalSystemObjEquiv σ hσ x ≪≫ₗ TauCeti.signFiberEquiv hfix hfib e
    let η := hp.signLocalSystemSelfDualHom (R := R) (σ := σ) (hσ := hσ) hfix hfib hsurj
    have hbij : Function.Bijective (η.app x).hom := by
      refine Function.bijective_iff_has_inverse.2
        ⟨fun φ ↦ eFib.symm (φ (eFib.symm (1 : R))), ?_, ?_⟩
      · intro f
        have hfg := hp.signLocalSystemSelfDualHom_app_apply hfix hfib hsurj x e f
          (eFib.symm (1 : R))
        have he1 : (hp.signLocalSystemObjEquiv σ hσ x
            (eFib.symm (1 : R)) : p ⁻¹' {x.as} → R) e = 1 := by
          simp [eFib]
        have hef : (hp.signLocalSystemObjEquiv σ hσ x f : p ⁻¹' {x.as} → R) e = eFib f := by
          simp [eFib]
        change eFib.symm (((η.app x).hom f) (eFib.symm (1 : R))) = f
        rw [hfg, he1, mul_one, hef]
        exact eFib.symm_apply_apply f
      · intro φ
        ext g
        have hfg := hp.signLocalSystemSelfDualHom_app_apply hfix hfib hsurj x e
          (eFib.symm (φ (eFib.symm (1 : R)))) g
        have he1 : (hp.signLocalSystemObjEquiv σ hσ x
            (eFib.symm (φ (eFib.symm (1 : R)))) : p ⁻¹' {x.as} → R) e =
            φ (eFib.symm (1 : R)) := by
          simp [eFib]
        have heg : (hp.signLocalSystemObjEquiv σ hσ x g : p ⁻¹' {x.as} → R) e = eFib g := by
          simp [eFib]
        have hg_smul : eFib g • eFib.symm (1 : R) = g :=
          eFib.injective (by rw [map_smul, eFib.apply_symm_apply, smul_eq_mul, mul_one])
        rw [hfg, he1, heg, mul_comm]
        calc
          eFib g * φ (eFib.symm (1 : R)) = eFib g • φ (eFib.symm (1 : R)) := rfl
          _ = φ (eFib g • eFib.symm (1 : R)) := (map_smul φ (eFib g) (eFib.symm (1 : R))).symm
          _ = φ g := congrArg φ hg_smul
    exact (ConcreteCategory.isIso_iff_bijective _).2 hbij
  exact NatIso.isIso_of_isIso_app _

/-- Canonical self-duality isomorphism $\mathcal{L}_{\mathrm{sign}} \xrightarrow{\sim}
\mathcal{L}_{\mathrm{sign}}^\vee$ for the sign local system of a surjective fixed-point-free double
cover, obtained by currying `IsCoveringMap.signLocalSystemTensorIso`. -/
def signLocalSystemSelfDualIso :
    hp.signLocalSystem R σ hσ ≅ linearDual (hp.signLocalSystem R σ hσ) :=
  asIso (hp.signLocalSystemSelfDualHom (R := R) (σ := σ) (hσ := hσ) hfix hfib hsurj)

/-- The forward morphism of `signLocalSystemSelfDualIso` is `signLocalSystemSelfDualHom`. -/
@[simp]
theorem signLocalSystemSelfDualIso_hom :
    (hp.signLocalSystemSelfDualIso (R := R) (σ := σ) (hσ := hσ) hfix hfib hsurj).hom =
      hp.signLocalSystemSelfDualHom (R := R) (σ := σ) (hσ := hσ) hfix hfib hsurj := by rfl

/-- Over any point `x` and either sheet `e` above `x`, the forward self-duality isomorphism sends
`f` and `g` to the product of their evaluations at `e`. -/
theorem signLocalSystemSelfDualIso_hom_app_apply (x : FundamentalGroupoid X) (e : p ⁻¹' {x.as})
    (f g : (hp.signLocalSystem R σ hσ).obj x) :
    (((hp.signLocalSystemSelfDualIso hfix hfib hsurj).hom.app x).hom f) g =
      (hp.signLocalSystemObjEquiv σ hσ x f : p ⁻¹' {x.as} → R) e *
        (hp.signLocalSystemObjEquiv σ hσ x g : p ⁻¹' {x.as} → R) e :=
  hp.signLocalSystemSelfDualHom_app_apply hfix hfib hsurj x e f g

/-- Over any point `x` and either sheet `e` above `x`, the inverse self-duality isomorphism sends a
linear functional `φ` to the sign function whose value at `e` is `φ` evaluated on the unit sign
generator at `e`. -/
theorem signLocalSystemSelfDualIso_inv_app_apply (x : FundamentalGroupoid X) (e : p ⁻¹' {x.as})
    (φ : (linearDual (hp.signLocalSystem R σ hσ)).obj x) :
    (hp.signLocalSystemObjEquiv σ hσ x
        (((hp.signLocalSystemSelfDualIso hfix hfib hsurj).inv.app x).hom φ) :
        p ⁻¹' {x.as} → R) e =
      φ ((hp.signLocalSystemObjEquiv σ hσ x).symm
        ((TauCeti.signFiberEquiv hfix hfib e).symm (1 : R))) := by
  set f := ((hp.signLocalSystemSelfDualIso hfix hfib hsurj).inv.app x).hom φ
  set g₁ := (hp.signLocalSystemObjEquiv σ hσ x).symm
    ((TauCeti.signFiberEquiv hfix hfib e).symm (1 : R))
  have happ :
      (((hp.signLocalSystemSelfDualIso hfix hfib hsurj).hom.app x).hom f) g₁ = φ g₁ := by
    have hinv : ((hp.signLocalSystemSelfDualIso hfix hfib hsurj).hom.app x).hom f = φ :=
      congrArg (fun k : (linearDual (hp.signLocalSystem R σ hσ)).obj x ⟶
        (linearDual (hp.signLocalSystem R σ hσ)).obj x ↦ k.hom φ)
        ((hp.signLocalSystemSelfDualIso hfix hfib hsurj).app x).inv_hom_id
    exact congrArg (fun ψ : (linearDual (hp.signLocalSystem R σ hσ)).obj x ↦ ψ g₁) hinv
  rw [hp.signLocalSystemSelfDualIso_hom_app_apply hfix hfib hsurj x e f g₁] at happ
  have hg₁ : (hp.signLocalSystemObjEquiv σ hσ x g₁ : p ⁻¹' {x.as} → R) e = 1 := by
    simp [g₁]
  rw [hg₁, mul_one] at happ
  exact happ

section Witness

/-- Active `[Nontrivial]` witness for `IsCoveringMap.signLocalSystemSelfDualIso`: the trivial
fixed-point-free surjective double cover `Prod.fst : ℤ × Bool → ℤ` over the infinite discrete
base `TopCat.of ℤ` with sheet-flipping involution `(n, b) ↦ (n, !b)` satisfies all hypotheses
over the nontrivial ring `ℤ`. -/
theorem nonempty_signLocalSystemSelfDualIso_discrete_int :
    let X := TopCat.of ℤ
    let p : ℤ × Bool → X := Prod.fst
    let σ : C(ℤ × Bool, ℤ × Bool) :=
      ⟨fun e ↦ (e.1, !e.2), continuous_of_discreteTopology⟩
    let hp : IsCoveringMap p := IsCoveringMap.of_discreteTopology (f := p)
    Nonempty (hp.signLocalSystem ℤ σ rfl ≅ linearDual (hp.signLocalSystem ℤ σ rfl)) := by
  refine ⟨(IsCoveringMap.of_discreteTopology (f := (Prod.fst :
      ℤ × Bool → TopCat.of ℤ))).signLocalSystemSelfDualIso
    (R := ℤ) (σ := ⟨fun e ↦ (e.1, !e.2), continuous_of_discreteTopology⟩) (hσ := rfl)
    ?_ ?_ ?_⟩
  · rintro ⟨n, b⟩ h
    cases b <;> cases h
  · rintro ⟨n, b⟩ ⟨n', b'⟩ (hn : n' = n)
    subst hn
    cases b <;> cases b' <;> simp
  · exact fun n ↦ ⟨(n, true), rfl⟩

end Witness

end IsCoveringMap
