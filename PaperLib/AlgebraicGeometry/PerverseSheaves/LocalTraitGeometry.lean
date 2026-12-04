/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilPurity
public import Mathlib.RingTheory.LaurentSeries

import TauCeti.AlgebraicGeometry.Frobenius.Iterate
import TauCeti.RingTheory.HahnSeries.Map

/-!
# Strictly Henselian Formal Trait, Base Change Morphisms, and Geometric Frobenius Lifts

This module constructs the canonical strictly Henselian formal trait $\bar{k}_0\llbracket T
\rrbracket$, its Laurent fraction field $\bar{k}_0\llparenthesis T \rrparenthesis$, and the local
geometric generic field $\Omega_{\mathrm{loc}} = \overline{\bar{k}_0\llparenthesis T
\rrparenthesis}$ over the affine line $\mathbb{A}^1_{k_0} = \mathrm{Spec}(k_0[T])$, together with:

* the base-change schemes $X_{\mathrm{loc}} = X \times_{\mathbb{A}^1_{k_0}}
  \mathrm{Spec}(\bar{k}_0\llbracket T \rrbracket)$ and $X_{\bar{\eta}_{\mathrm{loc}}} =
  X \times_{\mathbb{A}^1_{k_0}} \mathrm{Spec}(\Omega_{\mathrm{loc}})$ with specialization and
  generic-fiber morphisms $i^h$, $j^h$, and $p_{\mathrm{loc}}$;
* functorial automorphisms `localGeomGenericAutoIso` induced by $k_0[T]$-fixing automorphisms of
  $\Omega_{\mathrm{loc}}$;
* canonical inverse $q$-power Frobenius lifts $\sigma : \Omega_{\mathrm{loc}} \simeq
  \Omega_{\mathrm{loc}}$ (`IsLocalGeomFrobeniusLift`) and the induced geometric Frobenius
  automorphism `localGeomGenericFrobeniusPullback` on $H^n(X_{\bar{\eta}_{\mathrm{loc}}},
  \overline{\mathbb{Q}}_\ell)$.

All results in this module are proved strictly under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.PerverseSheaves.localTraitRing`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localTraitField`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localGeomGenericField`
* `PaperLib.AlgebraicGeometry.PerverseSheaves.localTraitBaseRingHom`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localTraitToAffineLine`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localOriginToTrait`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localTraitToSpecAlgClosed`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localTraitFieldBaseRingHom`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localGeomGenericBaseRingHom`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localGeomGenericToTrait`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localGeomGenericToAffineLine`
* `PaperLib.AlgebraicGeometry.PerverseSheaves.localTraitFamily`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localGeomGenericFiber`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localSpecialToLocalTraitMap`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localGeomGenericToLocalTrait`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localTraitToGeomTotal`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localGeomGenericToGeomTotal`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localGeomGenericAutoIso`
* `PaperLib.AlgebraicGeometry.PerverseSheaves.geomFrobeniusAlgClosedInv`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localTraitFieldFrobeniusInv`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.IsLocalGeomFrobeniusLift`,
  `PaperLib.AlgebraicGeometry.PerverseSheaves.localGeomGenericFrobeniusPullback`

## Main results

* `localOriginToTrait_comp_localTraitToAffineLine`,
  `localSpecialToLocalTraitMap_comp_localTraitToGeomTotal`
* `localGeomGenericAutoIso_one`, `localGeomGenericAutoIso_mul`,
  `localGeomGenericAutoIso_comp_localGeomGenericToLocalTrait`
* `exists_localGeomFrobeniusLift`, `isLocalGeomFrobeniusLift_comp_base`

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), §1.7–1.8.
* L. Illusie, *Autour du théorème de monodromie locale*, Astérisque **223** (1994), §4.
* J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. Math. **88** (1968),
  Appendix.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped Polynomial PowerSeries LaurentSeries

universe u

namespace PaperLib.AlgebraicGeometry.PerverseSheaves

/-! ### 1. Local Formal Trait and Geometric Generic Point -/

section LocalTraitSchemes

variable (k₀ : Type u) [Field k₀]

/-- The strictly Henselian local trait ring $\bar{k}_0\llbracket T \rrbracket$ at $0$. -/
abbrev localTraitRing : Type u := PowerSeries (AlgebraicClosure k₀)

/-- The local formal Laurent field $\bar{k}_0\llparenthesis T \rrparenthesis$. -/
abbrev localTraitField : Type u := LaurentSeries (AlgebraicClosure k₀)

/-- The local geometric generic field
$\Omega_{\mathrm{loc}} = \overline{\bar{k}_0\llparenthesis T \rrparenthesis}$. -/
abbrev localGeomGenericField : Type u := AlgebraicClosure (localTraitField k₀)

/-- Base ring homomorphism $k_0[T] \to \bar{k}_0\llbracket T \rrbracket$. -/
noncomputable def localTraitBaseRingHom : k₀[X] →+* localTraitRing k₀ :=
  Polynomial.eval₂RingHom (PowerSeries.C.comp (algebraMap k₀ (AlgebraicClosure k₀)))
    PowerSeries.X

/-- Evaluation of `localTraitBaseRingHom` on constant polynomials. -/
@[simp]
theorem localTraitBaseRingHom_C (c : k₀) :
    localTraitBaseRingHom k₀ (Polynomial.C c) =
      PowerSeries.C (algebraMap k₀ (AlgebraicClosure k₀) c) := by
  simp [localTraitBaseRingHom]

/-- Evaluation of `localTraitBaseRingHom` on the polynomial indeterminate `X`. -/
@[simp]
theorem localTraitBaseRingHom_X :
    localTraitBaseRingHom k₀ Polynomial.X = PowerSeries.X := by
  simp [localTraitBaseRingHom]

/-- Scheme morphism $\mathrm{Spec}(\bar{k}_0\llbracket T \rrbracket) \to \mathbb{A}^1_{k_0}$. -/
noncomputable def localTraitToAffineLine :
    Spec (.of (localTraitRing k₀)) ⟶ Spec (.of k₀[X]) :=
  Spec.map (CommRingCat.ofHom (localTraitBaseRingHom k₀))

/-- Closed-point inclusion $\mathrm{Spec}(\bar{k}_0) \hookrightarrow
\mathrm{Spec}(\bar{k}_0\llbracket T \rrbracket)$ at $T = 0$. -/
noncomputable def localOriginToTrait :
    Spec (.of (AlgebraicClosure k₀)) ⟶ Spec (.of (localTraitRing k₀)) :=
  Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff)

/-- Base projection $\mathrm{Spec}(\bar{k}_0\llbracket T \rrbracket) \to
\mathrm{Spec}(\bar{k}_0)$. -/
noncomputable def localTraitToSpecAlgClosed :
    Spec (.of (localTraitRing k₀)) ⟶ Spec (.of (AlgebraicClosure k₀)) :=
  Spec.map (CommRingCat.ofHom PowerSeries.C)

/-- Base ring homomorphism $k_0[T] \to \bar{k}_0\llparenthesis T \rrparenthesis$. -/
noncomputable def localTraitFieldBaseRingHom : k₀[X] →+* localTraitField k₀ :=
  (algebraMap (localTraitRing k₀) (localTraitField k₀)).comp (localTraitBaseRingHom k₀)

/-- Evaluation of `localTraitFieldBaseRingHom` through `localTraitBaseRingHom`. -/
theorem localTraitFieldBaseRingHom_apply (p : k₀[X]) :
    localTraitFieldBaseRingHom k₀ p =
      algebraMap (localTraitRing k₀) (localTraitField k₀) (localTraitBaseRingHom k₀ p) := by
  dsimp only [localTraitFieldBaseRingHom]; rfl

/-- Evaluation of `localTraitFieldBaseRingHom` on constant polynomials. -/
theorem localTraitFieldBaseRingHom_C (c : k₀) :
    localTraitFieldBaseRingHom k₀ (Polynomial.C c) =
      HahnSeries.C (algebraMap k₀ (AlgebraicClosure k₀) c) := by
  simp [localTraitFieldBaseRingHom_apply, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C]

/-- Evaluation of `localTraitFieldBaseRingHom` on the polynomial indeterminate `X`. -/
@[simp]
theorem localTraitFieldBaseRingHom_X :
    localTraitFieldBaseRingHom k₀ Polynomial.X =
      HahnSeries.single (1 : ℤ) (1 : AlgebraicClosure k₀) := by
  simp [localTraitFieldBaseRingHom_apply, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X]

/-- Base ring homomorphism $k_0[T] \to \Omega_{\mathrm{loc}}$. -/
noncomputable def localGeomGenericBaseRingHom : k₀[X] →+* localGeomGenericField k₀ :=
  (algebraMap (localTraitField k₀) (localGeomGenericField k₀)).comp
    (localTraitFieldBaseRingHom k₀)

/-- Factoring `localGeomGenericBaseRingHom` through `localTraitFieldBaseRingHom`. -/
theorem localGeomGenericBaseRingHom_apply (p : k₀[X]) :
    localGeomGenericBaseRingHom k₀ p =
      algebraMap (localTraitField k₀) (localGeomGenericField k₀)
        (localTraitFieldBaseRingHom k₀ p) := by
  dsimp only [localGeomGenericBaseRingHom]; rfl

/-- Generic trait morphism $\mathrm{Spec}(\Omega_{\mathrm{loc}}) \to
\mathrm{Spec}(\bar{k}_0\llbracket T \rrbracket)$. -/
noncomputable def localGeomGenericToTrait :
    Spec (.of (localGeomGenericField k₀)) ⟶ Spec (.of (localTraitRing k₀)) :=
  Spec.map (CommRingCat.ofHom
    ((algebraMap (localTraitField k₀) (localGeomGenericField k₀)).comp
      (algebraMap (localTraitRing k₀) (localTraitField k₀))))

/-- Local geometric generic point $\bar{\eta}_{\mathrm{loc}} =
\mathrm{Spec}(\Omega_{\mathrm{loc}}) \to \mathbb{A}^1_{k_0}$. -/
noncomputable def localGeomGenericToAffineLine :
    Spec (.of (localGeomGenericField k₀)) ⟶ Spec (.of k₀[X]) :=
  Spec.map (CommRingCat.ofHom (localGeomGenericBaseRingHom k₀))

/-- Compatibility of `localOriginToTrait` with `originToAffineLine` over $\mathbb{A}^1_{k_0}$. -/
theorem localOriginToTrait_comp_localTraitToAffineLine :
    localOriginToTrait k₀ ≫ localTraitToAffineLine k₀ =
      Spec.map (CommRingCat.ofHom (algebraMap k₀ (AlgebraicClosure k₀))) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) := by
  dsimp only [localOriginToTrait, localTraitToAffineLine]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; ext p
  · change PowerSeries.constantCoeff ((localTraitBaseRingHom k₀) (Polynomial.C p)) = _
    simp
  · change PowerSeries.constantCoeff ((localTraitBaseRingHom k₀) Polynomial.X) = _
    simp

/-- Compatibility of `localTraitToSpecAlgClosed` with `Spec(k₀) ← 𝔸¹_{k₀}`. -/
theorem localTraitToSpecAlgClosed_comp_base :
    localTraitToSpecAlgClosed k₀ ≫
        Spec.map (CommRingCat.ofHom (algebraMap k₀ (AlgebraicClosure k₀))) =
      localTraitToAffineLine k₀ ≫ Spec.map (CommRingCat.ofHom Polynomial.C) := by
  dsimp only [localTraitToSpecAlgClosed, localTraitToAffineLine]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; ext c; simp

/-- `localOriginToTrait` is a section of `localTraitToSpecAlgClosed`. -/
theorem localOriginToTrait_comp_localTraitToSpecAlgClosed :
    localOriginToTrait k₀ ≫ localTraitToSpecAlgClosed k₀ =
      𝟙 (Spec (.of (AlgebraicClosure k₀))) := by
  dsimp only [localOriginToTrait, localTraitToSpecAlgClosed]
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1

/-- Compatibility of `localGeomGenericToTrait` with `localGeomGenericToAffineLine`. -/
theorem localGeomGenericToTrait_comp_localTraitToAffineLine :
    localGeomGenericToTrait k₀ ≫ localTraitToAffineLine k₀ =
      localGeomGenericToAffineLine k₀ := by
  dsimp only [localGeomGenericToTrait, localTraitToAffineLine, localGeomGenericToAffineLine]
  rw [← Spec.map_comp]; rfl

end LocalTraitSchemes

section LocalTraitFamily

variable {k₀ : Type u} [Field k₀] {X : Scheme.{u}} (f : X ⟶ Spec (.of k₀[X]))

/-- Base change $X_{\mathrm{loc}} = X \times_{\mathbb{A}^1_{k_0}}
\mathrm{Spec}(\bar{k}_0\llbracket T \rrbracket)$ over the formal trait. -/
noncomputable abbrev localTraitFamily : Scheme.{u} :=
  Limits.pullback f (localTraitToAffineLine k₀)

/-- Geometric generic fiber $X_{\bar{\eta}_{\mathrm{loc}}} = X \times_{\mathbb{A}^1_{k_0}}
\mathrm{Spec}(\Omega_{\mathrm{loc}})$. -/
noncomputable abbrev localGeomGenericFiber : Scheme.{u} :=
  Limits.pullback f (localGeomGenericToAffineLine k₀)

/-- Canonical closed-fiber inclusion $i^h : X_{0, \bar{k}_0} \to X_{\mathrm{loc}}$. -/
noncomputable def localSpecialToLocalTraitMap :
    geometricBaseChange (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
        (Polynomial.evalRingHom 0)))) ⟶
      localTraitFamily f :=
  let s := Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)))
  let k := Spec.map (CommRingCat.ofHom (algebraMap k₀ (AlgebraicClosure k₀)))
  eqToHom (geometricBaseChange_def s) ≫
    (Limits.pullback.lift
      (Limits.pullback.fst s k ≫ Limits.pullback.fst f _)
      (Limits.pullback.snd s k ≫ localOriginToTrait k₀) (by
        rw [Category.assoc, Limits.pullback.condition, Category.assoc,
          localOriginToTrait_comp_localTraitToAffineLine, ← Category.assoc, ← Category.assoc]
        congr 1; exact Limits.pullback.condition) : Limits.pullback s k ⟶ localTraitFamily f)

/-- Canonical geometric generic-fiber morphism $j^h : X_{\bar{\eta}_{\mathrm{loc}}} \to
X_{\mathrm{loc}}$. -/
noncomputable def localGeomGenericToLocalTrait :
    localGeomGenericFiber f ⟶ localTraitFamily f :=
  Limits.pullback.lift
    (Limits.pullback.fst f (localGeomGenericToAffineLine k₀))
    (Limits.pullback.snd f (localGeomGenericToAffineLine k₀) ≫ localGeomGenericToTrait k₀) <| by
      rw [Category.assoc, localGeomGenericToTrait_comp_localTraitToAffineLine,
        Limits.pullback.condition]

/-- Structure morphism $X_{\mathrm{loc}} \to X_{\bar{k}_0}$. -/
noncomputable def localTraitToGeomTotal :
    localTraitFamily f ⟶ geometricBaseChange (f ≫ Spec.map (CommRingCat.ofHom Polynomial.C)) :=
  Limits.pullback.lift
    (Limits.pullback.fst f (localTraitToAffineLine k₀))
    (Limits.pullback.snd f (localTraitToAffineLine k₀) ≫ localTraitToSpecAlgClosed k₀) <| by
      rw [Category.assoc, localTraitToSpecAlgClosed_comp_base, ← Category.assoc,
        Limits.pullback.condition, Category.assoc]

/-- Structure morphism $X_{\bar{\eta}_{\mathrm{loc}}} \to X_{\bar{k}_0}$. -/
noncomputable def localGeomGenericToGeomTotal :
    localGeomGenericFiber f ⟶
      geometricBaseChange (f ≫ Spec.map (CommRingCat.ofHom Polynomial.C)) :=
  localGeomGenericToLocalTrait f ≫ localTraitToGeomTotal f

/-- Compatibility $i^h \gg p_{\mathrm{loc}} = i_{0,\bar{k}_0}$. -/
theorem localSpecialToLocalTraitMap_comp_localTraitToGeomTotal :
    localSpecialToLocalTraitMap f ≫ localTraitToGeomTotal f =
      geometricBaseChangeMap (Limits.pullback.fst f
          (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)))) (by
        have h0 : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) ≫
            Spec.map (CommRingCat.ofHom Polynomial.C) = 𝟙 (Spec (.of k₀)) := by
          rw [← Spec.map_comp, ← Spec.map_id]; congr 1; apply CommRingCat.hom_ext; ext x; simp
        rw [← Category.assoc, Limits.pullback.condition, Category.assoc, h0,
          Category.comp_id]) := by
  dsimp only [localSpecialToLocalTraitMap, localTraitToGeomTotal]
  erw [Category.assoc, show eqToHom (geometricBaseChange_def _) = 𝟙 _ from eqToHom_refl _ _,
    Category.id_comp]
  rw [geometricBaseChangeMap_def]
  dsimp only [Limits.pullback.map]
  apply Limits.pullback.hom_ext
  · erw [Category.assoc]; simp only [Limits.pullback.lift_fst]
  · erw [Category.assoc]; simp only [Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc]
    rw [Category.assoc, localOriginToTrait_comp_localTraitToSpecAlgClosed, Category.comp_id]

/-- Compatibility $j^h \gg p_{\mathrm{loc}} = p_{\bar{\eta}_{\mathrm{loc}}}$. -/
theorem localGeomGenericToLocalTrait_comp_localTraitToGeomTotal :
    localGeomGenericToLocalTrait f ≫ localTraitToGeomTotal f =
      localGeomGenericToGeomTotal f := by
  rfl

/-- Automorphism of $X_{\bar{\eta}_{\mathrm{loc}}}$ induced by a `k₀[X]`-fixing automorphism
$\gamma : \Omega_{\mathrm{loc}} \simeq \Omega_{\mathrm{loc}}$. -/
noncomputable def localGeomGenericAutoIso
    (γ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀)
    (hγ : γ.toRingHom.comp (localGeomGenericBaseRingHom k₀) = localGeomGenericBaseRingHom k₀) :
    localGeomGenericFiber f ≅ localGeomGenericFiber f :=
  have hspec (δ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀)
      (hδ : δ.toRingHom.comp (localGeomGenericBaseRingHom k₀) =
        localGeomGenericBaseRingHom k₀) :
      Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ localGeomGenericToAffineLine k₀ =
        localGeomGenericToAffineLine k₀ := by
    dsimp only [localGeomGenericToAffineLine]
    rw [← Spec.map_comp]; congr 1; exact CommRingCat.hom_ext hδ
  have hγ' : γ.symm.toRingHom.comp (localGeomGenericBaseRingHom k₀) =
      localGeomGenericBaseRingHom k₀ :=
    RingHom.ext fun p ↦ γ.injective (by
      change γ (γ.symm (localGeomGenericBaseRingHom k₀ p)) = _
      rw [RingEquiv.apply_symm_apply]
      exact (RingHom.ext_iff.mp hγ p).symm)
  { hom := Limits.pullback.lift
      (Limits.pullback.fst f _)
      (Limits.pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom γ.toRingHom))
      (by rw [Category.assoc, hspec γ hγ, Limits.pullback.condition])
    inv := Limits.pullback.lift
      (Limits.pullback.fst f _)
      (Limits.pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom γ.symm.toRingHom))
      (by rw [Category.assoc, hspec γ.symm hγ', Limits.pullback.condition])
    hom_inv_id := by
      apply Limits.pullback.hom_ext
      · simp
      · simp only [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc,
          Category.id_comp]
        rw [← Spec.map_comp]
        convert Category.comp_id _
        rw [← Spec.map_id]; congr 1; apply CommRingCat.hom_ext; ext x; simp
    inv_hom_id := by
      apply Limits.pullback.hom_ext
      · simp
      · simp only [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc,
          Category.id_comp]
        rw [← Spec.map_comp]
        convert Category.comp_id _
        rw [← Spec.map_id]; congr 1; apply CommRingCat.hom_ext; ext x; simp }

/-- `localGeomGenericAutoIso` sends the identity ring automorphism to `Iso.refl`. -/
theorem localGeomGenericAutoIso_one :
    (localGeomGenericAutoIso f (RingEquiv.refl (localGeomGenericField k₀)) rfl).hom =
      𝟙 (localGeomGenericFiber f) := by
  dsimp only [localGeomGenericAutoIso]
  apply Limits.pullback.hom_ext
  · simp
  · simp only [Category.id_comp, Limits.pullback.lift_snd]
    convert Category.comp_id _
    rw [← Spec.map_id]; congr 1

/-- `localGeomGenericAutoIso` respects multiplication (`γ₁ * γ₂ ↦ auto γ₁ ≫ auto γ₂`). -/
theorem localGeomGenericAutoIso_mul
    {γ₁ γ₂ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀}
    {h₁ : γ₁.toRingHom.comp (localGeomGenericBaseRingHom k₀) = localGeomGenericBaseRingHom k₀}
    {h₂ : γ₂.toRingHom.comp (localGeomGenericBaseRingHom k₀) = localGeomGenericBaseRingHom k₀}
    (h₁₂ : (γ₁ * γ₂).toRingHom.comp (localGeomGenericBaseRingHom k₀) =
      localGeomGenericBaseRingHom k₀) :
    (localGeomGenericAutoIso f (γ₁ * γ₂) h₁₂).hom =
      (localGeomGenericAutoIso f γ₁ h₁).hom ≫ (localGeomGenericAutoIso f γ₂ h₂).hom := by
  dsimp only [localGeomGenericAutoIso]
  apply Limits.pullback.hom_ext
  · simp
  · simp only [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc]
    rw [← Spec.map_comp]
    rfl

/-- Any $\bar{k}_0\llparenthesis T \rrparenthesis$-fixing automorphism of $\Omega_{\mathrm{loc}}$
commutes with $j^h : X_{\bar{\eta}_{\mathrm{loc}}} \to X_{\mathrm{loc}}$. -/
theorem localGeomGenericAutoIso_comp_localGeomGenericToLocalTrait
    (γ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀)
    (hγF : γ.toRingHom.comp (algebraMap (localTraitField k₀) (localGeomGenericField k₀)) =
      algebraMap (localTraitField k₀) (localGeomGenericField k₀))
    (hγ : γ.toRingHom.comp (localGeomGenericBaseRingHom k₀) = localGeomGenericBaseRingHom k₀) :
    (localGeomGenericAutoIso f γ hγ).hom ≫ localGeomGenericToLocalTrait f =
      localGeomGenericToLocalTrait f := by
  dsimp only [localGeomGenericAutoIso, localGeomGenericToLocalTrait]
  apply Limits.pullback.hom_ext
  · simp
  · simp only [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd_assoc]
    congr 1; dsimp only [localGeomGenericToTrait]; rw [← Spec.map_comp]; congr 1
    apply CommRingCat.hom_ext; ext x; exact RingHom.congr_fun hγF x

end LocalTraitFamily

/-! ### 2. Canonical Geometric Frobenius Lift -/

section LocalFrobenius

private lemma finiteField_prime_pow (k₀ : Type u) [Field k₀] [Finite k₀] :
    ∃ e : ℕ, (ringChar k₀).Prime ∧ Nat.card k₀ = ringChar k₀ ^ e := by
  have : Fintype k₀ := Fintype.ofFinite k₀
  obtain ⟨n, hp, hcard⟩ := FiniteField.card k₀ (ringChar k₀)
  exact ⟨n, hp, by simpa [Nat.card_eq_fintype_card] using hcard⟩

/-- Inverse arithmetic Frobenius $c \mapsto c^{1/q}$ on $\bar{k}_0$ for a finite field `k₀` of
cardinality $q = |k_0|$. -/
noncomputable def geomFrobeniusAlgClosedInv (k₀ : Type u) [Field k₀] [Finite k₀] :
    AlgebraicClosure k₀ ≃+* AlgebraicClosure k₀ :=
  let e := (finiteField_prime_pow k₀).choose
  let hspec := (finiteField_prime_pow k₀).choose_spec
  have : Fact (ringChar k₀).Prime := ⟨hspec.1⟩
  have : CharP (AlgebraicClosure k₀) (ringChar k₀) := inferInstance
  (iterateFrobeniusEquiv (AlgebraicClosure k₀) (ringChar k₀) e).symm

/-- Raising `geomFrobeniusAlgClosedInv k₀ x` to the power `Nat.card k₀` recovers `x`. -/
@[simp]
theorem geomFrobeniusAlgClosedInv_pow_card (k₀ : Type u) [Field k₀] [Finite k₀]
    (x : AlgebraicClosure k₀) :
    (geomFrobeniusAlgClosedInv k₀ x) ^ Nat.card k₀ = x := by
  let e := (finiteField_prime_pow k₀).choose
  have hspec := (finiteField_prime_pow k₀).choose_spec
  have : Fact (ringChar k₀).Prime := ⟨hspec.1⟩
  change ((iterateFrobeniusEquiv (AlgebraicClosure k₀) (ringChar k₀) e).symm x) ^ Nat.card k₀ = x
  rw [hspec.2, ← iterateFrobeniusEquiv_def (AlgebraicClosure k₀) (ringChar k₀) e]
  exact RingEquiv.apply_symm_apply _ x

/-- The inverse of `geomFrobeniusAlgClosedInv k₀` is the $q$-power Frobenius `x ↦ x ^ Nat.card k₀`.
-/
theorem geomFrobeniusAlgClosedInv_symm_apply (k₀ : Type u) [Field k₀] [Finite k₀]
    (x : AlgebraicClosure k₀) :
    (geomFrobeniusAlgClosedInv k₀).symm x = x ^ Nat.card k₀ := by
  simpa [RingEquiv.apply_symm_apply] using
    (geomFrobeniusAlgClosedInv_pow_card k₀ ((geomFrobeniusAlgClosedInv k₀).symm x)).symm

/-- `geomFrobeniusAlgClosedInv k₀` fixes the base field `k₀`. -/
theorem geomFrobeniusAlgClosedInv_algebraMap (k₀ : Type u) [Field k₀] [Finite k₀] (c : k₀) :
    geomFrobeniusAlgClosedInv k₀ (algebraMap k₀ (AlgebraicClosure k₀) c) =
      algebraMap k₀ (AlgebraicClosure k₀) c := by
  have hq : (algebraMap k₀ (AlgebraicClosure k₀) c) ^ Nat.card k₀ =
      algebraMap k₀ (AlgebraicClosure k₀) c := by
    rw [← map_pow]
    congr 1
    have : Fintype k₀ := Fintype.ofFinite k₀
    simpa [Nat.card_eq_fintype_card] using FiniteField.pow_card c
  let e := (finiteField_prime_pow k₀).choose
  have hspec := (finiteField_prime_pow k₀).choose_spec
  have : Fact (ringChar k₀).Prime := ⟨hspec.1⟩
  dsimp only [geomFrobeniusAlgClosedInv]
  apply (iterateFrobeniusEquiv (AlgebraicClosure k₀) (ringChar k₀) e).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, ← hspec.2]
  exact hq.symm

/-- Coefficientwise inverse Frobenius $\sum a_n T^n \mapsto \sum a_n^{1/q} T^n$ on
$\bar{k}_0\llparenthesis T \rrparenthesis$. -/
noncomputable def localTraitFieldFrobeniusInv (k₀ : Type u) [Field k₀] [Finite k₀] :
    localTraitField k₀ ≃+* localTraitField k₀ where
  toFun := HahnSeries.mapRingHom (geomFrobeniusAlgClosedInv k₀).toRingHom
  invFun := HahnSeries.mapRingHom (geomFrobeniusAlgClosedInv k₀).symm.toRingHom
  map_mul' := map_mul _
  map_add' := map_add _
  left_inv x := by
    change (HahnSeries.mapRingHom (geomFrobeniusAlgClosedInv k₀).symm.toRingHom).comp
      (HahnSeries.mapRingHom (geomFrobeniusAlgClosedInv k₀).toRingHom) x = x
    rw [← HahnSeries.mapRingHom_comp]
    simp [RingEquiv.symm_comp]
  right_inv x := by
    change (HahnSeries.mapRingHom (geomFrobeniusAlgClosedInv k₀).toRingHom).comp
      (HahnSeries.mapRingHom (geomFrobeniusAlgClosedInv k₀).symm.toRingHom) x = x
    rw [← HahnSeries.mapRingHom_comp]
    simp [RingEquiv.comp_symm]

/-- Coefficient action of `localTraitFieldFrobeniusInv`. -/
theorem localTraitFieldFrobeniusInv_coeff (k₀ : Type u) [Field k₀] [Finite k₀]
    (x : localTraitField k₀) (n : ℤ) :
    (localTraitFieldFrobeniusInv k₀ x).coeff n = geomFrobeniusAlgClosedInv k₀ (x.coeff n) := by
  exact HahnSeries.coeff_mapRingHom (geomFrobeniusAlgClosedInv k₀).toRingHom x n

/-- Coefficient action of `(localTraitFieldFrobeniusInv k₀).symm`. -/
theorem localTraitFieldFrobeniusInv_symm_coeff (k₀ : Type u) [Field k₀] [Finite k₀]
    (x : localTraitField k₀) (n : ℤ) :
    ((localTraitFieldFrobeniusInv k₀).symm x).coeff n =
      (geomFrobeniusAlgClosedInv k₀).symm (x.coeff n) := by
  exact HahnSeries.coeff_mapRingHom (geomFrobeniusAlgClosedInv k₀).symm.toRingHom x n

/-- Action of `localTraitFieldFrobeniusInv` on constant Laurent series `HahnSeries.C c`. -/
theorem localTraitFieldFrobeniusInv_C (k₀ : Type u) [Field k₀] [Finite k₀]
    (c : AlgebraicClosure k₀) :
    localTraitFieldFrobeniusInv k₀ (HahnSeries.C c) =
      HahnSeries.C (geomFrobeniusAlgClosedInv k₀ c) := by
  ext n
  rw [HahnSeries.C_apply, HahnSeries.C_apply, localTraitFieldFrobeniusInv_coeff]
  simp [HahnSeries.coeff_single]
  split_ifs <;> simp

/-- `localTraitFieldFrobeniusInv` fixes the uniformizer `T = HahnSeries.single 1 1`. -/
@[simp]
theorem localTraitFieldFrobeniusInv_single_one (k₀ : Type u) [Field k₀] [Finite k₀] :
    localTraitFieldFrobeniusInv k₀ (HahnSeries.single 1 (1 : AlgebraicClosure k₀)) =
      HahnSeries.single 1 1 := by
  ext n
  rw [localTraitFieldFrobeniusInv_coeff]
  simp [HahnSeries.coeff_single]

/-- `localTraitFieldFrobeniusInv` fixes the base polynomial ring `k₀[X]`. -/
theorem localTraitFieldFrobeniusInv_comp_base (k₀ : Type u) [Field k₀] [Finite k₀] :
    (localTraitFieldFrobeniusInv k₀).toRingHom.comp (localTraitFieldBaseRingHom k₀) =
      localTraitFieldBaseRingHom k₀ := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, localTraitFieldBaseRingHom,
      localTraitBaseRingHom_C, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C]
    change localTraitFieldFrobeniusInv k₀
        (HahnSeries.C (algebraMap k₀ (AlgebraicClosure k₀) c)) =
      HahnSeries.C (algebraMap k₀ (AlgebraicClosure k₀) c)
    rw [localTraitFieldFrobeniusInv_C, geomFrobeniusAlgClosedInv_algebraMap]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, localTraitFieldBaseRingHom,
      localTraitBaseRingHom_X, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X]
    exact localTraitFieldFrobeniusInv_single_one k₀

/-- Predicate expressing that `σ : Ω_loc ≃+* Ω_loc` lifts `localTraitFieldFrobeniusInv k₀`
(the coefficientwise $1/q$-power Frobenius on $\bar{k}_0\llparenthesis T \rrparenthesis$). -/
@[expose] def IsLocalGeomFrobeniusLift (k₀ : Type u) [Field k₀] [Finite k₀]
    (σ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀) : Prop :=
  σ.toRingHom.comp (algebraMap (localTraitField k₀) (localGeomGenericField k₀)) =
    (algebraMap (localTraitField k₀) (localGeomGenericField k₀)).comp
      (localTraitFieldFrobeniusInv k₀).toRingHom

/-- Any finite field `k₀` admits a local geometric Frobenius lift `σ` on `Ω_loc`. -/
theorem exists_localGeomFrobeniusLift (k₀ : Type u) [Field k₀] [Finite k₀] :
    ∃ σ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀,
      IsLocalGeomFrobeniusLift k₀ σ :=
  ⟨IsAlgClosure.equivOfEquiv (localGeomGenericField k₀) (localGeomGenericField k₀)
    (localTraitFieldFrobeniusInv k₀),
    IsAlgClosure.equivOfEquiv_comp_algebraMap (localGeomGenericField k₀)
      (localGeomGenericField k₀) (localTraitFieldFrobeniusInv k₀)⟩

/-- A local geometric Frobenius lift fixes `k₀[X]` inside `Ω_loc`. -/
theorem isLocalGeomFrobeniusLift_comp_base {k₀ : Type u} [Field k₀] [Finite k₀]
    {σ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀}
    (hσ : IsLocalGeomFrobeniusLift k₀ σ) :
    σ.toRingHom.comp (localGeomGenericBaseRingHom k₀) = localGeomGenericBaseRingHom k₀ := by
  dsimp only [localGeomGenericBaseRingHom]
  rw [← RingHom.comp_assoc, hσ, RingHom.comp_assoc, localTraitFieldFrobeniusInv_comp_base]

/-- Canonical geometric Frobenius automorphism on $H^n(X_{\bar{\eta}_{\mathrm{loc}}},
\overline{\mathbb{Q}}_\ell)$ induced by a local geometric Frobenius lift `σ`. -/
noncomputable def localGeomGenericFrobeniusPullback {k₀ : Type u} [Field k₀] [Finite k₀]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k₀[X]))
    (σ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀)
    (hσ : IsLocalGeomFrobeniusLift k₀ σ) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    (localGeomGenericFiber f).EllAdicCohomologyAlgClosed ℓ n ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      (localGeomGenericFiber f).EllAdicCohomologyAlgClosed ℓ n :=
  Scheme.ellAdicCohomologyAlgClosedIsoOfIso
    (localGeomGenericAutoIso f σ (isLocalGeomFrobeniusLift_comp_base hσ)) ℓ n

/-- Underlying linear map of `localGeomGenericFrobeniusPullback`. -/
@[simp]
theorem localGeomGenericFrobeniusPullback_toLinearMap {k₀ : Type u} [Field k₀] [Finite k₀]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k₀[X]))
    (σ : localGeomGenericField k₀ ≃+* localGeomGenericField k₀)
    (hσ : IsLocalGeomFrobeniusLift k₀ σ) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    (localGeomGenericFrobeniusPullback f σ hσ ℓ n).toLinearMap =
      (localGeomGenericAutoIso f σ
        (isLocalGeomFrobeniusLift_comp_base hσ)).hom.ellAdicCohomologyAlgClosedPullback ℓ n := by
  exact Scheme.ellAdicCohomologyAlgClosedIsoOfIso_toLinearMap _ ℓ n

end LocalFrobenius

end PaperLib.AlgebraicGeometry.PerverseSheaves
