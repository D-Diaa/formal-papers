module

public import PaperLib.AlgebraicGeometry.AffineSpace.HomotopyInvariance.CechPullback
public import PaperLib.AlgebraicGeometry.LinearSystem.TwistingMultigradedInterop.TwistingChartBridge
public import PaperLib.AlgebraicGeometry.LineBundle.DolgachevPicard
public import PaperLib.AlgebraicGeometry.Picard.Cech

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Sets.Opens
import PaperLib.AlgebraicGeometry.Scheme.GroupAction.InvariantOpen
import PaperLib.AlgebraicGeometry.LineBundle.EquivariantPicard
import PaperLib.AlgebraicGeometry.LineBundle.Linearization
import PaperLib.AlgebraicGeometry.Picard.Basic
import PaperLib.AlgebraicGeometry.Picard.Cocycle
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Equivariant Picard Dolgachev Obstructions and Čech Data of Serre Twisting Sheaves

This module bridges the global-units / Dolgachev obstruction machinery of
`PaperLib.AlgebraicGeometry.LineBundle.DolgachevPicard`, the Čech Picard theory of
`PaperLib.AlgebraicGeometry.Picard.Cech`, and the homogeneous chart cocycles of
`TwistingChartBridge`:

1. **Global units, diagonal actions, and $H^2$ pullback functoriality**:
   `globalUnitsPullbackHom_id`, `globalUnitsPullbackHom_comp`,
   `globalUnitsPullback_aut_inv_eq_smul`, `globalUnitsPullback_diagonalAction_inv`,
   `globalUnitsH2Pullback_functorial`, and pullback composition laws with `diagonalAction` and
   `dolgachevObstruction`.
2. **Serre twisting sheaves `𝒪(n)` as glued Čech invertible sheaves**:
   `twistingChartCocycle`, `twistingChartCocycleHom`, `twistingSheafIsoGlued`,
   `twistingSheaf_invertibleCechData`, and
   `twistingSheaf_eq_gluedInvertibleSheaf_twistingChartCocycle`.
3. **Equivariant Čech pullbacks, linearization criteria, and twisting invariance**:
   `unitOneCocycle_pullback_eq_of_equivariant`, `linearization_iff_obstructionCocycle_eq_one`,
   `mem_range_forgetToFixedHom_of_cechCocycle_invariant`,
   `dolgachevObstruction_gluedInvertibleSheaf_pullback`,
   `dolgachevObstruction_twistingSheaf_invariant`,
   and the tensor-power scaling law `dolgachevObstruction_twistingSheaf_zpow`.
4. **Non-vacuity and sharpness witnesses** over `projectiveLine ℚ`, `MvPolynomial (Fin 2) ℚ`,
   and `Spec (.of ℚ)`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.EquivariantPicard groupCohomology

namespace AlgebraicGeometry.TwistingMultigradedInterop

/-! ### Section 1: Global Units Functoriality, Diagonal Actions, and `H^2` Pullbacks -/

section GlobalUnitsAndH2

universe u v

variable {S X Y Z : Scheme.{u}} {G : Type v} [Group G]

/-- Pulling back global units along the identity morphism is the identity homomorphism. -/
@[simp]
theorem globalUnitsPullbackHom_id (X : Scheme.{u}) :
    Scheme.globalUnitsPullbackHom (𝟙 X) = MonoidHom.id Γ(X, ⊤)ˣ := by
  ext u; rw [MonoidHom.id_apply, Scheme.globalUnitsPullbackHom_val, Scheme.Hom.id_appTop,
    CommRingCat.id_apply]

/-- Pulling back global units is contravariantly functorial under scheme composition. -/
@[simp]
theorem globalUnitsPullbackHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Scheme.globalUnitsPullbackHom f).comp (Scheme.globalUnitsPullbackHom g) =
      Scheme.globalUnitsPullbackHom (f ≫ g) := by
  ext u; rw [MonoidHom.comp_apply, Scheme.globalUnitsPullbackHom_val,
    Scheme.globalUnitsPullbackHom_val, Scheme.globalUnitsPullbackHom_val,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- For an action `σ : G →* Aut X`, pulling back global units along `(σ g).asIso.inv` agrees
with the left `G`-action `g • ·` from `Scheme.globalUnitsMulDistribMulAction σ`. -/
theorem globalUnitsPullback_aut_inv_eq_smul {σ : G →* Aut X} (g : G) (u : Γ(X, ⊤)ˣ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    Scheme.globalUnitsPullbackHom (σ g).asIso.inv u = g • u := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ; ext
  rw [Scheme.globalUnitsPullbackHom_val, Scheme.globalUnitsMulDistribMulAction_smul_val,
    show (σ g⁻¹).asIso.hom = (σ g).asIso.inv from by rw [map_inv]; rfl]

/-- Pulling back global units along `(σ g).asIso.hom` acts as `g⁻¹ • ·`. -/
theorem globalUnitsPullback_aut_hom_eq_inv_smul {σ : G →* Aut X} (g : G) (u : Γ(X, ⊤)ˣ) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    Scheme.globalUnitsPullbackHom (σ g).asIso.hom u = g⁻¹ • u := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ; ext
  rw [Scheme.globalUnitsPullbackHom_val, Scheme.globalUnitsMulDistribMulAction_smul_val, inv_inv]

/-- Global-unit action formula on a fiber product `X ×_S Y` equipped with
`Scheme.diagonalAction σX σY hσX hσY`: pulling back along `(diagonalAction ... g).asIso.inv`
agrees with `g • ·`. -/
theorem globalUnitsPullback_diagonalAction_inv {f : X ⟶ S} {d : Y ⟶ S}
    (σX : G →* Aut X) (σY : G →* Aut Y)
    (hσX : ∀ g : G, (σX g).asIso.hom ≫ f = f)
    (hσY : ∀ g : G, (σY g).asIso.hom ≫ d = d)
    (g : G) (u : Γ(Limits.pullback f d, ⊤)ˣ) :
    let σP := Scheme.diagonalAction σX σY hσX hσY
    let _ := Scheme.globalUnitsMulDistribMulAction σP
    Scheme.globalUnitsPullbackHom (σP g).asIso.inv u = g • u :=
  globalUnitsPullback_aut_inv_eq_smul (σ := Scheme.diagonalAction σX σY hσX hσY) g u

/-- Pulling back global units from `X` to `X ×_S Y` intertwines `(diagonalAction ... g).asIso.inv`
with the `G`-action on `X`. -/
theorem globalUnitsPullback_diagonalAction_fst_inv {f : X ⟶ S} {d : Y ⟶ S}
    (σX : G →* Aut X) (σY : G →* Aut Y)
    (hσX : ∀ g : G, (σX g).asIso.hom ≫ f = f)
    (hσY : ∀ g : G, (σY g).asIso.hom ≫ d = d)
    (g : G) (u : Γ(X, ⊤)ˣ) :
    let σP := Scheme.diagonalAction σX σY hσX hσY
    let _ := Scheme.globalUnitsMulDistribMulAction σX
    Scheme.globalUnitsPullbackHom (σP g).asIso.inv
        (Scheme.globalUnitsPullbackHom (Limits.pullback.fst f d) u) =
      Scheme.globalUnitsPullbackHom (Limits.pullback.fst f d) (g • u) := by
  dsimp only; rw [globalUnitsPullback_diagonalAction_inv]
  exact (Scheme.globalUnitsPullbackHom_smul (Limits.pullback.fst f d)
    (Scheme.diagonalAction_comp_fst σX σY hσX hσY) g u).symm

/-- Pulling back global units from `Y` to `X ×_S Y` intertwines `(diagonalAction ... g).asIso.inv`
with the `G`-action on `Y`. -/
theorem globalUnitsPullback_diagonalAction_snd_inv {f : X ⟶ S} {d : Y ⟶ S}
    (σX : G →* Aut X) (σY : G →* Aut Y)
    (hσX : ∀ g : G, (σX g).asIso.hom ≫ f = f)
    (hσY : ∀ g : G, (σY g).asIso.hom ≫ d = d)
    (g : G) (u : Γ(Y, ⊤)ˣ) :
    let σP := Scheme.diagonalAction σX σY hσX hσY
    let _ := Scheme.globalUnitsMulDistribMulAction σY
    Scheme.globalUnitsPullbackHom (σP g).asIso.inv
        (Scheme.globalUnitsPullbackHom (Limits.pullback.snd f d) u) =
      Scheme.globalUnitsPullbackHom (Limits.pullback.snd f d) (g • u) := by
  dsimp only; rw [globalUnitsPullback_diagonalAction_inv]
  exact (Scheme.globalUnitsPullbackHom_smul (Limits.pullback.snd f d)
    (Scheme.diagonalAction_comp_snd σX σY hσX hσY) g u).symm

/-- Specialization of `globalUnitsPullback_diagonalAction_inv` to `Scheme.overDiagonalAction`. -/
theorem globalUnitsPullback_overDiagonalAction_inv [Scheme.Over X S] [Scheme.Over Y S]
    (σX : G →* Aut X) (σY : G →* Aut Y)
    (hσX : ∀ g : G, (σX g).asIso.hom ≫ (X ↘ S) = (X ↘ S))
    (hσY : ∀ g : G, (σY g).asIso.hom ≫ (Y ↘ S) = (Y ↘ S))
    (g : G) (u : Γ(Limits.pullback (X ↘ S) (Y ↘ S), ⊤)ˣ) :
    let σP := Scheme.overDiagonalAction σX σY hσX hσY
    let _ := Scheme.globalUnitsMulDistribMulAction σP
    Scheme.globalUnitsPullbackHom (σP g).asIso.inv u = g • u :=
  globalUnitsPullback_diagonalAction_inv σX σY hσX hσY g u

/-- `Scheme.globalUnitsH2PullbackHom` sends the identity morphism to the identity on `H²`. -/
@[simp]
theorem globalUnitsH2PullbackHom_id (σ : G →* Aut X) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    Scheme.globalUnitsH2PullbackHom (𝟙 X) (fun g ↦ by simp) =
      MonoidHom.id (MulH2 G Γ(X, ⊤)ˣ) := by
  dsimp only; let _ := Scheme.globalUnitsMulDistribMulAction σ
  refine MonoidHom.ext fun q ↦ ?_; obtain ⟨c, rfl⟩ := MulH2.mk_surjective q
  rw [MonoidHom.id_apply, Scheme.globalUnitsH2PullbackHom_mk]
  refine congrArg (MulH2.mk _ _) (DFunLike.ext _ _ fun p ↦ ?_)
  rw [MulTwoCocycle.map_apply, globalUnitsPullbackHom_id, MonoidHom.id_apply]

/-- **Contravariant functoriality of `H²(G, Γ(-, 𝒪^×))` pullback**: for equivariant morphisms
`f : Z ⟶ Y` and `h : Y ⟶ X`, composing `globalUnitsH2PullbackHom` equals pulling back along
`f ≫ h`. -/
theorem globalUnitsH2Pullback_functorial {σX : G →* Aut X} {σY : G →* Aut Y} {σZ : G →* Aut Z}
    (f : Z ⟶ Y) (hf : ∀ g : G, (σZ g).asIso.hom ≫ f = f ≫ (σY g).asIso.hom)
    (h : Y ⟶ X) (hh : ∀ g : G, (σY g).asIso.hom ≫ h = h ≫ (σX g).asIso.hom) :
    let hcomp : ∀ g : G, (σZ g).asIso.hom ≫ (f ≫ h) = (f ≫ h) ≫ (σX g).asIso.hom :=
      fun g ↦ by rw [← Category.assoc, hf g, Category.assoc, hh g, ← Category.assoc]
    let _ := Scheme.globalUnitsMulDistribMulAction σX
    let _ := Scheme.globalUnitsMulDistribMulAction σY
    let _ := Scheme.globalUnitsMulDistribMulAction σZ
    (Scheme.globalUnitsH2PullbackHom f hf).comp (Scheme.globalUnitsH2PullbackHom h hh) =
      Scheme.globalUnitsH2PullbackHom (f ≫ h) hcomp := by
  intro hcomp; dsimp only
  let _ := Scheme.globalUnitsMulDistribMulAction σX
  let _ := Scheme.globalUnitsMulDistribMulAction σY
  let _ := Scheme.globalUnitsMulDistribMulAction σZ
  refine MonoidHom.ext fun q ↦ ?_; obtain ⟨c, rfl⟩ := MulH2.mk_surjective q
  rw [MonoidHom.comp_apply, Scheme.globalUnitsH2PullbackHom_mk, Scheme.globalUnitsH2PullbackHom_mk,
    Scheme.globalUnitsH2PullbackHom_mk]
  refine congrArg (MulH2.mk _ _) (DFunLike.ext _ _ fun p ↦ ?_)
  rw [MulTwoCocycle.map_apply, MulTwoCocycle.map_apply, MulTwoCocycle.map_apply,
    ← globalUnitsPullbackHom_comp f h, MonoidHom.comp_apply]

/-- Factoring an equivariant pullback into `X ×_S Y` through the first projection on `H²`. -/
theorem globalUnitsH2Pullback_diagonalAction_fst_comp {f : X ⟶ S} {d : Y ⟶ S}
    (σX : G →* Aut X) (σY : G →* Aut Y)
    (hσX : ∀ g : G, (σX g).asIso.hom ≫ f = f)
    (hσY : ∀ g : G, (σY g).asIso.hom ≫ d = d)
    {σZ : G →* Aut Z} (p : Z ⟶ Limits.pullback f d)
    (hp : ∀ g : G, (σZ g).asIso.hom ≫ p =
      p ≫ (Scheme.diagonalAction σX σY hσX hσY g).asIso.hom) :
    let hcomp : ∀ g : G, (σZ g).asIso.hom ≫ (p ≫ Limits.pullback.fst f d) =
        (p ≫ Limits.pullback.fst f d) ≫ (σX g).asIso.hom :=
      fun g ↦ by
        rw [← Category.assoc, hp g, Category.assoc,
          Scheme.diagonalAction_comp_fst σX σY hσX hσY g, ← Category.assoc]
    let _ := Scheme.globalUnitsMulDistribMulAction σX
    let _ := Scheme.globalUnitsMulDistribMulAction (Scheme.diagonalAction σX σY hσX hσY)
    let _ := Scheme.globalUnitsMulDistribMulAction σZ
    (Scheme.globalUnitsH2PullbackHom p hp).comp
        (Scheme.globalUnitsH2PullbackHom (Limits.pullback.fst f d)
          (Scheme.diagonalAction_comp_fst σX σY hσX hσY)) =
      Scheme.globalUnitsH2PullbackHom (p ≫ Limits.pullback.fst f d) hcomp :=
  globalUnitsH2Pullback_functorial p hp (Limits.pullback.fst f d)
    (Scheme.diagonalAction_comp_fst σX σY hσX hσY)

/-- Factoring an equivariant pullback into `X ×_S Y` through the second projection on `H²`. -/
theorem globalUnitsH2Pullback_diagonalAction_snd_comp {f : X ⟶ S} {d : Y ⟶ S}
    (σX : G →* Aut X) (σY : G →* Aut Y)
    (hσX : ∀ g : G, (σX g).asIso.hom ≫ f = f)
    (hσY : ∀ g : G, (σY g).asIso.hom ≫ d = d)
    {σZ : G →* Aut Z} (p : Z ⟶ Limits.pullback f d)
    (hp : ∀ g : G, (σZ g).asIso.hom ≫ p =
      p ≫ (Scheme.diagonalAction σX σY hσX hσY g).asIso.hom) :
    let hcomp : ∀ g : G, (σZ g).asIso.hom ≫ (p ≫ Limits.pullback.snd f d) =
        (p ≫ Limits.pullback.snd f d) ≫ (σY g).asIso.hom :=
      fun g ↦ by
        rw [← Category.assoc, hp g, Category.assoc,
          Scheme.diagonalAction_comp_snd σX σY hσX hσY g, ← Category.assoc]
    let _ := Scheme.globalUnitsMulDistribMulAction σY
    let _ := Scheme.globalUnitsMulDistribMulAction (Scheme.diagonalAction σX σY hσX hσY)
    let _ := Scheme.globalUnitsMulDistribMulAction σZ
    (Scheme.globalUnitsH2PullbackHom p hp).comp
        (Scheme.globalUnitsH2PullbackHom (Limits.pullback.snd f d)
          (Scheme.diagonalAction_comp_snd σX σY hσX hσY)) =
      Scheme.globalUnitsH2PullbackHom (p ≫ Limits.pullback.snd f d) hcomp :=
  globalUnitsH2Pullback_functorial p hp (Limits.pullback.snd f d)
    (Scheme.diagonalAction_comp_snd σX σY hσX hσY)

/-- Composing Dolgachev's obstruction along two equivariant morphisms `Z ⟶ Y ⟶ X`. -/
theorem dolgachevObstruction_pullback_comp {σX : G →* Aut X} {σY : G →* Aut Y} {σZ : G →* Aut Z}
    (f : Z ⟶ Y) (hf : ∀ g : G, (σZ g).asIso.hom ≫ f = f ≫ (σY g).asIso.hom)
    (h : Y ⟶ X) (hh : ∀ g : G, (σY g).asIso.hom ≫ h = h ≫ (σX g).asIso.hom)
    (a : fixedPicardSubgroup σX) :
    let hcomp : ∀ g : G, (σZ g).asIso.hom ≫ (f ≫ h) = (f ≫ h) ≫ (σX g).asIso.hom :=
      fun g ↦ by rw [← Category.assoc, hf g, Category.assoc, hh g, ← Category.assoc]
    let _ := Scheme.globalUnitsMulDistribMulAction σX
    let _ := Scheme.globalUnitsMulDistribMulAction σZ
    dolgachevObstruction σZ (fixedPicardPullbackHom f hf (fixedPicardPullbackHom h hh a)) =
      Scheme.globalUnitsH2PullbackHom (f ≫ h) hcomp (dolgachevObstruction σX a) := by
  intro hcomp; dsimp only
  let _ := Scheme.globalUnitsMulDistribMulAction σX
  let _ := Scheme.globalUnitsMulDistribMulAction σY
  let _ := Scheme.globalUnitsMulDistribMulAction σZ
  rw [dolgachevObstruction_pullback f hf, dolgachevObstruction_pullback h hh,
    ← MonoidHom.comp_apply, globalUnitsH2Pullback_functorial f hf h hh]

end GlobalUnitsAndH2

/-! ### Section 2: Serre Twisting Sheaves as Glued Čech Invertible Sheaves -/

section TwistingCechBridge

universe u w

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

private lemma resUnits_chartTransitionUnit {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    {U V : (Proj 𝒜).Opens} (hUf : U ≤ Proj.basicOpen 𝒜 f) (hUg : U ≤ Proj.basicOpen 𝒜 g)
    (hVU : V ≤ U) :
    Scheme.resUnits hVU (chartTransitionUnit hf hg hUf hUg) =
      chartTransitionUnit hf hg (hVU.trans hUf) (hVU.trans hUg) := by
  rw [Scheme.resUnits_def]
  exact res_chartTransitionUnit hf hg hUf hUg (homOfLE hVU)

/-- Multiplicative Čech `1`-cocycle `(f_j / f_i)^n` of `Proj.twistingSheaf 𝒜 n` on the basic
open family `fun i ↦ Proj.basicOpen 𝒜 (f i)` for degree-one homogeneous elements `f : τ → A`. -/
def twistingChartCocycle {τ : Type w} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1) (n : ℤ) :
    UnitOneCocycle (fun i ↦ Proj.basicOpen 𝒜 (f i)) :=
  ⟨fun i j ↦ chartTransitionUnit (hf i) (hf j) inf_le_left inf_le_right ^ n,
    (mem_unitOneCocycleSubgroup_iff _).mpr fun i j k ↦ by
      rw [map_zpow, map_zpow, map_zpow, resUnits_chartTransitionUnit,
        resUnits_chartTransitionUnit, resUnits_chartTransitionUnit, ← mul_zpow,
        chartTransitionUnit_mul_chartTransitionUnit]⟩

/-- Entry formula `(twistingChartCocycle 𝒜 f hf n).1 i j = (f_j / f_i)^n`. -/
@[simp]
theorem twistingChartCocycle_apply {τ : Type w} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (n : ℤ) (i j : τ) :
    (twistingChartCocycle 𝒜 f hf n).1 i j =
      chartTransitionUnit (hf i) (hf j) inf_le_left inf_le_right ^ n := by rfl

/-- Degree-zero twisting cocycle is trivial. -/
@[simp]
theorem twistingChartCocycle_zero {τ : Type w} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1) :
    twistingChartCocycle 𝒜 f hf 0 = 1 := by ext i j; simp [twistingChartCocycle_apply]

/-- Additivity of twisting Čech cocycles in the twist degree `n`. -/
@[simp]
theorem twistingChartCocycle_add {τ : Type w} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (m n : ℤ) :
    twistingChartCocycle 𝒜 f hf (m + n) =
      twistingChartCocycle 𝒜 f hf m * twistingChartCocycle 𝒜 f hf n := by
  ext i j; simp [twistingChartCocycle_apply, zpow_add]

/-- Negating the twist degree inverts the twisting Čech cocycle. -/
@[simp]
theorem twistingChartCocycle_neg {τ : Type w} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1) (n : ℤ) :
    twistingChartCocycle 𝒜 f hf (-n) = (twistingChartCocycle 𝒜 f hf n)⁻¹ := by
  ext i j; simp [twistingChartCocycle_apply]

/-- Group homomorphism `Multiplicative ℤ →* UnitOneCocycle (fun i ↦ Proj.basicOpen 𝒜 (f i))`
sending `n` to the degree-`n` twisting Čech `1`-cocycle. -/
def twistingChartCocycleHom {τ : Type w} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1) :
    Multiplicative ℤ →* UnitOneCocycle (fun i ↦ Proj.basicOpen 𝒜 (f i)) where
  toFun n := twistingChartCocycle 𝒜 f hf n.toAdd
  map_one' := twistingChartCocycle_zero 𝒜 f hf
  map_mul' m n := twistingChartCocycle_add 𝒜 f hf m.toAdd n.toAdd

/-- Evaluation of `twistingChartCocycleHom` at `Multiplicative.ofAdd n`. -/
@[simp]
theorem twistingChartCocycleHom_apply {τ : Type w} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1) (n : ℤ) :
    twistingChartCocycleHom 𝒜 f hf (Multiplicative.ofAdd n) = twistingChartCocycle 𝒜 f hf n := by
  rfl

/-- Compatibility of `twistingChartCocycle` with `zpow`. -/
@[simp]
theorem twistingChartCocycle_one_zpow {τ : Type w} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1) (n : ℤ) :
    (twistingChartCocycle 𝒜 f hf 1) ^ n = twistingChartCocycle 𝒜 f hf n := by
  change (twistingChartCocycleHom 𝒜 f hf (Multiplicative.ofAdd (1 : ℤ))) ^ n =
    twistingChartCocycleHom 𝒜 f hf (Multiplicative.ofAdd n)
  rw [← map_zpow]; congr 1; rw [← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- Every `Proj.twistingSheaf 𝒜 n` is an invertible sheaf on `Proj 𝒜` whenever a degree-one
family `f : τ → A` (`τ : Type u`) has `IsOpenCover (fun i ↦ Proj.basicOpen 𝒜 (f i))`. -/
theorem isInvertible_twistingSheaf_of_isOpenCover {τ : Type u} (f : τ → A)
    (hf : ∀ i, f i ∈ 𝒜 1) (hcover : IsOpenCover (fun i ↦ Proj.basicOpen 𝒜 (f i))) (n : ℤ) :
    SheafOfModules.isInvertible (Proj 𝒜) (Proj.twistingSheaf 𝒜 n) :=
  Proj.isInvertible_twistingSheaf_of_iSup_eq_top f hf hcover.iSup_eq_top n

private lemma res_chartSectionsLinearEquiv_symm (n : ℤ) {g : A} (hg : g ∈ 𝒜 1)
    {U V : (Proj 𝒜).Opens} (hU : U ≤ Proj.basicOpen 𝒜 g) (i : V ⟶ U)
    (s : Γ(Proj.twistingSheaf 𝒜 n, U)) :
    (Proj 𝒜).presheaf.map i.op ((Proj.twistingSheaf.chartSectionsLinearEquiv n g hg U hU).symm s) =
      (Proj.twistingSheaf.chartSectionsLinearEquiv n g hg V (i.le.trans hU)).symm
        ((Proj.twistingSheaf 𝒜 n).presheaf.map i.op s) := by
  symm; rw [LinearEquiv.symm_apply_eq,
    ← Proj.twistingSheaf.res_chartSectionsLinearEquiv n g hg U hU i, LinearEquiv.apply_symm_apply]

private noncomputable def twistingToGluedF {τ : Type u} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (n : ℤ) (V : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 n, V)) (i : τ) :
    Γ(Proj 𝒜, V ⊓ Proj.basicOpen 𝒜 (f i)) :=
  (Proj.twistingSheaf.chartSectionsLinearEquiv n (f i) (hf i)
      (V ⊓ Proj.basicOpen 𝒜 (f i)) inf_le_right).symm
    ((Proj.twistingSheaf 𝒜 n).presheaf.map (homOfLE inf_le_left).op s)

private lemma twistingToGlued_hmem {τ : Type u} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (n : ℤ) (V : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 n, V)) :
    IsCocycleSectionTuple (fun i ↦ Proj.basicOpen 𝒜 (f i)) (twistingChartCocycle 𝒜 f hf n)
      (twistingToGluedF 𝒜 f hf n V s) :=
  (isCocycleSectionTuple_iff (fun i ↦ Proj.basicOpen 𝒜 (f i))
      (twistingChartCocycle 𝒜 f hf n)).mpr fun i j ↦ by
    let U : τ → (Proj 𝒜).Opens := fun k ↦ Proj.basicOpen 𝒜 (f k)
    dsimp only [twistingToGluedF]
    rw [res_chartSectionsLinearEquiv_symm 𝒜 n (hf i) inf_le_right (homOfLE inf_le_left),
      res_chartSectionsLinearEquiv_symm 𝒜 n (hf j) inf_le_right
        (homOfLE (inf_le_inf_right (U j) inf_le_left))]
    have hres :
        (Proj.twistingSheaf 𝒜 n).presheaf.map (homOfLE (inf_le_left :
            (V ⊓ U i) ⊓ U j ≤ V ⊓ U i)).op
          ((Proj.twistingSheaf 𝒜 n).presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op s) =
        (Proj.twistingSheaf 𝒜 n).presheaf.map (homOfLE (inf_le_inf_right (U j) inf_le_left :
            (V ⊓ U i) ⊓ U j ≤ V ⊓ U j)).op
          ((Proj.twistingSheaf 𝒜 n).presheaf.map
            (homOfLE (inf_le_left : V ⊓ U j ≤ V)).op s) := by
      rw [← ConcreteCategory.comp_apply, ← (Proj.twistingSheaf 𝒜 n).presheaf.map_comp,
        ← ConcreteCategory.comp_apply, ← (Proj.twistingSheaf 𝒜 n).presheaf.map_comp]; congr 2
    rw [hres]
    set sj := (Proj.twistingSheaf 𝒜 n).presheaf.map
      (homOfLE (inf_le_inf_right (U j) inf_le_left : (V ⊓ U i) ⊓ U j ≤ V ⊓ U j)).op
      ((Proj.twistingSheaf 𝒜 n).presheaf.map (homOfLE (inf_le_left : V ⊓ U j ≤ V)).op s)
    conv_lhs =>
      rw [← LinearEquiv.apply_symm_apply
        (Proj.twistingSheaf.chartSectionsLinearEquiv n (f j) (hf j) ((V ⊓ U i) ⊓ U j) inf_le_right)
        sj]
    rw [chartSectionsLinearEquiv_symm_comp_apply]; congr 1
    have hunit : Scheme.resUnits (inf_le_inf inf_le_right le_rfl : (V ⊓ U i) ⊓ U j ≤ U i ⊓ U j)
          ((twistingChartCocycle 𝒜 f hf n).1 i j) =
        chartTransitionUnit (hf i) (hf j) (inf_le_left.trans inf_le_right) inf_le_right ^ n := by
      rw [twistingChartCocycle_apply, map_zpow, resUnits_chartTransitionUnit]
    rw [← Scheme.resUnits_coe]
    exact (congrArg Units.val hunit).symm

private lemma twistingToGlued_hadd {τ : Type u} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (n : ℤ) (V : (Proj 𝒜).Opens) (s t : Γ(Proj.twistingSheaf 𝒜 n, V)) (i : τ) :
    twistingToGluedF 𝒜 f hf n V (s + t) i =
      twistingToGluedF 𝒜 f hf n V s i + twistingToGluedF 𝒜 f hf n V t i := by
  dsimp only [twistingToGluedF]; rw [map_add, map_add]

private lemma twistingToGlued_hsmul {τ : Type u} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (n : ℤ) (V : (Proj 𝒜).Opens) (r : Γ(Proj 𝒜, V)) (s : Γ(Proj.twistingSheaf 𝒜 n, V))
    (i : τ) :
    twistingToGluedF 𝒜 f hf n V (r • s) i =
      (Proj 𝒜).presheaf.map (homOfLE inf_le_left).op r * twistingToGluedF 𝒜 f hf n V s i := by
  dsimp only [twistingToGluedF]
  rw [Scheme.Modules.map_smul, LinearEquiv.map_smul, smul_eq_mul]

private lemma twistingToGlued_hnat {τ : Type u} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (n : ℤ) {V W : (Proj 𝒜).Opens} (φ : W ⟶ V) (s : Γ(Proj.twistingSheaf 𝒜 n, V)) (i : τ) :
    twistingToGluedF 𝒜 f hf n W ((Proj.twistingSheaf 𝒜 n).presheaf.map φ.op s) i =
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_inf_right (Proj.basicOpen 𝒜 (f i)) φ.le)).op
        (twistingToGluedF 𝒜 f hf n V s i) := by
  dsimp only [twistingToGluedF]
  rw [res_chartSectionsLinearEquiv_symm 𝒜 n (hf i) inf_le_right
    (homOfLE (inf_le_inf_right (Proj.basicOpen 𝒜 (f i)) φ.le))]; congr 1

private noncomputable def twistingToGluedHom {τ : Type u} (f : τ → A)
    (hf : ∀ i, f i ∈ 𝒜 1) (n : ℤ) :
    Proj.twistingSheaf 𝒜 n ⟶
      gluedModuleOfCocycle (fun i ↦ Proj.basicOpen 𝒜 (f i)) (twistingChartCocycle 𝒜 f hf n) :=
  liftToGluedModule (fun i ↦ Proj.basicOpen 𝒜 (f i)) (twistingChartCocycle 𝒜 f hf n)
    (twistingToGluedF 𝒜 f hf n) (twistingToGlued_hadd 𝒜 f hf n)
    (twistingToGlued_hsmul 𝒜 f hf n) (twistingToGlued_hnat 𝒜 f hf n)
    (twistingToGlued_hmem 𝒜 f hf n)

private lemma gluedSectionVal_twistingToGluedHom_app {τ : Type u} (f : τ → A)
    (hf : ∀ i, f i ∈ 𝒜 1) (n : ℤ) (V : (Proj 𝒜).Opens)
    (s : Γ(Proj.twistingSheaf 𝒜 n, V)) (i : τ) :
    gluedSectionVal (fun j ↦ Proj.basicOpen 𝒜 (f j))
        ((twistingToGluedHom 𝒜 f hf n).app V s) i =
      (Proj.twistingSheaf.chartSectionsLinearEquiv n (f i) (hf i)
          (V ⊓ Proj.basicOpen 𝒜 (f i)) inf_le_right).symm
        ((Proj.twistingSheaf 𝒜 n).presheaf.map (homOfLE inf_le_left).op s) :=
  gluedSectionVal_liftToGluedModule_app (fun i ↦ Proj.basicOpen 𝒜 (f i))
    (twistingChartCocycle 𝒜 f hf n) (twistingToGluedF 𝒜 f hf n)
    (twistingToGlued_hadd 𝒜 f hf n) (twistingToGlued_hsmul 𝒜 f hf n)
    (twistingToGlued_hnat 𝒜 f hf n) (twistingToGlued_hmem 𝒜 f hf n) V s i

/-- Canonical isomorphism `Proj.twistingSheaf 𝒜 n ≅ (gluedInvertibleSheaf U hcover ...).obj`
identifying the Serre twisting sheaf `𝒪(n)` on `Proj 𝒜` with the Čech-glued invertible sheaf of
`twistingChartCocycle 𝒜 f hf n`. -/
def twistingSheafIsoGlued {τ : Type u} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : IsOpenCover (fun i ↦ Proj.basicOpen 𝒜 (f i))) (n : ℤ) :
    Proj.twistingSheaf 𝒜 n ≅
      (gluedInvertibleSheaf (fun i ↦ Proj.basicOpen 𝒜 (f i)) hcover
        (twistingChartCocycle 𝒜 f hf n)).obj := by
  let U : τ → (Proj 𝒜).Opens := fun i ↦ Proj.basicOpen 𝒜 (f i)
  let g := twistingChartCocycle 𝒜 f hf n
  let φ := twistingToGluedHom 𝒜 f hf n
  have hinv := isInvertible_twistingSheaf_of_isOpenCover 𝒜 f hf hcover n
  have hiso : IsIso φ := @Scheme.Modules.isIso_of_forall_exists_bijective_smul
      (Proj 𝒜) (Proj.twistingSheaf 𝒜 n) (gluedModuleOfCocycle U g) hinv φ fun x ↦ by
    obtain ⟨k, hxk⟩ := hcover.exists_mem x
    let s := Proj.twistingSheaf.chartGenerator n (f k) (hf k) (U k) le_rfl
    refine ⟨U k, hxk, s, fun W j ↦ ?_⟩
    have hφ : φ.app (U k) s = gluedBasisSection U g k := by
      refine gluedSection_ext U fun i ↦ ?_
      rw [gluedSectionVal_twistingToGluedHom_app, gluedSectionVal_gluedBasisSection,
        Proj.twistingSheaf.res_chartGenerator, chartSectionsLinearEquiv_symm_chartGenerator,
        twistingChartCocycle_apply, map_zpow, resUnits_chartTransitionUnit]
    rw [hφ]
    exact bijective_smul_gluedBasisSection U g k W j
  exact @asIso _ _ _ _ φ hiso

/-- The canonical isomorphism `twistingSheafIsoGlued` maps the `k`-th homogeneous chart generator
`chartGenerator n (f k)` to the `k`-th glued Čech basis section `gluedBasisSection`. -/
@[simp]
theorem twistingSheafIsoGlued_app_chartGenerator {τ : Type u} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : IsOpenCover (fun i ↦ Proj.basicOpen 𝒜 (f i))) (n : ℤ) (k : τ) :
    (twistingSheafIsoGlued 𝒜 f hf hcover n).hom.app (Proj.basicOpen 𝒜 (f k))
        (Proj.twistingSheaf.chartGenerator n (f k) (hf k) (Proj.basicOpen 𝒜 (f k)) le_rfl) =
      gluedBasisSection (fun i ↦ Proj.basicOpen 𝒜 (f i)) (twistingChartCocycle 𝒜 f hf n) k := by
  let U : τ → (Proj 𝒜).Opens := fun i ↦ Proj.basicOpen 𝒜 (f i)
  let g := twistingChartCocycle 𝒜 f hf n
  change (twistingToGluedHom 𝒜 f hf n).app (U k)
      (Proj.twistingSheaf.chartGenerator n (f k) (hf k) (U k) le_rfl) =
    gluedBasisSection U g k
  refine gluedSection_ext U fun i ↦ ?_
  rw [gluedSectionVal_twistingToGluedHom_app, gluedSectionVal_gluedBasisSection,
    Proj.twistingSheaf.res_chartGenerator, chartSectionsLinearEquiv_symm_chartGenerator,
    twistingChartCocycle_apply, map_zpow, resUnits_chartTransitionUnit]

/-- **Čech realization of `𝒪(n)` in `Pic(Proj 𝒜)`**: the Picard class of `Proj.twistingSheaf 𝒜 n`
equals the image under `coverUnitCechH1ToPic` of `[twistingChartCocycle 𝒜 f hf n]`. -/
theorem twistingSheaf_eq_gluedInvertibleSheaf_twistingChartCocycle {τ : Type u} (f : τ → A)
    (hf : ∀ i, f i ∈ 𝒜 1) (hcover : IsOpenCover (fun i ↦ Proj.basicOpen 𝒜 (f i))) (n : ℤ) :
    let U : τ → (Proj 𝒜).Opens := fun i ↦ Proj.basicOpen 𝒜 (f i)
    LineBundleClass.mk
        ⟨Proj.twistingSheaf 𝒜 n, isInvertible_twistingSheaf_of_isOpenCover 𝒜 f hf hcover n⟩ =
      coverUnitCechH1ToPic U hcover (QuotientGroup.mk (twistingChartCocycle 𝒜 f hf n)) := by
  dsimp only
  rw [coverUnitCechH1ToPic_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨twistingSheafIsoGlued 𝒜 f hf hcover n⟩

/-- Complete invertible-sheaf and Čech cocycle realization theorem for `Proj.twistingSheaf 𝒜 n`:
given a degree-one cover `U i := Proj.basicOpen 𝒜 (f i)` (`τ : Type u`), `Proj.twistingSheaf 𝒜 n`
underlies a canonical `InvertibleSheaf (Proj 𝒜)` isomorphic to
`gluedInvertibleSheaf U hcover (twistingChartCocycle 𝒜 f hf n)` whose Picard class lies in
`(coverUnitCechH1ToPic U hcover).range` and equals `(LineBundleClass.mk 𝒪(1)) ^ n`. -/
theorem twistingSheaf_invertibleCechData {τ : Type u} (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : IsOpenCover (fun i ↦ Proj.basicOpen 𝒜 (f i))) (n : ℤ) :
    let U : τ → (Proj 𝒜).Opens := fun i ↦ Proj.basicOpen 𝒜 (f i)
    let L : InvertibleSheaf (Proj 𝒜) :=
      ⟨Proj.twistingSheaf 𝒜 n, isInvertible_twistingSheaf_of_isOpenCover 𝒜 f hf hcover n⟩
    let L₁ : InvertibleSheaf (Proj 𝒜) :=
      ⟨Proj.twistingSheaf 𝒜 1, isInvertible_twistingSheaf_of_isOpenCover 𝒜 f hf hcover 1⟩
    Nonempty (L.obj ≅
        (gluedInvertibleSheaf U hcover (twistingChartCocycle 𝒜 f hf n)).obj) ∧
      LineBundleClass.mk L =
        coverUnitCechH1ToPic U hcover (QuotientGroup.mk (twistingChartCocycle 𝒜 f hf n)) ∧
      LineBundleClass.mk L ∈ (coverUnitCechH1ToPic U hcover).range ∧
      LineBundleClass.mk L = (LineBundleClass.mk L₁) ^ n := by
  intro U L L₁
  refine ⟨⟨twistingSheafIsoGlued 𝒜 f hf hcover n⟩,
    twistingSheaf_eq_gluedInvertibleSheaf_twistingChartCocycle 𝒜 f hf hcover n,
    ⟨QuotientGroup.mk (twistingChartCocycle 𝒜 f hf n),
      (twistingSheaf_eq_gluedInvertibleSheaf_twistingChartCocycle 𝒜 f hf hcover n).symm⟩, ?_⟩
  exact Proj.lineBundleClass_twistingSheaf_eq_zpow f hf hcover.iSup_eq_top n

end TwistingCechBridge

/-! ### Section 3: Equivariant Čech Pullbacks, Linearization Criteria, and `𝒪(n)` Invariance -/

section EquivariantCechAndDolgachev

universe u v

/-- If a Čech `1`-cocycle `g` on an open cover `U` of `X` becomes cohomologous along a cover
refinement `φ : V ⟶ f⁻¹ U` and `ψ : V ⟶ U` to its own pullback under `f : X ⟶ X`, then
`LineBundleClass.pullback f` fixes `coverUnitCechH1ToPic U hU (QuotientGroup.mk g)`. -/
theorem unitOneCocycle_pullback_eq_of_equivariant {X : Scheme.{u}} {ι κ : Type u}
    (U : ι → X.Opens) (hU : IsOpenCover U) (g : UnitOneCocycle U)
    (V : κ → X.Opens) (hV : IsOpenCover V)
    (f : X ⟶ X)
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι (fun i ↦ f ⁻¹ᵁ U i))
    (ψ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U)
    (hcoh : IsUnitCohomologous V
      (UnitOneCocycle.pullbackHom φ (UnitOneCocycle.preimageHom f U g))
      (UnitOneCocycle.pullbackHom ψ g)) :
    LineBundleClass.pullback f (coverUnitCechH1ToPic U hU (QuotientGroup.mk g)) =
      coverUnitCechH1ToPic U hU (QuotientGroup.mk g) := by
  let hpre : IsOpenCover (fun i ↦ f ⁻¹ᵁ U i) := hU.preimage f
  have h1 : LineBundleClass.pullback f (coverUnitCechH1ToPic U hU (QuotientGroup.mk g)) =
      coverUnitCechH1ToPic (fun i ↦ f ⁻¹ᵁ U i) hpre
        (CoverUnitCechH1.preimageHom f U (QuotientGroup.mk g)) :=
    pullback_coverUnitCechH1ToPic f U hU hpre (QuotientGroup.mk g)
  have h2 : coverUnitCechH1ToPic V hV
        (CoverUnitCechH1.pullbackHom φ
          (CoverUnitCechH1.preimageHom f U (QuotientGroup.mk g))) =
      coverUnitCechH1ToPic (fun i ↦ f ⁻¹ᵁ U i) hpre
        (CoverUnitCechH1.preimageHom f U (QuotientGroup.mk g)) :=
    coverUnitCechH1ToPic_pullbackHom (fun i ↦ f ⁻¹ᵁ U i) hpre hV φ _
  have h3 : coverUnitCechH1ToPic V hV (CoverUnitCechH1.pullbackHom ψ (QuotientGroup.mk g)) =
      coverUnitCechH1ToPic U hU (QuotientGroup.mk g) :=
    coverUnitCechH1ToPic_pullbackHom U hU hV ψ (QuotientGroup.mk g)
  have hq : CoverUnitCechH1.pullbackHom φ (CoverUnitCechH1.preimageHom f U (QuotientGroup.mk g)) =
      CoverUnitCechH1.pullbackHom ψ (QuotientGroup.mk g) := by
    rw [CoverUnitCechH1.preimageHom_apply, CoverUnitCechH1.pullbackHom_mk,
      CoverUnitCechH1.pullbackHom_mk, CoverUnitCechH1.mk_eq_mk_iff]
    exact hcoh
  rw [h1, ← h2, hq, h3]

/-- Given `G`-equivariance isomorphisms `φ g : σ(g)^* L ≅ L`, the invertible sheaf `L` admits
a `G`-linearization if and only if the Dolgachev cohomology class of `obstructionCocycle σ L φ`
in `H²(G, Γ(X, 𝒪_X)^×)` is `1` (and `φ` itself is a `G`-linearization iff its cocycle is `1`). -/
theorem linearization_iff_obstructionCocycle_eq_one {X : Scheme.{u}} {G : Type v} [Group G]
    (σ : G →* Aut X) (L : InvertibleSheaf X)
    (φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj L.obj ≅ L.obj) :
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    (Nonempty (InvertibleSheaf.Linearization σ L) ↔
      MulH2.mk G Γ(X, ⊤)ˣ (InvertibleSheaf.obstructionCocycle σ L φ) = 1) ∧
      (InvertibleSheaf.obstructionCocycle σ L φ = 1 →
        Nonempty (InvertibleSheaf.Linearization σ L)) := by
  dsimp only
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  have hfix : LineBundleClass.mk L ∈ fixedPicardSubgroup σ := by
    refine (mem_fixedPicardSubgroup_iff σ).mpr fun g ↦ ?_
    rw [LineBundleClass.mulDistribMulAction_smul_def, LineBundleClass.pullback_mk,
      LineBundleClass.mk_eq_mk_iff]
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ L) ≪≫ φ g⁻¹⟩
  constructor
  · constructor
    · rintro ⟨Φ⟩
      rw [← dolgachevObstruction_mk σ L φ hfix,
        dolgachevObstruction_mk σ L Φ.iso hfix,
        InvertibleSheaf.obstructionCocycle_of_linearization, map_one]
    · intro hmk
      have hker : dolgachevObstruction σ ⟨LineBundleClass.mk L, hfix⟩ = 1 := by
        rwa [dolgachevObstruction_mk σ L φ hfix]
      obtain ⟨E, hE⟩ :=
        (SetLike.ext_iff.mp (range_forgetToFixedHom_eq_ker_dolgachevObstruction σ) _).mpr hker
      obtain ⟨M, rfl⟩ := EquivariantPicard.mk_surjective E
      have hmkEq : LineBundleClass.mk M.sheaf = LineBundleClass.mk L := by
        simpa [forgetToFixedHom_val, forgetHom_mk] using congrArg Subtype.val hE
      obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmkEq
      exact ⟨M.linearization.ofIso e⟩
  · intro h1
    exact ⟨InvertibleSheaf.linearizationOfObstructionCocycleEqOne σ L φ h1⟩

/-- Lifting criterion for an invariant Čech line bundle class: if the class
`coverUnitCechH1ToPic U hU (QuotientGroup.mk g)` lies in `fixedPicardSubgroup σ` and its Dolgachev
obstruction vanishes, then it lies in `(forgetToFixedHom σ).range` and `gluedInvertibleSheaf U hU g`
admits a `G`-linearization. -/
theorem mem_range_forgetToFixedHom_of_cechCocycle_invariant {X : Scheme.{u}} {G : Type v} [Group G]
    {ι : Type u} (σ : G →* Aut X) (U : ι → X.Opens) (hU : IsOpenCover U) (g : UnitOneCocycle U)
    (hc : coverUnitCechH1ToPic U hU (QuotientGroup.mk g) ∈ fixedPicardSubgroup σ)
    (hobs : let _ := Scheme.globalUnitsMulDistribMulAction σ
      dolgachevObstruction σ ⟨coverUnitCechH1ToPic U hU (QuotientGroup.mk g), hc⟩ = 1) :
    (∃ E : EquivariantPicard σ,
        forgetToFixedHom σ E = ⟨coverUnitCechH1ToPic U hU (QuotientGroup.mk g), hc⟩) ∧
      Nonempty (InvertibleSheaf.Linearization σ (gluedInvertibleSheaf U hU g)) := by
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  obtain ⟨E, hE⟩ :=
    (SetLike.ext_iff.mp (range_forgetToFixedHom_eq_ker_dolgachevObstruction σ) _).mpr hobs
  refine ⟨⟨E, hE⟩, ?_⟩
  obtain ⟨M, rfl⟩ := EquivariantPicard.mk_surjective E
  have hmkEq : LineBundleClass.mk M.sheaf = LineBundleClass.mk (gluedInvertibleSheaf U hU g) := by
    have hval := congrArg Subtype.val hE
    simpa [forgetToFixedHom_val, forgetHom_mk, coverUnitCechH1ToPic_mk] using hval
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmkEq
  exact ⟨M.linearization.ofIso e⟩

/-- Dolgachev obstruction naturality for a Čech-glued invertible sheaf under a `G`-equivariant
morphism `f : Y ⟶ X`. -/
theorem dolgachevObstruction_gluedInvertibleSheaf_pullback {X Y : Scheme.{u}} {G : Type v}
    [Group G] {σX : G →* Aut X} {σY : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (σY g).asIso.hom ≫ f = f ≫ (σX g).asIso.hom)
    {ι : Type u} (U : ι → X.Opens) (hU : IsOpenCover U) (g : UnitOneCocycle U)
    (hc : coverUnitCechH1ToPic U hU (QuotientGroup.mk g) ∈ fixedPicardSubgroup σX) :
    let hV : IsOpenCover (fun i ↦ f ⁻¹ᵁ U i) := hU.preimage f
    let hcY : coverUnitCechH1ToPic (fun i ↦ f ⁻¹ᵁ U i) hV
          (QuotientGroup.mk (UnitOneCocycle.preimageHom f U g)) ∈ fixedPicardSubgroup σY := by
      rw [← CoverUnitCechH1.preimageHom_apply, ← pullback_coverUnitCechH1ToPic f U hU hV]
      exact pullback_mem_fixedPicardSubgroup_of_equivariant (MonoidHom.id G) f hf hc
    let _ := Scheme.globalUnitsMulDistribMulAction σX
    let _ := Scheme.globalUnitsMulDistribMulAction σY
    dolgachevObstruction σY
        ⟨coverUnitCechH1ToPic (fun i ↦ f ⁻¹ᵁ U i) hV
          (QuotientGroup.mk (UnitOneCocycle.preimageHom f U g)), hcY⟩ =
      Scheme.globalUnitsH2PullbackHom f hf
        (dolgachevObstruction σX ⟨coverUnitCechH1ToPic U hU (QuotientGroup.mk g), hc⟩) := by
  intro hV hcY
  dsimp only
  let _ := Scheme.globalUnitsMulDistribMulAction σX
  let _ := Scheme.globalUnitsMulDistribMulAction σY
  have hpf : fixedPicardPullbackHom f hf
        ⟨coverUnitCechH1ToPic U hU (QuotientGroup.mk g), hc⟩ =
      ⟨coverUnitCechH1ToPic (fun i ↦ f ⁻¹ᵁ U i) hV
        (QuotientGroup.mk (UnitOneCocycle.preimageHom f U g)), hcY⟩ := by
    refine Subtype.ext ?_
    rw [fixedPicardPullbackHom_val, pullback_coverUnitCechH1ToPic f U hU hV,
      CoverUnitCechH1.preimageHom_apply]
  rw [← hpf, dolgachevObstruction_pullback f hf]

/-- **Dolgachev obstruction of an invariant Serre twisting sheaf `𝒪(n)`**: if a group action
`σ : G →* Aut (Proj 𝒜)` admits isomorphisms `(σ g)^* 𝒪(n) ≅ 𝒪(n)` (e.g. from graded ring
automorphisms), then both `𝒪(n)` and its Čech cocycle realization
`coverUnitCechH1ToPic U hcover (QuotientGroup.mk (twistingChartCocycle 𝒜 f hf n))` lie in
`fixedPicardSubgroup σ` with identical Dolgachev obstruction `[obstructionCocycle σ L φ]`. -/
theorem dolgachevObstruction_twistingSheaf_invariant {A : Type u} {σA : Type*} [CommRing A]
    [SetLike σA A] [AddSubgroupClass σA A] (𝒜 : ℕ → σA) [GradedRing 𝒜] {τ : Type u}
    (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1) (hcover : IsOpenCover (fun i ↦ Proj.basicOpen 𝒜 (f i)))
    (n : ℤ) {G : Type v} [Group G] (σ : G →* Aut (Proj 𝒜))
    (φ : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj (Proj.twistingSheaf 𝒜 n) ≅
      Proj.twistingSheaf 𝒜 n) :
    let U : τ → (Proj 𝒜).Opens := fun i ↦ Proj.basicOpen 𝒜 (f i)
    let L : InvertibleSheaf (Proj 𝒜) :=
      ⟨Proj.twistingSheaf 𝒜 n, isInvertible_twistingSheaf_of_isOpenCover 𝒜 f hf hcover n⟩
    let hL : LineBundleClass.mk L ∈ fixedPicardSubgroup σ := by
      refine (mem_fixedPicardSubgroup_iff σ).mpr fun g ↦ ?_
      rw [LineBundleClass.mulDistribMulAction_smul_def, LineBundleClass.pullback_mk,
        LineBundleClass.mk_eq_mk_iff]
      exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ L) ≪≫ φ g⁻¹⟩
    let hc : coverUnitCechH1ToPic U hcover (QuotientGroup.mk (twistingChartCocycle 𝒜 f hf n)) ∈
        fixedPicardSubgroup σ := by
      rwa [← twistingSheaf_eq_gluedInvertibleSheaf_twistingChartCocycle 𝒜 f hf hcover n]
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    dolgachevObstruction σ ⟨LineBundleClass.mk L, hL⟩ =
        MulH2.mk G Γ(Proj 𝒜, ⊤)ˣ (InvertibleSheaf.obstructionCocycle σ L φ) ∧
      dolgachevObstruction σ
          ⟨coverUnitCechH1ToPic U hcover (QuotientGroup.mk (twistingChartCocycle 𝒜 f hf n)), hc⟩ =
        MulH2.mk G Γ(Proj 𝒜, ⊤)ˣ (InvertibleSheaf.obstructionCocycle σ L φ) := by
  intro U L hL hc
  dsimp only
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  have hobs := dolgachevObstruction_mk σ L φ hL
  have hEq :
      (⟨coverUnitCechH1ToPic U hcover (QuotientGroup.mk (twistingChartCocycle 𝒜 f hf n)), hc⟩ :
          fixedPicardSubgroup σ) =
        ⟨LineBundleClass.mk L, hL⟩ :=
    Subtype.ext (twistingSheaf_eq_gluedInvertibleSheaf_twistingChartCocycle 𝒜 f hf hcover n).symm
  exact ⟨hobs, hEq ▸ hobs⟩

/-- **Power-scaling law for Dolgachev obstructions of twisting sheaves**: whenever `𝒪(1)` is
`G`-invariant under `σ : G →* Aut (Proj 𝒜)`, every twist `𝒪(n)` is `G`-invariant and satisfies
`obs_G(𝒪(n)) = obs_G(𝒪(1)) ^ n` in `H²(G, Γ(Proj 𝒜, 𝒪)^×)`. -/
theorem dolgachevObstruction_twistingSheaf_zpow {A : Type u} {σA : Type*} [CommRing A]
    [SetLike σA A] [AddSubgroupClass σA A] (𝒜 : ℕ → σA) [GradedRing 𝒜] {τ : Type u}
    (f : τ → A) (hf : ∀ i, f i ∈ 𝒜 1) (hcover : IsOpenCover (fun i ↦ Proj.basicOpen 𝒜 (f i)))
    {G : Type v} [Group G] (σ : G →* Aut (Proj 𝒜))
    (h1 : LineBundleClass.mk
      ⟨Proj.twistingSheaf 𝒜 1, isInvertible_twistingSheaf_of_isOpenCover 𝒜 f hf hcover 1⟩ ∈
        fixedPicardSubgroup σ)
    (n : ℤ) :
    let Ln : InvertibleSheaf (Proj 𝒜) :=
      ⟨Proj.twistingSheaf 𝒜 n, isInvertible_twistingSheaf_of_isOpenCover 𝒜 f hf hcover n⟩
    let L1 : InvertibleSheaf (Proj 𝒜) :=
      ⟨Proj.twistingSheaf 𝒜 1, isInvertible_twistingSheaf_of_isOpenCover 𝒜 f hf hcover 1⟩
    let hn : LineBundleClass.mk Ln ∈ fixedPicardSubgroup σ := by
      have hzpow := Proj.lineBundleClass_twistingSheaf_eq_zpow f hf hcover.iSup_eq_top n
      change LineBundleClass.mk Ln = (LineBundleClass.mk L1) ^ n at hzpow
      rw [hzpow]; exact zpow_mem h1 n
    let _ := Scheme.globalUnitsMulDistribMulAction σ
    dolgachevObstruction σ ⟨LineBundleClass.mk Ln, hn⟩ =
      (dolgachevObstruction σ ⟨LineBundleClass.mk L1, h1⟩) ^ n := by
  intro Ln L1 hn; dsimp only
  let _ := Scheme.globalUnitsMulDistribMulAction σ
  have hpow : (⟨LineBundleClass.mk Ln, hn⟩ : fixedPicardSubgroup σ) =
      (⟨LineBundleClass.mk L1, h1⟩ : fixedPicardSubgroup σ) ^ n := by
    apply Subtype.ext; simpa only [SubgroupClass.coe_zpow] using
      Proj.lineBundleClass_twistingSheaf_eq_zpow f hf hcover.iSup_eq_top n
  rw [hpow, map_zpow]

end EquivariantCechAndDolgachev

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section ZMod2Linearization

universe u

variable {A σA : Type u} [CommRing A] [SetLike σA A] [AddSubgroupClass σA A]
variable (𝒜 : ℕ → σA) [GradedRing 𝒜]

private lemma zmodTwo_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma gradedInvol_irrev (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ) :
    HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map τ :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective τ hτ.surjective

private lemma gradedInvol_map_sq (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ) :
    Proj.map τ (gradedInvol_irrev 𝒜 τ hτ) ≫ Proj.map τ (gradedInvol_irrev 𝒜 τ hτ) = 𝟙 _ := by
  rw [← Proj.map_comp τ τ (gradedInvol_irrev 𝒜 τ hτ) (gradedInvol_irrev 𝒜 τ hτ)]
  have hcomp_id : τ.comp τ = GradedRingHom.id 𝒜 := GradedRingHom.ext hτ
  rw [Proj.map_congr hcomp_id _ (by simp), Proj.map_id]

private noncomputable def gradedInvolIso (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ) :
    Proj 𝒜 ≅ Proj 𝒜 :=
  ⟨Proj.map τ (gradedInvol_irrev 𝒜 τ hτ), Proj.map τ (gradedInvol_irrev 𝒜 τ hτ),
    gradedInvol_map_sq 𝒜 τ hτ, gradedInvol_map_sq 𝒜 τ hτ⟩

private noncomputable def gradedInvolAction (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ) :
    Multiplicative (ZMod 2) →* Aut (Proj 𝒜) where
  toFun g := if g.toAdd = 0 then 1 else Aut.of (gradedInvolIso 𝒜 τ hτ)
  map_one' := by simp
  map_mul' a b := by
    rcases zmodTwo_cases a.toAdd with ha | ha <;> rcases zmodTwo_cases b.toAdd with hb | hb
    · have hab : (a * b).toAdd = 0 := by rw [toAdd_mul, ha, hb]; decide
      simp only [hab, ha, hb, ↓reduceIte, mul_one]
    · have hab0 : (a * b).toAdd ≠ 0 := by rw [toAdd_mul, ha, hb]; decide
      have hb0 : b.toAdd ≠ 0 := by rw [hb]; decide
      simp only [hab0, ha, hb0, ↓reduceIte, one_mul]
    · have hab0 : (a * b).toAdd ≠ 0 := by rw [toAdd_mul, ha, hb]; decide
      have ha0 : a.toAdd ≠ 0 := by rw [ha]; decide
      simp only [hab0, ha0, hb, ↓reduceIte, mul_one]
    · have hab : (a * b).toAdd = 0 := by rw [toAdd_mul, ha, hb]; decide
      have ha0 : a.toAdd ≠ 0 := by rw [ha]; decide
      have hb0 : b.toAdd ≠ 0 := by rw [hb]; decide
      simp only [hab, ha0, hb0, ↓reduceIte]; apply Aut.ext; apply Iso.ext
      exact (gradedInvol_map_sq 𝒜 τ hτ).symm

private lemma gradedInvolAction_eq_one (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ)
    {g : Multiplicative (ZMod 2)} (hg : g.toAdd = 0) :
    (gradedInvolAction 𝒜 τ hτ g).asIso.hom = 𝟙 (Proj 𝒜) := by
  change (if g.toAdd = 0 then (1 : Aut _) else Aut.of (gradedInvolIso 𝒜 τ hτ)).asIso.hom = _
  simp only [hg, ↓reduceIte]; rfl

private lemma gradedInvolAction_eq_refl (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ)
    {g : Multiplicative (ZMod 2)} (hg : g.toAdd ≠ 0) :
    (gradedInvolAction 𝒜 τ hτ g).asIso.hom = Proj.map τ (gradedInvol_irrev 𝒜 τ hτ) := by
  change (if g.toAdd = 0 then (1 : Aut _) else Aut.of (gradedInvolIso 𝒜 τ hτ)).asIso.hom = _
  simp only [hg, ↓reduceIte]; rfl

private lemma gradedInvol_isInvertible {ι : Type u} (a : ι → A) (ha : ∀ i, a i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) (n : ℤ) :
    SheafOfModules.isInvertible (Proj 𝒜) (Proj.twistingSheaf 𝒜 n) :=
  Proj.isInvertible_twistingSheaf_of_iSup_eq_top a ha hcover n

private noncomputable def gradedInvolPhi (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ)
    {ι : Type u} (a : ι → A) (ha : ∀ i, a i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) (n : ℤ) (g : Multiplicative (ZMod 2)) :
    (Scheme.Modules.pullback (gradedInvolAction 𝒜 τ hτ g).asIso.hom).obj
        (Proj.twistingSheaf 𝒜 n) ≅
      Proj.twistingSheaf 𝒜 n :=
  if hg : g.toAdd = 0 then
    (Scheme.Modules.pullbackCongr (gradedInvolAction_eq_one 𝒜 τ hτ hg)).app _ ≪≫
      (Scheme.Modules.pullbackId _).app _
  else
    (Scheme.Modules.pullbackCongr (gradedInvolAction_eq_refl 𝒜 τ hτ hg)).app _ ≪≫
      Proj.pullbackTwistingSheafIso τ (gradedInvol_irrev 𝒜 τ hτ) a ha hcover n

private lemma pullbackId_app_pullbackSections_proj (n : ℤ) (U : (Proj 𝒜).Opens)
    (s : Γ(Proj.twistingSheaf 𝒜 n, U)) :
    ((Scheme.Modules.pullbackId _).hom.app (Proj.twistingSheaf 𝒜 n)).app U
        (Scheme.Hom.pullbackSections (𝟙 _) (Proj.twistingSheaf 𝒜 n) U s) = s := by
  have hu := CategoryTheory.unit_conjugateEquiv (Adjunction.id (C := (Proj 𝒜).Modules))
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 _))
    (Scheme.Modules.pullbackId _).hom (Proj.twistingSheaf 𝒜 n)
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom (Proj 𝒜)] at hu
  have happ := congrArg (fun ψ : Proj.twistingSheaf 𝒜 n ⟶ _ ↦ ψ.app U s) hu.symm
  have h1' : (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 _)).unit.app _ ≫
      (Scheme.Modules.pushforward (𝟙 _)).map
        ((Scheme.Modules.pullbackId _).hom.app (Proj.twistingSheaf 𝒜 n))).app U) s =
      ((Scheme.Modules.pullbackId _).hom.app (Proj.twistingSheaf 𝒜 n)).app U
        (Scheme.Hom.pullbackSections (𝟙 _) (Proj.twistingSheaf 𝒜 n) U s) := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforward_map_app, ← Scheme.Hom.pullbackSections_apply]; rfl
  exact h1'.symm.trans happ

private lemma pullbackCongr_comp_pullbackSections_proj (n : ℤ)
    {g₁ g₂ : Proj 𝒜 ⟶ Proj 𝒜} (h : g₁ = g₂) (M : (Proj 𝒜).Modules)
    (ψ : (Scheme.Modules.pullback g₂).obj M ⟶ Proj.twistingSheaf 𝒜 n)
    (U : (Proj 𝒜).Opens) (s : Γ(M, U)) (y : g₁ ⁻¹ᵁ U) :
    ((((Scheme.Modules.pullbackCongr h).hom.app M ≫ ψ).app (g₁ ⁻¹ᵁ U)
        (g₁.pullbackSections M U s)).1 y) =
      (ψ.app (g₂ ⁻¹ᵁ U) (g₂.pullbackSections M U s)).1
        ⟨y.1, show y.1 ∈ g₂ ⁻¹ᵁ U from h ▸ y.2⟩ := by
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ← Scheme.Hom.pullbackSectionsLE_self g₁ M U s,
    Scheme.Hom.pullbackSectionsLE_congr g₁ M U (g₁ ⁻¹ᵁ U) le_rfl h s,
    Scheme.Hom.pullbackSectionsLE_apply g₂ M U (g₁ ⁻¹ᵁ U) (le_of_eq (by rw [h])) s]
  have hnat := congrArg (fun f : _ ⟶ (Proj.twistingSheaf 𝒜 n).presheaf.obj (op (g₁ ⁻¹ᵁ U)) ↦
      f (g₂.pullbackSections M U s))
    (ψ.mapPresheaf.naturality (homOfLE (le_of_eq (by rw [h] : g₁ ⁻¹ᵁ U = g₂ ⁻¹ᵁ U))).op)
  dsimp only [Scheme.Modules.toPresheaf_obj, Scheme.Modules.mapPresheaf_app] at hnat
  have hnat' : ψ.app (g₁ ⁻¹ᵁ U) (((Scheme.Modules.pullback g₂).obj M).presheaf.map
        (homOfLE (le_of_eq (by rw [h] : g₁ ⁻¹ᵁ U = g₂ ⁻¹ᵁ U))).op
        (g₂.pullbackSections M U s)) =
      (Proj.twistingSheaf 𝒜 n).presheaf.map
        (homOfLE (le_of_eq (by rw [h] : g₁ ⁻¹ᵁ U = g₂ ⁻¹ᵁ U))).op
        (ψ.app (g₂ ⁻¹ᵁ U) (g₂.pullbackSections M U s)) := by
    simpa [Scheme.Modules.mapPresheaf_app] using hnat
  exact (congrArg (fun t : Γ(Proj.twistingSheaf 𝒜 n, g₁ ⁻¹ᵁ U) ↦ t.1 y) hnat').trans
    (Proj.twistingSheaf.res_apply (𝒜 := 𝒜) (n := n)
      (homOfLE (le_of_eq (by rw [h] : g₁ ⁻¹ᵁ U = g₂ ⁻¹ᵁ U)))
      (ψ.app (g₂ ⁻¹ᵁ U) (g₂.pullbackSections M U s)) y)

private lemma mem_of_gradedInvol_one (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ)
    {g : Multiplicative (ZMod 2)} (hg : g.toAdd = 0) {U : (Proj 𝒜).Opens} {x : Proj 𝒜}
    (hx : x ∈ (gradedInvolAction 𝒜 τ hτ g).asIso.hom ⁻¹ᵁ U) : x ∈ U := by
  have hb := congrArg (fun φ : Proj 𝒜 ⟶ Proj 𝒜 ↦ φ x) (gradedInvolAction_eq_one 𝒜 τ hτ hg)
  have hy : (gradedInvolAction 𝒜 τ hτ g).asIso.hom x ∈ U := hx
  rwa [hb] at hy

private lemma mem_comap_of_gradedInvol_refl (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ)
    {g : Multiplicative (ZMod 2)} (hg : g.toAdd ≠ 0) {U : (Proj 𝒜).Opens} {x : Proj 𝒜}
    (hx : x ∈ (gradedInvolAction 𝒜 τ hτ g).asIso.hom ⁻¹ᵁ U) :
    ProjectiveSpectrum.comap τ (gradedInvol_irrev 𝒜 τ hτ) x ∈ U := by
  have hb := congrArg (fun φ : Proj 𝒜 ⟶ Proj 𝒜 ↦ φ x) (gradedInvolAction_eq_refl 𝒜 τ hτ hg)
  have hy : (gradedInvolAction 𝒜 τ hτ g).asIso.hom x ∈ U := hx
  rw [hb] at hy; exact hy

private lemma gradedInvolPhi_0 (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ)
    {ι : Type u} (a : ι → A) (ha : ∀ i, a i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) (n : ℤ)
    {g : Multiplicative (ZMod 2)} (hg : g.toAdd = 0)
    (U : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 n, U))
    (y : (gradedInvolAction 𝒜 τ hτ g).asIso.hom ⁻¹ᵁ U) :
    (((gradedInvolPhi 𝒜 τ hτ a ha hcover n g).hom.app
        ((gradedInvolAction 𝒜 τ hτ g).asIso.hom ⁻¹ᵁ U)
        ((gradedInvolAction 𝒜 τ hτ g).asIso.hom.pullbackSections
          (Proj.twistingSheaf 𝒜 n) U s)).1 y) =
      s.1 ⟨y.1, mem_of_gradedInvol_one 𝒜 τ hτ hg y.2⟩ := by
  have hdef : (gradedInvolPhi 𝒜 τ hτ a ha hcover n g).hom =
      (Scheme.Modules.pullbackCongr (gradedInvolAction_eq_one 𝒜 τ hτ hg)).hom.app _ ≫
        (Scheme.Modules.pullbackId _).hom.app (Proj.twistingSheaf 𝒜 n) := by
    dsimp only [gradedInvolPhi]; simp only [hg, ↓reduceDIte]; rfl
  have h0 := congrArg (fun φ : (Scheme.Modules.pullback _).obj _ ⟶ Proj.twistingSheaf 𝒜 n ↦
    (φ.app _ ((gradedInvolAction 𝒜 τ hτ g).asIso.hom.pullbackSections
      (Proj.twistingSheaf 𝒜 n) U s)).1 y) hdef
  have hcongr := pullbackCongr_comp_pullbackSections_proj 𝒜 n
    (gradedInvolAction_eq_one 𝒜 τ hτ hg) (Proj.twistingSheaf 𝒜 n)
    ((Scheme.Modules.pullbackId _).hom.app (Proj.twistingSheaf 𝒜 n)) U s y
  exact h0.trans (hcongr.trans (congrArg
    (fun t : Γ(Proj.twistingSheaf 𝒜 n, U) ↦ t.1 ⟨y.1, mem_of_gradedInvol_one 𝒜 τ hτ hg y.2⟩)
    (pullbackId_app_pullbackSections_proj 𝒜 n U s)))

private lemma gradedInvolPhi_1 (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ)
    {ι : Type u} (a : ι → A) (ha : ∀ i, a i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) (n : ℤ)
    {g : Multiplicative (ZMod 2)} (hg : g.toAdd = 1)
    (U : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 n, U))
    (y : (gradedInvolAction 𝒜 τ hτ g).asIso.hom ⁻¹ᵁ U) :
    (((gradedInvolPhi 𝒜 τ hτ a ha hcover n g).hom.app
        ((gradedInvolAction 𝒜 τ hτ g).asIso.hom ⁻¹ᵁ U)
        ((gradedInvolAction 𝒜 τ hτ g).asIso.hom.pullbackSections
          (Proj.twistingSheaf 𝒜 n) U s)).1 y) =
      ProjectiveSpectrum.TwistingSheaf.localizationsMap τ (gradedInvol_irrev 𝒜 τ hτ) y.1
        (s.1 ⟨ProjectiveSpectrum.comap τ (gradedInvol_irrev 𝒜 τ hτ) y.1,
          mem_comap_of_gradedInvol_refl 𝒜 τ hτ (by rw [hg]; decide) y.2⟩) := by
  have hg0 : g.toAdd ≠ 0 := by rw [hg]; decide
  have hdef : (gradedInvolPhi 𝒜 τ hτ a ha hcover n g).hom =
      (Scheme.Modules.pullbackCongr (gradedInvolAction_eq_refl 𝒜 τ hτ hg0)).hom.app _ ≫
        (Proj.pullbackTwistingSheafIso τ (gradedInvol_irrev 𝒜 τ hτ) a ha hcover n).hom := by
    dsimp only [gradedInvolPhi]; simp only [hg0, ↓reduceDIte]; rfl
  have h0 := congrArg (fun φ : (Scheme.Modules.pullback _).obj _ ⟶ Proj.twistingSheaf 𝒜 n ↦
    (φ.app _ ((gradedInvolAction 𝒜 τ hτ g).asIso.hom.pullbackSections
      (Proj.twistingSheaf 𝒜 n) U s)).1 y) hdef
  have hcongr := pullbackCongr_comp_pullbackSections_proj 𝒜 n
    (gradedInvolAction_eq_refl 𝒜 τ hτ hg0) (Proj.twistingSheaf 𝒜 n)
    (Proj.pullbackTwistingSheafIso τ (gradedInvol_irrev 𝒜 τ hτ) a ha hcover n).hom U s y
  have hy_pre : y.1 ∈ (Proj.map τ (gradedInvol_irrev 𝒜 τ hτ)) ⁻¹ᵁ U :=
    (gradedInvolAction_eq_refl 𝒜 τ hτ hg0) ▸ y.2
  have hpb1 :
      (((Proj.pullbackTwistingSheafIso τ (gradedInvol_irrev 𝒜 τ hτ) a ha hcover n).hom.app
          ((Proj.map τ (gradedInvol_irrev 𝒜 τ hτ)) ⁻¹ᵁ U)
          ((Proj.map τ (gradedInvol_irrev 𝒜 τ hτ)).pullbackSections
            (Proj.twistingSheaf 𝒜 n) U s)).1 ⟨y.1, hy_pre⟩) =
      (Proj.twistingSheaf.comap τ (gradedInvol_irrev 𝒜 τ hτ) (U := U) Set.Subset.rfl s).1
        ⟨y.1, hy_pre⟩ :=
    congrArg (fun t : Γ(Proj.twistingSheaf 𝒜 n, _) ↦ t.1 ⟨y.1, hy_pre⟩)
      (by rw [Proj.pullbackTwistingSheafIso_hom,
        Proj.pullbackTwistingSheafMap_app_pullbackSections])
  exact h0.trans (hcongr.trans (hpb1.trans (Proj.twistingSheaf.comap_apply (𝒜 := 𝒜) (n := n)
    τ (gradedInvol_irrev 𝒜 τ hτ) (U := U) Set.Subset.rfl s ⟨y.1, hy_pre⟩)))

private lemma localizationsMap_invol_comp (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ)
    (n : ℤ) {U : (Proj 𝒜).Opens} (s : Γ(Proj.twistingSheaf 𝒜 n, U))
    (y : _root_.ProjectiveSpectrum 𝒜)
    (hy₁ : ProjectiveSpectrum.comap τ (gradedInvol_irrev 𝒜 τ hτ)
      (ProjectiveSpectrum.comap τ (gradedInvol_irrev 𝒜 τ hτ) y) ∈ U) (hy₂ : y ∈ U) :
    ProjectiveSpectrum.TwistingSheaf.localizationsMap τ (gradedInvol_irrev 𝒜 τ hτ) y
      (ProjectiveSpectrum.TwistingSheaf.localizationsMap τ (gradedInvol_irrev 𝒜 τ hτ)
        (ProjectiveSpectrum.comap τ (gradedInvol_irrev 𝒜 τ hτ) y)
        (s.1 ⟨ProjectiveSpectrum.comap τ (gradedInvol_irrev 𝒜 τ hτ)
          (ProjectiveSpectrum.comap τ (gradedInvol_irrev 𝒜 τ hτ) y), hy₁⟩)) =
      s.1 ⟨y, hy₂⟩ := by
  have hirr := gradedInvol_irrev 𝒜 τ hτ
  have hcomp_id : τ.comp τ = GradedRingHom.id 𝒜 := GradedRingHom.ext hτ
  have hy_eq : ProjectiveSpectrum.comap τ hirr (ProjectiveSpectrum.comap τ hirr y) = y :=
    ProjectiveSpectrum.ext (SetLike.ext fun p ↦ by
      change τ (τ p) ∈ y.asHomogeneousIdeal ↔ p ∈ y.asHomogeneousIdeal; rw [hτ p])
  have h1 := (RingHom.congr_fun (ProjectiveSpectrum.TwistingSheaf.localizationsMap_comp
      (f := τ) (hf := hirr) τ hirr y)
    (s.1 ⟨ProjectiveSpectrum.comap τ hirr (ProjectiveSpectrum.comap τ hirr y), hy₁⟩)).symm
  have hloc_congr : ∀ {f g : 𝒜 →+*ᵍ 𝒜} (_ : f = g)
      (hf : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
      (hg : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map g)
      (a₁ : ProjectiveSpectrum.TwistingSheaf.Localizations 𝒜 (ProjectiveSpectrum.comap f hf y))
      (a₂ : ProjectiveSpectrum.TwistingSheaf.Localizations 𝒜 (ProjectiveSpectrum.comap g hg y))
      (_ : HEq a₁ a₂),
      ProjectiveSpectrum.TwistingSheaf.localizationsMap f hf y a₁ =
        ProjectiveSpectrum.TwistingSheaf.localizationsMap g hg y a₂ := by
    rintro f _ rfl hf hg a₁ a₂ hheq; obtain rfl := eq_of_heq hheq; rfl
  have hpt_eq : ∀ {x₁ x₂ : _root_.ProjectiveSpectrum 𝒜} (_ : x₁ = x₂)
      (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U), HEq (s.1 ⟨x₁, hx₁⟩) (s.1 ⟨x₂, hx₂⟩) := by
    rintro x₁ _ rfl hx₁ _hx₂; rfl
  exact h1.trans ((hloc_congr hcomp_id _ (by simp) _ _
    (hpt_eq hy_eq hy₁ hy₂)).trans (ProjectiveSpectrum.TwistingSheaf.localizationsMap_id y _))

private lemma gradedInvolPhi_comp_eval (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ)
    {ι : Type u} (a_cov : ι → A) (ha : ∀ i, a_cov i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a_cov i) = ⊤) (n : ℤ)
    (a b : Multiplicative (ZMod 2))
    (hm : (gradedInvolAction 𝒜 τ hτ (a * b)).asIso.hom =
      (gradedInvolAction 𝒜 τ hτ b).asIso.hom ≫ (gradedInvolAction 𝒜 τ hτ a).asIso.hom)
    (U : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 n, U))
    (y : (gradedInvolAction 𝒜 τ hτ (a * b)).asIso.hom ⁻¹ᵁ U)
    (hyab : y.1 ∈ (gradedInvolAction 𝒜 τ hτ b).asIso.hom ⁻¹ᵁ
      ((gradedInvolAction 𝒜 τ hτ a).asIso.hom ⁻¹ᵁ U)) :
    ((((Scheme.Modules.pullbackCongr hm).hom.app (Proj.twistingSheaf 𝒜 n) ≫
        (Scheme.Modules.pullbackComp (gradedInvolAction 𝒜 τ hτ b).asIso.hom
            (gradedInvolAction 𝒜 τ hτ a).asIso.hom).inv.app (Proj.twistingSheaf 𝒜 n) ≫
        (Scheme.Modules.pullback (gradedInvolAction 𝒜 τ hτ b).asIso.hom).map
          (gradedInvolPhi 𝒜 τ hτ a_cov ha hcover n a).hom ≫
        (gradedInvolPhi 𝒜 τ hτ a_cov ha hcover n b).hom).app
        ((gradedInvolAction 𝒜 τ hτ (a * b)).asIso.hom ⁻¹ᵁ U)
        ((gradedInvolAction 𝒜 τ hτ (a * b)).asIso.hom.pullbackSections
          (Proj.twistingSheaf 𝒜 n) U s)).1 y) =
      ((gradedInvolPhi 𝒜 τ hτ a_cov ha hcover n b).hom.app
        ((gradedInvolAction 𝒜 τ hτ b).asIso.hom ⁻¹ᵁ
          ((gradedInvolAction 𝒜 τ hτ a).asIso.hom ⁻¹ᵁ U))
        ((gradedInvolAction 𝒜 τ hτ b).asIso.hom.pullbackSections (Proj.twistingSheaf 𝒜 n)
          ((gradedInvolAction 𝒜 τ hτ a).asIso.hom ⁻¹ᵁ U)
          ((gradedInvolPhi 𝒜 τ hτ a_cov ha hcover n a).hom.app
            ((gradedInvolAction 𝒜 τ hτ a).asIso.hom ⁻¹ᵁ U)
            ((gradedInvolAction 𝒜 τ hτ a).asIso.hom.pullbackSections
              (Proj.twistingSheaf 𝒜 n) U s)))).1 ⟨y.1, hyab⟩ := by
  have hψ := pullbackCongr_comp_pullbackSections_proj 𝒜 n hm (Proj.twistingSheaf 𝒜 n)
    ((Scheme.Modules.pullbackComp (gradedInvolAction 𝒜 τ hτ b).asIso.hom
        (gradedInvolAction 𝒜 τ hτ a).asIso.hom).inv.app (Proj.twistingSheaf 𝒜 n) ≫
      (Scheme.Modules.pullback (gradedInvolAction 𝒜 τ hτ b).asIso.hom).map
        (gradedInvolPhi 𝒜 τ hτ a_cov ha hcover n a).hom ≫
      (gradedInvolPhi 𝒜 τ hτ a_cov ha hcover n b).hom) U s y
  have h1 := Scheme.Hom.pullbackSections_comp
    (f := (gradedInvolAction 𝒜 τ hτ b).asIso.hom)
    (g := (gradedInvolAction 𝒜 τ hτ a).asIso.hom) (M := Proj.twistingSheaf 𝒜 n) U s
  have h2 := Scheme.Hom.pullbackSections_naturality (gradedInvolAction 𝒜 τ hτ b).asIso.hom
    ((Scheme.Modules.pullback (gradedInvolAction 𝒜 τ hτ a).asIso.hom).obj (Proj.twistingSheaf 𝒜 n))
    ((gradedInvolAction 𝒜 τ hτ a).asIso.hom ⁻¹ᵁ U)
    (gradedInvolPhi 𝒜 τ hτ a_cov ha hcover n a).hom
    ((gradedInvolAction 𝒜 τ hτ a).asIso.hom.pullbackSections (Proj.twistingSheaf 𝒜 n) U s)
  have h3 := congrArg ((gradedInvolPhi 𝒜 τ hτ a_cov ha hcover n b).hom.app _)
    ((congrArg (((Scheme.Modules.pullback (gradedInvolAction 𝒜 τ hτ b).asIso.hom).map
      (gradedInvolPhi 𝒜 τ hτ a_cov ha hcover n a).hom).app _) h1).trans h2)
  exact hψ.trans (congrArg (fun t : Γ(Proj.twistingSheaf 𝒜 n, _) ↦ t.1 ⟨y.1, hyab⟩) h3)

private lemma gradedInvolPhi_iso_mul_of_eq (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ)
    {ι : Type u} (a_cov : ι → A) (ha : ∀ i, a_cov i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a_cov i) = ⊤) (n : ℤ)
    (a b : Multiplicative (ZMod 2))
    (hm : (gradedInvolAction 𝒜 τ hτ (a * b)).asIso.hom =
      (gradedInvolAction 𝒜 τ hτ b).asIso.hom ≫ (gradedInvolAction 𝒜 τ hτ a).asIso.hom) :
    (gradedInvolPhi 𝒜 τ hτ a_cov ha hcover n (a * b)).hom =
      (Scheme.Modules.pullbackCongr hm).hom.app (Proj.twistingSheaf 𝒜 n) ≫
        (Scheme.Modules.pullbackComp (gradedInvolAction 𝒜 τ hτ b).asIso.hom
            (gradedInvolAction 𝒜 τ hτ a).asIso.hom).inv.app (Proj.twistingSheaf 𝒜 n) ≫
        (Scheme.Modules.pullback (gradedInvolAction 𝒜 τ hτ b).asIso.hom).map
          (gradedInvolPhi 𝒜 τ hτ a_cov ha hcover n a).hom ≫
        (gradedInvolPhi 𝒜 τ hτ a_cov ha hcover n b).hom := by
  refine Scheme.Modules.pullback_hom_ext fun U s ↦ Proj.twistingSheaf.ext fun y ↦ ?_
  have hyab : y.1 ∈ (gradedInvolAction 𝒜 τ hτ b).asIso.hom ⁻¹ᵁ
      ((gradedInvolAction 𝒜 τ hτ a).asIso.hom ⁻¹ᵁ U) := by
    have hy : (gradedInvolAction 𝒜 τ hτ (a * b)).asIso.hom y.1 ∈ U := y.2
    rwa [congrArg (fun φ : Proj 𝒜 ⟶ Proj 𝒜 ↦ φ y.1) hm] at hy
  have hrhs := gradedInvolPhi_comp_eval 𝒜 τ hτ a_cov ha hcover n a b hm U s y hyab
  let Ua := (gradedInvolAction 𝒜 τ hτ a).asIso.hom ⁻¹ᵁ U
  let sa : Γ(Proj.twistingSheaf 𝒜 n, Ua) :=
    (gradedInvolPhi 𝒜 τ hτ a_cov ha hcover n a).hom.app Ua
      ((gradedInvolAction 𝒜 τ hτ a).asIso.hom.pullbackSections (Proj.twistingSheaf 𝒜 n) U s)
  rcases zmodTwo_cases a.toAdd with ha' | ha' <;> rcases zmodTwo_cases b.toAdd with hb' | hb'
  · have hab : (a * b).toAdd = 0 := by rw [toAdd_mul, ha', hb']; decide
    exact (gradedInvolPhi_0 𝒜 τ hτ a_cov ha hcover n hab U s y).trans
      (hrhs.trans ((gradedInvolPhi_0 𝒜 τ hτ a_cov ha hcover n hb' Ua sa ⟨y.1, hyab⟩).trans
        (gradedInvolPhi_0 𝒜 τ hτ a_cov ha hcover n ha' U s
          ⟨y.1, mem_of_gradedInvol_one 𝒜 τ hτ hb' hyab⟩))).symm
  · have hab : (a * b).toAdd = 1 := by rw [toAdd_mul, ha', hb']; decide
    have hR1 := gradedInvolPhi_1 𝒜 τ hτ a_cov ha hcover n hb' Ua sa ⟨y.1, hyab⟩
    have hR2 := gradedInvolPhi_0 𝒜 τ hτ a_cov ha hcover n ha' U s
      ⟨ProjectiveSpectrum.comap τ (gradedInvol_irrev 𝒜 τ hτ) y.1,
        mem_comap_of_gradedInvol_refl 𝒜 τ hτ (by rw [hb']; decide) hyab⟩
    exact (gradedInvolPhi_1 𝒜 τ hτ a_cov ha hcover n hab U s y).trans
      (hrhs.trans (hR1.trans (congrArg
        (ProjectiveSpectrum.TwistingSheaf.localizationsMap τ (gradedInvol_irrev 𝒜 τ hτ) y.1)
        hR2))).symm
  · have hab : (a * b).toAdd = 1 := by rw [toAdd_mul, ha', hb']; decide
    exact (gradedInvolPhi_1 𝒜 τ hτ a_cov ha hcover n hab U s y).trans
      (hrhs.trans ((gradedInvolPhi_0 𝒜 τ hτ a_cov ha hcover n hb' Ua sa ⟨y.1, hyab⟩).trans
        (gradedInvolPhi_1 𝒜 τ hτ a_cov ha hcover n ha' U s
          ⟨y.1, mem_of_gradedInvol_one 𝒜 τ hτ hb' hyab⟩))).symm
  · have hab : (a * b).toAdd = 0 := by rw [toAdd_mul, ha', hb']; decide
    have hyc := mem_comap_of_gradedInvol_refl 𝒜 τ hτ (by rw [hb']; decide) hyab
    have hR1 := gradedInvolPhi_1 𝒜 τ hτ a_cov ha hcover n hb' Ua sa ⟨y.1, hyab⟩
    have hR2 := gradedInvolPhi_1 𝒜 τ hτ a_cov ha hcover n ha' U s
      ⟨ProjectiveSpectrum.comap τ (gradedInvol_irrev 𝒜 τ hτ) y.1, hyc⟩
    have hcomp_loc := localizationsMap_invol_comp 𝒜 τ hτ n s y.1
      (mem_comap_of_gradedInvol_refl 𝒜 τ hτ (by rw [ha']; decide) hyc)
      (mem_of_gradedInvol_one 𝒜 τ hτ hab y.2)
    exact (gradedInvolPhi_0 𝒜 τ hτ a_cov ha hcover n hab U s y).trans
      (hrhs.trans (hR1.trans ((congrArg (ProjectiveSpectrum.TwistingSheaf.localizationsMap
        τ (gradedInvol_irrev 𝒜 τ hτ) y.1) hR2).trans hcomp_loc))).symm

private noncomputable def gradedInvolLinearization (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ)
    {ι : Type u} (a : ι → A) (ha : ∀ i, a i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) (n : ℤ) :
    InvertibleSheaf.Linearization (gradedInvolAction 𝒜 τ hτ)
      ⟨Proj.twistingSheaf 𝒜 n, gradedInvol_isInvertible 𝒜 a ha hcover n⟩ where
  iso := gradedInvolPhi 𝒜 τ hτ a ha hcover n
  iso_one := by
    dsimp only [gradedInvolPhi]; simp only [toAdd_one, ↓reduceDIte, Iso.trans_hom, Iso.app_hom]
  iso_mul x y := gradedInvolPhi_iso_mul_of_eq 𝒜 τ hτ a ha hcover n x y _

private lemma gradedInvol_h1 (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ)
    {ι : Type u} (a : ι → A) (ha : ∀ i, a i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) (n : ℤ) :
    LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 n, gradedInvol_isInvertible 𝒜 a ha hcover n⟩ ∈
      fixedPicardSubgroup (gradedInvolAction 𝒜 τ hτ) := by
  refine (mem_fixedPicardSubgroup_iff (gradedInvolAction 𝒜 τ hτ)).mpr fun g ↦ ?_
  rw [LineBundleClass.mulDistribMulAction_smul_def, LineBundleClass.pullback_mk,
    LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    gradedInvolPhi 𝒜 τ hτ a ha hcover n g⁻¹⟩

private lemma gradedInvol_hobs (τ : 𝒜 →+*ᵍ 𝒜) (hτ : Function.Involutive τ)
    {ι : Type u} (a : ι → A) (ha : ∀ i, a i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) (n : ℤ) :
    let _ := Scheme.globalUnitsMulDistribMulAction (gradedInvolAction 𝒜 τ hτ)
    dolgachevObstruction (gradedInvolAction 𝒜 τ hτ)
        ⟨LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 n, gradedInvol_isInvertible 𝒜 a ha hcover n⟩,
          gradedInvol_h1 𝒜 τ hτ a ha hcover n⟩ =
      1 := by
  let _ := Scheme.globalUnitsMulDistribMulAction (gradedInvolAction 𝒜 τ hτ)
  rw [dolgachevObstruction_mk (gradedInvolAction 𝒜 τ hτ)
      ⟨Proj.twistingSheaf 𝒜 n, gradedInvol_isInvertible 𝒜 a ha hcover n⟩
      (gradedInvolLinearization 𝒜 τ hτ a ha hcover n).iso
      (gradedInvol_h1 𝒜 τ hτ a ha hcover n),
    InvertibleSheaf.obstructionCocycle_of_linearization (gradedInvolAction 𝒜 τ hτ) _
      (gradedInvolLinearization 𝒜 τ hτ a ha hcover n),
    map_one]

end ZMod2Linearization

section Witnesses

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Positive and negative witness on `projectiveLine ℚ`:
the degree-`1` twisting Čech cocycle `twistingChartCocycle 𝒜 f hf 1` is nontrivial and NOT
cohomologous to `1`, whereas degree `0` gives the trivial cocycle `1`. -/
theorem exists_twistingChartCocycle_ne_one_projectiveLine_rat :
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)
    let f : Fin 2 → _root_.SymmetricAlgebra ℚ (Fin 2 → ℚ) := projectiveLine.coord ℚ
    let hf : ∀ i, f i ∈ 𝒜 1 := projectiveLine.coord_mem ℚ
    let U : Fin 2 → (projectiveLine ℚ).Opens := fun i ↦ Proj.basicOpen 𝒜 (f i)
    ∃ _ : IsOpenCover U,
      twistingChartCocycle 𝒜 f hf 1 ≠ 1 ∧
        ¬ IsUnitCohomologous U (twistingChartCocycle 𝒜 f hf 1) 1 ∧
        twistingChartCocycle 𝒜 f hf 0 = 1 := by
  intro 𝒜 f hf U
  have hcover : IsOpenCover U := IsOpenCover.mk (projectiveLine.iSup_basicOpen_coord_eq_top ℚ)
  have hnot_coh : ¬ IsUnitCohomologous U (twistingChartCocycle 𝒜 f hf 1) 1 := by
    intro hcoh
    have hq : (QuotientGroup.mk (twistingChartCocycle 𝒜 f hf 1) : CoverUnitCechH1 U) = 1 :=
      (CoverUnitCechH1.mk_eq_mk_iff (g := twistingChartCocycle 𝒜 f hf 1) (h := 1)).mpr hcoh
    have hpic : LineBundleClass.mk
        ⟨Proj.twistingSheaf 𝒜 1, isInvertible_twistingSheaf_of_isOpenCover 𝒜 f hf hcover 1⟩ =
        (1 : LineBundleClass (projectiveLine ℚ)) := by
      rw [twistingSheaf_eq_gluedInvertibleSheaf_twistingChartCocycle 𝒜 f hf hcover 1, hq, map_one]
    have hdeg := congrArg (projectiveLine.picardDegreeEquiv ℚ) (congrArg Additive.ofMul hpic)
    have h0 : projectiveLine.picardDegreeEquiv ℚ
        (Additive.ofMul (1 : LineBundleClass (projectiveLine ℚ))) = 0 := by
      rw [ofMul_one, map_zero]
    have hL1 : LineBundleClass.mk
        (⟨Proj.twistingSheaf 𝒜 1, isInvertible_twistingSheaf_of_isOpenCover 𝒜 f hf hcover 1⟩ :
          InvertibleSheaf (projectiveLine ℚ)) =
        LineBundleClass.mk
          (ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜 1) inferInstance :
            InvertibleSheaf (projectiveLine ℚ)) :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨Iso.refl _⟩
    have h1 : projectiveLine.picardDegreeEquiv ℚ
        (Additive.ofMul (LineBundleClass.mk
          ⟨Proj.twistingSheaf 𝒜 1, isInvertible_twistingSheaf_of_isOpenCover 𝒜 f hf hcover 1⟩)) =
        1 := by
      rw [hL1, ← projectiveLine.picardDegreeEquiv_symm_apply ℚ 1, AddEquiv.apply_symm_apply]
    rw [h1, h0] at hdeg; exact one_ne_zero hdeg
  exact ⟨hcover, fun h1 ↦ hnot_coh (h1 ▸ isUnitCohomologous_refl U 1), hnot_coh,
    twistingChartCocycle_zero 𝒜 f hf⟩

/-- Nontrivial witness for `diagonalAction` and `globalUnitsH2PullbackHom` over `Spec (.of ℚ)`:
the diagonal `ZMod 2`-action on `Spec ℚ ×_{Spec ℚ} Spec ℚ` has nontrivial `H²` target with
injective `globalUnitsH2PullbackHom` along `pullback.fst`. -/
theorem exists_nontrivial_diagonalAction_mulH2_witness :
    let S := Spec (.of ℚ)
    let σX : Multiplicative (ZMod 2) →* Aut S := 1
    let σY : Multiplicative (ZMod 2) →* Aut S := 1
    let hσX : ∀ g : Multiplicative (ZMod 2), (σX g).asIso.hom ≫ 𝟙 S = 𝟙 S := fun _ ↦ by
      change 𝟙 S ≫ 𝟙 S = 𝟙 S; simp
    let hσY : ∀ g : Multiplicative (ZMod 2), (σY g).asIso.hom ≫ 𝟙 S = 𝟙 S := fun _ ↦ by
      change 𝟙 S ≫ 𝟙 S = 𝟙 S; simp
    let σP := Scheme.diagonalAction σX σY hσX hσY
    let _ := Scheme.globalUnitsMulDistribMulAction σP
    Nontrivial (MulH2 (Multiplicative (ZMod 2)) Γ(Limits.pullback (𝟙 S) (𝟙 S), ⊤)ˣ) := by
  intro S σX σY hσX hσY σP _
  let _ := Scheme.globalUnitsMulDistribMulAction σX
  let fst := Limits.pullback.fst (𝟙 S) (𝟙 S)
  let diag : S ⟶ Limits.pullback (𝟙 S) (𝟙 S) := Limits.pullback.lift (𝟙 S) (𝟙 S) rfl
  have hdiag_fst : diag ≫ fst = 𝟙 S := Limits.pullback.lift_fst _ _ _
  have hdiag_eq : ∀ g : Multiplicative (ZMod 2),
      (σX g).asIso.hom ≫ diag = diag ≫ (σP g).asIso.hom := fun g ↦ by
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc]
      rw [show diag ≫ Limits.pullback.fst (𝟙 S) (𝟙 S) = 𝟙 S from hdiag_fst, Category.comp_id,
        Scheme.diagonalAction_comp_fst, ← Category.assoc,
        show diag ≫ Limits.pullback.fst (𝟙 S) (𝟙 S) = 𝟙 S from hdiag_fst, Category.id_comp]
    · have hdiag_snd : diag ≫ Limits.pullback.snd (𝟙 S) (𝟙 S) = 𝟙 S :=
        Limits.pullback.lift_snd _ _ _
      simp only [Category.assoc]
      rw [hdiag_snd, Category.comp_id, Scheme.diagonalAction_comp_snd, ← Category.assoc,
        hdiag_snd, Category.id_comp]
  have hcomp_id :
      (Scheme.globalUnitsH2PullbackHom diag hdiag_eq).comp
          (Scheme.globalUnitsH2PullbackHom fst (Scheme.diagonalAction_comp_fst σX σY hσX hσY)) =
        MonoidHom.id (MulH2 (Multiplicative (ZMod 2)) Γ(S, ⊤)ˣ) := by
    rw [globalUnitsH2Pullback_diagonalAction_fst_comp σX σY hσX hσY diag hdiag_eq]
    refine MonoidHom.ext fun q ↦ ?_
    obtain ⟨c, rfl⟩ := MulH2.mk_surjective q
    rw [MonoidHom.id_apply, Scheme.globalUnitsH2PullbackHom_mk]
    refine congrArg (MulH2.mk _ _) (DFunLike.ext _ _ fun p ↦ ?_)
    rw [MulTwoCocycle.map_apply]; ext; rw [Scheme.globalUnitsPullbackHom_val]
    have htop := congrArg Scheme.Hom.appTop hdiag_fst
    rw [Scheme.Hom.id_appTop] at htop
    exact ConcreteCategory.congr_hom htop (c p : Γ(S, ⊤))
  obtain ⟨x, y, hxy⟩ := EquivariantPicard.nontrivial_mulH2_specRat
  let F := Scheme.globalUnitsH2PullbackHom fst (Scheme.diagonalAction_comp_fst σX σY hσX hσY)
  have hFinj : Function.Injective F := Function.LeftInverse.injective (fun q ↦ by
    simpa [MonoidHom.comp_apply] using DFunLike.congr_fun hcomp_id q)
  exact ⟨⟨F x, F y, fun h ↦ hxy (hFinj h)⟩⟩

private noncomputable def negX1GradedHom :
    MvPolynomial.homogeneousSubmodule (Fin 2) ℚ →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 2) ℚ where
  __ := (MvPolynomial.aeval (fun j : Fin 2 ↦
    if j = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) else -MvPolynomial.X 1)).toRingHom
  map_mem {n p} hp := by
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
    simpa [one_mul] using MvPolynomial.IsHomogeneous.aeval hp
      (fun j : Fin 2 ↦ if j = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)
        else -MvPolynomial.X 1)
      (n := 1) fun j ↦ by
        by_cases hj : j = 0
        · simp only [hj, ↓reduceIte]; exact MvPolynomial.isHomogeneous_X ℚ 0
        · simp only [hj, ↓reduceIte]; exact (MvPolynomial.isHomogeneous_X ℚ 1).neg

private lemma negX1GradedHom_X0 :
    negX1GradedHom (MvPolynomial.X 0) = (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) := by
  change MvPolynomial.aeval _ (MvPolynomial.X 0) = _; simp

private lemma negX1GradedHom_X1 :
    negX1GradedHom (MvPolynomial.X 1) = -(MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) := by
  change MvPolynomial.aeval _ (MvPolynomial.X 1) = _; simp

private lemma negX1GradedHom_invol : Function.Involutive negX1GradedHom := fun p ↦ by
  induction p using MvPolynomial.induction_on with
  | C r =>
    change MvPolynomial.aeval _ (MvPolynomial.aeval _ (MvPolynomial.C r)) = MvPolynomial.C r; simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, ha]
    fin_cases i
    · change a * negX1GradedHom (negX1GradedHom (MvPolynomial.X 0)) = a * MvPolynomial.X 0
      rw [negX1GradedHom_X0, negX1GradedHom_X0]
    · change a * negX1GradedHom (negX1GradedHom (MvPolynomial.X 1)) = a * MvPolynomial.X 1
      rw [negX1GradedHom_X1, map_neg, negX1GradedHom_X1, neg_neg]

private noncomputable def negX1PointEvalHom :
    MvPolynomial.homogeneousSubmodule (Fin 2) ℚ →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 1) ℚ where
  __ := (MvPolynomial.aeval (fun j : Fin 2 ↦
    if j = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) else MvPolynomial.X 0)).toRingHom
  map_mem {n p} hp := by
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
    simpa [one_mul] using MvPolynomial.IsHomogeneous.aeval hp
      (fun _ : Fin 2 ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ))
      (n := 1) fun _ ↦ MvPolynomial.isHomogeneous_X ℚ 0

private lemma negX1PointEvalHom_X (k : Fin 2) :
    negX1PointEvalHom (MvPolynomial.X k) = (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) := by
  change MvPolynomial.aeval _ (MvPolynomial.X k) = _; fin_cases k <;> simp

private noncomputable def projLineDiagPoint :
    _root_.ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) where
  asHomogeneousIdeal :=
    (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)).comap negX1PointEvalHom
  isPrime :=
    have _ : ((⊥ : HomogeneousIdeal
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)).toIdeal).IsPrime := Ideal.isPrime_bot
    Ideal.IsPrime.comap negX1PointEvalHom.toRingHom
  not_irrelevant_le h := by
    have h0 : negX1PointEvalHom (MvPolynomial.X 0) = 0 := h <|
      HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (MvPolynomial.isHomogeneous_X ℚ 0)
    exact MvPolynomial.X_ne_zero 0 (negX1PointEvalHom_X 0 ▸ h0)

private lemma mvPolyFin2_coord_mem (i : Fin 2) :
    ![MvPolynomial.X 0, MvPolynomial.X 1] i ∈ MvPolynomial.homogeneousSubmodule (Fin 2) ℚ 1 := by
  fin_cases i <;> exact MvPolynomial.isHomogeneous_X ℚ _

private lemma mvPolyFin2_coord_cover :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) ℚ
    ⨆ i : Fin 2, Proj.basicOpen 𝒜 (![MvPolynomial.X 0, MvPolynomial.X 1] i) = ⊤ := by
  intro 𝒜
  have hgen : ∀ p : MvPolynomial (Fin 2) ℚ, p ∈ Algebra.adjoin (𝒜 0) (Set.range
      ![MvPolynomial.X 0, MvPolynomial.X 1]) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C r =>
      have hC : MvPolynomial.C r ∈ 𝒜 0 := by
        rw [MvPolynomial.mem_homogeneousSubmodule]; exact MvPolynomial.isHomogeneous_C _ r
      exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C r, hC⟩ : 𝒜 0)
    | add a b ha hb => exact add_mem ha hb
    | mul_X a i ha => exact mul_mem ha (Algebra.subset_adjoin ⟨i, by fin_cases i <;> rfl⟩)
  exact Proj.iSup_basicOpen_eq_top' 𝒜 ![MvPolynomial.X 0, MvPolynomial.X 1]
    (fun i ↦ ⟨1, mvPolyFin2_coord_mem i⟩) (eq_top_iff.mpr fun p _ ↦ hgen p)

private lemma negX1_hne :
    gradedInvolAction (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)
        negX1GradedHom negX1GradedHom_invol (Multiplicative.ofAdd 1) ≠ 1 := by
  intro hσ1
  have hpt : (gradedInvolAction (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)
        negX1GradedHom negX1GradedHom_invol (Multiplicative.ofAdd 1)).asIso.hom
        projLineDiagPoint = projLineDiagPoint := by
    have h1' : (gradedInvolAction (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)
        negX1GradedHom negX1GradedHom_invol (Multiplicative.ofAdd 1)).asIso.hom = 𝟙 _ := by
      rw [hσ1]; rfl
    rw [h1']; rfl
  have hneq1 : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 := by decide
  rw [gradedInvolAction_eq_refl (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)
    negX1GradedHom negX1GradedHom_invol hneq1] at hpt
  have hmem : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∈
      projLineDiagPoint.asHomogeneousIdeal := by
    change negX1PointEvalHom (MvPolynomial.X 0 - MvPolynomial.X 1) = 0
    rw [map_sub, negX1PointEvalHom_X 0, negX1PointEvalHom_X 1, sub_self]
  have hmem' : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∈
      ((Proj.map negX1GradedHom
        (gradedInvol_irrev _ negX1GradedHom negX1GradedHom_invol))
        projLineDiagPoint).asHomogeneousIdeal := by rwa [hpt]
  change negX1PointEvalHom (negX1GradedHom (MvPolynomial.X 0 - MvPolynomial.X 1)) = 0 at hmem'
  have h2 : negX1PointEvalHom (negX1GradedHom (MvPolynomial.X 0 - MvPolynomial.X 1)) =
      2 * (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) := by
    rw [map_sub, negX1GradedHom_X0, negX1GradedHom_X1, map_sub, map_neg,
      negX1PointEvalHom_X 0, negX1PointEvalHom_X 1]; ring
  have hc2 : (2 : MvPolynomial (Fin 1) ℚ) ≠ 0 := by
    rw [← map_ofNat (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 1) ℚ) 2]
    exact MvPolynomial.C_ne_zero.mpr (by norm_num)
  exact MvPolynomial.X_ne_zero 0 (mul_left_cancel₀ hc2 ((h2 ▸ hmem').trans (mul_zero _).symm))

/-- Nontrivial equivariant twisting-sheaf witness on `ℙ¹_ℚ`: the coordinate reflection
`X 0 ↦ X 0, X 1 ↦ -X 1` induces a nontrivial `Multiplicative (ZMod 2)`-action `σ` on `Proj 𝒜`
under which `Proj.twistingSheaf 𝒜 n` (`n : ℤ`) is invariant, admits a canonical `G`-linearization,
and has vanishing Dolgachev obstruction `1`. -/
theorem exists_twistingSheaf_zmodTwo_invariant_witness :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) ℚ
    ∃ σ : Multiplicative (ZMod 2) →* Aut (Proj 𝒜),
      σ (Multiplicative.ofAdd 1) ≠ 1 ∧
      ∀ n : ℤ,
        ∃ (hinv : SheafOfModules.isInvertible (Proj 𝒜) (Proj.twistingSheaf 𝒜 n))
          (h1 : LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 n, hinv⟩ ∈ fixedPicardSubgroup σ),
          let _ := Scheme.globalUnitsMulDistribMulAction σ
          dolgachevObstruction σ ⟨_, h1⟩ = 1 :=
  ⟨gradedInvolAction _ negX1GradedHom negX1GradedHom_invol, negX1_hne, fun n ↦
    ⟨gradedInvol_isInvertible _ ![MvPolynomial.X 0, MvPolynomial.X 1]
      mvPolyFin2_coord_mem mvPolyFin2_coord_cover n,
    gradedInvol_h1 _ negX1GradedHom negX1GradedHom_invol ![MvPolynomial.X 0, MvPolynomial.X 1]
      mvPolyFin2_coord_mem mvPolyFin2_coord_cover n,
    gradedInvol_hobs _ negX1GradedHom negX1GradedHom_invol ![MvPolynomial.X 0, MvPolynomial.X 1]
      mvPolyFin2_coord_mem mvPolyFin2_coord_cover n⟩⟩

end Witnesses

end AlgebraicGeometry.TwistingMultigradedInterop
