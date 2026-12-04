/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
public import PaperLib.Algebra.KTheory.BorelRegulator.VoronoiPartitionUnity
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace

import all PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import all PaperLib.Algebra.KTheory.BorelRegulator.VoronoiPartitionUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.SmoothSingular.Stokes

/-!
# Equivariant Voronoï Čech–de Rham Complex on `ArchPosCone F₀ N`

Constructs under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`VoronoiPartitionUnity` and `BorelStableCohomology`, the `congElem F₀ N`-equivariant
Čech–de Rham cochain map from homogeneous cochains to $C^1$ differential forms on
`ArchPosCone F₀ N`:

1. **Equivariant Orbit Projection & Homogeneous Cochains**:
   defines `faceOrbitProj : VoronoiFace F₀ N → congElem F₀ N`, `faceOrbitBasepoint`,
   `cechDiff`, `cechPullback`, the homogeneous/inhomogeneous dictionary `toHomog` / `ofHomog`,
   and proves the Stokes cochain-map law `cochainOfRoughForm_cong_mextDeriv` for $C^1$
   `congElem F₀ N`-invariant forms.
2. **Alternating Wedge of One-Forms & Čech–de Rham Map `cechForm` (`Φ`)**:
   constructs `poUDeriv`, `wedgeOneAlt`, `wedgeOneForms`, and the locally finite Čech–de Rham
   `r`-form `cechForm hN a` on `ArchPosCone F₀ N`, proving $C^1$ regularity
   (`isSmoothForm_cechForm`), `congElem F₀ N`-invariance (`mpullback_cechForm`), and the exact
   cochain-map law `mextDeriv (cechForm hN a) = cechForm hN (cechDiff a)` (`mextDeriv_cechForm`).
-/

public noncomputable section

open Bundle CategoryTheory Filter Function Matrix MeasureTheory Metric Module NumberField
open Opposite Set Simplicial Submodule TopologicalSpace Topology
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
open PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.HarmonicConeBump
open PaperLib.Algebra.KTheory.BorelRegulator.SiegelVoronoiFinite
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiPartitionUnity
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open TauCeti
open scoped BigOperators Manifold Matrix MatrixGroups Matrix.Norms.L2Operator
  NumberField Pointwise
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

namespace PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### 1. Equivariant Orbit Projection, Homogeneous Cochains, and Rough Stokes Law -/

section HomogAndOrbit

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Canonical `congElem F₀ N`-equivariant orbit projection `VoronoiFace F₀ N → congElem F₀ N`
(`\label{def:br-vcc-cech}`). -/
@[expose]
def faceOrbitProj (S : VoronoiFace F₀ N) : congElem F₀ N :=
  congProdProj F₀ N (faceOrbitElem S)

/-- Left `congElem F₀ N`-equivariance of `faceOrbitProj` (`1 ≤ N`)
(`\label{prop:br-vcc-cech}`). -/
@[simp]
theorem faceOrbitProj_smul (hN : 1 ≤ N) (γ : congElem F₀ N) (S : VoronoiFace F₀ N) :
    faceOrbitProj (congProdIncl F₀ N γ • S) = γ * faceOrbitProj S := by
  unfold faceOrbitProj
  rw [faceOrbitElem_smul_left hN, map_mul]
  rfl

/-- Canonical `congElem F₀ N`-equivariant basepoint `faceOrbitProj S · I ∈ ArchPosCone F₀ N`
(`\label{def:br-vcc-cech}`). -/
@[expose]
def faceOrbitBasepoint (S : VoronoiFace F₀ N) : ArchPosCone F₀ N :=
  archConeAct (archEmbed F₀ N (faceOrbitProj S).1.1) (archConeBasepoint F₀ N)

/-- Exact `congElem F₀ N`-equivariance of `faceOrbitBasepoint` (`1 ≤ N`)
(`\label{prop:br-vcc-cech}`). -/
@[simp]
theorem faceOrbitBasepoint_smul (hN : 1 ≤ N) (γ : congElem F₀ N) (S : VoronoiFace F₀ N) :
    archConeAct (archEmbed F₀ N γ.1.1) (faceOrbitBasepoint S) =
      faceOrbitBasepoint (congProdIncl F₀ N γ • S) := by
  unfold faceOrbitBasepoint
  rw [faceOrbitProj_smul hN, ← archConeAct_mul, ← map_mul]
  rfl

/-- Homogeneous simplicial coboundary `(δ c)(x₀, …, x_{r+1}) = ∑ (-1)^j c(x₀, …, x̂_j, …, x_{r+1})`
on any index type `α` (`\label{def:br-vcc-cech}`). -/
@[expose]
def cechDiff {α : Type*} {r : ℕ} (a : (Fin (r + 1) → α) → ℝ) : (Fin (r + 2) → α) → ℝ :=
  fun S ↦ ∑ j : Fin (r + 2), (-1 : ℝ) ^ (j : ℕ) * a (S ∘ j.succAbove)

/-- Pullback of a homogeneous cochain on `congElem F₀ N` along `faceOrbitProj`
(`\label{def:br-vcc-cech}`). -/
@[expose]
def cechPullback {r : ℕ} (c : (Fin (r + 1) → congElem F₀ N) → ℝ) :
    (Fin (r + 1) → VoronoiFace F₀ N) → ℝ :=
  fun S ↦ c (fun i ↦ faceOrbitProj (S i))

/-- `cechPullback` commutes with `cechDiff` (`\label{prop:br-vcc-cech}`). -/
theorem cechDiff_cechPullback {r : ℕ} (c : (Fin (r + 1) → congElem F₀ N) → ℝ) :
    cechDiff (cechPullback (F₀ := F₀) (N := N) c) = cechPullback (cechDiff c) := by
  funext S; rfl

/-- Conversion from inhomogeneous `r`-cochains on a group `G` to `G`-invariant homogeneous
`r`-cochains (`\label{def:br-vcc-homog}`). -/
@[expose]
def toHomog {G : Type*} [Group G] {r : ℕ} (f : (Fin r → G) → ℝ) : (Fin (r + 1) → G) → ℝ :=
  fun h ↦ f (fun i ↦ (h i.castSucc)⁻¹ * h i.succ)

/-- Conversion from homogeneous `r`-cochains on a monoid `G` to inhomogeneous `r`-cochains via
`barPrefix` (`\label{def:br-vcc-homog}`). -/
@[expose]
def ofHomog {G : Type*} [Monoid G] {r : ℕ} (c : (Fin (r + 1) → G) → ℝ) : (Fin r → G) → ℝ :=
  fun g ↦ c (barPrefix g)

/-- Every `toHomog f` is left `G`-invariant (`\label{lem:br-vcc-homog}`). -/
theorem toHomog_inv {G : Type*} [Group G] {r : ℕ} (f : (Fin r → G) → ℝ)
    (γ : G) (h : Fin (r + 1) → G) :
    toHomog f (fun i ↦ γ * h i) = toHomog f h := by
  unfold toHomog; congr 1; funext i; group

private theorem barPrefix_step {G : Type*} [Group G] {r : ℕ} (g : Fin r → G) (i : Fin r) :
    (barPrefix g i.castSucc)⁻¹ * barPrefix g i.succ = g i := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change (1 : G)⁻¹ * (g 0 * barPrefix (fun k ↦ g k.succ) 0) = g 0
        have h0 : barPrefix (fun k ↦ g k.succ) 0 = 1 := by cases r <;> rfl
        simp [h0]
      · change (g 0 * barPrefix (fun k ↦ g k.succ) j.castSucc)⁻¹ *
          (g 0 * barPrefix (fun k ↦ g k.succ) j.succ) = g j.succ
        rw [_root_.mul_inv_rev, mul_assoc, ← mul_assoc (g 0)⁻¹ (g 0), inv_mul_cancel, one_mul]
        exact ih (fun k ↦ g k.succ) j

private theorem barPrefix_of_ratios {G : Type*} [Group G] {r : ℕ} (h : Fin (r + 1) → G)
    (j : Fin (r + 1)) :
    barPrefix (fun i : Fin r ↦ (h i.castSucc)⁻¹ * h i.succ) j = (h 0)⁻¹ * h j := by
  induction r with
  | zero =>
      fin_cases j
      change (1 : G) = (h 0)⁻¹ * h 0
      exact (inv_mul_cancel (h 0)).symm
  | succ r ih =>
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · change (1 : G) = (h 0)⁻¹ * h 0
        exact (inv_mul_cancel (h 0)).symm
      · change ((h 0)⁻¹ * h 1) *
          barPrefix (fun i : Fin r ↦ (h i.succ.castSucc)⁻¹ * h i.succ.succ) k = (h 0)⁻¹ * h k.succ
        have hfn : (fun i : Fin r ↦ (h i.succ.castSucc)⁻¹ * h i.succ.succ) =
            fun i : Fin r ↦ ((h ∘ Fin.succ) i.castSucc)⁻¹ * (h ∘ Fin.succ) i.succ :=
          funext fun i ↦ by simp only [Function.comp_apply, Fin.succ_castSucc]
        rw [hfn, ih (h ∘ Fin.succ)]
        change ((h 0)⁻¹ * h 1) * ((h 1)⁻¹ * h k.succ) = (h 0)⁻¹ * h k.succ
        group

/-- Left inverse `ofHomog (toHomog f) = f` (`\label{lem:br-vcc-homog}`). -/
@[simp]
theorem ofHomog_toHomog {G : Type*} [Group G] {r : ℕ} (f : (Fin r → G) → ℝ) :
    ofHomog (toHomog f) = f := by
  funext g; unfold ofHomog toHomog; congr 1; funext i; exact barPrefix_step g i

/-- Right inverse `toHomog (ofHomog c) = c` on `G`-invariant homogeneous cochains
(`\label{lem:br-vcc-homog}`). -/
theorem toHomog_ofHomog {G : Type*} [Group G] {r : ℕ} {c : (Fin (r + 1) → G) → ℝ}
    (hc : ∀ (γ : G) (h : Fin (r + 1) → G), c (fun i ↦ γ * h i) = c h) :
    toHomog (ofHomog c) = c := by
  funext h; unfold toHomog ofHomog
  have heq : barPrefix (fun i : Fin r ↦ (h i.castSucc)⁻¹ * h i.succ) =
      fun j ↦ (h 0)⁻¹ * h j := funext (barPrefix_of_ratios h)
  rw [heq, hc]

/-- `ofHomog` intertwines `cechDiff` with `inhomogeneousCochains.d` on `G`-invariant cochains
(`\label{lem:br-vcc-homog}`). -/
theorem ofHomog_cechDiff {G : Type} [Group G] {r : ℕ} {c : (Fin (r + 1) → G) → ℝ}
    (hc : ∀ (γ : G) (h : Fin (r + 1) → G), c (fun i ↦ γ * h i) = c h) :
    ofHomog (cechDiff c) = inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) r (ofHomog c) := by
  funext g
  change ∑ m : Fin (r + 2), (-1 : ℝ) ^ (m : ℕ) * c (barPrefix g ∘ m.succAbove) =
    (inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) r).hom (ofHomog c) g
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_succ]
  change (1 : ℝ) * c (barPrefix g ∘ (0 : Fin (r + 2)).succAbove) + _ =
    c (barPrefix fun i ↦ g i.succ) + _
  rw [one_mul]
  congr 1
  · have h0 : barPrefix g ∘ (0 : Fin (r + 2)).succAbove =
        fun k ↦ g 0 * barPrefix (fun i ↦ g i.succ) k := funext (barPrefix_succAbove_zero g)
    rw [h0, hc]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_succ, smul_eq_mul]
    congr 2
    exact funext (barPrefix_succAbove_succ g j)

/-- `toHomog` intertwines `inhomogeneousCochains.d` with `cechDiff`
(`\label{lem:br-vcc-homog}`). -/
theorem toHomog_d {G : Type} [Group G] {r : ℕ} (f : (Fin r → G) → ℝ) :
    toHomog (inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) r f) = cechDiff (toHomog f) := by
  have hinv : ∀ (γ : G) (h : Fin (r + 2) → G),
      cechDiff (toHomog f) (fun i ↦ γ * h i) = cechDiff (toHomog f) h := fun γ h ↦ by
    unfold cechDiff
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg ((-1 : ℝ) ^ (j : ℕ) * ·) (toHomog_inv f γ (h ∘ j.succAbove))
  have h1 := ofHomog_cechDiff (toHomog_inv f)
  rw [ofHomog_toHomog] at h1
  rw [← h1, toHomog_ofHomog hinv]

/-- Inhomogeneous `congElem F₀ N`-cochain obtained by integrating a rough `r`-form over affine cone
simplices (`\label{def:br-vcc-cochain}`). -/
@[expose]
def cochainOfRoughFormCong {r : ℕ}
    (η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r)
    (g : Fin r → congElem F₀ N) : ℝ :=
  (coneSimplex (fun i ↦ archConeAct (archEmbed F₀ N (barPrefix g i).1.1)
    (archConeBasepoint F₀ N))).integral η

/-- **Stokes Cochain-Map Law for $C^1$ `congElem F₀ N`-Invariant Forms**: on `IsSmoothForm I 1`
invariant forms, `cochainOfRoughFormCong` intertwines `mextDeriv` with `inhomogeneousCochains.d`
(`\label{thm:br-vcc-stokes}`). -/
theorem cochainOfRoughForm_cong_mextDeriv {r : ℕ}
    {η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r}
    (hη : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 η)
    (hinv : ∀ γ : congElem F₀ N,
      TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) η = η) :
    cochainOfRoughFormCong (mextDeriv η) =
      inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) r
        (cochainOfRoughFormCong η) := by
  funext g
  let P : Fin (r + 2) → ArchPosCone F₀ N :=
    fun i ↦ archConeAct (archEmbed F₀ N (barPrefix g i).1.1) (archConeBasepoint F₀ N)
  change (coneSimplex P).integral (mextDeriv η) =
    (inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) r).hom
      (cochainOfRoughFormCong η) g
  rw [inhomogeneousCochains.d_hom_apply, SmoothSimplex.integral_mextDeriv _ hη, Fin.sum_univ_succ]
  change (1 : ℝ) • _ + _ = cochainOfRoughFormCong η (fun i ↦ g i.succ) + _
  rw [one_smul]
  congr 1
  · rw [delta_coneSimplex]
    have h0 : P ∘ (0 : Fin (r + 2)).succAbove =
        fun k ↦ archConeAct (archEmbed F₀ N (g 0).1.1)
          (archConeAct (archEmbed F₀ N (barPrefix (fun i ↦ g i.succ) k).1.1)
            (archConeBasepoint F₀ N)) := funext fun k ↦ by
      simp only [Function.comp_apply, P, barPrefix_succAbove_zero]
      change archConeAct (archEmbed F₀ N ((g 0).1.1 * (barPrefix (fun i ↦ g i.succ) k).1.1)) _ = _
      rw [map_mul, archConeAct_mul]
    rw [h0, ← map_archConeAct_coneSimplex, SmoothSimplex.integral_smoothSingularSubcomplexMap_app,
      hinv (g 0)]
    rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_succ, delta_coneSimplex]
    congr 2
    exact congrArg coneSimplex <| funext fun k ↦ by
      simp only [Function.comp_apply, P, barPrefix_succAbove_succ]

/-- Inhomogeneous `G`-cohomological equivalence of `(r + 1)`-cocycles differing by a coboundary
(`\label{lem:br-vcc-homog}`). -/
theorem groupCohomology_mk_eq_of_sub_eq_d {G : Type} [Group G] {r : ℕ}
    {f₁ f₂ : (Fin (r + 1) → G) → ℝ}
    (hf₁ : inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) (r + 1) f₁ = 0)
    (hf₂ : inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) (r + 1) f₂ = 0)
    (b : (Fin r → G) → ℝ)
    (hb : f₁ - f₂ = inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) r b) :
    (groupCohomology.π (Rep.trivial ℝ G ℝ) (r + 1)).hom (groupCohomology.cocyclesMk f₁ hf₁) =
      (groupCohomology.π (Rep.trivial ℝ G ℝ) (r + 1)).hom (groupCohomology.cocyclesMk f₂ hf₂) := by
  let A := Rep.trivial ℝ G ℝ
  apply sub_eq_zero.mp
  rw [← map_sub]
  have hcyc : groupCohomology.cocyclesMk (A := A) f₁ hf₁ -
      groupCohomology.cocyclesMk (A := A) f₂ hf₂ =
      (groupCohomology.toCocycles A r (r + 1)).hom b := by
    apply ConcreteCategory.injective_of_mono_of_preservesPullback
      (groupCohomology.iCocycles A (r + 1))
    rw [map_sub, groupCohomology.iCocycles_mk, groupCohomology.iCocycles_mk, hb]
    have hcomp := HomologicalComplex.toCycles_i
      (groupCohomology.inhomogeneousCochains A) r (r + 1)
    have hd : (groupCohomology.inhomogeneousCochains A).d r (r + 1) =
        inhomogeneousCochains.d A r := by
      simp
    rw [hd] at hcomp
    exact (congrArg (fun f ↦ f.hom b) hcomp).symm
  rw [hcyc]
  have hcomp := HomologicalComplex.toCycles_comp_homologyπ
    (groupCohomology.inhomogeneousCochains A) r (r + 1)
  exact congrArg (fun f ↦ f.hom b) hcomp

end HomogAndOrbit

/-! ### 2. Alternating Wedge of One-Forms and Čech–de Rham Map `cechForm` -/

section CechDeRham

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Ambient `C^1` one-form representative of `d(voronoiPoUCone S)` on `ArchHermSpace F₀ N`
(`\label{def:br-vcc-cech}`). -/
@[expose]
def poUDerivAmb (hN : 1 ≤ N) (S : VoronoiFace F₀ N) (P : ArchHermSpace F₀ N) :
    ArchHermSpace F₀ N [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ArchHermSpace F₀ N) (F := ℝ)
    (ι := Fin 1) 0 (fderiv ℝ (voronoiPoUCone F₀ hN S) P)

/-- Manifold `C^1` one-form `d(voronoiPoUCone S)` on `ArchPosCone F₀ N`
(`\label{def:br-vcc-cech}`). -/
@[expose]
def poUDeriv (hN : 1 ≤ N) (S : VoronoiFace F₀ N) :
    RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ 1 :=
  mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ArchHermSpace F₀ N)
    fun P : ArchPosCone F₀ N ↦ voronoiPoUCone F₀ hN S P.1)

/-- Pointwise identification `poUDeriv hN S P = poUDerivAmb hN S P.1`
(`\label{prop:br-vcc-cech}`). -/
theorem poUDeriv_eq_amb (hN : 1 ≤ N) (S : VoronoiFace F₀ N) (P : ArchPosCone F₀ N) :
    poUDeriv hN S P = poUDerivAmb hN S P.1 := by
  have h := RoughForm.flatOneFormEquiv_mextDeriv_ofFunction
    (U := archPosConeOpens F₀ N) (voronoiPoUCone F₀ hN S) P
  ext v
  let v0 : ArchHermSpace F₀ N := v 0
  have h1 : poUDeriv hN S P ![v0] = fderiv ℝ (voronoiPoUCone F₀ hN S) P.1 v0 :=
    (RoughForm.flatOneFormEquiv_apply (poUDeriv hN S) P v0).symm.trans
      (congrArg (fun L : ArchHermSpace F₀ N →L[ℝ] ℝ ↦ L v0) h)
  have hv : (v : Fin 1 → ArchHermSpace F₀ N) = ![v0] := funext fun i ↦ by fin_cases i; rfl
  change poUDeriv hN S P (v : Fin 1 → ArchHermSpace F₀ N) =
    fderiv ℝ (voronoiPoUCone F₀ hN S) P.1 v0
  rw [hv]
  exact h1

/-- `poUDerivAmb` is `C^1` on `archPosConeOpens F₀ N` (`\label{prop:br-vcc-cech}`). -/
theorem contDiffOn_poUDerivAmb (hN : 1 ≤ N) (S : VoronoiFace F₀ N) :
    ContDiffOn ℝ 1 (poUDerivAmb (F₀ := F₀) (N := N) hN S)
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ArchHermSpace F₀ N) (F := ℝ)
    (ι := Fin 1) 0).toContinuousLinearMap.contDiff.comp_contDiffOn
    ((voronoiPoUCone_contDiffOn hN S).fderiv_of_isOpen (archPosConeOpens F₀ N).isOpen (by norm_num))

/-- `poUDeriv` is a closed `C^1` one-form on `ArchPosCone F₀ N` (`\label{prop:br-vcc-cech}`). -/
theorem isSmoothForm_poUDeriv (hN : 1 ≤ N) (S : VoronoiFace F₀ N) :
    IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (poUDeriv (F₀ := F₀) (N := N) hN S) :=
  (isSmoothForm_opens_iff (poUDeriv_eq_amb hN S)).mpr (contDiffOn_poUDerivAmb hN S)

/-- `mextDeriv (poUDeriv hN S) = 0` (`\label{prop:br-vcc-cech}`). -/
theorem mextDeriv_poUDeriv (hN : 1 ≤ N) (S : VoronoiFace F₀ N) :
    mextDeriv (poUDeriv (F₀ := F₀) (N := N) hN S) = 0 := by
  have h2 : ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ℝ) 2
      (fun P : ArchPosCone F₀ N ↦ voronoiPoUCone F₀ hN S P.1) := by
    intro P
    have hc := (voronoiPoUCone_contDiffOn hN S).contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)
    exact (hc.contMDiffAt).comp P (contMDiff_subtype_val.contMDiffAt)
  exact mextDeriv_mextDeriv_ofFunction h2

/-- Exact `congElem F₀ N`-equivariance of `poUDeriv` (`\label{prop:br-vcc-cech}`). -/
theorem mpullback_poUDeriv (hN : 1 ≤ N) (γ : congElem F₀ N) (S : VoronoiFace F₀ N) :
    TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) (poUDeriv hN (congProdIncl F₀ N γ • S)) =
      poUDeriv hN S := by
  have hg : MDifferentiable 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ℝ)
      (fun P : ArchPosCone F₀ N ↦ voronoiPoUCone F₀ hN (congProdIncl F₀ N γ • S) P.1) := fun P ↦
    (((voronoiPoUCone_contDiffOn hN _).contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt
        (by norm_num)).mdifferentiableAt.comp P
          ((contMDiff_subtype_val (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero)
  rw [poUDeriv, mpullback_mextDeriv_ofFunction
    ((contMDiff_archConeAct _).mdifferentiable (by simp)) hg]
  congr 1; ext P v
  simp only [RoughForm.ofFunction_apply, Function.comp_apply]
  exact voronoiPoUCone_archEmbed hN γ S P.1

/-- Vanishing of `voronoiPoUCone`, its first derivative, and its second derivative whenever
`archHermToRyshkov P ∉ voronoiConvCover S` (`\label{lem:br-vcc-vanish}`). -/
theorem voronoiPoUCone_vanish_jet (hN : 1 ≤ N) (S : VoronoiFace F₀ N)
    {P : ArchHermSpace F₀ N} (hP : P ∈ archPosConeOpens F₀ N)
    (hnot : archHermToRyshkov F₀ N P ∉ voronoiConvCover F₀ hN S) :
    voronoiPoUCone F₀ hN S P = 0 ∧
      fderiv ℝ (voronoiPoUCone F₀ hN S) P = 0 ∧
      fderiv ℝ (fderiv ℝ (voronoiPoUCone F₀ hN S)) P = 0 := by
  set Q := archHermToRyshkov F₀ N P
  have hQ : Q ∈ archCone F₀ N := (archHermToRyshkov_mem_cone_iff P).mpr hP
  have hnotO : Q ∉ openCone (voronoiOutVecs F₀ hN S) := fun ho ↦ hnot ⟨hQ, ho⟩
  have h0 : voronoiPoUCone F₀ hN S P = 0 := voronoiPoU_eq_zero_of_not_mem hN S hnot
  obtain ⟨U, F, hU_open, hQU, hU_sub, hF⟩ := voronoiConvCover_locallyFinite hN Q hQ
  obtain ⟨hD1, hD2⟩ := voronoiPoU_derivs_at hN S hU_open hQU hU_sub hF
  have hf0 : voronoiBump F₀ hN S Q = 0 := by
    change harmBump (voronoiOutVecs F₀ hN S) Q = 0
    exact harmBump_of_notMem hnotO
  have hf1 : harmBumpD1 (voronoiOutVecs F₀ hN S) Q = 0 := harmBumpD1_of_notMem hnotO
  have hf2 : harmBumpD2 (voronoiOutVecs F₀ hN S) Q = 0 := harmBumpD2_of_notMem hnotO
  have hD1_zero : fderiv ℝ (voronoiPoU F₀ hN S) (archHermToRyshkov F₀ N P) = 0 := by
    change fderiv ℝ (voronoiPoU F₀ hN S) Q = 0
    rw [hD1, hf0, hf1]; simp
  have hD2_zero : fderiv ℝ (fderiv ℝ (voronoiPoU F₀ hN S)) (archHermToRyshkov F₀ N P) = 0 := by
    change fderiv ℝ (fderiv ℝ (voronoiPoU F₀ hN S)) Q = 0
    rw [hD2, hf0, hf1, hf2]; simp
  refine ⟨h0, ?_, ?_⟩
  · have hc := (voronoiPoUCone_fderiv_comp hN S hQ 0 0).1
    rw [hc]
    exact ContinuousLinearMap.ext fun X ↦ by
      change fderiv ℝ (voronoiPoU F₀ hN S) Q (archHermToRyshkov F₀ N X) = 0
      rw [hD1_zero]; rfl
  · refine ContinuousLinearMap.ext fun X ↦ ContinuousLinearMap.ext fun Y ↦ ?_
    rw [(voronoiPoUCone_fderiv_comp hN S hQ X Y).2]
    change fderiv ℝ (fderiv ℝ (voronoiPoU F₀ hN S)) Q (archHermToRyshkov F₀ N X)
        (archHermToRyshkov F₀ N Y) = 0
    rw [hD2_zero]; rfl

/-- Local finiteness of `voronoiPoUCone` and `poUDerivAmb` on `archPosConeOpens F₀ N`
(`\label{lem:br-vcc-locfin}`). -/
theorem voronoiCover_locallyFinite_cone (hN : 1 ≤ N) (P₀ : ArchPosCone F₀ N) :
    ∃ (V : Set (ArchHermSpace F₀ N)) (F : Finset (VoronoiFace F₀ N)),
      IsOpen V ∧ P₀.1 ∈ V ∧ V ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ∧
      (∀ P ∈ V, ∀ S : VoronoiFace F₀ N, S ∉ F →
        voronoiPoUCone F₀ hN S P = 0 ∧ poUDerivAmb hN S P = 0 ∧
        fderiv ℝ (poUDerivAmb hN S) P = 0) ∧
      (∀ P ∈ V, ∑ S ∈ F, voronoiPoUCone F₀ hN S P = 1) ∧
      (∀ P ∈ V, ∑ S ∈ F, poUDerivAmb hN S P = 0) := by
  have hQ₀ : archHermToRyshkov F₀ N P₀.1 ∈ archCone F₀ N :=
    (archHermToRyshkov_mem_cone_iff P₀.1).mpr P₀.2
  obtain ⟨U, F, hU_open, hQ₀U, hU_sub, hF⟩ := voronoiConvCover_locallyFinite hN _ hQ₀
  let V : Set (ArchHermSpace F₀ N) := archHermToRyshkov F₀ N ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage (archHermToRyshkov F₀ N).continuous
  have hP₀V : P₀.1 ∈ V := hQ₀U
  have hV_sub : V ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := fun P hP ↦
    (archHermToRyshkov_mem_cone_iff P).mp (hU_sub hP)
  have hvan : ∀ P ∈ V, ∀ S : VoronoiFace F₀ N, S ∉ F →
      voronoiPoUCone F₀ hN S P = 0 ∧ poUDerivAmb hN S P = 0 ∧
      fderiv ℝ (poUDerivAmb hN S) P = 0 := fun P hP S hSF ↦ by
    have hnot : archHermToRyshkov F₀ N P ∉ voronoiConvCover F₀ hN S :=
      fun hm ↦ hSF (hF S ⟨_, hP, hm⟩)
    obtain ⟨h0, h1, h2⟩ := voronoiPoUCone_vanish_jet hN S (hV_sub hP) hnot
    refine ⟨h0, ?_, ?_⟩
    · unfold poUDerivAmb; rw [h1, map_zero]
    · have hd : HasFDerivAt (poUDerivAmb hN S)
          ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ArchHermSpace F₀ N) (F := ℝ)
            (ι := Fin 1) 0).toContinuousLinearMap.comp
            (fderiv ℝ (fderiv ℝ (voronoiPoUCone F₀ hN S)) P)) P :=
        (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ArchHermSpace F₀ N) (F := ℝ)
          (ι := Fin 1) 0).toContinuousLinearMap.hasFDerivAt.comp P
          (((voronoiPoUCone_contDiffOn hN S).fderiv_of_isOpen (archPosConeOpens F₀ N).isOpen
            (by norm_num)).differentiableOn one_ne_zero P (hV_sub hP) |>.differentiableAt
            ((archPosConeOpens F₀ N).isOpen.mem_nhds (hV_sub hP))).hasFDerivAt
      rw [hd.fderiv, h2, ContinuousLinearMap.comp_zero]
  have hsum1 : ∀ P ∈ V, ∑ S ∈ F, voronoiPoUCone F₀ hN S P = 1 := fun P hP ↦
    voronoiPoU_finset_sum_eq_one hN (hU_sub hP) fun S hS ↦ hF S ⟨_, hP, hS⟩
  have hsum0 : ∀ P ∈ V, ∑ S ∈ F, poUDerivAmb hN S P = 0 := fun P hP ↦ by
    have hev : (fun P' ↦ ∑ S ∈ F, voronoiPoUCone F₀ hN S P') =ᶠ[𝓝 P] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (hV_open.mem_nhds hP) hsum1
    have hfd_sum : HasFDerivAt (fun P' ↦ ∑ S ∈ F, voronoiPoUCone F₀ hN S P')
        (∑ S ∈ F, fderiv ℝ (voronoiPoUCone F₀ hN S) P) P :=
      HasFDerivAt.fun_sum fun S _ ↦
        (((voronoiPoUCone_contDiffOn hN S).contDiffAt
          ((archPosConeOpens F₀ N).isOpen.mem_nhds (hV_sub hP))).differentiableAt
            (by norm_num)).hasFDerivAt
    have hfd0 : ∑ S ∈ F, fderiv ℝ (voronoiPoUCone F₀ hN S) P = 0 := by
      rw [← hfd_sum.fderiv, hev.fderiv_eq, fderiv_const_apply]
    unfold poUDerivAmb
    rw [← map_sum, hfd0, map_zero]
  exact ⟨V, F, hV_open, hP₀V, hV_sub, hvan, hsum1, hsum0⟩

/-- Right-nested real wedge product of `r` alternating `1`-forms on a normed space `E`
(`\label{def:br-vcc-wedge}`). -/
@[expose]
def wedgeOneAlt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (α : Fin r → E [⋀^Fin 1]→L[ℝ] ℝ) : E [⋀^Fin r]→L[ℝ] ℝ :=
  match r, α with
  | 0, _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)
  | r + 1, α => (wedgeOneAlt r (fun i ↦ α i.castSucc)).wedge (α (Fin.last r))

/-- Continuous bilinear wedge operator `(E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] _`
for flat regularity and norm bounds (`\label{lem:br-vcc-wedge}`). -/
@[expose]
def flatWedgeCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k l : ℕ) :
    (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun a ↦
        { toFun := fun b ↦ a.wedge b
          map_add' := fun b₁ b₂ ↦ ContinuousAlternatingMap.wedge_add_right a b₁ b₂
          map_smul' := fun c b ↦ ContinuousAlternatingMap.wedge_smul_right c a b }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦
        ContinuousAlternatingMap.wedge_add_left a₁ a₂ b
      map_smul' := fun c a ↦ LinearMap.ext fun b ↦
        ContinuousAlternatingMap.wedge_smul_left c a b }
    (((k + l).choose k : ℝ))
    (fun a b ↦ ContinuousAlternatingMap.norm_wedge_le a b)

/-- `wedgeOneAlt` commutes with `compContinuousLinearMap` (`\label{lem:br-vcc-wedge}`). -/
theorem wedgeOneAlt_compCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    (L : E →L[ℝ] F) (α : Fin r → F [⋀^Fin 1]→L[ℝ] ℝ) :
    (wedgeOneAlt r α).compContinuousLinearMap L =
      wedgeOneAlt r (fun i ↦ (α i).compContinuousLinearMap L) := by
  induction r with
  | zero => ext v; rfl
  | succ r ih =>
      simp only [wedgeOneAlt]
      rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, ih]

/-- Norm bound `‖wedgeOneAlt r α‖ ≤ r! * ∏ i, ‖α i‖` (`\label{lem:br-vcc-wedge}`). -/
theorem norm_wedgeOneAlt_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (α : Fin r → E [⋀^Fin 1]→L[ℝ] ℝ) :
    ‖wedgeOneAlt r α‖ ≤ (r.factorial : ℝ) * ∏ i : Fin r, ‖α i‖ := by
  induction r with
  | zero =>
      simp only [wedgeOneAlt, Nat.factorial_zero, Nat.cast_one, Finset.univ_eq_empty,
        Finset.prod_empty, mul_one]
      exact ContinuousAlternatingMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  | succ r ih =>
      simp only [wedgeOneAlt, Nat.factorial_succ, Nat.cast_mul, Fin.prod_univ_castSucc]
      have h1 := ContinuousAlternatingMap.norm_wedge_le
        (wedgeOneAlt r fun i ↦ α i.castSucc) (α (Fin.last r))
      have hch : ((r + 1).choose r : ℝ) = (r + 1 : ℝ) := by
        rw [Nat.choose_succ_self_right]; push_cast; rfl
      rw [hch] at h1
      calc ‖(wedgeOneAlt r fun i ↦ α i.castSucc).wedge (α (Fin.last r))‖
          ≤ (r + 1 : ℝ) * ‖wedgeOneAlt r fun i ↦ α i.castSucc‖ * ‖α (Fin.last r)‖ := h1
        _ ≤ (r + 1 : ℝ) * ((r.factorial : ℝ) * ∏ i : Fin r, ‖α i.castSucc‖) *
              ‖α (Fin.last r)‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (ih fun i ↦ α i.castSucc) (by positivity))
              (norm_nonneg _)
        _ = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) *
              ((∏ i : Fin r, ‖α i.castSucc‖) * ‖α (Fin.last r)‖) := by push_cast; ring

/-- Left-prepending a one-form into `wedgeOneAlt` (`\label{lem:br-vcc-wedge}`). -/
theorem wedge_left_wedgeOneAlt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (α₀ : E [⋀^Fin 1]→L[ℝ] ℝ) (α : Fin r → E [⋀^Fin 1]→L[ℝ] ℝ)
    (v : Fin (r + 1) → E) :
    α₀.wedge (wedgeOneAlt r α) (v ∘ Fin.cast (show 1 + r = r + 1 by omega)) =
      wedgeOneAlt (r + 1) (Fin.cons α₀ α) v := by
  induction r with
  | zero =>
      simp only [wedgeOneAlt]
      have hv0 : v ∘ Fin.cast (show 1 + 0 = 0 + 1 by omega) = v := funext fun i ↦ by
        fin_cases i; rfl
      have hcons0 : (Fin.cons α₀ α : Fin 1 → E [⋀^Fin 1]→L[ℝ] ℝ) (Fin.last 0) = α₀ := rfl
      rw [hv0, hcons0, ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.wedge_def,
        ContinuousAlternatingMap.pairedWedge_apply_zero_right]
      have h1 : (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)).pairedWedge
          (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α₀ v =
          α₀ v := by
        rw [ContinuousAlternatingMap.pairedWedge_apply]
        simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, inv_one, one_smul]
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (0 + 1)))]
        · simp [ContinuousAlternatingMap.constOfIsEmpty_apply]
        · intro σ _ hσ
          exact absurd (Equiv.ext fun x ↦ by fin_cases x; exact Fin.eq_zero _) hσ
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      simp [ContinuousAlternatingMap.constOfIsEmpty_apply]
  | succ r ih =>
      simp only [wedgeOneAlt]
      have hL : (α₀.wedge (wedgeOneAlt r fun i ↦ α i.castSucc)).wedge (α (Fin.last r))
          (v ∘ Fin.cast (show 1 + r + 1 = r + 1 + 1 by omega)) =
          α₀.wedge ((wedgeOneAlt r fun i ↦ α i.castSucc).wedge (α (Fin.last r)))
            (v ∘ Fin.cast (show 1 + (r + 1) = r + 1 + 1 by omega)) := by
        have hassoc := ContinuousAlternatingMap.wedge_assoc
          α₀ (wedgeOneAlt r fun i ↦ α i.castSucc) (α (Fin.last r))
          (v ∘ Fin.cast (show 1 + r + 1 = r + 1 + 1 by omega))
        refine hassoc.trans (congrArg _ (funext fun x ↦ ?_))
        exact congrArg v (Fin.ext rfl)
      rw [← hL]
      have hih : ∀ u : Fin (1 + r) → E,
          α₀.wedge (wedgeOneAlt r fun i ↦ α i.castSucc) u =
            wedgeOneAlt (r + 1) (Fin.cons α₀ fun i ↦ α i.castSucc)
              (u ∘ Fin.cast (show r + 1 = 1 + r by omega)) := fun u ↦ by
        have hu := ih (fun i ↦ α i.castSucc) (u ∘ Fin.cast (show r + 1 = 1 + r by omega))
        refine Eq.trans (congrArg _ (funext fun x ↦ congrArg u (Fin.ext rfl))) hu
      have hcons : (fun i : Fin (r + 1) ↦
            (Fin.cons α₀ α : Fin (r + 2) → E [⋀^Fin 1]→L[ℝ] ℝ) i.castSucc) =
          (Fin.cons α₀ (fun i : Fin r ↦ α i.castSucc) : Fin (r + 1) → E [⋀^Fin 1]→L[ℝ] ℝ) := by
        funext i
        induction i using Fin.cases with
        | zero => rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_zero]
        | succ k => rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
      have hcons_last : (Fin.cons α₀ α : Fin (r + 2) → E [⋀^Fin 1]→L[ℝ] ℝ) (Fin.last (r + 1)) =
          α (Fin.last r) := rfl
      change ((α₀.wedge (wedgeOneAlt r fun i ↦ α i.castSucc)).wedge (α (Fin.last r)))
          (v ∘ Fin.cast (show 1 + r + 1 = r + 1 + 1 by omega)) =
        ((wedgeOneAlt (r + 1) fun i ↦
            (Fin.cons α₀ α : Fin (r + 2) → E [⋀^Fin 1]→L[ℝ] ℝ) i.castSucc).wedge
          ((Fin.cons α₀ α : Fin (r + 2) → E [⋀^Fin 1]→L[ℝ] ℝ) (Fin.last (r + 1)))) v
      rw [hcons, hcons_last]
      conv_lhs =>
        rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
      conv_rhs =>
        rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
      have hfac : ((1 + r).factorial : ℝ) = ((r + 1).factorial : ℝ) := by
        congr 1; congr 1; omega
      rw [hfac]; congr 1
      let e : Equiv.Perm (Fin (1 + r + 1)) ≃ Equiv.Perm (Fin (r + 1 + 1)) :=
        Equiv.permCongr (finCongr (show 1 + r + 1 = r + 1 + 1 by omega))
      refine Fintype.sum_equiv e _ _ fun σ ↦ ?_
      have hsign : Equiv.Perm.sign (e σ) = Equiv.Perm.sign σ := Equiv.Perm.sign_permCongr _ σ
      rw [hsign]; congr 1
      have hfirst : (α₀.wedge (wedgeOneAlt r fun i ↦ α i.castSucc))
          (fun i ↦ (v ∘ Fin.cast (show 1 + r + 1 = r + 1 + 1 by omega))
            (σ (Fin.castAdd 1 i))) =
          wedgeOneAlt (r + 1) (Fin.cons α₀ fun i ↦ α i.castSucc)
            (fun i ↦ v ((e σ) (Fin.castAdd 1 i))) := by
        rw [hih]; congr 1
      have hsecond : α (Fin.last r)
          (fun j ↦ (v ∘ Fin.cast (show 1 + r + 1 = r + 1 + 1 by omega))
            (σ (Fin.natAdd (1 + r) j))) =
          α (Fin.last r) (fun j ↦ v ((e σ) (Fin.natAdd (r + 1) j))) := by
        congr 1; funext j; apply congrArg v
        simp only [e, Equiv.permCongr_apply, finCongr_apply]
        apply congrArg (Fin.cast _); apply congrArg σ; apply Fin.ext; simp
      rw [hfirst, hsecond]

/-- Multilinear vanishing of `wedgeOneAlt` when summing over a single coordinate whose 1-forms sum
to zero (`\label{lem:br-vcc-wedge}`). -/
theorem sum_wedgeOneAlt_eq_zero {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (s : Finset ι) (j₀ : Fin r) (α : ι → Fin r → E [⋀^Fin 1]→L[ℝ] ℝ)
    (hindep : ∀ i ≠ j₀, ∀ x y : ι, α x i = α y i)
    (hsum0 : ∑ x ∈ s, α x j₀ = 0) :
    ∑ x ∈ s, wedgeOneAlt r (α x) = 0 := by
  induction r with
  | zero => exact Fin.elim0 j₀
  | succ r ih =>
      simp only [wedgeOneAlt]
      induction j₀ using Fin.lastCases with
      | last =>
          rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
          · simp
          · have hleft : ∀ x ∈ s, wedgeOneAlt r (fun i ↦ α x i.castSucc) =
                wedgeOneAlt r (fun i ↦ α x₀ i.castSucc) := fun x _ ↦ congrArg (wedgeOneAlt r) <|
              funext fun i ↦ hindep i.castSucc (Fin.castSucc_ne_last i) x x₀
            calc ∑ x ∈ s, (wedgeOneAlt r fun i ↦ α x i.castSucc).wedge (α x (Fin.last r))
                = ∑ x ∈ s, (wedgeOneAlt r fun i ↦ α x₀ i.castSucc).wedge (α x (Fin.last r)) :=
                  Finset.sum_congr rfl fun x hx ↦ by rw [hleft x hx]
              _ = (wedgeOneAlt r fun i ↦ α x₀ i.castSucc).wedge (∑ x ∈ s, α x (Fin.last r)) :=
                  (map_sum (flatWedgeCLM r 1 (wedgeOneAlt r fun i ↦ α x₀ i.castSucc)) _ s).symm
              _ = 0 := by rw [hsum0, ContinuousAlternatingMap.wedge_zero_right]
      | cast j =>
          rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
          · simp
          · have hright : ∀ x ∈ s, α x (Fin.last r) = α x₀ (Fin.last r) := fun x _ ↦
              hindep (Fin.last r) (Fin.castSucc_ne_last j).symm x x₀
            have hsub : ∑ x ∈ s, wedgeOneAlt r (fun i ↦ α x i.castSucc) = 0 :=
              ih j (fun x i ↦ α x i.castSucc)
                (fun i hi x y ↦ hindep i.castSucc (fun h ↦ hi (Fin.castSucc_injective r h)) x y)
                hsum0
            calc ∑ x ∈ s, (wedgeOneAlt r fun i ↦ α x i.castSucc).wedge (α x (Fin.last r))
                = ∑ x ∈ s, (wedgeOneAlt r fun i ↦ α x i.castSucc).wedge (α x₀ (Fin.last r)) :=
                  Finset.sum_congr rfl fun x hx ↦ by rw [hright x hx]
              _ = (∑ x ∈ s, wedgeOneAlt r fun i ↦ α x i.castSucc).wedge (α x₀ (Fin.last r)) :=
                  (map_sum ((flatWedgeCLM r 1).flip (α x₀ (Fin.last r))) _ s).symm
              _ = 0 := by rw [hsub, ContinuousAlternatingMap.wedge_zero_left]

/-- `C^1` regularity of `P ↦ wedgeOneAlt r (fun i ↦ β i P)` on an open set
(`\label{lem:br-vcc-wedge}`). -/
theorem contDiffOn_wedgeOneAlt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {r : ℕ} {β : Fin r → E → E [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : ∀ i, ContDiffOn ℝ 1 (β i) U) :
    ContDiffOn ℝ 1 (fun P ↦ wedgeOneAlt r (fun i ↦ β i P)) U := by
  induction r with
  | zero => exact contDiffOn_const
  | succ r ih =>
      exact ((flatWedgeCLM r 1).contDiff.comp_contDiffOn
        (ih fun i ↦ hβ i.castSucc)).clm_apply (hβ (Fin.last r))

/-- Manifold `wedgeOneForms` for `r` rough one-forms (`\label{def:br-vcc-wedge}`). -/
@[expose]
def wedgeOneForms (r : ℕ)
    (α : Fin r → RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ 1) :
    RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r :=
  match r, α with
  | 0, _ => RoughForm.ofFunction 𝓘(ℝ, ArchHermSpace F₀ N) (fun _ : ArchPosCone F₀ N ↦ (1 : ℝ))
  | r + 1, α => (wedgeOneForms r (fun i ↦ α i.castSucc)).wedge (α (Fin.last r))

/-- Pointwise evaluation `wedgeOneForms r α P = wedgeOneAlt r (fun i ↦ α i P)`
(`\label{lem:br-vcc-wedge}`). -/
theorem wedgeOneForms_apply {r : ℕ}
    (α : Fin r → RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ 1)
    (P : ArchPosCone F₀ N) :
    wedgeOneForms r α P = wedgeOneAlt (E := ArchHermSpace F₀ N) r (fun i ↦ α i P) := by
  induction r with
  | zero => exact RoughForm.ofFunction_apply_eq_constOfIsEmpty _ P
  | succ r ih =>
      ext v
      let α' : Fin (r + 1) → ArchHermSpace F₀ N [⋀^Fin 1]→L[ℝ] ℝ := fun i ↦ α i P
      let v0 : Fin (r + 1) → ArchHermSpace F₀ N := v
      have hR : wedgeOneAlt (r + 1) α' v0 =
          (((r.factorial : ℝ) * ((1 : ℕ).factorial : ℝ))⁻¹) •
            ∑ σ : Equiv.Perm (Fin (r + 1)), Equiv.Perm.sign σ •
              (wedgeOneAlt r (fun i ↦ α' i.castSucc) (fun i ↦ v0 (σ (Fin.castAdd 1 i))) *
                α' (Fin.last r) (fun j ↦ v0 (σ (Fin.natAdd r j)))) := by
        change ((wedgeOneAlt r (fun i ↦ α' i.castSucc)).wedge (α' (Fin.last r))) v0 = _
        rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
        simp only [ContinuousLinearMap.mul_apply']
      change (wedgeOneForms r (fun i ↦ α i.castSucc)).wedge (α (Fin.last r)) P v =
        wedgeOneAlt (r + 1) α' v0
      rw [RoughForm.wedge_apply, hR]
      simp only [ih]; rfl

/-- Exterior derivative of a wedge of closed `C^1` one-forms vanishes
(`\label{lem:br-vcc-wedge}`). -/
theorem mextDeriv_wedgeOneForms_eq_zero {r : ℕ}
    {α : Fin r → RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ 1}
    (hsm : ∀ i, IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (α i))
    (hcl : ∀ i, mextDeriv (α i) = 0) :
    mextDeriv (wedgeOneForms r α) = 0 := by
  induction r with
  | zero =>
      ext P v
      rw [mextDeriv_opens_eq_extDeriv
        (ω₀ := fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (1 : ℝ))
        (fun y ↦ RoughForm.ofFunction_apply_eq_constOfIsEmpty _ y)]
      let v0 : Fin 1 → ArchHermSpace F₀ N := v
      change extDeriv (fun _ : ArchHermSpace F₀ N ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (1 : ℝ)) P.1 v0 = 0
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | succ r ih =>
      have hleft_sm : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1
          (wedgeOneForms r fun i : Fin r ↦ α i.castSucc) := by
        choose β hβ_cd hβ_eq using fun i : Fin r ↦ (hsm i.castSucc).exists_contDiffOn_opens
        exact (isSmoothForm_opens_iff
          (ω₀ := fun P ↦ wedgeOneAlt r fun i ↦ β i P)
          (fun P ↦ (wedgeOneForms_apply _ P).trans
            (congrArg (wedgeOneAlt r) (funext fun i ↦ hβ_eq i P)))).mpr
          (contDiffOn_wedgeOneAlt hβ_cd)
      have hleft_cl : mextDeriv (wedgeOneForms r fun i : Fin r ↦ α i.castSucc) = 0 :=
        ih (fun i ↦ hsm i.castSucc) (fun i ↦ hcl i.castSucc)
      ext P v
      rw [wedgeOneForms, mextDeriv_wedge (hleft_sm.contMDiff P |>.mdifferentiableAt one_ne_zero)
        ((hsm (Fin.last r)).contMDiff P |>.mdifferentiableAt one_ne_zero),
        hleft_cl, hcl (Fin.last r)]
      simp

/-- Ambient Čech–de Rham `r`-form `Φ(a)` on `ArchHermSpace F₀ N`
(`\label{def:br-vcc-cech}`). -/
@[expose]
def cechFormAmb (hN : 1 ≤ N) {r : ℕ} (a : (Fin (r + 1) → VoronoiFace F₀ N) → ℝ)
    (P : ArchHermSpace F₀ N) : ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ :=
  ∑' S : Fin (r + 1) → VoronoiFace F₀ N,
    (a S * voronoiPoUCone F₀ hN (S 0) P) • wedgeOneAlt r (fun i ↦ poUDerivAmb hN (S i.succ) P)

/-- Manifold Čech–de Rham `r`-form `Φ(a)` on `ArchPosCone F₀ N`
(`\label{def:br-vcc-cech}`). -/
@[expose]
def cechForm (hN : 1 ≤ N) {r : ℕ} (a : (Fin (r + 1) → VoronoiFace F₀ N) → ℝ) :
    RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r :=
  fun P ↦ cechFormAmb hN a P.1

/-- Local finite-sum expression for `cechFormAmb` on any open set where only faces in `F` are
nonzero (`\label{prop:br-vcc-cech}`). -/
theorem cechFormAmb_eq_finset_sum (hN : 1 ≤ N) {r : ℕ}
    (a : (Fin (r + 1) → VoronoiFace F₀ N) → ℝ) {P : ArchHermSpace F₀ N}
    {F : Finset (VoronoiFace F₀ N)}
    (hvan : ∀ S : VoronoiFace F₀ N, S ∉ F →
      voronoiPoUCone F₀ hN S P = 0 ∧ poUDerivAmb hN S P = 0) :
    cechFormAmb hN a P =
      ∑ S ∈ (Fintype.piFinset fun _ : Fin (r + 1) ↦ F),
        (a S * voronoiPoUCone F₀ hN (S 0) P) •
          wedgeOneAlt r (fun i ↦ poUDerivAmb hN (S i.succ) P) := by
  refine tsum_eq_sum fun S hS ↦ ?_
  rw [Fintype.mem_piFinset] at hS
  push Not at hS
  obtain ⟨j, hj⟩ := hS
  refine Fin.cases ?_ (fun i ↦ ?_) j hj
  · intro h0; rw [(hvan (S 0) h0).1, mul_zero, zero_smul]
  · intro hi
    have h0 : wedgeOneAlt r (fun k ↦ poUDerivAmb hN (S k.succ) P) = 0 := by
      have h1 := sum_wedgeOneAlt_eq_zero (s := ({()} : Finset Unit)) i
        (fun _ k ↦ poUDerivAmb hN (S k.succ) P)
        (fun _ _ _ _ ↦ rfl) (by simp [(hvan (S i.succ) hi).2])
      simpa using h1
    rw [h0, smul_zero]

/-- `cechFormAmb` is `C^1` on `archPosConeOpens F₀ N` (`\label{thm:br-vcc-cech}`). -/
theorem contDiffOn_cechFormAmb (hN : 1 ≤ N) {r : ℕ}
    (a : (Fin (r + 1) → VoronoiFace F₀ N) → ℝ) :
    ContDiffOn ℝ 1 (cechFormAmb hN a) (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
  intro P₀ hP₀
  obtain ⟨V, F, hV_open, hP₀V, _, hvan, _, _⟩ :=
    voronoiCover_locallyFinite_cone hN ⟨P₀, hP₀⟩
  let fLoc : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ :=
    fun P ↦ ∑ S ∈ (Fintype.piFinset fun _ : Fin (r + 1) ↦ F),
      (a S * voronoiPoUCone F₀ hN (S 0) P) • wedgeOneAlt r (fun i ↦ poUDerivAmb hN (S i.succ) P)
  have hfLoc_cd : ContDiffOn ℝ 1 fLoc (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    ContDiffOn.sum fun S _ ↦
      (contDiffOn_const.mul ((voronoiPoUCone_contDiffOn hN (S 0)).of_le (by norm_num))).smul
        (contDiffOn_wedgeOneAlt fun i ↦ contDiffOn_poUDerivAmb hN (S i.succ))
  have hev : cechFormAmb hN a =ᶠ[𝓝 P₀] fLoc :=
    Filter.eventually_of_mem (hV_open.mem_nhds hP₀V) fun P hP ↦
      cechFormAmb_eq_finset_sum hN a fun S hS ↦ ⟨(hvan P hP S hS).1, (hvan P hP S hS).2.1⟩
  exact ((hfLoc_cd.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds hP₀)).congr_of_eventuallyEq
    hev).contDiffWithinAt

/-- `cechForm` is a `C^1` differential `r`-form on `ArchPosCone F₀ N`
(`\label{thm:br-vcc-cech}`). -/
theorem isSmoothForm_cechForm (hN : 1 ≤ N) {r : ℕ}
    (a : (Fin (r + 1) → VoronoiFace F₀ N) → ℝ) :
    IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (cechForm hN a) :=
  (isSmoothForm_opens_iff (fun _ ↦ rfl)).mpr (contDiffOn_cechFormAmb hN a)

/-- Exact `congElem F₀ N`-invariance of `cechForm hN a` whenever `a` is `congElem F₀ N`-invariant
(`\label{thm:br-vcc-cech}`). -/
theorem mpullback_cechForm (hN : 1 ≤ N) {r : ℕ}
    {a : (Fin (r + 1) → VoronoiFace F₀ N) → ℝ}
    (ha : ∀ (γ : congElem F₀ N) (S : Fin (r + 1) → VoronoiFace F₀ N),
      a (fun i ↦ congProdIncl F₀ N γ • S i) = a S)
    (γ : congElem F₀ N) :
    TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) (cechForm hN a) =
      cechForm hN a := by
  classical
  let g := archEmbed F₀ N γ.1.1
  have hmf : ∀ (P : ArchPosCone F₀ N) (v : ArchHermSpace F₀ N),
      mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) (archConeAct g) P v =
        archHermAct g v := fun P v ↦
    mfderiv_openSubmanifold_apply (f := archConeAct g) (fun _ ↦ rfl) (archHermAct g).hasFDerivAt v
  have hpull_dψ : ∀ (S : VoronoiFace F₀ N) (P : ArchPosCone F₀ N),
      (poUDerivAmb hN (congProdIncl F₀ N γ • S) (archConeAct g P).1).compContinuousLinearMap
          (archHermAct g) =
        poUDerivAmb hN S P.1 := fun S P ↦ by
    ext v
    let v' : Fin 1 → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P := v
    have h1 := congrArg (fun η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ 1 ↦
      η P v') (mpullback_poUDeriv hN γ S)
    rw [TauCeti.mpullback_apply, poUDeriv_eq_amb, poUDeriv_eq_amb] at h1
    have harg : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct g) P (v' i)) = fun i ↦ archHermAct g (v i) := funext fun i ↦ hmf P (v i)
    change (poUDerivAmb hN (congProdIncl F₀ N γ • S) (archConeAct g P).1)
        (fun i ↦ archHermAct g (v i)) = poUDerivAmb hN S P.1 v
    rwa [← harg]
  ext P v
  rw [TauCeti.mpullback_apply]
  have harg : (fun i : Fin r ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (archConeAct g) P (v i)) = fun i ↦ archHermAct g (v i) := funext fun i ↦ hmf P (v i)
  change cechFormAmb hN a (archConeAct g P).1
      (fun i ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) (archConeAct g) P (v i)) =
    cechFormAmb hN a P.1 v
  rw [harg]
  change (cechFormAmb hN a (archConeAct g P).1).compContinuousLinearMap (archHermAct g) v =
    cechFormAmb hN a P.1 v
  obtain ⟨V, F, _, hPV, _, hvan, _, _⟩ := voronoiCover_locallyFinite_cone hN P
  obtain ⟨V', F', _, hPV', _, hvan', _, _⟩ := voronoiCover_locallyFinite_cone hN (archConeAct g P)
  let e : (Fin (r + 1) → VoronoiFace F₀ N) ≃ (Fin (r + 1) → VoronoiFace F₀ N) :=
    Equiv.piCongrRight fun _ ↦ MulAction.toPerm (congProdIncl F₀ N γ)
  let Ftot : Finset (VoronoiFace F₀ N) :=
    F ∪ F'.image (fun S ↦ (congProdIncl F₀ N γ)⁻¹ • S)
  have hR_tot : cechFormAmb hN a P.1 =
      ∑ S ∈ (Fintype.piFinset fun _ : Fin (r + 1) ↦ Ftot),
        (a S * voronoiPoUCone F₀ hN (S 0) P.1) •
          wedgeOneAlt r (fun i ↦ poUDerivAmb hN (S i.succ) P.1) :=
    cechFormAmb_eq_finset_sum hN a fun S hS ↦ by
      have hnotF : S ∉ F := fun h ↦ hS (Finset.mem_union_left _ h)
      exact ⟨(hvan _ hPV S hnotF).1, (hvan _ hPV S hnotF).2.1⟩
  have hL_tot : cechFormAmb hN a (archConeAct g P).1 =
      ∑ S ∈ (Fintype.piFinset fun _ : Fin (r + 1) ↦ Ftot.image (congProdIncl F₀ N γ • ·)),
        (a S * voronoiPoUCone F₀ hN (S 0) (archConeAct g P).1) •
          wedgeOneAlt r (fun i ↦ poUDerivAmb hN (S i.succ) (archConeAct g P).1) :=
    cechFormAmb_eq_finset_sum hN a fun S hS ↦ by
      have hnotF' : S ∉ F' := fun h ↦ hS <| Finset.mem_image.mpr
        ⟨(congProdIncl F₀ N γ)⁻¹ • S,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), smul_inv_smul _ S⟩
      exact ⟨(hvan' _ hPV' S hnotF').1, (hvan' _ hPV' S hnotF').2.1⟩
  have hcomp_sum : (cechFormAmb hN a (archConeAct g P).1).compContinuousLinearMap (archHermAct g) =
      cechFormAmb hN a P.1 := by
    rw [hL_tot, hR_tot, ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum]
    refine Finset.sum_bij (fun S _ ↦ e.symm S)
      (fun S hS ↦ by
        rw [Fintype.mem_piFinset] at hS ⊢
        intro i
        obtain ⟨T, hT, hTS⟩ := Finset.mem_image.mp (hS i)
        simpa [e, ← hTS] using hT)
      (fun S₁ _ S₂ _ h ↦ e.symm.injective h)
      (fun T hT ↦ ⟨e T, by
        rw [Fintype.mem_piFinset] at hT ⊢
        intro i; exact Finset.mem_image_of_mem _ (hT i), e.symm_apply_apply T⟩)
      fun S _ ↦ ?_
    let T := e.symm S
    have hST : S = fun i ↦ congProdIncl F₀ N γ • T i := (e.apply_symm_apply S).symm
    change ((a S * voronoiPoUCone F₀ hN (S 0) (archConeAct g P).1) •
        wedgeOneAlt r
          (fun i ↦ poUDerivAmb hN (S i.succ) (archConeAct g P).1)).compContinuousLinearMap
        (archHermAct g) =
      (a T * voronoiPoUCone F₀ hN (T 0) P.1) •
        wedgeOneAlt r (fun i ↦ poUDerivAmb hN (T i.succ) P.1)
    rw [hST, ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_smul,
      ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, ha γ T]
    dsimp only
    have hψ0 : voronoiPoUCone F₀ hN (congProdIncl F₀ N γ • T 0) (archConeAct g P).1 =
        voronoiPoUCone F₀ hN (T 0) P.1 := voronoiPoUCone_archEmbed hN γ (T 0) P.1
    rw [hψ0, wedgeOneAlt_compCLM]
    congr 2; funext i; exact hpull_dψ (T i.succ) P
  exact congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ ↦ α v) hcomp_sum

/-- **Čech–de Rham Cochain-Map Law**: `mextDeriv (cechForm hN a) = cechForm hN (cechDiff a)`
(`\label{thm:br-vcc-cech}`). -/
theorem mextDeriv_cechForm (hN : 1 ≤ N) {r : ℕ} (a : (Fin (r + 1) → VoronoiFace F₀ N) → ℝ) :
    mextDeriv (cechForm hN a) = cechForm hN (cechDiff a) := by
  ext P v
  let v0 : Fin (r + 1) → ArchHermSpace F₀ N := v
  obtain ⟨V, F, hV_open, hPV, _, hvan, hsum1, hsum0⟩ :=
    voronoiCover_locallyFinite_cone hN P
  let finR : Finset (Fin (r + 1) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
  let finR1 : Finset (Fin (r + 2) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
  let termR (S : Fin (r + 1) → VoronoiFace F₀ N) :
      RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r :=
    fun Q ↦ (a S * voronoiPoUCone F₀ hN (S 0) Q.1) •
      wedgeOneForms r (fun i ↦ poUDeriv hN (S i.succ)) Q
  have hd_loc : mextDeriv (cechForm hN a) P = mextDeriv (∑ S ∈ finR, termR S) P := by
    have h1 := mextDeriv_opens_eq_extDeriv (ω := cechForm hN a) (ω₀ := cechFormAmb hN a)
      (fun _ ↦ rfl) P
    have h2 := mextDeriv_opens_eq_extDeriv (ω := ∑ S ∈ finR, termR S)
      (ω₀ := fun x ↦ ∑ S ∈ finR, (a S * voronoiPoUCone F₀ hN (S 0) x) •
        wedgeOneAlt r (fun i ↦ poUDerivAmb hN (S i.succ) x))
      (fun Q ↦ by simp [Finset.sum_apply, termR, wedgeOneForms_apply, poUDeriv_eq_amb]; rfl) P
    rw [h1, h2]
    refine Filter.EventuallyEq.extDeriv_eq ?_
    filter_upwards [hV_open.mem_nhds hPV] with x hx
    exact cechFormAmb_eq_finset_sum hN a fun S hS ↦ ⟨(hvan x hx S hS).1, (hvan x hx S hS).2.1⟩
  have hterm_sm : ∀ S ∈ finR, IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (termR S) := fun S _ ↦ by
    refine (isSmoothForm_opens_iff
      (ω₀ := fun x ↦ (a S * voronoiPoUCone F₀ hN (S 0) x) •
        wedgeOneAlt r (fun i ↦ poUDerivAmb hN (S i.succ) x))
      (fun Q ↦ by simp [termR, wedgeOneForms_apply, poUDeriv_eq_amb]; rfl)).mpr ?_
    exact (contDiffOn_const.mul ((voronoiPoUCone_contDiffOn hN (S 0)).of_le (by norm_num))).smul
      (contDiffOn_wedgeOneAlt fun i ↦ contDiffOn_poUDerivAmb hN (S i.succ))
  have hd_term : ∀ S ∈ finR, mextDeriv (termR S) P v =
      a S * wedgeOneAlt (r + 1) (fun i ↦ poUDerivAmb hN (S i) P.1) v0 := fun S _ ↦ by
    have hf_md : MDifferentiableAt 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ℝ)
        (fun Q : ArchPosCone F₀ N ↦ a S * voronoiPoUCone F₀ hN (S 0) Q.1) P := by
      have hc := (contDiffOn_const (c := a S).mul (voronoiPoUCone_contDiffOn hN (S 0))).contDiffAt
        ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)
      exact (hc.differentiableAt (by norm_num)).mdifferentiableAt.comp P
        ((contMDiff_subtype_val (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero)
    have hw_sm : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1
        (wedgeOneForms r fun i : Fin r ↦ poUDeriv hN (S i.succ)) :=
      (isSmoothForm_opens_iff (ω₀ := fun x ↦ wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) x)
        (fun Q ↦ by simp [wedgeOneForms_apply, poUDeriv_eq_amb]; rfl)).mpr
        (contDiffOn_wedgeOneAlt fun i ↦ contDiffOn_poUDerivAmb hN (S i.succ))
    have hw_cl : mextDeriv (wedgeOneForms r fun i : Fin r ↦ poUDeriv hN (S i.succ)) = 0 :=
      mextDeriv_wedgeOneForms_eq_zero (fun i ↦ isSmoothForm_poUDeriv hN (S i.succ))
        (fun i ↦ mextDeriv_poUDeriv hN (S i.succ))
    rw [mextDeriv_fun_smul hf_md (hw_sm.contMDiff P |>.mdifferentiableAt one_ne_zero), hw_cl]
    have hzero : (0 : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (r + 1)) P v = 0 :=
      rfl
    rw [hzero, mul_zero, add_zero]
    have hdf : mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ArchHermSpace F₀ N)
        fun Q : ArchPosCone F₀ N ↦ a S * voronoiPoUCone F₀ hN (S 0) Q.1) P =
        a S • poUDerivAmb hN (S 0) P.1 := by
      have h1 := RoughForm.flatOneFormEquiv_mextDeriv_ofFunction
        (U := archPosConeOpens F₀ N) (fun x ↦ a S * voronoiPoUCone F₀ hN (S 0) x) P
      have hfd : fderiv ℝ (fun x ↦ a S * voronoiPoUCone F₀ hN (S 0) x) P.1 =
          a S • fderiv ℝ (voronoiPoUCone F₀ hN (S 0)) P.1 := by
        have hd := (((voronoiPoUCone_contDiffOn hN (S 0)).contDiffAt
          ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt (by norm_num)).hasFDerivAt
        exact (hd.const_mul (a S)).fderiv
      ext u
      let u0 : ArchHermSpace F₀ N := u 0
      have h2 : mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ArchHermSpace F₀ N)
            fun Q : ArchPosCone F₀ N ↦ a S * voronoiPoUCone F₀ hN (S 0) Q.1) P ![u0] =
          (a S • fderiv ℝ (voronoiPoUCone F₀ hN (S 0)) P.1) u0 :=
        (RoughForm.flatOneFormEquiv_apply _ P u0).symm.trans
          (congrArg (fun L : ArchHermSpace F₀ N →L[ℝ] ℝ ↦ L u0) (h1.trans hfd))
      have hu : (u : Fin 1 → ArchHermSpace F₀ N) = ![u0] := funext fun i ↦ by fin_cases i; rfl
      change mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ArchHermSpace F₀ N)
          fun Q : ArchPosCone F₀ N ↦ a S * voronoiPoUCone F₀ hN (S 0) Q.1) P
            (u : Fin 1 → ArchHermSpace F₀ N) =
        (a S • fderiv ℝ (voronoiPoUCone F₀ hN (S 0)) P.1) u0
      rw [hu]
      exact h2
    have hwedge : ((mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ArchHermSpace F₀ N)
        fun Q : ArchPosCone F₀ N ↦ a S * voronoiPoUCone F₀ hN (S 0) Q.1)).wedge
        (wedgeOneForms r fun i ↦ poUDeriv hN (S i.succ))) P
          (v ∘ Fin.cast (show 1 + r = r + 1 by omega)) =
        (a S • poUDerivAmb hN (S 0) P.1).wedge
          (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1)
          (v0 ∘ Fin.cast (show 1 + r = r + 1 by omega)) := by
      rw [RoughForm.wedge_apply, ContinuousAlternatingMap.wedge_def,
        ContinuousAlternatingMap.pairedWedge_apply]
      simp only [ContinuousLinearMap.mul_apply', hdf, wedgeOneForms_apply, poUDeriv_eq_amb]
      rfl
    rw [hwedge, ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    have hw_eq := wedge_left_wedgeOneAlt (poUDerivAmb hN (S 0) P.1)
      (fun i : Fin r ↦ poUDerivAmb hN (S i.succ) P.1) v0
    have hcons : Fin.cons (poUDerivAmb hN (S 0) P.1)
        (fun i : Fin r ↦ poUDerivAmb hN (S i.succ) P.1) =
        fun i : Fin (r + 1) ↦ poUDerivAmb hN (S i) P.1 :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcons] at hw_eq
    rw [hw_eq]
  rw [hd_loc, mextDeriv_sum termR finR hterm_sm, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]
  rw [Finset.sum_congr rfl fun S hS ↦ hd_term S hS]
  change ∑ S ∈ finR, a S * wedgeOneAlt (r + 1) (fun i ↦ poUDerivAmb hN (S i) P.1) v0 =
    cechFormAmb hN (cechDiff a) P.1 v0
  rw [cechFormAmb_eq_finset_sum hN (cechDiff a)
    fun S hS ↦ ⟨(hvan _ hPV S hS).1, (hvan _ hPV S hS).2.1⟩,
    ContinuousAlternatingMap.sum_apply]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, cechDiff, Finset.sum_mul]
  rw [Finset.sum_comm, Fin.sum_univ_succ]
  have htail_zero : ∀ j : Fin (r + 1),
      ∑ T ∈ finR1, (-1 : ℝ) ^ ((j : ℕ) + 1) * a (T ∘ j.succ.succAbove) *
        voronoiPoUCone F₀ hN (T 0) P.1 *
        wedgeOneAlt (r + 1) (fun i ↦ poUDerivAmb hN (T i.succ) P.1) v0 = 0 := fun j ↦ by
    let eJ : (Fin (r + 2) → VoronoiFace F₀ N) ≃
        (Fin (r + 1) → VoronoiFace F₀ N) × VoronoiFace F₀ N :=
      { toFun := fun T ↦ (T ∘ j.succ.succAbove, T j.succ)
        invFun := fun p ↦ j.succ.insertNth p.2 p.1
        left_inv := fun T ↦ by
          funext i
          refine Fin.succAboveCases j.succ (by simp) (fun k ↦ by simp) i
        right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp) (by simp) }
    have hbij : ∑ T ∈ finR1, (-1 : ℝ) ^ ((j : ℕ) + 1) * a (T ∘ j.succ.succAbove) *
          voronoiPoUCone F₀ hN (T 0) P.1 *
          wedgeOneAlt (r + 1) (fun i ↦ poUDerivAmb hN (T i.succ) P.1) v0 =
        ∑ S ∈ finR, ∑ X ∈ F, (-1 : ℝ) ^ ((j : ℕ) + 1) * a S *
          voronoiPoUCone F₀ hN (S 0) P.1 *
          wedgeOneAlt (r + 1)
            (fun i ↦ poUDerivAmb hN
              (Fin.insertNth (α := fun _ ↦ VoronoiFace F₀ N) j.succ X S i.succ) P.1) v0 := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun T _ ↦ eJ T)
        (fun T hT ↦ by
          rw [Fintype.mem_piFinset] at hT
          exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hT _, hT j.succ⟩)
        (fun T₁ _ T₂ _ h ↦ eJ.injective h)
        (fun p hp ↦ ⟨eJ.symm p, by
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          rw [Fintype.mem_piFinset] at h1 ⊢
          intro i
          refine Fin.succAboveCases j.succ ?_ (fun k ↦ ?_) i
          · simpa [eJ] using h2
          · simpa [eJ] using h1 k, eJ.apply_symm_apply p⟩)
        fun T _ ↦ by
          have h0 : (eJ T).1 0 = T 0 := by simp [eJ]
          have hins : j.succ.insertNth (eJ T).2 (eJ T).1 = T := eJ.left_inv T
          rw [h0, hins]; rfl
    rw [hbij]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [← Finset.mul_sum]
    have hsw : ∑ X ∈ F, wedgeOneAlt (r + 1)
        (fun i ↦ poUDerivAmb hN
          (Fin.insertNth (α := fun _ ↦ VoronoiFace F₀ N) j.succ X S i.succ) P.1) = 0 := by
      refine sum_wedgeOneAlt_eq_zero F j
        (fun X i ↦ poUDerivAmb hN
          (Fin.insertNth (α := fun _ ↦ VoronoiFace F₀ N) j.succ X S i.succ) P.1) ?_ ?_
      · intro i hi X Y
        have hne : i.succ ≠ j.succ := fun h ↦ hi (Fin.succ_injective _ h)
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
        rw [← hk, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      · simp_rw [Fin.insertNth_apply_same]
        exact hsum0 P.1 hPV
    have hv0 : ∑ X ∈ F, wedgeOneAlt (r + 1)
        (fun i ↦ poUDerivAmb hN
          (Fin.insertNth (α := fun _ ↦ VoronoiFace F₀ N) j.succ X S i.succ) P.1) v0 = 0 := by
      have := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (r + 1)]→L[ℝ] ℝ ↦ α v0) hsw
      simpa [ContinuousAlternatingMap.sum_apply] using this
    rw [hv0, mul_zero]
  simp only [Fin.val_succ]
  rw [Finset.sum_eq_zero (fun j _ ↦ htail_zero j), add_zero]
  let e0 : (Fin (r + 2) → VoronoiFace F₀ N) ≃
      (Fin (r + 1) → VoronoiFace F₀ N) × VoronoiFace F₀ N :=
    { toFun := fun T ↦ (fun i ↦ T i.succ, T 0)
      invFun := fun p ↦ Fin.cons p.2 p.1
      left_inv := fun T ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun p ↦ Prod.ext (funext fun _ ↦ rfl) rfl }
  have hbij0 : ∑ T ∈ finR1, (-1 : ℝ) ^ (0 : ℕ) * a (T ∘ (0 : Fin (r + 2)).succAbove) *
        voronoiPoUCone F₀ hN (T 0) P.1 *
        wedgeOneAlt (r + 1) (fun i ↦ poUDerivAmb hN (T i.succ) P.1) v0 =
      ∑ S ∈ finR, (∑ X ∈ F, voronoiPoUCone F₀ hN X P.1) *
        (a S * wedgeOneAlt (r + 1) (fun i ↦ poUDerivAmb hN (S i) P.1) v0) := by
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun T _ ↦ e0 T)
      (fun T hT ↦ by
        rw [Fintype.mem_piFinset] at hT
        exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hT _, hT 0⟩)
      (fun T₁ _ T₂ _ h ↦ e0.injective h)
      (fun p hp ↦ ⟨e0.symm p, by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        rw [Fintype.mem_piFinset] at h1 ⊢
        intro i; exact Fin.cases h2 (fun k ↦ h1 k) i, e0.apply_symm_apply p⟩)
      fun T _ ↦ by
        have hcomp0 : T ∘ (0 : Fin (r + 2)).succAbove = fun i ↦ T i.succ :=
          funext fun i ↦ by simp [Fin.succAbove_zero]
        simp only [e0, pow_zero, one_mul, Equiv.coe_fn_mk, hcomp0]; ring
  simp only [Fin.val_zero]
  rw [hbij0]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hsum1 P.1 hPV, one_mul]

end CechDeRham

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `cechForm`, `isSmoothForm_cechForm`, and
`mextDeriv_cechForm` (`\label{prop:br-vcc-ground}`). -/
theorem ground_voronoi_cech_complex :
    let hN : (1 : ℕ) ≤ 12 := by omega
    let a : (Fin 3 → VoronoiFace ℚ 12) → ℝ := fun _ ↦ 1
    IsSmoothForm 𝓘(ℝ, ArchHermSpace ℚ 12) 1 (cechForm hN a) ∧
      mextDeriv (cechForm hN a) = cechForm hN (cechDiff a) := by
  intro hN a
  exact ⟨isSmoothForm_cechForm hN a, mextDeriv_cechForm hN a⟩

end PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex

end
