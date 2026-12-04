/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.SphericalMinusculeHecke
public import PaperLib.NumberTheory.Automorphic.GindikinKarpelevichProduct.RootFactor
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.IwasawaHaarIntegral
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.TamagawaZetaOperators
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Basic
public import PaperLib.RepresentationTheory.SmoothAdmissible.HeckeAlgebra.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Unramified Principal Series, Spherical Hecke Eigenvalues, and Gindikin–Karpelevich Integral

Constructs `unramifiedPrincipalSeries F χ` on `GL_n(F)` (`F` nonarchimedean local), proves
`1`-dimensionality of `K₀`-invariants spanned by `sphericalSection F χ`, proves exact spherical
Hecke eigenvalue theorems (`satakeTransform`, `haarSatakeTransform`, `tamagawaZetaCoeff`), proves
the rank-1 Gindikin–Karpelevich integral on `{k, k+1}`, and gives a `ℚ_[2]` witness on `GL_2`
and `GL_3`. Uses standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* W. Casselman, *The unramified principal series of $\mathfrak{p}$-adic groups I. The spherical
  function*, Compos. Math. 40 (1980), 387–406.
* W. Casselman and J. Shalika, *The unramified principal series of $p$-adic groups II: The
  Whittaker function*, Compos. Math. 41 (1980), 207–231.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField MeasureTheory Matrix.GeneralLinearGroup
open TauCeti
open Multiplicative (toAdd ofAdd)
open scoped Pointwise ENNReal Topology HeckeCosetModule

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

/-! ### 1. Unramified Torus Characters and Normalized Parabolic Induction -/

section UnramifiedPrincipalSeries

/-- Unramified torus character `ν ↦ ∏ i, α i ^ toAdd ν i` for `α : Fin n → ℂˣ`. -/
noncomputable def unramifiedTorusChar {n : ℕ} (α : Fin n → ℂˣ) :
    Multiplicative (Fin n → ℤ) →* ℂˣ where
  toFun ν := ∏ i : Fin n, α i ^ toAdd ν i
  map_one' := by simp
  map_mul' _ _ := by simp only [toAdd_mul, Pi.add_apply, _root_.zpow_add, Finset.prod_mul_distrib]

/-- Definitional unfolding of `unramifiedTorusChar`. -/
theorem unramifiedTorusChar_def {n : ℕ} (α : Fin n → ℂˣ) (ν : Multiplicative (Fin n → ℤ)) :
    unramifiedTorusChar α ν = ∏ i : Fin n, α i ^ toAdd ν i := by
  dsimp only [unramifiedTorusChar]; rfl

/-- Complex evaluation of `unramifiedTorusChar`. -/
@[simp]
theorem unramifiedTorusChar_apply {n : ℕ} (α : Fin n → ℂˣ) (ν : Multiplicative (Fin n → ℤ)) :
    (unramifiedTorusChar α ν : ℂ) = ∏ i : Fin n, (α i : ℂ) ^ toAdd ν i := by
  rw [unramifiedTorusChar_def, Units.coe_prod]
  exact Finset.prod_congr rfl fun i _ ↦ Units.val_zpow_eq_zpow_val _ _

/-- Evaluation of `unramifiedTorusChar` on a single coordinate coweight. -/
@[simp]
theorem unramifiedTorusChar_ofAdd_single {n : ℕ} (α : Fin n → ℂˣ) (i : Fin n) (k : ℤ) :
    unramifiedTorusChar α (ofAdd (Pi.single i k)) = α i ^ k := by
  rw [unramifiedTorusChar_def, toAdd_ofAdd]
  exact (Finset.prod_eq_single i (fun _ _ hj ↦ by rw [Pi.single_eq_of_ne hj, zpow_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (by rw [Pi.single_eq_same])

/-- One-dimensional complex representation of `Multiplicative (Fin n → ℤ)` induced by `χ`. -/
def unramifiedTorusRep {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    Representation ℂ (Multiplicative (Fin n → ℤ)) ℂ where
  toFun ν := LinearMap.mulLeft ℂ (χ ν : ℂ)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- Definitional unfolding of `unramifiedTorusRep`. -/
theorem unramifiedTorusRep_def {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (ν : Multiplicative (Fin n → ℤ)) :
    unramifiedTorusRep χ ν = LinearMap.mulLeft ℂ (χ ν : ℂ) := by
  dsimp only [unramifiedTorusRep]; rfl

/-- Pointwise evaluation of `unramifiedTorusRep`. -/
@[simp]
theorem unramifiedTorusRep_apply {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (ν : Multiplicative (Fin n → ℤ)) (w : ℂ) :
    unramifiedTorusRep χ ν w = (χ ν : ℂ) * w := by dsimp only [unramifiedTorusRep]; rfl

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Carrier space of `Ind_{B, δ^{1/2}}^{sm}(χ)` on `GL_n(F)`. -/
abbrev unramifiedPrincipalSeriesCarrier {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) : Type _ :=
  Representation.smoothParabolicIndSubmodule (upperTriangularGroup (Fin n) F) (coweightHom F n)
    (modularHalfChar F n) (unramifiedTorusRep χ)

/-- Normalized smooth unramified principal series representation of `GL_n(F)`. -/
noncomputable def unramifiedPrincipalSeries {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    Representation ℂ (GL (Fin n) F) (unramifiedPrincipalSeriesCarrier F χ) :=
  Representation.smoothParabolicInd (upperTriangularGroup (Fin n) F) (coweightHom F n)
    (modularHalfChar F n) (unramifiedTorusRep χ)

/-- Definitional unfolding of `unramifiedPrincipalSeries`. -/
theorem unramifiedPrincipalSeries_def {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    unramifiedPrincipalSeries F χ = Representation.smoothParabolicInd
      (upperTriangularGroup (Fin n) F) (coweightHom F n)
      (modularHalfChar F n) (unramifiedTorusRep χ) := by dsimp only [unramifiedPrincipalSeries]

/-- Pointwise right-translation formula for `unramifiedPrincipalSeries`. -/
@[simp]
theorem coe_unramifiedPrincipalSeries_apply {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (g₀ : GL (Fin n) F) (f : unramifiedPrincipalSeriesCarrier F χ) (g : GL (Fin n) F) :
    (unramifiedPrincipalSeries F χ g₀ f : GL (Fin n) F → ℂ) g =
      (f : GL (Fin n) F → ℂ) (g * g₀) := by dsimp only [unramifiedPrincipalSeries]; rfl

/-- Every normalized unramified principal series representation is smooth. -/
theorem isSmooth_unramifiedPrincipalSeries {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    (unramifiedPrincipalSeries F χ).IsSmooth := by
  rw [unramifiedPrincipalSeries_def]; exact Representation.isSmooth_smoothParabolicInd _ _ _ _

/-- Left Borel transformation law for vectors in `unramifiedPrincipalSeriesCarrier F χ`. -/
theorem unramifiedPrincipalSeries_parabolic_left {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (f : unramifiedPrincipalSeriesCarrier F χ) (b : upperTriangularGroup (Fin n) F)
    (g : GL (Fin n) F) :
    (f : GL (Fin n) F → ℂ) ((b : GL (Fin n) F) * g) =
      (modularHalfChar F n (coweightHom F n b) : ℂ) * (χ (coweightHom F n b) : ℂ) *
        (f : GL (Fin n) F → ℂ) g := by
  rw [(Representation.mem_smoothParabolicIndSubmodule_iff.mp f.2).1 b g, Units.smul_def,
    smul_eq_mul, unramifiedTorusRep_apply, mul_assoc]

end UnramifiedPrincipalSeries

/-! ### 2. Normalized Spherical Vector and `1`-Dimensionality of `K₀`-Invariants -/

section SphericalVector

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Normalized spherical section function `g ↦ δ^{1/2}(ν_g) χ(ν_g)` via `iwasawaWeight`. -/
noncomputable def sphericalSectionFun {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (g : GL (Fin n) F) : ℂ :=
  let ν := HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
    (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩)
  (modularHalfChar F n ν : ℂ) * (χ ν : ℂ)

/-- Definitional unfolding of `sphericalSectionFun`. -/
theorem sphericalSectionFun_def {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) (g : GL (Fin n) F) :
    sphericalSectionFun F χ g =
      let ν := HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
        (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩)
      (modularHalfChar F n ν : ℂ) * (χ ν : ℂ) := by dsimp only [sphericalSectionFun]

variable {F}

/-- Normalization `sphericalSectionFun F χ 1 = 1`. -/
@[simp]
theorem sphericalSectionFun_one {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    sphericalSectionFun F χ 1 = 1 := by
  rw [sphericalSectionFun_def, show HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F])
      ⟨1, Submonoid.mem_top 1⟩ = 1 from HeckeCoset.one_bot_def.symm,
    HeckeCosetModule.iwasawaWeight_one (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n)]; simp

/-- Right `K₀`-invariance of `sphericalSectionFun F χ`. -/
theorem sphericalSectionFun_mul_integral {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (g : GL (Fin n) F) {k : GL (Fin n) F} (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) :
    sphericalSectionFun F χ (g * k) = sphericalSectionFun F χ g := by
  simp only [sphericalSectionFun_def]
  rw [show HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g * k, Submonoid.mem_top _⟩ =
      HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩ from
    HeckeCoset.mk_bot_eq_mk_bot.mpr <|
      (show (g * k)⁻¹ * g = k⁻¹ by group) ▸ (integralSubgroup (Fin n) 𝒪[F]).inv_mem hk]

/-- Left Borel transformation law for `sphericalSectionFun F χ`. -/
theorem sphericalSectionFun_borel_mul {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (b : upperTriangularGroup (Fin n) F) (g : GL (Fin n) F) :
    sphericalSectionFun F χ ((b : GL (Fin n) F) * g) =
      (modularHalfChar F n (coweightHom F n b) : ℂ) * (χ (coweightHom F n b) : ℂ) *
        sphericalSectionFun F χ g := by
  simp only [sphericalSectionFun_def]
  rw [HeckeCosetModule.iwasawaWeight_mk_left_mul (exists_iwasawa_upper F n)
    (integralSubgroup_le_ker_coweightHom (F := F) n) b g, map_mul, map_mul,
    Units.val_mul, Units.val_mul]; ring

/-- Evaluation of `sphericalSectionFun F χ` on `cartanDiag π ν`. -/
theorem sphericalSectionFun_cartanDiag {n : ℕ} {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) (ν : Multiplicative (Fin n → ℤ)) :
    sphericalSectionFun F χ (cartanDiag π ν) = (modularHalfChar F n ν : ℂ) * (χ ν : ℂ) := by
  let d : upperTriangularGroup (Fin n) F := UpperTriangularGroup.diagonalHom fun i ↦ π ^ toAdd ν i
  have hcw : coweightHom F n d = ν := toAdd.injective <| funext fun i ↦ by
    rw [coweightHom_apply, UpperTriangularGroup.diag_diagonalHom, map_zpow, toAdd_zpow,
      (isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one]
  rw [← coe_diagonalHom_coweight π ν, ← mul_one (d : GL (Fin n) F),
    sphericalSectionFun_borel_mul, hcw, sphericalSectionFun_one, mul_one]

/-- Membership of `sphericalSectionFun F χ` in the smooth parabolic induction submodule. -/
theorem sphericalSectionFun_mem_carrier {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    sphericalSectionFun F χ ∈ Representation.smoothParabolicIndSubmodule
      (upperTriangularGroup (Fin n) F) (coweightHom F n)
      (modularHalfChar F n) (unramifiedTorusRep χ) := by
  rw [Representation.mem_smoothParabolicIndSubmodule_iff]
  refine ⟨fun b g ↦ ?_, integralOpenSubgroup F n, fun x hx g ↦
    sphericalSectionFun_mul_integral χ g ((mem_integralOpenSubgroup_iff (F := F) n x).mp hx)⟩
  rw [sphericalSectionFun_borel_mul, Units.smul_def, smul_eq_mul, unramifiedTorusRep_apply,
    mul_assoc]

variable (F) in
/-- Normalized spherical vector `f_0 ∈ Ind_{B, δ^{1/2}}^{sm}(χ)^{K₀}` with `f_0(1) = 1`. -/
noncomputable def sphericalSection {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    Representation.invariants ((unramifiedPrincipalSeries F χ).comp
      (integralSubgroup (Fin n) 𝒪[F]).subtype) :=
  ⟨⟨sphericalSectionFun F χ, sphericalSectionFun_mem_carrier χ⟩, fun k ↦ Subtype.ext <|
    funext fun g ↦ by
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, coe_unramifiedPrincipalSeries_apply]
      exact sphericalSectionFun_mul_integral χ g k.2⟩

/-- Function-level unfolding of `sphericalSection F χ`. -/
theorem coe_sphericalSection {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    ((sphericalSection F χ : unramifiedPrincipalSeriesCarrier F χ) : GL (Fin n) F → ℂ) =
      sphericalSectionFun F χ := by dsimp only [sphericalSection]

/-- Pointwise evaluation of `sphericalSection F χ`. -/
@[simp]
theorem coe_sphericalSection_apply {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (g : GL (Fin n) F) :
    (sphericalSection F χ).1.1 g = sphericalSectionFun F χ g := by dsimp only [sphericalSection]

variable (F) in
/-- The normalized spherical vector `sphericalSection F χ` is nonzero. -/
theorem sphericalSection_ne_zero {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    sphericalSection F χ ≠ 0 := fun h0 ↦ by
  simpa using congrFun (congrArg (fun v : Representation.invariants
    ((unramifiedPrincipalSeries F χ).comp (integralSubgroup (Fin n) 𝒪[F]).subtype) ↦
      v.1.1) h0) 1

/-- Every `K₀`-invariant vector in `unramifiedPrincipalSeries F χ` equals `(v.1.1 1) • f_0`. -/
theorem eq_eval_one_smul_sphericalSection {n : ℕ} {χ : Multiplicative (Fin n → ℤ) →* ℂˣ}
    (v : Representation.invariants ((unramifiedPrincipalSeries F χ).comp
      (integralSubgroup (Fin n) 𝒪[F]).subtype)) : v = (v.1.1 1) • sphericalSection F χ := by
  apply Subtype.ext; apply Subtype.ext; ext g
  obtain ⟨b, hb, k, hk, rfl⟩ := exists_iwasawa_upper F n g
  have hv_k : v.1.1 (b * k) = v.1.1 b := by
    simpa [coe_unramifiedPrincipalSeries_apply] using congrFun (congrArg
      (fun w : unramifiedPrincipalSeriesCarrier F χ ↦ w.1) (v.2 ⟨k, hk⟩)) b
  change v.1.1 (b * k) = v.1.1 1 * sphericalSectionFun F χ (b * k)
  rw [hv_k, sphericalSectionFun_mul_integral χ b hk, ← mul_one b,
    show (b : GL (Fin n) F) * 1 = ((⟨b, hb⟩ : upperTriangularGroup (Fin n) F) : GL (Fin n) F) * 1
      from rfl, unramifiedPrincipalSeries_parabolic_left, sphericalSectionFun_borel_mul,
    sphericalSectionFun_one, mul_one]; ring

variable (F) in
/-- The space of `K₀`-invariants of `unramifiedPrincipalSeries F χ` is nontrivial. -/
theorem nontrivial_invariants_unramifiedPrincipalSeries {n : ℕ}
    (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    Nontrivial (Representation.invariants ((unramifiedPrincipalSeries F χ).comp
      (integralSubgroup (Fin n) 𝒪[F]).subtype)) :=
  ⟨⟨sphericalSection F χ, 0, sphericalSection_ne_zero F χ⟩⟩

variable (F) in
/-- **Multiplicity one**: `K₀`-invariants of `unramifiedPrincipalSeries F χ` have dimension `1`. -/
theorem finrank_invariants_unramifiedPrincipalSeries {n : ℕ}
    (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    Module.finrank ℂ (Representation.invariants ((unramifiedPrincipalSeries F χ).comp
      (integralSubgroup (Fin n) 𝒪[F]).subtype)) = 1 :=
  (finrank_eq_one_iff_of_ne_zero' (sphericalSection F χ) (sphericalSection_ne_zero F χ)).mpr
    fun v ↦ ⟨v.1.1 1, (eq_eval_one_smul_sphericalSection v).symm⟩

end SphericalVector

/-! ### 3. Exact Spherical Hecke Eigenvalue Theorems -/

section SphericalHeckeEigenvalue

/-- Evaluation `ℂ`-algebra homomorphism `ℂ[Multiplicative (Fin n → ℤ)] →ₐ[ℂ] ℂ` attached to `χ`. -/
noncomputable def unramifiedSatakeEval {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ)) →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin n → ℤ)) ((Units.coeHom ℂ).comp χ)

/-- Definitional unfolding of `unramifiedSatakeEval`. -/
theorem unramifiedSatakeEval_def {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) :
    unramifiedSatakeEval χ =
      MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin n → ℤ)) ((Units.coeHom ℂ).comp χ) := by
  dsimp only [unramifiedSatakeEval]

/-- Evaluation of `unramifiedSatakeEval` on a basis monomial. -/
@[simp]
theorem unramifiedSatakeEval_single {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (ν : Multiplicative (Fin n → ℤ)) (c : ℂ) :
    unramifiedSatakeEval χ (MonoidAlgebra.single ν c) = c * (χ ν : ℂ) := by
  rw [unramifiedSatakeEval_def, MonoidAlgebra.lift_single, smul_eq_mul]; rfl

/-- On `W`-invariants, `unramifiedSatakeEval χ` equals `HeckeCosetModule.wOrbitAlgHom ℂ χ`. -/
theorem unramifiedSatakeEval_wInvariantSubalgebra {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (p : HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
      (Multiplicative (Fin n → ℤ))) :
    unramifiedSatakeEval χ (p : MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) =
      HeckeCosetModule.wOrbitAlgHom ℂ (W := Equiv.Perm (Fin n)) χ p := by
  rw [unramifiedSatakeEval_def, HeckeCosetModule.wOrbitAlgHom_apply]

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **Spherical Hecke eigenvalue theorem**: `h • f_0 = unramifiedSatakeEval χ (S(h)) • f_0`. -/
theorem unramifiedPrincipalSeries_hecke_eigenvalue {n : ℕ} (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (h : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ) :
    h • sphericalSection F χ =
      (unramifiedSatakeEval χ (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n) h)) •
          sphericalSection F χ := by
  rw [eq_eval_one_smul_sphericalSection (h • sphericalSection F χ)]
  refine congrArg (· • sphericalSection F χ) ?_
  induction h using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd h₁ h₂ ih₁ ih₂ => rw [add_smul, map_add, map_add]; exact congrArg₂ (· + ·) ih₁ ih₂
  | hsingle D a =>
    classical
    let K₀ := integralSubgroup (Fin n) 𝒪[F]
    have horb := HeckeCosetModule.satakeTransform_single_smulOrbit (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n) D.rep a
    rw [HeckeCoset.mk_rep D] at horb; rw [horb, map_smul, map_sum, smul_eq_mul]
    have hmk1 : HeckeCoset.mk ⊥ K₀ ((1 : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ K₀).rep) =
        HeckeCoset.mk ⊥ K₀ ⟨1, Submonoid.mem_top 1⟩ :=
      (HeckeCoset.mk_rep _).trans HeckeCoset.one_bot_def
    have heval := congrFun (congrArg (fun w : unramifiedPrincipalSeriesCarrier F χ ↦ w.1)
      (Representation.coe_hecke_single_smul_invariants
        (ρ := unramifiedPrincipalSeries F χ) D a (sphericalSection F χ))) 1
    rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum, Finset.sum_apply,
      HeckeCoset.smulOrbit_congr D.rep hmk1] at heval
    change _ = a * ∑ q ∈ HeckeCoset.smulOrbit K₀ D.rep 1, _
    rw [show ((HeckeCosetModule.single ℂ D a • sphericalSection F χ : Representation.invariants
        ((unramifiedPrincipalSeries F χ).comp K₀.subtype)) :
        unramifiedPrincipalSeriesCarrier F χ).1 1 = _ from rfl, heval]
    refine congrArg (a * ·) (Finset.sum_congr rfl fun q _ ↦ ?_)
    rw [coe_unramifiedPrincipalSeries_apply, coe_sphericalSection_apply, one_mul,
      unramifiedSatakeEval_single, sphericalSectionFun_def, HeckeCoset.mk_rep q]

/-- **Haar-convolution Hecke eigenvalue theorem** via `haarSatakeTransform`. -/
theorem unramifiedPrincipalSeries_haarSatake_eigenvalue {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (f : SphericalHeckeConv F n) :
    (sphericalHeckeConvAlgEquiv F n).symm f • sphericalSection F χ =
      (unramifiedSatakeEval χ (haarSatakeTransform hπ f)) • sphericalSection F χ := by
  rw [unramifiedPrincipalSeries_hecke_eigenvalue, haarSatakeTransform_eq_satakeTransform hπ f]

/-- **Tamagawa zeta eigenvalue theorem**: `T_d • f_0 = λ_d(α) • f_0`. -/
theorem unramifiedPrincipalSeries_integralDetHecke_eigenvalue (n : ℕ) (π : Fˣ)
    (α : Fin n → ℂˣ) (d : ℕ) :
    integralDetHecke F n ℂ π d • sphericalSection F (unramifiedTorusChar α) =
      tamagawaZetaCoeff F n π α d • sphericalSection F (unramifiedTorusChar α) := by
  rw [unramifiedPrincipalSeries_hecke_eigenvalue, tamagawaZetaCoeff_def, unramifiedSatakeEval_def]
  congr 2; ext ν; simp [unramifiedTorusChar_apply]

end SphericalHeckeEigenvalue

/-! ### 4. Rank-1 Gindikin–Karpelevich Intertwining Integral on `{k, k+1}` -/

section GindikinKarpelevichIntegral

/-- Simple coroot `α_k^∨ = e_k - e_{k+1}` in `Multiplicative (Fin n → ℤ)`. -/
def simpleCoroot (n : ℕ) (k : Fin n) (hk : k.1 + 1 < n) : Multiplicative (Fin n → ℤ) :=
  ofAdd (Pi.single k (1 : ℤ) - Pi.single (⟨k.1 + 1, hk⟩ : Fin n) (1 : ℤ))

/-- Definitional unfolding of `simpleCoroot`. -/
theorem simpleCoroot_def (n : ℕ) (k : Fin n) (hk : k.1 + 1 < n) :
    simpleCoroot n k hk =
      ofAdd (Pi.single k (1 : ℤ) - Pi.single (⟨k.1 + 1, hk⟩ : Fin n) (1 : ℤ)) := by
  dsimp only [simpleCoroot]

/-- Coordinate values of `simpleCoroot n k hk`. -/
theorem toAdd_simpleCoroot_apply (n : ℕ) (k : Fin n) (hk : k.1 + 1 < n) (i : Fin n) :
    toAdd (simpleCoroot n k hk) i =
      (Pi.single k (1 : ℤ) : Fin n → ℤ) i -
        (Pi.single (⟨k.1 + 1, hk⟩ : Fin n) (1 : ℤ) : Fin n → ℤ) i := by
  dsimp only [simpleCoroot]; rfl

/-- Pairing of `2ρ` with a simple coroot equals `2`. -/
@[simp]
theorem twoRhoPairing_simpleCoroot (n : ℕ) (k : Fin n) (hk : k.1 + 1 < n) :
    twoRhoPairing (simpleCoroot n k hk) = 2 := by
  let k' : Fin n := ⟨k.1 + 1, hk⟩
  have h1 (a : Fin n) : (∑ i : Fin n, twoRho n i * (Pi.single a (1 : ℤ) : Fin n → ℤ) i) =
      twoRho n a := (Finset.sum_eq_single a (fun _ _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero])
    (fun ha ↦ absurd (Finset.mem_univ a) ha)).trans (by rw [Pi.single_eq_same, mul_one])
  rw [twoRhoPairing_def]; simp_rw [toAdd_simpleCoroot_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h1 k, h1 k', twoRho_def, twoRho_def]
  change (n : ℤ) - 1 - 2 * (k.1 : ℤ) - ((n : ℤ) - 1 - 2 * ((k.1 + 1 : ℕ) : ℤ)) = 2
  push_cast; ring

/-- Simple Weyl reflection matrix `s_k` swapping coordinates `k` and `k+1` in `GL_n(F)`. -/
noncomputable def simpleWeylGL {F : Type*} [Field F] {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n) :
    GL (Fin n) F := TauCeti.permutationGL (Equiv.swap k ⟨k.1 + 1, hk⟩)

/-- Definitional unfolding of `simpleWeylGL`. -/
theorem simpleWeylGL_def {F : Type*} [Field F] {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n) :
    simpleWeylGL (F := F) hk = TauCeti.permutationGL (Equiv.swap k ⟨k.1 + 1, hk⟩) := by
  dsimp only [simpleWeylGL]

/-- Embedding of `N_2(F)` into `GL_n(F)` as the simple root subgroup at `(k, k+1)`. -/
noncomputable def simpleRootUnipotent {F : Type*} [Field F] {n : ℕ} {k : Fin n}
    (hk : k.1 + 1 < n) (u₂ : upperUnitriangularGroup (Fin 2) F) : GL (Fin n) F :=
  (upperTransvectionUnit (show k < ⟨k.1 + 1, hk⟩ from Nat.lt_succ_self k.1)
    (((u₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) : GL (Fin n) F)

/-- Definitional unfolding of `simpleRootUnipotent`. -/
theorem simpleRootUnipotent_def {F : Type*} [Field F] {n : ℕ} {k : Fin n}
    (hk : k.1 + 1 < n) (u₂ : upperUnitriangularGroup (Fin 2) F) :
    simpleRootUnipotent hk u₂ =
      (upperTransvectionUnit (show k < ⟨k.1 + 1, hk⟩ from Nat.lt_succ_self k.1)
        (((u₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) : GL (Fin n) F) := by
  dsimp only [simpleRootUnipotent]

private lemma coe_simpleWeylGL_mul {F : Type*} [Field F] {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n)
    (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (((simpleWeylGL hk : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * A) i j =
      A (Equiv.swap k ⟨k.1 + 1, hk⟩ i) j := by
  let σ := Equiv.swap k ⟨k.1 + 1, hk⟩
  rw [simpleWeylGL_def, TauCeti.permutationGL_coe, Equiv.swap_inv, Matrix.mul_apply,
    Finset.sum_eq_single (σ i) (fun l _ hl ↦ by
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq]
      split_ifs with h <;> [exact absurd h.symm hl; exact zero_mul _])
      (fun h ↦ absurd (Finset.mem_univ (σ i)) h)]
  simp [σ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma upperTransvectionUnit_entry_same {F : Type*} [Field F] {n : ℕ} {i j : Fin n}
    (hij : i < j) (c : F) :
    ((upperTransvectionUnit hij c : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = c := by
  rw [coe_upperTransvectionUnit, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne hij.ne, Matrix.single_apply_same, zero_add]

private lemma upperTransvectionUnit_zero_eq_one {F : Type*} [Field F] {n : ℕ} {i j : Fin n}
    (hij : i < j) : upperTransvectionUnit hij (0 : F) = 1 := by
  apply UpperUnitriangularGroup.ext; intro _ _ _
  rw [coe_upperTransvectionUnit, Matrix.transvection_zero, Subgroup.coe_one, Units.val_one]

private lemma transvection_iwasawa_entry {F : Type*} [Field F] {n : ℕ} {k k' : Fin n}
    (hne : k ≠ k') {x : F} (hx0 : x ≠ 0) (i j : Fin n) :
    Matrix.transvection k k' x (Equiv.swap k k' i) j =
      (Matrix.diagonal (fun r ↦ if r = k then -x⁻¹ else if r = k' then x else 1) *
        (Matrix.transvection k k' (-x) * Matrix.transvection k' k x⁻¹)) i j := by
  have hmul : Matrix.transvection k k' (-x) * Matrix.transvection k' k x⁻¹ =
      1 + Matrix.single k k' (-x) + Matrix.single k' k x⁻¹ + Matrix.single k k (-1) := by
    simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.single_mul_single_same, neg_mul, mul_inv_cancel₀ hx0, add_assoc]
  rw [Matrix.diagonal_mul, hmul, Matrix.transvection]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hik : i = k
  · rw [hik, Equiv.swap_apply_left]; by_cases hjk : j = k
    · rw [hjk]; simp [hne, hne.symm]
    · by_cases hjk' : j = k' <;> [rw [hjk']; skip] <;>
        [simp [hne, hne.symm, hx0]; simp [hne, Ne.symm hjk, Ne.symm hjk']]
  · by_cases hik' : i = k'
    · rw [hik', Equiv.swap_apply_right]; by_cases hjk : j = k
      · rw [hjk]; simp [hne, hne.symm, hx0]
      · by_cases hjk' : j = k' <;> [rw [hjk']; skip] <;>
          [simp [hne, hne.symm]; simp [hne.symm, Ne.symm hjk, Ne.symm hjk']]
    · rw [Equiv.swap_apply_of_ne_of_ne hik hik']; by_cases hij : i = j
      · rw [hij]; simp [hij ▸ hik, hij ▸ hik', hij ▸ Ne.symm hik, hij ▸ Ne.symm hik']
      · simp [hik, hik', hij, Ne.symm hik, Ne.symm hik']

/-- Explicit `2 × 2` Iwasawa factorization for `s_k · (I + x E_{k, k+1})` when `x ∉ 𝒪[F]`. -/
theorem simpleWeylGL_mul_upperTransvectionUnit_iwasawa {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {k : Fin n}
    (hk : k.1 + 1 < n) {x : F} (hx : x ∉ 𝒪[F]) :
    ∃ (b : upperTriangularGroup (Fin n) F) (k₀ : GL (Fin n) F),
      k₀ ∈ integralSubgroup (Fin n) 𝒪[F] ∧
        coweightHom F n b = (simpleCoroot n k hk) ^
          (-toAdd (normalizedValuation F (Units.mk0 x fun h ↦ hx (h ▸ zero_mem _)))) ∧
        simpleWeylGL hk * (upperTransvectionUnit
          (show k < ⟨k.1 + 1, hk⟩ from Nat.lt_succ_self k.1) x : GL (Fin n) F) =
          (b : GL (Fin n) F) * k₀ := by
  let k' : Fin n := ⟨k.1 + 1, hk⟩; have hlt : k < k' := Nat.lt_succ_self k.1
  have hne : k ≠ k' := hlt.ne; have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ zero_mem _)
  let xᵤ : Fˣ := Units.mk0 x hx0
  let d : Fin n → Fˣ := fun i ↦ if i = k then -xᵤ⁻¹ else if i = k' then xᵤ else 1
  let d_tri := UpperTriangularGroup.diagonalHom d
  let u_tri : upperTriangularGroup (Fin n) F := ⟨upperTransvectionUnit hlt (-x),
    UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
      (upperTransvectionUnit hlt (-x)).2⟩
  let b := d_tri * u_tri
  let k₀ : GL (Fin n) F := ⟨Matrix.transvection k' k x⁻¹, Matrix.transvection k' k (-x⁻¹),
    by rw [Matrix.transvection_mul_transvection_same _ _ hne.symm, add_neg_cancel,
      Matrix.transvection_zero],
    by rw [Matrix.transvection_mul_transvection_same _ _ hne.symm, neg_add_cancel,
      Matrix.transvection_zero]⟩
  have hxinv_mem : x⁻¹ ∈ 𝒪[F] := by
    have hlt0 : toAdd (normalizedValuation F xᵤ) < 0 := by
      by_contra hge; rw [not_lt] at hge
      exact hx ((TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg xᵤ).mpr hge)
    rw [show x⁻¹ = (xᵤ⁻¹ : Fˣ).val from rfl,
      TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, toAdd_inv]; omega
  have hk₀_mem : k₀ ∈ integralSubgroup (Fin n) 𝒪[F] := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> simp only [k₀, Matrix.transvection, Matrix.add_apply]
    · exact add_mem (mem_integralMatrixSubring_iff.mp (integralMatrixSubring F n).one_mem i j)
        (by rw [Matrix.single_apply]; split_ifs <;> [exact hxinv_mem; exact zero_mem _])
    · exact add_mem (mem_integralMatrixSubring_iff.mp (integralMatrixSubring F n).one_mem i j)
        (by rw [Matrix.single_apply]; split_ifs <;> [exact neg_mem hxinv_mem; exact zero_mem _])
  have hcw : coweightHom F n b = (simpleCoroot n k hk) ^ (-toAdd (normalizedValuation F xᵤ)) := by
    apply toAdd.injective; ext i
    have hu_diag : UpperTriangularGroup.diag u_tri = 1 :=
      UpperTriangularGroup.diag_eq_one_iff.mpr (upperTransvectionUnit hlt (-x)).2
    rw [show b = d_tri * u_tri from rfl, map_mul, toAdd_mul, Pi.add_apply,
      coweightHom_apply u_tri i, hu_diag, Pi.one_apply, map_one, toAdd_one, add_zero,
      coweightHom_apply d_tri i, UpperTriangularGroup.diag_diagonalHom, toAdd_zpow, Pi.smul_apply,
      smul_eq_mul, toAdd_simpleCoroot_apply, show (⟨k.1 + 1, hk⟩ : Fin n) = k' from rfl]
    by_cases hik : i = k
    · rw [hik, Pi.single_eq_same, Pi.single_eq_of_ne hne]
      simp only [d, ↓reduceIte, TauCeti.normalizedValuation_neg, map_inv, toAdd_inv]; ring
    · by_cases hik' : i = k'
      · rw [hik', Pi.single_eq_of_ne hne.symm, Pi.single_eq_same]
        simp only [d, hne.symm, ↓reduceIte]; ring
      · rw [Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hik']
        simp only [d, hik, hik', ↓reduceIte, map_one, toAdd_one]; ring
  refine ⟨b, k₀, hk₀_mem, hcw, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  rw [Units.val_mul, coe_simpleWeylGL_mul hk, coe_upperTransvectionUnit, Units.val_mul,
    show (b : GL (Fin n) F) = (d_tri : GL (Fin n) F) * (u_tri : GL (Fin n) F) from
      Subgroup.coe_mul _ d_tri u_tri, Units.val_mul, UpperTriangularGroup.coe_diagonalHom d,
    show (u_tri : GL (Fin n) F) = (upperTransvectionUnit hlt (-x) : GL (Fin n) F) from rfl,
    coe_upperTransvectionUnit, mul_assoc]
  change (Matrix.transvection k k' x) (Equiv.swap k k' i) j =
    ((TauCeti.diagGL d : Matrix (Fin n) (Fin n) F) *
      (Matrix.transvection k k' (-x) * Matrix.transvection k' k x⁻¹)) i j
  rw [TauCeti.diagGL_coe]; exact (transvection_iwasawa_entry hne hx0 i j).trans <| congrArg
    (fun f : Fin n → F ↦ (Matrix.diagonal f * (Matrix.transvection k k' (-x) *
      Matrix.transvection k' k x⁻¹)) i j) (funext fun r ↦ by dsimp only [d, xᵤ]; split_ifs <;> simp)

private lemma modularHalfChar_simpleCoroot {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (k : Fin n) (hk : k.1 + 1 < n) :
    (modularHalfChar F n (simpleCoroot n k hk) : ℂ) = (Nat.card 𝓀[F] : ℂ)⁻¹ := by
  have hsq : (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (2 : ℕ) = (Nat.card 𝓀[F] : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [modularHalfChar_apply, ← twoRhoPairing_eq_sum_lt, twoRhoPairing_simpleCoroot,
    _root_.zpow_neg, zpow_two, ← sq, hsq]

section RankOneUnipotentEval
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Right `K₀`-invariance of the integrand `u₂ ↦ sphericalSectionFun F χ (w * u₂)`. -/
theorem sphericalSectionFun_simpleWeyl_mul_integral {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n)
    (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) (u₂ : upperUnitriangularGroup (Fin 2) F)
    {k₀ : GL (Fin n) F} (hk₀ : k₀ ∈ integralSubgroup (Fin n) 𝒪[F]) :
    sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂ * k₀) =
      sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂) :=
  sphericalSectionFun_mul_integral χ _ hk₀

/-- Value of `sphericalSectionFun F χ (s_k · u(x))` on `u₂ ∈ N_2(𝒪[F])`: equals `1`. -/
theorem sphericalSectionFun_simpleWeyl_of_mem_integer {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n)
    (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) {u₂ : upperUnitriangularGroup (Fin 2) F}
    (hu₂ : u₂ ∈ integralUpperUnitriangularSubgroup F 2) :
    sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂) = 1 := by
  have hK₀ : simpleWeylGL hk * simpleRootUnipotent hk u₂ ∈ integralSubgroup (Fin n) 𝒪[F] := by
    refine (integralSubgroup (Fin n) 𝒪[F]).mul_mem (permutationGL_mem_integralSubgroup _) ?_
    rw [simpleRootUnipotent_def, upperTransvectionUnit_mem_integral_iff]
    exact ((mem_integralUpperUnitriangularSubgroup_iff_entries u₂).mp hu₂) 0 1 (by decide)
  rw [← one_mul (simpleWeylGL hk * simpleRootUnipotent hk u₂),
    sphericalSectionFun_mul_integral χ 1 hK₀, sphericalSectionFun_one]

/-- Value of `sphericalSectionFun F χ (s_k · u(x))` when `x ∉ 𝒪[F]`: `(q⁻¹ * z)^m`. -/
theorem sphericalSectionFun_simpleWeyl_of_notMem_integer {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n)
    (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) {u₂ : upperUnitriangularGroup (Fin 2) F}
    (hu₂ : (((u₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) ∉ 𝒪[F]) {m : ℕ}
    (hm : -toAdd (normalizedValuation F (Units.mk0
      (((u₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1)
      fun h ↦ hu₂ (h ▸ zero_mem _))) = (m : ℤ)) :
    sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂) =
      ((Nat.card 𝓀[F] : ℂ)⁻¹ * (χ (simpleCoroot n k hk) : ℂ)) ^ m := by
  obtain ⟨b, k₀, hk₀, hcw, hmat⟩ := simpleWeylGL_mul_upperTransvectionUnit_iwasawa hk hu₂
  rw [simpleRootUnipotent_def, hmat, sphericalSectionFun_mul_integral χ _ hk₀,
    ← mul_one (b : GL (Fin n) F), sphericalSectionFun_borel_mul, sphericalSectionFun_one,
    mul_one, hcw, hm, map_zpow, map_zpow, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, modularHalfChar_simpleCoroot, mul_pow]

private noncomputable def gkShell (π : Fˣ) : ℕ → Set (upperUnitriangularGroup (Fin 2) F)
  | 0 => rowMonotoneUnipotentSet π (fun _ _ ↦ 0)
  | m + 1 => rowMonotoneUnipotentSet π (fun _ _ ↦ m + 1) \ rowMonotoneUnipotentSet π (fun _ _ ↦ m)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma gkShell_zero_eq (π : Fˣ) :
    gkShell (F := F) π 0 = (integralUpperUnitriangularSubgroup F 2 : Set _) := by
  ext u; simp only [gkShell, SetLike.mem_coe, mem_rowMonotoneUnipotentSet_iff,
    mem_integralUpperUnitriangularSubgroup_iff_entries, pow_zero, one_mul]

private lemma rowMonotone_mono {π : Fˣ} (hπ : IsUniformizer (K := F) π) {a b : ℕ} (hab : a ≤ b) :
    rowMonotoneUnipotentSet (n := 2) π (fun _ _ ↦ a) ⊆
      rowMonotoneUnipotentSet (n := 2) π (fun _ _ ↦ b) := by
  have hπi : (π : F) ∈ 𝒪[F] := by
    rw [mem_integer_iff_toAdd_normalizedValuation_nonneg, (isUniformizer_def π).mp hπ, toAdd_ofAdd]
    omega
  intro u hu; rw [mem_rowMonotoneUnipotentSet_iff] at hu ⊢; intro i j hij
  rw [show (π : F) ^ b = (π : F) ^ (b - a) * (π : F) ^ a by rw [← pow_add, Nat.sub_add_cancel hab],
    mul_assoc]
  exact mul_mem ((𝒪[F]).pow_mem hπi _) (hu i j hij)

private lemma gkShell_measurableSet (π : Fˣ) (m : ℕ) :
    @MeasurableSet _ (borel _) (gkShell (F := F) π m) := by
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin 2) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin 2) F) := ⟨rfl⟩
  cases m <;> [exact (isOpen_rowMonotoneUnipotentSet π _).measurableSet;
    exact (isOpen_rowMonotoneUnipotentSet π _).measurableSet.diff
      (isOpen_rowMonotoneUnipotentSet π _).measurableSet]

private lemma gkShell_pairwiseDisjoint {π : Fˣ} (hπ : IsUniformizer (K := F) π) :
    Pairwise (Function.onFun Disjoint (gkShell (F := F) π)) := by
  intro i j hij; wlog hlt : i < j
  · exact (this hπ hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  cases j with
  | zero => exact absurd hlt (Nat.not_lt_zero _)
  | succ m =>
    have hisub : gkShell (F := F) π i ⊆ rowMonotoneUnipotentSet π (fun _ _ ↦ m) := by
      cases i <;> [exact rowMonotone_mono hπ (Nat.lt_succ_iff.mp hlt);
        exact Set.sdiff_subset.trans (rowMonotone_mono hπ (Nat.lt_succ_iff.mp hlt))]
    exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (hisub hx₁)

private lemma gkShell_iUnion_eq_univ {π : Fˣ} (hπ : IsUniformizer (K := F) π) :
    (⋃ m : ℕ, gkShell (F := F) π m) = Set.univ := by
  ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let x := ((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1
  have hfind (r : ℕ) (hr : u ∈ rowMonotoneUnipotentSet π (fun _ _ ↦ r)) :
      ∃ m, u ∈ gkShell (F := F) π m := by
    induction r with
    | zero => exact ⟨0, hr⟩
    | succ r ih =>
      by_cases hprev : u ∈ rowMonotoneUnipotentSet π (fun _ _ ↦ r)
      · exact ih hprev
      · exact ⟨r + 1, hr, hprev⟩
  have hmem (r : ℕ) (h : (π : F) ^ r * x ∈ 𝒪[F]) :
      u ∈ rowMonotoneUnipotentSet π (fun _ _ ↦ r) :=
    (mem_rowMonotoneUnipotentSet_iff _ _ _).mpr fun i j hij ↦ by
      have : i = 0 ∧ j = 1 := ⟨by omega, by omega⟩; rw [this.1, this.2]; exact h
  by_cases hx0 : x = 0
  · exact hfind 0 (hmem 0 (by rw [hx0, mul_zero]; exact zero_mem _))
  · let m₀ := (-toAdd (normalizedValuation F (Units.mk0 x hx0))).toNat
    refine hfind m₀ (hmem m₀ ?_)
    rw [show (π : F) ^ m₀ * x = ((π ^ (m₀ : ℤ) * Units.mk0 x hx0 : Fˣ) : F) by simp,
      mem_integer_iff_toAdd_normalizedValuation_nonneg, map_mul, map_zpow, toAdd_mul, toAdd_zpow,
      (isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one]; omega

private lemma gkShell_const_val {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n) {π : Fˣ}
    (hπ : IsUniformizer (K := F) π) (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) (m : ℕ)
    {u₂ : upperUnitriangularGroup (Fin 2) F} (hu : u₂ ∈ gkShell (F := F) π m) :
    sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂) =
      ((Nat.card 𝓀[F] : ℂ)⁻¹ * (χ (simpleCoroot n k hk) : ℂ)) ^ m := by
  cases m with
  | zero =>
    rw [gkShell_zero_eq] at hu; rw [sphericalSectionFun_simpleWeyl_of_mem_integer hk χ hu, pow_zero]
  | succ m =>
    have hx_not : (((u₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) ∉ 𝒪[F] := fun hx ↦
      hu.2 (rowMonotone_mono hπ (Nat.zero_le m) (by
        change u₂ ∈ gkShell (F := F) π 0; rw [gkShell_zero_eq]
        exact (mem_integralUpperUnitriangularSubgroup_iff_entries u₂).mpr fun i j hij ↦ by
          have : i = 0 ∧ j = 1 := ⟨by omega, by omega⟩; rw [this.1, this.2]; exact hx))
    let xᵤ : Fˣ := Units.mk0 (((u₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1)
      fun h ↦ hx_not (h ▸ zero_mem _)
    have hval (r : ℕ) : u₂ ∈ rowMonotoneUnipotentSet π (fun _ _ ↦ r) ↔
        0 ≤ (r : ℤ) + toAdd (normalizedValuation F xᵤ) := by
      have h01 : (((π : F) ^ r * ((u₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) ∈ 𝒪[F]) ↔
          0 ≤ (r : ℤ) + toAdd (normalizedValuation F xᵤ) := by
        rw [show (π : F) ^ r * ((u₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 =
            ((π ^ (r : ℤ) * xᵤ : Fˣ) : F) by simp [xᵤ],
          mem_integer_iff_toAdd_normalizedValuation_nonneg, map_mul, map_zpow, toAdd_mul,
          toAdd_zpow, (isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one]
      rw [mem_rowMonotoneUnipotentSet_iff]
      refine ⟨fun h ↦ h01.mp (h 0 1 (by decide)), fun h i j hij ↦ ?_⟩
      have : i = 0 ∧ j = 1 := ⟨by omega, by omega⟩; rw [this.1, this.2]; exact h01.mpr h
    have hm1 := (hval (m + 1)).mp hu.1; have hm0 := mt (hval m).mpr hu.2
    exact sphericalSectionFun_simpleWeyl_of_notMem_integer hk χ hx_not
      (by dsimp only [xᵤ] at hm1 hm0; omega)

private lemma unipotentHaarMeasure_rowMonotone_fin2 {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    (m : ℕ) : unipotentHaarMeasure F 2 (rowMonotoneUnipotentSet π (fun _ _ ↦ m)) =
      (Nat.card 𝓀[F] : ℝ≥0∞) ^ m := by
  rw [unipotentHaarMeasure_rowMonotoneUnipotentSet hπ (fun _ _ ↦ m) (fun _ _ _ _ _ ↦ le_rfl),
    Fin.sum_univ_two, show Finset.univ.filter ((0 : Fin 2) < ·) = {1} by decide,
    show Finset.univ.filter ((1 : Fin 2) < ·) = ∅ by decide]; simp

private lemma real_unipotentHaarMeasure_gkShell_succ {π : Fˣ} (hπ : IsUniformizer (K := F) π)
    (m : ℕ) : (unipotentHaarMeasure F 2).real (gkShell (F := F) π (m + 1)) =
      (Nat.card 𝓀[F] : ℝ) ^ (m + 1) * (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) := by
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin 2) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin 2) F) := ⟨rfl⟩
  rw [Measure.real, gkShell, measure_sdiff (rowMonotone_mono hπ (Nat.le_succ m))
      (isOpen_rowMonotoneUnipotentSet π _).measurableSet.nullMeasurableSet
      (by rw [unipotentHaarMeasure_rowMonotone_fin2 hπ m]
          exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
    ENNReal.toReal_sub_of_le (measure_mono (rowMonotone_mono hπ (Nat.le_succ m)))
      (by rw [unipotentHaarMeasure_rowMonotone_fin2 hπ]
          exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
    unipotentHaarMeasure_rowMonotone_fin2 hπ (m + 1), unipotentHaarMeasure_rowMonotone_fin2 hπ m,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast, pow_succ, mul_sub, mul_one,
    mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), mul_one,
    mul_comm _ (Nat.card 𝓀[F] : ℝ)]

private lemma summable_shell_norms {π : Fˣ} (hπ : IsUniformizer (K := F) π) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun m : ℕ ↦ @MeasureTheory.integral _ ℝ _ _ (borel _)
        ((unipotentHaarMeasure F 2).restrict (gkShell (F := F) π m))
        (fun _ ↦ ‖((Nat.card 𝓀[F] : ℂ)⁻¹ * z) ^ m‖) := by
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin 2) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin 2) F) := ⟨rfl⟩
  simp only [integral_const, MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter,
    smul_eq_mul, Measure.real]
  rw [← summable_nat_add_iff 1]
  have hterm (m : ℕ) : ((unipotentHaarMeasure F 2).real (gkShell (F := F) π (m + 1))) *
      ‖((Nat.card 𝓀[F] : ℂ)⁻¹ * z) ^ (m + 1)‖ = (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) * ‖z‖ ^ (m + 1) := by
    rw [real_unipotentHaarMeasure_gkShell_succ hπ m, norm_pow, norm_mul, norm_inv,
      Complex.norm_natCast, mul_pow, inv_pow, mul_assoc, mul_left_comm (1 - (Nat.card 𝓀[F] : ℝ)⁻¹),
      ← mul_assoc ((Nat.card 𝓀[F] : ℝ) ^ (m + 1)),
      mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')), one_mul]
  exact ((summable_geometric_of_lt_one (norm_nonneg z) hz).comp_injective
    Nat.succ_injective).mul_left _ |>.congr fun m ↦ (hterm m).symm

/-- Integrability of `u₂ ↦ sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂)`
over `N_2(F)` whenever `‖χ(α_k^∨)‖ < 1`. -/
theorem integrable_sphericalSectionFun_simpleWeyl {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n)
    (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) (hχ : ‖(χ (simpleCoroot n k hk) : ℂ)‖ < 1) :
    let _ : MeasurableSpace (upperUnitriangularGroup (Fin 2) F) := borel _
    Integrable (fun u₂ : upperUnitriangularGroup (Fin 2) F ↦
        sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂))
      (unipotentHaarMeasure F 2) := by
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin 2) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin 2) F) := ⟨rfl⟩
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := F)
  have hfinite (m : ℕ) : unipotentHaarMeasure F 2 (gkShell (F := F) π m) ≠ ⊤ := by
    cases m with
    | zero => rw [gkShell_zero_eq, unipotentHaarMeasure_integral]; exact ENNReal.one_ne_top
    | succ m =>
      exact ne_top_of_le_ne_top (by
        rw [unipotentHaarMeasure_rowMonotone_fin2 hπ]
        exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (measure_mono Set.sdiff_subset)
  rw [← integrableOn_univ, ← gkShell_iUnion_eq_univ hπ]
  exact integrableOn_iUnion_of_summable_integral_norm
    (fun m ↦ (integrableOn_const (hs := hfinite m)).congr_fun
      (fun _ hu ↦ (gkShell_const_val hk hπ χ m hu).symm) (gkShell_measurableSet π m))
    ((summable_shell_norms hπ hχ).congr fun m ↦ setIntegral_congr_fun (gkShell_measurableSet π m)
      fun _ hu ↦ by rw [gkShell_const_val hk hπ χ m hu])

private lemma gk_tsum_algebra {q z : ℂ} (hq : q ≠ 0) (hz : ‖z‖ < 1)
    {a : ℕ → ℂ} (ha0 : a 0 = 1) (hasucc : ∀ m : ℕ, a (m + 1) = (1 - q⁻¹) * z * z ^ m) :
    (∑' m : ℕ, a m) = (1 - q⁻¹ * z) / (1 - z) := by
  have hgeom := summable_geometric_of_norm_lt_one hz
  have hsum : Summable a :=
    (summable_nat_add_iff 1).mp ((hgeom.mul_left ((1 - q⁻¹) * z)).congr fun m ↦ (hasucc m).symm)
  rw [hsum.tsum_eq_zero_add, ha0]; simp_rw [hasucc]
  rw [hgeom.tsum_mul_left ((1 - q⁻¹) * z), tsum_geometric_of_norm_lt_one hz]
  have hz1 : 1 - z ≠ 0 := fun h ↦ by
    have hnorm : ‖z‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith
  field_simp [hq, hz1]; ring

/-- **Rank-1 Gindikin–Karpelevich intertwining integral**: for `‖χ(α_k^∨)‖ < 1`,
`∫_{N_2(F)} f_χ(s_k u₂) du₂ = (1 - q⁻¹ χ(α_k^∨)) / (1 - χ(α_k^∨))`. -/
theorem integral_sphericalSectionFun_simpleWeyl {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n)
    (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) (hχ : ‖(χ (simpleCoroot n k hk) : ℂ)‖ < 1) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F 2)
        (fun u₂ ↦ sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂)) =
      (1 - (Nat.card 𝓀[F] : ℂ)⁻¹ * (χ (simpleCoroot n k hk) : ℂ)) /
        (1 - (χ (simpleCoroot n k hk) : ℂ)) := by
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin 2) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin 2) F) := ⟨rfl⟩
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := F)
  let φ : upperUnitriangularGroup (Fin 2) F → ℂ :=
    fun u₂ ↦ sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂)
  rw [← setIntegral_univ (μ := unipotentHaarMeasure F 2) (f := φ), ← gkShell_iUnion_eq_univ hπ,
    integral_iUnion (gkShell_measurableSet π) (gkShell_pairwiseDisjoint hπ)
      (by rw [gkShell_iUnion_eq_univ hπ, integrableOn_univ]
          exact integrable_sphericalSectionFun_simpleWeyl hk χ hχ)]
  simp_rw [show ∀ m : ℕ, ∫ u₂ in gkShell (F := F) π m, φ u₂ ∂unipotentHaarMeasure F 2 =
      ((unipotentHaarMeasure F 2).real (gkShell (F := F) π m) : ℂ) *
        ((Nat.card 𝓀[F] : ℂ)⁻¹ * (χ (simpleCoroot n k hk) : ℂ)) ^ m from fun m ↦ by
    rw [setIntegral_congr_fun (gkShell_measurableSet π m)
      (fun _ hu ↦ gkShell_const_val hk hπ χ m hu), setIntegral_const, Complex.real_smul]]
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine gk_tsum_algebra hq hχ ?_ fun m ↦ ?_
  · rw [Measure.real, gkShell_zero_eq, unipotentHaarMeasure_integral, ENNReal.toReal_one,
      Complex.ofReal_one, pow_zero, mul_one]
  · rw [real_unipotentHaarMeasure_gkShell_succ hπ m]; push_cast
    rw [mul_pow, inv_pow, mul_assoc, mul_left_comm (1 - (Nat.card 𝓀[F] : ℂ)⁻¹),
      ← mul_assoc ((Nat.card 𝓀[F] : ℂ) ^ (m + 1)), mul_inv_cancel₀ (pow_ne_zero _ hq),
      one_mul, pow_succ']; ring

/-- Relation between the rank-1 unipotent integral and
`_root_.PaperLib.AutomorphicForm.gindikinKarpelevichFactor`. -/
theorem integral_sphericalSectionFun_simpleWeyl_eq_gindikinKarpelevichFactor
    {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n)
    (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) (hχ : ‖(χ (simpleCoroot n k hk) : ℂ)‖ < 1) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F 2)
        (fun u₂ ↦ sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂)) =
      _root_.PaperLib.AutomorphicForm.gindikinKarpelevichFactor ({()} : Finset Unit)
        (Nat.card 𝓀[F] : ℂ) (fun _ ↦ (χ (simpleCoroot n k hk) : ℂ)) := by
  rw [integral_sphericalSectionFun_simpleWeyl hk χ hχ,
    _root_.PaperLib.AutomorphicForm.gindikinKarpelevichFactor_singleton]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma upperUnitriangular_adj_entry_add {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n)
    (m₁ m₂ : upperUnitriangularGroup (Fin n) F) :
    (((m₁ * m₂ : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) k ⟨k.1 + 1, hk⟩ =
      ((m₁ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) k ⟨k.1 + 1, hk⟩ +
        ((m₂ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) k ⟨k.1 + 1, hk⟩ := by
  let k' : Fin n := ⟨k.1 + 1, hk⟩
  rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_add k k'
    (Fin.ne_of_lt (Nat.lt_succ_self k.1)) (fun l _ h ↦ by
      rcases lt_or_gt_of_ne h.1 with hlt | hgt
      · rw [UpperUnitriangularGroup.isUpperTriangular m₁ hlt, zero_mul]
      · rw [UpperUnitriangularGroup.isUpperTriangular m₂ (Fin.lt_def.mpr (by
          have hl_ne : l.1 ≠ k.1 + 1 := fun he ↦ h.2 (Fin.ext he)
          have hk_lt : k.1 < l.1 := hgt; change k.1 + 1 < l.1; omega)), mul_zero])
    (fun hk0 ↦ absurd (Finset.mem_univ k) hk0) (fun hk0 ↦ absurd (Finset.mem_univ k') hk0),
    UpperUnitriangularGroup.apply_diag m₁ k, UpperUnitriangularGroup.apply_diag m₂ k',
    one_mul, mul_one, add_comm]

private lemma swap_lt_swap_of_lt {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n) {i j : Fin n}
    (hji : j < i) (hpair : ¬ (i = ⟨k.1 + 1, hk⟩ ∧ j = k)) :
    Equiv.swap k ⟨k.1 + 1, hk⟩ j < Equiv.swap k ⟨k.1 + 1, hk⟩ i := by
  have hji' : j.1 < i.1 := Fin.lt_def.mp hji
  have hpair' : ¬ (i.1 = k.1 + 1 ∧ j.1 = k.1) := fun ⟨h1, h2⟩ ↦ hpair ⟨Fin.ext h1, Fin.ext h2⟩
  simp only [Fin.lt_def, Equiv.swap_apply_def]; split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma conj_simpleWeyl_mem_upperUnitriangular {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n)
    {m : upperUnitriangularGroup (Fin n) F}
    (hm : ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) k ⟨k.1 + 1, hk⟩ = 0) :
    simpleWeylGL hk * (m : GL (Fin n) F) * (simpleWeylGL hk)⁻¹ ∈
      upperUnitriangularGroup (Fin n) F := by
  let k' : Fin n := ⟨k.1 + 1, hk⟩; let σ := Equiv.swap k k'
  have hent (i j : Fin n) : ((simpleWeylGL hk * (m : GL (Fin n) F) *
      (simpleWeylGL hk)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
      ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) (σ i) (σ j) := by
    rw [show (simpleWeylGL (F := F) hk)⁻¹ = simpleWeylGL (F := F) hk by
        rw [simpleWeylGL_def, ← map_inv, Equiv.swap_inv],
      mul_assoc, Units.val_mul, coe_simpleWeylGL_mul hk, simpleWeylGL_def,
      TauCeti.coe_mul_permutationGL_apply]
  rw [UpperUnitriangularGroup.mem_iff, isUpperUnitriangular_def]
  refine ⟨fun {i j} hji ↦ ?_, fun i ↦ by rw [hent, UpperUnitriangularGroup.apply_diag m (σ i)]⟩
  rw [hent]; by_cases hpair : i = k' ∧ j = k
  · rw [hpair.1, hpair.2]; dsimp only [σ]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left]; exact hm
  · exact UpperUnitriangularGroup.isUpperTriangular m (swap_lt_swap_of_lt hk hji hpair)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma diagGL_mul_upperTransvectionUnit {n : ℕ} (t : Fin n → Fˣ) {i j : Fin n}
    (hij : i < j) (a : F) :
    diagGL t * (upperTransvectionUnit hij a : GL (Fin n) F) =
      (upperTransvectionUnit hij ((t i : F) * a * ((t j)⁻¹ : Fˣ)) : GL (Fin n) F) *
        diagGL t := by
  have heq :
      (upperTransvectionUnit hij ((t i : F) * a * ((t j)⁻¹ : Fˣ)) : GL (Fin n) F) =
        (unipotentConjDiag t (upperTransvectionUnit hij a) : GL (Fin n) F) := by
    congr 1; apply UpperUnitriangularGroup.ext
    intro r s hrs
    rw [coe_unipotentConjDiag_apply, coe_upperTransvectionUnit, coe_upperTransvectionUnit]
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hrs.ne,
      Matrix.single_apply, zero_add]
    split_ifs with h <;> [rcases h with ⟨rfl, rfl⟩; simp]; rfl
  rw [heq, unipotentConjDiag_apply]; group

private lemma twoRhoPairing_swap_adj {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n)
    (μ : Multiplicative (Fin n → ℤ)) :
    twoRhoPairing (Equiv.swap k ⟨k.1 + 1, hk⟩ • μ) =
      twoRhoPairing μ - 2 * (toAdd μ k - toAdd μ ⟨k.1 + 1, hk⟩) := by
  let k' : Fin n := ⟨k.1 + 1, hk⟩; let σ := Equiv.swap k k'
  have hsum : twoRhoPairing (σ • μ) = ∑ j : Fin n, twoRho n (σ j) * toAdd μ j := by
    rw [twoRhoPairing_def]; simp_rw [HeckeCosetModule.perm_smul_multiplicative_apply]
    refine (Equiv.sum_comp σ fun x ↦ twoRho n x * toAdd μ (σ⁻¹ x)).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)
    dsimp only [σ]; rw [Equiv.swap_inv, Equiv.swap_apply_self]
  have hdiff : (∑ j : Fin n, twoRho n j * toAdd μ j) -
      ∑ j : Fin n, twoRho n (σ j) * toAdd μ j = 2 * (toAdd μ k - toAdd μ k') := by
    rw [← Finset.sum_sub_distrib]; simp_rw [← sub_mul]
    rw [Finset.sum_eq_add k k' (Fin.ne_of_lt (Nat.lt_succ_self k.1))
      (fun j _ h ↦ by simp [σ, Equiv.swap_apply_of_ne_of_ne h.1 h.2])
      (fun hk0 ↦ absurd (Finset.mem_univ k) hk0) (fun hk0 ↦ absurd (Finset.mem_univ k') hk0)]
    simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right, twoRho_def]
    change ((n : ℤ) - 1 - 2 * (k.1 : ℤ) - ((n : ℤ) - 1 - 2 * ((k.1 + 1 : ℕ) : ℤ))) * toAdd μ k +
        ((n : ℤ) - 1 - 2 * ((k.1 + 1 : ℕ) : ℤ) - ((n : ℤ) - 1 - 2 * (k.1 : ℤ))) * toAdd μ k' =
      2 * (toAdd μ k - toAdd μ k')
    push_cast; ring
  rw [hsum, twoRhoPairing_def]; linarith

private lemma simpleWeyl_mul_unipotent_mul_borel_eq {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n)
    (χ : Multiplicative (Fin n → ℤ) →* ℂˣ) (b : upperTriangularGroup (Fin n) F) :
    ∃ (u₀ : upperUnitriangularGroup (Fin 2) F),
      let t := UpperTriangularGroup.diag b
      let t₂ : Fin 2 → Fˣ := ![(t k)⁻¹, (t ⟨k.1 + 1, hk⟩)⁻¹]
      ∀ u₂ : upperUnitriangularGroup (Fin 2) F,
        sphericalSectionFun F χ
            (simpleWeylGL hk * simpleRootUnipotent hk u₂ * (b : GL (Fin n) F)) =
          (modularHalfChar F n (Equiv.swap k ⟨k.1 + 1, hk⟩ • coweightHom F n b) : ℂ) *
            (χ (Equiv.swap k ⟨k.1 + 1, hk⟩ • coweightHom F n b) : ℂ) *
            sphericalSectionFun F χ
              (simpleWeylGL hk * simpleRootUnipotent hk (u₀ * unipotentConjDiag t₂ u₂)) := by
  let k' : Fin n := ⟨k.1 + 1, hk⟩; have hlt : k < k' := Nat.lt_succ_self k.1
  let σ : Equiv.Perm (Fin n) := Equiv.swap k k'; let t := UpperTriangularGroup.diag b
  let n'_tri : upperTriangularGroup (Fin n) F := (UpperTriangularGroup.diagonalHom t)⁻¹ * b
  let n' : upperUnitriangularGroup (Fin n) F :=
    ⟨n'_tri, UpperTriangularGroup.diag_eq_one_iff.mp (by simp [n'_tri, t])⟩
  let c : F := ((n' : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) k k'
  let n'' : upperUnitriangularGroup (Fin n) F := upperTransvectionUnit hlt (-c) * n'
  have hn''_0 : ((n'' : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) k k' = 0 := by
    rw [upperUnitriangular_adj_entry_add hk, upperTransvectionUnit_entry_same hlt (-c),
      neg_add_cancel]
  let u₀ : upperUnitriangularGroup (Fin 2) F :=
    upperTransvectionUnit (by decide : (0 : Fin 2) < 1) c
  let t₂ : Fin 2 → Fˣ := ![(t k)⁻¹, (t k')⁻¹]
  refine ⟨u₀, fun u₂ ↦ ?_⟩
  let x : F := ((u₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1
  let y : F := (t k : F)⁻¹ * x * (t k' : F) + c
  let z_x : F := x + (t k : F) * c * ((t k')⁻¹ : Fˣ)
  let N_conj : upperUnitriangularGroup (Fin n) F :=
    upperTransvectionUnit hlt z_x * unipotentConjDiag t n'' *
      (upperTransvectionUnit hlt z_x)⁻¹
  have hN_0 : ((N_conj : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) k k' = 0 := by
    dsimp only [N_conj]
    rw [upperUnitriangular_adj_entry_add hk, upperUnitriangular_adj_entry_add hk,
      upperTransvectionUnit_inv, upperTransvectionUnit_entry_same hlt z_x,
      upperTransvectionUnit_entry_same hlt (-z_x), coe_unipotentConjDiag_apply, hn''_0,
      mul_zero, zero_mul, add_zero, add_neg_cancel]
  let nL : upperTriangularGroup (Fin n) F := ⟨_,
    UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
      (conj_simpleWeyl_mem_upperUnitriangular hk hN_0)⟩
  let t_perm : Fin n → Fˣ := fun i ↦ t (σ i)
  let b_left := nL * UpperTriangularGroup.diagonalHom t_perm
  have hcw_left : coweightHom F n b_left = σ • coweightHom F n b := by
    have hnL_diag : UpperTriangularGroup.diag nL = 1 :=
      UpperTriangularGroup.diag_eq_one_iff.mpr (conj_simpleWeyl_mem_upperUnitriangular hk hN_0)
    rw [map_mul, show coweightHom F n nL = 1 from toAdd.injective <| funext fun i ↦ by
      simp only [coweightHom_apply, hnL_diag, Pi.one_apply, map_one, toAdd_one, Pi.zero_apply],
      one_mul]
    apply toAdd.injective; ext i; rw [coweightHom_apply, UpperTriangularGroup.diag_diagonalHom,
      HeckeCosetModule.perm_smul_multiplicative_apply]
    dsimp only [t_perm, σ]; rw [Equiv.swap_inv, coweightHom_apply]
  have hconj_ty : (upperTransvectionUnit hlt z_x : GL (Fin n) F) * diagGL t =
      diagGL t * (upperTransvectionUnit hlt y : GL (Fin n) F) := by
    rw [diagGL_mul_upperTransvectionUnit t hlt y]; congr 2
    simp only [z_x, y, mul_add, add_mul, Units.val_inv_eq_inv_val]
    field_simp [(t k).ne_zero, (t k').ne_zero]
  have hdecomp : simpleWeylGL hk * simpleRootUnipotent hk u₂ * (b : GL (Fin n) F) =
      (b_left : GL (Fin n) F) *
        (simpleWeylGL hk * simpleRootUnipotent hk (u₀ * unipotentConjDiag t₂ u₂)) := by
    rw [simpleRootUnipotent_def, simpleRootUnipotent_def, show (((u₀ * unipotentConjDiag t₂ u₂ :
        upperUnitriangularGroup (Fin 2) F) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 = y
        from by
      rw [show (1 : Fin 2) = ⟨(0 : Fin 2).1 + 1, by decide⟩ from rfl,
        upperUnitriangular_adj_entry_add (by decide : (0 : Fin 2).1 + 1 < 2),
        show (⟨(0 : Fin 2).1 + 1, by decide⟩ : Fin 2) = 1 from rfl,
        upperTransvectionUnit_entry_same (by decide : (0 : Fin 2) < 1) c,
        coe_unipotentConjDiag_apply]
      simp only [t₂, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_inv_eq_inv_val, inv_inv]
      dsimp only [x, y]; ring,
      show (b : GL (Fin n) F) = diagGL t * (n' : GL (Fin n) F) from by
        rw [← UpperTriangularGroup.coe_diagonalHom t, ← Subgroup.coe_mul]; congr 1
        change b = UpperTriangularGroup.diagonalHom t * n'_tri; simp [n'_tri],
      show (n' : GL (Fin n) F) =
        (upperTransvectionUnit hlt c : GL (Fin n) F) * (n'' : GL (Fin n) F) from by
        rw [show n' = upperTransvectionUnit hlt c * n'' from by
          dsimp only [n'']; rw [← mul_assoc, upperTransvectionUnit_mul, add_neg_cancel,
            upperTransvectionUnit_zero_eq_one, one_mul], Subgroup.coe_mul]]
    calc simpleWeylGL hk * (upperTransvectionUnit hlt x : GL (Fin n) F) *
          (diagGL t * ((upperTransvectionUnit hlt c : GL (Fin n) F) * (n'' : GL (Fin n) F)))
        = simpleWeylGL hk * ((upperTransvectionUnit hlt x : GL (Fin n) F) *
            (upperTransvectionUnit hlt ((t k : F) * c * ((t k')⁻¹ : Fˣ)) : GL (Fin n) F)) *
            (diagGL t * (n'' : GL (Fin n) F)) := by
          rw [← mul_assoc (diagGL t), diagGL_mul_upperTransvectionUnit]
          simp only [mul_assoc]
      _ = simpleWeylGL hk *
            ((N_conj : GL (Fin n) F) * (upperTransvectionUnit hlt z_x : GL (Fin n) F)) *
            diagGL t := by
          rw [← Subgroup.coe_mul, upperTransvectionUnit_mul]
          simp only [N_conj, z_x, Subgroup.coe_mul, Subgroup.coe_inv, unipotentConjDiag_apply]
          group
      _ = (simpleWeylGL hk * (N_conj : GL (Fin n) F) * (simpleWeylGL hk)⁻¹) *
            (simpleWeylGL hk * diagGL t * (simpleWeylGL hk)⁻¹ * simpleWeylGL hk) *
            (upperTransvectionUnit hlt y : GL (Fin n) F) := by
          simp only [mul_assoc, hconj_ty, inv_mul_cancel_left]
      _ = (b_left : GL (Fin n) F) *
            (simpleWeylGL hk * (upperTransvectionUnit hlt y : GL (Fin n) F)) := by
          rw [simpleWeylGL_def, TauCeti.permutationGL_mul_diagGL_mul_inv]
          change _ = ((nL * UpperTriangularGroup.diagonalHom t_perm :
            upperTriangularGroup (Fin n) F) : GL (Fin n) F) * _
          rw [Subgroup.coe_mul _ nL, UpperTriangularGroup.coe_diagonalHom]
          dsimp only [nL, t_perm, σ, k']; rw [Subgroup.coe_mk, Equiv.swap_inv]
          simp only [simpleWeylGL_def, mul_assoc]
  rw [hdecomp, sphericalSectionFun_borel_mul, hcw_left]

/-- Integrability of
`u₂ ↦ sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂ * g)` over `N_2(F)` for
arbitrary `g : GL_n(F)` whenever `‖χ(α_k^∨)‖ < 1`. -/
theorem integrable_sphericalSectionFun_simpleWeyl_mul_right {n : ℕ} {k : Fin n}
    (hk : k.1 + 1 < n) (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (hχ : ‖(χ (simpleCoroot n k hk) : ℂ)‖ < 1) (g : GL (Fin n) F) :
    let _ : MeasurableSpace (upperUnitriangularGroup (Fin 2) F) := borel _
    Integrable (fun u₂ : upperUnitriangularGroup (Fin 2) F ↦
        sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂ * g))
      (unipotentHaarMeasure F 2) := by
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin 2) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin 2) F) := ⟨rfl⟩
  have _ := isHaarMeasure_unipotentHaarMeasure F 2
  obtain ⟨b, hb, k₀, hk₀, rfl⟩ := exists_iwasawa_upper F n g
  rw [show (fun u₂ : upperUnitriangularGroup (Fin 2) F ↦
      sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂ * (b * k₀))) =
      fun u₂ ↦ sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂ * b) from
    funext fun u₂ ↦ by rw [← mul_assoc]; exact sphericalSectionFun_mul_integral χ _ hk₀]
  obtain ⟨u₀, hu₀⟩ := simpleWeyl_mul_unipotent_mul_borel_eq hk χ ⟨b, hb⟩
  dsimp only at hu₀; simp_rw [hu₀]
  let t := UpperTriangularGroup.diag (⟨b, hb⟩ : upperTriangularGroup (Fin n) F)
  let t₂ : Fin 2 → Fˣ := ![(t k)⁻¹, (t ⟨k.1 + 1, hk⟩)⁻¹]
  let φ : upperUnitriangularGroup (Fin 2) F → ℂ :=
    fun u₂ ↦ sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂)
  let e_c : upperUnitriangularGroup (Fin 2) F ≃ᵐ upperUnitriangularGroup (Fin 2) F :=
    { toEquiv := (unipotentConjDiag (F := F) t₂).toEquiv
      measurable_toFun := (continuous_unipotentConjDiag t₂).measurable
      measurable_invFun := by
        change Measurable (unipotentConjDiag (F := F) t₂).symm
        rw [unipotentConjDiag_symm]; exact (continuous_unipotentConjDiag _).measurable }
  have hne0 : ENNReal.ofReal ((Nat.card 𝓀[F] : ℝ) ^
      twoRhoPairing (coweightHom F 2 (UpperTriangularGroup.diagonalHom t₂))) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  have hsm : Integrable (fun v ↦ φ (u₀ * v)) ((unipotentHaarMeasure F 2).map e_c) := by
    change Integrable (fun v ↦ φ (u₀ * v)) ((unipotentHaarMeasure F 2).map (unipotentConjDiag t₂))
    rw [unipotentHaarMeasure_map_conj_diag t₂]
    exact (integrable_smul_measure hne0 ENNReal.ofReal_ne_top).mpr
      ((measurePreserving_mul_left (unipotentHaarMeasure F 2) u₀).integrable_comp_of_integrable
        (integrable_sphericalSectionFun_simpleWeyl hk χ hχ))
  exact ((integrable_map_equiv e_c (fun v ↦ φ (u₀ * v))).mp hsm).const_mul _

/-- **Full equivariant rank-1 Gindikin–Karpelevich intertwining formula**: for every `g : GL_n(F)`
and `‖χ(α_k^∨)‖ < 1`, `∫_{N_2(F)} f_χ(s_k u₂ g) du₂ = c_{α_k}(χ) · f_{s_k · χ}(g)`. -/
theorem integral_sphericalSectionFun_simpleWeyl_mul_right {n : ℕ} {k : Fin n}
    (hk : k.1 + 1 < n) (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (hχ : ‖(χ (simpleCoroot n k hk) : ℂ)‖ < 1) (g : GL (Fin n) F) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F 2)
        (fun u₂ ↦ sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂ * g)) =
      ((1 - (Nat.card 𝓀[F] : ℂ)⁻¹ * (χ (simpleCoroot n k hk) : ℂ)) /
        (1 - (χ (simpleCoroot n k hk) : ℂ))) *
        sphericalSectionFun F (HeckeCosetModule.wOrbitChar (Equiv.swap k ⟨k.1 + 1, hk⟩) χ) g := by
  let _ : MeasurableSpace (upperUnitriangularGroup (Fin 2) F) := borel _
  let _ : BorelSpace (upperUnitriangularGroup (Fin 2) F) := ⟨rfl⟩
  have _ := isHaarMeasure_unipotentHaarMeasure F 2
  obtain ⟨b, hb, k₀, hk₀, rfl⟩ := exists_iwasawa_upper F n g
  rw [show (fun u₂ : upperUnitriangularGroup (Fin 2) F ↦
      sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂ * (b * k₀))) =
      fun u₂ ↦ sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂ * b) from
    funext fun u₂ ↦ by rw [← mul_assoc]; exact sphericalSectionFun_mul_integral χ _ hk₀,
    sphericalSectionFun_mul_integral _ _ hk₀, ← mul_one b,
    show (b : GL (Fin n) F) * 1 = ((⟨b, hb⟩ : upperTriangularGroup (Fin n) F) : GL (Fin n) F) * 1
      from rfl, sphericalSectionFun_borel_mul, sphericalSectionFun_one, mul_one]
  obtain ⟨u₀, hu₀⟩ := simpleWeyl_mul_unipotent_mul_borel_eq hk χ ⟨b, hb⟩
  dsimp only at hu₀; simp_rw [hu₀]
  let t := UpperTriangularGroup.diag (⟨b, hb⟩ : upperTriangularGroup (Fin n) F)
  let t₂ : Fin 2 → Fˣ := ![(t k)⁻¹, (t ⟨k.1 + 1, hk⟩)⁻¹]
  let φ : upperUnitriangularGroup (Fin 2) F → ℂ :=
    fun u₂ ↦ sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂)
  rw [integral_const_mul, integral_unipotentHaarMeasure_conj_diag_general t₂ (fun v ↦ φ (u₀ * v)),
    integral_mul_left_eq_self φ u₀, integral_sphericalSectionFun_simpleWeyl hk χ hχ]
  have hcw₂ : (coweightHom F 2 (UpperTriangularGroup.diagonalHom t₂))⁻¹ =
      ofAdd ![(toAdd (coweightHom F n ⟨b, hb⟩) k),
        (toAdd (coweightHom F n ⟨b, hb⟩) ⟨k.1 + 1, hk⟩)] := by
    apply toAdd.injective; ext i
    fin_cases i <;> simp [t₂, t, coweightHom_apply, UpperTriangularGroup.diag_diagonalHom]
  have htwo2 : twoRhoPairing (coweightHom F 2 (UpperTriangularGroup.diagonalHom t₂))⁻¹ =
      toAdd (coweightHom F n ⟨b, hb⟩) k - toAdd (coweightHom F n ⟨b, hb⟩) ⟨k.1 + 1, hk⟩ := by
    rw [hcw₂, twoRhoPairing_def, Fin.sum_univ_two, twoRho_def, twoRho_def]; simp; ring
  have hmod_cancel :
      (modularHalfChar F n (Equiv.swap k ⟨k.1 + 1, hk⟩ • coweightHom F n ⟨b, hb⟩) : ℂ) *
        (borelModularCharWeight F 2
          (coweightHom F 2 (UpperTriangularGroup.diagonalHom t₂))⁻¹ : ℂ) =
      (modularHalfChar F n (coweightHom F n ⟨b, hb⟩) : ℂ) := by
    have hsq : (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (2 : ℕ) = (Nat.card 𝓀[F] : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    have hne : (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne'
    rw [modularHalfChar_apply, borelModularCharWeight_apply, htwo2, ← twoRhoPairing_eq_sum_lt,
      twoRhoPairing_swap_adj, modularHalfChar_apply, ← twoRhoPairing_eq_sum_lt,
      show (Nat.card 𝓀[F] : ℂ) = (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (2 : ℕ) from hsq.symm,
      ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_add₀ hne]
    congr 1; push_cast; ring
  rw [show (χ (Equiv.swap k ⟨k.1 + 1, hk⟩ • coweightHom F n ⟨b, hb⟩) : ℂ) =
      (HeckeCosetModule.wOrbitChar (Equiv.swap k ⟨k.1 + 1, hk⟩) χ (coweightHom F n ⟨b, hb⟩) : ℂ)
    from by rw [HeckeCosetModule.wOrbitChar_apply, Equiv.swap_inv]]
  set wχ := (HeckeCosetModule.wOrbitChar (Equiv.swap k ⟨k.1 + 1, hk⟩) χ
    (coweightHom F n ⟨b, hb⟩) : ℂ)
  rw [mul_assoc _ wχ, mul_left_comm wχ,
    ← mul_assoc (modularHalfChar F n (Equiv.swap k ⟨k.1 + 1, hk⟩ • coweightHom F n ⟨b, hb⟩) : ℂ)
      (borelModularCharWeight F 2 _ : ℂ), hmod_cancel]; ring

/-- Right `K₀`-invariance of the Gindikin–Karpelevich integral at `k₀ ∈ K₀`. -/
theorem integral_sphericalSectionFun_simpleWeyl_mul_integral {n : ℕ} {k : Fin n}
    (hk : k.1 + 1 < n) (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (hχ : ‖(χ (simpleCoroot n k hk) : ℂ)‖ < 1) {k₀ : GL (Fin n) F}
    (hk₀ : k₀ ∈ integralSubgroup (Fin n) 𝒪[F]) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F 2)
        (fun u₂ ↦ sphericalSectionFun F χ (simpleWeylGL hk * simpleRootUnipotent hk u₂ * k₀)) =
      (1 - (Nat.card 𝓀[F] : ℂ)⁻¹ * (χ (simpleCoroot n k hk) : ℂ)) /
        (1 - (χ (simpleCoroot n k hk) : ℂ)) := by
  rw [integral_sphericalSectionFun_simpleWeyl_mul_right hk χ hχ k₀,
    ← one_mul k₀, sphericalSectionFun_mul_integral _ 1 hk₀, sphericalSectionFun_one, mul_one]

/-- Diagonal specialization of `integral_sphericalSectionFun_simpleWeyl_mul_right`. -/
theorem integral_sphericalSectionFun_simpleWeyl_mul_diag {n : ℕ} {k : Fin n}
    (hk : k.1 + 1 < n) (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
    (hχ : ‖(χ (simpleCoroot n k hk) : ℂ)‖ < 1) (t : Fin n → Fˣ) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F 2)
        (fun u₂ ↦ sphericalSectionFun F χ
          (simpleWeylGL hk * simpleRootUnipotent hk u₂ * diagGL t)) =
      ((1 - (Nat.card 𝓀[F] : ℂ)⁻¹ * (χ (simpleCoroot n k hk) : ℂ)) /
        (1 - (χ (simpleCoroot n k hk) : ℂ))) *
        sphericalSectionFun F
          (HeckeCosetModule.wOrbitChar (Equiv.swap k ⟨k.1 + 1, hk⟩) χ) (diagGL t) :=
  integral_sphericalSectionFun_simpleWeyl_mul_right hk χ hχ (diagGL t)

end RankOneUnipotentEval
end GindikinKarpelevichIntegral

/-! ### 5. Concrete `ℚ_[2]` Non-Vacuity Witness on `GL_2(ℚ_[2])` and `GL_3(ℚ_[2])` -/

section PadicWitness

/-- Concrete non-vacuity witness over `GL_2(ℚ_[2])` and `GL_3(ℚ_[2])` verifying `1`-dimensional
`K₀`-invariants, exact spherical Hecke eigenvalues, Tamagawa `λ_d` eigenvalues, and the rank-1
Gindikin–Karpelevich value `5 / 4 = (1 - 2⁻¹ · (1/3)) / (1 - 1/3)`. -/
private theorem exists_unramifiedPrincipalSeries_padic_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
    let α₂ : Fin 2 → ℂˣ := ![Units.mk0 (1 / 3 : ℂ) (by norm_num), 1]
    let α₃ : Fin 3 → ℂˣ := ![1, Units.mk0 (2 : ℂ) (by norm_num), Units.mk0 (3 : ℂ) (by norm_num)]
    let β₃ : Fin 3 → ℂˣ := ![Units.mk0 (1 / 3 : ℂ) (by norm_num), 1, 1]
    let χ₂ := unramifiedTorusChar α₂; let χ₃ := unramifiedTorusChar α₃
    Module.finrank ℂ (Representation.invariants ((unramifiedPrincipalSeries ℚ_[2] χ₂).comp
        (integralSubgroup (Fin 2) 𝒪[ℚ_[2]]).subtype)) = 1 ∧
      Module.finrank ℂ (Representation.invariants ((unramifiedPrincipalSeries ℚ_[2] χ₃).comp
        (integralSubgroup (Fin 3) 𝒪[ℚ_[2]]).subtype)) = 1 ∧
      minusculeHeckeElem ℚ_[2] ℂ (n := 2) π₂ 1 • sphericalSection ℚ_[2] χ₂ =
        (unramifiedSatakeEval χ₂ (HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[2] 2)
          (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 2) (modularHalfChar ℚ_[2] 2)
          (minusculeHeckeElem ℚ_[2] ℂ (n := 2) π₂ 1))) • sphericalSection ℚ_[2] χ₂ ∧
      integralDetHecke ℚ_[2] 3 ℂ π₂ 1 • sphericalSection ℚ_[2] χ₃ =
        tamagawaZetaCoeff ℚ_[2] 3 π₂ α₃ 1 • sphericalSection ℚ_[2] χ₃ ∧
      integralDetHecke ℚ_[2] 3 ℂ π₂ 1 • sphericalSection ℚ_[2] χ₃ =
        (12 : ℂ) • sphericalSection ℚ_[2] χ₃ ∧
      @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure ℚ_[2] 2)
        (fun u₂ ↦ sphericalSectionFun ℚ_[2] χ₂
          (simpleWeylGL (by decide : (0 : Fin 2).1 + 1 < 2) *
            simpleRootUnipotent (by decide : (0 : Fin 2).1 + 1 < 2) u₂)) = (5 / 4 : ℂ) ∧
      @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure ℚ_[2] 2)
        (fun u₂ ↦ sphericalSectionFun ℚ_[2] (unramifiedTorusChar β₃)
          (simpleWeylGL (by decide : (0 : Fin 3).1 + 1 < 3) *
            simpleRootUnipotent (by decide : (0 : Fin 3).1 + 1 < 3) u₂)) = (5 / 4 : ℂ) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
  have hπ₂ : IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  let α₂ : Fin 2 → ℂˣ := ![Units.mk0 (1 / 3 : ℂ) (by norm_num), 1]
  let α₃ : Fin 3 → ℂˣ := ![1, Units.mk0 (2 : ℂ) (by norm_num), Units.mk0 (3 : ℂ) (by norm_num)]
  let β₃ : Fin 3 → ℂˣ := ![Units.mk0 (1 / 3 : ℂ) (by norm_num), 1, 1]
  have hcard : Nat.card 𝓀[ℚ_[2]] = 2 := _root_.Padic.natCard_residueField 2
  have hsq2 : (Real.sqrt (Nat.card 𝓀[ℚ_[2]] : ℝ) : ℂ) ^ (2 : ℕ) = (2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast, hcard]
    norm_num
  have hlam : tamagawaZetaCoeff ℚ_[2] 3 π₂ α₃ 1 = 12 := by
    rw [tamagawaZetaCoeff_eq hπ₂ α₃ 1, show 1 * (3 - 1) = 2 by decide, hsq2,
      MvPolynomial.hsymm_one, map_sum, Fin.sum_univ_three]
    simp only [MvPolynomial.eval_X]; norm_num [α₃]
  have hz₂ : (unramifiedTorusChar α₂ (simpleCoroot 2 0 (by decide)) : ℂ) = 1 / 3 := by
    rw [unramifiedTorusChar_apply, Fin.prod_univ_two]; simp [simpleCoroot_def, α₂]
  have hz₃ : (unramifiedTorusChar β₃ (simpleCoroot 3 0 (by decide)) : ℂ) = 1 / 3 := by
    rw [unramifiedTorusChar_apply, Fin.prod_univ_three]; simp [simpleCoroot_def, β₃]
  refine ⟨finrank_invariants_unramifiedPrincipalSeries ℚ_[2] _,
    finrank_invariants_unramifiedPrincipalSeries ℚ_[2] _,
    unramifiedPrincipalSeries_hecke_eigenvalue _ _,
    unramifiedPrincipalSeries_integralDetHecke_eigenvalue 3 π₂ α₃ 1,
    by rw [unramifiedPrincipalSeries_integralDetHecke_eigenvalue 3 π₂ α₃ 1, hlam],
    by rw [integral_sphericalSectionFun_simpleWeyl (by decide) (unramifiedTorusChar α₂)
        (by rw [hz₂]; norm_num), hz₂, hcard]; norm_num,
    by rw [integral_sphericalSectionFun_simpleWeyl (by decide) (unramifiedTorusChar β₃)
        (by rw [hz₃]; norm_num), hz₃, hcard]; norm_num⟩

end PadicWitness

end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
