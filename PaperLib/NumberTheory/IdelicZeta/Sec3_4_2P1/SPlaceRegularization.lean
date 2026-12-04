/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.EulerProductBoundary
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.LocalZetaRational

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Dirichlet
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Finite-Place Pure Tensors, S-Place Clearing, and Vertical-Strip Regularization

For a number field `K`, this module constructs the finite-place Schwartz--Bruhat pure tensors
`FiniteSchwartzBruhat K` (`f_f = ⊗_v f_v` with `f_v = 1_{𝒪_{K_v}}` outside a finite support
`S₀`), establishes the exact Euler-clearing identity at all finite places (both unramified and
ramified), proves uniform-on-compacts convergence of the norm-ordered finite-place partial zeta
products along the relative one-line `relativeOneLine K A`, establishes entireness and
vertical-strip polynomial growth of the cleared finite factor `finiteZetaClearedProduct f χ S`,
proves the S-place vertical-strip Schwartz regularization theorem on the principal component, and
provides concrete spherical, non-spherical, and ramified witnesses over `ℚ`.

## Main declarations

* `IdelicZeta.FiniteSchwartzBruhat`,
  `IdelicZeta.FiniteSchwartzBruhat.spherical`,
  `IdelicZeta.FiniteSchwartzBruhat.single`,
  `IdelicZeta.FiniteSchwartzBruhat.badPlaces`: finite-place Schwartz--Bruhat pure tensors and
  their finite bad-place sets `S₀ ∪ S_χ`.
* `IdelicZeta.heckeLocalEulerFactor_componentParam_of_ramified`,
  `IdelicZeta.localZetaIntegral_componentParam_mul_inv_eulerFactor`,
  `IdelicZeta.localZetaIntegral_componentParam_eq_cleared_mul_eulerFactor`: exact local clearing
  identities across both unramified and ramified finite places.
* `IdelicZeta.finiteZetaPartialProd`, `IdelicZeta.finiteZetaClearedProduct`,
  `IdelicZeta.finiteZetaClearedProduct_eq_of_subset`,
  `IdelicZeta.finiteZetaPartialProd_eq_mul_deletedEuler`,
  `IdelicZeta.hasProd_finiteLocalZeta_of_one_lt_re`: norm-ordered partial zeta products and
  convergent Euler factorizations on `Re s > 1`.
* `IdelicZeta.tendstoUniformlyOn_finiteZetaPartialProd_of_not_restrictsTrivially`,
  `IdelicZeta.continuous_finiteZetaLimit_of_not_restrictsTrivially`,
  `IdelicZeta.exists_analyticOnNhd_tendstoUniformlyOn_finiteZetaPartialProd`,
  `IdelicZeta.tendstoUniformlyOn_finiteZetaPartialProd_normPow_I`,
  `IdelicZeta.tendstoUniformlyOn_finiteZetaPartialProd_normPow_I_compl_Ioo`,
  `IdelicZeta.continuousOn_finiteZetaLimit_normPow_I`,
  `IdelicZeta.continuousOn_finiteZetaLimit_normPow_I_compl_Ioo`: uniform boundary convergence and
  continuity along the relative one-line.
* `IdelicZeta.differentiable_finiteZetaClearedProduct`,
  `IdelicZeta.isVerticalStripDerivBoundedOn_finiteZetaClearedProduct`,
  `IdelicZeta.isVerticalStripPolyGrowthOn_finiteZetaClearedProduct`,
  `IdelicZeta.globalRegularized_principal_eq`,
  `IdelicZeta.globalRegularized_principal_eq_of_subset`,
  `IdelicZeta.isVerticalStripSchwartzOn_globalRegularized_principal`,
  `IdelicZeta.isUniformVerticalStripSchwartzOn_globalRegularized_principal`: entireness,
  vertical-strip polynomial growth, and global S-place vertical-strip Schwartz regularization on
  the principal component.
* `IdelicZeta.tendstoUniformlyOn_finiteZetaPartialProd_rat_spherical_witness`,
  `IdelicZeta.exists_nonSpherical_finiteZeta_rat_witness`,
  `IdelicZeta.exists_ramified_finiteZeta_rat_witness`: concrete witnesses over `ℚ`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Metric
  NumberField Set TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators NumberField Topology

attribute [local instance 10] Classical.propDecidable

namespace IdelicZeta

/-! ### Part 1: Finite-Place Schwartz--Bruhat Pure Tensors -/

section FiniteSchwartzBruhatSpace

/-- A finite-place Schwartz--Bruhat pure tensor `⊗_v f_v` over all finite places `v` of `K`,
agreeing with the standard spherical function `LocalSchwartzBruhat.spherical v` outside a finite
support `support`. -/
structure FiniteSchwartzBruhat (K : Type*) [Field K] [NumberField K] where
  /-- Local Schwartz--Bruhat component at each finite place `v`. -/
  component : (v : HeightOneSpectrum (𝓞 K)) → LocalSchwartzBruhat K v
  /-- Finite set of finite places outside which the component is spherical. -/
  support : Finset (HeightOneSpectrum (𝓞 K))
  /-- Spherical behavior outside `support`. -/
  eq_spherical_of_notMem : ∀ v, v ∉ support → component v = LocalSchwartzBruhat.spherical v

namespace FiniteSchwartzBruhat

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- The everywhere-spherical finite-place Schwartz--Bruhat pure tensor `⊗_v 1_{𝒪_{K_v}}`. -/
def spherical : FiniteSchwartzBruhat K where
  component v := LocalSchwartzBruhat.spherical v
  support := ∅
  eq_spherical_of_notMem _ _ := rfl

instance : Inhabited (FiniteSchwartzBruhat K) := ⟨spherical K⟩

/-- Defining formula for the components of `FiniteSchwartzBruhat.spherical`. -/
@[simp]
theorem spherical_component (v : HeightOneSpectrum (𝓞 K)) :
    (spherical K).component v = LocalSchwartzBruhat.spherical v := by
  rfl

/-- The support of `FiniteSchwartzBruhat.spherical K` is empty. -/
@[simp]
theorem spherical_support : (spherical K).support = ∅ := by
  rfl

/-- Pure tensor equal to `g` at a chosen finite place `v` and spherical everywhere else. -/
def single (v : HeightOneSpectrum (𝓞 K)) (g : LocalSchwartzBruhat K v) :
    FiniteSchwartzBruhat K where
  component w := if h : w = v then h ▸ g else LocalSchwartzBruhat.spherical w
  support := {v}
  eq_spherical_of_notMem w hw := by
    simp only [Finset.mem_singleton] at hw
    simp [hw]

/-- Defining formula for the components of `FiniteSchwartzBruhat.single`. -/
theorem single_component_def (v w : HeightOneSpectrum (𝓞 K)) (g : LocalSchwartzBruhat K v) :
    (single v g).component w =
      if h : w = v then h ▸ g else LocalSchwartzBruhat.spherical w := by
  rfl

@[simp]
theorem single_component_self (v : HeightOneSpectrum (𝓞 K)) (g : LocalSchwartzBruhat K v) :
    (single v g).component v = g := by
  simp [single_component_def]

@[simp]
theorem single_component_of_ne {v w : HeightOneSpectrum (𝓞 K)} (g : LocalSchwartzBruhat K v)
    (hw : w ≠ v) :
    (single v g).component w = LocalSchwartzBruhat.spherical w := by
  simp [single_component_def, hw]

@[simp]
theorem single_support (v : HeightOneSpectrum (𝓞 K)) (g : LocalSchwartzBruhat K v) :
    (single v g).support = {v} := by
  rfl

/-- The combined finite set of bad places `S₀ ∪ S_χ` for a pure tensor `f` and Hecke character
`χ`, containing `f.support` and all primes dividing `χ.finiteConductor`. -/
def badPlaces (f : FiniteSchwartzBruhat K) (χ : HeckeCharacter K) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  f.support ∪ (finiteConductorModulus χ).support

/-- Defining formula for `FiniteSchwartzBruhat.badPlaces`. -/
theorem badPlaces_def (f : FiniteSchwartzBruhat K) (χ : HeckeCharacter K) :
    f.badPlaces χ = f.support ∪ (finiteConductorModulus χ).support := by
  rfl

/-- Membership characterization for `FiniteSchwartzBruhat.badPlaces`. -/
@[simp]
theorem mem_badPlaces_iff (f : FiniteSchwartzBruhat K) (χ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ f.badPlaces χ ↔ v ∈ f.support ∨ v.asIdeal ∣ χ.finiteConductor := by
  rw [badPlaces_def, Finset.mem_union, mem_support_finiteConductorModulus_iff]

/-- The tensor support `f.support` is contained in `f.badPlaces χ`. -/
theorem support_subset_badPlaces (f : FiniteSchwartzBruhat K) (χ : HeckeCharacter K) :
    f.support ⊆ f.badPlaces χ :=
  Finset.subset_union_left

/-- Outside `f.badPlaces χ`, `f.component v` is spherical. -/
theorem eq_spherical_of_notMem_badPlaces (f : FiniteSchwartzBruhat K) {χ : HeckeCharacter K}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ f.badPlaces χ) :
    f.component v = LocalSchwartzBruhat.spherical v :=
  f.eq_spherical_of_notMem v fun h ↦ hv (f.support_subset_badPlaces χ h)

/-- Outside `f.badPlaces χ`, `χ` is unramified (`χ.conductorExponent v = 0`). -/
theorem conductorExponent_eq_zero_of_notMem_badPlaces (f : FiniteSchwartzBruhat K)
    (χ : HeckeCharacter K) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ f.badPlaces χ) :
    χ.conductorExponent v = 0 := by
  by_contra hne
  exact hv ((mem_badPlaces_iff f χ v).mpr (Or.inr ((χ.dvd_finiteConductor_iff v).mpr hne)))

/-- For any complex norm-power character `‖·‖ ^ s`, `badPlaces` reduces to `f.support`. -/
@[simp]
theorem badPlaces_normPow (f : FiniteSchwartzBruhat K) (s : ℂ) :
    f.badPlaces (HeckeCharacter.normPow K s) = f.support := by
  ext v
  simp only [mem_badPlaces_iff, finiteConductor_normPow, or_iff_left_iff_imp]
  intro hdvd
  exact False.elim (v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hdvd)))

/-- For the trivial Hecke character `1`, `badPlaces` reduces to `f.support`. -/
@[simp]
theorem badPlaces_one (f : FiniteSchwartzBruhat K) :
    f.badPlaces 1 = f.support := by
  simpa using f.badPlaces_normPow 0

end FiniteSchwartzBruhat

end FiniteSchwartzBruhatSpace

/-! ### Part 2: Exact Clearing Identity at All Finite Places -/

section AllPlaceClearing

variable {K : Type*} [Field K] [NumberField K]

/-- At any finite place `v` where a unitary Hecke character `χ` (`χ.shift = 0`) is ramified,
`heckeLocalEulerFactor (componentParam χ s) v = 1`. -/
theorem heckeLocalEulerFactor_componentParam_of_ramified {χ : HeckeCharacter K}
    (hχ : χ.shift = 0) {v : HeightOneSpectrum (𝓞 K)}
    (hram : χ.conductorExponent v ≠ 0) (s : ℂ) :
    heckeLocalEulerFactor (componentParam χ s) v = 1 := by
  have hv_sup : v ∈ (finiteConductorModulus χ).support :=
    (mem_support_finiteConductorModulus_iff χ v).mpr ((χ.dvd_finiteConductor_iff v).mpr hram)
  have hncop : ¬ (finiteConductorModulus χ).IsCoprimeTo v.asIdeal := fun hcop ↦
    (Modulus.isCoprimeTo_iff.mp hcop).2 v hv_sup dvd_rfl
  rw [heckeLocalEulerFactor_componentParam hχ v s,
    heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ hncop]
  simp

/-- **Universal local Euler clearing identity:** for every finite place `v` (unramified or
ramified), `χ.shift = 0`, `0 < s.re`, and `f : LocalSchwartzBruhat K v`,
`localZetaIntegral f (componentParam χ s) * (heckeLocalEulerFactor (componentParam χ s) v)⁻¹`
equals `localZetaCleared f χ s`. -/
theorem localZetaIntegral_componentParam_mul_inv_eulerFactor {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {s : ℂ} (hs : 0 < s.re) :
    localZetaIntegral f (componentParam χ s) *
        (heckeLocalEulerFactor (componentParam χ s) v)⁻¹ =
      localZetaCleared f χ s := by
  by_cases hχv : χ.conductorExponent v = 0
  · have hne : heckeLocalEulerFactor (componentParam χ s) v ≠ 0 :=
      heckeLocalEulerFactor_ne_zero_of_shift_pos (by simp [hχ, hs]) v
    rw [(localZetaIntegral_componentParam_eq f hχ hs).1 hχv, mul_inv_cancel_right₀ hne]
  · rw [(localZetaIntegral_componentParam_eq f hχ hs).2 hχv,
      heckeLocalEulerFactor_componentParam_of_ramified hχ hχv s, inv_one, mul_one]

/-- **Universal local Euler factorization identity:** for every finite place `v` (unramified or
ramified), `χ.shift = 0`, `0 < s.re`, and `f : LocalSchwartzBruhat K v`,
`localZetaIntegral f (componentParam χ s)` equals
`localZetaCleared f χ s * heckeLocalEulerFactor (componentParam χ s) v`. -/
theorem localZetaIntegral_componentParam_eq_cleared_mul_eulerFactor
    {v : HeightOneSpectrum (𝓞 K)}
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ]
    (f : LocalSchwartzBruhat K v) {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {s : ℂ} (hs : 0 < s.re) :
    localZetaIntegral f (componentParam χ s) =
      localZetaCleared f χ s * heckeLocalEulerFactor (componentParam χ s) v := by
  have hne : heckeLocalEulerFactor (componentParam χ s) v ≠ 0 :=
    heckeLocalEulerFactor_ne_zero_of_shift_pos (by simp [hχ, hs]) v
  rw [← localZetaIntegral_componentParam_mul_inv_eulerFactor f hχ hs, inv_mul_cancel_right₀ hne]

end AllPlaceClearing

/-! ### Part 3: Norm-Ordered Partial Zeta Products and Boundary Convergence -/

section PartialProductsAndConvergence

variable {K : Type*} [Field K] [NumberField K]

/-- Norm-ordered finite-place partial zeta product
`∏_{N(v) ≤ N} Z_v(f_v, χ · ‖·‖^s)` attached to a pure tensor `f` and Hecke character `χ`. -/
def finiteZetaPartialProd (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (χ : HeckeCharacter K) (N : ℕ) (s : ℂ) : ℂ :=
  ∏ v ∈ primesLE K N, localZetaIntegral (f.component v) (componentParam χ s)

/-- Defining formula for `finiteZetaPartialProd`. -/
theorem finiteZetaPartialProd_def (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (χ : HeckeCharacter K) (N : ℕ) (s : ℂ) :
    finiteZetaPartialProd f χ N s =
      ∏ v ∈ primesLE K N, localZetaIntegral (f.component v) (componentParam χ s) := by
  rfl

/-- Finite cleared local zeta factor `∏_{v ∈ S} Z_v^{\mathrm{cl}}(f_v, χ, s)` over a finite set
`S` of finite places. -/
def finiteZetaClearedProduct (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ :=
  ∏ v ∈ S, localZetaCleared (f.component v) χ s

/-- Defining formula for `finiteZetaClearedProduct`. -/
theorem finiteZetaClearedProduct_def (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    finiteZetaClearedProduct f χ S s =
      ∏ v ∈ S, localZetaCleared (f.component v) χ s := by
  rfl

/-- Enlarging `S` beyond `f.badPlaces χ` does not change `finiteZetaClearedProduct f χ S s`. -/
theorem finiteZetaClearedProduct_eq_of_subset (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (χ : HeckeCharacter K) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : f.badPlaces χ ⊆ S) (s : ℂ) :
    finiteZetaClearedProduct f χ S s = finiteZetaClearedProduct f χ (f.badPlaces χ) s := by
  refine (Finset.prod_subset hS fun v _ hv_not ↦ ?_).symm
  rw [f.eq_spherical_of_notMem_badPlaces hv_not,
    localZetaCleared_spherical_of_unramified
      (f.conductorExponent_eq_zero_of_notMem_badPlaces χ hv_not)]

private lemma conductorExponent_componentParam_eq_zero {χ : HeckeCharacter K}
    {v : HeightOneSpectrum (𝓞 K)} (hχv : χ.conductorExponent v = 0) (s : ℂ) :
    (componentParam χ s).conductorExponent v = 0 := by
  have hnp : (HeckeCharacter.normPow K s).conductorExponent v = 0 :=
    (HeckeCharacter.finiteConductor_eq_top_iff _).mp (finiteConductor_normPow s) v
  have hle := HeckeCharacter.conductorExponent_mul_le χ (HeckeCharacter.normPow K s) v
  rw [← componentParam_def, hχv, hnp, max_self] at hle
  exact Nat.le_zero.mp hle

/-- Once `N` dominates the norms of all places in `S ⊇ f.badPlaces χ`, `finiteZetaPartialProd`
splits into the finite `S`-place local product times the deleted norm-ordered Euler product. -/
theorem finiteZetaPartialProd_eq_mul_deletedEuler (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 0 < s.re)
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : f.badPlaces χ ⊆ S)
    {N : ℕ} (hN : S.sup (fun v ↦ Ideal.absNorm v.asIdeal) ≤ N) :
    finiteZetaPartialProd f χ N s =
      (∏ v ∈ S, localZetaIntegral (f.component v) (componentParam χ s)) *
        (∏ v ∈ primesLE K N with v ∉ S, heckeLocalEulerFactor (componentParam χ s) v) := by
  rw [finiteZetaPartialProd_def, prod_primesLE_eq_filter_notMem_mul S hN, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hv_notS : v ∉ S := (Finset.mem_filter.mp hv).2
  have hv_notBad : v ∉ f.badPlaces χ := fun h ↦ hv_notS (hS h)
  rw [f.eq_spherical_of_notMem_badPlaces hv_notBad,
    localZetaIntegral_spherical
      (conductorExponent_componentParam_eq_zero
        (f.conductorExponent_eq_zero_of_notMem_badPlaces χ hv_notBad) s)
      (by simp [hχ, hs])]

private lemma LSeries_unitaryHeckeWeight_unitaryPart_componentParam
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (s : ℂ) :
    LSeries (normCoeff K
      (unitaryHeckeWeight (componentParam χ s).unitaryPart
        (HeckeCharacter.shift_unitaryPart _)).toIdealArithmeticFunction)
      ((componentParam χ s).shift : ℂ) =
      LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
  have hshift : (componentParam χ s).shift = s.re := by simp [hχ]
  have hunit : (componentParam χ s).unitaryPart =
      χ * HeckeCharacter.normPow K (Complex.I * s.im) :=
    unitaryPart_componentParam hχ s
  have hwt_aux : ∀ (ψ : HeckeCharacter K) (hψ : ψ.shift = 0),
      ψ = χ * HeckeCharacter.normPow K (Complex.I * s.im) →
      unitaryHeckeWeight ψ hψ =
        UnitaryIdealWeight.normTwist (Complex.I * s.im) (by simp)
          (unitaryHeckeWeight χ hχ) := by
    rintro _ _ rfl
    exact unitaryHeckeWeight_mul_normPow χ hχ s.im
  have hwt := hwt_aux _ (HeckeCharacter.shift_unitaryPart (componentParam χ s)) hunit
  rw [hshift, hwt]
  have hcoeff : normCoeff K
      (UnitaryIdealWeight.normTwist (Complex.I * s.im) (by simp)
        (unitaryHeckeWeight χ hχ)).toIdealArithmeticFunction =
      fun n ↦ normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction n *
        (n : ℂ) ^ (-(Complex.I * s.im)) :=
    funext (UnitaryIdealWeight.normCoeff_normTwist (Complex.I * s.im) (by simp) _)
  rw [hcoeff, TauCeti.LSeries.LSeries_mul_natCast_cpow_neg]
  congr 1
  apply Complex.ext <;> simp

/-- **Unconditional product formula on `Re s > 1`:** for `χ.shift = 0` and `1 < s.re`, the local
zeta integrals `localZetaIntegral (f.component v) (componentParam χ s)` multiply unconditionally to
`finiteZetaClearedProduct f χ (f.badPlaces χ) s * L(χ, s)`. -/
theorem hasProd_finiteLocalZeta_of_one_lt_re (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        localZetaIntegral (f.component v) (componentParam χ s))
      (finiteZetaClearedProduct f χ (f.badPlaces χ) s *
        LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s) := by
  let S := f.badPlaces χ
  have hσ : 1 < (componentParam χ s).shift := by simp [hχ, hs]
  have haway := hasProd_heckeLocalEulerFactor_away_of_one_lt_shift hσ S
  rw [LSeries_unitaryHeckeWeight_unitaryPart_componentParam hχ s] at haway
  have hS : HasProd
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        if v ∈ S then localZetaIntegral (f.component v) (componentParam χ s) else 1)
      (∏ v ∈ S, localZetaIntegral (f.component v) (componentParam χ s)) := by
    have h := hasProd_prod_of_ne_finset_one (s := S) (L := SummationFilter.unconditional _)
      (f := fun v ↦ if v ∈ S then localZetaIntegral (f.component v) (componentParam χ s) else 1)
      fun v hv ↦ by simp [hv]
    rwa [Finset.prod_ite_mem, Finset.inter_self] at h
  have hfun : ∀ v : HeightOneSpectrum (𝓞 K),
      localZetaIntegral (f.component v) (componentParam χ s) =
        (if v ∈ S then localZetaIntegral (f.component v) (componentParam χ s) else 1) *
          (@ite ℂ (v ∈ S) (Classical.propDecidable (v ∈ S)) 1
            (heckeLocalEulerFactor (componentParam χ s) v)) := by
    intro v
    by_cases hv : v ∈ S
    · simp [hv]
    · simp only [hv, ↓reduceIte, one_mul]
      rw [f.eq_spherical_of_notMem_badPlaces hv,
        localZetaIntegral_spherical
          (conductorExponent_componentParam_eq_zero
            (f.conductorExponent_eq_zero_of_notMem_badPlaces χ hv) s)
          (zero_lt_one.trans hσ)]
  have hprod := (hS.mul haway).congr_fun hfun
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hlim :
      (∏ v ∈ S, localZetaIntegral (f.component v) (componentParam χ s)) *
        (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s *
          ∏ v ∈ S, (heckeLocalEulerFactor (componentParam χ s) v)⁻¹) =
      finiteZetaClearedProduct f χ S s *
        LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s := by
    have hcl :
        (∏ v ∈ S, localZetaIntegral (f.component v) (componentParam χ s)) *
          ∏ v ∈ S, (heckeLocalEulerFactor (componentParam χ s) v)⁻¹ =
        finiteZetaClearedProduct f χ S s := by
      rw [← Finset.prod_mul_distrib, finiteZetaClearedProduct_def]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      exact localZetaIntegral_componentParam_mul_inv_eulerFactor (f.component v) hχ hs0
    rw [← hcl]
    ring
  rwa [hlim] at hprod

private lemma continuous_finiteZetaPartialProd_vertical (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (N : ℕ) :
    Continuous (fun t : ℝ ↦ finiteZetaPartialProd f χ N (1 + I * t)) := by
  simp_rw [finiteZetaPartialProd_def]
  refine continuous_finsetProd _ fun v _ ↦ ?_
  have hc := continuousOn_localZetaIntegral_componentParam (f.component v) hχ
  exact hc.comp_continuous (by fun_prop) fun t ↦ by simp

private lemma tendstoUniformlyOn_finiteZetaPartialProd_of_euler
    (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : f.badPlaces χ ⊆ S)
    {L : ℝ → ℂ} {K₀ : Set ℝ} (hK : IsCompact K₀)
    (heuler : TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦ ∏ v ∈ primesLE K N with v ∉ S,
        heckeLocalEulerFactor (componentParam χ (1 + I * t)) v)
      (fun t : ℝ ↦ L t * ∏ v ∈ S, (heckeLocalEulerFactor (componentParam χ (1 + I * t)) v)⁻¹)
      atTop K₀) :
    TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦ finiteZetaPartialProd f χ N (1 + I * t))
      (fun t : ℝ ↦ finiteZetaClearedProduct f χ S (1 + I * t) * L t)
      atTop K₀ := by
  let gS : ℝ → ℂ := fun t ↦
    ∏ v ∈ S, localZetaIntegral (f.component v) (componentParam χ (1 + I * t))
  have hgS_cont : Continuous gS := by
    refine continuous_finsetProd _ fun v _ ↦ ?_
    exact (continuousOn_localZetaIntegral_componentParam (f.component v) hχ).comp_continuous
      (by fun_prop) fun t ↦ by simp
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hgS_cont.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bd : ∀ t ∈ K₀, ‖gS t‖ ≤ M := fun t ht ↦ (hM₀ t ht).trans (le_max_left _ _)
  let N₀ : ℕ := S.sup (fun v ↦ Ideal.absNorm v.asIdeal)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop N₀,
      (Metric.tendstoUniformlyOn_iff.mp heuler) (ε / M) (div_pos hε hM_pos)]
    with N hN hEu t ht
  have hsplit := finiteZetaPartialProd_eq_mul_deletedEuler f hχ (by simp : 0 < ((1 : ℂ) + I * t).re)
    hS hN
  have hlim_eq : finiteZetaClearedProduct f χ S (1 + I * t) * L t =
      gS t * (L t * ∏ v ∈ S, (heckeLocalEulerFactor (componentParam χ (1 + I * t)) v)⁻¹) := by
    have hcl : finiteZetaClearedProduct f χ S (1 + I * t) =
        gS t * ∏ v ∈ S, (heckeLocalEulerFactor (componentParam χ (1 + I * t)) v)⁻¹ := by
      rw [finiteZetaClearedProduct_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      exact (localZetaIntegral_componentParam_mul_inv_eulerFactor (f.component v) hχ
        (by simp : 0 < ((1 : ℂ) + I * t).re)).symm
    rw [hcl]
    ring
  rw [hlim_eq, hsplit, dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
  calc ‖gS t‖ *
        dist (L t * ∏ v ∈ S, (heckeLocalEulerFactor (componentParam χ (1 + I * t)) v)⁻¹)
          (∏ v ∈ primesLE K N with v ∉ S,
            heckeLocalEulerFactor (componentParam χ (1 + I * t)) v)
      ≤ M * dist (L t * ∏ v ∈ S, (heckeLocalEulerFactor (componentParam χ (1 + I * t)) v)⁻¹)
          (∏ v ∈ primesLE K N with v ∉ S,
            heckeLocalEulerFactor (componentParam χ (1 + I * t)) v) :=
        mul_le_mul_of_nonneg_right (hM_bd t ht) dist_nonneg
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hEu t ht) hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- **Uniform-on-compacts boundary convergence for non-norm-power unitary characters:**
for a unitary Hecke character `χ` nontrivial on `C_K¹` and any analytic continuation `L_f` of its
Hecke `L`-series to `Re s > 0`, the norm-ordered finite-place partial zeta products converge
uniformly on every compact set `K₀ ⊆ ℝ` along `1 + I * t`. -/
theorem tendstoUniformlyOn_finiteZetaPartialProd_of_not_restrictsTrivially
    (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (hnt : ¬ restrictsTriviallyOnNormOne χ)
    {L_f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ L_f {s : ℂ | 0 < s.re})
    (hf_eq : Set.EqOn L_f
      (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re})
    {K₀ : Set ℝ} (hK : IsCompact K₀) :
    TendstoUniformlyOn (fun (N : ℕ) (t : ℝ) ↦ finiteZetaPartialProd f χ N (1 + I * t))
      (fun t : ℝ ↦ finiteZetaClearedProduct f χ (f.badPlaces χ) (1 + I * t) * L_f (1 + I * t))
      atTop K₀ := by
  have hne := (not_restrictsTriviallyOnNormOne_iff_forall_ne_normPow_I hχ).mp hnt
  have hconv := tendstoUniformlyOn_orderedEulerProduct_unitaryHecke hχ hne hf_an hf_eq
    (f.badPlaces χ) hK
  refine tendstoUniformlyOn_finiteZetaPartialProd_of_euler f hχ Subset.rfl hK ?_
  refine (hconv.congr_right fun t _ ↦ ?_).congr (Eventually.of_forall fun N t _ ↦ ?_)
  · congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [heckeLocalEulerFactor_componentParam hχ v (1 + I * t), inv_inv, val_unitaryHeckeWeight]
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [heckeLocalEulerFactor_componentParam hχ v (1 + I * t), val_unitaryHeckeWeight]

/-- Continuity on `ℝ` of the finite-place boundary zeta limit along `1 + I * t` for a unitary
Hecke character nontrivial on `C_K¹`. -/
theorem continuous_finiteZetaLimit_of_not_restrictsTrivially
    (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (hnt : ¬ restrictsTriviallyOnNormOne χ)
    {L_f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ L_f {s : ℂ | 0 < s.re})
    (hf_eq : Set.EqOn L_f
      (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re}) :
    Continuous (fun t : ℝ ↦
      finiteZetaClearedProduct f χ (f.badPlaces χ) (1 + I * t) * L_f (1 + I * t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hconv := tendstoUniformlyOn_finiteZetaPartialProd_of_not_restrictsTrivially
    f hχ hnt hf_an hf_eq (isCompact_Icc (a := t - 1) (b := t + 1))
  have hcont : ContinuousOn
      (fun u : ℝ ↦
        finiteZetaClearedProduct f χ (f.badPlaces χ) (1 + I * u) * L_f (1 + I * u))
      (Set.Icc (t - 1) (t + 1)) :=
    hconv.continuousOn (Eventually.of_forall fun N ↦
      (continuous_finiteZetaPartialProd_vertical f hχ N).continuousOn).frequently
  exact hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Existence form of uniform-on-compacts boundary convergence for every unitary Hecke character
`χ` nontrivial on `C_K¹`, bundling the analytic continuation `L_f` and limit continuity. -/
theorem exists_analyticOnNhd_tendstoUniformlyOn_finiteZetaPartialProd
    (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (hnt : ¬ restrictsTriviallyOnNormOne χ) :
    ∃ L_f : ℂ → ℂ, AnalyticOnNhd ℂ L_f {s : ℂ | 0 < s.re} ∧
      Set.EqOn L_f
        (LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction))
        {s : ℂ | 1 < s.re} ∧
      Continuous (fun t : ℝ ↦
        finiteZetaClearedProduct f χ (f.badPlaces χ) (1 + I * t) * L_f (1 + I * t)) ∧
      ∀ {K₀ : Set ℝ}, IsCompact K₀ →
        TendstoUniformlyOn (fun (N : ℕ) (t : ℝ) ↦ finiteZetaPartialProd f χ N (1 + I * t))
          (fun t : ℝ ↦ finiteZetaClearedProduct f χ (f.badPlaces χ) (1 + I * t) * L_f (1 + I * t))
          atTop K₀ := by
  have hne := (not_restrictsTriviallyOnNormOne_iff_forall_ne_normPow_I hχ).mp hnt
  obtain ⟨L_f, hf_an, hf_eq⟩ := exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hne
  exact ⟨L_f, hf_an, hf_eq,
    continuous_finiteZetaLimit_of_not_restrictsTrivially f hχ hnt hf_an hf_eq,
    fun hK ↦ tendstoUniformlyOn_finiteZetaPartialProd_of_not_restrictsTrivially
      f hχ hnt hf_an hf_eq hK⟩

private lemma heckeLocalEulerFactor_componentParam_normPow_I
    (x₀ : ℝ) (v : HeightOneSpectrum (𝓞 K)) (t : ℝ) :
    heckeLocalEulerFactor (componentParam (HeckeCharacter.normPow K (I * x₀)) (1 + I * t)) v =
      (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(1 + I * ((t + x₀ : ℝ) : ℂ))))⁻¹ := by
  rw [componentParam_def, ← HeckeCharacter.normPow_add, heckeLocalEulerFactor_normPow]
  congr 3
  push_cast
  ring

/-- **Uniform-on-compacts boundary convergence on the principal component away from `s = 1`:**
for any `x₀ : ℝ`, pure tensor `f`, and compact `K₀ ⊆ ℝ` with `-x₀ ∉ K₀`, the norm-ordered partial
zeta products at `‖·‖^{i x₀} · ‖·‖^{1 + i t}` converge uniformly on `K₀` to
`finiteZetaClearedProduct f (normPow K (I * x₀)) f.support (1 + I * t) * ζ_K(1 + i(t + x₀))`. -/
theorem tendstoUniformlyOn_finiteZetaPartialProd_normPow_I
    (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (x₀ : ℝ) {K₀ : Set ℝ} (hK : IsCompact K₀) (hx₀ : -x₀ ∉ K₀) :
    TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦
        finiteZetaPartialProd f (HeckeCharacter.normPow K (I * x₀)) N (1 + I * t))
      (fun t : ℝ ↦
        finiteZetaClearedProduct f (HeckeCharacter.normPow K (I * x₀)) f.support (1 + I * t) *
          dedekindZetaC K (1 + I * (t + x₀)))
      atTop K₀ := by
  have hχ : (HeckeCharacter.normPow K (I * x₀)).shift = 0 := by simp
  have hbad : f.badPlaces (HeckeCharacter.normPow K (I * x₀)) ⊆ f.support := by simp
  have hconv := tendstoUniformlyOn_orderedEulerProduct_dedekindZetaC_shift (K := K) x₀ f.support
    hK hx₀
  have hmain := tendstoUniformlyOn_finiteZetaPartialProd_of_euler f hχ hbad hK <| by
    refine (hconv.congr_right fun t _ ↦ ?_).congr (Eventually.of_forall fun N t _ ↦ ?_)
    · congr 1
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [heckeLocalEulerFactor_componentParam_normPow_I x₀ v t, inv_inv]
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [heckeLocalEulerFactor_componentParam_normPow_I x₀ v t]
  refine hmain.congr_right fun t _ ↦ ?_
  push_cast
  rfl

/-- Uniform-on-compacts boundary convergence on any compact subset of the relative one-line slice
`(Set.Ioo (-A - x₀) (A - x₀))ᶜ` when `0 < A`. -/
theorem tendstoUniformlyOn_finiteZetaPartialProd_normPow_I_compl_Ioo
    (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (x₀ : ℝ) {A : ℝ} (hA : 0 < A) {K₀ : Set ℝ} (hK : IsCompact K₀)
    (hsub : K₀ ⊆ (Set.Ioo (-A - x₀) (A - x₀))ᶜ) :
    TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦
        finiteZetaPartialProd f (HeckeCharacter.normPow K (I * x₀)) N (1 + I * t))
      (fun t : ℝ ↦
        finiteZetaClearedProduct f (HeckeCharacter.normPow K (I * x₀)) f.support (1 + I * t) *
          dedekindZetaC K (1 + I * (t + x₀)))
      atTop K₀ :=
  tendstoUniformlyOn_finiteZetaPartialProd_normPow_I f x₀ hK
    fun hmem ↦ hsub hmem ⟨by linarith, by linarith⟩

/-- Continuity of the principal-component boundary zeta limit on `{t : ℝ | t ≠ -x₀}`. -/
theorem continuousOn_finiteZetaLimit_normPow_I (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (x₀ : ℝ) :
    ContinuousOn
      (fun t : ℝ ↦
        finiteZetaClearedProduct f (HeckeCharacter.normPow K (I * x₀)) f.support (1 + I * t) *
          dedekindZetaC K (1 + I * (t + x₀)))
      {t : ℝ | t ≠ -x₀} := by
  intro t ht
  have hχ : (HeckeCharacter.normPow K (I * x₀)).shift = 0 := by simp
  have hpos : 0 < |t + x₀| := abs_pos.mpr fun h ↦ ht (by linarith)
  set δ : ℝ := |t + x₀| / 2
  have hδ : 0 < δ := half_pos hpos
  have hx₀ : -x₀ ∉ Set.Icc (t - δ) (t + δ) := fun hmem ↦ by
    have h1 : |(-x₀) - t| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    have h2 : |(-x₀) - t| = |t + x₀| := by rw [← abs_neg]; ring_nf
    dsimp only [δ] at h1
    linarith
  have hconv := tendstoUniformlyOn_finiteZetaPartialProd_normPow_I f x₀ isCompact_Icc hx₀
  have hcont : ContinuousOn
      (fun u : ℝ ↦
        finiteZetaClearedProduct f (HeckeCharacter.normPow K (I * x₀)) f.support (1 + I * u) *
          dedekindZetaC K (1 + I * (u + x₀)))
      (Set.Icc (t - δ) (t + δ)) :=
    hconv.continuousOn (Eventually.of_forall fun N ↦
      (continuous_finiteZetaPartialProd_vertical f hχ N).continuousOn).frequently
  exact (hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

/-- Continuity of the principal-component boundary zeta limit on the relative one-line slice
`(Set.Ioo (-A - x₀) (A - x₀))ᶜ` for `0 < A`. -/
theorem continuousOn_finiteZetaLimit_normPow_I_compl_Ioo (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (x₀ : ℝ) {A : ℝ} (hA : 0 < A) :
    ContinuousOn
      (fun t : ℝ ↦
        finiteZetaClearedProduct f (HeckeCharacter.normPow K (I * x₀)) f.support (1 + I * t) *
          dedekindZetaC K (1 + I * (t + x₀)))
      (Set.Ioo (-A - x₀) (A - x₀))ᶜ :=
  (continuousOn_finiteZetaLimit_normPow_I f x₀).mono fun _ ht hmem ↦
    ht (hmem ▸ ⟨by linarith, by linarith⟩)

end PartialProductsAndConvergence

/-! ### Part 4: Entire Cleared Finite Factor and S-Place Vertical-Strip Regularization -/

section VerticalStripRegularization

variable {K : Type*} [Field K] [NumberField K]

/-- The finite cleared product `finiteZetaClearedProduct f χ S` is entire on `ℂ`. -/
theorem differentiable_finiteZetaClearedProduct (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Differentiable ℂ (finiteZetaClearedProduct f χ S) := by
  change Differentiable ℂ (fun s : ℂ ↦ ∏ v ∈ S, localZetaCleared (f.component v) χ s)
  exact Differentiable.fun_finsetProd fun v _ ↦ differentiable_localZetaCleared (f.component v) χ

/-- All complex derivatives of `finiteZetaClearedProduct f χ S` are uniformly bounded on every
closed vertical strip `a ≤ Re s ≤ b`. -/
theorem isVerticalStripDerivBoundedOn_finiteZetaClearedProduct (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) (a b : ℝ) :
    IsVerticalStripDerivBoundedOn (finiteZetaClearedProduct f χ S) a b := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : finiteZetaClearedProduct f χ ∅ = fun _ ↦ (1 : ℂ) :=
      funext fun s ↦ by simp [finiteZetaClearedProduct_def]
    rw [h1]
    exact isVerticalStripDerivBoundedOn_const 1 a b
  | insert v S hv ih =>
    have hsplit : finiteZetaClearedProduct f χ (insert v S) =
        fun s ↦ localZetaCleared (f.component v) χ s * finiteZetaClearedProduct f χ S s :=
      funext fun s ↦ by
        simp only [finiteZetaClearedProduct_def, Finset.prod_insert hv]
    rw [hsplit]
    exact (isVerticalStripDerivBoundedOn_localZetaCleared (f.component v) χ a b).mul
      (differentiable_localZetaCleared (f.component v) χ)
      (differentiable_finiteZetaClearedProduct f χ S) ih

/-- `finiteZetaClearedProduct f χ S` has polynomial vertical-strip growth on every closed vertical
strip `a ≤ Re s ≤ b`. -/
theorem isVerticalStripPolyGrowthOn_finiteZetaClearedProduct (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) (a b : ℝ) :
    IsVerticalStripPolyGrowthOn (finiteZetaClearedProduct f χ S) a b :=
  (isVerticalStripDerivBoundedOn_finiteZetaClearedProduct f χ S a b).polyGrowth

/-- **Global S-place clearing and pole-cancellation identity on the principal component:**
on `{s : ℂ | 0 < s.re ∧ s ≠ 1}`, clearing the local zeta integrals over `S` against the inverse
Euler factors `(1 - N(v)^{-s})` and multiplying `(s - 1) ζ_K(s)` matches `finiteZetaClearedProduct`
and `dedekindZetaRegularized`. -/
theorem globalRegularized_principal_eq (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p : Polynomial ℂ) (Z_inf : ℂ → ℂ)
    {s : ℂ} (hs_re : 0 < s.re) (hs_ne : s ≠ 1) :
    Z_inf s * (∏ v ∈ S, localZetaIntegral (f.component v) (HeckeCharacter.normPow K s)) *
        (∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) * p.eval s * s *
        ((s - 1) * dedekindZetaC K s) =
      Z_inf s * finiteZetaClearedProduct f 1 S s * p.eval s * s * dedekindZetaRegularized K s := by
  have hprod :
      (∏ v ∈ S, localZetaIntegral (f.component v) (HeckeCharacter.normPow K s)) *
        (∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
      finiteZetaClearedProduct f 1 S s := by
    rw [← Finset.prod_mul_distrib, finiteZetaClearedProduct_def]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hc : componentParam (1 : HeckeCharacter K) s = HeckeCharacter.normPow K s := by
      simp [componentParam_def]
    have he := localZetaIntegral_componentParam_mul_inv_eulerFactor (f.component v)
      (K := K) HeckeCharacter.shift_one hs_re
    rwa [hc, heckeLocalEulerFactor_normPow, inv_inv] at he
  rw [mul_assoc (Z_inf s), hprod, dedekindZetaRegularized_of_ne_one K hs_ne]

/-- **Subset form of the global S-place regularization identity:** when `f.support ⊆ S` and
`0 < s.re ∧ s ≠ 1`, the cleared finite factor over `S` collapses to `f.support`. -/
theorem globalRegularized_principal_eq_of_subset (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : f.support ⊆ S)
    (p : Polynomial ℂ) (Z_inf : ℂ → ℂ) {s : ℂ} (hs_re : 0 < s.re) (hs_ne : s ≠ 1) :
    Z_inf s * (∏ v ∈ S, localZetaIntegral (f.component v) (HeckeCharacter.normPow K s)) *
        (∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) * p.eval s * s *
        ((s - 1) * dedekindZetaC K s) =
      Z_inf s * finiteZetaClearedProduct f 1 f.support s * p.eval s * s *
        dedekindZetaRegularized K s := by
  rw [globalRegularized_principal_eq f S p Z_inf hs_re hs_ne,
    finiteZetaClearedProduct_eq_of_subset f 1 (by simpa using hS) s,
    FiniteSchwartzBruhat.badPlaces_one]

/-- **S-place vertical-strip Schwartz regularization theorem:** if `Z_inf` has rapid vertical
decay on `a ≤ Re s ≤ b`, then so does the regularized global principal product
`Z_inf s * finiteZetaClearedProduct f 1 S s * p.eval s * s * dedekindZetaRegularized K s`. -/
theorem isVerticalStripSchwartzOn_globalRegularized_principal (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p : Polynomial ℂ) {Z_inf : ℂ → ℂ} {a b : ℝ}
    (hZ : IsVerticalStripSchwartzOn Z_inf a b) :
    IsVerticalStripSchwartzOn
      (fun s ↦ Z_inf s * finiteZetaClearedProduct f 1 S s * p.eval s * s *
        dedekindZetaRegularized K s)
      a b :=
  (((hZ.mul_polyGrowth
    (isVerticalStripPolyGrowthOn_finiteZetaClearedProduct f 1 S a b)).mul_polyGrowth
    (isVerticalStripPolyGrowthOn_polynomial_eval p a b)).mul_polyGrowth
    (isVerticalStripPolyGrowthOn_id a b)).mul_polyGrowth
    (isVerticalStripPolyGrowthOn_dedekindZetaRegularized K a b)

/-- **Uniform S-place vertical-strip Schwartz regularization theorem:** if a family `Z_inf i`
has uniform rapid vertical decay across `i ∈ B` on `a ≤ Re s ≤ b`, then so does the regularized
global principal family. -/
theorem isUniformVerticalStripSchwartzOn_globalRegularized_principal
    {ι : Type*} (f : FiniteSchwartzBruhat K)
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)ˣ]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)ˣ]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p : Polynomial ℂ)
    {Z_inf : ι → ℂ → ℂ} {B : Set ι} {a b : ℝ}
    (hZ : IsUniformVerticalStripSchwartzOn Z_inf B a b) :
    IsUniformVerticalStripSchwartzOn
      (fun i s ↦ Z_inf i s * finiteZetaClearedProduct f 1 S s * p.eval s * s *
        dedekindZetaRegularized K s)
      B a b :=
  (((hZ.mul_polyGrowth
    (isVerticalStripPolyGrowthOn_finiteZetaClearedProduct f 1 S a b)).mul_polyGrowth
    (isVerticalStripPolyGrowthOn_polynomial_eval p a b)).mul_polyGrowth
    (isVerticalStripPolyGrowthOn_id a b)).mul_polyGrowth
    (isVerticalStripPolyGrowthOn_dedekindZetaRegularized K a b)

end VerticalStripRegularization

/-! ### Part 5: Concrete Witnesses on `ℚ` -/

section RatWitnesses

/-- **Spherical witness on `ℚ`:** for `f = FiniteSchwartzBruhat.spherical ℚ`, `x₀ = 0`, `A = 1`,
and `K₀ = Set.Icc 1 2`, the norm-ordered partial zeta products
`finiteZetaPartialProd f 1 N (1 + I * t)` converge uniformly on `K₀` to
`dedekindZetaC ℚ (1 + I * t)`. -/
theorem tendstoUniformlyOn_finiteZetaPartialProd_rat_spherical_witness
    (instM : ∀ v : HeightOneSpectrum (𝓞 ℚ), MeasurableSpace (v.adicCompletion ℚ)ˣ)
    [∀ v : HeightOneSpectrum (𝓞 ℚ), @BorelSpace (v.adicCompletion ℚ)ˣ _ (instM v)] :
    Set.Icc (1 : ℝ) 2 ⊆ (Set.Ioo (-1 - 0 : ℝ) (1 - 0))ᶜ ∧
      TendstoUniformlyOn
        (fun (N : ℕ) (t : ℝ) ↦
          finiteZetaPartialProd (FiniteSchwartzBruhat.spherical ℚ) 1 N (1 + I * t))
        (fun t : ℝ ↦ dedekindZetaC ℚ (1 + I * t))
        atTop (Set.Icc (1 : ℝ) 2) := by
  let _ := instM
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ (Set.Ioo (-1 - 0 : ℝ) (1 - 0))ᶜ :=
    fun t ht hmem ↦ by linarith [ht.1, hmem.2]
  refine ⟨hsub, ?_⟩
  have hconv := tendstoUniformlyOn_finiteZetaPartialProd_normPow_I_compl_Ioo
    (FiniteSchwartzBruhat.spherical ℚ) (x₀ := 0) (A := 1) zero_lt_one isCompact_Icc hsub
  have hnorm0 : HeckeCharacter.normPow ℚ (I * (0 : ℝ)) = 1 := by simp
  refine (hconv.congr_right fun t _ ↦ ?_).congr (Eventually.of_forall fun N t _ ↦ ?_)
  · simp [finiteZetaClearedProduct_def]
  · rw [hnorm0]

/-- **Non-spherical witness on `ℚ`:** embedding the non-spherical local test function at the prime
`v₀` above `2` via `FiniteSchwartzBruhat.single` yields a non-spherical pure tensor `f` whose
cleared product is `1 - 2 ^ (-s)`, whose partial products converge uniformly on `Set.Icc 1 2` to
`(1 - 2 ^ (-(1 + I * t))) * dedekindZetaC ℚ (1 + I * t)`, and whose Gaussian-weighted
regularized product is vertical-strip Schwartz on `1 / 2 ≤ Re s ≤ 2`. -/
theorem exists_nonSpherical_finiteZeta_rat_witness
    (instM : ∀ v : HeightOneSpectrum (𝓞 ℚ), MeasurableSpace (v.adicCompletion ℚ)ˣ)
    [∀ v : HeightOneSpectrum (𝓞 ℚ), @BorelSpace (v.adicCompletion ℚ)ˣ _ (instM v)] :
    ∃ (v₀ : HeightOneSpectrum (𝓞 ℚ)) (f : FiniteSchwartzBruhat ℚ),
      Ideal.absNorm v₀.asIdeal = 2 ∧
      f ≠ FiniteSchwartzBruhat.spherical ℚ ∧
      (∀ s : ℂ, 0 < s.re →
        finiteZetaClearedProduct f 1 f.support s = 1 - (2 : ℂ) ^ (-s)) ∧
      TendstoUniformlyOn
        (fun (N : ℕ) (t : ℝ) ↦ finiteZetaPartialProd f 1 N (1 + I * t))
        (fun t : ℝ ↦ (1 - (2 : ℂ) ^ (-(1 + I * t))) * dedekindZetaC ℚ (1 + I * t))
        atTop (Set.Icc (1 : ℝ) 2) ∧
      IsVerticalStripSchwartzOn
        (fun s ↦
          mellin (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)) s *
            finiteZetaClearedProduct f 1 {v₀} s * (1 : Polynomial ℂ).eval s * s *
            dedekindZetaRegularized ℚ s)
        (1 / 2) 2 := by
  let _ := instM
  obtain ⟨v₀, hv₀⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  obtain ⟨g, -, hg_ne, hg_int⟩ := localZetaIntegral_rat_nonSpherical_witness v₀
  let f : FiniteSchwartzBruhat ℚ := FiniteSchwartzBruhat.single v₀ g
  have hf_ne : f ≠ FiniteSchwartzBruhat.spherical ℚ := fun h ↦ by
    have h0 := congrArg (fun φ : FiniteSchwartzBruhat ℚ ↦ φ.component v₀) h
    rw [FiniteSchwartzBruhat.single_component_self,
      FiniteSchwartzBruhat.spherical_component] at h0
    exact hg_ne h0
  have hcl : ∀ s : ℂ, 0 < s.re →
      finiteZetaClearedProduct f 1 f.support s = 1 - (2 : ℂ) ^ (-s) := by
    intro s hs
    have hc : componentParam (1 : HeckeCharacter ℚ) s = HeckeCharacter.normPow ℚ s := by
      simp [componentParam_def]
    rw [finiteZetaClearedProduct_def]
    simp only [f, FiniteSchwartzBruhat.single_support, Finset.prod_singleton,
      FiniteSchwartzBruhat.single_component_self]
    rw [← localZetaIntegral_componentParam_mul_inv_eulerFactor g HeckeCharacter.shift_one hs,
      hc, hg_int s hs, one_mul, heckeLocalEulerFactor_normPow, inv_inv, hv₀]
    norm_num
  have hconv0 := tendstoUniformlyOn_finiteZetaPartialProd_normPow_I_compl_Ioo
    f (x₀ := 0) (A := 1) zero_lt_one (isCompact_Icc (a := (1 : ℝ)) (b := 2))
    (fun t (ht : t ∈ Set.Icc (1 : ℝ) 2) hmem ↦ by linarith [ht.1, hmem.2])
  have hnorm0 : HeckeCharacter.normPow ℚ (I * (0 : ℝ)) = 1 := by simp
  have hconv : TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) ↦ finiteZetaPartialProd f 1 N (1 + I * t))
      (fun t : ℝ ↦ (1 - (2 : ℂ) ^ (-(1 + I * t))) * dedekindZetaC ℚ (1 + I * t))
      atTop (Set.Icc (1 : ℝ) 2) := by
    refine (hconv0.congr_right fun t _ ↦ ?_).congr (Eventually.of_forall fun N t _ ↦ ?_)
    · rw [hnorm0, hcl (1 + I * t) (by simp)]
      simp
    · rw [hnorm0]
  have hsch := isVerticalStripSchwartzOn_globalRegularized_principal f {v₀} 1
    (isVerticalStripSchwartzOn_mellin_schwartz
      (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)) (a := 1 / 2) (b := 2)
      (by norm_num))
  exact ⟨v₀, f, hv₀, hf_ne, hcl, hconv, hsch⟩

/-- **Ramified non-norm-power witness on `ℚ`:** for the odd quadratic Dirichlet character modulo `4`
and `f = FiniteSchwartzBruhat.spherical ℚ`, `χ` is nontrivial on `C_ℚ¹` and ramified at `v₀` above
`2`, so the cleared finite factor vanishes identically and `finiteZetaPartialProd` converges
uniformly to `0` on every compact subset of `ℝ`. -/
theorem exists_ramified_finiteZeta_rat_witness
    (instM : ∀ v : HeightOneSpectrum (𝓞 ℚ), MeasurableSpace (v.adicCompletion ℚ)ˣ)
    [∀ v : HeightOneSpectrum (𝓞 ℚ), @BorelSpace (v.adicCompletion ℚ)ˣ _ (instM v)] :
    ∃ (χ : HeckeCharacter ℚ),
      χ.shift = 0 ∧ ¬ restrictsTriviallyOnNormOne χ ∧
      (∀ s : ℂ, finiteZetaClearedProduct (FiniteSchwartzBruhat.spherical ℚ) χ
        ((FiniteSchwartzBruhat.spherical ℚ).badPlaces χ) s = 0) ∧
      ∀ {K₀ : Set ℝ}, IsCompact K₀ →
        TendstoUniformlyOn
          (fun (N : ℕ) (t : ℝ) ↦
            finiteZetaPartialProd (FiniteSchwartzBruhat.spherical ℚ) χ N (1 + I * t))
          (fun _ : ℝ ↦ 0) atTop K₀ := by
  let _ := instM
  obtain ⟨v₀, χ, _, hshift, hram, _⟩ := exists_ramified_localZetaIntegral_rat_witness
  have hnt : ¬ restrictsTriviallyOnNormOne χ := by
    intro htriv
    obtain ⟨x, rfl⟩ := (unitary_eq_normPow_I_iff_restrictsTriviallyOnNormOne hshift).mpr htriv
    have h0 : (HeckeCharacter.normPow ℚ (I * x)).conductorExponent v₀ = 0 :=
      (HeckeCharacter.finiteConductor_eq_top_iff _).mp (finiteConductor_normPow _) v₀
    exact hram h0
  have hbad_v₀ : v₀ ∈ (FiniteSchwartzBruhat.spherical ℚ).badPlaces χ :=
    (FiniteSchwartzBruhat.mem_badPlaces_iff _ χ v₀).mpr
      (Or.inr ((χ.dvd_finiteConductor_iff v₀).mpr hram))
  have hcl_zero : ∀ s : ℂ, finiteZetaClearedProduct (FiniteSchwartzBruhat.spherical ℚ) χ
      ((FiniteSchwartzBruhat.spherical ℚ).badPlaces χ) s = 0 := fun s ↦ by
    rw [finiteZetaClearedProduct_def]
    refine Finset.prod_eq_zero hbad_v₀ ?_
    rw [FiniteSchwartzBruhat.spherical_component, localZetaCleared_spherical_of_ramified hram]
  obtain ⟨_, _, _, _, hconv⟩ := exists_analyticOnNhd_tendstoUniformlyOn_finiteZetaPartialProd
    (FiniteSchwartzBruhat.spherical ℚ) hshift hnt
  refine ⟨χ, hshift, hnt, hcl_zero, fun {K₀} hK ↦ ?_⟩
  exact (hconv hK).congr_right fun t _ ↦ by
    dsimp only
    rw [hcl_zero (1 + I * t), zero_mul]

end RatWitnesses

end IdelicZeta

