/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.AdelicCharacter
public import PaperLib.NumberTheory.AdelicTheta.AdelicFourier
public import PaperLib.NumberTheory.AdelicTheta.UnramifiedCharacter
public import PaperLib.NumberTheory.AdelicTheta.ThetaEstimates
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.FractionalIdeal.Basic
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LFunctions.Theta.Inversion
import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Dirichlet

/-!
# Vanishing Adelic Schwartz–Bruhat Functions, Global Adelic Gaussians, and Concrete Characters

For a number field `K`, under standard Lean axioms, this module constructs canonical global adelic
Schwartz–Bruhat test functions, connects the global adelic theta series of the canonical Gaussian
to the classical lattice theta function, produces an explicit nonzero vanishing test function whose
theta series is nonzero, and embeds finite-order Hecke and ray class characters into the unitary
and norm-one idele-class character groups.

## Main declarations

* `NumberField.AdelicTheta.Global.AdelicSchwartz.vanishingSubmodule`: the `ℂ`-submodule of global
  adelic Schwartz–Bruhat functions vanishing together with their Fourier transform at `0`, stable
  under `adelicFourier`, `AdelicSchwartz.mulAction`, and `oneParamDeriv`.
* `NumberField.AdelicTheta.Global.radialVanishingOperator`: the `ℂ`-linear operator `∂_γ + ∂_γ²`
  along `γ = radialIdele K`, mapping `AdelicSchwartz K` into
  `AdelicSchwartz.vanishingSubmodule K`.
* `NumberField.AdelicTheta.Global.adelicGaussian`: the canonical global adelic Gaussian, with
  `adelicTheta_adelicGaussian_radialIdeleClassSection` identifying its theta series along
  `radialIdeleClassSection K` with `TauCeti.LFunctions.latticeTheta - 1`.
* `NumberField.AdelicTheta.Global.adelicVanishingGaussian`: the image of `adelicGaussian K` under
  `radialVanishingOperator K`, proving `exists_mem_vanishingSubmodule_adelicTheta_ne_zero` for
  every number field `K`.
* `NumberField.AdelicTheta.Global.heckeCharToUnitary`,
  `NumberField.AdelicTheta.Global.heckeCharToNormOne`,
  `NumberField.AdelicTheta.Global.rayClassCharToNormOne`: embeddings of finite-order Hecke
  characters and ray class characters into `UnitaryIdeleClassChar K` and `NormOneChar K`.
* `NumberField.AdelicTheta.Global.dirichletCharModThree` and
  `NumberField.AdelicTheta.Global.quadraticNormOneCharRat`: a concrete nontrivial character in
  `NormOneChar ℚ`.

## Source correspondence

* Textbook references: J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*
  (1950); J. Neukirch, *Algebraic Number Theory* (Springer, 1999), Ch. VII §§3, 6.
* Blueprint labels: `def:adelic-gaussian:vanishing-submodule`, `def:adelic-gaussian:gaussian`,
  `thm:adelic-gaussian:lattice-theta`, `def:adelic-gaussian:vanishing-gaussian`,
  `thm:adelic-gaussian:vanishing-witness`, `thm:adelic-gaussian:characters`.
-/

public section
noncomputable section

open IsDedekindDomain MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding TauCeti.GlobalNumberFields TauCeti.LFunctions
  TauCeti.NumberField.mixedEmbedding
open scoped NNReal Pointwise Real SchwartzMap nonZeroDivisors NumberField.AdeleRing
  NumberField.AdelicTheta.Global

namespace NumberField.AdelicTheta.Global

/-- Classical `Fintype` instance on real infinite places of `K`. -/
noncomputable local instance instFintypeIsRealAG {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `K`. -/
noncomputable local instance instFintypeIsComplexAG {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-! ### 1. Vanishing Schwartz–Bruhat Submodule and Radial Vanishing Operator -/

section VanishingSubmodule

variable (K : Type*) [Field K] [NumberField K]

/-- The `ℂ`-submodule of global adelic Schwartz–Bruhat functions vanishing at `0` together with
their global adelic Fourier transform. -/
def AdelicSchwartz.vanishingSubmodule : Submodule ℂ (AdelicSchwartz K) where
  carrier := {f : AdelicSchwartz K | f 0 = 0 ∧ adelicFourier f 0 = 0}
  zero_mem' := ⟨rfl, by rw [adelicFourier_zero, AdelicSchwartz.zero_apply]⟩
  add_mem' {f g} hf hg :=
    ⟨by rw [AdelicSchwartz.add_apply, hf.1, hg.1, add_zero],
      by rw [adelicFourier_add, AdelicSchwartz.add_apply, hf.2, hg.2, add_zero]⟩
  smul_mem' c {f} hf :=
    ⟨by rw [AdelicSchwartz.smul_apply, hf.1, mul_zero],
      by rw [adelicFourier_smul, AdelicSchwartz.smul_apply, hf.2, mul_zero]⟩

variable {K}

/-- Membership in `AdelicSchwartz.vanishingSubmodule K` means vanishing together with the global
adelic Fourier transform at `0`. -/
@[simp]
theorem mem_vanishingSubmodule_iff {f : AdelicSchwartz K} :
    f ∈ AdelicSchwartz.vanishingSubmodule K ↔ f 0 = 0 ∧ adelicFourier f 0 = 0 :=
  Iff.rfl

/-- The vanishing Schwartz–Bruhat submodule is stable under the global adelic Fourier transform. -/
theorem adelicFourier_mem_vanishingSubmodule {f : AdelicSchwartz K}
    (hf : f ∈ AdelicSchwartz.vanishingSubmodule K) :
    adelicFourier f ∈ AdelicSchwartz.vanishingSubmodule K := by
  rw [mem_vanishingSubmodule_iff] at hf ⊢
  exact ⟨hf.2, by rw [adelicFourier_adelicFourier, neg_zero, hf.1]⟩

/-- The vanishing Schwartz–Bruhat submodule is stable under right idele scaling. -/
theorem mulAction_mem_vanishingSubmodule (g : IdeleGroup (𝓞 K) K) {f : AdelicSchwartz K}
    (hf : f ∈ AdelicSchwartz.vanishingSubmodule K) :
    f.mulAction g ∈ AdelicSchwartz.vanishingSubmodule K := by
  rw [mem_vanishingSubmodule_iff] at hf ⊢
  refine ⟨by rw [AdelicSchwartz.mulAction_apply, zero_mul, hf.1], ?_⟩
  rw [adelicFourier_mulAction, zero_mul, hf.2, mul_zero]

/-- The vanishing Schwartz–Bruhat submodule is stable under every one-parameter infinitesimal
derivation `oneParamDeriv γ`. -/
theorem oneParamDeriv_mem_vanishingSubmodule (γ : OneParamSubgroup K) {f : AdelicSchwartz K}
    (hf : f ∈ AdelicSchwartz.vanishingSubmodule K) :
    oneParamDeriv γ f ∈ AdelicSchwartz.vanishingSubmodule K := by
  rw [mem_vanishingSubmodule_iff] at hf ⊢
  exact ⟨oneParamDeriv_apply_zero γ f, by rw [adelicFourier_oneParamDeriv_zero, hf.2, mul_zero]⟩

variable (K)

/-- The radial vanishing operator `∂_γ + ∂_γ²` on `AdelicSchwartz K`, where `γ = radialIdele K`
satisfies `log ‖γ(e)‖ = 1`. It annihilates both evaluation at `0` and the Fourier value at `0`. -/
def radialVanishingOperator : AdelicSchwartz K →ₗ[ℂ] AdelicSchwartz K :=
  oneParamDerivLM (radialIdele K) + oneParamDerivLM (radialIdele K) ^ 2

variable {K}

/-- Evaluation of `radialVanishingOperator K` as the sum of the first and second radial
one-parameter derivations. -/
theorem radialVanishingOperator_apply (f : AdelicSchwartz K) :
    radialVanishingOperator K f =
      oneParamDeriv (radialIdele K) f +
        oneParamDeriv (radialIdele K) (oneParamDeriv (radialIdele K) f) := by
  rw [radialVanishingOperator, LinearMap.add_apply, sq, mul_apply_eq_comp,
    oneParamDerivLM_apply, oneParamDerivLM_apply]

/-- Every function in the image of `radialVanishingOperator K` vanishes at `0`. -/
theorem radialVanishingOperator_apply_zero (f : AdelicSchwartz K) :
    radialVanishingOperator K f 0 = 0 := by
  rw [radialVanishingOperator_apply, AdelicSchwartz.add_apply, oneParamDeriv_apply_zero,
    oneParamDeriv_apply_zero, add_zero]

/-- The global adelic Fourier transform of `radialVanishingOperator K f` vanishes at `0`. -/
theorem adelicFourier_radialVanishingOperator_zero (f : AdelicSchwartz K) :
    adelicFourier (radialVanishingOperator K f) 0 = 0 := by
  have hlog : posRealLog (ideleNorm (radialIdele K (posRealExp 1))) = 1 := by
    rw [ideleNorm_radialIdele, posRealLog_posRealExp]
  rw [radialVanishingOperator_apply, adelicFourier_add, AdelicSchwartz.add_apply,
    adelicFourier_oneParamDeriv_zero, adelicFourier_oneParamDeriv_zero,
    adelicFourier_oneParamDeriv_zero, hlog]
  simp

/-- The radial vanishing operator maps every global adelic Schwartz–Bruhat function into
`AdelicSchwartz.vanishingSubmodule K`. -/
theorem radialVanishingOperator_mem_vanishingSubmodule (f : AdelicSchwartz K) :
    radialVanishingOperator K f ∈ AdelicSchwartz.vanishingSubmodule K :=
  ⟨radialVanishingOperator_apply_zero f, adelicFourier_radialVanishingOperator_zero f⟩

end VanishingSubmodule

/-! ### 2. Canonical Global Adelic Gaussian and Bridge to `latticeTheta` -/

section AdelicGaussian

variable (K : Type*) [Field K] [NumberField K]

/-- The canonical global adelic Gaussian on `AdeleRing (𝓞 K) K`: the pure tensor of the
Archimedean unit Gaussian `archGaussianSchwartz 1` with the indicator of the integral finite
adeles `finiteIdealSubgroup K 1`. -/
def adelicGaussian : AdelicSchwartz K :=
  AdelicSchwartz.pureTensorZero (archGaussianSchwartz 1 (fun _ ↦ zero_lt_one)) 1

variable {K}

/-- Pointwise evaluation of the canonical global adelic Gaussian `adelicGaussian K`. -/
theorem adelicGaussian_apply (x : AdeleRing (𝓞 K) K) :
    adelicGaussian K x =
      archGaussian 1 (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
        (finiteIdealSubgroup K 1 : Set (FiniteAdeleRing (𝓞 K) K)).indicator
          (1 : FiniteAdeleRing (𝓞 K) K → ℂ) x.2 := by
  rw [adelicGaussian, AdelicSchwartz.pureTensorZero_apply, archGaussianSchwartz_apply]

/-- The canonical global adelic Gaussian takes the value `1` at `0`. -/
@[simp]
theorem adelicGaussian_apply_zero : adelicGaussian K 0 = 1 := by
  rw [adelicGaussian_apply]
  have h0 : (0 : FiniteAdeleRing (𝓞 K) K) ∈
      (finiteIdealSubgroup K 1 : Set (FiniteAdeleRing (𝓞 K) K)) :=
    (finiteIdealSubgroup K 1).zero_mem
  change archGaussian 1 (InfiniteAdeleRing.ringEquiv_mixedSpace K 0) *
      (finiteIdealSubgroup K 1 : Set (FiniteAdeleRing (𝓞 K) K)).indicator
        (1 : FiniteAdeleRing (𝓞 K) K → ℂ) 0 = 1
  rw [map_zero, archGaussian_zero, Set.indicator_of_mem h0, Pi.one_apply, mul_one]

/-- The canonical global adelic Gaussian is nonzero. -/
theorem adelicGaussian_ne_zero : adelicGaussian K ≠ 0 := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  rw [adelicGaussian_apply_zero, AdelicSchwartz.zero_apply] at h0
  exact one_ne_zero h0

/-- The integral of the unit Archimedean Gaussian over `mixedSpace K` equals `1`. -/
private lemma integral_archGaussianSchwartz_one :
    ∫ u : mixedSpace K, archGaussianSchwartz 1 (fun _ ↦ zero_lt_one) u = 1 := by
  have hfun : (fun u : mixedSpace K ↦ archGaussianSchwartz 1 (fun _ ↦ zero_lt_one) u) =
      archGaussian 1 := funext (archGaussianSchwartz_apply 1 (fun _ ↦ zero_lt_one))
  rw [hfun]
  have hF := mixedFourier_archGaussian_one (K := K) 0
  rw [mixedFourier_apply, archGaussian_zero] at hF
  simpa [mixedInner_def] using hF

/-- The global adelic Fourier transform of `adelicGaussian K` at `0` equals the inverse covolume
of the ring-of-integers ideal lattice. -/
theorem adelicFourier_adelicGaussian_zero :
    adelicFourier (adelicGaussian K) 0 =
      ((ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K 1))⁻¹ : ℂ) := by
  rw [adelicFourier_apply_zero, adelicGaussian, AdelicSchwartz.pureTensorZero_def,
    integral_pureTensor, integral_archGaussianSchwartz_one, mul_one]
  have hcov := two_pow_nrComplexPlaces_mul_finAdeleHaar_eq_covolume_inv K 1
  have hC : (((2 ^ nrComplexPlaces K : ℝ) *
        (finAdeleHaar K (finiteIdealSubgroup K 1 : Set (FiniteAdeleRing (𝓞 K) K))).toReal :
        ℝ) : ℂ) =
      (((ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K 1))⁻¹ : ℝ) : ℂ) :=
    congrArg Complex.ofReal hcov
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_inv] using hC

/-- The global adelic Fourier transform of `adelicGaussian K` at `0` has strictly positive real
part. -/
theorem adelicFourier_adelicGaussian_zero_re_pos :
    0 < (adelicFourier (adelicGaussian K) 0).re := by
  rw [adelicFourier_adelicGaussian_zero, ← Complex.ofReal_inv, Complex.ofReal_re]
  exact inv_pos.mpr (ZLattice.covolume_pos (NumberField.mixedEmbedding.idealLattice K 1) volume)

/-- The global adelic Fourier transform of `adelicGaussian K` does not vanish at `0`. -/
theorem adelicFourier_adelicGaussian_zero_ne_zero :
    adelicFourier (adelicGaussian K) 0 ≠ 0 := by
  intro h
  have hpos := adelicFourier_adelicGaussian_zero_re_pos (K := K)
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

omit [NumberField K] in
private lemma mul_mixedSpaceOfRealSpace_const (r : ℝ) (v : mixedSpace K) :
    v * mixedSpaceOfRealSpace (fun _ ↦ r) = r • v := by
  ext w
  · simp [mixedSpaceOfRealSpace_apply, mul_comm]
  · simp [mixedSpaceOfRealSpace_apply, Complex.real_smul, mul_comm]

private lemma ringEquiv_mixedSpace_algebraMap_mul_radialIdele (x : K) (t : ℝ≥0ˣ) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K
        ((algebraMap K (AdeleRing (𝓞 K) K) x * (radialIdele K t : AdeleRing (𝓞 K) K)).1) =
      (((t : ℝ≥0) : ℝ) ^ ((finrank ℚ K : ℝ)⁻¹)) • mixedEmbedding K x := by
  change InfiniteAdeleRing.ringEquiv_mixedSpace K
    ((algebraMap K (AdeleRing (𝓞 K) K) x).1 * (radialIdele K t : AdeleRing (𝓞 K) K).1) = _
  rw [map_mul, AdeleRing.algebraMap_fst_def, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,
    ringEquiv_mixedSpace_radialIdele, mul_mixedSpaceOfRealSpace_const]

private lemma snd_algebraMap_mul_radialIdele (x : K) (t : ℝ≥0ˣ) :
    (algebraMap K (AdeleRing (𝓞 K) K) x * (radialIdele K t : AdeleRing (𝓞 K) K)).2 =
      algebraMap K (FiniteAdeleRing (𝓞 K) K) x := by
  change (algebraMap K (AdeleRing (𝓞 K) K) x).2 * (radialIdele K t : AdeleRing (𝓞 K) K).2 = _
  rw [← IdeleGroup.coe_toFiniteIdele, toFiniteIdele_radialIdele, Units.val_one, mul_one,
    AdeleRing.algebraMap_snd_def]

private lemma mixedInner_smul_self (r : ℝ) (u : mixedSpace K) :
    mixedInner K (r • u) (r • u) = r ^ 2 * mixedInner K u u := by
  rw [mixedInner_self_eq_sum, mixedInner_self_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [normAtPlace_smul, mul_pow, sq_abs]

private lemma archGaussian_one_smul (r : ℝ) (u : mixedSpace K) :
    archGaussian 1 (r • u) = archGaussian (fun _ ↦ r ^ 2) u := by
  rw [archGaussian_one, archGaussian_const, mixedInner_smul_self]

private lemma rpow_inv_finrank_sq (t : ℝ≥0ˣ) :
    (((t : ℝ≥0) : ℝ) ^ ((finrank ℚ K : ℝ)⁻¹)) ^ 2 =
      ((t : ℝ≥0) : ℝ) ^ (2 / (finrank ℚ K : ℝ)) := by
  have ht : (0 : ℝ) ≤ ((t : ℝ≥0) : ℝ) := (t : ℝ≥0).coe_nonneg
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  congr 1
  push_cast
  ring

private def idealOneEquivIdealLattice :
    ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Set K) ≃ NumberField.mixedEmbedding.idealLattice K 1 :=
  Equiv.ofBijective
    (fun a ↦ ⟨mixedEmbedding K a.1, (mem_idealLattice K 1).mpr ⟨a.1, a.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (mixedEmbedding_injective K (congrArg Subtype.val h)),
      fun y ↦ by
        obtain ⟨a, ha, hya⟩ := (mem_idealLattice K 1).mp y.2
        exact ⟨⟨a, ha⟩, Subtype.ext hya⟩⟩

/-- **Exact Bridge to `TauCeti.LFunctions.latticeTheta`**: evaluating the global adelic theta
function of `adelicGaussian K` along `radialIdeleClassSection K` recovers the classical lattice
theta series of the ring of integers minus its zero-point term `1`. -/
theorem adelicTheta_adelicGaussian_radialIdeleClassSection (t : ℝ≥0ˣ) :
    adelicTheta (adelicGaussian K) (radialIdeleClassSection K t) =
      latticeTheta (NumberField.mixedEmbedding.idealLattice K 1)
        (fun _ ↦ ((t : ℝ≥0) : ℝ) ^ (2 / (finrank ℚ K : ℝ))) - 1 := by
  have hmk : adelicTheta (adelicGaussian K) (radialIdeleClassSection K t) =
      adelicThetaIdele (adelicGaussian K) (radialIdele K t) := by
    rw [radialIdeleClassSection_apply, adelicTheta_mk]
  rw [hmk]
  have hsplit := adelicThetaIdele_eq_tsum_sub_zero (adelicGaussian K) (radialIdele K t)
  rw [adelicGaussian_apply_zero] at hsplit
  have hsum : ∑' x : K,
      adelicGaussian K (algebraMap K (AdeleRing (𝓞 K) K) x *
        (radialIdele K t : AdeleRing (𝓞 K) K)) =
      latticeTheta (NumberField.mixedEmbedding.idealLattice K 1)
        (fun _ ↦ ((t : ℝ≥0) : ℝ) ^ (2 / (finrank ℚ K : ℝ))) := by
    have hterm (x : K) :
        adelicGaussian K (algebraMap K (AdeleRing (𝓞 K) K) x *
          (radialIdele K t : AdeleRing (𝓞 K) K)) =
        ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Set K).indicator
          (fun q : K ↦ archGaussian (fun _ ↦ ((t : ℝ≥0) : ℝ) ^ (2 / (finrank ℚ K : ℝ)))
            (mixedEmbedding K q)) x := by
      rw [adelicGaussian_apply, ringEquiv_mixedSpace_algebraMap_mul_radialIdele,
        snd_algebraMap_mul_radialIdele, archGaussian_one_smul, rpow_inv_finrank_sq]
      by_cases hx : x ∈ ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Set K)
      · have hmem : algebraMap K (FiniteAdeleRing (𝓞 K) K) x ∈
            (finiteIdealSubgroup K 1 : Set (FiniteAdeleRing (𝓞 K) K)) :=
          (algebraMap_mem_finiteIdealSubgroup_iff K x 1).mpr hx
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      · have hnot : algebraMap K (FiniteAdeleRing (𝓞 K) K) x ∉
            (finiteIdealSubgroup K 1 : Set (FiniteAdeleRing (𝓞 K) K)) := by
          intro hmem
          exact hx ((algebraMap_mem_finiteIdealSubgroup_iff K x 1).mp hmem)
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx, mul_zero]
    simp_rw [hterm]
    rw [← tsum_subtype, latticeTheta_def, ← (idealOneEquivIdealLattice (K := K)).tsum_eq]
    rfl
  rw [hsum] at hsplit
  linear_combination -hsplit

/-- Along the radial idele-class section, the global adelic theta function of `adelicGaussian K`
has strictly positive real part. -/
theorem adelicTheta_adelicGaussian_radial_re_pos (t : ℝ≥0ˣ) :
    0 < (adelicTheta (adelicGaussian K) (radialIdeleClassSection K t)).re := by
  let y : realSpace K := fun _ ↦ ((t : ℝ≥0) : ℝ) ^ (2 / (finrank ℚ K : ℝ))
  have hy : ∀ w, 0 < y w := fun _ ↦
    Real.rpow_pos_of_pos (NNReal.coe_pos.mpr t.ne_zero.bot_lt) _
  rw [adelicTheta_adelicGaussian_radialIdeleClassSection,
    latticeTheta_eq_one_add (NumberField.mixedEmbedding.idealLattice K 1) y hy,
    add_sub_cancel_left]
  have hsum : Summable (fun x : {x : NumberField.mixedEmbedding.idealLattice K 1 // x ≠ 0} ↦
      archGaussian y (x : mixedSpace K)) :=
    (summable_archGaussian (NumberField.mixedEmbedding.idealLattice K 1) y hy).subtype _
  have hre : (∑' x : {x : NumberField.mixedEmbedding.idealLattice K 1 // x ≠ 0},
        archGaussian y (x : mixedSpace K)).re =
      ∑' x : {x : NumberField.mixedEmbedding.idealLattice K 1 // x ≠ 0},
        (archGaussian y (x : mixedSpace K)).re :=
    Complex.reCLM.map_tsum hsum
  rw [hre]
  have hsum_re : Summable (fun x : {x : NumberField.mixedEmbedding.idealLattice K 1 // x ≠ 0} ↦
      (archGaussian y (x : mixedSpace K)).re) :=
    Complex.reCLM.summable hsum
  have h1_mem : mixedEmbedding K (1 : K) ∈ NumberField.mixedEmbedding.idealLattice K 1 :=
    (mem_idealLattice K 1).mpr ⟨1, FractionalIdeal.one_mem_one (𝓞 K)⁰, rfl⟩
  let x₀ : {x : NumberField.mixedEmbedding.idealLattice K 1 // x ≠ 0} :=
    ⟨⟨mixedEmbedding K 1, h1_mem⟩, fun h0 ↦ by
      have hval : mixedEmbedding K (1 : K) = 0 := congrArg Subtype.val h0
      exact one_ne_zero (mixedEmbedding_injective K (hval.trans (map_zero _).symm))⟩
  exact lt_of_lt_of_le (archGaussian_re_pos y (x₀ : mixedSpace K))
    (hsum_re.le_tsum x₀ fun x _ ↦ (archGaussian_re_pos y (x : mixedSpace K)).le)

/-- The global adelic theta function of `adelicGaussian K` is nonzero. -/
theorem adelicTheta_adelicGaussian_ne_zero : adelicTheta (adelicGaussian K) ≠ 0 := by
  intro h
  have hpos := adelicTheta_adelicGaussian_radial_re_pos (K := K) 1
  rw [h, Pi.zero_apply, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end AdelicGaussian

/-! ### 3. Concrete Nonzero Vanishing Schwartz–Bruhat Witness -/

section VanishingGaussian

variable (K : Type*) [Field K] [NumberField K]

/-- The canonical nonzero vanishing adelic Schwartz–Bruhat function on `K`, obtained by applying
`radialVanishingOperator K` to `adelicGaussian K`. -/
def adelicVanishingGaussian : AdelicSchwartz K :=
  radialVanishingOperator K (adelicGaussian K)

/-- Unapplied definitional equality for `adelicVanishingGaussian K`. -/
theorem adelicVanishingGaussian_def :
    adelicVanishingGaussian K = radialVanishingOperator K (adelicGaussian K) := by
  rw [adelicVanishingGaussian]

variable {K}

/-- `adelicVanishingGaussian K` vanishes at `0`. -/
theorem adelicVanishingGaussian_apply_zero : adelicVanishingGaussian K 0 = 0 :=
  radialVanishingOperator_apply_zero (adelicGaussian K)

/-- The global adelic Fourier transform of `adelicVanishingGaussian K` vanishes at `0`. -/
theorem adelicFourier_adelicVanishingGaussian_zero :
    adelicFourier (adelicVanishingGaussian K) 0 = 0 :=
  adelicFourier_radialVanishingOperator_zero (adelicGaussian K)

/-- `adelicVanishingGaussian K` belongs to `AdelicSchwartz.vanishingSubmodule K`. -/
theorem adelicVanishingGaussian_mem_vanishingSubmodule :
    adelicVanishingGaussian K ∈ AdelicSchwartz.vanishingSubmodule K :=
  radialVanishingOperator_mem_vanishingSubmodule (adelicGaussian K)

private lemma mixedExp_smul_radialIdele_generator_mul (t : ℝ) (x : mixedSpace K) :
    mixedExp (t • (radialIdele K).generator) * x =
      Real.exp (t / (finrank ℚ K : ℝ)) • x := by
  rw [radialIdele_generator, smul_smul, ← div_eq_mul_inv]
  ext w
  · simp [mixedExp_fst, smul_eq_mul]
  · simp [mixedExp_snd, Complex.real_smul, Complex.ofReal_exp]

private lemma archGaussianSchwartz_comp_radialFlow (x : mixedSpace K) (t : ℝ) :
    archGaussianSchwartz 1 (fun _ ↦ zero_lt_one)
        (mixedExp (t • (radialIdele K).generator) * x) =
      (Real.exp (-Real.pi * Real.exp (2 * t / (finrank ℚ K : ℝ)) *
        mixedInner K x x) : ℂ) := by
  rw [archGaussianSchwartz_apply, mixedExp_smul_radialIdele_generator_mul, archGaussian_one,
    mixedInner_smul_self, ← Real.exp_nat_mul]
  congr 2
  have hpow : (2 : ℕ) * (t / (finrank ℚ K : ℝ)) = 2 * t / (finrank ℚ K : ℝ) := by
    push_cast
    ring
  rw [hpow]
  ring

private lemma hasDerivAt_real_exp_radialGaussian (d Q u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.pi * Real.exp (2 * t / d) * Q))
      (-(2 * Real.pi / d) * Real.exp (2 * u / d) * Q *
        Real.exp (-Real.pi * Real.exp (2 * u / d) * Q)) u := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t / d) (2 / d) u := by
    have h := (hasDerivAt_id u).const_mul (2 : ℝ) |>.div_const d
    simpa [mul_div_assoc] using h
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t / d))
      (Real.exp (2 * u / d) * (2 / d)) u := hlin.exp
  have harg : HasDerivAt (fun t : ℝ ↦ -Real.pi * Real.exp (2 * t / d) * Q)
      (-Real.pi * (Real.exp (2 * u / d) * (2 / d)) * Q) u :=
    (hexp.const_mul (-Real.pi)).mul_const Q
  convert harg.exp using 1
  ring

private lemma mixedSpaceEulerDeriv_archGaussianSchwartz_radialFlow
    (x : mixedSpace K) (u : ℝ) :
    mixedSpaceEulerDeriv (radialIdele K).generator
        (archGaussianSchwartz 1 (fun _ ↦ zero_lt_one))
        (mixedExp (u • (radialIdele K).generator) * x) =
      ((-(2 * Real.pi / (finrank ℚ K : ℝ)) * Real.exp (2 * u / (finrank ℚ K : ℝ)) *
        mixedInner K x x *
        Real.exp (-Real.pi * Real.exp (2 * u / (finrank ℚ K : ℝ)) *
          mixedInner K x x) : ℝ) : ℂ) := by
  have h1 := hasDerivAt_comp_mixedExp (radialIdele K).generator
    (archGaussianSchwartz 1 (fun _ ↦ zero_lt_one)) x u
  have h2 := (hasDerivAt_real_exp_radialGaussian
    (finrank ℚ K : ℝ) (mixedInner K x x) u).ofReal_comp
  rw [show (fun t : ℝ ↦ archGaussianSchwartz 1 (fun _ ↦ zero_lt_one)
        (mixedExp (t • (radialIdele K).generator) * x)) =
      fun t : ℝ ↦ (Real.exp (-Real.pi * Real.exp (2 * t / (finrank ℚ K : ℝ)) *
        mixedInner K x x) : ℂ) from
    funext (archGaussianSchwartz_comp_radialFlow x)] at h1
  exact h1.unique h2

/-- Explicit formula for the first radial Euler derivative of the unit Archimedean
Gaussian. -/
theorem mixedSpaceEulerDeriv_archGaussianSchwartz_one (x : mixedSpace K) :
    mixedSpaceEulerDeriv (radialIdele K).generator
        (archGaussianSchwartz 1 (fun _ ↦ zero_lt_one)) x =
      ((-(2 * Real.pi / (finrank ℚ K : ℝ)) * mixedInner K x x *
        Real.exp (-Real.pi * mixedInner K x x) : ℝ) : ℂ) := by
  have h := mixedSpaceEulerDeriv_archGaussianSchwartz_radialFlow x 0
  simpa [zero_smul, mixedExp_zero, one_mul] using h

/-- Explicit formula for the second radial Euler derivative of the unit Archimedean
Gaussian. -/
theorem mixedSpaceEulerDeriv_sq_archGaussianSchwartz_one (x : mixedSpace K) :
    mixedSpaceEulerDeriv (radialIdele K).generator
        (mixedSpaceEulerDeriv (radialIdele K).generator
          (archGaussianSchwartz 1 (fun _ ↦ zero_lt_one))) x =
      (((4 * Real.pi ^ 2 / (finrank ℚ K : ℝ) ^ 2 * mixedInner K x x ^ 2 -
          4 * Real.pi / (finrank ℚ K : ℝ) ^ 2 * mixedInner K x x) *
        Real.exp (-Real.pi * mixedInner K x x) : ℝ) : ℂ) := by
  let d : ℝ := (finrank ℚ K : ℝ)
  let Q : ℝ := mixedInner K x x
  have h1 := hasDerivAt_comp_mixedExp (radialIdele K).generator
    (mixedSpaceEulerDeriv (radialIdele K).generator
      (archGaussianSchwartz 1 (fun _ ↦ zero_lt_one))) x 0
  rw [show (fun t : ℝ ↦ mixedSpaceEulerDeriv (radialIdele K).generator
        (archGaussianSchwartz 1 (fun _ ↦ zero_lt_one))
        (mixedExp (t • (radialIdele K).generator) * x)) =
      fun t : ℝ ↦ ((-(2 * Real.pi / d) * Real.exp (2 * t / d) * Q *
        Real.exp (-Real.pi * Real.exp (2 * t / d) * Q) : ℝ) : ℂ) from
    funext (mixedSpaceEulerDeriv_archGaussianSchwartz_radialFlow x)] at h1
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t / d) (2 / d) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ) |>.div_const d
    simpa [mul_div_assoc] using h
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t / d)) (2 / d) 0 := by
    simpa using hlin.exp
  have hleft : HasDerivAt (fun t : ℝ ↦ -(2 * Real.pi / d) * Real.exp (2 * t / d) * Q)
      (-(2 * Real.pi / d) * (2 / d) * Q) 0 :=
    (hexp.const_mul (-(2 * Real.pi / d))).mul_const Q
  have hright : HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.pi * Real.exp (2 * t / d) * Q))
      (-(2 * Real.pi / d) * Q * Real.exp (-Real.pi * Q)) 0 := by
    simpa using hasDerivAt_real_exp_radialGaussian d Q 0
  have hprod := (hleft.mul hright).ofReal_comp
  have huniq := h1.unique hprod
  simp only [zero_smul, mixedExp_zero, one_mul, mul_zero, zero_div, Real.exp_zero,
    mul_one] at huniq
  rw [huniq]
  congr 1
  ring

/-- Explicit evaluation of `adelicVanishingGaussian K` on `InfiniteAdeleRing K × 𝒪̂_K`. -/
theorem adelicVanishingGaussian_apply_of_mem {x : AdeleRing (𝓞 K) K}
    (hx : x.2 ∈ finiteIdealSubgroup K 1) :
    adelicVanishingGaussian K x =
      (((4 * Real.pi ^ 2 / (finrank ℚ K : ℝ) ^ 2 *
            mixedInner K (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1)
              (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) ^ 2 -
          (2 * Real.pi / (finrank ℚ K : ℝ) + 4 * Real.pi / (finrank ℚ K : ℝ) ^ 2) *
            mixedInner K (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1)
              (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1)) *
        Real.exp (-Real.pi *
          mixedInner K (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1)
            (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1)) : ℝ) : ℂ) := by
  have hx0 : x.2 ∈ (0 : FiniteAdeleRing (𝓞 K) K) +ᵥ
      (finiteIdealSubgroup K 1 : Set (FiniteAdeleRing (𝓞 K) K)) := by
    simpa only [zero_vadd] using SetLike.mem_coe.mpr hx
  rw [adelicVanishingGaussian, radialVanishingOperator_apply, AdelicSchwartz.add_apply,
    adelicGaussian, AdelicSchwartz.pureTensorZero_def, oneParamDeriv_pureTensor,
    oneParamDeriv_pureTensor, AdelicSchwartz.pureTensor_apply_of_mem _ 1 hx0,
    AdelicSchwartz.pureTensor_apply_of_mem _ 1 hx0,
    mixedSpaceEulerDeriv_archGaussianSchwartz_one,
    mixedSpaceEulerDeriv_sq_archGaussianSchwartz_one, ← Complex.ofReal_add]
  congr 1
  ring

/-- `adelicVanishingGaussian K` vanishes off `finiteIdealSubgroup K 1`. -/
theorem adelicVanishingGaussian_apply_of_notMem {x : AdeleRing (𝓞 K) K}
    (hx : x.2 ∉ finiteIdealSubgroup K 1) :
    adelicVanishingGaussian K x = 0 := by
  have hx0 : x.2 ∉ (0 : FiniteAdeleRing (𝓞 K) K) +ᵥ
      (finiteIdealSubgroup K 1 : Set (FiniteAdeleRing (𝓞 K) K)) := by
    simpa only [zero_vadd] using show x.2 ∉ (finiteIdealSubgroup K 1 : Set _) from hx
  rw [adelicVanishingGaussian, radialVanishingOperator_apply, AdelicSchwartz.add_apply,
    adelicGaussian, AdelicSchwartz.pureTensorZero_def, oneParamDeriv_pureTensor,
    oneParamDeriv_pureTensor, AdelicSchwartz.pureTensor_apply_of_notMem _ 1 hx0,
    AdelicSchwartz.pureTensor_apply_of_notMem _ 1 hx0, add_zero]

/-- For every nonzero algebraic integer `x ∈ (1 : FractionalIdeal (𝓞 K)⁰ K)`, the Euclidean
squared norm `mixedInner K (σ x) (σ x)` is at least `1`. -/
private lemma one_le_mixedInner_of_mem_one {x : Kˣ}
    (hx : (x : K) ∈ ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Set K)) :
    1 ≤ mixedInner K (mixedEmbedding K (x : K)) (mixedEmbedding K (x : K)) := by
  have hx1 : (x : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    simpa only [Units.val_one] using SetLike.mem_coe.mp hx
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (S := (𝓞 K)⁰)).mp hx1
  have ha_ne : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact x.ne_zero ha.symm
  have hnorm_int_ne : Algebra.norm ℤ a ≠ 0 :=
    (Algebra.norm_eq_zero_iff (R := ℤ)).not.mpr ha_ne
  have hnorm_ge : (1 : ℝ) ≤ mixedEmbedding.norm (mixedEmbedding K (x : K)) := by
    rw [mixedEmbedding.norm_eq_norm, ← ha, ← Algebra.coe_norm_int, ← Int.cast_abs,
      Rat.cast_intCast]
    exact_mod_cast Int.one_le_abs hnorm_int_ne
  have hex : ∃ w : InfinitePlace K, 1 ≤ normAtPlace w (mixedEmbedding K (x : K)) := by
    by_contra hlt
    push Not at hlt
    have hprod_lt : ∏ w : InfinitePlace K,
        normAtPlace w (mixedEmbedding K (x : K)) ^ w.mult < 1 := by
      have hterm (w : InfinitePlace K) :
          normAtPlace w (mixedEmbedding K (x : K)) ^ w.mult < 1 := by
        have hm : w.mult ≠ 0 := by
          rw [InfinitePlace.mult]
          split_ifs <;> decide
        exact pow_lt_one₀ (normAtPlace_nonneg w _) (hlt w) hm
      classical
      let w₀ : InfinitePlace K := Classical.arbitrary _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀)]
      have hrest : ∏ w ∈ Finset.univ.erase w₀,
          normAtPlace w (mixedEmbedding K (x : K)) ^ w.mult ≤ 1 := by
        refine Finset.prod_induction (p := fun y : ℝ ↦ 0 ≤ y ∧ y ≤ 1) _
          (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩)
          ⟨zero_le_one, le_rfl⟩
          (fun w _ ↦ ⟨pow_nonneg (normAtPlace_nonneg w _) _, (hterm w).le⟩) |>.2
      calc normAtPlace w₀ (mixedEmbedding K (x : K)) ^ w₀.mult *
            ∏ w ∈ Finset.univ.erase w₀, normAtPlace w (mixedEmbedding K (x : K)) ^ w.mult
          ≤ normAtPlace w₀ (mixedEmbedding K (x : K)) ^ w₀.mult * 1 :=
            mul_le_mul_of_nonneg_left hrest (pow_nonneg (normAtPlace_nonneg w₀ _) _)
        _ < 1 := by simpa only [mul_one] using hterm w₀
    rw [mixedEmbedding.norm_apply] at hnorm_ge
    linarith
  obtain ⟨w₀, hw₀⟩ := hex
  rw [mixedInner_self_eq_sum]
  have hsq : (1 : ℝ) ≤ normAtPlace w₀ (mixedEmbedding K (x : K)) ^ 2 := by
    nlinarith [normAtPlace_nonneg w₀ (mixedEmbedding K (x : K))]
  exact hsq.trans (Finset.single_le_sum
    (f := fun w : InfinitePlace K ↦ normAtPlace w (mixedEmbedding K (x : K)) ^ 2)
    (fun w _ ↦ sq_nonneg _) (Finset.mem_univ w₀))

private lemma radialVanishingPoly_pos {d Q : ℝ} (hd : 0 < d) (hQ : (d + 2) / (2 * Real.pi) < Q) :
    0 < (4 * Real.pi ^ 2 / d ^ 2 * Q ^ 2 - (2 * Real.pi / d + 4 * Real.pi / d ^ 2) * Q) *
      Real.exp (-Real.pi * Q) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hQ_pos : 0 < Q := lt_trans (div_pos (by linarith) (by positivity)) hQ
  have hlin : d + 2 < 2 * Real.pi * Q := by
    rwa [div_lt_iff₀ (by positivity), mul_comm] at hQ
  have hfac : 4 * Real.pi ^ 2 / d ^ 2 * Q ^ 2 - (2 * Real.pi / d + 4 * Real.pi / d ^ 2) * Q =
      (2 * Real.pi * Q / d ^ 2) * (2 * Real.pi * Q - (d + 2)) := by
    field_simp [hd.ne']
    ring
  rw [hfac]
  exact mul_pos (mul_pos (div_pos (by positivity) (sq_pos_of_pos hd)) (sub_pos.mpr hlin))
    (Real.exp_pos _)

/-- The global adelic theta function of `adelicVanishingGaussian K` is nonzero on every number
field `K`. -/
theorem adelicTheta_adelicVanishingGaussian_ne_zero :
    adelicTheta (adelicVanishingGaussian K) ≠ 0 := by
  let d : ℝ := (finrank ℚ K : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr finrank_pos
  let M : ℝ := (d + 2) / (2 * Real.pi)
  let t : ℝ≥0ˣ := posRealExp (d / 2 * M)
  have hs2 : (((t : ℝ≥0) : ℝ) ^ (d⁻¹)) ^ 2 = Real.exp M := by
    rw [coe_posRealExp, ← Real.exp_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp [hd.ne']
  have hM_lt : M < Real.exp M := lt_of_lt_of_le (lt_add_one M) (Real.add_one_le_exp M)
  have hre_pos : 0 < (adelicTheta (adelicVanishingGaussian K)
      (radialIdeleClassSection K t)).re := by
    rw [radialIdeleClassSection_apply, adelicTheta_mk, adelicThetaIdele_def]
    have hsum := summable_adelicThetaIdele (adelicVanishingGaussian K) (radialIdele K t)
    have hre : (∑' x : Kˣ, adelicVanishingGaussian K (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
          (radialIdele K t : AdeleRing (𝓞 K) K))).re =
        ∑' x : Kˣ, (adelicVanishingGaussian K (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
          (radialIdele K t : AdeleRing (𝓞 K) K))).re :=
      Complex.reCLM.map_tsum hsum
    rw [hre]
    have hterm_pos (x : Kˣ)
        (hx : (x : K) ∈ ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Set K)) :
        0 < (adelicVanishingGaussian K (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
          (radialIdele K t : AdeleRing (𝓞 K) K))).re := by
      have hfin : (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
          (radialIdele K t : AdeleRing (𝓞 K) K)).2 ∈ finiteIdealSubgroup K 1 := by
        rw [snd_algebraMap_mul_radialIdele, algebraMap_mem_finiteIdealSubgroup_iff]
        exact hx
      rw [adelicVanishingGaussian_apply_of_mem hfin, Complex.ofReal_re,
        ringEquiv_mixedSpace_algebraMap_mul_radialIdele, mixedInner_smul_self, hs2]
      refine radialVanishingPoly_pos hd ?_
      have h1 := one_le_mixedInner_of_mem_one hx
      calc M < Real.exp M := hM_lt
        _ = Real.exp M * 1 := (mul_one _).symm
        _ ≤ Real.exp M * mixedInner K (mixedEmbedding K (x : K)) (mixedEmbedding K (x : K)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos M).le
    have hterm_nonneg (x : Kˣ) :
        0 ≤ (adelicVanishingGaussian K (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
          (radialIdele K t : AdeleRing (𝓞 K) K))).re := by
      by_cases hx : (x : K) ∈ ((1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Set K)
      · exact (hterm_pos x hx).le
      · have hnot : (algebraMap K (AdeleRing (𝓞 K) K) (x : K) *
            (radialIdele K t : AdeleRing (𝓞 K) K)).2 ∉ finiteIdealSubgroup K 1 := by
          rw [snd_algebraMap_mul_radialIdele, algebraMap_mem_finiteIdealSubgroup_iff]
          exact hx
        rw [adelicVanishingGaussian_apply_of_notMem hnot, Complex.zero_re]
    exact lt_of_lt_of_le (hterm_pos 1 (FractionalIdeal.one_mem_one (𝓞 K)⁰))
      ((Complex.reCLM.summable hsum).le_tsum 1 fun x _ ↦ hterm_nonneg x)
  intro h0
  rw [h0, Pi.zero_apply, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-- `adelicVanishingGaussian K` is nonzero on every number field `K`. -/
theorem adelicVanishingGaussian_ne_zero : adelicVanishingGaussian K ≠ 0 := by
  intro h
  exact adelicTheta_adelicVanishingGaussian_ne_zero (K := K) (by rw [h, adelicTheta_zero])

variable (K) in
/-- For every number field `K`, there exists a global adelic Schwartz–Bruhat function vanishing
with its Fourier transform at `0` whose global adelic theta function is nonzero. -/
theorem exists_mem_vanishingSubmodule_adelicTheta_ne_zero :
    ∃ f ∈ AdelicSchwartz.vanishingSubmodule K, adelicTheta f ≠ 0 :=
  ⟨adelicVanishingGaussian K, adelicVanishingGaussian_mem_vanishingSubmodule,
    adelicTheta_adelicVanishingGaussian_ne_zero⟩

end VanishingGaussian

/-! ### 4. Finite-Order Hecke and Ray Class Characters as Norm-One Characters -/

section Characters

variable {K : Type*} [Field K] [NumberField K]

private lemma norm_eq_one_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    ‖z‖ = 1 := by
  have hpow : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_one]
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · exact absurd hpow (pow_lt_one₀ (norm_nonneg z) hlt hn.ne').ne
  · exact heq
  · exact absurd hpow (one_lt_pow₀ hgt hn.ne').ne'

private lemma heckeChar_mem_unitSphere {χ : HeckeCharacter K} (hχ : χ.IsFiniteOrder)
    (c : IdeleClassGroup (𝓞 K) K) :
    (χ c : ℂ) ∈ Submonoid.unitSphere ℂ := by
  change (χ c : ℂ) ∈ Metric.sphere 0 1
  rw [mem_sphere_zero_iff_norm]
  obtain ⟨n, hn, hpow⟩ := (HeckeCharacter.isFiniteOrder_iff χ).mp hχ
  have hval : (χ c : ℂ) ^ n = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (hpow c)
  exact norm_eq_one_of_pow_eq_one hn hval

/-- View a finite-order Hecke character `χ : HeckeCharacter K` as a continuous unitary idele-class
character `UnitaryIdeleClassChar K`. -/
def heckeCharToUnitary {χ : HeckeCharacter K} (hχ : χ.IsFiniteOrder) :
    UnitaryIdeleClassChar K where
  toMonoidHom :=
    { toFun c := ⟨(χ c : ℂ), heckeChar_mem_unitSphere hχ c⟩
      map_one' := Circle.ext (by simp)
      map_mul' c₁ c₂ := Circle.ext (by
        change ((χ (c₁ * c₂) : ℂˣ) : ℂ) = (χ c₁ : ℂ) * (χ c₂ : ℂ)
        rw [map_mul, Units.val_mul]) }
  continuous_toFun :=
    (Continuous.subtype_mk (Units.continuous_val.comp χ.continuous)
      (heckeChar_mem_unitSphere hχ))

/-- Coercing `heckeCharToUnitary hχ c` to `ℂ` agrees with `(χ c : ℂ)`. -/
@[simp]
theorem coe_heckeCharToUnitary_apply {χ : HeckeCharacter K} (hχ : χ.IsFiniteOrder)
    (c : IdeleClassGroup (𝓞 K) K) :
    (heckeCharToUnitary hχ c : ℂ) = (χ c : ℂ) := by
  rw [heckeCharToUnitary]
  rfl

/-- `heckeCharToUnitary` preserves pointwise multiplication of finite-order Hecke characters. -/
theorem heckeCharToUnitary_mul {χ₁ χ₂ : HeckeCharacter K} (hχ₁ : χ₁.IsFiniteOrder)
    (hχ₂ : χ₂.IsFiniteOrder) (hχ₁₂ : (χ₁ * χ₂).IsFiniteOrder) :
    heckeCharToUnitary hχ₁₂ = heckeCharToUnitary hχ₁ * heckeCharToUnitary hχ₂ := by
  ext c
  change (heckeCharToUnitary hχ₁₂ c : ℂ) =
    ((heckeCharToUnitary hχ₁ * heckeCharToUnitary hχ₂) c : ℂ)
  rw [ContinuousMonoidHom.mul_apply, Circle.coe_mul, coe_heckeCharToUnitary_apply,
    coe_heckeCharToUnitary_apply, coe_heckeCharToUnitary_apply, ContinuousMonoidHom.mul_apply,
    Units.val_mul]

/-- Every finite-order Hecke character is trivial on the radial idele-class section, because
`ℝ≥0ˣ` is divisible. -/
theorem heckeCharToUnitary_radialIdeleClassSection {χ : HeckeCharacter K}
    (hχ : χ.IsFiniteOrder) (t : ℝ≥0ˣ) :
    heckeCharToUnitary hχ (radialIdeleClassSection K t) = 1 := by
  obtain ⟨n, hn, hpow⟩ := (HeckeCharacter.isFiniteOrder_iff χ).mp hχ
  let s : ℝ≥0ˣ := posRealExp (posRealLog t / (n : ℝ))
  have hsn : s ^ n = t := by
    refine Units.ext <| NNReal.eq ?_
    rw [Units.val_pow_eq_pow_val, NNReal.coe_pow, coe_posRealExp, ← Real.exp_nat_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), ← coe_posRealExp, posRealExp_posRealLog]
  refine Subtype.ext ?_
  rw [coe_heckeCharToUnitary_apply, Circle.coe_one, ← hsn, map_pow, map_pow, hpow,
    Units.val_one]

/-- Restrict a finite-order Hecke character to a continuous unitary character of the norm-one
idele class group `IdeleClassGroup.normOne K`. -/
def heckeCharToNormOne {χ : HeckeCharacter K} (hχ : χ.IsFiniteOrder) : NormOneChar K where
  toMonoidHom := (heckeCharToUnitary hχ).toMonoidHom.comp (IdeleClassGroup.normOne K).subtype
  continuous_toFun := (heckeCharToUnitary hχ).continuous.comp continuous_subtype_val

/-- Evaluation of `heckeCharToNormOne hχ` on `c : IdeleClassGroup.normOne K` agrees with
`heckeCharToUnitary hχ` at `(c : IdeleClassGroup (𝓞 K) K)`. -/
@[simp]
theorem heckeCharToNormOne_apply {χ : HeckeCharacter K} (hχ : χ.IsFiniteOrder)
    (c : IdeleClassGroup.normOne K) :
    heckeCharToNormOne hχ c = heckeCharToUnitary hχ c.1 := by
  rw [heckeCharToNormOne]
  rfl

/-- `heckeCharToNormOne` preserves pointwise multiplication of finite-order Hecke characters. -/
theorem heckeCharToNormOne_mul {χ₁ χ₂ : HeckeCharacter K} (hχ₁ : χ₁.IsFiniteOrder)
    (hχ₂ : χ₂.IsFiniteOrder) (hχ₁₂ : (χ₁ * χ₂).IsFiniteOrder) :
    heckeCharToNormOne hχ₁₂ = heckeCharToNormOne hχ₁ * heckeCharToNormOne hχ₂ := by
  ext c
  change (heckeCharToNormOne hχ₁₂ c : ℂ) =
    ((heckeCharToNormOne hχ₁ * heckeCharToNormOne hχ₂) c : ℂ)
  rw [ContinuousMonoidHom.mul_apply, Circle.coe_mul, heckeCharToNormOne_apply,
    heckeCharToNormOne_apply, heckeCharToNormOne_apply, heckeCharToUnitary_mul hχ₁ hχ₂ hχ₁₂,
    ContinuousMonoidHom.mul_apply, Circle.coe_mul]

/-- A finite-order Hecke character is trivial if and only if its restriction to
`IdeleClassGroup.normOne K` is trivial. -/
theorem heckeCharToNormOne_eq_one_iff {χ : HeckeCharacter K} (hχ : χ.IsFiniteOrder) :
    heckeCharToNormOne hχ = 1 ↔ χ = 1 := by
  constructor
  · intro h1
    ext c
    let r : IdeleClassGroup (𝓞 K) K := radialIdeleClassSection K (ideleClassNorm c)
    have hcr : c * r⁻¹ ∈ IdeleClassGroup.normOne K := by
      rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv,
        ideleClassNorm_radialIdeleClassSection, mul_inv_cancel]
    have hunit1 : heckeCharToUnitary hχ (c * r⁻¹) = 1 := by
      simpa [heckeCharToNormOne_apply] using DFunLike.congr_fun h1 ⟨c * r⁻¹, hcr⟩
    have hunit2 : heckeCharToUnitary hχ r = 1 :=
      heckeCharToUnitary_radialIdeleClassSection hχ (ideleClassNorm c)
    have hunitc : heckeCharToUnitary hχ c = 1 := by
      rw [show c = c * r⁻¹ * r by group, map_mul, hunit1, hunit2, one_mul]
    have hval := congrArg Subtype.val hunitc
    simpa [coe_heckeCharToUnitary_apply] using hval
  · rintro rfl
    ext c
    simp

/-- Finite-order Hecke characters are uniquely determined by their restriction to
`IdeleClassGroup.normOne K`. -/
theorem heckeCharToNormOne_injective {χ₁ χ₂ : HeckeCharacter K} (hχ₁ : χ₁.IsFiniteOrder)
    (hχ₂ : χ₂.IsFiniteOrder) (heq : heckeCharToNormOne hχ₁ = heckeCharToNormOne hχ₂) :
    χ₁ = χ₂ := by
  have hχ₂_inv : χ₂⁻¹.IsFiniteOrder := hχ₂.inv
  have hχ₁₂ : (χ₁ * χ₂⁻¹).IsFiniteOrder := hχ₁.mul hχ₂_inv
  have hmul : heckeCharToNormOne hχ₁₂ * heckeCharToNormOne hχ₂ = heckeCharToNormOne hχ₁ := by
    ext c
    change ((heckeCharToNormOne hχ₁₂ * heckeCharToNormOne hχ₂) c : ℂ) =
      (heckeCharToNormOne hχ₁ c : ℂ)
    rw [ContinuousMonoidHom.mul_apply, Circle.coe_mul, heckeCharToNormOne_apply,
      heckeCharToNormOne_apply, heckeCharToNormOne_apply, coe_heckeCharToUnitary_apply,
      coe_heckeCharToUnitary_apply, coe_heckeCharToUnitary_apply, ContinuousMonoidHom.mul_apply,
      ← Units.val_mul, mul_assoc, ← ContinuousMonoidHom.mul_apply, inv_mul_cancel]
    simp
  have h1 : heckeCharToNormOne hχ₁₂ = 1 := by
    apply mul_right_cancel (b := heckeCharToNormOne hχ₂)
    rw [hmul, one_mul, heq]
  exact mul_inv_eq_one.mp ((heckeCharToNormOne_eq_one_iff hχ₁₂).mp h1)

/-- View a ray class character `η : RayClassCharacter 𝔪` as a continuous unitary character of
`IdeleClassGroup.normOne K`. -/
def rayClassCharToNormOne {𝔪 : Modulus K} (η : RayClassCharacter 𝔪) : NormOneChar K :=
  heckeCharToNormOne (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η)

/-- `rayClassCharToNormOne` preserves multiplication of ray class characters. -/
theorem rayClassCharToNormOne_mul {𝔪 : Modulus K} (η₁ η₂ : RayClassCharacter 𝔪) :
    rayClassCharToNormOne (η₁ * η₂) =
      rayClassCharToNormOne η₁ * rayClassCharToNormOne η₂ := by
  have h₁₂ : (HeckeCharacter.ofRayClassCharacter 𝔪 η₁ *
      HeckeCharacter.ofRayClassCharacter 𝔪 η₂).IsFiniteOrder := by
    rw [← map_mul]
    exact HeckeCharacter.isFiniteOrder_ofRayClassCharacter (η₁ * η₂)
  have hmul := heckeCharToNormOne_mul (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η₁)
    (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η₂) h₁₂
  rw [rayClassCharToNormOne, rayClassCharToNormOne, rayClassCharToNormOne, ← hmul]
  congr 1
  exact map_mul (HeckeCharacter.ofRayClassCharacter 𝔪) η₁ η₂

/-- A ray class character is trivial if and only if its induced norm-one idele-class character
is trivial. -/
theorem rayClassCharToNormOne_eq_one_iff {𝔪 : Modulus K} (η : RayClassCharacter 𝔪) :
    rayClassCharToNormOne η = 1 ↔ η = 1 := by
  rw [rayClassCharToNormOne, heckeCharToNormOne_eq_one_iff,
    HeckeCharacter.ofRayClassCharacter_eq_one_iff]

/-- The embedding `rayClassCharToNormOne` of ray class characters into `NormOneChar K` is
injective. -/
theorem rayClassCharToNormOne_injective {𝔪 : Modulus K} :
    Function.Injective (rayClassCharToNormOne (K := K) (𝔪 := 𝔪)) := by
  intro η₁ η₂ heq
  exact HeckeCharacter.ofRayClassCharacter_injective 𝔪
    (heckeCharToNormOne_injective (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η₁)
      (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η₂) heq)

/-- Every norm-one idele-class character induced from a ray class character of modulus `𝔪` is
unramified away from `𝔪.support`. -/
theorem isUnramifiedAwayFrom_rayClassCharToNormOne {𝔪 : Modulus K} (η : RayClassCharacter 𝔪) :
    (rayClassCharToNormOne η).IsUnramifiedAwayFrom 𝔪.support := by
  rw [NormOneChar.isUnramifiedAwayFrom_iff]
  intro v hv u hu
  have hv_exp : 𝔪.exponent v = 0 := by
    by_contra hne
    exact hv ((Modulus.mem_support_iff_exponent_ne_zero 𝔪 v).mpr hne)
  have hmem_cong : IdeleGroup.ofAdicCompletion (𝓞 K) K v u ∈ ideleCongruenceSubgroup 𝔪 := by
    rw [ofAdicCompletion_mem_ideleCongruenceSubgroup_iff, hv_exp,
      HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff]
    exact hu
  have hmem_ray : (IdeleGroup.ofAdicCompletion (𝓞 K) K v u : IdeleClassGroup (𝓞 K) K) ∈
      raySubgroup 𝔪 :=
    mem_raySubgroup_iff.mpr ⟨_, hmem_cong, rfl⟩
  refine Subtype.ext ?_
  rw [rayClassCharToNormOne, heckeCharToNormOne_apply, coe_heckeCharToUnitary_apply,
    HeckeCharacter.ofRayClassCharacter_apply_eq_one_of_mem_raySubgroup η hmem_ray,
    Units.val_one, Circle.coe_one]

/-- The nontrivial quadratic Dirichlet character modulo `3` with values in `ℂ`. -/
def dirichletCharModThree : DirichletCharacter ℂ 3 :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

/-- The quadratic Dirichlet character modulo `3` is nontrivial. -/
theorem dirichletCharModThree_ne_one : dirichletCharModThree ≠ 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact DirichletCharacter.quadraticChar_ringHomComp_ne_one (R := ℂ) (p := 3)
    (by rw [ringChar.eq_zero]; decide) (by decide)

/-- The concrete nontrivial norm-one idele-class character of `ℚ` induced by the quadratic
Dirichlet character modulo `3`. -/
def quadraticNormOneCharRat : NormOneChar ℚ :=
  rayClassCharToNormOne ((ratDirichletEquiv 3 (by decide)).symm dirichletCharModThree)

/-- The quadratic character modulo `3` defines a nontrivial character in `NormOneChar ℚ`. -/
theorem quadraticNormOneCharRat_ne_one : quadraticNormOneCharRat ≠ 1 := by
  rw [quadraticNormOneCharRat, ne_eq, rayClassCharToNormOne_eq_one_iff,
    MulEquiv.symm_apply_eq, map_one]
  exact dirichletCharModThree_ne_one

/-- There exists a nontrivial continuous unitary character of the norm-one idele class group
of `ℚ`. -/
theorem exists_ne_one_normOneChar_rat : ∃ ω : NormOneChar ℚ, ω ≠ 1 :=
  ⟨quadraticNormOneCharRat, quadraticNormOneCharRat_ne_one⟩

end Characters

end NumberField.AdelicTheta.Global
