/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_3_1.ThetaOperator
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# $\omega$-Homogeneous $S$-Local Adelic $\theta$-Functions $\Phi_{F, S, \omega}$

This module develops $\omega$-homogeneous $S$-local adelic $\theta$-functions for a number field
$F$ and a finite set $S$ of finite places of $F$:

1. **Normalized Haar measure on $J_{F, S}^1$**: The norm-one $S$-idele class group
   $J_{F, S}^1 = \mathrm{GL}_1(A_{F, S})^1 / \mathcal{O}_{F, S}^\times$ is a compact Hausdorff
   second-countable abelian topological group. Equipping it with its Borel measurable space, we
   define its normalized Haar probability measure `sIdeleClassNormOneHaar F S` via
   `TauCeti.haarProb` and record its uniqueness among left-invariant measures of a given total
   volume (showing independence from the choice of continuous homomorphic norm section $\tau$).
2. **$\omega$-homogeneous $S$-local $\theta$-function operator $\Phi_{F, S, \omega}$**:
   For any continuous character $\omega : J_{F, S}^1 \to \mathbb{C}^\times$ (encoded as a
   continuous monoid homomorphism `ω : SIdeleClassNormOne F S →* ℂ`; compactness of $J_{F, S}^1$
   automatically implies $\|\omega(h)\| = 1$ for all $h$), we define
   $$
     \Phi_{F, S, \omega}(f)(g)
       := \int_{J_{F, S}^1} \Phi_{F, S}(f)(h g)\, \omega(h)^{-1}\, d\bar{\mu}_{S, 1}(h)
   $$
   both for the normalized Haar measure $\bar{\mu}_{S, 1}$ and for any finite Haar measure $\mu$ on
   $J_{F, S}^1$ (showing scaling by $\mu(J_{F, S}^1)$). We establish $\mathbb{C}$-linearity,
   continuity on $\mathrm{GL}_1(A_{F, S})$, $\omega$-homogeneity under $\mathrm{GL}_1(A_{F, S})^1$,
   $\mathcal{O}_{F, S}^\times$-invariance, radial representation along any continuous homomorphic
   section $\tau$, and inherited uniform rapid decay estimates on bounded subsets of
   $\mathcal{S}(A_{F, S})$.
3. **Concrete non-vacuity witnesses**: Explicit archimedean Gaussian $\otimes$ integral-box
   indicator test functions in $\mathcal{S}(A_{\mathbb{Q}, S})$ with
   $\Phi_{\mathbb{Q}, S}(f)(1) \ne 0$ (for every $S$) and
   $\Phi_{\mathbb{Q}, S, 1}(f)(1) \ne 0$ (for $S = \emptyset$).

## Main declarations

- `NumberField.AdelicTheta.instSecondCountableTopologySIdeleClassNormOne`,
  `NumberField.AdelicTheta.sIdeleClassNormOneHaar`,
  `NumberField.AdelicTheta.sIdeleClassNormOneHaar_eq_of_totalMass_one`,
  `NumberField.AdelicTheta.isHaarMeasure_eq_smul_sIdeleClassNormOneHaar`.
- `NumberField.AdelicTheta.norm_char_eq_one_of_continuous`,
  `NumberField.AdelicTheta.sLocalThetaNormOneShift`.
- `NumberField.AdelicTheta.sLocalHomogThetaFun`,
  `NumberField.AdelicTheta.sLocalHomogTheta`,
  `NumberField.AdelicTheta.sLocalHomogThetaWithMeasure`,
  `NumberField.AdelicTheta.sLocalHomogTheta_normOne_mul`,
  `NumberField.AdelicTheta.sLocalHomogTheta_sUnit_mul`,
  `NumberField.AdelicTheta.sLocalHomogTheta_eq_char_mul_section`,
  `NumberField.AdelicTheta.exists_const_norm_sLocalHomogTheta_le_on_bounded`.
- `NumberField.AdelicTheta.sFiniteIntegerIndicator`,
  `NumberField.AdelicTheta.archGaussianTest`,
  `NumberField.AdelicTheta.sGaussianTest`,
  `NumberField.AdelicTheta.sLocalTheta_sGaussianTest_one_re_pos`,
  `NumberField.AdelicTheta.sLocalHomogTheta_sGaussianTest_one_re_pos`,
  `NumberField.AdelicTheta.sLocalTheta_rat_gaussian_one_ne_zero`,
  `NumberField.AdelicTheta.sLocalHomogTheta_rat_empty_gaussian_one_ne_zero`.
-/

public section
noncomputable section

open Bornology Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
  MeasureTheory.Measure NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Set
  TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions Topology
open scoped NNReal Pointwise SchwartzMap

namespace NumberField.AdelicTheta

open NumberField.AdelicTheta.SUnitDecay
  (SFiniteAdeleRing SAdeleRing SIdeleGroup sIdeleInfiniteCoord sIdeleFiniteCoord
   coe_sIdeleInfiniteCoord coe_sIdeleFiniteCoord sIdeleGroup_ext
   secondCountableTopology_sIdeleGroup)
open scoped NumberField.AdelicTheta.SUnitDecay

variable {F : Type*} [Field F] [NumberField F]

/-! ### Measure-theoretic structure on $J_{F, S}^1$ -/

section NormOneMeasure

variable (F) (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- The norm-one $S$-idele class group $J_{F, S}^1$ is second countable. -/
instance instSecondCountableTopologySIdeleClassNormOne :
    SecondCountableTopology (SIdeleClassNormOne F S) := by
  have : SecondCountableTopology (SIdeleGroup F S) := secondCountableTopology_sIdeleGroup F S
  have : SecondCountableTopology (sIdeleNormOne F S) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact ContinuousConstSMul.secondCountableTopology

/-- Borel measurable space on the compact Hausdorff group $J_{F, S}^1$. -/
instance instMeasurableSpaceSIdeleClassNormOne : MeasurableSpace (SIdeleClassNormOne F S) :=
  borel (SIdeleClassNormOne F S)

instance instBorelSpaceSIdeleClassNormOne : BorelSpace (SIdeleClassNormOne F S) :=
  ⟨rfl⟩

/-- The normalized Haar probability measure $\bar{\mu}_{S, 1}$ on the compact Hausdorff abelian
group $J_{F, S}^1 = \mathrm{GL}_1(A_{F, S})^1 / \mathcal{O}_{F, S}^\times$. -/
def sIdeleClassNormOneHaar : Measure (SIdeleClassNormOne F S) :=
  TauCeti.haarProb (SIdeleClassNormOne F S)

instance instIsProbabilityMeasureSIdeleClassNormOneHaar :
    IsProbabilityMeasure (sIdeleClassNormOneHaar F S) :=
  TauCeti.isProbabilityMeasure_haarProb (SIdeleClassNormOne F S)

instance instIsHaarMeasureSIdeleClassNormOneHaar :
    (sIdeleClassNormOneHaar F S).IsHaarMeasure :=
  TauCeti.isHaarMeasure_haarProb (SIdeleClassNormOne F S)

/-- Any left-invariant measure on $J_{F, S}^1$ of total mass `1` coincides with
`sIdeleClassNormOneHaar F S`. -/
theorem sIdeleClassNormOneHaar_eq_of_totalMass_one (μ : Measure (SIdeleClassNormOne F S))
    [μ.IsMulLeftInvariant] (hμ : μ univ = 1) :
    μ = sIdeleClassNormOneHaar F S :=
  Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ (sIdeleClassNormOneHaar F S)
    (hμ.trans (measure_univ (μ := sIdeleClassNormOneHaar F S)).symm)

/-- Any finite Haar measure on $J_{F, S}^1$ is determined purely by its total volume:
$\mu = \mu(J_{F, S}^1) \cdot \bar{\mu}_{S, 1}$ (and is therefore independent of any choice of
continuous homomorphic norm section $\tau$). -/
theorem isHaarMeasure_eq_smul_sIdeleClassNormOneHaar (μ : Measure (SIdeleClassNormOne F S))
    [μ.IsHaarMeasure] [IsFiniteMeasure μ] :
    μ = (μ univ) • sIdeleClassNormOneHaar F S := by
  have hmass : ((μ univ) • sIdeleClassNormOneHaar F S) univ = μ univ := by
    simp [measure_univ]
  exact (Measure.isMulLeftInvariant_eq_of_measure_univ_eq
    ((μ univ) • sIdeleClassNormOneHaar F S) μ hmass).symm

end NormOneMeasure

/-! ### Continuous characters and $\omega$-homogeneous $\theta$-functions -/

section HomogeneousTheta

variable (F) (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- Every continuous multiplicative character $\omega : J_{F, S}^1 \to \mathbb{C}$ on the compact
group $J_{F, S}^1$ automatically takes values on the unit circle (`‖ω h‖ = 1`). -/
theorem norm_char_eq_one_of_continuous (ω : SIdeleClassNormOne F S →* ℂ) (hω : Continuous ω)
    (h : SIdeleClassNormOne F S) : ‖ω h‖ = 1 := by
  have hcomp : IsCompact (Set.range ω) := isCompact_range hω
  obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
  have hle (x : SIdeleClassNormOne F S) : ‖ω x‖ ≤ M := by
    have hx := hM (Set.mem_range_self x)
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hpow_le (n : ℕ) : ‖ω h‖ ^ n ≤ M := by
    rw [← norm_pow, ← map_pow]
    exact hle (h ^ n)
  have hinv_pow_le (n : ℕ) : ‖ω h⁻¹‖ ^ n ≤ M := by
    rw [← norm_pow, ← map_pow]
    exact hle (h⁻¹ ^ n)
  have hle1 : ‖ω h‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (y := ‖ω h‖⁻¹)
      (by positivity : 0 < (max M 1 + 1)⁻¹) (inv_lt_one_of_one_lt₀ hgt)
    have hpos : 0 < ‖ω h‖ ^ n := pow_pos (lt_trans zero_lt_one hgt) n
    rw [inv_pow, inv_lt_inv₀ hpos (by positivity)] at hn
    have hMle : M < max M 1 + 1 := lt_of_le_of_lt (le_max_left M 1) (lt_add_one _)
    linarith [hpow_le n]
  have hinv_le1 : ‖ω h⁻¹‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (y := ‖ω h⁻¹‖⁻¹)
      (by positivity : 0 < (max M 1 + 1)⁻¹) (inv_lt_one_of_one_lt₀ hgt)
    have hpos : 0 < ‖ω h⁻¹‖ ^ n := pow_pos (lt_trans zero_lt_one hgt) n
    rw [inv_pow, inv_lt_inv₀ hpos (by positivity)] at hn
    have hMle : M < max M 1 + 1 := lt_of_le_of_lt (le_max_left M 1) (lt_add_one _)
    linarith [hinv_pow_le n]
  have hmul : ‖ω h‖ * ‖ω h⁻¹‖ = 1 := by
    rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]
  nlinarith [norm_nonneg (ω h), norm_nonneg (ω h⁻¹)]

/-- Because $\Phi_{F, S}(f)$ is left-invariant under $\mathcal{O}_{F, S}^\times$, the map
$(h, g) \mapsto \Phi_{F, S}(f)(h g)$ descends cleanly to
$J_{F, S}^1 \times \mathrm{GL}_1(A_{F, S})$. -/
def sLocalThetaNormOneShift (f : SAdeleSchwartz F S)
    (h : SIdeleClassNormOne F S) (g : SIdeleGroup F S) : ℂ :=
  Quotient.liftOn h (fun u : sIdeleNormOne F S ↦ sLocalTheta F S f (u.1 * g)) fun u₁ u₂ hrel ↦ by
    have hmem : u₁⁻¹ * u₂ ∈ sUnitNormOneSubgroup F S := (QuotientGroup.leftRel_apply).mp hrel
    rcases hmem with ⟨η, hη⟩
    have hu : (u₂ : SIdeleGroup F S) = sUnitEmbedding F S η * (u₁ : SIdeleGroup F S) := by
      have hval : (sUnitEmbedding F S η : SIdeleGroup F S) = (u₁ : SIdeleGroup F S)⁻¹ * u₂ := by
        simpa [coe_sUnitNormOneEmbedding] using congrArg Subtype.val hη
      rw [hval, mul_comm _ (u₂ : SIdeleGroup F S), mul_assoc, inv_mul_cancel, mul_one]
    rw [hu, mul_assoc, sLocalTheta_sUnit_mul]

@[simp, grind =]
theorem sLocalThetaNormOneShift_mk (f : SAdeleSchwartz F S) (u : sIdeleNormOne F S)
    (g : SIdeleGroup F S) :
    sLocalThetaNormOneShift F S f (QuotientGroup.mk u) g = sLocalTheta F S f (u.1 * g) :=
  (rfl)

/-- Joint continuity of $(g, h) \mapsto \Phi_{F, S}(f)(h g)$ on
$\mathrm{GL}_1(A_{F, S}) \times J_{F, S}^1$. -/
@[continuity, fun_prop]
theorem continuous_sLocalThetaNormOneShift_uncurry (f : SAdeleSchwartz F S) :
    Continuous (fun p : SIdeleGroup F S × SIdeleClassNormOne F S ↦
      sLocalThetaNormOneShift F S f p.2 p.1) := by
  have hq : Topology.IsQuotientMap
      (Prod.map (id : SIdeleGroup F S → SIdeleGroup F S)
        (QuotientGroup.mk : sIdeleNormOne F S → SIdeleClassNormOne F S)) := by
    have hopen : IsOpenMap (Prod.map (id : SIdeleGroup F S → SIdeleGroup F S)
        (QuotientGroup.mk : sIdeleNormOne F S → SIdeleClassNormOne F S)) :=
      IsOpenMap.id.prodMap QuotientGroup.isOpenMap_coe
    have hcont : Continuous (Prod.map (id : SIdeleGroup F S → SIdeleGroup F S)
        (QuotientGroup.mk : sIdeleNormOne F S → SIdeleClassNormOne F S)) :=
      continuous_id.prodMap continuous_quot_mk
    have hsurj : Function.Surjective (Prod.map (id : SIdeleGroup F S → SIdeleGroup F S)
        (QuotientGroup.mk : sIdeleNormOne F S → SIdeleClassNormOne F S)) :=
      Function.surjective_id.prodMap QuotientGroup.mk_surjective
    exact hopen.isQuotientMap hcont hsurj
  rw [hq.continuous_iff]
  have hcomp : (fun p : SIdeleGroup F S × sIdeleNormOne F S ↦
      sLocalThetaNormOneShift F S f (QuotientGroup.mk p.2) p.1) =
      fun p ↦ sLocalTheta F S f (p.2.1 * p.1) := by
    funext p; rfl
  change Continuous (fun p : SIdeleGroup F S × sIdeleNormOne F S ↦
    sLocalThetaNormOneShift F S f (QuotientGroup.mk p.2) p.1)
  rw [hcomp]
  exact (sLocalTheta F S f).continuous.comp
    ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)

/-- Continuity of $h \mapsto \Phi_{F, S}(f)(h g)$ on $J_{F, S}^1$ for fixed
$g \in \mathrm{GL}_1(A_{F, S})$. -/
@[continuity, fun_prop]
theorem continuous_sLocalThetaNormOneShift_left (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) :
    Continuous (fun h : SIdeleClassNormOne F S ↦ sLocalThetaNormOneShift F S f h g) := by
  exact Continuous.comp (g := fun p : SIdeleGroup F S × SIdeleClassNormOne F S ↦
      sLocalThetaNormOneShift F S f p.2 p.1)
    (f := fun h : SIdeleClassNormOne F S ↦ (g, h))
    (continuous_sLocalThetaNormOneShift_uncurry F S f)
    (continuous_const.prodMk continuous_id)

/-- Pointwise formula for the $\omega$-homogeneous $S$-local $\theta$-function with respect to a
general measure $\mu$ on $J_{F, S}^1$:
$$
  \Phi_{F, S, \omega}^{(\mu)}(f)(g)
    := \int_{J_{F, S}^1} \Phi_{F, S}(f)(h g)\, \omega(h)^{-1}\, d\mu(h).
$$ -/
def sLocalHomogThetaWithMeasureFun (μ : Measure (SIdeleClassNormOne F S))
    (ω : SIdeleClassNormOne F S →* ℂ) (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) : ℂ :=
  ∫ h : SIdeleClassNormOne F S, sLocalThetaNormOneShift F S f h g * (ω h)⁻¹ ∂μ

/-- Pointwise formula for the $\omega$-homogeneous $S$-local $\theta$-function with respect to
the normalized Haar measure $\bar{\mu}_{S, 1}$:
$$
  \Phi_{F, S, \omega}(f)(g)
    := \int_{J_{F, S}^1} \Phi_{F, S}(f)(h g)\, \omega(h)^{-1}\, d\bar{\mu}_{S, 1}(h).
$$ -/
def sLocalHomogThetaFun (ω : SIdeleClassNormOne F S →* ℂ)
    (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) : ℂ :=
  sLocalHomogThetaWithMeasureFun F S (sIdeleClassNormOneHaar F S) ω f g

/-- Defining formula for `sLocalHomogThetaFun F S`. -/
theorem sLocalHomogThetaFun_def (ω : SIdeleClassNormOne F S →* ℂ)
    (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) :
    sLocalHomogThetaFun F S ω f g =
      ∫ h : SIdeleClassNormOne F S,
        sLocalThetaNormOneShift F S f h g * (ω h)⁻¹ ∂(sIdeleClassNormOneHaar F S) :=
  (rfl)

/-- For any finite Haar measure $\mu$ on $J_{F, S}^1$, $\Phi_{F, S, \omega}^{(\mu)}$ scales by
the total volume $\mu(J_{F, S}^1)$ relative to the normalized operator $\Phi_{F, S, \omega}$. -/
theorem sLocalHomogThetaWithMeasureFun_eq_real_mul (μ : Measure (SIdeleClassNormOne F S))
    [μ.IsHaarMeasure] [IsFiniteMeasure μ] (ω : SIdeleClassNormOne F S →* ℂ)
    (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) :
    sLocalHomogThetaWithMeasureFun F S μ ω f g =
      (μ.real univ : ℂ) * sLocalHomogThetaFun F S ω f g := by
  unfold sLocalHomogThetaWithMeasureFun sLocalHomogThetaFun
  conv_lhs => rw [isHaarMeasure_eq_smul_sIdeleClassNormOneHaar F S μ]
  rw [integral_smul_measure, Complex.real_smul, Measure.real_def]
  rfl

/-- Joint continuity of the integrand $(g, h) \mapsto \Phi_{F, S}(f)(h g)\, \omega(h)^{-1}$. -/
theorem continuous_homogThetaIntegrand (ω : SIdeleClassNormOne F S →* ℂ) (hω : Continuous ω)
    (f : SAdeleSchwartz F S) :
    Continuous (fun p : SIdeleGroup F S × SIdeleClassNormOne F S ↦
      sLocalThetaNormOneShift F S f p.2 p.1 * (ω p.2)⁻¹) := by
  have hω_ne : ∀ h : SIdeleClassNormOne F S, ω h ≠ 0 := fun h ↦ by
    rw [← norm_ne_zero_iff, norm_char_eq_one_of_continuous F S ω hω h]
    exact one_ne_zero
  exact (continuous_sLocalThetaNormOneShift_uncurry F S f).mul
    ((hω.comp continuous_snd).inv₀ fun p ↦ hω_ne p.2)

/-- Continuity of `sLocalHomogThetaWithMeasureFun` on $\mathrm{GL}_1(A_{F, S})$. -/
@[continuity, fun_prop]
theorem continuous_sLocalHomogThetaWithMeasureFun (μ : Measure (SIdeleClassNormOne F S))
    [IsFiniteMeasure μ] (ω : SIdeleClassNormOne F S →* ℂ) (hω : Continuous ω)
    (f : SAdeleSchwartz F S) :
    Continuous (sLocalHomogThetaWithMeasureFun F S μ ω f) := by
  have : SecondCountableTopology (SIdeleGroup F S) := secondCountableTopology_sIdeleGroup F S
  have hcont := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun (g : SIdeleGroup F S) (h : SIdeleClassNormOne F S) ↦
      sLocalThetaNormOneShift F S f h g * (ω h)⁻¹)
    (continuous_homogThetaIntegrand F S ω hω f) isCompact_univ
  refine hcont.congr fun g ↦ ?_
  simp only [sLocalHomogThetaWithMeasureFun, Measure.restrict_univ]

/-- Continuity of `sLocalHomogThetaFun` on $\mathrm{GL}_1(A_{F, S})$. -/
@[continuity, fun_prop]
theorem continuous_sLocalHomogThetaFun (ω : SIdeleClassNormOne F S →* ℂ) (hω : Continuous ω)
    (f : SAdeleSchwartz F S) :
    Continuous (sLocalHomogThetaFun F S ω f) :=
  continuous_sLocalHomogThetaWithMeasureFun F S (sIdeleClassNormOneHaar F S) ω hω f

/-- Integrability of the $\omega$-homogeneous integrand on the compact group $J_{F, S}^1$. -/
theorem integrable_homogThetaIntegrand (μ : Measure (SIdeleClassNormOne F S))
    [IsFiniteMeasure μ] (ω : SIdeleClassNormOne F S →* ℂ) (hω : Continuous ω)
    (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) :
    Integrable (fun h : SIdeleClassNormOne F S ↦
      sLocalThetaNormOneShift F S f h g * (ω h)⁻¹) μ :=
  ((continuous_homogThetaIntegrand F S ω hω f).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The $\omega$-homogeneous $S$-local adelic $\theta$-function operator with respect to a general
finite measure $\mu$ on $J_{F, S}^1$:
$\Phi_{F, S, \omega}^{(\mu)} : \mathcal{S}(A_{F, S}) \to_{\mathbb{C}}
C(\mathrm{GL}_1(A_{F, S}), \mathbb{C})$. -/
def sLocalHomogThetaWithMeasure (μ : Measure (SIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : SIdeleClassNormOne F S →* ℂ) (hω : Continuous ω) :
    SAdeleSchwartz F S →ₗ[ℂ] C(SIdeleGroup F S, ℂ) where
  toFun f := ⟨sLocalHomogThetaWithMeasureFun F S μ ω f,
    continuous_sLocalHomogThetaWithMeasureFun F S μ ω hω f⟩
  map_add' f₁ f₂ := ContinuousMap.ext fun g ↦ by
    change ∫ h, sLocalThetaNormOneShift F S (f₁ + f₂) h g * (ω h)⁻¹ ∂μ =
      (∫ h, sLocalThetaNormOneShift F S f₁ h g * (ω h)⁻¹ ∂μ) +
        (∫ h, sLocalThetaNormOneShift F S f₂ h g * (ω h)⁻¹ ∂μ)
    have hfun : (fun h : SIdeleClassNormOne F S ↦
        sLocalThetaNormOneShift F S (f₁ + f₂) h g * (ω h)⁻¹) =
        fun h ↦ sLocalThetaNormOneShift F S f₁ h g * (ω h)⁻¹ +
          sLocalThetaNormOneShift F S f₂ h g * (ω h)⁻¹ := by
      funext h
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective h
      simp [add_mul]
    rw [hfun, integral_add (integrable_homogThetaIntegrand F S μ ω hω f₁ g)
      (integrable_homogThetaIntegrand F S μ ω hω f₂ g)]
  map_smul' c f := ContinuousMap.ext fun g ↦ by
    change ∫ h, sLocalThetaNormOneShift F S (c • f) h g * (ω h)⁻¹ ∂μ =
      c * ∫ h, sLocalThetaNormOneShift F S f h g * (ω h)⁻¹ ∂μ
    have hfun : (fun h : SIdeleClassNormOne F S ↦
        sLocalThetaNormOneShift F S (c • f) h g * (ω h)⁻¹) =
        fun h ↦ c * (sLocalThetaNormOneShift F S f h g * (ω h)⁻¹) := by
      funext h
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective h
      simp [mul_assoc]
    rw [hfun, integral_const_mul]

/-- The $\omega$-homogeneous $S$-local adelic $\theta$-function operator
$\Phi_{F, S, \omega} : \mathcal{S}(A_{F, S}) \to_{\mathbb{C}}
C(\mathrm{GL}_1(A_{F, S}), \mathbb{C})$ with respect to the normalized Haar measure
$\bar{\mu}_{S, 1}$ on $J_{F, S}^1$. -/
def sLocalHomogTheta (ω : SIdeleClassNormOne F S →* ℂ) (hω : Continuous ω) :
    SAdeleSchwartz F S →ₗ[ℂ] C(SIdeleGroup F S, ℂ) :=
  sLocalHomogThetaWithMeasure F S (sIdeleClassNormOneHaar F S) ω hω

@[simp, grind =]
theorem sLocalHomogTheta_apply (ω : SIdeleClassNormOne F S →* ℂ) (hω : Continuous ω)
    (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) :
    sLocalHomogTheta F S ω hω f g = sLocalHomogThetaFun F S ω f g :=
  (rfl)

/-- $\omega$-homogeneity of $\Phi_{F, S, \omega}(f)$ under the norm-one subgroup
$\mathrm{GL}_1(A_{F, S})^1$: for all $u \in \mathrm{GL}_1(A_{F, S})^1$ and
$g \in \mathrm{GL}_1(A_{F, S})$,
$$
  \Phi_{F, S, \omega}(f)(u g) = \omega(\bar{u}) \, \Phi_{F, S, \omega}(f)(g).
$$ -/
theorem sLocalHomogTheta_normOne_mul (ω : SIdeleClassNormOne F S →* ℂ) (hω : Continuous ω)
    (f : SAdeleSchwartz F S) (u : sIdeleNormOne F S) (g : SIdeleGroup F S) :
    sLocalHomogTheta F S ω hω f (u.1 * g) =
      ω (QuotientGroup.mk u) * sLocalHomogTheta F S ω hω f g := by
  let q : SIdeleClassNormOne F S := QuotientGroup.mk u
  change ∫ h, sLocalThetaNormOneShift F S f h (u.1 * g) * (ω h)⁻¹ ∂(sIdeleClassNormOneHaar F S) =
    ω q * ∫ h, sLocalThetaNormOneShift F S f h g * (ω h)⁻¹ ∂(sIdeleClassNormOneHaar F S)
  have hshift (h : SIdeleClassNormOne F S) :
      sLocalThetaNormOneShift F S f h (u.1 * g) =
        sLocalThetaNormOneShift F S f (q * h) g := by
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective h
    change sLocalTheta F S f (v.1 * (u.1 * g)) = sLocalTheta F S f ((u.1 * v.1) * g)
    rw [mul_left_comm v.1 u.1, mul_assoc]
  have hω_inv (h : SIdeleClassNormOne F S) :
      (ω h)⁻¹ = ω q * (ω (q * h))⁻¹ := by
    have hq0 : ω q ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_char_eq_one_of_continuous F S ω hω q]
      exact one_ne_zero
    rw [map_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
  have hcongr : (fun h : SIdeleClassNormOne F S ↦
      sLocalThetaNormOneShift F S f h (u.1 * g) * (ω h)⁻¹) =
      fun h ↦ ω q * (sLocalThetaNormOneShift F S f (q * h) g * (ω (q * h))⁻¹) := by
    funext h
    rw [hshift h, hω_inv h]
    ring
  rw [hcongr, integral_const_mul,
    integral_mul_left_eq_self (fun h ↦ sLocalThetaNormOneShift F S f h g * (ω h)⁻¹) q]

/-- $\mathcal{O}_{F, S}^\times$-invariance of $\Phi_{F, S, \omega}(f)$. -/
theorem sLocalHomogTheta_sUnit_mul (ω : SIdeleClassNormOne F S →* ℂ) (hω : Continuous ω)
    (f : SAdeleSchwartz F S) (η : (S : Set (HeightOneSpectrum (𝓞 F))).unit F)
    (g : SIdeleGroup F S) :
    sLocalHomogTheta F S ω hω f (sUnitEmbedding F S η * g) =
      sLocalHomogTheta F S ω hω f g := by
  have h := sLocalHomogTheta_normOne_mul F S ω hω f (sUnitNormOneEmbedding F S η) g
  have hmk : (QuotientGroup.mk (sUnitNormOneEmbedding F S η) : SIdeleClassNormOne F S) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨η, rfl⟩
  rw [hmk, map_one, one_mul] at h
  exact h

/-- Radial representation along any continuous homomorphic section
$\tau : \mathbb{R}_{>0} \to \mathrm{GL}_1(A_{F, S})$: every $g \in \mathrm{GL}_1(A_{F, S})$
writes as $g = u \cdot \tau(|g|_{F, S})$ with $u \in \mathrm{GL}_1(A_{F, S})^1$, and
$\Phi_{F, S, \omega}(f)(g) = \omega(\bar{u}) \, \Phi_{F, S, \omega}(f)(\tau(|g|_{F, S}))$. -/
theorem sLocalHomogTheta_eq_char_mul_section
    (τ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) (hτ : Function.RightInverse τ (sIdeleNorm F S))
    (ω : SIdeleClassNormOne F S →* ℂ) (hω : Continuous ω)
    (f : SAdeleSchwartz F S) (g : SIdeleGroup F S) :
    ∃ u : sIdeleNormOne F S,
      g = u.1 * τ (sIdeleNorm F S g) ∧
      sLocalHomogTheta F S ω hω f g =
        ω (QuotientGroup.mk u) * sLocalHomogTheta F S ω hω f (τ (sIdeleNorm F S g)) := by
  let u : sIdeleNormOne F S := ⟨g * (τ (sIdeleNorm F S g))⁻¹,
    (mem_sIdeleNormOne_iff F S).mpr (by rw [map_mul, map_inv, hτ, mul_inv_cancel])⟩
  have hg : g = u.1 * τ (sIdeleNorm F S g) := by
    simp [u]
  refine ⟨u, hg, ?_⟩
  conv_lhs => rw [hg]
  exact sLocalHomogTheta_normOne_mul F S ω hω f u (τ (sIdeleNorm F S g))

/-- Pointwise bound of $\|\Phi_{F, S, \omega}(f)(g)\|$ by the supremum of $\|\Phi_{F, S}(f)(h g)\|$
over $h \in \mathrm{GL}_1(A_{F, S})^1$: in particular, for $|g|_{F, S} \ge 1$,
$|g|_{F, S}^N \|\Phi_{F, S, \omega}(f)(g)\| \le q_N(f)$. -/
theorem mul_norm_sLocalHomogTheta_le_decaySeminorm (ω : SIdeleClassNormOne F S →* ℂ)
    (hω : Continuous ω) (N : ℕ) (f : SAdeleSchwartz F S) {g : SIdeleGroup F S}
    (hg : 1 ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ)) :
    ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N * ‖sLocalHomogTheta F S ω hω f g‖ ≤
      sLocalThetaDecaySeminorm F S N f := by
  have ht_pos : 0 < ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N :=
    pow_pos (lt_of_lt_of_le zero_lt_one hg) N
  have hpt : ∀ h : SIdeleClassNormOne F S,
      ‖sLocalThetaNormOneShift F S f h g * (ω h)⁻¹‖ ≤
        sLocalThetaDecaySeminorm F S N f / ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N := by
    intro h
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective h
    rw [sLocalThetaNormOneShift_mk, norm_mul, norm_inv,
      norm_char_eq_one_of_continuous F S ω hω _, inv_one, mul_one]
    have hnorm_ug : sIdeleNorm F S (u.1 * g) = sIdeleNorm F S g := by
      rw [map_mul, (mem_sIdeleNormOne_iff F S).mp u.2, one_mul]
    have hug1 : 1 ≤ ((sIdeleNorm F S (u.1 * g) : ℝ≥0) : ℝ) := by
      rw [hnorm_ug]; exact hg
    have hbd := mul_norm_sLocalTheta_le_decaySeminorm F S N f hug1
    rw [hnorm_ug] at hbd
    exact (le_div_iff₀ ht_pos).mpr (by rwa [mul_comm])
  have hint_le : ‖sLocalHomogTheta F S ω hω f g‖ ≤
      sLocalThetaDecaySeminorm F S N f / ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N := by
    have h := norm_integral_le_of_norm_le_const (μ := sIdeleClassNormOneHaar F S)
      (C := sLocalThetaDecaySeminorm F S N f / ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N)
      (ae_of_all _ hpt)
    simpa only [sLocalHomogTheta_apply, sLocalHomogThetaFun_def, probReal_univ, mul_one] using h
  have := (le_div_iff₀ ht_pos).mp hint_le
  rwa [mul_comm] at this

/-- Inherited uniform rapid decay for $\Phi_{F, S, \omega}$ over any von Neumann bounded subset
$B \subseteq \mathcal{S}(A_{F, S})$, uniformly over all continuous characters $\omega$ of
$J_{F, S}^1$! -/
theorem exists_const_norm_sLocalHomogTheta_le_on_bounded
    {B : Set (SAdeleSchwartz F S)} (hB : IsVonNBounded ℂ B) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ω : SIdeleClassNormOne F S →* ℂ) (hω : Continuous ω),
      ∀ f ∈ B, ∀ g : SIdeleGroup F S, 1 ≤ ((sIdeleNorm F S g : ℝ≥0) : ℝ) →
      ‖sLocalHomogTheta F S ω hω f g‖ ≤ C * (((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N)⁻¹ := by
  obtain ⟨C, hC_pos, hC⟩ := bddAbove_image_of_isVonNBounded_of_continuous_seminorm F S hB
    (continuous_sLocalThetaDecaySeminorm F S N)
  refine ⟨C, hC_pos, fun ω hω f hf g hg ↦ ?_⟩
  have ht_pos : 0 < ((sIdeleNorm F S g : ℝ≥0) : ℝ) ^ N :=
    pow_pos (lt_of_lt_of_le zero_lt_one hg) N
  rw [← div_eq_mul_inv, le_div_iff₀ ht_pos, mul_comm]
  exact (mul_norm_sLocalHomogTheta_le_decaySeminorm F S ω hω N f hg).trans (hC f hf)

end HomogeneousTheta

/-! ### Explicit non-vacuity witnesses on $F = \mathbb{Q}$ -/

section NonVacuity

variable (F) in
/-- The indicator function of the compact open integral box $\prod_{v \in S} \mathcal{O}_v$ inside
$A_{F, S_f} = \prod_{v \in S} F_v$, as an element of `SFiniteSchwartz F S`. -/
def sFiniteIntegerIndicator (S : Finset (HeightOneSpectrum (𝓞 F))) : SFiniteSchwartz F S := by
  classical
  let K : Set (SFiniteAdeleRing F S) :=
    Set.pi Set.univ fun v : S ↦ (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))
  have hK_open : IsOpen K :=
    isOpen_set_pi Set.finite_univ fun v _ ↦ Valued.isOpen_valuationSubring (v.1.adicCompletion F)
  have hK_comp : IsCompact K := by
    refine isCompact_univ_pi fun v ↦ ?_
    have : IsNonarchimedeanLocalField (v.1.adicCompletion F) := inferInstance
    have : CompactSpace (v.1.adicCompletionIntegers F) := inferInstance
    have hr := isCompact_range
      (continuous_subtype_val : Continuous fun x : v.1.adicCompletionIntegers F ↦
        (x : v.1.adicCompletion F))
    convert hr using 1
    ext x
    simp
  have hK_closed : IsClosed K := hK_comp.isClosed
  refine ⟨K.indicator (fun _ ↦ (1 : ℂ)), ?_, ?_⟩
  · rw [IsLocallyConstant.iff_isOpen_fiber]
    intro y
    by_cases hy1 : y = 1
    · subst hy1
      have hpre : K.indicator (fun _ ↦ (1 : ℂ)) ⁻¹' {1} = K := by
        ext x
        simp [Set.indicator]
      rw [hpre]
      exact hK_open
    · by_cases hy0 : y = 0
      · subst hy0
        have hpre : K.indicator (fun _ ↦ (1 : ℂ)) ⁻¹' {0} = Kᶜ := by
          ext x
          simp [Set.indicator]
        rw [hpre]
        exact hK_closed.isOpen_compl
      · have hpre : K.indicator (fun _ ↦ (1 : ℂ)) ⁻¹' {y} = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx]; exact Ne.symm hy1
          · rw [Set.indicator_of_notMem hx]; exact Ne.symm hy0
        rw [hpre]
        exact isOpen_empty
  · rw [HasCompactSupport]
    have hsupp : Function.support (K.indicator (fun _ ↦ (1 : ℂ))) ⊆ K := fun x hx ↦ by
      by_contra hnot
      exact hx (Set.indicator_of_notMem hnot _)
    have htsupp : tsupport (K.indicator (fun _ ↦ (1 : ℂ))) ⊆ K :=
      closure_minimal hsupp hK_closed
    exact hK_comp.of_isClosed_subset isClosed_closure htsupp

variable (F) in
/-- At any $S$-adeles point whose finite coordinates are all $v$-adic integers,
`sFiniteIntegerIndicator F S` evaluates to `1`. -/
@[simp]
theorem sFiniteIntegerIndicator_apply_one (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (sFiniteIntegerIndicator F S).1 1 = 1 := by
  classical
  change (Set.pi Set.univ fun v : S ↦
    (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))).indicator (fun _ ↦ (1 : ℂ)) 1 = 1
  rw [Set.indicator_of_mem]
  intro v _
  exact one_mem (v.1.adicCompletionIntegers F)

variable (F) in
/-- `sFiniteIntegerIndicator F S` takes real values in `{0, 1}` (hence has nonnegative real
part). -/
theorem sFiniteIntegerIndicator_re_nonneg (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : SFiniteAdeleRing F S) :
    0 ≤ ((sFiniteIntegerIndicator F S).1 x).re ∧
      ((sFiniteIntegerIndicator F S).1 x).im = 0 := by
  classical
  change 0 ≤ ((Set.pi Set.univ fun v : S ↦
    (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))).indicator
      (fun _ ↦ (1 : ℂ)) x).re ∧
    ((Set.pi Set.univ fun v : S ↦
    (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))).indicator
      (fun _ ↦ (1 : ℂ)) x).im = 0
  by_cases hx : x ∈ Set.pi Set.univ fun v : S ↦
      (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))
  · rw [Set.indicator_of_mem hx]; simp
  · rw [Set.indicator_of_notMem hx]; simp

variable (F) in
/-- Explicit archimedean Gaussian Schwartz function $\exp(-\pi \sum_w |x_w|^2)$ on $F_\infty$,
built via `TauCeti.LFunctions.archGaussianSchwartz`. -/
def archGaussianTest : ArchSchwartz F :=
  TauCeti.LFunctions.archGaussianSchwartz (fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)

variable (F) in
/-- Concrete test function $f_0 = g_\infty \otimes \mathbf{1}_{\prod_{v \in S} \mathcal{O}_v}$ in
$\mathcal{S}(A_{F, S})$. -/
def sGaussianTest (S : Finset (HeightOneSpectrum (𝓞 F))) : SAdeleSchwartz F S :=
  pureTensor F S (archGaussianTest F) (sFiniteIntegerIndicator F S)

variable (F) in
/-- **Non-vacuity for $\Phi_{F, S}$** (valid for EVERY number field $F$ and EVERY finite set of
finite places $S$!): the Gaussian test function `sGaussianTest F S` satisfies
`0 < (sLocalTheta F S (sGaussianTest F S) 1).re`, hence
`sLocalTheta F S (sGaussianTest F S) 1 ≠ 0`. -/
theorem sLocalTheta_sGaussianTest_one_re_pos (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 < (sLocalTheta F S (sGaussianTest F S) 1).re := by
  have hsum := summable_sLocalThetaTerm F S (sGaussianTest F S) 1
  have hre_eq : (sLocalTheta F S (sGaussianTest F S) 1).re =
      ∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
        (sLocalThetaTerm F S (sGaussianTest F S) ξ 1).re := by
    rw [sLocalTheta_apply, sLocalThetaFun_def]
    exact Complex.reCLM.map_tsum hsum
  rw [hre_eq]
  have hre_sum : Summable fun ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      (sLocalThetaTerm F S (sGaussianTest F S) ξ 1).re :=
    Complex.reCLM.summable hsum
  have hnonneg : ∀ ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
      0 ≤ (sLocalThetaTerm F S (sGaussianTest F S) ξ 1).re := by
    intro ξ
    set z : mixedSpace F := InfiniteAdeleRing.homeomorphMixedSpace F
      (((sUnitEmbedding F S ξ * 1 : SIdeleGroup F S) : SAdeleRing F S).1)
    set y : SFiniteAdeleRing F S :=
      (((sUnitEmbedding F S ξ * 1 : SIdeleGroup F S) : SAdeleRing F S).2)
    rw [sLocalThetaTerm_apply, sGaussianTest, coe_pureTensor, archSchwartzEval_apply]
    change 0 ≤ (archGaussianTest F z * (sFiniteIntegerIndicator F S).1 y).re
    rw [Complex.mul_re]
    have hg_pos : 0 < (archGaussianTest F z).re := by
      simp [archGaussianTest, archGaussian_re_pos]
    have hg_im : (archGaussianTest F z).im = 0 := by
      simp [archGaussianTest]
    have hf := sFiniteIntegerIndicator_re_nonneg F S y
    rw [hg_im, hf.2, mul_zero, sub_zero]
    exact mul_nonneg hg_pos.le hf.1
  have h1_pos : 0 < (sLocalThetaTerm F S (sGaussianTest F S) 1 1).re := by
    have hval : sLocalThetaTerm F S (sGaussianTest F S) 1 1 =
        archGaussianTest F (InfiniteAdeleRing.homeomorphMixedSpace F 1) * 1 := by
      simp [sLocalThetaTerm_apply, sGaussianTest, coe_pureTensor, archSchwartzEval_apply]
    rw [hval, mul_one]
    simp [archGaussianTest, archGaussian_re_pos]
  exact lt_of_lt_of_le h1_pos (hre_sum.le_tsum 1 fun ξ _ ↦ hnonneg ξ)

/-- Concrete non-vacuity of $\Phi_{\mathbb{Q}, S}$: the operator is nontrivial on
`sGaussianTest ℚ S` for every finite set $S$ of finite places of $\mathbb{Q}$. -/
theorem sLocalTheta_rat_gaussian_one_ne_zero (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    sLocalTheta ℚ S (sGaussianTest ℚ S) 1 ≠ 0 := fun h0 ↦ by
  have h := sLocalTheta_sGaussianTest_one_re_pos ℚ S
  rw [h0, Complex.zero_re] at h
  exact lt_irrefl 0 h

/-- For $F = \mathbb{Q}$ and $S = \emptyset$, the norm-one idele class group
$J_{\mathbb{Q}, \emptyset}^1 = \mathbb{R}^\times_{\pm 1} / \{\pm 1\}$ is trivial. -/
theorem subsingleton_sIdeleClassNormOne_rat_empty :
    Subsingleton (SIdeleClassNormOne ℚ ∅) := by
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  obtain ⟨u₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨u₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  suffices ∀ u : sIdeleNormOne ℚ ∅, (QuotientGroup.mk u : SIdeleClassNormOne ℚ ∅) = 1 by
    rw [this u₁, this u₂]
  intro u
  rw [QuotientGroup.eq_one_iff]
  have hnorm : ((sIdeleNorm ℚ ∅ u.1 : ℝ≥0) : ℝ) = 1 := by
    rw [(mem_sIdeleNormOne_iff ℚ ∅).mp u.2]; simp
  rw [coe_sIdeleNorm] at hnorm
  have hfin : ∏ v : (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))),
      ‖(sIdeleFiniteCoord v u.1 : v.1.adicCompletion ℚ)‖ = 1 := Finset.prod_empty
  rw [hfin, mul_one] at hnorm
  have hw_uniq : ∀ w : InfinitePlace ℚ, w = Rat.infinitePlace := fun w ↦ Subsingleton.elim _ _
  have hprod_eq : ∏ w : InfinitePlace ℚ,
      completionNormalizedAbsValue w (sIdeleInfiniteCoord w u.1) =
      completionNormalizedAbsValue Rat.infinitePlace
        (sIdeleInfiniteCoord Rat.infinitePlace u.1) := by
    rw [Fintype.prod_unique]
    congr 1
  rw [hprod_eq] at hnorm
  have hreal : Rat.infinitePlace.IsReal := Rat.isReal_infinitePlace
  set x : ℝ := InfinitePlace.Completion.extensionEmbeddingOfIsReal hreal
    (sIdeleInfiniteCoord Rat.infinitePlace u.1 : Rat.infinitePlace.Completion)
  have habs_x : |x| = 1 := by
    have hnorm_x : ‖(sIdeleInfiniteCoord Rat.infinitePlace u.1 : Rat.infinitePlace.Completion)‖ =
        |x| := by
      have hiso := Isometry.norm_map_of_map_zero
        (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hreal)
        (map_zero _)
        (sIdeleInfiniteCoord Rat.infinitePlace u.1 : Rat.infinitePlace.Completion)
      simpa [x, Real.norm_eq_abs] using hiso.symm
    have hmult : Rat.infinitePlace.mult = 1 := by
      simp [InfinitePlace.mult, hreal]
    have hval : completionNormalizedAbsValue Rat.infinitePlace
        (sIdeleInfiniteCoord Rat.infinitePlace u.1) = |x| := by
      rw [completionNormalizedAbsValue_apply, hmult, pow_one, hnorm_x]
    rwa [hval] at hnorm
  have hx_pm : x = 1 ∨ x = -1 := abs_eq (by norm_num) |>.mp habs_x
  have hcoord_eq (ε : ℚˣ) (hε : ((ε : ℚ) : ℝ) = x) :
      (sIdeleInfiniteCoord Rat.infinitePlace u.1 : Rat.infinitePlace.Completion) =
        algebraMap ℚ Rat.infinitePlace.Completion (ε : ℚ) := by
    apply (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hreal).injective
    have hmap : InfinitePlace.Completion.extensionEmbeddingOfIsReal hreal
        (algebraMap ℚ Rat.infinitePlace.Completion (ε : ℚ)) = ((ε : ℚ) : ℝ) := by
      let f : ℚ →+* ℝ := (InfinitePlace.Completion.extensionEmbeddingOfIsReal hreal).comp
        (algebraMap ℚ Rat.infinitePlace.Completion)
      exact map_ratCast f (ε : ℚ)
    rw [hmap, hε]
  rcases hx_pm with hx1 | hxm1
  · refine ⟨1, Subtype.ext (sIdeleGroup_ext (fun w ↦ ?_)
      (fun v ↦ (Finset.notMem_empty v.1 v.2).elim))⟩
    have hw := hw_uniq w
    subst hw
    apply Units.ext
    change (sIdeleInfiniteCoord Rat.infinitePlace (sUnitEmbedding ℚ ∅ 1) :
      Rat.infinitePlace.Completion) =
      (sIdeleInfiniteCoord Rat.infinitePlace u.1 : Rat.infinitePlace.Completion)
    rw [map_one, map_one, Units.val_one, hcoord_eq 1 (by simp [hx1]), Units.val_one, map_one]
  · let negOne : (((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
        Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) :=
      ⟨-1, fun v _ ↦ by simp⟩
    refine ⟨negOne,
      Subtype.ext (sIdeleGroup_ext (fun w ↦ ?_)
        (fun v ↦ (Finset.notMem_empty v.1 v.2).elim))⟩
    have hw := hw_uniq w
    subst hw
    apply Units.ext
    change (sIdeleInfiniteCoord Rat.infinitePlace (sUnitEmbedding ℚ ∅ negOne) :
      Rat.infinitePlace.Completion) =
      (sIdeleInfiniteCoord Rat.infinitePlace u.1 : Rat.infinitePlace.Completion)
    rw [hcoord_eq (-1) (by simp [hxm1]), coe_sIdeleInfiniteCoord, coe_sUnitEmbedding,
      SUnitDecay.sAdeleRingAlgebraMap_fst]
    rfl

/-- Concrete non-vacuity of $\Phi_{\mathbb{Q}, \emptyset, 1}$: for the trivial character
$\omega = 1$ on $J_{\mathbb{Q}, \emptyset}^1$ and the Gaussian test function
$f_0 \in \mathcal{S}(A_{\mathbb{Q}, \emptyset})$, we have
$\Phi_{\mathbb{Q}, \emptyset, 1}(f_0)(1) = \Phi_{\mathbb{Q}, \emptyset}(f_0)(1) \ne 0$. -/
theorem sLocalHomogTheta_rat_empty_gaussian_one_ne_zero :
    sLocalHomogTheta ℚ ∅ 1 continuous_const (sGaussianTest ℚ ∅) 1 ≠ 0 := by
  have : Subsingleton (SIdeleClassNormOne ℚ ∅) := subsingleton_sIdeleClassNormOne_rat_empty
  have hconst : (fun h : SIdeleClassNormOne ℚ ∅ ↦
      sLocalThetaNormOneShift ℚ ∅ (sGaussianTest ℚ ∅) h 1 *
        ((1 : SIdeleClassNormOne ℚ ∅ →* ℂ) h)⁻¹) =
      fun _ ↦ sLocalTheta ℚ ∅ (sGaussianTest ℚ ∅) 1 := by
    funext h
    have hh : h = QuotientGroup.mk (1 : sIdeleNormOne ℚ ∅) := Subsingleton.elim _ _
    rw [hh, sLocalThetaNormOneShift_mk]
    simp
  have heq : sLocalHomogTheta ℚ ∅ 1 continuous_const (sGaussianTest ℚ ∅) 1 =
      sLocalTheta ℚ ∅ (sGaussianTest ℚ ∅) 1 := by
    rw [sLocalHomogTheta_apply, sLocalHomogThetaFun_def, hconst, integral_const, probReal_univ,
      one_smul]
  rw [heq]
  exact sLocalTheta_rat_gaussian_one_ne_zero ∅

variable (F) in
/-- Every value of $\Phi_{F, S}(f_0)$ for the Gaussian test function `sGaussianTest F S` has
nonnegative real part. -/
theorem sLocalTheta_sGaussianTest_re_nonneg (S : Finset (HeightOneSpectrum (𝓞 F)))
    (g : SIdeleGroup F S) :
    0 ≤ (sLocalTheta F S (sGaussianTest F S) g).re := by
  have hsum := summable_sLocalThetaTerm F S (sGaussianTest F S) g
  have hre_eq : (sLocalTheta F S (sGaussianTest F S) g).re =
      ∑' ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
        (sLocalThetaTerm F S (sGaussianTest F S) ξ g).re := by
    rw [sLocalTheta_apply, sLocalThetaFun_def]
    exact Complex.reCLM.map_tsum hsum
  rw [hre_eq]
  refine tsum_nonneg fun ξ ↦ ?_
  set z : mixedSpace F := InfiniteAdeleRing.homeomorphMixedSpace F
    (((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S).1)
  set y : SFiniteAdeleRing F S :=
    (((sUnitEmbedding F S ξ * g : SIdeleGroup F S) : SAdeleRing F S).2)
  rw [sLocalThetaTerm_apply, sGaussianTest, coe_pureTensor, archSchwartzEval_apply]
  change 0 ≤ (archGaussianTest F z * (sFiniteIntegerIndicator F S).1 y).re
  rw [Complex.mul_re]
  have hg_pos : 0 < (archGaussianTest F z).re := by
    simp [archGaussianTest, archGaussian_re_pos]
  have hg_im : (archGaussianTest F z).im = 0 := by
    simp [archGaussianTest]
  have hf := sFiniteIntegerIndicator_re_nonneg F S y
  rw [hg_im, hf.2, mul_zero, sub_zero]
  exact mul_nonneg hg_pos.le hf.1

variable (F) in
/-- Non-vacuity of $\Phi_{F, S, 1}$ for every number field $F$ and every finite set $S$ of finite
places: the trivial-character homogeneous $\theta$-function of `sGaussianTest F S` has strictly
positive real part at `1`, hence is nonzero. -/
theorem sLocalHomogTheta_sGaussianTest_one_re_pos (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 < (sLocalHomogTheta F S 1 continuous_const (sGaussianTest F S) 1).re := by
  let φ : SIdeleClassNormOne F S → ℝ :=
    fun h ↦ (sLocalThetaNormOneShift F S (sGaussianTest F S) h 1).re
  have hfun : (fun h : SIdeleClassNormOne F S ↦
      sLocalThetaNormOneShift F S (sGaussianTest F S) h 1 *
        ((1 : SIdeleClassNormOne F S →* ℂ) h)⁻¹) =
      fun h ↦ sLocalThetaNormOneShift F S (sGaussianTest F S) h 1 := by
    funext h
    rw [MonoidHom.one_apply, inv_one, mul_one]
  have hint : Integrable (fun h : SIdeleClassNormOne F S ↦
      sLocalThetaNormOneShift F S (sGaussianTest F S) h 1) (sIdeleClassNormOneHaar F S) := by
    rw [← hfun]
    exact integrable_homogThetaIntegrand F S (sIdeleClassNormOneHaar F S) 1 continuous_const
      (sGaussianTest F S) 1
  have hre_eq : (sLocalHomogTheta F S 1 continuous_const (sGaussianTest F S) 1).re =
      ∫ h : SIdeleClassNormOne F S, φ h ∂(sIdeleClassNormOneHaar F S) := by
    rw [sLocalHomogTheta_apply, sLocalHomogThetaFun_def, hfun, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint]
    rfl
  rw [hre_eq]
  have hφ_cont : Continuous φ :=
    Complex.continuous_re.comp
      (continuous_sLocalThetaNormOneShift_left F S (sGaussianTest F S) 1)
  have hφ_nonneg : ∀ h : SIdeleClassNormOne F S, 0 ≤ φ h := by
    intro h
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective h
    dsimp only [φ]
    rw [sLocalThetaNormOneShift_mk]
    exact sLocalTheta_sGaussianTest_re_nonneg F S (u.1 * 1)
  have hφ_one_pos : 0 < φ (QuotientGroup.mk (1 : sIdeleNormOne F S)) := by
    dsimp only [φ]
    rw [sLocalThetaNormOneShift_mk, Subgroup.coe_one, one_mul]
    exact sLocalTheta_sGaussianTest_one_re_pos F S
  have hφ_int : Integrable φ (sIdeleClassNormOneHaar F S) :=
    hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let U : Set (SIdeleClassNormOne F S) :=
    {h | φ (QuotientGroup.mk (1 : sIdeleNormOne F S)) / 2 < φ h}
  have hU_open : IsOpen U := isOpen_lt continuous_const hφ_cont
  have h1U : QuotientGroup.mk (1 : sIdeleNormOne F S) ∈ U := by
    change φ (QuotientGroup.mk (1 : sIdeleNormOne F S)) / 2 <
      φ (QuotientGroup.mk (1 : sIdeleNormOne F S))
    linarith
  have hμU_pos : 0 < sIdeleClassNormOneHaar F S U :=
    hU_open.measure_pos (sIdeleClassNormOneHaar F S) ⟨_, h1U⟩
  have hμU_ne_top : sIdeleClassNormOneHaar F S U ≠ ⊤ :=
    measure_ne_top (sIdeleClassNormOneHaar F S) U
  have hreal_pos : 0 < (sIdeleClassNormOneHaar F S).real U :=
    ENNReal.toReal_pos hμU_pos.ne' hμU_ne_top
  have hsub : ∫ h in U, φ h ∂(sIdeleClassNormOneHaar F S) ≤
      ∫ h, φ h ∂(sIdeleClassNormOneHaar F S) :=
    setIntegral_le_integral hφ_int (ae_of_all _ hφ_nonneg)
  have hlow : (φ (QuotientGroup.mk (1 : sIdeleNormOne F S)) / 2) *
      (sIdeleClassNormOneHaar F S).real U ≤
      ∫ h in U, φ h ∂(sIdeleClassNormOneHaar F S) := by
    have hconst : (φ (QuotientGroup.mk (1 : sIdeleNormOne F S)) / 2) *
        (sIdeleClassNormOneHaar F S).real U =
        ∫ _ in U, (φ (QuotientGroup.mk (1 : sIdeleNormOne F S)) / 2)
          ∂(sIdeleClassNormOneHaar F S) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    exact setIntegral_mono_on (integrableOn_const hμU_ne_top) hφ_int.integrableOn
      hU_open.measurableSet fun h hh ↦ le_of_lt hh
  exact lt_of_lt_of_le (mul_pos (half_pos hφ_one_pos) hreal_pos) (hlow.trans hsub)

end NonVacuity

end NumberField.AdelicTheta
