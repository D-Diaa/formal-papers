/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_3_2.SAdele
public import PaperLib.NumberTheory.AdelicTheta.Sec2_3_2.SSchwartz
public import PaperLib.NumberTheory.AdelicTheta.Sec2_3_2.STheta
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Compatibility of `S`-local adelic `θ`-functions with directional derivatives

Let `F` be a number field and `S` a finite set of finite places of `F` (paired with all
Archimedean places of `F`). This module assembles the `S`-local theory of directional derivatives
along continuous 1-parameter subgroups `γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})` acting on the `S`-local
Schwartz–Bruhat space `𝓢(𝔸_{F,S})` and on the `S`-local adelic `θ`-functions `Φ_{F,S}(f)` and
`Φ_{F,S,ω}(f)`.

## Architecture

* `PaperLib.NumberTheory.AdelicTheta.Sec2_3_2.SAdele`: the `S`-adele ring `𝔸_{F,S}`, the
  `S`-idele group `GL₁(𝔸_{F,S})`, the `S`-unit embedding `𝒪_{F,S}ˣ ↪ GL₁(𝔸_{F,S})`, compactness of
  the norm-one `S`-idele class group `J_{F,S}¹`, and smooth classification of continuous
  1-parameter subgroups `γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})`.
* `PaperLib.NumberTheory.AdelicTheta.Sec2_3_2.SSchwartz`: the `S`-local Schwartz–Bruhat space
  `𝓢(𝔸_{F,S})` with its Hausdorff locally convex inductive-limit topology, the continuous linear
  directional derivative operator `∂_γ : 𝓢(𝔸_{F,S}) →L[ℂ] 𝓢(𝔸_{F,S})`, and the pointwise
  difference-quotient limit theorem.
* `PaperLib.NumberTheory.AdelicTheta.Sec2_3_2.STheta`: uniform lattice-summable majorants on
  compact subsets of `GL₁(𝔸_{F,S})`, absolute convergence, continuity, and `𝒪_{F,S}ˣ`-invariance
  of `Φ_{F,S}(f)` and `Φ_{F,S,ω}(f)`, and commutation of directional differentiation along `γ`
  with both `Φ_{F,S}` and `Φ_{F,S,ω}`.

## Main results

* `NumberField.AdelicTheta.dirDeriv_sSchwartz_properties`: for every continuous 1-parameter subgroup
  `γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})`, the directional derivative operator `∂_γ = sSchwartzDirDerivCLM γ`
  is a continuous `ℂ`-linear endomorphism of `𝓢(𝔸_{F,S})` such that for every `f ∈ 𝓢(𝔸_{F,S})`,
  `∂_γ f` is continuous on `𝔸_{F,S}` and `(f(γ(t)x) - f(x)) / (t - 1) → (∂_γ f)(x)` as `t → 1`
  for every `x ∈ 𝔸_{F,S}`.
* `NumberField.AdelicTheta.dirDeriv_sTheta_and_sThetaChar` and
  `NumberField.AdelicTheta.dirDeriv_sThetaCharHaar`: for every continuous character
  `ω : J_{F,S}¹ →ₜ* ℂˣ`, every finite Borel measure `μ` on `J_{F,S}¹` (in particular normalized
  Haar measure `TauCeti.haarProb`), every continuous 1-parameter subgroup `γ`, and every
  `f ∈ 𝓢(𝔸_{F,S})`, both `Φ_{F,S}(f)` and `Φ_{F,S,ω}(f)` are continuous and
  `𝒪_{F,S}ˣ`-invariant on `GL₁(𝔸_{F,S})`, their directional derivatives along `γ` exist at every
  `g ∈ GL₁(𝔸_{F,S})`, depend continuously on `g`, and satisfy
  `∂_γ Φ_{F,S}(f) = Φ_{F,S}(∂_γ f)` and `∂_γ Φ_{F,S,ω}(f) = Φ_{F,S,ω}(∂_γ f)`.
* Concrete non-vacuity witnesses (`standardGaussianSSchwartz`,
  `sSchwartzDirDerivCLM_standardGaussian_ne_zero`, `sTheta_standardGaussian_one_re_pos`,
  `sThetaCharHaar_standardGaussian_one_re_pos`, `rat_nonvacuity_witness`) instantiating the full
  pipeline on every number field `F` and every finite set of finite places `S`, including `F = ℚ`.
-/

public section

noncomputable section

open Filter IsDedekindDomain HeightOneSpectrum MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set Topology
open NumberField.AdelicTheta.SUnitDecay (SAdeleRing SIdeleGroup SIdeleClassGroup sUnitEmbedding
  sIdeleNorm sIdeleNormSection)
open scoped NNReal Real SchwartzMap NumberField.AdelicTheta NumberField.AdelicTheta.SUnitDecay

namespace NumberField.AdelicTheta

variable {F : Type*} [Field F] [NumberField F]

attribute [local instance] instDecidablePredIsReal instDecidablePredIsComplex

/-! ### Bundled statements of the main theorems -/

section MainTheorems

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

/-- **Directional derivatives on `𝓢(𝔸_{F,S})`**: for every number field `F`, finite set `S` of
finite places, and continuous 1-parameter subgroup `γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})`, the operator
`∂_γ = sSchwartzDirDerivCLM γ : 𝓢(𝔸_{F,S}) →L[ℂ] 𝓢(𝔸_{F,S})` is continuous for the Hausdorff
locally convex topology on `𝓢(𝔸_{F,S})`, and for every `f ∈ 𝓢(𝔸_{F,S})`:
1. `(f(γ(t)x) - f(x)) / (t - 1) → (∂_γ f)(x)` as `t → 1` (`t ≠ 1`) for every `x ∈ 𝔸_{F,S}`;
2. `x ↦ (∂_γ f)(x)` is continuous on `𝔸_{F,S}`. -/
theorem dirDeriv_sSchwartz_properties (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) :
    Continuous (sSchwartzDirDerivCLM γ) ∧
    ∀ f : SSchwartzBruhat F S,
      Continuous (sSchwartzDirDerivCLM γ f) ∧
      ∀ x : SAdeleRing F S,
        Tendsto (fun t : ℝ≥0ˣ ↦
            (((t : ℝ≥0) : ℝ) - 1)⁻¹ • (f ((γ t : SAdeleRing F S) * x) - f x))
          (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 (sSchwartzDirDerivCLM γ f x)) :=
  ⟨continuous_sSchwartzDirDerivCLM γ, fun f ↦
    ⟨continuous_sSchwartzDirDeriv γ f, fun x ↦ tendsto_sSchwartz_dirDeriv γ f x⟩⟩

/-- **Existence and compatibility of directional derivatives on `S`-idele classes**: for every
number field `F`, finite set `S` of finite places, continuous character `ω : J_{F,S}¹ →ₜ* ℂˣ`,
finite Borel measure `μ` on `J_{F,S}¹`, continuous 1-parameter subgroup
`γ : ℝ>0 →ₜ* GL₁(𝔸_{F,S})`, and `f ∈ 𝓢(𝔸_{F,S})`:
1. `Φ_{F,S}(f)` and `Φ_{F,S}(∂_γ f)` are continuous, `𝒪_{F,S}ˣ`-invariant functions on
   `GL₁(𝔸_{F,S})`, and `(Φ_{F,S}(f)(γ(t)g) - Φ_{F,S}(f)(g)) / (t - 1) → Φ_{F,S}(∂_γ f)(g)`
   as `t → 1` for every `g ∈ GL₁(𝔸_{F,S})`;
2. `Φ_{F,S,ω}(f)` and `Φ_{F,S,ω}(∂_γ f)` are continuous, `𝒪_{F,S}ˣ`-invariant functions on
   `GL₁(𝔸_{F,S})`, and `(Φ_{F,S,ω}(f)(γ(t)g) - Φ_{F,S,ω}(f)(g)) / (t - 1) → Φ_{F,S,ω}(∂_γ f)(g)`
   as `t → 1` for every `g ∈ GL₁(𝔸_{F,S})`. -/
theorem dirDeriv_sTheta_and_sThetaChar [MeasurableSpace (sIdeleClassNormOne F S)]
    [BorelSpace (sIdeleClassNormOne F S)]
    (μ : Measure (sIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) :
    (Continuous (sTheta f) ∧ Continuous (sTheta (sSchwartzDirDerivCLM γ f)) ∧
      (∀ (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (g : SIdeleGroup F S),
        sTheta f (sUnitEmbedding (S := S) u * g) = sTheta f g ∧
        sTheta (sSchwartzDirDerivCLM γ f) (sUnitEmbedding (S := S) u * g) =
          sTheta (sSchwartzDirDerivCLM γ f) g) ∧
      ∀ g : SIdeleGroup F S,
        Tendsto (fun t : ℝ≥0ˣ ↦
            (((t : ℝ≥0) : ℝ) - 1)⁻¹ • (sTheta f (γ t * g) - sTheta f g))
          (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 (sTheta (sSchwartzDirDerivCLM γ f) g))) ∧
    (Continuous (sThetaChar μ ω f) ∧ Continuous (sThetaChar μ ω (sSchwartzDirDerivCLM γ f)) ∧
      (∀ (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (g : SIdeleGroup F S),
        sThetaChar μ ω f (sUnitEmbedding (S := S) u * g) = sThetaChar μ ω f g ∧
        sThetaChar μ ω (sSchwartzDirDerivCLM γ f) (sUnitEmbedding (S := S) u * g) =
          sThetaChar μ ω (sSchwartzDirDerivCLM γ f) g) ∧
      ∀ g : SIdeleGroup F S,
        Tendsto (fun t : ℝ≥0ˣ ↦
            (((t : ℝ≥0) : ℝ) - 1)⁻¹ • (sThetaChar μ ω f (γ t * g) - sThetaChar μ ω f g))
          (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 (sThetaChar μ ω (sSchwartzDirDerivCLM γ f) g))) :=
  ⟨⟨continuous_sTheta f, continuous_sTheta (sSchwartzDirDerivCLM γ f),
    fun u g ↦ ⟨sTheta_sUnit_mul f u g, sTheta_sUnit_mul _ u g⟩,
    fun g ↦ tendsto_sTheta_dirDeriv γ f g⟩,
   ⟨continuous_sThetaChar μ ω f, continuous_sThetaChar μ ω (sSchwartzDirDerivCLM γ f),
    fun u g ↦ ⟨sThetaChar_sUnit_mul μ ω f u g, sThetaChar_sUnit_mul μ ω _ u g⟩,
    fun g ↦ tendsto_sThetaChar_dirDeriv μ ω γ f g⟩⟩

/-- Canonical specialization of `dirDeriv_sTheta_and_sThetaChar` to normalized Haar measure
`TauCeti.haarProb (sIdeleClassNormOne F S)`, additionally recording `J_{F,S}¹`-equivariance of
`Φ_{F,S,ω}(f)` and `Φ_{F,S,ω}(∂_γ f)`. -/
theorem dirDeriv_sThetaCharHaar [MeasurableSpace (sIdeleClassNormOne F S)]
    [BorelSpace (sIdeleClassNormOne F S)]
    (ω : sIdeleClassNormOne F S →ₜ* ℂˣ)
    (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (f : SSchwartzBruhat F S) :
    Continuous (sThetaCharHaar ω f) ∧
    Continuous (sThetaCharHaar ω (sSchwartzDirDerivCLM γ f)) ∧
    (∀ (g₁ g : SIdeleGroup F S) (hg₁ : sIdeleNorm g₁ = 1),
      sThetaCharHaar ω f (g₁ * g) =
        ((ω ⟨(g₁ : SIdeleClassGroup F S),
          mem_sIdeleClassNormOne_iff.mpr (by rw [sIdeleClassNorm_mk, hg₁])⟩ : ℂˣ) : ℂ) *
        sThetaCharHaar ω f g) ∧
    (∀ g : SIdeleGroup F S,
      Tendsto (fun t : ℝ≥0ˣ ↦
          (((t : ℝ≥0) : ℝ) - 1)⁻¹ • (sThetaCharHaar ω f (γ t * g) - sThetaCharHaar ω f g))
        (𝓝[≠] (1 : ℝ≥0ˣ)) (𝓝 (sThetaCharHaar ω (sSchwartzDirDerivCLM γ f) g))) :=
  ⟨by rw [sThetaCharHaar_eq]; exact continuous_sThetaChar _ ω f,
   by rw [sThetaCharHaar_eq]; exact continuous_sThetaChar _ ω (sSchwartzDirDerivCLM γ f),
   fun g₁ g hg₁ ↦ by
     simp only [sThetaCharHaar_def]
     exact sThetaChar_normOne_mul_of_isMulLeftInvariant _ ω f g₁ g hg₁,
   fun g ↦ tendsto_sThetaCharHaar_dirDeriv ω γ f g⟩

end MainTheorems

/-! ### Concrete non-vacuity constructions and witnesses -/

section ConcreteWitnesses

variable (F) in
/-- The canonical compact open subgroup `∏_{v ∈ S} 𝒪_v ⊆ ∏_{v ∈ S} F_v` of integral finite
`S`-adeles. -/
def sFinIntegersCompactOpen (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SSchwartzBruhat.CompactOpenFinSet F S where
  carrier := Set.univ.pi fun v : S ↦ (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F))
  isCompact' := by
    refine isCompact_univ_pi fun v ↦ ?_
    have : IsCompact
        (Set.range (Subtype.val : v.1.adicCompletionIntegers F → v.1.adicCompletion F)) :=
      isCompact_range continuous_subtype_val
    simpa [Subtype.range_coe] using this
  isOpen' :=
    isOpen_set_pi Set.finite_univ fun v _ ↦ Valued.isOpen_valuationSubring (v.1.adicCompletion F)

@[simp]
theorem mem_sFinIntegersCompactOpen_iff {S : Finset (HeightOneSpectrum (𝓞 F))}
    {xf : SLocalFiniteAdeleRing F S} :
    xf ∈ (sFinIntegersCompactOpen F S).carrier ↔
      ∀ v : S, xf v ∈ v.1.adicCompletionIntegers F := by
  simp [sFinIntegersCompactOpen]

theorem zero_mem_sFinIntegersCompactOpen (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (0 : SLocalFiniteAdeleRing F S) ∈ (sFinIntegersCompactOpen F S).carrier := by
  rw [mem_sFinIntegersCompactOpen_iff]
  intro v
  exact zero_mem _

theorem one_mem_sFinIntegersCompactOpen (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (1 : SLocalFiniteAdeleRing F S) ∈ (sFinIntegersCompactOpen F S).carrier := by
  rw [mem_sFinIntegersCompactOpen_iff]
  intro v
  exact one_mem _

variable (F) in
/-- The standard `S`-local Gaussian Schwartz–Bruhat function
`Φ_0(x_∞, x_f) = exp(-π ∑_{w | ∞} |x_w|²) · 1_{∏_{v ∈ S} 𝒪_v}(x_f) ∈ 𝓢(𝔸_{F,S})`. -/
def standardGaussianSSchwartz (S : Finset (HeightOneSpectrum (𝓞 F))) : SSchwartzBruhat F S :=
  SSchwartzBruhat.pure (sFinIntegersCompactOpen F S)
    (TauCeti.LFunctions.archGaussianSchwartz (K := F) 1 fun _ ↦ zero_lt_one)

theorem standardGaussianSSchwartz_apply {S : Finset (HeightOneSpectrum (𝓞 F))}
    (x : SAdeleRing F S) :
    standardGaussianSSchwartz F S x =
      (sFinIntegersCompactOpen F S).carrier.indicator
        (fun _ ↦ TauCeti.LFunctions.archGaussian (1 : realSpace F) (toMixedSpace x)) x.2 := by
  rw [standardGaussianSSchwartz, SSchwartzBruhat.pure_apply]
  congr 1
  funext _
  exact TauCeti.LFunctions.archGaussianSchwartz_apply 1 (fun _ ↦ zero_lt_one) (toMixedSpace x)

theorem standardGaussianSSchwartz_apply_of_mem {S : Finset (HeightOneSpectrum (𝓞 F))}
    {x : SAdeleRing F S} (hx : ∀ v : S, x.2 v ∈ v.1.adicCompletionIntegers F) :
    standardGaussianSSchwartz F S x =
      TauCeti.LFunctions.archGaussian (1 : realSpace F) (toMixedSpace x) := by
  rw [standardGaussianSSchwartz_apply,
    Set.indicator_of_mem (mem_sFinIntegersCompactOpen_iff.mpr hx)]

@[simp]
theorem standardGaussianSSchwartz_zero (S : Finset (HeightOneSpectrum (𝓞 F))) :
    standardGaussianSSchwartz F S 0 = 1 := by
  rw [standardGaussianSSchwartz_apply_of_mem (fun v ↦ zero_mem _), toMixedSpace_zero]
  simp

/-- `standardGaussianSSchwartz F S` is nonzero in `𝓢(𝔸_{F,S})`. -/
theorem standardGaussianSSchwartz_ne_zero (S : Finset (HeightOneSpectrum (𝓞 F))) :
    standardGaussianSSchwartz F S ≠ 0 := by
  intro h
  have h0 : standardGaussianSSchwartz F S 0 = 0 := by rw [h]; rfl
  rw [standardGaussianSSchwartz_zero] at h0
  exact one_ne_zero h0

/-- The standard `S`-local Gaussian has nonnegative real part and zero imaginary part everywhere. -/
theorem standardGaussianSSchwartz_re_nonneg {S : Finset (HeightOneSpectrum (𝓞 F))}
    (x : SAdeleRing F S) :
    0 ≤ (standardGaussianSSchwartz F S x).re := by
  rw [standardGaussianSSchwartz_apply]
  by_cases hx : x.2 ∈ (sFinIntegersCompactOpen F S).carrier
  · rw [Set.indicator_of_mem hx]
    exact (TauCeti.LFunctions.archGaussian_re_pos 1 _).le
  · simp [Set.indicator_of_notMem hx]

/-- Along the canonical 1-parameter subgroup `γ = sIdeleNormSection (S := S) w` at any infinite
place `w`, the directional derivative `∂_γ(standardGaussianSSchwartz F S)` is nonzero: its exact
value at `1 ∈ 𝔸_{F,S}` is `-(2π / m_w) · exp(-π · #∞(F)) ≠ 0`. -/
theorem sSchwartzDirDerivCLM_standardGaussian_one (S : Finset (HeightOneSpectrum (𝓞 F)))
    (w : InfinitePlace F) :
    sSchwartzDirDerivCLM (sIdeleNormSection (S := S) w) (standardGaussianSSchwartz F S) 1 =
      ↑(-(2 * Real.pi / (w.mult : ℝ)) *
        Real.exp (-Real.pi * (Fintype.card (InfinitePlace F) : ℝ))) := by
  classical
  -- Compute the derivative of `s ↦ standardGaussianSSchwartz F S (γ(s) · 1)` at `s = 1`
  -- in two ways and apply `HasDerivAt.unique`.
  have h1 := hasDerivAt_sSchwartz_oneParam (sIdeleNormSection (S := S) w)
    (standardGaussianSSchwartz F S) 1
  -- Explicit real formula for `s ↦ standardGaussianSSchwartz F S (γ(s) · 1)` for `s > 0`.
  let d : ℝ := (Fintype.card (InfinitePlace F) : ℝ) - 1
  let e : ℝ := 2 / (w.mult : ℝ)
  let g_real : ℝ → ℝ := fun s ↦ Real.exp (-Real.pi * (s ^ e + d))
  have heq : (fun s : ℝ ↦ (g_real s : ℂ)) =ᶠ[𝓝 1]
      (fun s : ℝ ↦ if hs : 0 < s then
        standardGaussianSSchwartz F S
          ((sIdeleNormSection (S := S) w (posRealToNNRealUnits s hs) : SAdeleRing F S) * 1)
        else 0) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
    have hs' : 0 < s := hs
    symm
    simp only [hs', ↓reduceDIte, mul_one]
    have hfin : ∀ v : S,
        ((sIdeleNormSection (S := S) w (posRealToNNRealUnits s hs') : SAdeleRing F S).2 v) ∈
          v.1.adicCompletionIntegers F := by
      intro v
      rw [oneParam_snd_eq_one (sIdeleNormSection (S := S) w)]
      exact one_mem _
    rw [standardGaussianSSchwartz_apply_of_mem hfin, TauCeti.LFunctions.archGaussian_apply]
    congr 1
    simp only [g_real]
    congr 2
    -- Evaluate `∑ w', normAtPlace w' (toMixedSpace (γ(s))) ^ 2 = s ^ (2 / w.mult) + (card - 1)`.
    have hterm : ∀ w' : InfinitePlace F,
        (1 : realSpace F) w' *
          normAtPlace w' (toMixedSpace
            (sIdeleNormSection (S := S) w (posRealToNNRealUnits s hs') : SAdeleRing F S)) ^ 2 =
          if w' = w then s ^ e else 1 := by
      intro w'
      rw [Pi.one_apply, one_mul, normAtPlace_toMixedSpace, ← coe_sIdeleInfCoord]
      by_cases hw' : w' = w
      · subst hw'
        rw [coe_sIdeleInfCoord_sIdeleNormSection_same]
        simp only [↓reduceIte, coe_completionNormSection, Completion.norm_ofReal, NNReal.coe_rpow,
          coe_posRealToNNRealUnits]
        rw [abs_of_nonneg (Real.rpow_nonneg hs'.le _), ← Real.rpow_natCast,
          ← Real.rpow_mul hs'.le]
        congr 1
        simp [e, div_eq_mul_inv, mul_comm]
      · rw [coe_sIdeleInfCoord_sIdeleNormSection_ne S hw']
        simp [hw']
    simp_rw [hterm]
    have hcard : ((Finset.univ : Finset (InfinitePlace F)).filter (· ≠ w)).card =
        Fintype.card (InfinitePlace F) - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
    have hsum_one : ∑ x ∈ Finset.univ with x ≠ w, (1 : ℝ) = d := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      have hpos : 1 ≤ Fintype.card (InfinitePlace F) :=
        Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨w⟩)
      rw [Nat.cast_sub hpos, Nat.cast_one]
    have hsplit : ∑ w' : InfinitePlace F, (if w' = w then s ^ e else 1) =
        s ^ e + ∑ w' ∈ Finset.univ with w' ≠ w, (1 : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun w' ↦ if w' = w then s ^ e else (1 : ℝ))
        (Finset.mem_univ w)]
      simp only [↓reduceIte]
      congr 1
      rw [Finset.filter_ne']
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [Finset.ne_of_mem_erase hx]
    rw [hsplit, hsum_one]
  -- Differentiate `g_real` at `s = 1`.
  have hg_real : HasDerivAt g_real
      (-(2 * Real.pi / (w.mult : ℝ)) *
        Real.exp (-Real.pi * (Fintype.card (InfinitePlace F) : ℝ))) 1 := by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ e) (e * (1 : ℝ) ^ (e - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    have hinner : HasDerivAt (fun s : ℝ ↦ -Real.pi * (s ^ e + d)) (-Real.pi * e) 1 := by
      have h1 := (hpow.add_const d).const_mul (-Real.pi)
      simpa using h1
    have hexp := hinner.exp
    refine hexp.congr_deriv ?_
    have h1d : (1 : ℝ) ^ e + d = (Fintype.card (InfinitePlace F) : ℝ) := by
      simp [d]
    rw [h1d]
    simp only [e]
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ (g_real s : ℂ))
      (↑(-(2 * Real.pi / (w.mult : ℝ)) *
        Real.exp (-Real.pi * (Fintype.card (InfinitePlace F) : ℝ)))) 1 :=
    hg_real.ofReal_comp
  exact (h1.congr_of_eventuallyEq heq).unique h2

/-- The directional derivative `∂_γ` along `γ = sIdeleNormSection (S := S) w` acts nontrivially on
`𝓢(𝔸_{F,S})` for every number field `F`, finite set `S`, and infinite place `w`. -/
theorem sSchwartzDirDerivCLM_standardGaussian_ne_zero (S : Finset (HeightOneSpectrum (𝓞 F)))
    (w : InfinitePlace F) :
    sSchwartzDirDerivCLM (sIdeleNormSection (S := S) w) (standardGaussianSSchwartz F S) ≠ 0 := by
  intro h
  have h1 :
      sSchwartzDirDerivCLM (sIdeleNormSection (S := S) w) (standardGaussianSSchwartz F S) 1 =
        0 := by
    rw [h]; rfl
  rw [sSchwartzDirDerivCLM_standardGaussian_one] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.ofReal_re, Complex.zero_re] at hre
  have hmw : (0 : ℝ) < (w.mult : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero w.mult_ne_zero)
  have hneg : -(2 * Real.pi / (w.mult : ℝ)) *
      Real.exp (-Real.pi * (Fintype.card (InfinitePlace F) : ℝ)) < 0 := by
    have hpos1 : 0 < 2 * Real.pi / (w.mult : ℝ) := by positivity
    have hpos2 : 0 < Real.exp (-Real.pi * (Fintype.card (InfinitePlace F) : ℝ)) := Real.exp_pos _
    nlinarith
  exact hneg.ne hre

/-- Every point `g ∈ GL₁(𝔸_{F,S})` satisfies `Re(Φ_{F,S}(standardGaussianSSchwartz F S)(g)) ≥ 0`. -/
theorem sTheta_standardGaussian_re_nonneg (S : Finset (HeightOneSpectrum (𝓞 F)))
    (g : SIdeleGroup F S) :
    0 ≤ (sTheta (standardGaussianSSchwartz F S) g).re := by
  have hsum := summable_sTheta (standardGaussianSSchwartz F S) g
  rw [sTheta_def, Complex.re_tsum hsum]
  exact tsum_nonneg fun u ↦ standardGaussianSSchwartz_re_nonneg _

/-- At `g = 1 ∈ GL₁(𝔸_{F,S})`, `Φ_{F,S}(standardGaussianSSchwartz F S)(1)` has strictly positive
real part, hence is nonzero. -/
theorem sTheta_standardGaussian_one_re_pos (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 < (sTheta (standardGaussianSSchwartz F S) 1).re := by
  have hsum := summable_sTheta (standardGaussianSSchwartz F S) 1
  rw [sTheta_def, Complex.re_tsum hsum]
  have hre_sum : Summable (fun u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F ↦
      (standardGaussianSSchwartz F S ((sUnitEmbedding (S := S) u * 1 : SIdeleGroup F S) :
        SAdeleRing F S)).re) :=
    Complex.reCLM.summable hsum
  have h1_le : (standardGaussianSSchwartz F S ((1 : SIdeleGroup F S) : SAdeleRing F S)).re ≤
      ∑' u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
        (standardGaussianSSchwartz F S ((sUnitEmbedding (S := S) u * 1 : SIdeleGroup F S) :
          SAdeleRing F S)).re := by
    have hle := hre_sum.le_tsum (1 : (S : Set (HeightOneSpectrum (𝓞 F))).unit F)
      (fun u _ ↦ standardGaussianSSchwartz_re_nonneg _)
    simpa only [map_one, one_mul] using hle
  have h1_pos :
      0 < (standardGaussianSSchwartz F S ((1 : SIdeleGroup F S) : SAdeleRing F S)).re := by
    rw [standardGaussianSSchwartz_apply_of_mem (fun v ↦ one_mem _)]
    exact TauCeti.LFunctions.archGaussian_re_pos (K := F) 1 _
  exact lt_of_lt_of_le h1_pos h1_le

/-- For the trivial character `ω = 1` on `J_{F,S}¹`, the Haar-averaged `θ`-function
`Φ_{F,S,1}(standardGaussianSSchwartz F S)` is nonzero at `g = 1` for every number field `F` and
every finite set `S` of finite places. -/
theorem sThetaCharHaar_standardGaussian_one_re_pos (S : Finset (HeightOneSpectrum (𝓞 F)))
    [MeasurableSpace (sIdeleClassNormOne F S)] [BorelSpace (sIdeleClassNormOne F S)] :
    0 < (sThetaCharHaar (1 : sIdeleClassNormOne F S →ₜ* ℂˣ)
      (standardGaussianSSchwartz F S) 1).re := by
  let ψ : sIdeleClassNormOne F S → ℝ := fun h ↦
    (sThetaClass (standardGaussianSSchwartz F S) (h : SIdeleClassGroup F S)).re
  have hψ_cont : Continuous ψ :=
    Complex.continuous_re.comp
      ((continuous_sThetaClass (standardGaussianSSchwartz F S)).comp continuous_subtype_val)
  have hψ_nonneg : ∀ h : sIdeleClassNormOne F S, 0 ≤ ψ h := fun h ↦ by
    obtain ⟨gh, hgh⟩ := QuotientGroup.mk_surjective (h : SIdeleClassGroup F S)
    simpa [ψ, ← hgh] using sTheta_standardGaussian_re_nonneg S gh
  have hψ_one : 0 < ψ 1 := by
    change 0 < (sThetaClass (standardGaussianSSchwartz F S)
      ((1 : SIdeleGroup F S) : SIdeleClassGroup F S)).re
    rw [sThetaClass_mk]
    exact sTheta_standardGaussian_one_re_pos S
  have hψ_int : Integrable ψ (TauCeti.haarProb (sIdeleClassNormOne F S)) :=
    hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre_eq : (sThetaCharHaar (1 : sIdeleClassNormOne F S →ₜ* ℂˣ)
      (standardGaussianSSchwartz F S) 1).re =
      ∫ h : sIdeleClassNormOne F S, ψ h ∂(TauCeti.haarProb (sIdeleClassNormOne F S)) := by
    rw [sThetaCharHaar_def, sThetaChar_def]
    have hcont_c : Continuous (fun h : sIdeleClassNormOne F S ↦
        sThetaClass (standardGaussianSSchwartz F S)
          ((h : SIdeleClassGroup F S) * ((1 : SIdeleGroup F S) : SIdeleClassGroup F S)) *
          ((((1 : sIdeleClassNormOne F S →ₜ* ℂˣ) h)⁻¹ : ℂˣ) : ℂ)) := by
      have hc : Continuous (fun h : sIdeleClassNormOne F S ↦
          sThetaClass (standardGaussianSSchwartz F S) (h : SIdeleClassGroup F S)) :=
        (continuous_sThetaClass _).comp continuous_subtype_val
      refine hc.congr fun h ↦ ?_
      simp
    have hint_c : Integrable (fun h : sIdeleClassNormOne F S ↦
        sThetaClass (standardGaussianSSchwartz F S)
          ((h : SIdeleClassGroup F S) * ((1 : SIdeleGroup F S) : SIdeleClassGroup F S)) *
          ((((1 : sIdeleClassNormOne F S →ₜ* ℂˣ) h)⁻¹ : ℂˣ) : ℂ))
        (TauCeti.haarProb (sIdeleClassNormOne F S)) :=
      hcont_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_c]
    congr 1
    funext h
    simp [ψ]
  rw [hre_eq]
  refine (integral_pos_iff_support_of_nonneg hψ_nonneg hψ_int).2 ?_
  exact hψ_cont.isOpen_support.measure_pos _ ⟨1, by simp [Function.mem_support, hψ_one.ne']⟩

/-- Joint non-vacuity witness for every number field `F` and every finite set `S` of finite places
(equipped with the Borel `σ`-algebra on `J_{F,S}¹`): there exist a continuous 1-parameter subgroup
`γ` and a Schwartz–Bruhat function `f ∈ 𝓢(𝔸_{F,S})` with `f ≠ 0`, `∂_γ f ≠ 0`,
`Φ_{F,S}(f)(1) ≠ 0`, and `Φ_{F,S,1}(f)(1) ≠ 0`. -/
theorem nonvacuity_witness (S : Finset (HeightOneSpectrum (𝓞 F)))
    [MeasurableSpace (sIdeleClassNormOne F S)] [BorelSpace (sIdeleClassNormOne F S)] :
    ∃ (γ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) (f : SSchwartzBruhat F S),
      f ≠ 0 ∧
      sSchwartzDirDerivCLM γ f ≠ 0 ∧
      sTheta f 1 ≠ 0 ∧
      sThetaCharHaar (1 : sIdeleClassNormOne F S →ₜ* ℂˣ) f 1 ≠ 0 := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  refine ⟨sIdeleNormSection (S := S) w, standardGaussianSSchwartz F S,
    standardGaussianSSchwartz_ne_zero S,
    sSchwartzDirDerivCLM_standardGaussian_ne_zero S w, ?_, ?_⟩
  · intro h
    have hre := sTheta_standardGaussian_one_re_pos (F := F) S
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  · intro h
    have hre := sThetaCharHaar_standardGaussian_one_re_pos (F := F) S
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl 0 hre

/-- Concrete instantiation over `ℚ` with `S = ∅` and the Borel `σ`-algebra on `J_{ℚ,∅}¹`. -/
theorem rat_nonvacuity_witness :
    ∃ (γ : ℝ≥0ˣ →ₜ* SIdeleGroup ℚ ∅) (f : SSchwartzBruhat ℚ ∅),
      f ≠ 0 ∧
      sSchwartzDirDerivCLM γ f ≠ 0 ∧
      sTheta f 1 ≠ 0 ∧
      @sThetaCharHaar ℚ _ _ ∅ (borel _) (@BorelSpace.mk _ _ (borel _) rfl)
        (1 : sIdeleClassNormOne ℚ ∅ →ₜ* ℂˣ) f 1 ≠ 0 :=
  @nonvacuity_witness ℚ _ _ ∅ (borel _) (@BorelSpace.mk _ _ (borel _) rfl)

end ConcreteWitnesses

end NumberField.AdelicTheta
