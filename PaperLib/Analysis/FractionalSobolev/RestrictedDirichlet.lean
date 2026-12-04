module

public import PaperLib.Analysis.FractionalSobolev.ExteriorDirichlet
public import PaperLib.Analysis.FractionalSobolev.FormMinimax
public import TauCeti.Analysis.InnerProductSpace.Complexification

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Subtype

/-!
# Restricted Dirichlet Fractional Laplacian, Rellich Compactness, and Ground State

For a finite-dimensional real inner product space `E`, fractional order `0 < s < 1`, and an open set
`Ω ⊆ E` with null boundary (`volume (frontier Ω) = 0`), this module develops the Hilbert-space form
domain, self-adjoint operator, Courant--Fischer--Weyl minimax theory below the essential spectrum,
compact-resolvent ground-state theory on bounded domains, and bi-Lipschitz domain isomorphisms for
the restricted Dirichlet fractional Laplacian `𝒜_s^Ω`.

## Main declarations

* `TauCeti.RealFracSobolev.supportedInClosureSubmodule`,
  `TauCeti.RealFracSobolev.supportedInClosureSubmodule_eq_zeroOutsideSubmodule`,
  `TauCeti.RealFracSobolev.ComplexRestrictedFracSpace`,
  `TauCeti.RealFracSobolev.restrictedFracToL2CLM`,
  `TauCeti.RealFracSobolev.injective_restrictedFracToL2CLM`,
  `TauCeti.RealFracSobolev.denseRange_restrictedFracToL2CLM`,
  `TauCeti.RealFracSobolev.restrictedFracForm`,
  `TauCeti.RealFracSobolev.restrictedFracLaplacian`,
  `TauCeti.RealFracSobolev.restrictedFracResolvent`:
  form domain `H̃^s(Ω)`, complexification, dense `L²(Ω; ℂ)` embedding, sesquilinear Dirichlet form,
  self-adjoint restricted fractional Laplacian, and unit-shifted resolvent.
* `MagneticSchrodinger.formEssentialInf`,
  `MagneticSchrodinger.formMinimax`,
  `MagneticSchrodinger.formEigenvalueCountBelow`,
  `MagneticSchrodinger.formMinimax_lt_iff_courantMinimax_lt`,
  `MagneticSchrodinger.courantMinimax_neg_formResolvent_eq`,
  `MagneticSchrodinger.exists_discreteSpectrum_of_form_lt`,
  `MagneticSchrodinger.exists_orthonormal_eigenfunctions_of_formMinimax_lt`,
  `MagneticSchrodinger.formMinimax_strictMono_of_l2Isometry`,
  `TauCeti.RealFracSobolev.restrictedFracEigval`:
  general spectral / Courant--Fischer--Weyl minimax bridge for nonnegative Kato form operators and
  strict monotonicity under `L²`-isometric energy-decreasing maps.
* `TauCeti.RealFracSobolev.isCompactOperator_restrictedFracToL2CLM`,
  `TauCeti.RealFracSobolev.hasCompactResolvent_restrictedFracLaplacian`,
  `TauCeti.RealFracSobolev.realNonDiscreteSpectrum_restrictedFracLaplacian_eq_empty`,
  `TauCeti.RealFracSobolev.firstRestrictedFracEigval`,
  `TauCeti.RealFracSobolev.firstRestrictedFracEigval_pos`,
  `TauCeti.RealFracSobolev.exists_real_groundState_eigenfunction`:
  compact resolvent, empty essential spectrum, positive ground-state energy, and nonnegative real
  ground-state eigenfunction on bounded open sets.
-/

public section

noncomputable section

open scoped BesselPotentialSpace ComplexConjugate Distributions ENNReal FourierTransform
  InnerProductSpace _root_.LinearPMap NNReal Real SchwartzMap Topology

open Filter MagneticSchrodinger MeasureTheory Metric Set TopologicalSpace

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open PaperLib.FractionalSobolev

namespace TauCeti.RealFracSobolev

/-! ### Part 1: Form Domain `supportedInClosureSubmodule`, Complexification, and Operator -/

section FormDomainAndOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The real fractional Sobolev form domain `{u ∈ H^s(E) | u = 0 a.e. outside closure Ω}` of
functions supported in `closure Ω`. -/
def supportedInClosureSubmodule (s : ℝ) (Ω : Set E) : Submodule ℝ (RealFracSobolev E s) :=
  zeroOutsideSubmodule E s (closure Ω)

/-- Definitional formula for `supportedInClosureSubmodule`. -/
theorem supportedInClosureSubmodule_def (s : ℝ) (Ω : Set E) :
    supportedInClosureSubmodule E s Ω = zeroOutsideSubmodule E s (closure Ω) := by rfl

@[simp, grind =]
theorem mem_supportedInClosureSubmodule_iff {s : ℝ} {Ω : Set E} {u : RealFracSobolev E s} :
    u ∈ supportedInClosureSubmodule E s Ω ↔ ∀ᵐ x ∂volume, x ∉ closure Ω → u.toLp x = 0 := by
  rw [supportedInClosureSubmodule_def, mem_zeroOutsideSubmodule_iff]

/-- `supportedInClosureSubmodule E s Ω` is closed in `RealFracSobolev E s`. -/
theorem isClosed_supportedInClosureSubmodule (s : ℝ) (Ω : Set E) :
    IsClosed (supportedInClosureSubmodule E s Ω : Set (RealFracSobolev E s)) :=
  isClosed_zeroOutsideSubmodule s (closure Ω)

/-- `supportedInClosureSubmodule E s Ω` is a complete real Hilbert space. -/
instance instCompleteSpace_supportedInClosureSubmodule (s : ℝ) (Ω : Set E) :
    CompleteSpace (supportedInClosureSubmodule E s Ω) :=
  instCompleteSpace_zeroOutsideSubmodule s (closure Ω)

/-- `zeroOutsideSubmodule E s Ω` is always contained in `supportedInClosureSubmodule E s Ω`. -/
theorem zeroOutsideSubmodule_le_supportedInClosureSubmodule (s : ℝ) (Ω : Set E) :
    zeroOutsideSubmodule E s Ω ≤ supportedInClosureSubmodule E s Ω := fun _ hu ↦
  mem_supportedInClosureSubmodule_iff.mpr <|
    (mem_zeroOutsideSubmodule_iff.mp hu).mono fun _ hx hxcl ↦ hx fun hxΩ ↦ hxcl (subset_closure hxΩ)

/-- `smoothCompactSubmodule E s Ω` is contained in `supportedInClosureSubmodule E s Ω`. -/
theorem smoothCompactSubmodule_le_supportedInClosureSubmodule (s : ℝ) (Ω : Set E) :
    smoothCompactSubmodule E s Ω ≤ supportedInClosureSubmodule E s Ω :=
  (smoothCompactSubmodule_le_zeroOutsideSubmodule s Ω).trans
    (zeroOutsideSubmodule_le_supportedInClosureSubmodule s Ω)

/-- `tildeSubmodule E s Ω` is contained in `supportedInClosureSubmodule E s Ω`. -/
theorem tildeSubmodule_le_supportedInClosureSubmodule (s : ℝ) (Ω : Set E) :
    tildeSubmodule E s Ω ≤ supportedInClosureSubmodule E s Ω :=
  (tildeSubmodule_le_zeroOutsideSubmodule s Ω).trans
    (zeroOutsideSubmodule_le_supportedInClosureSubmodule s Ω)

/-- When `volume (frontier Ω) = 0`, `supportedInClosureSubmodule E s Ω` coincides with
`zeroOutsideSubmodule E s Ω` (since `closure Ω = Ω ∪ frontier Ω`). -/
theorem supportedInClosureSubmodule_eq_zeroOutsideSubmodule {s : ℝ} {Ω : Set E}
    (hfr : volume (frontier Ω) = 0) :
    supportedInClosureSubmodule E s Ω = zeroOutsideSubmodule E s Ω := by
  refine le_antisymm (fun u hu ↦ mem_zeroOutsideSubmodule_iff.mpr ?_)
    (zeroOutsideSubmodule_le_supportedInClosureSubmodule s Ω)
  have hae_fr : ∀ᵐ x ∂volume, x ∉ frontier Ω := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hfr
  filter_upwards [mem_supportedInClosureSubmodule_iff.mp hu, hae_fr] with x hx hnotfr hxΩ
  refine hx fun hxcl ↦ ?_
  rw [closure_eq_self_union_frontier] at hxcl
  exact hxcl.elim hxΩ hnotfr

/-- Pointwise absolute value preserves `supportedInClosureSubmodule E s Ω` for `0 < s < 1`. -/
theorem abs_mem_supportedInClosureSubmodule {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E}
    {u : RealFracSobolev E s} (hu : u ∈ supportedInClosureSubmodule E s Ω) :
    RealFracSobolev.abs hs₀ hs₁ u ∈ supportedInClosureSubmodule E s Ω :=
  abs_mem_zeroOutsideSubmodule hs₀ hs₁ hu

variable (E) in
/-- The `L²`-Hilbert complexification of `supportedInClosureSubmodule E s Ω`. -/
abbrev ComplexRestrictedFracSpace (s : ℝ) (Ω : Set E) : Type _ :=
  WithLp 2 (TauCeti.Complexification (supportedInClosureSubmodule E s Ω))

/-- Real-part `L²(Ω; ℝ)` restriction of an element of `supportedInClosureSubmodule E s Ω`. -/
def restrictedRealToL2CLM (s : ℝ) (Ω : Set E) :
    supportedInClosureSubmodule E s Ω →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  (LpToLpRestrictCLM E ℝ ℝ (volume : Measure E) 2 Ω).comp
    (RealFracSobolev.toLpCLM.comp (supportedInClosureSubmodule E s Ω).subtypeL)

@[simp]
theorem coeFn_restrictedRealToL2CLM {s : ℝ} {Ω : Set E}
    (u : supportedInClosureSubmodule E s Ω) :
    restrictedRealToL2CLM s Ω u =ᵐ[volume.restrict Ω] u.1.toLp := by
  change LpToLpRestrictCLM E ℝ ℝ (volume : Measure E) 2 Ω (RealFracSobolev.toLpCLM u.1)
    =ᵐ[volume.restrict Ω] u.1.toLp
  rw [RealFracSobolev.toLpCLM_apply]
  exact LpToLpRestrictCLM_coeFn ℝ Ω u.1.toLp

private theorem lp_real_norm_sq_eq_integral_meas {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [sq])

/-- When `Ω` is open and `volume (frontier Ω) = 0`, restricting `u ∈ supportedInClosureSubmodule`
to `Lp ℝ 2 (volume.restrict Ω)` preserves the `L²` norm:
`‖restrictedRealToL2CLM s Ω u‖ = ‖u.1.toLp‖`. -/
theorem norm_restrictedRealToL2CLM {s : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) (u : supportedInClosureSubmodule E s Ω) :
    ‖restrictedRealToL2CLM s Ω u‖ = ‖u.1.toLp‖ := by
  have huΩ : u.1 ∈ zeroOutsideSubmodule E s Ω := by
    rw [← supportedInClosureSubmodule_eq_zeroOutsideSubmodule hfr]; exact u.2
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [lp_real_norm_sq_eq_integral_meas, lp_real_norm_sq_eq_integral_meas,
    integral_congr_ae ((coeFn_restrictedRealToL2CLM u).mono fun _ hx ↦ congrArg (· ^ 2) hx)]
  have hcompl : ∫ x in Ωᶜ, (u.1.toLp x) ^ 2 = 0 := setIntegral_eq_zero_of_ae_eq_zero <|
    (mem_zeroOutsideSubmodule_iff.mp huΩ).mono fun _ hx hxΩc ↦ by rw [hx hxΩc, zero_pow two_ne_zero]
  rw [← integral_add_compl hΩ.measurableSet (Lp.memLp u.1.toLp).integrable_sq, hcompl, add_zero]

/-- Inner product preservation for `restrictedRealToL2CLM` when `IsOpen Ω` and
`volume (frontier Ω) = 0`. -/
theorem inner_restrictedRealToL2CLM {s : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) (u v : supportedInClosureSubmodule E s Ω) :
    ⟪restrictedRealToL2CLM s Ω u, restrictedRealToL2CLM s Ω v⟫_ℝ = ⟪u.1.toLp, v.1.toLp⟫_ℝ := by
  have hsq1 : ‖restrictedRealToL2CLM s Ω (u + v)‖ ^ 2 = ‖(u + v).1.toLp‖ ^ 2 := by
    rw [norm_restrictedRealToL2CLM hΩ hfr (u + v)]
  rw [map_add, norm_add_sq_real, Submodule.coe_add, toLp_add, norm_add_sq_real,
    norm_restrictedRealToL2CLM hΩ hfr u, norm_restrictedRealToL2CLM hΩ hfr v] at hsq1
  linarith

end FormDomainAndOperator

section ComplexifyLpHelpers

private theorem lp_real_norm_sq_eq_integral_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [sq])

private def complexifyToComplexLpFun {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (z : WithLp 2 (TauCeti.Complexification (Lp ℝ 2 μ))) : Lp ℂ 2 μ :=
  Complex.ofRealCLM.compLp z.ofLp.re + Complex.I • Complex.ofRealCLM.compLp z.ofLp.im

private theorem coeFn_complexifyToComplexLpFun {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (z : WithLp 2 (TauCeti.Complexification (Lp ℝ 2 μ))) :
    complexifyToComplexLpFun μ z =ᵐ[μ]
      fun x ↦ (z.ofLp.re x : ℂ) + Complex.I * (z.ofLp.im x : ℂ) := by
  unfold complexifyToComplexLpFun
  filter_upwards [
    Lp.coeFn_add (Complex.ofRealCLM.compLp z.ofLp.re)
      (Complex.I • Complex.ofRealCLM.compLp z.ofLp.im),
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp z.ofLp.im),
    Complex.ofRealCLM.coeFn_compLp z.ofLp.re,
    Complex.ofRealCLM.coeFn_compLp z.ofLp.im] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4]
  simp only [Complex.ofRealCLM_apply, smul_eq_mul]

private theorem norm_complexifyToComplexLpFun {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (z : WithLp 2 (TauCeti.Complexification (Lp ℝ 2 μ))) :
    ‖complexifyToComplexLpFun μ z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ x, ⟪complexifyToComplexLpFun μ z x,
    complexifyToComplexLpFun μ z x⟫_ℂ ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  have hint_eq : (∫ x, Complex.reCLM
      ⟪complexifyToComplexLpFun μ z x, complexifyToComplexLpFun μ z x⟫_ℂ ∂μ) =
      ∫ x, ((z.ofLp.re x) ^ 2 + (z.ofLp.im x) ^ 2) ∂μ :=
    integral_congr_ae ((coeFn_complexifyToComplexLpFun μ z).mono fun x hx ↦ by
      dsimp only
      rw [hx, Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_apply]
      simp [sq])
  rw [hint_eq, integral_add (Lp.memLp z.ofLp.re).integrable_sq
    (Lp.memLp z.ofLp.im).integrable_sq, ← lp_real_norm_sq_eq_integral_aux,
    ← lp_real_norm_sq_eq_integral_aux, WithLp.complexification_norm_sq_eq]

private def complexifyToComplexLpLinearMap {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    WithLp 2 (TauCeti.Complexification (Lp ℝ 2 μ)) →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := complexifyToComplexLpFun μ
  map_add' z w := Lp.ext <| by
    filter_upwards [coeFn_complexifyToComplexLpFun μ (z + w),
      Lp.coeFn_add (complexifyToComplexLpFun μ z) (complexifyToComplexLpFun μ w),
      coeFn_complexifyToComplexLpFun μ z, coeFn_complexifyToComplexLpFun μ w,
      Lp.coeFn_add z.ofLp.re w.ofLp.re, Lp.coeFn_add z.ofLp.im w.ofLp.im]
      with x h1 h2 h3 h4 h5 h6
    simp only [WithLp.ofLp_add, TauCeti.Complexification.add_re,
      TauCeti.Complexification.add_im] at h1
    rw [h1, h2, Pi.add_apply, h3, h4, h5, h6, Pi.add_apply, Pi.add_apply]; push_cast; ring
  map_smul' c z := Lp.ext <| by
    filter_upwards [coeFn_complexifyToComplexLpFun μ (c • z),
      Lp.coeFn_smul c (complexifyToComplexLpFun μ z), coeFn_complexifyToComplexLpFun μ z,
      Lp.coeFn_sub (c.re • z.ofLp.re) (c.im • z.ofLp.im),
      Lp.coeFn_add (c.im • z.ofLp.re) (c.re • z.ofLp.im),
      Lp.coeFn_smul c.re z.ofLp.re, Lp.coeFn_smul c.im z.ofLp.im,
      Lp.coeFn_smul c.im z.ofLp.re, Lp.coeFn_smul c.re z.ofLp.im]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [WithLp.ofLp_smul, TauCeti.Complexification.smul_re,
      TauCeti.Complexification.smul_im] at h1
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, h5, Pi.sub_apply, Pi.add_apply,
      h6, h7, h8, h9]
    simp only [Pi.smul_apply, smul_eq_mul]
    apply Complex.ext
    · simp
    · simp; ring

private def complexifyToComplexLp {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    WithLp 2 (TauCeti.Complexification (Lp ℝ 2 μ)) →L[ℂ] Lp ℂ 2 μ :=
  (complexifyToComplexLpLinearMap μ).mkContinuous 1 fun z ↦ by
    change ‖complexifyToComplexLpFun μ z‖ ≤ 1 * ‖z‖
    rw [one_mul, norm_complexifyToComplexLpFun]

private theorem coeFn_complexifyToComplexLp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (z : WithLp 2 (TauCeti.Complexification (Lp ℝ 2 μ))) :
    complexifyToComplexLp μ z =ᵐ[μ]
      fun x ↦ (z.ofLp.re x : ℂ) + Complex.I * (z.ofLp.im x : ℂ) :=
  coeFn_complexifyToComplexLpFun μ z

private theorem norm_complexifyToComplexLp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (z : WithLp 2 (TauCeti.Complexification (Lp ℝ 2 μ))) :
    ‖complexifyToComplexLp μ z‖ = ‖z‖ :=
  norm_complexifyToComplexLpFun μ z

end ComplexifyLpHelpers

section RestrictedComplexEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- Continuous `ℂ`-linear embedding of `ComplexRestrictedFracSpace E s Ω` into
`Lp ℂ 2 (volume.restrict Ω)`. -/
def restrictedFracToL2CLM (s : ℝ) (Ω : Set E) :
    ComplexRestrictedFracSpace E s Ω →L[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
  (complexifyToComplexLp (volume.restrict Ω)).comp (restrictedRealToL2CLM s Ω).complexifyL2

/-- Almost-everywhere evaluation of `restrictedFracToL2CLM E s Ω z` on `volume.restrict Ω`. -/
theorem coeFn_restrictedFracToL2CLM {s : ℝ} {Ω : Set E} (z : ComplexRestrictedFracSpace E s Ω) :
    restrictedFracToL2CLM E s Ω z =ᵐ[volume.restrict Ω]
      fun x ↦ (z.ofLp.re.1.toLp x : ℂ) + Complex.I * (z.ofLp.im.1.toLp x : ℂ) := by
  unfold restrictedFracToL2CLM
  filter_upwards [coeFn_complexifyToComplexLp (volume.restrict Ω)
      ((restrictedRealToL2CLM s Ω).complexifyL2 z),
    coeFn_restrictedRealToL2CLM z.ofLp.re, coeFn_restrictedRealToL2CLM z.ofLp.im] with x h1 h2 h3
  simpa [ContinuousLinearMap.ofLp_complexifyL2_apply, h2, h3] using h1

/-- Exact `L²(Ω; ℂ)` norm squared formula: when `IsOpen Ω` and `volume (frontier Ω) = 0`,
`‖restrictedFracToL2CLM E s Ω z‖ ^ 2 = ‖z.ofLp.re.1.toLp‖ ^ 2 + ‖z.ofLp.im.1.toLp‖ ^ 2`. -/
theorem norm_sq_restrictedFracToL2CLM {s : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) (z : ComplexRestrictedFracSpace E s Ω) :
    ‖restrictedFracToL2CLM E s Ω z‖ ^ 2 =
      ‖z.ofLp.re.1.toLp‖ ^ 2 + ‖z.ofLp.im.1.toLp‖ ^ 2 := by
  unfold restrictedFracToL2CLM
  rw [ContinuousLinearMap.comp_apply, norm_complexifyToComplexLp,
    WithLp.complexification_norm_sq_eq]
  simp only [ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
    norm_restrictedRealToL2CLM hΩ hfr]

/-- On real vectors `WithLp.toLp 2 (ofReal u)`, `restrictedFracToL2CLM` preserves the `L²` norm. -/
theorem norm_restrictedFracToL2CLM_ofReal {s : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) (u : supportedInClosureSubmodule E s Ω) :
    ‖restrictedFracToL2CLM E s Ω (WithLp.toLp 2 (TauCeti.Complexification.ofReal u))‖ =
      ‖u.1.toLp‖ := by
  have hsq := norm_sq_restrictedFracToL2CLM hΩ hfr
    (WithLp.toLp 2 (TauCeti.Complexification.ofReal u))
  simp only [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im,
    Submodule.coe_zero, toLp_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Inner product formula for `restrictedFracToL2CLM` on `L²(Ω; ℂ)`. -/
theorem inner_restrictedFracToL2CLM {s : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) (z w : ComplexRestrictedFracSpace E s Ω) :
    ⟪restrictedFracToL2CLM E s Ω z, restrictedFracToL2CLM E s Ω w⟫_ℂ =
      ((⟪z.ofLp.re.1.toLp, w.ofLp.re.1.toLp⟫_ℝ + ⟪z.ofLp.im.1.toLp, w.ofLp.im.1.toLp⟫_ℝ : ℝ) : ℂ) +
        Complex.I *
          ((⟪z.ofLp.re.1.toLp, w.ofLp.im.1.toLp⟫_ℝ -
            ⟪z.ofLp.im.1.toLp, w.ofLp.re.1.toLp⟫_ℝ : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have hint_eq : (∫ x, ⟪restrictedFracToL2CLM E s Ω z x,
        restrictedFracToL2CLM E s Ω w x⟫_ℂ ∂(volume.restrict Ω)) =
      ∫ x, (((z.ofLp.re.1.toLp x * w.ofLp.re.1.toLp x +
          z.ofLp.im.1.toLp x * w.ofLp.im.1.toLp x : ℝ) : ℂ) +
        Complex.I * ((z.ofLp.re.1.toLp x * w.ofLp.im.1.toLp x -
          z.ofLp.im.1.toLp x * w.ofLp.re.1.toLp x : ℝ) : ℂ)) ∂(volume.restrict Ω) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_restrictedFracToL2CLM z, coeFn_restrictedFracToL2CLM w] with x hxz hxw
    rw [hxz, hxw, RCLike.inner_apply]; apply Complex.ext <;> simp <;> ring
  rw [hint_eq]
  have hint (a b : supportedInClosureSubmodule E s Ω) :
      Integrable (fun x ↦ a.1.toLp x * b.1.toLp x) (volume.restrict Ω) :=
    (L2.integrable_inner (𝕜 := ℝ) (restrictedRealToL2CLM s Ω a)
      (restrictedRealToL2CLM s Ω b)).congr <| by
      filter_upwards [coeFn_restrictedRealToL2CLM a, coeFn_restrictedRealToL2CLM b] with x ha hb
      simp [ha, hb, mul_comm]
  have heq_int (a b : supportedInClosureSubmodule E s Ω) :
      (∫ x, a.1.toLp x * b.1.toLp x ∂(volume.restrict Ω)) = ⟪a.1.toLp, b.1.toLp⟫_ℝ := by
    rw [← inner_restrictedRealToL2CLM hΩ hfr a b, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_restrictedRealToL2CLM a, coeFn_restrictedRealToL2CLM b] with x ha hb
    change _ = ⟪restrictedRealToL2CLM s Ω a x, restrictedRealToL2CLM s Ω b x⟫_ℝ
    simp [ha, hb, mul_comm]
  have hc1 : Integrable (fun x ↦ ((z.ofLp.re.1.toLp x * w.ofLp.re.1.toLp x +
      z.ofLp.im.1.toLp x * w.ofLp.im.1.toLp x : ℝ) : ℂ)) (volume.restrict Ω) :=
    ((hint z.ofLp.re w.ofLp.re).add (hint z.ofLp.im w.ofLp.im)).ofReal
  have hc2 : Integrable (fun x ↦ Complex.I * ((z.ofLp.re.1.toLp x * w.ofLp.im.1.toLp x -
      z.ofLp.im.1.toLp x * w.ofLp.re.1.toLp x : ℝ) : ℂ)) (volume.restrict Ω) :=
    (((hint z.ofLp.re w.ofLp.im).sub (hint z.ofLp.im w.ofLp.re)).ofReal).const_mul Complex.I
  have hcast1 : (∫ x, ((z.ofLp.re.1.toLp x * w.ofLp.re.1.toLp x +
      z.ofLp.im.1.toLp x * w.ofLp.im.1.toLp x : ℝ) : ℂ) ∂(volume.restrict Ω)) =
      ((∫ x, (z.ofLp.re.1.toLp x * w.ofLp.re.1.toLp x +
        z.ofLp.im.1.toLp x * w.ofLp.im.1.toLp x) ∂(volume.restrict Ω) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm
      ((hint z.ofLp.re w.ofLp.re).add (hint z.ofLp.im w.ofLp.im))
  have hcast2 : (∫ x, ((z.ofLp.re.1.toLp x * w.ofLp.im.1.toLp x -
      z.ofLp.im.1.toLp x * w.ofLp.re.1.toLp x : ℝ) : ℂ) ∂(volume.restrict Ω)) =
      ((∫ x, (z.ofLp.re.1.toLp x * w.ofLp.im.1.toLp x -
        z.ofLp.im.1.toLp x * w.ofLp.re.1.toLp x) ∂(volume.restrict Ω) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm
      ((hint z.ofLp.re w.ofLp.im).sub (hint z.ofLp.im w.ofLp.re))
  rw [integral_add hc1 hc2, integral_const_mul, hcast1, hcast2,
    integral_add (hint z.ofLp.re w.ofLp.re) (hint z.ofLp.im w.ofLp.im),
    integral_sub (hint z.ofLp.re w.ofLp.im) (hint z.ofLp.im w.ofLp.re),
    heq_int, heq_int, heq_int, heq_int]

/-- `restrictedFracToL2CLM E s Ω` is injective when `IsOpen Ω` and `volume (frontier Ω) = 0`. -/
theorem injective_restrictedFracToL2CLM {s : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) :
    Function.Injective (restrictedFracToL2CLM E s Ω) := by
  intro z w hzw
  have h0 : ‖restrictedFracToL2CLM E s Ω (z - w)‖ ^ 2 = 0 := by
    rw [map_sub, hzw, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [norm_sq_restrictedFracToL2CLM hΩ hfr] at h0
  have hre0 : ‖(z - w).ofLp.re.1.toLp‖ = 0 := by
    nlinarith [sq_nonneg ‖(z - w).ofLp.im.1.toLp‖, norm_nonneg (z - w).ofLp.re.1.toLp]
  have him0 : ‖(z - w).ofLp.im.1.toLp‖ = 0 := by
    nlinarith [sq_nonneg ‖(z - w).ofLp.re.1.toLp‖, norm_nonneg (z - w).ofLp.im.1.toLp]
  exact sub_eq_zero.mp <| WithLp.ofLp_injective 2 <| TauCeti.Complexification.ext
    (Subtype.ext (toLp_injective (norm_eq_zero.mp hre0)))
    (Subtype.ext (toLp_injective (norm_eq_zero.mp him0)))

private theorem denseRange_ambientToLp_real_restrict {Ω : Set E} (hΩ : IsOpen Ω) :
    DenseRange (TestFunction.ambientToLp 2 (volume.restrict Ω) :
      𝓓^{⊤}(⟨Ω, hΩ⟩, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)) := by
  let U : Opens E := ⟨Ω, hΩ⟩
  have hmeas : MeasurableSet Ω := hΩ.measurableSet
  let μΩ : Measure U := (volume : Measure E).comap ((↑) : U → E)
  have : μΩ.Regular := Measure.Regular.comap' volume hΩ.isOpenEmbedding_subtypeVal
  have hdense := TestFunction.denseRange_toLp (Ω := U) (F := ℝ) (n := ⊤)
    (μ := μΩ) (p := 2) ENNReal.ofNat_ne_top
  let eqv := (Lp.comapSubtypeEquivₗᵢ (E := ℝ) (p := 2) ℝ (volume : Measure E) hmeas).symm
  have heq : (TestFunction.ambientToLp 2 (volume.restrict Ω) :
      𝓓^{⊤}(U, ℝ) → Lp ℝ 2 (volume.restrict Ω)) =
      eqv ∘ (TestFunction.toLp 2 μΩ : 𝓓^{⊤}(U, ℝ) →L[ℝ] Lp ℝ 2 μΩ) := by
    ext1 φ; apply Lp.ext
    have h1 := TestFunction.coeFn_ambientToLp (p := 2) (ν := volume.restrict Ω) φ
    have h2 := Lp.coeFn_comapSubtypeEquivₗᵢ_symm (𝕜 := ℝ) (μ := volume) hmeas
      (TestFunction.toLp 2 μΩ φ)
    have h3' : Function.extend ((↑) : U → E) ⇑(TestFunction.toLp 2 μΩ φ) 0
        =ᵐ[volume.restrict Ω] φ :=
      (ae_restrict_iff_subtype hmeas).mpr ((TestFunction.coeFn_toLp φ).mono fun x hx ↦
        (Subtype.coe_injective.extend_apply (⇑(TestFunction.toLp 2 μΩ φ)) (0 : E → ℝ) x).trans hx)
    exact h1.trans (h2.trans h3').symm
  change DenseRange (TestFunction.ambientToLp 2 (volume.restrict Ω) :
    𝓓^{⊤}(U, ℝ) → Lp ℝ 2 (volume.restrict Ω))
  rw [heq]; exact eqv.surjective.denseRange.comp hdense eqv.continuous

/-- `restrictedFracToL2CLM E s Ω` has dense range in `Lp ℂ 2 (volume.restrict Ω)` for every open
set `Ω ⊆ E`. -/
theorem denseRange_restrictedFracToL2CLM (s : ℝ) {Ω : Set E} (hΩ : IsOpen Ω) :
    DenseRange (restrictedFracToL2CLM E s Ω) := by
  have hreal_dense : DenseRange (restrictedRealToL2CLM s Ω) := by
    refine (denseRange_ambientToLp_real_restrict hΩ).mono ?_
    rintro _ ⟨φ, rfl⟩
    let u₀ : RealFracSobolev E s := ofCompactSupport φ.contDiff φ.hasCompactSupport
    have hu₀_mem : u₀ ∈ supportedInClosureSubmodule E s Ω :=
      smoothCompactSubmodule_le_supportedInClosureSubmodule s Ω
        (ofCompactSupport_mem_smoothCompactSubmodule φ.contDiff φ.hasCompactSupport
          φ.tsupport_subset)
    refine ⟨⟨u₀, hu₀_mem⟩, Lp.ext ?_⟩
    filter_upwards [coeFn_restrictedRealToL2CLM ⟨u₀, hu₀_mem⟩,
      ae_restrict_of_ae (ofCompactSupport_toLp_ae (s := s) φ.contDiff φ.hasCompactSupport),
      TestFunction.coeFn_ambientToLp (p := 2) (ν := volume.restrict Ω) φ] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  have hsurj : Function.Surjective (complexifyToComplexLp (volume.restrict Ω)) := fun f ↦ by
    let w : WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume.restrict Ω))) :=
      WithLp.toLp 2 ⟨Complex.reCLM.compLp f, Complex.imCLM.compLp f⟩
    refine ⟨w, Lp.ext ?_⟩
    filter_upwards [coeFn_complexifyToComplexLp (volume.restrict Ω) w,
      Complex.reCLM.coeFn_compLp f, Complex.imCLM.coeFn_compLp f] with x h1 h2 h3
    rw [h1, show w.ofLp.re = Complex.reCLM.compLp f from rfl,
      show w.ofLp.im = Complex.imCLM.compLp f from rfl, h2, h3,
      Complex.reCLM_apply, Complex.imCLM_apply]
    simpa [mul_comm] using Complex.re_add_im (f x)
  have hcomp_dense : DenseRange (restrictedRealToL2CLM s Ω).complexifyL2 := by
    change Dense (((restrictedRealToL2CLM s Ω).complexifyL2.range :
      Set (WithLp 2 (TauCeti.Complexification (Lp ℝ 2 (volume.restrict Ω))))))
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    have hsub : ((restrictedRealToL2CLM s Ω).range).complexifyL2 ≤
        (restrictedRealToL2CLM s Ω).complexifyL2.range := fun z hz ↦ by
      obtain ⟨⟨ur, hur⟩, ⟨ui, hui⟩⟩ := (Submodule.mem_complexifyL2 _ z).mp hz
      refine ⟨WithLp.toLp 2 ⟨ur, ui⟩, WithLp.ofLp_injective 2 ?_⟩
      exact TauCeti.Complexification.ext (by simpa using hur) (by simpa using hui)
    have hreal_dense' : Dense ((restrictedRealToL2CLM s Ω).range :
        Set (Lp ℝ 2 (volume.restrict Ω))) := hreal_dense
    rw [eq_top_iff, ← Submodule.dense_iff_topologicalClosure_eq_top.mp
      ((Submodule.dense_complexifyL2_iff _).mpr hreal_dense')]
    exact Submodule.topologicalClosure_mono hsub
  unfold restrictedFracToL2CLM
  exact hsurj.denseRange.comp hcomp_dense (complexifyToComplexLp (volume.restrict Ω)).continuous

private theorem not_finiteDimensional_lp_restrict_open [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ FiniteDimensional ℂ (Lp ℂ 2 (volume.restrict Ω)) :=
  L2.not_finiteDimensional_restrict_of_isOpen (volume : Measure E) hΩ hne

private def restrictedFracFormLinear (s : ℝ) (Ω : Set E) :
    ComplexRestrictedFracSpace E s Ω →ₛₗ[starRingEnd ℂ]
      ComplexRestrictedFracSpace E s Ω →ₗ[ℂ] ℂ where
  toFun u :=
    { toFun := fun v ↦
        ((u.ofLp.re.1.fracDirichletForm v.ofLp.re.1 +
          u.ofLp.im.1.fracDirichletForm v.ofLp.im.1 : ℝ) : ℂ) +
          Complex.I *
            ((u.ofLp.re.1.fracDirichletForm v.ofLp.im.1 -
              u.ofLp.im.1.fracDirichletForm v.ofLp.re.1 : ℝ) : ℂ)
      map_add' := fun v w ↦ by
        simp only [WithLp.ofLp_add, TauCeti.Complexification.add_re,
          TauCeti.Complexification.add_im, Submodule.coe_add, fracDirichletForm_add_right]
        push_cast; ring
      map_smul' := fun c v ↦ by
        simp only [WithLp.ofLp_smul, TauCeti.Complexification.smul_re,
          TauCeti.Complexification.smul_im, Submodule.coe_sub, Submodule.coe_add,
          Submodule.coe_smul_of_tower, fracDirichletForm_sub_right, fracDirichletForm_add_right,
          fracDirichletForm_smul_right, RingHom.id_apply, smul_eq_mul]
        apply Complex.ext <;> (simp; ring) }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, WithLp.ofLp_add,
      TauCeti.Complexification.add_re, TauCeti.Complexification.add_im, Submodule.coe_add,
      fracDirichletForm_add_left]
    push_cast; ring
  map_smul' c u := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, WithLp.ofLp_smul,
      TauCeti.Complexification.smul_re, TauCeti.Complexification.smul_im, Submodule.coe_sub,
      Submodule.coe_add, Submodule.coe_smul_of_tower, fracDirichletForm_sub_left,
      fracDirichletForm_add_left, fracDirichletForm_smul_left, smul_eq_mul]
    apply Complex.ext <;> (simp; ring)

private theorem norm_restrictedFracFormLinear_le {s : ℝ} {Ω : Set E}
    (u v : ComplexRestrictedFracSpace E s Ω) :
    ‖restrictedFracFormLinear s Ω u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  have hbd (a b : supportedInClosureSubmodule E s Ω) :
      |a.1.fracDirichletForm b.1| ≤ ‖a‖ * ‖b‖ :=
    (abs_fracDirichletForm_le a.1 b.1).trans <| mul_le_mul
      (Real.sqrt_le_iff.mpr ⟨norm_nonneg a, a.1.fracSeminormSq_le_norm_sq⟩)
      (Real.sqrt_le_iff.mpr ⟨norm_nonneg b, b.1.fracSeminormSq_le_norm_sq⟩)
      (Real.sqrt_nonneg _) (norm_nonneg a)
  have hcs2 (x₁ x₂ y₁ y₂ : ℝ) (hx : 0 ≤ x₁ * y₁ + x₂ * y₂) :
      x₁ * y₁ + x₂ * y₂ ≤ Real.sqrt (x₁ ^ 2 + x₂ ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) := by
    refine (sq_le_sq₀ hx (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)]
  have hre_le : |u.ofLp.re.1.fracDirichletForm v.ofLp.re.1 +
      u.ofLp.im.1.fracDirichletForm v.ofLp.im.1| ≤ ‖u‖ * ‖v‖ := by
    refine ((abs_add_le _ _).trans (add_le_add (hbd u.ofLp.re v.ofLp.re)
      (hbd u.ofLp.im v.ofLp.im))).trans ?_
    have h := hcs2 ‖u.ofLp.re‖ ‖u.ofLp.im‖ ‖v.ofLp.re‖ ‖v.ofLp.im‖ (by positivity)
    rwa [← WithLp.complexification_norm_sq_eq u, ← WithLp.complexification_norm_sq_eq v,
      Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v)] at h
  have him_le : |u.ofLp.re.1.fracDirichletForm v.ofLp.im.1 -
      u.ofLp.im.1.fracDirichletForm v.ofLp.re.1| ≤ ‖u‖ * ‖v‖ := by
    refine ((abs_sub _ _).trans (add_le_add (hbd u.ofLp.re v.ofLp.im)
      (hbd u.ofLp.im v.ofLp.re))).trans ?_
    have h := hcs2 ‖u.ofLp.re‖ ‖u.ofLp.im‖ ‖v.ofLp.im‖ ‖v.ofLp.re‖ (by positivity)
    rwa [← WithLp.complexification_norm_sq_eq u, add_comm (‖v.ofLp.im‖ ^ 2),
      ← WithLp.complexification_norm_sq_eq v,
      Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v)] at h
  change ‖(((u.ofLp.re.1.fracDirichletForm v.ofLp.re.1 +
          u.ofLp.im.1.fracDirichletForm v.ofLp.im.1 : ℝ) : ℂ) +
          Complex.I * ((u.ofLp.re.1.fracDirichletForm v.ofLp.im.1 -
            u.ofLp.im.1.fracDirichletForm v.ofLp.re.1 : ℝ) : ℂ))‖ ≤ 2 * ‖u‖ * ‖v‖
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

variable (E) in
/-- Complexified sesquilinear fractional Dirichlet form on `ComplexRestrictedFracSpace E s Ω`
(conjugate-linear in the first slot, complex-linear in the second slot). -/
def restrictedFracForm (s : ℝ) (Ω : Set E) :
    ComplexRestrictedFracSpace E s Ω →L⋆[ℂ] ComplexRestrictedFracSpace E s Ω →L[ℂ] ℂ :=
  (restrictedFracFormLinear s Ω).mkContinuous₂ 2 norm_restrictedFracFormLinear_le

@[simp, grind =]
theorem restrictedFracForm_apply {s : ℝ} {Ω : Set E}
    (u v : ComplexRestrictedFracSpace E s Ω) :
    restrictedFracForm E s Ω u v =
      ((u.ofLp.re.1.fracDirichletForm v.ofLp.re.1 +
        u.ofLp.im.1.fracDirichletForm v.ofLp.im.1 : ℝ) : ℂ) +
        Complex.I *
          ((u.ofLp.re.1.fracDirichletForm v.ofLp.im.1 -
            u.ofLp.im.1.fracDirichletForm v.ofLp.re.1 : ℝ) : ℂ) := by rfl

/-- `restrictedFracForm` is Hermitian: `conj (q u v) = q v u`. -/
theorem restrictedFracForm_herm {s : ℝ} {Ω : Set E}
    (u v : ComplexRestrictedFracSpace E s Ω) :
    conj (restrictedFracForm E s Ω u v) = restrictedFracForm E s Ω v u := by
  simp only [restrictedFracForm_apply, fracDirichletForm_symm v.ofLp.re.1,
    fracDirichletForm_symm v.ofLp.im.1]
  apply Complex.ext <;> simp

/-- Quadratic evaluation of `restrictedFracForm` on the diagonal:
`(restrictedFracForm E s Ω u u).re = u.ofLp.re.1.fracSeminormSq + u.ofLp.im.1.fracSeminormSq`. -/
theorem restrictedFracForm_self_re {s : ℝ} {Ω : Set E}
    (u : ComplexRestrictedFracSpace E s Ω) :
    (restrictedFracForm E s Ω u u).re =
      u.ofLp.re.1.fracSeminormSq + u.ofLp.im.1.fracSeminormSq := by
  simp [restrictedFracForm_apply, fracSeminormSq_def]

/-- `restrictedFracForm` has nonnegative real quadratic part. -/
theorem restrictedFracForm_nonneg {s : ℝ} {Ω : Set E}
    (u : ComplexRestrictedFracSpace E s Ω) :
    0 ≤ (restrictedFracForm E s Ω u u).re := by
  rw [restrictedFracForm_self_re]
  exact add_nonneg u.ofLp.re.1.fracSeminormSq_nonneg u.ofLp.im.1.fracSeminormSq_nonneg

/-- Exact unit-shift norm identity for `restrictedFracForm` and `restrictedFracToL2CLM`:
`(restrictedFracForm E s Ω u u).re + ‖restrictedFracToL2CLM E s Ω u‖ ^ 2 = ‖u‖ ^ 2`. -/
theorem restrictedFracForm_add_norm_sq_eq {s : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) (u : ComplexRestrictedFracSpace E s Ω) :
    (restrictedFracForm E s Ω u u).re + ‖restrictedFracToL2CLM E s Ω u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [restrictedFracForm_self_re, norm_sq_restrictedFracToL2CLM hΩ hfr,
    WithLp.complexification_norm_sq_eq]
  have hre : ‖u.ofLp.re‖ ^ 2 = u.ofLp.re.1.fracSeminormSq + ‖u.ofLp.re.1.toLp‖ ^ 2 :=
    u.ofLp.re.1.norm_sq_eq
  have him : ‖u.ofLp.im‖ ^ 2 = u.ofLp.im.1.fracSeminormSq + ‖u.ofLp.im.1.toLp‖ ^ 2 :=
    u.ofLp.im.1.norm_sq_eq
  linarith

/-- Shift coercivity witness (`α = 1`) for `restrictedFracForm`. -/
theorem restrictedFracForm_shift_coercive {s : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) :
    ∃ α > 0, ∀ u : ComplexRestrictedFracSpace E s Ω,
      α * ‖u‖ ^ 2 ≤
        (restrictedFracForm E s Ω u u).re + ‖restrictedFracToL2CLM E s Ω u‖ ^ 2 :=
  ⟨1, zero_lt_one, fun u ↦ by rw [one_mul, restrictedFracForm_add_norm_sq_eq hΩ hfr]⟩

variable (E) in
/-- The **restricted Dirichlet fractional Laplacian** `𝒜_s^Ω` on `L²(Ω; ℂ)`, constructed via Kato's
First Representation Theorem from `restrictedFracForm` on `ComplexRestrictedFracSpace E s Ω`. -/
def restrictedFracLaplacian (s : ℝ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) :
    Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
  MagneticSchrodinger.formOperator (restrictedFracToL2CLM E s Ω) (restrictedFracForm E s Ω)
    (injective_restrictedFracToL2CLM hΩ hfr) (denseRange_restrictedFracToL2CLM s hΩ)

/-- Definitional formula for `restrictedFracLaplacian`. -/
theorem restrictedFracLaplacian_def (s : ℝ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) :
    restrictedFracLaplacian E s Ω hΩ hfr =
      MagneticSchrodinger.formOperator (restrictedFracToL2CLM E s Ω) (restrictedFracForm E s Ω)
        (injective_restrictedFracToL2CLM hΩ hfr) (denseRange_restrictedFracToL2CLM s hΩ) := by rfl

/-- `restrictedFracLaplacian E s Ω hΩ hfr` is self-adjoint on `Lp ℂ 2 (volume.restrict Ω)`. -/
theorem isSelfAdjoint_restrictedFracLaplacian (s : ℝ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) :
    IsSelfAdjoint (restrictedFracLaplacian E s Ω hΩ hfr) :=
  MagneticSchrodinger.isSelfAdjoint_formOperator
    (injective_restrictedFracToL2CLM hΩ hfr) (denseRange_restrictedFracToL2CLM s hΩ)
    restrictedFracForm_herm restrictedFracForm_nonneg (restrictedFracForm_shift_coercive hΩ hfr)

/-- `restrictedFracLaplacian E s Ω hΩ hfr` is nonnegative on `Lp ℂ 2 (volume.restrict Ω)`. -/
theorem isNonnegative_restrictedFracLaplacian (s : ℝ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) :
    (restrictedFracLaplacian E s Ω hΩ hfr).IsNonnegative :=
  MagneticSchrodinger.formOperator_nonneg
    (injective_restrictedFracToL2CLM hΩ hfr) (denseRange_restrictedFracToL2CLM s hΩ)
    restrictedFracForm_nonneg

variable (E) in
/-- Unit-shifted resolvent `(𝒜_s^Ω + I)⁻¹` of `restrictedFracLaplacian E s Ω hΩ hfr`. -/
def restrictedFracResolvent (s : ℝ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) :
    Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
  MagneticSchrodinger.formResolvent (restrictedFracToL2CLM E s Ω) (restrictedFracForm E s Ω)
    restrictedFracForm_herm restrictedFracForm_nonneg
    (restrictedFracForm_shift_coercive hΩ hfr) 1 zero_lt_one

/-- Definitional formula for `restrictedFracResolvent`. -/
theorem restrictedFracResolvent_def (s : ℝ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) :
    restrictedFracResolvent E s Ω hΩ hfr =
      MagneticSchrodinger.formResolvent (restrictedFracToL2CLM E s Ω) (restrictedFracForm E s Ω)
        restrictedFracForm_herm restrictedFracForm_nonneg
        (restrictedFracForm_shift_coercive hΩ hfr) 1 zero_lt_one := by rfl

/-- `restrictedFracResolvent` is a positive operator on `Lp ℂ 2 (volume.restrict Ω)`. -/
theorem isPositive_restrictedFracResolvent (s : ℝ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) :
    (restrictedFracResolvent E s Ω hΩ hfr).IsPositive :=
  MagneticSchrodinger.formResolvent_isPositive restrictedFracForm_herm restrictedFracForm_nonneg
    (restrictedFracForm_shift_coercive hΩ hfr) 1 zero_lt_one

/-- `restrictedFracResolvent` is self-adjoint on `Lp ℂ 2 (volume.restrict Ω)`. -/
theorem isSelfAdjoint_restrictedFracResolvent (s : ℝ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) :
    IsSelfAdjoint (restrictedFracResolvent E s Ω hΩ hfr) :=
  MagneticSchrodinger.formResolvent_isSelfAdjoint restrictedFracForm_herm restrictedFracForm_nonneg
    (restrictedFracForm_shift_coercive hΩ hfr) 1 zero_lt_one

/-- `-1` belongs to the resolvent set of `restrictedFracLaplacian E s Ω hΩ hfr`. -/
theorem neg_one_mem_resolventSet_restrictedFracLaplacian (s : ℝ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) :
    (-1 : ℂ) ∈ (restrictedFracLaplacian E s Ω hΩ hfr).resolventSet := by
  rw [restrictedFracLaplacian_def]
  simpa only [Complex.ofReal_one] using
    (MagneticSchrodinger.isResolventAt_neg_formResolvent restrictedFracForm_herm
      restrictedFracForm_nonneg (restrictedFracForm_shift_coercive hΩ hfr) 1 zero_lt_one
      (injective_restrictedFracToL2CLM hΩ hfr)
      (denseRange_restrictedFracToL2CLM s hΩ)).mem_resolventSet

/-- `(restrictedFracLaplacian E s Ω hΩ hfr).subInv (-1)` equals `restrictedFracResolvent`. -/
@[simp]
theorem subInv_neg_one_restrictedFracLaplacian (s : ℝ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) :
    (restrictedFracLaplacian E s Ω hΩ hfr).subInv (-1 : ℂ) =
      restrictedFracResolvent E s Ω hΩ hfr := by
  have hres := MagneticSchrodinger.isResolventAt_neg_formResolvent restrictedFracForm_herm
    restrictedFracForm_nonneg (restrictedFracForm_shift_coercive hΩ hfr) 1 zero_lt_one
    (injective_restrictedFracToL2CLM hΩ hfr) (denseRange_restrictedFracToL2CLM s hΩ)
  have hres' : LinearPMap.IsResolventAt (restrictedFracLaplacian E s Ω hΩ hfr) (-1 : ℂ)
      (-restrictedFracResolvent E s Ω hΩ hfr) := by
    rw [restrictedFracLaplacian_def, restrictedFracResolvent_def]
    simpa only [Complex.ofReal_one] using hres
  rw [LinearPMap.subInv_eq_neg_resolvent hres'.mem_resolventSet,
    LinearPMap.resolvent_eq_of_isResolventAt hres', neg_neg]

end RestrictedComplexEmbedding

/-! ### Specialization of Minimax Eigenvalues to `restrictedFracLaplacian` -/

section RestrictedMinimaxSpecialization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The 0-indexed variational minimax eigenvalues `λ_n(𝒜_s^Ω)` (`n : ℕ`) of the restricted
Dirichlet fractional Laplacian on `Ω`. -/
def restrictedFracEigval (s : ℝ) (Ω : Set E) : ℕ → ℝ :=
  formMinimax (restrictedFracToL2CLM E s Ω) (restrictedFracForm E s Ω)

/-- Definitional formula for `restrictedFracEigval`. -/
theorem restrictedFracEigval_def (s : ℝ) (Ω : Set E) (n : ℕ) :
    restrictedFracEigval E s Ω n =
      formMinimax (restrictedFracToL2CLM E s Ω) (restrictedFracForm E s Ω) n := by rfl

/-- Total geometric multiplicity (in `ℕ∞`) of discrete eigenvalues of
`restrictedFracLaplacian E s Ω hΩ hfr` strictly below the bottom of its essential spectrum. -/
def restrictedFracEigenvalueCountBelow (s : ℝ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) : ℕ∞ :=
  formEigenvalueCountBelow (restrictedFracToL2CLM E s Ω) (restrictedFracForm E s Ω)
    restrictedFracForm_herm restrictedFracForm_nonneg (restrictedFracForm_shift_coercive hΩ hfr)

/-- Definitional formula for `restrictedFracEigenvalueCountBelow`. -/
theorem restrictedFracEigenvalueCountBelow_def (s : ℝ) (Ω : Set E) (hΩ : IsOpen Ω)
    (hfr : volume (frontier Ω) = 0) :
    restrictedFracEigenvalueCountBelow s Ω hΩ hfr =
      formEigenvalueCountBelow (restrictedFracToL2CLM E s Ω) (restrictedFracForm E s Ω)
        restrictedFracForm_herm restrictedFracForm_nonneg
        (restrictedFracForm_shift_coercive hΩ hfr) := by rfl

/-- Existence of a real test function below threshold `Λ` implies nonemptiness of the discrete
spectrum of `restrictedFracLaplacian E s Ω hΩ hfr` and `restrictedFracEigval E s Ω 0 < Λ`. -/
theorem exists_discreteSpectrum_restrictedFracLaplacian_of_real_lt [Nontrivial E]
    {s : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hfr : volume (frontier Ω) = 0)
    {Λ : ℝ}
    (hΛ_ess : ∀ ν ∈ (restrictedFracLaplacian E s Ω hΩ hfr).realNonDiscreteSpectrum, Λ ≤ ν)
    {u : supportedInClosureSubmodule E s Ω} (hu_ne : u.1.toLp ≠ 0)
    (hu_lt : u.1.fracSeminormSq < Λ * ‖u.1.toLp‖ ^ 2) :
    restrictedFracEigval E s Ω 0 < Λ ∧
      restrictedFracEigval E s Ω 0 ∈
        (restrictedFracLaplacian E s Ω hΩ hfr).realDiscreteSpectrum ∧
      (restrictedFracLaplacian E s Ω hΩ hfr).realDiscreteSpectrum.Nonempty := by
  let z : ComplexRestrictedFracSpace E s Ω := WithLp.toLp 2 (TauCeti.Complexification.ofReal u)
  have hz_norm : ‖restrictedFracToL2CLM E s Ω z‖ = ‖u.1.toLp‖ :=
    norm_restrictedFracToL2CLM_ofReal hΩ hfr u
  have hz_ne : restrictedFracToL2CLM E s Ω z ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hz_norm; exact hu_ne (norm_eq_zero.mp hz_norm.symm)
  have hz_re : (restrictedFracForm E s Ω z z).re = u.1.fracSeminormSq := by
    rw [restrictedFracForm_self_re]; simp [z]
  have hz_lt : (restrictedFracForm E s Ω z z).re < Λ * ‖restrictedFracToL2CLM E s Ω z‖ ^ 2 := by
    rwa [hz_re, hz_norm]
  rw [restrictedFracEigval_def, restrictedFracLaplacian_def]
  rw [restrictedFracLaplacian_def] at hΛ_ess
  obtain ⟨h1, h2, h3, -⟩ := exists_discreteSpectrum_of_form_lt
    (injective_restrictedFracToL2CLM hΩ hfr) (denseRange_restrictedFracToL2CLM s hΩ)
    restrictedFracForm_herm restrictedFracForm_nonneg (restrictedFracForm_shift_coercive hΩ hfr)
    (not_finiteDimensional_lp_restrict_open hΩ hne) hΛ_ess ⟨z, hz_ne, hz_lt⟩
  exact ⟨h1, h2, h3⟩

/-- **Real eigenfunction extraction for `restrictedFracLaplacian`**: if `z` is a complex variational
eigenfunction of `restrictedFracForm` with real eigenvalue `μ` and `ι z ≠ 0`, then there exists a
normalized real element `φ : supportedInClosureSubmodule E s Ω` satisfying `‖φ.1.toLp‖ = 1`,
`φ.1.fracSeminormSq = μ`, and
`∀ v : supportedInClosureSubmodule E s Ω, φ.1.fracDirichletForm v.1 = μ * ⟪φ.1.toLp, v.1.toLp⟫_ℝ`.
-/
theorem exists_real_eigenfunction_of_complex_restrictedFracForm {s : ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hfr : volume (frontier Ω) = 0)
    {z : ComplexRestrictedFracSpace E s Ω} (hz_ne : restrictedFracToL2CLM E s Ω z ≠ 0)
    {μ : ℝ}
    (hweak : ∀ w : ComplexRestrictedFracSpace E s Ω,
      restrictedFracForm E s Ω w z =
        (μ : ℂ) * ⟪restrictedFracToL2CLM E s Ω w, restrictedFracToL2CLM E s Ω z⟫_ℂ) :
    ∃ φ : supportedInClosureSubmodule E s Ω,
      ‖φ.1.toLp‖ = 1 ∧ φ.1.fracSeminormSq = μ ∧
      ∀ v : supportedInClosureSubmodule E s Ω,
        φ.1.fracDirichletForm v.1 = μ * ⟪φ.1.toLp, v.1.toLp⟫_ℝ := by
  have hre_im : ∀ v : supportedInClosureSubmodule E s Ω,
      v.1.fracDirichletForm z.ofLp.re.1 = μ * ⟪v.1.toLp, z.ofLp.re.1.toLp⟫_ℝ ∧
      v.1.fracDirichletForm z.ofLp.im.1 = μ * ⟪v.1.toLp, z.ofLp.im.1.toLp⟫_ℝ := fun v ↦ by
    let w : ComplexRestrictedFracSpace E s Ω := WithLp.toLp 2 (TauCeti.Complexification.ofReal v)
    have hw := hweak w
    rw [restrictedFracForm_apply, inner_restrictedFracToL2CLM hΩ hfr] at hw
    have hw_re := congrArg Complex.re hw
    have hw_im := congrArg Complex.im hw
    simp only [w, TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im,
      Submodule.coe_zero, fracDirichletForm_zero_left, toLp_zero, inner_zero_left, add_zero,
      sub_zero] at hw_re hw_im
    exact ⟨by simpa using hw_re, by simpa using hw_im⟩
  have hnorm_pos : 0 < ‖z.ofLp.re.1.toLp‖ ^ 2 + ‖z.ofLp.im.1.toLp‖ ^ 2 := by
    rw [← norm_sq_restrictedFracToL2CLM hΩ hfr]
    exact sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
  obtain ⟨u, hu_ne, hu_eq⟩ : ∃ u : supportedInClosureSubmodule E s Ω, u.1.toLp ≠ 0 ∧
      ∀ v : supportedInClosureSubmodule E s Ω,
        v.1.fracDirichletForm u.1 = μ * ⟪v.1.toLp, u.1.toLp⟫_ℝ := by
    by_cases hre0 : z.ofLp.re.1.toLp = 0
    · refine ⟨z.ofLp.im, fun him0 ↦ ?_, fun v ↦ (hre_im v).2⟩
      rw [hre0, him0, norm_zero] at hnorm_pos; norm_num at hnorm_pos
    · exact ⟨z.ofLp.re, hre0, fun v ↦ (hre_im v).1⟩
  have hu_pos : 0 < ‖u.1.toLp‖ := norm_pos_iff.mpr hu_ne
  let φ : supportedInClosureSubmodule E s Ω := ‖u.1.toLp‖⁻¹ • u
  have hφ_norm : ‖φ.1.toLp‖ = 1 := by
    change ‖(‖u.1.toLp‖⁻¹ • u.1).toLp‖ = 1
    rw [toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
      inv_mul_cancel₀ hu_pos.ne']
  have hφ_weak : ∀ v : supportedInClosureSubmodule E s Ω,
      φ.1.fracDirichletForm v.1 = μ * ⟪φ.1.toLp, v.1.toLp⟫_ℝ := fun v ↦ by
    change (‖u.1.toLp‖⁻¹ • u.1).fracDirichletForm v.1 =
      μ * ⟪(‖u.1.toLp‖⁻¹ • u.1).toLp, v.1.toLp⟫_ℝ
    rw [fracDirichletForm_smul_left, fracDirichletForm_symm u.1 v.1, hu_eq v, toLp_smul,
      real_inner_smul_left, real_inner_comm v.1.toLp u.1.toLp]; ring
  refine ⟨φ, hφ_norm, ?_, hφ_weak⟩
  have hself := hφ_weak φ
  rwa [← fracSeminormSq_def, real_inner_self_eq_norm_sq, hφ_norm, one_pow, mul_one] at hself

end RestrictedMinimaxSpecialization

/-! ### Part 3: Bounded-Domain Rellich Compactness, Ground State, and Nonnegative Eigenfunction -/

section BoundedDomainCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Rellich compactness of `restrictedRealToL2CLM`** on any bounded set `Ω ⊆ E` for `0 < s`. -/
theorem isCompactOperator_restrictedRealToL2CLM {s : ℝ} (hs : 0 < s) {Ω : Set E}
    (hΩ_bdd : Bornology.IsBounded Ω) :
    IsCompactOperator (restrictedRealToL2CLM s Ω) := by
  obtain ⟨R₀, hR₀_sub⟩ := hΩ_bdd.subset_ball (0 : E)
  let R : ℝ := max R₀ 1
  have hcl_sub : closure Ω ⊆ ball (0 : E) (R + 1) :=
    (closure_mono (hR₀_sub.trans (ball_subset_ball (le_max_left R₀ 1)))).trans <|
      (closure_ball (0 : E) (by positivity : R ≠ 0)).trans_subset <|
        closedBall_subset_ball (by linarith)
  let b : ContDiffBump (0 : E) :=
    { rIn := R + 1, rOut := R + 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let φ : 𝓢(E, ℂ) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let T₀ : H^{s}(E) →L[ℂ] H^{0}(E) :=
    BesselPotentialSpace.inclusion hs.le ∘L BesselPotentialSpace.smulLeftCLM s φ
  let toLp0 : H^{0}(E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    ((BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).toContinuousLinearEquiv :
      H^{0}(E) →L[ℂ] Lp ℂ 2 (volume : Measure E)).restrictScalars ℝ
  let K : RealFracSobolev E s →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    toLp0 ∘L (T₀.restrictScalars ℝ) ∘L toBesselCLM
  have hK : IsCompactOperator K :=
    ((BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM φ hs).comp_clm
      toBesselCLM).clm_comp toLp0
  have hK_ae : ∀ w : RealFracSobolev E s,
      (K w : E → ℂ) =ᵐ[volume] fun x ↦ φ x * (w.toLp x : ℂ) := fun w ↦ by
    have hloc : LocallyIntegrable (fun x : E ↦ φ x * (w.toLp x : ℂ)) volume :=
      ((Complex.ofRealCLM.comp_memLp' (Lp.memLp w.toLp)).locallyIntegrable
        one_le_two).continuous_mul φ.continuous
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (K w) hloc fun ψ ↦ ?_
    have hK_dist : ((K w : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
        TemperedDistribution.smulLeftCLM ℂ (φ : E → ℂ)
          (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp w.toLp)) := by
      have h1 := (BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply (K w)).symm
      have h2 : (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm (K w) = T₀ w.toBessel := by
        have hKw : K w = BesselPotentialSpace.toLpₗᵢ E ℂ 0 2 (T₀ w.toBessel) := by
          dsimp [K, toLp0]; rw [toBesselCLM_apply]
        rw [hKw]
        exact (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm_apply_apply _
      rw [h1, h2]; simp [T₀, BesselPotentialSpace.toDistr_smulLeftCLM]
    rw [hK_dist, Lp.smulLeftCLM_toTemperedDistribution_apply φ.hasTemperateGrowth]
    exact integral_congr_ae ((Complex.ofRealCLM.coeFn_compLp w.toLp).mono fun x hx ↦ by simp [hx])
  let reRestr : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    (LpToLpRestrictCLM E ℝ ℝ (volume : Measure E) 2 Ω).comp
      (Complex.reCLM.compLpL 2 (volume : Measure E))
  have heq : restrictedRealToL2CLM s Ω =
      reRestr.comp (K.comp (supportedInClosureSubmodule E s Ω).subtypeL) := by
    ext1 u; apply Lp.ext
    have hfull : Complex.reCLM.compLpL 2 (volume : Measure E) (K u.1) =ᵐ[volume] u.1.toLp := by
      filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (μ := volume) (K u.1), hK_ae u.1,
        mem_supportedInClosureSubmodule_iff.mp u.2] with x hre hKx hsupp
      rw [hre, Complex.reCLM_apply, hKx]
      by_cases hx : x ∈ closure Ω
      · have hφ1 : φ x = 1 := by
          change (b x : ℂ) = 1
          rw [b.one_of_mem_closedBall (ball_subset_closedBall (hcl_sub hx)), Complex.ofReal_one]
        rw [hφ1, one_mul, Complex.ofReal_re]
      · rw [hsupp hx, Complex.ofReal_zero, mul_zero, Complex.zero_re]
    exact (coeFn_restrictedRealToL2CLM u).trans
      ((LpToLpRestrictCLM_coeFn ℝ Ω _).trans (ae_restrict_of_ae hfull)).symm
  rw [heq]
  exact (hK.comp_clm (supportedInClosureSubmodule E s Ω).subtypeL).clm_comp reRestr

/-- **Rellich compactness of `restrictedFracToL2CLM`** on any bounded set `Ω ⊆ E` for `0 < s`. -/
theorem isCompactOperator_restrictedFracToL2CLM {s : ℝ} (hs : 0 < s) {Ω : Set E}
    (hΩ_bdd : Bornology.IsBounded Ω) :
    IsCompactOperator (restrictedFracToL2CLM E s Ω) := by
  have hreal := isCompactOperator_restrictedRealToL2CLM hs hΩ_bdd
  have hcomp : IsCompactOperator (restrictedRealToL2CLM s Ω).complexifyL2 := by
    let e₁ := (WithLp.complexificationEquivProd
      (supportedInClosureSubmodule E s Ω)).toContinuousLinearEquiv
    let e₂ := (WithLp.complexificationEquivProd
      (Lp ℝ 2 (volume.restrict Ω))).toContinuousLinearEquiv
    let q₁ := WithLp.prodContinuousLinearEquiv 2 ℝ
      (supportedInClosureSubmodule E s Ω) (supportedInClosureSubmodule E s Ω)
    let q₂ := WithLp.prodContinuousLinearEquiv 2 ℝ
      (Lp ℝ 2 (volume.restrict Ω)) (Lp ℝ 2 (volume.restrict Ω))
    let p₁ := (ContinuousLinearMap.fst ℝ _ _).comp q₁.toContinuousLinearMap
    let p₂ := (ContinuousLinearMap.snd ℝ _ _).comp q₁.toContinuousLinearMap
    let i₁ := q₂.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
    let i₂ := q₂.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
    let J := restrictedRealToL2CLM s Ω
    let T := e₂.symm.toContinuousLinearMap ∘L
      (i₁ ∘L J ∘L p₁ + i₂ ∘L J ∘L p₂) ∘L e₁.toContinuousLinearMap
    have hT : (J.complexifyL2 : _ → _) = T := by
      funext z; apply WithLp.ofLp_injective 2; ext <;> simp [T, e₁, e₂, q₁, q₂, p₁, p₂, i₁, i₂]
    rw [hT]
    exact (((hreal.comp_clm p₁).clm_comp i₁).add
      ((hreal.comp_clm p₂).clm_comp i₂)).comp_clm e₁.toContinuousLinearMap |>.clm_comp
        e₂.symm.toContinuousLinearMap
  unfold restrictedFracToL2CLM
  exact hcomp.clm_comp (complexifyToComplexLp (volume.restrict Ω))

/-- On a bounded open set `Ω ⊆ E` with `volume (frontier Ω) = 0` and `0 < s`,
`restrictedFracResolvent` is a compact operator on `Lp ℂ 2 (volume.restrict Ω)`. -/
theorem isCompactOperator_restrictedFracResolvent {s : ℝ} (hs : 0 < s) {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hfr : volume (frontier Ω) = 0) :
    IsCompactOperator (restrictedFracResolvent E s Ω hΩ hfr) := by
  rw [restrictedFracResolvent_def]
  exact MagneticSchrodinger.isCompactOperator_formResolvent
    (isCompactOperator_restrictedFracToL2CLM hs hΩ_bdd) restrictedFracForm_herm
    restrictedFracForm_nonneg (restrictedFracForm_shift_coercive hΩ hfr) 1 zero_lt_one

/-- On a bounded open set `Ω ⊆ E` with `volume (frontier Ω) = 0` and `0 < s`,
`restrictedFracLaplacian` has compact resolvent (`HasCompactResolvent`). -/
theorem hasCompactResolvent_restrictedFracLaplacian {s : ℝ} (hs : 0 < s) {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hfr : volume (frontier Ω) = 0) :
    (restrictedFracLaplacian E s Ω hΩ hfr).HasCompactResolvent := by
  rw [restrictedFracLaplacian_def]
  exact MagneticSchrodinger.hasCompactResolvent_formOperator
    (injective_restrictedFracToL2CLM hΩ hfr) (denseRange_restrictedFracToL2CLM s hΩ)
    (isCompactOperator_restrictedFracToL2CLM hs hΩ_bdd) restrictedFracForm_herm
    restrictedFracForm_nonneg (restrictedFracForm_shift_coercive hΩ hfr)

/-- On a bounded open set `Ω ⊆ E` with `volume (frontier Ω) = 0` and `0 < s < 1`,
the non-discrete (essential) spectrum of `restrictedFracLaplacian E s Ω hΩ hfr` is empty:
its spectrum is purely discrete. -/
theorem realNonDiscreteSpectrum_restrictedFracLaplacian_eq_empty
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hfr : volume (frontier Ω) = 0) :
    (restrictedFracLaplacian E s Ω hΩ hfr).realNonDiscreteSpectrum = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_
  have hμ_nn : 0 ≤ μ := nonneg_of_mem_realNonDiscreteSpectrum_formOperator
    (injective_restrictedFracToL2CLM hΩ hfr) (denseRange_restrictedFracToL2CLM s hΩ)
    restrictedFracForm_herm restrictedFracForm_nonneg (restrictedFracForm_shift_coercive hΩ hfr)
    (by rwa [← restrictedFracLaplacian_def])
  rw [restrictedFracLaplacian_def, mem_realNonDiscreteSpectrum_formOperator_iff
    (injective_restrictedFracToL2CLM hΩ hfr) (denseRange_restrictedFracToL2CLM s hΩ)
    restrictedFracForm_herm restrictedFracForm_nonneg
    (restrictedFracForm_shift_coercive hΩ hfr)] at hμ
  set R := MagneticSchrodinger.formResolvent (restrictedFracToL2CLM E s Ω)
    (restrictedFracForm E s Ω) restrictedFracForm_herm restrictedFracForm_nonneg
    (restrictedFracForm_shift_coercive hΩ hfr) 1 zero_lt_one
  have hK : IsCompactOperator (-R) :=
    (isCompactOperator_restrictedFracResolvent hs₀ hΩ hΩ_bdd hfr).neg
  by_cases hfd : FiniteDimensional ℂ (Lp ℂ 2 (volume.restrict Ω))
  · have := hμ.2
    rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
      ContinuousLinearMap.essentialSpectrum_eq_empty_of_finiteDimensional] at this
    exact this
  · have hess := hμ.2
    have hadd := ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator
      (0 : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω)) hK
    rw [zero_add,
      ContinuousLinearMap.essentialSpectrum_zero_of_not_finiteDimensional hfd] at hadd
    rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff, hadd,
      Set.mem_singleton_iff, Complex.ofReal_eq_zero, neg_eq_zero, inv_eq_zero] at hess
    linarith [hs₁, hμ_nn]

variable (E) in
/-- The **principal (first) Dirichlet eigenvalue** `Λ_† = λ_1(𝒜_s^Ω)` of the restricted fractional
Laplacian on `Ω`, equal to `restrictedFracEigval E s Ω 0` (`formGroundState`). -/
def firstRestrictedFracEigval (s : ℝ) (Ω : Set E) : ℝ :=
  restrictedFracEigval E s Ω 0

/-- Definitional formula for `firstRestrictedFracEigval`. -/
theorem firstRestrictedFracEigval_def (s : ℝ) (Ω : Set E) :
    firstRestrictedFracEigval E s Ω = restrictedFracEigval E s Ω 0 := by rfl

/-- `firstRestrictedFracEigval E s Ω` coincides with `MagneticSchrodinger.formGroundState`. -/
theorem firstRestrictedFracEigval_eq_formGroundState (s : ℝ) (Ω : Set E) :
    firstRestrictedFracEigval E s Ω =
      MagneticSchrodinger.formGroundState (restrictedFracToL2CLM E s Ω)
        (restrictedFracForm E s Ω) := by
  rw [firstRestrictedFracEigval_def, restrictedFracEigval_def, formMinimax_zero]

/-- **Strict positivity and Rayleigh Poincaré lower bound of `firstRestrictedFracEigval`** on any
nonempty bounded open set `Ω ⊆ E` with `volume (frontier Ω) = 0` (`0 < s < 1`, `[Nontrivial E]`):
`0 < firstRestrictedFracEigval E s Ω` and
`firstRestrictedFracEigval E s Ω * ‖u.1.toLp‖ ^ 2 ≤ u.1.fracSeminormSq` for all
`u : supportedInClosureSubmodule E s Ω`. -/
theorem firstRestrictedFracEigval_pos_and_le [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hfr : volume (frontier Ω) = 0) :
    0 < firstRestrictedFracEigval E s Ω ∧
      ∀ u : supportedInClosureSubmodule E s Ω,
        firstRestrictedFracEigval E s Ω * ‖u.1.toLp‖ ^ 2 ≤ u.1.fracSeminormSq := by
  have hcl_bdd : Bornology.IsBounded (closure Ω) := hΩ_bdd.closure
  obtain ⟨C, hC_pos, hpoin⟩ := exists_toLp_norm_sq_le_fracSeminormSq_of_isBounded hs₀ hs₁ hcl_bdd
  have hinf := not_finiteDimensional_lp_restrict_open hΩ hne
  have : Nontrivial (Lp ℂ 2 (volume.restrict Ω)) := by
    by_contra hsub
    have : Subsingleton (Lp ℂ 2 (volume.restrict Ω)) := not_nontrivial_iff_subsingleton.mp hsub
    exact hinf inferInstance
  have hex_ne : ∃ z : ComplexRestrictedFracSpace E s Ω, restrictedFracToL2CLM E s Ω z ≠ 0 :=
    MagneticSchrodinger.exists_map_ne_zero_of_denseRange (denseRange_restrictedFracToL2CLM s hΩ)
  have hlo : C⁻¹ ≤ firstRestrictedFracEigval E s Ω := by
    rw [firstRestrictedFracEigval_eq_formGroundState]
    refine MagneticSchrodinger.le_formGroundState_of_forall_mul_le hex_ne fun z ↦ ?_
    rw [restrictedFracForm_self_re, norm_sq_restrictedFracToL2CLM hΩ hfr]
    have hre := hpoin z.ofLp.re.1 z.ofLp.re.2
    have him := hpoin z.ofLp.im.1 z.ofLp.im.2
    have hsum : ‖z.ofLp.re.1.toLp‖ ^ 2 + ‖z.ofLp.im.1.toLp‖ ^ 2 ≤
        C * (z.ofLp.re.1.fracSeminormSq + z.ofLp.im.1.fracSeminormSq) := by linarith
    exact (inv_mul_le_iff₀ hC_pos).mpr (by linarith)
  refine ⟨lt_of_lt_of_le (inv_pos.mpr hC_pos) hlo, fun u ↦ ?_⟩
  by_cases hu0 : u.1.toLp = 0
  · rw [hu0, norm_zero, zero_pow two_ne_zero, mul_zero]; exact u.1.fracSeminormSq_nonneg
  · let z : ComplexRestrictedFracSpace E s Ω := WithLp.toLp 2 (TauCeti.Complexification.ofReal u)
    have hz_norm : ‖restrictedFracToL2CLM E s Ω z‖ = ‖u.1.toLp‖ :=
      norm_restrictedFracToL2CLM_ofReal hΩ hfr u
    have hz_ne : restrictedFracToL2CLM E s Ω z ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hz_norm; exact hu0 (norm_eq_zero.mp hz_norm.symm)
    have hray := MagneticSchrodinger.formGroundState_le_rayleigh restrictedFracForm_nonneg hz_ne
    rw [← firstRestrictedFracEigval_eq_formGroundState, restrictedFracForm_self_re, hz_norm] at hray
    simp only [z, TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im,
      Submodule.coe_zero, fracSeminormSq_zero, add_zero] at hray
    exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu0))).mp hray

/-- Strict positivity `0 < firstRestrictedFracEigval E s Ω` on bounded nonempty open `Ω`. -/
theorem firstRestrictedFracEigval_pos [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hfr : volume (frontier Ω) = 0) :
    0 < firstRestrictedFracEigval E s Ω :=
  (firstRestrictedFracEigval_pos_and_le hs₀ hs₁ hΩ hne hΩ_bdd hfr).1

/-- Rayleigh--Poincaré inequality
`firstRestrictedFracEigval E s Ω * ‖u.1.toLp‖ ^ 2 ≤ u.1.fracSeminormSq`
on bounded nonempty open `Ω`. -/
theorem firstRestrictedFracEigval_mul_norm_sq_le [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hfr : volume (frontier Ω) = 0) (u : supportedInClosureSubmodule E s Ω) :
    firstRestrictedFracEigval E s Ω * ‖u.1.toLp‖ ^ 2 ≤ u.1.fracSeminormSq :=
  (firstRestrictedFracEigval_pos_and_le hs₀ hs₁ hΩ hne hΩ_bdd hfr).2 u

/-- **Existence of a nonnegative `L²`-normalized real ground-state eigenfunction on bounded `Ω`**:
for `[Nontrivial E]`, `0 < s < 1`, and any nonempty bounded open set `Ω ⊆ E` with
`volume (frontier Ω) = 0`, `firstRestrictedFracEigval E s Ω` belongs to
`(restrictedFracLaplacian E s Ω hΩ hfr).realDiscreteSpectrum` and there exists
`φ : supportedInClosureSubmodule E s Ω` such that:
1. `‖φ.1.toLp‖ = 1`,
2. `∀ᵐ x ∂volume, 0 ≤ φ.1.toLp x` (`φ ≥ 0` a.e.),
3. `φ.1.fracSeminormSq = firstRestrictedFracEigval E s Ω`, and
4. `∀ v : supportedInClosureSubmodule E s Ω,
     φ.1.fracDirichletForm v.1 = firstRestrictedFracEigval E s Ω * ⟪φ.1.toLp, v.1.toLp⟫_ℝ`. -/
theorem exists_real_groundState_eigenfunction [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hfr : volume (frontier Ω) = 0) :
    firstRestrictedFracEigval E s Ω ∈
        (restrictedFracLaplacian E s Ω hΩ hfr).realDiscreteSpectrum ∧
      ∃ φ : supportedInClosureSubmodule E s Ω,
        ‖φ.1.toLp‖ = 1 ∧
        (∀ᵐ x ∂volume, 0 ≤ φ.1.toLp x) ∧
        φ.1.fracSeminormSq = firstRestrictedFracEigval E s Ω ∧
        ∀ v : supportedInClosureSubmodule E s Ω,
          φ.1.fracDirichletForm v.1 =
            firstRestrictedFracEigval E s Ω * ⟪φ.1.toLp, v.1.toLp⟫_ℝ := by
  have hempty := realNonDiscreteSpectrum_restrictedFracLaplacian_eq_empty hs₀ hs₁ hΩ hΩ_bdd hfr
  obtain ⟨u_wit, hu_wit_tilde, hu_wit_ne⟩ := exists_nonzero_mem_tildeSubmodule (s := s) hΩ hne
  have hu_wit_mem : u_wit ∈ supportedInClosureSubmodule E s Ω :=
    tildeSubmodule_le_supportedInClosureSubmodule s Ω hu_wit_tilde
  have hu_wit_toLp_ne : u_wit.toLp ≠ 0 := fun h0 ↦ hu_wit_ne (toLp_injective h0)
  let Λ : ℝ := u_wit.fracSeminormSq / ‖u_wit.toLp‖ ^ 2 + 1
  have hΛ_ess : ∀ ν ∈
      (MagneticSchrodinger.formOperator (restrictedFracToL2CLM E s Ω) (restrictedFracForm E s Ω)
        (injective_restrictedFracToL2CLM hΩ hfr)
        (denseRange_restrictedFracToL2CLM s hΩ)).realNonDiscreteSpectrum, Λ ≤ ν := by
    intro ν hν
    rw [← restrictedFracLaplacian_def s Ω hΩ hfr, hempty] at hν
    exact False.elim hν
  let z_wit : ComplexRestrictedFracSpace E s Ω :=
    WithLp.toLp 2 (TauCeti.Complexification.ofReal ⟨u_wit, hu_wit_mem⟩)
  have hz_wit_norm : ‖restrictedFracToL2CLM E s Ω z_wit‖ = ‖u_wit.toLp‖ :=
    norm_restrictedFracToL2CLM_ofReal hΩ hfr ⟨u_wit, hu_wit_mem⟩
  have hz_wit_ne : restrictedFracToL2CLM E s Ω z_wit ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hz_wit_norm; exact hu_wit_toLp_ne (norm_eq_zero.mp hz_wit_norm.symm)
  have hz_wit_lt : (restrictedFracForm E s Ω z_wit z_wit).re <
      Λ * ‖restrictedFracToL2CLM E s Ω z_wit‖ ^ 2 := by
    rw [restrictedFracForm_self_re, hz_wit_norm]
    simp only [z_wit, TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im,
      Submodule.coe_zero, fracSeminormSq_zero, add_zero]
    have hpos : 0 < ‖u_wit.toLp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_wit_toLp_ne)
    dsimp [Λ]; rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul]; linarith
  obtain ⟨_, hdisc, _, u₀, hu₀_norm, _, hu₀_weak⟩ := exists_discreteSpectrum_of_form_lt
    (injective_restrictedFracToL2CLM hΩ hfr) (denseRange_restrictedFracToL2CLM s hΩ)
    restrictedFracForm_herm restrictedFracForm_nonneg (restrictedFracForm_shift_coercive hΩ hfr)
    (not_finiteDimensional_lp_restrict_open hΩ hne) hΛ_ess ⟨z_wit, hz_wit_ne, hz_wit_lt⟩
  rw [← restrictedFracEigval_def, ← firstRestrictedFracEigval_def,
    ← restrictedFracLaplacian_def s Ω hΩ hfr] at hdisc
  rw [← restrictedFracEigval_def, ← firstRestrictedFracEigval_def] at hu₀_weak
  have hu₀_ι_ne : restrictedFracToL2CLM E s Ω u₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  obtain ⟨φ₀, hφ₀_norm, hφ₀_semi, _⟩ :=
    exists_real_eigenfunction_of_complex_restrictedFracForm hΩ hfr hu₀_ι_ne hu₀_weak
  let φ : supportedInClosureSubmodule E s Ω :=
    ⟨RealFracSobolev.abs hs₀ hs₁ φ₀.1, abs_mem_supportedInClosureSubmodule hs₀ hs₁ φ₀.2⟩
  have hφ_norm : ‖φ.1.toLp‖ = 1 := by
    change ‖(RealFracSobolev.abs hs₀ hs₁ φ₀.1).toLp‖ = 1
    rw [norm_toLp_abs, hφ₀_norm]
  have hφ_nn : ∀ᵐ x ∂volume, 0 ≤ φ.1.toLp x := abs_nonneg_ae hs₀ hs₁ φ₀.1
  have hφ_le : φ.1.fracSeminormSq ≤ firstRestrictedFracEigval E s Ω :=
    (fracSeminormSq_abs_le hs₀ hs₁ φ₀.1).trans_eq hφ₀_semi
  have hφ_ge : firstRestrictedFracEigval E s Ω ≤ φ.1.fracSeminormSq := by
    have h := firstRestrictedFracEigval_mul_norm_sq_le hs₀ hs₁ hΩ hne hΩ_bdd hfr φ
    rwa [hφ_norm, one_pow, mul_one] at h
  have hφ_semi : φ.1.fracSeminormSq = firstRestrictedFracEigval E s Ω := le_antisymm hφ_le hφ_ge
  refine ⟨hdisc, φ, hφ_norm, hφ_nn, hφ_semi, fun v ↦ ?_⟩
  set lam := firstRestrictedFracEigval E s Ω
  have hvar : ∀ t : ℝ, 0 ≤
      (v.1.fracSeminormSq - lam * ‖v.1.toLp‖ ^ 2) * (t * t) +
      2 * (φ.1.fracDirichletForm v.1 - lam * ⟪φ.1.toLp, v.1.toLp⟫_ℝ) * t := fun t ↦ by
    have hray := firstRestrictedFracEigval_mul_norm_sq_le hs₀ hs₁ hΩ hne hΩ_bdd hfr (φ + t • v)
    have h1 : (φ + t • v).1.fracSeminormSq =
        φ.1.fracSeminormSq + 2 * t * φ.1.fracDirichletForm v.1 +
          t ^ 2 * v.1.fracSeminormSq := by
      change (φ.1 + t • v.1).fracSeminormSq = _
      rw [fracSeminormSq_def, fracDirichletForm_add_left, fracDirichletForm_add_right,
        fracDirichletForm_add_right, fracDirichletForm_smul_left, fracDirichletForm_smul_left,
        fracDirichletForm_smul_right, fracDirichletForm_smul_right,
        fracDirichletForm_symm v.1 φ.1, ← fracSeminormSq_def, ← fracSeminormSq_def]
      ring
    have h2 : ‖(φ + t • v).1.toLp‖ ^ 2 =
        ‖φ.1.toLp‖ ^ 2 + 2 * t * ⟪φ.1.toLp, v.1.toLp⟫_ℝ + t ^ 2 * ‖v.1.toLp‖ ^ 2 := by
      change ‖(φ.1 + t • v.1).toLp‖ ^ 2 = _
      rw [toLp_add, toLp_smul, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [h1, h2, hφ_semi, hφ_norm, one_pow] at hray
    dsimp [lam] at hray ⊢; linarith
  have hd := discrim_le_zero (a := v.1.fracSeminormSq - lam * ‖v.1.toLp‖ ^ 2)
    (b := 2 * (φ.1.fracDirichletForm v.1 - lam * ⟪φ.1.toLp, v.1.toLp⟫_ℝ)) (c := 0)
    (fun t ↦ by simpa using hvar t)
  rw [discrim, mul_zero, sub_zero] at hd
  have hsq0 : 2 * (φ.1.fracDirichletForm v.1 - lam * ⟪φ.1.toLp, v.1.toLp⟫_ℝ) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))
  linarith

end BoundedDomainCompactness

/-! ### Part 5: Domain-Authentic Unit-Ball Witness on `EuclideanSpace ℝ (Fin 2)` -/

section UnitBallWitness

/-- **Concrete 2D unit-ball witness**: on `EuclideanSpace ℝ (Fin 2)` at `s = 1 / 2` and
`Ω = Metric.ball 0 1`, `volume (frontier Ω) = 0`, `restrictedFracLaplacian` is self-adjoint with
compact resolvent and empty non-discrete spectrum, `0 < firstRestrictedFracEigval`, and there exists
a nonnegative `L²`-normalized ground-state eigenfunction in `supportedInClosureSubmodule`. -/
theorem exists_unitBall_restrictedFracLaplacian_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let Ω : Set E2 := Metric.ball (0 : E2) 1
    ∃ hfr : (volume : Measure E2) (frontier Ω) = 0,
      IsSelfAdjoint (restrictedFracLaplacian E2 (1 / 2) Ω isOpen_ball hfr) ∧
      (restrictedFracLaplacian E2 (1 / 2) Ω isOpen_ball hfr).HasCompactResolvent ∧
      (restrictedFracLaplacian E2 (1 / 2) Ω isOpen_ball hfr).realNonDiscreteSpectrum = ∅ ∧
      0 < firstRestrictedFracEigval E2 (1 / 2) Ω ∧
      firstRestrictedFracEigval E2 (1 / 2) Ω ∈
        (restrictedFracLaplacian E2 (1 / 2) Ω isOpen_ball hfr).realDiscreteSpectrum ∧
      ∃ φ : supportedInClosureSubmodule E2 (1 / 2) Ω,
        ‖φ.1.toLp‖ = 1 ∧ (∀ᵐ x ∂volume, 0 ≤ φ.1.toLp x) ∧
        φ.1.fracSeminormSq = firstRestrictedFracEigval E2 (1 / 2) Ω := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let Ω : Set E2 := Metric.ball (0 : E2) 1
  have hfr : (volume : Measure E2) (frontier Ω) = 0 := by
    rw [frontier_ball (0 : E2) one_ne_zero]
    exact Measure.addHaar_sphere volume (0 : E2) 1
  have hne : Ω.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hs₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hs₁ : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨hdisc, φ, hφ_norm, hφ_nn, hφ_semi, -⟩ :=
    exists_real_groundState_eigenfunction hs₀ hs₁ isOpen_ball hne Metric.isBounded_ball hfr
  exact ⟨hfr,
    isSelfAdjoint_restrictedFracLaplacian (1 / 2) Ω isOpen_ball hfr,
    hasCompactResolvent_restrictedFracLaplacian hs₀ isOpen_ball Metric.isBounded_ball hfr,
    realNonDiscreteSpectrum_restrictedFracLaplacian_eq_empty hs₀ hs₁ isOpen_ball
      Metric.isBounded_ball hfr,
    firstRestrictedFracEigval_pos hs₀ hs₁ isOpen_ball hne Metric.isBounded_ball hfr,
    hdisc, φ, hφ_norm, hφ_nn, hφ_semi⟩

end UnitBallWitness

end TauCeti.RealFracSobolev
