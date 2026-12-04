module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Fourier.PhaseGroup

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LaplacianSymbol

/-!
# The Airy Dispersion Symbol and Unitary Group on `L²(ℝ, F)` and `H^{s}(ℝ, F)`

In Mathlib's normalization of the Fourier transform,
`𝓕 f(ξ) = ∫ e^{-2πi x ξ} f(x) dx`, differentiation `∂_x = ∂_{(1 : ℝ)}` on the real line is the
Fourier multiplier with symbol `2πi ξ`. Consequently, the third spatial derivative `∂_x³` has
Fourier symbol `(2πi ξ)³ = -i (8π³ ξ³)`, and the linear Airy equation `∂_t u + β ∂_x³ u = 0`
(rewritten as `∂_t u = -β ∂_x³ u`) has dispersion symbol `ω_β(ξ) = 8π³ β ξ³`.

This module develops the cubic Airy dispersion relation `PaperLib.Airy.airySymbol`, odd continuous
dispersion relations `PaperLib.Airy.IsOddDispersionSymbol` and their equivalence with Hermitian
conjugate-symmetry `e^{itω(-ξ)} = conj(e^{itω(ξ)})` of the unimodular phase multiplier, the
pointwise and multiplier formulas for iterated one-dimensional spatial derivatives and `-β ∂_x³` on
Schwartz space `𝓢(ℝ, F)`, the strongly continuous unitary Airy propagator
`PaperLib.Airy.airyPropagator F β t = exp(it ω_β(D))` on `L²(ℝ, F)`, unconditional conservation
of the `[0, ∞]`-valued and Bochner Bessel-potential Sobolev energies under the Airy flow, two-sided
equivalence with Mathlib's Japanese-bracket weight `(1 + ‖ξ‖²)^s`, preservation of
`TemperedDistribution.MemSobolev s 2`, and the induced unitary group
`PaperLib.Airy.airyPropagatorBessel` on Mathlib's canonical Bessel potential space
`BesselPotentialSpace ℝ F s 2` (`H^{s}(ℝ, F)`).

## Main declarations

- `PaperLib.Airy.airySymbol`: the continuous cubic Airy dispersion symbol `ξ ↦ 8π³ β ξ³` in
  `C(ℝ, ℝ)`, together with homogeneity, parameter linearity, and temperate growth
  (`PaperLib.Airy.hasTemperateGrowth_airySymbol`).
- `PaperLib.Airy.IsOddDispersionSymbol`: predicate `∀ ξ, ω (-ξ) = -ω ξ` on `C(ℝ, ℝ)`, closed
  under addition, negation, and real scalar multiplication, and equivalent to Hermitian
  conjugate-symmetry of `TauCeti.phaseSymbol`
  (`PaperLib.Airy.isOddDispersionSymbol_iff_phaseSymbol_neg`), accompanied by nontrivial positive
  and negative witnesses (`PaperLib.Airy.exists_nontrivial_isOddDispersionSymbol`,
  `PaperLib.Airy.exists_not_isOddDispersionSymbol`).
- `PaperLib.Airy.airyPropagator`, `PaperLib.Airy.airyPropagatorEquiv`, `PaperLib.Airy.airyGroup`:
  the unitary Airy propagator `exp(it ω_β(D))` and strongly continuous one-parameter group on
  `L²(ℝ, F)`, with Fourier multiplier representation, group law, dispersion-time scaling
  `U_{cβ}(t) = U_β(ct)`, norm and inner-product preservation, adjoint formula `U_β(t)† = U_β(-t)`,
  and strong continuity.
- `PaperLib.SchwartzMap.fourier_iterate_lineDerivOp_one_apply`,
  `PaperLib.SchwartzMap.fourier_third_lineDerivOp_one_apply`,
  `PaperLib.SchwartzMap.fourier_const_smul_third_lineDerivOp_one_apply`,
  `PaperLib.SchwartzMap.neg_const_smul_third_lineDerivOp_one_eq_fourierMultiplierCLM`,
  `PaperLib.SchwartzMap.norm_toLp_two_iterate_lineDerivOp_one_sq`: Fourier symbols and Plancherel
  `L²` derivative identities for `(∂_{(1 : ℝ)})^[k]` and `-β ∂_x³` on `𝓢(ℝ, F)`.
- `PaperLib.Airy.besselPotentialWeight`,
  `PaperLib.Airy.besselPotentialWeight_eq_one_add_norm_sq`,
  `PaperLib.Airy.one_add_norm_sq_rpow_le_besselPotentialWeight`,
  `PaperLib.Airy.besselPotentialWeight_le_mul_one_add_norm_sq_rpow`,
  `PaperLib.Airy.min_one_mul_one_add_norm_sq_rpow_le_besselPotentialWeight`,
  `PaperLib.Airy.besselPotentialWeight_le_max_one_mul_one_add_norm_sq_rpow`,
  `PaperLib.Airy.integrable_besselPotentialWeight_iff_japaneseBracket`: the Japanese-bracket Bessel
  weight `(1 + 4π² ξ²)^s` and its two-sided norm equivalence and integrability equivalence with
  Mathlib's canonical weight `(1 + ‖ξ‖²)^s`.
- `PaperLib.Airy.lintegral_besselPotentialWeight_fourier_airyPropagator`,
  `PaperLib.Airy.integrable_besselPotentialWeight_fourier_airyPropagator_iff`,
  `PaperLib.Airy.integral_besselPotentialWeight_fourier_airyPropagator`,
  `PaperLib.Airy.lintegral_japaneseBracket_fourier_airyPropagator`,
  `PaperLib.Airy.integrable_japaneseBracket_fourier_airyPropagator_iff`,
  `PaperLib.Airy.integral_japaneseBracket_fourier_airyPropagator`: unconditional conservation of
  weighted Fourier `L²` Sobolev energies in `ℝ≥0∞` and `ℝ` for both `(1 + 4π² ξ²)^s` and
  `(1 + ‖ξ‖²)^s`.
- `PaperLib.Airy.besselPotential_toTemperedDistribution_airyPropagator_eq_of_eq`,
  `PaperLib.Airy.memSobolev_toTemperedDistribution_airyPropagator_iff`,
  `PaperLib.Airy.norm_toBesselPotentialSpace_airyPropagator`,
  `PaperLib.Airy.airyPropagatorBessel`, `PaperLib.Airy.airyPropagatorBessel_def`,
  `PaperLib.Airy.toLp_airyPropagatorBessel`, `PaperLib.Airy.toDistr_airyPropagatorBessel`,
  `PaperLib.Airy.norm_airyPropagatorBessel_apply`,
  `PaperLib.Airy.inner_airyPropagatorBessel_apply`, `PaperLib.Airy.airyPropagatorBessel_zero`,
  `PaperLib.Airy.airyPropagatorBessel_add`, `PaperLib.Airy.airyPropagatorBessel_add_apply`,
  `PaperLib.Airy.airyPropagatorBessel_zero_disp`,
  `PaperLib.Airy.airyPropagatorBessel_mul_disp_eq_mul_time`,
  `PaperLib.Airy.airyPropagatorBessel_neg_time`, `PaperLib.Airy.airyPropagatorBessel_symm`,
  `PaperLib.Airy.airyPropagatorBessel_toBesselPotentialSpace`:
  Sobolev regularity preservation and the canonical unitary Airy propagator on
  `BesselPotentialSpace ℝ F s 2`.

## References

- C. E. Kenig, G. Ponce, and L. Vega, *Well-posedness of the initial value problem for the
  Korteweg–de Vries equation*, J. Amer. Math. Soc. **4** (1991), no. 2, 323–347,
  DOI `10.1090/s0894-0347-1991-1086966-0`.
- J. L. Bona and R. Smith, *The initial-value problem for the Korteweg–de Vries equation*,
  Philos. Trans. Roy. Soc. London Ser. A **278** (1975), no. 1287, 555–601,
  DOI `10.1098/rsta.1975.0035`.
- T. Kato, *On the Korteweg–de Vries equation*, Manuscripta Math. **28** (1979), no. 1–3, 89–99,
  DOI `10.1007/bf01647967`.
- F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations*, Springer, 2014,
  DOI `10.1007/978-1-4939-2181-2`.
- M. A. Ablowitz and P. A. Clarkson, *Solitons, Nonlinear Evolution Equations and Inverse
  Scattering*, Cambridge University Press, 1991, DOI `10.1017/cbo9780511623998`.
- P. G. Drazin and R. S. Johnson, *Solitons: An Introduction*, Cambridge University Press, 1989,
  DOI `10.1017/cbo9781139172059`.
-/

public section

noncomputable section

open scoped ENNReal FourierTransform ComplexInnerProductSpace SchwartzMap LineDeriv
open FourierTransform MeasureTheory Complex

namespace PaperLib.Airy

open TauCeti

/-! ### Cubic Airy dispersion symbol and odd dispersion relations -/

/-- The cubic Airy dispersion symbol `ξ ↦ 8π³ β ξ³` in Mathlib's Fourier normalization, bundled as a
continuous map `C(ℝ, ℝ)`. -/
def airySymbol (β : ℝ) : C(ℝ, ℝ) :=
  ⟨fun ξ ↦ 8 * Real.pi ^ 3 * β * ξ ^ 3, by fun_prop⟩

/-- Definitional unfolding of `PaperLib.Airy.airySymbol` as a bundled continuous map. -/
theorem airySymbol_def (β : ℝ) :
    airySymbol β = ⟨fun ξ ↦ 8 * Real.pi ^ 3 * β * ξ ^ 3, by fun_prop⟩ := by
  rfl

/-- Pointwise evaluation of `PaperLib.Airy.airySymbol β` at frequency `ξ`. -/
@[grind =]
theorem airySymbol_apply (β ξ : ℝ) : airySymbol β ξ = 8 * Real.pi ^ 3 * β * ξ ^ 3 := by
  rfl

/-- At zero dispersion `β = 0`, `PaperLib.Airy.airySymbol 0` vanishes identically. -/
@[simp]
theorem airySymbol_zero_left : airySymbol 0 = 0 := by
  ext ξ
  simp [airySymbol_apply]

/-- At zero frequency `ξ = 0`, `PaperLib.Airy.airySymbol β 0` vanishes. -/
theorem airySymbol_zero_right (β : ℝ) : airySymbol β 0 = 0 := by
  simp [airySymbol_apply]

/-- Negating the dispersion coefficient `β` negates `PaperLib.Airy.airySymbol`. -/
theorem airySymbol_neg_left (β : ℝ) : airySymbol (-β) = -airySymbol β := by
  ext ξ
  simp only [airySymbol_apply, ContinuousMap.neg_apply]
  ring

/-- The cubic Airy symbol is an odd function of the frequency variable `ξ`. -/
theorem airySymbol_neg_right (β ξ : ℝ) : airySymbol β (-ξ) = -airySymbol β ξ := by
  simp only [airySymbol_apply]
  ring

/-- The cubic Airy symbol is homogeneous of degree `3` in the frequency `ξ`. -/
theorem airySymbol_smul (β c ξ : ℝ) : airySymbol β (c * ξ) = c ^ 3 * airySymbol β ξ := by
  simp only [airySymbol_apply]
  ring

/-- Scaling the dispersion parameter `β` scales `PaperLib.Airy.airySymbol` linearly. -/
theorem airySymbol_mul_disp (c β ξ : ℝ) : airySymbol (c * β) ξ = c * airySymbol β ξ := by
  simp only [airySymbol_apply]
  ring

/-- Additivity of `PaperLib.Airy.airySymbol` with respect to the dispersion parameter `β`. -/
theorem airySymbol_add_left (β₁ β₂ : ℝ) :
    airySymbol (β₁ + β₂) = airySymbol β₁ + airySymbol β₂ := by
  ext ξ
  simp only [airySymbol_apply, ContinuousMap.add_apply]
  ring

/-- As a cubic polynomial in `ξ`, `PaperLib.Airy.airySymbol β` has temperate growth on `ℝ`. -/
theorem hasTemperateGrowth_airySymbol (β : ℝ) : (airySymbol β : ℝ → ℝ).HasTemperateGrowth := by
  have h : (airySymbol β : ℝ → ℝ) = fun ξ ↦ 8 * Real.pi ^ 3 * β * ξ ^ 3 := by
    ext ξ
    exact airySymbol_apply β ξ
  rw [h]
  fun_prop

/-- A continuous dispersion symbol `ω : C(ℝ, ℝ)` is odd if `ω (-ξ) = -ω ξ` for every `ξ : ℝ`. -/
def IsOddDispersionSymbol (ω : C(ℝ, ℝ)) : Prop :=
  ∀ ξ : ℝ, ω (-ξ) = -ω ξ

/-- Definitional unfolding of `PaperLib.Airy.IsOddDispersionSymbol`. -/
theorem isOddDispersionSymbol_def (ω : C(ℝ, ℝ)) :
    IsOddDispersionSymbol ω = ∀ ξ : ℝ, ω (-ξ) = -ω ξ := by
  rfl

/-- Pointwise oddness characterization `ω (-ξ) = -ω ξ` of `PaperLib.Airy.IsOddDispersionSymbol`. -/
@[grind =]
theorem isOddDispersionSymbol_iff {ω : C(ℝ, ℝ)} :
    IsOddDispersionSymbol ω ↔ ∀ ξ : ℝ, ω (-ξ) = -ω ξ := by
  rfl

/-- Every cubic Airy symbol `PaperLib.Airy.airySymbol β` is an odd dispersion symbol. -/
theorem isOddDispersionSymbol_airySymbol (β : ℝ) : IsOddDispersionSymbol (airySymbol β) :=
  airySymbol_neg_right β

/-- Odd dispersion symbols are closed under pointwise addition. -/
theorem IsOddDispersionSymbol.add {ω₁ ω₂ : C(ℝ, ℝ)} (h₁ : IsOddDispersionSymbol ω₁)
    (h₂ : IsOddDispersionSymbol ω₂) : IsOddDispersionSymbol (ω₁ + ω₂) := fun ξ ↦ by
  rw [ContinuousMap.add_apply, ContinuousMap.add_apply, h₁ ξ, h₂ ξ, neg_add]

/-- Odd dispersion symbols are closed under negation. -/
theorem IsOddDispersionSymbol.neg {ω : C(ℝ, ℝ)} (h : IsOddDispersionSymbol ω) :
    IsOddDispersionSymbol (-ω) := fun ξ ↦ by
  rw [ContinuousMap.neg_apply, ContinuousMap.neg_apply, h ξ]

/-- Odd dispersion symbols are closed under real scalar multiplication. -/
theorem IsOddDispersionSymbol.smul {ω : C(ℝ, ℝ)} (h : IsOddDispersionSymbol ω) (c : ℝ) :
    IsOddDispersionSymbol (c • ω) := fun ξ ↦ by
  rw [ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, h ξ, mul_neg]

/-- A continuous real dispersion symbol `ω : C(ℝ, ℝ)` is odd if and only if its oscillatory phase
multiplier `TauCeti.phaseSymbol ω t` satisfies Hermitian conjugate-symmetry
`phaseSymbol ω t (-ξ) = star (phaseSymbol ω t ξ)` for all `t, ξ : ℝ` (so that real-valued spatial
profiles remain real-valued under the dispersive evolution). -/
theorem isOddDispersionSymbol_iff_phaseSymbol_neg {ω : C(ℝ, ℝ)} :
    IsOddDispersionSymbol ω ↔ ∀ t ξ : ℝ, phaseSymbol ω t (-ξ) = star (phaseSymbol ω t ξ) := by
  rw [isOddDispersionSymbol_iff]
  constructor
  · intro hω t ξ
    rw [star_phaseSymbol, phaseSymbol_apply, phaseSymbol_apply, hω]
    congr 1
    push_cast
    ring
  · intro h ξ
    have h1 : HasDerivAt (fun t : ℝ ↦ phaseSymbol ω t (-ξ)) ((ω (-ξ) : ℂ) * I) 0 := by
      have h_eq : (fun t : ℝ ↦ phaseSymbol ω t (-ξ)) =
          fun t : ℝ ↦ cexp (((t : ℂ) * (ω (-ξ) : ℂ)) * I) := by
        ext t
        rw [phaseSymbol_apply]
        push_cast
        rfl
      rw [h_eq]
      have hlin : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) * (ω (-ξ) : ℂ)) * I)
          ((1 * (ω (-ξ) : ℂ)) * I) 0 :=
        ((Complex.ofRealCLM.hasDerivAt).mul_const (ω (-ξ) : ℂ)).mul_const I
      simpa using hlin.cexp
    have h2 : HasDerivAt (fun t : ℝ ↦ star (phaseSymbol ω t ξ)) (-(ω ξ : ℂ) * I) 0 := by
      have h_eq : (fun t : ℝ ↦ star (phaseSymbol ω t ξ)) =
          fun t : ℝ ↦ cexp (((t : ℂ) * (-(ω ξ : ℂ))) * I) := by
        ext t
        rw [star_phaseSymbol, phaseSymbol_apply]
        congr 1
        push_cast
        ring
      rw [h_eq]
      have hlin : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) * (-(ω ξ : ℂ))) * I)
          ((1 * (-(ω ξ : ℂ))) * I) 0 :=
        ((Complex.ofRealCLM.hasDerivAt).mul_const (-(ω ξ : ℂ))).mul_const I
      simpa using hlin.cexp
    have hfun : (fun t : ℝ ↦ phaseSymbol ω t (-ξ)) = fun t : ℝ ↦ star (phaseSymbol ω t ξ) := by
      ext t
      exact h t ξ
    have hderiv : ((ω (-ξ) : ℂ) * I) = (-(ω ξ : ℂ) * I) :=
      h1.unique (hfun ▸ h2)
    have hcomplex : (ω (-ξ) : ℂ) = -(ω ξ : ℂ) :=
      mul_right_cancel₀ I_ne_zero hderiv
    exact Complex.ofReal_injective (by simpa using hcomplex)

/-- Non-vacuity witness: `PaperLib.Airy.airySymbol 1` is an odd dispersion symbol in `C(ℝ, ℝ)`
taking a nonzero value at frequency `ξ = 1`. -/
theorem exists_nontrivial_isOddDispersionSymbol :
    ∃ ω : C(ℝ, ℝ), IsOddDispersionSymbol ω ∧ ω 1 ≠ 0 := by
  refine ⟨airySymbol 1, isOddDispersionSymbol_airySymbol 1, ?_⟩
  rw [airySymbol_apply]
  positivity

/-- Non-tautology separation witness: the quadratic Laplacian symbol `TauCeti.laplacianSymbol` in
`C(ℝ, ℝ)` is not an odd dispersion symbol. -/
theorem exists_not_isOddDispersionSymbol :
    ∃ ω : C(ℝ, ℝ), ¬ IsOddDispersionSymbol ω := by
  refine ⟨laplacianSymbol, fun h ↦ ?_⟩
  have h1 := h 1
  rw [laplacianSymbol_apply, laplacianSymbol_apply, norm_neg, norm_one] at h1
  have hpos : 0 < 4 * Real.pi ^ 2 * (1 : ℝ) ^ 2 := by positivity
  linarith

/-! ### Definition and Fourier representation of the Airy propagator -/

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] in
/-- The **Airy propagator** `U_β(t) = exp(it ω_β(D))` on `L²(ℝ, F)` solving `∂_t u + β ∂_x³ u = 0`:
the unitary `L²` Fourier multiplier with symbol `ξ ↦ exp(8π³ i β t ξ³)`. -/
def airyPropagator (β t : ℝ) : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ) :=
  phasePropagator F (airySymbol β) t

section AiryPropagatorFourier

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Definitional realization of `PaperLib.Airy.airyPropagator` via `TauCeti.phasePropagator` with
phase `PaperLib.Airy.airySymbol β`. -/
theorem airyPropagator_def (β t : ℝ) :
    airyPropagator F β t = phasePropagator F (airySymbol β) t := by
  rfl

/-- On the Fourier side in `L²(ℝ, F)`, `PaperLib.Airy.airyPropagator F β t` acts as
multiplication by the bounded unimodular class of `TauCeti.phaseSymbol (airySymbol β) t`. -/
theorem fourier_airyPropagator (β t : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    𝓕 (airyPropagator F β t f) =
      ((memLp_phaseSymbol (airySymbol β) t).toLp _ • 𝓕 f : Lp F 2 (volume : Measure ℝ)) :=
  fourier_phasePropagator (airySymbol β) t f

/-- Almost everywhere in frequency `ξ : ℝ`, `𝓕 (airyPropagator F β t f) ξ` equals
`phaseSymbol (airySymbol β) t ξ • 𝓕 f ξ`. -/
theorem coeFn_fourier_airyPropagator (β t : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    𝓕 (airyPropagator F β t f) =ᵐ[volume] fun ξ ↦ phaseSymbol (airySymbol β) t ξ • 𝓕 f ξ :=
  coeFn_fourier_phasePropagator (airySymbol β) t f

end AiryPropagatorFourier

end PaperLib.Airy

/-! ### Iterated one-dimensional spatial derivatives and `-β ∂_x³` on Schwartz space -/

namespace PaperLib.SchwartzMap

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Differentiating a Schwartz function `f : 𝓢(ℝ, F)` `k` times in the unit spatial direction
`1 : ℝ` multiplies its Fourier transform at `ξ` by `(2πi ξ)^k`. -/
theorem fourier_iterate_lineDerivOp_one_apply (f : 𝓢(ℝ, F)) (k : ℕ) (ξ : ℝ) :
    𝓕 ((∂_{(1 : ℝ)})^[k] f) ξ = (2 * Real.pi * Complex.I * ξ) ^ k • 𝓕 f ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', _root_.SchwartzMap.fourier_lineDerivOp_apply, ih, smul_smul]
    congr 1
    rw [real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    push_cast
    ring

/-- The Fourier transform of the third spatial derivative `∂_x³ f` of `f : 𝓢(ℝ, F)` is
`(-i ω_1(ξ)) • 𝓕 f ξ`, where `ω_1(ξ) = 8π³ ξ³` is `PaperLib.Airy.airySymbol 1 ξ`. -/
theorem fourier_third_lineDerivOp_one_apply (f : 𝓢(ℝ, F)) (ξ : ℝ) :
    𝓕 ((∂_{(1 : ℝ)})^[3] f) ξ = (-Complex.I * (PaperLib.Airy.airySymbol 1 ξ : ℂ)) • 𝓕 f ξ := by
  rw [fourier_iterate_lineDerivOp_one_apply, PaperLib.Airy.airySymbol_apply]
  congr 1
  push_cast
  linear_combination (8 * (Real.pi : ℂ) ^ 3 * (ξ : ℂ) ^ 3 * Complex.I) * Complex.I_sq

/-- For any dispersion coefficient `β : ℝ`, the Fourier transform of `β ∂_x³ f` on `𝓢(ℝ, F)` is
`(-i ω_β(ξ)) • 𝓕 f ξ`, where `ω_β` is `PaperLib.Airy.airySymbol β`. -/
theorem fourier_const_smul_third_lineDerivOp_one_apply (β : ℝ) (f : 𝓢(ℝ, F)) (ξ : ℝ) :
    𝓕 ((β : ℂ) • (∂_{(1 : ℝ)})^[3] f) ξ =
      (-Complex.I * (PaperLib.Airy.airySymbol β ξ : ℂ)) • 𝓕 f ξ := by
  rw [FourierTransform.fourier_smul, smul_apply, fourier_third_lineDerivOp_one_apply, smul_smul,
    PaperLib.Airy.airySymbol_apply, PaperLib.Airy.airySymbol_apply]
  congr 1
  push_cast
  ring

/-- On Schwartz space `𝓢(ℝ, F)` for a complete complex Banach space `F`, the linear Airy generator
`-β ∂_x³` coincides with the Schwartz Fourier multiplier of symbol `ξ ↦ i ω_β(ξ)`. -/
theorem neg_const_smul_third_lineDerivOp_one_eq_fourierMultiplierCLM [CompleteSpace F]
    (β : ℝ) (f : 𝓢(ℝ, F)) :
    -((β : ℂ) • (∂_{(1 : ℝ)})^[3] f) =
      _root_.SchwartzMap.fourierMultiplierCLM F
        (fun ξ : ℝ ↦ Complex.I * (PaperLib.Airy.airySymbol β ξ : ℂ)) f := by
  have hg :
      (fun ξ : ℝ ↦ Complex.I * (PaperLib.Airy.airySymbol β ξ : ℂ)).HasTemperateGrowth := by
    have h := PaperLib.Airy.hasTemperateGrowth_airySymbol β
    fun_prop
  rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, F)) (-((β : ℂ) • (∂_{(1 : ℝ)})^[3] f)),
    _root_.SchwartzMap.fourierMultiplierCLM_apply]
  congr 1
  ext ξ
  simp only [FourierTransform.fourier_neg, neg_apply,
    fourier_const_smul_third_lineDerivOp_one_apply,
    _root_.SchwartzMap.smulLeftCLM_apply_apply hg, neg_smul, neg_mul, neg_neg]

end Normed

section Hilbert

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Plancherel identity for iterated spatial derivatives on `ℝ`**: for `f : 𝓢(ℝ, F)` and `k : ℕ`,
the squared `L²` norm of `∂_x^k f` equals `(2π)^{2k} ∫ ξ^{2k} ‖𝓕 f ξ‖² dξ`. -/
theorem norm_toLp_two_iterate_lineDerivOp_one_sq (f : 𝓢(ℝ, F)) (k : ℕ) :
    ‖((∂_{(1 : ℝ)})^[k] f).toLp 2‖ ^ 2 =
      (2 * Real.pi) ^ (2 * k) * ∫ ξ : ℝ, ξ ^ (2 * k) * ‖𝓕 f ξ‖ ^ 2 := by
  have hF (g : 𝓢(ℝ, F)) : ‖g.toLp 2‖ ^ 2 = ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2 := by
    rw [← Lp.norm_fourier_eq, _root_.SchwartzMap.toLp_fourier_eq,
      _root_.SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, ← Real.rpow_two,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    norm_num
  rw [hF, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  change ‖𝓕 ((∂_{(1 : ℝ)})^[k] f) ξ‖ ^ 2 =
    (2 * Real.pi) ^ (2 * k) * (ξ ^ (2 * k) * ‖𝓕 f ξ‖ ^ 2)
  have hnorm_two_pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  rw [fourier_iterate_lineDerivOp_one_apply, norm_smul, mul_pow, norm_pow, norm_mul, norm_mul,
    hnorm_two_pi, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    ← (even_two_mul k).pow_abs ξ]
  ring

end Hilbert

end PaperLib.SchwartzMap

/-! ### Unitary group laws, scaling, and Bessel-Sobolev energy conservation -/

namespace PaperLib.Airy

open TauCeti

section UnitaryAndSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- At initial time `t = 0`, the Airy propagator `U_β(0)` is the identity on `L²(ℝ, F)`. -/
@[simp]
theorem airyPropagator_zero (β : ℝ) :
    airyPropagator F β 0 = ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) :=
  phasePropagator_zero (airySymbol β)

/-- **One-parameter group law** for the Airy propagator:
`U_β(s + t) = U_β(s) ∘L U_β(t)`. -/
theorem airyPropagator_add (β s t : ℝ) :
    airyPropagator F β (s + t) = airyPropagator F β s ∘L airyPropagator F β t :=
  phasePropagator_add (airySymbol β) s t

/-- Pointwise evaluation form of the group law for `PaperLib.Airy.airyPropagator`. -/
theorem airyPropagator_add_apply (β s t : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    airyPropagator F β (s + t) f = airyPropagator F β s (airyPropagator F β t f) :=
  phasePropagator_add_apply (airySymbol β) s t f

/-- Rescaling the dispersion coefficient `β` by `c : ℝ` is equivalent to rescaling the evolution
time `t` by `c`: `U_{cβ}(t) = U_β(ct)`. -/
theorem airyPropagator_mul_disp_eq_mul_time (c β t : ℝ) :
    airyPropagator F (c * β) t = airyPropagator F β (c * t) := by
  rw [airyPropagator_def, airyPropagator_def, phasePropagator_def, phasePropagator_def]
  congr 1
  apply Lp.ext
  filter_upwards [(memLp_phaseSymbol (airySymbol (c * β)) t).coeFn_toLp,
    (memLp_phaseSymbol (airySymbol β) (c * t)).coeFn_toLp] with ξ h₁ h₂
  rw [h₁, h₂, phaseSymbol_apply, phaseSymbol_apply, airySymbol_mul_disp]
  congr 2
  push_cast
  ring

/-- At zero dispersion `β = 0`, the Airy propagator `U_0(t)` is the identity on `L²(ℝ, F)`. -/
@[simp]
theorem airyPropagator_zero_disp (t : ℝ) :
    airyPropagator F 0 t = ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure ℝ)) := by
  simpa using airyPropagator_mul_disp_eq_mul_time (F := F) 0 1 t

/-- Reversing time in `PaperLib.Airy.airyPropagator` reverses the sign of the dispersion
coefficient `β`: `U_β(-t) = U_{-β}(t)`. -/
theorem airyPropagator_neg_time (β t : ℝ) :
    airyPropagator F β (-t) = airyPropagator F (-β) t := by
  rw [airyPropagator_def, airyPropagator_def, phasePropagator_neg, airySymbol_neg_left]

/-- **Unitary `L²` norm conservation**: `‖U_β(t) f‖ = ‖f‖` for every `f ∈ L²(ℝ, F)`. -/
@[simp]
theorem norm_airyPropagator_apply (β t : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    ‖airyPropagator F β t f‖ = ‖f‖ :=
  norm_phasePropagator_apply (airySymbol β) t f

/-- **Unitary `L²` inner-product preservation**: `⟪U_β(t) f, U_β(t) g⟫ = ⟪f, g⟫` on `L²(ℝ, F)`. -/
@[simp]
theorem inner_airyPropagator_apply (β t : ℝ) (f g : Lp F 2 (volume : Measure ℝ)) :
    ⟪airyPropagator F β t f, airyPropagator F β t g⟫ = ⟪f, g⟫ :=
  inner_phasePropagator_apply (airySymbol β) t f g

/-- The Hilbert-space adjoint of `PaperLib.Airy.airyPropagator F β t` is the backward propagator
`PaperLib.Airy.airyPropagator F β (-t)`. -/
theorem adjoint_airyPropagator (β t : ℝ) :
    ContinuousLinearMap.adjoint (airyPropagator F β t) = airyPropagator F β (-t) :=
  adjoint_phasePropagator (airySymbol β) t

/-- **Strong continuity** of the Airy propagator: `t ↦ U_β(t) f` is continuous on `ℝ` for every
`f ∈ L²(ℝ, F)`. -/
theorem continuous_airyPropagator_apply (β : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    Continuous fun t ↦ airyPropagator F β t f :=
  continuous_phasePropagator_apply (airySymbol β) f

variable (F) in
/-- The Airy propagators `t ↦ U_β(t)` bundled as a strongly continuous one-parameter group on
`L²(ℝ, F)`. -/
def airyGroup (β : ℝ) : Semigroups.StronglyContinuousGroup (Lp F 2 (volume : Measure ℝ)) :=
  phaseGroup ℝ F (airySymbol β)

/-- Definitional realization of `PaperLib.Airy.airyGroup` via `TauCeti.phaseGroup`. -/
theorem airyGroup_def (β : ℝ) :
    airyGroup F β = phaseGroup ℝ F (airySymbol β) := by
  rfl

/-- Applying the bundled group `PaperLib.Airy.airyGroup F β` at time `t` evaluates
`airyPropagator`. -/
@[simp]
theorem airyGroup_apply (β t : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    airyGroup F β t f = airyPropagator F β t f := by
  rw [airyGroup_def, phaseGroup_apply, airyPropagator_def]

/-- The strongly continuous Airy group on `L²(ℝ, F)` is unitary. -/
theorem isUnitary_airyGroup (β : ℝ) : (airyGroup F β).IsUnitary :=
  isUnitary_phaseGroup (E := ℝ) (F := F) (airySymbol β)

end UnitaryAndSobolev

section BesselPotentialEnergy

/-- The squared-frequency Bessel-potential Sobolev weight `ξ ↦ (1 + 4π² ξ²)^s` of order `s : ℝ` in
Mathlib's Fourier normalization (equal to the square of the Japanese bracket `(1 + |2π ξ|²)^{s/2}`
governing the `H^s(ℝ)` norm). -/
def besselPotentialWeight (s ξ : ℝ) : ℝ :=
  (1 + 4 * Real.pi ^ 2 * ξ ^ 2) ^ s

/-- Definitional unfolding of `PaperLib.Airy.besselPotentialWeight` as a function of frequency. -/
theorem besselPotentialWeight_def (s : ℝ) :
    besselPotentialWeight s = fun ξ ↦ (1 + 4 * Real.pi ^ 2 * ξ ^ 2) ^ s := by
  rfl

/-- Pointwise evaluation `(1 + 4π² ξ²)^s` of `PaperLib.Airy.besselPotentialWeight s ξ`. -/
@[grind =]
theorem besselPotentialWeight_apply (s ξ : ℝ) :
    besselPotentialWeight s ξ = (1 + 4 * Real.pi ^ 2 * ξ ^ 2) ^ s := by
  rfl

/-- `PaperLib.Airy.besselPotentialWeight s ξ` is strictly positive for all `s, ξ : ℝ`. -/
theorem besselPotentialWeight_pos (s ξ : ℝ) : 0 < besselPotentialWeight s ξ := by
  rw [besselPotentialWeight_apply]
  positivity

/-- `PaperLib.Airy.besselPotentialWeight s ξ` is nonnegative for all `s, ξ : ℝ`. -/
theorem besselPotentialWeight_nonneg (s ξ : ℝ) : 0 ≤ besselPotentialWeight s ξ :=
  (besselPotentialWeight_pos s ξ).le

/-- Of Sobolev order `s = 0`, `PaperLib.Airy.besselPotentialWeight 0 ξ` equals `1`. -/
theorem besselPotentialWeight_zero_left (ξ : ℝ) : besselPotentialWeight 0 ξ = 1 := by
  simp [besselPotentialWeight_apply]

/-- At frequency `ξ = 0`, `PaperLib.Airy.besselPotentialWeight s 0` equals `1`. -/
theorem besselPotentialWeight_zero_right (s : ℝ) : besselPotentialWeight s 0 = 1 := by
  simp [besselPotentialWeight_apply]

/-- Law of exponents for `PaperLib.Airy.besselPotentialWeight`:
`besselPotentialWeight (s₁ + s₂) ξ = besselPotentialWeight s₁ ξ * besselPotentialWeight s₂ ξ`. -/
theorem besselPotentialWeight_add (s₁ s₂ ξ : ℝ) :
    besselPotentialWeight (s₁ + s₂) ξ =
      besselPotentialWeight s₁ ξ * besselPotentialWeight s₂ ξ := by
  rw [besselPotentialWeight_apply, besselPotentialWeight_apply, besselPotentialWeight_apply]
  exact Real.rpow_add (by positivity) s₁ s₂

/-- Reflection symmetry (`ξ ↦ -ξ`) of `PaperLib.Airy.besselPotentialWeight`. -/
theorem besselPotentialWeight_even (s ξ : ℝ) :
    besselPotentialWeight s (-ξ) = besselPotentialWeight s ξ := by
  rw [besselPotentialWeight_apply, besselPotentialWeight_apply, neg_sq]

/-- Expresses `PaperLib.Airy.besselPotentialWeight s ξ` in terms of the scaled frequency
`(2π) • ξ`. -/
theorem besselPotentialWeight_eq_one_add_norm_sq (s ξ : ℝ) :
    besselPotentialWeight s ξ = (1 + ‖(2 * Real.pi) • ξ‖ ^ 2) ^ s := by
  rw [besselPotentialWeight_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  ring_nf

private theorem one_le_four_pi_sq : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  nlinarith

private theorem one_add_norm_sq_le_base (ξ : ℝ) :
    1 + ‖ξ‖ ^ 2 ≤ 1 + 4 * Real.pi ^ 2 * ξ ^ 2 := by
  rw [Real.norm_eq_abs, sq_abs]
  have h1 : 1 ≤ 4 * Real.pi ^ 2 := one_le_four_pi_sq
  nlinarith [sq_nonneg ξ]

private theorem base_le_four_pi_sq_mul_one_add_norm_sq (ξ : ℝ) :
    1 + 4 * Real.pi ^ 2 * ξ ^ 2 ≤ (4 * Real.pi ^ 2) * (1 + ‖ξ‖ ^ 2) := by
  rw [Real.norm_eq_abs, sq_abs]
  linarith [one_le_four_pi_sq]

/-- Lower Japanese-bracket comparison bound for `PaperLib.Airy.besselPotentialWeight` when `0 ≤ s`:
`(1 + ‖ξ‖ ^ 2) ^ s ≤ besselPotentialWeight s ξ`. -/
theorem one_add_norm_sq_rpow_le_besselPotentialWeight {s : ℝ} (hs : 0 ≤ s) (ξ : ℝ) :
    (1 + ‖ξ‖ ^ 2) ^ s ≤ besselPotentialWeight s ξ := by
  rw [besselPotentialWeight_apply]
  exact Real.rpow_le_rpow (by positivity) (one_add_norm_sq_le_base ξ) hs

/-- Upper Japanese-bracket comparison bound for `PaperLib.Airy.besselPotentialWeight` when `0 ≤ s`:
`besselPotentialWeight s ξ ≤ (4π²)^s (1 + ‖ξ‖ ^ 2) ^ s`. -/
theorem besselPotentialWeight_le_mul_one_add_norm_sq_rpow {s : ℝ} (hs : 0 ≤ s) (ξ : ℝ) :
    besselPotentialWeight s ξ ≤ (4 * Real.pi ^ 2) ^ s * (1 + ‖ξ‖ ^ 2) ^ s := by
  rw [besselPotentialWeight_apply, ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (base_le_four_pi_sq_mul_one_add_norm_sq ξ) hs

/-- Lower Japanese-bracket comparison bound for `PaperLib.Airy.besselPotentialWeight` when `s ≤ 0`:
`(4π²)^s (1 + ‖ξ‖ ^ 2) ^ s ≤ besselPotentialWeight s ξ`. -/
theorem mul_one_add_norm_sq_rpow_le_besselPotentialWeight_of_nonpos {s : ℝ} (hs : s ≤ 0) (ξ : ℝ) :
    (4 * Real.pi ^ 2) ^ s * (1 + ‖ξ‖ ^ 2) ^ s ≤ besselPotentialWeight s ξ := by
  rw [besselPotentialWeight_apply, ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (base_le_four_pi_sq_mul_one_add_norm_sq ξ) hs

/-- Upper Japanese-bracket comparison bound for `PaperLib.Airy.besselPotentialWeight` when `s ≤ 0`:
`besselPotentialWeight s ξ ≤ (1 + ‖ξ‖ ^ 2) ^ s`. -/
theorem besselPotentialWeight_le_one_add_norm_sq_rpow_of_nonpos {s : ℝ} (hs : s ≤ 0) (ξ : ℝ) :
    besselPotentialWeight s ξ ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
  rw [besselPotentialWeight_apply]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (one_add_norm_sq_le_base ξ) hs

/-- Unified two-sided lower comparison bound between `PaperLib.Airy.besselPotentialWeight s` and
Mathlib's Japanese bracket `(1 + ‖ξ‖ ^ 2) ^ s` for all `s : ℝ`. -/
theorem min_one_mul_one_add_norm_sq_rpow_le_besselPotentialWeight (s ξ : ℝ) :
    min 1 ((4 * Real.pi ^ 2) ^ s) * (1 + ‖ξ‖ ^ 2) ^ s ≤ besselPotentialWeight s ξ := by
  rcases le_total 0 s with hs | hs
  · calc
      min 1 ((4 * Real.pi ^ 2) ^ s) * (1 + ‖ξ‖ ^ 2) ^ s
        ≤ 1 * (1 + ‖ξ‖ ^ 2) ^ s := by
          gcongr
          exact min_le_left _ _
      _ = (1 + ‖ξ‖ ^ 2) ^ s := one_mul _
      _ ≤ besselPotentialWeight s ξ := one_add_norm_sq_rpow_le_besselPotentialWeight hs ξ
  · calc
      min 1 ((4 * Real.pi ^ 2) ^ s) * (1 + ‖ξ‖ ^ 2) ^ s
        ≤ (4 * Real.pi ^ 2) ^ s * (1 + ‖ξ‖ ^ 2) ^ s := by
          gcongr
          exact min_le_right _ _
      _ ≤ besselPotentialWeight s ξ :=
        mul_one_add_norm_sq_rpow_le_besselPotentialWeight_of_nonpos hs ξ

/-- Unified two-sided upper comparison bound between `PaperLib.Airy.besselPotentialWeight s` and
Mathlib's Japanese bracket `(1 + ‖ξ‖ ^ 2) ^ s` for all `s : ℝ`. -/
theorem besselPotentialWeight_le_max_one_mul_one_add_norm_sq_rpow (s ξ : ℝ) :
    besselPotentialWeight s ξ ≤ max 1 ((4 * Real.pi ^ 2) ^ s) * (1 + ‖ξ‖ ^ 2) ^ s := by
  rcases le_total 0 s with hs | hs
  · calc
      besselPotentialWeight s ξ
        ≤ (4 * Real.pi ^ 2) ^ s * (1 + ‖ξ‖ ^ 2) ^ s :=
          besselPotentialWeight_le_mul_one_add_norm_sq_rpow hs ξ
      _ ≤ max 1 ((4 * Real.pi ^ 2) ^ s) * (1 + ‖ξ‖ ^ 2) ^ s := by
          gcongr
          exact le_max_right _ _
  · calc
      besselPotentialWeight s ξ
        ≤ (1 + ‖ξ‖ ^ 2) ^ s := besselPotentialWeight_le_one_add_norm_sq_rpow_of_nonpos hs ξ
      _ = 1 * (1 + ‖ξ‖ ^ 2) ^ s := (one_mul _).symm
      _ ≤ max 1 ((4 * Real.pi ^ 2) ^ s) * (1 + ‖ξ‖ ^ 2) ^ s := by
          gcongr
          exact le_max_left _ _

/-- For any `s : ℝ` and almost-everywhere nonnegative `g : ℝ → ℝ`, integrability against
`PaperLib.Airy.besselPotentialWeight s` is equivalent to integrability against Mathlib's canonical
Japanese-bracket weight `ξ ↦ (1 + ‖ξ‖ ^ 2) ^ s`. -/
theorem integrable_besselPotentialWeight_iff_japaneseBracket (s : ℝ) (g : ℝ → ℝ)
    (hg : ∀ᵐ ξ : ℝ, 0 ≤ g ξ) :
    Integrable (fun ξ : ℝ ↦ besselPotentialWeight s ξ * g ξ) ↔
      Integrable (fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ s * g ξ) := by
  have hcont_w : Continuous (besselPotentialWeight s) := by
    rw [besselPotentialWeight_def]
    exact (by fun_prop : Continuous fun ξ : ℝ ↦ 1 + 4 * Real.pi ^ 2 * ξ ^ 2).rpow_const
      fun _ ↦ Or.inl (by positivity)
  have hcont_jb : Continuous fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ s :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ 1 + ‖ξ‖ ^ 2).rpow_const
      fun _ ↦ Or.inl (by positivity)
  constructor
  · intro hw
    have hg_meas : AEStronglyMeasurable g volume := by
      have hinv : Continuous fun ξ : ℝ ↦ (besselPotentialWeight s ξ)⁻¹ :=
        hcont_w.inv₀ fun ξ ↦ (besselPotentialWeight_pos s ξ).ne'
      have heq :
          g = fun ξ : ℝ ↦ (besselPotentialWeight s ξ)⁻¹ * (besselPotentialWeight s ξ * g ξ) := by
        ext ξ
        rw [inv_mul_cancel_left₀ (besselPotentialWeight_pos s ξ).ne']
      rw [heq]
      exact hinv.aestronglyMeasurable.mul hw.aestronglyMeasurable
    set c : ℝ := min 1 ((4 * Real.pi ^ 2) ^ s)
    have hc : 0 < c := lt_min zero_lt_one (by positivity)
    refine Integrable.mono' (hw.const_mul c⁻¹)
      (hcont_jb.aestronglyMeasurable.mul hg_meas) ?_
    filter_upwards [hg] with ξ hξ
    have hjb_nonneg : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ s := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hjb_nonneg hξ)]
    have hle : (1 + ‖ξ‖ ^ 2) ^ s ≤ c⁻¹ * besselPotentialWeight s ξ := by
      rw [le_inv_mul_iff₀ hc]
      exact min_one_mul_one_add_norm_sq_rpow_le_besselPotentialWeight s ξ
    calc
      (1 + ‖ξ‖ ^ 2) ^ s * g ξ ≤ (c⁻¹ * besselPotentialWeight s ξ) * g ξ :=
        mul_le_mul_of_nonneg_right hle hξ
      _ = c⁻¹ * (besselPotentialWeight s ξ * g ξ) := mul_assoc _ _ _
  · intro hjb
    have hg_meas : AEStronglyMeasurable g volume := by
      have hinv : Continuous fun ξ : ℝ ↦ ((1 + ‖ξ‖ ^ 2) ^ s)⁻¹ :=
        hcont_jb.inv₀ fun ξ ↦ by positivity
      have heq :
          g = fun ξ : ℝ ↦ ((1 + ‖ξ‖ ^ 2) ^ s)⁻¹ * ((1 + ‖ξ‖ ^ 2) ^ s * g ξ) := by
        ext ξ
        rw [inv_mul_cancel_left₀ (by positivity)]
      rw [heq]
      exact hinv.aestronglyMeasurable.mul hjb.aestronglyMeasurable
    set C : ℝ := max 1 ((4 * Real.pi ^ 2) ^ s)
    refine Integrable.mono' (hjb.const_mul C)
      (hcont_w.aestronglyMeasurable.mul hg_meas) ?_
    filter_upwards [hg] with ξ hξ
    rw [Real.norm_of_nonneg (mul_nonneg (besselPotentialWeight_nonneg s ξ) hξ)]
    calc
      besselPotentialWeight s ξ * g ξ
        ≤ (C * (1 + ‖ξ‖ ^ 2) ^ s) * g ξ :=
          mul_le_mul_of_nonneg_right
            (besselPotentialWeight_le_max_one_mul_one_add_norm_sq_rpow s ξ) hξ
      _ = C * ((1 + ‖ξ‖ ^ 2) ^ s * g ξ) := mul_assoc _ _ _

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Unconditional `ℝ≥0∞` Bessel-Sobolev energy conservation**: for every `β, t, s : ℝ` and every
`f ∈ L²(ℝ, F)` (without assuming `H^s` regularity), the extended-nonnegative weighted Fourier
energy `∫⁻ ξ, (1 + 4π² ξ²)^s ‖𝓕 (U_β(t) f) ξ‖ₑ² dξ` equals `∫⁻ ξ, (1 + 4π² ξ²)^s ‖𝓕 f ξ‖ₑ² dξ`. -/
theorem lintegral_besselPotentialWeight_fourier_airyPropagator (β t s : ℝ)
    (f : Lp F 2 (volume : Measure ℝ)) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal (besselPotentialWeight s ξ) *
        ‖𝓕 (airyPropagator F β t f) ξ‖ₑ ^ 2) =
      ∫⁻ ξ : ℝ, ENNReal.ofReal (besselPotentialWeight s ξ) * ‖𝓕 f ξ‖ₑ ^ 2 := by
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_fourier_airyPropagator β t f] with ξ hξ
  rw [hξ, eNorm_smul, ← ofReal_norm, norm_phaseSymbol, ENNReal.ofReal_one, one_mul]

/-- The Airy propagator preserves integrability of the Bessel-Sobolev Fourier energy density
`ξ ↦ (1 + 4π² ξ²)^s ‖𝓕 f ξ‖²` for every `β, t, s : ℝ` and `f ∈ L²(ℝ, F)`. -/
theorem integrable_besselPotentialWeight_fourier_airyPropagator_iff (β t s : ℝ)
    (f : Lp F 2 (volume : Measure ℝ)) :
    Integrable (fun ξ : ℝ ↦ besselPotentialWeight s ξ * ‖𝓕 (airyPropagator F β t f) ξ‖ ^ 2) ↔
      Integrable (fun ξ : ℝ ↦ besselPotentialWeight s ξ * ‖𝓕 f ξ‖ ^ 2) := by
  refine integrable_congr ?_
  filter_upwards [coeFn_fourier_airyPropagator β t f] with ξ hξ
  rw [hξ, norm_smul, norm_phaseSymbol, one_mul]

/-- **Bochner Bessel-Sobolev energy conservation**: for every `β, t, s : ℝ` and `f ∈ L²(ℝ, F)`, the
Bochner integral `∫ ξ, (1 + 4π² ξ²)^s ‖𝓕 (U_β(t) f) ξ‖² dξ` is invariant under the Airy flow
(coupled with `PaperLib.Airy.integrable_besselPotentialWeight_fourier_airyPropagator_iff`, which
ensures simultaneous integrability of both sides). -/
theorem integral_besselPotentialWeight_fourier_airyPropagator (β t s : ℝ)
    (f : Lp F 2 (volume : Measure ℝ)) :
    (∫ ξ : ℝ, besselPotentialWeight s ξ * ‖𝓕 (airyPropagator F β t f) ξ‖ ^ 2) =
      ∫ ξ : ℝ, besselPotentialWeight s ξ * ‖𝓕 f ξ‖ ^ 2 := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_airyPropagator β t f] with ξ hξ
  rw [hξ, norm_smul, norm_phaseSymbol, one_mul]

/-- **Unconditional `ℝ≥0∞` Japanese-bracket Fourier energy conservation**: for every `β, t, s : ℝ`
and `f ∈ L²(ℝ, F)`, the extended-nonnegative Japanese-bracket Fourier energy
`∫⁻ ξ, (1 + ‖ξ‖²)^s ‖𝓕 (U_β(t) f) ξ‖ₑ² dξ` is invariant under
`PaperLib.Airy.airyPropagator`. -/
theorem lintegral_japaneseBracket_fourier_airyPropagator (β t s : ℝ)
    (f : Lp F 2 (volume : Measure ℝ)) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖𝓕 (airyPropagator F β t f) ξ‖ₑ ^ 2) =
      ∫⁻ ξ : ℝ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖𝓕 f ξ‖ₑ ^ 2 := by
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_fourier_airyPropagator β t f] with ξ hξ
  rw [hξ, eNorm_smul, ← ofReal_norm, norm_phaseSymbol, ENNReal.ofReal_one, one_mul]

/-- The Airy propagator preserves integrability of Mathlib's Japanese-bracket Fourier energy
density `ξ ↦ (1 + ‖ξ‖²)^s ‖𝓕 f ξ‖²` for every `β, t, s : ℝ` and `f ∈ L²(ℝ, F)`. -/
theorem integrable_japaneseBracket_fourier_airyPropagator_iff (β t s : ℝ)
    (f : Lp F 2 (volume : Measure ℝ)) :
    Integrable (fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (airyPropagator F β t f) ξ‖ ^ 2) ↔
      Integrable (fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 f ξ‖ ^ 2) := by
  refine integrable_congr ?_
  filter_upwards [coeFn_fourier_airyPropagator β t f] with ξ hξ
  rw [hξ, norm_smul, norm_phaseSymbol, one_mul]

/-- **Bochner Japanese-bracket Fourier energy conservation**: for every `β, t, s : ℝ` and
`f ∈ L²(ℝ, F)`, the Bochner integral `∫ ξ, (1 + ‖ξ‖²)^s ‖𝓕 (U_β(t) f) ξ‖² dξ` is invariant
under `PaperLib.Airy.airyPropagator`. -/
theorem integral_japaneseBracket_fourier_airyPropagator (β t s : ℝ)
    (f : Lp F 2 (volume : Measure ℝ)) :
    (∫ ξ : ℝ, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (airyPropagator F β t f) ξ‖ ^ 2) =
      ∫ ξ : ℝ, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 f ξ‖ ^ 2 := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_airyPropagator β t f] with ξ hξ
  rw [hξ, norm_smul, norm_phaseSymbol, one_mul]

end BesselPotentialEnergy

section BesselPotentialSpaceBridge

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The Airy propagator `U_β(t)` bundled as a unitary linear isometry equivalence
`L²(ℝ, F) ≃ₗᵢ[ℂ] L²(ℝ, F)` with inverse `U_β(-t)`. -/
def airyPropagatorEquiv (β t : ℝ) :
    Lp F 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure ℝ) where
  __ := airyPropagator F β t
  invFun := airyPropagator F β (-t)
  left_inv f := phasePropagator_neg_apply_phasePropagator_apply (airySymbol β) t f
  right_inv f := phasePropagator_apply_phasePropagator_neg_apply (airySymbol β) t f
  norm_map' f := norm_airyPropagator_apply β t f

variable {F}

/-- Applying `PaperLib.Airy.airyPropagatorEquiv F β t` evaluates
`PaperLib.Airy.airyPropagator F β t`. -/
@[simp]
theorem airyPropagatorEquiv_apply (β t : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    airyPropagatorEquiv F β t f = airyPropagator F β t f := by
  rfl

/-- The inverse of `PaperLib.Airy.airyPropagatorEquiv F β t` is
`PaperLib.Airy.airyPropagatorEquiv F β (-t)`. -/
@[simp]
theorem airyPropagatorEquiv_symm (β t : ℝ) :
    (airyPropagatorEquiv F β t).symm = airyPropagatorEquiv F β (-t) := by
  ext f
  rfl

/-- The Bessel potential operator `TemperedDistribution.besselPotential ℝ F s` intertwines the Airy
propagator on tempered distributions represented by `L²(ℝ, F)` functions: if
`besselPotential ℝ F s f = g` in `𝓢'(ℝ, F)` for `f, g ∈ L²(ℝ, F)`, then
`besselPotential ℝ F s (U_β(t) f) = U_β(t) g`. -/
theorem besselPotential_toTemperedDistribution_airyPropagator_eq_of_eq (β t s : ℝ)
    {f g : Lp F 2 (volume : Measure ℝ)}
    (hfg : TemperedDistribution.besselPotential ℝ F s (Lp.toTemperedDistribution f) =
      Lp.toTemperedDistribution g) :
    TemperedDistribution.besselPotential ℝ F s
        (Lp.toTemperedDistribution (airyPropagator F β t f)) =
      Lp.toTemperedDistribution (airyPropagator F β t g) := by
  have hw : Function.HasTemperateGrowth
      (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (s / 2))
  have hloc : LocallyIntegrable
      (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • (𝓕 f : Lp F 2 volume) ξ) volume := by
    have hcont : Continuous fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((by fun_prop : Continuous fun ξ : ℝ ↦ 1 + ‖ξ‖ ^ 2).rpow_const
          fun _ ↦ Or.inl (by positivity))
    exact ((Lp.memLp (𝓕 f)).locallyIntegrable (by norm_num)).continuous_smul hcont
  have hfg_fourier : (𝓕 g : Lp F 2 volume) =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • (𝓕 f : Lp F 2 volume) ξ := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 g) hloc fun ψ ↦ ?_
    rw [← Lp.fourier_toTemperedDistribution_eq g, ← hfg,
      TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      Lp.fourier_toTemperedDistribution_eq f, Lp.smulLeftCLM_toTemperedDistribution_apply hw]
  have hfourier_eq :
      𝓕 (TemperedDistribution.besselPotential ℝ F s
          (Lp.toTemperedDistribution (airyPropagator F β t f))) =
        𝓕 (Lp.toTemperedDistribution (airyPropagator F β t g)) := by
    ext φ
    rw [TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      Lp.fourier_toTemperedDistribution_eq, Lp.smulLeftCLM_toTemperedDistribution_apply hw,
      Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourier_airyPropagator β t f, coeFn_fourier_airyPropagator β t g,
      hfg_fourier] with ξ hf_ev hg_ev hfg_ev
    rw [hf_ev, hg_ev, hfg_ev, smul_smul, smul_comm (phaseSymbol (airySymbol β) t ξ)]
    simp only [smul_smul, mul_assoc]
  calc
    TemperedDistribution.besselPotential ℝ F s
        (Lp.toTemperedDistribution (airyPropagator F β t f))
      = 𝓕⁻ (𝓕 (TemperedDistribution.besselPotential ℝ F s
          (Lp.toTemperedDistribution (airyPropagator F β t f)))) :=
        (FourierTransform.fourierInv_fourier_eq _).symm
    _ = 𝓕⁻ (𝓕 (Lp.toTemperedDistribution (airyPropagator F β t g))) := by
        rw [hfourier_eq]
    _ = Lp.toTemperedDistribution (airyPropagator F β t g) :=
        FourierTransform.fourierInv_fourier_eq _

/-- The Airy propagator `U_β(t)` preserves Mathlib's Sobolev regularity
`TemperedDistribution.MemSobolev s 2` on `L²(ℝ, F)` for all `β, t, s : ℝ`. -/
theorem memSobolev_toTemperedDistribution_airyPropagator_iff (β t s : ℝ)
    (f : Lp F 2 (volume : Measure ℝ)) :
    TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution (airyPropagator F β t f)) ↔
      TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution f) := by
  have hfwd : ∀ (t₀ : ℝ) (u : Lp F 2 (volume : Measure ℝ)),
      TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution u) →
      TemperedDistribution.MemSobolev s 2
        (Lp.toTemperedDistribution (airyPropagator F β t₀ u)) := by
    rintro t₀ u ⟨g, hg⟩
    exact ⟨airyPropagator F β t₀ g,
      besselPotential_toTemperedDistribution_airyPropagator_eq_of_eq β t₀ s hg⟩
  refine ⟨fun h ↦ ?_, hfwd t f⟩
  have hback := hfwd (-t) (airyPropagator F β t f) h
  rwa [airyPropagator_def, airyPropagator_def,
    phasePropagator_neg_apply_phasePropagator_apply] at hback

variable (F) in
/-- The **unitary Airy propagator on Bessel potential space** `H^{s}(ℝ, F)`, obtained by
conjugating `PaperLib.Airy.airyPropagatorEquiv F β t` by the canonical linear isometry
equivalence `BesselPotentialSpace.toLpₗᵢ ℝ F s 2 : H^{s}(ℝ, F) ≃ₗᵢ[ℂ] L²(ℝ, F)`. -/
def airyPropagatorBessel (s β t : ℝ) :
    BesselPotentialSpace ℝ F s 2 ≃ₗᵢ[ℂ] BesselPotentialSpace ℝ F s 2 :=
  (BesselPotentialSpace.toLpₗᵢ ℝ F s 2).trans
    ((airyPropagatorEquiv F β t).trans (BesselPotentialSpace.toLpₗᵢ ℝ F s 2).symm)

/-- Definitional unfolding of `PaperLib.Airy.airyPropagatorBessel` via conjugation of
`PaperLib.Airy.airyPropagatorEquiv` by `BesselPotentialSpace.toLpₗᵢ`. -/
theorem airyPropagatorBessel_def (s β t : ℝ) :
    airyPropagatorBessel F s β t =
      (BesselPotentialSpace.toLpₗᵢ ℝ F s 2).trans
        ((airyPropagatorEquiv F β t).trans (BesselPotentialSpace.toLpₗᵢ ℝ F s 2).symm) := by
  rfl

/-- Extracting the underlying `L²(ℝ, F)` Bessel potential `(1 - (2π)⁻² ∂_x²)^{s/2} u` intertwines
`PaperLib.Airy.airyPropagatorBessel F s β t` with `PaperLib.Airy.airyPropagator F β t`. -/
@[simp]
theorem toLp_airyPropagatorBessel {s : ℝ} (β t : ℝ) (u : BesselPotentialSpace ℝ F s 2) :
    (airyPropagatorBessel F s β t u).toLp = airyPropagator F β t u.toLp := by
  rw [airyPropagatorBessel, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    ← BesselPotentialSpace.toLpₗᵢ_apply,
    (BesselPotentialSpace.toLpₗᵢ ℝ F s 2).apply_symm_apply,
    airyPropagatorEquiv_apply, BesselPotentialSpace.toLpₗᵢ_apply]

/-- Action of `PaperLib.Airy.airyPropagatorBessel F s β t` on the underlying tempered distribution
in `𝓢'(ℝ, F)`. -/
theorem toDistr_airyPropagatorBessel {s : ℝ} (β t : ℝ) (u : BesselPotentialSpace ℝ F s 2) :
    (airyPropagatorBessel F s β t u).toDistr =
      TemperedDistribution.besselPotential ℝ F (-s)
        (Lp.toTemperedDistribution (airyPropagator F β t u.toLp)) := by
  rw [airyPropagatorBessel, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    BesselPotentialSpace.toLpₗᵢ_symm_apply, airyPropagatorEquiv_apply,
    BesselPotentialSpace.toLpₗᵢ_apply]

/-- **Unitary `H^{s}(ℝ, F)` norm conservation** for `PaperLib.Airy.airyPropagatorBessel`. -/
theorem norm_airyPropagatorBessel_apply {s : ℝ} (β t : ℝ) (u : BesselPotentialSpace ℝ F s 2) :
    ‖airyPropagatorBessel F s β t u‖ = ‖u‖ :=
  (airyPropagatorBessel F s β t).norm_map u

/-- **Unitary `H^{s}(ℝ, F)` inner-product preservation** for
`PaperLib.Airy.airyPropagatorBessel`. -/
theorem inner_airyPropagatorBessel_apply {s : ℝ} (β t : ℝ)
    (u v : BesselPotentialSpace ℝ F s 2) :
    ⟪airyPropagatorBessel F s β t u, airyPropagatorBessel F s β t v⟫ = ⟪u, v⟫ := by
  change ⟪(airyPropagatorBessel F s β t u).toLp, (airyPropagatorBessel F s β t v).toLp⟫ =
    ⟪u.toLp, v.toLp⟫
  rw [toLp_airyPropagatorBessel, toLp_airyPropagatorBessel, inner_airyPropagator_apply]

/-- At initial time `t = 0`, `PaperLib.Airy.airyPropagatorBessel F s β 0` is the identity on
`H^{s}(ℝ, F)`. -/
@[simp]
theorem airyPropagatorBessel_zero (s β : ℝ) :
    airyPropagatorBessel F s β 0 =
      LinearIsometryEquiv.refl ℂ (BesselPotentialSpace ℝ F s 2) := by
  apply LinearIsometryEquiv.ext
  intro u
  apply BesselPotentialSpace.injective_toLp ℝ F s 2
  simp

/-- **One-parameter group law** for `PaperLib.Airy.airyPropagatorBessel` on `H^{s}(ℝ, F)`. -/
theorem airyPropagatorBessel_add (s β t₁ t₂ : ℝ) :
    airyPropagatorBessel F s β (t₁ + t₂) =
      (airyPropagatorBessel F s β t₂).trans (airyPropagatorBessel F s β t₁) := by
  apply LinearIsometryEquiv.ext
  intro u
  apply BesselPotentialSpace.injective_toLp ℝ F s 2
  simp [airyPropagator_add_apply]

/-- Pointwise evaluation form of the group law for `PaperLib.Airy.airyPropagatorBessel`. -/
theorem airyPropagatorBessel_add_apply {s : ℝ} (β t₁ t₂ : ℝ)
    (u : BesselPotentialSpace ℝ F s 2) :
    airyPropagatorBessel F s β (t₁ + t₂) u =
      airyPropagatorBessel F s β t₁ (airyPropagatorBessel F s β t₂ u) := by
  rw [airyPropagatorBessel_add, LinearIsometryEquiv.trans_apply]

/-- At zero dispersion `β = 0`, `PaperLib.Airy.airyPropagatorBessel F s 0 t` is the identity on
`H^{s}(ℝ, F)`. -/
@[simp]
theorem airyPropagatorBessel_zero_disp (s t : ℝ) :
    airyPropagatorBessel F s 0 t =
      LinearIsometryEquiv.refl ℂ (BesselPotentialSpace ℝ F s 2) := by
  apply LinearIsometryEquiv.ext
  intro u
  apply BesselPotentialSpace.injective_toLp ℝ F s 2
  simp

/-- Rescaling the dispersion coefficient `β` by `c : ℝ` rescales evolution time `t` by `c` on
`H^{s}(ℝ, F)`: `U_{cβ}(t) = U_β(ct)`. -/
theorem airyPropagatorBessel_mul_disp_eq_mul_time (s c β t : ℝ) :
    airyPropagatorBessel F s (c * β) t = airyPropagatorBessel F s β (c * t) := by
  apply LinearIsometryEquiv.ext
  intro u
  apply BesselPotentialSpace.injective_toLp ℝ F s 2
  simp [airyPropagator_mul_disp_eq_mul_time]

/-- Time reversal on `H^{s}(ℝ, F)` reverses the sign of the dispersion coefficient `β`. -/
theorem airyPropagatorBessel_neg_time (s β t : ℝ) :
    airyPropagatorBessel F s β (-t) = airyPropagatorBessel F s (-β) t := by
  apply LinearIsometryEquiv.ext
  intro u
  apply BesselPotentialSpace.injective_toLp ℝ F s 2
  simp [airyPropagator_neg_time]

/-- The inverse isometry of `PaperLib.Airy.airyPropagatorBessel F s β t` is
`PaperLib.Airy.airyPropagatorBessel F s β (-t)`. -/
@[simp]
theorem airyPropagatorBessel_symm (s β t : ℝ) :
    (airyPropagatorBessel F s β t).symm = airyPropagatorBessel F s β (-t) := by
  apply LinearIsometryEquiv.ext
  intro u
  rw [LinearIsometryEquiv.symm_apply_eq]
  apply BesselPotentialSpace.injective_toLp ℝ F s 2
  rw [toLp_airyPropagatorBessel, toLp_airyPropagatorBessel, airyPropagator_def,
    airyPropagator_def]
  exact (phasePropagator_apply_phasePropagator_neg_apply (airySymbol β) t u.toLp).symm

/-- **Compatibility of the `H^{s}(ℝ, F)` and `L²(ℝ, F)` Airy propagators**: for any
`f ∈ L²(ℝ, F)` with `hf : TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution f)`,
applying `PaperLib.Airy.airyPropagatorBessel F s β t` to `hf.toBesselPotentialSpace` coincides in
`BesselPotentialSpace ℝ F s 2` with the Sobolev element associated to
`PaperLib.Airy.airyPropagator F β t f`. -/
theorem airyPropagatorBessel_toBesselPotentialSpace (β t : ℝ) {s : ℝ}
    {f : Lp F 2 (volume : Measure ℝ)}
    (hf : TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution f)) :
    airyPropagatorBessel F s β t hf.toBesselPotentialSpace =
      ((memSobolev_toTemperedDistribution_airyPropagator_iff β t s f).2
        hf).toBesselPotentialSpace := by
  have hbessel :
      TemperedDistribution.besselPotential ℝ F s (Lp.toTemperedDistribution f) =
        Lp.toTemperedDistribution hf.toBesselPotentialSpace.toLp := by
    have h := hf.toBesselPotentialSpace.bessel_toDistr_eq_toLp
    rwa [TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr] at h
  have hcomm := besselPotential_toTemperedDistribution_airyPropagator_eq_of_eq β t s hbessel
  apply BesselPotentialSpace.ext
  rw [toDistr_airyPropagatorBessel, ← hcomm,
    TemperedDistribution.besselPotential_besselPotential_apply, add_neg_cancel,
    TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply]
  exact (TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr _).symm

/-- **Conservation of the canonical `BesselPotentialSpace` norm along `L²` Airy trajectories**:
whenever `hf : TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution f)`, the `H^{s}(ℝ, F)`
norm of `PaperLib.Airy.airyPropagator F β t f` equals `‖hf.toBesselPotentialSpace‖`. -/
theorem norm_toBesselPotentialSpace_airyPropagator (β t : ℝ) {s : ℝ}
    {f : Lp F 2 (volume : Measure ℝ)}
    (hf : TemperedDistribution.MemSobolev s 2 (Lp.toTemperedDistribution f)) :
    ‖((memSobolev_toTemperedDistribution_airyPropagator_iff β t s f).2
        hf).toBesselPotentialSpace‖ =
      ‖hf.toBesselPotentialSpace‖ := by
  rw [← airyPropagatorBessel_toBesselPotentialSpace β t hf, norm_airyPropagatorBessel_apply]

end BesselPotentialSpaceBridge

end PaperLib.Airy
