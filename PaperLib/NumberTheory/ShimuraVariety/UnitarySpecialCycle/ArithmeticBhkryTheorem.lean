module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArakelovJetHeight
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BhkryHeightIdentity
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsSingularLift

/-!
# Unified Arithmetic BHKRY Height Identity and Prime-Power Jet-Height Synthesis

This module synthesizes the Arakelov intersection pairing, CM zero-cycle pairings, Colmez /
Yuan–Zhang / Chowla–Selberg constant-term Faltings heights, Borcherds singular theta lifts,
Kudla–Rapoport local derivative formulas, and double Möbius deconvolution into a unified
arithmetic Bruinier–Howard–Kudla–Rapoport–Yang (BHKRY) framework for codimension-`1` special
divisors on unitary Shimura varieties.

## Main Definitions and Results

### Section 1: Arithmetic Special-Divisor–CM Generating Series and Borcherds Lifts
- `cmHolGenSeries`, `cmArithGenSeries`, `cmBorcherdsLift`: complex `1`-periodic holomorphic and
  non-holomorphic arithmetic special-divisor generating series paired against a CM zero-cycle `Y`
  (retaining the full `m = 0` Hodge-bundle / Colmez Faltings-height constant term
  `cmCycleArithPairing P Z Y 0`), together with the associated Borcherds constant-term pairing.
- `cmHolGenSeries_eq_tsum`, `cmArithGenSeries_eq_add`, `cmHolGenSeries_add_right`,
  `cmHolGenSeries_principal_invariance`, `cmArithGenSeries_principal_invariance`,
  `cmBorcherdsLift_principal_invariance`: exact `tsum` expansion, holomorphic/Green splitting,
  CM-cycle additivity, and Artin–Whaples product-formula principal-divisor invariance.
- `cmHolGenSeries_analytic_and_colmez_limit`, `cmArithGenSeries_decomposition_and_fourier`:
  analytic holomorphicity, `q`-expansion matching, horizontal Fourier mode extraction, `i∞`
  convergence to the global Colmez Faltings height `α · colmezFaltingsHeight A Φ L`, and strict
  non-holomorphicity (`¬ MDiff`) whenever an archimedean Green mode is nonzero.
- `cmBorcherdsLift_colmez_and_avg_decomp`, `cmBorcherdsLift_imagQuad_chowlaSelberg`: exact
  decomposition, exponential remainder bound, and `y → ∞` limit of the Borcherds lift against a
  single CM cycle, an averaged `2^g`-orbit of CM cycles (Yuan–Zhang / AGHMP), and an imaginary
  quadratic Chowla–Selberg period `-α * Real.log (2π Ω_K)`.

### Section 2: Unified Prime-Power Jet-Height Synthesis
- `primitiveCMArithHeight`, `primitiveCMJetHeight`: double Möbius deconvolution of
  `convolvedCMArithPairing` for an arbitrary `ArakelovPairing D G` and CM zero-cycle `Y`, with
  `primitiveCMArithHeight_zero`, `primitiveCMArithHeight_eq_fin_add_arch`,
  `primitiveCMArithHeight_add_right`, and `primitiveCMArithHeight_add_principal`.
- `primitiveCMJetHeight_nonPrimePow_envelope_and_tendsto`: vanishing of the finite part on every
  non-prime-power `m ≥ 1`, explicit divisor-summed `O(e^{-4π (m/d) y} / y)` envelope, and
  `y → ∞` convergence to `0`.
- `primitiveCMJetHeight_prime_whittaker_synthesis`: exact prime `Λ(p)` + archimedean Whittaker
  splitting at every prime `p`, with inert (`(p + 2) Λ(p) = -∂_s|_{s=0} α_p(p; s)`) and split
  (`2 Λ(p)`) specializations and exponential convergence.
- `primitiveCMJetHeight_prime_pow_jet_corollary`: unified prime-power jet-height corollary at
  every `p ^ (r + 2)`, linking primitive prime-power Arakelov heights to local Siegel–Eisenstein
  and split logarithmic-derivative jumps, archimedean Whittaker jumps, exponential decay, and the
  global Colmez Faltings-height constant term.
- `iteratedDeriv_succ_primitiveCMJetHeight_prime_and_pow`: exact `(n + 1)`-th `y`-jet derivatives
  at both primes `p` and higher prime powers `p ^ (r + 2)` with uniform factorial exponential jet
  bounds.

### Section 3: Faltings–Hriljac Vertical Corrections and `U(d, 1)` CM-Green Bridge
- `fiberedCMJetHeight_ortho_and_faltings_synthesis`: on a `FiberedArakelovSurface`, combines
  orthogonalized CM heights, vertical fibral invariance, Zariski negative-semidefinite dominance,
  quadratic Faltings-height scaling, and `y`-jet derivative invariance under fibral shifts.
- `unitaryBall_cmAvg_kudlaGreen_borcherds_eval`: bridges `U(d, 1)`-invariant CM-averaged Kudla
  and Bruinier harmonic Green functions on the complex `d`-ball with `cmBorcherdsLift` and
  `cmCycleArithPairing`.

### Section 4: Closed `0`-Binder Non-Vacuity Realizations
- `arithmetic_bhkry_imagQuad_prime_pow_realization`: closed `ℚ(i)` (`Δ = -4`) Chowla–Selberg
  realization at `p = 3` (`p^2 = 9`), composite `m = 6`, and `f = δ_0 + δ_{-9}`.
- `arithmetic_bhkry_biquadratic_avg_colmez_realization`: closed genus-`2` `ℚ(√-3, √-4)` averaged
  Colmez realization with split prime-power `p^2 = 4` (`Λ(4) = log 2`).
-/

public noncomputable section

open scoped UpperHalfPlane ArithmeticFunction ArithmeticFunction.Moebius Manifold Real Topology
open Complex Filter Topology Matrix UpperHalfPlane

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArithmeticBhkryTheorem

open PaperLib.LocalWhittakerInversion
open PaperLib.CycleHeightDeconvolution
open PaperLib.SpecialDivisorGreen
open PaperLib.BorcherdsSingularLift
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity
open PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.KudlaRapoportDiff
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArakelovJetHeight
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMCycleIntersection
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BhkryHeightIdentity

/-! ### Section 1: Arithmetic Special-Divisor–CM Generating Series and Borcherds Lifts -/

section CMGeneratingSeriesAndBorcherds

variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]

/-- Holomorphic `1`-periodic `q`-expansion generating series associated to an Arakelov special
divisor family `Z` paired against a CM zero-cycle `Y`, with constant term `⟨Z(0), Y⟩_Ar` (the
Hodge-bundle / Faltings-height term) and positive Fourier coefficients `⟨Z(m), Y⟩_fin` (`m ≥ 1`).
-/
@[expose]
def cmHolGenSeries (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (τ : ℍ) : ℂ :=
  qSeriesHol
    (fun m ↦ if m = 0 then (cmCycleArithPairing P Z Y 0 : ℂ) else (cmCycleFinPairing P Z Y m : ℂ))
    τ

/-- Full non-holomorphic arithmetic special-divisor generating series paired against a CM
zero-cycle `Y`: `Φ̂(Z, Y; τ) = cmHolGenSeries P Z Y τ + kudlaGreenFourierSeries archCoeff τ`. -/
@[expose]
def cmArithGenSeries (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (archCoeff : ℕ → ℝ) (τ : ℍ) : ℂ :=
  cmHolGenSeries P Z Y τ + kudlaGreenFourierSeries (fun m ↦ (archCoeff m : ℂ)) τ

/-- Borcherds constant-term singular theta lift pairing a weakly holomorphic Fourier input
`f : ℤ →₀ ℝ` against the arithmetic CM intersection generating series
`(⟨Z(0), Y⟩_Ar, ⟨Z(m), Y⟩_fin + archCoeff m y)`. -/
@[expose]
def cmBorcherdsLift (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (f : ℤ →₀ ℝ) (archCoeff : ℕ → ℝ → ℝ) (y : ℝ) : ℝ :=
  borcherdsConstTerm f
    (arithGenSeries (cmCycleArithPairing P Z Y 0) (cmCycleFinPairing P Z Y) archCoeff y)

private lemma cmCycleFinPairing_val (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (m : ℕ) :
    cmCycleFinPairing P Z Y m = P.finPair (Z m).finDiv Y.finDiv := rfl

private lemma cmCycleArchPairing_val (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (m : ℕ) :
    cmCycleArchPairing P Z Y m = P.archPair (Z m).archGreen Y.archGreen := rfl

private lemma borcherdsKRArithLift_val (f : ℤ →₀ ℝ) (localMult : ℕ → ℕ → ℝ)
    (archGreenCoeff : ℕ → ℝ) (c₀ y : ℝ) :
    borcherdsKRArithLift f localMult archGreenCoeff c₀ y =
      borcherdsConstTerm f
        (arithGenSeries c₀ (krFiniteDegree localMult)
          (fun m t ↦ archGreenCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y) := rfl

private lemma qSeriesHol_val (a : ℕ → ℂ) (τ : ℍ) :
    qSeriesHol a τ = ∑' m : ℕ, a m * Function.Periodic.qParam 1 τ ^ m := rfl

private lemma isBigO_poly_cm {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    a =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ r)) :=
  Asymptotics.isBigO_iff.mpr ⟨max C 0, eventually_atTop.mpr ⟨1, fun m hm ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (ha m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩⟩

private lemma hasSum_qSeriesHol_cm {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ a m • Function.Periodic.qParam 1 τ ^ m) (qSeriesHol a τ) := by
  rw [qSeriesHol_val]
  exact (((summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp 0 r one_pos
    (isBigO_poly_cm ha)).summable τ.2).congr fun m ↦ by
      simp [iteratedDerivWithin_zero, Function.Periodic.qParam, smul_eq_mul]).hasSum

private lemma periodic_qSeriesHol_cm (a : ℕ → ℂ) :
    Function.Periodic (qSeriesHol a ∘ UpperHalfPlane.ofComplex) 1 := fun z ↦ by
  change qSeriesHol a (ofComplex (z + 1)) = qSeriesHol a (ofComplex z)
  by_cases hz : 0 < z.im
  · simp only [qSeriesHol_val, ofComplex_apply_of_im_pos hz,
      ofComplex_apply_of_im_pos (show 0 < (z + 1).im by simpa using hz)]
    exact tsum_congr fun m ↦ by
      rw [show Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z by
        simp [Function.Periodic.qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]]
  · rw [ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (show (z + 1).im ≤ 0 by simpa using not_lt.mp hz)]

private lemma mdiff_qSeriesHol_cm {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) : MDiff (qSeriesHol a) := by
  rw [mdifferentiable_iff]
  refine ((summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp 0 r one_pos
    (isBigO_poly_cm ha)).differentiableOn isOpen_upperHalfPlaneSet fun m _ _ ↦ by
      rw [show (a m • iteratedDerivWithin 0 (fun s ↦
        Complex.exp (2 * Real.pi * Complex.I * s / (1 : ℝ)) ^ m) upperHalfPlaneSet) =
        fun w : ℂ ↦ a m * Complex.exp (2 * Real.pi * Complex.I * w) ^ m from
        funext fun w ↦ by simp [iteratedDerivWithin_zero, smul_eq_mul]]
      fun_prop).congr fun z hz ↦ ?_
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, qSeriesHol_val]
  exact tsum_congr fun m ↦ by simp [iteratedDerivWithin_zero, Function.Periodic.qParam, smul_eq_mul]

private lemma qExpansion_coeff_qSeriesHol_cm {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (qSeriesHol a)).coeff m = a m := by
  have hbdd := isBoundedAtImInfty_of_hasSum_qExpansion one_pos (hasSum_qSeriesHol_cm ha)
  have han := analyticAt_cuspFunction_zero one_pos (periodic_qSeriesHol_cm a)
    (mdiff_qSeriesHol_cm ha) hbdd
  have h1 := (hasFPowerSeriesOnBall_cuspFunction one_pos han
    (hasSum_qSeriesHol_cm ha)).hasFPowerSeriesAt
  have h2 := (hasFPowerSeriesOnBall_cuspFunction one_pos han
    (hasSum_qExpansion one_pos (periodic_qSeriesHol_cm a)
      (mdiff_qSeriesHol_cm ha) hbdd)).hasFPowerSeriesAt
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p ↦ FormalMultilinearSeries.coeff p m) (h2.eq_formalMultilinearSeries h1)

/-- Explicit `tsum` expansion of `cmHolGenSeries P Z Y τ`. -/
theorem cmHolGenSeries_eq_tsum (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (τ : ℍ) :
    cmHolGenSeries P Z Y τ =
      ∑' m : ℕ,
        (if m = 0 then (cmCycleArithPairing P Z Y 0 : ℂ) else (cmCycleFinPairing P Z Y m : ℂ)) *
          Function.Periodic.qParam 1 τ ^ m :=
  rfl

/-- Exact additive decomposition of `cmArithGenSeries` into its holomorphic `q`-series and
archimedean Kudla Green Fourier series. -/
theorem cmArithGenSeries_eq_add (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (archCoeff : ℕ → ℝ) (τ : ℍ) :
    cmArithGenSeries P Z Y archCoeff τ =
      cmHolGenSeries P Z Y τ + kudlaGreenFourierSeries (fun m ↦ (archCoeff m : ℂ)) τ :=
  rfl

private lemma cm_real_poly_to_complex {b : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (hb : ∀ m ≥ 1, |b m| ≤ C * (m : ℝ) ^ r) :
    ∀ m ≥ 1, ‖(b m : ℂ)‖ ≤ C * (m : ℝ) ^ r := fun m hm ↦ by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hb m hm

/-- Additivity of `cmHolGenSeries` in the CM zero-cycle `Y` under polynomial growth bounds on
the finite intersection degrees. -/
theorem cmHolGenSeries_add_right (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y₁ Y₂ : ArithmeticDivisor D G) {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (h1 : ∀ m ≥ 1, |cmCycleFinPairing P Z Y₁ m| ≤ C₁ * (m : ℝ) ^ r₁)
    (h2 : ∀ m ≥ 1, |cmCycleFinPairing P Z Y₂ m| ≤ C₂ * (m : ℝ) ^ r₂) (τ : ℍ) :
    cmHolGenSeries P Z (Y₁ + Y₂) τ = cmHolGenSeries P Z Y₁ τ + cmHolGenSeries P Z Y₂ τ := by
  have hs1 : Summable fun m : ℕ ↦
      (if m = 0 then (cmCycleArithPairing P Z Y₁ 0 : ℂ) else (cmCycleFinPairing P Z Y₁ m : ℂ)) *
        Function.Periodic.qParam 1 τ ^ m :=
    (hasSum_qSeriesHol_cm (fun m hm ↦ by
      simp only [Nat.ne_of_gt hm, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      exact h1 m hm) τ).summable
  have hs2 : Summable fun m : ℕ ↦
      (if m = 0 then (cmCycleArithPairing P Z Y₂ 0 : ℂ) else (cmCycleFinPairing P Z Y₂ m : ℂ)) *
        Function.Periodic.qParam 1 τ ^ m :=
    (hasSum_qSeriesHol_cm (fun m hm ↦ by
      simp only [Nat.ne_of_gt hm, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      exact h2 m hm) τ).summable
  rw [cmHolGenSeries_eq_tsum, cmHolGenSeries_eq_tsum, cmHolGenSeries_eq_tsum, ← hs1.tsum_add hs2]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, cmCycleArithPairing_add_right, Complex.ofReal_add, add_mul]
  · simp only [hm, ↓reduceIte, cmCycleFinPairing_val, ArithmeticDivisor.add_finDiv, map_add,
      Complex.ofReal_add, add_mul]

/-- **Product-Formula Principal-Divisor Invariance of `cmHolGenSeries`**:
shifting the divisor family by a principal arithmetic divisor satisfying the Artin–Whaples product
formula (with vanishing finite pairing against `Y`) leaves `cmHolGenSeries` unchanged. -/
theorem cmHolGenSeries_principal_invariance {V_fin V_arch : Type*} (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (Y prinD : ArithmeticDivisor D G)
    (S_fin : Finset V_fin) (S_arch : Finset V_arch) (absFin : V_fin → ℝ) (absArch : V_arch → ℝ)
    (hpos_fin : ∀ v ∈ S_fin, 0 < absFin v) (hpos_arch : ∀ v ∈ S_arch, 0 < absArch v)
    (hfin : P.finPair prinD.finDiv Y.finDiv = ∑ v ∈ S_fin, -Real.log (absFin v))
    (harch : P.archPair prinD.archGreen Y.archGreen = ∑ v ∈ S_arch, -Real.log (absArch v))
    (hprod : (∏ v ∈ S_fin, absFin v) * (∏ v ∈ S_arch, absArch v) = 1)
    (hfin_zero : P.finPair prinD.finDiv Y.finDiv = 0) (τ : ℍ) :
    cmHolGenSeries P (fun n ↦ Z n + prinD) Y τ = cmHolGenSeries P Z Y τ := by
  rw [cmHolGenSeries_eq_tsum, cmHolGenSeries_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte]
    rw [cmCycleArithPairing_add_principal P Z Y prinD 0 S_fin S_arch absFin absArch
      hpos_fin hpos_arch hfin harch hprod]
  · simp only [hm, ↓reduceIte, cmCycleFinPairing_val, ArithmeticDivisor.add_finDiv, map_add,
      AddMonoidHom.add_apply, hfin_zero, add_zero]

/-- Product-formula principal-divisor invariance of `cmArithGenSeries`. -/
theorem cmArithGenSeries_principal_invariance {V_fin V_arch : Type*} (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (Y prinD : ArithmeticDivisor D G) (archCoeff : ℕ → ℝ)
    (S_fin : Finset V_fin) (S_arch : Finset V_arch) (absFin : V_fin → ℝ) (absArch : V_arch → ℝ)
    (hpos_fin : ∀ v ∈ S_fin, 0 < absFin v) (hpos_arch : ∀ v ∈ S_arch, 0 < absArch v)
    (hfin : P.finPair prinD.finDiv Y.finDiv = ∑ v ∈ S_fin, -Real.log (absFin v))
    (harch : P.archPair prinD.archGreen Y.archGreen = ∑ v ∈ S_arch, -Real.log (absArch v))
    (hprod : (∏ v ∈ S_fin, absFin v) * (∏ v ∈ S_arch, absArch v) = 1)
    (hfin_zero : P.finPair prinD.finDiv Y.finDiv = 0) (τ : ℍ) :
    cmArithGenSeries P (fun n ↦ Z n + prinD) Y archCoeff τ =
      cmArithGenSeries P Z Y archCoeff τ := by
  rw [cmArithGenSeries_eq_add, cmArithGenSeries_eq_add,
    cmHolGenSeries_principal_invariance P Z Y prinD S_fin S_arch absFin absArch hpos_fin
      hpos_arch hfin harch hprod hfin_zero τ]

/-- Product-formula principal-divisor invariance of `cmBorcherdsLift` when `prinD` has vanishing
finite intersection against `Y`. -/
theorem cmBorcherdsLift_principal_invariance {V_fin V_arch : Type*} (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (Y prinD : ArithmeticDivisor D G) (f : ℤ →₀ ℝ)
    (archCoeff : ℕ → ℝ → ℝ) (y : ℝ)
    (S_fin : Finset V_fin) (S_arch : Finset V_arch) (absFin : V_fin → ℝ) (absArch : V_arch → ℝ)
    (hpos_fin : ∀ v ∈ S_fin, 0 < absFin v) (hpos_arch : ∀ v ∈ S_arch, 0 < absArch v)
    (hfin : P.finPair prinD.finDiv Y.finDiv = ∑ v ∈ S_fin, -Real.log (absFin v))
    (harch : P.archPair prinD.archGreen Y.archGreen = ∑ v ∈ S_arch, -Real.log (absArch v))
    (hprod : (∏ v ∈ S_fin, absFin v) * (∏ v ∈ S_arch, absArch v) = 1)
    (hfin_zero : P.finPair prinD.finDiv Y.finDiv = 0) :
    cmBorcherdsLift P (fun n ↦ Z n + prinD) Y f archCoeff y =
      cmBorcherdsLift P Z Y f archCoeff y := by
  have h0 := cmCycleArithPairing_add_principal P Z Y prinD 0 S_fin S_arch absFin absArch
    hpos_fin hpos_arch hfin harch hprod
  have hfin_eq : cmCycleFinPairing P (fun n ↦ Z n + prinD) Y = cmCycleFinPairing P Z Y := by
    ext m
    simp only [cmCycleFinPairing_val, ArithmeticDivisor.add_finDiv, map_add, AddMonoidHom.add_apply,
      hfin_zero, add_zero]
  unfold cmBorcherdsLift
  rw [h0, hfin_eq]

/-- **Holomorphic CM Generating Series Analytic Package with Colmez Constant-Term Limit**:
under polynomial growth on `⟨Z(m), Y⟩_fin` and Colmez matching `⟨Z(0), Y⟩_Ar = α · h_Fal(A, Φ, L)`,
`cmHolGenSeries P Z Y` is `1`-periodic, holomorphic (`MDiff`), bounded at `i∞`, matches its
`q`-expansion coefficients at all `m : ℕ`, and converges as `im τ → ∞` to
`α · colmezFaltingsHeight A Φ L`. -/
theorem cmHolGenSeries_analytic_and_colmez_limit
    {H Ω ι : Type*} [Group H] [Fintype H] [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {S : CmInvolution Ω}
    (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    {C : ℝ} {r : ℕ} (hfin : ∀ m ≥ 1, |cmCycleFinPairing P Z Y m| ≤ C * (m : ℝ) ^ r)
    (α : ℝ) (A : GaloisCmAction H S) (Φ : CmType S) (L : ArtinCharacterSpectrum H ι)
    (hcolmez : cmCycleArithPairing P Z Y 0 = α * colmezFaltingsHeight A Φ L) :
    Function.Periodic (cmHolGenSeries P Z Y ∘ UpperHalfPlane.ofComplex) 1 ∧
      MDiff (cmHolGenSeries P Z Y) ∧
      UpperHalfPlane.IsBoundedAtImInfty (cmHolGenSeries P Z Y) ∧
      (UpperHalfPlane.qExpansion 1 (cmHolGenSeries P Z Y)).coeff 0 =
        ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ) ∧
      (∀ m ≥ 1, (UpperHalfPlane.qExpansion 1 (cmHolGenSeries P Z Y)).coeff m =
        (cmCycleFinPairing P Z Y m : ℂ)) ∧
      Tendsto (cmHolGenSeries P Z Y) UpperHalfPlane.atImInfty
        (𝓝 ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ)) := by
  let a : ℕ → ℂ := fun m ↦
    if m = 0 then (cmCycleArithPairing P Z Y 0 : ℂ) else (cmCycleFinPairing P Z Y m : ℂ)
  have ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r := fun m hm ↦ by
    simp only [a, Nat.ne_of_gt hm, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    exact hfin m hm
  have hper : Function.Periodic (cmHolGenSeries P Z Y ∘ UpperHalfPlane.ofComplex) 1 :=
    periodic_qSeriesHol_cm a
  have hmd : MDiff (cmHolGenSeries P Z Y) := mdiff_qSeriesHol_cm ha
  have hbdd : UpperHalfPlane.IsBoundedAtImInfty (cmHolGenSeries P Z Y) :=
    isBoundedAtImInfty_of_hasSum_qExpansion one_pos (hasSum_qSeriesHol_cm ha)
  have hq : ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 (cmHolGenSeries P Z Y)).coeff m = a m :=
    qExpansion_coeff_qSeriesHol_cm ha
  have hq0 : (UpperHalfPlane.qExpansion 1 (cmHolGenSeries P Z Y)).coeff 0 =
      ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ) := by
    rw [hq 0]
    simp only [a, ↓reduceIte, hcolmez]
  have hqm : ∀ m ≥ 1, (UpperHalfPlane.qExpansion 1 (cmHolGenSeries P Z Y)).coeff m =
      (cmCycleFinPairing P Z Y m : ℂ) := fun m hm ↦ by
    rw [hq m]
    simp only [a, Nat.ne_of_gt hm, ↓reduceIte]
  have htend : Tendsto (cmHolGenSeries P Z Y) UpperHalfPlane.atImInfty
      (𝓝 ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ)) := by
    have ht : Tendsto (cmHolGenSeries P Z Y) UpperHalfPlane.atImInfty (𝓝 (a 0)) :=
      tendsto_atImInfty_of_hasSum_qExpansion one_pos (hasSum_qSeriesHol_cm ha)
    have ha0 : a 0 = ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ) := by
      simp only [a, ↓reduceIte, hcolmez]
    rwa [ha0] at ht
  exact ⟨hper, hmd, hbdd, hq0, hqm, htend⟩

/-- **Full Arithmetic CM Generating Series Decomposition, Colmez Limit, and Non-Holomorphicity**:
under polynomial bounds on `⟨Z(m), Y⟩_fin` and `archCoeff`, `cmArithGenSeries P Z Y archCoeff` is
continuous, `1`-periodic, converges at `i∞` to `α · colmezFaltingsHeight A Φ L`, satisfies exact
horizontal Fourier mode extraction converging at rate `O(e^{-2π m y} / y)` to `⟨Z(m), Y⟩_fin`,
and is strictly non-holomorphic (`¬ MDiff`) whenever any `archCoeff m ≠ 0`. -/
theorem cmArithGenSeries_decomposition_and_fourier
    {H Ω ι : Type*} [Group H] [Fintype H] [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {S : CmInvolution Ω}
    (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    (archCoeff : ℕ → ℝ) {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (hfin : ∀ m ≥ 1, |cmCycleFinPairing P Z Y m| ≤ C₁ * (m : ℝ) ^ r₁)
    (harch : ∀ m ≥ 1, |archCoeff m| ≤ C₂ * (m : ℝ) ^ r₂)
    (α : ℝ) (A : GaloisCmAction H S) (Φ : CmType S) (L : ArtinCharacterSpectrum H ι)
    (hcolmez : cmCycleArithPairing P Z Y 0 = α * colmezFaltingsHeight A Φ L) :
    Continuous (cmArithGenSeries P Z Y archCoeff) ∧
      Function.Periodic (cmArithGenSeries P Z Y archCoeff ∘ UpperHalfPlane.ofComplex) 1 ∧
      Tendsto (cmArithGenSeries P Z Y archCoeff) UpperHalfPlane.atImInfty
        (𝓝 ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ)) ∧
      (∀ m ≥ 1, ∀ y > 0,
        horizFourierCoeff 1 (cmArithGenSeries P Z Y archCoeff) m y =
          (cmCycleFinPairing P Z Y m : ℂ) +
            (archCoeff m : ℂ) * ((Real.exp (2 * Real.pi * (m : ℝ) * y) *
              expIntegralOne (4 * Real.pi * (m : ℝ) * y) : ℝ) : ℂ)) ∧
      (∀ m ≥ 1, Tendsto
        (fun y : ℝ ↦ horizFourierCoeff 1 (cmArithGenSeries P Z Y archCoeff) m y)
        atTop (𝓝 (cmCycleFinPairing P Z Y m : ℂ))) ∧
      ((∃ m ≥ 1, archCoeff m ≠ 0) → ¬ MDiff (cmArithGenSeries P Z Y archCoeff)) := by
  have hhol := cmHolGenSeries_analytic_and_colmez_limit P Z Y hfin α A Φ L hcolmez
  have harchC := cm_real_poly_to_complex harch
  have hcont : Continuous (cmArithGenSeries P Z Y archCoeff) :=
    hhol.2.1.continuous.add (continuous_kudlaGreenFourierSeries harchC)
  have hper : Function.Periodic (cmArithGenSeries P Z Y archCoeff ∘ UpperHalfPlane.ofComplex) 1 :=
    fun z ↦ congrArg₂ (· + ·) (hhol.1 z)
      (kudlaGreenFourierSeries_periodic (fun m ↦ (archCoeff m : ℂ)) z)
  have htend : Tendsto (cmArithGenSeries P Z Y archCoeff) UpperHalfPlane.atImInfty
      (𝓝 ((α * colmezFaltingsHeight A Φ L : ℝ) : ℂ)) := by
    have ht := tendsto_atImInfty_add_kudlaGreenFourierSeries hhol.1 hhol.2.1 hhol.2.2.1 harchC
    rwa [hhol.2.2.2.1] at ht
  have hfc : ∀ m ≥ 1, ∀ y > 0,
      horizFourierCoeff 1 (cmArithGenSeries P Z Y archCoeff) m y =
        (cmCycleFinPairing P Z Y m : ℂ) +
          (archCoeff m : ℂ) * ((Real.exp (2 * Real.pi * (m : ℝ) * y) *
            expIntegralOne (4 * Real.pi * (m : ℝ) * y) : ℝ) : ℂ) := fun m hm y hy ↦ by
    have h := horizFourierCoeff_add_kudlaGreenFourierSeries hhol.1 hhol.2.1 hhol.2.2.1 harchC hm hy
    rwa [hhol.2.2.2.2.1 m hm] at h
  have hfc_tend : ∀ m ≥ 1, Tendsto
      (fun y : ℝ ↦ horizFourierCoeff 1 (cmArithGenSeries P Z Y archCoeff) m y)
      atTop (𝓝 (cmCycleFinPairing P Z Y m : ℂ)) := fun m hm ↦ by
    have h := tendsto_horizFourierCoeff_add_kudlaGreenFourierSeries hhol.1 hhol.2.1 hhol.2.2.1
      harchC hm
    rwa [hhol.2.2.2.2.1 m hm] at h
  have hnot_md : (∃ m ≥ 1, archCoeff m ≠ 0) → ¬ MDiff (cmArithGenSeries P Z Y archCoeff) := by
    rintro ⟨m, hm, hne⟩
    exact not_mdiff_add_kudlaGreenFourierSeries hhol.2.1 harchC
      ⟨m, hm, Complex.ofReal_ne_zero.mpr hne⟩
  exact ⟨hcont, hper, htend, hfc, hfc_tend, hnot_md⟩

/-- **Unified Borcherds Singular Theta-Lift Colmez & Averaged-CM Decomposition**:
for any weakly holomorphic Fourier input `f : ℤ →₀ ℝ`:
1. Single CM cycle `(A, Φ, L)`: `cmBorcherdsLift` decomposes into the Colmez constant term
   `f(0) * (α * h_Fal(A, Φ, L))`, the finite intersection pairing
   `CT⟨polarPart f, ⟨Z, Y⟩_fin⟩`, and the exponentially decaying archimedean Kudla Green pairing,
   converging to `f(0) * (α * h_Fal(A, Φ, L)) + CT⟨polarPart f, ⟨Z, Y⟩_fin⟩` as `y → ∞`.
2. Averaged `2^g`-orbit `Y : CmType S → ArithmeticDivisor D G` (Yuan–Zhang / AGHMP): averaging
   `cmBorcherdsLift` over all `2^g` CM types isolates `f(0) * (α * avgColmezFaltingsHeight A L)`
   in the constant term. -/
theorem cmBorcherdsLift_colmez_and_avg_decomp
    {H Ω ι : Type*} [Group H] [Fintype H] [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {S : CmInvolution Ω}
    (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : CmType S → ArithmeticDivisor D G) (f : ℤ →₀ ℝ) (archCoeff : ℕ → ℝ)
    (α : ℝ) (A : GaloisCmAction H S) (L : ArtinCharacterSpectrum H ι)
    (hY : ∀ Φ : CmType S, cmCycleArithPairing P Z (Y Φ) 0 = α * colmezFaltingsHeight A Φ L) :
    (∀ (Φ : CmType S) (y : ℝ),
      cmBorcherdsLift P Z (Y Φ) f
          (fun m t ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y =
        f 0 * (α * colmezFaltingsHeight A Φ L) +
          borcherdsConstTerm (polarPart f) (natExt (cmCycleFinPairing P Z (Y Φ))) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y))) ∧
    (∀ (Φ : CmType S) {y : ℝ}, 0 < y →
      |cmBorcherdsLift P Z (Y Φ) f
            (fun m t ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y -
          (f 0 * (α * colmezFaltingsHeight A Φ L) +
            borcherdsConstTerm (polarPart f) (natExt (cmCycleFinPairing P Z (Y Φ))))| ≤
        ∑ n ∈ (polarPart f).support,
          |polarPart f n| * |archCoeff (-n).toNat| *
            Real.exp (-(4 * Real.pi * ((-n).toNat : ℝ) * y)) /
              (4 * Real.pi * ((-n).toNat : ℝ) * y)) ∧
    (∀ (Φ : CmType S),
      Tendsto (fun y : ℝ ↦
        cmBorcherdsLift P Z (Y Φ) f
          (fun m t ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y)
        atTop (𝓝 (f 0 * (α * colmezFaltingsHeight A Φ L) +
          borcherdsConstTerm (polarPart f) (natExt (cmCycleFinPairing P Z (Y Φ)))))) ∧
    (∀ y : ℝ,
      ((2 ^ S.genus : ℝ)⁻¹) *
          cmBorcherdsLift P Z (∑ Φ : CmType S, Y Φ) f
            (fun m t ↦ ((2 ^ S.genus : ℝ) * archCoeff m) *
              expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y =
        f 0 * (α * avgColmezFaltingsHeight A L) +
          ((2 ^ S.genus : ℝ)⁻¹) *
            borcherdsConstTerm (polarPart f)
              (natExt (cmCycleFinPairing P Z (∑ Φ : CmType S, Y Φ))) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y))) := by
  have hdecomp : ∀ (Φ : CmType S) (y : ℝ),
      cmBorcherdsLift P Z (Y Φ) f
          (fun m t ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y =
        f 0 * (α * colmezFaltingsHeight A Φ L) +
          borcherdsConstTerm (polarPart f) (natExt (cmCycleFinPairing P Z (Y Φ))) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y)) := by
    intro Φ y
    unfold cmBorcherdsLift
    rw [borcherdsConstTerm_arithGenSeries_decomp, hY Φ]
  have hbd : ∀ (Φ : CmType S) {y : ℝ}, 0 < y →
      |cmBorcherdsLift P Z (Y Φ) f
            (fun m t ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y -
          (f 0 * (α * colmezFaltingsHeight A Φ L) +
            borcherdsConstTerm (polarPart f) (natExt (cmCycleFinPairing P Z (Y Φ))))| ≤
        ∑ n ∈ (polarPart f).support,
          |polarPart f n| * |archCoeff (-n).toNat| *
            Real.exp (-(4 * Real.pi * ((-n).toNat : ℝ) * y)) /
              (4 * Real.pi * ((-n).toNat : ℝ) * y) := by
    intro Φ y hy
    have hdiff :
        cmBorcherdsLift P Z (Y Φ) f
            (fun m t ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y -
          (f 0 * (α * colmezFaltingsHeight A Φ L) +
            borcherdsConstTerm (polarPart f) (natExt (cmCycleFinPairing P Z (Y Φ)))) =
        borcherdsKRArithLift f (fun _ _ ↦ 0) archCoeff 0 y -
          (f 0 * 0 + borcherdsConstTerm (polarPart f)
            (natExt (krFiniteDegree (fun _ _ ↦ 0)))) := by
      rw [hdecomp Φ y, add_sub_cancel_left, borcherdsKRArithLift_val,
        borcherdsConstTerm_arithGenSeries_decomp, add_sub_cancel_left]
    rw [hdiff]
    exact abs_borcherdsKRArithLift_sub_finite_le f (fun _ _ ↦ 0) archCoeff 0 hy
  have htend : ∀ Φ : CmType S,
      Tendsto (fun y : ℝ ↦
        cmBorcherdsLift P Z (Y Φ) f
          (fun m t ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y)
        atTop (𝓝 (f 0 * (α * colmezFaltingsHeight A Φ L) +
          borcherdsConstTerm (polarPart f) (natExt (cmCycleFinPairing P Z (Y Φ))))) := by
    intro Φ
    have harch0 : Tendsto (fun y : ℝ ↦
        borcherdsConstTerm (polarPart f)
          (natExt fun m ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y)))
        atTop (𝓝 0) := by
      have hkr := tendsto_borcherdsKRArithLift f (fun _ _ ↦ 0) archCoeff 0
      have hzero_fin : borcherdsConstTerm (polarPart f)
          (natExt (krFiniteDegree (fun _ _ ↦ 0))) = 0 := by
        rw [borcherdsConstTerm_eq_sum]
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        have hkr0 : ∀ m : ℕ, krFiniteDegree (fun _ _ ↦ 0) m = 0 := fun m ↦ by
          change ∑ p ∈ m.primeFactors, Real.log (p : ℝ) * 0 = 0
          simp
        have hnat0 : natExt (krFiniteDegree (fun _ _ ↦ 0)) (-n) = 0 := by
          by_cases hn : 0 ≤ -n
          · rw [show -n = ((-n).toNat : ℤ) by omega, natExt_natCast, hkr0]
          · exact natExt_of_neg _ (not_le.mp hn)
        rw [hnat0, mul_zero]
      simp only [mul_zero, zero_add, hzero_fin] at hkr
      refine hkr.congr fun y ↦ ?_
      rw [borcherdsKRArithLift_val, borcherdsConstTerm_arithGenSeries_decomp, mul_zero, zero_add,
        hzero_fin, zero_add]
    have hfun : (fun y : ℝ ↦
        cmBorcherdsLift P Z (Y Φ) f
          (fun m t ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y) =
        fun y : ℝ ↦ (f 0 * (α * colmezFaltingsHeight A Φ L) +
          borcherdsConstTerm (polarPart f) (natExt (cmCycleFinPairing P Z (Y Φ)))) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y)) :=
      funext (hdecomp Φ)
    rw [hfun]
    simpa using tendsto_const_nhds.add harch0
  have havg : ∀ y : ℝ,
      ((2 ^ S.genus : ℝ)⁻¹) *
          cmBorcherdsLift P Z (∑ Φ : CmType S, Y Φ) f
            (fun m t ↦ ((2 ^ S.genus : ℝ) * archCoeff m) *
              expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y =
        f 0 * (α * avgColmezFaltingsHeight A L) +
          ((2 ^ S.genus : ℝ)⁻¹) *
            borcherdsConstTerm (polarPart f)
              (natExt (cmCycleFinPairing P Z (∑ Φ : CmType S, Y Φ))) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y)) := by
    intro y
    have h2g_ne : (2 ^ S.genus : ℝ) ≠ 0 := by positivity
    unfold cmBorcherdsLift
    rw [borcherdsConstTerm_arithGenSeries_decomp, cmCycleArithPairing_sum_right]
    have hsum0 : ∑ Φ : CmType S, cmCycleArithPairing P Z (Y Φ) 0 =
        α * ∑ Φ : CmType S, colmezFaltingsHeight A Φ L := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Φ _ ↦ hY Φ
    have harch_sc : borcherdsConstTerm (polarPart f)
        (natExt fun m ↦ ((2 ^ S.genus : ℝ) * archCoeff m) *
          expIntegralOne (4 * Real.pi * (m : ℝ) * y)) =
        (2 ^ S.genus : ℝ) * borcherdsConstTerm (polarPart f)
          (natExt fun m ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y)) := by
      have hnat_eq : (natExt fun m ↦ ((2 ^ S.genus : ℝ) * archCoeff m) *
            expIntegralOne (4 * Real.pi * (m : ℝ) * y)) =
          fun n : ℤ ↦ (2 ^ S.genus : ℝ) *
            natExt (fun m ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y)) n := by
        ext n
        by_cases hn : 0 ≤ n
        · rw [show n = (n.toNat : ℤ) by omega, natExt_natCast, natExt_natCast, mul_assoc]
        · rw [natExt_of_neg _ (not_le.mp hn), natExt_of_neg _ (not_le.mp hn), mul_zero]
      rw [hnat_eq, borcherdsConstTerm_smul_right]
    have havg_eq : avgColmezFaltingsHeight A L =
        ((2 ^ S.genus : ℝ)⁻¹) * ∑ Φ : CmType S, colmezFaltingsHeight A Φ L := rfl
    rw [hsum0, harch_sc, havg_eq, mul_add, mul_add, inv_mul_cancel_left₀ h2g_ne]
    ring
  exact ⟨hdecomp, hbd, htend, havg⟩

/-- **Genus-`1` Chowla–Selberg Specialization of `cmBorcherdsLift`**: for an imaginary quadratic
fundamental discriminant `Δ` with `L(0, χ_Δ) > 0`, the constant term in `cmBorcherdsLift` equals
`-f(0) * α * Real.log (2π Ω_K)` and `cmBorcherdsLift` converges as `y → ∞` to
`-f(0) * α * Real.log (2π Ω_K) + CT⟨polarPart f, ⟨Z, Y⟩_fin⟩`. -/
theorem cmBorcherdsLift_imagQuad_chowlaSelberg
    (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    (f : ℤ →₀ ℝ) (archCoeff : ℕ → ℝ) (α : ℝ)
    {Δ : ℤ} (hΔ : IsFundamentalDiscriminant Δ) (hL0 : 0 < quadDirichletLZero Δ)
    (Φ : CmType quadCmInv)
    (hY : cmCycleArithPairing P Z Y 0 =
      α * colmezFaltingsHeight quadGaloisAction Φ (imagQuadSpectrum Δ hΔ.ne_zero)) :
    (∀ y : ℝ,
      cmBorcherdsLift P Z Y f
          (fun m t ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y =
        -(f 0 * α * Real.log (2 * Real.pi * chowlaSelbergPeriod Δ)) +
          borcherdsConstTerm (polarPart f) (natExt (cmCycleFinPairing P Z Y)) +
          borcherdsConstTerm (polarPart f)
            (natExt fun m ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * y))) ∧
    Tendsto (fun y : ℝ ↦
      cmBorcherdsLift P Z Y f
        (fun m t ↦ archCoeff m * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y)
      atTop (𝓝 (-(f 0 * α * Real.log (2 * Real.pi * chowlaSelbergPeriod Δ)) +
        borcherdsConstTerm (polarPart f) (natExt (cmCycleFinPairing P Z Y)))) := by
  have hmain := cmBorcherdsLift_colmez_and_avg_decomp P Z (fun _ ↦ Y) f archCoeff α
    quadGaloisAction (imagQuadSpectrum Δ hΔ.ne_zero) (fun Ψ ↦ by
      rw [hY, colmezFaltingsHeight_imagQuad_eq_neg_log_period hΔ hL0 Φ,
        colmezFaltingsHeight_imagQuad_eq_neg_log_period hΔ hL0 Ψ])
  have hrew : f 0 * (α * colmezFaltingsHeight quadGaloisAction Φ
      (imagQuadSpectrum Δ hΔ.ne_zero)) =
      -(f 0 * α * Real.log (2 * Real.pi * chowlaSelbergPeriod Δ)) := by
    rw [colmezFaltingsHeight_imagQuad_eq_neg_log_period hΔ hL0 Φ]
    ring
  refine ⟨fun y ↦ ?_, ?_⟩
  · simpa [hrew] using hmain.1 Φ y
  · simpa [hrew] using hmain.2.2.1 Φ

end CMGeneratingSeriesAndBorcherds

/-! ### Section 2: Unified Prime-Power Jet-Height Synthesis -/

section PrimitiveCMJetHeight

variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]

/-- Double-deconvolved primitive CM arithmetic intersection height:
`weightedMobiusDeconv 1 0 (weightedMobiusDeconv χ k (convolvedCMArithPairing P χ k Z Y)) m`. -/
@[expose]
def primitiveCMArithHeight (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (m : ℕ) : ℝ :=
  weightedMobiusDeconv (1 : ℕ →* ℝ) 0
    (weightedMobiusDeconv χ k (convolvedCMArithPairing P χ k Z Y)) m

/-- `y`-parametrized primitive CM Arakelov jet height for a `y`-dependent arithmetic special
divisor family `Z : ℝ → ℕ → ArithmeticDivisor D G`. -/
@[expose]
def primitiveCMJetHeight (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℝ → ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (m : ℕ) (y : ℝ) : ℝ :=
  primitiveCMArithHeight P χ k (Z y) Y m

private lemma convolvedCMArithPairing_val (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (m : ℕ) :
    convolvedCMArithPairing P χ k Z Y m =
      weightedDivisorConv χ k (cmCycleArithPairing P Z Y) m := rfl

private lemma bhkryPrimitiveHeight_val (χ : ℕ →* ℝ) (k : ℕ) (localMult : ℕ → ℕ → ℝ)
    (archCoeff : ℕ → ℝ) (m : ℕ) (y : ℝ) :
    bhkryPrimitiveHeight χ k localMult archCoeff m y =
      weightedMobiusDeconv (1 : ℕ →* ℝ) 0
        (weightedMobiusDeconv χ k (fun n ↦ convolvedArithHeight χ k localMult archCoeff n y)) m :=
  rfl

private lemma kudlaGreenKernel_val (m : ℕ) (y : ℝ) :
    kudlaGreenKernel m y = expIntegralOne (4 * Real.pi * (m : ℝ) * y) := rfl

@[simp]
theorem primitiveCMArithHeight_zero (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) :
    primitiveCMArithHeight P χ k Z Y 0 = 0 := by
  simp [primitiveCMArithHeight]

/-- Exact finite/archimedean splitting of `primitiveCMArithHeight`. -/
theorem primitiveCMArithHeight_eq_fin_add_arch (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (m : ℕ) :
    primitiveCMArithHeight P χ k Z Y m =
      weightedMobiusDeconv (1 : ℕ →* ℝ) 0
          (weightedMobiusDeconv χ k (convolvedCMFinPairing P χ k Z Y)) m +
        weightedMobiusDeconv (1 : ℕ →* ℝ) 0
          (weightedMobiusDeconv χ k (convolvedCMArchPairing P χ k Z Y)) m := by
  have hfun : convolvedCMArithPairing P χ k Z Y =
      convolvedCMFinPairing P χ k Z Y + convolvedCMArchPairing P χ k Z Y :=
    funext (convolvedCMArithPairing_eq_add P χ k Z Y)
  have hinner : weightedMobiusDeconv χ k (convolvedCMArithPairing P χ k Z Y) =
      weightedMobiusDeconv χ k (convolvedCMFinPairing P χ k Z Y) +
        weightedMobiusDeconv χ k (convolvedCMArchPairing P χ k Z Y) := by
    ext n
    rw [hfun, weightedMobiusDeconv_add, Pi.add_apply]
  rw [primitiveCMArithHeight, hinner, weightedMobiusDeconv_add]

/-- Additivity of `primitiveCMArithHeight` in the CM zero-cycle `Y`. -/
theorem primitiveCMArithHeight_add_right (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℕ → ArithmeticDivisor D G) (Y₁ Y₂ : ArithmeticDivisor D G) (m : ℕ) :
    primitiveCMArithHeight P χ k Z (Y₁ + Y₂) m =
      primitiveCMArithHeight P χ k Z Y₁ m + primitiveCMArithHeight P χ k Z Y₂ m := by
  have hfun : convolvedCMArithPairing P χ k Z (Y₁ + Y₂) =
      convolvedCMArithPairing P χ k Z Y₁ + convolvedCMArithPairing P χ k Z Y₂ := by
    ext n
    have h1 : cmCycleArithPairing P Z (Y₁ + Y₂) =
        cmCycleArithPairing P Z Y₁ + cmCycleArithPairing P Z Y₂ :=
      funext (cmCycleArithPairing_add_right P Z Y₁ Y₂)
    rw [convolvedCMArithPairing_val, Pi.add_apply, convolvedCMArithPairing_val,
      convolvedCMArithPairing_val, h1, weightedDivisorConv_add]
  have hinner : weightedMobiusDeconv χ k (convolvedCMArithPairing P χ k Z (Y₁ + Y₂)) =
      weightedMobiusDeconv χ k (convolvedCMArithPairing P χ k Z Y₁) +
        weightedMobiusDeconv χ k (convolvedCMArithPairing P χ k Z Y₂) := by
    ext n
    rw [hfun, weightedMobiusDeconv_add, Pi.add_apply]
  rw [primitiveCMArithHeight, hinner, weightedMobiusDeconv_add]
  rfl

/-- Product-formula principal-divisor invariance of `primitiveCMArithHeight`. -/
theorem primitiveCMArithHeight_add_principal {V_fin V_arch : Type*} (P : ArakelovPairing D G)
    (χ : ℕ →* ℝ) (k : ℕ) (Z : ℕ → ArithmeticDivisor D G) (Y prinD : ArithmeticDivisor D G)
    (m : ℕ) (S_fin : Finset V_fin) (S_arch : Finset V_arch)
    (absFin : V_fin → ℝ) (absArch : V_arch → ℝ)
    (hpos_fin : ∀ v ∈ S_fin, 0 < absFin v) (hpos_arch : ∀ v ∈ S_arch, 0 < absArch v)
    (hfin : P.finPair prinD.finDiv Y.finDiv = ∑ v ∈ S_fin, -Real.log (absFin v))
    (harch : P.archPair prinD.archGreen Y.archGreen = ∑ v ∈ S_arch, -Real.log (absArch v))
    (hprod : (∏ v ∈ S_fin, absFin v) * (∏ v ∈ S_arch, absArch v) = 1) :
    primitiveCMArithHeight P χ k (fun n ↦ Z n + prinD) Y m =
      primitiveCMArithHeight P χ k Z Y m := by
  have hfun : cmCycleArithPairing P (fun n ↦ Z n + prinD) Y = cmCycleArithPairing P Z Y :=
    funext fun n ↦ cmCycleArithPairing_add_principal P Z Y prinD n S_fin S_arch absFin absArch
      hpos_fin hpos_arch hfin harch hprod
  have hconv : convolvedCMArithPairing P χ k (fun n ↦ Z n + prinD) Y =
      convolvedCMArithPairing P χ k Z Y := by
    ext n
    rw [convolvedCMArithPairing_val, convolvedCMArithPairing_val, hfun]
  rw [primitiveCMArithHeight, primitiveCMArithHeight, hconv]

private lemma primitiveCMJetHeight_eq_c_mul_bhkry (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℝ → ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    (c : ℝ) (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ) (y : ℝ)
    (hfin : ∀ n > 0, cmCycleFinPairing P (Z y) Y n = c * krFiniteDegree localMult n)
    (harch : ∀ n > 0, cmCycleArchPairing P (Z y) Y n = c * (archCoeff n * kudlaGreenKernel n y))
    (m : ℕ) :
    primitiveCMJetHeight P χ k Z Y m y =
      c * bhkryPrimitiveHeight χ k localMult archCoeff m y := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [primitiveCMJetHeight]
  · rw [primitiveCMJetHeight, primitiveCMArithHeight, bhkryPrimitiveHeight_val,
      weightedMobiusDeconv_eq_sum, weightedMobiusDeconv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hq_pos : 0 < m / d :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)
    rw [weightedMobiusDeconv_convolvedCMArithPairing P χ k (Z y) Y hq_pos,
      weightedMobiusDeconv_convolvedArithHeight χ k localMult archCoeff hq_pos y,
      cmCycleArithPairing_eq_add, hfin (m / d) hq_pos, harch (m / d) hq_pos, krArithDegree_eq_add]
    simp only [smul_eq_mul]
    ring

/-- **Non-Prime-Power Vanishing & Exponential Archimedean Envelope for `primitiveCMJetHeight`**:
whenever `⟨Z_y(n), Y⟩_fin = c · krFiniteDegree localMult n` and
`⟨Z_y(n), Y⟩_arch = c · a_n · E₁(4π n y)` for all `n > 0`, on every non-prime-power `m ≥ 1`
the primitive CM jet height satisfies an explicit divisor-summed `O(e^{-4π (m/d) y} / y)` bound
and converges to `0` as `y → ∞`. -/
theorem primitiveCMJetHeight_nonPrimePow_envelope_and_tendsto (P : ArakelovPairing D G)
    (χ : ℕ →* ℝ) (k : ℕ) (Z : ℝ → ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    (c : ℝ) (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ)
    (hfin : ∀ y : ℝ, ∀ n > 0, cmCycleFinPairing P (Z y) Y n = c * krFiniteDegree localMult n)
    (harch : ∀ y : ℝ, ∀ n > 0,
      cmCycleArchPairing P (Z y) Y n = c * (archCoeff n * kudlaGreenKernel n y))
    {m : ℕ} (hm : 1 ≤ m) (hnp : ¬ IsPrimePow m) :
    (∀ y > 0,
      |primitiveCMJetHeight P χ k Z Y m y| ≤
        |c| * ∑ d ∈ m.divisors,
          |(μ d : ℝ)| * |archCoeff (m / d)| *
            Real.exp (-(4 * Real.pi * ((m / d : ℕ) : ℝ) * y)) /
              (4 * Real.pi * ((m / d : ℕ) : ℝ) * y)) ∧
      Tendsto (primitiveCMJetHeight P χ k Z Y m) atTop (𝓝 0) := by
  have heq : ∀ y : ℝ, primitiveCMJetHeight P χ k Z Y m y =
      c * bhkryPrimitiveHeight χ k localMult archCoeff m y :=
    fun y ↦ primitiveCMJetHeight_eq_c_mul_bhkry P χ k Z Y c localMult archCoeff y
      (hfin y) (harch y) m
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · rw [heq y, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_bhkryPrimitiveHeight_nonPrimePow_le χ k localMult archCoeff hm hnp hy) (abs_nonneg c)
  · have ht : Tendsto (fun y : ℝ ↦ c * bhkryPrimitiveHeight χ k localMult archCoeff m y)
        atTop (𝓝 0) := by
      have h0 := tendsto_double_deconv_convolvedArithHeight_nonPrimePow χ k localMult archCoeff
        hm hnp
      have h0' : Tendsto (bhkryPrimitiveHeight χ k localMult archCoeff m) atTop (𝓝 0) :=
        h0.congr fun y ↦ (bhkryPrimitiveHeight_val χ k localMult archCoeff m y).symm
      simpa using h0'.const_mul c
    exact ht.congr fun y ↦ (heq y).symm

/-- **Prime-Index Whittaker & `Λ(p)` Synthesis for `primitiveCMJetHeight`**:
at any prime `p`, expresses `primitiveCMJetHeight` simultaneously in terms of
`localMult p 1 * Λ(p)` plus the two-term archimedean Kudla Green / Whittaker jump
`a_p W_{-p}(0, y) - a_1 W_{-1}(0, y)`, establishes the explicit exponential remainder envelope and
`y → ∞` limit `c * localMult p 1 * Λ(p)`, and evaluates the inert (`-deriv (localSiegelDensityFn p
1) 0 = (p + 2) Λ(p)`) and split (`2 Λ(p)`) local models. -/
theorem primitiveCMJetHeight_prime_whittaker_synthesis (P : ArakelovPairing D G) (χ : ℕ →* ℝ)
    (k : ℕ) (Z : ℝ → ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    (c : ℝ) (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ)
    (hfin : ∀ y : ℝ, ∀ n > 0, cmCycleFinPairing P (Z y) Y n = c * krFiniteDegree localMult n)
    (harch : ∀ y : ℝ, ∀ n > 0,
      cmCycleArchPairing P (Z y) Y n = c * (archCoeff n * kudlaGreenKernel n y))
    {p : ℕ} (hp : p.Prime) :
    (∀ y > 0,
      (primitiveCMJetHeight P χ k Z Y p y : ℂ) =
        ((c * (localMult p 1 * ArithmeticFunction.vonMangoldt p) : ℝ) : ℂ) +
          (c : ℂ) * ((archCoeff p : ℂ) * _root_.UnitaryShimura.archWhittaker 1 (-(p : ℝ)) 0 y -
            (archCoeff 1 : ℂ) * _root_.UnitaryShimura.archWhittaker 1 (-1) 0 y)) ∧
    (∀ y > 0,
      |primitiveCMJetHeight P χ k Z Y p y -
          c * (localMult p 1 * ArithmeticFunction.vonMangoldt p)| ≤
        |c| * (|archCoeff p| * Real.exp (-(4 * Real.pi * (p : ℝ) * y)) /
            (4 * Real.pi * (p : ℝ) * y) +
          |archCoeff 1| * Real.exp (-(4 * Real.pi * y)) / (4 * Real.pi * y))) ∧
    Tendsto (primitiveCMJetHeight P χ k Z Y p) atTop
      (𝓝 (c * (localMult p 1 * ArithmeticFunction.vonMangoldt p))) ∧
    (localMult = (fun q j ↦ (krInertMult q j : ℝ)) →
      c * (localMult p 1 * ArithmeticFunction.vonMangoldt p) =
        -c * deriv (localSiegelDensityFn p 1) 0) ∧
    (localMult = (fun _ j ↦ (krSplitMult j : ℝ)) →
      c * (localMult p 1 * ArithmeticFunction.vonMangoldt p) =
        c * (2 * ArithmeticFunction.vonMangoldt p)) := by
  have heq : ∀ y : ℝ, primitiveCMJetHeight P χ k Z Y p y =
      c * bhkryPrimitiveHeight χ k localMult archCoeff p y :=
    fun y ↦ primitiveCMJetHeight_eq_c_mul_bhkry P χ k Z Y c localMult archCoeff y
      (hfin y) (harch y) p
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, ?_, fun hin ↦ ?_, fun hsp ↦ ?_⟩
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hwp := archWhittaker_one_neg_eq_expIntegralOne (m := -(p : ℝ)) (v := y)
      (neg_lt_zero.mpr hp_pos) hy
    have hw1 := archWhittaker_one_neg_eq_expIntegralOne (m := -1) (v := y) (by norm_num) hy
    rw [abs_neg, abs_of_pos hp_pos] at hwp
    rw [abs_neg, abs_one] at hw1
    rw [heq y, bhkryPrimitiveHeight_prime χ k localMult archCoeff hp y, mul_add]
    have hkgp : (kudlaGreenKernel p y : ℂ) = _root_.UnitaryShimura.archWhittaker 1 (-(p : ℝ)) 0 y :=
      hwp.symm
    have hkg1 : (kudlaGreenKernel 1 y : ℂ) = _root_.UnitaryShimura.archWhittaker 1 (-1) 0 y := by
      simpa [kudlaGreenKernel_val] using hw1.symm
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, hkgp, hkg1]
  · rw [heq y, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_bhkryPrimitiveHeight_prime_sub_le χ k localMult archCoeff hp hy) (abs_nonneg c)
  · exact ((tendsto_bhkryPrimitiveHeight_prime χ k localMult archCoeff hp).const_mul c).congr
      fun y ↦ (heq y).symm
  · subst hin
    rw [deriv_localSiegelDensityFn_zero hp.pos 1, ArithmeticFunction.vonMangoldt_apply_prime hp]
    ring
  · subst hsp
    change c * (((1 + 1 : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt p) = _
    norm_num

/-- **Unified Prime-Power Jet-Height Corollary (Inert, Split, Local Log-Derivatives, Whittaker,
and Global Colmez Constant Term)**:
at every prime power `p ^ (r + 2)` (`p` prime, `r : ℕ`), expresses `primitiveCMJetHeight`
simultaneously as:
1. The `Λ(p^(r+2))`-weighted local multiplicity jump plus the exact two-term archimedean
   Whittaker jump `c * (a_{p^(r+2)} W_{-p^(r+2)}(0, y) - a_{p^(r+1)} W_{-p^(r+1)}(0, y))`;
2. An explicit two-term exponential envelope and `y → ∞` convergence to the local jump;
3. For inert local multiplicities: exact match with BOTH
   `c * localSiegelDensityFn p (r + 2) 0 * Λ(p^(r+2))` AND the local Siegel central-derivative
   difference `c * (deriv (localSiegelDensityFn p (r + 1)) 0 - deriv (localSiegelDensityFn p
   (r + 2)) 0)`;
4. For split local multiplicities: exact collapse to `c * Λ(p^(r+2))`, and for the split
   log-derivative multiplicity `krSplitLogDerivMult` exact match with
   `c * ((-deriv (localSplitDensityFn p (r + 2)) 0) - (-deriv (localSplitDensityFn p (r + 1)) 0))`;
5. Global Colmez Faltings-height constant term `⟨Z_y(0), Y⟩_Ar = α * colmezFaltingsHeight A Φ L`.
-/
theorem primitiveCMJetHeight_prime_pow_jet_corollary
    {H Ω ι : Type*} [Group H] [Fintype H] [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {S : CmInvolution Ω}
    (P : ArakelovPairing D G) (χ : ℕ →* ℝ) (k : ℕ)
    (Z : ℝ → ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    (c : ℝ) (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ)
    (hfin : ∀ y : ℝ, ∀ n > 0, cmCycleFinPairing P (Z y) Y n = c * krFiniteDegree localMult n)
    (harch : ∀ y : ℝ, ∀ n > 0,
      cmCycleArchPairing P (Z y) Y n = c * (archCoeff n * kudlaGreenKernel n y))
    (α : ℝ) (A : GaloisCmAction H S) (Φ : CmType S) (L : ArtinCharacterSpectrum H ι)
    (hcolmez : ∀ y : ℝ, cmCycleArithPairing P (Z y) Y 0 = α * colmezFaltingsHeight A Φ L)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (∀ y > 0,
      (primitiveCMJetHeight P χ k Z Y (p ^ (r + 2)) y : ℂ) =
        ((c * ((localMult p (r + 2) - localMult p (r + 1)) *
            ArithmeticFunction.vonMangoldt (p ^ (r + 2))) : ℝ) : ℂ) +
          (c : ℂ) * ((archCoeff (p ^ (r + 2)) : ℂ) *
              _root_.UnitaryShimura.archWhittaker 1 (-((p ^ (r + 2) : ℕ) : ℝ)) 0 y -
            (archCoeff (p ^ (r + 1)) : ℂ) *
              _root_.UnitaryShimura.archWhittaker 1 (-((p ^ (r + 1) : ℕ) : ℝ)) 0 y)) ∧
    (∀ y > 0,
      |primitiveCMJetHeight P χ k Z Y (p ^ (r + 2)) y -
          c * ((localMult p (r + 2) - localMult p (r + 1)) *
            ArithmeticFunction.vonMangoldt (p ^ (r + 2)))| ≤
        |c| * (|archCoeff (p ^ (r + 2))| *
            Real.exp (-(4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ) * y)) /
              (4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ) * y) +
          |archCoeff (p ^ (r + 1))| *
            Real.exp (-(4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y)) /
              (4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y))) ∧
    Tendsto (primitiveCMJetHeight P χ k Z Y (p ^ (r + 2))) atTop
      (𝓝 (c * ((localMult p (r + 2) - localMult p (r + 1)) *
        ArithmeticFunction.vonMangoldt (p ^ (r + 2))))) ∧
    (localMult = (fun q j ↦ (krInertMult q j : ℝ)) →
      c * ((localMult p (r + 2) - localMult p (r + 1)) *
          ArithmeticFunction.vonMangoldt (p ^ (r + 2))) =
        c * (localSiegelDensityFn p (r + 2) 0 *
          ArithmeticFunction.vonMangoldt (p ^ (r + 2))) ∧
      c * ((localMult p (r + 2) - localMult p (r + 1)) *
          ArithmeticFunction.vonMangoldt (p ^ (r + 2))) =
        c * (deriv (localSiegelDensityFn p (r + 1)) 0 -
          deriv (localSiegelDensityFn p (r + 2)) 0)) ∧
    (localMult = (fun _ j ↦ (krSplitMult j : ℝ)) →
      c * ((localMult p (r + 2) - localMult p (r + 1)) *
          ArithmeticFunction.vonMangoldt (p ^ (r + 2))) =
        c * ArithmeticFunction.vonMangoldt (p ^ (r + 2))) ∧
    (localMult = (fun _ j ↦ (krSplitLogDerivMult j : ℝ)) →
      c * ((localMult p (r + 2) - localMult p (r + 1)) *
          ArithmeticFunction.vonMangoldt (p ^ (r + 2))) =
        c * ((-deriv (localSplitDensityFn p (r + 2)) 0) -
          (-deriv (localSplitDensityFn p (r + 1)) 0))) ∧
    (∀ y : ℝ, cmCycleArithPairing P (Z y) Y 0 = α * colmezFaltingsHeight A Φ L) := by
  have heq : ∀ y : ℝ, primitiveCMJetHeight P χ k Z Y (p ^ (r + 2)) y =
      c * bhkryPrimitiveHeight χ k localMult archCoeff (p ^ (r + 2)) y :=
    fun y ↦ primitiveCMJetHeight_eq_c_mul_bhkry P χ k Z Y c localMult archCoeff y
      (hfin y) (harch y) (p ^ (r + 2))
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, ?_, fun hin ↦ ?_, fun hsp ↦ ?_, fun hsplog ↦ ?_,
    hcolmez⟩
  · have hp2_pos : (0 : ℝ) < ((p ^ (r + 2) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos _)
    have hp1_pos : (0 : ℝ) < ((p ^ (r + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos _)
    have hw2 := archWhittaker_one_neg_eq_expIntegralOne (m := -((p ^ (r + 2) : ℕ) : ℝ)) (v := y)
      (neg_lt_zero.mpr hp2_pos) hy
    have hw1 := archWhittaker_one_neg_eq_expIntegralOne (m := -((p ^ (r + 1) : ℕ) : ℝ)) (v := y)
      (neg_lt_zero.mpr hp1_pos) hy
    rw [abs_neg, abs_of_pos hp2_pos] at hw2
    rw [abs_neg, abs_of_pos hp1_pos] at hw1
    rw [heq y, bhkryPrimitiveHeight_prime_pow_succ χ k localMult archCoeff hp r y, mul_add]
    have hkg2 : (kudlaGreenKernel (p ^ (r + 2)) y : ℂ) =
        _root_.UnitaryShimura.archWhittaker 1 (-((p ^ (r + 2) : ℕ) : ℝ)) 0 y := hw2.symm
    have hkg1 : (kudlaGreenKernel (p ^ (r + 1)) y : ℂ) =
        _root_.UnitaryShimura.archWhittaker 1 (-((p ^ (r + 1) : ℕ) : ℝ)) 0 y := hw1.symm
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, hkg2, hkg1]
  · rw [heq y, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_bhkryPrimitiveHeight_prime_pow_succ_sub_le χ k localMult archCoeff hp r hy)
      (abs_nonneg c)
  · exact ((tendsto_bhkryPrimitiveHeight_prime_pow_succ χ k localMult archCoeff hp r).const_mul
      c).congr fun y ↦ (heq y).symm
  · subst hin
    have h1 := (bhkryPrimitiveFiniteHeight_inert_prime_pow_succ_eq_siegel χ k hp r).1
    have h2 := bhkryPrimitiveFiniteHeight_inert_prime_pow_succ_eq_deriv_jump χ k hp r
    rw [bhkryPrimitiveFiniteHeight_prime_pow_succ χ k _ hp r] at h1 h2
    exact ⟨congrArg (c * ·) h1, congrArg (c * ·) h2⟩
  · subst hsp
    change c * ((((r + 2 + 1 : ℕ) : ℝ) - ((r + 1 + 1 : ℕ) : ℝ)) *
      ArithmeticFunction.vonMangoldt (p ^ (r + 2))) = _
    push_cast
    ring
  · subst hsplog
    have hd2 := (neg_deriv_localSplitDensityFn_zero_eq_sum_divisors_log (p := p) (k := r + 2) hp).1
    have hd1 := (neg_deriv_localSplitDensityFn_zero_eq_sum_divisors_log (p := p) (k := r + 1) hp).1
    rw [sum_divisors_log_prime_pow hp] at hd2 hd1
    rw [hd2, hd1, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    ring

private lemma differentiableAt_kudlaGreenKernel_iter (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : 0 < y) : DifferentiableAt ℝ (iteratedDeriv n (kudlaGreenKernel m)) y := by
  cases n with
  | zero =>
    rw [iteratedDeriv_zero]
    exact (hasDerivAt_kudlaGreenKernel hm hy).differentiableAt
  | succ n =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
    set c : ℝ := 4 * Real.pi * (m : ℝ)
    have hc_pos : 0 < c := mul_pos (mul_pos (by norm_num) Real.pi_pos) hm_pos
    have hev : iteratedDeriv (n + 1) (kudlaGreenKernel m) =ᶠ[𝓝 y]
        fun x ↦ c ^ (n + 1) * expIntJetTerm n (c * x) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
      exact iteratedDeriv_succ_kudlaGreenKernel n hm hx
    have hlin : HasDerivAt (fun x : ℝ ↦ c * x) c y := by
      simpa using (hasDerivAt_id y).const_mul c
    have hd := ((hasDerivAt_expIntJetTerm n (mul_pos hc_pos hy)).comp y hlin).const_mul
      (c ^ (n + 1))
    exact hd.differentiableAt.congr_of_eventuallyEq hev

private lemma iteratedDeriv_succ_const_add_sub_kudla (a c₂ c₁ : ℝ) {m₂ m₁ : ℕ}
    (hm₂ : 1 ≤ m₂) (hm₁ : 1 ≤ m₁) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv (n + 1)
        (fun x : ℝ ↦ a + (c₂ * kudlaGreenKernel m₂ x - c₁ * kudlaGreenKernel m₁ x)) y =
      c₂ * iteratedDeriv (n + 1) (kudlaGreenKernel m₂) y -
        c₁ * iteratedDeriv (n + 1) (kudlaGreenKernel m₁) y := by
  revert y
  induction n with
  | zero =>
    intro y hy
    rw [zero_add, iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_one]
    have hd₂ : HasDerivAt (kudlaGreenKernel m₂) (deriv (kudlaGreenKernel m₂) y) y := by
      have hd := hasDerivAt_kudlaGreenKernel hm₂ hy; rwa [hd.deriv]
    have hd₁ : HasDerivAt (kudlaGreenKernel m₁) (deriv (kudlaGreenKernel m₁) y) y := by
      have hd := hasDerivAt_kudlaGreenKernel hm₁ hy; rwa [hd.deriv]
    have htot : HasDerivAt
        (fun x : ℝ ↦ a + (c₂ * kudlaGreenKernel m₂ x - c₁ * kudlaGreenKernel m₁ x))
        (0 + (c₂ * deriv (kudlaGreenKernel m₂) y - c₁ * deriv (kudlaGreenKernel m₁) y)) y :=
      (hasDerivAt_const y a).add ((hd₂.const_mul c₂).sub (hd₁.const_mul c₁))
    rw [htot.deriv, zero_add]
  | succ n ih =>
    intro y hy
    rw [iteratedDeriv_succ (n := n + 1), iteratedDeriv_succ (n := n + 1),
      iteratedDeriv_succ (n := n + 1)]
    have hev : iteratedDeriv (n + 1)
        (fun x : ℝ ↦ a + (c₂ * kudlaGreenKernel m₂ x - c₁ * kudlaGreenKernel m₁ x)) =ᶠ[𝓝 y]
        fun x : ℝ ↦ c₂ * iteratedDeriv (n + 1) (kudlaGreenKernel m₂) x -
          c₁ * iteratedDeriv (n + 1) (kudlaGreenKernel m₁) x := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
      exact ih hx
    rw [hev.deriv_eq,
      deriv_fun_sub ((differentiableAt_kudlaGreenKernel_iter (n + 1) hm₂ hy).const_mul c₂)
        ((differentiableAt_kudlaGreenKernel_iter (n + 1) hm₁ hy).const_mul c₁),
      deriv_const_mul_field, deriv_const_mul_field]

/-- **Higher-Order `y`-Jet Derivatives & Factorial Exponential Bounds for `primitiveCMJetHeight`
at Both Primes `p` and Higher Prime Powers `p ^ (r + 2)`**:
differentiating `n + 1` times in `y` annihilates the non-Archimedean `Λ`-jump and isolates the
pure two-term archimedean Kudla Green jet difference, with uniform factorial exponential decay
whenever `1 ≤ 4π y` (at `p`) or `1 ≤ 4π p^(r+1) y` (at `p^(r+2)`). -/
theorem iteratedDeriv_succ_primitiveCMJetHeight_prime_and_pow (P : ArakelovPairing D G)
    (χ : ℕ →* ℝ) (k : ℕ) (Z : ℝ → ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    (c : ℝ) (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ)
    (hfin : ∀ y : ℝ, ∀ n > 0, cmCycleFinPairing P (Z y) Y n = c * krFiniteDegree localMult n)
    (harch : ∀ y : ℝ, ∀ n > 0,
      cmCycleArchPairing P (Z y) Y n = c * (archCoeff n * kudlaGreenKernel n y))
    (n : ℕ) {p : ℕ} (hp : p.Prime) (r : ℕ) {y : ℝ} (hy : 0 < y) :
    (iteratedDeriv (n + 1) (primitiveCMJetHeight P χ k Z Y p) y =
      (c * archCoeff p) * iteratedDeriv (n + 1) (kudlaGreenKernel p) y -
        (c * archCoeff 1) * iteratedDeriv (n + 1) (kudlaGreenKernel 1) y) ∧
    (1 ≤ 4 * Real.pi * y →
      |iteratedDeriv (n + 1) (primitiveCMJetHeight P χ k Z Y p) y| ≤
        |c| * (|archCoeff p| * (4 * Real.pi * (p : ℝ)) ^ n * ((n + 1).factorial : ℝ) *
            Real.exp (-(4 * Real.pi * (p : ℝ) * y)) / y +
          |archCoeff 1| * (4 * Real.pi) ^ n * ((n + 1).factorial : ℝ) *
            Real.exp (-(4 * Real.pi * y)) / y)) ∧
    (iteratedDeriv (n + 1) (primitiveCMJetHeight P χ k Z Y (p ^ (r + 2))) y =
      (c * archCoeff (p ^ (r + 2))) * iteratedDeriv (n + 1) (kudlaGreenKernel (p ^ (r + 2))) y -
        (c * archCoeff (p ^ (r + 1))) *
          iteratedDeriv (n + 1) (kudlaGreenKernel (p ^ (r + 1))) y) ∧
    (1 ≤ 4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y →
      |iteratedDeriv (n + 1) (primitiveCMJetHeight P χ k Z Y (p ^ (r + 2))) y| ≤
        |c| * (|archCoeff (p ^ (r + 2))| * (4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ)) ^ n *
            ((n + 1).factorial : ℝ) *
              Real.exp (-(4 * Real.pi * ((p ^ (r + 2) : ℕ) : ℝ) * y)) / y +
          |archCoeff (p ^ (r + 1))| * (4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ)) ^ n *
            ((n + 1).factorial : ℝ) *
              Real.exp (-(4 * Real.pi * ((p ^ (r + 1) : ℕ) : ℝ) * y)) / y)) := by
  have hfun_p : primitiveCMJetHeight P χ k Z Y p =
      fun x : ℝ ↦ c * (localMult p 1 * ArithmeticFunction.vonMangoldt p) +
        ((c * archCoeff p) * kudlaGreenKernel p x - (c * archCoeff 1) * kudlaGreenKernel 1 x) := by
    ext x
    rw [primitiveCMJetHeight_eq_c_mul_bhkry P χ k Z Y c localMult archCoeff x
      (hfin x) (harch x) p, bhkryPrimitiveHeight_prime χ k localMult archCoeff hp x]
    ring
  have hdp : iteratedDeriv (n + 1) (primitiveCMJetHeight P χ k Z Y p) y =
      (c * archCoeff p) * iteratedDeriv (n + 1) (kudlaGreenKernel p) y -
        (c * archCoeff 1) * iteratedDeriv (n + 1) (kudlaGreenKernel 1) y := by
    rw [hfun_p]
    exact iteratedDeriv_succ_const_add_sub_kudla _ _ _ hp.one_lt.le le_rfl n hy
  have hfun_pow : primitiveCMJetHeight P χ k Z Y (p ^ (r + 2)) =
      fun x : ℝ ↦ c * ((localMult p (r + 2) - localMult p (r + 1)) *
          ArithmeticFunction.vonMangoldt (p ^ (r + 2))) +
        ((c * archCoeff (p ^ (r + 2))) * kudlaGreenKernel (p ^ (r + 2)) x -
          (c * archCoeff (p ^ (r + 1))) * kudlaGreenKernel (p ^ (r + 1)) x) := by
    ext x
    rw [primitiveCMJetHeight_eq_c_mul_bhkry P χ k Z Y c localMult archCoeff x
      (hfin x) (harch x) (p ^ (r + 2)),
      bhkryPrimitiveHeight_prime_pow_succ χ k localMult archCoeff hp r x]
    ring
  have hdpow : iteratedDeriv (n + 1) (primitiveCMJetHeight P χ k Z Y (p ^ (r + 2))) y =
      (c * archCoeff (p ^ (r + 2))) * iteratedDeriv (n + 1) (kudlaGreenKernel (p ^ (r + 2))) y -
        (c * archCoeff (p ^ (r + 1))) *
          iteratedDeriv (n + 1) (kudlaGreenKernel (p ^ (r + 1))) y := by
    rw [hfun_pow]
    exact iteratedDeriv_succ_const_add_sub_kudla _ _ _ (pow_pos hp.pos _) (pow_pos hp.pos _) n hy
  refine ⟨hdp, fun h1y ↦ ?_, hdpow, fun hpy ↦ ?_⟩
  · have h1y' : 1 ≤ 4 * Real.pi * ((1 : ℕ) : ℝ) * y := by simpa using h1y
    have hpy' : 1 ≤ 4 * Real.pi * (p : ℝ) * y := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
      have h4piy : 0 ≤ 4 * Real.pi * y := by positivity
      calc (1 : ℝ) ≤ 4 * Real.pi * y := h1y
        _ = (4 * Real.pi * y) * 1 := (mul_one _).symm
        _ ≤ (4 * Real.pi * y) * (p : ℝ) := mul_le_mul_of_nonneg_left hp1 h4piy
        _ = 4 * Real.pi * (p : ℝ) * y := by ring
    have hbp := abs_iteratedDeriv_succ_kudlaGreenKernel_le n hp.one_lt.le hy hpy'
    have hb1 := abs_iteratedDeriv_succ_kudlaGreenKernel_le n le_rfl hy h1y'
    simp only [Nat.cast_one, mul_one] at hb1
    rw [hdp]
    calc |(c * archCoeff p) * iteratedDeriv (n + 1) (kudlaGreenKernel p) y -
            (c * archCoeff 1) * iteratedDeriv (n + 1) (kudlaGreenKernel 1) y|
        ≤ (|c| * |archCoeff p|) * |iteratedDeriv (n + 1) (kudlaGreenKernel p) y| +
            (|c| * |archCoeff 1|) * |iteratedDeriv (n + 1) (kudlaGreenKernel 1) y| := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul]
      _ ≤ (|c| * |archCoeff p|) * ((4 * Real.pi * (p : ℝ)) ^ n * ((n + 1).factorial : ℝ) *
              Real.exp (-(4 * Real.pi * (p : ℝ) * y)) / y) +
            (|c| * |archCoeff 1|) * ((4 * Real.pi) ^ n * ((n + 1).factorial : ℝ) *
              Real.exp (-(4 * Real.pi * y)) / y) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hbp (by positivity))
            (mul_le_mul_of_nonneg_left hb1 (by positivity))
      _ = |c| * (|archCoeff p| * (4 * Real.pi * (p : ℝ)) ^ n * ((n + 1).factorial : ℝ) *
            Real.exp (-(4 * Real.pi * (p : ℝ) * y)) / y +
          |archCoeff 1| * (4 * Real.pi) ^ n * ((n + 1).factorial : ℝ) *
            Real.exp (-(4 * Real.pi * y)) / y) := by ring
  · have h_bh := abs_iteratedDeriv_succ_bhkryPrimitiveHeight_prime_pow_succ_le χ k localMult
      archCoeff n hp r hy hpy
    rw [iteratedDeriv_succ_bhkryPrimitiveHeight_prime_pow_succ χ k localMult archCoeff n hp r hy]
      at h_bh
    have hfac :
        (c * archCoeff (p ^ (r + 2))) *
            iteratedDeriv (n + 1) (kudlaGreenKernel (p ^ (r + 2))) y -
          (c * archCoeff (p ^ (r + 1))) *
            iteratedDeriv (n + 1) (kudlaGreenKernel (p ^ (r + 1))) y =
        c * (archCoeff (p ^ (r + 2)) *
            iteratedDeriv (n + 1) (kudlaGreenKernel (p ^ (r + 2))) y -
          archCoeff (p ^ (r + 1)) *
            iteratedDeriv (n + 1) (kudlaGreenKernel (p ^ (r + 1))) y) := by ring
    rw [hdpow, hfac, abs_mul]
    exact mul_le_mul_of_nonneg_left h_bh (abs_nonneg c)

end PrimitiveCMJetHeight

/-! ### Section 3: Faltings–Hriljac Vertical Corrections and `U(d, 1)` CM-Green Bridge -/

section FiberedAndUnitaryBallBridge

/-- **Faltings–Hriljac Vertical-Correction Jet-Height Synthesis**:
on a `FiberedArakelovSurface`, for a `y`-parametrized family of degree-`0` arithmetic divisors
`Z y` with constant finite part `Z y m = Z₀ m` on `finDiv` and degree-`0` CM cycle `Y`:
1. The orthogonalized pairing `cmCycleOrthoPairing X (Z y) Y m` differs from
   `cmCycleArithPairing X.pairing (Z y) Y m` by a `y`-independent fibral correction;
2. Vertical fibral shifts on `Y` leave `cmCycleOrthoPairing` invariant;
3. The Faltings height satisfies Zariski dominance `-⟨Φ(x), Φ(x)⟩_Ar ≤ -⟨x, x⟩_Ar` and quadratic
   scaling `h_Fal(n • x) = n² h_Fal(x)`;
4. The `y`-derivative `deriv (fun t ↦ cmCycleOrthoPairing X (Z t) Y m) y` coincides identically
   with `deriv (fun t ↦ cmCycleArithPairing X.pairing (Z t) Y m) y`. -/
theorem fiberedCMJetHeight_ortho_and_faltings_synthesis {D G S : Type*} [AddCommGroup D]
    [AddCommGroup G] [Fintype S] (X : FiberedArakelovSurface D G S)
    (Z : ℝ → ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (m : ℕ)
    (hZ0 : ∀ t : ℝ, X.pairing.genDeg (Z t m).finDiv = 0)
    (hZfin_const : ∀ t : ℝ, (Z t m).finDiv = (Z 0 m).finDiv)
    (hY0 : X.pairing.genDeg Y.finDiv = 0)
    (v : ∀ s : S, X.Comp s → ℝ) (n : ℤ) (y : ℝ) :
    (∀ t : ℝ,
      cmCycleOrthoPairing X (Z t) Y m =
        cmCycleArithPairing X.pairing (Z t) Y m -
          ∑ s : S, X.placeWeight s * (X.fiber s).bilinear
            ((X.fiber s).verticalCorrection (X.incidence s (Z 0 m).finDiv))
            ((X.fiber s).verticalCorrection (X.incidence s Y.finDiv))) ∧
    X.fullPair (X.orthoLift (Z y m)) (X.orthoLift Y + FiberedDivisor.ofVert v) =
      cmCycleOrthoPairing X (Z y) Y m ∧
    -X.fullPair (X.orthoLift Y) (X.orthoLift Y) ≤ -X.pairing.pair Y Y ∧
    X.faltingsHeight (n • Y) = (n : ℝ) ^ 2 * X.faltingsHeight Y ∧
    deriv (fun t : ℝ ↦ cmCycleOrthoPairing X (Z t) Y m) y =
      deriv (fun t : ℝ ↦ cmCycleArithPairing X.pairing (Z t) Y m) y := by
  have hortho : ∀ t : ℝ,
      cmCycleOrthoPairing X (Z t) Y m =
        cmCycleArithPairing X.pairing (Z t) Y m -
          ∑ s : S, X.placeWeight s * (X.fiber s).bilinear
            ((X.fiber s).verticalCorrection (X.incidence s (Z 0 m).finDiv))
            ((X.fiber s).verticalCorrection (X.incidence s Y.finDiv)) := fun t ↦ by
    rw [cmCycleOrthoPairing_eq_sub X (Z t) Y m (hZ0 t) hY0, hZfin_const t]
  have hfh := fiberedArakelov_faltingsHriljac_package X hY0 n v
  have hderiv : deriv (fun t : ℝ ↦ cmCycleOrthoPairing X (Z t) Y m) y =
      deriv (fun t : ℝ ↦ cmCycleArithPairing X.pairing (Z t) Y m) y := by
    have hfun : (fun t : ℝ ↦ cmCycleOrthoPairing X (Z t) Y m) =
        fun t : ℝ ↦ cmCycleArithPairing X.pairing (Z t) Y m -
          ∑ s : S, X.placeWeight s * (X.fiber s).bilinear
            ((X.fiber s).verticalCorrection (X.incidence s (Z 0 m).finDiv))
            ((X.fiber s).verticalCorrection (X.incidence s Y.finDiv)) := funext hortho
    rw [hfun, deriv_sub_const]
  exact ⟨hortho, cmCycleOrthoPairing_add_vert X (Z y) Y m (hZ0 y) v, hfh.2.2.1, hfh.2.2.2, hderiv⟩

/-- **`U(d, 1)` Complex-Ball CM-Averaged Kudla Green and Borcherds Lift Bridge**:
when the archimedean pairing `⟨Z(m), Y⟩_arch` equals the CM zero-cycle average
`cmCycleAvg C degWt pts (divisorKudlaGreen (S m) (wt m) (vec m))` on the signature-`(d, 1)`
Hermitian ball, the Borcherds lift `cmBorcherdsLift` equals the CM average of
`borcherdsPointValue`, is strictly `U(d, 1)`-invariant under simultaneous translation of CM points
and special-divisor lattice vectors, and satisfies an explicit upper bound whenever every
`(vec m i, pts x)` has `specialCycleParam ≥ δ > 0`. -/
theorem unitaryBall_cmAvg_kudlaGreen_borcherds_eval {D G κ ι : Type*} [AddCommGroup D]
    [AddCommGroup G] {d : ℕ} (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (Y : ArithmeticDivisor D G) (f : ℤ →₀ ℝ)
    (C : Finset κ) (degWt : κ → ℝ) (pts : κ → Fin (d + 1) → ℂ)
    (hdeg : cmCycleDegree C degWt ≠ 0) (hdeg_pos : 0 < cmCycleDegree C degWt)
    (hdegWt : ∀ x ∈ C, 0 ≤ degWt x)
    (S : ℕ → Finset ι) (wt : ℕ → ι → ℝ) (vec : ℕ → ι → Fin (d + 1) → ℂ)
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    (harch : ∀ m : ℕ, cmCycleArchPairing P Z Y m =
      cmCycleAvg C degWt pts (divisorKudlaGreen (S m) (wt m) (vec m))) :
    cmBorcherdsLift P Z Y f (fun m _ ↦ cmCycleArchPairing P Z Y m) 0 =
        cmCycleAvg C degWt pts
          (borcherdsPointValue f (cmCycleArithPairing P Z Y 0) (cmCycleFinPairing P Z Y)
            (fun m ↦ divisorKudlaGreen (S m) (wt m) (vec m))) ∧
      cmCycleAvg C degWt (fun x ↦ g *ᵥ pts x)
          (borcherdsPointValue f (cmCycleArithPairing P Z Y 0) (cmCycleFinPairing P Z Y)
            (fun m ↦ divisorKudlaGreen (S m) (wt m) (fun i ↦ g *ᵥ vec m i))) =
        cmBorcherdsLift P Z Y f (fun m _ ↦ cmCycleArchPairing P Z Y m) 0 ∧
      (∀ (m : ℕ) {T₀ : ℝ}, 0 < T₀ → (∀ i ∈ S m, 0 ≤ wt m i) →
        (∀ x ∈ C, ∀ i ∈ S m,
          T₀ ≤ 2 * Real.pi * hermNormSq (vec m i) * specialCycleParam (vec m i) (pts x)) →
        cmCycleArchPairing P Z Y m ≤
          (∑ i ∈ S m, wt m i) * (Real.exp (-T₀) / T₀)) := by
  have heq : cmBorcherdsLift P Z Y f (fun m _ ↦ cmCycleArchPairing P Z Y m) 0 =
      cmCycleAvg C degWt pts
        (borcherdsPointValue f (cmCycleArithPairing P Z Y 0) (cmCycleFinPairing P Z Y)
          (fun m ↦ divisorKudlaGreen (S m) (wt m) (vec m))) := by
    rw [borcherdsCMValue_decomp C degWt pts hdeg, cmBorcherdsLift,
      borcherdsConstTerm_arithGenSeries_decomp]
    have hfn : (fun m ↦ cmCycleArchPairing P Z Y m) =
        fun m ↦ cmCycleAvg C degWt pts (divisorKudlaGreen (S m) (wt m) (vec m)) := funext harch
    rw [hfn]
  have hunit := borcherdsCMValue_divisorKudlaGreen_unitary C degWt pts S wt vec hg f
    (cmCycleArithPairing P Z Y 0) (cmCycleFinPairing P Z Y)
  refine ⟨heq, hunit.trans heq.symm, fun m T₀ hT₀ hwt hpar ↦ ?_⟩
  rw [harch m]
  exact cmCycleAvg_divisorKudlaGreen_le C pts (S m) (vec m) hdeg_pos hdegWt hwt hT₀ hpar

end FiberedAndUnitaryBallBridge

/-! ### Section 4: Closed `0`-Binder Non-Vacuity Realizations -/

section Realizations

private def scalarArakelovPairing : ArakelovPairing ℝ ℝ :=
  let mulHom : ℝ →+ ℝ →+ ℝ :=
    { toFun := fun a ↦
        { toFun := fun b ↦ a * b
          map_zero' := mul_zero a
          map_add' := mul_add a }
      map_zero' := by ext b; exact zero_mul b
      map_add' := fun a₁ a₂ ↦ by ext b; exact add_mul a₁ a₂ b }
  { finPair := mulHom
    finPair_symm := fun a b ↦ mul_comm a b
    archPair := mulHom
    archPair_symm := fun a b ↦ mul_comm a b
    genDeg := AddMonoidHom.id ℝ }

/-- **Closed `0`-Binder Realization 1 (`ℚ(i)`, `Δ = -4` Chowla–Selberg + Inert `p^2 = 9` Jet
Synthesis + Borcherds Lift)**:
simultaneously realizes `cmCycleArithPairing`, `primitiveCMJetHeight`, `cmBorcherdsLift`, and
`localSiegelDensityFn` over an explicit `ArakelovPairing ℝ ℝ` with:
- Constant term `m = 0` matching the Chowla–Selberg Faltings height `-log (2π Ω_{ℚ(i)})`;
- Inert prime-power `p^2 = 9` primitive finite height `13 * log 3 = deriv (localSiegelDensityFn 3
  1) 0 - deriv (localSiegelDensityFn 3 2) 0`, and `y → ∞` limit `13 * log 3`;
- Composite `m = 6` vanishing of `primitiveCMJetHeight` as `y → ∞`;
- Borcherds lift `f = δ_0 + δ_{-9}` converging as `y → ∞` to
  `-log (2π Ω_{ℚ(i)}) + 18 * log 3`. -/
theorem arithmetic_bhkry_imagQuad_prime_pow_realization :
    ∃ (P : ArakelovPairing ℝ ℝ) (Z : ℝ → ℕ → ArithmeticDivisor ℝ ℝ) (Y : ArithmeticDivisor ℝ ℝ)
        (f : ℤ →₀ ℝ),
      (∀ y : ℝ, cmCycleArithPairing P (Z y) Y 0 =
        -Real.log (2 * Real.pi * chowlaSelbergPeriod (-4))) ∧
      (Tendsto (primitiveCMJetHeight P (1 : ℕ →* ℝ) 1 Z Y 9) atTop (𝓝 (13 * Real.log 3))) ∧
      (13 * Real.log 3 =
        deriv (localSiegelDensityFn 3 1) 0 - deriv (localSiegelDensityFn 3 2) 0) ∧
      (Tendsto (primitiveCMJetHeight P (1 : ℕ →* ℝ) 1 Z Y 6) atTop (𝓝 0)) ∧
      (Tendsto (fun y : ℝ ↦
        cmBorcherdsLift P (Z 0) Y f
          (fun m t ↦ (1 : ℝ) * expIntegralOne (4 * Real.pi * (m : ℝ) * t)) y)
        atTop (𝓝 (-Real.log (2 * Real.pi * chowlaSelbergPeriod (-4)) + 18 * Real.log 3))) := by
  let P : ArakelovPairing ℝ ℝ := scalarArakelovPairing
  let h0 : ℝ := colmezFaltingsHeight quadGaloisAction quadCmType
    (imagQuadSpectrum (-4) isImagQuadDisc_neg_four.1.ne_zero)
  let Z : ℝ → ℕ → ArithmeticDivisor ℝ ℝ := fun y m ↦
    if m = 0 then ⟨h0, 0⟩ else ⟨krInertFiniteDegree m, kudlaGreenKernel m y⟩
  let Y : ArithmeticDivisor ℝ ℝ := ⟨1, 1⟩
  let f : ℤ →₀ ℝ := Finsupp.single (0 : ℤ) (1 : ℝ) + Finsupp.single (-9 : ℤ) (1 : ℝ)
  have hfin : ∀ y : ℝ, ∀ n > 0,
      cmCycleFinPairing P (Z y) Y n = 1 * krFiniteDegree (fun q j ↦ (krInertMult q j : ℝ)) n := by
    intro y n hn
    have hne : n ≠ 0 := hn.ne'
    have hZn : Z y n = ⟨krInertFiniteDegree n, kudlaGreenKernel n y⟩ := by
      simp only [Z, hne, ↓reduceIte]
    rw [cmCycleFinPairing_val, hZn]
    change krInertFiniteDegree n * 1 = 1 * krFiniteDegree (fun q j ↦ (krInertMult q j : ℝ)) n
    rw [mul_one, one_mul]
    rfl
  have harch : ∀ y : ℝ, ∀ n > 0,
      cmCycleArchPairing P (Z y) Y n = 1 * ((1 : ℝ) * kudlaGreenKernel n y) := by
    intro y n hn
    have hne : n ≠ 0 := hn.ne'
    have hZn : Z y n = ⟨krInertFiniteDegree n, kudlaGreenKernel n y⟩ := by
      simp only [Z, hne, ↓reduceIte]
    rw [cmCycleArchPairing_val, hZn]
    change kudlaGreenKernel n y * 1 = 1 * (1 * kudlaGreenKernel n y)
    ring
  have hcolmez : ∀ y : ℝ, cmCycleArithPairing P (Z y) Y 0 = 1 * h0 := by
    intro y
    change h0 * 1 + 0 * 1 = 1 * h0
    ring
  have hL4 : 0 < quadDirichletLZero (-4) := by
    rw [quadDirichletLZero_neg_four]; norm_num
  have hcs : ∀ y : ℝ, cmCycleArithPairing P (Z y) Y 0 =
      -Real.log (2 * Real.pi * chowlaSelbergPeriod (-4)) := fun y ↦ by
    have := (cmCycleConstantTerm_imagQuad_chowlaSelberg P (Z y) Y 1 isImagQuadDisc_neg_four.1
      hL4 quadCmType (hcolmez y)).1
    simpa using this
  have hcor := primitiveCMJetHeight_prime_pow_jet_corollary P (1 : ℕ →* ℝ) 1 Z Y 1
    (fun q j ↦ (krInertMult q j : ℝ)) (fun _ ↦ 1) hfin harch 1 quadGaloisAction quadCmType
    (imagQuadSpectrum (-4) isImagQuadDisc_neg_four.1.ne_zero) hcolmez Nat.prime_three 0
  have h9_val : ((krInertMult 3 2 : ℝ) - (krInertMult 3 1 : ℝ)) *
      ArithmeticFunction.vonMangoldt 9 = 13 * Real.log 3 := by
    have hjump := krInertMult_jump_eq_localSiegelDensityFn_zero Nat.prime_three 1
    have hden : localSiegelDensityFn 3 2 0 = 13 := by
      rw [localSiegelDensityFn_zero]; norm_num [Finset.sum_range_succ]
    have hvm : ArithmeticFunction.vonMangoldt 9 = Real.log 3 := by
      rw [show (9 : ℕ) = 3 ^ 2 by decide,
        ArithmeticFunction.vonMangoldt_apply_pow (by decide : (2 : ℕ) ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
      norm_num
    rw [hjump, hden, hvm]
  have ht9 : Tendsto (primitiveCMJetHeight P (1 : ℕ →* ℝ) 1 Z Y 9) atTop (𝓝 (13 * Real.log 3)) := by
    have h := hcor.2.2.1
    rw [show (3 : ℕ) ^ (0 + 2) = 9 by decide, one_mul, h9_val] at h
    exact h
  have hderiv9 : 13 * Real.log 3 =
      deriv (localSiegelDensityFn 3 1) 0 - deriv (localSiegelDensityFn 3 2) 0 := by
    have hd := (hcor.2.2.2.1 rfl).2
    rw [show (3 : ℕ) ^ (0 + 2) = 9 by decide, one_mul, one_mul, h9_val] at hd
    exact hd
  have ht6 : Tendsto (primitiveCMJetHeight P (1 : ℕ →* ℝ) 1 Z Y 6) atTop (𝓝 0) :=
    (primitiveCMJetHeight_nonPrimePow_envelope_and_tendsto P (1 : ℕ →* ℝ) 1 Z Y 1 _ _
      hfin harch (by decide : 1 ≤ 6) (by decide : ¬ IsPrimePow 6)).2
  have hbor := (cmBorcherdsLift_imagQuad_chowlaSelberg P (Z 0) Y f (fun _ ↦ 1) 1
    isImagQuadDisc_neg_four.1 hL4 quadCmType (hcolmez 0)).2
  have hf0 : f 0 = 1 := by simp [f]
  have hpol : polarPart f = Finsupp.single (-9 : ℤ) (1 : ℝ) := by
    ext n
    by_cases hn : n < 0
    · have hne_pos : 0 < (-n).toNat := by omega
      have hneg_eq : n = -(((-n).toNat : ℕ) : ℤ) := by omega
      have hpa : polarPart f n = f n := by
        rw [hneg_eq, polarPart_apply_of_neg f hne_pos]
      have hn0 : (0 : ℤ) ≠ n := ne_of_gt hn
      rw [hpa]
      simp [f, Finsupp.single_apply, hn0]
    · rw [polarPart_apply_of_nonneg f (not_lt.mp hn), Finsupp.single_apply]
      have hn9 : (-9 : ℤ) ≠ n := by omega
      simp [hn9]
  have hct9 : borcherdsConstTerm (polarPart f) (natExt (cmCycleFinPairing P (Z 0) Y)) =
      18 * Real.log 3 := by
    rw [hpol, borcherdsConstTerm_single, show -(-9 : ℤ) = ((9 : ℕ) : ℤ) by decide,
      natExt_natCast, one_mul]
    have h9f := hfin 0 9 (by decide)
    rw [one_mul] at h9f
    exact h9f.trans krInertFiniteDegree_nine
  rw [hf0, one_mul, one_mul, hct9] at hbor
  exact ⟨P, Z, Y, f, hcs, ht9, hderiv9, ht6, hbor⟩

/-- **Closed `0`-Binder Realization 2 (Genus-`2` Biquadratic Averaged Colmez + Split `p^2 = 4`
Jet Height)**:
instantiates the averaged Colmez constant term (`avgColmezFaltingsHeight < 0`) over all `4` CM
types of `ℚ(√-3, √-4)` alongside the split prime-power jet limit `Λ(4) = log 2` and composite
vanishing at `m = 6`. -/
theorem arithmetic_bhkry_biquadratic_avg_colmez_realization :
    ∃ (P : ArakelovPairing ℝ ℝ) (Z : ℝ → ℕ → ArithmeticDivisor ℝ ℝ)
        (Y : CmType biquadCmInv → ArithmeticDivisor ℝ ℝ) (Φ₀ : CmType biquadCmInv),
      let L := biquadSpectrum (-3) (-4) isImagQuadDisc_neg_three.1.ne_zero
        isImagQuadDisc_neg_four.1.ne_zero
      ((2 ^ biquadCmInv.genus : ℝ)⁻¹) *
          cmCycleArithPairing P (Z 0) (∑ Φ : CmType biquadCmInv, Y Φ) 0 =
        avgColmezFaltingsHeight biquadGaloisAction L ∧
      avgColmezFaltingsHeight biquadGaloisAction L < 0 ∧
      Tendsto (primitiveCMJetHeight P (1 : ℕ →* ℝ) 1 Z (Y Φ₀) 4) atTop
        (𝓝 (Real.log 2)) ∧
      Tendsto (primitiveCMJetHeight P (1 : ℕ →* ℝ) 1 Z (Y Φ₀) 6) atTop (𝓝 0) := by
  let P : ArakelovPairing ℝ ℝ := scalarArakelovPairing
  let L := biquadSpectrum (-3) (-4) isImagQuadDisc_neg_three.1.ne_zero
    isImagQuadDisc_neg_four.1.ne_zero
  obtain ⟨Φ₀⟩ := biquadCmInv.nonempty_cmType
  have hneg : avgColmezFaltingsHeight biquadGaloisAction L < 0 :=
    counterexample_unweighted_sum_without_inv_two_pow.1
  let Y' : CmType biquadCmInv → ArithmeticDivisor ℝ ℝ := fun Φ ↦
    ⟨1, colmezFaltingsHeight biquadGaloisAction Φ L⟩
  let Z' : ℝ → ℕ → ArithmeticDivisor ℝ ℝ := fun y m ↦
    if m = 0 then ⟨0, 1⟩ else ⟨krSplitFiniteDegree m, kudlaGreenKernel m y⟩
  have hY'0 : ∀ y : ℝ, ∀ Φ : CmType biquadCmInv,
      cmCycleArithPairing P (Z' y) (Y' Φ) 0 = 1 * colmezFaltingsHeight biquadGaloisAction Φ L := by
    intro y Φ
    change (0 : ℝ) * 1 + 1 * colmezFaltingsHeight biquadGaloisAction Φ L = _
    ring
  have havg' : ((2 ^ biquadCmInv.genus : ℝ)⁻¹) *
      cmCycleArithPairing P (Z' 0) (∑ Φ : CmType biquadCmInv, Y' Φ) 0 =
      avgColmezFaltingsHeight biquadGaloisAction L := by
    rw [cmCycleArithPairing_sum_right]
    change ((2 ^ biquadCmInv.genus : ℝ)⁻¹) *
        ∑ Φ : CmType biquadCmInv, cmCycleArithPairing P (Z' 0) (Y' Φ) 0 =
      ((2 ^ biquadCmInv.genus : ℝ)⁻¹) *
        ∑ Φ : CmType biquadCmInv, colmezFaltingsHeight biquadGaloisAction Φ L
    congr 1
    refine Finset.sum_congr rfl fun Φ _ ↦ ?_
    simpa using hY'0 0 Φ
  have hfin' : ∀ y : ℝ, ∀ n > 0,
      cmCycleFinPairing P (Z' y) (Y' Φ₀) n =
        1 * krFiniteDegree (fun _ j ↦ (krSplitMult j : ℝ)) n := by
    intro y n hn
    have hne : n ≠ 0 := hn.ne'
    have hZn : Z' y n = ⟨krSplitFiniteDegree n, kudlaGreenKernel n y⟩ := by
      simp only [Z', hne, ↓reduceIte]
    rw [cmCycleFinPairing_val, hZn]
    change krSplitFiniteDegree n * 1 = 1 * krFiniteDegree (fun _ j ↦ (krSplitMult j : ℝ)) n
    rw [mul_one, one_mul]
    rfl
  have harch' : ∀ y : ℝ, ∀ n > 0,
      cmCycleArchPairing P (Z' y) (Y' Φ₀) n =
        1 * (colmezFaltingsHeight biquadGaloisAction Φ₀ L * kudlaGreenKernel n y) := by
    intro y n hn
    have hne : n ≠ 0 := hn.ne'
    have hZn : Z' y n = ⟨krSplitFiniteDegree n, kudlaGreenKernel n y⟩ := by
      simp only [Z', hne, ↓reduceIte]
    rw [cmCycleArchPairing_val, hZn]
    change kudlaGreenKernel n y * colmezFaltingsHeight biquadGaloisAction Φ₀ L = _
    ring
  have hcor := primitiveCMJetHeight_prime_pow_jet_corollary P (1 : ℕ →* ℝ) 1 Z' (Y' Φ₀) 1
    (fun _ j ↦ (krSplitMult j : ℝ))
    (fun _ ↦ colmezFaltingsHeight biquadGaloisAction Φ₀ L) hfin' harch' 1
    biquadGaloisAction Φ₀ L (fun y ↦ hY'0 y Φ₀) Nat.prime_two 0
  have h4_val : (1 : ℝ) * (((krSplitMult 2 : ℝ) - (krSplitMult 1 : ℝ)) *
      ArithmeticFunction.vonMangoldt 4) = Real.log 2 := by
    have hsp := hcor.2.2.2.2.1 rfl
    rw [show (2 : ℕ) ^ (0 + 2) = 4 by decide] at hsp
    rw [hsp, one_mul, show (4 : ℕ) = 2 ^ 2 by decide,
      ArithmeticFunction.vonMangoldt_apply_pow (by decide : (2 : ℕ) ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have ht4 : Tendsto (primitiveCMJetHeight P (1 : ℕ →* ℝ) 1 Z' (Y' Φ₀) 4)
      atTop (𝓝 (Real.log 2)) := by
    have h := hcor.2.2.1
    rw [show (2 : ℕ) ^ (0 + 2) = 4 by decide, h4_val] at h
    exact h
  have ht6 : Tendsto (primitiveCMJetHeight P (1 : ℕ →* ℝ) 1 Z' (Y' Φ₀) 6) atTop (𝓝 0) :=
    (primitiveCMJetHeight_nonPrimePow_envelope_and_tendsto P (1 : ℕ →* ℝ) 1 Z' (Y' Φ₀)
      1 _ _ hfin' harch' (by decide : 1 ≤ 6) (by decide : ¬ IsPrimePow 6)).2
  exact ⟨P, Z', Y', Φ₀, havg', hneg, ht4, ht6⟩

end Realizations

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArithmeticBhkryTheorem
