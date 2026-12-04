/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge.DivisorCycleModularity
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.EisensteinStirlingMatch

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Möbius Deconvolution of BHKRY Special-Cycle Heights and Prime-Supported Height Isolation

This module synthesizes arithmetic Chow linear-functional modularity (`DivisorCycleModularity`),
character-twisted Möbius cycle deconvolution (`MobiusCycleInversion`), Cauchy/Petersson functional
bounds and Beurling–Fejér hinge majorants (`CauchyHingeMajorant`), and Euler–Mascheroni / Stirling
reciprocal hyperbola asymptotics (`UnitaryShimura.EisensteinStirlingMatch`) to isolate primitive
prime-power and prime height contributions from both holomorphic (`c₁ = 0`) and non-holomorphic
BHKRY (`Φ = Φ_hol + Φ_arch`, `c₁ ≠ 0`) generating series, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact primitive isolation via twisted Möbius deconvolution**:
   - *Non-holomorphic BHKRY Eisenstein-derivative branch (`c₁ ≠ 0`)*: for any non-holomorphic BHKRY
     forms `Φ_ℓ, E_ℓ : NonHolomorphicBhkryForm Γ k h` whose holomorphic `q`-expansion coefficients
     match `ℓ ∘ Z` and `eisensteinLogDerivSeriesCoeff χ c₀ c₁ r`, `mobiusCycleDeconv χ (ℓ ∘ Z) m`
     isolates `m^r (c₀ + c₁ Λ(m)) + mobiusCycleDeconv χ (bhkryCuspidalRemainder Φ_ℓ E_ℓ) m`.
   - *Holomorphic Eisenstein branch (`c₁ = 0`)*: for any holomorphic modular cycle series `Z` and
     `E_ℓ : ModularForm Γ k` with `c_E * twistedDivisorPowerSum χ r`, `mobiusCycleDeconv χ (ℓ ∘ Z)`
     isolates `c_E * m^r + mobiusCycleDeconv χ (cycleCuspidalRemainder ...)` with Petersson `L²`
     control (`norm_sq_weighted_deconv_holomorphic_twistedDivisorPowerSum_le_petersson`).
2. **Harmonic, divisor, and Petersson `L²` bounds on deconvolved linear forms**: Establishes exact
   divisor-cardinality and `(log M + 1)` harmonic / Basel `L²` bounds for `dualMobiusWeight`, and
   bounds weighted deconvolved sums by
   `exp(2) * B_pet * (2πM / h)^k * ∑_{n=1}^M ‖dualMobiusWeight χ w M n‖²`.
   *(Finite-`M` scaling)*: when `B_pet > 0` (non-zero cuspidal component), the Cauchy–Schwarz
   Petersson envelope grows as `O(M^{1 + k/2} log X)` for logarithmic hinge weights (and
   `O(M^{k/2})` for reciprocal weights), whereas at `B_pet = 0` (zero cuspidal remainder, e.g.
   weight `4` on `SL(2, ℤ)` where `S_4(SL(2, ℤ)) = 0`) the Petersson error vanishes identically.
3. **Stirling–Euler–Mascheroni matching and two-sided unconditional prime hinge bounds**: Matches
   reciprocal cycle heights against `L(1, χ_{-D}) (log M + γ) + Re L'(1, χ_{-D})` up to explicit
   `24 D / √M` plus Petersson error (mathematically inhabited by weight-`1` binary theta/Eisenstein
   series in `M_1(Γ_1(D))`), and specializes non-holomorphic BHKRY forms at `(0, 1, 0)` (`c₁ = 1`)
   to obtain two-sided unconditional bounds on `∑_{p ≤ M} (log(X / p))_+ log p`. The pointwise
   Petersson bounds (`norm_sq_weighted_deconv_cycle_sub_primitive_le_petersson`,
   `prime_hinge_modular_cycle_sandwich`, `prime_hinge_beurling_majorant_modular_bound`) operate
   directly on `(Φ_ℓ.holPart, E_ℓ.holPart)` under an explicit Petersson sup-envelope `hpet` (hence
   hold for arbitrary `Γ` without arithmeticity or `1`-cusp assumptions), while
   `prime_hinge_bhkry_generatingSeries_sandwich_and_beurling` consumes the fixed-archimedean-fiber
   predicate `IsNonHolomorphicBhkryGeneratingSeries Γ k h A Z` directly on `1`-cusp arithmetic
   subgroups to derive `Φ_ℓ`, `S_ℓ : CuspForm Γ k`, and `B_pet` automatically.
4. **Closed `0`-binder `SL(2, ℤ)` witnesses and `c₀ ≠ 0` drift sharpness**: Instantiates the full
   `DivisorCycleModularity → DeconvolvedHeightBound` pipeline end-to-end on `𝒮ℒ = SL(2, ℤ)` both
   for fixed-fiber non-holomorphic `c₁ = 1` (weights `4` with `S = 0, B_pet = 0` and `12` with
   `S = Δ ≠ 0`) and for holomorphic `E₄` (`c₁ = 0, c_E = 240, r = 3`), alongside `c₀ ≠ 0` composite
   drift sharpness.

## Main definitions

* `cycleCuspidalRemainder`: holomorphic cuspidal Fourier remainder `a_{ϕ_ℓ - E_ℓ}(m)`.
* `bhkryCuspidalRemainder`: cuspidal Fourier remainder `a_{Φ_ℓ.holPart - E_ℓ.holPart}(m)` for
  non-holomorphic BHKRY forms.
* `peterssonHingeError`: explicit weight-`k` Petersson cuspidal error envelope
  `√(2 e² B_pet (2πM / h)^k) * log X * M` (vanishing identically at `B_pet = 0`).

## References

* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), Theorems A & B.
* S. Chowla and A. Selberg, *On Epstein's zeta-function*, J. Reine Angew. Math. **227** (1967),
  86–110.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge
  Studies in Advanced Mathematics **97** (2007), Chapters 2 & 5.
-/

public noncomputable section

open Finset ModularForm UpperHalfPlane
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.NormRepHyperbola
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.EisensteinStirlingMatch
open scoped ArithmeticFunction.Moebius BigOperators Manifold MatrixGroups ModularForm Real

namespace PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge

/-! ### 1. Exact Primitive Isolation via Twisted Möbius Deconvolution -/

section PrimitiveCycleIsolation

private theorem dualMobiusWeight_def (χ : ℕ →* ℂ) (w : ℕ → ℂ) (M n : ℕ) :
    dualMobiusWeight χ w M n =
      ∑ d ∈ Finset.Icc 1 (M / n), w (d * n) * ((μ d : ℂ) * χ d) :=
  rfl

private theorem deconvLinearFunctional_def (w b : ℕ → ℂ) (M : ℕ) :
    deconvLinearFunctional w b M = ∑ m ∈ Finset.Icc 1 M, w m * b m :=
  rfl

private theorem posHinge_def (x : ℝ) : posHinge x = max x 0 :=
  rfl

/-- Cuspidal Fourier remainder `a_{ϕ_ℓ - E_ℓ}(m)` of a modular cycle pairing `ϕ_ℓ` relative to a
reference Eisenstein modular form `E_ℓ`. -/
@[expose]
def cycleCuspidalRemainder
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} {h : ℝ}
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (E_ℓ : ModularForm Γ k) (ℓ : CH →ₗ[ℂ] ℂ) (m : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion h (cycleModularFormLinearMap hh hΓ hZ ℓ - E_ℓ)).coeff m

/-- Pointwise identification `cycleCuspidalRemainder ... m = ℓ (Z m) - a_{E_ℓ}(m)`. -/
@[simp]
theorem cycleCuspidalRemainder_eq_sub
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} {h : ℝ}
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (E_ℓ : ModularForm Γ k) (ℓ : CH →ₗ[ℂ] ℂ) (m : ℕ) :
    cycleCuspidalRemainder hh hΓ hZ E_ℓ ℓ m =
      ℓ (Z m) - (UpperHalfPlane.qExpansion h E_ℓ).coeff m := by
  dsimp only [cycleCuspidalRemainder]
  rw [ModularForm.qExpansion_sub hh hΓ, map_sub, qExpansion_coeff_cycleModularFormLinearMap]

/-- Congruence of `mobiusCycleDeconv χ` whenever two sequences agree on all positive integers
`n ≥ 1` (independent of their values at `n = 0`). -/
theorem mobiusCycleDeconv_congr_pos {R M_mod : Type*} [CommRing R] [AddCommGroup M_mod]
    [Module R M_mod] (χ : ℕ →* R) {A₁ A₂ : ℕ → M_mod} (hA : ∀ n ≥ 1, A₁ n = A₂ n) (m : ℕ) :
    mobiusCycleDeconv χ A₁ m = mobiusCycleDeconv χ A₂ m := by
  rw [mobiusCycleDeconv_eq_antidiagonal, mobiusCycleDeconv_eq_antidiagonal]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp2 : 1 ≤ p.2 :=
    Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
  rw [hA p.2 hp2]

/-- Cuspidal Fourier remainder `a_{Φ_ℓ.holPart - E_ℓ.holPart}(m)` of a non-holomorphic BHKRY
cycle form `Φ_ℓ` relative to a non-holomorphic BHKRY Eisenstein-derivative form `E_ℓ`. -/
@[expose]
def bhkryCuspidalRemainder
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ}
    (Φ_ℓ E_ℓ : NonHolomorphicBhkryForm Γ k h) (m : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion h (Φ_ℓ.holPart - E_ℓ.holPart)).coeff m

/-- Pointwise identity `bhkryCuspidalRemainder Φ_ℓ E_ℓ m = a_m(Φ_ℓ.holPart) - a_m(E_ℓ.holPart)`
for any `h > 0`. -/
@[simp]
theorem bhkryCuspidalRemainder_eq_sub
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ} (hh : 0 < h)
    (Φ_ℓ E_ℓ : NonHolomorphicBhkryForm Γ k h) (m : ℕ) :
    bhkryCuspidalRemainder Φ_ℓ E_ℓ m =
      (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m -
        (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff m := by
  dsimp only [bhkryCuspidalRemainder]
  rw [UpperHalfPlane.qExpansion_sub
    ((UpperHalfPlane.differentiableOn_cuspFunction_ball hh Φ_ℓ.holPart_periodic
      Φ_ℓ.holPart_mdiff Φ_ℓ.holPart_bdd).analyticAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)))
    ((UpperHalfPlane.differentiableOn_cuspFunction_ball hh E_ℓ.holPart_periodic
      E_ℓ.holPart_mdiff E_ℓ.holPart_bdd).analyticAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))),
    map_sub]

/-- **Exact Primitive Isolation for Non-Holomorphic BHKRY Generating Series**: for any
non-holomorphic BHKRY cycle realization `Φ_ℓ` (`a_m(Φ_ℓ.holPart) = ℓ (Z m)`) and non-holomorphic
Eisenstein-derivative form `E_ℓ` (`a_n(E_ℓ.holPart) = eisensteinLogDerivSeriesCoeff χ c₀ c₁ r n`
for `n ≥ 1`), applying `mobiusCycleDeconv χ` to `ℓ ∘ Z` isolates
`m^r (c₀ + c₁ Λ(m)) + mobiusCycleDeconv χ (bhkryCuspidalRemainder Φ_ℓ E_ℓ) m` for every `m ≥ 1`. -/
theorem mobiusCycleDeconv_modular_cycle_eq_primitive_add_cusp
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ} (hh : 0 < h)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH} (ℓ : CH →ₗ[ℂ] ℂ)
    (Φ_ℓ E_ℓ : NonHolomorphicBhkryForm Γ k h)
    (hΦ : ∀ m : ℕ, (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m))
    (χ : ℕ →* ℂ) (c₀ c₁ : ℂ) (r : ℕ)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n =
        eisensteinLogDerivSeriesCoeff χ c₀ c₁ r n)
    {m : ℕ} (hm : 1 ≤ m) :
    mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m =
      (m : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt m : ℂ)) +
        mobiusCycleDeconv χ (bhkryCuspidalRemainder Φ_ℓ E_ℓ) m := by
  have hsplit : ∀ n ≥ 1, ℓ (Z n) =
      (eisensteinLogDerivSeriesCoeff χ c₀ c₁ r + bhkryCuspidalRemainder Φ_ℓ E_ℓ) n := by
    intro n hn
    rw [Pi.add_apply, bhkryCuspidalRemainder_eq_sub hh, hΦ n, hE n hn, add_sub_cancel]
  rw [mobiusCycleDeconv_congr_pos χ hsplit m, mobiusCycleDeconv_add,
    mobiusCycleDeconv_eisensteinLogDerivSeriesCoeff χ c₀ c₁ r hm]

/-- Holomorphic Eisenstein specialization (`c₁ = 0`, `twistedDivisorPowerSum χ r`): twisted Möbius
deconvolution isolates `c₀ * m^r + mobiusCycleDeconv χ a_cusp m` for every `m ≥ 1`. -/
theorem mobiusCycleDeconv_modular_cycle_twistedDivisorPowerSum
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} {h : ℝ}
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (E_ℓ : ModularForm Γ k) (ℓ : CH →ₗ[ℂ] ℂ)
    (χ : ℕ →* ℂ) (c₀ : ℂ) (r : ℕ)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ).coeff n = c₀ * twistedDivisorPowerSum χ r n)
    {m : ℕ} (hm : 1 ≤ m) :
    mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m =
      c₀ * (m : ℂ) ^ r +
        mobiusCycleDeconv χ (cycleCuspidalRemainder hh hΓ hZ E_ℓ ℓ) m := by
  have hsplit : ∀ n ≥ 1, ℓ (Z n) =
      ((c₀ • twistedDivisorPowerSum χ r) + cycleCuspidalRemainder hh hΓ hZ E_ℓ ℓ) n := by
    intro n hn
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cycleCuspidalRemainder_eq_sub, hE n hn,
      add_sub_cancel]
  rw [mobiusCycleDeconv_congr_pos χ hsplit m, mobiusCycleDeconv_add, mobiusCycleDeconv_smul,
    mobiusCycleDeconv_twistedDivisorPowerSum χ r hm, smul_eq_mul]

end PrimitiveCycleIsolation

/-! ### 2. Harmonic, Divisor, and Basel Bounds on `dualMobiusWeight` & Petersson `L²` Control -/

section DualWeightAndPeterssonBounds

/-- Sharp elementary harmonic bound `∑_{n=1}^M 1 / n ≤ log M + 1` together with the two-sided
Euler–Mascheroni harmonic asymptotic for every `M ≥ 1`. -/
theorem sum_Icc_one_div_le_log_add_one {M : ℕ} (hM : 1 ≤ M) :
    (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ≤ Real.log (M : ℝ) + 1) ∧
      (Real.log (M : ℝ) + Real.eulerMascheroniConstant ≤
          ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ∧
        ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ≤
          Real.log (M : ℝ) + Real.eulerMascheroniConstant + 1 / (M : ℝ)) := by
  refine ⟨?_, ?_⟩
  · refine Nat.le_induction ?_ ?_ M hM
    · simp
    · intro k hk ih
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hfr : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hk1_pos.ne']
          ring
        linarith
      linarith
  · have hd := HarmonicStirlingRem.harmonic_defect_bounds hM
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩

/-- Exact divisor-count reciprocity `∑_{n=1}^M ⌊M / n⌋ = ∑_{m=1}^M d(m)` and harmonic upper bound
`∑_{n=1}^M ⌊M / n⌋ ≤ M (log M + 1)` for `M ≥ 1`. -/
theorem sum_Icc_div_eq_sum_divisors_card_and_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ n ∈ Finset.Icc 1 M, ((M / n : ℕ) : ℝ) =
        ∑ m ∈ Finset.Icc 1 M, (m.divisors.card : ℝ)) ∧
      ∑ n ∈ Finset.Icc 1 M, ((M / n : ℕ) : ℝ) ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  refine ⟨?_, ?_⟩
  · norm_cast
    have h1 : ∑ n ∈ Finset.Icc 1 M, M / n =
        ∑ n ∈ Finset.Icc 1 M, ∑ _d ∈ Finset.Icc 1 (M / n), 1 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [Nat.card_Icc]
    have h2 : ∑ m ∈ Finset.Icc 1 M, m.divisors.card =
        ∑ m ∈ Finset.Icc 1 M, ∑ _d ∈ m.divisors, 1 := by simp
    rw [h1, h2, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun ⟨n, d⟩ _ ↦ ⟨d * n, n⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨n, d⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
      obtain ⟨⟨hn1, _⟩, hd1, hdM⟩ := h
      exact ⟨⟨Nat.mul_pos hd1 hn1, (Nat.le_div_iff_mul_le hn1).mp hdM⟩,
        ⟨d, mul_comm d n⟩, (Nat.mul_pos hd1 hn1).ne'⟩
    · rintro ⟨n₁, d₁⟩ _ ⟨n₂, d₂⟩ h₂ heq
      simp only [Sigma.mk.injEq] at heq
      obtain ⟨hmul, rfl⟩ := heq
      have hn_pos : 0 < n₁ := (Finset.mem_Icc.mp (Finset.mem_sigma.mp h₂).1).1
      obtain rfl : d₁ = d₂ := Nat.eq_of_mul_eq_mul_right hn_pos hmul
      rfl
    · rintro ⟨m, n⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
      obtain ⟨⟨hm1, hmM⟩, ⟨hdvd, _⟩⟩ := h
      have hn_pos : 0 < n := Nat.pos_of_dvd_of_pos hdvd hm1
      refine ⟨⟨n, m / n⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨⟨hn_pos, (Nat.le_of_dvd hm1 hdvd).trans hmM⟩,
          Nat.div_pos (Nat.le_of_dvd hm1 hdvd) hn_pos, Nat.div_le_div_right hmM⟩
      · simp [Nat.div_mul_cancel hdvd]
  · calc ∑ n ∈ Finset.Icc 1 M, ((M / n : ℕ) : ℝ)
      _ ≤ ∑ n ∈ Finset.Icc 1 M, (M : ℝ) * ((1 : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
          rw [mul_one_div, le_div_iff₀ hn_pos]
          exact_mod_cast Nat.div_mul_le_self M n
      _ = (M : ℝ) * ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_div_le_log_add_one hM).1 (Nat.cast_nonneg M)

/-- Elementary telescoping Basel upper bound `∑_{n=1}^M 1 / n² ≤ 2` for all `M : ℕ`. -/
theorem sum_Icc_one_div_sq_le_two (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · suffices hstrong : ∀ N : ℕ, 1 ≤ N →
        ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) by
      have h1 := hstrong M (Nat.pos_of_ne_zero hM0)
      have hpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith
    intro N hN
    refine Nat.le_induction ?_ ?_ N hN
    · norm_num
    · intro k hk ih
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have htele : 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
            1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
        rw [hdiff, one_div_le_one_div (sq_pos_of_pos hk1_pos) (mul_pos hk_pos hk1_pos)]
        push_cast
        nlinarith
      linarith

/-- Pointwise bound `‖dualMobiusWeight χ w M n‖ ≤ W * ⌊M / n⌋` under `‖χ(d)‖ ≤ 1` (`d ≥ 1`) and
`‖w(m)‖ ≤ W` (`1 ≤ m ≤ M`). -/
theorem norm_dualMobiusWeight_le {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1)
    {w : ℕ → ℂ} {W : ℝ} {M : ℕ} (hw : ∀ m ∈ Finset.Icc 1 M, ‖w m‖ ≤ W)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖dualMobiusWeight χ w M n‖ ≤ W * ((M / n : ℕ) : ℝ) := by
  rw [dualMobiusWeight_def]
  calc ‖∑ d ∈ Finset.Icc 1 (M / n), w (d * n) * ((μ d : ℂ) * χ d)‖
    _ ≤ ∑ d ∈ Finset.Icc 1 (M / n), ‖w (d * n) * ((μ d : ℂ) * χ d)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 (M / n), W := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
        have hdn_mem : d * n ∈ Finset.Icc 1 M :=
          Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hn, (Nat.le_div_iff_mul_le hn).mp hdM⟩
        have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hχd := hχ d hd1
        have hprod : ‖(μ d : ℂ) * χ d‖ ≤ 1 := by
          rw [norm_mul]
          nlinarith [norm_nonneg (χ d)]
        rw [norm_mul]
        calc ‖w (d * n)‖ * ‖(μ d : ℂ) * χ d‖
          _ ≤ ‖w (d * n)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
          _ = ‖w (d * n)‖ := mul_one _
          _ ≤ W := hw (d * n) hdn_mem
    _ = W * ((M / n : ℕ) : ℝ) := by
        simp [Nat.card_Icc, mul_comm]

/-- **Explicit `L¹`, Harmonic `(log M + 1)` `L²`, and Basel `L²` Bounds on `dualMobiusWeight`**:
for any unit-bounded twist `χ` and weights `‖w(m)‖ ≤ W` on `[1, M]` (`M ≥ 1`; `0 ≤ W` is derived
automatically from `hw` at `m = 1`):
1. `∑_{n=1}^M ‖dualMobiusWeight χ w M n‖ ≤ W * M * (log M + 1)`;
2. `∑_{n=1}^M ‖dualMobiusWeight χ w M n‖² ≤ W² * M² * (log M + 1)`;
3. `∑_{n=1}^M ‖dualMobiusWeight χ w M n‖² ≤ 2 * W² * M²`. -/
theorem sum_norm_and_sq_dualMobiusWeight_le {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1)
    {w : ℕ → ℂ} {W : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hw : ∀ m ∈ Finset.Icc 1 M, ‖w m‖ ≤ W) :
    (∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ ≤
        W * (M : ℝ) * (Real.log (M : ℝ) + 1)) ∧
      (∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ ^ 2 ≤
          W ^ 2 * (M : ℝ) ^ 2 * (Real.log (M : ℝ) + 1)) ∧
      (∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ ^ 2 ≤
          2 * W ^ 2 * (M : ℝ) ^ 2) := by
  have hW : 0 ≤ W := (norm_nonneg (w 1)).trans (hw 1 (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩))
  have hdiv_sum := (sum_Icc_div_eq_sum_divisors_card_and_le hM).2
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖
      _ ≤ ∑ n ∈ Finset.Icc 1 M, W * ((M / n : ℕ) : ℝ) :=
          Finset.sum_le_sum fun n hn ↦ norm_dualMobiusWeight_le hχ hw (Finset.mem_Icc.mp hn).1
      _ = W * ∑ n ∈ Finset.Icc 1 M, ((M / n : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ W * ((M : ℝ) * (Real.log (M : ℝ) + 1)) := mul_le_mul_of_nonneg_left hdiv_sum hW
      _ = W * (M : ℝ) * (Real.log (M : ℝ) + 1) := by ring
  · calc ∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ ^ 2
      _ ≤ ∑ n ∈ Finset.Icc 1 M, (W * ((M / n : ℕ) : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (norm_nonneg _)
            (norm_dualMobiusWeight_le hχ hw (Finset.mem_Icc.mp hn).1) 2
      _ ≤ ∑ n ∈ Finset.Icc 1 M, W ^ 2 * (M : ℝ) * ((M / n : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have hle_M : ((M / n : ℕ) : ℝ) ≤ (M : ℝ) := mod_cast Nat.div_le_self M n
          calc (W * ((M / n : ℕ) : ℝ)) ^ 2
            _ = (W ^ 2 * ((M / n : ℕ) : ℝ)) * ((M / n : ℕ) : ℝ) := by ring
            _ ≤ (W ^ 2 * ((M / n : ℕ) : ℝ)) * (M : ℝ) :=
                mul_le_mul_of_nonneg_left hle_M (by positivity)
            _ = W ^ 2 * (M : ℝ) * ((M / n : ℕ) : ℝ) := by ring
      _ = W ^ 2 * (M : ℝ) * ∑ n ∈ Finset.Icc 1 M, ((M / n : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ W ^ 2 * (M : ℝ) * ((M : ℝ) * (Real.log (M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hdiv_sum (by positivity)
      _ = W ^ 2 * (M : ℝ) ^ 2 * (Real.log (M : ℝ) + 1) := by ring
  · calc ∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ ^ 2
      _ ≤ ∑ n ∈ Finset.Icc 1 M, (W * ((M : ℝ) / (n : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
          have hq : ((M / n : ℕ) : ℝ) ≤ (M : ℝ) / (n : ℝ) :=
            (le_div_iff₀ hn_pos).mpr (by exact_mod_cast Nat.div_mul_le_self M n)
          exact (norm_dualMobiusWeight_le hχ hw (Finset.mem_Icc.mp hn).1).trans
            (mul_le_mul_of_nonneg_left hq hW)
      _ = W ^ 2 * (M : ℝ) ^ 2 * ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ W ^ 2 * (M : ℝ) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_div_sq_le_two M) (by positivity)
      _ = 2 * W ^ 2 * (M : ℝ) ^ 2 := by ring

/-- **Reciprocal-Weight `(log M + 1)²` `L²` Bound**: for reciprocal weights `‖w(m)‖ ≤ W / m` on
`[1, M]` (`M : ℕ`, `W ≥ 0`), `∑_{n=1}^M ‖dualMobiusWeight χ w M n‖² ≤ 2 W² (log M + 1)²`. -/
theorem sum_norm_sq_dualMobiusWeight_reciprocal_le {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1)
    {w : ℕ → ℂ} {W : ℝ} (hW : 0 ≤ W) {M : ℕ}
    (hw : ∀ m ∈ Finset.Icc 1 M, ‖w m‖ ≤ W / (m : ℝ)) :
    ∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ ^ 2 ≤
      2 * W ^ 2 * (Real.log (M : ℝ) + 1) ^ 2 := by
  have hpt : ∀ n ∈ Finset.Icc 1 M,
      ‖dualMobiusWeight χ w M n‖ ≤ (W / (n : ℝ)) * (Real.log (M : ℝ) + 1) := by
    intro n hn
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
    have hMn1 : 1 ≤ M / n := Nat.div_pos hnM hn1
    rw [dualMobiusWeight_def]
    calc ‖∑ d ∈ Finset.Icc 1 (M / n), w (d * n) * ((μ d : ℂ) * χ d)‖
      _ ≤ ∑ d ∈ Finset.Icc 1 (M / n), (W / (n : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
          obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
          have hdn_mem : d * n ∈ Finset.Icc 1 M :=
            Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hn1, (Nat.le_div_iff_mul_le hn1).mp hdM⟩
          have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hprod : ‖(μ d : ℂ) * χ d‖ ≤ 1 := by
            rw [norm_mul]; nlinarith [hχ d hd1, norm_nonneg (χ d)]
          rw [norm_mul]
          calc ‖w (d * n)‖ * ‖(μ d : ℂ) * χ d‖
            _ ≤ ‖w (d * n)‖ := mul_le_of_le_one_right (norm_nonneg _) hprod
            _ ≤ W / ((d * n : ℕ) : ℝ) := hw (d * n) hdn_mem
            _ = (W / (n : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by push_cast; ring
      _ = (W / (n : ℝ)) * ∑ d ∈ Finset.Icc 1 (M / n), (1 : ℝ) / (d : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (W / (n : ℝ)) * (Real.log ((M / n : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_div_le_log_add_one hMn1).1 (by positivity)
      _ ≤ (W / (n : ℝ)) * (Real.log (M : ℝ) + 1) := by
          have hlm : Real.log ((M / n : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hMn1) (mod_cast Nat.div_le_self M n)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc ∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ ^ 2
    _ ≤ ∑ n ∈ Finset.Icc 1 M, ((W / (n : ℝ)) * (Real.log (M : ℝ) + 1)) ^ 2 :=
        Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt n hn) 2
    _ = W ^ 2 * (Real.log (M : ℝ) + 1) ^ 2 * ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ W ^ 2 * (Real.log (M : ℝ) + 1) ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left (sum_Icc_one_div_sq_le_two M) (by positivity)
    _ = 2 * W ^ 2 * (Real.log (M : ℝ) + 1) ^ 2 := by ring

/-- **Petersson `L²` Bound on Weighted Deconvolved Non-Holomorphic BHKRY Cycle Sums**: for any
non-holomorphic BHKRY forms `Φ_ℓ, E_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h` whose holomorphic
`q`-expansion coefficients match `ℓ ∘ Z` and `eisensteinLogDerivSeriesCoeff χ c₀ c₁ r` (`n ≥ 1`),
and whose holomorphic cuspidal difference `Φ_ℓ.holPart - E_ℓ.holPart` satisfies the Petersson
sup-envelope `≤ B_pet` (as supplied by
`DivisorCycleModularity.nonHolomorphic_cycle_pairing_eisensteinLogDeriv_hecke_bound` or
`nonHolomorphic_bhkryGeneratingSeries_eisensteinLogDeriv_cusp_hecke_bound`), any weighted linear
form against `mobiusCycleDeconv χ (ℓ ∘ Z) m - m^r (c₀ + c₁ Λ(m))` is bounded in `L²` by
`exp(2) * B_pet * (2πM / h)^k * ∑_{n=1}^M ‖dualMobiusWeight χ w M n‖²`. Because the proof uses only
the holomorphic parts `(Φ_ℓ.holPart, E_ℓ.holPart)` together with `hpet`, `Γ` needs no arithmeticity
or cusp-count hypothesis here. -/
theorem norm_sq_weighted_deconv_cycle_sub_primitive_le_petersson
    {k : ℕ} {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)}
    {h B_pet : ℝ} (hh : 0 < h)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH} (ℓ : CH →ₗ[ℂ] ℂ)
    (Φ_ℓ E_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h)
    (hΦ : ∀ m : ℕ, (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m))
    (χ : ℕ →* ℂ) (c₀ c₁ : ℂ) (r : ℕ)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n =
        eisensteinLogDerivSeriesCoeff χ c₀ c₁ r n)
    (hpet : ∀ τ : ℍ, ‖UpperHalfPlane.petersson (k : ℤ)
      (Φ_ℓ.holPart - E_ℓ.holPart) (Φ_ℓ.holPart - E_ℓ.holPart) τ‖ ≤ B_pet)
    (w : ℕ → ℂ) {M : ℕ} (hM : 1 ≤ M) :
    ‖∑ m ∈ Finset.Icc 1 M,
        w m * (mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m -
          (m : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt m : ℂ)))‖ ^ 2 ≤
      Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k *
        ∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ ^ 2 := by
  have hsum_eq : ∑ m ∈ Finset.Icc 1 M,
        w m * (mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m -
          (m : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt m : ℂ))) =
      deconvLinearFunctional w
          (mobiusCycleDeconv χ (fun n ↦ (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff n)) M -
        deconvLinearFunctional w
          (mobiusCycleDeconv χ (fun n ↦ (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n)) M := by
    rw [deconvLinearFunctional_def, deconvLinearFunctional_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hZ_eq : mobiusCycleDeconv χ (fun n ↦ (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff n) m =
        mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m :=
      mobiusCycleDeconv_congr_pos χ (fun n _ ↦ hΦ n) m
    have hE_eq : mobiusCycleDeconv χ (fun n ↦ (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n) m =
        (m : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt m : ℂ)) :=
      (mobiusCycleDeconv_congr_pos χ hE m).trans
        (mobiusCycleDeconv_eisensteinLogDerivSeriesCoeff χ c₀ c₁ r hm1)
    rw [hZ_eq, hE_eq, mul_sub]
  rw [hsum_eq]
  exact norm_sq_deconvLinearFunctional_sub_le_petersson χ w hh
    Φ_ℓ.holPart_periodic Φ_ℓ.holPart_mdiff Φ_ℓ.holPart_bdd
    E_ℓ.holPart_periodic E_ℓ.holPart_mdiff E_ℓ.holPart_bdd k hpet hM

/-- **Petersson `L²` Bound on Weighted Deconvolved Holomorphic Eisenstein Cycle Sums (`c₁ = 0`)**:
connects the genuine holomorphic branch (`cycle_pairing_twistedDivisorPowerSum_hecke_bound`,
inhabited on `SL(2, ℤ)` by `E₄`, `E₆`, and `E₁₂ + Δ`) directly to weighted Möbius deconvolution
bounds against `c_E * m^r`. -/
theorem norm_sq_weighted_deconv_holomorphic_twistedDivisorPowerSum_le_petersson
    {k : ℕ} {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.HasDetOne]
    {h B_pet : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ (k : ℤ) h Z)
    (E_ℓ : ModularForm Γ (k : ℤ)) (ℓ : CH →ₗ[ℂ] ℂ)
    (χ : ℕ →* ℂ) (c_E : ℂ) (r : ℕ)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ).coeff n = c_E * twistedDivisorPowerSum χ r n)
    (hpet : ∀ τ : ℍ, ‖UpperHalfPlane.petersson (k : ℤ)
      ((cycleModularFormLinearMap hh hΓ hZ ℓ : ℍ → ℂ) - E_ℓ)
      ((cycleModularFormLinearMap hh hΓ hZ ℓ : ℍ → ℂ) - E_ℓ) τ‖ ≤ B_pet)
    (w : ℕ → ℂ) {M : ℕ} (hM : 1 ≤ M) :
    ‖∑ m ∈ Finset.Icc 1 M,
        w m * (mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m - c_E * (m : ℂ) ^ r)‖ ^ 2 ≤
      Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k *
        ∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight χ w M n‖ ^ 2 := by
  have hE_log : ∀ n ≥ 1, (UpperHalfPlane.qExpansion h E_ℓ).coeff n =
      eisensteinLogDerivSeriesCoeff χ c_E 0 r n := fun n hn ↦ by
    have h1 : eisensteinLogDerivSeriesCoeff χ c_E 0 r n =
        ∑ d ∈ n.divisors, χ d • (((n / d : ℕ) : ℂ) ^ r *
          (c_E + 0 * (ArithmeticFunction.vonMangoldt (n / d) : ℂ))) := rfl
    have h2 : twistedDivisorPowerSum χ r n =
        ∑ d ∈ n.divisors, χ d • ((n / d : ℕ) : ℂ) ^ r := rfl
    rw [hE n hn, h1, h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [zero_mul, add_zero, smul_eq_mul]; ring
  have hbase := norm_sq_weighted_deconv_cycle_sub_primitive_le_petersson hh ℓ
    (NonHolomorphicBhkryForm.ofModularForm hh hΓ (cycleModularFormLinearMap hh hΓ hZ ℓ))
    (NonHolomorphicBhkryForm.ofModularForm hh hΓ E_ℓ)
    (fun m ↦ qExpansion_coeff_cycleModularFormLinearMap hh hΓ hZ ℓ m)
    χ c_E 0 r hE_log hpet w hM
  simpa only [zero_mul, add_zero, mul_comm c_E] using hbase

/-- **Explicit Sup-Norm + Harmonic/Basel Corollary** for weighted deconvolved non-holomorphic BHKRY
cycle sums (`0 ≤ B_pet` and `0 ≤ W` are derived automatically from `hpet` and `hw` at `m = 1`). -/
theorem norm_weighted_deconv_cycle_sub_primitive_le_sup
    {k : ℕ} {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)}
    {h B_pet W : ℝ} (hh : 0 < h)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH} (ℓ : CH →ₗ[ℂ] ℂ)
    (Φ_ℓ E_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h)
    (hΦ : ∀ m : ℕ, (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m))
    {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1) (c₀ c₁ : ℂ) (r : ℕ)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n =
        eisensteinLogDerivSeriesCoeff χ c₀ c₁ r n)
    (hpet : ∀ τ : ℍ, ‖UpperHalfPlane.petersson (k : ℤ)
      (Φ_ℓ.holPart - E_ℓ.holPart) (Φ_ℓ.holPart - E_ℓ.holPart) τ‖ ≤ B_pet)
    {w : ℕ → ℂ} {M : ℕ} (hM : 1 ≤ M) (hw : ∀ m ∈ Finset.Icc 1 M, ‖w m‖ ≤ W) :
    (‖∑ m ∈ Finset.Icc 1 M,
          w m * (mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m -
            (m : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt m : ℂ)))‖ ^ 2 ≤
        Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k *
          (W ^ 2 * (M : ℝ) ^ 2 * (Real.log (M : ℝ) + 1))) ∧
      (‖∑ m ∈ Finset.Icc 1 M,
          w m * (mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m -
            (m : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt m : ℂ)))‖ ^ 2 ≤
        2 * Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k * W ^ 2 * (M : ℝ) ^ 2) := by
  have hB : 0 ≤ B_pet := (norm_nonneg _).trans (hpet UpperHalfPlane.I)
  have hbase := norm_sq_weighted_deconv_cycle_sub_primitive_le_petersson
    hh ℓ Φ_ℓ E_ℓ hΦ χ c₀ c₁ r hE hpet w hM
  obtain ⟨_, hlog_bd, hbasel_bd⟩ := sum_norm_and_sq_dualMobiusWeight_le hχ hM hw
  have hpref_nn : 0 ≤ Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k := by positivity
  exact ⟨hbase.trans (mul_le_mul_of_nonneg_left hlog_bd hpref_nn),
    (hbase.trans (mul_le_mul_of_nonneg_left hbasel_bd hpref_nn)).trans_eq (by ring)⟩

end DualWeightAndPeterssonBounds

/-! ### 3. Stirling–Euler–Mascheroni Asymptotics and Two-Sided Prime Hinge Isolation -/

section StirlingAndPrimeHingeSandwich

/-- **Reciprocal BHKRY Cycle Height Stirling–Euler–Mascheroni Asymptotic**: for any negative
fundamental discriminant `-D` and modular cycle generating series `Z : ℕ → CH` whose Eisenstein
component `E_ℓ` has real `q`-expansion coefficients `normRepCount D hD m` (`m ≥ 1`) and Petersson
sup-envelope `≤ B_pet` on `ϕ_ℓ - E_ℓ`, the reciprocal cycle sum `∑_{m=1}^M Re(ℓ(Z(m))) / m`
matches `L(1, χ_{-D}) (log M + γ) + Re L'(1, χ_{-D})` up to `24 D / √M` plus explicit Petersson
cuspidal error. Mathematically, this template is inhabited by weight-`1` binary theta/Eisenstein
series in `M_1(Γ_1(D))` (e.g. `(1/4) θ(2τ)²` at `D = 4`); the compiled `0`-binder witnesses below
instantiate the level-`1` `SL(2, ℤ)` non-holomorphic `c₁ = 1` and holomorphic `E₄` branches. -/
theorem abs_reciprocal_cycle_height_sub_stirling_le
    {k : ℕ} {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.HasDetOne]
    {h B_pet : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ (k : ℤ) h Z)
    (E_ℓ : ModularForm Γ (k : ℤ)) (ℓ : CH →ₗ[ℂ] ℂ)
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hE_re : ∀ m ≥ 1, ((UpperHalfPlane.qExpansion h E_ℓ).coeff m).re = normRepCount D hD m)
    (hpet : ∀ τ : ℍ, ‖UpperHalfPlane.petersson (k : ℤ)
      ((cycleModularFormLinearMap hh hΓ hZ ℓ : ℍ → ℂ) - E_ℓ)
      ((cycleModularFormLinearMap hh hΓ hZ ℓ : ℍ → ℂ) - E_ℓ) τ‖ ≤ B_pet)
    {M : ℕ} (hM : 1 ≤ M) :
    let _inst : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    |(∑ m ∈ Finset.Icc 1 M, (ℓ (Z m)).re / (m : ℝ)) -
        (((_root_.UnitaryShimura.quadChar D hD).LFunction 1).re *
            (Real.log (M : ℝ) + Real.eulerMascheroniConstant) +
          (deriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re)| ≤
      24 * (D : ℝ) / Real.sqrt (M : ℝ) +
        Real.sqrt (2 * Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k) := by
  intro _inst
  have _ : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
  set Δ_form : ModularForm Γ (k : ℤ) := cycleModularFormLinearMap hh hΓ hZ ℓ - E_ℓ
  have hsplit : (∑ m ∈ Finset.Icc 1 M, (ℓ (Z m)).re / (m : ℝ)) =
      (∑ m ∈ Finset.Icc 1 M, normRepCount D hD m / (m : ℝ)) +
        ∑ m ∈ Finset.Icc 1 M, ((UpperHalfPlane.qExpansion h Δ_form).coeff m).re / (m : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hrem := cycleCuspidalRemainder_eq_sub hh hΓ hZ E_ℓ ℓ m
    have hdef : cycleCuspidalRemainder hh hΓ hZ E_ℓ ℓ m =
        (UpperHalfPlane.qExpansion h Δ_form).coeff m := rfl
    rw [hdef] at hrem
    have hre : (ℓ (Z m)).re = normRepCount D hD m +
        ((UpperHalfPlane.qExpansion h Δ_form).coeff m).re := by
      have h1 := congrArg Complex.re hrem
      rw [Complex.sub_re, hE_re m hm1] at h1
      linarith
    rw [hre, add_div]
  have hmain := EisensteinStirlingMatch.normRepCount_div_sum_bound D hD hM
  dsimp only at hmain
  have hcusp_sq : (∑ m ∈ Finset.Icc 1 M,
        |((UpperHalfPlane.qExpansion h Δ_form).coeff m).re| / (m : ℝ)) ^ 2 ≤
      2 * Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    let y : ℝ := h / (2 * Real.pi * (M : ℝ))
    have hy : 0 < y := by positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M)
      (fun m ↦ ((1 : ℝ) / (m : ℝ)) * Real.exp (2 * Real.pi * (m : ℝ) * y / h))
      (fun m ↦ ‖(UpperHalfPlane.qExpansion h Δ_form).coeff m‖ *
        Real.exp (-(2 * Real.pi * (m : ℝ) * y / h)))
    have hdom : ∑ m ∈ Finset.Icc 1 M,
        |((UpperHalfPlane.qExpansion h Δ_form).coeff m).re| / (m : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 M,
          (((1 : ℝ) / (m : ℝ)) * Real.exp (2 * Real.pi * (m : ℝ) * y / h)) *
            (‖(UpperHalfPlane.qExpansion h Δ_form).coeff m‖ *
              Real.exp (-(2 * Real.pi * (m : ℝ) * y / h))) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hexp : Real.exp (2 * Real.pi * (m : ℝ) * y / h) *
          Real.exp (-(2 * Real.pi * (m : ℝ) * y / h)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hre_le := Complex.abs_re_le_norm ((UpperHalfPlane.qExpansion h Δ_form).coeff m)
      calc |((UpperHalfPlane.qExpansion h Δ_form).coeff m).re| / (m : ℝ)
        _ ≤ ‖(UpperHalfPlane.qExpansion h Δ_form).coeff m‖ / (m : ℝ) :=
            div_le_div_of_nonneg_right hre_le (Nat.cast_nonneg m)
        _ = ((1 : ℝ) / (m : ℝ)) * ‖(UpperHalfPlane.qExpansion h Δ_form).coeff m‖ * 1 := by ring
        _ = (((1 : ℝ) / (m : ℝ)) * Real.exp (2 * Real.pi * (m : ℝ) * y / h)) *
              (‖(UpperHalfPlane.qExpansion h Δ_form).coeff m‖ *
                Real.exp (-(2 * Real.pi * (m : ℝ) * y / h))) := by rw [← hexp]; ring
    have hw_le : ∑ m ∈ Finset.Icc 1 M,
        (((1 : ℝ) / (m : ℝ)) * Real.exp (2 * Real.pi * (m : ℝ) * y / h)) ^ 2 ≤
        2 * Real.exp 2 := by
      calc ∑ m ∈ Finset.Icc 1 M,
            (((1 : ℝ) / (m : ℝ)) * Real.exp (2 * Real.pi * (m : ℝ) * y / h)) ^ 2
        _ ≤ ∑ m ∈ Finset.Icc 1 M, Real.exp 2 * ((1 : ℝ) / (m : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hmM : (m : ℝ) ≤ (M : ℝ) := mod_cast (Finset.mem_Icc.mp hm).2
            have hy_val : 2 * Real.pi * (m : ℝ) * y / h = (m : ℝ) / (M : ℝ) := by
              dsimp [y]; field_simp [hh.ne', Real.pi_ne_zero, hM_pos.ne']
            have hexp_le : Real.exp (2 * Real.pi * (m : ℝ) * y / h) ^ 2 ≤ Real.exp 2 := by
              rw [sq, ← Real.exp_add, hy_val]
              exact Real.exp_le_exp.mpr (by linarith [(div_le_one hM_pos).mpr hmM])
            calc (((1 : ℝ) / (m : ℝ)) * Real.exp (2 * Real.pi * (m : ℝ) * y / h)) ^ 2
              _ = Real.exp (2 * Real.pi * (m : ℝ) * y / h) ^ 2 * ((1 : ℝ) / (m : ℝ) ^ 2) := by ring
              _ ≤ Real.exp 2 * ((1 : ℝ) / (m : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_right hexp_le (by positivity)
        _ = Real.exp 2 * ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp 2 * 2 :=
            mul_le_mul_of_nonneg_left (sum_Icc_one_div_sq_le_two M) (Real.exp_nonneg 2)
        _ = 2 * Real.exp 2 := by ring
    have hbessel : ∑ m ∈ Finset.Icc 1 M,
        (‖(UpperHalfPlane.qExpansion h Δ_form).coeff m‖ *
          Real.exp (-(2 * Real.pi * (m : ℝ) * y / h))) ^ 2 ≤
        B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k := by
      have hsub : ∑ m ∈ Finset.Icc 1 M,
          (‖(UpperHalfPlane.qExpansion h Δ_form).coeff m‖ *
            Real.exp (-(2 * Real.pi * (m : ℝ) * y / h))) ^ 2 ≤
          ∑ m ∈ Finset.range (M + 1),
            ‖(UpperHalfPlane.qExpansion h Δ_form).coeff m‖ ^ 2 *
              Real.exp (-(4 * Real.pi * (m : ℝ) * y / h)) := by
        have hcongr : ∑ m ∈ Finset.Icc 1 M,
            (‖(UpperHalfPlane.qExpansion h Δ_form).coeff m‖ *
              Real.exp (-(2 * Real.pi * (m : ℝ) * y / h))) ^ 2 =
            ∑ m ∈ Finset.Icc 1 M,
              ‖(UpperHalfPlane.qExpansion h Δ_form).coeff m‖ ^ 2 *
                Real.exp (-(4 * Real.pi * (m : ℝ) * y / h)) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
        rw [hcongr]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2))
          fun _ _ _ ↦ by positivity
      have hline := UpperHalfPlane.sum_range_norm_sq_qExpansion_coeff_mul_exp_le hh
        (SlashInvariantFormClass.periodic_comp_ofComplex Δ_form hΓ)
        (ModularFormClass.holo Δ_form) (ModularFormClass.bdd_at_infty Δ_form) hy (M + 1)
      have hpt_pet : ∀ x : ℝ, ‖Δ_form ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2 ≤
          B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k := by
        intro x
        let τ : ℍ := ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩
        have hp : ‖UpperHalfPlane.petersson (k : ℤ) Δ_form Δ_form τ‖ ≤ B_pet := by
          simpa only [Δ_form, FunLike.coe_sub] using hpet τ
        have him : τ.im = y := by simp [τ]
        rw [UpperHalfPlane.petersson, zpow_natCast, norm_mul, norm_mul, Complex.norm_conj, ← sq,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg τ.im_pos.le, him] at hp
        have hy_inv : y⁻¹ = 2 * Real.pi * (M : ℝ) / h := by
          dsimp [y]; field_simp [hh.ne', Real.pi_ne_zero, hM_pos.ne']
        rw [← hy_inv, inv_pow]
        exact (le_mul_inv_iff₀ (pow_pos hy k)).mpr hp
      have hint_le : ∫ x in 0..h, ‖Δ_form ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2 ≤
          ∫ _x in 0..h, B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k :=
        intervalIntegral.integral_mono_on hh.le
          (Continuous.intervalIntegrable (by fun_prop) 0 h)
          intervalIntegrable_const fun x _ ↦ hpt_pet x
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
      refine hsub.trans (hline.trans ?_)
      calc h⁻¹ * ∫ x in 0..h, ‖Δ_form ⟨x + y * UpperHalfPlane.I, by simpa using hy⟩‖ ^ 2
        _ ≤ h⁻¹ * (h * (B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k)) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hh.le)
        _ = B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k := inv_mul_cancel_left₀ hh.ne' _
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hdom 2).trans
      (hcs.trans ?_)
    exact (mul_le_mul hw_le hbessel (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hcusp_abs : |∑ m ∈ Finset.Icc 1 M,
        ((UpperHalfPlane.qExpansion h Δ_form).coeff m).re / (m : ℝ)| ≤
      Real.sqrt (2 * Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcongr : ∑ m ∈ Finset.Icc 1 M,
        |((UpperHalfPlane.qExpansion h Δ_form).coeff m).re / (m : ℝ)| =
        ∑ m ∈ Finset.Icc 1 M,
          |((UpperHalfPlane.qExpansion h Δ_form).coeff m).re| / (m : ℝ) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [abs_div, abs_of_nonneg (a := (m : ℝ)) (Nat.cast_nonneg m)]
    rw [hcongr]
    exact Real.le_sqrt_of_sq_le hcusp_sq
  rw [hsplit, add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add hmain hcusp_abs)

/-- Explicit weight-`k` Petersson cuspidal error envelope for deconvolved logarithmic hinge sums at
scale `X` and cutoff `M`:
`E_{pet}(B_pet, h, k, X, M) = √(2 * exp(2) * B_pet * (2πM / h)^k) * log X * M`.
For fixed `B_pet > 0` this finite-`M` Cauchy–Schwarz envelope scales as `O(M^{1 + k/2} log X)`;
when `B_pet = 0` (zero cuspidal component) it vanishes identically. -/
@[expose]
def peterssonHingeError (B_pet h : ℝ) (k : ℕ) (X : ℝ) (M : ℕ) : ℝ :=
  Real.sqrt (2 * Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k) * Real.log X * (M : ℝ)

/-- At `B_pet = 0`, `peterssonHingeError` vanishes identically. -/
@[simp]
theorem peterssonHingeError_zero (h : ℝ) (k : ℕ) (X : ℝ) (M : ℕ) :
    peterssonHingeError 0 h k X M = 0 := by
  simp [peterssonHingeError]

/-- **Complete Two-Sided Unconditional Prime Logarithmic Hinge Sandwich** (`c₀ = 0, c₁ = 1, r = 0`)
for non-holomorphic BHKRY forms `Φ_ℓ, E_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h`: sandwiches the
pure prime logarithmic hinge sum `∑_{p ≤ M} (log(X / p))_+ log p` unconditionally between the
deconvolved BHKRY cycle functional `Re(∑_{m=1}^M (log(X / m))_+ mobiusCycleDeconv χ (ℓ ∘ Z) m)`
minus `peterssonHingeError B_pet h k X M + log X * ⌊√M⌋ * log M` and plus
`peterssonHingeError B_pet h k X M` (`0 ≤ B_pet` is derived automatically from `hpet`; because the
argument uses only `(Φ_ℓ.holPart, E_ℓ.holPart)` and `hpet`, `Γ` needs no arithmeticity or `1`-cusp
hypothesis here). -/
theorem prime_hinge_modular_cycle_sandwich
    {k : ℕ} {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)}
    {h B_pet X : ℝ} (hh : 0 < h) (hX : 1 ≤ X)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH} (ℓ : CH →ₗ[ℂ] ℂ)
    (Φ_ℓ E_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h)
    (hΦ : ∀ m : ℕ, (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m))
    {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n = eisensteinLogDerivSeriesCoeff χ 0 1 0 n)
    (hpet : ∀ τ : ℍ, ‖UpperHalfPlane.petersson (k : ℤ)
      (Φ_ℓ.holPart - E_ℓ.holPart) (Φ_ℓ.holPart - E_ℓ.holPart) τ‖ ≤ B_pet)
    {M : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Icc 1 M,
          (posHinge (Real.log (X / m)) : ℂ) * mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m).re -
        peterssonHingeError B_pet h k X M -
        Real.log X * (Nat.sqrt M : ℝ) * Real.log M ≤
      ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ∧
    ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ≤
      (∑ m ∈ Finset.Icc 1 M,
          (posHinge (Real.log (X / m)) : ℂ) * mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m).re +
        peterssonHingeError B_pet h k X M := by
  have hB : 0 ≤ B_pet := (norm_nonneg _).trans (hpet UpperHalfPlane.I)
  let w : ℕ → ℂ := fun m ↦ (posHinge (Real.log (X / m)) : ℂ)
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  have hw_le : ∀ m ∈ Finset.Icc 1 M, ‖w m‖ ≤ Real.log X := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ m := mod_cast (Finset.mem_Icc.mp hm).1
    have hnn : 0 ≤ posHinge (Real.log (X / m)) := posHinge_nonneg _
    have hhi : posHinge (Real.log (X / m)) ≤ Real.log X := by
      rw [posHinge_def]
      exact max_le (Real.log_le_log (div_pos (zero_lt_one.trans_le hX) (zero_lt_one.trans_le hm1))
        (div_le_self (zero_le_one.trans hX) hm1)) hlogX_nn
    dsimp only [w]
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    exact hhi
  have hpet_sq := (norm_weighted_deconv_cycle_sub_primitive_le_sup
    hh ℓ Φ_ℓ E_ℓ hΦ hχ 0 1 0 hE hpet hM hw_le).2
  have hprim_simp : ∑ m ∈ Finset.Icc 1 M,
      w m * (mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m -
        (m : ℂ) ^ (0 : ℕ) * ((0 : ℂ) + (1 : ℂ) * (ArithmeticFunction.vonMangoldt m : ℂ))) =
      (∑ m ∈ Finset.Icc 1 M, w m * mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m) -
        ((∑ m ∈ Finset.Icc 1 M,
          posHinge (Real.log (X / m)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [w]
    push_cast
    ring
  rw [hprim_simp] at hpet_sq
  have herr_eq : (peterssonHingeError B_pet h k X M) ^ 2 =
      2 * Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k *
        (Real.log X) ^ 2 * (M : ℝ) ^ 2 := by
    dsimp only [peterssonHingeError]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hnorm_le : ‖(∑ m ∈ Finset.Icc 1 M, w m * mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m) -
        ((∑ m ∈ Finset.Icc 1 M,
          posHinge (Real.log (X / m)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ≤
      peterssonHingeError B_pet h k X M := by
    rw [← herr_eq] at hpet_sq
    exact (abs_le_of_sq_le_sq' hpet_sq (by dsimp [peterssonHingeError]; positivity)).2
  have hre_abs : |(∑ m ∈ Finset.Icc 1 M, w m * mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m).re -
        ∑ m ∈ Finset.Icc 1 M, posHinge (Real.log (X / m)) * ArithmeticFunction.vonMangoldt m| ≤
      peterssonHingeError B_pet h k X M := by
    have hre_sub := (Complex.abs_re_le_norm
      ((∑ m ∈ Finset.Icc 1 M, w m * mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m) -
        ((∑ m ∈ Finset.Icc 1 M,
          posHinge (Real.log (X / m)) * ArithmeticFunction.vonMangoldt m : ℝ) : ℂ))).trans hnorm_le
    rwa [Complex.sub_re, Complex.ofReal_re] at hre_sub
  obtain ⟨hre_lo, hre_hi⟩ := abs_le.mp hre_abs
  have hminor := (prime_hinge_majorant_minorant_sandwich hX zero_lt_one 1 M (fun _ ↦ 0)).2
  have hsplit_vm := sum_vonMangoldt_eq_primes_add_higher_primePows
    (fun m ↦ posHinge (Real.log (X / m))) M
  have htail_nn : 0 ≤ ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ IsPrimePow m ∧ ¬ m.Prime),
      posHinge (Real.log (X / m)) * ArithmeticFunction.vonMangoldt m :=
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (posHinge_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  constructor <;> linarith

/-- **Smooth Beurling–Fejér Quadratic Hinge Majorant Bound** (`c₀ = 0, c₁ = 1, r = 0`) for
non-holomorphic BHKRY forms `Φ_ℓ, E_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h`: bounds the pure prime
logarithmic hinge sum from above by the smooth Beurling–Fejér quadratic-hinge deconvolved
functional plus explicit Petersson cuspidal error (`0 ≤ B_pet` and `0 ≤ W_δ` are derived
automatically, no `1 ≤ X` assumption is needed, and `Γ` needs no arithmeticity or `1`-cusp
hypothesis here because only `(Φ_ℓ.holPart, E_ℓ.holPart)` and `hpet` enter the estimate). -/
theorem prime_hinge_beurling_majorant_modular_bound
    {k : ℕ} {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)}
    {h B_pet X δ W_δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH} (ℓ : CH →ₗ[ℂ] ℂ)
    (Φ_ℓ E_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h)
    (hΦ : ∀ m : ℕ, (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m))
    {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n = eisensteinLogDerivSeriesCoeff χ 0 1 0 n)
    (hpet : ∀ τ : ℍ, ‖UpperHalfPlane.petersson (k : ℤ)
      (Φ_ℓ.holPart - E_ℓ.holPart) (Φ_ℓ.holPart - E_ℓ.holPart) τ‖ ≤ B_pet)
    {M : ℕ} (hM : 1 ≤ M)
    (hw_δ : ∀ m ∈ Finset.Icc 1 M, beurlingQuadHingeMajorant δ (Real.log (X / m)) ≤ W_δ) :
    ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ≤
      (∑ m ∈ Finset.Icc 1 M,
          (beurlingQuadHingeMajorant δ (Real.log (X / m)) : ℂ) *
            mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m).re +
        Real.sqrt (2 * Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k) * W_δ * (M : ℝ) := by
  have hB : 0 ≤ B_pet := (norm_nonneg _).trans (hpet UpperHalfPlane.I)
  have hW : 0 ≤ W_δ := ((posHinge_nonneg _).trans
    (posHinge_le_beurlingQuadHingeMajorant hδ _)).trans
    (hw_δ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩))
  have hmaj : ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ≤
      ∑ m ∈ Finset.Icc 1 M,
        beurlingQuadHingeMajorant δ (Real.log (X / m)) * ArithmeticFunction.vonMangoldt m := by
    have hsplit_vm := sum_vonMangoldt_eq_primes_add_higher_primePows
      (fun m ↦ posHinge (Real.log (X / m))) M
    have htail_nn : 0 ≤ ∑ m ∈ (Finset.Icc 1 M).filter (fun m ↦ IsPrimePow m ∧ ¬ m.Prime),
        posHinge (Real.log (X / m)) * ArithmeticFunction.vonMangoldt m :=
      Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (posHinge_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
    have hle_vm : ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime,
          posHinge (Real.log (X / p)) * Real.log p ≤
        ∑ m ∈ Finset.Icc 1 M,
          posHinge (Real.log (X / m)) * ArithmeticFunction.vonMangoldt m := by linarith
    exact hle_vm.trans (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
      (posHinge_le_beurlingQuadHingeMajorant hδ _) ArithmeticFunction.vonMangoldt_nonneg)
  let w : ℕ → ℂ := fun m ↦ (beurlingQuadHingeMajorant δ (Real.log (X / m)) : ℂ)
  have hw_norm : ∀ m ∈ Finset.Icc 1 M, ‖w m‖ ≤ W_δ := by
    intro m hm
    have hnn : 0 ≤ beurlingQuadHingeMajorant δ (Real.log (X / m)) :=
      (posHinge_nonneg _).trans (posHinge_le_beurlingQuadHingeMajorant hδ _)
    dsimp only [w]
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    exact hw_δ m hm
  have hpet_sq := (norm_weighted_deconv_cycle_sub_primitive_le_sup
    hh ℓ Φ_ℓ E_ℓ hΦ hχ 0 1 0 hE hpet hM hw_norm).2
  have hprim_simp : ∑ m ∈ Finset.Icc 1 M,
      w m * (mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m -
        (m : ℂ) ^ (0 : ℕ) * ((0 : ℂ) + (1 : ℂ) * (ArithmeticFunction.vonMangoldt m : ℂ))) =
      (∑ m ∈ Finset.Icc 1 M, w m * mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m) -
        ((∑ m ∈ Finset.Icc 1 M,
          beurlingQuadHingeMajorant δ (Real.log (X / m)) *
            ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [w]
    push_cast
    ring
  rw [hprim_simp] at hpet_sq
  set E_err :=
    Real.sqrt (2 * Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k) * W_δ * (M : ℝ)
  have herr_sq : E_err ^ 2 =
      2 * Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k * W_δ ^ 2 * (M : ℝ) ^ 2 := by
    dsimp only [E_err]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [← herr_sq] at hpet_sq
  have hnorm_le := (abs_le_of_sq_le_sq' hpet_sq (by dsimp [E_err]; positivity)).2
  have hre_abs := (Complex.abs_re_le_norm _).trans hnorm_le
  rw [Complex.sub_re, Complex.ofReal_re] at hre_abs
  dsimp only [w, E_err] at hre_abs ⊢
  linarith [(abs_le.mp hre_abs).1]

/-- **Fixed-Fiber `1`-Cusp Arithmetic Prime Hinge Sandwich and Beurling Majorant**: consumes
`hZ : IsNonHolomorphicBhkryGeneratingSeries Γ k h A Z` directly on a `1`-cusp arithmetic subgroup
together with a reference form `E_ℓ` matching `A ℓ` and constant term `ℓ (Z 0)`, automatically
deriving `Φ_ℓ`, the cusp form `S_ℓ : CuspForm Γ k`, a uniform Petersson bound `B_pet ≥ 0`, and both
the two-sided prime logarithmic hinge sandwich and the smooth Beurling–Fejér majorant bound. -/
theorem prime_hinge_bhkry_generatingSeries_sandwich_and_beurling
    {k : ℕ} {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.IsArithmetic]
    [Γ.HasDetOne] [Subsingleton (CuspOrbits Γ)]
    {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
    {A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z : ℕ → CH}
    (hZ : IsNonHolomorphicBhkryGeneratingSeries Γ (k : ℤ) h A Z) (ℓ : CH →ₗ[ℂ] ℂ)
    (E_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h) (harch : E_ℓ.archPart = A ℓ)
    (hc0 : ℓ (Z 0) = (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff 0)
    {χ : ℕ →* ℂ} (hχ : ∀ d ≥ 1, ‖χ d‖ ≤ 1)
    (hE : ∀ n ≥ 1,
      (UpperHalfPlane.qExpansion h E_ℓ.holPart).coeff n = eisensteinLogDerivSeriesCoeff χ 0 1 0 n) :
    ∃ (Φ_ℓ : NonHolomorphicBhkryForm Γ (k : ℤ) h) (S_ℓ : CuspForm Γ (k : ℤ)) (B_pet : ℝ),
      Φ_ℓ.archPart = A ℓ ∧
      (∀ m : ℕ, (UpperHalfPlane.qExpansion h Φ_ℓ.holPart).coeff m = ℓ (Z m)) ∧
      Φ_ℓ.holPart = E_ℓ.holPart + S_ℓ ∧ 0 ≤ B_pet ∧
      (∀ τ : ℍ, ‖UpperHalfPlane.petersson (k : ℤ)
        (Φ_ℓ.holPart - E_ℓ.holPart) (Φ_ℓ.holPart - E_ℓ.holPart) τ‖ ≤ B_pet) ∧
      (∀ (X : ℝ) (M : ℕ), 1 ≤ X → 1 ≤ M →
        (∑ m ∈ Finset.Icc 1 M,
            (posHinge (Real.log (X / m)) : ℂ) * mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m).re -
          peterssonHingeError B_pet h k X M -
          Real.log X * (Nat.sqrt M : ℝ) * Real.log M ≤
        ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ∧
        ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ≤
        (∑ m ∈ Finset.Icc 1 M,
            (posHinge (Real.log (X / m)) : ℂ) * mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m).re +
          peterssonHingeError B_pet h k X M) ∧
      (∀ (X δ W_δ : ℝ) (M : ℕ), 0 < δ → 1 ≤ M →
        (∀ m ∈ Finset.Icc 1 M, beurlingQuadHingeMajorant δ (Real.log (X / m)) ≤ W_δ) →
        ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ≤
        (∑ m ∈ Finset.Icc 1 M,
            (beurlingQuadHingeMajorant δ (Real.log (X / m)) : ℂ) *
              mobiusCycleDeconv χ (fun n ↦ ℓ (Z n)) m).re +
          Real.sqrt (2 * Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / h) ^ k) *
            W_δ * (M : ℝ)) := by
  obtain ⟨Φ_ℓ, S_ℓ, hΦ_arch, hΦ_coeff, hhol, _, B_pet, _, hB0, _, hpet, _, _⟩ :=
    nonHolomorphic_bhkryGeneratingSeries_eisensteinLogDeriv_cusp_hecke_bound hh hΓ hZ ℓ E_ℓ
      harch hc0 χ 0 1 0 hE
  exact ⟨Φ_ℓ, S_ℓ, B_pet, hΦ_arch, hΦ_coeff, hhol, hB0, hpet,
    fun X M hX hM ↦ prime_hinge_modular_cycle_sandwich hh hX ℓ Φ_ℓ E_ℓ hΦ_coeff hχ hE hpet hM,
    fun X δ W_δ M hδ hM hw ↦
      prime_hinge_beurling_majorant_modular_bound hh hδ ℓ Φ_ℓ E_ℓ hΦ_coeff hχ hE hpet hM hw⟩

end StirlingAndPrimeHingeSandwich

/-! ### 4. Concrete `0`-Binder Witnesses and `c₀ ≠ 0` Composite Drift Sharpness -/

section SharpnessAndWitnesses

/-- **Exact Polynomial Drift Identity for Non-Zero `c₀`**: omitting subtraction of the constant-term
monomial `c₀ m^r` shifts any weighted deconvolved sum by the full composite-and-prime polynomial sum
`c₀ * ∑_{m=1}^M w(m) m^r`. -/
theorem deconv_cycle_c0_polynomial_drift_eq (χ : ℕ →* ℂ) (c₀ c₁ : ℂ) (r : ℕ)
    (w : ℕ → ℂ) (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M,
        w m * (mobiusCycleDeconv χ (eisensteinLogDerivSeriesCoeff χ c₀ c₁ r) m -
          (m : ℂ) ^ r * (c₁ * (ArithmeticFunction.vonMangoldt m : ℂ)))) =
      c₀ * ∑ m ∈ Finset.Icc 1 M, w m * (m : ℂ) ^ r := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [mobiusCycleDeconv_eisensteinLogDerivSeriesCoeff χ c₀ c₁ r (Finset.mem_Icc.mp hm).1]
  ring

/-- **`0`-Binder Sharpness Counterexample (`c₀ ≠ 0` Composite Polynomial Drift)**: for `c₀ = 1`,
`c₁ = 0`, `r = 1`, and trivial twist `χ = 1` (even with zero cuspidal remainder), the deconvolved
Eisenstein sequence fails to vanish on multi-prime composites (`m = 6`, `¬ IsPrimePow 6`, where
`Λ(6) = 0` yet `mobiusCycleDeconv 1 A 6 = 6 ≠ 0`) and accumulates positive polynomial drift
`∑_{m=1}^6 mobiusCycleDeconv 1 A m = 21 ≠ 0` unless `m^r c₀` is subtracted. -/
theorem c0_drift_sharpness_counterexample :
    ¬ IsPrimePow (6 : ℕ) ∧
      ArithmeticFunction.vonMangoldt 6 = 0 ∧
      mobiusCycleDeconv (1 : ℕ →* ℂ) (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 1 0 1) 6 = 6 ∧
      ∑ m ∈ Finset.Icc 1 6,
          mobiusCycleDeconv (1 : ℕ →* ℂ) (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 1 0 1) m =
        21 := by
  have hnp6 : ¬ IsPrimePow (6 : ℕ) := by decide
  have hvm6 : ArithmeticFunction.vonMangoldt 6 = 0 :=
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp6
  have hdec6 :
      mobiusCycleDeconv (1 : ℕ →* ℂ) (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 1 0 1) 6 = 6 := by
    rw [mobiusCycleDeconv_eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 1 0 1 (by norm_num : 0 < 6)]
    norm_num
  have hsum6 :
      ∑ m ∈ Finset.Icc 1 6,
          mobiusCycleDeconv (1 : ℕ →* ℂ) (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 1 0 1) m =
        21 := by
    have h1 := deconv_cycle_c0_polynomial_drift_eq (1 : ℕ →* ℂ) 1 0 1 (fun _ ↦ 1) 6
    simp only [one_mul, zero_mul, mul_zero, sub_zero, pow_one] at h1
    rw [h1]
    rw [show Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} by decide]
    norm_num
  exact ⟨hnp6, hvm6, hdec6, hsum6⟩

/-- **Composite Vanishing and Prime Evaluation at `(c₀, c₁, r) = (0, 1, 0)`**: deconvolving
`eisensteinLogDerivSeriesCoeff 1 0 1 0` annihilates composite `m = 6` identically while recovering
`log 2` and `log 3` on the primes `p = 2, 3`. -/
theorem mobiusCycleDeconv_eisensteinLogDeriv_composite_and_prime_eval :
    mobiusCycleDeconv (1 : ℕ →* ℂ) (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) 6 = 0 ∧
      mobiusCycleDeconv (1 : ℕ →* ℂ) (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) 2 =
        (Real.log 2 : ℂ) ∧
      mobiusCycleDeconv (1 : ℕ →* ℂ) (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) 3 =
        (Real.log 3 : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mobiusCycleDeconv_eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 (by norm_num : 0 < 6),
      c0_drift_sharpness_counterexample.2.1]
    simp
  · rw [mobiusCycleDeconv_eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 (by norm_num : 0 < 2),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  · rw [mobiusCycleDeconv_eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 (by norm_num : 0 < 3),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
    norm_num

/-- **Closed `0`-Binder End-to-End `SL(2, ℤ)` Realization (`c₁ = 1`, Weights `4` and `12`)**:
instantiates `prime_hinge_modular_cycle_sandwich`, `prime_hinge_beurling_majorant_modular_bound`,
and `prime_hinge_bhkry_generatingSeries_sandwich_and_beurling` non-vacuously on `𝒮ℒ = SL(2, ℤ)` in
fixed archimedean fibers with `c₁ = 1` (weight `4` with `S = 0, B_pet = 0` and weight `12` with
`S = Δ ≠ 0, B_pet ≥ 0`), verifying strict non-holomorphicity (`¬ MDiff`) and uniform prime
logarithmic hinge bounds for all `X ≥ 1`, `M ≥ 1`, `δ > 0`. -/
theorem exists_sl2z_c1_one_prime_hinge_sandwich_and_beurling :
    (∃ (Z₄ : ℕ → ℂ) (E'₄ : NonHolomorphicBhkryForm 𝒮ℒ 4 1)
        (_ : IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 4 1 (scalarArchFamily E'₄.archPart) Z₄),
      ¬ MDiff (E'₄.toSlashInvariantForm : ℍ → ℂ) ∧ E'₄.archPart ≠ 0 ∧
      (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 E'₄.holPart).coeff m = Z₄ m) ∧
      (∀ m ≥ 1, Z₄ m = eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 m) ∧
      (∀ (X : ℝ) (M : ℕ), 1 ≤ X → 1 ≤ M →
        (∑ m ∈ Finset.Icc 1 M,
            (posHinge (Real.log (X / m)) : ℂ) * mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ m).re -
          Real.log X * (Nat.sqrt M : ℝ) * Real.log M ≤
        ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ∧
        ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ≤
        (∑ m ∈ Finset.Icc 1 M,
            (posHinge (Real.log (X / m)) : ℂ) * mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ m).re) ∧
      (∀ (X δ W_δ : ℝ) (M : ℕ), 0 < δ → 1 ≤ M →
        (∀ m ∈ Finset.Icc 1 M, beurlingQuadHingeMajorant δ (Real.log (X / m)) ≤ W_δ) →
        ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ≤
        (∑ m ∈ Finset.Icc 1 M,
            (beurlingQuadHingeMajorant δ (Real.log (X / m)) : ℂ) *
              mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ m).re)) ∧
    (∃ (Z₁₂ : ℕ → ℂ) (Φ₁₂ E'₁₂ : NonHolomorphicBhkryForm 𝒮ℒ 12 1)
        (_ : IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 12 1 (scalarArchFamily E'₁₂.archPart) Z₁₂)
        (B_pet : ℝ),
      ¬ MDiff (Φ₁₂.toSlashInvariantForm : ℍ → ℂ) ∧ ¬ MDiff (E'₁₂.toSlashInvariantForm : ℍ → ℂ) ∧
      Φ₁₂.archPart = E'₁₂.archPart ∧ E'₁₂.archPart ≠ 0 ∧ 0 ≤ B_pet ∧
      Φ₁₂.holPart = E'₁₂.holPart + (CuspForm.discriminant : ℍ → ℂ) ∧
      (UpperHalfPlane.qExpansion 1 CuspForm.discriminant).coeff 1 = 1 ∧
      (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 Φ₁₂.holPart).coeff m = Z₁₂ m) ∧
      (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 E'₁₂.holPart).coeff m =
        eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 m) ∧
      (∀ τ : ℍ, ‖UpperHalfPlane.petersson 12 (Φ₁₂.holPart - E'₁₂.holPart)
        (Φ₁₂.holPart - E'₁₂.holPart) τ‖ ≤ B_pet) ∧
      (∀ (X : ℝ) (M : ℕ), 1 ≤ X → 1 ≤ M →
        (∑ m ∈ Finset.Icc 1 M,
            (posHinge (Real.log (X / m)) : ℂ) * mobiusCycleDeconv (1 : ℕ →* ℂ) Z₁₂ m).re -
          peterssonHingeError B_pet 1 12 X M - Real.log X * (Nat.sqrt M : ℝ) * Real.log M ≤
        ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ∧
        ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ≤
        (∑ m ∈ Finset.Icc 1 M,
            (posHinge (Real.log (X / m)) : ℂ) * mobiusCycleDeconv (1 : ℕ →* ℂ) Z₁₂ m).re +
          peterssonHingeError B_pet 1 12 X M) ∧
      (∀ (X δ W_δ : ℝ) (M : ℕ), 0 < δ → 1 ≤ M →
        (∀ m ∈ Finset.Icc 1 M, beurlingQuadHingeMajorant δ (Real.log (X / m)) ≤ W_δ) →
        ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, posHinge (Real.log (X / p)) * Real.log p ≤
        (∑ m ∈ Finset.Icc 1 M,
            (beurlingQuadHingeMajorant δ (Real.log (X / m)) : ℂ) *
              mobiusCycleDeconv (1 : ℕ →* ℂ) Z₁₂ m).re +
          Real.sqrt (2 * Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ) / 1) ^ (12 : ℕ)) *
            W_δ * (M : ℝ))) := by
  have hχ : ∀ d ≥ 1, ‖(1 : ℕ →* ℂ) d‖ ≤ 1 := fun _ _ ↦ by simp
  have _ : Subsingleton (CuspOrbits 𝒮ℒ) := subsingleton_cuspOrbits_SL2Z
  obtain ⟨⟨Z₄, E'₄, hZ₄, hnot4, harch4, hΦ4, hE4⟩, _⟩ :=
    exists_nonHolomorphic_bhkry_c1_one_sl2z
  obtain ⟨E'₁₂, hE'₁₂, _⟩ := exists_eisensteinLogDerivBhkryForm 12 (by decide) ⟨6, rfl⟩ hχ 0 1 0
  let Φ₁₂ := E'₁₂.addModularForm one_pos one_mem_strictPeriods_SL
    (CuspForm.toModularFormₗ CuspForm.discriminant)
  let Z₁₂ : ℕ → ℂ := fun m ↦ (UpperHalfPlane.qExpansion 1 Φ₁₂.holPart).coeff m
  have hZ₁₂ : IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 12 1 (scalarArchFamily E'₁₂.archPart) Z₁₂ :=
    fun ℓ ↦ ⟨Φ₁₂.smul (ℓ 1), rfl, fun m ↦ by
      dsimp only [Z₁₂]
      rw [NonHolomorphicBhkryForm.holPart_smul, UpperHalfPlane.qExpansion_smul
        ((UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos Φ₁₂.holPart_periodic
          Φ₁₂.holPart_mdiff Φ₁₂.holPart_bdd).analyticAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))),
        PowerSeries.coeff_smul, smul_eq_mul,
        show ℓ ((UpperHalfPlane.qExpansion 1 Φ₁₂.holPart).coeff m) =
          (UpperHalfPlane.qExpansion 1 Φ₁₂.holPart).coeff m * ℓ 1 by
          simpa [smul_eq_mul] using ℓ.map_smul _ (1 : ℂ), mul_comm]⟩
  have hnot12 := not_mdiff_of_eisensteinLogDeriv_weight_twelve E'₁₂ hE'₁₂
  have hc0_12 : (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (Z₁₂ 0) =
      (UpperHalfPlane.qExpansion 1 E'₁₂.holPart).coeff 0 := by
    change (UpperHalfPlane.qExpansion 1 (E'₁₂.holPart + (CuspForm.discriminant : ℍ → ℂ))).coeff 0 =
      _
    rw [UpperHalfPlane.qExpansion_add
      ((UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos E'₁₂.holPart_periodic
        E'₁₂.holPart_mdiff E'₁₂.holPart_bdd).analyticAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)))
      (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
        one_mem_strictPeriods_SL), map_add,
      CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL,
      add_zero]
  obtain ⟨Φ₁₂', _, B_pet, hΦ'_arch, hΦ'_coeff, _, hB0, hpet12', hsand12, hbeur12⟩ :=
    prime_hinge_bhkry_generatingSeries_sandwich_and_beurling (k := 12) one_pos
      one_mem_strictPeriods_SL hZ₁₂ LinearMap.id E'₁₂ (by simp [scalarArchFamily_apply]) hc0_12 hχ
      (fun m _ ↦ hE'₁₂ m)
  have hΦ_eq : Φ₁₂' = Φ₁₂ :=
    (existsUnique_nonHolomorphicBhkryForm_of_fixed_arch one_pos hZ₁₂ LinearMap.id).unique
      ⟨hΦ'_arch, hΦ'_coeff⟩
      ⟨by rw [scalarArchFamily_apply, LinearMap.id_apply, one_smul]; rfl, fun _ ↦ rfl⟩
  have hpet12 : ∀ τ : ℍ, ‖UpperHalfPlane.petersson 12 (Φ₁₂.holPart - E'₁₂.holPart)
      (Φ₁₂.holPart - E'₁₂.holPart) τ‖ ≤ B_pet :=
    hΦ_eq ▸ hpet12'
  refine ⟨⟨Z₄, E'₄, hZ₄, hnot4, harch4, hΦ4, hE4, ?_, ?_⟩,
    ⟨Z₁₂, Φ₁₂, E'₁₂, hZ₁₂, B_pet, hnot12.2.1, hnot12.1, rfl, hnot12.2.2, hB0, rfl,
      ModularForm.discriminant_qExpansion_coeff_one, fun _ ↦ rfl, hE'₁₂, hpet12,
      hsand12, hbeur12⟩⟩
  · intro X M hX hM
    have hpet0 : ∀ τ : ℍ, ‖UpperHalfPlane.petersson (4 : ℤ)
        (E'₄.holPart - E'₄.holPart) (E'₄.holPart - E'₄.holPart) τ‖ ≤ 0 := fun τ ↦ by
      simp [UpperHalfPlane.petersson]
    have hs := prime_hinge_modular_cycle_sandwich (k := 4) one_pos hX LinearMap.id
      E'₄ E'₄ hΦ4 hχ (fun n hn ↦ (hΦ4 n).trans (hE4 n hn)) hpet0 hM
    simpa [peterssonHingeError_zero] using hs
  · intro X δ W_δ M hδ hM hw
    have hpet0 : ∀ τ : ℍ, ‖UpperHalfPlane.petersson (4 : ℤ)
        (E'₄.holPart - E'₄.holPart) (E'₄.holPart - E'₄.holPart) τ‖ ≤ 0 := fun τ ↦ by
      simp [UpperHalfPlane.petersson]
    have hb := prime_hinge_beurling_majorant_modular_bound (k := 4) one_pos hδ LinearMap.id
      E'₄ E'₄ hΦ4 hχ (fun n hn ↦ (hΦ4 n).trans (hE4 n hn)) hpet0 hM hw
    simpa using hb

/-- **Closed `0`-Binder Holomorphic `SL(2, ℤ)` Realization (`E₄`, `c₁ = 0`, `r = 3`, `c_E = 240`)**:
instantiates `mobiusCycleDeconv_modular_cycle_twistedDivisorPowerSum` and
`norm_sq_weighted_deconv_holomorphic_twistedDivisorPowerSum_le_petersson` on `𝒮ℒ = SL(2, ℤ)` with
`E₄`, giving exact `mobiusCycleDeconv 1 Z₄ m = 240 * m^3` for every `m ≥ 1`. -/
theorem exists_sl2z_holomorphic_E4_deconv :
    ∃ (Z₄ : ℕ → ℂ) (_ : IsModularCycleGeneratingSeries 𝒮ℒ 4 1 Z₄),
      Z₄ 0 = 1 ∧ (∀ m ≥ 1, mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ m = 240 * (m : ℂ) ^ 3) ∧
      (∀ (w : ℕ → ℂ) (M : ℕ), 1 ≤ M →
        ∑ m ∈ Finset.Icc 1 M, w m * (mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ m - 240 * (m : ℂ) ^ 3) =
          0) := by
  obtain ⟨⟨Z₄, hZ₄, hZ40, hZ4pos, _⟩, _, _⟩ :=
    exists_holomorphic_eisenstein_E4_E6_Delta_sl2z
  let E_ℓ : ModularForm 𝒮ℒ 4 := cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hZ₄
    LinearMap.id
  have hE : ∀ n ≥ 1, (UpperHalfPlane.qExpansion 1 E_ℓ).coeff n =
      240 * twistedDivisorPowerSum (1 : ℕ →* ℂ) 3 n := fun n hn ↦ by
    rw [qExpansion_coeff_cycleModularFormLinearMap]; exact hZ4pos n hn
  have hpet0 : ∀ τ : ℍ, ‖UpperHalfPlane.petersson (4 : ℤ)
      ((cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hZ₄ LinearMap.id : ℍ → ℂ) - E_ℓ)
      ((cycleModularFormLinearMap one_pos one_mem_strictPeriods_SL hZ₄ LinearMap.id : ℍ → ℂ) - E_ℓ)
      τ‖ ≤ 0 := fun τ ↦ by simp [E_ℓ, UpperHalfPlane.petersson]
  refine ⟨Z₄, hZ₄, hZ40, fun m hm ↦ ?_, fun w M hM ↦ ?_⟩
  · have hrem : cycleCuspidalRemainder one_pos one_mem_strictPeriods_SL hZ₄ E_ℓ LinearMap.id = 0 :=
      funext fun n ↦ by
        rw [cycleCuspidalRemainder_eq_sub, qExpansion_coeff_cycleModularFormLinearMap, sub_self]
        rfl
    have hzero : mobiusCycleDeconv (1 : ℕ →* ℂ) (0 : ℕ → ℂ) m = 0 := by
      rw [mobiusCycleDeconv_eq_antidiagonal]
      simp
    have hdec := mobiusCycleDeconv_modular_cycle_twistedDivisorPowerSum one_pos
      one_mem_strictPeriods_SL hZ₄ E_ℓ LinearMap.id (1 : ℕ →* ℂ) 240 3 hE hm
    rw [hrem, hzero, add_zero] at hdec
    exact hdec
  · have hsq := norm_sq_weighted_deconv_holomorphic_twistedDivisorPowerSum_le_petersson (k := 4)
      one_pos one_mem_strictPeriods_SL hZ₄ E_ℓ LinearMap.id (1 : ℕ →* ℂ) 240 3 hE hpet0 w hM
    simp only [LinearMap.id_apply, mul_zero, zero_mul] at hsq
    have hnorm : ‖∑ m ∈ Finset.Icc 1 M,
        w m * (mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ m - 240 * (m : ℂ) ^ 3)‖ = 0 := by
      nlinarith [norm_nonneg (∑ m ∈ Finset.Icc 1 M,
        w m * (mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ m - 240 * (m : ℂ) ^ 3))]
    exact norm_eq_zero.mp hnorm

end SharpnessAndWitnesses

end PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
