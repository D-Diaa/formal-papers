/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_2.AsymptoticResidue
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_2.NonArchimedeanFactor
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_2.ArchimedeanFactor

/-!
# Weil–Barner Explicit Formulas for Primitive Hecke L-Functions

This module assembles the complete Weil–Barner explicit formula for primitive Hecke `L`-functions
of an arbitrary number field `K` and exponentially decaying Schwartz test functions
`φ : ℝ → ℂ` on `ℝ_{>0}`, proved from the Asymptotic Residue Theorem and Mellin/Fourier inversion
under standard Lean axioms.

## Main Definitions

- `LFunctions.nonArchimedeanExplicitSum`: the combined non-archimedean prime-power sum
  ```
  -∑'_P ∑'_k (log N(P) / N(P)^((k+1)/2)) *
    (ψ(P)^(k+1) * φ(N(P)^(k+1)) + conj(ψ(P)^(k+1)) * φ(N(P)^(-(k+1)))).
  ```

## Main Theorems

- `LFunctions.IsExpDecaySchwartzOnIoi.isVerticalStripSchwartz_mellin`: the Mellin transform
  of any exponentially decaying Schwartz function on `ℝ_{>0}` is uniformly Schwartz on every
  vertical strip.
- `LFunctions.hecke_explicit_formula_unshifted`: the unshifted explicit formula for
  `mellin φ`, expressing the pole + zero sum in terms of the conductor, non-archimedean prime
  powers, and the archimedean gamma integral.
- `LFunctions.hecke_explicit_formula`: the critical-line centered Weil–Barner explicit formula
  for any number field `K`, any primitive ray class character `ψ`, and any `φ` satisfying
  `IsExpDecaySchwartzOnIoi φ`:
  ```
  -(if ψ = 1 then Φ(-1/2) + Φ(1/2) else 0) + ∑'_ρ ord_ρ(L(·, ψ)) * Φ(ρ - 1/2)
    = φ(1) * log(D_ψ) + nonArchimedeanExplicitSum ψ φ + weilBarnerArchimedeanSum ψ φ.
  ```
- `LFunctions.hecke_explicit_formula_rat_trivial_gaussianLogSchwartz`: concrete
  non-vacuous instantiation on `K = ℚ`, `ψ = 1` (the Riemann zeta function), and the log-Gaussian
  test function `φ(x) = exp(-(log x)^2)`.
-/

public section

namespace LFunctions

open Complex MeasureTheory NumberField NumberField.InfinitePlace
open IsDedekindDomain TauCeti.LFunctions
open scoped ComplexConjugate

/-- The Mellin transform of an exponentially decaying Schwartz function on `ℝ_{>0}` is entire and
uniformly rapidly decreasing on every closed vertical strip. -/
theorem IsExpDecaySchwartzOnIoi.isVerticalStripSchwartz_mellin {φ : ℝ → ℂ}
    (hφ : IsExpDecaySchwartzOnIoi φ) :
    IsVerticalStripSchwartz (mellin φ) :=
  ⟨hφ.differentiable_mellin, hφ.exists_strip_bound⟩

variable {K : Type*} [Field K] [NumberField K]

/-- The critical-line centered non-archimedean prime-power contribution to the Weil–Barner explicit
formula for a primitive ray class character `ψ` and test function `φ : ℝ → ℂ`:
```
-∑'_P ∑'_k (log N(P) / N(P)^((k+1)/2)) *
  (ψ(P)^(k+1) * φ(N(P)^(k+1)) + conj(ψ(P)^(k+1)) * φ(N(P)^(-(k+1)))).
``` -/
noncomputable def nonArchimedeanExplicitSum (ψ : PrimitiveRayClassCharacter K)
    (φ : ℝ → ℂ) : ℂ :=
  -∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
    (((Real.log (Ideal.absNorm P.asIdeal) : ℝ) /
      ((Ideal.absNorm P.asIdeal : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
      (heckeFinitePlaceValue ψ P ^ (k + 1) * φ ((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1)) +
        conj (heckeFinitePlaceValue ψ P ^ (k + 1)) *
          φ (((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1))⁻¹))

/-- Definitional unfolding of `nonArchimedeanExplicitSum`. -/
theorem nonArchimedeanExplicitSum_def (ψ : PrimitiveRayClassCharacter K) (φ : ℝ → ℂ) :
    nonArchimedeanExplicitSum ψ φ =
      -∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
        (((Real.log (Ideal.absNorm P.asIdeal) : ℝ) /
          ((Ideal.absNorm P.asIdeal : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
          (heckeFinitePlaceValue ψ P ^ (k + 1) * φ ((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1)) +
            conj (heckeFinitePlaceValue ψ P ^ (k + 1)) *
              φ (((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1))⁻¹)) := by
  rfl

/-- The non-archimedean explicit sum vanishes on the identically zero test function. -/
@[simp]
theorem nonArchimedeanExplicitSum_zero (ψ : PrimitiveRayClassCharacter K) :
    nonArchimedeanExplicitSum ψ 0 = 0 := by
  simp [nonArchimedeanExplicitSum_def]

/-- **Unshifted Explicit Formula**: for any number field `K`, primitive ray class character `ψ`,
exponentially decaying Schwartz function `φ : ℝ → ℂ`, and vertical line `a > 1`, the pole-and-zero
sum of `mellin φ` equals the conductor term plus the two non-archimedean prime-power sums plus the
archimedean gamma integral. -/
theorem hecke_explicit_formula_unshifted (ψ : PrimitiveRayClassCharacter K)
    {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ) {a : ℝ} (ha : 1 < a) :
    -(@ite ℂ (ψ = 1) (Classical.propDecidable _) (mellin φ 0 + mellin φ 1) 0) +
      ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * mellin φ ρ =
    φ 1 * (Real.log (analyticConductor ψ) : ℂ) -
      (∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
        (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
          heckeFinitePlaceValue ψ P ^ (k + 1) *
          φ ((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1))) -
      (∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
        (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
          heckeFinitePlaceValue ψ⁻¹ P ^ (k + 1) *
          (((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1) : ℂ)⁻¹ *
            φ (((Ideal.absNorm P.asIdeal : ℝ) ^ (k + 1))⁻¹))) +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, (mellin φ ((a : ℂ) + (t : ℂ) * I) + mellin φ (1 - ((a : ℂ) + (t : ℂ) * I))) *
          logDeriv (heckeGammaFactor ψ) ((a : ℂ) + (t : ℂ) * I)) := by
  have hfold := folded_asymptotic_residue_formula_completedHeckeL ψ
    (IsExpDecaySchwartzOnIoi.isVerticalStripSchwartz_mellin hφ) ha
  have hm1 := hφ.integral_mellin_vertical a
  have hm2 := hφ.integral_mellin_one_sub_vertical a
  have hna1 := integral_mellin_mul_logDeriv_heckeL_eq_neg_tsum ψ hφ ha
  have hna2 := integral_mellin_one_sub_mul_logDeriv_heckeL_eq_neg_tsum ψ⁻¹ hφ ha
  rw [hfold, hm1, hm2, hna1, hna2]
  ring

/-- **Weil–Barner Explicit Formula for Hecke `L`-functions**:
for every number field `K`, every primitive ray class character `ψ`, and every exponentially
decaying Schwartz function `φ : ℝ → ℂ` on `ℝ_{>0}` with entire Mellin transform `Φ = mellin φ`,
```
-(if ψ = 1 then Φ(-1/2) + Φ(1/2) else 0) + ∑'_ρ ord_ρ(L(·, ψ)) * Φ(ρ - 1/2)
  = φ(1) * log(D_ψ) + nonArchimedeanExplicitSum ψ φ + weilBarnerArchimedeanSum ψ φ.
```
The left-hand side sums over all nontrivial zeros of `L(s, ψ)` counted with multiplicity (plus the
simple poles at `s = 0, 1` when `ψ = 1`), and the right-hand side decomposes into the analytic
conductor `D_ψ = N(𝔣_ψ) * |d_K|`, the finite-place prime-power sum, and the Weil–Barner
archimedean integrals over the real and complex places of `K`. -/
theorem hecke_explicit_formula (ψ : PrimitiveRayClassCharacter K)
    {φ : ℝ → ℂ} (hφ : IsExpDecaySchwartzOnIoi φ) :
    -(@ite ℂ (ψ = 1) (Classical.propDecidable _)
        (mellin φ (-(1 / 2 : ℂ)) + mellin φ (1 / 2)) 0) +
      ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * mellin φ (ρ - 1 / 2) =
    φ 1 * (Real.log (analyticConductor ψ) : ℂ) +
      nonArchimedeanExplicitSum ψ φ +
      weilBarnerArchimedeanSum ψ φ := by
  have hfold := folded_asymptotic_residue_formula_completedHeckeL ψ
    (IsExpDecaySchwartzOnIoi.isVerticalStripSchwartz_mellin hφ.mellinHalfShift) (a := 2) one_lt_two
  simp_rw [mellin_mellinHalfShift] at hfold
  have h0 : (0 : ℂ) - 1 / 2 = -(1 / 2 : ℂ) := by ring
  have h1 : (1 : ℂ) - 1 / 2 = (1 / 2 : ℂ) := by ring
  rw [h0, h1] at hfold
  have hcond :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, mellin φ (((2 : ℝ) : ℂ) + (t : ℂ) * I - 1 / 2)) +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, mellin φ (1 - (((2 : ℝ) : ℂ) + (t : ℂ) * I) - 1 / 2)) = 2 * φ 1 := by
    have hm1 := hφ.mellinHalfShift.integral_mellin_vertical 2
    have hm2 := hφ.mellinHalfShift.integral_mellin_one_sub_vertical 2
    simp_rw [mellin_mellinHalfShift] at hm1 hm2
    rw [hm1, hm2, mellinHalfShift_one]
    ring
  have hna := nonArchimedeanExplicitTerm_shifted ψ hφ one_lt_two
  have harch :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ,
          (mellin φ (((2 : ℝ) : ℂ) + (t : ℂ) * I - 1 / 2) +
            mellin φ (1 - (((2 : ℝ) : ℂ) + (t : ℂ) * I) - 1 / 2)) *
            logDeriv (heckeGammaFactor ψ) (((2 : ℝ) : ℂ) + (t : ℂ) * I)) =
      weilBarnerArchimedeanSum ψ φ := by
    have h := hφ.integral_mellin_symm_mul_logDeriv_heckeGammaFactor_eq ψ zero_lt_two
    refine (congrArg (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ·) (integral_congr_ae
      (Filter.Eventually.of_forall fun t ↦ ?_))).trans h
    have hsub : 1 - (((2 : ℝ) : ℂ) + (t : ℂ) * I) - 1 / 2 =
        1 / 2 - (((2 : ℝ) : ℂ) + (t : ℂ) * I) := by ring
    rw [hsub]
  rw [hfold, hcond, nonArchimedeanExplicitSum_def]
  linear_combination hna + harch

/-- **Concrete non-vacuity instantiation on `ℚ`**: applying `hecke_explicit_formula` to the
trivial primitive ray class character `ψ = 1` over `ℚ` (the Riemann zeta function) and the
log-Gaussian test function `gaussianLogSchwartz` (`x ↦ exp(-(log x)^2)`). -/
theorem hecke_explicit_formula_rat_trivial_gaussianLogSchwartz :
    -(2 * (Real.sqrt Real.pi : ℂ) * Complex.exp (1 / 16 : ℂ)) +
      ∑' ρ : ℂ, (heckeZeroMult (1 : PrimitiveRayClassCharacter ℚ) ρ : ℂ) *
        ((Real.sqrt Real.pi : ℂ) * Complex.exp ((ρ - 1 / 2) ^ 2 / 4)) =
    nonArchimedeanExplicitSum (1 : PrimitiveRayClassCharacter ℚ) gaussianLogSchwartz +
      weilBarnerRealUnramifiedTerm gaussianLogSchwartz := by
  have h := hecke_explicit_formula (1 : PrimitiveRayClassCharacter ℚ)
    isExpDecaySchwartzOnIoi_gaussianLogSchwartz
  simp only [↓reduceIte, mellin_gaussianLogSchwartz] at h
  have hcond : analyticConductor (1 : PrimitiveRayClassCharacter ℚ) = 1 := by
    rw [analyticConductor_one, NumberField.discr_rat]
    norm_num
  have hnrC : nrComplexPlaces ℚ = 0 :=
    nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)
  have hnrR : nrRealPlaces ℚ = 1 := by
    have hrank := card_add_two_mul_card_eq_rank ℚ
    rw [hnrC, mul_zero, add_zero, Module.finrank_self] at hrank
    exact hrank
  have hinf : (1 : PrimitiveRayClassCharacter ℚ).conductor.infinitePart.card = 0 := by
    rw [PrimitiveRayClassCharacter.conductor_one,
      TauCeti.GlobalNumberFields.Modulus.one_infinitePart, Finset.card_empty]
  have harch :
      weilBarnerArchimedeanSum (1 : PrimitiveRayClassCharacter ℚ) gaussianLogSchwartz =
        weilBarnerRealUnramifiedTerm gaussianLogSchwartz := by
    rw [weilBarnerArchimedeanSum_def, hnrR, hinf, hnrC]
    simp
  have hpole :
      (Real.sqrt Real.pi : ℂ) * Complex.exp ((-(1 / 2 : ℂ)) ^ 2 / 4) +
        (Real.sqrt Real.pi : ℂ) * Complex.exp ((1 / 2 : ℂ) ^ 2 / 4) =
      2 * (Real.sqrt Real.pi : ℂ) * Complex.exp (1 / 16 : ℂ) := by
    have he1 : (-(1 / 2 : ℂ)) ^ 2 / 4 = (1 / 16 : ℂ) := by norm_num
    have he2 : (1 / 2 : ℂ) ^ 2 / 4 = (1 / 16 : ℂ) := by norm_num
    rw [he1, he2]
    ring
  rw [hcond, harch, hpole] at h
  simpa [Real.log_one] using h

end LFunctions

end
