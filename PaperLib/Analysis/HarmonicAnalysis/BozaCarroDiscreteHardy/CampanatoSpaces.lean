/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.CubeProjections
public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.DiscreteBMO

/-!
# Discrete Campanato Spaces, Simplex Interpolation, and Atomic Hardy Duals on `ℤ^n`

Foundational theory of discrete Campanato spaces `L_{p, s}(ℤ^n)` (`0 < p ≤ 1`, `s : ℕ`),
higher-order simplex Newton/Lagrange interpolation and dipoles, completeness of
`DiscreteCampanatoSpace` and its polynomial quotient, and the Banach dual `DiscreteHardyDual n p s`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.discreteCampanatoOsc`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCampanatoENorm`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCampanatoNorm`,
  `PaperLib.BozaCarroDiscreteHardy.MemDiscreteCampanato`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteCampanatoSpace`,
  `PaperLib.BozaCarroDiscreteHardy.polyCampanatoSubmodule`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteCampanatoQuotient`,
  `PaperLib.BozaCarroDiscreteHardy.simplexSite`,
  `PaperLib.BozaCarroDiscreteHardy.newtonPoly`, `PaperLib.BozaCarroDiscreteHardy.evalOnSimplex`,
  `PaperLib.BozaCarroDiscreteHardy.simplexLagrangePoly`,
  `PaperLib.BozaCarroDiscreteHardy.interpSimplex`,
  `PaperLib.BozaCarroDiscreteHardy.dipoleSubSimplex`,
  `PaperLib.BozaCarroDiscreteHardy.dipoleSubSimplexHardy`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteHardyDual`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteHardyDual.rep`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteHardyDual.equivCLM`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.discreteCampanatoENorm_one_zero_eq_discreteCubeBMOENorm`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCubePolyProj_sub_le_of_subset`,
  `PaperLib.BozaCarroDiscreteHardy.span_newtonPoly_eq_polySubmodule`,
  `PaperLib.BozaCarroDiscreteHardy.memDiscreteAtomicHardy_dipoleSubSimplex`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCampanatoENorm_eq_zero_iff`,
  `PaperLib.BozaCarroDiscreteHardy.instCompleteSpaceDiscreteCampanatoSpace`,
  `PaperLib.BozaCarroDiscreteHardy.DiscreteHardyDual.instCompleteSpace`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
* C. Fefferman and E. M. Stein, *`H^p` spaces of several variables*, Acta Math. **129** (1972),
  137–193.
* S. Campanato, *Proprietà di una famiglia di spazi funzionali*, Ann. Scuola Norm. Sup. Pisa Cl.
  Sci. (3) **18** (1964), 137–160.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

/-! ### 1. Linearity of Cube Polynomial Projections and Discrete Campanato Spaces -/

section CampanatoSpaces

/-- Additivity of `discreteCubePolyProj a L s` on `discreteCube a L`. -/
theorem discreteCubePolyProj_add {n : ℕ} (a : Fin n → ℤ) (L s : ℕ) (f g : (Fin n → ℤ) → ℂ)
    {j : Fin n → ℤ} (hj : j ∈ discreteCube a L) : discreteCubePolyProj a L s (f + g) j =
      discreteCubePolyProj a L s f j + discreteCubePolyProj a L s g j := by
  simp only [discreteCubePolyProj_eqOn _ _ _ _ hj, show toCubeL2 (discreteCube a L) (f + g) =
    toCubeL2 (discreteCube a L) f + toCubeL2 (discreteCube a L) g from rfl, map_add, PiLp.add_apply]

/-- Scalar homogeneity of `discreteCubePolyProj a L s` on `discreteCube a L`. -/
theorem discreteCubePolyProj_smul {n : ℕ} (a : Fin n → ℤ) (L s : ℕ) (c : ℂ)
    (f : (Fin n → ℤ) → ℂ) {j : Fin n → ℤ} (hj : j ∈ discreteCube a L) :
    discreteCubePolyProj a L s (c • f) j = c * discreteCubePolyProj a L s f j := by
  simp only [discreteCubePolyProj_eqOn _ _ _ _ hj, show toCubeL2 (discreteCube a L) (c • f) =
    c • toCubeL2 (discreteCube a L) f from rfl, map_smul, PiLp.smul_apply, smul_eq_mul]

/-- Subtractivity of `discreteCubePolyProj a L s` on `discreteCube a L`. -/
theorem discreteCubePolyProj_sub {n : ℕ} (a : Fin n → ℤ) (L s : ℕ) (f g : (Fin n → ℤ) → ℂ)
    {j : Fin n → ℤ} (hj : j ∈ discreteCube a L) : discreteCubePolyProj a L s (f - g) j =
      discreteCubePolyProj a L s f j - discreteCubePolyProj a L s g j := by
  rw [show f - g = f + (-1 : ℂ) • g from funext fun x ↦ by simp [sub_eq_add_neg],
    discreteCubePolyProj_add _ _ _ _ _ hj, discreteCubePolyProj_smul _ _ _ _ _ hj]; ring

/-- `discreteCubePolyProj a L s` fixes degree-`≤ s` polynomials on `discreteCube a L`. -/
theorem discreteCubePolyProj_eq_of_isPolyOfDeg {n : ℕ} (a : Fin n → ℤ) (L s : ℕ)
    {P : (Fin n → ℤ) → ℂ} (hP : IsPolyOfDeg s P) {j : Fin n → ℤ} (hj : j ∈ discreteCube a L) :
    discreteCubePolyProj a L s P j = P j := discreteCubePolyProj_eqOn_of_isPolyOfDeg a L s hP hj

/-- Adding a degree-`≤ s` polynomial shifts `discreteCubePolyProj a L s` on `discreteCube a L`. -/
theorem discreteCubePolyProj_add_poly {n : ℕ} (a : Fin n → ℤ) (L s : ℕ) (b : (Fin n → ℤ) → ℂ)
    {P : (Fin n → ℤ) → ℂ} (hP : P ∈ polySubmodule n s) {j : Fin n → ℤ}
    (hj : j ∈ discreteCube a L) :
    discreteCubePolyProj a L s (b + P) j = discreteCubePolyProj a L s b j + P j := by
  rw [discreteCubePolyProj_add a L s b P hj, discreteCubePolyProj_eqOn_of_isPolyOfDeg a L s hP hj]

/-- Discrete Campanato oscillation `|Q|^{-1/p} ∑_{j ∈ Q} ‖b j - π_Q^{(s)} b j‖`. -/
@[expose] noncomputable def discreteCampanatoOsc (n : ℕ) (p : ℝ) (s : ℕ)
    (b : (Fin n → ℤ) → ℂ) (a : Fin n → ℤ) (L : ℕ) : ℝ :=
  ((discreteCube a L).card : ℝ) ^ (-p⁻¹) *
    ∑ j ∈ discreteCube a L, ‖b j - discreteCubePolyProj a L s b j‖

/-- Definitional equation for `discreteCampanatoOsc`. -/
theorem discreteCampanatoOsc_def (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ) (a : Fin n → ℤ)
    (L : ℕ) : discreteCampanatoOsc n p s b a L = ((discreteCube a L).card : ℝ) ^ (-p⁻¹) *
      ∑ j ∈ discreteCube a L, ‖b j - discreteCubePolyProj a L s b j‖ := rfl

/-- Nonnegativity of `discreteCampanatoOsc`. -/
theorem discreteCampanatoOsc_nonneg (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ) (a : Fin n → ℤ)
    (L : ℕ) : 0 ≤ discreteCampanatoOsc n p s b a L :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

@[simp] theorem discreteCampanatoOsc_of_poly (n : ℕ) (p : ℝ) (s : ℕ) {P : (Fin n → ℤ) → ℂ}
    (hP : P ∈ polySubmodule n s) (a : Fin n → ℤ) (L : ℕ) :
    discreteCampanatoOsc n p s P a L = 0 := by
  rw [discreteCampanatoOsc_def, Finset.sum_eq_zero fun j hj ↦ by
    rw [discreteCubePolyProj_eqOn_of_isPolyOfDeg a L s hP hj, sub_self, norm_zero], mul_zero]

/-- The Campanato oscillation of the zero sequence is `0`. -/
theorem discreteCampanatoOsc_zero (n : ℕ) (p : ℝ) (s : ℕ) (a : Fin n → ℤ) (L : ℕ) :
    discreteCampanatoOsc n p s 0 a L = 0 :=
  discreteCampanatoOsc_of_poly n p s (Submodule.zero_mem _) a L

@[simp] theorem discreteCampanatoOsc_add_poly (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ)
    {P : (Fin n → ℤ) → ℂ} (hP : P ∈ polySubmodule n s) (a : Fin n → ℤ) (L : ℕ) :
    discreteCampanatoOsc n p s (b + P) a L = discreteCampanatoOsc n p s b a L := by
  refine congrArg (((discreteCube a L).card : ℝ) ^ (-p⁻¹) * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [Pi.add_apply, discreteCubePolyProj_add_poly a L s b hP hj]; ring_nf

/-- Absolute homogeneity of `discreteCampanatoOsc`. -/
theorem discreteCampanatoOsc_smul (n : ℕ) (p : ℝ) (s : ℕ) (c : ℂ) (b : (Fin n → ℤ) → ℂ)
    (a : Fin n → ℤ) (L : ℕ) :
    discreteCampanatoOsc n p s (c • b) a L = ‖c‖ * discreteCampanatoOsc n p s b a L := by
  rw [discreteCampanatoOsc_def, discreteCampanatoOsc_def, mul_left_comm]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Pi.smul_apply, smul_eq_mul, discreteCubePolyProj_smul a L s c b hj, ← mul_sub, norm_mul]

@[simp] theorem discreteCampanatoOsc_neg (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ)
    (a : Fin n → ℤ) (L : ℕ) :
    discreteCampanatoOsc n p s (-b) a L = discreteCampanatoOsc n p s b a L := by
  simpa [neg_one_smul] using discreteCampanatoOsc_smul n p s (-1) b a L

/-- Subadditivity of `discreteCampanatoOsc`. -/
theorem discreteCampanatoOsc_add_le (n : ℕ) (p : ℝ) (s : ℕ) (b₁ b₂ : (Fin n → ℤ) → ℂ)
    (a : Fin n → ℤ) (L : ℕ) : discreteCampanatoOsc n p s (b₁ + b₂) a L ≤
      discreteCampanatoOsc n p s b₁ a L + discreteCampanatoOsc n p s b₂ a L := by
  rw [discreteCampanatoOsc_def, discreteCampanatoOsc_def, discreteCampanatoOsc_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Pi.add_apply, discreteCubePolyProj_add a L s b₁ b₂ hj]
  exact (congrArg norm (by ring : b₁ j + b₂ j - (discreteCubePolyProj a L s b₁ j +
    discreteCubePolyProj a L s b₂ j) = (b₁ j - discreteCubePolyProj a L s b₁ j) +
      (b₂ j - discreteCubePolyProj a L s b₂ j))).le.trans (norm_add_le _ _)

/-- Quasi-optimality comparison of `discreteCampanatoOsc` against any polynomial `P ∈ 𝒫_s`. -/
theorem discreteCampanatoOsc_le_proj_const (n s : ℕ) :
    ∃ C > (0 : ℝ), ∀ (p : ℝ) (b : (Fin n → ℤ) → ℂ) (a : Fin n → ℤ) (L : ℕ), 1 ≤ L →
      ∀ P ∈ polySubmodule n s, discreteCampanatoOsc n p s b a L ≤
        C * ((discreteCube a L).card : ℝ) ^ (-p⁻¹) * ∑ j ∈ discreteCube a L, ‖b j - P j‖ := by
  obtain ⟨Cp, hCp, hproj⟩ := exists_discreteCubePolyProj_norm_le n s
  refine ⟨1 + Cp, by positivity, fun p b a L hL P hP ↦ ?_⟩
  let Q := discreteCube a L
  have hQ : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr (discreteCube_nonempty a hL).card_pos
  have hsum : ∑ j ∈ Q, ‖b j - discreteCubePolyProj a L s b j‖ ≤
      (1 + Cp) * ∑ j ∈ Q, ‖b j - P j‖ := by
    have hpt : ∀ j ∈ Q, ‖b j - discreteCubePolyProj a L s b j‖ ≤
        ‖b j - P j‖ + Cp * (∑ i ∈ Q, ‖b i - P i‖) / (Q.card : ℝ) := fun j hj ↦ by
      rw [show b j - discreteCubePolyProj a L s b j =
          (b j - P j) - discreteCubePolyProj a L s (b - P) j by
        rw [discreteCubePolyProj_sub a L s b P hj,
          discreteCubePolyProj_eqOn_of_isPolyOfDeg a L s hP hj]; ring]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hproj a L hL (b - P) j hj))
    calc ∑ j ∈ Q, ‖b j - discreteCubePolyProj a L s b j‖
        ≤ ∑ j ∈ Q, (‖b j - P j‖ + Cp * (∑ i ∈ Q, ‖b i - P i‖) / (Q.card : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (∑ j ∈ Q, ‖b j - P j‖) +
            (Q.card : ℝ) * (Cp * (∑ i ∈ Q, ‖b i - P i‖) / (Q.card : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (1 + Cp) * ∑ j ∈ Q, ‖b j - P j‖ := by
          rw [mul_div_cancel₀ _ hQ.ne']; ring
  rw [discreteCampanatoOsc_def]
  exact (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq (by ring)

/-- Extended discrete Campanato seminorm on `ℤ^n`. -/
@[expose] noncomputable def discreteCampanatoENorm (n : ℕ) (p : ℝ) (s : ℕ)
    (b : (Fin n → ℤ) → ℂ) : ℝ≥0∞ :=
  ⨆ (a : Fin n → ℤ) (L : ℕ) (_ : 1 ≤ L), ENNReal.ofReal (discreteCampanatoOsc n p s b a L)

/-- Real-valued discrete Campanato seminorm. -/
@[expose] noncomputable def discreteCampanatoNorm (n : ℕ) (p : ℝ) (s : ℕ)
    (b : (Fin n → ℤ) → ℂ) : ℝ := (discreteCampanatoENorm n p s b).toReal

/-- Membership predicate for `L_{p, s}(ℤ^n)`. -/
@[expose] def MemDiscreteCampanato (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ) : Prop :=
  discreteCampanatoENorm n p s b < ⊤

/-- Definitional equation for `discreteCampanatoENorm`. -/
theorem discreteCampanatoENorm_def (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ) :
    discreteCampanatoENorm n p s b = ⨆ (a : Fin n → ℤ) (L : ℕ) (_ : 1 ≤ L),
      ENNReal.ofReal (discreteCampanatoOsc n p s b a L) := rfl

/-- Definitional equation for `discreteCampanatoNorm`. -/
theorem discreteCampanatoNorm_def (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ) :
    discreteCampanatoNorm n p s b = (discreteCampanatoENorm n p s b).toReal := rfl

/-- Nonnegativity of `discreteCampanatoNorm`. -/
theorem discreteCampanatoNorm_nonneg (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ) :
    0 ≤ discreteCampanatoNorm n p s b := ENNReal.toReal_nonneg

/-- Characterization of `MemDiscreteCampanato`. -/
@[grind =] theorem memDiscreteCampanato_iff (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ) :
    MemDiscreteCampanato n p s b ↔ discreteCampanatoENorm n p s b < ⊤ := Iff.rfl

/-- Cube Campanato oscillation is bounded by `discreteCampanatoENorm`. -/
theorem discreteCampanatoOsc_le_discreteCampanatoENorm {n : ℕ} {p : ℝ} {s : ℕ}
    {b : (Fin n → ℤ) → ℂ} (a : Fin n → ℤ) {L : ℕ} (hL : 1 ≤ L) :
    ENNReal.ofReal (discreteCampanatoOsc n p s b a L) ≤ discreteCampanatoENorm n p s b :=
  le_iSup_of_le a (le_iSup₂ (f := fun L (_ : 1 ≤ L) ↦
    ENNReal.ofReal (discreteCampanatoOsc n p s b a L)) L hL)

/-- Cube Campanato oscillation is bounded by `discreteCampanatoNorm`. -/
theorem discreteCampanatoOsc_le_discreteCampanatoNorm {n : ℕ} {p : ℝ} {s : ℕ}
    {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteCampanato n p s b) (a : Fin n → ℤ) {L : ℕ}
    (hL : 1 ≤ L) : discreteCampanatoOsc n p s b a L ≤ discreteCampanatoNorm n p s b := by
  have h := ENNReal.toReal_mono hb.ne (discreteCampanatoOsc_le_discreteCampanatoENorm a hL)
  rwa [ENNReal.toReal_ofReal (discreteCampanatoOsc_nonneg n p s b a L)] at h

/-- Upper bound criterion for `discreteCampanatoENorm`. -/
theorem discreteCampanatoENorm_le {n : ℕ} {p : ℝ} {s : ℕ} {b : (Fin n → ℤ) → ℂ} {C : ℝ≥0∞}
    (h : ∀ a L, 1 ≤ L → ENNReal.ofReal (discreteCampanatoOsc n p s b a L) ≤ C) :
    discreteCampanatoENorm n p s b ≤ C := iSup_le fun a ↦ iSup₂_le (h a)

@[simp] theorem discreteCampanatoENorm_of_poly (n : ℕ) (p : ℝ) (s : ℕ) {P : (Fin n → ℤ) → ℂ}
    (hP : P ∈ polySubmodule n s) : discreteCampanatoENorm n p s P = 0 := by
  simp [discreteCampanatoENorm_def, discreteCampanatoOsc_of_poly n p s hP]

/-- The extended Campanato seminorm of the zero sequence is `0`. -/
theorem discreteCampanatoENorm_zero (n : ℕ) (p : ℝ) (s : ℕ) : discreteCampanatoENorm n p s 0 = 0 :=
  discreteCampanatoENorm_of_poly n p s (Submodule.zero_mem _)

@[simp] theorem discreteCampanatoNorm_zero (n : ℕ) (p : ℝ) (s : ℕ) :
    discreteCampanatoNorm n p s 0 = 0 := by simp [discreteCampanatoNorm_def]

@[simp] theorem discreteCampanatoENorm_add_poly (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ)
    {P : (Fin n → ℤ) → ℂ} (hP : P ∈ polySubmodule n s) :
    discreteCampanatoENorm n p s (b + P) = discreteCampanatoENorm n p s b := by
  simp [discreteCampanatoENorm_def, discreteCampanatoOsc_add_poly n p s b hP]

@[simp] theorem discreteCampanatoNorm_add_poly (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ)
    {P : (Fin n → ℤ) → ℂ} (hP : P ∈ polySubmodule n s) :
    discreteCampanatoNorm n p s (b + P) = discreteCampanatoNorm n p s b := by
  simp [discreteCampanatoNorm_def, discreteCampanatoENorm_add_poly n p s b hP]

@[simp] theorem discreteCampanatoENorm_neg (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ) :
    discreteCampanatoENorm n p s (-b) = discreteCampanatoENorm n p s b := by
  simp [discreteCampanatoENorm_def]

@[simp] theorem discreteCampanatoNorm_neg (n : ℕ) (p : ℝ) (s : ℕ) (b : (Fin n → ℤ) → ℂ) :
    discreteCampanatoNorm n p s (-b) = discreteCampanatoNorm n p s b := by
  simp [discreteCampanatoNorm_def]

/-- Homogeneity of `discreteCampanatoENorm`. -/
theorem discreteCampanatoENorm_smul (n : ℕ) (p : ℝ) (s : ℕ) (c : ℂ) (b : (Fin n → ℤ) → ℂ) :
    discreteCampanatoENorm n p s (c • b) = ‖c‖ₑ * discreteCampanatoENorm n p s b := by
  simp only [discreteCampanatoENorm_def, discreteCampanatoOsc_smul,
    ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm, ENNReal.mul_iSup]

/-- Homogeneity of `discreteCampanatoNorm`. -/
theorem discreteCampanatoNorm_smul (n : ℕ) (p : ℝ) (s : ℕ) (c : ℂ) (b : (Fin n → ℤ) → ℂ) :
    discreteCampanatoNorm n p s (c • b) = ‖c‖ * discreteCampanatoNorm n p s b := by
  simp [discreteCampanatoNorm_def, discreteCampanatoENorm_smul, ENNReal.toReal_mul, ← ofReal_norm]

/-- Subadditivity of `discreteCampanatoENorm`. -/
theorem discreteCampanatoENorm_add_le (n : ℕ) (p : ℝ) (s : ℕ) (b₁ b₂ : (Fin n → ℤ) → ℂ) :
    discreteCampanatoENorm n p s (b₁ + b₂) ≤
      discreteCampanatoENorm n p s b₁ + discreteCampanatoENorm n p s b₂ :=
  discreteCampanatoENorm_le fun a L hL ↦
    (ENNReal.ofReal_le_ofReal (discreteCampanatoOsc_add_le n p s b₁ b₂ a L)).trans
      ((ENNReal.ofReal_add (discreteCampanatoOsc_nonneg _ _ _ _ _ _)
        (discreteCampanatoOsc_nonneg _ _ _ _ _ _)).trans_le
        (add_le_add (discreteCampanatoOsc_le_discreteCampanatoENorm a hL)
          (discreteCampanatoOsc_le_discreteCampanatoENorm a hL)))

/-- The zero sequence belongs to `L_{p, s}(ℤ^n)`. -/
theorem memDiscreteCampanato_zero (n : ℕ) (p : ℝ) (s : ℕ) : MemDiscreteCampanato n p s 0 := by
  simp [MemDiscreteCampanato]

/-- Every polynomial of degree `≤ s` belongs to `L_{p, s}(ℤ^n)`. -/
theorem memDiscreteCampanato_of_poly (n : ℕ) (p : ℝ) (s : ℕ) {P : (Fin n → ℤ) → ℂ}
    (hP : P ∈ polySubmodule n s) : MemDiscreteCampanato n p s P := by
      simp [MemDiscreteCampanato, hP]

/-- Closure of `MemDiscreteCampanato` under addition. -/
theorem MemDiscreteCampanato.add {n : ℕ} {p : ℝ} {s : ℕ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (h₁ : MemDiscreteCampanato n p s b₁) (h₂ : MemDiscreteCampanato n p s b₂) :
    MemDiscreteCampanato n p s (b₁ + b₂) :=
  (discreteCampanatoENorm_add_le n p s b₁ b₂).trans_lt (ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩)

/-- Closure of `MemDiscreteCampanato` under scalar multiplication. -/
theorem MemDiscreteCampanato.smul {n : ℕ} {p : ℝ} {s : ℕ} (c : ℂ) {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCampanato n p s b) : MemDiscreteCampanato n p s (c • b) :=
  (discreteCampanatoENorm_smul n p s c b).le.trans_lt (ENNReal.mul_lt_top eNorm_lt_top hb)

/-- Closure of `MemDiscreteCampanato` under negation. -/
theorem MemDiscreteCampanato.neg {n : ℕ} {p : ℝ} {s : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCampanato n p s b) : MemDiscreteCampanato n p s (-b) :=
  (discreteCampanatoENorm_neg n p s b).le.trans_lt hb

/-- Closure of `MemDiscreteCampanato` under subtraction. -/
theorem MemDiscreteCampanato.sub {n : ℕ} {p : ℝ} {s : ℕ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (h₁ : MemDiscreteCampanato n p s b₁) (h₂ : MemDiscreteCampanato n p s b₂) :
    MemDiscreteCampanato n p s (b₁ - b₂) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Closure of `MemDiscreteCampanato` under adding a polynomial of degree `≤ s`. -/
theorem MemDiscreteCampanato.add_poly {n : ℕ} {p : ℝ} {s : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCampanato n p s b) {P : (Fin n → ℤ) → ℂ} (hP : P ∈ polySubmodule n s) :
    MemDiscreteCampanato n p s (b + P) :=
  (discreteCampanatoENorm_add_poly n p s b hP).le.trans_lt hb

/-- Degree-`0` polynomial projection equals the cube mean `discreteCubeMean`. -/
theorem discreteCubePolyProj_zero_eqOn {n : ℕ} (a : Fin n → ℤ) {L : ℕ} (hL : 1 ≤ L)
    (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discreteCubePolyProj a L 0 b j = discreteCubeMean b (discreteCube a L) := by
  obtain ⟨c, hc⟩ := isPolyOfDeg_iff.mp (isPolyOfDeg_discreteCubePolyProj a L 0 b)
  have hpoly0 : polyIdxFinset n 0 = {0} := by
    ext β; simp only [mem_polyIdxFinset, Finset.mem_singleton, Nat.le_zero]
    exact ⟨fun h ↦ funext fun l ↦ Nat.eq_zero_of_le_zero ((Finset.single_le_sum
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans h.le), fun h ↦ by simp [h]⟩
  have hconst (k : Fin n → ℤ) : discreteCubePolyProj a L 0 b k = c 0 := by
    rw [hc]; simp [hpoly0, multiPow_zero_exp]
  have horth := sum_mul_sub_discreteCubePolyProj_eq_zero a L 0 b
    (const_mem_polySubmodule (n := n) (d := 0) (1 : ℂ))
  simp only [one_mul, hconst, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    sub_eq_zero] at horth
  rw [hconst j, discreteCubeMean_def, horth, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr
    (discreteCube_nonempty a hL).card_pos.ne'), one_mul]

/-- Coincidence of `(1, 0)`-Campanato oscillation with cube mean oscillation. -/
theorem discreteCampanatoOsc_one_zero_eq {n : ℕ} (b : (Fin n → ℤ) → ℂ) (a : Fin n → ℤ) {L : ℕ}
    (hL : 1 ≤ L) : discreteCampanatoOsc n 1 0 b a L = discreteCubeMeanOsc b (discreteCube a L) := by
  rw [discreteCampanatoOsc_def, discreteCubeMeanOsc_def]; simp only [inv_one, Real.rpow_neg_one]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [discreteCubePolyProj_zero_eqOn a hL b j]

/-- Coincidence of the `L_{1, 0}(ℤ^n)` seminorm with `discreteCubeBMOENorm`. -/
theorem discreteCampanatoENorm_one_zero_eq_discreteCubeBMOENorm {n : ℕ} (b : (Fin n → ℤ) → ℂ) :
    discreteCampanatoENorm n 1 0 b = discreteCubeBMOENorm b := by
  refine le_antisymm (discreteCampanatoENorm_le fun a L hL ↦ by
    rw [discreteCampanatoOsc_one_zero_eq b a hL]
    exact discreteCubeMeanOsc_le_discreteCubeBMOENorm (isDiscreteCube_discreteCube a hL))
    (discreteCubeBMOENorm_le fun Q hQ ↦ by
      obtain ⟨a, L, hL, rfl⟩ := (isDiscreteCube_def Q).mp hQ
      rw [← discreteCampanatoOsc_one_zero_eq b a hL]
      exact discreteCampanatoOsc_le_discreteCampanatoENorm a hL)

/-- Uniform multiscale projection difference bound on nested cubes with `L₂ ≤ 2 * L₁`. -/
theorem discreteCubePolyProj_sub_le_of_subset (n s : ℕ) :
    ∃ C > (0 : ℝ), ∀ {p : ℝ}, 0 < p → ∀ {b : (Fin n → ℤ) → ℂ},
      MemDiscreteCampanato n p s b → ∀ {a₁ a₂ : Fin n → ℤ} {L₁ L₂ : ℕ},
      1 ≤ L₁ → 1 ≤ L₂ → discreteCube a₁ L₁ ⊆ discreteCube a₂ L₂ → L₂ ≤ 2 * L₁ →
      ∀ {i : Fin n → ℤ}, i ∈ discreteCube a₁ L₁ →
        ‖discreteCubePolyProj a₁ L₁ s b i - discreteCubePolyProj a₂ L₂ s b i‖ ≤
          C * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) * (L₁ : ℝ) ^ ((n : ℝ) * (p⁻¹ - 1)) *
            discreteCampanatoNorm n p s b := by
  obtain ⟨Cp, hCp, hproj⟩ := exists_discreteCubePolyProj_norm_le n s
  refine ⟨Cp, hCp, ?_⟩
  intro p hp₀ b hb a₁ a₂ L₁ L₂ hL₁ hL₂ hsub hL₁₂ i hi
  have hQ₁ : (0 : ℝ) < ((discreteCube a₁ L₁).card : ℝ) :=
    Nat.cast_pos.mpr (discreteCube_nonempty a₁ hL₁).card_pos
  have hL₁p : (0 : ℝ) < (L₁ : ℝ) := Nat.cast_pos.mpr hL₁
  let P₂ := discreteCubePolyProj a₂ L₂ s b
  have hP₂ : IsPolyOfDeg s P₂ := isPolyOfDeg_discreteCubePolyProj a₂ L₂ s b
  rw [show discreteCubePolyProj a₁ L₁ s b i - P₂ i = discreteCubePolyProj a₁ L₁ s (b - P₂) i by
    rw [discreteCubePolyProj_sub a₁ L₁ s b P₂ hi,
      discreteCubePolyProj_eqOn_of_isPolyOfDeg a₁ L₁ s hP₂ hi]]
  have hsum_le : ∑ k ∈ discreteCube a₁ L₁, ‖(b - P₂) k‖ ≤ ∑ k ∈ discreteCube a₂ L₂, ‖b k - P₂ k‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
  have hosc2 : ∑ k ∈ discreteCube a₂ L₂, ‖b k - P₂ k‖ ≤
      ((discreteCube a₂ L₂).card : ℝ) ^ p⁻¹ * discreteCampanatoNorm n p s b := by
    have hosc := discreteCampanatoOsc_le_discreteCampanatoNorm hb a₂ hL₂
    rw [discreteCampanatoOsc_def] at hosc
    have hpos2 : (0 : ℝ) < ((discreteCube a₂ L₂).card : ℝ) :=
      Nat.cast_pos.mpr (discreteCube_nonempty a₂ hL₂).card_pos
    calc ∑ k ∈ discreteCube a₂ L₂, ‖b k - P₂ k‖
        = ((discreteCube a₂ L₂).card : ℝ) ^ p⁻¹ * (((discreteCube a₂ L₂).card : ℝ) ^ (-p⁻¹) *
            ∑ k ∈ discreteCube a₂ L₂, ‖b k - P₂ k‖) := by
          rw [← mul_assoc, ← Real.rpow_add hpos2, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hosc (Real.rpow_nonneg hpos2.le _)
  have hcard1 : ((discreteCube a₁ L₁).card : ℝ) = (L₁ : ℝ) ^ n := by
    rw [card_discreteCube]; norm_cast
  have hcard2 : ((discreteCube a₂ L₂).card : ℝ) ≤ (2 : ℝ) ^ n * (L₁ : ℝ) ^ n := by
    rw [card_discreteCube]; norm_cast
    exact (Nat.pow_le_pow_left hL₁₂ n).trans_eq (mul_pow 2 L₁ n)
  have hpow2 : ((discreteCube a₂ L₂).card : ℝ) ^ p⁻¹ / ((discreteCube a₁ L₁).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * p⁻¹) * (L₁ : ℝ) ^ ((n : ℝ) * (p⁻¹ - 1)) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard2 (inv_nonneg.mpr hp₀.le)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast 2 n,
      ← Real.rpow_natCast (L₁ : ℝ) n, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul hL₁p.le] at h1
    rw [hcard1, ← Real.rpow_natCast (L₁ : ℝ) n, div_le_iff₀ (Real.rpow_pos_of_pos hL₁p _)]
    exact h1.trans_eq (by
      rw [show (L₁ : ℝ) ^ ((n : ℝ) * p⁻¹) =
          (L₁ : ℝ) ^ ((n : ℝ) * (p⁻¹ - 1)) * (L₁ : ℝ) ^ (n : ℝ) by
        rw [← Real.rpow_add hL₁p]
        rw [show (n : ℝ) * (p⁻¹ - 1) + (n : ℝ) = (n : ℝ) * p⁻¹ by ring]]; ring)
  calc ‖discreteCubePolyProj a₁ L₁ s (b - P₂) i‖
      ≤ Cp * (∑ k ∈ discreteCube a₁ L₁, ‖(b - P₂) k‖) / ((discreteCube a₁ L₁).card : ℝ) :=
        hproj a₁ L₁ hL₁ (b - P₂) i hi
    _ ≤ Cp * (((discreteCube a₂ L₂).card : ℝ) ^ p⁻¹ * discreteCampanatoNorm n p s b) /
          ((discreteCube a₁ L₁).card : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum_le.trans hosc2) hCp.le) hQ₁.le
    _ ≤ Cp * ((2 : ℝ) ^ ((n : ℝ) * p⁻¹) * (L₁ : ℝ) ^ ((n : ℝ) * (p⁻¹ - 1))) *
          discreteCampanatoNorm n p s b := by
        rw [show Cp * (((discreteCube a₂ L₂).card : ℝ) ^ p⁻¹ * discreteCampanatoNorm n p s b) /
            ((discreteCube a₁ L₁).card : ℝ) = Cp * (((discreteCube a₂ L₂).card : ℝ) ^ p⁻¹ /
            ((discreteCube a₁ L₁).card : ℝ)) * discreteCampanatoNorm n p s b by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hCp.le)
          (discreteCampanatoNorm_nonneg _ _ _ _)
    _ = _ := by ring

/-- Seminormed space `L_{p, s}(ℤ^n)` bundled as a sequence type. -/
@[ext] structure DiscreteCampanatoSpace (n : ℕ) (p : ℝ) (s : ℕ) where
  /-- Underlying sequence on `ℤ^n`. -/
  toFun : (Fin n → ℤ) → ℂ
  /-- Finite discrete Campanato seminorm. -/
  mem : MemDiscreteCampanato n p s toFun

namespace DiscreteCampanatoSpace

instance instZero (n : ℕ) (p : ℝ) (s : ℕ) : Zero (DiscreteCampanatoSpace n p s) :=
  ⟨⟨0, memDiscreteCampanato_zero n p s⟩⟩

instance instAdd (n : ℕ) (p : ℝ) (s : ℕ) : Add (DiscreteCampanatoSpace n p s) :=
  ⟨fun a b ↦ ⟨a.toFun + b.toFun, a.mem.add b.mem⟩⟩

instance instNeg (n : ℕ) (p : ℝ) (s : ℕ) : Neg (DiscreteCampanatoSpace n p s) :=
  ⟨fun a ↦ ⟨-a.toFun, a.mem.neg⟩⟩

instance instSub (n : ℕ) (p : ℝ) (s : ℕ) : Sub (DiscreteCampanatoSpace n p s) :=
  ⟨fun a b ↦ ⟨a.toFun - b.toFun, a.mem.sub b.mem⟩⟩

instance instSMul (n : ℕ) (p : ℝ) (s : ℕ) : SMul ℂ (DiscreteCampanatoSpace n p s) :=
  ⟨fun c a ↦ ⟨c • a.toFun, a.mem.smul c⟩⟩

@[simp] theorem zero_toFun {n : ℕ} {p : ℝ} {s : ℕ} :
    (0 : DiscreteCampanatoSpace n p s).toFun = 0 := rfl

@[simp] theorem add_toFun {n : ℕ} {p : ℝ} {s : ℕ} (a b : DiscreteCampanatoSpace n p s) :
    (a + b).toFun = a.toFun + b.toFun := rfl

@[simp] theorem neg_toFun {n : ℕ} {p : ℝ} {s : ℕ} (a : DiscreteCampanatoSpace n p s) :
    (-a).toFun = -a.toFun := rfl

@[simp] theorem sub_toFun {n : ℕ} {p : ℝ} {s : ℕ} (a b : DiscreteCampanatoSpace n p s) :
    (a - b).toFun = a.toFun - b.toFun := rfl

@[simp] theorem smul_toFun {n : ℕ} {p : ℝ} {s : ℕ} (c : ℂ) (a : DiscreteCampanatoSpace n p s) :
    (c • a).toFun = c • a.toFun := rfl

noncomputable instance instSeminormedAddCommGroup (n : ℕ) (p : ℝ) (s : ℕ) :
    SeminormedAddCommGroup (DiscreteCampanatoSpace n p s) where
  add_assoc _ _ _ := by ext j; exact add_assoc _ _ _
  zero_add _ := by ext j; exact zero_add _
  add_zero _ := by ext j; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext j; exact neg_add_cancel _
  add_comm _ _ := by ext j; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext j; exact sub_eq_add_neg _ _
  norm b := discreteCampanatoNorm n p s b.toFun
  dist a b := discreteCampanatoNorm n p s (a.toFun - b.toFun)
  dist_self a := by simp
  dist_comm a b := by rw [← neg_sub b.toFun a.toFun, discreteCampanatoNorm_neg]
  dist_triangle a b c := by
    have hs : a.toFun - c.toFun = (a.toFun - b.toFun) + (b.toFun - c.toFun) := by ext j; simp
    rw [hs, discreteCampanatoNorm_def, discreteCampanatoNorm_def, discreteCampanatoNorm_def]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(a.mem.sub b.mem).ne, (b.mem.sub c.mem).ne⟩)
      (discreteCampanatoENorm_add_le n p s _ _)).trans_eq
      (ENNReal.toReal_add (a.mem.sub b.mem).ne (b.mem.sub c.mem).ne)
  dist_eq a b := by
    rw [show a.toFun - b.toFun = -(-a.toFun + b.toFun) by ext j; simp; ring,
      discreteCampanatoNorm_neg]; rfl

/-- Definitional equation for the seminorm on `DiscreteCampanatoSpace`. -/
theorem norm_def {n : ℕ} {p : ℝ} {s : ℕ} (b : DiscreteCampanatoSpace n p s) :
    ‖b‖ = discreteCampanatoNorm n p s b.toFun := rfl

/-- Definitional equation for the metric distance on `DiscreteCampanatoSpace`. -/
theorem dist_def {n : ℕ} {p : ℝ} {s : ℕ} (a b : DiscreteCampanatoSpace n p s) :
    dist a b = discreteCampanatoNorm n p s (a.toFun - b.toFun) := rfl

instance instModule (n : ℕ) (p : ℝ) (s : ℕ) : Module ℂ (DiscreteCampanatoSpace n p s) where
  one_smul _ := by ext j; simp
  mul_smul _ _ _ := by ext j; simp [mul_assoc]
  smul_zero _ := by ext j; simp
  smul_add _ _ _ := by ext j; simp [mul_add]
  add_smul _ _ _ := by ext j; simp [add_mul]
  zero_smul _ := by ext j; simp

noncomputable instance instNormedSpace (n : ℕ) (p : ℝ) (s : ℕ) :
    NormedSpace ℂ (DiscreteCampanatoSpace n p s) where
  norm_smul_le c b := by rw [norm_def, norm_def, smul_toFun, discreteCampanatoNorm_smul]

end DiscreteCampanatoSpace

end CampanatoSpaces

/-! ### 2. Simplex Newton/Lagrange Interpolation and Higher-Order Dipoles -/

section SimplexInterpolation

/-- Canonical lattice site associated to a multi-index `α : Fin n → ℕ`. -/
@[expose] def simplexSite {n : ℕ} (α : Fin n → ℕ) : Fin n → ℤ := fun l ↦ (α l : ℤ)

/-- Coordinate evaluation of `simplexSite α`. -/
theorem simplexSite_apply {n : ℕ} (α : Fin n → ℕ) (l : Fin n) :
    simplexSite α l = (α l : ℤ) := rfl

/-- Every simplex site `simplexSite α` (`α ∈ I_s`) lies in `discreteCube 0 (s + 1)`. -/
theorem simplexSite_mem_discreteCube {n s : ℕ} {α : Fin n → ℕ} (hα : α ∈ polyIdxFinset n s) :
    simplexSite α ∈ discreteCube (0 : Fin n → ℤ) (s + 1) := by
  rw [mem_discreteCube]; intro l
  have hl := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans
    (mem_polyIdxFinset.mp hα)
  exact ⟨Nat.cast_nonneg _, by
    simp only [simplexSite, Pi.zero_apply, zero_add]; exact_mod_cast (Nat.lt_succ_of_le hl)⟩

/-- Multivariate Newton falling-factorial basis polynomial `∏_l ∏_{r < β l} (j l - r)`. -/
@[expose] def newtonPoly {n : ℕ} (β : Fin n → ℕ) (j : Fin n → ℤ) : ℂ :=
  ∏ l : Fin n, ∏ r ∈ Finset.range (β l), ((j l : ℂ) - (r : ℂ))

private lemma falling_mem_polySubmodule (n : ℕ) (l : Fin n) (d : ℕ) :
    (fun j : Fin n → ℤ ↦ ∏ r ∈ Finset.range d, ((j l : ℂ) - (r : ℂ))) ∈ polySubmodule n d := by
  induction d with
  | zero => simpa using const_mem_polySubmodule (n := n) (d := 0) 1
  | succ d ih =>
    rw [show (fun j : Fin n → ℤ ↦ ∏ r ∈ Finset.range (d + 1), ((j l : ℂ) - (r : ℂ))) =
        (fun j ↦ ∏ r ∈ Finset.range d, ((j l : ℂ) - (r : ℂ))) * (fun j ↦ (j l : ℂ) - d) from
      funext fun j ↦ Finset.prod_range_succ _ d]
    exact mul_mem_polySubmodule le_rfl ih
      (Submodule.sub_mem _ (coord_mem_polySubmodule l le_rfl) (const_mem_polySubmodule _))

/-- `newtonPoly β` lies in `polySubmodule n s` whenever `β ∈ polyIdxFinset n s`. -/
theorem newtonPoly_mem_polySubmodule {n s : ℕ} {β : Fin n → ℕ} (hβ : β ∈ polyIdxFinset n s) :
    newtonPoly β ∈ polySubmodule n s := by
  have hprod : ∀ t : Finset (Fin n),
      (fun j : Fin n → ℤ ↦ ∏ l ∈ t, ∏ r ∈ Finset.range (β l), ((j l : ℂ) - (r : ℂ))) ∈
        polySubmodule n (∑ l ∈ t, β l) := by
    classical
    intro t; induction t using Finset.induction_on with
    | empty => simpa using const_mem_polySubmodule (n := n) (d := 0) 1
    | @insert l t hl ih =>
      rw [Finset.sum_insert hl, show (fun j : Fin n → ℤ ↦ ∏ i ∈ insert l t,
          ∏ r ∈ Finset.range (β i), ((j i : ℂ) - (r : ℂ))) = (fun j ↦ ∏ r ∈ Finset.range (β l),
          ((j l : ℂ) - (r : ℂ))) * (fun j ↦ ∏ i ∈ t, ∏ r ∈ Finset.range (β i),
          ((j i : ℂ) - (r : ℂ))) from funext fun j ↦ Finset.prod_insert hl]
      exact mul_mem_polySubmodule le_rfl (falling_mem_polySubmodule n l (β l)) ih
  exact polySubmodule_mono (mem_polyIdxFinset.mp hβ) (hprod Finset.univ)

private lemma pow_eq_sum_falling (m : ℕ) :
    ∃ c : ℕ → ℂ, ∀ x : ℂ, x ^ m = ∑ d ∈ Finset.range (m + 1),
      c d * ∏ r ∈ Finset.range d, (x - (r : ℂ)) := by
  let F (d : ℕ) (x : ℂ) : ℂ := ∏ r ∈ Finset.range d, (x - (r : ℂ))
  have hF (d : ℕ) (x : ℂ) : x * F d x = F (d + 1) x + (d : ℂ) * F d x := by
    simp only [F, Finset.prod_range_succ]; ring
  induction m with
  | zero => exact ⟨fun _ ↦ 1, fun x ↦ by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun d ↦ (if 1 ≤ d then c (d - 1) else 0) + (if d ≤ m then c d * (d : ℂ) else 0),
      fun x ↦ ?_⟩
    have h1 : ∑ d ∈ Finset.range (m + 1), c d * F (d + 1) x =
        ∑ d ∈ Finset.range (m + 2), (if 1 ≤ d then c (d - 1) else 0) * F d x := by
      rw [Finset.sum_range_succ' (f := fun d ↦ (if 1 ≤ d then c (d - 1) else 0) * F d x)]; simp
    have h2 : ∑ d ∈ Finset.range (m + 1), c d * ((d : ℂ) * F d x) =
        ∑ d ∈ Finset.range (m + 2), (if d ≤ m then c d * (d : ℂ) else 0) * F d x := by
      rw [Finset.sum_range_succ (f := fun d ↦ (if d ≤ m then c d * (d : ℂ) else 0) * F d x),
        ite_eq_right_iff.mpr (by omega), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun d hd ↦ by
        simp [Nat.le_of_lt_succ (Finset.mem_range.mp hd), mul_assoc]
    calc x ^ (m + 1) = x * ∑ d ∈ Finset.range (m + 1), c d * F d x := by rw [pow_succ', hc x]
      _ = (∑ d ∈ Finset.range (m + 1), c d * F (d + 1) x) +
            ∑ d ∈ Finset.range (m + 1), c d * ((d : ℂ) * F d x) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun d _ ↦ by rw [mul_left_comm x, hF, mul_add]
      _ = ∑ d ∈ Finset.range (m + 2), _ := by
          rw [h1, h2, ← Finset.sum_add_distrib]; congr 1; ext d; ring

/-- The Newton basis `{newtonPoly β | β ∈ I_s}` spans `polySubmodule n s`. -/
theorem span_newtonPoly_eq_polySubmodule (n s : ℕ) :
    Submodule.span ℂ ((fun β ↦ newtonPoly β) '' (polyIdxFinset n s : Set (Fin n → ℕ))) =
      polySubmodule n s := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨β, hβ, rfl⟩
    exact newtonPoly_mem_polySubmodule (Finset.mem_coe.mp hβ)
  · rw [polySubmodule_def, Submodule.span_le]; rintro _ ⟨γ, hγ, rfl⟩
    simp only [Finset.mem_coe, mem_polyIdxFinset] at hγ
    choose f hf using fun l : Fin n ↦ pow_eq_sum_falling (γ l)
    let box := Fintype.piFinset fun l : Fin n ↦ Finset.range (γ l + 1)
    have hbox : box ⊆ polyIdxFinset n s := fun α hα ↦ mem_polyIdxFinset.mpr
      ((Finset.sum_le_sum fun l _ ↦ Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Fintype.mem_piFinset.mp hα l))).trans hγ)
    have hexp : (fun j : Fin n → ℤ ↦ multiPow j γ) =
        ∑ α ∈ box, (∏ l : Fin n, f l (α l)) • newtonPoly α := by
      ext j; rw [Finset.sum_apply, multiPow_def]
      rw [Finset.prod_congr rfl fun l _ ↦ by rw [hf l (j l : ℂ), ← Fin.sum_univ_eq_sum_range],
        Fintype.prod_sum]
      exact Finset.sum_bij (fun α _ l ↦ (α l : ℕ))
        (fun α _ ↦ Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr (α l).isLt)
        (fun _ _ _ _ h ↦ funext fun l ↦ Fin.ext (congrFun h l))
        (fun α hα ↦ ⟨fun l ↦ ⟨α l, Finset.mem_range.mp (Fintype.mem_piFinset.mp hα l)⟩,
          Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, newtonPoly, Finset.prod_mul_distrib])
    change (fun j : Fin n → ℤ ↦ multiPow j γ) ∈ _
    rw [hexp]; exact Submodule.sum_mem _ fun α hα ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, Finset.mem_coe.mpr (hbox hα), rfl⟩)

/-- Triangular vanishing: `newtonPoly β (simplexSite α) = 0` unless `β ≤ α`. -/
theorem newtonPoly_simplexSite_eq_zero_of_not_le {n : ℕ} {α β : Fin n → ℕ} (h : ¬ β ≤ α) :
    newtonPoly β (simplexSite α) = 0 := by
  obtain ⟨l, hl⟩ : ∃ l : Fin n, α l < β l := by by_contra hall; push Not at hall; exact h hall
  exact Finset.prod_eq_zero (Finset.mem_univ l)
    (Finset.prod_eq_zero (Finset.mem_range.mpr hl) (by simp [simplexSite]))

/-- Nonzero diagonal entry `newtonPoly α (simplexSite α) ≠ 0`. -/
theorem newtonPoly_simplexSite_diag_ne_zero {n : ℕ} (α : Fin n → ℕ) :
    newtonPoly α (simplexSite α) ≠ 0 := by
  rw [newtonPoly, Finset.prod_ne_zero_iff]; intro l _; rw [Finset.prod_ne_zero_iff]; intro r hr
  simp only [simplexSite, Int.cast_natCast, sub_ne_zero]
  exact Nat.cast_injective.ne (Finset.mem_range.mp hr).ne'

private lemma eq_of_le_of_sum_le {n : ℕ} {α β : Fin n → ℕ}
    (hle : β ≤ α) (hsum : ∑ l : Fin n, α l ≤ ∑ l : Fin n, β l) : β = α := by
  ext l
  have hdiff : ∑ i : Fin n, (α i - β i) = 0 := by
    have : ∑ i : Fin n, β i + ∑ i : Fin n, (α i - β i) = ∑ i : Fin n, α i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (hle i)
    omega
  exact Nat.le_antisymm (hle l) (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans hdiff.le)))

/-- Evaluation of degree-`≤ s` lattice polynomials on the simplex `{simplexSite α | α ∈ I}`. -/
@[expose] noncomputable def evalOnSimplex (n s : ℕ) :
    polySubmodule n s ≃ₗ[ℂ] (polyIdxFinset n s → ℂ) :=
  let φ : polySubmodule n s →ₗ[ℂ] (polyIdxFinset n s → ℂ) :=
    { toFun := fun P α ↦ P.1 (simplexSite α.1), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  LinearEquiv.ofBijective φ
    ⟨by
      rw [injective_iff_map_eq_zero]; intro P hP
      have hset : (fun β ↦ newtonPoly β) '' (polyIdxFinset n s : Set (Fin n → ℕ)) =
          Set.range fun β : polyIdxFinset n s ↦ newtonPoly β.1 := by ext y; simp
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
        (by rw [← hset, span_newtonPoly_eq_polySubmodule]; exact P.2)
      have hc0 : ∀ d : ℕ, ∀ α : polyIdxFinset n s, ∑ l : Fin n, α.1 l = d → c α = 0 := by
        intro d; induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro α hd
          have hval : (∑ β : polyIdxFinset n s, c β * newtonPoly β.1 (simplexSite α.1)) = 0 := by
            simpa [φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
              (congrFun hc (simplexSite α.1)).trans (congrFun hP α)
          rw [Finset.sum_eq_single α (fun β _ hne ↦ by
            by_cases hle : β.1 ≤ α.1
            · rw [ih (∑ l, β.1 l) (Nat.lt_of_le_of_ne ((Finset.sum_le_sum fun l _ ↦ hle l).trans_eq
                hd) fun hs ↦ hne (Subtype.ext (eq_of_le_of_sum_le hle (hd ▸ hs.ge)))) β rfl,
                zero_mul]
            · rw [newtonPoly_simplexSite_eq_zero_of_not_le hle, mul_zero])
            (fun hnot ↦ absurd (Finset.mem_univ α) hnot)] at hval
          exact (mul_eq_zero.mp hval).resolve_right (newtonPoly_simplexSite_diag_ne_zero α.1)
      ext j; rw [← congrFun hc j, Finset.sum_apply]
      exact Finset.sum_eq_zero fun α _ ↦ by simp [hc0 _ α rfl],
    fun v ↦ by
      have hbuild : ∀ k : ℕ, ∃ P : polySubmodule n s,
          ∀ α : polyIdxFinset n s, ∑ l : Fin n, α.1 l < k → P.1 (simplexSite α.1) = v α := by
        intro k; induction k with
        | zero => exact ⟨0, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
        | succ k ih =>
          obtain ⟨Pk, hPk⟩ := ih
          let corr : (Fin n → ℤ) → ℂ := ∑ α ∈ (polyIdxFinset n s).attach.filter
              (fun α ↦ ∑ l : Fin n, α.1 l = k),
            ((v α - Pk.1 (simplexSite α.1)) / newtonPoly α.1 (simplexSite α.1)) • newtonPoly α.1
          refine ⟨Pk + ⟨corr, Submodule.sum_mem _ fun α _ ↦
            Submodule.smul_mem _ _ (newtonPoly_mem_polySubmodule α.2)⟩, fun β hβ ↦ ?_⟩
          simp only [Submodule.coe_add, Pi.add_apply, corr, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hβ with hlt | heq
          · rw [Finset.sum_eq_zero fun α hα ↦ by
              have hkα : ∑ l : Fin n, α.1 l = k := (Finset.mem_filter.mp hα).2
              have hnot : ¬ α.1 ≤ β.1 := fun hle ↦ by
                have := Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ hle l; omega
              rw [newtonPoly_simplexSite_eq_zero_of_not_le hnot, mul_zero], add_zero]
            exact hPk β hlt
          · rw [Finset.sum_eq_single β (fun α hα hne ↦ by
                have hkα : ∑ l : Fin n, α.1 l = k := (Finset.mem_filter.mp hα).2
                have hnot : ¬ α.1 ≤ β.1 := fun hle ↦
                  hne (Subtype.ext (eq_of_le_of_sum_le hle (by omega)))
                rw [newtonPoly_simplexSite_eq_zero_of_not_le hnot, mul_zero])
              (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_attach _ β, heq⟩) hnot),
              div_mul_cancel₀ _ (newtonPoly_simplexSite_diag_ne_zero β.1)]; ring
      obtain ⟨P, hP⟩ := hbuild (s + 1)
      exact ⟨P, funext fun α ↦ hP α (Nat.lt_succ_of_le (mem_polyIdxFinset.mp α.2))⟩⟩

/-- Dual Lagrange basis polynomial `simplexLagrangePoly n s α ∈ polySubmodule n s`. -/
@[expose] noncomputable def simplexLagrangePoly (n s : ℕ) (α : Fin n → ℕ) : (Fin n → ℤ) → ℂ :=
  if _hα : α ∈ polyIdxFinset n s then
    ((evalOnSimplex n s).symm (fun β ↦ if α = β.1 then 1 else 0)).1
  else 0

/-- `simplexLagrangePoly n s α` belongs to `polySubmodule n s`. -/
theorem simplexLagrangePoly_mem_polySubmodule (n s : ℕ) (α : Fin n → ℕ) :
    simplexLagrangePoly n s α ∈ polySubmodule n s := by
  dsimp only [simplexLagrangePoly]; split_ifs
  · exact Submodule.coe_mem _
  · exact Submodule.zero_mem _

/-- Kronecker-delta property of `simplexLagrangePoly` on simplex sites. -/
theorem simplexLagrangePoly_apply_simplexSite {n s : ℕ} {α β : Fin n → ℕ}
    (hα : α ∈ polyIdxFinset n s) (hβ : β ∈ polyIdxFinset n s) :
    simplexLagrangePoly n s α (simplexSite β) = if α = β then 1 else 0 := by
  simp only [simplexLagrangePoly, hα, ↓reduceDIte]
  exact congrFun ((evalOnSimplex n s).apply_symm_apply
    (fun γ : polyIdxFinset n s ↦ if α = γ.1 then (1 : ℂ) else 0)) ⟨β, hβ⟩

/-- Lagrange expansion of any degree-`≤ s` polynomial over simplex sites. -/
theorem poly_eq_sum_simplexLagrangePoly {n s : ℕ} {P : (Fin n → ℤ) → ℂ}
    (hP : P ∈ polySubmodule n s) (j : Fin n → ℤ) :
    P j = ∑ α ∈ polyIdxFinset n s, P (simplexSite α) * simplexLagrangePoly n s α j := by
  let Q : (Fin n → ℤ) → ℂ := ∑ α ∈ polyIdxFinset n s, P (simplexSite α) • simplexLagrangePoly n s α
  have heq : (⟨P, hP⟩ : polySubmodule n s) = ⟨Q, Submodule.sum_mem _ fun α _ ↦
      Submodule.smul_mem _ _ (simplexLagrangePoly_mem_polySubmodule n s α)⟩ := by
    apply (evalOnSimplex n s).injective; ext ⟨β, hβ⟩
    change P (simplexSite β) = Q (simplexSite β)
    simp only [Q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single β (fun α hα hne ↦ by
        rw [simplexLagrangePoly_apply_simplexSite hα hβ,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero])
      (fun hnot ↦ absurd hβ hnot), simplexLagrangePoly_apply_simplexSite hβ hβ,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
  simpa [Q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    congrFun (congrArg Subtype.val heq) j

/-- Simplex Lagrange interpolant `interpSimplex n s b ∈ polySubmodule n s`. -/
@[expose] noncomputable def interpSimplex (n s : ℕ) (b : (Fin n → ℤ) → ℂ) : (Fin n → ℤ) → ℂ :=
  fun j ↦ ∑ α ∈ polyIdxFinset n s, b (simplexSite α) * simplexLagrangePoly n s α j

/-- `interpSimplex n s b` lies in `polySubmodule n s`. -/
theorem interpSimplex_mem_polySubmodule (n s : ℕ) (b : (Fin n → ℤ) → ℂ) :
    interpSimplex n s b ∈ polySubmodule n s := by
  rw [show interpSimplex n s b = ∑ α ∈ polyIdxFinset n s,
      b (simplexSite α) • simplexLagrangePoly n s α from
    funext fun j ↦ by simp [interpSimplex, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun α _ ↦
    Submodule.smul_mem _ _ (simplexLagrangePoly_mem_polySubmodule n s α)

/-- `interpSimplex n s b` interpolates `b` at every simplex site `simplexSite β`. -/
theorem interpSimplex_apply_simplexSite (n s : ℕ) (b : (Fin n → ℤ) → ℂ) {β : Fin n → ℕ}
    (hβ : β ∈ polyIdxFinset n s) : interpSimplex n s b (simplexSite β) = b (simplexSite β) := by
  simp only [interpSimplex]
  rw [Finset.sum_eq_single β (fun α hα hne ↦ by
      rw [simplexLagrangePoly_apply_simplexSite hα hβ,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero])
    (fun hnot ↦ absurd hβ hnot), simplexLagrangePoly_apply_simplexSite hβ hβ,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]

/-- `interpSimplex n s` fixes every polynomial of degree `≤ s`. -/
theorem interpSimplex_eq_self {n s : ℕ} {P : (Fin n → ℤ) → ℂ} (hP : P ∈ polySubmodule n s) :
    interpSimplex n s P = P := funext fun j ↦ (poly_eq_sum_simplexLagrangePoly hP j).symm

/-- Higher-order discrete dipole `δ_j - ∑_{α ∈ I_s} L_α(j) δ_{simplexSite α}`. -/
@[expose] noncomputable def dipoleSubSimplex {n : ℕ} (s : ℕ) (j k : Fin n → ℤ) : ℂ :=
  (if k = j then (1 : ℂ) else 0) -
    ∑ α ∈ polyIdxFinset n s, if k = simplexSite α then simplexLagrangePoly n s α j else 0

/-- Definitional equation for `dipoleSubSimplex`. -/
theorem dipoleSubSimplex_def {n : ℕ} (s : ℕ) (j k : Fin n → ℤ) :
    dipoleSubSimplex s j k = (if k = j then (1 : ℂ) else 0) - ∑ α ∈ polyIdxFinset n s,
      if k = simplexSite α then simplexLagrangePoly n s α j else 0 := rfl

/-- `dipoleSubSimplex s j` is supported in `{j} ∪ discreteCube 0 (s + 1)`. -/
theorem dipoleSubSimplex_support {n : ℕ} (s : ℕ) (j : Fin n → ℤ) :
    ∀ k ∉ insert j (discreteCube (0 : Fin n → ℤ) (s + 1)), dipoleSubSimplex s j k = 0 := by
  intro k hk; simp only [Finset.mem_insert, not_or] at hk
  rw [dipoleSubSimplex, ite_eq_right_iff.mpr (fun h ↦ absurd h hk.1), zero_sub, neg_eq_zero]
  exact Finset.sum_eq_zero fun α hα ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ simplexSite_mem_discreteCube hα) hk.2

/-- `dipoleSubSimplex s j` annihilates all polynomials of degree `≤ s`. -/
theorem dipoleSubSimplex_sum_poly_eq_zero {n : ℕ} (s : ℕ) (j : Fin n → ℤ)
    {F : Finset (Fin n → ℤ)} (hFj : j ∈ F)
    (hFs : ∀ α ∈ polyIdxFinset n s, simplexSite α ∈ F)
    {P : (Fin n → ℤ) → ℂ} (hP : P ∈ polySubmodule n s) :
    ∑ k ∈ F, P k * dipoleSubSimplex s j k = 0 := by
  simp_rw [dipoleSubSimplex, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have h1 : ∑ k ∈ F, P k * (if k = j then (1 : ℂ) else 0) = P j := by
    rw [Finset.sum_eq_single j (fun k _ hne ↦ by simp [hne]) (fun h ↦ absurd hFj h)]; simp
  have h2 : ∑ k ∈ F, ∑ α ∈ polyIdxFinset n s,
      P k * (if k = simplexSite α then simplexLagrangePoly n s α j else 0) = P j := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun α hα ↦ ?_).trans (poly_eq_sum_simplexLagrangePoly hP j).symm
    rw [Finset.sum_eq_single (simplexSite α) (fun k _ hne ↦ by simp [hne])
      (fun h ↦ absurd (hFs α hα) h)]; simp
  rw [h1, h2, sub_self]

/-- Every higher-order dipole `dipoleSubSimplex s j` lies in `H^{p, ∞, s}_{at}(ℤ^n)`. -/
theorem memDiscreteAtomicHardy_dipoleSubSimplex {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (s : ℕ)
    (j : Fin n → ℤ) : MemDiscreteAtomicHardy n p ∞ s (dipoleSubSimplex s j) := by
  let F := insert j (discreteCube (0 : Fin n → ℤ) (s + 1))
  have hFQ := subset_cubeContainingFinset F
  exact memDiscreteAtomicHardy_of_support_cube hp₀ (isDiscreteCube_cubeContainingFinset F)
    (fun k hk ↦ dipoleSubSimplex_support s j k fun h ↦ hk (hFQ h))
    (fun _ hβ ↦ dipoleSubSimplex_sum_poly_eq_zero s j (hFQ (Finset.mem_insert_self j _))
      (fun _ hα ↦ hFQ (Finset.mem_insert_of_mem (simplexSite_mem_discreteCube hα)))
      (multiPow_mem_polySubmodule hβ))

/-- Higher-order dipole `dipoleSubSimplex s j` in `DiscreteAtomicHardySpace n p ∞ s`. -/
@[expose] noncomputable def dipoleSubSimplexHardy (n : ℕ) (p : ℝ) [hp₀ : Fact (0 < p)]
    (s : ℕ) (j : Fin n → ℤ) : DiscreteAtomicHardySpace n p ∞ s :=
  ⟨dipoleSubSimplex s j, memDiscreteAtomicHardy_dipoleSubSimplex hp₀.out s j⟩

@[simp] theorem dipoleSubSimplexHardy_toFun {n : ℕ} {p : ℝ} [Fact (0 < p)]
    (s : ℕ) (j : Fin n → ℤ) : (dipoleSubSimplexHardy n p s j).toFun = dipoleSubSimplex s j := rfl

end SimplexInterpolation

/-! ### 3. Campanato Quotient Completeness and Hardy Dual `DiscreteHardyDual` -/

section CampanatoQuotientAndDual

/-- Kernel of `discreteCampanatoENorm`: vanishing oscillation iff degree-`≤ s` polynomial. -/
theorem discreteCampanatoENorm_eq_zero_iff {n : ℕ} {p : ℝ} {s : ℕ} {b : (Fin n → ℤ) → ℂ} :
    discreteCampanatoENorm n p s b = 0 ↔ b ∈ polySubmodule n s := by
  refine ⟨fun hz ↦ ?_, fun hb ↦ discreteCampanatoENorm_of_poly n p s hb⟩
  suffices h : b = interpSimplex n s b by rw [h]; exact interpSimplex_mem_polySubmodule n s b
  ext j; let F := insert j (discreteCube (0 : Fin n → ℤ) (s + 1))
  obtain ⟨a, L, hL, hQeq⟩ :=
    (isDiscreteCube_def (cubeContainingFinset F)).mp (isDiscreteCube_cubeContainingFinset F)
  have hosc0 : discreteCampanatoOsc n p s b a L = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp
    (le_antisymm (hz ▸ discreteCampanatoOsc_le_discreteCampanatoENorm a hL) bot_le))
    (discreteCampanatoOsc_nonneg n p s b a L)
  have hsum0 : ∑ k ∈ discreteCube a L, ‖b k - discreteCubePolyProj a L s b k‖ = 0 :=
    (mul_eq_zero.mp (discreteCampanatoOsc_def n p s b a L ▸ hosc0)).resolve_left
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (discreteCube_nonempty a hL).card_pos) _).ne'
  have heq_on : ∀ k ∈ F, b k = discreteCubePolyProj a L s b k := fun k hk ↦
    sub_eq_zero.mp (norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ norm_nonneg _).mp hsum0 k (hQeq ▸ subset_cubeContainingFinset F hk)))
  rw [heq_on j (Finset.mem_insert_self j _),
    poly_eq_sum_simplexLagrangePoly (discreteCubePolyProj_mem_polySubmodule a L s b) j]
  exact Finset.sum_congr rfl fun α hα ↦ by
    rw [heq_on (simplexSite α) (Finset.mem_insert_of_mem (simplexSite_mem_discreteCube hα))]

/-- Closed submodule of degree-`≤ s` polynomials in `DiscreteCampanatoSpace n p s`. -/
@[expose] noncomputable def polyCampanatoSubmodule (n : ℕ) (p : ℝ) (s : ℕ) :
    Submodule ℂ (DiscreteCampanatoSpace n p s) where
  carrier := {b | b.toFun ∈ polySubmodule n s}
  zero_mem' := Submodule.zero_mem (polySubmodule n s)
  add_mem' ha hb := Submodule.add_mem (polySubmodule n s) ha hb
  smul_mem' c _ hb := Submodule.smul_mem (polySubmodule n s) c hb

/-- Membership characterization for `polyCampanatoSubmodule`. -/
@[grind =] theorem mem_polyCampanatoSubmodule_iff {n : ℕ} {p : ℝ} {s : ℕ}
    {b : DiscreteCampanatoSpace n p s} :
    b ∈ polyCampanatoSubmodule n p s ↔ b.toFun ∈ polySubmodule n s := Iff.rfl

instance instIsClosedPolyCampanatoSubmodule (n : ℕ) (p : ℝ) (s : ℕ) :
    IsClosed (polyCampanatoSubmodule n p s : Set (DiscreteCampanatoSpace n p s)) := by
  have heq :
      (polyCampanatoSubmodule n p s : Set (DiscreteCampanatoSpace n p s)) = norm ⁻¹' {0} := by
    ext b; simp only [SetLike.mem_coe, mem_polyCampanatoSubmodule_iff, Set.mem_preimage,
      Set.mem_singleton_iff, DiscreteCampanatoSpace.norm_def, discreteCampanatoNorm_def,
      ENNReal.toReal_eq_zero_iff]
    exact ⟨fun h ↦ Or.inl (discreteCampanatoENorm_eq_zero_iff.mpr h),
      fun h ↦ discreteCampanatoENorm_eq_zero_iff.mp (h.resolve_right b.mem.ne)⟩
  rw [heq]; exact isClosed_singleton.preimage continuous_norm

/-- Quotient Banach space `L_{p, s}(ℤ^n) / 𝒫_s`. -/
abbrev DiscreteCampanatoQuotient (n : ℕ) (p : ℝ) (s : ℕ) : Type :=
  DiscreteCampanatoSpace n p s ⧸ polyCampanatoSubmodule n p s

namespace DiscreteCampanatoQuotient

/-- Quotient map from `MemDiscreteCampanato` to `DiscreteCampanatoQuotient`. -/
@[expose] noncomputable def mk {n : ℕ} {p : ℝ} {s : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCampanato n p s b) : DiscreteCampanatoQuotient n p s :=
  Submodule.Quotient.mk ⟨b, hb⟩

/-- Induction principle on `DiscreteCampanatoQuotient` via `MemDiscreteCampanato` classes. -/
theorem induction_on {n : ℕ} {p : ℝ} {s : ℕ} {P : DiscreteCampanatoQuotient n p s → Prop}
    (h : ∀ (b : (Fin n → ℤ) → ℂ) (hb : MemDiscreteCampanato n p s b), P (mk hb)) :
    ∀ q : DiscreteCampanatoQuotient n p s, P q :=
  fun q ↦ Quotient.inductionOn' q fun b ↦ h b.toFun b.mem

@[simp] theorem mk_zero {n : ℕ} {p : ℝ} {s : ℕ} :
    mk (n := n) (p := p) (s := s) (memDiscreteCampanato_zero n p s) = 0 := rfl

/-- Compatibility of `DiscreteCampanatoQuotient.mk` with addition. -/
theorem mk_add {n : ℕ} {p : ℝ} {s : ℕ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (h₁ : MemDiscreteCampanato n p s b₁) (h₂ : MemDiscreteCampanato n p s b₂) :
    mk (h₁.add h₂) = mk h₁ + mk h₂ := rfl

/-- Compatibility of `DiscreteCampanatoQuotient.mk` with negation. -/
theorem mk_neg {n : ℕ} {p : ℝ} {s : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCampanato n p s b) : mk hb.neg = -mk hb := rfl

/-- Compatibility of `DiscreteCampanatoQuotient.mk` with subtraction. -/
theorem mk_sub {n : ℕ} {p : ℝ} {s : ℕ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (h₁ : MemDiscreteCampanato n p s b₁) (h₂ : MemDiscreteCampanato n p s b₂) :
    mk (h₁.sub h₂) = mk h₁ - mk h₂ := rfl

/-- Compatibility of `DiscreteCampanatoQuotient.mk` with scalar multiplication. -/
theorem mk_smul {n : ℕ} {p : ℝ} {s : ℕ} (c : ℂ) {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCampanato n p s b) : mk (hb.smul c) = c • mk hb := rfl

/-- Degree-`≤ s` polynomials map to zero in `DiscreteCampanatoQuotient`. -/
theorem mk_poly {n : ℕ} {p : ℝ} {s : ℕ} {P : (Fin n → ℤ) → ℂ} (hP : P ∈ polySubmodule n s) :
    mk (memDiscreteCampanato_of_poly n p s hP) = 0 := by
  rw [mk, Submodule.Quotient.mk_eq_zero, mem_polyCampanatoSubmodule_iff]; exact hP

/-- Quotient class vanishes iff its representative is a degree-`≤ s` polynomial. -/
theorem mk_eq_zero_iff {n : ℕ} {p : ℝ} {s : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCampanato n p s b) : mk hb = 0 ↔ b ∈ polySubmodule n s := by
  rw [mk, Submodule.Quotient.mk_eq_zero, mem_polyCampanatoSubmodule_iff]

/-- Equality of quotient classes iff difference lies in `polySubmodule n s`. -/
theorem mk_eq_mk_iff {n : ℕ} {p : ℝ} {s : ℕ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (h₁ : MemDiscreteCampanato n p s b₁) (h₂ : MemDiscreteCampanato n p s b₂) :
    mk h₁ = mk h₂ ↔ b₁ - b₂ ∈ polySubmodule n s := by rw [← sub_eq_zero, ← mk_sub, mk_eq_zero_iff]

@[simp] theorem norm_mk {n : ℕ} {p : ℝ} {s : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCampanato n p s b) : ‖mk hb‖ = discreteCampanatoNorm n p s b := by
  refine le_antisymm (Submodule.Quotient.norm_mk_le _ _) ?_
  change discreteCampanatoNorm n p s b ≤ ‖((⟨b, hb⟩ : DiscreteCampanatoSpace n p s) :
    DiscreteCampanatoSpace n p s ⧸ (polyCampanatoSubmodule n p s).toAddSubgroup)‖
  rw [QuotientAddGroup.le_norm_iff]; intro m hm
  have hrel : m - ⟨b, hb⟩ ∈ polyCampanatoSubmodule n p s := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]; exact sub_eq_zero.mpr hm
  obtain ⟨P, hP, hm_eq⟩ : ∃ P ∈ polySubmodule n s, m.toFun = b + P :=
    ⟨m.toFun - b, mem_polyCampanatoSubmodule_iff.mp hrel, by ext j; simp⟩
  rw [DiscreteCampanatoSpace.norm_def, hm_eq, discreteCampanatoNorm_add_poly n p s b hP]

/-- Canonical simplex-vanishing representative `b - interpSimplex n s b`. -/
@[expose] noncomputable def repSimplexCampanato (n : ℕ) (p : ℝ) (s : ℕ) :
    DiscreteCampanatoQuotient n p s →ₗ[ℂ] ((Fin n → ℤ) → ℂ) :=
  (polyCampanatoSubmodule n p s).liftQ
    { toFun := fun b j ↦ b.toFun j - interpSimplex n s b.toFun j
      map_add' := fun b₁ b₂ ↦ by ext j; simp [interpSimplex, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun c b ↦ by ext j; simp [interpSimplex, mul_assoc, ← Finset.mul_sum]; ring }
    fun b hb ↦ by rw [LinearMap.mem_ker]; ext j; simp [interpSimplex_eq_self
      (mem_polyCampanatoSubmodule_iff.mp hb)]

@[simp] theorem repSimplexCampanato_mk {n : ℕ} {p : ℝ} {s : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteCampanato n p s b) (j : Fin n → ℤ) :
    repSimplexCampanato n p s (mk hb) j = b j - interpSimplex n s b j := rfl

/-- `repSimplexCampanato n p s q` belongs to `MemDiscreteCampanato`. -/
theorem memDiscreteCampanato_repSimplexCampanato {n : ℕ} {p : ℝ} {s : ℕ}
    (q : DiscreteCampanatoQuotient n p s) :
    MemDiscreteCampanato n p s (repSimplexCampanato n p s q) := by
  induction q using induction_on with
  | h b hb =>
    rw [show repSimplexCampanato n p s (mk hb) = b + (-interpSimplex n s b) from
      funext fun j ↦ by simp [sub_eq_add_neg]]
    exact hb.add_poly (Submodule.neg_mem _ (interpSimplex_mem_polySubmodule n s b))

@[simp] theorem mk_repSimplexCampanato {n : ℕ} {p : ℝ} {s : ℕ}
    (q : DiscreteCampanatoQuotient n p s) :
    mk (memDiscreteCampanato_repSimplexCampanato q) = q := by
  induction q using induction_on with
  | h b hb =>
    rw [mk_eq_mk_iff, show repSimplexCampanato n p s (mk hb) - b = -interpSimplex n s b from
      funext fun j ↦ by simp [repSimplexCampanato_mk]]
    exact Submodule.neg_mem _ (interpSimplex_mem_polySubmodule n s b)

/-- Pointwise norm estimate for the simplex-normalized representative `repSimplexCampanato`. -/
theorem norm_repSimplexCampanato_apply_le {n : ℕ} {p : ℝ} {s : ℕ}
    (q : DiscreteCampanatoQuotient n p s) (j : Fin n → ℤ) :
    let Q := cubeContainingFinset (insert j (discreteCube (0 : Fin n → ℤ) (s + 1)))
    ‖repSimplexCampanato n p s q j‖ ≤
      (Q.card : ℝ) ^ (p⁻¹) * (1 + ∑ α ∈ polyIdxFinset n s, ‖simplexLagrangePoly n s α j‖) *
        ‖q‖ := by
  induction q using induction_on with
  | h b hb =>
    let F := insert j (discreteCube (0 : Fin n → ℤ) (s + 1))
    obtain ⟨a, L, hL, hQeq⟩ :=
      (isDiscreteCube_def (cubeContainingFinset F)).mp (isDiscreteCube_cubeContainingFinset F)
    have hQ_pos : (0 : ℝ) < ((discreteCube a L).card : ℝ) :=
      Nat.cast_pos.mpr (discreteCube_nonempty a hL).card_pos
    let b' := repSimplexCampanato n p s (mk hb)
    have hb'_mem := memDiscreteCampanato_repSimplexCampanato (mk hb)
    have hb'_norm : discreteCampanatoNorm n p s b' = ‖mk hb‖ := by
      have h1 := norm_mk hb'_mem; rwa [mk_repSimplexCampanato, eq_comm] at h1
    let P := discreteCubePolyProj a L s b'
    have hsum_bd : ∑ i ∈ discreteCube a L, ‖b' i - P i‖ ≤
        ((discreteCube a L).card : ℝ) ^ (p⁻¹) * ‖mk hb‖ := by
      have hosc := discreteCampanatoOsc_le_discreteCampanatoNorm hb'_mem a hL
      rw [discreteCampanatoOsc_def, hb'_norm] at hosc
      calc ∑ i ∈ discreteCube a L, ‖b' i - P i‖
          = ((discreteCube a L).card : ℝ) ^ (p⁻¹) * (((discreteCube a L).card : ℝ) ^ (-p⁻¹) *
              ∑ i ∈ discreteCube a L, ‖b' i - P i‖) := by
            rw [← mul_assoc, ← Real.rpow_add hQ_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hosc (Real.rpow_nonneg hQ_pos.le _)
    have hpt_bd (k : Fin n → ℤ) (hk : k ∈ F) :
        ‖b' k - P k‖ ≤ ((discreteCube a L).card : ℝ) ^ (p⁻¹) * ‖mk hb‖ :=
      (Finset.single_le_sum (f := fun i ↦ ‖b' i - P i‖)
        (fun _ _ ↦ norm_nonneg _) (hQeq ▸ subset_cubeContainingFinset F hk)).trans hsum_bd
    have hPj : ‖P j‖ ≤ (∑ α ∈ polyIdxFinset n s, ‖simplexLagrangePoly n s α j‖) *
        (((discreteCube a L).card : ℝ) ^ (p⁻¹) * ‖mk hb‖) := by
      dsimp only [P]
      rw [poly_eq_sum_simplexLagrangePoly (discreteCubePolyProj_mem_polySubmodule a L s b') j]
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ (norm_mul _ _).le)).trans
        ((Finset.sum_le_sum fun α hα ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans_eq
          (by rw [← Finset.mul_sum, mul_comm]))
      simpa [b', repSimplexCampanato_mk, interpSimplex_apply_simplexSite n s b hα] using
        hpt_bd (simplexSite α) (Finset.mem_insert_of_mem (simplexSite_mem_discreteCube hα))
    dsimp only; rw [hQeq, show ‖b' j‖ = ‖(b' j - P j) + P j‖ by ring_nf]
    exact (norm_add_le _ _).trans
      ((add_le_add (hpt_bd j (Finset.mem_insert_self j _)) hPj).trans_eq (by ring))

end DiscreteCampanatoQuotient

private lemma tendsto_finset_sum' {ι α β : Type*} {l : Filter α} [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {b : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

instance instCompleteSpaceDiscreteCampanatoSpace (n : ℕ) (p : ℝ) (s : ℕ) :
    CompleteSpace (DiscreteCampanatoSpace n p s) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let rep (m : ℕ) : (Fin n → ℤ) → ℂ :=
    DiscreteCampanatoQuotient.repSimplexCampanato n p s (Submodule.Quotient.mk (u m))
  have hrep (m r : ℕ) : rep m - rep r = DiscreteCampanatoQuotient.repSimplexCampanato n p s
      (DiscreteCampanatoQuotient.mk (u m - u r).mem) := by
    dsimp only [rep]; rw [← map_sub, ← Submodule.Quotient.mk_sub]; rfl
  have hpt : ∀ j : Fin n → ℤ, CauchySeq fun m : ℕ ↦ rep m j := fun j ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    let Q := cubeContainingFinset (insert j (discreteCube (0 : Fin n → ℤ) (s + 1)))
    let K : ℝ := (Q.card : ℝ) ^ (p⁻¹) *
      (1 + ∑ α ∈ polyIdxFinset n s, ‖simplexLagrangePoly n s α j‖) + 1
    have hK : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg
      (Nat.cast_nonneg _) _) (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦
      norm_nonneg _))) zero_lt_one
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / K) (div_pos hε hK)
    refine ⟨N, fun m hm r hr ↦ ?_⟩
    rw [Complex.dist_eq, show rep m j - rep r j = (rep m - rep r) j from rfl, hrep]
    have hbd := (DiscreteCampanatoQuotient.norm_repSimplexCampanato_apply_le
      (DiscreteCampanatoQuotient.mk (u m - u r).mem) j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    rw [DiscreteCampanatoQuotient.norm_mk] at hbd
    have hbd' : ‖DiscreteCampanatoQuotient.repSimplexCampanato n p s
        (DiscreteCampanatoQuotient.mk (u m - u r).mem) j‖ ≤ K * dist (u m) (u r) := by
      simpa [DiscreteCampanatoSpace.dist_def] using hbd
    exact hbd'.trans_lt ((mul_lt_mul_of_pos_left (hN m hm r hr) hK).trans_eq
      (mul_div_cancel₀ _ hK.ne'))
  choose bLim hbLim using fun j ↦ cauchySeq_tendsto_of_complete (hpt j)
  obtain ⟨Cp, _, hproj⟩ := exists_discreteCubePolyProj_norm_le n s
  have hosc_bound : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ (a : Fin n → ℤ) (L : ℕ), 1 ≤ L →
      discreteCampanatoOsc n p s (rep m - bLim) a L ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm a L hL ↦ ?_⟩
    have hosc_r : ∀ r ≥ N, discreteCampanatoOsc n p s (rep m - rep r) a L ≤ ε := fun r hr ↦ by
      rw [hrep]; refine (discreteCampanatoOsc_le_discreteCampanatoNorm
        (DiscreteCampanatoQuotient.memDiscreteCampanato_repSimplexCampanato _) a hL).trans ?_
      have h1 := DiscreteCampanatoQuotient.norm_mk
        (DiscreteCampanatoQuotient.memDiscreteCampanato_repSimplexCampanato
          (DiscreteCampanatoQuotient.mk (u m - u r).mem))
      rw [DiscreteCampanatoQuotient.mk_repSimplexCampanato,
        DiscreteCampanatoQuotient.norm_mk] at h1
      rw [← h1, DiscreteCampanatoSpace.sub_toFun, ← DiscreteCampanatoSpace.dist_def]
      exact (hN m hm r hr).le
    have ht_proj : ∀ j ∈ discreteCube a L,
        Tendsto (fun r ↦ discreteCubePolyProj a L s (rep m - rep r) j)
          atTop (𝓝 (discreteCubePolyProj a L s (rep m - bLim) j)) := fun j hj ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun r ↦ (Cp * ∑ i ∈ discreteCube a L, ‖bLim i - rep r i‖) /
          ((discreteCube a L).card : ℝ)) (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) ?_
      · rw [show discreteCubePolyProj a L s (rep m - rep r) j -
            discreteCubePolyProj a L s (rep m - bLim) j =
            discreteCubePolyProj a L s (bLim - rep r) j by
          rw [← discreteCubePolyProj_sub a L s _ _ hj]; congr 1; ext k; simp]
        simpa [Pi.sub_apply] using hproj a L hL (bLim - rep r) j hj
      · have hsum0 : Tendsto (fun r ↦ ∑ i ∈ discreteCube a L, ‖bLim i - rep r i‖) atTop (𝓝 0) := by
          rw [show (0 : ℝ) = ∑ _i ∈ discreteCube a L, (0 : ℝ) by simp]
          exact tendsto_finset_sum' _ fun i _ ↦ by
            simpa [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.mp (hbLim i))
        simpa using (hsum0.const_mul Cp).div_const ((discreteCube a L).card : ℝ)
    exact le_of_tendsto (by
      simp only [discreteCampanatoOsc_def]
      exact tendsto_const_nhds.mul (tendsto_finset_sum' _ fun j hj ↦
        ((tendsto_const_nhds.sub (hbLim j)).sub (ht_proj j hj)).norm))
      (eventually_atTop.mpr ⟨N, hosc_r⟩)
  obtain ⟨N₁, hN₁⟩ := hosc_bound 1 zero_lt_one
  have hbLim_mem : MemDiscreteCampanato n p s bLim := by
    rw [show bLim = rep N₁ - (rep N₁ - bLim) by ext j; simp]
    exact (DiscreteCampanatoQuotient.memDiscreteCampanato_repSimplexCampanato _).sub
      ((discreteCampanatoENorm_le fun a L hL ↦
        ENNReal.ofReal_le_ofReal (hN₁ N₁ le_rfl a L hL)).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨⟨bLim, hbLim_mem⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hosc_bound (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [DiscreteCampanatoSpace.dist_def]; change discreteCampanatoNorm n p s ((u m).toFun - bLim) < ε
  rw [show (u m).toFun - bLim = (rep m - bLim) + interpSimplex n s (u m).toFun from
      funext fun j ↦ by
        simp only [Pi.sub_apply, Pi.add_apply, rep]
        change (u m).toFun j - bLim j = (DiscreteCampanatoQuotient.repSimplexCampanato n p s
          (DiscreteCampanatoQuotient.mk (u m).mem) j - bLim j) + _
        rw [DiscreteCampanatoQuotient.repSimplexCampanato_mk]; ring,
    discreteCampanatoNorm_add_poly n p s _ (interpSimplex_mem_polySubmodule n s _),
    discreteCampanatoNorm_def]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (discreteCampanatoENorm_le fun a L hL ↦
    ENNReal.ofReal_le_ofReal (hN m hm a L hL))
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at htr; linarith

/-- Banach dual `(H^{p, ∞, s}_{at}(ℤ^n))^*` with the atomic supremum norm. -/
@[ext] structure DiscreteHardyDual (n : ℕ) (p : ℝ) (s : ℕ)
    [hp₀ : Fact (0 < p)] [hp₁ : Fact (p ≤ 1)] where
  /-- Underlying continuous linear functional on `H^{p, ∞, s}_{at}(ℤ^n)`. -/
  toCLM : DiscreteAtomicHardySpace n p ∞ s →L[ℂ] ℂ

namespace DiscreteHardyDual

section Basic

variable {n : ℕ} {p : ℝ} {s : ℕ} [hp₀ : Fact (0 < p)]

/-- Finite expansion of any `(p, ∞, s)`-atom as a sum of higher-order dipoles. -/
theorem ofAtom_eq_sum_dipole {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom p ∞ s Q a) :
    DiscreteAtomicHardySpace.ofAtom hp₀.out ha = ∑ j ∈ Q, a j • dipoleSubSimplexHardy n p s j := by
  ext k
  have heval (t : Finset (Fin n → ℤ)) : (∑ j ∈ t, a j • dipoleSubSimplexHardy n p s j).toFun k =
      ∑ j ∈ t, a j * dipoleSubSimplex s j k := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, DiscreteAtomicHardySpace.add_toFun,
        Pi.add_apply, ih, DiscreteAtomicHardySpace.smul_toFun, Pi.smul_apply, smul_eq_mul,
        dipoleSubSimplexHardy_toFun]
  rw [DiscreteAtomicHardySpace.coe_mk, DiscreteAtomicHardySpace.coe_mk]
  change a k = (∑ j ∈ Q, a j • dipoleSubSimplexHardy n p s j).toFun k
  rw [heval Q]; simp_rw [dipoleSubSimplex, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ j ∈ Q, a j * (if k = j then (1 : ℂ) else 0) = a k := by
    by_cases hk : k ∈ Q
    · rw [Finset.sum_eq_single k (fun j _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hk h)]; simp
    · rw [ha.eq_zero_of_notMem k hk]
      exact Finset.sum_eq_zero fun j hj ↦ by simp [show k ≠ j by rintro rfl; exact hk hj]
  have h2 : ∑ j ∈ Q, a j * ∑ α ∈ polyIdxFinset n s,
      (if k = simplexSite α then simplexLagrangePoly n s α j else 0) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    split_ifs
    · simpa [mul_comm] using ha.sum_of_isPolyOfDeg_eq_zero le_rfl
        (simplexLagrangePoly_mem_polySubmodule n s α)
    · simp
  rw [h1, h2, sub_zero]

variable [hp₁ : Fact (p ≤ 1)]

instance instCoeFun : CoeFun (DiscreteHardyDual n p s)
    (fun _ ↦ DiscreteAtomicHardySpace n p ∞ s → ℂ) where coe Λ := Λ.toCLM

@[simp] theorem coe_mk (T : DiscreteAtomicHardySpace n p ∞ s →L[ℂ] ℂ) :
    ((⟨T⟩ : DiscreteHardyDual n p s) : DiscreteAtomicHardySpace n p ∞ s → ℂ) = T := rfl

/-- Canonical Campanato representer `b_Λ(j) = Λ(dipoleSubSimplexHardy n p s j)`. -/
@[expose] noncomputable def rep (Λ : DiscreteHardyDual n p s) (j : Fin n → ℤ) : ℂ :=
  Λ.toCLM (dipoleSubSimplexHardy n p s j)

/-- Definitional equation for `DiscreteHardyDual.rep`. -/
theorem rep_def (Λ : DiscreteHardyDual n p s) (j : Fin n → ℤ) :
    rep Λ j = Λ.toCLM (dipoleSubSimplexHardy n p s j) := rfl

/-- Evaluation of `Λ : DiscreteHardyDual n p s` on a `(p, ∞, s)`-atom via `rep Λ`. -/
theorem apply_ofAtom_eq_sum (Λ : DiscreteHardyDual n p s)
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p ∞ s Q a) :
    Λ.toCLM (DiscreteAtomicHardySpace.ofAtom hp₀.out ha) = ∑ j ∈ Q, rep Λ j * a j := by
  rw [ofAtom_eq_sum_dipole ha, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm, rep]

noncomputable instance instZero : Zero (DiscreteHardyDual n p s) := ⟨⟨0⟩⟩

noncomputable instance instAdd : Add (DiscreteHardyDual n p s) := ⟨fun a b ↦ ⟨a.toCLM + b.toCLM⟩⟩

noncomputable instance instNeg : Neg (DiscreteHardyDual n p s) := ⟨fun a ↦ ⟨-a.toCLM⟩⟩

noncomputable instance instSub : Sub (DiscreteHardyDual n p s) := ⟨fun a b ↦ ⟨a.toCLM - b.toCLM⟩⟩

noncomputable instance instSMul : SMul ℂ (DiscreteHardyDual n p s) := ⟨fun c a ↦ ⟨c • a.toCLM⟩⟩

@[simp] theorem zero_toCLM : (0 : DiscreteHardyDual n p s).toCLM = 0 := rfl

@[simp] theorem add_toCLM (Λ₁ Λ₂ : DiscreteHardyDual n p s) :
    (Λ₁ + Λ₂).toCLM = Λ₁.toCLM + Λ₂.toCLM := rfl

@[simp] theorem neg_toCLM (Λ : DiscreteHardyDual n p s) : (-Λ).toCLM = -Λ.toCLM := rfl

@[simp] theorem sub_toCLM (Λ₁ Λ₂ : DiscreteHardyDual n p s) :
    (Λ₁ - Λ₂).toCLM = Λ₁.toCLM - Λ₂.toCLM := rfl

@[simp] theorem smul_toCLM (c : ℂ) (Λ : DiscreteHardyDual n p s) :
    (c • Λ).toCLM = c • Λ.toCLM := rfl

private lemma atomNormSet_nonempty (Λ : DiscreteHardyDual n p s) :
    (0 : ℝ) ∈ { r : ℝ | ∃ (Q : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ)
      (ha : IsDiscretePQAtom p ∞ s Q a),
      r = ‖Λ.toCLM (DiscreteAtomicHardySpace.ofAtom hp₀.out ha)‖ } :=
  ⟨discreteCube 0 1, 0, isDiscretePQAtom_zero p ∞ s (isDiscreteCube_discreteCube 0 le_rfl), by
    have h0 : DiscreteAtomicHardySpace.ofAtom hp₀.out
        (isDiscretePQAtom_zero p ∞ s (isDiscreteCube_discreteCube (n := n) 0 le_rfl)) = 0 := by
      ext j; simp
    rw [h0, map_zero, norm_zero]⟩

private lemma atomNormSet_bddAbove (Λ : DiscreteHardyDual n p s) :
    BddAbove { r : ℝ | ∃ (Q : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ)
      (ha : IsDiscretePQAtom p ∞ s Q a),
      r = ‖Λ.toCLM (DiscreteAtomicHardySpace.ofAtom hp₀.out ha)‖ } := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (Λ.toCLM.continuous.continuousAt (x := 0)) 1 zero_lt_one
  let t : ℝ := min (1 / 2) (δ / 2); have ht : 0 < t := lt_min (by norm_num) (half_pos hδ)
  let c : ℝ := t ^ p⁻¹; have hc : 0 < c := Real.rpow_pos_of_pos ht _
  refine ⟨c⁻¹, ?_⟩; rintro _ ⟨Q, a, ha, rfl⟩
  let f : DiscreteAtomicHardySpace n p ∞ s := (c : ℂ) • DiscreteAtomicHardySpace.ofAtom hp₀.out ha
  have hdist : dist f 0 < δ := by
    rw [DiscreteAtomicHardySpace.dist_def, DiscreteAtomicHardySpace.zero_toFun, sub_zero,
      DiscreteAtomicHardySpace.smul_toFun, DiscreteAtomicHardySpace.coe_ofAtom]
    have hcp : (‖(c : ℂ)‖ₑ ^ p).toReal = t := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hc.le,
        show c = t ^ p⁻¹ from rfl, ← Real.rpow_mul ht.le, inv_mul_cancel₀ hp₀.out.ne',
        Real.rpow_one]
    exact (ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp₀.out.le (by simp))
      (discreteAtomicHardyEPow_single_atom hp₀.out ha (c : ℂ))).trans_lt
      (hcp ▸ lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
  have hmul : ‖Λ.toCLM (DiscreteAtomicHardySpace.ofAtom hp₀.out ha)‖ * c ≤ 1 := by
    have hlt := hball hdist; rw [map_zero, dist_zero_right] at hlt
    rw [mul_comm, ← show ‖Λ.toCLM f‖ = c *
        ‖Λ.toCLM (DiscreteAtomicHardySpace.ofAtom hp₀.out ha)‖ by
      simp only [f, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]]
    exact hlt.le
  simpa using (le_mul_inv_iff₀ hc).mpr hmul

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (DiscreteHardyDual n p s) where
  add_assoc _ _ _ := by ext x; exact add_assoc _ _ _
  zero_add _ := by ext x; exact zero_add _
  add_zero _ := by ext x; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext x; exact neg_add_cancel _
  add_comm _ _ := by ext x; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext x; exact sub_eq_add_neg _ _
  norm Λ := sSup { r : ℝ | ∃ (Q : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ)
    (ha : IsDiscretePQAtom p ∞ s Q a), r = ‖Λ.toCLM (DiscreteAtomicHardySpace.ofAtom hp₀.out ha)‖ }
  dist Λ₁ Λ₂ := sSup { r : ℝ | ∃ (Q : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ)
    (ha : IsDiscretePQAtom p ∞ s Q a),
    r = ‖(Λ₁ - Λ₂).toCLM (DiscreteAtomicHardySpace.ofAtom hp₀.out ha)‖ }
  dist_self Λ := by
    have h0 : ∀ x, (Λ - Λ).toCLM x = 0 := fun x ↦ by rw [sub_toCLM, sub_apply, sub_self]
    simp_rw [h0, norm_zero]
    exact le_antisymm (csSup_le ⟨0, ⟨discreteCube 0 1, 0, isDiscretePQAtom_zero p ∞ s
      (isDiscreteCube_discreteCube 0 le_rfl), rfl⟩⟩ (by rintro _ ⟨_, _, _, rfl⟩; rfl))
      (le_csSup ⟨0, by rintro _ ⟨_, _, _, rfl⟩; rfl⟩ ⟨discreteCube 0 1, 0,
        isDiscretePQAtom_zero p ∞ s (isDiscreteCube_discreteCube 0 le_rfl), rfl⟩)
  dist_comm Λ₁ Λ₂ := congrArg sSup <| Set.ext fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ by
      rw [sub_toCLM, sub_toCLM, sub_apply, sub_apply, norm_sub_rev]
  dist_triangle Λ₁ Λ₂ Λ₃ := by
    refine csSup_le ⟨0, atomNormSet_nonempty _⟩ ?_; rintro _ ⟨Q, a, ha, rfl⟩
    rw [show (Λ₁ - Λ₃).toCLM (DiscreteAtomicHardySpace.ofAtom hp₀.out ha) =
        (Λ₁ - Λ₂).toCLM (DiscreteAtomicHardySpace.ofAtom hp₀.out ha) +
          (Λ₂ - Λ₃).toCLM (DiscreteAtomicHardySpace.ofAtom hp₀.out ha) by
      simp only [sub_toCLM, sub_apply]; ring]
    exact (norm_add_le _ _).trans (add_le_add
      (le_csSup (atomNormSet_bddAbove (Λ₁ - Λ₂)) ⟨Q, a, ha, rfl⟩)
      (le_csSup (atomNormSet_bddAbove (Λ₂ - Λ₃)) ⟨Q, a, ha, rfl⟩))
  dist_eq Λ₁ Λ₂ := congrArg sSup <| Set.ext fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ by
      rw [sub_toCLM, add_toCLM, neg_toCLM,
        show -Λ₁.toCLM + Λ₂.toCLM = -(Λ₁.toCLM - Λ₂.toCLM) by ext x; simp; ring,
        neg_apply, norm_neg]
  eq_of_dist_eq_zero {Λ₁ Λ₂} h := by
    exact DiscreteHardyDual.ext (sub_eq_zero.mp (DiscreteAtomicHardySpace.ext_of_ofAtom fun ha ↦
      norm_eq_zero.mp (le_antisymm ((le_csSup (atomNormSet_bddAbove (Λ₁ - Λ₂))
        ⟨_, _, ha, rfl⟩).trans_eq h) (norm_nonneg _))))

/-- Every `(p, ∞, s)`-atom satisfies `‖Λ a‖ ≤ ‖Λ‖`. -/
theorem norm_ofAtom_le (Λ : DiscreteHardyDual n p s)
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p ∞ s Q a) :
    ‖Λ.toCLM (DiscreteAtomicHardySpace.ofAtom hp₀.out ha)‖ ≤ ‖Λ‖ :=
  le_csSup (atomNormSet_bddAbove Λ) ⟨Q, a, ha, rfl⟩

/-- Dual norm upper bound from uniform atomic pairing estimates. -/
theorem norm_le_of_forall_ofAtom {Λ : DiscreteHardyDual n p s} {C : ℝ}
    (h : ∀ {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p ∞ s Q a),
      ‖Λ.toCLM (DiscreteAtomicHardySpace.ofAtom hp₀.out ha)‖ ≤ C) : ‖Λ‖ ≤ C :=
  csSup_le ⟨0, atomNormSet_nonempty Λ⟩ (by rintro _ ⟨Q, a, ha, rfl⟩; exact h ha)

/-- Pairing estimate `‖Λ f‖ ≤ ‖Λ‖ * ‖f‖_{H^{p, ∞, s}}` on `DiscreteAtomicHardySpace`. -/
theorem norm_apply_le (Λ : DiscreteHardyDual n p s) (f : DiscreteAtomicHardySpace n p ∞ s) :
    ‖Λ f‖ ≤ ‖Λ‖ * discreteAtomicHardyNorm n p ∞ s f.toFun := by
  refine inf_decomp_mul_le hp₀.out f.mem (norm_nonneg Λ) fun lam Q a hdec ↦ ?_
  have ht := (Λ.toCLM.continuous.tendsto f).comp
    (DiscreteAtomicHardySpace.tendsto_sub_sum_range f.mem hdec)
  have hpart (N : ℕ) : Λ.toCLM
      (∑ k ∈ Finset.range N, lam k • DiscreteAtomicHardySpace.ofAtom hp₀.out (hdec.atom k)) =
      ∑ k ∈ Finset.range N, lam k * ∑ j ∈ Q k, rep Λ j * a k j := by
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by congr 1; exact apply_ofAtom_eq_sum Λ (hdec.atom k)
  simp_rw [Function.comp_def, hpart] at ht
  have hs : Summable fun k : ℕ ↦ lam k * ∑ j ∈ Q k, rep Λ j * a k j :=
    Summable.of_norm_bounded (g := fun k ↦ ‖lam k‖ * ‖Λ‖)
      ((hdec.summable_lam hp₀.out hp₁.out).mul_right _) fun k ↦ by
        rw [norm_mul, ← apply_ofAtom_eq_sum Λ (hdec.atom k)]
        exact mul_le_mul_of_nonneg_left (norm_ofAtom_le Λ (hdec.atom k)) (norm_nonneg (lam k))
  exact norm_tsum_hasSum_decomp_le hp₀.out hp₁.out (norm_nonneg Λ)
    (fun Q' a' ha' ↦ by rw [← apply_ofAtom_eq_sum Λ ha']; exact norm_ofAtom_le Λ ha') hdec
    ((tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ht) ▸ hs.hasSum)

noncomputable instance instModule : Module ℂ (DiscreteHardyDual n p s) where
  one_smul _ := by ext x; simp
  mul_smul _ _ _ := by ext x; simp [mul_assoc]
  smul_zero _ := by ext x; simp
  smul_add _ _ _ := by ext x; simp
  add_smul _ _ _ := by ext x; simp [add_mul]
  zero_smul _ := by ext x; simp

noncomputable instance instNormedSpace : NormedSpace ℂ (DiscreteHardyDual n p s) where
  norm_smul_le c Λ := norm_le_of_forall_ofAtom fun ha ↦ by
    rw [smul_toCLM, smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_ofAtom_le Λ ha) (norm_nonneg c)

instance instCompleteSpace : CompleteSpace (DiscreteHardyDual n p s) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  let M : ℝ := ‖u N₀‖ + 1 + ∑ k ∈ Finset.range (N₀ + 1), ‖u k‖
  have hu_bd : ∀ m : ℕ, ‖u m‖ ≤ M := fun m ↦ by
    by_cases hm : N₀ ≤ m
    · have h1 : ‖u m - u N₀‖ < 1 := by simpa [dist_eq_norm] using hN₀ m hm N₀ le_rfl
      linarith [norm_add_le (u m - u N₀) (u N₀), show ‖u m - u N₀ + u N₀‖ = ‖u m‖ by simp,
        Finset.sum_nonneg (s := Finset.range (N₀ + 1)) fun k _ ↦ norm_nonneg (u k)]
    · linarith [Finset.single_le_sum (f := fun k ↦ ‖u k‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (by omega : m < N₀ + 1)), norm_nonneg (u N₀)]
  have hpt : ∀ f : DiscreteAtomicHardySpace n p ∞ s, CauchySeq fun m : ℕ ↦ (u m) f := fun f ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    let K : ℝ := discreteAtomicHardyNorm n p ∞ s f.toFun + 1
    have hK : 0 < K := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / K) (div_pos hε hK)
    refine ⟨N, fun m hm r hr ↦ ?_⟩
    rw [Complex.dist_eq, show (u m) f - (u r) f = (u m - u r) f from rfl]
    calc ‖(u m - u r) f‖ ≤ ‖u m - u r‖ * discreteAtomicHardyNorm n p ∞ s f.toFun :=
          norm_apply_le (u m - u r) f
      _ ≤ dist (u m) (u r) * K := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (ε / K) * K := mul_lt_mul_of_pos_right (hN m hm r hr) hK
      _ = ε := div_mul_cancel₀ _ hK.ne'
  choose L₀ hL₀ using fun f ↦ cauchySeq_tendsto_of_complete (hpt f)
  have hL₀_bd (f : DiscreteAtomicHardySpace n p ∞ s) :
      ‖L₀ f‖ ≤ M * discreteAtomicHardyNorm n p ∞ s f.toFun :=
    le_of_tendsto (hL₀ f).norm (Eventually.of_forall fun m ↦
      (norm_apply_le (u m) f).trans (mul_le_mul_of_nonneg_right (hu_bd m) ENNReal.toReal_nonneg))
  let Lclm : DiscreteAtomicHardySpace n p ∞ s →L[ℂ] ℂ :=
    { toFun := L₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hL₀ (f + g))
        (by simpa [map_add] using (hL₀ f).add (hL₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hL₀ (c • f))
        (by simpa [map_smul] using tendsto_const_nhds.mul (hL₀ f))
      cont := by
        rw [Metric.continuous_iff]; intro f₀ ε hε
        let M' : ℝ := M + 1
        have hM' : 0 < M' := add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (norm_nonneg _)
          zero_le_one) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) zero_lt_one
        refine ⟨(ε / M') ^ p, Real.rpow_pos_of_pos (div_pos hε hM') p, fun f hf ↦ ?_⟩
        have hnorm_lt : discreteAtomicHardyNorm n p ∞ s (f - f₀).toFun < ε / M' := by
          have hd : (discreteAtomicHardyEPow n p ∞ s (f.toFun - f₀.toFun)).toReal <
              (ε / M') ^ p := by simpa [DiscreteAtomicHardySpace.dist_def] using hf
          have hpow : discreteAtomicHardyNorm n p ∞ s (f - f₀).toFun ^ p =
              (discreteAtomicHardyEPow n p ∞ s (f.toFun - f₀.toFun)).toReal := by
            rw [discreteAtomicHardyNorm_def, discreteAtomicHardyENorm_def, ← ENNReal.toReal_rpow,
              ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp₀.out.ne',
              Real.rpow_one]; rfl
          rw [← hpow] at hd; by_contra hge; push Not at hge
          linarith [Real.rpow_le_rpow (div_pos hε hM').le hge hp₀.out.le]
        rw [Complex.dist_eq, tendsto_nhds_unique ((hL₀ f).sub (hL₀ f₀))
          (by simpa [map_sub] using hL₀ (f - f₀))]
        exact ((hL₀_bd (f - f₀)).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
          zero_le_one) ENNReal.toReal_nonneg)).trans_lt
          ((mul_lt_mul_of_pos_left hnorm_lt hM').trans_eq (mul_div_cancel₀ _ hM'.ne')) }
  refine ⟨⟨Lclm⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_eq_norm]; exact (norm_le_of_forall_ofAtom fun ha ↦
    le_of_tendsto ((tendsto_const_nhds.sub (hL₀ _)).norm) (eventually_atTop.mpr ⟨N, fun r hr ↦
      (norm_ofAtom_le (u m - u r) ha).trans (by
        simpa [dist_eq_norm] using (hN m hm r hr).le)⟩)).trans_lt (half_lt_self hε)

/-- Algebraic linear isomorphism `DiscreteHardyDual n p s ≃ₗ[ℂ] (H^{p, ∞, s} →L[ℂ] ℂ)`. -/
@[expose] noncomputable def equivCLM :
    DiscreteHardyDual n p s ≃ₗ[ℂ] (DiscreteAtomicHardySpace n p ∞ s →L[ℂ] ℂ) where
  toFun := DiscreteHardyDual.toCLM; invFun := DiscreteHardyDual.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Forward application of `equivCLM`. -/
theorem equivCLM_apply (Λ : DiscreteHardyDual n p s) : equivCLM Λ = Λ.toCLM := rfl

/-- Inverse application of `equivCLM`. -/
theorem equivCLM_symm_apply (T : DiscreteAtomicHardySpace n p ∞ s →L[ℂ] ℂ) :
    (equivCLM (n := n) (p := p) (s := s)).symm T = ⟨T⟩ := rfl

end Basic

end DiscreteHardyDual

example : ∃ b : DiscreteCampanatoSpace 2 (1 / 2) 2,
    b.toFun = Pi.single (M := fun _ : Fin 2 → ℤ ↦ ℂ) 0 1 ∧ b.toFun ∉ polySubmodule 2 2 := by
  let δ : (Fin 2 → ℤ) → ℂ := Pi.single 0 1
  obtain ⟨C, hC, hosc⟩ := discreteCampanatoOsc_le_proj_const 2 2
  have hmem : MemDiscreteCampanato 2 (1 / 2) 2 δ := by
    have hbd : ∀ a L, 1 ≤ L → discreteCampanatoOsc 2 (1 / 2) 2 δ a L ≤ C := fun a L hL ↦ by
      have hsum : ∑ j ∈ discreteCube a L, ‖δ j - (0 : (Fin 2 → ℤ) → ℂ) j‖ ≤ 1 := by
        by_cases h0 : (0 : Fin 2 → ℤ) ∈ discreteCube a L
        · rw [← Finset.add_sum_erase _ _ h0, Finset.sum_eq_zero fun j hj ↦ by
            simp [δ, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]]; simp [δ]
        · rw [Finset.sum_eq_zero fun j hj ↦ by
            simp [δ, Pi.single_eq_of_ne (fun (h : j = 0) ↦ h0 (h ▸ hj))]]; exact zero_le_one
      exact (hosc (1 / 2) δ a L hL 0 (Submodule.zero_mem _)).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast
          (discreteCube_nonempty a hL).card_pos) (by norm_num : -(1 / 2 : ℝ)⁻¹ ≤ 0)) hC.le) hsum
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).trans_eq (by ring))
    exact (discreteCampanatoENorm_le fun a L hL ↦ ENNReal.ofReal_le_ofReal (hbd a L hL)).trans_lt
      ENNReal.ofReal_lt_top
  refine ⟨⟨δ, hmem⟩, rfl, fun hpoly ↦ ?_⟩
  have hpoly' : δ ∈ polySubmodule 2 2 := hpoly; obtain ⟨c, hc⟩ := isPolyOfDeg_iff.mp hpoly'
  let φ (f : (Fin 2 → ℤ) → ℂ) : ℂ := f (fun _ ↦ 3) - 3 * f (fun _ ↦ 2) + 3 * f (fun _ ↦ 1) - f 0
  have hφ : ∀ β ∈ polyIdxFinset 2 2, φ (fun j ↦ multiPow j β) = 0 := fun β hβ ↦ by
    have hdeg := mem_polyIdxFinset.mp hβ; rw [Fin.sum_univ_two] at hdeg
    have hpow (k : ℕ) : multiPow (fun _ : Fin 2 ↦ (k : ℤ)) β = (k : ℂ) ^ (β 0 + β 1) := by
      simp [multiPow_def, Fin.prod_univ_two, pow_add]
    simp only [φ, show (fun _ : Fin 2 ↦ (3 : ℤ)) = fun _ ↦ ((3 : ℕ) : ℤ) from rfl,
      show (fun _ : Fin 2 ↦ (2 : ℤ)) = fun _ ↦ ((2 : ℕ) : ℤ) from rfl,
      show (fun _ : Fin 2 ↦ (1 : ℤ)) = fun _ ↦ ((1 : ℕ) : ℤ) from rfl,
      show (0 : Fin 2 → ℤ) = fun _ ↦ ((0 : ℕ) : ℤ) from rfl, hpow]
    rcases (by omega : β 0 + β 1 = 0 ∨ β 0 + β 1 = 1 ∨ β 0 + β 1 = 2) with h | h | h <;>
      rw [h] <;> norm_num
  have h0 : φ δ = 0 := by
    rw [show φ δ = ∑ β ∈ polyIdxFinset 2 2, c β * φ (fun j ↦ multiPow j β) by
      dsimp only [φ]; rw [hc]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun β _ ↦ by ring]
    exact Finset.sum_eq_zero fun β hβ ↦ by rw [hφ β hβ, mul_zero]
  have hne (k : ℤ) (hk : k ≠ 0) : (fun _ : Fin 2 ↦ k) ≠ 0 := fun h ↦ hk (congrFun h 0)
  have h1 : φ δ = -1 := by simp [φ, δ, Pi.single_eq_of_ne (hne 3 (by omega)),
    Pi.single_eq_of_ne (hne 2 (by omega)), Pi.single_eq_of_ne (hne 1 (by omega))]
  rw [h1] at h0; norm_num at h0

example : ∃ Λ : let : Fact ((0 : ℝ) < 1 / 2) := ⟨by norm_num⟩
    let : Fact ((1 / 2 : ℝ) ≤ 1) := ⟨by norm_num⟩
    DiscreteHardyDual 2 (1 / 2) 2, Λ ≠ 0 := by
  let : Fact ((0 : ℝ) < 1 / 2) := ⟨by norm_num⟩; let : Fact ((1 / 2 : ℝ) ≤ 1) := ⟨by norm_num⟩
  let j₀ : Fin 2 → ℤ := fun _ ↦ -1; let b : (Fin 2 → ℤ) → ℂ := Pi.single j₀ 1
  have hpair (g : DiscreteAtomicHardySpace 2 (1 / 2) ∞ 2) :
      atomSpanPairingAux b g = g.toFun j₀ := by
    rw [atomSpanPairingAux_def, tsum_eq_single j₀ fun k hk ↦ by simp [b, Pi.single_eq_of_ne hk]]
    simp [b]
  have hbd : ∀ g ∈ atomSpan 2 (1 / 2) ∞ 2, ‖atomSpanPairingAux b g‖ ≤
      1 * discreteAtomicHardyNorm 2 (1 / 2) ∞ 2 g.toFun := fun g _ ↦ by
    rw [hpair g, one_mul]
    exact norm_apply_le_discreteAtomicHardyNorm (by norm_num) (by norm_num) le_top g.mem j₀
  refine ⟨⟨extendAtomSpanFunctional b zero_le_one hbd⟩, fun h0 ↦ ?_⟩
  let f := dipoleSubSimplexHardy 2 (1 / 2) 2 j₀
  have hf : f ∈ atomSpan 2 (1 / 2) ∞ 2 := mem_atomSpan_of_finite_support
    (fun k hk ↦ dipoleSubSimplex_support 2 j₀ k hk) (fun β hβ ↦ dipoleSubSimplex_sum_poly_eq_zero
      2 j₀ (Finset.mem_insert_self j₀ _) (fun α hα ↦ Finset.mem_insert_of_mem
        (simplexSite_mem_discreteCube hα)) (multiPow_mem_polySubmodule hβ))
  have hval : extendAtomSpanFunctional b zero_le_one hbd f = 1 := by
    rw [extendAtomSpanFunctional_apply_of_mem b zero_le_one hbd hf, hpair f,
      dipoleSubSimplexHardy_toFun, dipoleSubSimplex]
    have hnot : ∀ α ∈ polyIdxFinset 2 2, j₀ ≠ simplexSite α := fun α hα h ↦ by
      have hm := (mem_discreteCube.mp (simplexSite_mem_discreteCube hα) 0).1
      simp only [← h, j₀, Pi.zero_apply] at hm; omega
    simp [Finset.sum_eq_zero fun α hα ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hnot α hα)]
  exact one_ne_zero (by rw [← hval]; exact congrFun (congrArg (fun Λ :
    DiscreteHardyDual 2 (1 / 2) 2 ↦ (Λ : DiscreteAtomicHardySpace 2 (1 / 2) ∞ 2 → ℂ)) h0) f)

end CampanatoQuotientAndDual

end PaperLib.BozaCarroDiscreteHardy
