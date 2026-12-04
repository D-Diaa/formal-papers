/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.OperatorTransform.WeightedAluthge
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic

/-!
# Iterated Aluthge Transforms and Yamazaki's Spectral Radius Formula

Iterated Aluthge transforms `Δ^n(T)` on bounded Hilbert-space endomorphisms, semigroup law,
monotone operator-norm contractivity, quasinormal invariance, scalar homogeneity, Jacobson's
lemma, full spectral and spectral-radius invariance `σ(Δ^n(T)) = σ(T)` and `r(Δ^n(T)) = r(T)`,
Yamazaki's power-norm inequality `‖Δ(T)^{m+1}‖^4 ≤ ‖T^m‖ ‖T^{m+1}‖^2 ‖T^{m+2}‖`, convergence
`lim_{n → ∞} ‖Δ^n(T)‖ = r(T)`, and the 2D nilpotent shift witness `shift2Op`.

## Main declarations

- `PaperLib.ContinuousLinearMap.aluthgeIterate`,
  `PaperLib.ContinuousLinearMap.aluthgeIterate_zero`,
  `PaperLib.ContinuousLinearMap.aluthgeIterate_succ`,
  `PaperLib.ContinuousLinearMap.aluthgeIterate_add`,
  `PaperLib.ContinuousLinearMap.norm_aluthgeIterate_succ_le`,
  `PaperLib.ContinuousLinearMap.norm_aluthgeIterate_le`,
  `PaperLib.ContinuousLinearMap.IsQuasinormal.aluthgeIterate_eq`.
- `PaperLib.ContinuousLinearMap.spectrum_mul_sdiff_singleton_zero`,
  `PaperLib.ContinuousLinearMap.aluthgeTransform_smul`,
  `PaperLib.ContinuousLinearMap.aluthgeIterate_smul`,
  `PaperLib.ContinuousLinearMap.isUnit_aluthgeTransform_iff`,
  `PaperLib.ContinuousLinearMap.spectrum_aluthgeTransform`,
  `PaperLib.ContinuousLinearMap.spectrum_aluthgeIterate`,
  `PaperLib.ContinuousLinearMap.spectralRadius_aluthgeTransform`,
  `PaperLib.ContinuousLinearMap.spectralRadius_aluthgeIterate`,
  `PaperLib.ContinuousLinearMap.gelfandRadius_aluthgeIterate`,
  `PaperLib.ContinuousLinearMap.gelfandRadius_le_norm_aluthgeIterate`,
  `PaperLib.ContinuousLinearMap.toReal_spectralRadius_le_norm_aluthgeIterate`.
- `PaperLib.ContinuousLinearMap.aluthgeTransform_pow_succ`,
  `PaperLib.ContinuousLinearMap.norm_aluthgeTransform_pow_succ_pow_four_le`,
  `PaperLib.ContinuousLinearMap.tendsto_norm_aluthgeIterate_nhds_gelfandRadius`,
  `PaperLib.ContinuousLinearMap.tendsto_norm_aluthgeIterate_nhds_spectralRadius`,
  `PaperLib.ContinuousLinearMap.tendsto_nnnorm_aluthgeIterate_nhds_spectralRadius`.
- `PaperLib.ContinuousLinearMap.aluthgeTransform_shift2Op`,
  `PaperLib.ContinuousLinearMap.norm_shift2Op`,
  `PaperLib.ContinuousLinearMap.spectralRadius_shift2Op`,
  `PaperLib.ContinuousLinearMap.norm_aluthgeIterate_shift2Op_succ`.

## References

- I. Bong Jung, E. Ko, and C. Pearcy, *Spectral pictures of Aluthge transforms of operators*,
  Integral Equations Operator Theory **40** (2001), no. 1, 52–60, `doi:10.1007/bf01202954`.
- I. Bong Jung, E. Ko, and C. Pearcy, *The iterated Aluthge transform of an operator*, Integral
  Equations Operator Theory **45** (2003), no. 4, 375–387, `doi:10.1007/s000200300012`.
- T.-Y. Tam, *$\lambda$-Aluthge iteration and spectral radius*, Integral Equations Operator
  Theory **60** (2008), no. 4, 591–596, `doi:10.1007/s00020-008-1573-x`.
- T. Yamazaki, *An expression of spectral radius via Aluthge transformation*, Proc. Amer. Math.
  Soc. **130** (2002), no. 4, 1131–1137, `doi:10.1090/s0002-9939-01-06283-9`.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section IterateBasic
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The `n`-th **iterated Aluthge transform** `Δ^n(T)` of a bounded Hilbert-space operator `T`. -/
@[expose] noncomputable def aluthgeIterate : ℕ → (H →L[𝕜] H) → (H →L[𝕜] H)
  | 0, T => T
  | n + 1, T => aluthgeTransform (aluthgeIterate n T)

/-- Zero-th iterate of the Aluthge transform is the operator itself. -/
@[simp, grind =] theorem aluthgeIterate_zero (T : H →L[𝕜] H) : aluthgeIterate 0 T = T := rfl

/-- Successor step of the iterated Aluthge transform: `Δ^{n+1}(T) = Δ(Δ^n(T))`. -/
@[simp, grind =] theorem aluthgeIterate_succ (n : ℕ) (T : H →L[𝕜] H) :
    aluthgeIterate (n + 1) T = aluthgeTransform (aluthgeIterate n T) := rfl

/-- Semigroup property of iterated Aluthge transforms: `Δ^{m+n}(T) = Δ^m(Δ^n(T))`. -/
theorem aluthgeIterate_add (m n : ℕ) (T : H →L[𝕜] H) :
    aluthgeIterate (m + n) T = aluthgeIterate m (aluthgeIterate n T) := by
  induction m with
  | zero => rw [zero_add, aluthgeIterate_zero]
  | succ m ih => rw [Nat.succ_add, aluthgeIterate_succ, ih, aluthgeIterate_succ]

/-- One-step operator-norm monotonicity for iterated Aluthge transforms. -/
theorem norm_aluthgeIterate_succ_le (n : ℕ) (T : H →L[𝕜] H) :
    ‖aluthgeIterate (n + 1) T‖ ≤ ‖aluthgeIterate n T‖ :=
  norm_aluthgeTransform_le (aluthgeIterate n T)

/-- Global operator-norm contractivity for iterated Aluthge transforms: `‖Δ^n(T)‖ ≤ ‖T‖`. -/
theorem norm_aluthgeIterate_le (n : ℕ) (T : H →L[𝕜] H) : ‖aluthgeIterate n T‖ ≤ ‖T‖ := by
  induction n with
  | zero => rw [aluthgeIterate_zero]
  | succ n ih => exact (norm_aluthgeIterate_succ_le n T).trans ih

/-- Every quasinormal operator is fixed by all Aluthge iterates `Δ^n(T) = T`. -/
theorem IsQuasinormal.aluthgeIterate_eq {T : H →L[𝕜] H} (hT : IsQuasinormal T) (n : ℕ) :
    aluthgeIterate n T = T := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [aluthgeIterate_succ, ih,
        PaperLib.ContinuousLinearMap.IsQuasinormal.aluthgeTransform_eq hT]
end IterateBasic

section SpectralInvariance

/-- **Jacobson's lemma**: nonzero spectrum is invariant under reversing an operator product. -/
theorem spectrum_mul_sdiff_singleton_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A B : H →L[ℂ] H) :
    spectrum ℂ (A * B) \ {0} = spectrum ℂ (B * A) \ {0} :=
  spectrum.nonzero_mul_comm A B

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Scalar homogeneity of the Aluthge transform: `Δ(c T) = c Δ(T)`. -/
@[simp, grind =] theorem aluthgeTransform_smul (c : ℂ) (T : H →L[ℂ] H) :
    aluthgeTransform (c • T) = c • aluthgeTransform T := by
  rw [← weightedAluthgeTransform_one_half, ← weightedAluthgeTransform_one_half,
    weightedAluthgeTransform_smul c T (by norm_num)]

/-- Scalar homogeneity of iterated Aluthge transforms: `Δ^n(c T) = c Δ^n(T)`. -/
@[simp, grind =] theorem aluthgeIterate_smul (n : ℕ) (c : ℂ) (T : H →L[ℂ] H) :
    aluthgeIterate n (c • T) = c • aluthgeIterate n T := by
  induction n with
  | zero => simp
  | succ n ih => rw [aluthgeIterate_succ, aluthgeIterate_succ, ih, aluthgeTransform_smul]

private lemma isUnit_mul_comm_of_isSelfAdjoint {M : Type*} [Monoid M] [StarMul M]
    {a b : M} (ha : IsSelfAdjoint a) : IsUnit (a * b) ↔ IsUnit (b * a) := by
  have fwd : ∀ {x y : M}, IsSelfAdjoint x → IsUnit (x * y) → IsUnit (y * x) := by
    rintro x y hx ⟨u, hu⟩
    set r : M := y * ((u⁻¹ : Mˣ) : M)
    have hxr : x * r = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
    have hrx : star r * x = 1 := by simpa [hx.star_eq] using congrArg star hxr
    have hr : star r = r := by
      have h := congrArg (· * r) hrx; rwa [mul_assoc, hxr, mul_one, one_mul] at h
    obtain ⟨xu, hxu⟩ : IsUnit x := ⟨⟨x, r, hxr, hr ▸ hrx⟩, rfl⟩
    have hy : y = ((xu⁻¹ * u : Mˣ) : M) := by
      rw [Units.val_mul, hu, ← mul_assoc, ← hxu, Units.inv_mul, one_mul]
    rw [hy, ← hxu, ← Units.val_mul]; exact Units.isUnit _
  refine ⟨fwd ha, fun hba ↦ ?_⟩
  rw [← isUnit_star, star_mul, ha.star_eq] at hba ⊢; exact fwd ha hba

/-- Invertibility invariance under the Aluthge transform:
`IsUnit (aluthgeTransform T) ↔ IsUnit T`. -/
theorem isUnit_aluthgeTransform_iff (T : H →L[ℂ] H) : IsUnit (aluthgeTransform T) ↔ IsUnit T := by
  have h1 : aluthgeTransform T = CFC.sqrt T.modulus * (T.polarFactor * CFC.sqrt T.modulus) := by
    rw [aluthgeTransform_def, mul_assoc]
  have h2 : (T.polarFactor * CFC.sqrt T.modulus) * CFC.sqrt T.modulus = T := by
    rw [mul_assoc, CFC.sqrt_mul_sqrt_self T.modulus T.modulus_nonneg, mul_def,
      T.polarFactor_comp_modulus]
  rw [h1]; conv_rhs => rw [← h2]
  exact isUnit_mul_comm_of_isSelfAdjoint (CFC.sqrt_nonneg T.modulus).isSelfAdjoint

/-- Full spectral invariance under the Aluthge transform: `σ(Δ(T)) = σ(T)`. -/
theorem spectrum_aluthgeTransform (T : H →L[ℂ] H) :
    spectrum ℂ (aluthgeTransform T) = spectrum ℂ T := by
  ext z; by_cases hz : z = 0
  · subst hz; simp only [spectrum.mem_iff, map_zero, zero_sub]
    exact not_congr
      ⟨fun h ↦ by simpa using (isUnit_aluthgeTransform_iff T).mp (by simpa using h.neg),
       fun h ↦ by simpa using ((isUnit_aluthgeTransform_iff T).mpr (by simpa using h.neg)).neg⟩
  · have h := congrArg (z ∈ ·) (spectrum_mul_sdiff_singleton_zero (CFC.sqrt T.modulus)
      (T.polarFactor * CFC.sqrt T.modulus))
    rw [← mul_assoc, ← aluthgeTransform_def, mul_assoc,
      CFC.sqrt_mul_sqrt_self T.modulus T.modulus_nonneg, mul_def, T.polarFactor_comp_modulus] at h
    simpa [Set.mem_sdiff, Set.mem_singleton_iff, hz] using h

/-- Full spectral invariance for all Aluthge iterates: `σ(Δ^n(T)) = σ(T)`. -/
theorem spectrum_aluthgeIterate (n : ℕ) (T : H →L[ℂ] H) :
    spectrum ℂ (aluthgeIterate n T) = spectrum ℂ T := by
  induction n with
  | zero => rw [aluthgeIterate_zero]
  | succ n ih => rw [aluthgeIterate_succ, spectrum_aluthgeTransform, ih]

/-- Spectral-radius invariance under the Aluthge transform: `r(Δ(T)) = r(T)`. -/
theorem spectralRadius_aluthgeTransform (T : H →L[ℂ] H) :
    spectralRadius ℂ (aluthgeTransform T) = spectralRadius ℂ T := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum_aluthgeTransform]

/-- Spectral-radius invariance for all Aluthge iterates: `r(Δ^n(T)) = r(T)`. -/
theorem spectralRadius_aluthgeIterate (n : ℕ) (T : H →L[ℂ] H) :
    spectralRadius ℂ (aluthgeIterate n T) = spectralRadius ℂ T := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, spectrum_aluthgeIterate]

/-- Gelfand-radius invariance for all Aluthge iterates. -/
theorem gelfandRadius_aluthgeIterate (n : ℕ) (T : H →L[ℂ] H) :
    gelfandRadius (aluthgeIterate n T) = gelfandRadius T := by
  have h : ENNReal.ofReal (gelfandRadius (aluthgeIterate n T)) =
      ENNReal.ofReal (gelfandRadius T) := by
    rw [← spectrum.spectralRadius_eq_gelfandRadius, ← spectrum.spectralRadius_eq_gelfandRadius,
      spectralRadius_aluthgeIterate]
  simpa [gelfandRadius_nonneg] using h

/-- The Gelfand radius bounds the operator norm of every Aluthge iterate from below. -/
theorem gelfandRadius_le_norm_aluthgeIterate (n : ℕ) (T : H →L[ℂ] H) :
    gelfandRadius T ≤ ‖aluthgeIterate n T‖ := by
  rw [← gelfandRadius_aluthgeIterate n T]; exact gelfandRadius_le_norm _

/-- The real spectral radius bounds the operator norm of every Aluthge iterate from below. -/
theorem toReal_spectralRadius_le_norm_aluthgeIterate (n : ℕ) (T : H →L[ℂ] H) :
    (spectralRadius ℂ T).toReal ≤ ‖aluthgeIterate n T‖ := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.toReal_ofReal (gelfandRadius_nonneg T)]
  exact gelfandRadius_le_norm_aluthgeIterate n T
end SpectralInvariance

section YamazakiConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Telescoping power formula for the Aluthge transform:
`Δ(T)^{m+1} = |T|^{1/2} T^m V |T|^{1/2}`. -/
theorem aluthgeTransform_pow_succ (T : H →L[ℂ] H) (m : ℕ) :
    aluthgeTransform T ^ (m + 1) =
      CFC.sqrt T.modulus ∘L (T ^ m) ∘L T.polarFactor ∘L CFC.sqrt T.modulus := by
  set R : H →L[ℂ] H := CFC.sqrt T.modulus
  have hVR : (T.polarFactor ∘L R) ∘L R = T := by
    rw [comp_assoc, ← mul_def R R, CFC.sqrt_mul_sqrt_self T.modulus T.modulus_nonneg,
      T.polarFactor_comp_modulus]
  induction m with
  | zero =>
    rw [zero_add, pow_one, pow_zero, one_def, id_comp, aluthgeTransform_def, mul_def, mul_def,
      comp_assoc]
  | succ m ih =>
    rw [pow_succ, ih, mul_def (R ∘L (T ^ m) ∘L T.polarFactor ∘L R),
      aluthgeTransform_def, mul_def R T.polarFactor, mul_def (R ∘L T.polarFactor) R,
      comp_assoc R T.polarFactor R]
    calc (R ∘L (T ^ m) ∘L T.polarFactor ∘L R) ∘L (R ∘L T.polarFactor ∘L R)
        = R ∘L ((T ^ m) ∘L ((T.polarFactor ∘L R) ∘L R)) ∘L T.polarFactor ∘L R := by
          simp only [comp_assoc]
      _ = R ∘L (T ^ (m + 1)) ∘L T.polarFactor ∘L R := by
          rw [hVR, ← mul_def (T ^ m) T, ← pow_succ]

private lemma norm_sqrt_modulus_comp_sq_le (A Y : H →L[ℂ] H) :
    ‖CFC.sqrt A.modulus ∘L Y‖ ^ 2 ≤ ‖A ∘L Y‖ * ‖Y‖ := by
  set R : H →L[ℂ] H := CFC.sqrt A.modulus
  have hR_sa : star R = R := (CFC.sqrt_nonneg A.modulus).isSelfAdjoint.star_eq
  rw [sq, ← mul_def, ← CStarRing.norm_star_mul_self, star_mul, hR_sa, mul_assoc, ← mul_assoc R R Y,
    CFC.sqrt_mul_sqrt_self A.modulus A.modulus_nonneg]
  calc ‖star Y * (A.modulus * Y)‖ ≤ ‖star Y‖ * ‖A.modulus * Y‖ := norm_mul_le _ _
    _ = ‖Y‖ * ‖A * Y‖ := by rw [norm_star, mul_def, mul_def, A.norm_modulus_comp Y]
    _ = ‖A ∘L Y‖ * ‖Y‖ := by rw [mul_comm]; rfl

private lemma norm_comp_polarFactor_comp_sqrt_modulus_sq_le (A Z : H →L[ℂ] H) :
    ‖Z ∘L A.polarFactor ∘L CFC.sqrt A.modulus‖ ^ 2 ≤ ‖Z ∘L A‖ * ‖Z‖ := by
  set R : H →L[ℂ] H := CFC.sqrt A.modulus
  have hR_sa : star R = R := (CFC.sqrt_nonneg A.modulus).isSelfAdjoint.star_eq
  rw [sq, ← mul_def, ← mul_def, ← CStarRing.norm_self_mul_star, star_mul, star_mul, hR_sa]
  have heq : (Z * A.polarFactor * R) * (R * star A.polarFactor * star Z) =
      (Z * A) * (star A.polarFactor * star Z) := by
    simp only [mul_assoc]
    rw [← mul_assoc R R, CFC.sqrt_mul_sqrt_self A.modulus A.modulus_nonneg,
      ← mul_assoc A.polarFactor A.modulus, mul_def A.polarFactor, A.polarFactor_comp_modulus]
  simp only [mul_assoc] at heq ⊢; rw [heq]
  calc ‖Z * (A * (star A.polarFactor * star Z))‖
      ≤ ‖Z * A‖ * ‖star A.polarFactor * star Z‖ := by rw [← mul_assoc]; exact norm_mul_le _ _
    _ ≤ ‖Z * A‖ * (‖star A.polarFactor‖ * ‖star Z‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖Z * A‖ * (1 * ‖Z‖) := by
        rw [norm_star, norm_star]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_polarFactor_le_one A) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖Z ∘L A‖ * ‖Z‖ := by rw [one_mul]; rfl

/-- **Yamazaki's power-norm inequality**:
`‖Δ(T)^{m+1}‖^4 ≤ ‖T^m‖ · ‖T^{m+1}‖^2 · ‖T^{m+2}‖`. -/
theorem norm_aluthgeTransform_pow_succ_pow_four_le (T : H →L[ℂ] H) (m : ℕ) :
    ‖aluthgeTransform T ^ (m + 1)‖ ^ 4 ≤ ‖T ^ m‖ * ‖T ^ (m + 1)‖ ^ 2 * ‖T ^ (m + 2)‖ := by
  set R : H →L[ℂ] H := CFC.sqrt T.modulus
  have h1 : ‖aluthgeTransform T ^ (m + 1)‖ ^ 2 ≤
      ‖(T ^ (m + 1)) ∘L T.polarFactor ∘L R‖ * ‖(T ^ m) ∘L T.polarFactor ∘L R‖ := by
    rw [aluthgeTransform_pow_succ]
    have h := norm_sqrt_modulus_comp_sq_le T ((T ^ m) ∘L T.polarFactor ∘L R)
    rwa [show T ∘L ((T ^ m) ∘L T.polarFactor ∘L R) = (T ^ (m + 1)) ∘L T.polarFactor ∘L R by
      rw [← comp_assoc, ← mul_def T (T ^ m), ← pow_succ']] at h
  have hA : ‖(T ^ (m + 1)) ∘L T.polarFactor ∘L R‖ ^ 2 ≤ ‖T ^ (m + 2)‖ * ‖T ^ (m + 1)‖ := by
    simpa only [← mul_def (T ^ (m + 1)) T, ← pow_succ] using
      norm_comp_polarFactor_comp_sqrt_modulus_sq_le T (T ^ (m + 1))
  have hB : ‖(T ^ m) ∘L T.polarFactor ∘L R‖ ^ 2 ≤ ‖T ^ (m + 1)‖ * ‖T ^ m‖ := by
    simpa only [← mul_def (T ^ m) T, ← pow_succ] using
      norm_comp_polarFactor_comp_sqrt_modulus_sq_le T (T ^ m)
  calc ‖aluthgeTransform T ^ (m + 1)‖ ^ 4
      = (‖aluthgeTransform T ^ (m + 1)‖ ^ 2) ^ 2 := by ring
    _ ≤ (‖(T ^ (m + 1)) ∘L T.polarFactor ∘L R‖ * ‖(T ^ m) ∘L T.polarFactor ∘L R‖) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = ‖(T ^ (m + 1)) ∘L T.polarFactor ∘L R‖ ^ 2 * ‖(T ^ m) ∘L T.polarFactor ∘L R‖ ^ 2 := by ring
    _ ≤ (‖T ^ (m + 2)‖ * ‖T ^ (m + 1)‖) * (‖T ^ (m + 1)‖ * ‖T ^ m‖) :=
        mul_le_mul hA hB (sq_nonneg _) (by positivity)
    _ = ‖T ^ m‖ * ‖T ^ (m + 1)‖ ^ 2 * ‖T ^ (m + 2)‖ := by ring

private def intChoose (m : ℕ) (j : ℤ) : ℕ := if 0 ≤ j then Nat.choose m j.toNat else 0

private lemma intChoose_succ_succ (m : ℕ) (j : ℤ) :
    intChoose (m + 1) j = intChoose m (j - 1) + intChoose m j := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [intChoose, intChoose, intChoose, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  · simp [intChoose]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    simp only [intChoose, show (0 : ℤ) ≤ (k : ℤ) + 1 by omega, ↓reduceIte,
      show ((k : ℤ) + 1).toNat = k + 1 by omega, show (0 : ℤ) ≤ (k : ℤ) + 1 - 1 by omega,
      show ((k : ℤ) + 1 - 1).toNat = k by omega]
    exact Nat.choose_succ_succ m k

private def binomSum (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc (n + 1 - k) (n + k), Nat.choose (2 * n) j

private lemma binomSum_eq_intChoose (n k : ℕ) :
    binomSum n k = ∑ j ∈ Finset.Icc ((n : ℤ) + 1 - k) ((n : ℤ) + k), intChoose (2 * n) j := by
  unfold binomSum; rcases eq_or_ne k 0 with rfl | _hk0
  · simp
  have hnat : ∀ a : ℕ, (∑ j ∈ Finset.Icc a (n + k), Nat.choose (2 * n) j) =
      ∑ j ∈ Finset.Icc (a : ℤ) ((n : ℤ) + k), intChoose (2 * n) j := fun a ↦ by
    have himg : (Finset.Icc a (n + k)).image (Nat.cast : ℕ → ℤ) =
        Finset.Icc (a : ℤ) ((n : ℤ) + k) := by
      ext x; simp only [Finset.mem_image, Finset.mem_Icc]
      exact ⟨fun ⟨y, ⟨_h1, _h2⟩, hy⟩ ↦ ⟨by omega, by omega⟩,
        fun ⟨_h1, _h2⟩ ↦ ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩⟩
    rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [intChoose]
  by_cases hkn : k ≤ n + 1
  · rw [← show ((n + 1 - k : ℕ) : ℤ) = (n : ℤ) + 1 - k by omega, hnat]
  · rw [show n + 1 - k = 0 by omega, hnat 0]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) fun j hj1 hj2 ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hj1 hj2
    rw [intChoose, ite_eq_right_iff.mpr (by omega)]

private lemma binomSum_succ_succ (n m : ℕ) :
    binomSum (n + 1) (m + 1) = binomSum n m + 2 * binomSum n (m + 1) + binomSum n (m + 2) := by
  have hshift : ∀ (f : ℤ → ℕ) (a b c : ℤ),
      (∑ j ∈ Finset.Icc a b, f (j - c)) = ∑ u ∈ Finset.Icc (a - c) (b - c), f u := fun f a b c ↦ by
    have himg : (Finset.Icc a b).image (· - c) = Finset.Icc (a - c) (b - c) := by
      ext u; simp only [Finset.mem_image, Finset.mem_Icc]
      exact ⟨fun ⟨y, ⟨_h1, _h2⟩, hy⟩ ↦ ⟨by omega, by omega⟩,
        fun ⟨_h1, _h2⟩ ↦ ⟨u + c, ⟨by omega, by omega⟩, by ring⟩⟩
    rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ sub_left_inj.mp h)]
  have hsplit : ∀ (g : ℤ → ℕ) {x y : ℤ}, x + 1 ≤ y →
      (∑ u ∈ Finset.Icc x y, g u) = g x + g (x + 1) + ∑ u ∈ Finset.Icc (x + 2) y, g u :=
    fun g x y h ↦ by
      have hins : Finset.Icc x y = insert x (insert (x + 1) (Finset.Icc (x + 2) y)) := by
        ext u; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hins, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
  simp only [binomSum_eq_intChoose]
  have hpt : ∀ j : ℤ, intChoose (2 * (n + 1)) j =
      intChoose (2 * n) (j - 2) + 2 * intChoose (2 * n) (j - 1) + intChoose (2 * n) j := fun j ↦ by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, intChoose_succ_succ,
      intChoose_succ_succ (2 * n) (j - 1), intChoose_succ_succ (2 * n) j,
      show j - 1 - 1 = j - 2 by ring]; ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hshift _ _ _ 2, hshift _ _ _ 1]
  rw [show Finset.Icc (((n + 1 : ℕ) : ℤ) + 1 - ((m + 1 : ℕ) : ℤ) - 2)
      (((n + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) - 2) =
      Finset.Icc ((n : ℤ) - 1 - m) ((n : ℤ) + m) by congr 1 <;> omega,
    show Finset.Icc (((n + 1 : ℕ) : ℤ) + 1 - ((m + 1 : ℕ) : ℤ) - 1)
      (((n + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) - 1) =
      Finset.Icc ((n : ℤ) + 1 - (m + 1 : ℕ)) ((n : ℤ) + (m + 1 : ℕ)) by congr 1 <;> omega,
    show Finset.Icc (((n + 1 : ℕ) : ℤ) + 1 - ((m + 1 : ℕ) : ℤ))
      (((n + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ)) =
      Finset.Icc ((n : ℤ) + 1 - m) ((n : ℤ) + (m + 2 : ℕ)) by congr 1 <;> omega,
    show Finset.Icc ((n : ℤ) + 1 - (m + 2 : ℕ)) ((n : ℤ) + (m + 2 : ℕ)) =
      Finset.Icc ((n : ℤ) - 1 - m) ((n : ℤ) + (m + 2 : ℕ)) by congr 1; omega,
    hsplit _ (by omega : ((n : ℤ) - 1 - m) + 1 ≤ (n : ℤ) + m),
    hsplit _ (by omega : ((n : ℤ) - 1 - m) + 1 ≤ (n : ℤ) + (m + 2 : ℕ)),
    show ((n : ℤ) - 1 - m) + 2 = (n : ℤ) + 1 - m by ring]
  ring

private noncomputable def aluthgeBinomWeight (n k : ℕ) : ℝ :=
  ((4 : ℝ) ^ n)⁻¹ * (binomSum n k : ℝ)

private lemma succ_mul_choose (m k : ℕ) :
    (m + 1) * Nat.choose m k = (k + 1) * Nat.choose (m + 1) (k + 1) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ n => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < n + 2)]
  | succ m ih =>
    cases k with
    | zero => simp [Nat.choose_succ_succ]; ring
    | succ k =>
      have h := ih k; rw [Nat.choose_succ_succ m k] at h
      rw [Nat.choose_succ_succ (m + 1) (k + 1), mul_add, ← ih (k + 1), Nat.choose_succ_succ m k]
      simp only [Nat.succ_eq_add_one] at h ⊢; linarith

private lemma central_choose_sq_mul_le (n : ℕ) :
    (Nat.choose (2 * n) n) ^ 2 * (n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hsymm : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
      convert Nat.choose_symm (by omega : n ≤ 2 * n + 1) using 2; omega
    have hmul_eq : (n + 1) * Nat.choose (2 * n + 2) (n + 1) =
        2 * (2 * n + 1) * Nat.choose (2 * n) n := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
      calc (n + 1) * ((n + 1) * Nat.choose (2 * n + 2) (n + 1))
          = (n + 1) * ((2 * n + 2) * Nat.choose (2 * n + 1) n) := by
              rw [← succ_mul_choose (2 * n + 1) n]
        _ = (2 * n + 2) * ((n + 1) * Nat.choose (2 * n + 1) (n + 1)) := by rw [hsymm]; ring
        _ = (2 * n + 2) * ((2 * n + 1) * Nat.choose (2 * n) n) := by
              rw [← succ_mul_choose (2 * n) n]
        _ = (n + 1) * (2 * (2 * n + 1) * Nat.choose (2 * n) n) := by ring
    have hpoly : 4 * (2 * n + 1) ^ 2 * (n + 2) ≤ 16 * (n + 1) ^ 3 := by
      have hid : 4 * (2 * n + 1) ^ 2 * (n + 2) + (12 * n + 8) = 16 * (n + 1) ^ 3 := by ring
      omega
    have hstep : (n + 1) ^ 2 * ((Nat.choose (2 * (n + 1)) (n + 1)) ^ 2 * (n + 2)) ≤
        (n + 1) ^ 2 * 16 ^ (n + 1) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring]
      calc (n + 1) ^ 2 * ((Nat.choose (2 * n + 2) (n + 1)) ^ 2 * (n + 2))
          = ((n + 1) * Nat.choose (2 * n + 2) (n + 1)) ^ 2 * (n + 2) := by ring
        _ = (4 * (2 * n + 1) ^ 2 * (n + 2)) * (Nat.choose (2 * n) n) ^ 2 := by rw [hmul_eq]; ring
        _ ≤ (16 * (n + 1) ^ 3) * (Nat.choose (2 * n) n) ^ 2 := Nat.mul_le_mul_right _ hpoly
        _ ≤ (n + 1) ^ 2 * (16 * 16 ^ n) := by
            rw [show (16 * (n + 1) ^ 3) * (Nat.choose (2 * n) n) ^ 2 =
              (n + 1) ^ 2 * (16 * ((Nat.choose (2 * n) n) ^ 2 * (n + 1))) by ring]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)

private lemma aluthgeBinomWeight_one_le (n : ℕ) :
    aluthgeBinomWeight n 1 ≤ 2 / √((n : ℝ) + 1) := by
  have hchoose : Nat.choose (2 * n) (n + 1) ≤ Nat.choose (2 * n) n := by
    cases n with
    | zero => simp
    | succ k =>
      have hsymm : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
        convert Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1) using 2; omega
      have hle : (k + 2) * Nat.choose (2 * (k + 1)) (k + 2) ≤
          (k + 2) * Nat.choose (2 * (k + 1)) (k + 1) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, ← succ_mul_choose (2 * k + 1) (k + 1), ← hsymm,
          succ_mul_choose (2 * k + 1) k]
        exact Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_of_mul_le_mul_left hle (by positivity)
  have hIcc : Finset.Icc (n + 1 - 1) (n + 1) = insert n {n + 1} := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hsum : (binomSum n 1 : ℝ) ≤ 2 * (Nat.choose (2 * n) n : ℝ) := by
    unfold binomSum; rw [hIcc, Finset.sum_insert (by simp), Finset.sum_singleton]
    have hle : (Nat.choose (2 * n) (n + 1) : ℝ) ≤ (Nat.choose (2 * n) n : ℝ) := by
      exact_mod_cast hchoose
    push_cast; linarith
  have hsq_nat : ((Nat.choose (2 * n) n : ℝ) ^ 2) * ((n : ℝ) + 1) ≤ (4 : ℝ) ^ (2 * n) := by
    have hcast : ((Nat.choose (2 * n) n : ℝ) ^ 2) * ((n : ℝ) + 1) ≤ (16 : ℝ) ^ n := by
      exact_mod_cast central_choose_sq_mul_le n
    have h16 : (16 : ℝ) ^ n = (4 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
    linarith
  have hdiv : ((Nat.choose (2 * n) n : ℝ) ^ 2) / (4 : ℝ) ^ (2 * n) ≤ 1 / ((n : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  rw [div_pow, Real.sq_sqrt (by positivity)]
  unfold aluthgeBinomWeight
  calc (((4 : ℝ) ^ n)⁻¹ * (binomSum n 1 : ℝ)) ^ 2
      ≤ (((4 : ℝ) ^ n)⁻¹ * (2 * (Nat.choose (2 * n) n : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsum (by positivity)) 2
    _ = 4 * (((Nat.choose (2 * n) n : ℝ) ^ 2) / (4 : ℝ) ^ (2 * n)) := by
        rw [mul_pow, mul_pow, inv_pow, ← pow_mul, mul_comm n 2]; ring
    _ ≤ 4 * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = 2 ^ 2 / ((n : ℝ) + 1) := by ring

private lemma norm_aluthgeIterate_pow_le_rpow (S : H →L[ℂ] H) {C θ : ℝ}
    (hC : 0 < C) (hθ : 0 < θ) (hS : ∀ k : ℕ, ‖S ^ k‖ ≤ C * θ ^ k) (n k : ℕ) :
    ‖aluthgeIterate n S ^ k‖ ≤ C ^ aluthgeBinomWeight n k * θ ^ k := by
  induction n generalizing k with
  | zero =>
    rw [aluthgeIterate_zero]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [aluthgeBinomWeight, binomSum, opNorm_le_bound]
    · have hw0 : aluthgeBinomWeight 0 k = 1 := by
        unfold aluthgeBinomWeight binomSum
        rw [show 0 + 1 - k = 0 by omega, zero_add, pow_zero, inv_one, one_mul]
        norm_cast; rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj0; cases j with | zero => exact absurd rfl hj0 | succ _ => simp
        · intro h0; exact absurd (Finset.left_mem_Icc.mpr (Nat.zero_le k)) h0
      rw [hw0, Real.rpow_one]; exact hS k
  | succ n ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [aluthgeBinomWeight, binomSum, opNorm_le_bound]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [aluthgeIterate_succ]
    set A : H →L[ℂ] H := aluthgeIterate n S
    have hmul : ‖A ^ m‖ * ‖A ^ (m + 1)‖ ^ 2 * ‖A ^ (m + 2)‖ ≤
        (C ^ aluthgeBinomWeight n m * θ ^ m) *
          (C ^ aluthgeBinomWeight n (m + 1) * θ ^ (m + 1)) ^ 2 *
          (C ^ aluthgeBinomWeight n (m + 2) * θ ^ (m + 2)) :=
      mul_le_mul (mul_le_mul (ih m) (pow_le_pow_left₀ (norm_nonneg _) (ih (m + 1)) 2)
        (sq_nonneg _) (by positivity)) (ih (m + 2)) (norm_nonneg _) (by positivity)
    have hC_exp : (C ^ aluthgeBinomWeight (n + 1) (m + 1)) ^ 4 =
        C ^ aluthgeBinomWeight n m * (C ^ aluthgeBinomWeight n (m + 1)) ^ 2 *
          C ^ aluthgeBinomWeight n (m + 2) := by
      have hreal : (binomSum (n + 1) (m + 1) : ℝ) = (binomSum n m : ℝ) +
          2 * (binomSum n (m + 1) : ℝ) + (binomSum n (m + 2) : ℝ) := by
        exact_mod_cast binomSum_succ_succ n m
      have hw : aluthgeBinomWeight (n + 1) (m + 1) = (aluthgeBinomWeight n m +
          2 * aluthgeBinomWeight n (m + 1) + aluthgeBinomWeight n (m + 2)) / 4 := by
        unfold aluthgeBinomWeight; rw [hreal, pow_succ]; ring
      rw [hw, ← Real.rpow_natCast (C ^ _), ← Real.rpow_natCast (C ^ _), ← Real.rpow_mul hC.le,
        ← Real.rpow_mul hC.le, ← Real.rpow_add hC, ← Real.rpow_add hC]
      congr 1; push_cast; ring
    have hrhs : (C ^ aluthgeBinomWeight n m * θ ^ m) *
        (C ^ aluthgeBinomWeight n (m + 1) * θ ^ (m + 1)) ^ 2 *
        (C ^ aluthgeBinomWeight n (m + 2) * θ ^ (m + 2)) =
        (C ^ aluthgeBinomWeight (n + 1) (m + 1) * θ ^ (m + 1)) ^ 4 := by
      rw [mul_pow (C ^ aluthgeBinomWeight (n + 1) (m + 1)), hC_exp]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity)
      ((norm_aluthgeTransform_pow_succ_pow_four_le A m).trans (hmul.trans_eq hrhs))

/-- **Yamazaki's spectral radius convergence theorem** (Gelfand-radius form):
`lim_{n → ∞} ‖Δ^n(T)‖ = gelfandRadius T`. -/
theorem tendsto_norm_aluthgeIterate_nhds_gelfandRadius (T : H →L[ℂ] H) :
    Tendsto (fun n ↦ ‖aluthgeIterate n T‖) atTop (𝓝 (gelfandRadius T)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set ρ : ℝ := gelfandRadius T + ε
  have hρ_gt : gelfandRadius T < ρ := lt_add_of_pos_right _ hε
  have hρ_pos : 0 < ρ := (gelfandRadius_nonneg T).trans_lt hρ_gt
  set S : H →L[ℂ] H := ((ρ⁻¹ : ℝ) : ℂ) • T
  have hS_rad : gelfandRadius S < 1 := by
    rw [gelfandRadius_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
    exact (mul_lt_mul_of_pos_left hρ_gt (inv_pos.mpr hρ_pos)).trans_eq (inv_mul_cancel₀ hρ_pos.ne')
  set θ : ℝ := (gelfandRadius S + 1) / 2
  have hθ_gt : gelfandRadius S < θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < 1 := by dsimp only [θ]; linarith
  have hθ_pos : 0 < θ := (gelfandRadius_nonneg S).trans_lt hθ_gt
  obtain ⟨C, hC_pos, hC_bound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt S hθ_gt
  have hp1 : Tendsto (fun n ↦ aluthgeBinomWeight n 1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      (fun n ↦ by unfold aluthgeBinomWeight; positivity) aluthgeBinomWeight_one_le
  have hS_lim : Tendsto (fun n ↦ C ^ aluthgeBinomWeight n 1 * θ) atTop (𝓝 θ) := by
    have hrpow : Tendsto (fun n ↦ C ^ aluthgeBinomWeight n 1) atTop (𝓝 (C ^ (0 : ℝ))) :=
      tendsto_const_nhds.rpow hp1 (Or.inl hC_pos.ne')
    rw [Real.rpow_zero] at hrpow; simpa using hrpow.mul tendsto_const_nhds
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hS_lim.eventually (Iio_mem_nhds hθ_lt))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlow : gelfandRadius T ≤ ‖aluthgeIterate n T‖ := gelfandRadius_le_norm_aluthgeIterate n T
  have hS_le : ‖aluthgeIterate n S‖ < 1 := by
    have h1 := norm_aluthgeIterate_pow_le_rpow S hC_pos hθ_pos hC_bound n 1
    rw [pow_one, pow_one] at h1; exact h1.trans_lt (hN n hn)
  have hS_norm : ‖aluthgeIterate n S‖ = ρ⁻¹ * ‖aluthgeIterate n T‖ := by
    rw [aluthgeIterate_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
  have hhigh : ‖aluthgeIterate n T‖ < ρ := by
    rw [hS_norm] at hS_le
    calc ‖aluthgeIterate n T‖ = ρ * (ρ⁻¹ * ‖aluthgeIterate n T‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul]
      _ < ρ * 1 := mul_lt_mul_of_pos_left hS_le hρ_pos
      _ = ρ := mul_one ρ
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith

/-- **Yamazaki's spectral radius convergence theorem** (real spectral-radius form):
`lim_{n → ∞} ‖Δ^n(T)‖ = (spectralRadius ℂ T).toReal`. -/
theorem tendsto_norm_aluthgeIterate_nhds_spectralRadius (T : H →L[ℂ] H) :
    Tendsto (fun n ↦ ‖aluthgeIterate n T‖) atTop (𝓝 (spectralRadius ℂ T).toReal) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.toReal_ofReal (gelfandRadius_nonneg T)]
  exact tendsto_norm_aluthgeIterate_nhds_gelfandRadius T

/-- **Yamazaki's spectral radius convergence theorem** (`ℝ≥0∞` spectral-radius form):
`lim_{n → ∞} (‖Δ^n(T)‖₊ : ℝ≥0∞) = spectralRadius ℂ T`. -/
theorem tendsto_nnnorm_aluthgeIterate_nhds_spectralRadius (T : H →L[ℂ] H) :
    Tendsto (fun n ↦ (‖aluthgeIterate n T‖₊ : ℝ≥0∞)) atTop (𝓝 (spectralRadius ℂ T)) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  have h : Tendsto (fun n ↦ ENNReal.ofReal ‖aluthgeIterate n T‖) atTop
      (𝓝 (ENNReal.ofReal (gelfandRadius T))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_norm_aluthgeIterate_nhds_gelfandRadius T)
  simp_rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal] at h; exact h
end YamazakiConvergence

section Witness

private lemma adjoint_shift2Op_apply (x : WithLp 2 (ℂ × ℂ)) :
    shift2Op.adjoint x = WithLp.toLp 2 (0, (WithLp.ofLp x).1) := by
  apply ext_inner_right ℂ; intro y
  rw [adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]; simp

private lemma modulus_shift2Op : shift2Op.modulus = shift2Op.adjoint ∘L shift2Op := by
  refine (eq_modulus_iff.mpr ⟨isPositive_adjoint_comp_self shift2Op, ?_⟩).symm
  ext x; exact WithLp.ofLp_injective 2 (by simp [adjoint_shift2Op_apply])

/-- The Aluthge transform of the 2D nilpotent shift `shift2Op` vanishes identically. -/
theorem aluthgeTransform_shift2Op : aluthgeTransform shift2Op = 0 := by
  have hpol : shift2Op.polarFactor = shift2Op := by
    refine (eq_polarFactor ?_ fun x hx ↦ ?_).symm
    · rw [modulus_shift2Op]; ext x
      exact WithLp.ofLp_injective 2
        (by simp only [comp_apply, adjoint_shift2Op_apply, shift2Op_apply, WithLp.ofLp_toLp])
    · simp only [LinearMap.mem_ker, coe_coe] at hx; exact hx
  have hsq : (shift2Op.adjoint ∘L shift2Op) * (shift2Op.adjoint ∘L shift2Op) =
      shift2Op.modulus := by
    rw [modulus_shift2Op]; ext x
    exact WithLp.ofLp_injective 2 (by simp [mul_def, adjoint_shift2Op_apply])
  have hpos : (0 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) ≤
      shift2Op.adjoint ∘L shift2Op := by
    rw [← modulus_shift2Op]; exact shift2Op.modulus_nonneg
  rw [aluthgeTransform_def, CFC.sqrt_unique hsq hpos, hpol]
  ext x; exact WithLp.ofLp_injective 2 (by simp [mul_def, adjoint_shift2Op_apply])

/-- The 2D nilpotent shift `shift2Op` has unit operator norm: `‖shift2Op‖ = 1`. -/
theorem norm_shift2Op : ‖shift2Op‖ = 1 := by
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · rw [one_mul]; refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _) ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [shift2Op_apply]; norm_num
  · let e2 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, 1)
    have he2 : ‖e2‖ = 1 := by
      have h : ‖e2‖ ^ 2 = 1 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [e2]
      nlinarith [norm_nonneg e2]
    have hse2 : ‖shift2Op e2‖ = 1 := by
      have h : ‖shift2Op e2‖ ^ 2 = 1 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [e2]
      nlinarith [norm_nonneg (shift2Op e2)]
    have h := shift2Op.le_opNorm e2; rwa [he2, hse2, mul_one] at h

/-- The 2D nilpotent shift `shift2Op` has zero spectral radius: `spectralRadius ℂ shift2Op = 0`. -/
theorem spectralRadius_shift2Op : spectralRadius ℂ shift2Op = 0 := by
  rw [← spectralRadius_aluthgeTransform, aluthgeTransform_shift2Op,
    spectrum.spectralRadius_eq_gelfandRadius, gelfandRadius_zero, ENNReal.ofReal_zero]

/-- All positive Aluthge iterates of `shift2Op` have zero norm: `‖Δ^{n+1}(shift2Op)‖ = 0`. -/
theorem norm_aluthgeIterate_shift2Op_succ (n : ℕ) :
    ‖aluthgeIterate (n + 1) shift2Op‖ = 0 := by
  have hzero : aluthgeIterate (n + 1) shift2Op = 0 := by
    induction n with
    | zero => exact aluthgeTransform_shift2Op
    | succ n ih => rw [aluthgeIterate_succ, ih, aluthgeTransform_zero]
  rw [hzero, norm_zero]
end Witness

end PaperLib.ContinuousLinearMap
