/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.HelfferSjostrand.Representation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Hunziker–Sigal Weighted Helffer–Sjöstrand Functional Calculus

This module develops the Hunziker–Sigal weighted-norm Helffer–Sjöstrand calculus for symbols
`f ∈ C^{ν + 2}(ℝ)` whose derivatives satisfy the `L¹(ℝ)` weighted integrability condition
`N_ν(f, p) := ∑_{m=0}^{ν+2} ∫_ℝ ⟨x⟩^(m - p - 1) |f^(m)(x)| dx < ∞`. For `p ≥ 1`, such symbols
need not be bounded at infinity (for instance `x ↦ log(1 + x^2)` satisfies `N_ν(f, 1) < ∞`), yet
whenever `p ≤ ν` their `p`-th derivative is globally bounded on `ℝ` and the resolvent-power
integral `PaperLib.LinearPMap.helfferSjostrandPowOp A f χ (ν + 1) p` converges in `H →L[ℂ] H` to
`(p!⁻¹ : ℂ) • (A.spectralPVM hA).integral f^(p)`. We also prove sharpness of the remainder order
condition `p ≤ ν` and export the smooth spatial cutoff approximation `LinearPMap.hsSpatialCutoff`
in the weighted seminorm `LinearPMap.hsWeightedNorm`.

## Main declarations

* **Weighted symbol class and seminorm:**
  `LinearPMap.IsWeightedHelfferSjostrandSymbol`, `LinearPMap.isWeightedHelfferSjostrandSymbol_def`,
  `LinearPMap.IsWeightedHelfferSjostrandSymbol.zero`,
  `LinearPMap.IsWeightedHelfferSjostrandSymbol.const_mul`,
  `LinearPMap.IsWeightedHelfferSjostrandSymbol.add`,
  `LinearPMap.IsWeightedHelfferSjostrandSymbol.neg`,
  `LinearPMap.IsWeightedHelfferSjostrandSymbol.sub`,
  `LinearPMap.IsWeightedHelfferSjostrandSymbol.mono_order`, `LinearPMap.hsWeightedNorm`,
  `LinearPMap.hsWeightedNorm_def`, `LinearPMap.hsWeightedNorm_nonneg`,
  `LinearPMap.hsWeightedNorm_zero_fun`, `LinearPMap.hsWeightedNorm_add_le`,
  `LinearPMap.hsWeightedNorm_anti`, `LinearPMap.isWeightedHelfferSjostrandSymbol_of_decay_bound`,
  `LinearPMap.hsWeightedNorm_le_of_decay_bound`,
  `LinearPMap.IsHelfferSjostrandSymbol.isWeightedHelfferSjostrandSymbol`,
  `LinearPMap.ContDiff.isWeightedHelfferSjostrandSymbol_of_hasCompactSupport`,
  `LinearPMap.isWeightedHelfferSjostrandSymbol_invOneAddSqSymbol`.
* **Weighted planar remainder estimate and sharpness of `p ≤ ν`:**
  `LinearPMap.integrable_norm_dbarAlmostAnalyticExt_weighted`,
  `LinearPMap.integrable_dbarAlmostAnalyticExt_weighted`,
  `LinearPMap.integral_norm_dbarAlmostAnalyticExt_weighted_le`,
  `LinearPMap.not_integrable_dbarAlmostAnalyticExt_of_iteratedDeriv_ne_zero`,
  `LinearPMap.not_integrable_dbarAlmostAnalyticExt_invOneAddSqSymbol`,
  `LinearPMap.not_integrable_dbarAlmostAnalyticExt_weighted_of_lt`.
* **Bounded `p`-th derivative, spatial cutoff, and weighted operator representation:**
  `LinearPMap.IsWeightedHelfferSjostrandSymbol.exists_bound_iteratedDeriv`,
  `LinearPMap.boundedBorelIteratedDeriv`, `LinearPMap.boundedBorelIteratedDeriv_apply`,
  `LinearPMap.hsSpatialCutoff`, `LinearPMap.hsSpatialCutoff_def`,
  `LinearPMap.contDiff_hsSpatialCutoff`, `LinearPMap.hasCompactSupport_hsSpatialCutoff`,
  `LinearPMap.isHelfferSjostrandSymbol_hsSpatialCutoff`,
  `LinearPMap.isWeightedHelfferSjostrandSymbol_hsSpatialCutoff`,
  `LinearPMap.tendsto_hsWeightedNorm_hsSpatialCutoff_sub`,
  `LinearPMap.integrable_dbarAlmostAnalyticExt_smul_resolvent_pow_weighted`,
  `LinearPMap.exists_norm_helfferSjostrandPowOp_le_weighted`,
  `LinearPMap.helfferSjostrandPowOp_sub_weighted`,
  `LinearPMap.tendsto_helfferSjostrandPowOp_hsSpatialCutoff`,
  `LinearPMap.helfferSjostrandPowOp_eq_spectralPVM_weighted`,
  `LinearPMap.helfferSjostrandOp_eq_spectralPVM_weighted`,
  `LinearPMap.helfferSjostrand_iteratedDeriv_resolvent_eq_spectralPVM_weighted`,
  `LinearPMap.isWeightedHelfferSjostrandSymbol_log_one_add_sq`,
  `LinearPMap.not_isHelfferSjostrandSymbol_log_one_add_sq_of_nonpos`.

## References

* W. Hunziker and I. M. Sigal, *Time-dependent scattering theory of $N$-body quantum systems*,
  Rev. Math. Phys. **12** (2000), no. 8, 1033–1084, Appendix A.
* B. Helffer and J. Sjöstrand, *Équation de Schrödinger avec champ magnétique et équation de
  Harper*, in *Schrödinger Operators*, Lecture Notes in Phys. 345, Springer (1989), 118–197.
* E. B. Davies, *Spectral Theory and Differential Operators*, Cambridge Studies in Advanced
  Mathematics 42, Cambridge University Press (1995), Chapter 2.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ContDiff BigOperators

namespace LinearPMap

open PaperLib.LinearPMap (continuousOn_resolvent_im_ne_zero iteratedDeriv_resolvent
  helfferSjostrandOp helfferSjostrandOp_def helfferSjostrandPowOp helfferSjostrandPowOp_def
  helfferSjostrandPowOp_zero helfferSjostrandPowOp_eq_spectralPVM_iteratedDeriv)

/-! ### 1. Weighted symbol predicate, seminorm, monotonicity, and decay criteria -/

section WeightedSymbols

private lemma continuous_realBracket_rpow_mul_iteratedDeriv {n m : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hm : m ≤ n) (s : ℝ) :
    Continuous (fun x : ℝ ↦ realBracket x ^ s * |iteratedDeriv m f x|) :=
  (continuous_realBracket.rpow_const fun x ↦ Or.inl (realBracket_ne_zero x)).mul
    ((hf.continuous_iteratedDeriv m (by exact_mod_cast hm)).abs)

/-- Hunziker–Sigal weighted Helffer–Sjöstrand symbol predicate of regularity `ν + 2` and order `p`:
`f ∈ C^{ν + 2}(ℝ)` and `x ↦ ⟨x⟩^(m - p - 1) * |f^(m)(x)|` is integrable for `0 ≤ m ≤ ν + 2`. -/
def IsWeightedHelfferSjostrandSymbol (ν p : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ (ν + 2 : ℕ) f ∧ ∀ m ∈ Finset.range (ν + 3),
    Integrable
      (fun x : ℝ ↦ realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) * |iteratedDeriv m f x|) volume

lemma isWeightedHelfferSjostrandSymbol_def (ν p : ℕ) (f : ℝ → ℝ) :
    IsWeightedHelfferSjostrandSymbol ν p f ↔
      ContDiff ℝ (ν + 2 : ℕ) f ∧ ∀ m ∈ Finset.range (ν + 3),
        Integrable
          (fun x : ℝ ↦ realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) * |iteratedDeriv m f x|)
          volume := Iff.rfl

/-- Hunziker–Sigal weighted seminorm `N_ν(f, p) := ∑_{m=0}^{ν+2} ∫_ℝ ⟨x⟩^(m - p - 1) |f^(m)(x)|`. -/
@[expose] def hsWeightedNorm (ν p : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (ν + 3),
    ∫ x : ℝ, realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) * |iteratedDeriv m f x|

lemma hsWeightedNorm_def (ν p : ℕ) (f : ℝ → ℝ) :
    hsWeightedNorm ν p f = ∑ m ∈ Finset.range (ν + 3),
      ∫ x : ℝ, realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) * |iteratedDeriv m f x| := rfl

lemma hsWeightedNorm_nonneg (ν p : ℕ) (f : ℝ → ℝ) : 0 ≤ hsWeightedNorm ν p f :=
  Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (realBracket_pos x).le _) (abs_nonneg _)

@[simp]
lemma hsWeightedNorm_zero_fun (ν p : ℕ) : hsWeightedNorm ν p (fun _ ↦ 0) = 0 := by
  simp [hsWeightedNorm_def, show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, iteratedDeriv_const_zero]

namespace IsWeightedHelfferSjostrandSymbol

lemma contDiff {ν p : ℕ} {f : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν p f) :
    ContDiff ℝ (ν + 2 : ℕ) f := hf.1

lemma integrable_term {ν p : ℕ} {f : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν p f)
    {m : ℕ} (hm : m ≤ ν + 2) :
    Integrable
      (fun x : ℝ ↦ realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) * |_root_.iteratedDeriv m f x|)
      volume :=
  hf.2 m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

lemma zero (ν p : ℕ) : IsWeightedHelfferSjostrandSymbol ν p 0 :=
  ⟨contDiff_const, fun m _ ↦ by simp [iteratedDeriv_const_zero]⟩

lemma const_mul {ν p : ℕ} {f : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν p f) (c : ℝ) :
    IsWeightedHelfferSjostrandSymbol ν p (fun x ↦ c * f x) := by
  refine ⟨contDiff_const.mul hf.contDiff, fun m hm ↦ ?_⟩
  have heq : (fun x : ℝ ↦ realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) *
      |_root_.iteratedDeriv m (fun t ↦ c * f t) x|) = fun x : ℝ ↦ |c| *
        (realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) * |_root_.iteratedDeriv m f x|) := by
    ext x; rw [iteratedDeriv_const_mul_field, abs_mul]; ring
  rw [heq]; exact (hf.2 m hm).const_mul |c|

lemma add {ν p : ℕ} {f g : ℝ → ℝ}
    (hf : IsWeightedHelfferSjostrandSymbol ν p f) (hg : IsWeightedHelfferSjostrandSymbol ν p g) :
    IsWeightedHelfferSjostrandSymbol ν p (f + g) := by
  refine ⟨hf.contDiff.add hg.contDiff, fun m hm ↦ ?_⟩
  have hm_le : m ≤ ν + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine ((hf.2 m hm).add (hg.2 m hm)).mono'
    (continuous_realBracket_rpow_mul_iteratedDeriv
      (hf.contDiff.add hg.contDiff) hm_le _).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (realBracket_pos x).le _) (abs_nonneg _)),
    iteratedDeriv_add (hf.contDiff.of_le (by exact_mod_cast hm_le)).contDiffAt
      (hg.contDiff.of_le (by exact_mod_cast hm_le)).contDiffAt, Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg (realBracket_pos x).le _)

lemma neg {ν p : ℕ} {f : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν p f) :
    IsWeightedHelfferSjostrandSymbol ν p (-f) := by
  simpa [show (-f : ℝ → ℝ) = fun x ↦ (-1 : ℝ) * f x by ext x; simp] using hf.const_mul (-1)

lemma sub {ν p : ℕ} {f g : ℝ → ℝ}
    (hf : IsWeightedHelfferSjostrandSymbol ν p f) (hg : IsWeightedHelfferSjostrandSymbol ν p g) :
    IsWeightedHelfferSjostrandSymbol ν p (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Monotonicity of `IsWeightedHelfferSjostrandSymbol` in the order parameter `p`. -/
theorem mono_order {ν p p' : ℕ} {f : ℝ → ℝ} (hpp' : p ≤ p')
    (hf : IsWeightedHelfferSjostrandSymbol ν p f) :
    IsWeightedHelfferSjostrandSymbol ν p' f := by
  refine ⟨hf.contDiff, fun m hm ↦ ?_⟩
  have hm_le : m ≤ ν + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine (hf.2 m hm).mono'
    (continuous_realBracket_rpow_mul_iteratedDeriv hf.contDiff hm_le _).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (realBracket_pos x).le _) (abs_nonneg _))]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_realBracket x)
      (by have : (p : ℝ) ≤ p' := Nat.cast_le.mpr hpp'; linarith)) (abs_nonneg _)

end IsWeightedHelfferSjostrandSymbol

/-- Triangle inequality for `hsWeightedNorm` on `IsWeightedHelfferSjostrandSymbol ν p`. -/
theorem hsWeightedNorm_add_le {ν p : ℕ} {f g : ℝ → ℝ}
    (hf : IsWeightedHelfferSjostrandSymbol ν p f) (hg : IsWeightedHelfferSjostrandSymbol ν p g) :
    hsWeightedNorm ν p (f + g) ≤ hsWeightedNorm ν p f + hsWeightedNorm ν p g := by
  rw [hsWeightedNorm_def, hsWeightedNorm_def, hsWeightedNorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hm_le : m ≤ ν + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← integral_add (hf.2 m hm) (hg.2 m hm)]
  refine integral_mono ((hf.add hg).2 m hm) ((hf.2 m hm).add (hg.2 m hm)) fun x ↦ ?_
  dsimp only [Pi.add_apply]
  rw [iteratedDeriv_add (hf.contDiff.of_le (by exact_mod_cast hm_le)).contDiffAt
    (hg.contDiff.of_le (by exact_mod_cast hm_le)).contDiffAt, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg (realBracket_pos x).le _)

/-- Antitonicity of `hsWeightedNorm` in `p` (`p ≤ p'`). -/
theorem hsWeightedNorm_anti {ν p p' : ℕ} {f : ℝ → ℝ} (hpp' : p ≤ p')
    (hf : IsWeightedHelfferSjostrandSymbol ν p f) :
    hsWeightedNorm ν p' f ≤ hsWeightedNorm ν p f := by
  rw [hsWeightedNorm_def, hsWeightedNorm_def]
  exact Finset.sum_le_sum fun m hm ↦ integral_mono ((hf.mono_order hpp').2 m hm) (hf.2 m hm)
    fun x ↦ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_realBracket x)
      (by have : (p : ℝ) ≤ p' := Nat.cast_le.mpr hpp'; linarith)) (abs_nonneg _)

private lemma term_le_of_decay {m p : ℕ} {f : ℝ → ℝ} {ρ C₀ x : ℝ}
    (h : realBracket x ^ ((m : ℝ) - (p : ℝ) + ρ) * |iteratedDeriv m f x| ≤ C₀) :
    realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) * |iteratedDeriv m f x| ≤
      C₀ * realBracket x ^ (-1 - ρ) := by
  have hpow : realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) =
      realBracket x ^ (-1 - ρ) * realBracket x ^ ((m : ℝ) - (p : ℝ) + ρ) := by
    rw [← Real.rpow_add (realBracket_pos x)]; congr 1; ring
  calc realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) * |iteratedDeriv m f x|
      = (realBracket x ^ ((m : ℝ) - (p : ℝ) + ρ) * |iteratedDeriv m f x|) *
          realBracket x ^ (-1 - ρ) := by rw [hpow]; ring
    _ ≤ C₀ * realBracket x ^ (-1 - ρ) :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (realBracket_pos x).le _)

/-- Pointwise bracket-decay criterion for `IsWeightedHelfferSjostrandSymbol ν p f`. -/
theorem isWeightedHelfferSjostrandSymbol_of_decay_bound {ν p : ℕ} {f : ℝ → ℝ} {ρ C₀ : ℝ}
    (hf : ContDiff ℝ (ν + 2 : ℕ) f) (hρ : 0 < ρ) (hC₀ : 0 ≤ C₀)
    (hbd : ∀ m ∈ Finset.range (ν + 3), ∀ x : ℝ,
      realBracket x ^ ((m : ℝ) - (p : ℝ) + ρ) * |iteratedDeriv m f x| ≤ C₀) :
    IsWeightedHelfferSjostrandSymbol ν p f := by
  have hint_br := (integrable_realBracket_rpow (by linarith : -1 - ρ < -1)).const_mul C₀
  refine ⟨hf, fun m hm ↦ hint_br.mono
    (continuous_realBracket_rpow_mul_iteratedDeriv hf
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) _).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)⟩
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (realBracket_pos x).le _) (abs_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg (realBracket_pos x).le _))]
  exact term_le_of_decay (hbd m hm x)

/-- Quantitative bound on `hsWeightedNorm ν p f` under `⟨x⟩^(m - p + ρ) * |f^(m)(x)| ≤ C₀`. -/
theorem hsWeightedNorm_le_of_decay_bound {ν p : ℕ} {f : ℝ → ℝ} {ρ C₀ : ℝ}
    (hf : ContDiff ℝ (ν + 2 : ℕ) f) (hρ : 0 < ρ) (hC₀ : 0 ≤ C₀)
    (hbd : ∀ m ∈ Finset.range (ν + 3), ∀ x : ℝ,
      realBracket x ^ ((m : ℝ) - (p : ℝ) + ρ) * |iteratedDeriv m f x| ≤ C₀) :
    hsWeightedNorm ν p f ≤ (ν + 3 : ℝ) * C₀ * ∫ x : ℝ, realBracket x ^ (-1 - ρ) := by
  have hw := isWeightedHelfferSjostrandSymbol_of_decay_bound hf hρ hC₀ hbd
  have hint_br := integrable_realBracket_rpow (by linarith : -1 - ρ < -1)
  rw [hsWeightedNorm_def]
  refine (Finset.sum_le_sum (g := fun _ ↦ C₀ * ∫ x : ℝ, realBracket x ^ (-1 - ρ))
    fun m hm ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring)
  rw [← integral_const_mul]
  exact integral_mono (hw.2 m hm) (hint_br.const_mul C₀) fun x ↦ term_le_of_decay (hbd m hm x)

/-- Every decay-class symbol `f ∈ S^{p - ρ, ν + 2}(ℝ)` with `ρ > 0` satisfies
`IsWeightedHelfferSjostrandSymbol ν p f`. -/
theorem IsHelfferSjostrandSymbol.isWeightedHelfferSjostrandSymbol {ν p : ℕ} {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsHelfferSjostrandSymbol f ((p : ℝ) - ρ) (ν + 2)) (hρ : 0 < ρ) :
    IsWeightedHelfferSjostrandSymbol ν p f := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_uniform_bound
  refine isWeightedHelfferSjostrandSymbol_of_decay_bound hf.contDiff hρ hC0 fun m hm x ↦ ?_
  have hpow : realBracket x ^ ((m : ℝ) - (p : ℝ) + ρ) *
      realBracket x ^ (((p : ℝ) - ρ) - (m : ℝ)) = 1 := by
    rw [← Real.rpow_add (realBracket_pos x),
      show ((m : ℝ) - (p : ℝ) + ρ) + (((p : ℝ) - ρ) - (m : ℝ)) = 0 by ring, Real.rpow_zero]
  calc realBracket x ^ ((m : ℝ) - (p : ℝ) + ρ) * |_root_.iteratedDeriv m f x|
      ≤ realBracket x ^ ((m : ℝ) - (p : ℝ) + ρ) *
          (C * realBracket x ^ (((p : ℝ) - ρ) - (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (hC m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) x)
          (Real.rpow_nonneg (realBracket_pos x).le _)
    _ = C := by linear_combination C * hpow

/-- Every compactly supported `C^{ν + 2}` function satisfies
`IsWeightedHelfferSjostrandSymbol ν p`. -/
theorem ContDiff.isWeightedHelfferSjostrandSymbol_of_hasCompactSupport {ν : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (ν + 2 : ℕ) f) (hsupp : HasCompactSupport f) (p : ℕ) :
    IsWeightedHelfferSjostrandSymbol ν p f :=
  (ContDiff.isHelfferSjostrandSymbol_of_hasCompactSupport hf hsupp
    ((p : ℝ) - 1)).isWeightedHelfferSjostrandSymbol zero_lt_one

/-- `invOneAddSqSymbol` satisfies `IsWeightedHelfferSjostrandSymbol ν p` for all `ν, p : ℕ`. -/
theorem isWeightedHelfferSjostrandSymbol_invOneAddSqSymbol (ν p : ℕ) :
    IsWeightedHelfferSjostrandSymbol ν p invOneAddSqSymbol := by
  have hsym : IsHelfferSjostrandSymbol invOneAddSqSymbol ((p : ℝ) - ((p : ℝ) + 2)) (ν + 2) := by
    simpa [sub_add_cancel_left] using isHelfferSjostrandSymbol_invOneAddSqSymbol (ν + 2)
  exact hsym.isWeightedHelfferSjostrandSymbol (by positivity)

end WeightedSymbols

/-! ### 2. Weighted planar remainder estimate (`0 ≤ p ≤ ν`) and sharpness of `p ≤ ν` -/

section WeightedRemainder

private lemma ae_im_ne_zero' : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 :=
  ae_iff.mpr (show volume {z : ℂ | ¬ z.im ≠ 0} = 0 by
    simpa [not_not] using Complex.volume_setOf_im_eq 0)

private lemma pointwise_dbar_weighted_bound {ν p : ℕ} {χ : ℝ → ℝ}
    (hp : p ≤ ν) {δ R Mχ : ℝ} (hδ : 0 < δ) (hR1 : 1 ≤ R) (hMχ : 0 ≤ Mχ)
    (hinner : ∀ t, |t| ≤ δ → χ t = 1 ∧ deriv χ t = 0)
    (houter : ∀ t, R ≤ |t| → χ t = 0 ∧ deriv χ t = 0)
    (hMbd : ∀ t, |χ t| ≤ Mχ ∧ |deriv χ t| ≤ Mχ)
    (f : ℝ → ℝ) (x y : ℝ) (hy0 : y ≠ 0) :
    ‖dbarAlmostAnalyticExt f χ (ν + 1) x y‖ * |y|⁻¹ ^ (p + 1) ≤
      if |y| ≤ R * realBracket x then
        (2⁻¹ * (Mχ * R ^ (ν - p) + Mχ * (R + 1) * δ⁻¹ ^ (p + 1) * R ^ (ν + 1))) *
          ∑ m ∈ Finset.range (ν + 3),
            realBracket x ^ ((m : ℝ) - (p : ℝ) - 2) * |iteratedDeriv m f x|
      else 0 := by
  have hbx_pos : 0 < realBracket x := realBracket_pos x
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  by_cases hyR : |y| ≤ R * realBracket x
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyR h]
    set K_A : ℝ := Mχ * R ^ (ν - p)
    set K_B : ℝ := Mχ * (R + 1) * δ⁻¹ ^ (p + 1) * R ^ (ν + 1)
    set S : ℝ := ∑ m ∈ Finset.range (ν + 3),
      realBracket x ^ ((m : ℝ) - (p : ℝ) - 2) * |iteratedDeriv m f x|
    have hterm_nonneg : ∀ m : ℕ,
        0 ≤ realBracket x ^ ((m : ℝ) - (p : ℝ) - 2) * |iteratedDeriv m f x| := fun m ↦
      mul_nonneg (Real.rpow_nonneg hbx_pos.le _) (abs_nonneg _)
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun m _ ↦ hterm_nonneg m
    have hA : ‖(χ (y / realBracket x) : ℂ) *
          (((iteratedDeriv (ν + 2) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ (ν + 1) /
            (Nat.factorial (ν + 1) : ℂ))‖ * |y|⁻¹ ^ (p + 1) ≤ K_A * S := by
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_natCast, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have hy_cancel : |y| ^ (ν + 1) * |y|⁻¹ ^ (p + 1) = |y| ^ (ν - p) := by
        have hp1 : p + 1 ≤ ν + 1 := Nat.succ_le_succ hp
        have hsub : ν + 1 - (p + 1) = ν - p := Nat.succ_sub_succ_eq_sub ν p
        conv_lhs => lhs; rw [← Nat.sub_add_cancel hp1, pow_add, hsub]
        rw [inv_pow, ← div_eq_mul_inv,
          mul_div_cancel_right₀ _ (pow_ne_zero _ (abs_ne_zero.mpr hy0))]
      have hy_pow : |y| ^ (ν - p) ≤ R ^ (ν - p) * realBracket x ^ (ν - p) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg y) hyR _
      have hexp : realBracket x ^ (ν - p) =
          realBracket x ^ (((ν + 2 : ℕ) : ℝ) - (p : ℝ) - 2) := by
        rw [← Real.rpow_natCast, Nat.cast_sub hp]; congr 1; push_cast; ring
      have hmem : ν + 2 ∈ Finset.range (ν + 3) := Finset.mem_range.mpr (Nat.lt_succ_self _)
      have hsingle : realBracket x ^ (((ν + 2 : ℕ) : ℝ) - (p : ℝ) - 2) *
          |iteratedDeriv (ν + 2) f x| ≤ S :=
        Finset.single_le_sum (fun m _ ↦ hterm_nonneg m) hmem
      have hfac_ge : (1 : ℝ) ≤ (Nat.factorial (ν + 1) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos _)
      have hdiv_le : |iteratedDeriv (ν + 2) f x| * |y| ^ (ν + 1) / (Nat.factorial (ν + 1) : ℝ) ≤
          |iteratedDeriv (ν + 2) f x| * |y| ^ (ν + 1) :=
        div_le_self (by positivity) hfac_ge
      calc |χ (y / realBracket x)| *
            (|iteratedDeriv (ν + 2) f x| * |y| ^ (ν + 1) / (Nat.factorial (ν + 1) : ℝ)) *
            |y|⁻¹ ^ (p + 1)
          ≤ Mχ * (|iteratedDeriv (ν + 2) f x| * |y| ^ (ν + 1)) * |y|⁻¹ ^ (p + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hMbd _).1 hdiv_le (by positivity) hMχ) (by positivity)
        _ = Mχ * |iteratedDeriv (ν + 2) f x| * (|y| ^ (ν + 1) * |y|⁻¹ ^ (p + 1)) := by ring
        _ ≤ Mχ * |iteratedDeriv (ν + 2) f x| * (R ^ (ν - p) * realBracket x ^ (ν - p)) := by
            rw [hy_cancel]; gcongr
        _ = K_A * (realBracket x ^ (((ν + 2 : ℕ) : ℝ) - (p : ℝ) - 2) *
              |iteratedDeriv (ν + 2) f x|) := by
            rw [hexp]; simp only [K_A]; ring
        _ ≤ K_A * S := mul_le_mul_of_nonneg_left hsingle (by positivity)
    have hB : ‖((deriv χ (y / realBracket x) : ℝ) : ℂ) *
          ((-((x * y / realBracket x ^ 3 : ℝ) : ℂ)) + I * ((realBracket x)⁻¹ : ℂ)) *
          (∑ k ∈ Finset.range (ν + 2),
            ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ))‖ *
          |y|⁻¹ ^ (p + 1) ≤ K_B * S := by
      by_cases hdy : |y / realBracket x| ≤ δ
      · rw [(hinner _ hdy).2, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero, zero_mul]
        exact mul_nonneg (by positivity) hS_nonneg
      · push Not at hdy
        have hδy : δ * realBracket x ≤ |y| := by
          rw [abs_div, abs_of_pos hbx_pos] at hdy; exact ((lt_div_iff₀ hbx_pos).mp hdy).le
        have hinv_le : |y|⁻¹ ^ (p + 1) ≤ δ⁻¹ ^ (p + 1) * realBracket x ^ (-(p + 1 : ℝ)) := by
          have h1 : |y|⁻¹ ≤ δ⁻¹ * (realBracket x)⁻¹ := by
            rw [← mul_inv]; exact inv_anti₀ (mul_pos hδ hbx_pos) hδy
          calc |y|⁻¹ ^ (p + 1) ≤ (δ⁻¹ * (realBracket x)⁻¹) ^ (p + 1) :=
                pow_le_pow_left₀ (by positivity) h1 _
            _ = δ⁻¹ ^ (p + 1) * (realBracket x)⁻¹ ^ (p + 1) := mul_pow _ _ _
            _ = δ⁻¹ ^ (p + 1) * realBracket x ^ (-(p + 1 : ℝ)) := by
                rw [inv_pow (realBracket x) (p + 1), ← Real.rpow_natCast (realBracket x) (p + 1),
                  ← Real.rpow_neg hbx_pos.le]; push_cast; rfl
        have hcoeff_le :
            ‖(-((x * y / realBracket x ^ 3 : ℝ) : ℂ)) + I * ((realBracket x)⁻¹ : ℂ)‖ ≤
              (R + 1) * (realBracket x)⁻¹ := by
          have hre : ‖-((x * y / realBracket x ^ 3 : ℝ) : ℂ)‖ ≤ R * (realBracket x)⁻¹ := by
            rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
              abs_of_pos (pow_pos hbx_pos 3)]
            have hnum := mul_le_mul (abs_le_realBracket x) hyR (abs_nonneg y) hbx_pos.le
            calc |x| * |y| / realBracket x ^ 3
                ≤ (realBracket x * (R * realBracket x)) / realBracket x ^ 3 :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ = R * (realBracket x)⁻¹ := by field_simp [hbx_pos.ne']
          have him : ‖I * ((realBracket x)⁻¹ : ℂ)‖ = (realBracket x)⁻¹ := by
            rw [norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hbx_pos]
          exact (norm_add_le _ _).trans (by linarith)
        have hsum_le :
            (realBracket x)⁻¹ * realBracket x ^ (-(p + 1 : ℝ)) *
              ‖∑ k ∈ Finset.range (ν + 2),
                ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)‖ ≤
              R ^ (ν + 1) * S := by
          refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
          rw [Finset.mul_sum]
          have hsub_sum : ∑ k ∈ Finset.range (ν + 2),
                (realBracket x)⁻¹ * realBracket x ^ (-(p + 1 : ℝ)) *
                  ‖((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k /
                    (Nat.factorial k : ℂ)‖ ≤
              ∑ k ∈ Finset.range (ν + 2),
                R ^ (ν + 1) * (realBracket x ^ ((k : ℝ) - (p : ℝ) - 2) *
                  |iteratedDeriv k f x|) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : k ≤ ν + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
              Complex.norm_I, mul_one, Complex.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs]
            have hfac_ge : (1 : ℝ) ≤ (Nat.factorial k : ℝ) :=
              Nat.one_le_cast.mpr (Nat.factorial_pos _)
            have hd_le : |iteratedDeriv k f x| * |y| ^ k / (Nat.factorial k : ℝ) ≤
                |iteratedDeriv k f x| * (R ^ (ν + 1) * realBracket x ^ k) := by
              have hyk : |y| ^ k ≤ R ^ (ν + 1) * realBracket x ^ k := calc
                |y| ^ k ≤ (R * realBracket x) ^ k := pow_le_pow_left₀ (abs_nonneg y) hyR k
                _ = R ^ k * realBracket x ^ k := mul_pow _ _ _
                _ ≤ R ^ (ν + 1) * realBracket x ^ k :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 hk_le) (by positivity)
              exact (div_le_self (by positivity) hfac_ge).trans
                (mul_le_mul_of_nonneg_left hyk (abs_nonneg _))
            have hexp : (realBracket x)⁻¹ * realBracket x ^ (-(p + 1 : ℝ)) *
                realBracket x ^ k = realBracket x ^ ((k : ℝ) - (p : ℝ) - 2) := by
              rw [← Real.rpow_neg_one (realBracket x), ← Real.rpow_natCast (realBracket x) k,
                ← Real.rpow_add hbx_pos, ← Real.rpow_add hbx_pos]
              congr 1; ring
            calc (realBracket x)⁻¹ * realBracket x ^ (-(p + 1 : ℝ)) *
                  (|iteratedDeriv k f x| * |y| ^ k / (Nat.factorial k : ℝ))
                ≤ (realBracket x)⁻¹ * realBracket x ^ (-(p + 1 : ℝ)) *
                    (|iteratedDeriv k f x| * (R ^ (ν + 1) * realBracket x ^ k)) :=
                  mul_le_mul_of_nonneg_left hd_le (by positivity)
              _ = R ^ (ν + 1) * (((realBracket x)⁻¹ * realBracket x ^ (-(p + 1 : ℝ)) *
                    realBracket x ^ k) * |iteratedDeriv k f x|) := by ring
              _ = R ^ (ν + 1) * (realBracket x ^ ((k : ℝ) - (p : ℝ) - 2) *
                    |iteratedDeriv k f x|) := by rw [hexp]
          refine hsub_sum.trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.le_succ (ν + 2))) fun m _ _ ↦ hterm_nonneg m)
            (by positivity)
        have hd_bd : ‖((deriv χ (y / realBracket x) : ℝ) : ℂ)‖ ≤ Mχ := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using (hMbd _).2
        have hprod1 : ‖((deriv χ (y / realBracket x) : ℝ) : ℂ) *
            ((-((x * y / realBracket x ^ 3 : ℝ) : ℂ)) + I * ((realBracket x)⁻¹ : ℂ)) *
            (∑ k ∈ Finset.range (ν + 2),
              ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ))‖ ≤
            (Mχ * ((R + 1) * (realBracket x)⁻¹)) *
              ‖∑ k ∈ Finset.range (ν + 2),
                ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans (mul_le_mul hd_bd hcoeff_le (norm_nonneg _) hMχ))
            (norm_nonneg _))
        calc _ ≤ ((Mχ * ((R + 1) * (realBracket x)⁻¹)) *
                  ‖∑ k ∈ Finset.range (ν + 2),
                    ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k /
                      (Nat.factorial k : ℂ)‖) *
                (δ⁻¹ ^ (p + 1) * realBracket x ^ (-(p + 1 : ℝ))) :=
              mul_le_mul hprod1 hinv_le (by positivity) (by positivity)
          _ = Mχ * (R + 1) * δ⁻¹ ^ (p + 1) *
                ((realBracket x)⁻¹ * realBracket x ^ (-(p + 1 : ℝ)) *
                  ‖∑ k ∈ Finset.range (ν + 2),
                    ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k /
                      (Nat.factorial k : ℂ)‖) := by ring
          _ ≤ Mχ * (R + 1) * δ⁻¹ ^ (p + 1) * (R ^ (ν + 1) * S) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = K_B * S := by simp only [K_B]; ring
    rw [dbarAlmostAnalyticExt_def, norm_mul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num,
      mul_assoc, mul_assoc (2 : ℝ)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    calc ‖_ + _‖ * |y|⁻¹ ^ (p + 1)
        ≤ (‖_‖ + ‖_‖) * |y|⁻¹ ^ (p + 1) :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
      _ = ‖_‖ * |y|⁻¹ ^ (p + 1) + ‖_‖ * |y|⁻¹ ^ (p + 1) := add_mul ..
      _ ≤ (K_A + K_B) * S := by rw [add_mul]; exact add_le_add hA hB
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyR]
    have hr : R ≤ |y / realBracket x| := by
      rw [abs_div, abs_of_pos hbx_pos]; exact (le_div_iff₀ hbx_pos).mpr (not_le.mp hyR).le
    simp [dbarAlmostAnalyticExt_def, (houter _ hr).1, (houter _ hr).2]

private lemma integrable_and_integral_wedge_weighted {ν p : ℕ} {R K₀ : ℝ} {f : ℝ → ℝ}
    (hR0 : 0 ≤ R) (hK₀ : 0 ≤ K₀) (hf : IsWeightedHelfferSjostrandSymbol ν p f) :
    Integrable (fun z : ℂ ↦
      if |z.im| ≤ R * realBracket z.re then
        K₀ * ∑ m ∈ Finset.range (ν + 3),
          realBracket z.re ^ ((m : ℝ) - (p : ℝ) - 2) * |iteratedDeriv m f z.re|
      else 0) volume ∧
    ∫ z : ℂ, (if |z.im| ≤ R * realBracket z.re then
        K₀ * ∑ m ∈ Finset.range (ν + 3),
          realBracket z.re ^ ((m : ℝ) - (p : ℝ) - 2) * |iteratedDeriv m f z.re|
      else 0) = (2 * R * K₀) * hsWeightedNorm ν p f := by
  let g : ℝ → ℝ := fun x ↦ ∑ m ∈ Finset.range (ν + 3),
    realBracket x ^ ((m : ℝ) - (p : ℝ) - 2) * |iteratedDeriv m f x|
  have hg_nonneg (x : ℝ) : 0 ≤ g x := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg (realBracket_pos x).le _) (abs_nonneg _)
  have hg_cont : Continuous g := continuous_finsetSum _ fun m hm ↦
    continuous_realBracket_rpow_mul_iteratedDeriv hf.contDiff
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) _
  have hbg_eq : (fun x : ℝ ↦ realBracket x * g x) = fun x : ℝ ↦
      ∑ m ∈ Finset.range (ν + 3),
        realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) * |iteratedDeriv m f x| := by
    ext x; simp only [g, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_assoc]; congr 1
    conv_lhs => lhs; rw [← Real.rpow_one (realBracket x)]
    rw [← Real.rpow_add (realBracket_pos x)]; congr 1; ring
  have hbg_int : Integrable (fun x : ℝ ↦ realBracket x * g x) := by
    rw [hbg_eq]; exact integrable_finsetSum _ fun m hm ↦ hf.2 m hm
  have hbg_val : ∫ x : ℝ, realBracket x * g x = hsWeightedNorm ν p f := by
    rw [hbg_eq, integral_finsetSum _ fun m hm ↦ hf.2 m hm, hsWeightedNorm_def]
  let M : ℝ × ℝ → ℝ := fun q ↦ if |q.2| ≤ R * realBracket q.1 then K₀ * g q.1 else 0
  have hS : MeasurableSet {q : ℝ × ℝ | |q.2| ≤ R * realBracket q.1} :=
    (isClosed_le continuous_snd.abs (continuous_const.mul
      (continuous_realBracket.comp continuous_fst))).measurableSet
  have hM_meas : Measurable M :=
    Measurable.ite hS (measurable_const.mul (hg_cont.measurable.comp measurable_fst))
      measurable_const
  have hM_int : Integrable M := by
    refine ⟨hM_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, Measure.volume_eq_prod,
      lintegral_prod _ hM_meas.eNorm.aemeasurable]
    have hlen (x : ℝ) :
        ∫⁻ y : ℝ, ‖M (x, y)‖ₑ = ENNReal.ofReal ((2 * R * K₀) * (realBracket x * g x)) := by
      have heq : (fun y : ℝ ↦ ‖M (x, y)‖ₑ) =
          (Icc (-(R * realBracket x)) (R * realBracket x)).indicator
            (fun _ ↦ ENNReal.ofReal (K₀ * g x)) := by
        ext y; simp only [M, Set.indicator_apply, Set.mem_Icc, abs_le]
        by_cases h1 : -(R * realBracket x) ≤ y ∧ y ≤ R * realBracket x <;>
          simp [h1, Real.eNorm_of_nonneg (mul_nonneg hK₀ (hg_nonneg x))]
      rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        show R * realBracket x - -(R * realBracket x) = 2 * R * realBracket x by ring,
        ← ENNReal.ofReal_mul (mul_nonneg hK₀ (hg_nonneg x))]
      congr 1; ring
    simp_rw [hlen]
    have heq_x : (fun x : ℝ ↦ ENNReal.ofReal ((2 * R * K₀) * (realBracket x * g x))) =
        fun x : ℝ ↦ ‖(2 * R * K₀) * (realBracket x * g x)‖ₑ :=
      funext fun x ↦ (Real.eNorm_of_nonneg
        (mul_nonneg (by positivity) (mul_nonneg (realBracket_pos x).le (hg_nonneg x)))).symm
    rw [heq_x, ← hasFiniteIntegral_iff_eNorm]
    exact (hbg_int.const_mul (2 * R * K₀)).hasFiniteIntegral
  have hM_C : Integrable (fun z : ℂ ↦ M (z.re, z.im)) :=
    (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding (g := M)).mpr hM_int
  refine ⟨hM_C, ?_⟩
  have hcomp := Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding M
  have hprod_val : ∫ q : ℝ × ℝ, M q = (2 * R * K₀) * hsWeightedNorm ν p f := by
    rw [Measure.volume_eq_prod, integral_prod M hM_int]
    have hrow (x : ℝ) : ∫ y : ℝ, M (x, y) = (2 * R * K₀) * (realBracket x * g x) := by
      have heq : (fun y : ℝ ↦ M (x, y)) =
          (Icc (-(R * realBracket x)) (R * realBracket x)).indicator (fun _ ↦ K₀ * g x) := by
        ext y; simp only [M, Set.indicator_apply, Set.mem_Icc, abs_le]
      rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by have := realBracket_pos x; nlinarith)]
      ring
    simp_rw [hrow, integral_const_mul, hbg_val]
  simpa only [M, g, Function.comp_def, Complex.measurableEquivRealProd_apply] using
    hcomp.trans hprod_val

private lemma aestronglyMeasurable_of_continuousOn_im_ne_zero {E : Type*} [NormedAddCommGroup E]
    {g : ℂ → E} (hg : ContinuousOn g {z : ℂ | z.im ≠ 0}) :
    AEStronglyMeasurable g volume := by
  rw [← Measure.restrict_eq_self_of_ae_mem (s := {z : ℂ | z.im ≠ 0}) (μ := volume) ae_im_ne_zero']
  exact hg.aestronglyMeasurable (isOpen_ne.preimage Complex.continuous_im).measurableSet

/-- **Hunziker–Sigal Weighted Planar Remainder Estimate (`p ≤ ν`, norm integrability)**. -/
theorem integrable_norm_dbarAlmostAnalyticExt_weighted {ν p : ℕ} {f χ : ℝ → ℝ}
    (hp : p ≤ ν) (hf : IsWeightedHelfferSjostrandSymbol ν p f)
    (hχ : IsHelfferSjostrandCutoff χ) :
    Integrable
      (fun z : ℂ ↦ ‖dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im‖ * |z.im|⁻¹ ^ (p + 1)) := by
  obtain ⟨δ, R, Mχ, hδ, hR1, hMχ, hinner, houter, hMbd⟩ := hχ.exists_params
  set K₀ : ℝ := 2⁻¹ * (Mχ * R ^ (ν - p) + Mχ * (R + 1) * δ⁻¹ ^ (p + 1) * R ^ (ν + 1))
  obtain ⟨hmaj, _⟩ := integrable_and_integral_wedge_weighted
    (zero_le_one.trans hR1) (by positivity : 0 ≤ K₀) hf
  have hm_cont : ContinuousOn
      (fun z : ℂ ↦ ‖dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im‖ * |z.im|⁻¹ ^ (p + 1))
      {z : ℂ | z.im ≠ 0} :=
    (((continuous_dbarAlmostAnalyticExt hf.contDiff hχ).comp
        (Complex.continuous_re.prodMk Complex.continuous_im)).norm.continuousOn).mul
      ((Complex.continuous_im.abs.continuousOn.inv₀ fun _ hz ↦ abs_ne_zero.mpr hz).pow (p + 1))
  refine hmaj.mono' (aestronglyMeasurable_of_continuousOn_im_ne_zero hm_cont) ?_
  filter_upwards [ae_im_ne_zero'] with z hz
  rw [Real.norm_of_nonneg (by positivity)]
  exact pointwise_dbar_weighted_bound hp hδ hR1 hMχ hinner houter hMbd f z.re z.im hz

/-- **Hunziker–Sigal Weighted Planar Remainder Integrability (complex form)**. -/
theorem integrable_dbarAlmostAnalyticExt_weighted {ν p : ℕ} {f χ : ℝ → ℝ}
    (hp : p ≤ ν) (hf : IsWeightedHelfferSjostrandSymbol ν p f)
    (hχ : IsHelfferSjostrandCutoff χ) :
    Integrable (fun z : ℂ ↦
      dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im * ((|z.im|⁻¹ : ℝ) : ℂ) ^ (p + 1)) := by
  have hmaj := integrable_norm_dbarAlmostAnalyticExt_weighted hp hf hχ
  have hm_cont : ContinuousOn
      (fun z : ℂ ↦ dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im * ((|z.im|⁻¹ : ℝ) : ℂ) ^ (p + 1))
      {z : ℂ | z.im ≠ 0} :=
    (((continuous_dbarAlmostAnalyticExt hf.contDiff hχ).comp
        (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn).mul
      ((Complex.continuous_ofReal.comp_continuousOn
        (Complex.continuous_im.abs.continuousOn.inv₀ fun _ hz ↦ abs_ne_zero.mpr hz)).pow (p + 1))
  refine hmaj.mono' (aestronglyMeasurable_of_continuousOn_im_ne_zero hm_cont)
    (Eventually.of_forall fun z ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- **Hunziker–Sigal Quantitative Planar Remainder Bound (`p ≤ ν`)**: there exists `C ≥ 0`
depending **only** on `(ν, p, χ)` bounding the planar remainder integral by
`C * hsWeightedNorm ν p f`. -/
theorem integral_norm_dbarAlmostAnalyticExt_weighted_le {ν p : ℕ} {χ : ℝ → ℝ}
    (hp : p ≤ ν) (hχ : IsHelfferSjostrandCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : ℝ → ℝ⦄, IsWeightedHelfferSjostrandSymbol ν p f →
      ∫ z : ℂ, ‖dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im‖ * |z.im|⁻¹ ^ (p + 1) ≤
        C * hsWeightedNorm ν p f := by
  obtain ⟨δ, R, Mχ, hδ, hR1, hMχ, hinner, houter, hMbd⟩ := hχ.exists_params
  set K₀ : ℝ := 2⁻¹ * (Mχ * R ^ (ν - p) + Mχ * (R + 1) * δ⁻¹ ^ (p + 1) * R ^ (ν + 1))
  refine ⟨2 * R * K₀, by positivity, fun f hf ↦ ?_⟩
  obtain ⟨hmaj, hval⟩ := integrable_and_integral_wedge_weighted
    (zero_le_one.trans hR1) (by positivity : 0 ≤ K₀) hf
  rw [← hval]
  refine integral_mono_ae (integrable_norm_dbarAlmostAnalyticExt_weighted hp hf hχ) hmaj ?_
  filter_upwards [ae_im_ne_zero'] with z hz
  exact pointwise_dbar_weighted_bound hp hδ hR1 hMχ hinner houter hMbd f z.re z.im hz

private lemma iteratedDeriv_congr_nhds {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) (k : ℕ) :
    iteratedDeriv k f x = iteratedDeriv k g x := by
  induction k generalizing x with
  | zero => exact h.self_of_nhds
  | succ k ih =>
    obtain ⟨U, hfg, hU_open, hU_mem⟩ := eventually_nhds_iff.mp h
    have hev : iteratedDeriv k f =ᶠ[𝓝 x] iteratedDeriv k g :=
      Filter.eventually_of_mem (hU_open.mem_nhds hU_mem) fun y hy ↦
        ih (Filter.eventually_of_mem (hU_open.mem_nhds hy) hfg)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq]

private lemma contDiff_stdHelfferSjostrandCutoff : ContDiff ℝ ∞ stdHelfferSjostrandCutoff :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

private lemma deriv_stdHelfferSjostrandCutoff_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    deriv stdHelfferSjostrandCutoff t = 0 := by
  have hev : stdHelfferSjostrandCutoff =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds ht)
      fun s hs ↦ stdHelfferSjostrandCutoff_of_abs_le_one (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const']

/-- **Pointwise Non-Integrability Criterion (`ν < p`)**: if `f ∈ C^{ν + 2}(ℝ)` satisfies
`iteratedDeriv (ν + 2) f 0 ≠ 0` and `ν < p`, then
`z ↦ ‖dbarAlmostAnalyticExt f stdHelfferSjostrandCutoff (ν + 1) z.re z.im‖ * |z.im|⁻¹ ^ (p + 1)`
is **not** integrable on `ℂ`. -/
theorem not_integrable_dbarAlmostAnalyticExt_of_iteratedDeriv_ne_zero {ν p : ℕ} {f : ℝ → ℝ}
    (hlt : ν < p) (hf : ContDiff ℝ (ν + 2 : ℕ) f) (hne : iteratedDeriv (ν + 2) f 0 ≠ 0) :
    ¬ Integrable (fun z : ℂ ↦
      ‖dbarAlmostAnalyticExt f stdHelfferSjostrandCutoff (ν + 1) z.re z.im‖ *
        |z.im|⁻¹ ^ (p + 1)) volume := by
  intro hInt
  let F : ℝ × ℝ → ℝ := fun q ↦
    ‖dbarAlmostAnalyticExt f stdHelfferSjostrandCutoff (ν + 1) q.1 q.2‖ * |q.2|⁻¹ ^ (p + 1)
  have hF_int : Integrable F :=
    (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding (g := F)).mp
      (by simpa [F, Function.comp_def] using hInt)
  set c₀ : ℝ := |iteratedDeriv (ν + 2) f 0| / 2
  have hc₀ : 0 < c₀ := half_pos (abs_pos.mpr hne)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
    (((hf.continuous_iteratedDeriv (ν + 2) le_rfl).abs).continuousAt (x := 0)) c₀ hc₀
  set a : ℝ := min (1 / 4) (δ₀ / 2)
  have ha_pos : 0 < a := lt_min (by norm_num) (half_pos hδ₀_pos)
  set K : ℝ := 2⁻¹ * c₀ / (Nat.factorial (ν + 1) : ℝ)
  have hK_pos : 0 < K := by positivity
  set L : ℝ := max (∫ q : ℝ × ℝ, F q) 0
  have hL0 : 0 ≤ L := le_max_right _ _
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  set ε : ℝ := Real.exp (-(L / (a * K) + 2))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_lt_half : ε < 1 / 2 :=
    (Real.exp_lt_exp.mpr (by have : 0 ≤ L / (a * K) := (by positivity); linarith)).trans_le
      hexp_neg1
  let g₁ : ℝ → ℝ := (Ioc 0 a).indicator (fun _ ↦ K)
  let g₂ : ℝ → ℝ := (Ioc ε (1 / 2)).indicator (fun y ↦ y⁻¹)
  have hg₁_int : Integrable g₁ :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hg₂_int : Integrable g₂ :=
    (((continuousOn_inv₀.mono fun y (hy : y ∈ Icc ε (1 / 2)) ↦
      (hε_pos.trans_le hy.1).ne').integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hprod_le : ∫ q : ℝ × ℝ, g₁ q.1 * g₂ q.2 ≤ ∫ q : ℝ × ℝ, F q := by
    refine integral_mono (hg₁_int.mul_prod hg₂_int) hF_int fun q ↦ ?_
    by_cases hq : q.1 ∈ Ioc 0 a ∧ q.2 ∈ Ioc ε (1 / 2)
    · obtain ⟨hx, hy⟩ := hq
      dsimp only [g₁, g₂]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
      have hy_pos : 0 < q.2 := hε_pos.trans hy.1
      have hrat : |q.2 / realBracket q.1| < 1 := by
        rw [abs_div, abs_of_pos hy_pos, abs_of_pos (realBracket_pos q.1)]
        exact (div_le_self hy_pos.le (one_le_realBracket q.1)).trans_lt
          (hy.2.trans_lt (by norm_num))
      have hdbar : ‖dbarAlmostAnalyticExt f stdHelfferSjostrandCutoff (ν + 1) q.1 q.2‖ =
          2⁻¹ * |iteratedDeriv (ν + 2) f q.1| * q.2 ^ (ν + 1) /
            (Nat.factorial (ν + 1) : ℝ) := by
        rw [dbarAlmostAnalyticExt_def, stdHelfferSjostrandCutoff_of_abs_le_one hrat.le,
          deriv_stdHelfferSjostrandCutoff_of_abs_lt_one hrat, Complex.ofReal_one, one_mul,
          Complex.ofReal_zero, zero_mul, zero_mul, add_zero, norm_mul, norm_div, norm_mul,
          norm_pow, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
          Complex.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy_pos]
        norm_num; ring
      have hx_dist : dist q.1 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
        exact (hx.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀_pos)
      have hfx_ge : c₀ ≤ |iteratedDeriv (ν + 2) f q.1| := by
        have hd := abs_lt.mp (Real.dist_eq _ _ ▸ hδ₀ hx_dist)
        linarith [show c₀ = |iteratedDeriv (ν + 2) f 0| / 2 from rfl]
      have hy_pow_ge : q.2⁻¹ ≤ q.2 ^ (ν + 1) * |q.2|⁻¹ ^ (p + 1) := by
        rw [abs_of_pos hy_pos]
        have hp1 : p + 1 = (ν + 1) + (p - ν) := by omega
        calc q.2⁻¹ = q.2⁻¹ ^ 1 := (pow_one _).symm
          _ ≤ q.2⁻¹ ^ (p - ν) :=
              pow_le_pow_right₀ ((one_le_inv₀ hy_pos).mpr (hy.2.trans (by norm_num))) (by omega)
          _ = (q.2 * q.2⁻¹) ^ (ν + 1) * q.2⁻¹ ^ (p - ν) := by
              rw [mul_inv_cancel₀ hy_pos.ne', one_pow, one_mul]
          _ = q.2 ^ (ν + 1) * q.2⁻¹ ^ (p + 1) := by rw [mul_pow, mul_assoc, ← pow_add, ← hp1]
      dsimp only [F]; rw [hdbar]
      calc K * q.2⁻¹
          ≤ (2⁻¹ * |iteratedDeriv (ν + 2) f q.1| / (Nat.factorial (ν + 1) : ℝ)) *
              (q.2 ^ (ν + 1) * |q.2|⁻¹ ^ (p + 1)) :=
            mul_le_mul (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfx_ge (by norm_num)) (Nat.cast_nonneg _))
              hy_pow_ge (inv_nonneg.mpr hy_pos.le) (by positivity)
        _ = 2⁻¹ * |iteratedDeriv (ν + 2) f q.1| * q.2 ^ (ν + 1) /
              (Nat.factorial (ν + 1) : ℝ) * |q.2|⁻¹ ^ (p + 1) := by ring
    · have hzero : g₁ q.1 * g₂ q.2 = 0 := by
        dsimp only [g₁, g₂]
        by_cases hx : q.1 ∈ Ioc 0 a
        · rw [Set.indicator_of_notMem (fun h ↦ hq ⟨hx, h⟩), mul_zero]
        · rw [Set.indicator_of_notMem hx, zero_mul]
      rw [hzero]; exact mul_nonneg (norm_nonneg _) (by positivity)
  have hprod_eq : ∫ q : ℝ × ℝ, g₁ q.1 * g₂ q.2 = a * K * Real.log ((1 / 2) / ε) := by
    rw [Measure.volume_eq_prod, integral_prod_mul, integral_indicator measurableSet_Ioc,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ha_pos.le, sub_zero,
      integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hε_lt_half.le,
      integral_inv_of_pos hε_pos (by norm_num)]
  rw [hprod_eq] at hprod_le
  have hlog_ge : L / (a * K) + 1 ≤ Real.log ((1 / 2) / ε) := by
    rw [Real.log_div (by norm_num) hε_pos.ne', Real.log_exp]
    linarith [show (-1 : ℝ) ≤ Real.log (1 / 2) by
      simpa using Real.log_le_log (Real.exp_pos (-1)) hexp_neg1]
  have hm := mul_le_mul_of_nonneg_left hlog_ge (mul_pos ha_pos hK_pos).le
  rw [mul_add, mul_div_cancel₀ _ (mul_pos ha_pos hK_pos).ne', mul_one] at hm
  linarith [mul_pos ha_pos hK_pos, le_max_left (∫ q : ℝ × ℝ, F q) 0]

/-- **Concrete Sharpness Witness (`ν = 0, p = 1`, `invOneAddSqSymbol`)**. -/
theorem not_integrable_dbarAlmostAnalyticExt_invOneAddSqSymbol :
    IsWeightedHelfferSjostrandSymbol 0 1 invOneAddSqSymbol ∧
      ¬ Integrable (fun z : ℂ ↦
        ‖dbarAlmostAnalyticExt invOneAddSqSymbol stdHelfferSjostrandCutoff 1 z.re z.im‖ *
          |z.im|⁻¹ ^ 2) volume := by
  refine ⟨isWeightedHelfferSjostrandSymbol_invOneAddSqSymbol 0 1, ?_⟩
  have hd2 : iteratedDeriv 2 invOneAddSqSymbol 0 = -2 := by
    have hd1 : deriv invOneAddSqSymbol = fun t : ℝ ↦ (-2 * t) * ((1 + t ^ 2) ^ 2)⁻¹ := by
      ext t
      have hb : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
      rw [funext invOneAddSqSymbol_def, (hb.fun_inv (by positivity : 1 + t ^ 2 ≠ 0)).deriv]; ring
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', hd1, iteratedDeriv_one]
    have hnum : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
    have hb0 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (1 : ℝ)
    rw [(hnum.fun_mul ((hb0.fun_pow 2).fun_inv
      (by positivity : (1 + (0 : ℝ) ^ 2) ^ 2 ≠ 0))).deriv]; norm_num
  exact not_integrable_dbarAlmostAnalyticExt_of_iteratedDeriv_ne_zero (ν := 0) (p := 1)
    Nat.zero_lt_one (isWeightedHelfferSjostrandSymbol_invOneAddSqSymbol 0 1).contDiff
    (by rw [hd2]; norm_num)

private lemma iteratedDeriv_pow_self (m : ℕ) :
    iteratedDeriv m (fun t : ℝ ↦ t ^ m) = fun _ ↦ (Nat.factorial m : ℝ) := by
  induction m with
  | zero => ext x; simp
  | succ m ih =>
    have hd : deriv (fun t : ℝ ↦ t ^ (m + 1)) = fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * t ^ m :=
      funext fun t ↦ (hasDerivAt_pow (m + 1) t).deriv
    ext x; rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field, ih, Nat.factorial_succ]
    push_cast; ring

/-- **Sharpness of `p ≤ ν` for All Orders `ν < p`**. -/
theorem not_integrable_dbarAlmostAnalyticExt_weighted_of_lt {ν p : ℕ} (hlt : ν < p) :
    ∃ f : ℝ → ℝ, IsWeightedHelfferSjostrandSymbol ν p f ∧
      ¬ Integrable (fun z : ℂ ↦
        ‖dbarAlmostAnalyticExt f stdHelfferSjostrandCutoff (ν + 1) z.re z.im‖ *
          |z.im|⁻¹ ^ (p + 1)) volume := by
  let f : ℝ → ℝ := fun x ↦ x ^ (ν + 2) * stdHelfferSjostrandCutoff x
  have hf_cd : ContDiff ℝ (ν + 2 : ℕ) f :=
    ((contDiff_id.pow (ν + 2)).mul contDiff_stdHelfferSjostrandCutoff).of_le (by simp)
  have hf_supp : HasCompactSupport f :=
    isHelfferSjostrandCutoff_stdHelfferSjostrandCutoff.hasCompactSupport.mul_left
  refine ⟨f, ContDiff.isWeightedHelfferSjostrandSymbol_of_hasCompactSupport hf_cd hf_supp p, ?_⟩
  have hev : f =ᶠ[𝓝 0] fun x : ℝ ↦ x ^ (ν + 2) :=
    Filter.eventually_of_mem
      ((isOpen_lt continuous_abs continuous_const).mem_nhds (by simp : |(0 : ℝ)| < 1))
      fun x hx ↦ by simp [f, stdHelfferSjostrandCutoff_of_abs_le_one (le_of_lt hx)]
  exact not_integrable_dbarAlmostAnalyticExt_of_iteratedDeriv_ne_zero hlt hf_cd (by
    rw [iteratedDeriv_congr_nhds hev (ν + 2), iteratedDeriv_pow_self]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

end WeightedRemainder

/-! ### 3. Bounded `p`-th derivative and smooth spatial cutoff approximation -/

section SpatialCutoff

/-- Pointwise bound on `iteratedDeriv p f` for any symbol with
`IsWeightedHelfferSjostrandSymbol ν p f` and `p ≤ ν + 1`:
`|f^(p)(x)| ≤ |f^(p)(0)| + ∫_ℝ |f^(p+1)(t)| dt ≤ |f^(p)(0)| + hsWeightedNorm ν p f`. -/
theorem IsWeightedHelfferSjostrandSymbol.norm_iteratedDeriv_le {ν p : ℕ} {f : ℝ → ℝ}
    (hf : IsWeightedHelfferSjostrandSymbol ν p f) (hp : p ≤ ν + 1) (x : ℝ) :
    |_root_.iteratedDeriv p f x| ≤ |_root_.iteratedDeriv p f 0| + hsWeightedNorm ν p f := by
  have hp1_mem : p + 1 ∈ Finset.range (ν + 3) := Finset.mem_range.mpr (by omega)
  have hint_p1 : Integrable (fun t : ℝ ↦ |_root_.iteratedDeriv (p + 1) f t|) volume := by
    have h0 := hf.2 (p + 1) hp1_mem
    simpa [show ((p + 1 : ℕ) : ℝ) - (p : ℝ) - 1 = 0 by push_cast; ring] using h0
  have hftc : _root_.iteratedDeriv p f x - _root_.iteratedDeriv p f 0 =
      ∫ t in (0 : ℝ)..x, _root_.iteratedDeriv (p + 1) f t := by
    have hcont_p1 := hf.contDiff.continuous_iteratedDeriv (p + 1)
      (by exact_mod_cast (Nat.succ_le_succ hp))
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ ?_)
      (hcont_p1.intervalIntegrable 0 x)).symm
    rw [iteratedDeriv_succ]
    exact (hf.contDiff.differentiable_iteratedDeriv p
      (by exact_mod_cast (Nat.lt_succ_of_le hp)) t).hasDerivAt
  have hstep (a b : ℝ) :
      |∫ t in Ioc a b, _root_.iteratedDeriv (p + 1) f t| ≤
        ∫ t : ℝ, |_root_.iteratedDeriv (p + 1) f t| := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_congr_ae (Eventually.of_forall fun t ↦ Real.norm_eq_abs _)).le.trans
        (setIntegral_le_integral hint_p1 (Eventually.of_forall fun _ ↦ abs_nonneg _)))
  have hbd_int : |∫ t in (0 : ℝ)..x, _root_.iteratedDeriv (p + 1) f t| ≤
      ∫ t : ℝ, |_root_.iteratedDeriv (p + 1) f t| := by
    rcases le_total 0 x with h0x | hx0
    · rw [intervalIntegral.integral_of_le h0x]; exact hstep 0 x
    · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hx0]
      exact hstep x 0
  have hle_norm : ∫ t : ℝ, |_root_.iteratedDeriv (p + 1) f t| ≤ hsWeightedNorm ν p f := by
    have heq : (∫ t : ℝ, |_root_.iteratedDeriv (p + 1) f t|) =
        ∫ t : ℝ, realBracket t ^ (((p + 1 : ℕ) : ℝ) - (p : ℝ) - 1) *
          |_root_.iteratedDeriv (p + 1) f t| := by
      congr 1; ext t
      rw [show ((p + 1 : ℕ) : ℝ) - (p : ℝ) - 1 = 0 by push_cast; ring, Real.rpow_zero, one_mul]
    rw [heq, hsWeightedNorm_def]
    exact Finset.single_le_sum
      (f := fun m : ℕ ↦ ∫ x : ℝ,
        realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) * |_root_.iteratedDeriv m f x|)
      (fun m _ ↦ integral_nonneg fun t ↦
        mul_nonneg (Real.rpow_nonneg (realBracket_pos t).le _) (abs_nonneg _))
      hp1_mem
  have htri : |_root_.iteratedDeriv p f x| ≤
      |_root_.iteratedDeriv p f 0| + |_root_.iteratedDeriv p f x - _root_.iteratedDeriv p f 0| := by
    linarith [abs_sub_abs_le_abs_sub (_root_.iteratedDeriv p f x) (_root_.iteratedDeriv p f 0)]
  exact htri.trans (add_le_add le_rfl (by rw [hftc]; exact hbd_int.trans hle_norm))

/-- Global boundedness of `iteratedDeriv p f` on `ℝ` whenever
`IsWeightedHelfferSjostrandSymbol ν p f` and `p ≤ ν + 1`. -/
theorem IsWeightedHelfferSjostrandSymbol.exists_bound_iteratedDeriv {ν p : ℕ} {f : ℝ → ℝ}
    (hf : IsWeightedHelfferSjostrandSymbol ν p f) (hp : p ≤ ν + 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |_root_.iteratedDeriv p f x| ≤ M :=
  ⟨|_root_.iteratedDeriv p f 0| + hsWeightedNorm ν p f,
    add_nonneg (abs_nonneg _) (hsWeightedNorm_nonneg ν p f), hf.norm_iteratedDeriv_le hp⟩

/-- Bundle `r ↦ (iteratedDeriv p f r : ℂ)` as a `BoundedBorelFunction ℝ` for any weighted symbol
`hf : IsWeightedHelfferSjostrandSymbol ν p f` with `p ≤ ν`. -/
def boundedBorelIteratedDeriv {ν p : ℕ} {f : ℝ → ℝ}
    (hf : IsWeightedHelfferSjostrandSymbol ν p f) (hp : p ≤ ν) :
    BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ ((iteratedDeriv p f r : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (hf.contDiff.continuous_iteratedDeriv p
        (by exact_mod_cast (hp.trans (Nat.le_add_right ν 2)))).measurable)
    (by
      obtain ⟨M, hM0, hM⟩ := hf.exists_bound_iteratedDeriv (Nat.le_succ_of_le hp)
      exact ⟨M, hM0, fun r ↦ by simpa [Complex.norm_real] using hM r⟩)

@[simp]
lemma boundedBorelIteratedDeriv_apply {ν p : ℕ} {f : ℝ → ℝ}
    (hf : IsWeightedHelfferSjostrandSymbol ν p f) (hp : p ≤ ν) (r : ℝ) :
    boundedBorelIteratedDeriv hf hp r = ((iteratedDeriv p f r : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

/-- Smooth spatial cutoff `x ↦ stdHelfferSjostrandCutoff (x / R) * f x` approximating weighted
symbols by compactly supported decay-class symbols as `R → ∞`. -/
@[expose] def hsSpatialCutoff (R : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  stdHelfferSjostrandCutoff (x / R) * f x

lemma hsSpatialCutoff_def (R : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    hsSpatialCutoff R f x = stdHelfferSjostrandCutoff (x / R) * f x := rfl

/-- Smoothness of `hsSpatialCutoff R f` matching that of `f`. -/
theorem contDiff_hsSpatialCutoff {n : ℕ} {f : ℝ → ℝ} (R : ℝ) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (hsSpatialCutoff R f) :=
  ((contDiff_stdHelfferSjostrandCutoff.comp (contDiff_id.div_const R)).of_le (by simp)).mul hf

/-- Compact support of `hsSpatialCutoff R f` for `R > 0`. -/
theorem hasCompactSupport_hsSpatialCutoff {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) :
    HasCompactSupport (hsSpatialCutoff R f) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) fun x hx ↦ ?_
  have hgt : 2 * R < |x| := by contrapose! hx; exact abs_le.mp hx
  have h2 : 2 ≤ |x / R| := by rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]; exact hgt.le
  simp [hsSpatialCutoff_def, stdHelfferSjostrandCutoff_of_two_le_abs h2]

/-- For `R > 0`, `hsSpatialCutoff R f` belongs to `IsHelfferSjostrandSymbol · ρ n` for every
`ρ : ℝ`. -/
theorem isHelfferSjostrandSymbol_hsSpatialCutoff {n : ℕ} {R : ℝ} {f : ℝ → ℝ}
    (hR : 0 < R) (hf : ContDiff ℝ n f) (ρ : ℝ) :
    IsHelfferSjostrandSymbol (hsSpatialCutoff R f) ρ n :=
  ContDiff.isHelfferSjostrandSymbol_of_hasCompactSupport
    (contDiff_hsSpatialCutoff R hf) (hasCompactSupport_hsSpatialCutoff hR f) ρ

/-- For `R > 0`, `hsSpatialCutoff R f` belongs to `IsWeightedHelfferSjostrandSymbol ν p` for every
`p : ℕ`. -/
theorem isWeightedHelfferSjostrandSymbol_hsSpatialCutoff {ν : ℕ} {R : ℝ} {f : ℝ → ℝ}
    (hR : 0 < R) (hf : ContDiff ℝ (ν + 2 : ℕ) f) (p : ℕ) :
    IsWeightedHelfferSjostrandSymbol ν p (hsSpatialCutoff R f) :=
  ContDiff.isWeightedHelfferSjostrandSymbol_of_hasCompactSupport
    (contDiff_hsSpatialCutoff R hf) (hasCompactSupport_hsSpatialCutoff hR f) p

private lemma eventuallyEq_hsSpatialCutoff_sub_zero {R x : ℝ} (f : ℝ → ℝ) (hx : |x| < R) :
    hsSpatialCutoff R f - f =ᶠ[𝓝 x] 0 := by
  have hR : 0 < R := (abs_nonneg x).trans_lt hx
  refine Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds hx)
    fun t ht ↦ ?_
  have h1 : |t / R| ≤ 1 := by rw [abs_div, abs_of_pos hR]; exact ((div_lt_one hR).mpr ht).le
  simp [hsSpatialCutoff_def, stdHelfferSjostrandCutoff_of_abs_le_one h1]

/-- **Weighted Seminorm Convergence of Spatial Cutoffs**: if
`hf : IsWeightedHelfferSjostrandSymbol ν p f`, then
`hsWeightedNorm ν p (hsSpatialCutoff R f - f) → 0` as `R → ∞`. -/
theorem tendsto_hsWeightedNorm_hsSpatialCutoff_sub {ν p : ℕ} {f : ℝ → ℝ}
    (hf : IsWeightedHelfferSjostrandSymbol ν p f) :
    Tendsto (fun R : ℝ ↦ hsWeightedNorm ν p (hsSpatialCutoff R f - f)) atTop (𝓝 0) := by
  have hχ_sym : IsHelfferSjostrandSymbol stdHelfferSjostrandCutoff 0 (ν + 2) :=
    ContDiff.isHelfferSjostrandSymbol_of_hasCompactSupport
      (contDiff_stdHelfferSjostrandCutoff.of_le (by simp))
      isHelfferSjostrandCutoff_stdHelfferSjostrandCutoff.hasCompactSupport 0
  obtain ⟨Mχ, hMχ0, hMχ⟩ := hχ_sym.exists_uniform_bound
  set B : ℕ → ℝ := fun k ↦ (Mχ + 1) * 3 ^ k
  have hφ_bd : ∀ {R : ℝ}, 1 ≤ R → ∀ k ≤ ν + 2, ∀ x : ℝ,
      |iteratedDeriv k (fun t : ℝ ↦ stdHelfferSjostrandCutoff (t / R) - 1) x| ≤
        B k * realBracket x ^ (-(k : ℝ)) := by
    intro R hR1 k hk x
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [iteratedDeriv_zero, B, pow_zero, mul_one, Nat.cast_zero, neg_zero, Real.rpow_zero]
      have h0 := hMχ 0 (Nat.zero_le _) (x / R)
      simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one] at h0
      calc |stdHelfferSjostrandCutoff (x / R) - 1|
          ≤ |stdHelfferSjostrandCutoff (x / R)| + |(1 : ℝ)| := abs_sub _ _
        _ ≤ Mχ + 1 := by simpa using add_le_add_right h0 1
    · have hconst : iteratedDeriv k (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := by
        rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨l, rfl⟩
        simp [iteratedDeriv_succ', deriv_const', show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl,
          iteratedDeriv_const_zero]
      have hcd_comp : ContDiff ℝ k (fun t : ℝ ↦ stdHelfferSjostrandCutoff (R⁻¹ * t)) :=
        (contDiff_stdHelfferSjostrandCutoff.comp (contDiff_const.mul contDiff_id)).of_le (by simp)
      have hsub_eq : (fun t : ℝ ↦ stdHelfferSjostrandCutoff (t / R) - 1) =
          (fun t : ℝ ↦ stdHelfferSjostrandCutoff (R⁻¹ * t)) - fun _ ↦ (1 : ℝ) := by
        ext t; simp [div_eq_inv_mul]
      rw [hsub_eq, iteratedDeriv_sub hcd_comp.contDiffAt contDiff_const.contDiffAt, hconst,
        sub_zero,
        iteratedDeriv_comp_const_mul (contDiff_stdHelfferSjostrandCutoff.of_le (by simp)) R⁻¹,
        abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hR_pos)]
      by_cases hx2 : |x| ≤ 2 * R
      · have hbr_le : realBracket x ≤ 3 * R :=
          (realBracket_le_one_add_abs x).trans (by linarith)
        have hinv_le : R⁻¹ ≤ 3 * (realBracket x)⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ hR_pos]
          calc (1 : ℝ) = realBracket x * (realBracket x)⁻¹ :=
                (mul_inv_cancel₀ (realBracket_ne_zero x)).symm
            _ ≤ (3 * R) * (realBracket x)⁻¹ :=
                mul_le_mul_of_nonneg_right hbr_le (inv_nonneg.mpr (realBracket_pos x).le)
            _ = 3 * (realBracket x)⁻¹ * R := by ring
        have hdk : |iteratedDeriv k stdHelfferSjostrandCutoff (R⁻¹ * x)| ≤ Mχ := by
          refine (hMχ k hk (R⁻¹ * x)).trans ?_
          have hle1 := Real.rpow_le_one_of_one_le_of_nonpos
            (one_le_realBracket (R⁻¹ * x)) (by linarith : (0 : ℝ) - k ≤ 0)
          nlinarith
        have hpow_le : R⁻¹ ^ k ≤ 3 ^ k * realBracket x ^ (-(k : ℝ)) := calc
          R⁻¹ ^ k ≤ (3 * (realBracket x)⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hinv_le k
          _ = 3 ^ k * (realBracket x)⁻¹ ^ k := mul_pow _ _ _
          _ = 3 ^ k * realBracket x ^ (-(k : ℝ)) := by
              rw [inv_pow, ← Real.rpow_natCast (realBracket x) k,
                ← Real.rpow_neg (realBracket_pos x).le]
        calc R⁻¹ ^ k * |iteratedDeriv k stdHelfferSjostrandCutoff (R⁻¹ * x)|
            ≤ (3 ^ k * realBracket x ^ (-(k : ℝ))) * (Mχ + 1) :=
              mul_le_mul hpow_le (by linarith) (abs_nonneg _)
                (mul_nonneg (by positivity) (Real.rpow_nonneg (realBracket_pos x).le _))
          _ = B k * realBracket x ^ (-(k : ℝ)) := by simp only [B]; ring
      · push Not at hx2
        have hev0 : stdHelfferSjostrandCutoff =ᶠ[𝓝 (R⁻¹ * x)] 0 := by
          have hgt2 : 2 < |R⁻¹ * x| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hR_pos), ← div_eq_inv_mul, lt_div_iff₀ hR_pos]
            exact hx2
          exact Filter.eventually_of_mem
            ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt2)
            fun s hs ↦ stdHelfferSjostrandCutoff_of_two_le_abs (le_of_lt hs)
        rw [iteratedDeriv_congr_nhds hev0 k, iteratedDeriv_const_zero, abs_zero, mul_zero]
        exact mul_nonneg (by simp only [B]; positivity) (Real.rpow_nonneg (realBracket_pos x).le _)
  simp_rw [hsWeightedNorm_def]
  rw [← Finset.sum_const_zero (s := Finset.range (ν + 3))]
  refine tendsto_finsetSum _ fun m hm ↦ ?_
  have hm_le : m ≤ ν + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  let Maj : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (m + 1),
    (m.choose j : ℝ) * B (m - j) *
      (realBracket x ^ ((j : ℝ) - (p : ℝ) - 1) * |iteratedDeriv j f x|)
  have hMaj_int : Integrable Maj := integrable_finsetSum _ fun j hj ↦
    (hf.integrable_term ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hm_le)).const_mul _
  rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence Maj ?_ ?_ hMaj_int ?_
  · exact Filter.eventually_of_mem (Ici_mem_atTop (1 : ℝ)) fun R _ ↦
      (continuous_realBracket_rpow_mul_iteratedDeriv
        ((contDiff_hsSpatialCutoff R hf.contDiff).sub hf.contDiff) hm_le _).aestronglyMeasurable
  · refine Filter.eventually_of_mem (Ici_mem_atTop (1 : ℝ)) fun R hR1 ↦
      Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (realBracket_pos x).le _) (abs_nonneg _))]
    have hprod_eq : hsSpatialCutoff R f - f =
        f * fun t : ℝ ↦ stdHelfferSjostrandCutoff (t / R) - 1 := by
      ext t; simp [hsSpatialCutoff_def, mul_sub, mul_comm]
    have hcd_φ : ContDiff ℝ m (fun t : ℝ ↦ stdHelfferSjostrandCutoff (t / R) - 1) :=
      ((contDiff_stdHelfferSjostrandCutoff.comp (contDiff_id.div_const R)).of_le (by simp)).sub
        contDiff_const
    rw [hprod_eq, iteratedDeriv_mul (hf.contDiff.of_le (by exact_mod_cast hm_le)).contDiffAt
      hcd_φ.contDiffAt]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (Real.rpow_nonneg (realBracket_pos x).le _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hbd_φ := hφ_bd hR1 (m - j) ((Nat.sub_le m j).trans hm_le) x
    have hexp : realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) *
        realBracket x ^ (-((m - j : ℕ) : ℝ)) = realBracket x ^ ((j : ℝ) - (p : ℝ) - 1) := by
      rw [← Real.rpow_add (realBracket_pos x), Nat.cast_sub hjm]; congr 1; ring
    calc realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) *
          ((m.choose j : ℝ) * |iteratedDeriv j f x| *
            |iteratedDeriv (m - j) (fun t : ℝ ↦ stdHelfferSjostrandCutoff (t / R) - 1) x|)
        ≤ realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) *
            ((m.choose j : ℝ) * |iteratedDeriv j f x| *
              (B (m - j) * realBracket x ^ (-((m - j : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hbd_φ (by positivity))
            (Real.rpow_nonneg (realBracket_pos x).le _)
      _ = (m.choose j : ℝ) * B (m - j) *
            ((realBracket x ^ ((m : ℝ) - (p : ℝ) - 1) *
              realBracket x ^ (-((m - j : ℕ) : ℝ))) * |iteratedDeriv j f x|) := by ring
      _ = (m.choose j : ℝ) * B (m - j) *
            (realBracket x ^ ((j : ℝ) - (p : ℝ) - 1) * |iteratedDeriv j f x|) := by rw [hexp]
  · exact Eventually.of_forall fun x ↦ tendsto_atTop_of_eventually_const (i₀ := |x| + 1)
      fun R hR ↦ by
        rw [iteratedDeriv_congr_nhds
          (eventuallyEq_hsSpatialCutoff_sub_zero f (by linarith)) m,
          iteratedDeriv_const_zero, abs_zero, mul_zero]

end SpatialCutoff

/-! ### 4. Weighted operator Helffer–Sjöstrand representation and unbounded `p = 1` witness -/

section WeightedOperatorRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma dbarAlmostAnalyticExt_sub {f g χ : ℝ → ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1 : ℕ) f) (hg : ContDiff ℝ (q + 1 : ℕ) g) (x y : ℝ) :
    dbarAlmostAnalyticExt (f - g) χ q x y =
      dbarAlmostAnalyticExt f χ q x y - dbarAlmostAnalyticExt g χ q x y := by
  have hd : ∀ k ≤ q + 1,
      iteratedDeriv k (f - g) x = iteratedDeriv k f x - iteratedDeriv k g x := fun k hk ↦
    iteratedDeriv_sub (hf.of_le (by exact_mod_cast hk)).contDiffAt
      (hg.of_le (by exact_mod_cast hk)).contDiffAt
  have hsum : (∑ k ∈ Finset.range (q + 1),
      ((iteratedDeriv k (f - g) x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) =
      (∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) -
      (∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv k g x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hd k (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]; push_cast; ring
  rw [dbarAlmostAnalyticExt_def, dbarAlmostAnalyticExt_def, dbarAlmostAnalyticExt_def,
    hd (q + 1) le_rfl, hsum]
  push_cast; ring

private lemma ae_norm_dbar_smul_resolvent_pow_le {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {A : H' →ₗ.[ℂ] H'} (hA : IsSelfAdjoint A)
    (f χ : ℝ → ℝ) (q p : ℕ) :
    ∀ᵐ z : ℂ ∂volume,
      ‖dbarAlmostAnalyticExt f χ q z.re z.im • (A.resolvent z) ^ (p + 1)‖ ≤
        ‖dbarAlmostAnalyticExt f χ q z.re z.im‖ * |z.im|⁻¹ ^ (p + 1) := by
  filter_upwards [ae_im_ne_zero'] with z hz
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_pow_le' _ (Nat.succ_pos p)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hA.norm_resolvent_le hz) (p + 1))) (norm_nonneg _)

/-- Bochner integrability of `z ↦ dbar f̃_{ν+1}(z) • R(z, A)^(p + 1)` in `H →L[ℂ] H` for any
weighted symbol `hf : IsWeightedHelfferSjostrandSymbol ν p f` with `p ≤ ν`. -/
theorem integrable_dbarAlmostAnalyticExt_smul_resolvent_pow_weighted {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {ν p : ℕ} {f χ : ℝ → ℝ}
    (hp : p ≤ ν) (hf : IsWeightedHelfferSjostrandSymbol ν p f)
    (hχ : IsHelfferSjostrandCutoff χ) :
    Integrable (fun z : ℂ ↦
      dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im • (A.resolvent z) ^ (p + 1)) := by
  have hm_cont : ContinuousOn
      (fun z : ℂ ↦ dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im • (A.resolvent z) ^ (p + 1))
      {z : ℂ | z.im ≠ 0} :=
    ((continuous_dbarAlmostAnalyticExt hf.contDiff hχ).comp
        (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn.smul
      ((continuousOn_resolvent_im_ne_zero hA).pow (p + 1))
  exact (integrable_norm_dbarAlmostAnalyticExt_weighted hp hf hχ).mono'
    (aestronglyMeasurable_of_continuousOn_im_ne_zero hm_cont)
    (ae_norm_dbar_smul_resolvent_pow_le hA f χ (ν + 1) p)

/-- Uniform operator-norm bound `‖helfferSjostrandPowOp A f χ (ν + 1) p‖ ≤ C * hsWeightedNorm ν p f`
with `C ≥ 0` depending only on `(ν, p, χ)` (independent of both `H`, `A`, and `f`). -/
theorem exists_norm_helfferSjostrandPowOp_le_weighted {ν p : ℕ} {χ : ℝ → ℝ}
    (hp : p ≤ ν) (hχ : IsHelfferSjostrandCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
      [CompleteSpace H'] {A : H' →ₗ.[ℂ] H'}, IsSelfAdjoint A → ∀ ⦃f : ℝ → ℝ⦄,
        IsWeightedHelfferSjostrandSymbol ν p f →
          ‖helfferSjostrandPowOp A f χ (ν + 1) p‖ ≤ C * hsWeightedNorm ν p f := by
  obtain ⟨C₀, hC₀, hbd⟩ := integral_norm_dbarAlmostAnalyticExt_weighted_le hp hχ
  refine ⟨Real.pi⁻¹ * C₀, by positivity, ?_⟩
  intro H' _ _ _ A hA f hf
  rw [helfferSjostrandPowOp_def, norm_smul, norm_neg, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have h1 := (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (integrable_dbarAlmostAnalyticExt_smul_resolvent_pow_weighted hA hp hf hχ).norm
    (integrable_norm_dbarAlmostAnalyticExt_weighted hp hf hχ)
    (ae_norm_dbar_smul_resolvent_pow_le hA f χ (ν + 1) p))
  calc Real.pi⁻¹ * ‖∫ z : ℂ, _‖
      ≤ Real.pi⁻¹ * (C₀ * hsWeightedNorm ν p f) :=
        mul_le_mul_of_nonneg_left (h1.trans (hbd hf)) (inv_nonneg.mpr Real.pi_pos.le)
    _ = (Real.pi⁻¹ * C₀) * hsWeightedNorm ν p f := by ring

/-- Linearity under subtraction of `helfferSjostrandPowOp A · χ (ν + 1) p` on
`IsWeightedHelfferSjostrandSymbol ν p`. -/
theorem helfferSjostrandPowOp_sub_weighted {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {ν p : ℕ} {f g χ : ℝ → ℝ} (hp : p ≤ ν)
    (hf : IsWeightedHelfferSjostrandSymbol ν p f)
    (hg : IsWeightedHelfferSjostrandSymbol ν p g)
    (hχ : IsHelfferSjostrandCutoff χ) :
    helfferSjostrandPowOp A f χ (ν + 1) p - helfferSjostrandPowOp A g χ (ν + 1) p =
      helfferSjostrandPowOp A (f - g) χ (ν + 1) p := by
  have hint_f := integrable_dbarAlmostAnalyticExt_smul_resolvent_pow_weighted hA hp hf hχ
  have hint_g := integrable_dbarAlmostAnalyticExt_smul_resolvent_pow_weighted hA hp hg hχ
  rw [helfferSjostrandPowOp_def, helfferSjostrandPowOp_def, helfferSjostrandPowOp_def,
    ← smul_sub, ← integral_sub hint_f hint_g]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [dbarAlmostAnalyticExt_sub hf.contDiff hg.contDiff, sub_smul]

/-- Operator-norm convergence of `helfferSjostrandPowOp A (hsSpatialCutoff R f) χ (ν + 1) p` to
`helfferSjostrandPowOp A f χ (ν + 1) p` as `R → ∞`. -/
theorem tendsto_helfferSjostrandPowOp_hsSpatialCutoff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {ν p : ℕ} {f χ : ℝ → ℝ} (hp : p ≤ ν) (hf : IsWeightedHelfferSjostrandSymbol ν p f)
    (hχ : IsHelfferSjostrandCutoff χ) :
    Tendsto (fun R : ℝ ↦ helfferSjostrandPowOp A (hsSpatialCutoff R f) χ (ν + 1) p) atTop
      (𝓝 (helfferSjostrandPowOp A f χ (ν + 1) p)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_helfferSjostrandPowOp_le_weighted hp hχ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_
    (by simpa using (tendsto_hsWeightedNorm_hsSpatialCutoff_sub hf).const_mul C)
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR1
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hfR := isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR_pos hf.contDiff p
  rw [Real.norm_of_nonneg (norm_nonneg _), helfferSjostrandPowOp_sub_weighted hA hp hfR hf hχ]
  exact hC hA (hfR.sub hf)

/-- **Hunziker–Sigal Weighted Operator Helffer–Sjöstrand Representation (`0 ≤ p ≤ ν`)**:
for any unbounded self-adjoint operator `A : H →ₗ.[ℂ] H`, any `p ≤ ν`, any symbol `f` satisfying
`IsWeightedHelfferSjostrandSymbol ν p f` (`N_ν(f, p) < ∞`), and any admissible cutoff `χ`,
`helfferSjostrandPowOp A f χ (ν + 1) p = (p!⁻¹ : ℂ) • (A.spectralPVM hA).integral f^(p)`. -/
theorem helfferSjostrandPowOp_eq_spectralPVM_weighted {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {ν p : ℕ} {f χ : ℝ → ℝ}
    (hf : IsWeightedHelfferSjostrandSymbol ν p f) (hp : p ≤ ν)
    (hχ : IsHelfferSjostrandCutoff χ) :
    helfferSjostrandPowOp A f χ (ν + 1) p =
      ((Nat.factorial p : ℝ)⁻¹ : ℂ) •
        (A.spectralPVM hA).integral (boundedBorelIteratedDeriv hf hp) := by
  have hLHS := tendsto_helfferSjostrandPowOp_hsSpatialCutoff hA hp hf hχ
  have hzero_lim : Tendsto
      (fun R : ℝ ↦ (Nat.factorial p : ℝ)⁻¹ * hsWeightedNorm ν p (hsSpatialCutoff R f - f))
      atTop (𝓝 0) := by
    simpa using (tendsto_hsWeightedNorm_hsSpatialCutoff_sub hf).const_mul (Nat.factorial p : ℝ)⁻¹
  have hRHS : Tendsto (fun R : ℝ ↦ helfferSjostrandPowOp A (hsSpatialCutoff R f) χ (ν + 1) p)
      atTop (𝓝 (((Nat.factorial p : ℝ)⁻¹ : ℂ) •
        (A.spectralPVM hA).integral (boundedBorelIteratedDeriv hf hp))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ hzero_lim
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR1
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have hfR_sym := isHelfferSjostrandSymbol_hsSpatialCutoff hR_pos hf.contDiff (-1)
    have hfR_w := isWeightedHelfferSjostrandSymbol_hsSpatialCutoff hR_pos hf.contDiff p
    have hrep := helfferSjostrandPowOp_eq_spectralPVM_iteratedDeriv hA hfR_sym (by norm_num) hχ
      (Nat.add_le_add_right hp 2)
    rw [show ν + 2 - 1 = ν + 1 by omega] at hrep
    rw [Real.norm_of_nonneg (norm_nonneg _), hrep, ← smul_sub,
      ← _root_.map_sub (A.spectralPVM hA).integral, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left
      ((A.spectralPVM hA).norm_integral_le (hsWeightedNorm_nonneg ν p _) fun r ↦ ?_)
      (by positivity)
    rw [BoundedBorelFunction.sub_apply, hfR_sym.toBoundedBorelFunction_apply,
      boundedBorelIteratedDeriv_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ← iteratedDeriv_sub
        ((contDiff_hsSpatialCutoff R hf.contDiff).of_le
          (by exact_mod_cast (hp.trans (Nat.le_add_right ν 2)))).contDiffAt
        (hf.contDiff.of_le (by exact_mod_cast (hp.trans (Nat.le_add_right ν 2)))).contDiffAt]
    have h0 : iteratedDeriv p (hsSpatialCutoff R f - f) 0 = 0 := by
      rw [iteratedDeriv_congr_nhds
        (eventuallyEq_hsSpatialCutoff_sub_zero f (by simpa using hR_pos)) p,
        iteratedDeriv_const_zero]
    have hbd := (hfR_w.sub hf).norm_iteratedDeriv_le (Nat.le_succ_of_le hp) r
    simpa [h0] using hbd
  exact tendsto_nhds_unique hLHS hRHS

/-- **Weighted Zero-Order Helffer–Sjöstrand Representation (`p = 0`)**: if
`hf : IsWeightedHelfferSjostrandSymbol ν 0 f`, then
`helfferSjostrandOp A f χ (ν + 1) = (A.spectralPVM hA).integral f`. -/
theorem helfferSjostrandOp_eq_spectralPVM_weighted {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {ν : ℕ} {f χ : ℝ → ℝ} (hf : IsWeightedHelfferSjostrandSymbol ν 0 f)
    (hχ : IsHelfferSjostrandCutoff χ) :
    helfferSjostrandOp A f χ (ν + 1) =
      (A.spectralPVM hA).integral (boundedBorelIteratedDeriv hf (Nat.zero_le ν)) := by
  simpa using helfferSjostrandPowOp_eq_spectralPVM_weighted hA hf (Nat.zero_le ν) hχ

/-- **Weighted Iterated-Resolvent-Derivative Representation (`0 ≤ p ≤ ν`)**: for any
`hf : IsWeightedHelfferSjostrandSymbol ν p f` with `p ≤ ν`,
`-(π⁻¹ : ℂ) • ∫ z : ℂ, dbar f̃_{ν+1}(z) • iteratedDeriv p A.resolvent z = (-1)^p • f^(p)(A)`. -/
theorem helfferSjostrand_iteratedDeriv_resolvent_eq_spectralPVM_weighted {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {ν p : ℕ} {f χ : ℝ → ℝ}
    (hf : IsWeightedHelfferSjostrandSymbol ν p f) (hp : p ≤ ν)
    (hχ : IsHelfferSjostrandCutoff χ) :
    -(Real.pi⁻¹ : ℂ) •
        ∫ z : ℂ, dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im • iteratedDeriv p A.resolvent z =
      (-1 : ℂ) ^ p • (A.spectralPVM hA).integral (boundedBorelIteratedDeriv hf hp) := by
  have hae : (fun z : ℂ ↦
      dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im • iteratedDeriv p A.resolvent z) =ᵐ[volume]
      fun z : ℂ ↦ ((-1 : ℂ) ^ p * (Nat.factorial p : ℂ)) •
        (dbarAlmostAnalyticExt f χ (ν + 1) z.re z.im • (A.resolvent z) ^ (p + 1)) := by
    filter_upwards [ae_im_ne_zero'] with z hz
    rw [iteratedDeriv_resolvent hA p hz, smul_comm]
  rw [integral_congr_ae hae, integral_smul, smul_comm,
    ← helfferSjostrandPowOp_def A f χ (ν + 1) p,
    helfferSjostrandPowOp_eq_spectralPVM_weighted hA hf hp hχ]
  simp only [smul_smul]; congr 1
  have hfac : (Nat.factorial p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  push_cast; field_simp [hfac]

/-- **Unbounded Weighted Symbol Witness (`p = 1`)**: `x ↦ Real.log (1 + x ^ 2)` satisfies
`IsWeightedHelfferSjostrandSymbol ν 1` for every `ν : ℕ`, even though it grows logarithmically
at infinity. -/
theorem isWeightedHelfferSjostrandSymbol_log_one_add_sq (ν : ℕ) :
    IsWeightedHelfferSjostrandSymbol ν 1 (fun x : ℝ ↦ Real.log (1 + x ^ 2)) := by
  have hcd : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.log (1 + x ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).log fun x ↦ by positivity
  have hd1 : deriv (fun x : ℝ ↦ Real.log (1 + x ^ 2)) =
      fun x : ℝ ↦ (2 * x) * invOneAddSqSymbol x := by
    ext x
    have hb : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
    rw [(hb.log (by positivity : 1 + x ^ 2 ≠ 0)).deriv, div_eq_mul_inv, invOneAddSqSymbol_def]
  have hlin_sym : IsHelfferSjostrandSymbol (fun x : ℝ ↦ 2 * x) 1 (ν + 2) := by
    rw [isHelfferSjostrandSymbol_def]
    refine ⟨contDiff_const.mul contDiff_id, fun k _ ↦ ?_⟩
    rcases k with _ | _ | k
    · refine ⟨2, zero_le_two, fun x ↦ ?_⟩
      simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_one, abs_mul,
        abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (abs_le_realBracket x) zero_le_two
    · refine ⟨2, zero_le_two, fun x ↦ ?_⟩
      have hd : deriv (fun t : ℝ ↦ 2 * t) x = 2 := by simp
      simp [iteratedDeriv_one, hd]
    · refine ⟨0, le_rfl, fun x ↦ ?_⟩
      have hd : deriv (fun t : ℝ ↦ 2 * t) = fun _ ↦ (2 : ℝ) := by ext t; simp
      simp [iteratedDeriv_succ', hd, deriv_const', show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl,
        iteratedDeriv_const_zero]
  have hprod_sym := hlin_sym.mul (isHelfferSjostrandSymbol_invOneAddSqSymbol (ν + 2))
  rw [show (1 : ℝ) + -2 = -1 by norm_num] at hprod_sym
  obtain ⟨C, hC0, hC⟩ := hprod_sym.exists_uniform_bound
  refine isWeightedHelfferSjostrandSymbol_of_decay_bound
    (hcd.of_le (by simp))
    (ρ := 1 / 2) (C₀ := max 4 C) (by norm_num) (le_max_of_le_left (by norm_num)) fun m hm x ↦ ?_
  have hm_le : m ≤ ν + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rcases m with _ | k
  · simp only [iteratedDeriv_zero, Nat.cast_zero, Nat.cast_one]
    have hlog_nonneg : 0 ≤ Real.log (1 + x ^ 2) :=
      Real.log_nonneg (by linarith [sq_nonneg x])
    have hlog_le : Real.log (1 + x ^ 2) ≤ 4 * realBracket x ^ (1 / 2 : ℝ) := by
      have hbr_pos : 0 < realBracket x ^ (1 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (realBracket_pos x) _
      have h4 : (realBracket x ^ (1 / 2 : ℝ)) ^ (4 : ℕ) = 1 + x ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (realBracket_pos x).le,
          show (1 / 2 : ℝ) * (4 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_realBracket]
      rw [← h4, Real.log_pow, Nat.cast_ofNat]
      have hle := Real.log_le_sub_one_of_pos hbr_pos
      linarith
    have hexp : realBracket x ^ ((0 : ℝ) - 1 + 1 / 2) * realBracket x ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add (realBracket_pos x)]; norm_num
    rw [abs_of_nonneg hlog_nonneg]
    calc realBracket x ^ ((0 : ℝ) - 1 + 1 / 2) * Real.log (1 + x ^ 2)
        ≤ realBracket x ^ ((0 : ℝ) - 1 + 1 / 2) * (4 * realBracket x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg (realBracket_pos x).le _)
      _ = 4 * (realBracket x ^ ((0 : ℝ) - 1 + 1 / 2) * realBracket x ^ (1 / 2 : ℝ)) := by ring
      _ = 4 := by rw [hexp, mul_one]
      _ ≤ max 4 C := le_max_left _ _
  · rw [iteratedDeriv_succ', hd1]
    have hk_le : k ≤ ν + 2 := Nat.le_of_succ_le hm_le
    have hbd_k := hC k hk_le x
    have hexp : realBracket x ^ (((k + 1 : ℕ) : ℝ) - (1 : ℕ) + 1 / 2) *
        realBracket x ^ ((-1 : ℝ) - (k : ℝ)) ≤ 1 := by
      rw [← Real.rpow_add (realBracket_pos x)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_realBracket x) (by push_cast; linarith)
    calc realBracket x ^ (((k + 1 : ℕ) : ℝ) - (1 : ℕ) + 1 / 2) *
          |iteratedDeriv k (fun t : ℝ ↦ (2 * t) * invOneAddSqSymbol t) x|
        ≤ realBracket x ^ (((k + 1 : ℕ) : ℝ) - (1 : ℕ) + 1 / 2) *
            (C * realBracket x ^ ((-1 : ℝ) - (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hbd_k (Real.rpow_nonneg (realBracket_pos x).le _)
      _ = C * (realBracket x ^ (((k + 1 : ℕ) : ℝ) - (1 : ℕ) + 1 / 2) *
            realBracket x ^ ((-1 : ℝ) - (k : ℝ))) := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hexp hC0
      _ ≤ max 4 C := by rw [mul_one]; exact le_max_right _ _

/-- `x ↦ Real.log (1 + x ^ 2)` does **not** belong to any bounded decay class `S^{ρ, n}(ℝ)` with
`ρ ≤ 0`, confirming that `IsWeightedHelfferSjostrandSymbol ν 1` strictly extends the bounded-symbol
regime. -/
theorem not_isHelfferSjostrandSymbol_log_one_add_sq_of_nonpos {ρ : ℝ} (hρ : ρ ≤ 0) (n : ℕ) :
    ¬ IsHelfferSjostrandSymbol (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ρ n := by
  intro hf
  obtain ⟨M, hM0, hM⟩ := hf.exists_bound_iteratedDeriv hρ (Nat.zero_le n)
  set x₀ : ℝ := Real.exp (M + 1)
  have hx₀_bd := hM x₀
  simp only [iteratedDeriv_zero] at hx₀_bd
  have hlt : M + 1 ≤ Real.log (1 + x₀ ^ 2) := by
    have h1 : Real.exp (M + 1) ≤ 1 + x₀ ^ 2 := by
      have hexp_ge1 : 1 ≤ x₀ := Real.one_le_exp (by linarith)
      nlinarith [sq_nonneg (x₀ - 1)]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hnonneg : 0 ≤ Real.log (1 + x₀ ^ 2) := by linarith
  rw [abs_of_nonneg hnonneg] at hx₀_bd
  linarith

end WeightedOperatorRepresentation

end LinearPMap

end
