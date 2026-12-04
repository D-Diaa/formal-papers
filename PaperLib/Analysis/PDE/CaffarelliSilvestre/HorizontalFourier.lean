module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import PaperLib.Analysis.PDE.CaffarelliSilvestre.Growth
public import PaperLib.Analysis.PDE.CaffarelliSilvestre.Operator
public import PaperLib.Analysis.PDE.CaffarelliSilvestre.WeightedIterInt

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Horizontal Schwartz–Fourier Pairing and Frequency-Space Bessel Identity

This file develops the horizontal Schwartz–Fourier pairing `horizPair w ψ t = ∫ x', w (x', t) ψ x'`
for continuous, vertically even, polynomially growing entire Neumann-tested
distributionally `L_a`-harmonic functions `w` (`-1 < a < 1`), showing that it solves the
iterated 1D weighted ODE and satisfies the exact frequency-space Bessel-series identity:
`horizPair w (𝓕⁻ η) t = horizPair w (𝓕⁻ (Ψ_a(t² (2π‖·‖)²) • η)) 0`
for every compactly supported Schwartz function `η`.

## Main definitions
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.horizPairR`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.horizPair`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.horizPairCLM`: horizontal Schwartz pairing at
  vertical slice `t`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.freqSq`: Fourier-side Laplacian symbol
  `ξ ↦ (2π)² ‖ξ‖²`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.mulCompact`: smooth multiplication of a compactly
  supported Schwartz function by an arbitrary `C^∞` real multiplier.

## Main results
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.seminorm_mulCompact_le`: Schwartz seminorm estimate
  for `mulCompact` from derivative bounds on `tsupport η`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.horizPair_fourierInv_seminorm_bound`: uniform-in-`s`
  polynomial-growth seminorm bound for `horizPair w (𝓕⁻ η) s`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.horizPair_fourierInv_eq_besselSeries`: exact
  frequency-space Bessel-series identity for compactly supported `η`.

## References
- L. Caffarelli, S. Salsa, L. Silvestre, *Regularity estimates for the solution and the free
  boundary of the obstacle problem for the fractional Laplacian*, Invent. Math. **171** (2008),
  no. 2, 425–461, Lemma 2.7, DOI: `10.1007/s00222-007-0086-6`.
- L. Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory
  and Fourier Analysis*, 2nd ed., Springer, Berlin, 1990, Chapter VII,
  DOI: `10.1007/978-3-642-61497-2`.
-/

open MeasureTheory Filter Topology Set Metric Complex PaperLib.Analysis.PDE
open scoped _root_.ContDiff FourierTransform Laplacian LineDeriv SchwartzMap

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

public section

variable {N : ℕ}

/-! ### 1. Horizontal Schwartz Pairing and the 1D Weighted ODE -/

section HorizontalSchwartz

/-- Real horizontal slice pairing `t ↦ ∫ x', w (x', t) * φ x'`. -/
@[expose] noncomputable def horizPairR (w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (t : ℝ) : ℝ :=
  ∫ x', w (splitVec x' t) * φ x'

/-- Complex horizontal Schwartz slice pairing `t ↦ ∫ x', (w (x', t) : ℂ) * ψ x'`. -/
@[expose] noncomputable def horizPair (w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (t : ℝ) : ℂ :=
  ∫ x', (w (splitVec x' t) : ℂ) * ψ x'

private noncomputable def weightedIterIntC (a : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (weightedIterInt a (fun s ↦ (f s).re) t : ℂ) +
    Complex.I * (weightedIterInt a (fun s ↦ (f s).im) t : ℂ)

/-- Fourier-side symbol of `-Δ`: `freqSq ξ = (2 * π) ^ 2 * ‖ξ‖ ^ 2`. -/
@[expose] noncomputable def freqSq (ξ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2

theorem freqSq_nonneg (ξ : EuclideanSpace ℝ (Fin N)) : 0 ≤ freqSq ξ := by
  unfold freqSq; positivity

theorem contDiff_freqSq : ContDiff ℝ ∞ (@freqSq N) := by
  unfold freqSq
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

theorem hasTemperateGrowth_freqSq : (@freqSq N).HasTemperateGrowth := by
  unfold freqSq; fun_prop

private lemma contDiff_partialDeriv_inf {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (i : Fin N) : ContDiff ℝ ∞ (partialDeriv i φ) := by
  have hfn : partialDeriv i φ =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) (fderiv ℝ φ x) := by
    ext x; simp [partialDeriv_apply]
  rw [hfn]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
    (hφ.fderiv_right (m := ∞) (by simp))

private lemma partialDeriv_eq_zero_of_eventuallyEq_zero {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hφ : φ =ᶠ[𝓝 x] 0) (i : Fin N) :
    partialDeriv i φ x = 0 := by
  rw [partialDeriv_apply, hφ.fderiv_eq]
  simp

private lemma intervalIntegrable_abs_rpow_aux {a b c : ℝ} (ha : -1 < a) :
    IntervalIntegrable (fun t : ℝ ↦ |t| ^ a) volume b c := by
  have hpos : ∀ R : ℝ, IntervalIntegrable (fun t : ℝ ↦ |t| ^ a) volume 0 R := fun R ↦ by
    rcases le_total 0 R with hR | hR
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
        (intervalIntegral.intervalIntegrable_rpow' ha)).congr_fun
        (fun t ht ↦ by rw [abs_of_pos ht.1]) measurableSet_Ioc
    · have h1 : IntervalIntegrable (fun t : ℝ ↦ (-t) ^ a) volume 0 R := by
        simpa using (IntervalIntegrable.iff_comp_neg (a := 0) (b := -R)
          (f := fun t : ℝ ↦ t ^ a) (by simp)).mp (intervalIntegral.intervalIntegrable_rpow' ha)
      refine IntervalIntegrable.symm ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp h1.symm).congr_fun
        (fun t ht ↦ by
          by_cases ht0 : t = 0
          · simp [ht0]
          · rw [abs_of_neg (lt_of_le_of_ne ht.2 ht0)]) measurableSet_Ioc
  exact (hpos b).symm.trans (hpos c)

private lemma norm_splitVec_le (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    ‖splitVec x' t‖ ≤ ‖x'‖ + |t| := by
  have hsq := norm_splitVec_sq x' t
  have h1 : (‖x'‖ + |t|) ^ 2 = ‖x'‖ ^ 2 + 2 * ‖x'‖ * |t| + t ^ 2 := by
    rw [add_sq, sq_abs]
  nlinarith [norm_nonneg (splitVec x' t), norm_nonneg x', abs_nonneg t]

private lemma norm_splitVec_pow_le (m : ℕ) (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    ‖splitVec x' t‖ ^ m ≤ (2 : ℝ) ^ m * (‖x'‖ ^ m + |t| ^ m) := by
  have h1 : ‖splitVec x' t‖ ^ m ≤ (‖x'‖ + |t|) ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_splitVec_le x' t) m
  have h2 : (‖x'‖ + |t|) ^ m ≤ (2 * max ‖x'‖ |t|) ^ m :=
    pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (abs_nonneg _))
      (by linarith [le_max_left ‖x'‖ |t|, le_max_right ‖x'‖ |t|]) m
  have h3 : (max ‖x'‖ |t|) ^ m ≤ ‖x'‖ ^ m + |t| ^ m := by
    rcases le_total ‖x'‖ |t| with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg x') m]
    · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg t) m]
  calc ‖splitVec x' t‖ ^ m ≤ (2 * max ‖x'‖ |t|) ^ m := h1.trans h2
    _ = (2 : ℝ) ^ m * (max ‖x'‖ |t|) ^ m := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ m * (‖x'‖ ^ m + |t| ^ m) := mul_le_mul_of_nonneg_left h3 (by positivity)

private lemma growth_splitVec_bound {m : ℕ} {C : ℝ} (hC : 0 < C)
    {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw : ∀ x, |w x| ≤ C * (1 + ‖x‖ ^ m)) (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    |w (splitVec x' t)| ≤ C * (2 : ℝ) ^ m * ((1 + |t| ^ m) + ‖x'‖ ^ m) := by
  have h1 := hw (splitVec x' t)
  have h2 := norm_splitVec_pow_le m x' t
  have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  nlinarith [pow_nonneg (norm_nonneg x') m, pow_nonneg (abs_nonneg t) m]

/-- Integrability of `x' ↦ w (x', t) * ψ x'` for continuous polynomially growing `w` and
Schwartz `ψ`. -/
theorem integrable_w_mul_schwartz {m : ℕ} {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_cont : Continuous w) (hw_grow : HasGrowthOfOrder m w)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (t : ℝ) :
    Integrable (fun x' ↦ (w (splitVec x' t) : ℂ) * ψ x') volume := by
  obtain ⟨C, hC, hw⟩ := hw_grow
  have hmeas : AEStronglyMeasurable (fun x' ↦ (w (splitVec x' t) : ℂ) * ψ x') volume :=
    ((Complex.continuous_ofReal.comp
      (hw_cont.comp (continuous_splitVec.comp (continuous_id.prodMk continuous_const)))).mul
      ψ.continuous).aestronglyMeasurable
  have hdom : Integrable (fun x' : EuclideanSpace ℝ (Fin N) ↦
      (C * (2 : ℝ) ^ m * (1 + |t| ^ m)) * ‖ψ x'‖ +
        (C * (2 : ℝ) ^ m) * (‖x'‖ ^ m * ‖ψ x'‖)) volume :=
    ((ψ.integrable.norm.const_mul _).add ((ψ.integrable_pow_mul volume m).const_mul _))
  refine hdom.mono' hmeas (Eventually.of_forall fun x' ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hb := growth_splitVec_bound hC hw x' t
  nlinarith [norm_nonneg (ψ x')]

private lemma norm_horizPair_le {m : ℕ} {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_cont : Continuous w) (hw_grow : HasGrowthOfOrder m w) :
    ∃ (B : ℝ), 0 ≤ B ∧ ∀ (t : ℝ) (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)),
      ‖horizPair w ψ t‖ ≤ B * (1 + |t| ^ m) *
        (SchwartzMap.seminorm ℂ 0 0 ψ +
          SchwartzMap.seminorm ℂ (volume : Measure (EuclideanSpace ℝ (Fin N))).integrablePower 0 ψ +
          SchwartzMap.seminorm ℂ
            (m + (volume : Measure (EuclideanSpace ℝ (Fin N))).integrablePower) 0 ψ) := by
  obtain ⟨C, hC, hw⟩ := hw_grow
  let μ : Measure (EuclideanSpace ℝ (Fin N)) := volume
  let K : ℝ := (2 : ℝ) ^ μ.integrablePower *
    ∫ x' : EuclideanSpace ℝ (Fin N), (1 + ‖x'‖) ^ (-(μ.integrablePower : ℝ))
  have hK_nn : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (by positivity)
      (integral_nonneg fun x' ↦ Real.rpow_nonneg (by positivity) _)
  refine ⟨2 * C * (2 : ℝ) ^ m * K, by positivity, fun t ψ ↦ ?_⟩
  have h1 : ‖horizPair w ψ t‖ ≤ ∫ x', ‖(w (splitVec x' t) : ℂ) * ψ x'‖ :=
    norm_integral_le_integral_norm _
  have hdom_int : Integrable (fun x' : EuclideanSpace ℝ (Fin N) ↦
      C * (2 : ℝ) ^ m * (1 + |t| ^ m) * (‖x'‖ ^ 0 * ‖iteratedFDeriv ℝ 0 ψ x'‖) +
      C * (2 : ℝ) ^ m * (‖x'‖ ^ m * ‖iteratedFDeriv ℝ 0 ψ x'‖)) volume :=
    ((ψ.integrable_pow_mul_iteratedFDeriv volume 0 0).const_mul _).add
      ((ψ.integrable_pow_mul_iteratedFDeriv volume m 0).const_mul _)
  have h2 : (∫ x', ‖(w (splitVec x' t) : ℂ) * ψ x'‖) ≤
      ∫ x', (C * (2 : ℝ) ^ m * (1 + |t| ^ m) * (‖x'‖ ^ 0 * ‖iteratedFDeriv ℝ 0 ψ x'‖) +
        C * (2 : ℝ) ^ m * (‖x'‖ ^ m * ‖iteratedFDeriv ℝ 0 ψ x'‖)) := by
    refine integral_mono (integrable_w_mul_schwartz hw_cont ⟨C, hC, hw⟩ ψ t).norm hdom_int
      fun x' ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_zero, one_mul, norm_iteratedFDeriv_zero]
    have hb := growth_splitVec_bound hC hw x' t
    nlinarith [norm_nonneg (ψ x')]
  have h3 : (∫ x', (C * (2 : ℝ) ^ m * (1 + |t| ^ m) * (‖x'‖ ^ 0 * ‖iteratedFDeriv ℝ 0 ψ x'‖) +
        C * (2 : ℝ) ^ m * (‖x'‖ ^ m * ‖iteratedFDeriv ℝ 0 ψ x'‖))) =
      C * (2 : ℝ) ^ m * (1 + |t| ^ m) * (∫ x', ‖x'‖ ^ 0 * ‖iteratedFDeriv ℝ 0 ψ x'‖) +
      C * (2 : ℝ) ^ m * (∫ x', ‖x'‖ ^ m * ‖iteratedFDeriv ℝ 0 ψ x'‖) := by
    rw [integral_add ((ψ.integrable_pow_mul_iteratedFDeriv volume 0 0).const_mul _)
      ((ψ.integrable_pow_mul_iteratedFDeriv volume m 0).const_mul _),
      integral_const_mul, integral_const_mul]
  have hb0 := ψ.integral_pow_mul_iteratedFDeriv_le ℂ volume 0 0
  have hbm := ψ.integral_pow_mul_iteratedFDeriv_le ℂ volume m 0
  have h1t : 1 ≤ 1 + |t| ^ m := by linarith [pow_nonneg (abs_nonneg t) m]
  have hs0_nn : 0 ≤ SchwartzMap.seminorm ℂ 0 0 ψ := apply_nonneg _ _
  have hsd_nn : 0 ≤ SchwartzMap.seminorm ℂ μ.integrablePower 0 ψ := apply_nonneg _ _
  have hsm_nn : 0 ≤ SchwartzMap.seminorm ℂ (m + μ.integrablePower) 0 ψ := apply_nonneg _ _
  simp only [zero_add] at hb0
  refine (h1.trans h2).trans ?_
  rw [h3]
  have hC2 : 0 ≤ C * (2 : ℝ) ^ m := by positivity
  have hterm1 : C * (2 : ℝ) ^ m * (1 + |t| ^ m) *
      (∫ x', ‖x'‖ ^ 0 * ‖iteratedFDeriv ℝ 0 ψ x'‖) ≤
      C * (2 : ℝ) ^ m * (1 + |t| ^ m) *
        (K * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ μ.integrablePower 0 ψ)) :=
    mul_le_mul_of_nonneg_left hb0 (mul_nonneg hC2 (by positivity))
  have hterm2 : C * (2 : ℝ) ^ m * (∫ x', ‖x'‖ ^ m * ‖iteratedFDeriv ℝ 0 ψ x'‖) ≤
      C * (2 : ℝ) ^ m * (1 + |t| ^ m) *
        (K * (SchwartzMap.seminorm ℂ 0 0 ψ +
          SchwartzMap.seminorm ℂ (m + μ.integrablePower) 0 ψ)) := by
    have hnn : 0 ≤ K * (SchwartzMap.seminorm ℂ 0 0 ψ +
        SchwartzMap.seminorm ℂ (m + μ.integrablePower) 0 ψ) := by positivity
    calc C * (2 : ℝ) ^ m * (∫ x', ‖x'‖ ^ m * ‖iteratedFDeriv ℝ 0 ψ x'‖)
        ≤ C * (2 : ℝ) ^ m * (K * (SchwartzMap.seminorm ℂ 0 0 ψ +
            SchwartzMap.seminorm ℂ (m + μ.integrablePower) 0 ψ)) :=
          mul_le_mul_of_nonneg_left hbm hC2
      _ = C * (2 : ℝ) ^ m * 1 * (K * (SchwartzMap.seminorm ℂ 0 0 ψ +
            SchwartzMap.seminorm ℂ (m + μ.integrablePower) 0 ψ)) := by ring
      _ ≤ C * (2 : ℝ) ^ m * (1 + |t| ^ m) * (K * (SchwartzMap.seminorm ℂ 0 0 ψ +
            SchwartzMap.seminorm ℂ (m + μ.integrablePower) 0 ψ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1t hC2) hnn
  have hsum_le := add_le_add hterm1 hterm2
  refine hsum_le.trans ?_
  have hfac : 0 ≤ C * (2 : ℝ) ^ m * (1 + |t| ^ m) * K := by positivity
  nlinarith

theorem horizPair_add {m : ℕ} {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_cont : Continuous w) (hw_grow : HasGrowthOfOrder m w)
    (ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (t : ℝ) :
    horizPair w (ψ₁ + ψ₂) t = horizPair w ψ₁ t + horizPair w ψ₂ t := by
  simp only [horizPair, add_apply, mul_add]
  exact integral_add (integrable_w_mul_schwartz hw_cont hw_grow ψ₁ t)
    (integrable_w_mul_schwartz hw_cont hw_grow ψ₂ t)

theorem horizPair_smul (w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (c : ℂ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (t : ℝ) :
    horizPair w (c • ψ) t = c * horizPair w ψ t := by
  simp only [horizPair, smul_apply, smul_eq_mul]
  have hfun : (fun x' ↦ (w (splitVec x' t) : ℂ) * (c * ψ x')) =
      fun x' ↦ c * ((w (splitVec x' t) : ℂ) * ψ x') := by ext x'; ring
  rw [hfun, integral_const_mul]

/-- The horizontal slice pairing as a continuous `ℂ`-linear functional on Schwartz space. -/
noncomputable def horizPairCLM {m : ℕ} {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_cont : Continuous w) (hw_grow : HasGrowthOfOrder m w) (t : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin N), ℂ) →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace (fun ψ ↦ horizPair w ψ t)
    (fun ψ₁ ψ₂ ↦ horizPair_add hw_cont hw_grow ψ₁ ψ₂ t)
    (fun c ψ ↦ by simpa [smul_eq_mul] using horizPair_smul w c ψ t)
    (by
      obtain ⟨B, hB, hbd⟩ := norm_horizPair_le hw_cont hw_grow
      let d := (volume : Measure (EuclideanSpace ℝ (Fin N))).integrablePower
      let S : Finset (ℕ × ℕ) := {(0, 0), (d, 0), (m + d, 0)}
      refine ⟨S, 3 * B * (1 + |t| ^ m), by positivity, fun ψ ↦ ?_⟩
      refine (hbd t ψ).trans ?_
      have h0 : SchwartzMap.seminorm ℂ 0 0 ψ ≤
          S.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin N)) ℂ) ψ :=
        Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ _ ℂ) (i := (0, 0)) (by simp [S])
      have hd : SchwartzMap.seminorm ℂ d 0 ψ ≤
          S.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin N)) ℂ) ψ :=
        Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ _ ℂ) (i := (d, 0)) (by simp [S])
      have hmd : SchwartzMap.seminorm ℂ (m + d) 0 ψ ≤
          S.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin N)) ℂ) ψ :=
        Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ _ ℂ) (i := (m + d, 0))
          (by simp [S])
      have hfac : 0 ≤ B * (1 + |t| ^ m) := by positivity
      nlinarith)

theorem horizPairCLM_apply {m : ℕ} {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_cont : Continuous w) (hw_grow : HasGrowthOfOrder m w) (t : ℝ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    horizPairCLM hw_cont hw_grow t ψ = horizPair w ψ t := by
  unfold horizPairCLM; rfl

private lemma continuous_horizPair {m : ℕ} {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_cont : Continuous w) (hw_grow : HasGrowthOfOrder m w)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    Continuous (horizPair w ψ) := by
  obtain ⟨C, hC, hw⟩ := hw_grow
  rw [continuous_iff_continuousAt]
  intro t₀
  let bound : EuclideanSpace ℝ (Fin N) → ℝ := fun x' ↦
    C * (2 : ℝ) ^ m * (1 + (|t₀| + 1) ^ m) * ‖ψ x'‖ + C * (2 : ℝ) ^ m * (‖x'‖ ^ m * ‖ψ x'‖)
  refine continuousAt_of_dominated
    (bound := bound)
    (Eventually.of_forall fun t ↦
      ((Complex.continuous_ofReal.comp
        (hw_cont.comp (continuous_splitVec.comp (continuous_id.prodMk continuous_const)))).mul
        ψ.continuous).aestronglyMeasurable)
    ?_
    ((ψ.integrable.norm.const_mul _).add ((ψ.integrable_pow_mul volume m).const_mul _))
    (Eventually.of_forall fun x' ↦
      ((Complex.continuous_ofReal.comp
        (hw_cont.comp (continuous_splitVec.comp (continuous_const.prodMk continuous_id)))).mul
        continuous_const).continuousAt)
  filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
  refine Eventually.of_forall fun x' ↦ ?_
  have ht_le : |t| ≤ |t₀| + 1 := by
    have h1 : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    linarith [abs_sub_abs_le_abs_sub t t₀]
  have hpow : |t| ^ m ≤ (|t₀| + 1) ^ m := pow_le_pow_left₀ (abs_nonneg t) ht_le m
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hb := growth_splitVec_bound hC hw x' t
  have hC2 : 0 ≤ C * (2 : ℝ) ^ m := by positivity
  have hstep : |w (splitVec x' t)| ≤ C * (2 : ℝ) ^ m * ((1 + (|t₀| + 1) ^ m) + ‖x'‖ ^ m) :=
    hb.trans (mul_le_mul_of_nonneg_left (by linarith) hC2)
  calc |w (splitVec x' t)| * ‖ψ x'‖
      ≤ C * (2 : ℝ) ^ m * ((1 + (|t₀| + 1) ^ m) + ‖x'‖ ^ m) * ‖ψ x'‖ :=
        mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
    _ = bound x' := by dsimp [bound]; ring

private lemma horizPair_even {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_even : IsVerticallyEven w) (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (t : ℝ) :
    horizPair w ψ (-t) = horizPair w ψ t := by
  simp only [horizPair]
  refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
  dsimp only
  have he : w (splitVec x' (-t)) = w (splitVec x' t) := by
    simpa [reflectVertical_splitVec] using hw_even (splitVec x' t)
  rw [he]

theorem horizPair_re_im {m : ℕ} {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_cont : Continuous w) (hw_grow : HasGrowthOfOrder m w)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (t : ℝ) :
    (horizPair w ψ t).re = horizPairR w (fun x' ↦ (ψ x').re) t ∧
      (horizPair w ψ t).im = horizPairR w (fun x' ↦ (ψ x').im) t := by
  have hint := integrable_w_mul_schwartz hw_cont hw_grow ψ t
  refine ⟨?_, ?_⟩
  · change Complex.reCLM (∫ x', (w (splitVec x' t) : ℂ) * ψ x') = _
    rw [← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
    simp [Complex.reCLM_apply]
  · change Complex.imCLM (∫ x', (w (splitVec x' t) : ℂ) * ψ x') = _
    rw [← Complex.imCLM.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
    simp [Complex.imCLM_apply]

private lemma partialDeriv_prod_horizontal {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {χ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    partialDeriv i.castSucc (fun y ↦ φ (horizontalProj y) * χ (verticalCoord y)) x =
      partialDeriv i φ (horizontalProj x) * χ (verticalCoord x) := by
  let eH : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) ℝ).comp
      splitVecCLE.symm.toContinuousLinearMap
  let eV : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) ℝ).comp
      splitVecCLE.symm.toContinuousLinearMap
  have h1 : HasFDerivAt (fun y ↦ φ (horizontalProj y))
      ((fderiv ℝ φ (horizontalProj x)).comp eH) x :=
    ((hφ.differentiable (by simp) (horizontalProj x)).hasFDerivAt).comp x eH.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ χ (verticalCoord y))
      ((fderiv ℝ χ (verticalCoord x)).comp eV) x :=
    ((hχ.differentiable (by simp) (verticalCoord x)).hasFDerivAt).comp x eV.hasFDerivAt
  rw [partialDeriv_apply, (h1.fun_mul h2).fderiv]
  have heH : eH (EuclideanSpace.single i.castSucc 1) = EuclideanSpace.single i 1 := by
    ext j; simp [eH, horizontalProj_apply]
  have heV : eV (EuclideanSpace.single i.castSucc 1) = 0 := by
    simp [eV, verticalCoord_def, Fin.castSucc_ne_last]
  simp [heH, heV, partialDeriv_apply, mul_comm]

private lemma partialDeriv_prod_vertical_at {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {χ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hφ : DifferentiableAt ℝ φ (horizontalProj x))
    (hχ : DifferentiableAt ℝ χ (verticalCoord x)) :
    partialDeriv (Fin.last N) (fun y ↦ φ (horizontalProj y) * χ (verticalCoord y)) x =
      φ (horizontalProj x) * deriv χ (verticalCoord x) := by
  let eH : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) ℝ).comp
      splitVecCLE.symm.toContinuousLinearMap
  let eV : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) ℝ).comp
      splitVecCLE.symm.toContinuousLinearMap
  have h1 : HasFDerivAt (fun y ↦ φ (horizontalProj y))
      ((fderiv ℝ φ (horizontalProj x)).comp eH) x :=
    hφ.hasFDerivAt.comp x eH.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ χ (verticalCoord y))
      ((fderiv ℝ χ (verticalCoord x)).comp eV) x :=
    hχ.hasFDerivAt.comp x eV.hasFDerivAt
  rw [partialDeriv_apply, (h1.fun_mul h2).fderiv]
  have heH : eH (EuclideanSpace.single (Fin.last N) 1) = 0 := by
    ext j; simp [eH, horizontalProj_apply]
  have heV : eV (EuclideanSpace.single (Fin.last N) 1) = 1 := by
    simp [eV, verticalCoord_def]
  have hχd : fderiv ℝ χ (verticalCoord x) 1 = deriv χ (verticalCoord x) := by
    rw [hχ.hasDerivAt.hasFDerivAt.fderiv]; simp
  simp [heH, heV, hχd]

private lemma partialDeriv_prod_vertical {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {χ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    partialDeriv (Fin.last N) (fun y ↦ φ (horizontalProj y) * χ (verticalCoord y)) x =
      φ (horizontalProj x) * deriv χ (verticalCoord x) :=
  partialDeriv_prod_vertical_at (hφ.differentiable (by simp) _) (hχ.differentiable (by simp) _)

private lemma caffarelliSilvestreOp_prod_eq_ae {a : ℝ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {χ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) (hx : verticalCoord x ≠ 0) :
    caffarelliSilvestreOp a (fun y ↦ φ (horizontalProj y) * χ (verticalCoord y)) x =
      |verticalCoord x| ^ a * (Δ φ (horizontalProj x) * χ (verticalCoord x)) +
        φ (horizontalProj x) * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) (verticalCoord x) := by
  let Φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun y ↦ φ (horizontalProj y) * χ (verticalCoord y)
  have hhoriz : horizontalLaplacian Φ x = Δ φ (horizontalProj x) * χ (verticalCoord x) := by
    rw [horizontalLaplacian_def,
      laplacian_eq_sum_partialDeriv_of_contDiffAt (hφ.contDiffAt.of_le (by simp)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : partialDeriv i.castSucc Φ =
        fun y ↦ partialDeriv i φ (horizontalProj y) * χ (verticalCoord y) :=
      funext (partialDeriv_prod_horizontal hφ hχ i)
    rw [h1]
    exact partialDeriv_prod_horizontal (contDiff_partialDeriv_inf hφ i) hχ i x
  have hvert : weightedVerticalDiv a Φ x =
      φ (horizontalProj x) * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) (verticalCoord x) := by
    have hflux : weightedVerticalFlux a Φ =
        fun y ↦ φ (horizontalProj y) * (|verticalCoord y| ^ a * deriv χ (verticalCoord y)) := by
      ext y
      rw [weightedVerticalFlux_def, partialDeriv_prod_vertical hφ hχ y]
      ring
    rw [weightedVerticalDiv_def, hflux]
    have hg_diff : DifferentiableAt ℝ (fun s : ℝ ↦ |s| ^ a * deriv χ s) (verticalCoord x) := by
      have hpow : DifferentiableAt ℝ (fun s : ℝ ↦ |s| ^ a) (verticalCoord x) := by
        have h1 : HasDerivAt (fun s : ℝ ↦ |s|) (if verticalCoord x < 0 then -1 else 1)
            (verticalCoord x) := by
          rcases lt_or_gt_of_ne hx with hlt | hgt
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
            exact (hasDerivAt_neg (verticalCoord x)).congr_of_eventuallyEq
              (by filter_upwards [Iio_mem_nhds hlt] with s hs; simp [abs_of_neg hs])
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hgt.le))]
            exact (hasDerivAt_id (verticalCoord x)).congr_of_eventuallyEq
              (by filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [abs_of_pos hs])
        exact ((Real.hasDerivAt_rpow_const (p := a) (Or.inl (abs_ne_zero.mpr hx))).comp
          (verticalCoord x) h1).differentiableAt
      have hdχ_diff : DifferentiableAt ℝ (deriv χ) (verticalCoord x) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp (hχ.of_le (by simp))).2.2.differentiable
          (by simp) (verticalCoord x)
      exact hpow.mul hdχ_diff
    exact partialDeriv_prod_vertical_at (hφ.differentiable (by simp) _) hg_diff
  rw [caffarelliSilvestreOp_def, hhoriz, hvert]

private lemma horizPairR_weightedVerticalDiv_eq {a : ℝ} (ha_gt : -1 < a)
    {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hw_cont : Continuous w)
    (hw_harm : IsNeumannDistributionalLaHarmonic a Set.univ w)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_c : HasCompactSupport φ)
    {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_c : HasCompactSupport χ) (hdχ0 : deriv χ 0 = 0) :
    ∫ t, horizPairR w φ t * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t =
      ∫ t, horizPairR w (fun x' ↦ -Δ φ x') t * (|t| ^ a * χ t) := by
  let Φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun x ↦ φ (horizontalProj x) * χ (verticalCoord x)
  have hΦ_test : IsVerticallyNeumannTestFun Set.univ Φ := by
    refine ⟨?_, ?_, subset_univ _, fun x' ↦ ?_⟩
    · exact (hφ_cd.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) ℝ |>.comp
        splitVecCLE.symm.toContinuousLinearMap).contDiff).mul
        (hχ_cd.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) ℝ |>.comp
        splitVecCLE.symm.toContinuousLinearMap).contDiff)
    · have hprod_c : HasCompactSupport (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ φ p.1 * χ p.2) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (hφ_c.isCompact.prod hχ_c.isCompact) fun p hp ↦ ?_
        have hne := Function.mem_support.mp hp
        exact ⟨subset_tsupport _ (left_ne_zero_of_mul hne),
          subset_tsupport _ (right_ne_zero_of_mul hne)⟩
      exact hprod_c.comp_homeomorph splitVecCLE.symm.toHomeomorph
    · rw [partialDeriv_prod_vertical hφ_cd hχ_cd (thinEmbed x'), verticalCoord_thinEmbed, hdχ0,
        mul_zero]
  have hzero : ∫ x, w x * caffarelliSilvestreOp a Φ x = 0 := (hw_harm Φ hΦ_test).2
  have hmp := measurePreserving_splitVec (N := N)
  have hsplit_int : ∫ x, w x * caffarelliSilvestreOp a Φ x =
      ∫ p : EuclideanSpace ℝ (Fin N) × ℝ,
        w (splitVec p.1 p.2) * caffarelliSilvestreOp a Φ (splitVec p.1 p.2)
        ∂(volume.prod volume) :=
    (hmp.integral_comp splitVecCLE.toHomeomorph.measurableEmbedding
      (fun x ↦ w x * caffarelliSilvestreOp a Φ x)).symm
  rw [hsplit_int] at hzero
  have hae_eq : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      w (splitVec p.1 p.2) * caffarelliSilvestreOp a Φ (splitVec p.1 p.2)) =ᵐ[volume.prod volume]
      fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (w (splitVec p.1 p.2) * Δ φ p.1) * (|p.2| ^ a * χ p.2) +
        (w (splitVec p.1 p.2) * φ p.1) * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) p.2 := by
    have hms : MeasurableSet {p : EuclideanSpace ℝ (Fin N) × ℝ | p.2 ≠ 0} :=
      (isClosed_singleton.isOpen_compl.preimage continuous_snd).measurableSet
    have hne : ∀ᵐ p : EuclideanSpace ℝ (Fin N) × ℝ ∂(volume.prod volume), p.2 ≠ 0 := by
      rw [Measure.ae_prod_iff_ae_ae hms]
      exact Eventually.of_forall fun _ ↦ by rw [ae_iff]; simp
    filter_upwards [hne] with p hp
    rw [caffarelliSilvestreOp_prod_eq_ae hφ_cd hχ_cd (splitVec p.1 p.2)
      (by simpa [verticalCoord_splitVec] using hp)]
    simp only [horizontalProj_splitVec, verticalCoord_splitVec]
    ring
  obtain ⟨R, hR⟩ := hχ_c.isCompact.isBounded.subset_closedBall 0
  let Kx := tsupport φ
  let Kt := closedBall (0 : ℝ) (max R 1)
  have hK_comp : IsCompact (Kx ×ˢ Kt) := hφ_c.isCompact.prod (isCompact_closedBall _ _)
  obtain ⟨Mw0, hMw0⟩ := hK_comp.exists_bound_of_continuousOn
    (hw_cont.comp continuous_splitVec).continuousOn
  let Mw : ℝ := max Mw0 0
  have hMw_nn : 0 ≤ Mw := le_max_right _ _
  have hMw : ∀ p ∈ Kx ×ˢ Kt, |w (splitVec p.1 p.2)| ≤ Mw := fun p hp ↦
    (hMw0 p hp).trans (le_max_left _ _)
  have h1_int : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      (w (splitVec p.1 p.2) * Δ φ p.1) * (|p.2| ^ a * χ p.2)) (volume.prod volume) := by
    have hΔφ_eq : Δ φ = fun x' ↦ ∑ i : Fin N, partialDeriv i (partialDeriv i φ) x' :=
      funext fun x' ↦ laplacian_eq_sum_partialDeriv_of_contDiffAt (hφ_cd.contDiffAt.of_le (by simp))
    have hΔφ_c : HasCompactSupport (Δ φ) := by
      have hsum : Δ φ = ∑ i : Fin N, partialDeriv i (partialDeriv i φ) := by
        ext x'; rw [hΔφ_eq, Finset.sum_apply]
      rw [hsum]
      refine HasCompactSupport.finset_sum fun i _ ↦ ?_
      have hsub : Function.support (partialDeriv i (partialDeriv i φ)) ⊆ tsupport φ := by
        intro x' hx'
        by_contra hnot
        have hev : φ =ᶠ[𝓝 x'] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have h1' : partialDeriv i φ =ᶠ[𝓝 x'] 0 := by
          filter_upwards [hev.eventually_nhds] with y hy
          exact partialDeriv_eq_zero_of_eventuallyEq_zero hy i
        exact hx' (partialDeriv_eq_zero_of_eventuallyEq_zero h1' i)
      exact HasCompactSupport.of_support_subset_isCompact hφ_c.isCompact hsub
    have hΔφ_cd : ContDiff ℝ ∞ (Δ φ) := by
      rw [hΔφ_eq]
      exact ContDiff.sum fun i _ ↦ contDiff_partialDeriv_inf (contDiff_partialDeriv_inf hφ_cd i) i
    obtain ⟨M1, hM1⟩ := hΔφ_c.isCompact.exists_bound_of_continuousOn hΔφ_cd.continuous.continuousOn
    have htx : Integrable (fun t : ℝ ↦ |t| ^ a * |χ t|) volume := by
      obtain ⟨Mχ, hMχ⟩ := hχ_c.isCompact.exists_bound_of_continuousOn hχ_cd.continuous.continuousOn
      have hpow_int : IntegrableOn (fun t : ℝ ↦ |t| ^ a) (Icc (-(max R 1)) (max R 1)) volume := by
        have hI : IntervalIntegrable (fun t : ℝ ↦ |t| ^ a) volume (-(max R 1)) (max R 1) :=
          intervalIntegrable_abs_rpow_aux ha_gt
        rwa [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [le_max_right R 1])] at hI
      have hdom : Integrable (Set.indicator (Icc (-(max R 1)) (max R 1))
          (fun t : ℝ ↦ max Mχ 0 * |t| ^ a)) volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr (hpow_int.const_mul _)
      refine hdom.mono'
        (((continuous_abs.measurable.pow_const a).mul
          hχ_cd.continuous.abs.measurable).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) a), abs_abs]
      by_cases ht : t ∈ tsupport χ
      · have htI : t ∈ Icc (-(max R 1)) (max R 1) := by
          have hb := Metric.mem_closedBall.mp (hR ht)
          rw [Real.dist_eq, sub_zero] at hb
          exact ⟨by linarith [neg_abs_le t, le_max_left R 1],
            by linarith [le_abs_self t, le_max_left R 1]⟩
        rw [Set.indicator_of_mem htI]
        have hle := (hMχ t ht).trans (le_max_left Mχ 0)
        rw [Real.norm_eq_abs] at hle
        nlinarith [Real.rpow_nonneg (abs_nonneg t) a]
      · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero, mul_zero]
        exact Set.indicator_nonneg (fun s _ ↦ mul_nonneg (le_max_right _ _)
          (Real.rpow_nonneg (abs_nonneg s) a)) t
    have hprod_dom : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (Set.indicator Kx (fun _ ↦ Mw * max M1 0) p.1) * (|p.2| ^ a * |χ p.2|))
        (volume.prod volume) :=
      ((integrable_indicator_iff hφ_c.isCompact.isClosed.measurableSet).mpr
        (integrableOn_const hφ_c.isCompact.measure_lt_top.ne)).mul_prod htx
    have hmeas1 : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (w (splitVec p.1 p.2) * Δ φ p.1) * (|p.2| ^ a * χ p.2)) (volume.prod volume) := by
      refine (((hw_cont.comp continuous_splitVec).measurable.mul
        (hΔφ_cd.continuous.comp continuous_fst).measurable).mul ?_).aestronglyMeasurable
      exact (((continuous_abs.comp continuous_snd).measurable.pow_const a).mul
        (hχ_cd.continuous.comp continuous_snd).measurable)
    refine hprod_dom.mono' hmeas1 (Eventually.of_forall fun p ↦ ?_)
    by_cases h1 : p.1 ∈ Kx
    · by_cases h2 : p.2 ∈ tsupport χ
      · have h2K : p.2 ∈ Kt :=
          Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp (hR h2)).trans (le_max_left R 1))
        rw [Set.indicator_of_mem h1, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg p.2) a)]
        have hw_le := hMw p ⟨h1, h2K⟩
        have hΔ_le : |Δ φ p.1| ≤ max M1 0 := by
          by_cases hd : p.1 ∈ tsupport (Δ φ)
          · exact (hM1 p.1 hd).trans (le_max_left M1 0)
          · rw [image_eq_zero_of_notMem_tsupport hd, abs_zero]; exact le_max_right _ _
        have hnn : 0 ≤ |p.2| ^ a * |χ p.2| := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) a)
          (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hw_le hΔ_le (abs_nonneg _) hMw_nn) hnn
      · rw [image_eq_zero_of_notMem_tsupport h2, mul_zero, mul_zero, norm_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hMw_nn (le_max_right _ _)) _)
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) a) (abs_nonneg _))
    · have hΔ0 : Δ φ p.1 = 0 := by
        have hev : φ =ᶠ[𝓝 p.1] 0 := notMem_tsupport_iff_eventuallyEq.mp h1
        rw [hΔφ_eq]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h1' : partialDeriv i φ =ᶠ[𝓝 p.1] 0 := by
          filter_upwards [hev.eventually_nhds] with y hy
          exact partialDeriv_eq_zero_of_eventuallyEq_zero hy i
        exact partialDeriv_eq_zero_of_eventuallyEq_zero h1' i
      rw [hΔ0, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hMw_nn (le_max_right _ _)) _)
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) a) (abs_nonneg _))
  have h2_int : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
      (w (splitVec p.1 p.2) * φ p.1) * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) p.2)
      (volume.prod volume) := by
    have hsum_int : Integrable (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (w (splitVec p.1 p.2) * Δ φ p.1) * (|p.2| ^ a * χ p.2) +
        (w (splitVec p.1 p.2) * φ p.1) * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) p.2)
        (volume.prod volume) :=
      ((hmp.integrable_comp_emb (splitVecCLE.toHomeomorph.measurableEmbedding)).mpr
        (hw_harm Φ hΦ_test).1).congr hae_eq
    have hsub_eq : (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
        (w (splitVec p.1 p.2) * φ p.1) * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) p.2) =
        (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦
          ((w (splitVec p.1 p.2) * Δ φ p.1) * (|p.2| ^ a * χ p.2) +
            (w (splitVec p.1 p.2) * φ p.1) * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) p.2) -
          (w (splitVec p.1 p.2) * Δ φ p.1) * (|p.2| ^ a * χ p.2)) := by
      ext p; ring
    rw [hsub_eq]
    exact hsum_int.sub h1_int
  rw [integral_congr_ae hae_eq, integral_add h1_int h2_int] at hzero
  rw [integral_prod_symm _ h1_int, integral_prod_symm _ h2_int] at hzero
  have hF1 : (∫ t, ∫ x', (w (splitVec x' t) * Δ φ x') * (|t| ^ a * χ t)) =
      -(∫ t, horizPairR w (fun x' ↦ -Δ φ x') t * (|t| ^ a * χ t)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [integral_mul_const]
    simp only [horizPairR, mul_neg, integral_neg, neg_mul, neg_neg]
  have hF2 : (∫ t, ∫ x', (w (splitVec x' t) * φ x') *
        deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t) =
      ∫ t, horizPairR w φ t * deriv (fun s : ℝ ↦ |s| ^ a * deriv χ s) t := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [integral_mul_const]; rfl
  rw [hF1, hF2] at hzero
  linarith

private lemma horizPair_weightedVerticalDiv_eq {m : ℕ} {a : ℝ} (ha_gt : -1 < a) (ha_lt : a < 1)
    {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hw_cont : Continuous w)
    (hw_even : IsVerticallyEven w) (hw_grow : HasGrowthOfOrder m w)
    (hw_harm : IsNeumannDistributionalLaHarmonic a Set.univ w)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (t : ℝ) :
    horizPair w ψ t = horizPair w ψ 0 + weightedIterIntC a (horizPair w (-Δ ψ)) t := by
  have hcompact : ∀ η : 𝓢(EuclideanSpace ℝ (Fin N), ℂ), HasCompactSupport (η : _ → ℂ) →
      horizPair w η t = horizPair w η 0 + weightedIterIntC a (horizPair w (-Δ η)) t := by
    intro η hη_c
    have hre_cd : ContDiff ℝ ∞ (fun x' ↦ (η x').re) := Complex.reCLM.contDiff.comp (η.smooth ⊤)
    have him_cd : ContDiff ℝ ∞ (fun x' ↦ (η x').im) := Complex.imCLM.contDiff.comp (η.smooth ⊤)
    have hre_c : HasCompactSupport (fun x' ↦ (η x').re) := hη_c.comp_left Complex.zero_re
    have him_c : HasCompactSupport (fun x' ↦ (η x').im) := hη_c.comp_left Complex.zero_im
    have hΔre : ∀ x', ((-Δ η) x').re = -Δ (fun y ↦ (η y).re) x' := by
      intro x'
      have h1 : (Δ η x').re = Δ (fun y ↦ (η y).re) x' := by
        rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin N) ℝ),
          laplacian_eq_sum_partialDeriv_of_contDiffAt (hre_cd.contDiffAt.of_le (by simp))]
        simp only [sum_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hstep : ∀ (f : EuclideanSpace ℝ (Fin N) → ℂ) (hf : ContDiff ℝ ∞ f)
            (v : EuclideanSpace ℝ (Fin N)),
            (lineDeriv ℝ f x' v).re = lineDeriv ℝ (fun y ↦ (f y).re) x' v := fun f hf v ↦ by
          have hf1 : DifferentiableAt ℝ f x' := hf.differentiable (by simp) x'
          have hf2 : DifferentiableAt ℝ (fun y ↦ (f y).re) x' :=
            (Complex.reCLM.contDiff.comp hf).differentiable (by simp) x'
          rw [hf1.lineDeriv_eq_fderiv, hf2.lineDeriv_eq_fderiv]
          have hfd : HasFDerivAt (fun y ↦ (f y).re)
              (Complex.reCLM.comp (fderiv ℝ f x')) x' :=
            Complex.reCLM.hasFDerivAt.comp x' hf1.hasFDerivAt
          rw [hfd.fderiv]; rfl
        have hbv : (EuclideanSpace.basisFun (Fin N) ℝ) i = EuclideanSpace.single i (1 : ℝ) := by
          ext j; simp [EuclideanSpace.basisFun_apply]
        rw [hbv, SchwartzMap.lineDerivOp_apply,
          hstep _ ((∂_{EuclideanSpace.single i (1 : ℝ)} η).smooth ⊤)]
        have hfn : (fun y ↦ ((∂_{EuclideanSpace.single i (1 : ℝ)} η) y).re) =
            partialDeriv i (fun y ↦ (η y).re) := by
          ext y
          rw [SchwartzMap.lineDerivOp_apply]
          have h1' : DifferentiableAt ℝ (η : _ → ℂ) y := (η.smooth ⊤).differentiable (by simp) y
          rw [h1'.lineDeriv_eq_fderiv, partialDeriv_apply]
          have hfd : HasFDerivAt (fun z ↦ (η z).re)
              (Complex.reCLM.comp (fderiv ℝ (η : _ → ℂ) y)) y :=
            Complex.reCLM.hasFDerivAt.comp y h1'.hasFDerivAt
          rw [hfd.fderiv]; rfl
        rw [hfn,
          ((contDiff_partialDeriv_inf hre_cd i).differentiable (by simp) x').lineDeriv_eq_fderiv,
          partialDeriv_apply]
      simpa using congrArg Neg.neg h1
    have hΔim : ∀ x', ((-Δ η) x').im = -Δ (fun y ↦ (η y).im) x' := by
      intro x'
      have h1 : (Δ η x').im = Δ (fun y ↦ (η y).im) x' := by
        rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin N) ℝ),
          laplacian_eq_sum_partialDeriv_of_contDiffAt (him_cd.contDiffAt.of_le (by simp))]
        simp only [sum_apply, Complex.im_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hstep : ∀ (f : EuclideanSpace ℝ (Fin N) → ℂ) (hf : ContDiff ℝ ∞ f)
            (v : EuclideanSpace ℝ (Fin N)),
            (lineDeriv ℝ f x' v).im = lineDeriv ℝ (fun y ↦ (f y).im) x' v := fun f hf v ↦ by
          have hf1 : DifferentiableAt ℝ f x' := hf.differentiable (by simp) x'
          have hf2 : DifferentiableAt ℝ (fun y ↦ (f y).im) x' :=
            (Complex.imCLM.contDiff.comp hf).differentiable (by simp) x'
          rw [hf1.lineDeriv_eq_fderiv, hf2.lineDeriv_eq_fderiv]
          have hfd : HasFDerivAt (fun y ↦ (f y).im)
              (Complex.imCLM.comp (fderiv ℝ f x')) x' :=
            Complex.imCLM.hasFDerivAt.comp x' hf1.hasFDerivAt
          rw [hfd.fderiv]; rfl
        have hbv : (EuclideanSpace.basisFun (Fin N) ℝ) i = EuclideanSpace.single i (1 : ℝ) := by
          ext j; simp [EuclideanSpace.basisFun_apply]
        rw [hbv, SchwartzMap.lineDerivOp_apply,
          hstep _ ((∂_{EuclideanSpace.single i (1 : ℝ)} η).smooth ⊤)]
        have hfn : (fun y ↦ ((∂_{EuclideanSpace.single i (1 : ℝ)} η) y).im) =
            partialDeriv i (fun y ↦ (η y).im) := by
          ext y
          rw [SchwartzMap.lineDerivOp_apply]
          have h1' : DifferentiableAt ℝ (η : _ → ℂ) y := (η.smooth ⊤).differentiable (by simp) y
          rw [h1'.lineDeriv_eq_fderiv, partialDeriv_apply]
          have hfd : HasFDerivAt (fun z ↦ (η z).im)
              (Complex.imCLM.comp (fderiv ℝ (η : _ → ℂ) y)) y :=
            Complex.imCLM.hasFDerivAt.comp y h1'.hasFDerivAt
          rw [hfd.fderiv]; rfl
        rw [hfn,
          ((contDiff_partialDeriv_inf him_cd i).differentiable (by simp) x').lineDeriv_eq_fderiv,
          partialDeriv_apply]
      simpa using congrArg Neg.neg h1
    have hre_ode := eq_add_weightedIterInt_of_integral_weightedVerticalDiv ha_gt ha_lt
      (f := fun s ↦ (horizPair w (-Δ η) s).re)
      (g := fun s ↦ (horizPair w η s).re)
      (Complex.continuous_re.comp (continuous_horizPair hw_cont hw_grow (-Δ η)))
      (fun s ↦ by rw [horizPair_even hw_even])
      (Complex.continuous_re.comp (continuous_horizPair hw_cont hw_grow η))
      (fun s ↦ by rw [horizPair_even hw_even])
      (fun χ hχ_cd hχ_c hdχ0 ↦ by
        have h1 : ∀ s, (horizPair w η s).re = horizPairR w (fun x' ↦ (η x').re) s :=
          fun s ↦ (horizPair_re_im hw_cont hw_grow η s).1
        have h2 : ∀ s, (horizPair w (-Δ η) s).re =
            horizPairR w (fun x' ↦ -Δ (fun y ↦ (η y).re) x') s :=
          fun s ↦ by rw [(horizPair_re_im hw_cont hw_grow (-Δ η) s).1]; simp_rw [hΔre]
        simp_rw [h1, h2]
        exact horizPairR_weightedVerticalDiv_eq ha_gt hw_cont hw_harm hre_cd hre_c hχ_cd hχ_c hdχ0)
      t
    have him_ode := eq_add_weightedIterInt_of_integral_weightedVerticalDiv ha_gt ha_lt
      (f := fun s ↦ (horizPair w (-Δ η) s).im)
      (g := fun s ↦ (horizPair w η s).im)
      (Complex.continuous_im.comp (continuous_horizPair hw_cont hw_grow (-Δ η)))
      (fun s ↦ by rw [horizPair_even hw_even])
      (Complex.continuous_im.comp (continuous_horizPair hw_cont hw_grow η))
      (fun s ↦ by rw [horizPair_even hw_even])
      (fun χ hχ_cd hχ_c hdχ0 ↦ by
        have h1 : ∀ s, (horizPair w η s).im = horizPairR w (fun x' ↦ (η x').im) s :=
          fun s ↦ (horizPair_re_im hw_cont hw_grow η s).2
        have h2 : ∀ s, (horizPair w (-Δ η) s).im =
            horizPairR w (fun x' ↦ -Δ (fun y ↦ (η y).im) x') s :=
          fun s ↦ by rw [(horizPair_re_im hw_cont hw_grow (-Δ η) s).2]; simp_rw [hΔim]
        simp_rw [h1, h2]
        exact horizPairR_weightedVerticalDiv_eq ha_gt hw_cont hw_harm him_cd him_c hχ_cd hχ_c hdχ0)
      t
    apply Complex.ext
    · simpa [weightedIterIntC] using hre_ode
    · simpa [weightedIterIntC] using him_ode
  let LHS : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) → ℂ := fun φ ↦ horizPair w φ t
  let RHS : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) → ℂ :=
    fun φ ↦ horizPair w φ 0 + weightedIterIntC a (horizPair w (-Δ φ)) t
  have hLHS_cont : Continuous LHS := (horizPairCLM hw_cont hw_grow t).continuous
  have hRHS_cont : Continuous RHS := by
    have h0 : Continuous (fun φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) ↦ horizPair w φ 0) :=
      (horizPairCLM hw_cont hw_grow 0).continuous
    have hI : Continuous (fun φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) ↦
        weightedIterIntC a (horizPair w (-Δ φ)) t) := by
      have hΔ_cont : Continuous (fun φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) ↦ -Δ φ) := by
        have hfn : (fun φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) ↦ -Δ φ) =
            fun φ ↦ (2 * Real.pi) ^ 2 •
              SchwartzMap.fourierMultiplierCLM ℂ
                (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2) φ := by
          ext φ x
          rw [neg_apply, SchwartzMap.laplacian_eq_fourierMultiplierCLM]
          simp
        rw [hfn]
        exact ((SchwartzMap.fourierMultiplierCLM ℂ
            (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2)).continuous).const_smul
          ((2 * Real.pi) ^ 2 : ℝ)
      have hW_cont : Continuous (fun φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) ↦
          weightedIterIntC a (horizPair w φ) t) := by
        let L : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) →L[ℂ] ℂ :=
          SchwartzMap.mkCLMtoNormedSpace (fun φ ↦ weightedIterIntC a (horizPair w φ) t)
            (fun φ₁ φ₂ ↦ by
              apply Complex.ext
              · simp only [weightedIterIntC, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im,
                  ofReal_im, mul_zero, sub_self, add_zero]
                have hadd : (fun s ↦ (horizPair w (φ₁ + φ₂) s).re) =
                    fun s ↦ (horizPair w φ₁ s).re + (horizPair w φ₂ s).re := by
                  ext s; rw [horizPair_add hw_cont hw_grow]; simp
                rw [hadd]
                exact weightedIterInt_add ha_gt
                  (Complex.continuous_re.comp (continuous_horizPair hw_cont hw_grow φ₁))
                  (Complex.continuous_re.comp (continuous_horizPair hw_cont hw_grow φ₂)) t
              · simp only [weightedIterIntC, add_im, ofReal_im, mul_im, I_re, zero_mul, I_im,
                  ofReal_re, one_mul, zero_add]
                have hadd : (fun s ↦ (horizPair w (φ₁ + φ₂) s).im) =
                    fun s ↦ (horizPair w φ₁ s).im + (horizPair w φ₂ s).im := by
                  ext s; rw [horizPair_add hw_cont hw_grow]; simp
                rw [hadd]
                exact weightedIterInt_add ha_gt
                  (Complex.continuous_im.comp (continuous_horizPair hw_cont hw_grow φ₁))
                  (Complex.continuous_im.comp (continuous_horizPair hw_cont hw_grow φ₂)) t)
            (fun c φ ↦ by
              have hsm : ∀ s, horizPair w (c • φ) s = c * horizPair w φ s := horizPair_smul w c φ
              have hre : (fun s ↦ (horizPair w (c • φ) s).re) =
                  fun s ↦ c.re * (horizPair w φ s).re + (-c.im) * (horizPair w φ s).im := by
                ext s; rw [hsm s, mul_re]; ring
              have him : (fun s ↦ (horizPair w (c • φ) s).im) =
                  fun s ↦ c.re * (horizPair w φ s).im + c.im * (horizPair w φ s).re := by
                ext s; rw [hsm s, mul_im]
              have hφ_re : Continuous (fun s ↦ (horizPair w φ s).re) :=
                Complex.continuous_re.comp (continuous_horizPair hw_cont hw_grow φ)
              have hφ_im : Continuous (fun s ↦ (horizPair w φ s).im) :=
                Complex.continuous_im.comp (continuous_horizPair hw_cont hw_grow φ)
              apply Complex.ext
              · simp only [weightedIterIntC, smul_eq_mul, RingHom.id_apply, mul_re, add_re,
                  ofReal_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, add_zero, add_im,
                  mul_im, one_mul, zero_add]
                rw [hre, weightedIterInt_add ha_gt
                  (f := fun s ↦ c.re * (horizPair w φ s).re)
                  (g := fun s ↦ (-c.im) * (horizPair w φ s).im)
                  (continuous_const.mul hφ_re) (continuous_const.mul hφ_im),
                  weightedIterInt_const_mul, weightedIterInt_const_mul]
                ring
              · simp only [weightedIterIntC, smul_eq_mul, RingHom.id_apply, mul_im, add_re,
                  ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, add_zero,
                  add_im, one_mul, zero_add]
                rw [him, weightedIterInt_add ha_gt
                  (f := fun s ↦ c.re * (horizPair w φ s).im)
                  (g := fun s ↦ c.im * (horizPair w φ s).re)
                  (continuous_const.mul hφ_im) (continuous_const.mul hφ_re),
                  weightedIterInt_const_mul, weightedIterInt_const_mul])
            (by
              obtain ⟨B, hB, hbd⟩ := norm_horizPair_le hw_cont hw_grow
              let d := (volume : Measure (EuclideanSpace ℝ (Fin N))).integrablePower
              let S : Finset (ℕ × ℕ) := {(0, 0), (d, 0), (m + d, 0)}
              refine ⟨S, 6 * B * (1 + |t| ^ m) * (besselSeriesCoeff a 1 * t ^ 2),
                by have := (besselSeriesCoeff_pos ha_gt 1).le; positivity, fun φ ↦ ?_⟩
              let M : ℝ := 3 * B * (1 + |t| ^ m) *
                S.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin N)) ℂ) φ
              have hM_bd : ∀ s : ℝ, |s| ≤ |t| → ‖horizPair w φ s‖ ≤ M := by
                intro s hs
                have h0 : SchwartzMap.seminorm ℂ 0 0 φ ≤
                    S.sup (schwartzSeminormFamily ℂ _ ℂ) φ :=
                  Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ _ ℂ) (i := (0, 0))
                    (by simp [S])
                have hd : SchwartzMap.seminorm ℂ d 0 φ ≤
                    S.sup (schwartzSeminormFamily ℂ _ ℂ) φ :=
                  Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ _ ℂ) (i := (d, 0))
                    (by simp [S])
                have hmd : SchwartzMap.seminorm ℂ (m + d) 0 φ ≤
                    S.sup (schwartzSeminormFamily ℂ _ ℂ) φ :=
                  Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ _ ℂ)
                    (i := (m + d, 0)) (by simp [S])
                have hpow : |s| ^ m ≤ |t| ^ m := pow_le_pow_left₀ (abs_nonneg s) hs m
                refine (hbd s φ).trans ?_
                have hnn : 0 ≤ SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ d 0 φ +
                    SchwartzMap.seminorm ℂ (m + d) 0 φ := by
                  have := apply_nonneg (SchwartzMap.seminorm ℂ 0 0) φ
                  have := apply_nonneg (SchwartzMap.seminorm ℂ d 0) φ
                  have := apply_nonneg (SchwartzMap.seminorm ℂ (m + d) 0) φ
                  linarith
                have h1 : B * (1 + |s| ^ m) ≤ B * (1 + |t| ^ m) :=
                  mul_le_mul_of_nonneg_left (by linarith) hB
                have h2 : B * (1 + |t| ^ m) * (SchwartzMap.seminorm ℂ 0 0 φ +
                    SchwartzMap.seminorm ℂ d 0 φ + SchwartzMap.seminorm ℂ (m + d) 0 φ) ≤ M := by
                  dsimp [M]; nlinarith [mul_nonneg hB (by positivity : 0 ≤ 1 + |t| ^ m)]
                exact (mul_le_mul_of_nonneg_right h1 hnn).trans h2
              have hre_le := abs_weightedIterInt_iterate_le ha_gt (M := M) 1 t
                (f := fun s ↦ (horizPair w φ s).re) fun s hs ↦
                  (Complex.abs_re_le_norm _).trans (hM_bd s hs)
              have him_le := abs_weightedIterInt_iterate_le ha_gt (M := M) 1 t
                (f := fun s ↦ (horizPair w φ s).im) fun s hs ↦
                  (Complex.abs_im_le_norm _).trans (hM_bd s hs)
              simp only [Function.iterate_one, mul_one] at hre_le him_le
              have htri : ‖weightedIterIntC a (horizPair w φ) t‖ ≤
                  |weightedIterInt a (fun s ↦ (horizPair w φ s).re) t| +
                  |weightedIterInt a (fun s ↦ (horizPair w φ s).im) t| := by
                dsimp [weightedIterIntC]
                refine (norm_add_le _ _).trans ?_
                simp [Complex.norm_real, Real.norm_eq_abs]
              refine htri.trans ?_
              have hsum : M * besselSeriesCoeff a 1 * t ^ 2 + M * besselSeriesCoeff a 1 * t ^ 2 =
                  6 * B * (1 + |t| ^ m) * (besselSeriesCoeff a 1 * t ^ 2) *
                    S.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin N)) ℂ) φ := by
                dsimp [M]; ring
              linarith)
        exact L.continuous
      exact hW_cont.comp hΔ_cont
    exact h0.add hI
  exact congrFun (hLHS_cont.ext_on SchwartzMap.dense_hasCompactSupport hRHS_cont hcompact) ψ

private lemma weightedIterIntC_add {a : ℝ} (ha : -1 < a) {f g : ℝ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (t : ℝ) :
    weightedIterIntC a (fun s ↦ f s + g s) t =
      weightedIterIntC a f t + weightedIterIntC a g t := by
  apply Complex.ext
  · simp only [weightedIterIntC, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
      mul_zero, sub_self, add_zero]
    exact weightedIterInt_add ha (Complex.continuous_re.comp hf) (Complex.continuous_re.comp hg) t
  · simp only [weightedIterIntC, add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re,
      one_mul, zero_add]
    exact weightedIterInt_add ha (Complex.continuous_im.comp hf) (Complex.continuous_im.comp hg) t

private lemma weightedIterIntC_mul_const_complex (a : ℝ) (c : ℂ) {f : ℝ → ℝ} (t : ℝ) :
    weightedIterIntC a (fun s ↦ (f s : ℂ) * c) t = (weightedIterInt a f t : ℂ) * c := by
  apply Complex.ext
  · simp only [weightedIterIntC, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, I_re,
      I_im, mul_zero, sub_self, add_zero]
    have hfun : (fun s ↦ f s * c.re) = fun s ↦ c.re * f s := by ext s; ring
    rw [hfun, weightedIterInt_const_mul]; ring
  · simp only [weightedIterIntC, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, add_im, I_re,
      I_im, one_mul, zero_add]
    have hfun : (fun s ↦ f s * c.im) = fun s ↦ c.im * f s := by ext s; ring
    rw [hfun, weightedIterInt_const_mul]; ring

private lemma continuous_weightedIterIntC {a : ℝ} (ha : -1 < a) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (weightedIterIntC a f) :=
  (Complex.continuous_ofReal.comp
    (continuous_weightedIterInt ha (Complex.continuous_re.comp hf))).add
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_weightedIterInt ha (Complex.continuous_im.comp hf))))

private lemma weightedIterIntC_iterate_re_im (a : ℝ) (n : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    ((weightedIterIntC a)^[n] f t).re = (weightedIterInt a)^[n] (fun s ↦ (f s).re) t ∧
      ((weightedIterIntC a)^[n] f t).im = (weightedIterInt a)^[n] (fun s ↦ (f s).im) t := by
  induction n generalizing f with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 := ih (weightedIterIntC a f)
    have hre : (fun s ↦ (weightedIterIntC a f s).re) =
        weightedIterInt a (fun s ↦ (f s).re) := by ext s; simp [weightedIterIntC]
    have him : (fun s ↦ (weightedIterIntC a f s).im) =
        weightedIterInt a (fun s ↦ (f s).im) := by ext s; simp [weightedIterIntC]
    rwa [hre, him] at h1

private lemma weightedIterIntC_iterate_add {a : ℝ} (ha : -1 < a) (n : ℕ) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    (weightedIterIntC a)^[n] (fun s ↦ f s + g s) =
      fun s ↦ (weightedIterIntC a)^[n] f s + (weightedIterIntC a)^[n] g s := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : weightedIterIntC a (fun s ↦ f s + g s) =
        fun s ↦ weightedIterIntC a f s + weightedIterIntC a g s :=
      funext (weightedIterIntC_add ha hf hg)
    rw [h1]
    exact ih (continuous_weightedIterIntC ha hf) (continuous_weightedIterIntC ha hg)

private lemma weightedIterIntC_iterate_const {a : ℝ} (ha : -1 < a) (n : ℕ) (c : ℂ) (t : ℝ) :
    (weightedIterIntC a)^[n] (fun _ ↦ c) t =
      ((besselSeriesCoeff a n * t ^ (2 * n) : ℝ) : ℂ) * c := by
  have hgen : ∀ k : ℕ, (weightedIterIntC a)^[k] (fun _ ↦ c) =
      fun s ↦ ((besselSeriesCoeff a k * s ^ (2 * k) : ℝ) : ℂ) * c := by
    intro k
    induction k with
    | zero =>
      ext s; simp [besselSeriesCoeff_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext s
      rw [weightedIterIntC_mul_const_complex a c s, weightedIterInt_const_mul,
        weightedIterInt_pow_even ha k s, besselSeriesCoeff_succ]
      congr 1; push_cast; ring
  exact congrFun (hgen n) t

private lemma horizPair_iterate_eq {m : ℕ} {a : ℝ} (ha_gt : -1 < a) (ha_lt : a < 1)
    {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hw_cont : Continuous w)
    (hw_even : IsVerticallyEven w) (hw_grow : HasGrowthOfOrder m w)
    (hw_harm : IsNeumannDistributionalLaHarmonic a Set.univ w)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (n : ℕ) (t : ℝ) :
    horizPair w ψ t =
      (∑ k ∈ Finset.range n,
        ((besselSeriesCoeff a k * t ^ (2 * k) : ℝ) : ℂ) *
          horizPair w ((fun φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) ↦ -Δ φ)^[k] ψ) 0) +
      (weightedIterIntC a)^[n]
        (horizPair w ((fun φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) ↦ -Δ φ)^[n] ψ)) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    let ψn := (fun φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) ↦ -Δ φ)^[n] ψ
    have hstep : horizPair w ψn = fun s ↦
        horizPair w ψn 0 + weightedIterIntC a (horizPair w (-Δ ψn)) s :=
      funext (horizPair_weightedVerticalDiv_eq ha_gt ha_lt hw_cont hw_even hw_grow hw_harm ψn)
    have hnext : (fun φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) ↦ -Δ φ)^[n + 1] ψ = -Δ ψn := by
      rw [Function.iterate_succ_apply']
    rw [hnext]
    conv_lhs => rw [hstep]
    rw [weightedIterIntC_iterate_add ha_gt n continuous_const
      (continuous_weightedIterIntC ha_gt (continuous_horizPair hw_cont hw_grow (-Δ ψn)))]
    dsimp only
    rw [weightedIterIntC_iterate_const ha_gt n (horizPair w ψn 0) t,
      ← Function.iterate_succ_apply]

end HorizontalSchwartz

/-! ### 2. Compact-Support Multipliers and the Frequency-Space Bessel Identity -/

section FrequencyBessel

/-- Multiply a compactly supported Schwartz function `η` by an arbitrary `C^∞` real function `g`
(not necessarily of temperate growth). -/
noncomputable def mulCompact (g : EuclideanSpace ℝ (Fin N) → ℝ) (hg : ContDiff ℝ ∞ g)
    (η : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (hη : HasCompactSupport (η : _ → ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact hη.isCompact fun x hx ↦ by
    refine subset_tsupport _ ?_
    intro h0; apply hx; simp [h0]).toSchwartzMap (hg.smul (η.smooth ⊤))

@[simp]
theorem mulCompact_apply (g : EuclideanSpace ℝ (Fin N) → ℝ) (hg : ContDiff ℝ ∞ g)
    (η : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (hη : HasCompactSupport (η : _ → ℂ))
    (ξ : EuclideanSpace ℝ (Fin N)) :
    mulCompact g hg η hη ξ = g ξ • η ξ := by
  unfold mulCompact; rfl

theorem hasCompactSupport_mulCompact (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (hg : ContDiff ℝ ∞ g) (η : 𝓢(EuclideanSpace ℝ (Fin N), ℂ))
    (hη : HasCompactSupport (η : _ → ℂ)) :
    HasCompactSupport (mulCompact g hg η hη : _ → ℂ) :=
  HasCompactSupport.of_support_subset_isCompact hη.isCompact fun x hx ↦ by
    refine subset_tsupport _ ?_
    intro h0; apply hx; simp [mulCompact_apply, h0]

private lemma mulCompact_eq_smulLeftCLM {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg_temp : g.HasTemperateGrowth)
    (η : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (hη : HasCompactSupport (η : _ → ℂ)) :
    mulCompact g hg η hη = SchwartzMap.smulLeftCLM ℂ g η := by
  ext ξ
  simp [mulCompact_apply, SchwartzMap.smulLeftCLM_apply_apply hg_temp]

/-- Schwartz seminorm bound for `mulCompact g hg η hη` given derivative bounds on `tsupport η`. -/
theorem seminorm_mulCompact_le {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : ContDiff ℝ ∞ g)
    {η : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)} (hη : HasCompactSupport (η : _ → ℂ))
    (k q : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hg_bd : ∀ i ≤ q, ∀ ξ ∈ tsupport (η : _ → ℂ), ‖iteratedFDeriv ℝ i g ξ‖ ≤ M) :
    SchwartzMap.seminorm ℂ k q (mulCompact g hg η hη) ≤
      M * ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * SchwartzMap.seminorm ℂ k (q - i) η := by
  refine SchwartzMap.seminorm_le_bound ℂ k q _ (mul_nonneg hM (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))) fun ξ ↦ ?_
  by_cases hξ : ξ ∈ tsupport (η : _ → ℂ)
  · have hfd := norm_iteratedFDeriv_smul_le hg (η.smooth ⊤) ξ (n := q) (mod_cast le_top)
    calc ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ q (mulCompact g hg η hη) ξ‖
        ≤ ‖ξ‖ ^ k * ∑ i ∈ Finset.range (q + 1),
            (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i g ξ‖ *
              ‖iteratedFDeriv ℝ (q - i) η ξ‖ :=
          mul_le_mul_of_nonneg_left hfd (pow_nonneg (norm_nonneg ξ) k)
      _ = ∑ i ∈ Finset.range (q + 1),
            (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i g ξ‖ *
              (‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (q - i) η ξ‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i ∈ Finset.range (q + 1),
            (q.choose i : ℝ) * M * SchwartzMap.seminorm ℂ k (q - i) η := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_le : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 : ‖iteratedFDeriv ℝ i g ξ‖ ≤ M := hg_bd i hi_le ξ hξ
          have h2 : ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (q - i) η ξ‖ ≤
              SchwartzMap.seminorm ℂ k (q - i) η := SchwartzMap.le_seminorm ℂ k (q - i) η ξ
          have h3 : (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i g ξ‖ ≤ (q.choose i : ℝ) * M :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          exact mul_le_mul h3 h2 (by positivity) (mul_nonneg (Nat.cast_nonneg _) hM)
      _ = M * ∑ i ∈ Finset.range (q + 1),
            (q.choose i : ℝ) * SchwartzMap.seminorm ℂ k (q - i) η := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  · have hev : (mulCompact g hg η hη : _ → ℂ) =ᶠ[𝓝 ξ] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hξ] with y hy
      simp [mulCompact_apply, hy]
    have h0 : iteratedFDeriv ℝ q (mulCompact g hg η hη) ξ = 0 := by
      rw [(hev.iteratedFDeriv ℝ q).eq_of_nhds]; simp
    rw [h0, norm_zero, mul_zero]
    exact mul_nonneg hM (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))

private lemma negLaplacian_fourierInv (η : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    -Δ (𝓕⁻ η) = 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (@freqSq N) η) := by
  have h1 : Δ (𝓕⁻ η) = -(2 * Real.pi) ^ 2 •
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin N) ↦ ‖ξ‖ ^ 2) (𝓕⁻ η) :=
    SchwartzMap.laplacian_eq_fourierMultiplierCLM (𝓕⁻ η)
  rw [h1, neg_smul, neg_neg, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, ← FourierTransform.fourierInv_smul]
  congr 1
  ext ξ
  have hnorm_temp : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hnorm_temp,
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_freqSq, freqSq,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private lemma negLaplacian_iterate_fourierInv (k : ℕ) (η : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) :
    (fun φ : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) ↦ -Δ φ)^[k] (𝓕⁻ η) =
      𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin N) ↦ freqSq ξ ^ k) η) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero]
    congr 1; ext ξ
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, negLaplacian_fourierInv]
    congr 1; ext ξ
    have hfk : (fun x : EuclideanSpace ℝ (Fin N) ↦ freqSq x ^ k).HasTemperateGrowth :=
      hasTemperateGrowth_freqSq.pow k
    have hfk1 : (fun x : EuclideanSpace ℝ (Fin N) ↦ freqSq x ^ (k + 1)).HasTemperateGrowth :=
      hasTemperateGrowth_freqSq.pow (k + 1)
    rw [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_freqSq,
      SchwartzMap.smulLeftCLM_apply_apply hfk, SchwartzMap.smulLeftCLM_apply_apply hfk1]
    simp only [Complex.real_smul, pow_succ]
    push_cast; ring

private lemma iteratedFDeriv_freqSq_pow_le {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (q_max : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n i, i ≤ q_max → ∀ ξ ∈ K,
      ‖iteratedFDeriv ℝ i (fun x : EuclideanSpace ℝ (Fin N) ↦ freqSq x ^ n) ξ‖ ≤ A ^ n := by
  have hbd_each : ∀ i ≤ q_max, ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ ∈ K,
      ‖iteratedFDeriv ℝ i (@freqSq N) ξ‖ ≤ M := fun i _ ↦ by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      ((contDiff_freqSq (N := N)).continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun ξ hξ ↦ (hM ξ hξ).trans (le_max_left _ _)⟩
  choose M _ hM using fun i : Fin (q_max + 1) ↦ hbd_each i.1 (Nat.lt_succ_iff.mp i.2)
  let M₀ : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (q_max + 1) ↦ M i)
  have hM₀_ge : 1 ≤ M₀ := le_max_left _ _
  have hM₀_bd : ∀ i ≤ q_max, ∀ ξ ∈ K, ‖iteratedFDeriv ℝ i (@freqSq N) ξ‖ ≤ M₀ := fun i hi ξ hξ ↦
    (hM ⟨i, Nat.lt_succ_of_le hi⟩ ξ hξ).trans
      ((Finset.le_sup' (fun j : Fin (q_max + 1) ↦ M j) (Finset.mem_univ _)).trans
        (le_max_right _ _))
  let A : ℝ := (2 : ℝ) ^ q_max * M₀
  have hA_ge : 1 ≤ A := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ q_max := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨A, hA_ge, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro i _ ξ _
    simp only [pow_zero]
    rcases i with _ | i
    · simp
    · simp [iteratedFDeriv_succ_const]
  | succ n ih =>
    intro i hi ξ hξ
    have hfun : (fun x : EuclideanSpace ℝ (Fin N) ↦ freqSq x ^ (n + 1)) =
        fun x ↦ freqSq x * freqSq x ^ n := by ext x; rw [pow_succ']
    rw [hfun]
    have hmul := norm_iteratedFDeriv_mul_le (contDiff_freqSq (N := N))
      ((contDiff_freqSq (N := N)).pow n) ξ (n := i) (mod_cast le_top)
    refine hmul.trans ?_
    have hsum_le : ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (@freqSq N) ξ‖ *
          ‖iteratedFDeriv ℝ (i - j) (fun x ↦ freqSq x ^ n) ξ‖ ≤
        ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M₀ * A ^ n := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : ‖iteratedFDeriv ℝ j (@freqSq N) ξ‖ ≤ M₀ := hM₀_bd j (hj_le.trans hi) ξ hξ
      have h2 : ‖iteratedFDeriv ℝ (i - j) (fun x ↦ freqSq x ^ n) ξ‖ ≤ A ^ n :=
        ih (i - j) ((Nat.sub_le i j).trans hi) ξ hξ
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    refine hsum_le.trans ?_
    have hbin : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M₀ * A ^ n) =
        (2 : ℝ) ^ i * M₀ * A ^ n := by
      have h1 : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) = (2 : ℝ) ^ i := by
        exact_mod_cast Nat.sum_range_choose i
      calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M₀ * A ^ n
          = (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) * (M₀ * A ^ n) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (2 : ℝ) ^ i * M₀ * A ^ n := by rw [h1]; ring
    rw [hbin, pow_succ']
    have h2le : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ q_max := pow_le_pow_right₀ (by norm_num) hi
    have hnn : 0 ≤ M₀ * A ^ n := by positivity
    dsimp [A]
    nlinarith

/-- Continuity seminorm bound for the inverse Fourier transform on `𝓢(ℝ^N, ℂ)`. -/
theorem continuous_seminorm_fourierInv (k q : ℕ) :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ η : 𝓢(EuclideanSpace ℝ (Fin N), ℂ),
      SchwartzMap.seminorm ℂ k q (𝓕⁻ η) ≤
        C * S.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin N)) ℂ) η := by
  let L : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
    FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin N), ℂ)
  have h := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin N)) ℂ)
    ((schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin N)) ℂ (k, q)).comp L.toLinearMap)
    (((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin N)) ℂ).continuous_seminorm (k, q)).comp
      L.continuous)
  obtain ⟨S, C, _, hC⟩ := h
  refine ⟨S, (C : ℝ), C.2, fun η ↦ ?_⟩
  have h1 := Seminorm.le_def.mp hC η
  simpa [L, Seminorm.comp_apply, smul_apply, NNReal.smul_def, smul_eq_mul] using h1

/-- Uniform-in-`s` polynomial-growth Schwartz seminorm bound for `horizPair w (𝓕⁻ η) s`. -/
theorem horizPair_fourierInv_seminorm_bound {m : ℕ}
    {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hw_cont : Continuous w) (hw_grow : HasGrowthOfOrder m w) :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ (s : ℝ) (η : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)),
      ‖horizPair w (𝓕⁻ η) s‖ ≤
        C * (1 + |s| ^ m) * S.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin N)) ℂ) η := by
  obtain ⟨B, hB, hbd⟩ := norm_horizPair_le hw_cont hw_grow
  let d := (volume : Measure (EuclideanSpace ℝ (Fin N))).integrablePower
  obtain ⟨S0, C0, hC0, hb0⟩ := continuous_seminorm_fourierInv (N := N) 0 0
  obtain ⟨Sd, Cd, hCd, hbd'⟩ := continuous_seminorm_fourierInv (N := N) d 0
  obtain ⟨Smd, Cmd, hCmd, hbmd⟩ := continuous_seminorm_fourierInv (N := N) (m + d) 0
  let S := S0 ∪ Sd ∪ Smd
  refine ⟨S, B * (C0 + Cd + Cmd), by positivity, fun s η ↦ ?_⟩
  have hle0 : S0.sup (schwartzSeminormFamily ℂ _ ℂ) η ≤ S.sup (schwartzSeminormFamily ℂ _ ℂ) η :=
    Seminorm.le_def.mp (Finset.sup_mono (by intro x hx; simp [S, hx])) η
  have hled : Sd.sup (schwartzSeminormFamily ℂ _ ℂ) η ≤ S.sup (schwartzSeminormFamily ℂ _ ℂ) η :=
    Seminorm.le_def.mp (Finset.sup_mono (by intro x hx; simp [S, hx])) η
  have hlemd : Smd.sup (schwartzSeminormFamily ℂ _ ℂ) η ≤ S.sup (schwartzSeminormFamily ℂ _ ℂ) η :=
    Seminorm.le_def.mp (Finset.sup_mono (by intro x hx; simp [S, hx])) η
  have hsum : SchwartzMap.seminorm ℂ 0 0 (𝓕⁻ η) + SchwartzMap.seminorm ℂ d 0 (𝓕⁻ η) +
      SchwartzMap.seminorm ℂ (m + d) 0 (𝓕⁻ η) ≤
      (C0 + Cd + Cmd) * S.sup (schwartzSeminormFamily ℂ _ ℂ) η := by
    have h1 := (hb0 η).trans (mul_le_mul_of_nonneg_left hle0 hC0)
    have h2 := (hbd' η).trans (mul_le_mul_of_nonneg_left hled hCd)
    have h3 := (hbmd η).trans (mul_le_mul_of_nonneg_left hlemd hCmd)
    rw [add_mul, add_mul]; linarith
  refine (hbd s (𝓕⁻ η)).trans ?_
  have hfac : 0 ≤ B * (1 + |s| ^ m) := by positivity
  calc B * (1 + |s| ^ m) * (SchwartzMap.seminorm ℂ 0 0 (𝓕⁻ η) +
        SchwartzMap.seminorm ℂ d 0 (𝓕⁻ η) + SchwartzMap.seminorm ℂ (m + d) 0 (𝓕⁻ η))
      ≤ B * (1 + |s| ^ m) * ((C0 + Cd + Cmd) * S.sup (schwartzSeminormFamily ℂ _ ℂ) η) :=
        mul_le_mul_of_nonneg_left hsum hfac
    _ = B * (C0 + Cd + Cmd) * (1 + |s| ^ m) * S.sup (schwartzSeminormFamily ℂ _ ℂ) η := by ring

/-- Exact frequency-space Bessel-series identity for compactly supported Schwartz functions `η`:
`horizPair w (𝓕⁻ η) t = horizPair w (𝓕⁻ (Ψ_a(t² (2π‖·‖)²) • η)) 0`. -/
theorem horizPair_fourierInv_eq_besselSeries {m : ℕ} {a : ℝ} (ha_gt : -1 < a) (ha_lt : a < 1)
    {w : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hw_cont : Continuous w)
    (hw_even : IsVerticallyEven w) (hw_grow : HasGrowthOfOrder m w)
    (hw_harm : IsNeumannDistributionalLaHarmonic a Set.univ w)
    (η : 𝓢(EuclideanSpace ℝ (Fin N), ℂ)) (hη : HasCompactSupport (η : _ → ℂ)) (t : ℝ) :
    horizPair w (𝓕⁻ η) t =
      horizPair w (𝓕⁻ (mulCompact (fun ξ ↦ besselSeries a (t ^ 2 * freqSq ξ))
        ((contDiff_besselSeries ha_gt).comp (contDiff_const.mul contDiff_freqSq)) η hη)) 0 := by
  let gFull : EuclideanSpace ℝ (Fin N) → ℝ := fun ξ ↦ besselSeries a (t ^ 2 * freqSq ξ)
  have hgFull_cd : ContDiff ℝ ∞ gFull :=
    (contDiff_besselSeries ha_gt).comp (contDiff_const.mul contDiff_freqSq)
  let partialFun : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n ξ ↦
    ∑ k ∈ Finset.range n, besselSeriesCoeff a k * (t ^ 2 * freqSq ξ) ^ k
  have hpart_cd : ∀ n, ContDiff ℝ ∞ (partialFun n) := fun n ↦
    ContDiff.sum fun k _ ↦ contDiff_const.mul ((contDiff_const.mul contDiff_freqSq).pow k)
  let remFun : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n ξ ↦ gFull ξ - partialFun n ξ
  have hrem_cd : ∀ n, ContDiff ℝ ∞ (remFun n) := fun n ↦ hgFull_cd.sub (hpart_cd n)
  let finvCLM : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin N), ℂ) :=
    FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin N), ℂ)
  have hdecomp : ∀ n : ℕ, horizPair w (𝓕⁻ η) t =
      horizPair w (𝓕⁻ (mulCompact (partialFun n) (hpart_cd n) η hη)) 0 +
      (weightedIterIntC a)^[n]
        (horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ n) η))) t := by
    intro n
    have h1 := horizPair_iterate_eq ha_gt ha_lt hw_cont hw_even hw_grow hw_harm (𝓕⁻ η) n t
    simp_rw [negLaplacian_iterate_fourierInv] at h1
    rw [h1]
    congr 1
    have hsum_eq : mulCompact (partialFun n) (hpart_cd n) η hη =
        ∑ k ∈ Finset.range n, ((besselSeriesCoeff a k * t ^ (2 * k) : ℝ) : ℂ) •
          SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ k) η := by
      ext ξ
      simp only [mulCompact_apply, partialFun, sum_apply, smul_apply, Complex.real_smul,
        smul_eq_mul, Finset.sum_mul, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfk : (fun x : EuclideanSpace ℝ (Fin N) ↦ freqSq x ^ k).HasTemperateGrowth :=
        hasTemperateGrowth_freqSq.pow k
      rw [SchwartzMap.smulLeftCLM_apply_apply hfk]
      simp only [Complex.real_smul, mul_pow, ← pow_mul]
      push_cast; ring
    rw [hsum_eq]
    change (∑ k ∈ Finset.range n, ((besselSeriesCoeff a k * t ^ (2 * k) : ℝ) : ℂ) *
        horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ k) η)) 0) =
      horizPairCLM hw_cont hw_grow 0
        (finvCLM (∑ k ∈ Finset.range n,
          ((besselSeriesCoeff a k * t ^ (2 * k) : ℝ) : ℂ) •
            SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ k) η))
    rw [map_sum finvCLM, map_sum (horizPairCLM hw_cont hw_grow 0)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul finvCLM, map_smul (horizPairCLM hw_cont hw_grow 0), smul_eq_mul]; rfl
  -- Part 1: partial sums converge to full Bessel series in Schwartz topology
  have hpart_tend : Tendsto (fun n : ℕ ↦
      horizPair w (𝓕⁻ (mulCompact (partialFun n) (hpart_cd n) η hη)) 0)
      atTop (𝓝 (horizPair w (𝓕⁻ (mulCompact gFull hgFull_cd η hη)) 0)) := by
    let L : 𝓢(EuclideanSpace ℝ (Fin N), ℂ) →L[ℂ] ℂ :=
      (horizPairCLM hw_cont hw_grow 0).comp finvCLM
    have hL_tend : Tendsto (fun n : ℕ ↦ mulCompact (partialFun n) (hpart_cd n) η hη)
        atTop (𝓝 (mulCompact gFull hgFull_cd η hη)) := by
      rw [(schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin N)) ℂ).tendsto_nhds]
      rintro ⟨k, q⟩ ε hε
      let K := tsupport (η : _ → ℂ)
      have hK : IsCompact K := hη.isCompact
      obtain ⟨U0, hU0⟩ := hK.exists_bound_of_continuousOn
        ((contDiff_const.mul (contDiff_freqSq (N := N))).continuous).continuousOn
      let U : ℝ := max U0 0
      have hU_bd : ∀ ξ ∈ K, 0 ≤ t ^ 2 * freqSq ξ ∧ t ^ 2 * freqSq ξ ≤ U := fun ξ hξ ↦
        ⟨mul_nonneg (sq_nonneg t) (freqSq_nonneg ξ), by
          have h := hU0 ξ hξ
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg t) (freqSq_nonneg ξ))] at h
          exact h.trans (le_max_left _ _)⟩
      have hD_ex : ∃ D : ℝ, 1 ≤ D ∧ ∀ j, 1 ≤ j → j ≤ q → ∀ ξ ∈ K,
          ‖iteratedFDeriv ℝ j (fun x : EuclideanSpace ℝ (Fin N) ↦ t ^ 2 * freqSq x) ξ‖ ≤
            D ^ j := by
        have hbd : ∀ j : Fin (q + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ ∈ K,
            ‖iteratedFDeriv ℝ j.1 (fun x : EuclideanSpace ℝ (Fin N) ↦ t ^ 2 * freqSq x) ξ‖ ≤
              M := fun j ↦ by
          obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
            ((contDiff_const.mul (contDiff_freqSq (N := N))).continuous_iteratedFDeriv
              (m := j.1) (by simp)).continuousOn
          exact ⟨max M 0, le_max_right _ _, fun ξ hξ ↦ (hM ξ hξ).trans (le_max_left _ _)⟩
        choose M _ hM using hbd
        let D : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q + 1) ↦ M j)
        refine ⟨D, le_max_left _ _, fun j hj1 hjq ξ hξ ↦ ?_⟩
        have h1 : ‖iteratedFDeriv ℝ j (fun x ↦ t ^ 2 * freqSq x) ξ‖ ≤ D :=
          (hM ⟨j, Nat.lt_succ_of_le hjq⟩ ξ hξ).trans
            ((Finset.le_sup' (fun i : Fin (q + 1) ↦ M i) (Finset.mem_univ _)).trans
              (le_max_right _ _))
        have h2 : D ≤ D ^ j := le_self_pow₀ (le_max_left _ _) (by omega)
        exact h1.trans h2
      obtain ⟨D, hD_ge, hD⟩ := hD_ex
      let Cη : ℝ := ∑ i ∈ Finset.range (q + 1),
        (q.choose i : ℝ) * SchwartzMap.seminorm ℂ k (q - i) η
      have hCη_nn : 0 ≤ Cη := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
      let fac : ℝ := (q.factorial : ℝ) * D ^ q * (Cη + 1)
      have hfac_pos : 0 < fac :=
        mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos q)) (pow_pos (by linarith) q))
          (by linarith)
      let δ : ℝ := ε / (2 * fac)
      have hδ : 0 < δ := by positivity
      have hunif : ∀ j : Fin (q + 1), ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ u : ℝ, 0 ≤ u → u ≤ U →
          |iteratedDeriv j.1 (fun x : ℝ ↦ besselSeries a x -
            ∑ r ∈ Finset.range n, besselSeriesCoeff a r * x ^ r) u| ≤ δ := fun j ↦
        tendsto_iteratedDeriv_besselSeries_sub_partialSum ha_gt j.1 U δ hδ
      choose N₀ hN₀ using hunif
      let Nmax : ℕ := Finset.univ.sup' Finset.univ_nonempty N₀
      rw [Filter.eventually_atTop]
      refine ⟨Nmax, fun n hn ↦ ?_⟩
      have hdiff_eq : mulCompact (partialFun n) (hpart_cd n) η hη -
          mulCompact gFull hgFull_cd η hη = -(mulCompact (remFun n) (hrem_cd n) η hη) := by
        ext ξ
        simp only [sub_apply, neg_apply, mulCompact_apply, remFun, sub_smul]
        abel
      rw [show (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin N)) ℂ (k, q))
          (mulCompact (partialFun n) (hpart_cd n) η hη - mulCompact gFull hgFull_cd η hη) =
          SchwartzMap.seminorm ℂ k q (mulCompact (remFun n) (hrem_cd n) η hη) from by
        change SchwartzMap.seminorm ℂ k q _ = _
        rw [hdiff_eq, map_neg_eq_map]]
      have hrem_bd : ∀ i ≤ q, ∀ ξ ∈ K,
          ‖iteratedFDeriv ℝ i (remFun n) ξ‖ ≤ (q.factorial : ℝ) * δ * D ^ q := by
        intro i hi ξ hξ
        let r1 : ℝ → ℝ := fun x ↦ besselSeries a x -
          ∑ r ∈ Finset.range n, besselSeriesCoeff a r * x ^ r
        have hr1_cd : ContDiff ℝ ∞ r1 :=
          (contDiff_besselSeries ha_gt).sub (ContDiff.sum fun r _ ↦
            contDiff_const.mul (contDiff_id.pow r))
        have hcomp : remFun n = r1 ∘ (fun x : EuclideanSpace ℝ (Fin N) ↦ t ^ 2 * freqSq x) := rfl
        rw [hcomp]
        have h1 := norm_iteratedFDeriv_comp_le hr1_cd
          (contDiff_const.mul (contDiff_freqSq (N := N))) (n := i) (mod_cast le_top) ξ
          (C := δ) (D := D)
          (fun j hj ↦ by
            rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
            have hnj : N₀ ⟨j, Nat.lt_succ_of_le (hj.trans hi)⟩ ≤ n :=
              (Finset.le_sup' N₀ (Finset.mem_univ _)).trans hn
            exact hN₀ ⟨j, Nat.lt_succ_of_le (hj.trans hi)⟩ n hnj _
              (hU_bd ξ hξ).1 (hU_bd ξ hξ).2)
          (fun j hj1 hji ↦ hD j hj1 (hji.trans hi) ξ hξ)
        refine h1.trans ?_
        have hif : (i.factorial : ℝ) ≤ (q.factorial : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hi)
        have hDi : D ^ i ≤ D ^ q := pow_le_pow_right₀ hD_ge hi
        have hfac1 : (i.factorial : ℝ) * δ ≤ (q.factorial : ℝ) * δ :=
          mul_le_mul_of_nonneg_right hif hδ.le
        exact mul_le_mul hfac1 hDi (pow_nonneg (by linarith) i) (by positivity)
      have hsem := seminorm_mulCompact_le (hrem_cd n) hη k q (by positivity) hrem_bd
      refine hsem.trans_lt ?_
      have hle : (q.factorial : ℝ) * δ * D ^ q * Cη ≤ (q.factorial : ℝ) * δ * D ^ q * (Cη + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have heq : (q.factorial : ℝ) * δ * D ^ q * (Cη + 1) = ε / 2 := by dsimp [δ, fac]; field_simp
      linarith
    exact (L.continuous.tendsto _).comp hL_tend
  -- Part 2: remainder term converges to 0
  have hrem_tend : Tendsto (fun n : ℕ ↦
      (weightedIterIntC a)^[n]
        (horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ n) η))) t)
      atTop (𝓝 0) := by
    obtain ⟨S, C, hC, hbd⟩ := horizPair_fourierInv_seminorm_bound hw_cont hw_grow
    let q_max : ℕ := S.sup Prod.snd
    obtain ⟨A, hA_ge, hA⟩ := iteratedFDeriv_freqSq_pow_le hη.isCompact q_max
    let Bη : ℝ := ∑ p ∈ S, ∑ i ∈ Finset.range (p.2 + 1),
      (p.2.choose i : ℝ) * SchwartzMap.seminorm ℂ p.1 (p.2 - i) η
    have hBη_nn : 0 ≤ Bη := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
    have hsup_le : ∀ n : ℕ,
        S.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin N)) ℂ)
          (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ n) η) ≤ Bη * A ^ n := by
      intro n
      have heq : SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ n) η =
          mulCompact (fun ξ ↦ freqSq ξ ^ n) ((contDiff_freqSq (N := N)).pow n) η hη :=
        (mulCompact_eq_smulLeftCLM ((contDiff_freqSq (N := N)).pow n)
          (hasTemperateGrowth_freqSq.pow n) η hη).symm
      rw [heq]
      refine Seminorm.finset_sup_apply_le (mul_nonneg hBη_nn (pow_nonneg (by linarith) n))
        fun p hp ↦ ?_
      change SchwartzMap.seminorm ℂ p.1 p.2 _ ≤ Bη * A ^ n
      have h1 := seminorm_mulCompact_le ((contDiff_freqSq (N := N)).pow n) hη p.1 p.2
        (pow_nonneg (by linarith) n) fun i hi ξ hξ ↦
          hA n i (hi.trans (Finset.le_sup (f := Prod.snd) hp)) ξ hξ
      have h2 : ∑ i ∈ Finset.range (p.2 + 1),
          (p.2.choose i : ℝ) * SchwartzMap.seminorm ℂ p.1 (p.2 - i) η ≤ Bη :=
        Finset.single_le_sum (f := fun r : ℕ × ℕ ↦ ∑ i ∈ Finset.range (r.2 + 1),
          (r.2.choose i : ℝ) * SchwartzMap.seminorm ℂ r.1 (r.2 - i) η)
          (fun r _ ↦ Finset.sum_nonneg fun i _ ↦
            mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) hp
      refine h1.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith) n)
    have hnorm_le : ∀ n : ℕ,
        ‖(weightedIterIntC a)^[n]
          (horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ n) η))) t‖ ≤
        (2 * C * (1 + |t| ^ m) * Bη) * (besselSeriesCoeff a n * (A * t ^ 2) ^ n) := by
      intro n
      let M : ℝ := C * (1 + |t| ^ m) * (Bη * A ^ n)
      have hM_bd : ∀ s : ℝ, |s| ≤ |t| →
          ‖horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ n) η)) s‖ ≤ M := by
        intro s hs
        have hpow : |s| ^ m ≤ |t| ^ m := pow_le_pow_left₀ (abs_nonneg s) hs m
        have h1 := hbd s (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ n) η)
        have h2 : C * (1 + |s| ^ m) ≤ C * (1 + |t| ^ m) :=
          mul_le_mul_of_nonneg_left (by linarith) hC
        have h3 := hsup_le n
        exact h1.trans (mul_le_mul h2 h3 (apply_nonneg _ _) (by positivity))
      have hre := abs_weightedIterInt_iterate_le ha_gt (M := M) n t
        (f := fun s ↦ (horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ n) η)) s).re)
        fun s hs ↦ (Complex.abs_re_le_norm _).trans (hM_bd s hs)
      have him := abs_weightedIterInt_iterate_le ha_gt (M := M) n t
        (f := fun s ↦ (horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ n) η)) s).im)
        fun s hs ↦ (Complex.abs_im_le_norm _).trans (hM_bd s hs)
      have hreim := weightedIterIntC_iterate_re_im a n
        (horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ n) η))) t
      have htri : ∀ z : ℂ, ‖z‖ ≤ |z.re| + |z.im| := fun z ↦ by
        calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
          _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |z.re| + |z.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
      refine (htri _).trans ?_
      rw [hreim.1, hreim.2]
      have hcalc : M * besselSeriesCoeff a n * t ^ (2 * n) +
          M * besselSeriesCoeff a n * t ^ (2 * n) =
          (2 * C * (1 + |t| ^ m) * Bη) * (besselSeriesCoeff a n * (A * t ^ 2) ^ n) := by
        dsimp [M]; rw [mul_pow, ← pow_mul]; ring
      linarith
    refine squeeze_zero_norm hnorm_le ?_
    simpa using (tendsto_besselSeriesCoeff_mul_pow ha_gt (A * t ^ 2)).const_mul
      (2 * C * (1 + |t| ^ m) * Bη)
  have hsum_tend : Tendsto (fun n : ℕ ↦
      horizPair w (𝓕⁻ (mulCompact (partialFun n) (hpart_cd n) η hη)) 0 +
      (weightedIterIntC a)^[n]
        (horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ n) η))) t)
      atTop (𝓝 (horizPair w (𝓕⁻ (mulCompact gFull hgFull_cd η hη)) 0 + 0)) :=
    hpart_tend.add hrem_tend
  have hconst_tend : Tendsto (fun _ : ℕ ↦ horizPair w (𝓕⁻ η) t)
      atTop (𝓝 (horizPair w (𝓕⁻ η) t)) := tendsto_const_nhds
  have hconst_eq : (fun _ : ℕ ↦ horizPair w (𝓕⁻ η) t) = fun n : ℕ ↦
      horizPair w (𝓕⁻ (mulCompact (partialFun n) (hpart_cd n) η hη)) 0 +
      (weightedIterIntC a)^[n]
        (horizPair w (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ freqSq ξ ^ n) η))) t :=
    funext hdecomp
  rw [hconst_eq] at hconst_tend
  simpa using tendsto_nhds_unique hconst_tend hsum_tend

end FrequencyBessel

end

end PaperLib.Analysis.PDE.CaffarelliSilvestre
